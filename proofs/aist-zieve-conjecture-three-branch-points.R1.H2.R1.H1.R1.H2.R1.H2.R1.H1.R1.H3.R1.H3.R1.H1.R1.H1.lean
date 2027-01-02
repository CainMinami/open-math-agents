import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Exit C1 high regime
-- Credit: @pokemonlover1234
--
-- Closes Exit C1 high regime via universal finishers.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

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

private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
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

private def S5Item.dAdd (it : S5Item) : ℕ := s5OpsDAdd it.ops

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

private def listPopAt {α : Type*} (L : List α) (j : ℕ) : List α :=
  L.take j ++ L.drop (j + 1)

private lemma listPopAt_props {α : Type*} (L : List α) {j : ℕ} (hj : j < L.length) :
    (listPopAt L j).length = L.length - 1 ∧
    ((L[j] :: listPopAt L j : List α) : Multiset α) = (L : Multiset α) := by
  have hsplit : L = L.take j ++ L[j] :: L.drop (j + 1) := by
    have h1 : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h1, List.take_append_drop]
  refine ⟨?_, ?_⟩
  · simp [listPopAt]; omega
  · conv_rhs => rw [hsplit]
    simp only [listPopAt, ← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]

private lemma list_set_pop_ms {α : Type*} (L : List α) {jh jp : ℕ} (hjh : jh < L.length)
    (hjp : jp < L.length) (hne : jp ≠ jh) (x' : α) :
    let Lrep := L.set jh x'
    let Lpop := listPopAt Lrep jp
    Lpop.length = L.length - 1 ∧
    ((L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (Lpop : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
  dsimp only
  have hrep_len : (L.set jh x').length = L.length := by simp
  have hrep_jp : (L.set jh x')[jp]'(by omega) = L[jp]'hjp := List.getElem_set_ne (Ne.symm hne) (by omega)
  rcases listPopAt_props (L.set jh x') (j := jp) (by omega) with ⟨hpl, hpms⟩
  have hrep_ms : ((L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
    have h1 : L = L.take jh ++ (L[jh]'hjh) :: L.drop (jh + 1) := by
      rw [← List.drop_eq_getElem_cons hjh, List.take_append_drop]
    have h2 : L.set jh x' = L.take jh ++ x' :: L.drop (jh + 1) := List.set_eq_take_cons_drop _ hjh
    conv_lhs => rw [h2]
    conv_rhs => rw [h1]
    simp only [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]
    exact Multiset.cons_swap _ _ _
  refine ⟨by omega, ?_⟩
  have h1 : ((L[jp]'hjp) ::ₘ (listPopAt (L.set jh x') jp : Multiset α)) =
      ((L.set jh x') : Multiset α) := by
    rw [← hrep_jp]; simpa [← Multiset.cons_coe] using hpms
  calc (L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (listPopAt (L.set jh x') jp : Multiset α)
      = (L[jh]'hjh) ::ₘ (L[jp]'hjp) ::ₘ (listPopAt (L.set jh x') jp : Multiset α) := Multiset.cons_swap _ _ _
    _ = (L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α) := by rw [h1]
    _ = x' ::ₘ (L : Multiset α) := hrep_ms

private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij

private def s5DcapInt (b_cur c_in : List S5Item) : ℕ :=
  ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum

private def s5DcapAll (b_cur c_in : List S5Item) : ℕ :=
  min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + s5DcapInt b_cur c_in

private def s5EndCap (b_cur c_in : List S5Item) : ℕ :=
  let eb0 := (b_cur.headD ⟨3, []⟩).deg - 3
  let ec0 := (c_in.headD ⟨3, []⟩).deg - 3
  let max_ec := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
  let max_eb := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
  min eb0 max_ec + min ec0 max_eb

private lemma list_sum_sub2_items (L : List S5Item) (h2 : ∀ it ∈ L, 2 ≤ it.deg) :
    (L.map (fun it => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
    have hu := h2 u (by simp); have hr := ih (fun z hz => h2 z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private lemma list_foldr_max_ge :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≤ L.foldr max 0) ∧ (L = [] ∨ L.foldr max 0 ∈ L)
  | [] => ⟨by simp, Or.inl rfl⟩
  | a :: rest => by
    rcases list_foldr_max_ge rest with ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, Or.inr ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxr
      · simp
      · exact le_trans (h1 x hxr) (le_max_right _ _)
    · simp only [List.foldr_cons]
      by_cases h : a ≥ rest.foldr max 0
      · rw [max_eq_left h]; simp
      · rw [max_eq_right (le_of_not_ge h)]
        rcases h2 with rfl | hm
        · simp at h
        · exact List.mem_cons_of_mem _ hm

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

private def s5DiagPrefix : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, rem => min a rem :: s5DiagPrefix rest (rem - min a rem)

private lemma s5DiagPrefix_length : ∀ (L : List ℕ) (rem : ℕ), (s5DiagPrefix L rem).length = L.length
  | [], _ => rfl
  | _ :: rest, rem => by simp [s5DiagPrefix, s5DiagPrefix_length rest]

private lemma s5DiagPrefix_props :
    ∀ (L : List ℕ) (rem : ℕ),
      (s5DiagPrefix L rem).length = L.length ∧
      (∀ i (hi : i < L.length), (s5DiagPrefix L rem)[i]'(by rw [s5DiagPrefix_length]; exact hi) ≤ L[i]'hi) ∧
      (s5DiagPrefix L rem).sum = min rem L.sum ∧
      (L.sum ≤ rem → s5DiagPrefix L rem = L)
  | [], rem => by simp [s5DiagPrefix]
  | a :: rest, rem => by
    rcases s5DiagPrefix_props rest (rem - min a rem) with ⟨hl, hle, hsum, hfull⟩
    refine ⟨by simp [s5DiagPrefix, hl], ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [s5DiagPrefix]
      | succ k => simpa [s5DiagPrefix] using hle k (by simp at hi; omega)
    · simp only [s5DiagPrefix, List.sum_cons, hsum]; omega
    · intro hge
      simp only [List.sum_cons] at hge
      have hmin : min a rem = a := Nat.min_eq_left (by omega)
      rw [hmin] at hfull
      rw [s5DiagPrefix, hmin, hfull (by omega)]

private def s5DiagCaps (b_cur c_in : List S5Item) : List ℕ :=
  (b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))

private lemma s5_sum_tail_deg_eq_zero :
    ∀ (m : ℕ) (La : List S5Item) (ua va : List ℕ)
      (_ : La.length = m) (_ : ua.length = m) (_ : va.length = m),
      (∀ i (hi : i < m), 2 + ua[i]'(by omega) + va[i]'(by omega) = (La[i]'(by omega)).deg) →
      2 * m + ua.sum + va.sum = (La.map S5Item.deg).sum
  | 0, La, ua, va, h1, h2, h3, _ => by
    cases La <;> cases ua <;> cases va <;> simp at h1 h2 h3 ⊢
  | m + 1, La, ua, va, h1, h2, h3, hp => by
    cases La with | nil => simp at h1 | cons b Lb =>
    cases ua with | nil => simp at h2 | cons ub ub' =>
    cases va with | nil => simp at h3 | cons vb vb' =>
    have hp0 := hp 0 (by omega); simp at hp0
    have hpr := s5_sum_tail_deg_eq_zero m Lb ub' vb' (by simp at h1; omega) (by simp at h2; omega)
      (by simp at h3; omega) (fun i hi => by simpa using hp (i + 1) (by omega))
    simp only [List.map_cons, List.sum_cons]; omega

private lemma s5_sum_tail_deg_eq :
    ∀ (n : ℕ) (L : List S5Item) (u v : List ℕ) (k x : ℕ)
      (_ : L.length = n) (_ : u.length = n) (_ : v.length = n) (_ : k < n),
      (∀ i (hi : i < n), 2 + u[i]'(by omega) + (if i = k then x else 0) + v[i]'(by omega) =
        (L[i]'(by omega)).deg) →
      2 * n + u.sum + x + v.sum = (L.map S5Item.deg).sum
  | 0, _, _, _, _, _, _, _, _, hk', _ => by omega
  | n + 1, L', u', v', k', x, hL', hu', hv', hk', hpt' => by
    cases L' with | nil => simp at hL' | cons a Lr =>
    cases u' with | nil => simp at hu' | cons ua ur =>
    cases v' with | nil => simp at hv' | cons va vr =>
    have h0 := hpt' 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    by_cases hk0 : k' = 0
    · subst hk0
      simp only [↓reduceIte] at h0
      have hr := s5_sum_tail_deg_eq_zero n Lr ur vr (by simp at hL'; omega) (by simp at hu'; omega)
        (by simp at hv'; omega)
        (fun i hi => by have := hpt' (i + 1) (by omega); simp at this; exact this)
      simp only [List.map_cons, List.sum_cons]; omega
    · simp only [if_neg (Ne.symm hk0), add_zero] at h0
      have hr := s5_sum_tail_deg_eq n Lr ur vr (k' - 1) x (by simp at hL'; omega)
        (by simp at hu'; omega) (by simp at hv'; omega) (by omega) (fun i hi => by
          have := hpt' (i + 1) (by omega)
          have hiff : (i + 1 = k') ↔ (i = k' - 1) := by omega
          simpa [hiff] using this)
      simp only [List.map_cons, List.sum_cons]; omega

private lemma s5_diag_path_ends_all {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hall : sr ≤ s5DcapAll b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      (d_00 = 0 ∨ (d_start = 0 ∧ d_end = 0)) ∧
      (sr ≤ s5DcapAll b_cur c_in → d_start = 0 ∧ d_end = 0) ∧
      (sr ≤ s5DcapInt b_cur c_in → d_00 = 0) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (d_00 = 0 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let d_int := s5DiagPrefix (s5DiagCaps b_cur c_in) sr
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum0, _⟩
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdisum : d_int.sum = min sr (s5DcapInt b_cur c_in) := hdisum0.trans (by rw [hcaps_sum])
  let d_00 := sr - d_int.sum
  let eb0 := (b_cur[0]'(by omega)).deg - 3 - d_00
  let ec0 := (c_in[0]'(by omega)).deg - 3 - d_00
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega))
  have hd00_le : d_00 ≤ min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    dsimp only [d_00]; rw [hdisum]; clear * - hall; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + eb_int[i]'(by simp [eb_int]; omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + ec_int[i]'(by simp [ec_int]; omega) =
        (c_in[i + 1]'(by omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
    have hdle : d_int[i]'(by omega) ≤ (s5DiagCaps b_cur c_in)[i]'(by omega) := hdile i (by omega)
    rw [hcaps_get i hi] at hdle
    simp only [eb_int, ec_int, List.getElem_ofFn, ite_self, add_zero]
    constructor <;> (clear * - hbi2 hci2 hdle; omega)
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int 0 0
      (by simp [hblen]) hdil (by simp [eb_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [eb0, d_00] at *; clear * - ht hsp hds_le hb0 hd00_le hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int 0 0
      (by simp [hclen]) hdil (by simp [ec_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [ec0, d_00] at *; clear * - ht hsp hds_le hc0 hd00_le hM2; omega
  refine ⟨d_00, 0, 0, ⟨0, by omega⟩, ⟨0, by omega⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil, by simp [eb_int], by simp [ec_int], Or.inr ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun hint => by dsimp only [d_00]; rw [hdisum, Nat.min_eq_left hint]; omega,
    by dsimp only [d_00]; rw [hdisum]; omega,
    by dsimp only [eb0]; clear * - hb0 hd00_le; omega,
    by dsimp only [ec0]; clear * - hc0 hd00_le; omega,
    fun i hi => hpt i hi, hbsum, hcsum, fun h _ => by omega, ?_⟩
  intro hd00_0 i hi
  simp only [eb_int, ec_int, List.getElem_ofFn]
  have hbi_le : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  dsimp only [eb0, ec0]; rw [hd00_0]; clear * - hbi_le hci_le hb0 hc0; omega

private lemma s5_diag_path_ends_over_dom {M ks ke d_start d_end : ℕ}
    (b_cur c_in : List S5Item) (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hks : ks < M - 1) (hke : ke < M - 1)
    (hds_le : d_start ≤ (b_cur[0]'(by omega)).deg - 3 ∧
      d_start ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg)
    (hde_le : d_end ≤ (c_in[0]'(by omega)).deg - 3 ∧
      d_end ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg)
    (i : ℕ) (hi : i < M - 1) :
    ((b_cur[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ke then d_end else 0) +
    ((c_in[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ks then d_start else 0) ≤
    ((b_cur[0]'(by omega)).deg - 3 - d_start) + ((c_in[0]'(by omega)).deg - 3 - d_end) + 2 := by
  have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbi_le : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  have hbks2 : 2 ≤ (b_cur[ks + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hcke2 : 2 ≤ (c_in[ke + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbke_le : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hcks_le : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  by_cases hbc : (c_in[i + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(by omega)).deg
  · by_cases hds0 : d_start = 0
    · rw [hds0]; clear * - hbi_le hci2 hbc hb0 hc0 hde_le; omega
    · by_cases hik : i < ks
      · have hcks_le_ci : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[i + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        clear * - hbi_le hcks_le_ci hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0; omega
      · have hbi_le_ks : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[ks + 1]'(by omega)).deg := by
          by_cases heq : ks = i
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        by_cases hde0 : d_end = 0
        · rw [hde0]; clear * - hbi_le_ks hcks_le hbi2 hci2 hbc hb0 hc0 hds_le hds0; omega
        · clear * - hbi_le_ks hcks_le hbke_le hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
  · by_cases hde0 : d_end = 0
    · rw [hde0]; clear * - hci_le hbi2 hbc hb0 hc0 hds_le; omega
    · by_cases hki : ke < i
      · have hci_le_cke : (c_in[i + 1]'(by omega)).deg ≤ (c_in[ke + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        by_cases hds0 : d_start = 0
        · rw [hds0]; clear * - hbke_le hci_le_cke hbi2 hci2 hbc hb0 hc0 hde_le hde0; omega
        · clear * - hbke_le hcks_le hci_le_cke hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
      · have hbke_le_i : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(by omega)).deg := by
          by_cases heq : i = ke
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        clear * - hci_le hbke_le_i hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hde0; omega

private lemma s5_diag_path_ends_over {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hint_lt : s5DcapInt b_cur c_in < sr)
    (hend_le : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ (d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_start + d_end + d_int.sum = sr ∧
      3 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
  let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
  have hL_ec_ne : L_ec ≠ [] := by intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
  have hL_eb_ne : L_eb ≠ [] := by intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
  rcases List.mem_iff_getElem.mp ((list_foldr_max_ge L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
  rcases List.mem_iff_getElem.mp ((list_foldr_max_ge L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
  have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
  have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
  have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = L_ec.foldr max 0 := by
    simpa [L_ec, List.getElem_tail] using hks_eq
  have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = L_eb.foldr max 0 := by
    simpa [L_eb, List.getElem_tail] using hke_eq
  obtain ⟨d_start, d_end, hds_sum, hd_start_le, hd_end_le⟩ :
      ∃ d_start d_end : ℕ, d_start + d_end = sr - s5DcapInt b_cur c_in ∧
        (d_start ≤ (b_cur[0]'(by omega)).deg - 3 ∧
          d_start ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg) ∧
        (d_end ≤ (c_in[0]'(by omega)).deg - 3 ∧
          d_end ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg) := by
    simp only [s5EndCap, hhd_b, hhd_c] at hend_le
    refine ⟨min (sr - s5DcapInt b_cur c_in) (min ((b_cur[0]'(by omega)).deg - 3) (L_ec.foldr max 0)),
      (sr - s5DcapInt b_cur c_in) -
        min (sr - s5DcapInt b_cur c_in) (min ((b_cur[0]'(by omega)).deg - 3) (L_ec.foldr max 0)),
      by omega, ?_, ?_⟩
    · rw [hks_v]; clear * - ; omega
    · rw [hke_v]; clear * - hend_le; dsimp only [L_ec, L_eb]; omega
  let d_int := s5DiagCaps b_cur c_in
  have hdil : d_int.length = M - 1 := hcaps_len
  let eb0 := (b_cur[0]'(by omega)).deg - 3 - d_start
  let ec0 := (c_in[0]'(by omega)).deg - 3 - d_end
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega) - (if i.val = ke then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega) - (if i.val = ks then d_start else 0))
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = ke then d_end else 0) + eb_int[i]'(by simp [eb_int]; omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = ks then d_start else 0) + ec_int[i]'(by simp [ec_int]; omega) =
        (c_in[i + 1]'(by omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    constructor
    · split_ifs with hie
      · subst hie; clear * - hbi2 hci2 hd_end_le; omega
      · clear * - hbi2 hci2; omega
    · split_ifs with his
      · subst his; clear * - hbi2 hci2 hd_start_le; omega
      · clear * - hbi2 hci2; omega
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke d_end
      (by simp [hblen]) hdil (by simp [eb_int]) hke_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_eq : d_int.sum = s5DcapInt b_cur c_in := hcaps_sum
    dsimp only [eb0] at *; clear * - ht hsp hds_eq hds_sum hint_lt hb0 hd_start_le hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int ks d_start
      (by simp [hclen]) hdil (by simp [ec_int]) hks_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_eq : d_int.sum = s5DcapInt b_cur c_in := hcaps_sum
    dsimp only [ec0] at *; clear * - ht hsp hds_eq hds_sum hint_lt hc0 hd_end_le hM2; omega
  refine ⟨d_start, d_end, ⟨ks, hks_m⟩, ⟨ke, hke_m⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil, by simp [eb_int], by simp [ec_int],
    by rw [hcaps_sum]; clear * - hds_sum hint_lt; omega,
    by dsimp only [eb0]; clear * - hb0 hd_start_le; omega,
    by dsimp only [ec0]; clear * - hc0 hd_end_le; omega,
    fun i hi => hpt i hi, hbsum, hcsum, ?_, ?_⟩
  · intro hds hde heq
    have hks_gt : (b_cur[ks + 1]'(by omega)).deg < (c_in[ks + 1]'(by omega)).deg := by
      clear * - hds hd_start_le; omega
    have hke_gt : (c_in[ke + 1]'(by omega)).deg < (b_cur[ke + 1]'(by omega)).deg := by
      clear * - hde hd_end_le; omega
    have hval : ks = ke := congrArg Fin.val heq
    subst hval; clear * - hks_gt hke_gt; omega
  · intro i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    exact s5_diag_path_ends_over_dom b_cur c_in hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      hks_m hke_m hd_start_le hd_end_le i hi

private lemma s5_diag_zero_hub {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hend_le : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ (d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_start + d_end + d_int.sum = sr ∧
      3 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  by_cases hint : sr ≤ s5DcapInt b_cur c_in
  · have hall : sr ≤ s5DcapAll b_cur c_in := by simp only [s5DcapAll]; omega
    rcases s5_diag_path_ends_all b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
      ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, _, hall_z, hint_z, hsum,
       hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
    rcases hall_z hall with ⟨rfl, rfl⟩
    have hd00_zero : d_00 = 0 := hint_z hint
    exact ⟨0, 0, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, by omega, by omega, by omega,
      hpt, hbs, hcs, hne, hdom hd00_zero⟩
  · exact s5_diag_path_ends_over b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      (by omega) hend_le

private lemma s5_diag_path_ends {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsr : sr ≤ s5DcapAll b_cur c_in ∨ sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      (d_00 = 0 ∨ (d_start = 0 ∧ d_end = 0)) ∧
      (sr ≤ s5DcapAll b_cur c_in → d_start = 0 ∧ d_end = 0) ∧
      (sr ≤ s5DcapInt b_cur c_in → d_00 = 0) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (d_00 = 0 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  by_cases hall : sr ≤ s5DcapAll b_cur c_in
  · rcases s5_diag_path_ends_all b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
      ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, h00, hall_z, hint_z, hsum,
       hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
    exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, h00, hall_z, hint_z, hsum,
      hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
  · have hend_le : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in := hsr.resolve_left hall
    have hint_lt : s5DcapInt b_cur c_in < sr := by simp only [s5DcapAll] at hall; omega
    rcases s5_diag_path_ends_over b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      hint_lt hend_le with
      ⟨ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hsum, hb0e, hc0e, hpt,
       hbs, hcs, hne, hdom⟩
    exact ⟨0, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, Or.inl rfl,
      fun h => (hall h).elim, fun _ => rfl, by omega, by omega, by omega, hpt, hbs, hcs, hne,
      fun _ => hdom⟩

private lemma facesState_3A_pair_chain :
    ∀ (L : List (S5Item × S5Item × ℕ)) {d s nb nc : ℕ} {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (eb : Fin nb → ℕ) (ec : Fin nc → ℕ) (i_seed : Fin nb),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i : Fin nb, wTouch i 0) → (∀ j : Fin nc, cTouch j 0) →
      1 ≤ eb i_seed →
      (∀ t ∈ L, t.1.valid true ∧ t.2.1.valid false ∧ t.2.2 + 2 ≤ t.1.deg ∧ t.2.2 + 2 ≤ t.2.1.deg) →
      ∃ (nb' nc' : ℕ) (hnb : nb ≤ nb') (hnc : nc ≤ nc')
        (bw' : Fin nb' → ℕ) (bc' : Fin nc' → ℕ)
        (wTouch' : Fin nb' → Fin 3 → Prop) (cTouch' : Fin nc' → Fin 3 → Prop)
        (adj' : Fin nb' → Fin nc' → Prop)
        (eb' : Fin nb' → ℕ) (ec' : Fin nc' → ℕ)
        (_ : nb' = nb + L.length) (_ : nc' = nc + L.length),
        (∀ i : Fin nb', wTouch' i 0) ∧ (∀ j : Fin nc', cTouch' j 0) ∧
        (∀ i : Fin nb', bw' i + eb' i =
          if hi : i.val < nb then bw ⟨i.val, hi⟩ + eb ⟨i.val, hi⟩
          else (L[i.val - nb]'(by omega)).1.deg + (L[i.val - nb]'(by omega)).1.dbw) ∧
        (List.ofFn (fun i : Fin nb' => bw' i + eb' i) : Multiset ℕ) =
          (List.ofFn (fun i : Fin nb => bw i + eb i) : Multiset ℕ) +
          (L.map (fun t => t.1.deg + t.1.dbw) : Multiset ℕ) ∧
        (List.ofFn (fun j : Fin nc' => bc' j + ec' j) : Multiset ℕ) =
          (List.ofFn (fun j : Fin nc => bc j + ec j) : Multiset ℕ) +
          (L.map (fun t => t.2.1.deg + t.2.1.dbc) : Multiset ℕ) ∧
        (∑ i : Fin nb', eb' i) = (∑ i : Fin nb, eb i) +
          (L.map (fun t => t.1.deg - 2 - t.2.2)).sum ∧
        (∑ j : Fin nc', ec' j) = (∑ j : Fin nc, ec j) +
          (L.map (fun t => t.2.1.deg - 2 - t.2.2)).sum ∧
        1 ≤ (∑ i : Fin nb', eb' i) ∧
        HasFacesState 3
          (d + 2 * L.length + (L.map (fun t => t.2.2)).sum +
            (L.map (fun t => t.1.dAdd)).sum + (L.map (fun t => t.2.1.dAdd)).sum)
          (s + (L.map (fun t => t.2.2)).sum +
            (L.map (fun t => t.1.ds)).sum + (L.map (fun t => t.2.1.ds)).sum)
          nb' nc'
          (Function.update F 0 (F 0 + 2 * L.length +
            (L.map (fun t => t.1.dF)).sum + (L.map (fun t => t.2.1.dF)).sum))
          bw' bc' wTouch' cTouch' adj'
          (b_ext + (L.map (fun t => t.1.bExt)).sum + (L.map (fun t => t.2.1.bExt)).sum)
          (c_ext + (L.map (fun t => t.1.cExt)).sum + (L.map (fun t => t.2.1.cExt)).sum)
  | [], d, s, nb, nc, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext, eb, ec, i_seed,
      h, hwt, hct, hseed, _ => by
    have hpos : 1 ≤ ∑ i : Fin nb, eb i :=
      le_trans hseed (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i_seed))
    refine ⟨nb, nc, le_rfl, le_rfl, bw, bc, wTouch, cTouch, adj, eb, ec,
      rfl, rfl, hwt, hct, fun i => by simp [i.isLt], by simp, by simp, by simp, by simp, hpos, ?_⟩
    have hF0 : Function.update F 0 (F 0 + 2 * ([] : List (S5Item × S5Item × ℕ)).length +
        (([] : List (S5Item × S5Item × ℕ)).map (fun t => t.1.dF)).sum +
        (([] : List (S5Item × S5Item × ℕ)).map (fun t => t.2.1.dF)).sum) = F := by
      funext t; by_cases ht : t = 0 <;> simp [ht]
    simpa [hF0] using h
  | (bit, cit, dg) :: rest, d, s, nb, nc, F, bw, bc, wTouch, cTouch, adj, b_ext, c_ext,
      eb, ec, i_seed, h, hwt, hct, hseed, hval => by
    have hv0 := hval (bit, cit, dg) (by simp)
    simp only at hv0
    -- Step 1: black leaf `C_new` onto `i_seed` in Face `0`
    have h1 := facesState_add_black_leaf h i_seed 0 (hwt i_seed)
    have hct1 : ∀ j : Fin (nc + 1), (Fin.snoc (α := fun _ => Fin 3 → Prop) cTouch (fun t => t = (0 : Fin 3)) j) 0 := fun j =>
      Fin.lastCases (by simp) (fun j0 => by simpa using hct j0) j
    -- Step 2: white leaf `W_new` onto `C_new` (`Fin.last nc`) in Face `0`
    have h2 := facesState_add_white_leaf h1 (Fin.last nc) 0 (by simp)
    have hwt2 : ∀ i : Fin (nb + 1), (Fin.snoc (α := fun _ => Fin 3 → Prop) wTouch (fun t => t = (0 : Fin 3)) i) 0 := fun i =>
      Fin.lastCases (by simp) (fun i0 => by simpa using hwt i0) i
    have hadj_new : (fun i : Fin (nb + 1) => fun j : Fin (nc + 1) =>
        i.lastCases (j = Fin.last nc) (fun i0 => j.lastCases (i0 = i_seed) (fun j0 => adj i0 j0)))
        (Fin.last nb) (Fin.last nc) := by simp
    -- Step 3: `dg` digons on `(W_new, C_new)`
    have h3 := facesState_add_digons dg h2 (Fin.last nb) (Fin.last nc) hadj_new
    -- Step 4: apply `bit.ops` onto `W_new` (`Fin.last nb`) on Face `0`
    have h4 := ((facesState_apply_s5Op_rec (s5OpsNodes bit.ops)).2 bit.ops le_rfl h3).1
      hv0.1.2 (Fin.last nb) 0 (by simp)
    -- Step 5: apply `cit.ops` onto `C_new` (`Fin.last nc`) on Face `0`
    have h5 := ((facesState_apply_s5Op_rec (s5OpsNodes cit.ops)).2 cit.ops le_rfl h4).2
      hv0.2.1.2 (Fin.last nc) 0 (by simp)
    let eb1 : Fin (nb + 1) → ℕ :=
      Fin.snoc (Function.update eb i_seed (eb i_seed - 1)) (bit.deg - 1 - dg)
    let ec1 : Fin (nc + 1) → ℕ :=
      Fin.snoc ec (cit.deg - 2 - dg)
    have hseed1 : 1 ≤ eb1 (Fin.last nb) := by dsimp only [eb1]; rw [Fin.snoc_last]; clear * - hv0; omega
    let bw1 : Fin (nb + 1) → ℕ :=
      Function.update (Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bw i_seed (bw i_seed + 1)) 1)
        (Fin.last nb) (Fin.snoc (α := fun _ => ℕ) (Function.update bw i_seed (bw i_seed + 1)) 1 (Fin.last nb) + dg))
        (Fin.last nb) ((Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bw i_seed (bw i_seed + 1)) 1)
          (Fin.last nb) (Fin.snoc (α := fun _ => ℕ) (Function.update bw i_seed (bw i_seed + 1)) 1 (Fin.last nb) + dg))
          (Fin.last nb) + bit.dbw)
    let bc1 : Fin (nc + 1) → ℕ :=
      Function.update (Function.update (Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc)
        (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)) (Fin.last nc)
        ((Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc) (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)) (Fin.last nc) + dg))
        (Fin.last nc) ((Function.update (Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc)
          (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)) (Fin.last nc)
          ((Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc) (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)) (Fin.last nc) + dg))
          (Fin.last nc) + cit.dbc)
    have hbw1_sum : ∀ i : Fin (nb + 1), bw1 i + eb1 i =
        Fin.snoc (α := fun _ => ℕ) (fun i0 => bw i0 + eb i0) (bit.deg + bit.dbw) i := fun i => by
      refine Fin.lastCases ?_ ?_ i
      · dsimp only [bw1, eb1]; simp only [Function.update_self, Fin.snoc_last]; clear * - hv0; omega
      · intro i0
        have hne : i0.castSucc ≠ Fin.last nb := Fin.castSucc_ne_last i0
        simp only [bw1, eb1, Function.update_of_ne hne, Fin.snoc_castSucc]
        by_cases hi : i0 = i_seed
        · subst hi; simp only [Function.update_self]; clear * - hseed; omega
        · simp [Function.update_of_ne hi]
    have hbc1_sum : ∀ j : Fin (nc + 1), bc1 j + ec1 j =
        Fin.snoc (α := fun _ => ℕ) (fun j0 => bc j0 + ec j0) (cit.deg + cit.dbc) j := fun j => by
      refine Fin.lastCases ?_ ?_ j
      · dsimp only [bc1, ec1]; simp only [Function.update_self, Fin.snoc_last]; clear * - hv0; omega
      · intro j0
        have hne : j0.castSucc ≠ Fin.last nc := Fin.castSucc_ne_last j0
        simp only [bc1, ec1, Function.update_of_ne hne, Fin.snoc_castSucc]
    have heb1_sum : (∑ i : Fin (nb + 1), eb1 i) = (∑ i : Fin nb, eb i) + (bit.deg - 2 - dg) := by
      rw [Fin.sum_univ_castSucc]
      simp only [eb1, Fin.snoc_castSucc, Fin.snoc_last]
      have hupd := Finset.add_sum_erase Finset.univ (fun i => Function.update eb i_seed (eb i_seed - 1) i)
        (Finset.mem_univ i_seed)
      have horig := Finset.add_sum_erase Finset.univ eb (Finset.mem_univ i_seed)
      have heq : ∑ i ∈ Finset.univ.erase i_seed, Function.update eb i_seed (eb i_seed - 1) i =
          ∑ i ∈ Finset.univ.erase i_seed, eb i :=
        Finset.sum_congr rfl (fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)
      simp only [Function.update_self] at hupd
      omega
    have hec1_sum : (∑ j : Fin (nc + 1), ec1 j) = (∑ j : Fin nc, ec j) + (cit.deg - 2 - dg) := by
      rw [Fin.sum_univ_castSucc]; simp [ec1]
    have hF5 : Function.update (Function.update (Function.update (Function.update F 0 (F 0 + 1)) 0
        ((Function.update F 0 (F 0 + 1)) 0 + 1)) 0
        ((Function.update (Function.update F 0 (F 0 + 1)) 0 ((Function.update F 0 (F 0 + 1)) 0 + 1)) 0 + bit.dF)) 0
        ((Function.update (Function.update (Function.update F 0 (F 0 + 1)) 0
          ((Function.update F 0 (F 0 + 1)) 0 + 1)) 0
          ((Function.update (Function.update F 0 (F 0 + 1)) 0 ((Function.update F 0 (F 0 + 1)) 0 + 1)) 0 + bit.dF)) 0 + cit.dF) =
        Function.update F 0 (F 0 + 2 + bit.dF + cit.dF) := by
      funext t; by_cases ht : t = 0
      · subst ht; simp only [Function.update_self]
      · simp [ht]
    have h5' := facesState_congr rfl hF5 rfl rfl (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') h5
    rcases facesState_3A_pair_chain rest eb1 ec1 (Fin.last nb) h5' hwt2 hct1 hseed1
      (fun t ht => hval t (by simp [ht])) with
      ⟨nb', nc', hnb1, hnc1, bw', bc', wTouch', cTouch', adj', eb', ec',
       hnb'_eq, hnc'_eq, hwt', hct', hbw'_pt, hbw'_ms, hbc'_ms, heb'_sum, hec'_sum, hpos', hst'⟩
    have hF_fin : Function.update (Function.update F 0 (F 0 + 2 + bit.dF + cit.dF)) 0
        (Function.update F 0 (F 0 + 2 + bit.dF + cit.dF) 0 + 2 * rest.length +
          (rest.map (fun t => t.1.dF)).sum + (rest.map (fun t => t.2.1.dF)).sum) =
        Function.update F 0 (F 0 + 2 * ((bit, cit, dg) :: rest).length +
          (((bit, cit, dg) :: rest).map (fun t => t.1.dF)).sum +
          (((bit, cit, dg) :: rest).map (fun t => t.2.1.dF)).sum) := by
      funext t; by_cases ht : t = 0
      · subst ht; simp only [Function.update_self, List.length_cons, List.map_cons, List.sum_cons]; omega
      · simp [ht]
    have hofFn_snoc : ∀ {n : ℕ} (f : Fin n → ℕ) (v : ℕ),
        (List.ofFn (Fin.snoc (α := fun _ => ℕ) f v) : Multiset ℕ) = (List.ofFn f : Multiset ℕ) + {v} := by
      intro n f v
      rw [List.ofFn_succ', Fin.snoc_last]
      have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => ℕ) f v i.castSucc) = f := by
        funext i; simp only [Fin.snoc_castSucc]
      rw [h1]; simp [← Multiset.coe_add]
    refine ⟨nb', nc', by omega, by omega, bw', bc', wTouch', cTouch', adj', eb', ec',
      by simp [hnb'_eq]; omega, by simp [hnc'_eq]; omega, hwt', hct', ?_, ?_, ?_, ?_, ?_, hpos', ?_⟩
    · intro i
      rw [hbw'_pt i]
      split_ifs with h1 h2
      · have := hbw1_sum ⟨i.val, h1⟩
        have heq : (⟨i.val, h1⟩ : Fin (nb + 1)) = (⟨i.val, h2⟩ : Fin nb).castSucc := rfl
        rw [heq, Fin.snoc_castSucc] at this; exact this
      · have hlast : (⟨i.val, h1⟩ : Fin (nb + 1)) = Fin.last nb := by ext; simp; omega
        have := hbw1_sum ⟨i.val, h1⟩; rw [hlast, Fin.snoc_last] at this
        have h0 : i.val - nb = 0 := by omega
        simp only [h0, List.getElem_cons_zero]
        rw [hlast]; exact this
      · omega
      · have hsucc : i.val - nb = (i.val - (nb + 1)) + 1 := by omega
        simp [hsucc]
    · rw [hbw'_ms]
      change (List.ofFn (fun i : Fin (nb + 1) => bw1 i + eb1 i) : Multiset ℕ) + _ = _
      rw [show (fun i : Fin (nb + 1) => bw1 i + eb1 i) =
            Fin.snoc (α := fun _ => ℕ) (fun i0 => bw i0 + eb i0) (bit.deg + bit.dbw) from funext hbw1_sum,
          hofFn_snoc]
      simp only [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    · rw [hbc'_ms]
      change (List.ofFn (fun j : Fin (nc + 1) => bc1 j + ec1 j) : Multiset ℕ) + _ = _
      rw [show (fun j : Fin (nc + 1) => bc1 j + ec1 j) =
            Fin.snoc (α := fun _ => ℕ) (fun j0 => bc j0 + ec j0) (cit.deg + cit.dbc) from funext hbc1_sum,
          hofFn_snoc]
      simp only [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    · rw [heb'_sum, heb1_sum]; simp only [List.map_cons, List.sum_cons]; omega
    · rw [hec'_sum, hec1_sum]; simp only [List.map_cons, List.sum_cons]; omega
    · have hs_eq : ((((s + dg) + s5OpsDS bit.ops) + s5OpsDS cit.ops) + (rest.map (fun t => t.2.2)).sum +
          (rest.map (fun t => t.1.ds)).sum + (rest.map (fun t => t.2.1.ds)).sum) =
          s + (((bit, cit, dg) :: rest).map (fun t => t.2.2)).sum +
            (((bit, cit, dg) :: rest).map (fun t => t.1.ds)).sum +
            (((bit, cit, dg) :: rest).map (fun t => t.2.1.ds)).sum := by
        simp only [List.map_cons, List.sum_cons]; dsimp only [S5Item.ds]; omega
      have hb_eq : (((b_ext + s5OpsBExt bit.ops) + s5OpsBExt cit.ops) + (rest.map (fun t => t.1.bExt)).sum +
          (rest.map (fun t => t.2.1.bExt)).sum) =
          b_ext + (((bit, cit, dg) :: rest).map (fun t => t.1.bExt)).sum +
            (((bit, cit, dg) :: rest).map (fun t => t.2.1.bExt)).sum := by
        simp only [List.map_cons, List.sum_cons]; dsimp only [S5Item.bExt]; abel
      have hc_eq : (((c_ext + s5OpsCExt bit.ops) + s5OpsCExt cit.ops) + (rest.map (fun t => t.1.cExt)).sum +
          (rest.map (fun t => t.2.1.cExt)).sum) =
          c_ext + (((bit, cit, dg) :: rest).map (fun t => t.1.cExt)).sum +
            (((bit, cit, dg) :: rest).map (fun t => t.2.1.cExt)).sum := by
        simp only [List.map_cons, List.sum_cons]; dsimp only [S5Item.cExt]; abel
      rw [hs_eq, hb_eq, hc_eq] at hst'
      refine facesState_congr ?_ hF_fin rfl rfl (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') hst'
      simp only [List.length_cons, List.map_cons, List.sum_cons]; dsimp only [S5Item.dAdd]; omega

private lemma s5_coe_ofFn_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f : Multiset ℕ) = ∑ i : Fin n, ({f i} : Multiset ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih]
    simp [← Multiset.cons_coe, Multiset.singleton_add]

private lemma s5_coe_map_eq_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f : Multiset ℕ) = ∑ i : Fin L.length, ({f L[i.val]} : Multiset ℕ) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (a :: rest).length => ({f (a :: rest)[i.val]} : Multiset ℕ))).symm

private lemma s5_list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β]
    (L : List α) (f : α → β) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.val] := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (a :: rest).length => f (a :: rest)[i.val])).symm

private lemma s5_fin_sum_split {α : Type*} [AddCommMonoid α] {n k : ℕ} (hk : k ≤ n)
    (g : Fin n → α) :
    (∑ i : Fin k, g ⟨i.val, by omega⟩) + (∑ j : Fin (n - k), g ⟨k + j.val, by omega⟩) =
      ∑ i : Fin n, g i := by
  have h1 : (∑ i : Fin k, g ⟨i.val, by omega⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), g i := by
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i₁ _ i₂ _ h; ext; exact congrArg (fun x : Fin n => x.val) h
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have h2 : (∑ j : Fin (n - k), g ⟨k + j.val, by omega⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), g i := by
    refine Finset.sum_bij (fun j _ => ⟨k + j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ h; ext; have := congrArg (fun x : Fin n => x.val) h; simp at this; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      refine ⟨⟨i.val - k, by omega⟩, Finset.mem_univ _, ?_⟩; ext; simp; omega
    · intro _ _; rfl
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not]

private lemma s5_3A_exists_perm {M M₀ d_start d_end eb0 : ℕ}
    (hM0_ge4 : 4 ≤ M₀) (hM0M : M₀ ≤ M)
    (j_start j_end : Fin (M - 1)) (eb_int : List ℕ) (hebl : eb_int.length = M - 1)
    (heb_pos : 1 ≤ eb0 + eb_int.sum)
    (hjs_ne_je : 0 < d_start → 0 < d_end → j_start ≠ j_end) :
    ∃ σ : Equiv.Perm (Fin (M - 1)),
      (0 < d_start → σ ⟨0, by omega⟩ = j_start) ∧
      (0 < d_end → σ ⟨M₀ - 2, by omega⟩ = j_end) ∧
      (1 ≤ eb0 ∨ ∃ u : Fin (M₀ - 1), 1 ≤ eb_int[(σ ⟨u.val, by omega⟩).val]'(by omega)) := by
  let i0_t : Fin (M - 1) := ⟨0, by omega⟩
  let i1_t : Fin (M - 1) := ⟨1, by omega⟩
  let i2_t : Fin (M - 1) := ⟨M₀ - 2, by omega⟩
  have hi_ne02 : i0_t ≠ i2_t := by intro h; have := congrArg Fin.val h; simp [i0_t, i2_t] at this; omega
  have hi_ne10 : i1_t ≠ i0_t := by intro h; have := congrArg Fin.val h; simp [i1_t, i0_t] at this
  have hi_ne12 : i1_t ≠ i2_t := by intro h; have := congrArg Fin.val h; simp [i1_t, i2_t] at this; omega
  have hhas_eb : 1 ≤ eb0 ∨ ∃ k : Fin (M - 1), 1 ≤ eb_int[k.val]'(by omega) := by
    by_cases h0 : 1 ≤ eb0
    · exact Or.inl h0
    · right
      by_contra hno; push Not at hno
      have hzero : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have := hno ⟨i, by omega⟩; simp at this; omega)
      omega
  let σ₁ : Equiv.Perm (Fin (M - 1)) := if 0 < d_start then Equiv.swap i0_t j_start else 1
  have hσ1_0 : 0 < d_start → σ₁ i0_t = j_start := fun h => by simp [σ₁, h]
  let j_e1 : Fin (M - 1) := σ₁.symm j_end
  let σ₂ : Equiv.Perm (Fin (M - 1)) := if 0 < d_end then σ₁ * Equiv.swap i2_t j_e1 else σ₁
  have hσ2_0 : 0 < d_start → σ₂ i0_t = j_start := fun hs => by
    by_cases he : 0 < d_end
    · have hne1 : i0_t ≠ j_e1 := by
        intro heq
        have : σ₁ i0_t = j_end := by rw [heq]; exact σ₁.apply_symm_apply j_end
        exact hjs_ne_je hs he ((hσ1_0 hs).symm.trans this)
      simp only [σ₂, if_pos he, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi_ne02 hne1]
      exact hσ1_0 hs
    · simp only [σ₂, if_neg he]; exact hσ1_0 hs
  have hσ2_2 : 0 < d_end → σ₂ i2_t = j_end := fun he => by
    simp only [σ₂, if_pos he, Equiv.Perm.mul_apply, Equiv.swap_apply_left, j_e1, Equiv.apply_symm_apply]
  rcases hhas_eb with h0 | ⟨k_eb, hk_eb⟩
  · exact ⟨σ₂, hσ2_0, hσ2_2, Or.inl h0⟩
  · let u_eb : Fin (M - 1) := σ₂.symm k_eb
    by_cases hu : u_eb.val < M₀ - 1
    · refine ⟨σ₂, hσ2_0, hσ2_2, Or.inr ⟨⟨u_eb.val, hu⟩, ?_⟩⟩
      have hval : (σ₂ ⟨u_eb.val, by omega⟩).val = k_eb.val :=
        congrArg Fin.val (by simp [u_eb])
      simp only [hval]; exact hk_eb
    · refine ⟨σ₂ * Equiv.swap i1_t u_eb, ?_, ?_, Or.inr ⟨⟨1, by omega⟩, ?_⟩⟩
      · intro hs
        have hne_u : i0_t ≠ u_eb := by intro h; have := congrArg Fin.val h; simp [i0_t] at this; omega
        rw [Equiv.Perm.mul_apply]
        have h0 : (⟨0, by omega⟩ : Fin (M - 1)) = i0_t := rfl
        rw [h0, Equiv.swap_apply_of_ne_of_ne hi_ne10.symm hne_u]
        exact hσ2_0 hs
      · intro he
        have hne_u : i2_t ≠ u_eb := by intro h; have := congrArg Fin.val h; simp [i2_t] at this; omega
        rw [Equiv.Perm.mul_apply]
        have h2 : (⟨M₀ - 2, by omega⟩ : Fin (M - 1)) = i2_t := rfl
        rw [h2, Equiv.swap_apply_of_ne_of_ne hi_ne12.symm hne_u]
        exact hσ2_2 he
      · have hval : ((σ₂ * Equiv.swap i1_t u_eb) ⟨1, by omega⟩).val = k_eb.val := by
          have h1 : (σ₂ * Equiv.swap i1_t u_eb) i1_t = k_eb := by
            simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, u_eb, Equiv.apply_symm_apply]
          exact congrArg Fin.val h1
        simp only [hval]; exact hk_eb

private def s5_3A_dg_mat {M₀ : ℕ} (d_00 d_start d_end : ℕ) (d_fn : Fin (M₀ - 1) → ℕ)
    (i j : Fin M₀) : ℕ :=
  if i.val = 0 ∧ j.val = 0 then d_00
  else if i.val = 0 ∧ j.val = 1 then d_start
  else if i.val = M₀ - 1 ∧ j.val = 0 then d_end
  else if hi : 1 ≤ i.val ∧ i = j then d_fn ⟨i.val - 1, by omega⟩
  else 0

private lemma s5_3A_dg_row {M₀ : ℕ} (hM0 : 4 ≤ M₀) (d_00 d_start d_end : ℕ)
    (d_fn : Fin (M₀ - 1) → ℕ) (i : Fin M₀) :
    (∑ j : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn i j) =
      if i.val = 0 then d_00 + d_start
      else if i.val = M₀ - 1 then d_end + d_fn ⟨i.val - 1, by omega⟩
      else d_fn ⟨i.val - 1, by omega⟩ := by
  by_cases hi0 : i.val = 0
  · let j0 : Fin M₀ := ⟨0, by omega⟩
    let j1 : Fin M₀ := ⟨1, by omega⟩
    have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    rw [← Finset.sum_subset (Finset.subset_univ ({j0, j1} : Finset (Fin M₀)))]
    · rw [Finset.sum_pair hne]; simp [s5_3A_dg_mat, hi0, j0, j1]
    · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp [s5_3A_dg_mat, hi0, hj0, hj1]
  · by_cases hiM : i.val = M₀ - 1
    · let j0 : Fin M₀ := ⟨0, by omega⟩
      have hne : j0 ≠ i := by intro h; have := congrArg Fin.val h; simp [j0] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({j0, i} : Finset (Fin M₀)))]
      · rw [Finset.sum_pair hne]
        have hM1_ne0 : M₀ - 1 ≠ 0 := by omega
        have hM1_ge1 : 1 ≤ M₀ - 1 := by omega
        simp [s5_3A_dg_mat, hiM, j0, hM1_ne0, hM1_ge1]
      · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        simp [s5_3A_dg_mat, hi0, hj0, Ne.symm hj.2]
    · rw [Finset.sum_eq_single i]
      · have hi1 : 1 ≤ i.val := by omega
        simp [s5_3A_dg_mat, hi0, hiM, hi1]
      · intro j _ hji; simp [s5_3A_dg_mat, hi0, hiM, Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ _)).elim

private lemma s5_3A_dg_col {M₀ : ℕ} (hM0 : 4 ≤ M₀) (d_00 d_start d_end : ℕ)
    (d_fn : Fin (M₀ - 1) → ℕ) (j : Fin M₀) :
    (∑ i : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn i j) =
      if j.val = 0 then d_00 + d_end
      else if j.val = 1 then d_start + d_fn ⟨j.val - 1, by omega⟩
      else d_fn ⟨j.val - 1, by omega⟩ := by
  by_cases hj0 : j.val = 0
  · let i0 : Fin M₀ := ⟨0, by omega⟩
    let iM : Fin M₀ := ⟨M₀ - 1, by omega⟩
    have hne : i0 ≠ iM := by intro h; have := congrArg Fin.val h; simp [i0, iM] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({i0, iM} : Finset (Fin M₀)))]
    · rw [Finset.sum_pair hne]; simp [s5_3A_dg_mat, hj0, i0, iM]; omega
    · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
      have hiM : i.val ≠ M₀ - 1 := fun h => hi.2 (Fin.ext h)
      have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
      simp [s5_3A_dg_mat, hj0, hi0, hiM, hij]
  · by_cases hj1 : j.val = 1
    · let i0 : Fin M₀ := ⟨0, by omega⟩
      have hne : i0 ≠ j := by intro h; have := congrArg Fin.val h; simp [i0] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, j} : Finset (Fin M₀)))]
      · rw [Finset.sum_pair hne]
        simp [s5_3A_dg_mat, hj1, i0]
      · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hi0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        simp [s5_3A_dg_mat, hj0, hi0, hi.2]
    · rw [Finset.sum_eq_single j]
      · have hj1' : 1 ≤ j.val := by omega
        simp [s5_3A_dg_mat, hj0, hj1, hj1']
      · intro i _ hij; simp [s5_3A_dg_mat, hj0, hj1, hij]
      · intro h; exact (h (Finset.mem_univ _)).elim

private lemma s5_3A_dg_tot {M₀ : ℕ} (hM0 : 4 ≤ M₀) (d_00 d_start d_end : ℕ)
    (d_fn : Fin (M₀ - 1) → ℕ) :
    (∑ i : Fin M₀, ∑ j : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn i j) =
      d_00 + d_start + d_end + ∑ u : Fin (M₀ - 1), d_fn u := by
  have hM0_succ : M₀ = (M₀ - 1) + 1 := by omega
  rw [← Fin.sum_congr' (fun i => ∑ j, s5_3A_dg_mat d_00 d_start d_end d_fn i j) hM0_succ.symm,
    Fin.sum_univ_succ]
  have h0 : ∑ j : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn (Fin.cast hM0_succ.symm 0) j =
      d_00 + d_start := by
    rw [s5_3A_dg_row hM0]; simp
  rw [h0]
  let ulast : Fin (M₀ - 1) := ⟨M₀ - 2, by omega⟩
  have hrest : (∑ u : Fin (M₀ - 1), ∑ j : Fin M₀,
      s5_3A_dg_mat d_00 d_start d_end d_fn (Fin.cast hM0_succ.symm u.succ) j) =
      d_end + ∑ u : Fin (M₀ - 1), d_fn u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ulast),
      ← Finset.add_sum_erase Finset.univ d_fn (Finset.mem_univ ulast)]
    have hl : ∑ j : Fin M₀, s5_3A_dg_mat d_00 d_start d_end d_fn (Fin.cast hM0_succ.symm ulast.succ) j =
        d_end + d_fn ulast := by
      have h1 : M₀ - 2 + 1 = M₀ - 1 := by omega
      have hne0 : M₀ - 1 ≠ 0 := by omega
      have hsub : M₀ - 1 - 1 = M₀ - 2 := by omega
      rw [s5_3A_dg_row hM0]; simp [ulast, h1, hne0, hsub]
    have hoth : ∑ u ∈ Finset.univ.erase ulast, ∑ j : Fin M₀,
        s5_3A_dg_mat d_00 d_start d_end d_fn (Fin.cast hM0_succ.symm u.succ) j =
        ∑ u ∈ Finset.univ.erase ulast, d_fn u := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hne : u ≠ ulast := (Finset.mem_erase.mp hu).1
      have hlt : u.val ≠ M₀ - 2 := fun h => hne (Fin.ext h)
      have hneM : u.val + 1 ≠ M₀ - 1 := by omega
      rw [s5_3A_dg_row hM0]; simp [hneM]
    rw [hl, hoth]; omega
  rw [hrest]; omega

private lemma s5_recomb_items {α : Type*} [AddCommMonoid α] {M M₀ : ℕ}
    (hM0 : 1 ≤ M₀) (hM0M : M₀ ≤ M) (L : List S5Item) (hL : L.length = M)
    (σ : Equiv.Perm (Fin (M - 1))) (f : S5Item → α) :
    (∑ i : Fin M₀, f (if hi : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) +
    (∑ k : Fin (M - M₀), f (L[(σ ⟨M₀ - 1 + k.val, by omega⟩).val + 1]'(by omega))) =
    (L.map f).sum := by
  have hM0_s : M₀ = (M₀ - 1) + 1 := by omega
  have hLM : (M - 1) + 1 = L.length := by omega
  have h1 : (∑ i : Fin M₀, f (if hi : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) =
      f (L[0]'(by omega)) + ∑ u : Fin (M₀ - 1), f (L[(σ ⟨u.val, by omega⟩).val + 1]'(by omega)) := by
    rw [← Fin.sum_congr' _ hM0_s.symm, Fin.sum_univ_succ]
    congr 1
  have h3 : (L.map f).sum =
      f (L[0]'(by omega)) + ∑ u : Fin (M - 1), f (L[u.val + 1]'(by omega)) := by
    rw [s5_list_map_sum_eq_fin_sum, ← Fin.sum_congr' _ hLM, Fin.sum_univ_succ]
    simp only [Fin.val_cast, Fin.val_zero, Fin.val_succ]
  have hsp := s5_fin_sum_split (n := M - 1) (k := M₀ - 1) (by omega)
    (fun u : Fin (M - 1) => f (L[(σ u).val + 1]'(by omega)))
  have hperm : (∑ u : Fin (M - 1), f (L[(σ u).val + 1]'(by omega))) =
      ∑ u : Fin (M - 1), f (L[u.val + 1]'(by omega)) :=
    Equiv.sum_comp σ (fun u : Fin (M - 1) => f (L[u.val + 1]'(by omega)))
  have hnm : (M - 1) - (M₀ - 1) = M - M₀ := by omega
  rw [h1, h3, add_assoc, ← hperm, ← hsp]
  congr 1; congr 1
  exact Fintype.sum_equiv (finCongr hnm.symm) _ _ (fun _ => rfl)

private lemma s5_recomb_nat {M M₀ : ℕ} (hM0 : 1 ≤ M₀) (hM0M : M₀ ≤ M)
    (L : List ℕ) (hL : L.length = M - 1) (σ : Equiv.Perm (Fin (M - 1))) :
    (∑ u : Fin (M₀ - 1), L[(σ ⟨u.val, by omega⟩).val]'(by omega)) +
    (∑ k : Fin (M - M₀), L[(σ ⟨M₀ - 1 + k.val, by omega⟩).val]'(by omega)) = L.sum := by
  have hsp := s5_fin_sum_split (n := M - 1) (k := M₀ - 1) (by omega)
    (fun u : Fin (M - 1) => L[(σ u).val]'(by omega))
  have hperm : (∑ u : Fin (M - 1), L[(σ u).val]'(by omega)) =
      ∑ u : Fin (M - 1), L[u.val]'(by omega) :=
    Equiv.sum_comp σ (fun u : Fin (M - 1) => L[u.val]'(by omega))
  have hLsum : L.sum = ∑ u : Fin (M - 1), L[u.val]'(by omega) := by
    have h1 := s5_list_map_sum_eq_fin_sum L id
    simp only [List.map_id, id_eq] at h1
    rw [h1]; exact Fintype.sum_equiv (finCongr hL) _ _ (fun _ => rfl)
  have hnm : (M - 1) - (M₀ - 1) = M - M₀ := by omega
  rw [hLsum, ← hperm, ← hsp]
  congr 1
  exact Fintype.sum_equiv (finCongr hnm.symm) _ _ (fun _ => rfl)

private lemma s5_items_dAdd_eq (side : Bool) :
    ∀ (L : List S5Item), (∀ it ∈ L, it.valid side) →
      (L.map S5Item.dAdd).sum = s5ItemsDF L + s5ItemsDS L
  | [], _ => by simp [s5ItemsDF, s5ItemsDS]
  | a :: rest, hL => by
    have h0 : a.dF + a.ds = a.dAdd :=
      (s5Op_dF_add_ds_and_list (s5OpsNodes a.ops)).2 side _ le_rfl (hL a (by simp)).2
    have hr := s5_items_dAdd_eq side rest (fun it hit => hL it (by simp [hit]))
    simp only [s5ItemsDF, s5ItemsDS, List.map_cons, List.sum_cons] at hr ⊢; omega

private def s5CoreItem {M M₀ : ℕ} (hM0 : 1 ≤ M₀) (hM0M : M₀ ≤ M) (L : List S5Item)
    (hL : L.length = M) (σ : Equiv.Perm (Fin (M - 1))) (i : Fin M₀) : S5Item :=
  if hi : i.val = 0 then L[0]'(by omega)
  else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega)

private def s5CoreNat {M M₀ : ℕ} (hM0M : M₀ ≤ M) (e0 : ℕ) (L : List ℕ)
    (hL : L.length = M - 1) (σ : Equiv.Perm (Fin (M - 1))) (i : Fin M₀) : ℕ :=
  if hi : i.val = 0 then e0
  else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)

private lemma s5_3A_build_Lout {M M₀ d_00 d_start d_end sr : ℕ}
    (eb0 ec0 : ℕ)
    (hM0_ge4 : 4 ≤ M₀) (hM0M : M₀ ≤ M)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (j_start j_end : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hsr_sum : d_00 + d_start + d_end + d_int.sum = sr)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (σ : Equiv.Perm (Fin (M - 1)))
    (hσ_s : 0 < d_start → σ ⟨0, by omega⟩ = j_start)
    (hσ_e : 0 < d_end → σ ⟨M₀ - 2, by omega⟩ = j_end) :
    ∃ L_out : List (S5Item × S5Item × ℕ),
      L_out.length = M - M₀ ∧
      (∀ x ∈ L_out,
        x.1.valid true ∧ x.2.1.valid false ∧ x.2.2 + 2 ≤ x.1.deg ∧ x.2.2 + 2 ≤ x.2.1.deg) ∧
      (∀ {α : Type} [AddCommMonoid α] (f : S5Item → α),
        (∑ i : Fin M₀, f (s5CoreItem (by omega) hM0M b_cur hblen σ i)) +
          (L_out.map (fun x => f x.1)).sum = (b_cur.map f).sum) ∧
      (∀ {α : Type} [AddCommMonoid α] (f : S5Item → α),
        (∑ j : Fin M₀, f (s5CoreItem (by omega) hM0M c_in hclen σ j)) +
          (L_out.map (fun x => f x.2.1)).sum = (c_in.map f).sum) ∧
      (∑ i : Fin M₀, s5CoreNat hM0M eb0 eb_int hebl σ i) +
        (L_out.map (fun x => x.1.deg - 2 - x.2.2)).sum = eb0 + eb_int.sum ∧
      (∑ j : Fin M₀, s5CoreNat hM0M ec0 ec_int hecl σ j) +
        (L_out.map (fun x => x.2.1.deg - 2 - x.2.2)).sum = ec0 + ec_int.sum ∧
      (d_00 + d_start + d_end + ∑ u : Fin (M₀ - 1), d_int[(σ ⟨u.val, by omega⟩).val]'(by omega)) +
        (L_out.map (fun x => x.2.2)).sum = sr := by
  let L_out : List (S5Item × S5Item × ℕ) := List.ofFn (fun k : Fin (M - M₀) =>
    let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
    (b_cur[(σ u).val + 1]'(by omega), c_in[(σ u).val + 1]'(by omega), d_int[(σ u).val]'(by omega)))
  have hLlen : L_out.length = M - M₀ := by simp [L_out]
  have hL_val : ∀ x ∈ L_out,
      x.1.valid true ∧ x.2.1.valid false ∧ x.2.2 + 2 ≤ x.1.deg ∧ x.2.2 + 2 ≤ x.2.1.deg := by
    intro x hx; rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
    let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
    have hpt_u := hpt (σ u).val (σ u).isLt
    dsimp only [u] at hpt_u
    exact ⟨hb_all _ (List.getElem_mem _), hc_all _ (List.getElem_mem _),
      by dsimp only; clear * - hpt_u; omega, by dsimp only; clear * - hpt_u; omega⟩
  have hL_eb : ∀ k : Fin (M - M₀),
      let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
      (b_cur[(σ u).val + 1]'(by omega)).deg - 2 - d_int[(σ u).val]'(by omega) =
        eb_int[(σ u).val]'(by omega) := fun k => by
    let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
    have hpt_u := (hpt (σ u).val (σ u).isLt).1
    have hu_ne : u ≠ ⟨M₀ - 2, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [u] at this; omega
    have hde_if : (if (σ u).val = j_end.val then d_end else 0) = 0 := by
      by_cases hde0 : d_end = 0
      · simp [hde0]
      · have h1 := hσ_e (by omega)
        have hne : (σ u).val ≠ j_end.val := fun heq => hu_ne (σ.injective ((Fin.ext heq).trans h1.symm))
        simp [hne]
    rw [hde_if] at hpt_u; dsimp only [u] at hpt_u; clear * - hpt_u; omega
  have hL_ec : ∀ k : Fin (M - M₀),
      let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
      (c_in[(σ u).val + 1]'(by omega)).deg - 2 - d_int[(σ u).val]'(by omega) =
        ec_int[(σ u).val]'(by omega) := fun k => by
    let u : Fin (M - 1) := ⟨M₀ - 1 + k.val, by omega⟩
    have hpt_u := (hpt (σ u).val (σ u).isLt).2
    have hu_ne : u ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [u] at this; omega
    have hds_if : (if (σ u).val = j_start.val then d_start else 0) = 0 := by
      by_cases hds0 : d_start = 0
      · simp [hds0]
      · have h1 := hσ_s (by omega)
        have hne : (σ u).val ≠ j_start.val := fun heq => hu_ne (σ.injective ((Fin.ext heq).trans h1.symm))
        simp [hne]
    rw [hds_if] at hpt_u; dsimp only [u] at hpt_u; clear * - hpt_u; omega
  have hM0_s : M₀ = (M₀ - 1) + 1 := by omega
  refine ⟨L_out, hLlen, hL_val, ?_, ?_, ?_, ?_, ?_⟩
  · intro α _ f
    have h2 : (L_out.map (fun x => f x.1)).sum =
        ∑ k : Fin (M - M₀), f (b_cur[(σ ⟨M₀ - 1 + k.val, by omega⟩).val + 1]'(by omega)) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simp [L_out])
    rw [h2]; exact s5_recomb_items (by omega) hM0M b_cur hblen σ f
  · intro α _ f
    have h2 : (L_out.map (fun x => f x.2.1)).sum =
        ∑ k : Fin (M - M₀), f (c_in[(σ ⟨M₀ - 1 + k.val, by omega⟩).val + 1]'(by omega)) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simp [L_out])
    rw [h2]; exact s5_recomb_items (by omega) hM0M c_in hclen σ f
  · have h1 : (∑ i : Fin M₀, s5CoreNat hM0M eb0 eb_int hebl σ i) =
        eb0 + ∑ u : Fin (M₀ - 1), eb_int[(σ ⟨u.val, by omega⟩).val]'(by omega) := by
      rw [← Fin.sum_congr' _ hM0_s.symm, Fin.sum_univ_succ]
      congr 1
    have h2 : (L_out.map (fun x => x.1.deg - 2 - x.2.2)).sum =
        ∑ k : Fin (M - M₀), eb_int[(σ ⟨M₀ - 1 + k.val, by omega⟩).val]'(by omega) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simpa [L_out] using hL_eb (finCongr hLlen k))
    rw [h1, h2, add_assoc, s5_recomb_nat (by omega) hM0M eb_int hebl σ]
  · have h1 : (∑ j : Fin M₀, s5CoreNat hM0M ec0 ec_int hecl σ j) =
        ec0 + ∑ u : Fin (M₀ - 1), ec_int[(σ ⟨u.val, by omega⟩).val]'(by omega) := by
      rw [← Fin.sum_congr' _ hM0_s.symm, Fin.sum_univ_succ]
      congr 1
    have h2 : (L_out.map (fun x => x.2.1.deg - 2 - x.2.2)).sum =
        ∑ k : Fin (M - M₀), ec_int[(σ ⟨M₀ - 1 + k.val, by omega⟩).val]'(by omega) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simpa [L_out] using hL_ec (finCongr hLlen k))
    rw [h1, h2, add_assoc, s5_recomb_nat (by omega) hM0M ec_int hecl σ]
  · have h2 : (L_out.map (fun x => x.2.2)).sum =
        ∑ k : Fin (M - M₀), d_int[(σ ⟨M₀ - 1 + k.val, by omega⟩).val]'(by omega) := by
      rw [s5_list_map_sum_eq_fin_sum]
      exact Fintype.sum_equiv (finCongr hLlen) _ _ (fun k => by simp [L_out])
    rw [h2, add_assoc, s5_recomb_nat (by omega) hM0M d_int hdil σ]; exact hsr_sum

private lemma s5_3A_core_finish {d M M₀ p q t sr b₁ c₁ d_core s_core d_dg_core : ℕ}
    (hM0M : M₀ ≤ M) (hM0_def : M₀ = p + q - 1) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hco_pos : ∀ y ∈ co, 2 ≤ y)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ + co.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (b_core c_core : Fin M₀ → S5Item)
    (L_out : List (S5Item × S5Item × ℕ)) (hLlen : L_out.length = M - M₀)
    (hL_val : ∀ x ∈ L_out,
      x.1.valid true ∧ x.2.1.valid false ∧ x.2.2 + 2 ≤ x.1.deg ∧ x.2.2 + 2 ≤ x.2.1.deg)
    (hrecomb_b : ∀ {α : Type} [AddCommMonoid α] (f : S5Item → α),
      (∑ i : Fin M₀, f (b_core i)) + (L_out.map (fun x => f x.1)).sum = (b_cur.map f).sum)
    (hrecomb_c : ∀ {α : Type} [AddCommMonoid α] (f : S5Item → α),
      (∑ j : Fin M₀, f (c_core j)) + (L_out.map (fun x => f x.2.1)).sum = (c_in.map f).sum)
    {bw0 bc0 : Fin M₀ → ℕ} {wTouch0 cTouch0 : Fin M₀ → Fin 3 → Prop}
    {adj0 : Fin M₀ → Fin M₀ → Prop} {b_ext0 c_ext0 : Multiset ℕ} {F0 : Fin 3 → ℕ}
    (eb_core ec_core : Fin M₀ → ℕ)
    (heb_all : (∑ i : Fin M₀, eb_core i) +
      (L_out.map (fun x => x.1.deg - 2 - x.2.2)).sum = co.length + c₁)
    (hec_all : (∑ j : Fin M₀, ec_core j) +
      (L_out.map (fun x => x.2.1.deg - 2 - x.2.2)).sum + co.sum = co.length + b₁)
    (hdg_all : d_dg_core + (L_out.map (fun x => x.2.2)).sum = sr)
    (i_seed : Fin M₀) (hi_seed : 1 ≤ eb_core i_seed)
    (h3 : HasFacesState 3 d_core s_core M₀ M₀ F0 bw0 bc0 wTouch0 cTouch0 adj0 b_ext0 c_ext0)
    (hwt0 : ∀ i : Fin M₀, wTouch0 i 0) (hct0 : ∀ j : Fin M₀, cTouch0 j 0)
    (hd_core_eq : d_core = 2 * M₀ + 1 + d_dg_core +
      (∑ i : Fin M₀, (b_core i).dAdd) + (∑ j : Fin M₀, (c_core j).dAdd))
    (hs_core_eq : s_core = d_dg_core +
      (∑ i : Fin M₀, (b_core i).ds) + (∑ j : Fin M₀, (c_core j).ds))
    (hF0_0 : F0 0 = M₀ + (∑ i : Fin M₀, (b_core i).dF) + (∑ j : Fin M₀, (c_core j).dF))
    (hF0_1 : F0 1 = p) (hF0_2 : F0 2 = q)
    (hbw_core : ∀ i : Fin M₀, bw0 i + eb_core i = (b_core i).deg + (b_core i).dbw)
    (hbc_core : ∀ j : Fin M₀, bc0 j + ec_core j = (c_core j).deg + (c_core j).dbc)
    (hbext0 : b_ext0 = (∑ i : Fin M₀, (b_core i).bExt) + (∑ j : Fin M₀, (c_core j).bExt))
    (hcext0 : c_ext0 = (∑ i : Fin M₀, (b_core i).cExt) + (∑ j : Fin M₀, (c_core j).cExt)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases facesState_3A_pair_chain L_out eb_core ec_core i_seed h3 hwt0 hct0 hi_seed hL_val with
    ⟨nb1, nc1, _, _, bw1, bc1, wTouch1, cTouch1, adj1, eb1, ec1,
     _, _, hwt1, hct1, _, hbw1_ms, hbc1_ms, heb1_sum, hec1_sum, hpos1, hst1⟩
  have heb1_tot : (∑ i : Fin nb1, eb1 i) = co.length + c₁ := heb1_sum.trans heb_all
  have hec1_tot : (∑ j : Fin nc1, ec1 j) + co.sum = co.length + b₁ := by
    rw [hec1_sum]; exact hec_all
  have hdf_b := hrecomb_b S5Item.dF
  have hdf_c := hrecomb_c S5Item.dF
  have hds_b := hrecomb_b S5Item.ds
  have hds_c := hrecomb_c S5Item.ds
  have hdadd_b : (∑ i : Fin M₀, (b_core i).dAdd) +
      (L_out.map (fun x => x.1.dAdd)).sum = s5ItemsDF b_cur + s5ItemsDS b_cur :=
    (hrecomb_b S5Item.dAdd).trans (s5_items_dAdd_eq true b_cur hb_all)
  have hdadd_c : (∑ j : Fin M₀, (c_core j).dAdd) +
      (L_out.map (fun x => x.2.1.dAdd)).sum = s5ItemsDF c_in + s5ItemsDS c_in :=
    (hrecomb_c S5Item.dAdd).trans (s5_items_dAdd_eq false c_in hc_all)
  let m := b₁ + c₁ + co.length
  let B_in : Multiset ℕ := Multiset.replicate b₁ 1
  let C_in : Multiset ℕ := (co : Multiset ℕ) + Multiset.replicate c₁ 1
  have hB_card : B_in.card + C_in.card = m := by
    simp only [B_in, C_in, Multiset.card_add, Multiset.card_replicate, Multiset.coe_card, m]
    clear * - ; omega
  have hB_sum : (∑ i : Fin nb1, eb1 i) + B_in.sum = m := by
    simp only [B_in, Multiset.sum_replicate, smul_eq_mul, mul_one, m]
    clear * - heb1_tot; omega
  have hC_sum : (∑ j : Fin nc1, ec1 j) + C_in.sum = m := by
    simp only [C_in, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate,
      smul_eq_mul, mul_one, m]
    clear * - hec1_tot; omega
  rcases facesState_grow_forest_face m (0 : Fin 3) eb1 ec1 B_in C_in hst1
    (fun i _ => hwt1 i) (fun j _ => hct1 j) hB_card
    (fun x hx => by simp only [B_in, Multiset.mem_replicate] at hx; clear * - hx; omega)
    (fun y hy => by
      simp only [C_in, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_replicate] at hy
      rcases hy with h | ⟨_, rfl⟩
      · have := hco_pos y h; clear * - this; omega
      · exact Nat.zero_lt_one)
    hB_sum hC_sum (fun _ => by clear * - hpos1; omega) with
    ⟨nb2, nc2, _, _, bw2, bc2, _, _, _, _, _, hbw2_ms, hbc2_ms, _, _, _, _, _, hst2⟩
  rcases facesState_to_realizable hst2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdtot : (d_core + 2 * L_out.length + (L_out.map (fun x => x.2.2)).sum +
      (L_out.map (fun x => x.1.dAdd)).sum + (L_out.map (fun x => x.2.1.dAdd)).sum) + m = d := by
    rw [hd_core_eq]; dsimp only [m]
    clear * - hd hsum_f hdg_all hdadd_b hdadd_c hLlen hM0M hM0_def hp2 hq3; omega
  refine realizable_cast hdtot ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hF_fin : Function.update (Function.update F0 0
        (F0 0 + 2 * L_out.length + (L_out.map (fun x => x.1.dF)).sum +
          (L_out.map (fun x => x.2.1.dF)).sum))
        0 ((Function.update F0 0 (F0 0 + 2 * L_out.length + (L_out.map (fun x => x.1.dF)).sum +
          (L_out.map (fun x => x.2.1.dF)).sum)) 0 + m) = ![t, p, q] := by
      funext r; fin_cases r
      · simp only [Function.update_self, Matrix.cons_val_zero, Fin.zero_eta]
        rw [hF0_0]; dsimp only [m]; dsimp only [s5ItemsDF] at hsum_f
        clear * - hsum_f hdf_b hdf_c hLlen hM0M hM0_def hp2 hq3; omega
      · change Function.update (Function.update F0 0 _) 0 _ (1 : Fin 3) = p
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hF0_1]
      · change Function.update (Function.update F0 0 _) 0 _ (2 : Fin 3) = q
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hF0_2]
    have hs_tot : s_core + (L_out.map (fun x => x.2.2)).sum +
        (L_out.map (fun x => x.1.ds)).sum + (L_out.map (fun x => x.2.1.ds)).sum =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in := by
      rw [hs_core_eq]; dsimp only [s5ItemsDS]; clear * - hdg_all hds_b hds_c; omega
    rw [hF_fin, hs_tot]
    exact ofFn_three_add ![t, p, q] t p q _ rfl rfl rfl
  · rw [hfy, hbw2_ms, hbw1_ms]
    have hcore_ms : (List.ofFn (fun i : Fin M₀ => bw0 i + eb_core i) : Multiset ℕ) =
        ∑ i : Fin M₀, ({(b_core i).deg + (b_core i).dbw} : Multiset ℕ) := by
      rw [s5_coe_ofFn_eq_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [hbw_core i])
    have hout_ms : (L_out.map (fun x => x.1.deg + x.1.dbw) : Multiset ℕ) =
        (L_out.map (fun x => ({x.1.deg + x.1.dbw} : Multiset ℕ))).sum := by
      rw [s5_coe_map_eq_sum, s5_list_map_sum_eq_fin_sum]
    have hwm_eq : (∑ i : Fin M₀, ({(b_core i).deg + (b_core i).dbw} : Multiset ℕ)) +
        (L_out.map (fun x => ({x.1.deg + x.1.dbw} : Multiset ℕ))).sum = s5ItemsWMs b_cur := by
      have h1 := hrecomb_b (fun it => ({it.deg + it.dbw} : Multiset ℕ))
      rw [h1, s5_list_map_sum_eq_fin_sum, ← s5_coe_map_eq_sum b_cur (fun it => it.deg + it.dbw)]; rfl
    have hbext_b := hrecomb_b S5Item.bExt
    have hbext_c := hrecomb_c S5Item.bExt
    have hrearr : ∀ x1 x2 y1 y2 y3 y4 z : Multiset ℕ,
        ((x1 + x2) + z) + (((y1 + y2) + y3) + y4) = (x1 + x2) + (y1 + y3) + (y2 + y4) + z :=
      fun _ _ _ _ _ _ _ => by abel
    rw [hcore_ms, hout_ms, hbext0, hrearr, hwm_eq, hbext_b, hbext_c]; rfl
  · rw [hfz, hbc2_ms, hbc1_ms]
    have hcore_ms : (List.ofFn (fun j : Fin M₀ => bc0 j + ec_core j) : Multiset ℕ) =
        ∑ j : Fin M₀, ({(c_core j).deg + (c_core j).dbc} : Multiset ℕ) := by
      rw [s5_coe_ofFn_eq_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [hbc_core j])
    have hout_ms : (L_out.map (fun x => x.2.1.deg + x.2.1.dbc) : Multiset ℕ) =
        (L_out.map (fun x => ({x.2.1.deg + x.2.1.dbc} : Multiset ℕ))).sum := by
      rw [s5_coe_map_eq_sum, s5_list_map_sum_eq_fin_sum]
    have hcm_eq : (∑ j : Fin M₀, ({(c_core j).deg + (c_core j).dbc} : Multiset ℕ)) +
        (L_out.map (fun x => ({x.2.1.deg + x.2.1.dbc} : Multiset ℕ))).sum = s5ItemsCMs c_in := by
      have h1 := hrecomb_c (fun it => ({it.deg + it.dbc} : Multiset ℕ))
      rw [h1, s5_list_map_sum_eq_fin_sum, ← s5_coe_map_eq_sum c_in (fun it => it.deg + it.dbc)]; rfl
    have hcext_b := hrecomb_b S5Item.cExt
    have hcext_c := hrecomb_c S5Item.cExt
    have hrearr : ∀ x1 x2 y1 y2 y3 y4 z : Multiset ℕ,
        ((x1 + x2) + z) + (((y1 + y2) + y3) + y4) = (x1 + x2) + (y1 + y3) + (y2 + y4) + z :=
      fun _ _ _ _ _ _ _ => by abel
    rw [hcore_ms, hout_ms, hcext0, hrearr, hcm_eq, hcext_b, hcext_c]
    dsimp only [C_in]; rw [← add_assoc]; rfl

private lemma s5_3A_universal {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (h3A_M : p + q - 1 ≤ M) (h3A_t : p + q - 1 ≤ t)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hco_pos : ∀ y ∈ co, 2 ≤ y) (hseed_pos : 1 ≤ co.length + c₁)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ + co.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hsr : sr ≤ s5DcapAll b_cur c_in ∨ sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := h3A_t
  let M₀ := p + q - 1
  have hM0_ge4 : 4 ≤ M₀ := by clear * - hp2 hq3; omega
  rcases s5_diag_path_ends b_cur c_in sr (by clear * - hM3; omega) hblen hclen hbpw
    (fun it hit => (hb_all it hit).1) hb0 hcpw (fun it hit => (hc_all it hit).1) hc0 hsr with
    ⟨d_00, d_start, d_end, j_start, j_end, d_int, eb_int, ec_int, eb0, ec0,
     hdil, hebl, hecl, _, _, _, hsr_sum, hb0_eq, hc0_eq, hpt, hbsum, hcsum, hjs_ne_je, _⟩
  have heb_tot : eb0 + eb_int.sum = co.length + c₁ := by clear * - hbsum hsum1; omega
  have hec_tot : ec0 + ec_int.sum + co.sum = co.length + b₁ := by clear * - hcsum hsum1 hsum2; omega
  rcases s5_3A_exists_perm (eb0 := eb0) hM0_ge4 h3A_M j_start j_end eb_int hebl (by clear * - heb_tot hseed_pos; omega) hjs_ne_je with
    ⟨σ, hσ_s, hσ_e, hσ_eb⟩
  rcases s5_3A_build_Lout eb0 ec0 hM0_ge4 h3A_M b_cur c_in hblen hclen hb_all hc_all j_start j_end
    d_int eb_int ec_int hdil hebl hecl hsr_sum hpt σ hσ_s hσ_e with
    ⟨L_out, hLlen, hL_val, hrecomb_b, hrecomb_c, heb_recomb, hec_recomb, hdg_recomb⟩
  let b_core : Fin M₀ → S5Item := s5CoreItem (by clear * - hM0_ge4; omega) h3A_M b_cur hblen σ
  let c_core : Fin M₀ → S5Item := s5CoreItem (by clear * - hM0_ge4; omega) h3A_M c_in hclen σ
  let eb_core : Fin M₀ → ℕ := s5CoreNat h3A_M eb0 eb_int hebl σ
  let ec_core : Fin M₀ → ℕ := s5CoreNat h3A_M ec0 ec_int hecl σ
  have hseed_core : ∃ i_seed : Fin M₀, 1 ≤ eb_core i_seed := by
    rcases hσ_eb with h0 | ⟨u, hu⟩
    · exact ⟨⟨0, by clear * - hM0_ge4; omega⟩, by simp [eb_core, s5CoreNat, h0]⟩
    · exact ⟨⟨u.val + 1, by clear * - u; omega⟩, by simpa [eb_core, s5CoreNat] using hu⟩
  rcases hseed_core with ⟨i_seed, hi_seed⟩
  have hbc_val : ∀ i : Fin M₀, (b_core i).valid true := fun i => by
    dsimp only [b_core, s5CoreItem]; split_ifs <;> exact hb_all _ (List.getElem_mem _)
  have hcc_val : ∀ j : Fin M₀, (c_core j).valid false := fun j => by
    dsimp only [c_core, s5CoreItem]; split_ifs <;> exact hc_all _ (List.getElem_mem _)
  rcases thetaWB_facesState_raw (l₁ := p) (l₂ := 1) (l₃ := q) (M := M₀)
    (by clear * - hp2; omega) le_rfl (by clear * - hq3; omega) (by clear * - hp2 hq3; omega) with
    ⟨adj, hdiag, h00, hp1, _, hp3, _, _, _, hth⟩
  have hth' : HasFacesState 3 (2 * M₀ + 1) 0 M₀ M₀ ![M₀, p, q]
      (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
      (fun i t => i.val = 0 ∨ (i.val < p ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (p ≤ i.val ∧ i.val < p + 1 - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (p + 1 - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
      (fun j t => j.val = 0 ∨ (j.val < p ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (p ≤ j.val ∧ j.val < p + 1 - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (p + 1 - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
      adj 0 0 := by
    have hF_eq : (![p + q - 1, p + 1 - 1, 1 + q - 1] : Fin 3 → ℕ) = ![M₀, p, q] := by
      funext r; fin_cases r <;> simp [M₀]
    exact facesState_congr rfl hF_eq rfl rfl (fun _ _ h' => h') (fun _ _ h' => h') (fun _ _ h' => h') hth
  let d_fn : Fin (M₀ - 1) → ℕ := fun u => d_int[(σ ⟨u.val, by clear * - h3A_M u; omega⟩).val]'(by clear * - hdil; omega)
  let dg_m : Fin M₀ → Fin M₀ → ℕ := s5_3A_dg_mat d_00 d_start d_end d_fn
  have hdg_adj : ∀ i j : Fin M₀, 0 < dg_m i j → adj i j := by
    intro i j hpos
    dsimp only [dg_m, s5_3A_dg_mat] at hpos
    split_ifs at hpos with h1 h2 h3 h4
    · convert h00 (Or.inr (Or.inl rfl)) using 1 <;> ext <;> simp [h1.1, h1.2]
    · convert (hp1 (by clear * - hp2; omega)).1 using 1 <;> ext <;> simp [h2.1, h2.2]
    · convert (hp3 (by clear * - hq3; omega)).2 using 1
      · ext; simp [h3.1]
      · ext; simp [h3.2]
    · rcases h4 with ⟨hi1, rfl⟩
      exact hdiag i hi1
    · clear * - hpos; omega
  have h1 := facesState_add_digons_mat hth' dg_m hdg_adj
  have htouch0 : ∀ i : Fin M₀,
      i.val = 0 ∨ (i.val < p ∧ ((0 : Fin 3).val = 0 ∨ (0 : Fin 3).val = 1)) ∨
        (p ≤ i.val ∧ i.val < p + 1 - 1 ∧ ((0 : Fin 3).val = 1 ∨ (0 : Fin 3).val = 2)) ∨
        (p + 1 - 1 ≤ i.val ∧ ((0 : Fin 3).val = 2 ∨ (0 : Fin 3).val = 0)) := fun i => by
    by_cases h0 : i.val = 0
    · exact Or.inl h0
    · by_cases hp : i.val < p
      · exact Or.inr (Or.inl ⟨hp, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by clear * - hp; omega, Or.inr rfl⟩))
  let wOps : Fin M₀ → List (S5Op × Fin 3) := fun i => (b_core i).ops.map (fun op => (op, (0 : Fin 3)))
  let cOps : Fin M₀ → List (S5Op × Fin 3) := fun j => (c_core j).ops.map (fun op => (op, (0 : Fin 3)))
  have h2 := facesState_apply_s5W_all wOps h1 (fun i op hop => by
    rcases List.mem_map.mp hop with ⟨o, ho, rfl⟩
    have hv := (s5OpsValid_iff true _).mp (hbc_val i).2 o ho
    exact ⟨hv.1, hv.2, htouch0 i⟩)
  have h3 := facesState_apply_s5C_all cOps h2 (fun j op hop => by
    rcases List.mem_map.mp hop with ⟨o, ho, rfl⟩
    have hv := (s5OpsValid_iff false _).mp (hcc_val j).2 o ho
    exact ⟨hv.1, hv.2, htouch0 j⟩)
  have hw_ops_eq : ∀ i : Fin M₀, (wOps i).map Prod.fst = (b_core i).ops := fun i => by
    simp [wOps, List.map_map, Function.comp_def]
  have hc_ops_eq : ∀ j : Fin M₀, (cOps j).map Prod.fst = (c_core j).ops := fun j => by
    simp [cOps, List.map_map, Function.comp_def]
  have hbw_core : ∀ i : Fin M₀,
      ((if i.val = 0 then 3 else 2) + (∑ j : Fin M₀, dg_m i j) +
        s5OpsDBW ((wOps i).map Prod.fst)) + eb_core i = (b_core i).deg + (b_core i).dbw := by
    intro i; rw [hw_ops_eq i, s5_3A_dg_row hM0_ge4]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, b_core, eb_core, s5CoreItem, s5CoreNat, S5Item.dbw]
      clear * - hb0_eq; omega
    · let u : Fin (M - 1) := ⟨i.val - 1, by clear * - h3A_M i hi0; omega⟩
      have hpt_u := (hpt (σ u).val (σ u).isLt).1
      rw [if_neg hi0, if_neg hi0]
      have hbc_i : b_core i = b_cur[(σ u).val + 1]'(by clear * - hblen; omega) := by
        simp only [b_core, s5CoreItem, hi0, ↓reduceDIte, u]
      have heb_i : eb_core i = eb_int[(σ u).val]'(by clear * - hebl; omega) := by
        simp only [eb_core, s5CoreNat, hi0, ↓reduceDIte, u]
      rw [hbc_i, heb_i]
      by_cases hiM : i.val = M₀ - 1
      · have hu_eq : u = ⟨M₀ - 2, by clear * - hM0_ge4 h3A_M; omega⟩ := by
          ext; simp [u, hiM]; clear * - hM0_ge4; omega
        have hde_if : (if (σ u).val = j_end.val then d_end else 0) = d_end := by
          by_cases hde0 : d_end = 0
          · simp [hde0]
          · rw [hu_eq, hσ_e (by clear * - hde0; omega)]; simp
        rw [if_pos hiM]; dsimp only [d_fn, S5Item.dbw]; rw [hde_if] at hpt_u
        dsimp only [u] at hpt_u ⊢; clear * - hpt_u; omega
      · have hu_ne : u ≠ ⟨M₀ - 2, by clear * - hM0_ge4 h3A_M; omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [u] at this; clear * - this hi0 hiM hM0_ge4; omega
        have hde_if : (if (σ u).val = j_end.val then d_end else 0) = 0 := by
          by_cases hde0 : d_end = 0
          · simp [hde0]
          · have h1 := hσ_e (by clear * - hde0; omega)
            have hne : (σ u).val ≠ j_end.val := fun heq => hu_ne (σ.injective ((Fin.ext heq).trans h1.symm))
            simp [hne]
        rw [if_neg hiM]; dsimp only [d_fn, S5Item.dbw]; rw [hde_if] at hpt_u
        dsimp only [u] at hpt_u ⊢; clear * - hpt_u; omega
  have hbc_core : ∀ j : Fin M₀,
      ((if j.val = 0 then 3 else 2) + (∑ i : Fin M₀, dg_m i j) +
        s5OpsDBC ((cOps j).map Prod.fst)) + ec_core j = (c_core j).deg + (c_core j).dbc := by
    intro j; rw [hc_ops_eq j, s5_3A_dg_col hM0_ge4]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, c_core, ec_core, s5CoreItem, s5CoreNat, S5Item.dbc]
      clear * - hc0_eq; omega
    · let u : Fin (M - 1) := ⟨j.val - 1, by clear * - h3A_M j hj0; omega⟩
      have hpt_u := (hpt (σ u).val (σ u).isLt).2
      rw [if_neg hj0, if_neg hj0]
      have hcc_j : c_core j = c_in[(σ u).val + 1]'(by clear * - hclen; omega) := by
        simp only [c_core, s5CoreItem, hj0, ↓reduceDIte, u]
      have hec_j : ec_core j = ec_int[(σ u).val]'(by clear * - hecl; omega) := by
        simp only [ec_core, s5CoreNat, hj0, ↓reduceDIte, u]
      rw [hcc_j, hec_j]
      by_cases hj1 : j.val = 1
      · have hu_eq : u = ⟨0, by clear * - hM0_ge4 h3A_M; omega⟩ := by ext; simp [u, hj1]
        have hds_if : (if (σ u).val = j_start.val then d_start else 0) = d_start := by
          by_cases hds0 : d_start = 0
          · simp [hds0]
          · rw [hu_eq, hσ_s (by clear * - hds0; omega)]; simp
        rw [if_pos hj1]; dsimp only [d_fn, S5Item.dbc]; rw [hds_if] at hpt_u
        dsimp only [u] at hpt_u ⊢; clear * - hpt_u; omega
      · have hu_ne : u ≠ ⟨0, by clear * - hM0_ge4 h3A_M; omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [u] at this; clear * - this hj0 hj1; omega
        have hds_if : (if (σ u).val = j_start.val then d_start else 0) = 0 := by
          by_cases hds0 : d_start = 0
          · simp [hds0]
          · have h1 := hσ_s (by clear * - hds0; omega)
            have hne : (σ u).val ≠ j_start.val := fun heq => hu_ne (σ.injective ((Fin.ext heq).trans h1.symm))
            simp [hne]
        rw [if_neg hj1]; dsimp only [d_fn, S5Item.dbc]; rw [hds_if] at hpt_u
        dsimp only [u] at hpt_u ⊢; clear * - hpt_u; omega
  have hsum_dF : ∀ (L : List S5Op) (r : Fin 3),
      ((L.map (fun op => (op, (0 : Fin 3)))).map (fun p => if p.2 = r then s5OpDF p.1 else 0)).sum =
      if r = 0 then s5OpsDF L else 0 := fun L r => by
    induction L with
    | nil => simp [s5OpsDF]
    | cons o rs ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
  exact s5_3A_core_finish (d_dg_core := ∑ i : Fin M₀, ∑ j : Fin M₀, dg_m i j)
    h3A_M rfl hp2 hq3 b_cur c_in co hb_all hc_all
    hco_pos hsum_f hd b_core c_core L_out hLlen hL_val hrecomb_b hrecomb_c
    eb_core ec_core (heb_recomb.trans heb_tot)
    (by rw [hec_recomb]; exact hec_tot)
    (by rw [s5_3A_dg_tot hM0_ge4]; exact hdg_recomb)
    i_seed hi_seed h3 htouch0 htouch0
    (by simp_rw [hw_ops_eq, hc_ops_eq]; rfl)
    (by simp_rw [hw_ops_eq, hc_ops_eq]; simp only [zero_add]; rfl)
    (by simp_rw [wOps, cOps, hsum_dF]; simp [S5Item.dF]; rfl)
    (by simp_rw [wOps, cOps, hsum_dF]; simp)
    (by simp_rw [wOps, cOps, hsum_dF]; simp)
    hbw_core hbc_core
    (by simp_rw [hw_ops_eq, hc_ops_eq]; simp only [zero_add]; rfl)
    (by simp_rw [hw_ops_eq, hc_ops_eq]; simp only [zero_add]; rfl)

private def s5RoundRobin3 {α : Type*} : List α → List α × List α × List α
  | [] => ([], [], [])
  | a :: rest =>
    let r := s5RoundRobin3 rest
    (r.2.2, r.1, a :: r.2.1)

private lemma s5RoundRobin3_props {α : Type*} :
    ∀ (L : List α),
      let r := s5RoundRobin3 L
      r.2.1.length ≤ r.1.length ∧ r.1.length ≤ r.2.2.length ∧ r.2.2.length ≤ r.2.1.length + 1 ∧
      ((r.1 ++ r.2.1 ++ r.2.2 : List α) : Multiset α) = (L : Multiset α)
  | [] => by simp [s5RoundRobin3]
  | a :: rest => by
    rcases s5RoundRobin3_props rest with ⟨h1, h2, h3, hms⟩
    simp only [s5RoundRobin3, List.length_cons]
    refine ⟨h2, by omega, by omega, ?_⟩
    simp only [← Multiset.coe_add, ← Multiset.cons_coe] at hms ⊢
    rw [← hms]; simp only [Multiset.add_cons]; abel

private lemma s5_nodup_fin_equiv {n : ℕ} (P : List (Fin n)) (hlen : P.length = n) (hnd : P.Nodup) :
    ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, σ i = P[i.val]'(by omega) := by
  let f : Fin n → Fin n := fun i => P[i.val]'(by omega)
  have hinj : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun _ => rfl⟩

private lemma s5_list_len_le_map_sum {α : Type*} (L : List α) (w : α → ℕ)
    (h1 : ∀ x ∈ L, 1 ≤ w x) : L.length ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha := h1 a (by simp)
    have hr := ih (fun x hx => h1 x (by simp [hx]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private lemma s5_t_lt_M_partition {M : ℕ} (hM3 : 3 ≤ M) (d_start d_end : ℕ)
    (js je : Fin (M - 1)) (hne : 0 < d_start → 0 < d_end → js ≠ je) (w : Fin (M - 1) → ℕ) :
    ∃ O1 O2 O3 Z : List (Fin (M - 1)),
      (O1 ++ O2 ++ O3 ++ Z).Nodup ∧
      ((O1 ++ O2 ++ O3 ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
        (List.finRange (M - 1) : Multiset (Fin (M - 1))) ∧
      (∀ u ∈ Z, w u = 0) ∧
      O1.length ≤ (O3.map w).sum + 1 ∧
      O2.length ≤ (O1.map w).sum + 1 ∧
      O3.length ≤ (O2.map w).sum + 1 ∧
      (0 < d_start → ∃ rest, O1 = js :: rest) ∧
      (0 < d_end → ∃ init, O2 = init ++ [je]) := by
  have _ := hM3
  let pS : Fin (M - 1) → Bool := fun u => decide (0 < d_start ∧ u = js)
  let pE : Fin (M - 1) → Bool := fun u => decide (0 < d_end ∧ u = je)
  let rest := (List.finRange (M - 1)).filter (fun u => !pS u && !pE u)
  let A := rest.filter (fun u => decide (1 ≤ w u))
  let Z := rest.filter (fun u => decide (w u = 0))
  let rr := s5RoundRobin3 A
  let A1 := rr.1; let A2 := rr.2.1; let A3 := rr.2.2
  let S1 : List (Fin (M - 1)) := if 0 < d_start then [js] else []
  let S2 : List (Fin (M - 1)) := if 0 < d_end then [je] else []
  let O1 := S1 ++ A1; let O2 := A2 ++ S2; let O3 := A3
  rcases s5RoundRobin3_props A with ⟨hA21, hA13, hA32, hAms⟩
  have hms_AZ : ((A ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) = (rest : Multiset _) := by
    have hZeq : Z = rest.filter (fun u => decide (¬ 1 ≤ w u)) := by
      dsimp only [Z]; congr 1; funext u
      by_cases h : w u = 0
      · simp [h]
      · have : 1 ≤ w u := by omega
        simp [h, this]
    rw [hZeq]; simp only [A, ← Multiset.coe_add, ← Multiset.filter_coe]
    exact Multiset.filter_add_not _ _
  have hms_all : ((S1 ++ S2 ++ rest : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have hrest_eq : rest = (List.finRange (M - 1)).filter
        (fun u => decide (¬ (0 < d_start ∧ u = js) ∧ ¬ (0 < d_end ∧ u = je))) := by
      dsimp only [rest, pS, pE]; congr 1; funext u
      by_cases h1 : 0 < d_start ∧ u = js <;> by_cases h2 : 0 < d_end ∧ u = je <;> simp [h1, h2]
    rw [hrest_eq]
    apply Multiset.ext.mpr; intro u
    simp only [← Multiset.coe_add, Multiset.count_add, ← Multiset.filter_coe,
      Multiset.count_filter, Multiset.coe_count, List.count_finRange]
    by_cases hs : 0 < d_start ∧ u = js
    · have he : ¬ (0 < d_end ∧ u = je) := fun h => hne hs.1 h.1 (hs.2.symm.trans h.2)
      have hc1 : S1.count u = 1 := by simp [S1, hs.1, hs.2]
      have hc2 : S2.count u = 0 := by
        dsimp only [S2]; split_ifs with hd
        · simp [List.count_singleton]; intro h; exact he ⟨hd, h.symm⟩
        · simp
      rw [hc1, hc2]; simp [hs]
    · by_cases he : 0 < d_end ∧ u = je
      · have hc1 : S1.count u = 0 := by
          dsimp only [S1]; split_ifs with hd
          · simp [List.count_singleton]; intro h; exact hs ⟨hd, h.symm⟩
          · simp
        have hc2 : S2.count u = 1 := by simp [S2, he.1, he.2]
        rw [hc1, hc2]; simp [he]
      · have hc1 : S1.count u = 0 := by
          dsimp only [S1]; split_ifs with hd
          · simp [List.count_singleton]; intro h; exact hs ⟨hd, h.symm⟩
          · simp
        have hc2 : S2.count u = 0 := by
          dsimp only [S2]; split_ifs with hd
          · simp [List.count_singleton]; intro h; exact he ⟨hd, h.symm⟩
          · simp
        rw [hc1, hc2]; simp [hs, he]
  have hms_tot : ((O1 ++ O2 ++ O3 ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have h1 : ((O1 ++ O2 ++ O3 ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
        ((S1 ++ S2 : List _) : Multiset _) +
        ((A1 ++ A2 ++ A3 : List _) : Multiset _) + (Z : Multiset _) := by
      simp only [O1, O2, O3, ← Multiset.coe_add]; abel
    rw [h1, hAms, add_assoc]
    have h2 : (A : Multiset (Fin (M - 1))) + (Z : Multiset (Fin (M - 1))) =
        (rest : Multiset (Fin (M - 1))) := by
      simpa [← Multiset.coe_add] using hms_AZ
    rw [h2]; simpa only [Multiset.coe_add] using hms_all
  have hnd_tot : (O1 ++ O2 ++ O3 ++ Z).Nodup :=
    Multiset.coe_nodup.mp (by rw [hms_tot]; exact Multiset.coe_nodup.mpr (List.nodup_finRange (M - 1)))
  have hA_pos : ∀ u ∈ A, 1 ≤ w u := fun u hu => by
    have := (List.mem_filter.mp hu).2; simpa using this
  have hA1_pos : ∀ u ∈ A1, 1 ≤ w u := fun u hu => by
    have hm : u ∈ ((A1 ++ A2 ++ A3 : List _) : Multiset _) :=
      Multiset.mem_coe.mpr (by simp [hu])
    rw [hAms] at hm; exact hA_pos u (Multiset.mem_coe.mp hm)
  have hA2_pos : ∀ u ∈ A2, 1 ≤ w u := fun u hu => by
    have hm : u ∈ ((A1 ++ A2 ++ A3 : List _) : Multiset _) :=
      Multiset.mem_coe.mpr (by simp [hu])
    rw [hAms] at hm; exact hA_pos u (Multiset.mem_coe.mp hm)
  have hA3_pos : ∀ u ∈ A3, 1 ≤ w u := fun u hu => by
    have hm : u ∈ ((A1 ++ A2 ++ A3 : List _) : Multiset _) :=
      Multiset.mem_coe.mpr (by simp [hu])
    rw [hAms] at hm; exact hA_pos u (Multiset.mem_coe.mp hm)
  have hl1 := s5_list_len_le_map_sum A1 w hA1_pos
  have hl2 := s5_list_len_le_map_sum A2 w hA2_pos
  have hl3 := s5_list_len_le_map_sum A3 w hA3_pos
  have hS1_le : S1.length ≤ 1 := by dsimp only [S1]; split_ifs <;> simp
  have hS2_le : S2.length ≤ 1 := by dsimp only [S2]; split_ifs <;> simp
  refine ⟨O1, O2, O3, Z, hnd_tot, hms_tot, fun u hu => by simpa using (List.mem_filter.mp hu).2,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [O1, O3, List.length_append]; dsimp only [A1, A3, rr] at hl3 ⊢; clear * - hS1_le hA13 hl3; omega
  · simp only [O1, O2, List.length_append, List.map_append, List.sum_append]
    dsimp only [A1, A2, rr] at hl1 ⊢; clear * - hS2_le hA21 hl1; omega
  · simp only [O2, O3, List.map_append, List.sum_append]
    dsimp only [A2, A3, rr] at hl2 ⊢; clear * - hA32 hl2; omega
  · intro hds; exact ⟨A1, by simp [O1, S1, hds]⟩
  · intro hde; exact ⟨A2, by simp [O2, S2, hde]⟩

private def s5TltMDg {M l₁ l₂ : ℕ} (d_start d_end : ℕ) (d_fn : Fin (M - 1) → ℕ)
    (i j : Fin M) : ℕ :=
  if i.val = 0 ∧ j.val = 1 then d_start
  else if i.val = l₁ + l₂ - 2 ∧ j.val = 0 then d_end
  else if h : 1 ≤ i.val ∧ i = j then d_fn ⟨i.val - 1, by omega⟩
  else 0

private lemma s5TltMDg_row {M l₁ l₂ : ℕ} (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hbound : l₁ + l₂ - 2 < M)
    (d_start d_end : ℕ) (d_fn : Fin (M - 1) → ℕ) (i : Fin M) :
    (∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
      if hi0 : i.val = 0 then d_start
      else (if i.val = l₁ + l₂ - 2 then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩ := by
  by_cases hi0 : i.val = 0
  · rw [dif_pos hi0]
    have h1 : (⟨1, by omega⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [s5TltMDg, hi0]
    · intro j _ hne
      have hj1 : j.val ≠ 1 := fun h => hne (Fin.ext h)
      simp [s5TltMDg, hi0, hj1]; omega
    · intro h; exact (h h1).elim
  · rw [dif_neg hi0]
    by_cases hie : i.val = l₁ + l₂ - 2
    · rw [if_pos hie]
      have h0ne : (⟨0, by omega⟩ : Fin M) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h1 : (∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
          s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i ⟨0, by omega⟩ +
          s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i i := by
        rw [← Finset.sum_pair h0ne]
        refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        have hji : i ≠ j := Ne.symm hj.2
        simp [s5TltMDg, hi0, hj0, hji]
      have hne0 : l₁ + l₂ - 2 ≠ 0 := by omega
      have hge1 : 1 ≤ l₁ + l₂ - 2 := by omega
      rw [h1]; simp [s5TltMDg, hie, hne0, hge1]
    · rw [if_neg hie, zero_add]
      rw [Finset.sum_eq_single i]
      · have hi1 : 1 ≤ i.val := by omega
        simp [s5TltMDg, hi0, hie, hi1]
      · intro j _ hne; have hji : i ≠ j := Ne.symm hne; simp [s5TltMDg, hi0, hie, hji]
      · intro h; exact (h (Finset.mem_univ _)).elim

private lemma s5TltMDg_col {M l₁ l₂ : ℕ} (_hl₁ : 2 ≤ l₁) (_hl₂ : 2 ≤ l₂) (hbound : l₁ + l₂ - 2 < M)
    (d_start d_end : ℕ) (d_fn : Fin (M - 1) → ℕ) (j : Fin M) :
    (∑ i : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
      if hj0 : j.val = 0 then d_end
      else (if j.val = 1 then d_start else 0) + d_fn ⟨j.val - 1, by omega⟩ := by
  by_cases hj0 : j.val = 0
  · rw [dif_pos hj0]
    rw [Finset.sum_eq_single ⟨l₁ + l₂ - 2, by omega⟩]
    · simp [s5TltMDg, hj0]
    · intro i _ hne
      have hi1 : i.val ≠ l₁ + l₂ - 2 := fun h => hne (Fin.ext h)
      simp [s5TltMDg, hj0, hi1]; intro h1 h2; subst h2; omega
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dif_neg hj0]
    by_cases hj1 : j.val = 1
    · rw [if_pos hj1]
      have h0ne : (⟨0, by omega⟩ : Fin M) ≠ j := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h1 : (∑ i : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
          s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn ⟨0, by omega⟩ j +
          s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn j j := by
        rw [← Finset.sum_pair (f := fun i => s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) h0ne]
        refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hi0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
        have hij : i ≠ j := hi.2
        simp [s5TltMDg, hi0, hj0, hij]
      rw [h1]; simp [s5TltMDg, hj1]
    · rw [if_neg hj1, zero_add]
      rw [Finset.sum_eq_single j]
      · have hj1' : 1 ≤ j.val := by omega
        simp [s5TltMDg, hj0, hj1, hj1']
      · intro i _ hne; simp [s5TltMDg, hj0, hj1, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim

private lemma s5TltMDg_tot {M l₁ l₂ : ℕ} (hl₁ : 2 ≤ l₁) (hl₂ : 2 ≤ l₂) (hbound : l₁ + l₂ - 2 < M)
    (d_start d_end : ℕ) (d_fn : Fin (M - 1) → ℕ) :
    (∑ i : Fin M, ∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j) =
      d_start + d_end + ∑ u : Fin (M - 1), d_fn u := by
  have h1 : ∀ i : Fin M, ∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end d_fn i j =
      if hi0 : i.val = 0 then d_start
      else (if i.val = l₁ + l₂ - 2 then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩ :=
    s5TltMDg_row hl₁ hl₂ hbound d_start d_end d_fn
  simp_rw [h1]
  have hM1 : M = (M - 1) + 1 := by omega
  have hsplit : ∀ g : Fin M → ℕ, (∑ i : Fin M, g i) =
      g ⟨0, by omega⟩ + ∑ u : Fin (M - 1), g ⟨u.val + 1, by omega⟩ := fun g => by
    have := Fin.sum_univ_succ (fun i : Fin ((M - 1) + 1) => g ⟨i.val, by omega⟩)
    have hl : (∑ i : Fin M, g i) = ∑ i : Fin ((M - 1) + 1), g ⟨i.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr hM1) _ _ (fun _ => rfl)
    rw [hl, this]; rfl
  rw [hsplit]
  simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.sum_add_distrib,
    Nat.add_sub_cancel]
  have hde : (∑ u : Fin (M - 1), if u.val + 1 = l₁ + l₂ - 2 then d_end else 0) = d_end := by
    rw [Finset.sum_eq_single ⟨l₁ + l₂ - 3, by omega⟩]
    · simp; omega
    · intro u _ hne; have : u.val ≠ l₁ + l₂ - 3 := fun h => hne (Fin.ext h); split_ifs <;> omega
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hde]; simp only [Fin.eta]; omega

private lemma s5_filter_slice_sum {M a k : ℕ} (hM2 : 2 ≤ M) (ha1 : 1 ≤ a) (hak : a + k ≤ M)
    (P : List (Fin (M - 1))) (σ : Fin (M - 1) ≃ Fin (M - 1))
    (hP : P.length = k)
    (hσ : ∀ r (hr : r < k), σ ⟨a - 1 + r, by omega⟩ = P[r]'(by omega))
    (f : Fin (M - 1) → ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
      f (σ ⟨i.val - 1, by omega⟩)) = (P.map f).sum := by
  have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
      f (σ ⟨i.val - 1, by omega⟩)) =
      ∑ r : Fin k, f (σ ⟨a - 1 + r.val, by omega⟩) := by
    refine Finset.sum_bij (fun i hi => ⟨i.val - a, by simp at hi; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        simp at hi₁ hi₂ heq; ext; omega)
      (fun r _ => ⟨⟨a + r.val, by omega⟩, by simp, by ext; simp⟩)
      (fun i hi => by
        simp at hi; congr 2; ext; simp; omega)
  rw [hbij]
  have hof : (P.map f) = List.ofFn (fun r : Fin k => f (P[r.val]'(by omega))) := by
    apply List.ext_getElem
    · simp [hP]
    · intro r hr1 hr2; simp
  rw [hof, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun r _ => by rw [hσ r.val r.isLt])

private lemma s5_co_split3 (co : List ℕ) (a0 a1 a2 : ℕ) (hle : co.length ≤ a0 + a1 + a2) :
    ∃ (C0 C1 C2 : List ℕ) (c1_0 c1_1 c1_2 : ℕ),
      C0 ++ C1 ++ C2 = co ∧
      C0.length + c1_0 = a0 ∧ C1.length + c1_1 = a1 ∧ C2.length + c1_2 = a2 := by
  let k0 := min co.length a0
  let k1 := min (co.length - k0) a1
  let C0 := co.take k0
  let C1 := (co.drop k0).take k1
  let C2 := co.drop (k0 + k1)
  have hC0l : C0.length = k0 := by simp [C0, k0]
  have hC1l : C1.length = k1 := by simp [C1, k1]
  have hC2l : C2.length = co.length - (k0 + k1) := by simp [C2]
  have hk2_le : co.length - (k0 + k1) ≤ a2 := by dsimp only [k0, k1]; omega
  refine ⟨C0, C1, C2, a0 - k0, a1 - k1, a2 - (co.length - (k0 + k1)), ?_,
    by dsimp only [k0] at hC0l ⊢; omega, by dsimp only [k1] at hC1l ⊢; omega, by omega⟩
  have h1 : C1 ++ C2 = co.drop k0 := by
    dsimp only [C1, C2]
    rw [show co.drop (k0 + k1) = (co.drop k0).drop k1 by rw [List.drop_drop]]
    exact List.take_append_drop k1 (co.drop k0)
  rw [List.append_assoc, h1]; exact List.take_append_drop k0 co

private lemma s5_list_len_le_sum_ge2 (L : List ℕ) (h2 : ∀ y ∈ L, 2 ≤ y) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons y rest ih =>
    have hy := h2 y (by simp); have hr := ih (fun z hz => h2 z (by simp [hz]))
    simp only [List.length_cons, List.sum_cons]; omega

private lemma s5_perm_items_recombine {M : ℕ} (hM2 : 2 ≤ M) (L : List S5Item) (hL : L.length = M)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) {α : Type*} [AddCommMonoid α] (g : S5Item → α) :
    (List.ofFn (fun i : Fin M => g (if _ : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) : Multiset α) =
      (L.map g : Multiset α) ∧
    (∑ i : Fin M, g (if _ : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) = (L.map g).sum := by
  let eM : Fin M ≃ Fin M :=
    { toFun := fun i => if hi : i.val = 0 then ⟨0, by omega⟩
        else ⟨(σ ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
      invFun := fun i => if hi : i.val = 0 then ⟨0, by omega⟩
        else ⟨(σ.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
      left_inv := fun i => by by_cases hi : i.val = 0 <;> (ext; simp [hi]; try omega)
      right_inv := fun i => by by_cases hi : i.val = 0 <;> (ext; simp [hi]; try omega) }
  have h1 : (List.ofFn (fun i : Fin M => g (L[(eM i).val]'(by omega))) : Multiset α) =
      (List.ofFn (fun i : Fin M => g (L[i.val]'(by omega))) : Multiset α) := by
    have hmap : ∀ f : Fin M → α, (List.ofFn f : Multiset α) = (Finset.univ.val).map f := fun f => by
      rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl
    rw [hmap, hmap]
    have heq : (Finset.univ.val).map (fun i : Fin M => g (L[(eM i).val]'(by omega))) =
        ((Finset.univ.val).map eM).map (fun i : Fin M => g (L[i.val]'(by omega))) := by
      rw [Multiset.map_map]; rfl
    rw [heq]; congr 1
    have : (Finset.univ.val).map eM = (Finset.univ.map eM.toEmbedding).val := rfl
    rw [this]; congr 1; ext j; simp
  have h2 : List.ofFn (fun i : Fin M => g (L[i.val]'(by omega))) = L.map g := by
    apply List.ext_getElem <;> simp [hL]
  have hms : (List.ofFn (fun i : Fin M => g (if hi : i.val = 0 then L[0]'(by omega)
      else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega))) : Multiset α) =
      (L.map g : Multiset α) := by
    rw [← h2, ← h1]; congr 1; apply List.ext_getElem
    · simp
    · intro k hk1 hk2; simp only [List.getElem_ofFn, eM, Equiv.coe_fn_mk]; by_cases hk0 : k = 0 <;> simp [hk0]
  refine ⟨hms, ?_⟩
  have h3 := congrArg Multiset.sum hms
  simpa [Multiset.sum_coe, List.sum_ofFn] using h3

private lemma s5_t_lt_M_pad_slices {M l₁ l₂ l₃ d_start d_end : ℕ}
    (hl1_2 : 2 ≤ l₁) (hl2_2 : 2 ≤ l₂) (hl3_2 : 2 ≤ l₃) (hl_sum : l₁ + l₂ + l₃ = M + 2)
    (js je : Fin (M - 1)) (O1 O2 O3 Z : List (Fin (M - 1)))
    (hnd_OZ : (O1 ++ O2 ++ O3 ++ Z).Nodup)
    (hOZ_len : O1.length + O2.length + O3.length + Z.length = M - 1)
    (hO1_le : O1.length ≤ l₁ - 1) (hO2_le : O2.length ≤ l₂ - 1) (hO3_le : O3.length ≤ l₃ - 1)
    (hO1s : 0 < d_start → ∃ rest, O1 = js :: rest)
    (hO2e : 0 < d_end → ∃ init, O2 = init ++ [je]) :
    ∃ (P1 P2 P3 : List (Fin (M - 1))) (σ : Fin (M - 1) ≃ Fin (M - 1))
      (_ : P1.length = l₁ - 1) (_ : P2.length = l₂ - 1) (_ : P3.length = l₃ - 1),
      (∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega)) ∧
      (∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega)) ∧
      (∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega)) ∧
      (0 < d_start → σ ⟨0, by omega⟩ = js) ∧
      (0 < d_end → σ ⟨l₁ + l₂ - 3, by omega⟩ = je) ∧
      (∀ g : Fin (M - 1) → ℕ, (∀ u ∈ Z, g u = 0) →
        (P1.map g).sum = (O1.map g).sum ∧ (P2.map g).sum = (O2.map g).sum ∧
        (P3.map g).sum = (O3.map g).sum) := by
  let z1 := l₁ - 1 - O1.length
  let z2 := l₂ - 1 - O2.length
  let Z1 := Z.take z1
  let Z2 := (Z.drop z1).take z2
  let Z3 := Z.drop (z1 + z2)
  have hZ_split : Z1 ++ Z2 ++ Z3 = Z := by
    have h1 : Z2 ++ Z3 = Z.drop z1 := by
      dsimp only [Z2, Z3]; rw [show Z.drop (z1 + z2) = (Z.drop z1).drop z2 by rw [List.drop_drop]]
      exact List.take_append_drop z2 (Z.drop z1)
    rw [List.append_assoc, h1]; exact List.take_append_drop z1 Z
  have hZ1l : Z1.length = z1 := by
    dsimp only [Z1, z1]; rw [List.length_take]
    clear * - hOZ_len hl_sum hO1_le hO2_le hO3_le hl1_2 hl2_2 hl3_2; omega
  have hZ2l : Z2.length = z2 := by
    dsimp only [Z2, z2]; rw [List.length_take, List.length_drop]
    clear * - hOZ_len hl_sum hO1_le hO2_le hO3_le hl1_2 hl2_2 hl3_2; omega
  have hZ3l : Z3.length = l₃ - 1 - O3.length := by
    dsimp only [Z3, z1, z2]; rw [List.length_drop]
    clear * - hOZ_len hl_sum hO1_le hO2_le hO3_le hl1_2 hl2_2 hl3_2; omega
  let P1 := O1 ++ Z1; let P2 := Z2 ++ O2; let P3 := O3 ++ Z3
  have hP1l : P1.length = l₁ - 1 := by simp [P1, hZ1l, z1]; clear * - hO1_le; omega
  have hP2l : P2.length = l₂ - 1 := by simp [P2, hZ2l, z2]; clear * - hO2_le; omega
  have hP3l : P3.length = l₃ - 1 := by simp [P3, hZ3l]; clear * - hO3_le; omega
  have hP_ms : ((P1 ++ P2 ++ P3 : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
      ((O1 ++ O2 ++ O3 ++ Z : List (Fin (M - 1))) : Multiset (Fin (M - 1))) := by
    have hZms : ((Z1 ++ Z2 ++ Z3 : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
        (Z : Multiset (Fin (M - 1))) := by rw [hZ_split]
    simp only [P1, P2, P3, ← Multiset.coe_add] at hZms ⊢; rw [← hZms]; abel
  have hP_len : (P1 ++ P2 ++ P3).length = M - 1 := by
    simp only [List.length_append, hP1l, hP2l, hP3l]; clear * - hl_sum hl1_2 hl2_2 hl3_2; omega
  have hP_nd : (P1 ++ P2 ++ P3).Nodup :=
    Multiset.coe_nodup.mp (by rw [hP_ms]; exact Multiset.coe_nodup.mpr hnd_OZ)
  rcases s5_nodup_fin_equiv (P1 ++ P2 ++ P3) hP_len hP_nd with ⟨σ, hσ⟩
  have hP_zero : ∀ g : Fin (M - 1) → ℕ, (∀ u ∈ Z, g u = 0) →
      (P1.map g).sum = (O1.map g).sum ∧ (P2.map g).sum = (O2.map g).sum ∧
      (P3.map g).sum = (O3.map g).sum := fun g hgZ => by
    have hZsub : ∀ (L : List (Fin (M - 1))), (∀ u ∈ L, u ∈ Z) → (L.map g).sum = 0 := fun L hsub =>
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hgZ u (hsub u hu))
    have hz1 := hZsub Z1 (fun u hu => by rw [← hZ_split]; simp [hu])
    have hz2 := hZsub Z2 (fun u hu => by rw [← hZ_split]; simp [hu])
    have hz3 := hZsub Z3 (fun u hu => by rw [← hZ_split]; simp [hu])
    simp [P1, P2, P3, List.map_append, List.sum_append, hz1, hz2, hz3]
  have hσ_P1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ =
      P1[r]'(by clear * - hr hP1l; omega) := fun r hr => by
    rw [hσ, List.getElem_append_left (by simp only [List.length_append, hP1l, hP2l]; clear * - hr; omega),
      List.getElem_append_left (by simp only [hP1l]; exact hr)]
  have hσ_P2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ =
      P2[r]'(by clear * - hr hP2l; omega) := fun r hr => by
    rw [hσ, List.getElem_append_left (by simp only [List.length_append, hP1l, hP2l]; clear * - hr; omega),
      List.getElem_append_right (by simp only [hP1l]; clear * - ; omega)]
    congr 1; simp only [hP1l]; clear * - ; omega
  have hσ_P3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ =
      P3[r]'(by clear * - hr hP3l; omega) := fun r hr => by
    rw [hσ, List.getElem_append_right (by simp only [List.length_append, hP1l, hP2l]; clear * - hl1_2 hl2_2; omega)]
    congr 1; simp only [List.length_append, hP1l, hP2l]; clear * - hl1_2 hl2_2; omega
  refine ⟨P1, P2, P3, σ, hP1l, hP2l, hP3l, hσ_P1, hσ_P2, hσ_P3, ?_, ?_, hP_zero⟩
  · intro hds; rcases hO1s hds with ⟨rest, hO1eq⟩
    simpa [P1, hO1eq] using hσ_P1 0 (by clear * - hl1_2; omega)
  · intro hde; rcases hO2e hde with ⟨init, hO2eq⟩
    have h1 := hσ_P2 (l₂ - 2) (by clear * - hl2_2; omega)
    have hfin : (⟨l₁ - 1 + (l₂ - 2), by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ : Fin (M - 1)) =
        ⟨l₁ + l₂ - 3, by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ := by
      ext; simp; clear * - hl1_2 hl2_2; omega
    rw [hfin] at h1
    have hP2e : P2[l₂ - 2]'(by clear * - hP2l hl2_2; omega) = je := by
      have hlen_i : (Z2 ++ init).length = l₂ - 2 := by
        have := hP2l; simp only [P2, hO2eq, List.length_append, List.length_singleton] at this
        simp only [List.length_append]; clear * - this hl2_2; omega
      have hP2eq : P2 = (Z2 ++ init) ++ [je] := by simp [P2, hO2eq, List.append_assoc]
      have hget : ((Z2 ++ init) ++ [je])[l₂ - 2]'(by rw [List.length_append, hlen_i]; simp) = je := by
        rw [List.getElem_append_right (by clear * - hlen_i; omega)]
        simp [hlen_i]
      simpa [hP2eq] using hget
    exact h1.trans hP2e

private structure S5TltMSlices (M p q t b₁ c₁ eb0 ec0 d_start d_end D_hub : ℕ)
    (co : List ℕ) (f_eb f_ec f_df : Fin (M - 1) → ℕ) (js je : Fin (M - 1)) where
  l₁ : ℕ
  l₂ : ℕ
  l₃ : ℕ
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  C0 : List ℕ
  C1 : List ℕ
  C2 : List ℕ
  P1 : List (Fin (M - 1))
  P2 : List (Fin (M - 1))
  P3 : List (Fin (M - 1))
  σ : Fin (M - 1) ≃ Fin (M - 1)
  hl1_2 : 2 ≤ l₁
  hl2_2 : 2 ≤ l₂
  hl3_2 : 2 ≤ l₃
  hl_sum : l₁ + l₂ + l₃ = M + 2
  hP1l : P1.length = l₁ - 1
  hP2l : P2.length = l₂ - 1
  hP3l : P3.length = l₃ - 1
  hσ_P1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega)
  hσ_P2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega)
  hσ_P3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega)
  hσ_s : 0 < d_start → σ ⟨0, by omega⟩ = js
  hσ_e : 0 < d_end → σ ⟨l₁ + l₂ - 3, by omega⟩ = je
  hC_app : C0 ++ C1 ++ C2 = co
  hS0 : C0.sum ≤ m0
  hS1 : C1.sum ≤ m1
  hS2 : C2.sum ≤ m2
  hF0_eq : (l₁ + l₃ - 1) + (D_hub + (P1.map f_df).sum) + m0 = t
  hF1_eq : (l₁ + l₂ - 1) + (P2.map f_df).sum + m1 = p
  hF2_eq : (l₂ + l₃ - 1) + (P3.map f_df).sum + m2 = q
  hsc_eq : ec0 + (∑ u : Fin (M - 1), f_ec u) + c₁ = (m0 - C0.sum) + (m1 - C1.sum) + (m2 - C2.sum)
  hb1_eq : (P1.map f_eb).sum + C2.length ≤ eb0 + (∑ u : Fin (M - 1), f_eb u)
  hb2_eq : (P2.map f_eb).sum + C0.length ≤ eb0 + (∑ u : Fin (M - 1), f_eb u)
  hb3_eq : (P3.map f_eb).sum + C1.length ≤ eb0 + (∑ u : Fin (M - 1), f_eb u)
  hc1_eq : (P1.map f_ec).sum ≤ (m0 - C0.sum) + (m1 - C1.sum)
  hc2_eq : (P2.map f_ec).sum ≤ (m1 - C1.sum) + (m2 - C2.sum)
  hc3_eq : (P3.map f_ec).sum ≤ (m2 - C2.sum) + (m0 - C0.sum)
  hbc1_eq : (P1.map f_eb).sum + (P1.map f_ec).sum ≤ (m0 - (C0.sum - C0.length)) + (m1 - (C1.sum - C1.length))
  hbc2_eq : (P2.map f_eb).sum + (P2.map f_ec).sum ≤ (m1 - (C1.sum - C1.length)) + (m2 - (C2.sum - C2.length))
  hbc3_eq : (P3.map f_eb).sum + (P3.map f_ec).sum ≤ (m2 - (C2.sum - C2.length)) + (m0 - (C0.sum - C0.length))
  hrep_b1 : (m0 - C0.length) + (m1 - C1.length) + (m2 - C2.length) - c₁ = b₁

private lemma s5_t_lt_M_build_slices_aux {M p q t b₁ c₁ eb0 ec0 d_start d_end D_hub : ℕ}
    (hM3 : 3 ≤ M) (hpq : p ≤ q) (hqt : q ≤ t) (htM : t < M)
    (co : List ℕ) (hco_pos : ∀ y ∈ co, 2 ≤ y)
    (f_eb f_ec f_df : Fin (M - 1) → ℕ)
    (heb_tot : eb0 + (∑ u : Fin (M - 1), f_eb u) = co.length + c₁)
    (hec_tot : ec0 + (∑ u : Fin (M - 1), f_ec u) + co.sum = co.length + b₁)
    (hsum_f : p + q + t = (2 * M + 1) + (D_hub + ∑ u : Fin (M - 1), f_df u) + b₁ + c₁ + co.length)
    (js je : Fin (M - 1)) (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je) :
    Nonempty (S5TltMSlices M p q t b₁ c₁ eb0 ec0 d_start d_end D_hub co f_eb f_ec f_df js je) := by
  let w : Fin (M - 1) → ℕ := fun u => f_eb u + f_ec u + f_df u
  rcases s5_t_lt_M_partition hM3 d_start d_end js je hjs_ne w with
    ⟨O1, O2, O3, Z, hnd_OZ, hms_OZ, hZ0, hO1l, hO2l, hO3l, hO1s, hO2e⟩
  have hsum_part : ∀ g : Fin (M - 1) → ℕ, (∀ u ∈ Z, g u = 0) →
      (O1.map g).sum + (O2.map g).sum + (O3.map g).sum = ∑ u : Fin (M - 1), g u := fun g hgZ => by
    have h1 := congrArg (fun m => (m.map g).sum) hms_OZ
    simp only [Multiset.map_coe, Multiset.sum_coe, List.map_append, List.sum_append] at h1
    have hZsum : (Z.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hgZ u hu)
    have hfr : ((List.finRange (M - 1)).map g).sum = ∑ u : Fin (M - 1), g u := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hZsum, add_zero, hfr] at h1; exact h1
  have hZ_eb : ∀ u ∈ Z, f_eb u = 0 := fun u hu => by have := hZ0 u hu; dsimp only [w] at this; omega
  have hZ_ec : ∀ u ∈ Z, f_ec u = 0 := fun u hu => by have := hZ0 u hu; dsimp only [w] at this; omega
  have hZ_df : ∀ u ∈ Z, f_df u = 0 := fun u hu => by have := hZ0 u hu; dsimp only [w] at this; omega
  have hsum_eb : (O1.map f_eb).sum + (O2.map f_eb).sum + (O3.map f_eb).sum = ∑ u : Fin (M - 1), f_eb u :=
    hsum_part f_eb hZ_eb
  have hsum_ec : (O1.map f_ec).sum + (O2.map f_ec).sum + (O3.map f_ec).sum = ∑ u : Fin (M - 1), f_ec u :=
    hsum_part f_ec hZ_ec
  have hsum_df : (O1.map f_df).sum + (O2.map f_df).sum + (O3.map f_df).sum = ∑ u : Fin (M - 1), f_df u :=
    hsum_part f_df hZ_df
  rcases s5_co_split3 co (eb0 + (O1.map f_eb).sum) (O2.map f_eb).sum (O3.map f_eb).sum
    (by clear * - heb_tot hsum_eb; omega) with
    ⟨C0, C1, C2, c1_0, c1_1, c1_2, hC_app, hC0_eq, hC1_eq, hC2_eq⟩
  have hC_sum : C0.sum + C1.sum + C2.sum = co.sum := by rw [← hC_app]; simp [List.sum_append]; omega
  have hC_len : C0.length + C1.length + C2.length = co.length := by rw [← hC_app]; simp [List.length_append]; omega
  have hC0_ls := s5_list_len_le_sum_ge2 C0 (fun y hy => hco_pos y (by rw [← hC_app]; simp [hy]))
  have hC1_ls := s5_list_len_le_sum_ge2 C1 (fun y hy => hco_pos y (by rw [← hC_app]; simp [hy]))
  have hC2_ls := s5_list_len_le_sum_ge2 C2 (fun y hy => hco_pos y (by rw [← hC_app]; simp [hy]))
  let m0 := C0.sum + ec0 + (O1.map f_ec).sum + c1_0
  let m1 := C1.sum + (O2.map f_ec).sum + c1_1
  let m2 := C2.sum + (O3.map f_ec).sum + c1_2
  let B0 := D_hub + (O1.map f_df).sum + m0
  let B1 := (O2.map f_df).sum + m1
  let B2 := (O3.map f_df).sum + m2
  let l₁ := (M + 1 - q) + B2
  let l₂ := (M + 1 - t) + B0
  let l₃ := (M + 1 - p) + B1
  have hc1_sum : c1_0 + c1_1 + c1_2 = c₁ := by
    clear * - heb_tot hsum_eb hC_len hC0_eq hC1_eq hC2_eq; omega
  have hm_sum : m0 + m1 + m2 = b₁ + c₁ + co.length := by
    dsimp only [m0, m1, m2]; clear * - hC_sum hec_tot hsum_ec hc1_sum; omega
  have hB_sum : B0 + B1 + B2 = (D_hub + ∑ u : Fin (M - 1), f_df u) + b₁ + c₁ + co.length := by
    dsimp only [B0, B1, B2]; clear * - hsum_df hm_sum; omega
  have hl_sum : l₁ + l₂ + l₃ = M + 2 := by
    dsimp only [l₁, l₂, l₃]; clear * - hsum_f hB_sum hpq hqt htM; omega
  have hmap_w : ∀ L : List (Fin (M - 1)), (L.map w).sum = (L.map f_eb).sum + (L.map f_ec).sum + (L.map f_df).sum := by
    intro L; induction L with
    | nil => simp
    | cons u us ih => simp only [List.map_cons, List.sum_cons, w, ih]; omega
  have hO1_le : O1.length ≤ l₁ - 1 := by
    rw [hmap_w O3] at hO1l; dsimp only [l₁, B2, m2]
    clear * - hO1l hC2_eq hC2_ls hpq hqt htM; omega
  have hO2_le : O2.length ≤ l₂ - 1 := by
    rw [hmap_w O1] at hO2l; dsimp only [l₂, B0, m0]
    clear * - hO2l hC0_eq hC0_ls hpq hqt htM; omega
  have hO3_le : O3.length ≤ l₃ - 1 := by
    rw [hmap_w O2] at hO3l; dsimp only [l₃, B1, m1]
    clear * - hO3l hC1_eq hC1_ls hpq hqt htM; omega
  have hOZ_len : O1.length + O2.length + O3.length + Z.length = M - 1 := by
    have h1 := congrArg Multiset.card hms_OZ
    simp only [Multiset.coe_card, List.length_append, List.length_finRange] at h1; exact h1
  have hl1_2 : 2 ≤ l₁ := by dsimp only [l₁]; clear * - hpq hqt htM; omega
  have hl2_2 : 2 ≤ l₂ := by dsimp only [l₂]; clear * - hpq hqt htM; omega
  have hl3_2 : 2 ≤ l₃ := by dsimp only [l₃]; clear * - hpq hqt htM; omega
  rcases s5_t_lt_M_pad_slices hl1_2 hl2_2 hl3_2 hl_sum js je O1 O2 O3 Z hnd_OZ hOZ_len
    hO1_le hO2_le hO3_le hO1s hO2e with
    ⟨P1, P2, P3, σ, hP1l, hP2l, hP3l, hσ_P1, hσ_P2, hσ_P3, hσ_s, hσ_e, hP_zero⟩
  have hP_df := hP_zero f_df hZ_df
  have hP_eb := hP_zero f_eb hZ_eb
  have hP_ec := hP_zero f_ec hZ_ec
  exact ⟨⟨l₁, l₂, l₃, m0, m1, m2, C0, C1, C2, P1, P2, P3, σ,
    hl1_2, hl2_2, hl3_2, hl_sum, hP1l, hP2l, hP3l, hσ_P1, hσ_P2, hσ_P3, hσ_s, hσ_e, hC_app,
    by dsimp only [m0]; clear * - ; omega,
    by dsimp only [m1]; clear * - ; omega,
    by dsimp only [m2]; clear * - ; omega,
    by rw [hP_df.1]; dsimp only [l₁, l₂, l₃, B0, B1, B2] at hl_sum ⊢; clear * - hl_sum hpq hqt htM; omega,
    by rw [hP_df.2.1]; dsimp only [l₁, l₂, l₃, B0, B1, B2] at hl_sum ⊢; clear * - hl_sum hpq hqt htM; omega,
    by rw [hP_df.2.2]; dsimp only [l₁, l₂, l₃, B0, B1, B2] at hl_sum ⊢; clear * - hl_sum hpq hqt htM; omega,
    by dsimp only [m0, m1, m2]; clear * - hsum_ec hc1_sum; omega,
    by rw [hP_eb.1]; clear * - hsum_eb hC2_eq; omega,
    by rw [hP_eb.2.1]; clear * - hsum_eb hC0_eq; omega,
    by rw [hP_eb.2.2]; clear * - hsum_eb hC1_eq; omega,
    by rw [hP_ec.1]; dsimp only [m0, m1]; clear * - ; omega,
    by rw [hP_ec.2.1]; dsimp only [m1, m2]; clear * - ; omega,
    by rw [hP_ec.2.2]; dsimp only [m2, m0]; clear * - ; omega,
    by rw [hP_eb.1, hP_ec.1]; dsimp only [m0, m1]; clear * - hC0_eq hC0_ls hC1_ls; omega,
    by rw [hP_eb.2.1, hP_ec.2.1]; dsimp only [m1, m2]; clear * - hC1_eq hC1_ls hC2_ls; omega,
    by rw [hP_eb.2.2, hP_ec.2.2]; dsimp only [m2, m0]; clear * - hC2_eq hC2_ls hC0_ls; omega,
    by dsimp only [m0, m1, m2]; clear * - hC0_ls hC1_ls hC2_ls hC_sum hC_len hec_tot hsum_ec hc1_sum; omega⟩⟩

private lemma s5_t_lt_M_f_sums {M : ℕ} (hM3 : 3 ≤ M)
    (b_cur c_in : List S5Item) (eb_int ec_int : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1) :
    (∑ u : Fin (M - 1), eb_int[u.val]'(by omega)) = eb_int.sum ∧
    (∑ u : Fin (M - 1), ec_int[u.val]'(by omega)) = ec_int.sum ∧
    ((b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF) +
      (∑ u : Fin (M - 1), ((b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF)) =
      s5ItemsDF b_cur + s5ItemsDF c_in := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hebl]
  · rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hecl]
  · have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
      cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
    have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
      cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
    have h1 : (∑ u : Fin (M - 1), (b_cur[u.val + 1]'(by omega)).dF) = (b_cur.tail.map S5Item.dF).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hblen, List.getElem_tail]
    have h2 : (∑ u : Fin (M - 1), (c_in[u.val + 1]'(by omega)).dF) = (c_in.tail.map S5Item.dF).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hclen, List.getElem_tail]
    have h3 : s5ItemsDF b_cur = (b_cur[0]'(by omega)).dF + (b_cur.tail.map S5Item.dF).sum := by
      dsimp only [s5ItemsDF]; conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have h4 : s5ItemsDF c_in = (c_in[0]'(by omega)).dF + (c_in.tail.map S5Item.dF).sum := by
      dsimp only [s5ItemsDF]; conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, h1, h2, h3, h4]; omega

private def s5TltMFace (l₁ l₂ : ℕ) {M : ℕ} (i : Fin M) : Fin 3 :=
  if i.val < l₁ then (0 : Fin 3) else if i.val < l₁ + l₂ - 1 then (1 : Fin 3) else (2 : Fin 3)

private lemma s5_t_lt_M_slice_identities {M l₁ l₂ l₃ : ℕ}
    (hM3 : 3 ≤ M) (hl1_2 : 2 ≤ l₁) (hl2_2 : 2 ≤ l₂) (hl3_2 : 2 ≤ l₃) (hl_sum : l₁ + l₂ + l₃ = M + 2)
    (P1 P2 P3 : List (Fin (M - 1))) (σ : Fin (M - 1) ≃ Fin (M - 1))
    (hP1l : P1.length = l₁ - 1) (hP2l : P2.length = l₂ - 1) (hP3l : P3.length = l₃ - 1)
    (hσ_P1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega))
    (hσ_P2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega))
    (hσ_P3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega))
    (e0 : ℕ) (f : Fin (M - 1) → ℕ) (fn : Fin M → ℕ)
    (hfn0 : fn ⟨0, by omega⟩ = e0)
    (hfn_pos : ∀ i : Fin M, (_ : i.val ≠ 0) → fn i = f (σ ⟨i.val - 1, by omega⟩)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), fn i) = (P1.map f).sum ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), fn i) = (P2.map f).sum ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), fn i) = (P3.map f).sum ∧
    (∑ i : Fin M, fn i) = e0 + ∑ u : Fin (M - 1), f u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← s5_filter_slice_sum (M := M) (a := 1) (k := l₁ - 1) (by clear * - hM3; omega) le_rfl
      (by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega) P1 σ hP1l (fun r hr => by simpa using hσ_P1 r hr) f]
    exact Finset.sum_congr (by ext i; simp; clear * - hl1_2; omega) (fun i hi => by
      simp at hi; exact hfn_pos i (by clear * - hi; omega))
  · rw [← s5_filter_slice_sum (M := M) (a := l₁) (k := l₂ - 1) (by clear * - hM3; omega) (by clear * - hl1_2; omega)
      (by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega) P2 σ hP2l (fun r hr => by simpa using hσ_P2 r hr) f]
    exact Finset.sum_congr (by ext i; simp; clear * - hl2_2; omega) (fun i hi => by
      simp at hi; exact hfn_pos i (by clear * - hi hl1_2; omega))
  · rw [← s5_filter_slice_sum (M := M) (a := l₁ + l₂ - 1) (k := l₃ - 1) (by clear * - hM3; omega)
      (by clear * - hl1_2 hl2_2; omega) (by clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega) P3 σ hP3l
      (fun r hr => by
        have heq : (⟨l₁ + l₂ - 1 - 1 + r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ : Fin (M - 1)) =
            ⟨l₁ + l₂ - 2 + r, by clear * - hr hl1_2 hl2_2 hl3_2 hl_sum; omega⟩ := by
          ext; simp; clear * - hl1_2 hl2_2; omega
        rw [heq]; exact hσ_P3 r hr) f]
    exact Finset.sum_congr (by ext i; simp; clear * - hl1_2 hl2_2 hl3_2 hl_sum; omega) (fun i hi => by
      simp at hi; exact hfn_pos i (by clear * - hi hl1_2 hl2_2; omega))
  · have hM1 : M = (M - 1) + 1 := by clear * - hM3; omega
    have h1 : (∑ i : Fin M, fn i) = fn ⟨0, by clear * - hM3; omega⟩ +
        ∑ u : Fin (M - 1), fn ⟨u.val + 1, by omega⟩ := by
      have := Fin.sum_univ_succ (fun i : Fin ((M - 1) + 1) => fn ⟨i.val, by omega⟩)
      have hl : (∑ i : Fin M, fn i) = ∑ i : Fin ((M - 1) + 1), fn ⟨i.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr hM1) _ _ (fun _ => rfl)
      rw [hl, this]; rfl
    rw [h1, hfn0]; congr 1
    have h2 : (∑ u : Fin (M - 1), fn ⟨u.val + 1, by omega⟩) = ∑ u : Fin (M - 1), f (σ u) :=
      Finset.sum_congr rfl (fun u _ => by
        rw [hfn_pos ⟨u.val + 1, by omega⟩ (by simp)]; congr 2)
    rw [h2]; exact Fintype.sum_equiv σ _ f (fun _ => rfl)

private lemma s5_t_lt_M_face_ops {M l₁ l₂ l₃ : ℕ}
    (hM3 : 3 ≤ M) (hl1_2 : 2 ≤ l₁) (hl2_2 : 2 ≤ l₂) (hl3_2 : 2 ≤ l₃) (hl_sum : l₁ + l₂ + l₃ = M + 2)
    (P1 P2 P3 : List (Fin (M - 1))) (σ : Fin (M - 1) ≃ Fin (M - 1))
    (hP1l : P1.length = l₁ - 1) (hP2l : P2.length = l₂ - 1) (hP3l : P3.length = l₃ - 1)
    (hσ_P1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega))
    (hσ_P2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega))
    (hσ_P3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega))
    (D_hub : ℕ) (f_df : Fin (M - 1) → ℕ) (g : Fin M → ℕ)
    (hg0 : g ⟨0, by omega⟩ = D_hub)
    (hg_pos : ∀ i : Fin M, (_ : i.val ≠ 0) → g i = f_df (σ ⟨i.val - 1, by omega⟩)) :
    (∑ i : Fin M, if s5TltMFace l₁ l₂ i = 0 then g i else 0) = D_hub + (P1.map f_df).sum ∧
    (∑ i : Fin M, if s5TltMFace l₁ l₂ i = 1 then g i else 0) = (P2.map f_df).sum ∧
    (∑ i : Fin M, if s5TltMFace l₁ l₂ i = 2 then g i else 0) = (P3.map f_df).sum := by
  rcases s5_t_lt_M_slice_identities hM3 hl1_2 hl2_2 hl3_2 hl_sum P1 P2 P3 σ hP1l hP2l hP3l
    hσ_P1 hσ_P2 hσ_P3 D_hub f_df g hg0 hg_pos with ⟨hs1, hs2, hs3, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs1, ← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun i : Fin M => s5TltMFace l₁ l₂ i = 0) =
        insert ⟨0, by clear * - hM3; omega⟩ (Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s5TltMFace]
      by_cases h1' : i.val < l₁
      · simp [h1']; clear * - h1' hl1_2; omega
      · by_cases h2' : i.val < l₁ + l₂ - 1
        · simp [h1', h2']; clear * - h1' hl1_2; omega
        · simp [h1', h2']; clear * - h1' hl1_2; omega
    rw [hflt, Finset.sum_insert (by simp), hg0]
  · rw [← hs2, ← Finset.sum_filter]
    have hflt1 : Finset.univ.filter (fun i : Fin M => s5TltMFace l₁ l₂ i = 1) =
        Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [s5TltMFace]
      split_ifs with h1' h2'
      · exact ⟨fun h => absurd h (by decide), fun h => by clear * - h1' h; omega⟩
      · exact ⟨fun _ => ⟨by clear * - h1'; omega, h2'⟩, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by clear * - h2' h; omega⟩
    rw [hflt1]
  · rw [← hs3, ← Finset.sum_filter]
    have hflt2 : Finset.univ.filter (fun i : Fin M => s5TltMFace l₁ l₂ i = 2) =
        Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [s5TltMFace]
      split_ifs with h1' h2'
      · exact ⟨fun h => absurd h (by decide), fun h => by clear * - h1' hl2_2 h; omega⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by clear * - h2' h; omega⟩
      · exact ⟨fun _ => by clear * - h2'; omega, fun _ => rfl⟩
    rw [hflt2]

private def s5PermItem {M : ℕ} (hM2 : 2 ≤ M) (L : List S5Item) (hL : L.length = M)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) (i : Fin M) : S5Item :=
  if _ : i.val = 0 then L[0]'(by omega)
  else L[(σ ⟨i.val - 1, by omega⟩).val + 1]'(by omega)

private def s5PermNat {M : ℕ} (hM2 : 2 ≤ M) (e0 : ℕ) (L : List ℕ) (hL : L.length = M - 1)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) (i : Fin M) : ℕ :=
  if _ : i.val = 0 then e0
  else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)

private lemma s5_t_lt_M_deg_eqs {M l₁ l₂ d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hl1_2 : 2 ≤ l₁) (hl2_2 : 2 ≤ l₂) (hbound : l₁ + l₂ - 2 < M)
    (b_cur c_in : List S5Item) (d_int eb_int ec_int : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (js je : Fin (M - 1)) (σ : Fin (M - 1) ≃ Fin (M - 1))
    (hσ_s : 0 < d_start → σ ⟨0, by omega⟩ = js)
    (hσ_e : 0 < d_end → σ ⟨l₁ + l₂ - 3, by omega⟩ = je)
    (hb0_eq : 3 + d_start + eb0 = (b_cur[0]'(by omega)).deg)
    (hc0_eq : 3 + d_end + ec0 = (c_in[0]'(by omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg) :
    (∀ i : Fin M, (if i.val = 0 then 3 else 2) +
      (∑ j : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end (fun u => d_int[(σ u).val]'(by omega)) i j) +
      s5PermNat (by omega) eb0 eb_int hebl σ i = (s5PermItem (by omega) b_cur hblen σ i).deg) ∧
    (∀ j : Fin M, (if j.val = 0 then 3 else 2) +
      (∑ i : Fin M, s5TltMDg (l₁ := l₁) (l₂ := l₂) d_start d_end (fun u => d_int[(σ u).val]'(by omega)) i j) +
      s5PermNat (by omega) ec0 ec_int hecl σ j = (s5PermItem (by omega) c_in hclen σ j).deg) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [s5TltMDg_row hl1_2 hl2_2 hbound]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, s5PermItem, s5PermNat]; exact hb0_eq
    · let u : Fin (M - 1) := ⟨i.val - 1, by omega⟩
      have hptu := (hpt (σ u).val (σ u).isLt).1
      simp only [hi0, ↓reduceDIte, ↓reduceIte, s5PermItem, s5PermNat]
      by_cases hie : i.val = l₁ + l₂ - 2
      · have hue : u = ⟨l₁ + l₂ - 3, by clear * - hl1_2 hl2_2 hbound; omega⟩ := by
          ext; simp [u, hie]; clear * - hl1_2 hl2_2; omega
        have hif : (if (σ u).val = je.val then d_end else 0) = d_end := by
          by_cases hde0 : d_end = 0
          · simp [hde0]
          · rw [hue, hσ_e (by clear * - hde0; omega)]; simp
        rw [if_pos hie]; rw [hif] at hptu; dsimp only [u] at hptu; clear * - hptu; omega
      · have hne : u ≠ ⟨l₁ + l₂ - 3, by clear * - hl1_2 hl2_2 hbound; omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [u] at this; clear * - this hie hi0 hl1_2 hl2_2; omega
        have hif : (if (σ u).val = je.val then d_end else 0) = 0 := by
          by_cases hde0 : d_end = 0
          · simp [hde0]
          · have h1 := hσ_e (by clear * - hde0; omega)
            have : (σ u).val ≠ je.val := fun heq => hne (σ.injective ((Fin.ext heq).trans h1.symm))
            simp [this]
        rw [if_neg hie, zero_add]; rw [hif] at hptu; dsimp only [u] at hptu; clear * - hptu; omega
  · rw [s5TltMDg_col hl1_2 hl2_2 hbound]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, s5PermItem, s5PermNat]; exact hc0_eq
    · let u : Fin (M - 1) := ⟨j.val - 1, by omega⟩
      have hptu := (hpt (σ u).val (σ u).isLt).2
      simp only [hj0, ↓reduceDIte, ↓reduceIte, s5PermItem, s5PermNat]
      by_cases hj1 : j.val = 1
      · have hus : u = ⟨0, by clear * - hM3; omega⟩ := by ext; simp [u, hj1]
        have hif : (if (σ u).val = js.val then d_start else 0) = d_start := by
          by_cases hds0 : d_start = 0
          · simp [hds0]
          · rw [hus, hσ_s (by clear * - hds0; omega)]; simp
        rw [if_pos hj1]; rw [hif] at hptu; dsimp only [u] at hptu; clear * - hptu; omega
      · have hne : u ≠ ⟨0, by clear * - hM3; omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [u] at this; clear * - this hj0 hj1; omega
        have hif : (if (σ u).val = js.val then d_start else 0) = 0 := by
          by_cases hds0 : d_start = 0
          · simp [hds0]
          · have h1 := hσ_s (by clear * - hds0; omega)
            have : (σ u).val ≠ js.val := fun heq => hne (σ.injective ((Fin.ext heq).trans h1.symm))
            simp [this]
        rw [if_neg hj1, zero_add]; rw [hif] at hptu; dsimp only [u] at hptu; clear * - hptu; omega

private lemma s5_t_lt_M_universal {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (htM : t < M)
    (b_cur c_in : List S5Item) (co : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hco_pos : ∀ y ∈ co, 2 ≤ y)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + co.length + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ + co.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        (co : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hp2
  have hM2 : 2 ≤ M := by clear * - hM3; omega
  rcases s5_diag_zero_hub b_cur c_in sr hM2 hblen hclen hbpw
    (fun it hit => (hb_all it hit).1) hb0 hcpw (fun it hit => (hc_all it hit).1) hc0 hend with
    ⟨d_start, d_end, js, je, d_int, eb_int, ec_int, eb0, ec0,
     hdil, hebl, hecl, hsr_sum, hb0_eq, hc0_eq, hpt, hbsum, hcsum, hjs_ne, _⟩
  have heb_tot : eb0 + eb_int.sum = co.length + c₁ := by clear * - hbsum hsum1; omega
  have hec_tot : ec0 + ec_int.sum + co.sum = co.length + b₁ := by clear * - hcsum hsum1 hsum2; omega
  let f_eb : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(by omega)
  let f_ec : Fin (M - 1) → ℕ := fun u => ec_int[u.val]'(by omega)
  let f_df : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF
  let D_hub := (b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF
  rcases s5_t_lt_M_f_sums hM3 b_cur c_in eb_int ec_int hblen hclen hebl hecl with
    ⟨heb_fin, hec_fin, hdf_fin⟩
  have heb_fin' : (∑ u : Fin (M - 1), f_eb u) = eb_int.sum := heb_fin
  have hec_fin' : (∑ u : Fin (M - 1), f_ec u) = ec_int.sum := hec_fin
  have hdf_fin' : D_hub + (∑ u : Fin (M - 1), f_df u) = s5ItemsDF b_cur + s5ItemsDF c_in := hdf_fin
  rcases s5_t_lt_M_build_slices_aux (b₁ := b₁) (c₁ := c₁) (eb0 := eb0) (ec0 := ec0) (D_hub := D_hub)
    hM3 hpq hqt htM co hco_pos f_eb f_ec f_df
    (by rw [heb_fin']; exact heb_tot) (by rw [hec_fin']; exact hec_tot)
    (by rw [hdf_fin']; clear * - hsum_f; omega) js je hjs_ne with ⟨S⟩
  let b_fn : Fin M → S5Item := s5PermItem hM2 b_cur hblen S.σ
  let c_fn : Fin M → S5Item := s5PermItem hM2 c_in hclen S.σ
  let eb_fn : Fin M → ℕ := s5PermNat hM2 eb0 eb_int hebl S.σ
  let ec_fn : Fin M → ℕ := s5PermNat hM2 ec0 ec_int hecl S.σ
  let d_fn : Fin (M - 1) → ℕ := fun u => d_int[(S.σ u).val]'(by omega)
  let dg : Fin M → Fin M → ℕ := s5TltMDg (l₁ := S.l₁) (l₂ := S.l₂) d_start d_end d_fn
  let faceOf : Fin M → Fin 3 := s5TltMFace S.l₁ S.l₂
  let wOps : Fin M → List (S5Op × Fin 3) := fun i => (b_fn i).ops.map (fun op => (op, faceOf i))
  let cOps : Fin M → List (S5Op × Fin 3) := fun j => (c_fn j).ops.map (fun op => (op, faceOf j))
  have hbound : S.l₁ + S.l₂ - 2 < M := by have := S.hl1_2; have := S.hl2_2; have := S.hl3_2; have := S.hl_sum; omega
  have hM_eq : M = S.l₁ + S.l₂ + S.l₃ - 2 := by have := S.hl1_2; have := S.hl2_2; have := S.hl3_2; have := S.hl_sum; omega
  rcases s5_t_lt_M_slice_identities hM3 S.hl1_2 S.hl2_2 S.hl3_2 S.hl_sum S.P1 S.P2 S.P3 S.σ S.hP1l S.hP2l S.hP3l
    S.hσ_P1 S.hσ_P2 S.hσ_P3 eb0 f_eb eb_fn (by simp [eb_fn, s5PermNat]) (fun i hi => by simp [eb_fn, s5PermNat, f_eb, hi]) with
    ⟨hSlice_eb1, hSlice_eb2, hSlice_eb3, hsum_eb_all⟩
  rcases s5_t_lt_M_slice_identities hM3 S.hl1_2 S.hl2_2 S.hl3_2 S.hl_sum S.P1 S.P2 S.P3 S.σ S.hP1l S.hP2l S.hP3l
    S.hσ_P1 S.hσ_P2 S.hσ_P3 ec0 f_ec ec_fn (by simp [ec_fn, s5PermNat]) (fun j hj => by simp [ec_fn, s5PermNat, f_ec, hj]) with
    ⟨hSlice_ec1, hSlice_ec2, hSlice_ec3, hsum_ec_all⟩
  rcases s5_t_lt_M_deg_eqs hM3 S.hl1_2 S.hl2_2 hbound b_cur c_in d_int eb_int ec_int
    hblen hclen hdil hebl hecl js je S.σ S.hσ_s S.hσ_e hb0_eq hc0_eq hpt with ⟨hdeg_b, hdeg_c⟩
  have hdg_tot : (∑ i : Fin M, ∑ j : Fin M, dg i j) = sr := by
    rw [s5TltMDg_tot S.hl1_2 S.hl2_2 hbound]
    have hd_eq : (∑ u : Fin (M - 1), d_fn u) = d_int.sum := by
      rw [Fintype.sum_equiv S.σ _ (fun v => d_int[v.val]'(by omega)) (fun _ => rfl)]
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [hdil]
    rw [hd_eq]; exact hsr_sum
  have hOps_face : ∀ r : Fin 3,
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum) =
      ∑ i : Fin M, if faceOf i = r then (b_fn i).dF + (c_fn i).dF else 0 := fun r => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have haux : ∀ (L : List S5Op) (t0 : Fin 3),
        ((L.map (fun op => (op, t0))).map (fun z => if z.2 = r then s5OpDF z.1 else 0)).sum =
        if t0 = r then s5OpsDF L else 0 := fun L t0 => by
      induction L with
      | nil => simp [s5OpsDF]
      | cons op rest ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
    dsimp only [wOps, cOps]; rw [haux, haux]; split_ifs <;> simp [S5Item.dF]
  rcases s5_t_lt_M_face_ops hM3 S.hl1_2 S.hl2_2 S.hl3_2 S.hl_sum S.P1 S.P2 S.P3 S.σ S.hP1l S.hP2l S.hP3l
    S.hσ_P1 S.hσ_P2 S.hσ_P3 D_hub f_df (fun i => (b_fn i).dF + (c_fn i).dF)
    (by simp [D_hub, b_fn, c_fn, s5PermItem]) (fun i hi => by simp [b_fn, c_fn, s5PermItem, f_df, hi]) with
    ⟨hF0_ops, hF1_ops, hF2_ops⟩
  have hds_b : (∑ i : Fin M, (b_fn i).ds) = s5ItemsDS b_cur :=
    (s5_perm_items_recombine hM2 b_cur hblen S.σ S5Item.ds).2
  have hds_c : (∑ j : Fin M, (c_fn j).ds) = s5ItemsDS c_in :=
    (s5_perm_items_recombine hM2 c_in hclen S.σ S5Item.ds).2
  have hbext_b : (∑ i : Fin M, (b_fn i).bExt) = s5ItemsBExt b_cur :=
    (s5_perm_items_recombine hM2 b_cur hblen S.σ S5Item.bExt).2
  have hbext_c : (∑ j : Fin M, (c_fn j).bExt) = s5ItemsBExt c_in :=
    (s5_perm_items_recombine hM2 c_in hclen S.σ S5Item.bExt).2
  have hcext_b : (∑ i : Fin M, (b_fn i).cExt) = s5ItemsCExt b_cur :=
    (s5_perm_items_recombine hM2 b_cur hblen S.σ S5Item.cExt).2
  have hcext_c : (∑ j : Fin M, (c_fn j).cExt) = s5ItemsCExt c_in :=
    (s5_perm_items_recombine hM2 c_in hclen S.σ S5Item.cExt).2
  have hbw_ms : (List.ofFn (fun i : Fin M => (b_fn i).deg + (b_fn i).dbw) : Multiset ℕ) = s5ItemsWMs b_cur :=
    (s5_perm_items_recombine hM2 b_cur hblen S.σ (fun it => it.deg + it.dbw)).1
  have hbc_ms : (List.ofFn (fun j : Fin M => (c_fn j).deg + (c_fn j).dbc) : Multiset ℕ) = s5ItemsCMs c_in :=
    (s5_perm_items_recombine hM2 c_in hclen S.σ (fun it => it.deg + it.dbc)).1
  have hC_ms : (S.C0 : Multiset ℕ) + (S.C1 : Multiset ℕ) + (S.C2 : Multiset ℕ) = (co : Multiset ℕ) := by
    have h := congrArg (fun L : List ℕ => (L : Multiset ℕ)) S.hC_app
    simpa only [← Multiset.coe_add] using h
  have hC_len : S.C0.length + S.C1.length + S.C2.length = co.length := by
    have h := congrArg List.length S.hC_app
    simpa only [List.length_append] using h
  rcases s5_thetaWB_finish (d := d) (l₁ := S.l₁) (l₂ := S.l₂) (l₃ := S.l₃) (M := M) (p := p) (q := q)
    (t := t) (m0 := S.m0) (m1 := S.m1) (m2 := S.m2) (c1 := c₁)
    (by have := S.hl1_2; omega) (by have := S.hl2_2; omega) (by have := S.hl3_2; omega) hM_eq b_fn c_fn
    (fun i => by dsimp only [b_fn, s5PermItem]; split_ifs <;> exact hb_all _ (List.getElem_mem _))
    (fun j => by dsimp only [c_fn, s5PermItem]; split_ifs <;> exact hc_all _ (List.getElem_mem _))
    dg
    (fun i j hpos => by
      dsimp only [dg, s5TltMDg] at hpos; split_ifs at hpos with h1 h2 h3
      · exact Or.inr (Or.inr (Or.inl ⟨S.hl1_2, Or.inl h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S.hl2_2, Or.inr h2⟩)))
      · exact Or.inl h3
      · clear * - hpos; omega)
    eb_fn ec_fn hdeg_b hdeg_c
    wOps cOps (fun i => by simp [wOps, List.map_map, Function.comp_def])
    (fun j => by simp [cOps, List.map_map, Function.comp_def])
    (fun i op hop => by
      rcases List.mem_map.mp hop with ⟨o, _, rfl⟩
      dsimp only [s5ThetaTouch, faceOf, s5TltMFace]
      by_cases hi0 : i.val = 0
      · exact Or.inl hi0
      · split_ifs with h1 h2
        · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1; omega, h2, Or.inl rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by clear * - h2; omega, Or.inl rfl⟩)))
    (fun j op hop => by
      rcases List.mem_map.mp hop with ⟨o, _, rfl⟩
      dsimp only [s5ThetaTouch, faceOf, s5TltMFace]
      by_cases hj0 : j.val = 0
      · exact Or.inl hj0
      · split_ifs with h1 h2
        · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1; omega, h2, Or.inl rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by clear * - h2; omega, Or.inl rfl⟩)))
    (C0 := (S.C0 : Multiset ℕ)) (C1 := (S.C1 : Multiset ℕ)) (C2 := (S.C2 : Multiset ℕ))
    (fun y hy => by have := hco_pos y (by rw [← S.hC_app]; simp [Multiset.mem_coe.mp hy]); clear * - this; omega)
    (fun y hy => by have := hco_pos y (by rw [← S.hC_app]; simp [Multiset.mem_coe.mp hy]); clear * - this; omega)
    (fun y hy => by have := hco_pos y (by rw [← S.hC_app]; simp [Multiset.mem_coe.mp hy]); clear * - this; omega)
    (by simpa using S.hS0) (by simpa using S.hS1) (by simpa using S.hS2)
    (by rw [add_assoc (S.l₁ + S.l₃ - 1), hOps_face 0, hF0_ops]; exact S.hF0_eq)
    (by rw [add_assoc (S.l₁ + S.l₂ - 1), hOps_face 1, hF1_ops]; exact S.hF1_eq)
    (by rw [add_assoc (S.l₂ + S.l₃ - 1), hOps_face 2, hF2_ops]; exact S.hF2_eq)
    (by rw [hsum_eb_all, heb_fin']; simp only [Multiset.coe_card]; clear * - heb_tot hC_len; omega)
    (by rw [hsum_ec_all]; simp only [Multiset.sum_coe]; exact S.hsc_eq)
    (by rw [hSlice_eb1, hsum_eb_all]; simp only [Multiset.coe_card]; exact S.hb1_eq)
    (by rw [hSlice_eb2, hsum_eb_all]; simp only [Multiset.coe_card]; exact S.hb2_eq)
    (by rw [hSlice_eb3, hsum_eb_all]; simp only [Multiset.coe_card]; exact S.hb3_eq)
    (by rw [hSlice_ec1]; simp only [Multiset.sum_coe]; exact S.hc1_eq)
    (by rw [hSlice_ec2]; simp only [Multiset.sum_coe]; exact S.hc2_eq)
    (by rw [hSlice_ec3]; simp only [Multiset.sum_coe]; exact S.hc3_eq)
    (by rw [hSlice_eb1, hSlice_ec1]; simp only [Multiset.sum_coe, Multiset.coe_card]; exact S.hbc1_eq)
    (by rw [hSlice_eb2, hSlice_ec2]; simp only [Multiset.sum_coe, Multiset.coe_card]; exact S.hbc2_eq)
    (by rw [hSlice_eb3, hSlice_ec3]; simp only [Multiset.sum_coe, Multiset.coe_card]; exact S.hbc3_eq)
    (by rw [hdg_tot, hds_b, hds_c]; clear * - hd; omega) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  rw [hdg_tot, hds_b, hds_c] at hfx
  rw [hbw_ms, hbext_b, hbext_c] at hfy
  rw [hbc_ms, hcext_b, hcext_c, hC_ms] at hfz
  simp only [Multiset.coe_card] at hfy
  rw [S.hrep_b1] at hfy
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]; abel
  · rw [hfz]; abel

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

private def s5LexItems (a b : S5Item) : Prop :=
  a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)

private lemma s5InsertItem_pairwise_lex (x : S5Item) (L : List S5Item)
    (hpw : List.Pairwise s5LexItems L) :
    List.Pairwise s5LexItems (s5InsertItem x L) := by
  induction L with
  | nil => simp [s5InsertItem]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    have hpw' := ih htl
    simp only [s5InsertItem]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · have h1 := hhd z hzt
        dsimp only [s5LexItems] at h h1 ⊢
        omega
    · refine List.pairwise_cons.mpr ⟨?_, hpw'⟩
      intro z hz
      have hm : z ∈ (s5InsertItem x tl : Multiset S5Item) := Multiset.mem_coe.mpr hz
      have hpw_deg : List.Pairwise (fun a b => a.deg ≥ b.deg) tl :=
        htl.imp (fun {a b} hab => by dsimp only [s5LexItems] at hab; omega)
      rw [(s5InsertItem_props x tl hpw_deg).2.1] at hm
      rcases Multiset.mem_cons.mp hm with rfl | hzt
      · dsimp only [s5LexItems] at h ⊢; omega
      · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma s5SortItems_pairwise_lex (L : List S5Item) :
    List.Pairwise s5LexItems (s5SortItems L) := by
  induction L with
  | nil => simp [s5SortItems]
  | cons x rest ih => exact s5InsertItem_pairwise_lex x (s5SortItems rest) ih

private lemma s5_b4_list_exists_two_min_by {α : Type*} (L : List α) (h3 : 3 ≤ L.length) (f : α → ℕ) :
    ∃ (jh jp jt : ℕ) (hjh : jh < L.length) (hjp : jp < L.length) (hjt : jt < L.length),
      jh ≠ jp ∧ jh ≠ jt ∧ jp ≠ jt ∧
      f (L[jh]'hjh) ≤ f (L[jp]'hjp) ∧ f (L[jp]'hjp) ≤ f (L[jt]'hjt) ∧
      ∀ k (hk : k < L.length), k ≠ jh → k ≠ jp → f (L[jp]'hjp) ≤ f (L[k]'hk) := by
  have hmin_fin : ∀ (S : List (Fin L.length)), S ≠ [] →
      ∃ m ∈ S, ∀ x ∈ S, f (L[m.val]'m.isLt) ≤ f (L[x.val]'x.isLt) := by
    intro S; induction S with
    | nil => intro h; exact (h rfl).elim
    | cons a r ih =>
      intro _
      cases r with
      | nil => exact ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact le_rfl⟩
      | cons b t =>
        rcases ih (by simp) with ⟨m, hm, hle⟩
        by_cases h : f (L[a.val]'a.isLt) ≤ f (L[m.val]'m.isLt)
        · exact ⟨a, by simp, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr; exact le_rfl; exact le_trans h (hle x hr)⟩
        · exact ⟨m, List.mem_cons_of_mem _ hm, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr; omega; exact hle x hr⟩
  have hne0 : (List.finRange L.length) ≠ [] := by
    intro h; have := congrArg List.length h; simp only [List.length_finRange, List.length_nil] at this; omega
  rcases hmin_fin (List.finRange L.length) hne0 with ⟨u1, _, hu1_min⟩
  let S1 := (List.finRange L.length).filter (fun x => decide (x ≠ u1))
  have hne1 : S1 ≠ [] := by
    intro h
    have hmem : ∀ x : Fin L.length, x = u1 := fun x => by
      by_contra hne; have : x ∈ S1 := List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hne]⟩
      rw [h] at this; simp at this
    have h01 : (⟨0, by omega⟩ : Fin L.length) = ⟨1, by omega⟩ := (hmem _).trans (hmem _).symm
    have := congrArg Fin.val h01; simp at this
  rcases hmin_fin S1 hne1 with ⟨u2, hu2_in, hu2_min⟩
  have hne12 : u1.val ≠ u2.val := fun he => by
    have h := (List.mem_filter.mp hu2_in).2; simp [Fin.ext he] at h
  have hex3 : ∃ u3 : Fin L.length, u3 ≠ u1 ∧ u3 ≠ u2 := by
    by_contra hno; push Not at hno
    have h0 := hno ⟨0, by omega⟩; have h1 := hno ⟨1, by omega⟩; have h2 := hno ⟨2, by omega⟩
    have hv0 : u1.val = 0 ∨ u2.val = 0 := by by_cases h : (⟨0, by omega⟩ : Fin L.length) = u1; left; exact (congrArg Fin.val h).symm; right; exact (congrArg Fin.val (h0 h)).symm
    have hv1 : u1.val = 1 ∨ u2.val = 1 := by by_cases h : (⟨1, by omega⟩ : Fin L.length) = u1; left; exact (congrArg Fin.val h).symm; right; exact (congrArg Fin.val (h1 h)).symm
    have hv2 : u1.val = 2 ∨ u2.val = 2 := by by_cases h : (⟨2, by omega⟩ : Fin L.length) = u1; left; exact (congrArg Fin.val h).symm; right; exact (congrArg Fin.val (h2 h)).symm
    omega
  rcases hex3 with ⟨u3, hne31, hne32⟩
  have hu3_in : u3 ∈ S1 := List.mem_filter.mpr ⟨List.mem_finRange u3, by simp [hne31]⟩
  exact ⟨u1.val, u2.val, u3.val, u1.isLt, u2.isLt, u3.isLt, hne12,
    fun h => hne31 (Fin.ext h.symm), fun h => hne32 (Fin.ext h.symm),
    hu1_min u2 (List.mem_finRange u2), hu2_min u3 hu3_in,
    fun k hk h1 _ => hu2_min ⟨k, hk⟩ (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [Fin.ext_iff, h1]⟩)⟩

private lemma list_foldr_max_ge_mem (L : List ℕ) (x : ℕ) (hx : x ∈ L) :
    x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons a tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private lemma s5_headD_eq_getElem0 (L : List S5Item) (h : 0 < L.length) :
    (L.headD ⟨3, []⟩).deg = (L[0]'h).deg := by
  cases L with
  | nil => simp at h
  | cons _ _ => rfl

private noncomputable instance instDecEqS5Item : DecidableEq S5Item :=
  Classical.decEq S5Item

private lemma s5_desc_filter_ge3_prefix (L : List S5Item)
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
    (hge2 : ∀ it ∈ L, 2 ≤ it.deg) :
    let k := (L.filter (fun it => decide (3 ≤ it.deg))).length
    ∀ i (hi : i < L.length), 3 ≤ (L[i]'hi).deg ↔ i < k := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hdom, htl_pw⟩
    have hge2_tl : ∀ it ∈ tl, 2 ≤ it.deg := fun it hit => hge2 it (by simp [hit])
    have ih1 := ih htl_pw hge2_tl
    dsimp only at ih1 ⊢
    intro i hi
    by_cases ha3 : 3 ≤ a.deg
    · have hk_eq : ((a :: tl).filter (fun it => decide (3 ≤ it.deg))).length =
          (tl.filter (fun it => decide (3 ≤ it.deg))).length + 1 := by
        simp [ha3]
      cases i with
      | zero => simp [ha3]
      | succ j =>
        simp only [List.getElem_cons_succ, hk_eq]
        have := ih1 j (by simp at hi; omega)
        clear * - this; omega
    · have hk_eq : ((a :: tl).filter (fun it => decide (3 ≤ it.deg))).length = 0 := by
        have hnil : tl.filter (fun it => decide (3 ≤ it.deg)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; simp only [decide_eq_true_eq]
          have := hdom x hx; clear * - ha3 this; omega
        simp [ha3, hnil]
      rw [hk_eq]
      cases i with
      | zero => simp [ha3]
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hle := hdom (tl[j]'(by simp at hi; omega)) (List.getElem_mem _)
        constructor
        · intro h3; clear * - ha3 hle h3; omega
        · intro hlt; omega

private lemma s5_sum_sub2_le3 (L : List S5Item)
    (hge2 : ∀ it ∈ L, 2 ≤ it.deg) (hle3 : ∀ it ∈ L, it.deg ≤ 3) :
    (L.map (fun it => it.deg - 2)).sum =
      (L.filter (fun it => decide (3 ≤ it.deg))).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha2 := hge2 a (by simp)
    have ha3 := hle3 a (by simp)
    have htl := ih (fun x hx => hge2 x (by simp [hx])) (fun x hx => hle3 x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.filter_cons, htl]
    by_cases h3 : 3 ≤ a.deg
    · simp only [h3, decide_true, ↓reduceIte, List.length_cons]; clear * - ha2 ha3 h3; omega
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]; clear * - ha2 ha3 h3; omega

private lemma s5_dcapInt_ge_min_ge3 {M : ℕ} (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) :
    min (b_cur.tail.filter (fun it => decide (3 ≤ it.deg))).length
        (c_in.tail.filter (fun it => decide (3 ≤ it.deg))).length ≤
      s5DcapInt b_cur c_in := by
  have hbt_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur.tail := by
    cases b_cur with | nil => simp | cons _ tl => exact (List.pairwise_cons.mp hbpw).2
  have hct_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in.tail := by
    cases c_in with | nil => simp | cons _ tl => exact (List.pairwise_cons.mp hcpw).2
  have hbt2 : ∀ it ∈ b_cur.tail, 2 ≤ it.deg := fun it hit => hb2 it (List.mem_of_mem_tail hit)
  have hct2 : ∀ it ∈ c_in.tail, 2 ≤ it.deg := fun it hit => hc2 it (List.mem_of_mem_tail hit)
  have hbp := s5_desc_filter_ge3_prefix b_cur.tail hbt_pw hbt2
  have hcp := s5_desc_filter_ge3_prefix c_in.tail hct_pw hct2
  set kb := (b_cur.tail.filter (fun it => decide (3 ≤ it.deg))).length
  set kc := (c_in.tail.filter (fun it => decide (3 ≤ it.deg))).length
  have hbtl : b_cur.tail.length = M - 1 := by simp [hblen]
  have hctl : c_in.tail.length = M - 1 := by simp [hclen]
  have hzipl : (b_cur.tail.zip c_in.tail).length = M - 1 := by simp [hbtl, hctl]
  have hkb_le : kb ≤ M - 1 := by
    have := List.length_filter_le (fun it : S5Item => decide (3 ≤ it.deg)) b_cur.tail
    clear * - this hbtl; omega
  have hkc_le : kc ≤ M - 1 := by
    have := List.length_filter_le (fun it : S5Item => decide (3 ≤ it.deg)) c_in.tail
    clear * - this hctl; omega
  have hge_ofFn : min kb kc ≤
      (List.ofFn (fun i : Fin (M - 1) =>
        min ((b_cur.tail[i.val]'(by omega)).deg - 2) ((c_in.tail[i.val]'(by omega)).deg - 2))).sum := by
    rw [List.sum_ofFn]
    have h1 : min kb kc = ∑ i : Fin (M - 1), if i.val < min kb kc then 1 else 0 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun i : Fin (M - 1) => i.val < min kb kc)).card = min kb kc := by
        have hbij : Finset.univ.filter (fun i : Fin (M - 1) => i.val < min kb kc) =
            Finset.image (fun j : Fin (min kb kc) => (⟨j.val, by clear * - j hkb_le hkc_le; omega⟩ : Fin (M - 1)))
              Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
        simp
      exact hcard.symm
    rw [h1]
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs with hi
    · have hb3 : 3 ≤ (b_cur.tail[i.val]'(by omega)).deg := (hbp i.val (by omega)).mpr (by clear * - hi; omega)
      have hc3 : 3 ≤ (c_in.tail[i.val]'(by omega)).deg := (hcp i.val (by omega)).mpr (by clear * - hi; omega)
      clear * - hb3 hc3; omega
    · omega
  have heq : s5DcapInt b_cur c_in =
      (List.ofFn (fun i : Fin (M - 1) =>
        min ((b_cur.tail[i.val]'(by omega)).deg - 2) ((c_in.tail[i.val]'(by omega)).deg - 2))).sum := by
    dsimp only [s5DcapInt]; congr 1
    apply List.ext_getElem
    · simp [hzipl]
    · intro i hi1 hi2; simp [List.getElem_zip]
  rw [heq]; exact hge_ofFn

private lemma s5_originC_hend {M sr c₁ : ℕ} (b_cur c_in : List S5Item) (co : List ℕ)
    (hM3 : 3 ≤ M) (hc1 : 1 ≤ c₁) (hco_ne : co ≠ [])
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg)
    (hb0_34 : (b_cur[0]'(by omega)).deg = 3 ∨ (b_cur[0]'(by omega)).deg = 4)
    (hbtl_le3 : ∀ z ∈ b_cur.tail, z.deg ≤ 3)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + co.length + c₁)
    (hsr_cap : sr ≤ (c_in.tail.filter (fun it => decide (3 ≤ it.deg))).length +
      min ((c_in[0]'(by omega)).deg - 3) 1) :
    sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in := by
  have hco1 : 1 ≤ co.length := by cases co with | nil => exact absurd rfl hco_ne | cons _ _ => simp
  set kb := (b_cur.tail.filter (fun it => decide (3 ≤ it.deg))).length
  set kc := (c_in.tail.filter (fun it => decide (3 ≤ it.deg))).length
  have hdcap_ge : min kb kc ≤ s5DcapInt b_cur c_in :=
    s5_dcapInt_ge_min_ge3 b_cur c_in hblen hclen hbpw hb2 hcpw hc2
  have hkb_eq : ((b_cur[0]'(by omega)).deg - 3) + kb = sr + co.length + c₁ := by
    have hsub := list_sum_sub2_items b_cur hb2
    rcases List.exists_cons_of_ne_nil (by intro h; simp [h] at hblen; omega : b_cur ≠ []) with ⟨b0, btl, hbc⟩
    have hb0_eq : (b_cur[0]'(by omega)).deg = b0.deg := by simp [hbc]
    rw [hb0_eq]
    have htl2 : ∀ it ∈ btl, 2 ≤ it.deg := fun it hit => hb2 it (by rw [hbc]; simp [hit])
    have htl3 : ∀ it ∈ btl, it.deg ≤ 3 := fun it hit => hbtl_le3 it (by rw [hbc]; exact hit)
    have hb0_2 := hb2 b0 (by rw [hbc]; simp)
    have hsub_tl := s5_sum_sub2_le3 btl htl2 htl3
    have hb0_34' : b0.deg = 3 ∨ b0.deg = 4 := by rwa [hb0_eq] at hb0_34
    have hkb_def : kb = (btl.filter (fun it => decide (3 ≤ it.deg))).length := by simp [kb, hbc]
    simp only [hbc, List.map_cons, List.sum_cons, List.length_cons] at hsub hsum1 hblen
    rw [hkb_def, ← hsub_tl]
    clear * - hsub hsum1 hblen hb0_2 hb0_34'; omega
  have hkb_ge : sr + 1 ≤ kb := by clear * - hkb_eq hb0_34 hco1 hc1; omega
  by_cases hle : sr ≤ kc
  · clear * - hle hkb_ge hdcap_ge; omega
  · have hkc_eq : kc + 1 = sr := by clear * - hle hsr_cap; omega
    have hc0_ge4 : 4 ≤ (c_in[0]'(by omega)).deg := by clear * - hle hsr_cap; omega
    have hbt_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur.tail := by
      cases b_cur with | nil => simp | cons _ tl => exact (List.pairwise_cons.mp hbpw).2
    have hct_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in.tail := by
      cases c_in with | nil => simp | cons _ tl => exact (List.pairwise_cons.mp hcpw).2
    have hbp := s5_desc_filter_ge3_prefix b_cur.tail hbt_pw (fun x hx => hb2 x (List.mem_of_mem_tail hx))
    have hcp := s5_desc_filter_ge3_prefix c_in.tail hct_pw (fun x hx => hc2 x (List.mem_of_mem_tail hx))
    have hbtl : b_cur.tail.length = M - 1 := by simp [hblen]
    have hctl : c_in.tail.length = M - 1 := by simp [hclen]
    have hkb_le : kb ≤ M - 1 := by
      have := List.length_filter_le (fun it : S5Item => decide (3 ≤ it.deg)) b_cur.tail
      clear * - this hbtl; omega
    have hkc_lt : kc < M - 1 := by clear * - hkc_eq hkb_ge hkb_le; omega
    have hb_at : 3 ≤ (b_cur.tail[kc]'(by omega)).deg := (hbp kc (by omega)).mpr (by clear * - hkc_eq hkb_ge; omega)
    have hc_at : ¬ (3 ≤ (c_in.tail[kc]'(by omega)).deg) := by
      intro h; have := (hcp kc (by omega)).mp h; omega
    have hc_at2 : (c_in.tail[kc]'(by omega)).deg = 2 := by
      have := hc2 (c_in.tail[kc]'(by omega)) (List.mem_of_mem_tail (List.getElem_mem _))
      clear * - this hc_at; omega
    have hmem_zip : (b_cur.tail[kc]'(by omega), c_in.tail[kc]'(by omega)) ∈ b_cur.tail.zip c_in.tail := by
      have hlenz : kc < (b_cur.tail.zip c_in.tail).length := by simp [hbtl, hctl, hkc_lt]
      have hget : (b_cur.tail.zip c_in.tail)[kc]'hlenz = (b_cur.tail[kc]'(by omega), c_in.tail[kc]'(by omega)) := by
        simp [List.getElem_zip]
      rw [← hget]; exact List.getElem_mem hlenz
    have hmax_eb : 1 ≤ ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0 := by
      have hle_m := list_foldr_max_ge_mem ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg))
        ((b_cur.tail[kc]'(by omega)).deg - (c_in.tail[kc]'(by omega)).deg)
        (List.mem_map.mpr ⟨_, hmem_zip, rfl⟩)
      clear * - hle_m hb_at hc_at2; omega
    have hc_hd : (c_in.headD ⟨3, []⟩).deg = (c_in[0]'(by omega)).deg :=
      s5_headD_eq_getElem0 c_in (by omega)
    have hend_ge1 : 1 ≤ s5EndCap b_cur c_in := by
      dsimp only [s5EndCap]; rw [hc_hd]; clear * - hc0_ge4 hmax_eb; omega
    clear * - hdcap_ge hend_ge1 hkc_eq hkb_ge; omega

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
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 = 1) →
        ∀ z ∈ b_cur, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_cur, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) →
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
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 = 1) →
          ∀ z ∈ b_fin, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_fin, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) ∧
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
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hb_d2
    have hco_nil : co = [] := List.eq_nil_of_length_eq_zero hlen
    subst hco_nil
    exact ⟨b_cur, [], b₁, sr, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
      hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv, hb_d2, le_rfl, id, Or.inl rfl, rfl⟩
  | succ n ih =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr hlen hM3 hc1 hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hb_d2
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
          hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv, hb_d2, le_rfl, id,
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
                hdeg2_inv, hb_d2, le_rfl, id, Or.inr (Or.inr fun _ => ?_), hfold⟩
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
              have hb_d2' : (∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) →
                  ∀ z ∈ b_next, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_next, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1 := by
                have hmem_bn : ∀ z, z ∈ b_next ↔ z = it0' ∨ z ∈ it1 :: b_tl2 := fun z => by
                  rw [← Multiset.mem_coe, hbn_ms, Multiset.mem_cons, Multiset.mem_coe]
                have hdf0' : attDF it0'.2 = (y - k) + attDF it0.2 := by simp [it0', attDF]
                have hdom_drop : it0'.1 = 2 → ∃ w ∈ it1 :: b_tl2, 3 ≤ w.1 ∧ attDF it0.2 ≤ attDF w.2 := fun h2 => by
                  have hmk3 : ¬ ((5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2) := by
                    intro hc; dsimp only [max_k] at hkmk; rw [if_pos hc] at hkmk; dsimp only [it0'] at h2; clear * - hkmk h2 h0_ge4; omega
                  by_cases heq : it1.1 = it0.1
                  · have hlex := (List.pairwise_cons.mp hbpw).1 it1 (by simp)
                    exact ⟨it1, by simp, by clear * - heq h0_ge4; omega, by dsimp only [s5LexStage1] at hlex; clear * - hlex heq; omega⟩
                  · have h04 : it0.1 = 4 ∧ it1.1 ≤ 3 := by
                      have := h0_dom it1 (by simp); clear * - hmk3 h0_ge4 heq this; omega
                    have h1_ge3 : 3 ≤ it1.1 := by
                      by_contra hlt; have := (hb_all it1 (by simp)).1; exact hmk3 (Or.inr (by clear * - hlt this; omega))
                    by_cases h0z : attDF it0.2 = 0
                    · exact ⟨it1, by simp, h1_ge3, by clear * - h0z; omega⟩
                    · have hex : ∃ w ∈ it1 :: b_tl2, w.1 = 3 ∧ attDF it0.2 < attDF w.2 := by
                        by_contra hno; push Not at hno; exact hstop34 (Or.inr ⟨h04.1, h04.2, by clear * - h0z; omega, hno⟩)
                      rcases hex with ⟨w, hw_in, hw3, hwgt⟩
                      exact ⟨w, hw_in, by clear * - hw3; omega, by clear * - hwgt; omega⟩
                intro h1 z hz hz2
                have hit0'_1 := h1 it0' ((hmem_bn _).mpr (Or.inl rfl))
                have hyk1 : y - k = 1 := hit0'_1 (y, k) (by simp [it0'])
                have h1_prev : ∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1 := fun it hit p hp => by
                  rcases List.mem_cons.mp hit with rfl | htl
                  · exact hit0'_1 p (List.mem_cons_of_mem _ hp)
                  · exact h1 it ((hmem_bn _).mpr (Or.inr htl)) p hp
                rcases (hmem_bn z).mp hz with rfl | hz_tl
                · rcases hdom_drop hz2 with ⟨w, hw_in, hw3, hwle⟩
                  exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hw_in), hw3, by clear * - hdf0' hyk1 hwle; omega⟩
                · rcases hb_d2 h1_prev z (List.mem_cons_of_mem _ hz_tl) hz2 with h0 | ⟨w, hw_in, hw3, hwle⟩
                  · exact Or.inl h0
                  · rcases List.mem_cons.mp hw_in with rfl | hwtl
                    · by_cases h0'3 : 3 ≤ it0'.1
                      · exact Or.inr ⟨it0', (hmem_bn _).mpr (Or.inl rfl), h0'3, by clear * - hwle hdf0'; omega⟩
                      · have h0'2 : it0'.1 = 2 := by clear * - hit0'_ge2 h0'3; omega
                        rcases hdom_drop h0'2 with ⟨u, hu_in, hu3, hule⟩
                        exact Or.inr ⟨u, (hmem_bn u).mpr (Or.inr hu_in), hu3, by clear * - hwle hule; omega⟩
                    · exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hwtl), hw3, hwle⟩
              rcases ih b_next co_tl (b₁ - (y - 1 - k)) (sr - k) (by simp at hlen; omega)
                hM3 hc1 (by simp at hb_len hbn_len; omega) hbn_pw hbn_all hbn_head
                (List.pairwise_cons.mp hcopw).2 hco_tl_bd hcin hsum1' hsum2' hinv'
                hsrc' hY3' hatt_inv' hdeg2_inv' hb_d2' with
                ⟨b_fin, co_fin, b₁_fin, sr_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                 hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2, hf_bd2,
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
                hf_c.trans hms_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2, hf_bd2,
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

private lemma s5_stage1_setup_core {d p q t s : ℕ} {a b c : Multiset ℕ} {bL cL : List ℕ}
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
      ((st.1 : Multiset (ℕ × ℕ)) = (b1 : Multiset S5Item).map (fun it => (it.deg, it.dF))) ∧
      (∀ hne : b1 ≠ [], (b1.head hne).deg = (st.1.headD (3, 0)).1) ∧
      ((∀ it ∈ b1, ∀ op ∈ it.ops, s5OpDF op = 1) →
        ∀ z ∈ b1, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b1, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1) ∧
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
      (fun it hit _ => Or.inl (by simp [hbs1_zero_att it hit, attDF]))
      (fun _ it hit _ => Or.inl (by simp [hbs1_zero_att it hit, attDF])) with
    ⟨b_fin_raw, co1, b₁_fin, sr1, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
     hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, _, hf_src, hf_Y3, hf_att, hf_d2, hf_bd2, _, hf_b1pos, hf_term, hf_fold⟩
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
  have hst1_ms : (st.1 : Multiset (ℕ × ℕ)) = (b1 : Multiset S5Item).map (fun it => (it.deg, it.dF)) := by
    rw [hst1_eq, ← Multiset.map_coe, ← hb1_ms_u]
  have hb1_hd_eq_st : ∀ hne : b1 ≠ [], (b1.head hne).deg = (st.1.headD (3, 0)).1 := fun hne => by
    rw [hst1_eq, List.head_eq_getElem hne]
    rcases List.exists_cons_of_ne_nil hb1u_ne with ⟨a, r, hbu⟩
    have hhd_u : b1_unsort.head hb1u_ne = a := by simp [hbu]
    have h1 := hb1_hd_deg; rw [hhd_u] at h1
    change (s5SortItems b1_unsort)[0].deg = _
    rw [h1]; simp [hbu]
  have hb1_d2_le1 : (∀ it ∈ b1, ∀ op ∈ it.ops, s5OpDF op = 1) →
      ∀ z ∈ b1, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b1, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1 := fun h1 z hz hz2 => by
    have h1r : ∀ r ∈ b_fin_raw, ∀ p ∈ r.2, p.1 - p.2 = 1 := fun r hr p hp =>
      h1 (s5S1ToItem r) ((hb1_mem _).mpr ⟨r, hr, rfl⟩) (S5Op.partC p.1 p.2) (List.mem_map_of_mem hp)
    rcases (hb1_mem z).mp hz with ⟨r, hr, rfl⟩
    rw [(s5S1ToItem_props r).2.2.2.1]
    rcases hf_bd2 h1r r hr hz2 with h0 | ⟨w, hw, hw3, hwle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨s5S1ToItem w, (hb1_mem _).mpr ⟨w, hw, rfl⟩,
        by rw [(s5S1ToItem_props w).1]; exact hw3, by rw [(s5S1ToItem_props w).2.2.2.1]; exact hwle⟩
  refine ⟨b1, c_in, co1, b₁_fin, sr1, hM3, hb1_len, hcin_len, hcin_deg, hb1_lex, hb1_all, hb1_hd,
    hcin_lex, hcin_all, hcin_hd, fun h2 => by simpa [c_in] using hc_in_nu3,
    hcf_pw, fun y hy => ⟨(hcf_bd y hy).1, fun z hz => le_trans (hcf_bd y hy).2 (hcin_geY_item z hz)⟩,
    hf_b1pos hb1, hc1, hsum1_1, hsum2_1, hsum_f_1, hd_1, hcin_df0, hcin_ds0,
    hops_bd, hdeg2_Y, hf_src, fun hY => hf_Y3 (by
      have hne : c_in ≠ [] := by intro h; rw [h] at hcin_len; simp at hcin_len; omega
      have := hY hne; rw [hcin_last hne] at this; exact this),
    hstop_cond, by rw [hst_eq], by rw [hst_eq], hst1_mem, hu0_eq, hst1_ms, hb1_hd_eq_st, hb1_d2_le1, ?_⟩
  rintro ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, by rw [hy, hb_ms_back], by rw [hz, hc_ms_back], hxyz, htr⟩
  rw [hcin_ds0, add_zero, hsr_ds_eq] at hx
  rw [hx, ha_eq, Multiset.cons_swap t p, Multiset.cons_swap t q]

private lemma s5_b4_looped12_step_sim {c₁ b₁ sr : ℕ} (b_cur c_in : List S5Item) (co_tl : List ℕ)
    (hM3 : 3 ≤ b_cur.length) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hclen : c_in.length = b_cur.length)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hb_all : ∀ it ∈ b_cur, it.valid true)
    (hb0 : ∀ hne : b_cur ≠ [], (b_cur.head hne).deg = 3 ∨ (b_cur.head hne).deg = 4)
    (hb_tl3 : ∀ z ∈ b_cur.tail, z.deg ≤ 3)
    (hb0_dom : ∀ hne : b_cur ≠ [], ∀ z ∈ b_cur.tail, z.deg = 3 → z.dF ≤ (b_cur.head hne).dF)
    (hcpw_lex : List.Pairwise s5LexItems c_in) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc0 : ∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg)
    (hc_nu3 : 1 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1)
    (hco_bd : ∀ y ∈ (2 :: co_tl), 2 ≤ y ∧ ∀ z ∈ c_in, y ≤ z.deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * b_cur.length + 1) + sr + (co_tl.length + 1) + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + (2 + co_tl.sum) + c₁)
    (hgt : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1 < sr) :
    ∃ (b_next c_next : List S5Item),
      3 ≤ b_next.length ∧ b_next.length = b_cur.length - 1 ∧ c_next.length = b_next.length ∧
      List.Pairwise s5LexItems b_next ∧ (∀ it ∈ b_next, it.valid true) ∧
      (∀ hne : b_next ≠ [], (b_next.head hne).deg = (b_cur.head (by intro h; rw [h] at hM3; simp at hM3)).deg ∧
        (b_next.head hne).dF = (b_cur.head (by intro h; rw [h] at hM3; simp at hM3)).dF) ∧
      (∀ z ∈ b_next.tail, z.deg ≤ 3) ∧
      (∀ hne : b_next ≠ [], ∀ z ∈ b_next.tail, z.deg = 3 → z.dF ≤ (b_next.head hne).dF) ∧
      List.Pairwise s5LexItems c_next ∧ (∀ it ∈ c_next, it.valid false ∧ it.ops = []) ∧
      (∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg) ∧
      1 ≤ (c_next.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_next.headD ⟨3, []⟩).deg - 3) 1 ∧
      (∀ it ∈ c_next, it ∈ c_in) ∧
      c_in = c_next ++ [⟨2, []⟩] ∧
      (b_next.map S5Item.deg).sum = (2 * b_next.length + 1) + (sr - 1) + co_tl.length + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + co_tl.sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next = s5ItemsWMs b_cur + s5ItemsBExt b_cur ∧
      s5ItemsCMs c_next + (co_tl : Multiset ℕ) + s5ItemsCExt b_next =
        s5ItemsCMs c_in + ((2 :: co_tl : List ℕ) : Multiset ℕ) + s5ItemsCExt b_cur ∧
      (sr - 1) + s5ItemsDS b_next = sr + s5ItemsDS b_cur ∧
      s5ItemsDF b_next = s5ItemsDF b_cur + 3 ∧
      (∀ it ∈ b_next, 3 ≤ it.deg → it ∈ b_cur) ∧
      (∀ it ∈ b_next, it.deg = 2 →
        it ∈ b_cur ∨
          ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
            3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b_next + 6 ∧
            (∀ z ∈ b_next, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
            (∀ op ∈ ops_rest, ∃ u ∈ b_cur, 3 ≤ u.deg ∧ op ∈ u.ops) ∧
            s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧
            (∀ hne : b_next ≠ [], s5OpsDF ops_rest ≤ (b_next.head hne).dF)) ∧
      (∃ it_h it_p : S5Item, it_h.deg = 3 ∧ it_p.deg = 3 ∧ it_h.dF ≤ it_p.dF ∧
        (∀ z ∈ b_next, z.deg = 3 → it_p.dF ≤ z.dF) ∧
        (it_p ::ₘ it_h ::ₘ (b_next : Multiset S5Item)) =
          (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ ::ₘ (b_cur : Multiset S5Item))) := by
  let M := b_cur.length
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun h => by dsimp only [s5LexItems] at h; omega)
  have hsr2 : 2 ≤ sr := by clear * - hgt hc_nu3; omega
  have hb_ne : b_cur ≠ [] := by intro h; rw [h] at hM3; simp at hM3
  have hb_cons : b_cur = b_cur.head hb_ne :: b_cur.tail := (List.cons_head_tail hb_ne).symm
  have ha3_tail : (b_cur.tail.filter (fun it => it.deg == 3)).length =
      sr + (co_tl.length + 1) + c₁ + (if (b_cur.head hb_ne).deg = 3 then 1 else 0) - 1 := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 3) →
        (L.map S5Item.deg).sum = 2 * L.length + (L.filter (fun it => it.deg == 3)).length := by
      intro L; induction L with | nil => intro _; simp | cons u us ihu =>
        intro hL; have hu := hL u (by simp); have hr := ihu (fun z hz => hL z (by simp [hz]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        by_cases hu3 : u.deg = 3 <;> simp [hu3] <;> omega
    have h1 := haux b_cur.tail (fun it hit => ⟨(hb_all it (by rw [hb_cons]; exact List.mem_cons_of_mem _ hit)).1, hb_tl3 it hit⟩)
    have hsp : (b_cur.map S5Item.deg).sum = (b_cur.head hb_ne).deg + (b_cur.tail.map S5Item.deg).sum := by
      have := congrArg (fun L => (L.map S5Item.deg).sum) hb_cons; simpa only [List.map_cons, List.sum_cons] using this
    have htl_len : b_cur.tail.length = b_cur.length - 1 := by simp
    rcases hb0 hb_ne with h3 | h4
    · rw [h3] at hsp ⊢; simp only [ite_true]; clear * - h1 hsp htl_len hsum1 hM3; omega
    · rw [h4] at hsp ⊢; simp only [show ¬ (4 = 3) by decide, ite_false]; clear * - h1 hsp htl_len hsum1 hM3; omega
  let a3t := (b_cur.tail.filter (fun it => it.deg == 3)).length
  have ha3t_ge3 : 3 ≤ a3t := by
    have h034 := hb0 hb_ne; dsimp only [a3t]; clear * - ha3_tail hsr2 hc1 h034; split_ifs at ha3_tail <;> omega
  have ha3t_le : a3t ≤ M - 1 := by
    have := List.length_filter_le (fun it : S5Item => it.deg == 3) b_cur.tail; simpa [a3t, M] using this
  have hM4 : 4 ≤ M := by omega
  have hc_ne : c_in ≠ [] := by intro h; rw [h] at hclen; simp at hclen; omega
  have hc_last2 : (c_in.getLast hc_ne).deg = 2 := by
    have hlast_ge2 : 2 ≤ (c_in.getLast hc_ne).deg := (hc_all _ (List.getLast_mem hc_ne)).1.1
    by_contra hne2
    have hlast3 : 3 ≤ (c_in.getLast hc_ne).deg := by omega
    have hall3 : ∀ z ∈ c_in.tail, 3 ≤ z.deg := fun z hz => by
      rcases List.mem_iff_getElem.mp (List.mem_of_mem_tail hz) with ⟨i, hi, rfl⟩
      rw [List.getLast_eq_getElem hc_ne] at hlast3
      by_cases hil : i = c_in.length - 1; subst hil; exact hlast3
      exact le_trans hlast3 (list_pairwise_ge_getElem hcpw (i := i) (j := c_in.length - 1) (by omega) (by omega))
    have hcg : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length = M - 1 := by
      rw [List.filter_eq_self.mpr (fun z hz => by simp [hall3 z hz]), List.length_tail, hclen]
    have h034 := hb0 hb_ne; clear * - ha3_tail ha3t_le hcg hgt h034 hc1; dsimp only [a3t] at ha3t_le; split_ifs at ha3_tail <;> omega
  have hc_last_eq : c_in.getLast hc_ne = ⟨2, []⟩ := by
    have ho := (hc_all _ (List.getLast_mem hc_ne)).2
    cases hgl : c_in.getLast hc_ne with | mk d ops => simp [hgl] at hc_last2 ho; subst hc_last2; subst ho; rfl
  have hbt_deg3 : ∀ i (hi : i < a3t), (b_cur.tail[i]'(by simp; omega)).deg = 3 := fun i hi => by
    by_contra hne3
    have hi_tl : i < b_cur.tail.length := by simp; omega
    have hi2 : (b_cur.tail[i]'hi_tl).deg = 2 := by
      have h1 := (hb_all _ (by rw [hb_cons]; exact List.mem_cons_of_mem _ (List.getElem_mem hi_tl))).1
      have h2 := hb_tl3 _ (List.getElem_mem hi_tl); omega
    have hbpw_tl : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur.tail := by
      rw [hb_cons] at hbpw; exact (List.pairwise_cons.mp hbpw).2
    have hdrop2 : ∀ z ∈ b_cur.tail.drop i, z.deg = 2 := fun z hz => by
      rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop]
      have hge2 := (hb_all _ (by rw [hb_cons]; exact List.mem_cons_of_mem _ (List.getElem_mem (n := i + j) (by simp [List.length_tail] at hj ⊢; omega)))).1
      by_cases hj0 : j = 0; subst hj0; simpa using hi2
      have := list_pairwise_ge_getElem hbpw_tl (i := i) (j := i + j) (by omega) (by simp only [List.length_drop, List.length_tail] at hj ⊢; omega); omega
    have hflt_eq : b_cur.tail.filter (fun it => it.deg == 3) = (b_cur.tail.take i).filter (fun it => it.deg == 3) := by
      have hflt_drop : (b_cur.tail.drop i).filter (fun it => it.deg == 3) = [] :=
        List.filter_eq_nil_iff.mpr (fun z hz => by simp [hdrop2 z hz])
      conv_lhs => rw [← List.take_append_drop i b_cur.tail]
      rw [List.filter_append, hflt_drop, List.append_nil]
    have hle_i : a3t ≤ i := by
      dsimp only [a3t]; rw [hflt_eq]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
    omega
  let mid3 := b_cur.tail.take a3t
  have hmid_len : mid3.length = a3t := by simp [mid3]; omega
  rcases s5_b4_list_exists_two_min_by mid3 (by omega) S5Item.dF with
    ⟨jh0, jp0, jt0, hjh0, hjp0, hjt0, hne_hp, hne_ht, hne_pt, hle_hp, hle_pt, hmin_p⟩
  let jh := jh0 + 1; let jp := jp0 + 1; let jt := jt0 + 1
  have hmid_get : ∀ i (hi : i < a3t), mid3[i]'(by omega) = b_cur[i + 1]'(by omega) := fun i hi => by
    simp [mid3, List.getElem_take, List.getElem_tail]
  have hjh_deg : (b_cur[jh]'(by omega)).deg = 3 := by simpa [List.getElem_tail, jh] using hbt_deg3 jh0 (by omega)
  have hjp_deg : (b_cur[jp]'(by omega)).deg = 3 := by simpa [List.getElem_tail, jp] using hbt_deg3 jp0 (by omega)
  let it_host := b_cur[jh]'(by omega); let it_pop := b_cur[jp]'(by omega); let it_third := b_cur[jt]'(by omega)
  have hdF_hp : it_host.dF ≤ it_pop.dF := by simpa [it_host, it_pop, jh, jp, hmid_get jh0 (by omega), hmid_get jp0 (by omega)] using hle_hp
  have hdF_pt : it_pop.dF ≤ it_third.dF := by simpa [it_pop, it_third, jp, jt, hmid_get jp0 (by omega), hmid_get jt0 (by omega)] using hle_pt
  have hdF_p0 : it_pop.dF ≤ (b_cur[0]'(by omega)).dF := by
    have hmem_tl : it_pop ∈ b_cur.tail := by
      have : it_pop = b_cur.tail[jp0]'(by simp; omega) := by simp [it_pop, jp, List.getElem_tail]
      rw [this]; exact List.getElem_mem _
    rw [← List.head_eq_getElem hb_ne]; exact hb0_dom hb_ne it_pop hmem_tl hjp_deg
  let it_host' : S5Item := ⟨2, S5Op.loop12 it_host.ops :: it_pop.ops⟩
  have hhost'_val : it_host'.valid true :=
    ⟨le_rfl, rfl, (hb_all it_host (List.getElem_mem _)).2, (hb_all it_pop (List.getElem_mem _)).2⟩
  rcases list_set_pop_ms b_cur (jh := jh) (jp := jp) (by omega) (by omega) (by omega) it_host' with ⟨hbpop_len, hbpop_ms⟩
  let b_next := s5SortItems (listPopAt (b_cur.set jh it_host') jp)
  rcases s5SortItems_props (listPopAt (b_cur.set jh it_host') jp) with ⟨hbn_len, hbn_ms, hbn_pw⟩
  have hbn_lex := s5SortItems_pairwise_lex (listPopAt (b_cur.set jh it_host') jp)
  change List.Pairwise s5LexItems b_next at hbn_lex
  change b_next.length = _ at hbn_len
  have hbn_ms_eq : (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) = (it_host' ::ₘ (b_cur : Multiset S5Item)) := by
    rw [hbn_ms]; exact hbpop_ms
  let c_next := c_in.dropLast
  have hcn_split : c_in = c_next ++ [⟨2, []⟩] := by have h := List.dropLast_append_getLast hc_ne; rw [hc_last_eq] at h; exact h.symm
  have hcn_len : c_next.length = M - 1 := by simp [c_next, hclen, M]
  have hcn_lex : List.Pairwise s5LexItems c_next := by rw [hcn_split] at hcpw_lex; exact (List.pairwise_append.mp hcpw_lex).1
  have hcn_all : ∀ it ∈ c_next, it.valid false ∧ it.ops = [] := fun it hit => hc_all it (by rw [hcn_split]; exact List.mem_append_left _ hit)
  have hcn_hd : ∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg := fun hne => by
    rcases List.exists_cons_of_ne_nil hne with ⟨u, us, h⟩
    have hhd : c_next.head hne = u := by simp [h]
    have : c_in.head hc_ne = u := by
      have h1 : c_in = u :: (us ++ [⟨2, []⟩]) := by rw [hcn_split, h]; rfl
      simp [h1]
    rw [hhd, ← this]; exact hc0 hc_ne
  have hcn_nu3 : 1 ≤ (c_next.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_next.headD ⟨3, []⟩).deg - 3) 1 := by
    have hcn_ne : c_next ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len; omega
    rcases List.exists_cons_of_ne_nil hcn_ne with ⟨u, us, hc1'⟩
    have h1 := hcn_split; rw [hc1'] at h1
    have htail : c_in.tail = us ++ [⟨2, []⟩] := by rw [h1]; simp
    have hhd : c_in.headD ⟨3, []⟩ = u := by rw [h1]; simp
    rw [hc1']; simp only [List.tail_cons, List.headD]; rw [htail, hhd, List.filter_append] at hc_nu3; simpa using hc_nu3
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hhost'_val; exact hb_all it (Multiset.mem_coe.mp hcur)
  have h0_mem_bn : b_cur[0]'(by omega) ∈ b_next := by
    have h1 : b_cur[0]'(by omega) ∈ listPopAt (b_cur.set jh it_host') jp := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_ne (by omega)]⟩
    exact Multiset.mem_coe.mp (by rw [hbn_ms]; exact Multiset.mem_coe.mpr h1)
  have hbn_hd_props : ∀ hne : b_next ≠ [],
      (b_next.head hne).deg = (b_cur[0]'(by omega)).deg ∧ (b_cur[0]'(by omega)).dF ≤ (b_next.head hne).dF ∧
      (∀ z ∈ b_next.tail, z.deg ≤ 3) ∧ (∀ z ∈ b_next.tail, z.deg = 3 → z.dF ≤ (b_next.head hne).dF) := by
    intro hne; rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hbn⟩
    have hhead_eq : b_next.head hne = hd := by simp [hbn]
    have htail_eq : b_next.tail = tl := by simp [hbn]
    rw [hhead_eq, htail_eq]
    have hdom := (List.pairwise_cons.mp (hbn ▸ hbn_lex)).1
    have hle_all : ∀ z ∈ hd :: tl, z.deg ≤ (b_cur[0]'(by omega)).deg := fun z hz => by
      have hm : z ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by rw [hbn]; simp [hz]
      rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · have := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at this; dsimp only [it_host']; omega
      · have hzm := Multiset.mem_coe.mp hcur; rw [hb_cons, List.head_eq_getElem hb_ne] at hzm
        rcases List.mem_cons.mp hzm with rfl | htlc; exact le_rfl
        have := hb_tl3 z htlc; have := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at this; omega
    have hhd_ge0 : s5LexItems hd (b_cur[0]'(by omega)) := by
      rw [hbn] at h0_mem_bn; rcases List.mem_cons.mp h0_mem_bn with heq | htl0
      · rw [heq]; exact Or.inr ⟨rfl, le_rfl⟩
      · exact hdom _ htl0
    have hhd_le0 := hle_all hd (by simp)
    have hhd_deg : hd.deg = (b_cur[0]'(by omega)).deg := by dsimp only [s5LexItems] at hhd_ge0; omega
    have hhd_dF : (b_cur[0]'(by omega)).dF ≤ hd.dF := by dsimp only [s5LexItems] at hhd_ge0; omega
    refine ⟨hhd_deg, hhd_dF, fun z hz => ?_, fun z hz hz3 => ?_⟩
    · by_contra hgt3
      have h4 : hd.deg = 4 ∧ z.deg = 4 := by
        have := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at this; have := hle_all z (by simp [hz]); omega
      have hflt := congrArg (fun m : Multiset S5Item => (m.filter (fun u => 4 ≤ u.deg)).card) hbn_ms_eq
      rw [hbn] at hflt
      have hcur_le1 : ((b_cur : Multiset S5Item).filter (fun u => 4 ≤ u.deg)).card ≤ 1 := by
        conv_lhs => rw [hb_cons, ← Multiset.cons_coe]
        rw [Multiset.filter_cons]
        have htl0 : ((b_cur.tail : Multiset S5Item).filter (fun u => 4 ≤ u.deg)) = 0 :=
          Multiset.filter_eq_nil.mpr (fun u hu => by have := hb_tl3 u (Multiset.mem_coe.mp hu); omega)
        split_ifs <;> simp [htl0]
      have h2ge : 2 ≤ (((hd :: tl : List S5Item) : Multiset S5Item).filter (fun u => 4 ≤ u.deg)).card := by
        rw [← Multiset.cons_coe, Multiset.filter_cons_of_pos _ (by omega), Multiset.card_cons]
        have : 1 ≤ ((tl : Multiset S5Item).filter (fun u => 4 ≤ u.deg)).card :=
          Multiset.card_pos_iff_exists_mem.mpr ⟨z, Multiset.mem_filter.mpr ⟨Multiset.mem_coe.mpr hz, by omega⟩⟩
        omega
      rw [Multiset.filter_cons_of_neg _ (by dsimp only [it_pop]; omega),
          Multiset.filter_cons_of_neg _ (by dsimp only [it_host]; omega),
          Multiset.filter_cons_of_neg _ (by dsimp only [it_host']; omega)] at hflt
      clear * - hflt hcur_le1 h2ge; omega
    · by_cases h4 : hd.deg = 4
      · have hm : z ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by rw [hbn]; simp [hz]
        rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
        · dsimp only [it_host'] at hz3; omega
        · have hzm := Multiset.mem_coe.mp hcur; rw [hb_cons, List.head_eq_getElem hb_ne] at hzm
          rcases List.mem_cons.mp hzm with rfl | htlc; omega
          have := hb0_dom hb_ne z htlc hz3; rw [List.head_eq_getElem hb_ne] at this; omega
      · have h034 := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at h034
        have := hdom z hz; dsimp only [s5LexItems] at this; omega
  have hdF_b_eq : s5ItemsDF b_next = s5ItemsDF b_cur + 3 := by
    have h2 := congrArg (fun m => (m.map S5Item.dF).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
    have hdF : it_host'.dF = 3 + it_host.dF + it_pop.dF := by
      simp only [it_host', S5Item.dF, s5OpsDF, s5OpDF]
    dsimp only [s5ItemsDF]; clear * - h2 hdF; omega
  have hbn_dsum : (b_next.map S5Item.deg).sum + 4 = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, it_host'] at h1
    dsimp only [it_host, it_pop] at h1; clear * - h1 hjh_deg hjp_deg; omega
  have hcn_dsum : (c_next.map S5Item.deg).sum + 2 = (c_in.map S5Item.deg).sum := by
    have := congrArg (fun L => (L.map S5Item.deg).sum) hcn_split; simpa using this.symm
  have hds_eq : (sr - 1) + s5ItemsDS b_next = sr + s5ItemsDS b_cur := by
    have h2 := congrArg (fun m => (m.map S5Item.ds).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
    have hds : it_host'.ds = 1 + it_host.ds + it_pop.ds := by
      simp only [it_host', S5Item.ds, s5OpsDS, s5OpDS]
    dsimp only [s5ItemsDS]; clear * - h2 hds hsr2; omega
  have hwms_eq : s5ItemsWMs b_next + s5ItemsBExt b_next = s5ItemsWMs b_cur + s5ItemsBExt b_cur := by
    have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_ms_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2
    have hdbw : it_host'.deg + it_host'.dbw = it_pop.deg + it_pop.dbw := by
      simp only [it_host', S5Item.dbw, s5OpsDBW, s5OpDBW]; dsimp only [it_pop]; rw [hjp_deg]; omega
    have hbext : it_host'.bExt = (it_host.deg + it_host.dbw) ::ₘ (it_host.bExt + it_pop.bExt) := by
      have hh3 : it_host.deg = 3 := hjh_deg
      simp only [it_host', S5Item.bExt, s5OpsBExt, s5OpBExt, S5Item.dbw]
      rw [hh3, Multiset.cons_add]
    have h1c : (it_host.deg + it_host.dbw) ::ₘ s5ItemsWMs b_next = s5ItemsWMs b_cur := by
      rw [hdbw] at h1; exact (Multiset.cons_inj_right (it_pop.deg + it_pop.dbw)).mp h1
    rw [hbext, ← Multiset.singleton_add] at h2
    have h2c : s5ItemsBExt b_next = {it_host.deg + it_host.dbw} + s5ItemsBExt b_cur := by
      have h2' : (it_pop.bExt + it_host.bExt) + s5ItemsBExt b_next =
          (it_pop.bExt + it_host.bExt) + ({it_host.deg + it_host.dbw} + s5ItemsBExt b_cur) := by
        dsimp only [s5ItemsBExt]; calc
          it_pop.bExt + it_host.bExt + (Multiset.map S5Item.bExt b_next).sum
              = it_pop.bExt + (it_host.bExt + (Multiset.map S5Item.bExt b_next).sum) := by abel
          _ = {it_host.deg + it_host.dbw} + (it_host.bExt + it_pop.bExt) + (Multiset.map S5Item.bExt b_cur).sum := h2
          _ = it_pop.bExt + it_host.bExt + ({it_host.deg + it_host.dbw} + (Multiset.map S5Item.bExt b_cur).sum) := by abel
      exact add_left_cancel h2'
    calc s5ItemsWMs b_next + s5ItemsBExt b_next
        = s5ItemsWMs b_next + ({it_host.deg + it_host.dbw} + s5ItemsBExt b_cur) := by rw [h2c]
      _ = ((it_host.deg + it_host.dbw) ::ₘ s5ItemsWMs b_next) + s5ItemsBExt b_cur := by rw [← Multiset.singleton_add]; abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur := by rw [h1c]
  have hcms_eq : s5ItemsCMs c_next + (co_tl : Multiset ℕ) + s5ItemsCExt b_next =
      s5ItemsCMs c_in + ((2 :: co_tl : List ℕ) : Multiset ℕ) + s5ItemsCExt b_cur := by
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
    have hcext : it_host'.cExt = 2 ::ₘ 2 ::ₘ (it_host.cExt + it_pop.cExt) := by
      simp only [it_host', S5Item.cExt, s5OpsCExt, s5OpCExt]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.singleton_add]; abel
    rw [hcext] at h2
    have h2c : s5ItemsCExt b_next = {2, 2} + s5ItemsCExt b_cur := by
      have h2' : (it_pop.cExt + it_host.cExt) + s5ItemsCExt b_next =
          (it_pop.cExt + it_host.cExt) + ({2, 2} + s5ItemsCExt b_cur) := by
        dsimp only [s5ItemsCExt]; calc
          it_pop.cExt + it_host.cExt + (Multiset.map S5Item.cExt b_next).sum
              = it_pop.cExt + (it_host.cExt + (Multiset.map S5Item.cExt b_next).sum) := by abel
          _ = 2 ::ₘ 2 ::ₘ (it_host.cExt + it_pop.cExt) + (Multiset.map S5Item.cExt b_cur).sum := h2
          _ = it_pop.cExt + it_host.cExt + ({2, 2} + (Multiset.map S5Item.cExt b_cur).sum) := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
      exact add_left_cancel h2'
    have hcm : s5ItemsCMs c_in = s5ItemsCMs c_next + {2} := by
      dsimp only [s5ItemsCMs]
      rw [hcn_split, List.map_append, List.map_singleton, ← Multiset.coe_add, Multiset.coe_singleton]
      simp only [S5Item.dbc, s5OpsDBC, add_zero]
    rw [h2c, hcm, ← Multiset.cons_coe, ← Multiset.singleton_add,
      show ({2, 2} : Multiset ℕ) = {2} + {2} from rfl]; abel
  have hbn_hd_df_eq : ∀ hne : b_next ≠ [], (b_next.head hne).dF = (b_cur.head hb_ne).dF := fun hne => by
    have h := hbn_hd_props hne
    have hhd_mem : b_next.head hne ∈ b_cur := by
      have hm : b_next.head hne ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [List.head_mem hne]
      rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with heq | hcur
      · have h034 := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at h034
        have : (b_next.head hne).deg = 2 := by rw [heq]
        omega
      · exact Multiset.mem_coe.mp hcur
    have hle : (b_next.head hne).dF ≤ (b_cur.head hb_ne).dF := by
      rcases list_head_rel_of_pairwise hbpw_lex hb_ne hhd_mem with heq | hrel
      · rw [heq]
      · dsimp only [s5LexItems] at hrel; rw [List.head_eq_getElem hb_ne] at hrel ⊢; omega
    rw [List.head_eq_getElem hb_ne] at hle ⊢; omega
  have hmin_bn3 : ∀ z ∈ b_next, z.deg = 3 → it_pop.dF ≤ z.dF := fun z hz hz3 => by
    have hz_pop : z ∈ listPopAt (b_cur.set jh it_host') jp :=
      Multiset.mem_coe.mp (by rw [← hbn_ms]; exact Multiset.mem_coe.mpr hz)
    have hex_k : ∃ k : ℕ, ∃ hk : k < M, k ≠ jp ∧ z = (b_cur.set jh it_host')[k]'(by simp; omega) := by
      dsimp only [listPopAt] at hz_pop
      rcases List.mem_append.mp hz_pop with hL | hR
      · rcases List.getElem_of_mem hL with ⟨k, hk, rfl⟩
        have hk_lt : k < jp := by rw [List.length_take] at hk; exact lt_of_lt_of_le hk (Nat.min_le_left _ _)
        exact ⟨k, by omega, by omega, by rw [List.getElem_take]⟩
      · rcases List.getElem_of_mem hR with ⟨k, hk, rfl⟩
        rw [List.length_drop, List.length_set] at hk
        exact ⟨jp + 1 + k, by dsimp only [M]; omega, by omega, by rw [List.getElem_drop]⟩
    rcases hex_k with ⟨k, hk, hknp, rfl⟩
    have hknh : k ≠ jh := fun heq => by
      subst heq; rw [List.getElem_set_self] at hz3; dsimp only [it_host'] at hz3; omega
    rw [List.getElem_set_ne hknh.symm] at hz3 ⊢
    by_cases hk0 : k = 0
    · subst hk0; exact hdF_p0
    · have hk_lt : k - 1 < a3t := by
        by_contra hge
        have hkt : k - 1 < b_cur.tail.length := by simp [M] at hk ⊢; omega
        have hdeg3 : (b_cur.tail[k - 1]'hkt).deg = 3 := by
          simpa only [List.getElem_tail, show k - 1 + 1 = k by omega] using hz3
        have hcnt : a3t + 1 ≤ (b_cur.tail.filter (fun it => it.deg == 3)).length := by
          have h1 : b_cur.tail = b_cur.tail.take a3t ++ b_cur.tail.drop a3t := (List.take_append_drop a3t b_cur.tail).symm
          conv_rhs => rw [h1, List.filter_append, List.length_append]
          have htk : ((b_cur.tail.take a3t).filter (fun it => it.deg == 3)).length = a3t := by
            rw [List.filter_eq_self.mpr (fun u hu => by
              rcases List.mem_iff_getElem.mp hu with ⟨r, hr, rfl⟩
              have hr' : r < a3t := by simp at hr; omega
              rw [List.getElem_take, hbt_deg3 r hr']; rfl),
              List.length_take]; simp; omega
          have hdr : 1 ≤ ((b_cur.tail.drop a3t).filter (fun it => it.deg == 3)).length := by
            have hmem_dr : b_cur.tail[k - 1]'hkt ∈ b_cur.tail.drop a3t := by
              have : b_cur.tail[k - 1]'hkt = (b_cur.tail.drop a3t)[k - 1 - a3t]'(by simp [M] at hk ⊢; omega) := by
                rw [List.getElem_drop]; congr 1; omega
              rw [this]; exact List.getElem_mem _
            exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem_dr, by rw [hdeg3]; rfl⟩)
          omega
        dsimp only [a3t] at hcnt; omega
      have hmin := hmin_p (k - 1) (by omega) (by dsimp only [jh] at hknh; omega) (by dsimp only [jp] at hknp; omega)
      rw [hmid_get jp0 (by omega), hmid_get (k - 1) hk_lt] at hmin
      simpa only [show k - 1 + 1 = k by omega] using hmin
  refine ⟨b_next, c_next, by omega, by omega, by omega, hbn_lex, hbn_all,
    fun hne => by have h := hbn_hd_props hne; rw [List.head_eq_getElem hb_ne]; exact ⟨h.1, by rw [← List.head_eq_getElem hb_ne]; exact hbn_hd_df_eq hne⟩,
    fun z hz => (hbn_hd_props (by intro h; rw [h] at hbn_len; simp at hbn_len; omega)).2.2.1 z hz,
    fun hne z hz hz3 => (hbn_hd_props hne).2.2.2 z hz hz3,
    hcn_lex, hcn_all, hcn_hd, hcn_nu3, fun it hit => by rw [hcn_split]; exact List.mem_append_left _ hit, hcn_split,
    by dsimp only [M] at hbn_len hbpop_len hM4; clear * - hbn_dsum hsum1 hbn_len hbpop_len hsr2 hM4; omega,
    by clear * - hbn_dsum hcn_dsum hsum2; omega,
    hwms_eq, hcms_eq, hds_eq, hdF_b_eq,
    fun it hit h3 => by
      have hm : it ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
      rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · dsimp only [it_host'] at h3; omega
      · exact Multiset.mem_coe.mp hcur,
    fun it hit h2 => ?_, ⟨it_host, it_pop, hjh_deg, hjp_deg, hdF_hp, hmin_bn3, hbn_ms_eq⟩⟩
  have hm : it ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
  rw [hbn_ms_eq] at hm
  rcases Multiset.mem_cons.mp hm with rfl | hcur
  · right
    refine ⟨S5Op.loop12 it_host.ops, it_pop.ops, rfl, by simp [s5OpDF], ?_, ?_,
      fun op hop => ⟨it_pop, List.getElem_mem _, by dsimp only [it_pop]; omega, hop⟩,
      by simp [s5OpDF]; exact hdF_hp,
      fun hne => le_trans hdF_p0 (hbn_hd_props hne).2.1⟩
    · have h3_le : it_host'.dF + (b_cur[0]'(by omega)).dF + it_third.dF ≤ s5ItemsDF b_next := by
        have hsum_cur : it_host.dF + it_pop.dF + (b_cur[0]'(by omega)).dF + it_third.dF ≤ s5ItemsDF b_cur := by
          let S : Finset (Fin M) := {⟨0, by omega⟩, ⟨jh, by omega⟩, ⟨jp, by omega⟩, ⟨jt, by omega⟩}
          have hsub : S ⊆ Finset.univ := Finset.subset_univ S
          have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin M => (b_cur[i.val]'(by omega)).dF) hsub
          have huniv : ∑ i : Fin M, (b_cur[i.val]'(by omega)).dF = s5ItemsDF b_cur := by
            rw [← List.sum_ofFn]; dsimp only [s5ItemsDF]; congr 1; apply List.ext_getElem (by simp [M]); intro i hi _; simp
          rw [huniv] at hle
          have hS : ∑ i ∈ S, (b_cur[i.val]'(by omega)).dF =
              (b_cur[0]'(by omega)).dF + it_host.dF + it_pop.dF + it_third.dF := by
            dsimp only [S, it_host, it_pop, it_third]
            rw [Finset.sum_insert (by simp [Fin.ext_iff, jh, jp, jt]),
                Finset.sum_insert (by simp [Fin.ext_iff]; omega),
                Finset.sum_insert (by simp [Fin.ext_iff]; omega),
                Finset.sum_singleton]; dsimp only; omega
          rw [hS] at hle; omega
        have hdF' : it_host'.dF = 3 + it_host.dF + it_pop.dF := by simp [it_host', S5Item.dF, s5OpsDF, s5OpDF]
        clear * - hsum_cur hdF' hdF_b_eq; omega
      have h1 : it_host'.dF = 3 + it_host.dF + it_pop.dF := by
        simp only [it_host', S5Item.dF, s5OpsDF, s5OpDF]
      have h2 : s5OpDF (S5Op.loop12 it_host.ops) = 3 + it_host.dF := rfl
      rw [h1] at h3_le; rw [h2]; clear * - h3_le hdF_hp hdF_pt hdF_p0; omega
    · intro z hz hz3
      have hz_cur : z ∈ b_cur := by
        have hzm : z ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [hz]
        rw [hbn_ms_eq] at hzm; rcases Multiset.mem_cons.mp hzm with rfl | hcur'
        · dsimp only [it_host'] at hz3; omega
        · exact Multiset.mem_coe.mp hcur'
      simp only [s5OpDF]
      rcases List.mem_iff_getElem.mp hz_cur with ⟨k, hk, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Nat.add_le_add_left (le_trans hdF_hp hdF_p0) 3
      · have hk_lt : k - 1 < a3t := by
          by_contra hge
          have hkt : k - 1 < b_cur.tail.length := by simp; omega
          have hdeg3 : (b_cur.tail[k - 1]'hkt).deg = 3 := by
            have := hb_tl3 _ (List.getElem_mem hkt); simp only [List.getElem_tail, show k - 1 + 1 = k by omega] at this ⊢; omega
          have hcnt : a3t + 1 ≤ (b_cur.tail.filter (fun it => it.deg == 3)).length := by
            have h1 : b_cur.tail = b_cur.tail.take a3t ++ b_cur.tail.drop a3t := (List.take_append_drop a3t b_cur.tail).symm
            conv_rhs => rw [h1, List.filter_append, List.length_append]
            have htk : ((b_cur.tail.take a3t).filter (fun it => it.deg == 3)).length = a3t := by
              rw [List.filter_eq_self.mpr (fun u hu => by
                rcases List.mem_iff_getElem.mp hu with ⟨r, hr, rfl⟩
                have hr' : r < a3t := by simp at hr; omega
                rw [List.getElem_take, hbt_deg3 r hr']; rfl),
                List.length_take]; simp; omega
            have hdr : 1 ≤ ((b_cur.tail.drop a3t).filter (fun it => it.deg == 3)).length := by
              have hmem_dr : b_cur.tail[k - 1]'hkt ∈ b_cur.tail.drop a3t := by
                have : b_cur.tail[k - 1]'hkt = (b_cur.tail.drop a3t)[k - 1 - a3t]'(by simp; omega) := by
                  rw [List.getElem_drop]; congr 1; omega
                rw [this]; exact List.getElem_mem _
              exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem_dr, by rw [hdeg3]; rfl⟩)
            omega
          dsimp only [a3t] at hcnt; omega
        have hmem_mid : b_cur[k]'(by omega) ∈ mid3 := by
          have := hmid_get (k - 1) hk_lt; simp only [show k - 1 + 1 = k by omega] at this
          rw [← this]; exact List.getElem_mem _
        by_cases hkj : k = jh
        · subst hkj; exact le_rfl
        · by_cases hkp : k = jp
          · subst hkp; exact Nat.add_le_add_left hdF_hp 3
          · have hmin := hmin_p (k - 1) (by omega) (by omega) (by omega)
            rw [hmid_get jp0 (by omega), hmid_get (k - 1) hk_lt] at hmin
            simp only [show k - 1 + 1 = k by omega] at hmin
            have : it_pop.dF ≤ (b_cur[k]'(by omega)).dF := hmin
            exact Nat.add_le_add_left (le_trans hdF_hp this) 3
  · exact Or.inl (Multiset.mem_coe.mp hcur)

private def s5InsertNatAsc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | hd :: tl => if x ≤ hd then x :: hd :: tl else hd :: s5InsertNatAsc x tl

private def s5SortNatAsc : List ℕ → List ℕ
  | [] => []
  | x :: tl => s5InsertNatAsc x (s5SortNatAsc tl)

private lemma s5InsertNatAsc_props (x : ℕ) (L : List ℕ) (hpw : List.Pairwise (· ≤ ·) L) :
    ((s5InsertNatAsc x L : Multiset ℕ) = x ::ₘ (L : Multiset ℕ)) ∧
    List.Pairwise (· ≤ ·) (s5InsertNatAsc x L) := by
  induction L with
  | nil => simp [s5InsertNatAsc]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    rcases ih htl with ⟨hms, hpw'⟩
    simp only [s5InsertNatAsc]
    split_ifs with h
    · refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · exact le_trans h (hhd z hzt)
    · refine ⟨by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap], List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (s5InsertNatAsc x tl : Multiset ℕ) := Multiset.mem_coe.mpr hz
      rw [hms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma s5SortNatAsc_props (L : List ℕ) :
    ((s5SortNatAsc L : Multiset ℕ) = (L : Multiset ℕ)) ∧
    List.Pairwise (· ≤ ·) (s5SortNatAsc L) := by
  induction L with
  | nil => simp [s5SortNatAsc]
  | cons x tl ih =>
    rcases ih with ⟨hms, hpw⟩
    rcases s5InsertNatAsc_props x (s5SortNatAsc tl) hpw with ⟨h1, h2⟩
    exact ⟨by simp [s5SortNatAsc, h1, hms], h2⟩

private lemma s5List_eq_of_pairwise_le_ms : ∀ (A B : List ℕ),
    List.Pairwise (· ≤ ·) A → List.Pairwise (· ≤ ·) B →
    (A : Multiset ℕ) = (B : Multiset ℕ) → A = B := by
  intro A; induction A with
  | nil =>
    intro B _ _ hms; cases B with
    | nil => rfl
    | cons b bs => have := congrArg Multiset.card hms; simp at this
  | cons a as ih =>
    intro B hpA hpB hms; cases B with
    | nil => have := congrArg Multiset.card hms; simp at this
    | cons b bs =>
      have ha_mem : a ∈ b :: bs := Multiset.mem_coe.mp (hms ▸ Multiset.mem_coe.mpr (by simp))
      have hb_mem : b ∈ a :: as := Multiset.mem_coe.mp (hms.symm ▸ Multiset.mem_coe.mpr (by simp))
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hbs
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpA).1 b hbs
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | has
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpB).1 a has
      have heq : a = b := le_antisymm hab hba
      subst heq
      have hms_tl : (as : Multiset ℕ) = (bs : Multiset ℕ) :=
        (Multiset.cons_inj_right a).mp (by simpa only [Multiset.cons_coe] using hms)
      exact congrArg (a :: ·) (ih bs (List.pairwise_cons.mp hpA).2 (List.pairwise_cons.mp hpB).2 hms_tl)

private def s5MaxDeg2DF (L : List S5Item) : ℕ :=
  L.foldl (fun m it => if it.deg = 2 then max m it.dF else m) 0

private lemma s5MaxDeg2DF_foldl_shift (L : List S5Item) (init : ℕ) :
    L.foldl (fun m it => if it.deg = 2 then max m it.dF else m) init =
      max init (s5MaxDeg2DF L) := by
  dsimp only [s5MaxDeg2DF]
  induction L generalizing init with
  | nil => simp
  | cons a r ih =>
    simp only [List.foldl_cons]
    by_cases h2 : a.deg = 2
    · rw [if_pos h2, if_pos h2, ih (max init a.dF), ih (max 0 a.dF), Nat.zero_max, max_assoc]
    · rw [if_neg h2, if_neg h2, ih init]

private lemma s5MaxDeg2DF_props (L : List S5Item) :
    (∀ it ∈ L, it.deg = 2 → it.dF ≤ s5MaxDeg2DF L) ∧
    (s5MaxDeg2DF L = 0 ∨ ∃ it ∈ L, it.deg = 2 ∧ it.dF = s5MaxDeg2DF L) := by
  induction L with
  | nil => exact ⟨fun _ h => by simp at h, Or.inl rfl⟩
  | cons a r ih =>
    have hstep : s5MaxDeg2DF (a :: r) = max (if a.deg = 2 then a.dF else 0) (s5MaxDeg2DF r) := by
      dsimp only [s5MaxDeg2DF]; simp only [List.foldl_cons]
      by_cases h2 : a.deg = 2
      · rw [if_pos h2, if_pos h2, Nat.zero_max]; exact s5MaxDeg2DF_foldl_shift r a.dF
      · rw [if_neg h2, if_neg h2, Nat.zero_max]
    rw [hstep]
    refine ⟨fun it hit hit2 => ?_, ?_⟩
    · rcases List.mem_cons.mp hit with rfl | hr
      · rw [if_pos hit2]; exact le_max_left _ _
      · exact le_trans (ih.1 it hr hit2) (le_max_right _ _)
    · by_cases h2 : a.deg = 2
      · rw [if_pos h2]
        rcases le_total a.dF (s5MaxDeg2DF r) with hle | hle
        · rw [max_eq_right hle]
          rcases ih.2 with h0 | ⟨it, hit, h2', heq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨it, List.mem_cons_of_mem a hit, h2', heq⟩
        · rw [max_eq_left hle]; exact Or.inr ⟨a, by simp, h2, rfl⟩
      · rw [if_neg h2, Nat.zero_max]
        rcases ih.2 with h0 | ⟨it, hit, h2', heq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨it, List.mem_cons_of_mem a hit, h2', heq⟩

private lemma s5MaxDeg2DF_eq_of_ms {L1 L2 : List S5Item}
    (hms : (L1 : Multiset S5Item) = (L2 : Multiset S5Item)) :
    s5MaxDeg2DF L1 = s5MaxDeg2DF L2 := by
  have hle : ∀ A B : List S5Item, (∀ x ∈ A, x ∈ B) → s5MaxDeg2DF A ≤ s5MaxDeg2DF B := fun A B hsub => by
    rcases (s5MaxDeg2DF_props A).2 with h0 | ⟨it, hit, h2, heq⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [← heq]; exact (s5MaxDeg2DF_props B).1 it (hsub it hit) h2
  exact le_antisymm
    (hle L1 L2 (fun x hx => Multiset.mem_coe.mp (hms ▸ Multiset.mem_coe.mpr hx)))
    (hle L2 L1 (fun x hx => Multiset.mem_coe.mp (hms.symm ▸ Multiset.mem_coe.mpr hx)))

private lemma s5MaxDeg2DF_eq_pairs_foldl (L : List (ℕ × ℕ)) (b : List S5Item)
    (hms : (L : Multiset (ℕ × ℕ)) = (b : Multiset S5Item).map (fun it => (it.deg, it.dF))) :
    L.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0 = s5MaxDeg2DF b := by
  have hfold_shift : ∀ (P : List (ℕ × ℕ)) (init : ℕ),
      P.foldl (fun m z => if z.1 = 2 then max m z.2 else m) init =
        max init (P.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0) := by
    intro P; induction P with
    | nil => intro init; simp
    | cons a r ih =>
      intro init; simp only [List.foldl_cons]
      by_cases h2 : a.1 = 2
      · rw [if_pos h2, if_pos h2, ih (max init a.2), ih (max 0 a.2), Nat.zero_max, max_assoc]
      · rw [if_neg h2, if_neg h2, ih init]
  have hP_props : (∀ z ∈ L, z.1 = 2 → z.2 ≤ L.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0) ∧
      (L.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0 = 0 ∨
        ∃ z ∈ L, z.1 = 2 ∧ z.2 = L.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0) := by
    clear hms; induction L with
    | nil => exact ⟨fun _ h => by simp at h, Or.inl rfl⟩
    | cons a r ih =>
      have hst : (a :: r).foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0 =
          max (if a.1 = 2 then a.2 else 0) (r.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0) := by
        simp only [List.foldl_cons]
        by_cases h2 : a.1 = 2
        · rw [if_pos h2, if_pos h2, Nat.zero_max]; exact hfold_shift r a.2
        · rw [if_neg h2, if_neg h2, Nat.zero_max]
      rw [hst]
      refine ⟨fun z hz hz2 => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hr
        · rw [if_pos hz2]; exact le_max_left _ _
        · exact le_trans (ih.1 z hr hz2) (le_max_right _ _)
      · by_cases h2 : a.1 = 2
        · rw [if_pos h2]
          set mr := r.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0
          rcases le_total a.2 mr with hle | hle
          · rw [max_eq_right hle]
            rcases ih.2 with h0 | ⟨z, hz, hz2, heq⟩
            · exact Or.inl h0
            · exact Or.inr ⟨z, List.mem_cons_of_mem a hz, hz2, heq⟩
          · rw [max_eq_left hle]; exact Or.inr ⟨a, by simp, h2, rfl⟩
        · rw [if_neg h2, Nat.zero_max]
          rcases ih.2 with h0 | ⟨z, hz, hz2, heq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨z, List.mem_cons_of_mem a hz, hz2, heq⟩
  apply le_antisymm
  · rcases hP_props.2 with h0 | ⟨z, hz, hz2, heq⟩
    · rw [h0]; exact Nat.zero_le _
    · have hm : z ∈ (b : Multiset S5Item).map (fun it => (it.deg, it.dF)) := by rw [← hms]; exact Multiset.mem_coe.mpr hz
      rcases Multiset.mem_map.mp hm with ⟨it, hit, rfl⟩
      rw [← heq]; exact (s5MaxDeg2DF_props b).1 it (Multiset.mem_coe.mp hit) hz2
  · rcases (s5MaxDeg2DF_props b).2 with h0 | ⟨it, hit, h2, heq⟩
    · rw [h0]; exact Nat.zero_le _
    · have hm : (it.deg, it.dF) ∈ L := Multiset.mem_coe.mp (by rw [hms]; exact Multiset.mem_map_of_mem _ (Multiset.mem_coe.mpr hit))
      rw [← heq]; exact hP_props.1 (it.deg, it.dF) hm h2

private lemma s5_b4_looped12_loop_sim :
    ∀ (n : ℕ) {c₁ : ℕ} (b_cur c_in : List S5Item) (co : List ℕ) (b₁ sr : ℕ) (d3 : List ℕ),
      co.length = n → (hM3 : 3 ≤ b_cur.length) → 1 ≤ b₁ → 1 ≤ c₁ → c_in.length = b_cur.length →
      List.Pairwise s5LexItems b_cur → (∀ it ∈ b_cur, it.valid true) →
      (∀ hne : b_cur ≠ [], (b_cur.head hne).deg = 3 ∨ (b_cur.head hne).deg = 4) →
      (∀ z ∈ b_cur.tail, z.deg ≤ 3) →
      (∀ hne : b_cur ≠ [], ∀ z ∈ b_cur.tail, z.deg = 3 → z.dF ≤ (b_cur.head hne).dF) →
      List.Pairwise s5LexItems c_in → (∀ it ∈ c_in, it.valid false ∧ it.ops = []) →
      (∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg) →
      1 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1 →
      List.Pairwise (· ≥ ·) co → (∀ y ∈ co, 2 ≤ y ∧ ∀ z ∈ c_in, y ≤ z.deg) →
      (b_cur.map S5Item.deg).sum = (2 * b_cur.length + 1) + sr + co.length + c₁ →
      (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁ →
      List.Pairwise (· ≤ ·) d3 →
      (d3 : Multiset ℕ) = ((b_cur.filter (fun it => it.deg == 3)).map S5Item.dF : List ℕ) →
      let cap := (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1
      let stp := if sr ≤ cap then 0 else min co.length (sr - cap)
      ∃ (b_fin c_fin : List S5Item) (co_fin : List ℕ) (sr_fin : ℕ),
        3 ≤ b_fin.length ∧ c_fin.length = b_fin.length ∧ b_fin.length = b_cur.length - stp ∧
        co_fin.length = co.length - stp ∧ sr_fin = sr - stp ∧
        List.Pairwise s5LexItems b_fin ∧ (∀ it ∈ b_fin, it.valid true) ∧
        (∀ hne : b_fin ≠ [], (b_fin.head hne).deg = (b_cur.head (by intro h; rw [h] at hM3; simp at hM3)).deg ∧
          (b_fin.head hne).dF = (b_cur.head (by intro h; rw [h] at hM3; simp at hM3)).dF) ∧
        (∀ z ∈ b_fin.tail, z.deg ≤ 3) ∧
        (∀ hne : b_fin ≠ [], ∀ z ∈ b_fin.tail, z.deg = 3 → z.dF ≤ (b_fin.head hne).dF) ∧
        List.Pairwise s5LexItems c_fin ∧ (∀ it ∈ c_fin, it.valid false ∧ it.ops = []) ∧
        (∀ hne : c_fin ≠ [], 3 ≤ (c_fin.head hne).deg) ∧
        (c_fin.tail.filter (fun it => 3 ≤ it.deg)).length = (c_in.tail.filter (fun it => 3 ≤ it.deg)).length ∧
        (c_fin.headD ⟨3, []⟩).deg = (c_in.headD ⟨3, []⟩).deg ∧
        List.Pairwise (· ≥ ·) co_fin ∧ (∀ y ∈ co_fin, 2 ≤ y ∧ ∀ z ∈ c_fin, y ≤ z.deg) ∧
        (b_fin.map S5Item.deg).sum = (2 * b_fin.length + 1) + sr_fin + co_fin.length + c₁ ∧
        (b_fin.map S5Item.deg).sum + b₁ = (c_fin.map S5Item.deg).sum + co_fin.sum + c₁ ∧
        s5ItemsWMs b_fin + s5ItemsBExt b_fin = s5ItemsWMs b_cur + s5ItemsBExt b_cur ∧
        s5ItemsCMs c_fin + (co_fin : Multiset ℕ) + s5ItemsCExt b_fin =
          s5ItemsCMs c_in + (co : Multiset ℕ) + s5ItemsCExt b_cur ∧
        sr_fin + s5ItemsDS b_fin = sr + s5ItemsDS b_cur ∧
        s5ItemsDF b_fin = s5ItemsDF b_cur + 3 * stp ∧
        (∀ it ∈ c_fin, it ∈ c_in) ∧ (∀ it ∈ b_fin, 3 ≤ it.deg → it ∈ b_cur) ∧
        (1 ≤ sr → 1 ≤ sr_fin) ∧
        (∀ it ∈ b_fin, it.deg = 2 →
          it ∈ b_cur ∨
            ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
              3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b_fin + 6 ∧
              (∀ z ∈ b_fin, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
              (∀ op ∈ ops_rest, ∃ u ∈ b_cur, 3 ≤ u.deg ∧ op ∈ u.ops) ∧
              s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧
              (∀ hne : b_fin ≠ [], s5OpsDF ops_rest ≤ (b_fin.head hne).dF)) ∧
        (∀ hne1 : c_in ≠ [], (c_in.getLast hne1).deg = 2 → ∀ hne2 : c_fin ≠ [], (c_fin.getLast hne2).deg = 2) ∧
        (∀ hne1 : b_cur ≠ [], ((b_cur.getLast hne1).deg = 2 ∨ 0 < stp) →
          ∀ hne2 : b_fin ≠ [], (b_fin.getLast hne2).deg = 2) ∧
        (co_fin = [] ∨ sr_fin ≤ cap) ∧
        ((∀ it ∈ b_cur, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) →
          (((b_fin.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length =
            (((b_cur.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length + stp) ∧
        (stp = 0 → b_fin = b_cur) ∧
        (0 < stp → ∃ it ∈ b_fin, it.deg = 2 ∧ ∃ op ∈ it.ops, 3 ≤ s5OpDF op) ∧
        2 * stp ≤ d3.length ∧
        s5MaxDeg2DF b_fin = max (s5MaxDeg2DF b_cur)
          (if stp = 0 then 0 else 3 + d3.getD (2 * stp - 2) 0 + d3.getD (2 * stp - 1) 0) ∧
        ((∃ it ∈ b_fin, it.deg = 2) ↔ 0 < stp ∨ ∃ it ∈ b_cur, it.deg = 2) := by
  intro n; induction n with
  | zero =>
    intro c₁ b_cur c_in co b₁ sr d3 hlen hM3 _ _ hclen hbpw hb_all hb0 hb_tl3 hb0_dom
      hcpw hc_all hc0 hc_nu3 hcopw hco_bd hsum1 hsum2 _ _
    have hco_nil : co = [] := List.eq_nil_of_length_eq_zero hlen
    subst hco_nil
    simp only [List.length_nil, Nat.zero_min, ite_self, Nat.sub_zero, mul_zero, add_zero, ↓reduceIte,
      Nat.max_zero, Nat.not_lt_zero, false_or, or_false]
    exact ⟨b_cur, c_in, [], sr, hM3, hclen, rfl, rfl, rfl, hbpw, hb_all,
      fun _ => ⟨rfl, rfl⟩, hb_tl3, hb0_dom, hcpw, hc_all, hc0, rfl, rfl, hcopw, hco_bd,
      hsum1, hsum2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h _ => h, id,
      fun _ hit _ => Or.inl hit, fun _ h _ => h, fun _ h _ => h,
      Or.inl rfl, fun _ => rfl, fun _ => rfl, False.elim, Nat.zero_le _, rfl, Iff.rfl⟩
  | succ n ih =>
    intro c₁ b_cur c_in co b₁ sr d3 hlen hM3 hb1 hc1 hclen hbpw hb_all hb0 hb_tl3 hb0_dom
      hcpw hc_all hc0 hc_nu3 hcopw hco_bd hsum1 hsum2 hd3_pw hd3_ms
    set cap := (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1
    by_cases hstop : sr ≤ cap
    · simp only [hstop, ↓reduceIte, Nat.sub_zero, mul_zero, add_zero, Nat.max_zero, Nat.not_lt_zero, false_or, or_false]
      exact ⟨b_cur, c_in, co, sr, hM3, hclen, rfl, rfl, rfl, hbpw, hb_all,
        fun _ => ⟨rfl, rfl⟩, hb_tl3, hb0_dom, hcpw, hc_all, hc0, rfl, rfl, hcopw, hco_bd,
        hsum1, hsum2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h _ => h, id,
        fun _ hit _ => Or.inl hit, fun _ h _ => h, fun _ h _ => h,
        Or.inr hstop, fun _ => rfl, fun _ => rfl, False.elim, Nat.zero_le _, rfl, Iff.rfl⟩
    · cases co with
      | nil => simp at hlen
      | cons y_co co_tl =>
        have hc_ne : c_in ≠ [] := by intro h; rw [h] at hclen; simp at hclen; omega
        have hb_ne : b_cur ≠ [] := by intro h; rw [h] at hM3; simp at hM3
        have hy2 : y_co = 2 := by
          have h1 := hco_bd y_co (by simp)
          have h2 : (c_in.getLast hc_ne).deg = 2 := by
            have hge := (hc_all _ (List.getLast_mem hc_ne)).1.1
            by_contra hne2
            have hall3 : ∀ z ∈ c_in.tail, 3 ≤ z.deg := fun z hz => by
              rcases List.mem_iff_getElem.mp (List.mem_of_mem_tail hz) with ⟨i, hi, rfl⟩
              have hgl : 3 ≤ (c_in[c_in.length - 1]'(by omega)).deg := by rw [← List.getLast_eq_getElem hc_ne]; omega
              by_cases hil : i = c_in.length - 1; subst hil; exact hgl
              have hcp : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
                hcpw.imp (fun h => by dsimp only [s5LexItems] at h; omega)
              exact le_trans hgl (list_pairwise_ge_getElem hcp (i := i) (j := c_in.length - 1) (by omega) (by omega))
            have hcg : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length = b_cur.length - 1 := by
              rw [List.filter_eq_self.mpr (fun z hz => by simp [hall3 z hz]), List.length_tail, hclen]
            have hsum_ub : (b_cur.map S5Item.deg).sum ≤ 3 * b_cur.length + 1 := by
              have hsp : (b_cur.map S5Item.deg).sum = (b_cur.head hb_ne).deg + (b_cur.tail.map S5Item.deg).sum := by
                have := congrArg (fun L => (L.map S5Item.deg).sum) (List.cons_head_tail hb_ne).symm; simpa only [List.map_cons, List.sum_cons] using this
              have htl := list_sum_le_length_mul (L := b_cur.tail.map S5Item.deg) (a := 3)
                (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hb_tl3 z hz)
              have := hb0 hb_ne; simp only [List.length_map, List.length_tail] at htl; clear * - hsp htl this hM3; omega
            simp only [List.length_cons] at hsum1; dsimp only [cap] at hstop; clear * - hsum_ub hsum1 hcg hstop hc1; omega
          have := h1.2 (c_in.getLast hc_ne) (List.getLast_mem hc_ne); omega
        subst hy2
        rcases s5_b4_looped12_step_sim b_cur c_in co_tl hM3 hb1 hc1 hclen hbpw hb_all hb0 hb_tl3 hb0_dom
            hcpw hc_all hc0 hc_nu3 hco_bd (by simpa using hsum1) (by simpa using hsum2) (by dsimp only [cap] at hstop; omega) with
          ⟨bn, cn, hbn3, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hbn_tl3, hbn_dom,
           hcnlex, hcn_all, hcn0, hcn_nu3, hcn_sub, hcn_sp, hs1', hs2', hwms', hcms', hds', hdF', hbn_sub3, hbn_2,
           it_h, it_p, hith3, hitp3, hhp_le, hmin_bn3, hbn_ms_eq⟩
        have hbn_ne : bn ≠ [] := by intro h; rw [h] at hbn3; simp at hbn3
        have hcn_ne : cn ≠ [] := by intro h; rw [h] at hcnl; simp at hcnl; omega
        have hcn_kc_hd : (cn.tail.filter (fun it => 3 ≤ it.deg)).length = (c_in.tail.filter (fun it => 3 ≤ it.deg)).length ∧
            (cn.headD ⟨3, []⟩).deg = (c_in.headD ⟨3, []⟩).deg := by
          rcases List.exists_cons_of_ne_nil hcn_ne with ⟨u, us, hcneq⟩
          have h1 : c_in = u :: (us ++ [⟨2, []⟩]) := by rw [hcn_sp, hcneq]; rfl
          rw [hcneq, h1]; simp [List.filter_append]
        have hcap_n : (cn.tail.filter (fun it => 3 ≤ it.deg)).length + min ((cn.headD ⟨3, []⟩).deg - 3) 1 = cap := by
          dsimp only [cap]; rw [hcn_kc_hd.1, hcn_kc_hd.2]
        let d3_n := s5SortNatAsc ((bn.filter (fun it => it.deg == 3)).map S5Item.dF)
        rcases s5SortNatAsc_props ((bn.filter (fun it => it.deg == 3)).map S5Item.dF) with ⟨hd3n_ms, hd3n_pw⟩
        have hd3_cons : d3 = it_h.dF :: it_p.dF :: d3_n := by
          have hms_3 : (it_p.dF ::ₘ it_h.dF ::ₘ ((bn.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ)) =
              ((b_cur.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun it => it.deg = 3)).map S5Item.dF) hbn_ms_eq
            simp only [Multiset.filter_cons, hitp3, hith3, ↓reduceIte, show ¬ ((2 : ℕ) = 3) by decide,
              Multiset.filter_coe] at h1 ⊢
            exact h1
          have hpw_rhs : List.Pairwise (· ≤ ·) (it_h.dF :: it_p.dF :: d3_n) := by
            have hp_le_n : ∀ x ∈ d3_n, it_p.dF ≤ x := fun x hx => by
              have hm : x ∈ ((bn.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
                rw [← hd3n_ms]; exact Multiset.mem_coe.mpr hx
              rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨z, hz, rfl⟩
              rcases List.mem_filter.mp hz with ⟨hzb, hz3⟩
              exact hmin_bn3 z hzb (by simpa using hz3)
            refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨hp_le_n, hd3n_pw⟩⟩
            rcases List.mem_cons.mp hx with rfl | hxn
            · exact hhp_le
            · exact le_trans hhp_le (hp_le_n x hxn)
          refine s5List_eq_of_pairwise_le_ms d3 (it_h.dF :: it_p.dF :: d3_n) hd3_pw hpw_rhs ?_
          rw [hd3_ms, ← hms_3, ← Multiset.cons_coe, ← Multiset.cons_coe, hd3n_ms, Multiset.cons_swap]
        rcases ih bn cn co_tl b₁ (sr - 1) d3_n (by simp at hlen; omega) hbn3 hb1 hc1 hcnl hbnlex hbn_all
            (fun h => by rw [(hbn_hd h).1]; exact hb0 hb_ne) hbn_tl3 hbn_dom
            hcnlex hcn_all hcn0 hcn_nu3 (List.pairwise_cons.mp hcopw).2
            (fun y hy => ⟨(hco_bd y (by simp [hy])).1, fun z hz => (hco_bd y (by simp [hy])).2 z (hcn_sub z hz)⟩)
            hs1' hs2' hd3n_pw hd3n_ms with
          ⟨bf, cf, cof, srf, hbf3, hcfl, hbfl, hcofl, hsrf_eq, hbflex, hbf_all, hbf_hd, hbftl, hbfdom,
           hcflex, hcf_all, hcf0, hcf_kc, hcf_hd, hcofpw, hcofbd, hs1f, hs2f, hwmsf, hcmsf, hdsf, hdff,
           hcfsub, hbfsub3, hsr1f, hbf2, hcf_last2, hbf_last2, hstopf, hgt1f, hstp0f, hdm3f, hd3len_f, hmaxf, hanyf⟩
        rw [hcap_n] at hbfl hcofl hsrf_eq hdff hstopf hgt1f hstp0f hdm3f hd3len_f hmaxf hanyf
        set stp' := if sr - 1 ≤ cap then 0 else min co_tl.length (sr - 1 - cap)
        have hstp_eq : (if sr ≤ cap then 0 else min (2 :: co_tl).length (sr - cap)) = stp' + 1 := by
          rw [if_neg hstop]; dsimp only [stp']; split_ifs with h1 <;> (simp only [List.length_cons]; clear * - hstop h1; omega)
        have hcn_last2 : (cn.getLast hcn_ne).deg = 2 := by
          have hsum_ub : (b_cur.map S5Item.deg).sum ≤ 3 * b_cur.length + 1 := by
            have hsp : (b_cur.map S5Item.deg).sum = (b_cur.head hb_ne).deg + (b_cur.tail.map S5Item.deg).sum := by
              have := congrArg (fun L => (L.map S5Item.deg).sum) (List.cons_head_tail hb_ne).symm; simpa only [List.map_cons, List.sum_cons] using this
            have htl := list_sum_le_length_mul (L := b_cur.tail.map S5Item.deg) (a := 3)
              (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hb_tl3 z hz)
            have := hb0 hb_ne; simp only [List.length_map, List.length_tail] at htl; clear * - hsp htl this hM3; omega
          have hsr_le : sr ≤ b_cur.length - 2 := by simp only [List.length_cons] at hsum1; clear * - hsum_ub hsum1 hc1 hM3; omega
          have hkc_lt : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length < b_cur.length - 2 := by dsimp only [cap] at hstop; clear * - hstop hsr_le; omega
          have hcn_get : cn.getLast hcn_ne = c_in[b_cur.length - 2]'(by clear * - hclen hM3; omega) := by
            rw [List.getLast_eq_getElem hcn_ne]
            have hidx : cn.length - 1 = b_cur.length - 2 := by clear * - hcnl hbnl hM3; omega
            have hlt_cn : cn.length - 1 < cn.length := by clear * - hcnl hbn3; omega
            have h1 : c_in[cn.length - 1]'(by clear * - hclen hcnl hbnl hM3; omega) =
                (cn ++ [⟨2, []⟩])[cn.length - 1]'(by simp) := by simp only [hcn_sp]
            rw [List.getElem_append_left hlt_cn] at h1
            exact h1.symm.trans (by congr 1)
          rw [hcn_get]
          have hge2 := (hc_all _ (List.getElem_mem (l := c_in) (n := b_cur.length - 2) (by clear * - hclen hM3; omega))).1.1
          by_contra hne2
          have hge3 : 3 ≤ (c_in[b_cur.length - 2]'(by clear * - hclen hM3; omega)).deg := by clear * - hge2 hne2; omega
          have hcpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in := hcpw.imp (fun h => by dsimp only [s5LexItems] at h; omega)
          have hpref : ∀ i (hi : i < b_cur.length - 2), 3 ≤ (c_in.tail[i]'(by simp only [List.length_tail, hclen]; clear * - hi hM3; omega)).deg := fun i hi => by
            simp only [List.getElem_tail]
            by_cases he : i + 1 = b_cur.length - 2
            · simpa [he] using hge3
            · exact le_trans hge3 (list_pairwise_ge_getElem hcpw' (i := i + 1) (j := b_cur.length - 2) (by clear * - hi he; omega) (by clear * - hclen hM3; omega))
          have htk_eq : (c_in.tail.take (b_cur.length - 2)).filter (fun it => 3 ≤ it.deg) = c_in.tail.take (b_cur.length - 2) :=
            List.filter_eq_self.mpr (fun z hz => by
              rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
              rw [List.getElem_take]
              have hj' : j < b_cur.length - 2 := by rw [List.length_take] at hj; exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
              exact decide_eq_true (hpref j hj'))
          have hle_cnt : b_cur.length - 2 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length := by
            have h1 := congrArg (fun L => (L.filter (fun it => decide (3 ≤ it.deg))).length)
              (List.take_append_drop (b_cur.length - 2) c_in.tail).symm
            rw [List.filter_append, htk_eq, List.length_append, List.length_take, List.length_tail, hclen] at h1
            clear * - h1 hM3; omega
          clear * - hle_cnt hkc_lt; omega
        have hbn_last2 : (bn.getLast hbn_ne).deg = 2 := by
          have hit_in : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item) ∈ bn := by
            have hm : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item) ∈ (it_p ::ₘ it_h ::ₘ (bn : Multiset S5Item)) := by
              rw [hbn_ms_eq]; simp
            rcases Multiset.mem_cons.mp hm with heq | hm2
            · have := congrArg S5Item.deg heq; simp at this; clear * - this hitp3; omega
            · rcases Multiset.mem_cons.mp hm2 with heq | hbnm
              · have := congrArg S5Item.deg heq; simp at this; clear * - this hith3; omega
              · exact Multiset.mem_coe.mp hbnm
          rcases List.getElem_of_mem hit_in with ⟨i, hi, heq⟩
          rw [List.getLast_eq_getElem hbn_ne]
          have hge2 := (hbn_all _ (List.getElem_mem (l := bn) (n := bn.length - 1) (by clear * - hbn3; omega))).1
          have hbnpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) bn := hbnlex.imp (fun h => by dsimp only [s5LexItems] at h; clear * - h; omega)
          by_cases he : i = bn.length - 1
          · subst he; rw [heq]
          · have := list_pairwise_ge_getElem hbnpw' (i := i) (j := bn.length - 1) (by clear * - hi he hbn3; omega) (by clear * - hbn3; omega)
            rw [heq] at this; dsimp only at this; clear * - this hge2; omega
        have hmax_bn : s5MaxDeg2DF bn = max (s5MaxDeg2DF b_cur) (3 + it_h.dF + it_p.dF) := by
          have h1 : s5MaxDeg2DF (it_p :: it_h :: bn) = s5MaxDeg2DF (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ :: b_cur) :=
            s5MaxDeg2DF_eq_of_ms (by simpa only [Multiset.cons_coe] using hbn_ms_eq)
          have h2 : s5MaxDeg2DF (it_p :: it_h :: bn) = s5MaxDeg2DF bn := by
            dsimp only [s5MaxDeg2DF]; simp only [List.foldl_cons, show ¬ (it_p.deg = 2) by clear * - hitp3; omega,
              show ¬ (it_h.deg = 2) by clear * - hith3; omega, ite_false]
          have h3 : s5MaxDeg2DF (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ :: b_cur) =
              max (3 + it_h.dF + it_p.dF) (s5MaxDeg2DF b_cur) := by
            dsimp only [s5MaxDeg2DF]; simp only [List.foldl_cons, ite_true, Nat.zero_max]
            have hdf_n : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item).dF = 3 + it_h.dF + it_p.dF := by
              simp [S5Item.dF, s5OpsDF, s5OpDF]
            rw [hdf_n]; exact s5MaxDeg2DF_foldl_shift b_cur (3 + it_h.dF + it_p.dF)
          rw [h2, h3, max_comm] at h1; exact h1
        have hdm3_bn : ∃ it ∈ bn, it.deg = 2 ∧ ∃ op ∈ it.ops, 3 ≤ s5OpDF op := by
          have hit_in : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item) ∈ bn := by
            have hm : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item) ∈ (it_p ::ₘ it_h ::ₘ (bn : Multiset S5Item)) := by
              rw [hbn_ms_eq]; simp
            rcases Multiset.mem_cons.mp hm with heq | hm2
            · have := congrArg S5Item.deg heq; simp at this; omega
            · rcases Multiset.mem_cons.mp hm2 with heq | hbnm
              · have := congrArg S5Item.deg heq; simp at this; omega
              · exact Multiset.mem_coe.mp hbnm
          exact ⟨⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩, hit_in, rfl, S5Op.loop12 it_h.ops, by simp, by simp [s5OpDF]⟩
        dsimp only; rw [hstp_eq]
        refine ⟨bf, cf, cof, srf, hbf3, hcfl, by clear * - hbfl hbnl; omega,
          by simp only [List.length_cons]; clear * - hcofl; omega,
          by clear * - hsrf_eq; omega, hbflex, hbf_all,
          fun hne => ⟨(hbf_hd hne).1.trans (hbn_hd hbn_ne).1, (hbf_hd hne).2.trans (hbn_hd hbn_ne).2⟩,
          hbftl, hbfdom, hcflex, hcf_all, hcf0, hcf_kc.trans hcn_kc_hd.1, hcf_hd.trans hcn_kc_hd.2,
          hcofpw, hcofbd, hs1f, hs2f, hwmsf.trans hwms', hcmsf.trans hcms', hdsf.trans hds',
          by clear * - hdff hdF'; omega,
          fun it hit => hcn_sub it (hcfsub it hit), fun it hit h3 => hbn_sub3 it (hbfsub3 it hit h3) h3,
          fun _ => hsr1f (by dsimp only [cap] at hstop; clear * - hstop hc_nu3; omega),
          fun it hit h2 => ?_, fun _ _ => hcf_last2 hcn_ne hcn_last2, fun _ _ => hbf_last2 hbn_ne (Or.inl hbn_last2),
          hstopf, fun hall1 => ?_, fun h0 => by omega, fun _ => ?_, ?_, ?_, ?_⟩
        · rcases hbf2 it hit h2 with hin_bn | ⟨op0, rest, hops, h3op, h3df, hle3, hr_in, hrge, hr0⟩
          · rcases hbn_2 it hin_bn h2 with hin_cur | ⟨op0, rest, hops, h3op, h3df, hle3, hr_in, hrge, hr0⟩
            · exact Or.inl hin_cur
            · have hdf_le : s5ItemsDF bn ≤ s5ItemsDF bf := by clear * - hdff; omega
              exact Or.inr ⟨op0, rest, hops, h3op, by omega, fun z hz hz3 => hle3 z (hbfsub3 z hz hz3) hz3,
                hr_in, hrge, fun hne => by rw [(hbf_hd hne).2]; exact hr0 hbn_ne⟩
          · exact Or.inr ⟨op0, rest, hops, h3op, h3df, hle3,
              fun op hop => by rcases hr_in op hop with ⟨u, hu, hu3, hopu⟩; exact ⟨u, hbn_sub3 u hu hu3, hu3, hopu⟩,
              hrge, hr0⟩
        · have hbn_1 : ∀ it ∈ bn, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit h3 => hall1 it (hbn_sub3 it hit h3) h3
          rw [hgt1f hbn_1]
          have hgt_step : ∀ L : List S5Item,
              ((L.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length =
              (L.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum := fun L => by
            induction L with
            | nil => simp
            | cons a r ihL => simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, List.sum_cons, ihL]
          rw [hgt_step bn, hgt_step b_cur]
          have h1 := congrArg (fun m : Multiset S5Item => (m.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum) hbn_ms_eq
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
          have hith_mem : it_h ∈ b_cur := by
            have hm : it_h ∈ (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ ::ₘ (b_cur : Multiset S5Item)) := by rw [← hbn_ms_eq]; simp
            rcases Multiset.mem_cons.mp hm with heq | hcm
            · have := congrArg S5Item.deg heq; simp at this; omega
            · exact Multiset.mem_coe.mp hcm
          have hitp_mem : it_p ∈ b_cur := by
            have hm : it_p ∈ (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ ::ₘ (b_cur : Multiset S5Item)) := by rw [← hbn_ms_eq]; simp
            rcases Multiset.mem_cons.mp hm with heq | hcm
            · have := congrArg S5Item.deg heq; simp at this; omega
            · exact Multiset.mem_coe.mp hcm
          have hh0 : (it_h.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro op hop; have := hall1 it_h hith_mem (by omega) op hop; simp; omega
          have hp0 : (it_p.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro op hop; have := hall1 it_p hitp_mem (by omega) op hop; simp; omega
          have hn1 : ((S5Op.loop12 it_h.ops :: it_p.ops).filter (fun op => decide (2 ≤ s5OpDF op))).length = 1 := by
            simp only [List.filter_cons, s5OpDF, show 2 ≤ 3 + s5OpsDF it_h.ops by omega, decide_true, ↓reduceIte,
              List.length_cons, hp0]
          rw [hh0, hp0, hn1] at h1; clear * - h1; omega
        · by_cases hstp0 : stp' = 0
          · rw [hstp0f hstp0]; exact hdm3_bn
          · exact hdm3f (Nat.pos_of_ne_zero hstp0)
        · rw [hd3_cons]; simp only [List.length_cons]; clear * - hd3len_f; omega
        · rw [hmaxf, hmax_bn, hd3_cons]
          by_cases hstp0 : stp' = 0
          · rw [hstp0]; simp
          · rw [if_neg hstp0, if_neg (by clear * - hstp0; omega)]
            have h1 : (it_h.dF :: it_p.dF :: d3_n).getD (2 * (stp' + 1) - 2) 0 = d3_n.getD (2 * stp' - 2) 0 := by
              rw [show 2 * (stp' + 1) - 2 = (2 * stp' - 2) + 2 by clear * - hstp0; omega]; rfl
            have h2 : (it_h.dF :: it_p.dF :: d3_n).getD (2 * (stp' + 1) - 1) 0 = d3_n.getD (2 * stp' - 1) 0 := by
              rw [show 2 * (stp' + 1) - 1 = (2 * stp' - 1) + 2 by clear * - hstp0; omega]; rfl
            rw [h1, h2]
            have hi1 : 2 * stp' - 2 < d3_n.length := by clear * - hd3len_f hstp0; omega
            have hi2 : 2 * stp' - 1 < d3_n.length := by clear * - hd3len_f hstp0; omega
            have hge1 : it_p.dF ≤ d3_n.getD (2 * stp' - 2) 0 := by
              rw [List.getD_eq_getElem _ _ hi1]
              have hm : d3_n[2 * stp' - 2]'hi1 ∈ ((bn.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
                rw [← hd3n_ms]; exact Multiset.mem_coe.mpr (List.getElem_mem hi1)
              rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨z, hz, heq⟩
              rw [← heq]; exact hmin_bn3 z (List.mem_filter.mp hz).1 (by simpa using (List.mem_filter.mp hz).2)
            have hge2 : it_p.dF ≤ d3_n.getD (2 * stp' - 1) 0 := by
              rw [List.getD_eq_getElem _ _ hi2]
              have hm : d3_n[2 * stp' - 1]'hi2 ∈ ((bn.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
                rw [← hd3n_ms]; exact Multiset.mem_coe.mpr (List.getElem_mem hi2)
              rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨z, hz, heq⟩
              rw [← heq]; exact hmin_bn3 z (List.mem_filter.mp hz).1 (by simpa using (List.mem_filter.mp hz).2)
            rw [max_assoc]; congr 1; exact max_eq_right (by clear * - hhp_le hge1 hge2; omega)
        · constructor
          · intro _; exact Or.inl (Nat.succ_pos _)
          · intro _; exact hanyf.mpr (Or.inr ⟨_, hdm3_bn.choose_spec.1, hdm3_bn.choose_spec.2.1⟩)

private lemma s5_exitC_Y2_cap_eq {M : ℕ} {cL : List ℕ} {c_in : List S5Item}
    (hM3 : 3 ≤ M) (hMcL : M ≤ cL.length) (hcin_len : c_in.length = M)
    (hcin_deg : c_in.map S5Item.deg = cL.take M) :
    (c_in.tail.filter (fun it => 3 ≤ it.deg)).length = ((cL.take M).tail.filter (3 ≤ ·)).length ∧
    (c_in.headD ⟨3, []⟩).deg = cL.headD 3 := by
  have htl_map : c_in.tail.map S5Item.deg = (cL.take M).tail := by rw [List.map_tail, hcin_deg]
  have hflt : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length = ((cL.take M).tail.filter (3 ≤ ·)).length := by
    rw [← htl_map, List.filter_map, List.length_map]; rfl
  have hhd : (c_in.headD ⟨3, []⟩).deg = cL.headD 3 := by
    have hcin_ne : c_in ≠ [] := by intro h; rw [h] at hcin_len; simp at hcin_len; omega
    have hcL_ne : cL ≠ [] := by intro h; rw [h] at hMcL; simp at hMcL; omega
    rcases List.exists_cons_of_ne_nil hcin_ne with ⟨a, r, hca⟩
    rcases List.exists_cons_of_ne_nil hcL_ne with ⟨x, xs, hcx⟩
    have hM1 : 1 ≤ M := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0) with ⟨m, rfl⟩
    rw [hca, hcx] at hcin_deg ⊢
    simp only [List.map_cons, List.take_succ_cons, List.cons.injEq] at hcin_deg
    simp [hcin_deg.1]
  exact ⟨hflt, hhd⟩

private lemma s5_exitC_Y2_last2 {M : ℕ} {c : Multiset ℕ} {cL : List ℕ} {c_in : List S5Item}
    (hM3 : 3 ≤ M) (_hMcL : M ≤ cL.length) (hcin_len : c_in.length = M)
    (hcin_deg : c_in.map S5Item.deg = cL.take M)
    (hcin_lex : List.Pairwise s5LexItems c_in)
    (hcin_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·))
    (hY2_card : (c.filter (3 ≤ ·)).card < M) :
    ∀ hne : c_in ≠ [], (c_in.getLast hne).deg = 2 := fun hne => by
  have hge2 := (hcin_all _ (List.getLast_mem hne)).1.1
  by_contra hne2
  have hge3 : 3 ≤ (c_in.getLast hne).deg := by omega
  have hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in :=
    hcin_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
  have hall3 : ∀ z ∈ c_in, 3 ≤ z.deg := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    rw [List.getLast_eq_getElem hne] at hge3
    by_cases he : i = c_in.length - 1
    · subst he; exact hge3
    · exact le_trans hge3 (list_pairwise_ge_getElem hcpw (i := i) (j := c_in.length - 1) (by omega) (by omega))
  have htk3 : ((cL.take M).filter (3 ≤ ·)).length = M := by
    rw [← hcin_deg, List.filter_map, List.length_map,
      List.filter_eq_self.mpr (fun z hz => by simp [hall3 z hz]), hcin_len]
  have hflt_card : (cL.filter (3 ≤ ·)).length = (c.filter (3 ≤ ·)).card := by
    have h1 : ((cL.filter (3 ≤ ·) : List ℕ) : Multiset ℕ) = (cL : Multiset ℕ).filter (3 ≤ ·) :=
      (Multiset.filter_coe (fun x : ℕ => 3 ≤ x) cL).symm
    have h2 : (c.filter (2 ≤ ·)).filter (3 ≤ ·) = c.filter (3 ≤ ·) := by
      rw [Multiset.filter_filter]; congr 1; funext x; exact propext ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    have h3 := congrArg Multiset.card (h1.trans (by rw [hcL_ms, h2]))
    simpa using h3
  have hle : M ≤ (cL.filter (3 ≤ ·)).length := by
    have hsp := congrArg (fun L => (L.filter (fun x : ℕ => decide (3 ≤ x))).length) (List.take_append_drop M cL).symm
    rw [List.filter_append, List.length_append, htk3] at hsp; omega
  omega

private lemma s5_exitC1_setup {d p q t s : ℕ} {a b c : Multiset ℕ} {bL cL d3 : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (heuler : a.card + b.card + c.card = d + 2) (hab : a.card ≤ b.card) (hac : a.card ≤ c.card)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hbl3 : 3 ≤ bL.length) (hblc : bL.length ≤ cL.length)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hb_ge3 : ∃ x ∈ b, 3 ≤ x)
    (hc_nu3 : (∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3)
    (hbL_pw : List.Pairwise (· ≥ ·) bL) (hbL_ms : (bL : Multiset ℕ) = b.filter (2 ≤ ·))
    (hcL_pw : List.Pairwise (· ≥ ·) cL) (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·))
    (hd3_pw : List.Pairwise (· ≤ ·) d3)
    (hd3_ms : (d3 : Multiset ℕ) = (((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).1.filter (·.1 == 3)).map Prod.snd)
    (hco_pos : 0 < ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.2)
    (hsr_pos : 0 < ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.1)
    (hY2_card : (c.filter (3 ≤ ·)).card < bL.length)
    (hsr_lt : ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.1 <
      ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.2 +
      (((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1)) :
    let st := (cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)
    let cap := ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1
    let stp := st.2.1 - cap
    let M2 := bL.length - stp
    let m2 := max (st.1.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0)
      (if stp = 0 then 0 else 3 + d3.getD (2 * stp - 2) 0 + d3.getD (2 * stp - 1) 0)
    ∃ (b2 c2 : List S5Item) (co2 : List ℕ) (b₁_fin sr2 : ℕ),
      3 ≤ M2 ∧ b2.length = M2 ∧ c2.length = M2 ∧
      1 ≤ b₁_fin ∧ 1 ≤ c.count 1 ∧ 1 ≤ sr2 ∧
      List.Pairwise s5LexItems b2 ∧ (∀ it ∈ b2, it.valid true) ∧
      (∀ hne : b2 ≠ [], (b2.head hne).deg = 3 ∨ (b2.head hne).deg = 4) ∧
      (∀ z ∈ b2.tail, z.deg ≤ 3) ∧
      (∀ hne : b2 ≠ [], ∀ z ∈ b2.tail, z.deg = 3 → z.dF ≤ (b2.head hne).dF) ∧
      (∀ hne : b2 ≠ [], (b2.head hne).deg = 4 → 0 < (b2.head hne).dF) ∧
      (∀ it ∈ b2, it.deg = 2 → it.dF = 0 ∨ 2 * it.dF ≤ s5ItemsDF b2 + (b₁_fin + c.count 1 + 1)) ∧
      (∀ it ∈ b2, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ b2, it.deg = 2 →
        (∀ op ∈ it.ops, s5OpDF op = 1) ∨
          ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
            3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b2 + 6 ∧
            (∀ z ∈ b2, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
            (∀ op ∈ ops_rest, s5OpDF op = 1) ∧
            (∀ hne : b2 ≠ [], s5OpsDF ops_rest ≤ (b2.head hne).dF)) ∧
      List.Pairwise s5LexItems c2 ∧ (∀ it ∈ c2, it.valid false ∧ it.ops = []) ∧
      (∀ hne : c2 ≠ [], 3 ≤ (c2.head hne).deg) ∧
      (∀ hne : c2 ≠ [], (c2.getLast hne).deg = 2) ∧
      co2 ≠ [] ∧ (∀ y ∈ co2, y = 2) ∧
      (b2.map S5Item.deg).sum = (2 * M2 + 1) + sr2 + co2.length + c.count 1 ∧
      (b2.map S5Item.deg).sum + b₁_fin = (c2.map S5Item.deg).sum + co2.sum + c.count 1 ∧
      sr2 ≤ (c2.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c2.headD ⟨3, []⟩).deg - 3) 1 ∧
      p + q + t = (2 * M2 + 1) + s5ItemsDF b2 + b₁_fin + c.count 1 + co2.length ∧
      d = p + q + t + sr2 + s5ItemsDS b2 ∧
      s5ItemsDF c2 = 0 ∧ s5ItemsDS c2 = 0 ∧
      s5ItemsDF b2 = (st.1.map Prod.snd).sum + 3 * stp ∧
      s5MaxDeg2DF b2 = m2 ∧
      ((∃ it ∈ b2, it.deg = 2) ↔ (0 < stp ∨ st.1.any (·.1 == 2) = true)) ∧
      sr2 ≤ s5DcapInt b2 c2 + s5EndCap b2 c2 ∧
      ((∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr2 + s5ItemsDS b2) 1 ∧
        fullCycleType y = s5ItemsWMs b2 + s5ItemsBExt b2 + s5ItemsBExt c2 + Multiset.replicate b₁_fin 1 ∧
        fullCycleType z = s5ItemsCMs c2 + s5ItemsCExt b2 + s5ItemsCExt c2 + (co2 : Multiset ℕ) + Multiset.replicate (c.count 1) 1 ∧
        x * y * z = 1 ∧ Transitive x y z) →
       ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z) := by
  intro st cap stp M2 m2
  have hbr3 : 3 ≤ (b.filter (2 ≤ ·)).card := by have := congrArg Multiset.card hbL_ms; simp at this; omega
  have hrc : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card := by
    have h1 := congrArg Multiset.card hbL_ms; have h2 := congrArg Multiset.card hcL_ms; simp at h1 h2; omega
  rcases s5_stage1_setup_core hb hc heuler hab hac ha_eq hdA hbr3 hrc h1b h1c hb_ge3 hc_nu3
      hbL_pw hbL_ms hcL_pw hcL_ms with
    ⟨b1, c_in, co1, b₁_fin, sr1, hM3, hb1_len, hcin_len, hcin_deg, hb1_lex, hb1_all, hb1_hd,
     hcin_lex, hcin_all, hcin_hd, hcin_nu3, hcopw, hco_bd, hb1_pos, hc1, hsum1, hsum2, hsum_f, hd1,
     hcin_df0, hcin_ds0, hops_bd, _, _, _, hstop_cond, hst_sr, hst_co, hst1_mem, _, hst1_ms, _, hb1_d2_le1_fn, hwrap⟩
  have hco1_ne : co1 ≠ [] := by intro h; rw [h] at hst_co; simp at hst_co; clear * - hst_co hco_pos; omega
  have hsr1_pos : 1 ≤ sr1 := by clear * - hst_sr hsr_pos; omega
  have hb1_ne : b1 ≠ [] := by intro h; rw [h] at hb1_len; simp at hb1_len; omega
  have hcin_ne : c_in ≠ [] := by intro h; rw [h] at hcin_len; simp at hcin_len; omega
  have hstop : ∀ hne : b1 ≠ [],
      ((b1.head hne).deg = 3 ∨ (b1.head hne).deg = 4) ∧
      (∀ z ∈ b1.tail, z.deg ≤ 3) ∧
      ((b1.head hne).deg = 4 → 0 < (b1.head hne).dF) ∧
      (∀ z ∈ b1.tail, z.deg = 3 → z.dF ≤ (b1.head hne).dF) := by
    rcases hstop_cond with hnil | h0 | h
    · exact (hco1_ne hnil).elim
    · omega
    · exact h
  have hcin_last2 : ∀ hne : c_in ≠ [], (c_in.getLast hne).deg = 2 :=
    s5_exitC_Y2_last2 hM3 hblc hcin_len hcin_deg hcin_lex hcin_all hcL_ms hY2_card
  have hcap_eq := s5_exitC_Y2_cap_eq hM3 hblc hcin_len hcin_deg
  have hcap_c : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1 = cap := by
    dsimp only [cap]; rw [hcap_eq.1, hcap_eq.2]
  have hcap_pos : 1 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1 := by
    have hnu := hcin_nu3 (by omega)
    have hhd_eq : (c_in.headD ⟨3, []⟩).deg = (c_in[0]'(by omega)).deg := by
      rcases List.exists_cons_of_ne_nil hcin_ne with ⟨u, us, hu⟩; simp [hu]
    rcases hnu with h4 | h3
    · rw [hhd_eq]; omega
    · have hm : c_in[1]'(by omega) ∈ c_in.tail := by
        have : c_in[1]'(by omega) = c_in.tail[0]'(by simp [hcin_len]; omega) := by simp [List.getElem_tail]
        rw [this]; exact List.getElem_mem _
      have hpos : 1 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [h3]⟩)
      omega
  have hd3_b1 : (d3 : Multiset ℕ) = ((b1.filter (fun it => it.deg == 3)).map S5Item.dF : List ℕ) := by
    have h1 := congrArg (fun m : Multiset (ℕ × ℕ) => (m.filter (fun z => z.1 = 3)).map Prod.snd) hst1_ms
    rw [Multiset.filter_map, Multiset.map_map] at h1
    have hf1 : ∀ L : List (ℕ × ℕ), ((L.filter (fun z => z.1 == 3) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
        (L : Multiset (ℕ × ℕ)).filter (fun z => z.1 = 3) := fun L => by
      rw [Multiset.filter_coe]; congr 1
    have hf2 : ∀ L : List S5Item, ((L.filter (fun it => it.deg == 3) : List S5Item) : Multiset S5Item) =
        (L : Multiset S5Item).filter (fun it => it.deg = 3) := fun L => by
      rw [Multiset.filter_coe]; congr 1
    have h2 : ((st.1.filter (fun z => z.1 == 3)).map Prod.snd : Multiset ℕ) =
        ((b1.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
      simp only [← Multiset.map_coe, hf1, hf2]; exact h1
    exact hd3_ms.trans h2
  have hb1_ops1 : ∀ it ∈ b1, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    have h1 := hops_bd it hit op hop
    have h2 := h1.2 _ (List.getLast_mem hcin_ne)
    rw [hcin_last2 hcin_ne] at h2; omega
  have hb1_d2_le1 : ∀ it ∈ b1, it.deg = 2 → it.dF ≤ (b1[0]'(by omega)).dF + 1 := fun it hit h2 => by
    rcases hb1_d2_le1_fn hb1_ops1 it hit h2 with h0 | ⟨w, hwin, hw3, hwle⟩
    · omega
    · have hw_le : w.dF ≤ (b1[0]'(by omega)).dF := by
        have hcons : b1 = b1.head hb1_ne :: b1.tail := (List.cons_head_tail hb1_ne).symm
        rw [hcons] at hwin; rcases List.mem_cons.mp hwin with rfl | htl
        · rw [List.head_eq_getElem hb1_ne]
        · have hw3' : w.deg = 3 := le_antisymm ((hstop hb1_ne).2.1 w htl) hw3
          have := (hstop hb1_ne).2.2.2 w htl hw3'; rw [List.head_eq_getElem hb1_ne] at this; exact this
      omega
  rcases s5_b4_looped12_loop_sim co1.length b1 c_in co1 b₁_fin sr1 d3 rfl (by rw [hb1_len]; exact hM3)
      hb1_pos hc1 (by rw [hb1_len, hcin_len]) hb1_lex hb1_all (fun hne => (hstop hne).1) (hstop hb1_ne).2.1
      (fun hne => (hstop hne).2.2.2) hcin_lex hcin_all hcin_hd hcap_pos hcopw hco_bd
      (by rw [hb1_len]; exact hsum1) hsum2 hd3_pw hd3_b1 with
    ⟨b2, c2, co2, sr2, hb2_3, hc2_len, hb2_len, hco2_len, hsr2_eq, hb2_lex, hb2_all, hb2_hd, hb2_tl3, hb2_dom,
     hc2_lex, hc2_all, hc2_0, hc2_kc, hc2_hd, _, hco2_bd, hs1_2, hs2_2, hwms_2, hcms_2, hds_2, hdf_2,
     _, hb2_sub3, hsr2_1_fn, hb2_2, hc2_last2_fn, _, hstop_2, _, _, _, _, hmax2, hany2⟩
  rw [hcap_c] at hb2_len hco2_len hsr2_eq hdf_2 hstop_2 hmax2 hany2
  have hstp_eq : (if sr1 ≤ cap then 0 else min co1.length (sr1 - cap)) = stp := by
    dsimp only [stp]; rw [hst_sr]
    change st.2.1 < st.2.2 + cap at hsr_lt; rw [hst_sr, hst_co] at hsr_lt
    by_cases h : sr1 ≤ cap
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact min_eq_right (by omega)
  rw [hstp_eq] at hb2_len hco2_len hsr2_eq hdf_2 hmax2 hany2
  have hb2_len_M2 : b2.length = M2 := by rw [hb2_len, hb1_len]
  have hc2_len_M2 : c2.length = M2 := hc2_len.trans hb2_len_M2
  have hM2_3 : 3 ≤ M2 := hb2_len_M2 ▸ hb2_3
  have hco2_ne : co2 ≠ [] := by
    have hco1_pos : 1 ≤ co1.length := List.length_pos_of_ne_nil hco1_ne
    intro h; rw [h] at hco2_len; simp at hco2_len
    dsimp only [st, cap, stp] at hsr_lt hco2_len
    rw [hst_sr, hst_co] at hsr_lt; rw [hst_sr] at hco2_len
    clear * - hsr_lt hco2_len hco1_pos; omega
  have hsr2_1 : 1 ≤ sr2 := hsr2_1_fn hsr1_pos
  have hb2_ne : b2 ≠ [] := by intro h; rw [h] at hb2_3; simp at hb2_3
  have hc2_ne : c2 ≠ [] := by intro h; rw [h] at hc2_len; simp at hc2_len; clear * - hc2_len hb2_3; omega
  have hsr2_cap_c : sr2 ≤ (c2.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c2.headD ⟨3, []⟩).deg - 3) 1 := by
    rw [hc2_kc, hc2_hd, hcap_c]; exact hstop_2.resolve_left hco2_ne
  have hc2_last2 : ∀ hne : c2 ≠ [], (c2.getLast hne).deg = 2 := hc2_last2_fn hcin_ne (hcin_last2 hcin_ne)
  have hco2_2 : ∀ y ∈ co2, y = 2 := fun y hy => by
    have h1 := hco2_bd y hy; have h2 := h1.2 _ (List.getLast_mem hc2_ne); rw [hc2_last2 hc2_ne] at h2; omega
  have hc2_df0 : s5ItemsDF c2 = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.dF, (hc2_all it hit).2, s5OpsDF])
  have hc2_ds0 : s5ItemsDS c2 = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hc2_all it hit).2, s5OpsDS])
  have hc2_bext0 : s5ItemsBExt c2 = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.bExt, (hc2_all it hit).2, s5OpsBExt])
  have hc2_cext0 : s5ItemsCExt c2 = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.cExt, (hc2_all it hit).2, s5OpsCExt])
  have hcin_bext0 : s5ItemsBExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.bExt, (hcin_all it hit).2, s5OpsBExt])
  have hcin_cext0 : s5ItemsCExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.cExt, (hcin_all it hit).2, s5OpsCExt])
  have hb2_0 : ∀ hne : b2 ≠ [], (b2.head hne).deg = 3 ∨ (b2.head hne).deg = 4 := fun hne => by
    rw [(hb2_hd hne).1]; exact (hstop hb1_ne).1
  have hb2_deg4 : ∀ hne : b2 ≠ [], (b2.head hne).deg = 4 → 0 < (b2.head hne).dF := fun hne h4 => by
    rw [(hb2_hd hne).1] at h4; rw [(hb2_hd hne).2]; exact (hstop hb1_ne).2.2.1 h4
  have hb2_ge3_1 : ∀ it ∈ b2, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit h3 op hop =>
    hb1_ops1 it (hb2_sub3 it hit h3) op hop
  have hb2_1big : ∀ it ∈ b2, it.deg = 2 →
      (∀ op ∈ it.ops, s5OpDF op = 1) ∨
        ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
          3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b2 + 6 ∧
          (∀ z ∈ b2, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
          (∀ op ∈ ops_rest, s5OpDF op = 1) ∧
          (∀ hne : b2 ≠ [], s5OpsDF ops_rest ≤ (b2.head hne).dF) := fun it hit h2 => by
    rcases hb2_2 it hit h2 with hin1 | ⟨op0, rest, hops, h3, h3df, hle3, hr_in, _, hr0⟩
    · exact Or.inl (hb1_ops1 it hin1)
    · exact Or.inr ⟨op0, rest, hops, h3, h3df, hle3, fun op hop => by
        rcases hr_in op hop with ⟨u, hu, _, hopu⟩; exact hb1_ops1 u hu op hopu, hr0⟩
  have hb2_dom2 : ∀ it ∈ b2, it.deg = 2 → it.dF = 0 ∨ 2 * it.dF ≤ s5ItemsDF b2 + (b₁_fin + c.count 1 + 1) := by
    intro it hit h2
    rcases hb2_1big it hit h2 with h1 | ⟨op0, rest, hops, _, _, hle3, _, hr0⟩
    · right
      have hle1 : it.dF ≤ (b2[0]'(by omega)).dF + 1 := by
        rcases hb2_2 it hit h2 with hin1 | ⟨op0', _, hops', h3', _⟩
        · have := hb1_d2_le1 it hin1 h2
          have hhd := (hb2_hd hb2_ne).2
          rw [List.head_eq_getElem hb1_ne, List.head_eq_getElem hb2_ne] at hhd; omega
        · exfalso; have := h1 op0' (by rw [hops']; simp); omega
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      have hi0 : i ≠ 0 := fun h => by subst h; have := hb2_0 hb2_ne; rw [List.head_eq_getElem hb2_ne] at this; omega
      have hpair : (b2[i]'hi).dF + (b2[0]'(by omega)).dF ≤ s5ItemsDF b2 := by
        have hof : s5ItemsDF b2 = ∑ j : Fin M2, (b2[j.val]'(hb2_len_M2.symm ▸ j.isLt)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hb2_len_M2]); intro j hj _; simp
        rw [hof]
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M2 => (b2[j.val]'(hb2_len_M2.symm ▸ j.isLt)).dF)
          (Finset.subset_univ ({⟨i, hb2_len_M2 ▸ hi⟩, ⟨0, by omega⟩} : Finset (Fin M2)))
        rw [Finset.sum_pair (fun h => hi0 (congrArg Fin.val h))] at hsub; exact hsub
      clear * - hle1 hpair hb1_pos hc1; omega
    · right
      have hb2_1_ge3 : 3 ≤ (b2[1]'(by omega)).deg := by
        by_contra hlt2
        have h1_eq2 : (b2[1]'(by omega)).deg = 2 := by have := (hb2_all _ (List.getElem_mem (n := 1) (by omega))).1; omega
        have htl2 : ∀ z ∈ b2.tail, z.deg = 2 := fun z hz => by
          rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
          have hge := (hb2_all _ (List.mem_of_mem_tail (List.getElem_mem hj))).1
          have hpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) b2 :=
            hb2_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
          have hle : (b2.tail[j]'hj).deg ≤ (b2[1]'(by omega)).deg := by
            simp only [List.getElem_tail]
            cases j with | zero => exact le_rfl | succ m =>
              exact list_pairwise_ge_getElem hpw (i := 1) (j := m + 1 + 1) (by omega) (by simp at hj; omega)
          omega
        have hcons : b2 = b2.head hb2_ne :: b2.tail := (List.cons_head_tail hb2_ne).symm
        have hsp : (b2.map S5Item.deg).sum = (b2.head hb2_ne).deg + 2 * (M2 - 1) := by
          conv_lhs => rw [hcons, List.map_cons, List.sum_cons]
          have htl_s : (b2.tail.map S5Item.deg).sum = 2 * (M2 - 1) := by
            have h1 : b2.tail.map S5Item.deg = List.replicate (M2 - 1) 2 := by
              apply List.ext_getElem (by simp [hb2_len_M2]); intro i hi _
              simp only [List.getElem_map, List.getElem_replicate]
              exact htl2 _ (List.getElem_mem _)
            rw [h1, List.sum_replicate, smul_eq_mul]; omega
          rw [htl_s]
        have hco2_pos : 1 ≤ co2.length := List.length_pos_of_ne_nil hco2_ne
        rw [hb2_len_M2] at hs1_2
        rcases hb2_0 hb2_ne with h3' | h4'
        · clear * - hsp hs1_2 hsr2_1 hco2_pos hc1 h3' hM2_3; omega
        · clear * - hsp hs1_2 hsr2_1 hco2_pos hc1 h4' hM2_3; omega
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      have hi0 : i ≠ 0 := fun h => by subst h; have := hb2_0 hb2_ne; rw [List.head_eq_getElem hb2_ne] at this; omega
      have hi1 : i ≠ 1 := fun h => by subst h; omega
      have htri : (b2[i]'hi).dF + (b2[0]'(by omega)).dF + (b2[1]'(by omega)).dF ≤ s5ItemsDF b2 := by
        have hof : s5ItemsDF b2 = ∑ j : Fin M2, (b2[j.val]'(hb2_len_M2.symm ▸ j.isLt)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hb2_len_M2]); intro j hj _; simp
        rw [hof]
        let S3 : Finset (Fin M2) := {⟨i, hb2_len_M2 ▸ hi⟩, ⟨0, by omega⟩, ⟨1, by omega⟩}
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M2 => (b2[j.val]'(hb2_len_M2.symm ▸ j.isLt)).dF) (Finset.subset_univ S3)
        have hne01 : (⟨0, by omega⟩ : Fin M2) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have hne_i0 : (⟨i, hb2_len_M2 ▸ hi⟩ : Fin M2) ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
        have hne_i1 : (⟨i, hb2_len_M2 ▸ hi⟩ : Fin M2) ≠ ⟨1, by omega⟩ := fun h => hi1 (congrArg Fin.val h)
        have hS3 : ∑ j ∈ S3, (b2[j.val]'(hb2_len_M2.symm ▸ j.isLt)).dF =
            (b2[i]'hi).dF + ((b2[0]'(by omega)).dF + (b2[1]'(by omega)).dF) := by
          dsimp only [S3]; rw [Finset.sum_insert (by simp [hne_i0, hne_i1]), Finset.sum_pair hne01]
        rw [hS3] at hsub; clear * - hsub; omega
      have hop_le1 := hle3 _ (List.getElem_mem (n := 1) (by omega)) hb2_1_ge3
      have hdf_it : (b2[i]'hi).dF = s5OpDF op0 + s5OpsDF rest := by simp [S5Item.dF, hops, s5OpsDF]
      have hhr0 := hr0 hb2_ne; rw [List.head_eq_getElem hb2_ne] at hhr0
      clear * - htri hop_le1 hhr0 hdf_it hb1_pos hc1; omega
  have hst_df_sum : s5ItemsDF b1 = (st.1.map Prod.snd).sum := by
    have h1 := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map Prod.snd).sum) hst1_ms
    rw [Multiset.map_map] at h1
    simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe, Function.comp_def] using h1.symm
  have hmax2_eq : s5MaxDeg2DF b2 = m2 := by
    rw [hmax2, ← s5MaxDeg2DF_eq_pairs_foldl st.1 b1 hst1_ms]
  have hany2_eq : (∃ it ∈ b2, it.deg = 2) ↔ (0 < stp ∨ st.1.any (·.1 == 2) = true) := by
    rw [hany2, List.any_eq_true]
    constructor
    · rintro (h | ⟨it, hit, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(it.deg, it.dF), (hst1_mem _).mpr ⟨it, hit, rfl⟩, by simp [h2]⟩
    · rintro (h | ⟨z, hz, hz2⟩)
      · exact Or.inl h
      · rcases (hst1_mem z).mp hz with ⟨it, hit, rfl⟩
        exact Or.inr ⟨it, hit, by simpa using hz2⟩
  have hsum_f_2 : p + q + t = (2 * M2 + 1) + s5ItemsDF b2 + b₁_fin + c.count 1 + co2.length := by
    have hstp_le_co : stp ≤ co1.length := by
      change st.2.1 < st.2.2 + cap at hsr_lt; rw [hst_sr, hst_co] at hsr_lt
      dsimp only [stp]; rw [hst_sr]; omega
    have hstp_le_M : stp ≤ bL.length := by clear * - hb2_len hb1_len hb2_3; omega
    dsimp only [M2]; rw [hdf_2, hco2_len]; clear * - hsum_f hstp_le_co hstp_le_M; omega
  have hd_2 : d = p + q + t + sr2 + s5ItemsDS b2 := by clear * - hd1 hds_2; omega
  have hend2 : sr2 ≤ s5DcapInt b2 c2 + s5EndCap b2 c2 :=
    s5_originC_hend b2 c2 co2 hM2_3 hc1 hco2_ne hb2_len_M2 hc2_len_M2
      (hb2_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega))
      (fun it hit => (hb2_all it hit).1) (by rw [← List.head_eq_getElem hb2_ne]; exact hb2_0 hb2_ne) hb2_tl3
      (hc2_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega))
      (fun it hit => (hc2_all it hit).1.1) (by rw [hb2_len_M2] at hs1_2; exact hs1_2)
      (by
        have hhd_c2 : c2.headD ⟨3, []⟩ = c2[0]'(by omega) := by
          rcases List.exists_cons_of_ne_nil hc2_ne with ⟨u, us, hu⟩; simp [hu]
        rw [← hhd_c2]; exact hsr2_cap_c)
  refine ⟨b2, c2, co2, b₁_fin, sr2, hM2_3, hb2_len_M2, hc2_len_M2, hb1_pos, hc1, hsr2_1,
    hb2_lex, hb2_all, hb2_0, hb2_tl3, hb2_dom, hb2_deg4, hb2_dom2, hb2_ge3_1, hb2_1big,
    hc2_lex, hc2_all, hc2_0, hc2_last2, hco2_ne, hco2_2,
    by rw [hb2_len_M2] at hs1_2; exact hs1_2, hs2_2, hsr2_cap_c, hsum_f_2, hd_2, hc2_df0, hc2_ds0,
    by rw [hdf_2, hst_df_sum], hmax2_eq, hany2_eq, hend2, ?_⟩
  rintro ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  apply hwrap
  refine ⟨x, y, z, by rw [hx, hcin_ds0, add_zero, hds_2], ?_, ?_, hxyz, htr⟩
  · rw [hy, hc2_bext0, hcin_bext0, add_zero, add_zero, hwms_2]
  · rw [hz, hc2_cext0, hcin_cext0, add_zero, add_zero]
    have h1 : s5ItemsCMs c2 + s5ItemsCExt b2 + (co2 : Multiset ℕ) = s5ItemsCMs c_in + s5ItemsCExt b1 + (co1 : Multiset ℕ) := by
      have := hcms_2; rw [add_assoc (s5ItemsCMs c2), add_comm (co2 : Multiset ℕ), ← add_assoc] at this
      rw [add_assoc (s5ItemsCMs c_in), add_comm (co1 : Multiset ℕ), ← add_assoc] at this; exact this
    rw [h1]

private lemma h3_h3_h1_h1_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbl3 hblc h1b h1c hb_ge3 hc_nu3 hbL_pw hbL_ms hcL_pw hcL_ms hcond
  have _ := ha; have _ := hs1
  dsimp only at hcond
  change 0 < ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.2 ∧
      0 < ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.1 ∧
      (c.filter (3 ≤ ·)).card < bL.length ∧
      ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.1 <
        ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.2 +
        (((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1) ∧ _ at hcond
  rcases hcond with ⟨hco_pos, hsr_pos, hY2_card, hsr_lt, hhi⟩
  let raw3 := (((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).1.filter (·.1 == 3)).map Prod.snd
  let d3 := s5SortNatAsc raw3
  rcases s5SortNatAsc_props raw3 with ⟨hd3_ms, hd3_pw⟩
  rcases s5_exitC1_setup hb hc heuler hab hac ha_eq hdA hbl3 hblc h1b h1c hb_ge3 hc_nu3
      hbL_pw hbL_ms hcL_pw hcL_ms hd3_pw hd3_ms hco_pos hsr_pos hY2_card hsr_lt with
    ⟨b2, c2, co2, b₁_fin, sr2, hM2_3, hb2_len, hc2_len, hb1_pos, hc1, hsr2_1,
     hb2_lex, hb2_all, hb2_0, _, _, _, _, _, _, hc2_lex, hc2_all, hc2_0, _, _, hco2_2,
     hs1_2, hs2_2, _, hsum_f_2, hd_2, hc2_df0, hc2_ds0, _, _, _, hend2, hwrap2⟩
  have hb2_ne : b2 ≠ [] := by intro h; rw [h] at hb2_len; simp at hb2_len; clear * - hb2_len hM2_3; omega
  have hc2_ne : c2 ≠ [] := by intro h; rw [h] at hc2_len; simp at hc2_len; clear * - hc2_len hM2_3; omega
  have hbpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) b2 :=
    hb2_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c2 :=
    hc2_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hb2_0g : 3 ≤ (b2[0]'(by clear * - hb2_len hM2_3; omega)).deg := by
    rw [← List.head_eq_getElem hb2_ne]; rcases hb2_0 hb2_ne with h3 | h4
    · clear * - h3; omega
    · clear * - h4; omega
  have hc2_0g : 3 ≤ (c2[0]'(by clear * - hc2_len hM2_3; omega)).deg := by rw [← List.head_eq_getElem hc2_ne]; exact hc2_0 hc2_ne
  apply hwrap2
  rcases hhi with htM | ⟨h3A_M, h3A_t⟩
  · have hres := s5_t_lt_M_universal (d := d) hM2_3 hp2 hpq hqt htM b2 c2 co2 hb2_len hc2_len
      hbpw hb2_all hb2_0g hcpw (fun it hit => (hc2_all it hit).1) hc2_0g
      (fun y hy => by rw [hco2_2 y hy]) hs1_2 hs2_2
      (by rw [hc2_df0, add_zero]; exact hsum_f_2) (by rw [hc2_ds0, add_zero]; exact hd_2) hend2
    simpa only [hc2_ds0, add_zero] using hres
  · have hres := s5_3A_universal (d := d) hM2_3 hp2 hq3 h3A_M h3A_t b2 c2 co2 hb2_len hc2_len
      hbpw hb2_all hb2_0g hcpw (fun it hit => (hc2_all it hit).1) hc2_0g
      (fun y hy => by rw [hco2_2 y hy]) (by clear * - hc1; omega) hs1_2 hs2_2
      (by rw [hc2_df0, add_zero]; exact hsum_f_2) (by rw [hc2_ds0, add_zero]; exact hd_2) (Or.inr hend2)
    simpa only [hc2_ds0, add_zero] using hres

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1.h3_h3_h1_h1_main
