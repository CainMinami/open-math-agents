import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Proof of R1.H2.R1.H3 (Pillar 1, max(b), max(c) <= 3)
-- Credit: @pokemonlover1234
--
-- Proves Pillar 1 (max(b) <= 3, max(c) <= 3, count 3 >= 2, non-Euclidean).

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3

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

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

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

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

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

private lemma facesState_attach_digon_W {r d s nb nc x : ℕ} (hx : 1 ≤ x) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + x) (s + (x - 1)) nb nc
      (Function.update F t₀ (F t₀ + 1))
      bw (Function.update bc j₀ (bc j₀ + x))
      wTouch cTouch adj ({x} + b_ext) c_ext :=
  facesState_symm_bc (facesState_attach_digon_C hx (facesState_symm_bc h) j₀ t₀ hjt)

private lemma facesState_add_loop2 {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + 2) (s + 1) nb nc
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + 2)) bc
      wTouch cTouch adj b_ext ({2} + c_ext) :=
  facesState_attach_digon_C (y := 2) (by omega) h i₀ t₀ hit

private lemma facesState_add_loop2_iter (k : ℕ) {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + 2 * k) (s + k) nb nc
      (Function.update F t₀ (F t₀ + k))
      (Function.update bw i₀ (bw i₀ + 2 * k)) bc
      wTouch cTouch adj b_ext (Multiset.replicate k 2 + c_ext) := by
  induction k with
  | zero => simpa [Function.update_eq_self] using h
  | succ k ih =>
    have h1 := facesState_add_loop2 ih i₀ t₀ hit
    have hF : Function.update (Function.update F t₀ (F t₀ + k)) t₀
        (Function.update F t₀ (F t₀ + k) t₀ + 1) = Function.update F t₀ (F t₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    have hbw : Function.update (Function.update bw i₀ (bw i₀ + 2 * k)) i₀
        (Function.update bw i₀ (bw i₀ + 2 * k) i₀ + 2) = Function.update bw i₀ (bw i₀ + 2 * (k + 1)) := by
      rw [Function.update_self, Function.update_idem,
        show bw i₀ + 2 * k + 2 = bw i₀ + 2 * (k + 1) by omega]
    have hrep : ({2} : Multiset ℕ) + (Multiset.replicate k 2 + c_ext) =
        Multiset.replicate (k + 1) 2 + c_ext := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [hF, hbw, hrep] at h1
    exact facesState_cast (by omega) h1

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

private lemma facesState_add_b1 {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + 1) s nb nc
      (Function.update F t₀ (F t₀ + 1))
      bw (Function.update bc j₀ (bc j₀ + 1))
      wTouch cTouch adj ({1} + b_ext) c_ext :=
  facesState_attach_digon_W (x := 1) le_rfl h j₀ t₀ hjt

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

private lemma facesState_add_looped_12_pair {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) (lp : ℕ) :
    HasFacesState r (d + (2 + 2 * lp)) (s + lp) nb nc
      (Function.update F t₀ (F t₀ + (2 + lp)))
      (Function.update bw i₀ (bw i₀ + 1)) bc
      wTouch cTouch adj ({1 + 2 * lp} + b_ext) (Multiset.replicate (lp + 1) 2 + c_ext) := by
  have h1 := facesState_add_black_leaf h i₀ t₀ hit
  have h2 := facesState_add_white_leaf h1 (Fin.last nc) t₀ (by simp)
  have h3 := facesState_add_loop2_iter lp h2 (Fin.last nb) t₀ (by simp)
  have h4 := facesState_trim (nb₀ := nb) (nc₀ := nc) (by omega) (by omega) h3
  have hF : Function.update (Function.update (Function.update F t₀ (F t₀ + 1)) t₀
      (Function.update F t₀ (F t₀ + 1) t₀ + 1)) t₀
      (Function.update (Function.update F t₀ (F t₀ + 1)) t₀
        (Function.update F t₀ (F t₀ + 1) t₀ + 1) t₀ + lp) =
      Function.update F t₀ (F t₀ + (2 + lp)) := by
    simp [Function.update_self, Function.update_idem]; ring_nf
  have hbw_trim : (fun i : Fin nb => Function.update
      (Fin.snoc (α := fun _ => ℕ) (Function.update bw i₀ (bw i₀ + 1)) 1)
      (Fin.last nb) (Fin.snoc (α := fun _ => ℕ) (Function.update bw i₀ (bw i₀ + 1)) 1 (Fin.last nb) + 2 * lp)
      (Fin.castLE (by omega) i)) = Function.update bw i₀ (bw i₀ + 1) := by
    funext i
    have hne : (Fin.castLE (by omega) i : Fin (nb + 1)) ≠ Fin.last nb := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [Function.update_of_ne hne]; exact Fin.snoc_castSucc _ _ _
  have hbc_trim : (fun j : Fin nc => Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc)
      (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1) (Fin.castLE (by omega) j)) = bc := by
    funext j
    have hne : (Fin.castLE (by omega) j : Fin (nc + 1)) ≠ Fin.last nc := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [Function.update_of_ne hne]; exact Fin.snoc_castSucc _ _ _
  have hb_tail : (List.ofFn (fun i : Fin (nb + 1 - nb) =>
      Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bw i₀ (bw i₀ + 1)) 1)
        (Fin.last nb) (Fin.snoc (α := fun _ => ℕ) (Function.update bw i₀ (bw i₀ + 1)) 1 (Fin.last nb) + 2 * lp)
        ⟨nb + i.val, by omega⟩) : Multiset ℕ) = {1 + 2 * lp} := by
    have hlen : nb + 1 - nb = 1 := by omega
    have haux : ∀ (m : ℕ) (hm : m = 1) (f : Fin m → ℕ),
        f ⟨0, by omega⟩ = 1 + 2 * lp → (List.ofFn f : Multiset ℕ) = {1 + 2 * lp} := by
      rintro _ rfl f hf; rw [List.ofFn_succ, List.ofFn_zero]; exact congrArg (fun x => ({x} : Multiset ℕ)) hf
    exact haux (nb + 1 - nb) hlen _ (by
      rw [show (⟨nb + (⟨0, by omega⟩ : Fin (nb + 1 - nb)).val, by omega⟩ : Fin (nb + 1)) = Fin.last nb from rfl,
          Function.update_self, Fin.snoc_last])
  have hc_tail : (List.ofFn (fun j : Fin (nc + 1 - nc) =>
      Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc)
        (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)
        ⟨nc + j.val, by omega⟩) : Multiset ℕ) = {2} := by
    have hlen : nc + 1 - nc = 1 := by omega
    have haux : ∀ (m : ℕ) (hm : m = 1) (f : Fin m → ℕ),
        f ⟨0, by omega⟩ = 2 → (List.ofFn f : Multiset ℕ) = {2} := by
      rintro _ rfl f hf; rw [List.ofFn_succ, List.ofFn_zero]; exact congrArg (fun x => ({x} : Multiset ℕ)) hf
    exact haux (nc + 1 - nc) hlen _ (by
      rw [show (⟨nc + (⟨0, by omega⟩ : Fin (nc + 1 - nc)).val, by omega⟩ : Fin (nc + 1)) = Fin.last nc from rfl,
          Function.update_self, Fin.snoc_last])
  have hc_ext_eq : ({2} : Multiset ℕ) + (Multiset.replicate lp 2 + c_ext) =
      Multiset.replicate (lp + 1) 2 + c_ext := by
    rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  rw [hF, hbw_trim, hbc_trim, hb_tail, hc_tail, hc_ext_eq] at h4
  refine facesState_congr (by omega) rfl rfl rfl ?_ ?_ ?_ h4
  · intro i t hit'
    show (Fin.snoc (α := fun _ => Fin r → Prop) wTouch (fun t => t = t₀)) (Fin.castLE (by omega) i) t
    rw [show (Fin.castLE (by omega) i : Fin (nb + 1)) = Fin.castSucc i from rfl, Fin.snoc_castSucc]
    exact hit'
  · intro j t hjt'
    show (Fin.snoc (α := fun _ => Fin r → Prop) cTouch (fun t => t = t₀)) (Fin.castLE (by omega) j) t
    rw [show (Fin.castLE (by omega) j : Fin (nc + 1)) = Fin.castSucc j from rfl, Fin.snoc_castSucc]
    exact hjt'
  · intro i j hij
    rw [show (Fin.castLE (by omega) i : Fin (nb + 1)) = Fin.castSucc i from rfl,
        show (Fin.castLE (by omega) j : Fin (nc + 1)) = Fin.castSucc j from rfl,
        Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact hij

private lemma facesState_add_looped_12_list :
    ∀ (lps : List ℕ) {r d s nb nc : ℕ} {F : Fin r → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (t₀ : Fin r) (eb : Fin nb → ℕ),
      HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i, 0 < eb i → wTouch i t₀) →
      (∑ i, eb i) = lps.length →
      HasFacesState r (d + 2 * lps.length + 2 * lps.sum) (s + lps.sum) nb nc
        (Function.update F t₀ (F t₀ + (2 * lps.length + lps.sum)))
        (fun i => bw i + eb i) bc
        wTouch cTouch adj
        ((lps.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + b_ext)
        (Multiset.replicate (lps.length + lps.sum) 2 + c_ext) := by
  intro lps
  induction lps with
  | nil =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb h _ hsum
    have h0 : ∀ i, eb i = 0 := fun i => (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    exact facesState_congr (d := d) (F := F) (bw := bw) (bc := bc) (by simp)
      (by simp [Function.update_eq_self]) (by funext i; simp [h0]) rfl
      (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) (by simpa using h)
  | cons lp rest ih =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb h hwt hsum
    have hne : ∃ i : Fin nb, 0 < eb i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, eb i = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
      simp at hsum; omega
    rcases hne with ⟨i₀, hi₀⟩
    let eb' : Fin nb → ℕ := Function.update eb i₀ (eb i₀ - 1)
    have heb'_sum : ∑ i, eb' i = rest.length := by
      have h1 := Finset.add_sum_erase Finset.univ eb' (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ eb (Finset.mem_univ i₀)
      have her : ∑ i ∈ Finset.univ.erase i₀, eb' i = ∑ i ∈ Finset.univ.erase i₀, eb i :=
        Finset.sum_congr rfl (fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)
      have hv : eb' i₀ = eb i₀ - 1 := Function.update_self _ _ _
      simp at hsum; omega
    have h1 := facesState_add_looped_12_pair h i₀ t₀ (hwt i₀ hi₀) lp
    have h2 := ih t₀ eb' h1 (fun i hi => by
      by_cases heq : i = i₀
      · subst heq; exact hwt i hi₀
      · dsimp only [eb'] at hi; rw [Function.update_of_ne heq] at hi; exact hwt i hi) heb'_sum
    have hF_eq : Function.update (Function.update F t₀ (F t₀ + (2 + lp))) t₀
        (Function.update F t₀ (F t₀ + (2 + lp)) t₀ + (2 * rest.length + rest.sum)) =
        Function.update F t₀ (F t₀ + (2 * (lp :: rest).length + (lp :: rest).sum)) := by
      simp [Function.update_self, Function.update_idem]; ring_nf
    have hbw_eq : (fun i => Function.update bw i₀ (bw i₀ + 1) i + eb' i) = fun i => bw i + eb i := by
      funext i; by_cases heq : i = i₀
      · subst heq; simp [eb', Function.update_self]; omega
      · simp [eb', Function.update_of_ne heq]
    have hb_eq : (rest.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + ({1 + 2 * lp} + b_ext) =
        ((lp :: rest).map (fun lp => 1 + 2 * lp) : Multiset ℕ) + b_ext := by
      simp only [List.map_cons, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    have hc_eq : Multiset.replicate (rest.length + rest.sum) 2 + (Multiset.replicate (lp + 1) 2 + c_ext) =
        Multiset.replicate ((lp :: rest).length + (lp :: rest).sum) 2 + c_ext := by
      rw [← add_assoc, ← Multiset.replicate_add]
      congr 2; simp; omega
    have hs_eq : s + lp + rest.sum = s + (lp :: rest).sum := by simp; omega
    rw [hF_eq, hbw_eq, hb_eq, hc_eq, hs_eq] at h2
    exact facesState_cast (by simp; omega) h2

private lemma min3_cases (a b c : ℕ) : min a (min b c) = a ∨ min a (min b c) = b ∨ min a (min b c) = c := by
  rcases min_choice a (min b c) with h | h
  · exact Or.inl h
  · rcases min_choice b c with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))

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

private lemma thetaWB_add_chain3_faces {d s l₁ l₂ l₃ M F0 F1 F2 : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    {bw bc : Fin M → ℕ} {adj : Fin M → Fin M → Prop} {b_ext c_ext : Multiset ℕ}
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
    (e0 e1 e2 : Fin M → ℕ) (k0 k1 k2 : ℕ)
    (he0_t : ∀ i, 0 < e0 i → i.val = 0 ∨ i.val < l₁ ∨ l₁ + l₂ - 1 ≤ i.val)
    (he1_t : ∀ i, 0 < e1 i → i.val = 0 ∨ i.val < l₁ ∨ (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1))
    (he2_t : ∀ i, 0 < e2 i → i.val = 0 ∨ (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1) ∨ l₁ + l₂ - 1 ≤ i.val)
    (he0_s : ∑ i, e0 i = k0) (he1_s : ∑ i, e1 i = k1) (he2_s : ∑ i, e2 i = k2) :
    HasFacesState 3 (d + 4 * (k0 + k1 + k2)) (s + (k0 + k1 + k2)) M M
      ![F0 + 3 * k0, F1 + 3 * k1, F2 + 3 * k2]
      (fun i => bw i + e0 i + e1 i + e2 i) bc
      (fun i t => i.val = 0 ∨
        (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
      (fun j t => j.val = 0 ∨
        (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)))
      adj (Multiset.replicate (k0 + k1 + k2) 3 + b_ext)
      (Multiset.replicate (2 * (k0 + k1 + k2)) 2 + c_ext) := by
  have _ := hl₁; have _ := hl₂; have _ := hl₃; have _ := hM
  have h1 := facesState_add_looped_12_list (List.replicate k0 1) (0 : Fin 3) e0 h
    (fun i hi => by
      rcases he0_t i hi with h0 | h1 | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inr rfl⟩)))
    (by simp [he0_s])
  have h2 := facesState_add_looped_12_list (List.replicate k1 1) (1 : Fin 3) e1 h1
    (fun i hi => by
      rcases he1_t i hi with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩)))
    (by simp [he1_s])
  have h3 := facesState_add_looped_12_list (List.replicate k2 1) (2 : Fin 3) e2 h2
    (fun i hi => by
      rcases he2_t i hi with h0 | h2 | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl rfl⟩)))
    (by simp [he2_s])
  have hmap3 : ∀ k, ((List.replicate k 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) =
      Multiset.replicate k 3 := fun k => by
    rw [List.map_replicate]; rfl
  have hF_eq : Function.update (Function.update (Function.update ![F0, F1, F2] (0 : Fin 3)
      (![F0, F1, F2] 0 + (2 * (List.replicate k0 1).length + (List.replicate k0 1).sum)))
      (1 : Fin 3)
      (Function.update ![F0, F1, F2] 0
        (![F0, F1, F2] 0 + (2 * (List.replicate k0 1).length + (List.replicate k0 1).sum)) 1 +
        (2 * (List.replicate k1 1).length + (List.replicate k1 1).sum)))
      (2 : Fin 3)
      (Function.update (Function.update ![F0, F1, F2] 0
        (![F0, F1, F2] 0 + (2 * (List.replicate k0 1).length + (List.replicate k0 1).sum))) 1
        (Function.update ![F0, F1, F2] 0
          (![F0, F1, F2] 0 + (2 * (List.replicate k0 1).length + (List.replicate k0 1).sum)) 1 +
          (2 * (List.replicate k1 1).length + (List.replicate k1 1).sum)) 2 +
        (2 * (List.replicate k2 1).length + (List.replicate k2 1).sum)) =
      ![F0 + 3 * k0, F1 + 3 * k1, F2 + 3 * k2] := by
    funext r; fin_cases r <;> simp <;> omega
  have hb_eq : ((List.replicate k2 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
      (((List.replicate k1 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
      (((List.replicate k0 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) + b_ext)) =
      Multiset.replicate (k0 + k1 + k2) 3 + b_ext := by
    rw [hmap3, hmap3, hmap3]
    have hr : Multiset.replicate k2 3 + (Multiset.replicate k1 3 + Multiset.replicate k0 3) =
        Multiset.replicate (k0 + k1 + k2) 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
    calc Multiset.replicate k2 3 + (Multiset.replicate k1 3 + (Multiset.replicate k0 3 + b_ext))
        = (Multiset.replicate k2 3 + (Multiset.replicate k1 3 + Multiset.replicate k0 3)) + b_ext := by abel
      _ = Multiset.replicate (k0 + k1 + k2) 3 + b_ext := by rw [hr]
  have hc_eq : Multiset.replicate ((List.replicate k2 1).length + (List.replicate k2 1).sum) 2 +
      (Multiset.replicate ((List.replicate k1 1).length + (List.replicate k1 1).sum) 2 +
      (Multiset.replicate ((List.replicate k0 1).length + (List.replicate k0 1).sum) 2 + c_ext)) =
      Multiset.replicate (2 * (k0 + k1 + k2)) 2 + c_ext := by
    simp only [List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one]
    have hr : Multiset.replicate (k2 + k2) 2 +
        (Multiset.replicate (k1 + k1) 2 + Multiset.replicate (k0 + k0) 2) =
        Multiset.replicate (2 * (k0 + k1 + k2)) 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
    calc Multiset.replicate (k2 + k2) 2 +
          (Multiset.replicate (k1 + k1) 2 + (Multiset.replicate (k0 + k0) 2 + c_ext))
        = (Multiset.replicate (k2 + k2) 2 +
            (Multiset.replicate (k1 + k1) 2 + Multiset.replicate (k0 + k0) 2)) + c_ext := by abel
      _ = Multiset.replicate (2 * (k0 + k1 + k2)) 2 + c_ext := by rw [hr]
  have hs_eq : s + (List.replicate k0 1).sum + (List.replicate k1 1).sum +
      (List.replicate k2 1).sum = s + (k0 + k1 + k2) := by simp; omega
  have hd_eq : d + 2 * (List.replicate k0 1).length + 2 * (List.replicate k0 1).sum +
      2 * (List.replicate k1 1).length + 2 * (List.replicate k1 1).sum +
      2 * (List.replicate k2 1).length + 2 * (List.replicate k2 1).sum =
      d + 4 * (k0 + k1 + k2) := by simp; omega
  rw [hF_eq, hb_eq, hc_eq, hs_eq] at h3
  exact facesState_cast hd_eq h3

private lemma facesState_add_diag_digons {r d s M : ℕ} {F : Fin r → ℕ}
    {bw bc : Fin M → ℕ} {wTouch cTouch : Fin M → Fin r → Prop}
    {adj : Fin M → Fin M → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s M M F bw bc wTouch cTouch adj b_ext c_ext)
    (dg : Fin M → ℕ) (hdg : ∀ i, 0 < dg i → adj i i) :
    HasFacesState r (d + ∑ i, dg i) (s + ∑ i, dg i) M M F
      (fun i => bw i + dg i) (fun j => bc j + dg j)
      wTouch cTouch adj b_ext c_ext := by
  let mat : Fin M → Fin M → ℕ := fun i j => if i = j then dg i else 0
  have hmat : ∀ i j, 0 < mat i j → adj i j := fun i j hij => by
    dsimp only [mat] at hij
    split_ifs at hij with heq
    · subst heq; exact hdg i hij
    · omega
  have h1 := facesState_add_digons_mat h mat hmat
  have hrow : ∀ i : Fin M, ∑ j : Fin M, mat i j = dg i := fun i => by
    simp [mat]
  have hcol : ∀ j : Fin M, ∑ i : Fin M, mat i j = dg j := fun j => by
    simp [mat]
  simp_rw [hrow, hcol] at h1
  exact h1

private lemma ofFn_ind_23 {M : ℕ} (hM : 1 ≤ M) (S : Finset (Fin M))
    (h0 : (⟨0, by omega⟩ : Fin M) ∉ S) :
    (List.ofFn (fun i : Fin M => (if i.val = 0 then 3 else 2) + (if i ∈ S then 1 else 0)) :
      Multiset ℕ) =
    Multiset.replicate (1 + S.card) 3 + Multiset.replicate (M - 1 - S.card) 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hM1 : M = (M - 1) + 1 := by omega
    have hbase : ∀ n : ℕ,
        (List.ofFn (fun i : Fin (n + 1) => if i.val = 0 then 3 else 2) : Multiset ℕ) =
        Multiset.replicate 1 3 + Multiset.replicate n 2 := fun n => by
      rw [List.ofFn_succ]
      have htail : List.ofFn (fun i : Fin n => if i.succ.val = 0 then 3 else 2) =
          List.replicate n 2 := by
        apply List.ext_getElem <;> simp
      rw [htail, ← Multiset.cons_coe, Multiset.replicate_one, Multiset.singleton_add]; rfl
    have hcast : ∀ {n m : ℕ} (h : n = m),
        (List.ofFn (fun i : Fin n => if i.val = 0 then 3 else 2) : Multiset ℕ) =
        (List.ofFn (fun i : Fin m => if i.val = 0 then 3 else 2) : Multiset ℕ) := by
      intro n m h; subst h; rfl
    simpa using (hcast hM1).trans (hbase (M - 1))
  | @insert a s has ih =>
    have ha0 : a ≠ ⟨0, by omega⟩ := fun heq => h0 (heq ▸ Finset.mem_insert_self a s)
    have h0s : (⟨0, by omega⟩ : Fin M) ∉ s := fun hm => h0 (Finset.mem_insert_of_mem hm)
    have ihs := ih h0s
    have hsc : s.card < M - 1 := by
      have hsub : insert (⟨0, by omega⟩ : Fin M) (insert a s) ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem has, Finset.card_univ,
        Fintype.card_fin] at hcard
      omega
    let f : Fin M → ℕ := fun i => (if i.val = 0 then 3 else 2) + (if i ∈ s then 1 else 0)
    have hfa : f a = 2 := by
      have hav : a.val ≠ 0 := fun hv => ha0 (Fin.ext hv)
      simp [f, hav, has]
    have hupd : (fun i : Fin M =>
        (if i.val = 0 then 3 else 2) + (if i ∈ insert a s then 1 else 0)) =
        Function.update f a (f a + 1) := by
      funext i
      by_cases hi : i = a
      · subst i; simp [f, hfa, has, show a.val ≠ 0 from fun hv => ha0 (Fin.ext hv)]
      · simp [f, hi]
    rw [hupd]
    have hoff := ofFn_update_add_k f a 1
    rw [hfa, ihs] at hoff
    have hrep2 : Multiset.replicate (M - 1 - s.card) 2 =
        Multiset.replicate (M - 1 - (insert a s).card) 2 + {2} := by
      rw [Finset.card_insert_of_notMem has, add_comm, Multiset.singleton_add,
        ← Multiset.replicate_succ]
      congr 1; omega
    have hrep3 : Multiset.replicate (1 + s.card) 3 + {3} =
        Multiset.replicate (1 + (insert a s).card) 3 := by
      rw [Finset.card_insert_of_notMem has, add_comm, Multiset.singleton_add,
        ← Multiset.replicate_succ]
      congr 1
    rw [hfa]
    apply add_right_cancel (b := {2})
    calc (List.ofFn (Function.update f a (2 + 1)) : Multiset ℕ) + {2}
        = (Multiset.replicate (1 + s.card) 3 + Multiset.replicate (M - 1 - s.card) 2) + {3} := hoff
      _ = (Multiset.replicate (1 + s.card) 3 + {3}) +
          (Multiset.replicate (M - 1 - (insert a s).card) 2 + {2}) := by rw [hrep2]; abel
      _ = (Multiset.replicate (1 + (insert a s).card) 3 +
          Multiset.replicate (M - 1 - (insert a s).card) 2) + {2} := by rw [hrep3]; abel

private lemma fin_Ico_card {N u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    (Finset.univ.filter (fun i : Fin N => u ≤ i.val ∧ i.val < v)).card = v - u := by
  have _ := hu; have _ := huv
  have hbij : (Finset.univ.filter (fun i : Fin N => u ≤ i.val ∧ i.val < v)).card =
      (Finset.Ico u v).card := by
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h)
      (fun n hn => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr hi
    · rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
      exact ⟨⟨n, by omega⟩, by simp [h1, h2], rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma pillar123_3A_s0 {d p q t s rb rc a₃ c₃ b₁ c₁ : ℕ}
    (sd j a3_in c3_in : ℕ)
    {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hdA : p + q + t + s = d)
    (ha3_le : a₃ ≤ rb) (hc3_le : c₃ ≤ rc) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdB : 2 * rb + a₃ + b₁ = d) (hdC : 2 * rc + c₃ + c₁ = d)
    (heuler_f : p + q + t = rb + b₁ + rc + c₁ + 1)
    (_hM_rb : p + q - 1 ≤ rb) (_hM_rc : p + q - 1 ≤ rc) (h3A_t : p + q - 1 ≤ t)
    (hsdj : sd + j = s) (ha3lo : 1 + sd + j ≤ a3_in) (ha3hi : a3_in ≤ min a₃ (p + q - 1))
    (hc3lo : 1 + sd ≤ c3_in) (hc3hi : c3_in ≤ min c₃ (p + q - 1))
    (hjb : j ≤ a₃ - a3_in) (_hjc : 2 * j ≤ rc - c₃)
    (hB_card_eq : (p + q - 1) - a3_in ≤ rb - a₃)
    (hC_card_eq : (p + q - 1) - c3_in + 2 * j ≤ rc - c₃)
    (hpos : 0 < t - (p + q - 1) - 3 * j → 1 ≤ (a3_in - 1 - sd - j) + (c3_in - 1 - sd)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let M := p + q - 1
  have hM_eq : p + 1 + q - 2 = M := by clear * - hp2 hq3; dsimp only [M]; omega
  have hM4 : 4 ≤ M := by clear * - hp2 hq3; dsimp only [M]; omega
  have hm_rem : 3 * j ≤ t - M := by
    dsimp only [M] at *
    clear * - ha3_le hc3_le h3A_t heuler_f ha3lo ha3hi hc3lo hc3hi
      hjb hB_card_eq hC_card_eq hb1 hc1 hp2 hq3
    omega
  rcases thetaWB_facesState (l₁ := p) (l₂ := 1) (l₃ := q) (by omega) le_rfl (by omega) with
    ⟨adj, hadj_diag, _, _, _, _, _, _, _, hth⟩
  have htouch0 : ∀ i : Fin (p + 1 + q - 2),
      i.val = 0 ∨ (i.val < p ∧ ((0 : Fin 3).val = 0 ∨ (0 : Fin 3).val = 1)) ∨
        (p ≤ i.val ∧ i.val < p + 1 - 1 ∧ ((0 : Fin 3).val = 1 ∨ (0 : Fin 3).val = 2)) ∨
        (p + 1 - 1 ≤ i.val ∧ ((0 : Fin 3).val = 2 ∨ (0 : Fin 3).val = 0)) := fun i => by
    by_cases h0 : i.val = 0
    · exact Or.inl h0
    · by_cases hp : i.val < p
      · exact Or.inr (Or.inl ⟨hp, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr rfl⟩))
  let dg : Fin (p + 1 + q - 2) → ℕ := fun i => if 1 ≤ i.val ∧ i.val < sd + 1 then 1 else 0
  have hdg_sum : ∑ i, dg i = sd := by
    dsimp only [dg]; rw [Finset.sum_boole, Nat.cast_id]
    have := fin_Ico_card (N := p + 1 + q - 2) (u := 1) (v := sd + 1) le_rfl
      (by omega) (by clear * - hM_eq ha3lo ha3hi; dsimp only [M] at *; omega)
    omega
  have h1 := facesState_add_diag_digons hth dg (fun i hi => by
    dsimp only [dg] at hi; split_ifs at hi with hcond
    · exact hadj_diag i hcond.1
    · omega)
  let ech : Fin (p + 1 + q - 2) → ℕ :=
    fun i => if sd + 1 ≤ i.val ∧ i.val < sd + 1 + j then 1 else 0
  have hech_sum : ∑ i, ech i = j := by
    dsimp only [ech]; rw [Finset.sum_boole, Nat.cast_id]
    have := fin_Ico_card (N := p + 1 + q - 2) (u := sd + 1) (v := sd + 1 + j) (by omega)
      (by omega) (by clear * - hM_eq ha3lo ha3hi; dsimp only [M] at *; omega)
    omega
  have h2 := facesState_add_looped_12_list (List.replicate j 1) (0 : Fin 3) ech h1
    (fun i _ => htouch0 i) (by simp [hech_sum])
  let eb : Fin (p + 1 + q - 2) → ℕ :=
    fun i => if sd + 1 + j ≤ i.val ∧ i.val < a3_in then 1 else 0
  let ec : Fin (p + 1 + q - 2) → ℕ :=
    fun i => if sd + 1 ≤ i.val ∧ i.val < c3_in then 1 else 0
  have heb_sum : ∑ i, eb i = a3_in - 1 - sd - j := by
    dsimp only [eb]; rw [Finset.sum_boole, Nat.cast_id]
    have := fin_Ico_card (N := p + 1 + q - 2) (u := sd + 1 + j) (v := a3_in) (by omega)
      (by clear * - ha3lo; omega) (by clear * - hM_eq ha3hi; dsimp only [M] at *; omega)
    omega
  have hec_sum : ∑ i, ec i = c3_in - 1 - sd := by
    dsimp only [ec]; rw [Finset.sum_boole, Nat.cast_id]
    have := fin_Ico_card (N := p + 1 + q - 2) (u := sd + 1) (v := c3_in) (by omega)
      (by clear * - hc3lo; omega) (by clear * - hM_eq hc3hi; dsimp only [M] at *; omega)
    omega
  let B_in : Multiset ℕ :=
    Multiset.replicate (a₃ - a3_in - j) 3 + Multiset.replicate (rb - a₃ - (M - a3_in)) 2 +
    Multiset.replicate b₁ 1
  let C_in : Multiset ℕ :=
    Multiset.replicate (c₃ - c3_in) 3 + Multiset.replicate (rc - c₃ - (M - c3_in) - 2 * j) 2 +
    Multiset.replicate c₁ 1
  have ha3hi' : a3_in ≤ a₃ ∧ a3_in ≤ M := by clear * - ha3hi; dsimp only [M]; omega
  have hc3hi' : c3_in ≤ c₃ ∧ c3_in ≤ M := by clear * - hc3hi; dsimp only [M]; omega
  have hcard : B_in.card + C_in.card = t - M - 3 * j := by
    simp only [B_in, C_in, Multiset.card_add, Multiset.card_replicate]
    clear * - hM4 h3A_t heuler_f ha3_le hc3_le ha3lo ha3hi' hc3lo hc3hi' hjb hB_card_eq hC_card_eq hm_rem hp2 hq3
    dsimp only [M] at *; omega
  have hBsum : (∑ i, eb i) + B_in.sum = t - M - 3 * j := by
    rw [heb_sum]; simp only [B_in, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    clear * - hM4 h3A_t hdA hdB hsdj ha3_le ha3lo ha3hi' hjb hB_card_eq hm_rem hp2 hq3
    dsimp only [M] at *; omega
  have hCsum : (∑ i, ec i) + C_in.sum = t - M - 3 * j := by
    rw [hec_sum]; simp only [C_in, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    clear * - hM4 h3A_t hdA hdC hsdj hc3_le hc3lo hc3hi' hC_card_eq hm_rem hp2 hq3
    dsimp only [M] at *; omega
  have hBpos : ∀ x ∈ B_in, 0 < x := fun x hx => by
    simp only [B_in, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  have hCpos : ∀ y ∈ C_in, 0 < y := fun y hy => by
    simp only [C_in, Multiset.mem_add, Multiset.mem_replicate] at hy
    rcases hy with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  rcases facesState_grow_forest_face (t - M - 3 * j) (0 : Fin 3) eb ec B_in C_in h2
    (fun i _ => htouch0 i) (fun i _ => htouch0 i) hcard hBpos hCpos hBsum hCsum
    (fun hm => by rw [heb_sum, hec_sum]; exact hpos hm) with
    ⟨nb', nc', _, _, bw', bc', _, _, _, _, _, hbw_ms, hbc_ms, _, _, _, _, _, h3⟩
  rcases facesState_to_realizable h3 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdtot : 2 * (p + 1 + q - 2) + 1 + (∑ i, dg i) + 2 * (List.replicate j 1).length +
      2 * (List.replicate j 1).sum + (t - M - 3 * j) = d := by
    rw [hdg_sum, List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one]
    clear * - hM_eq hM4 h3A_t hdA hsdj hm_rem hp2 hq3; dsimp only [M] at *; omega
  refine realizable_cast hdtot ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ofFn_three_add _ t p q _
      (by simp only [Function.update_self, Matrix.cons_val_zero, List.length_replicate,
            List.sum_replicate, smul_eq_mul, mul_one]
          clear * - hM_eq h3A_t hm_rem hp2 hq3; dsimp only [M] at *; omega)
      (by simp) (by simp), ha_eq]
    have hs_eq : 0 + (∑ i, dg i) + (List.replicate j 1).sum = s := by
      rw [hdg_sum, List.sum_replicate, smul_eq_mul, mul_one]; clear * - hsdj; omega
    rw [hs_eq]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy, hbw_ms]
    have hSb : (fun i : Fin (p + 1 + q - 2) =>
        (if i.val = 0 then 3 else 2) + dg i + ech i + eb i) =
        fun i => (if i.val = 0 then 3 else 2) +
          (if i ∈ Finset.univ.filter (fun i : Fin (p + 1 + q - 2) =>
            1 ≤ i.val ∧ i.val < a3_in) then 1 else 0) := by
      funext i; dsimp only [dg, ech, eb]
      by_cases h0 : i.val = 0
      · simp [h0]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        clear * - h0 ha3lo; split_ifs <;> omega
    rw [hSb, ofFn_ind_23 (by clear * - hM_eq hM4; omega) _ (by simp),
      fin_Ico_card le_rfl (by clear * - ha3lo; omega)
        (by clear * - hM_eq ha3hi; dsimp only [M] at *; omega)]
    have hmap3 : ((List.replicate j 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) =
        Multiset.replicate j 3 := by rw [List.map_replicate]; rfl
    rw [hmap3, add_zero, hb_eq]
    have h3r : Multiset.replicate (1 + (a3_in - 1)) 3 + Multiset.replicate (a₃ - a3_in - j) 3 +
        Multiset.replicate j 3 = Multiset.replicate a₃ 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
      clear * - ha3lo ha3hi hjb; omega
    have h2r : Multiset.replicate (p + 1 + q - 2 - 1 - (a3_in - 1)) 2 +
        Multiset.replicate (rb - a₃ - (M - a3_in)) 2 = Multiset.replicate (rb - a₃) 2 := by
      rw [← Multiset.replicate_add]; congr 1
      clear * - hM_eq ha3lo ha3hi hB_card_eq; dsimp only [M] at *; omega
    dsimp only [B_in]
    calc (Multiset.replicate (1 + (a3_in - 1)) 3 +
            Multiset.replicate (p + 1 + q - 2 - 1 - (a3_in - 1)) 2) +
          (Multiset.replicate (a₃ - a3_in - j) 3 +
            Multiset.replicate (rb - a₃ - (M - a3_in)) 2 + Multiset.replicate b₁ 1) +
          Multiset.replicate j 3
        = (Multiset.replicate (1 + (a3_in - 1)) 3 + Multiset.replicate (a₃ - a3_in - j) 3 +
            Multiset.replicate j 3) +
          (Multiset.replicate (p + 1 + q - 2 - 1 - (a3_in - 1)) 2 +
            Multiset.replicate (rb - a₃ - (M - a3_in)) 2) + Multiset.replicate b₁ 1 := by abel
      _ = _ := by rw [h3r, h2r]
  · rw [hfz, hbc_ms]
    have hSc : (fun i : Fin (p + 1 + q - 2) => (if i.val = 0 then 3 else 2) + dg i + ec i) =
        fun i => (if i.val = 0 then 3 else 2) +
          (if i ∈ Finset.univ.filter (fun i : Fin (p + 1 + q - 2) =>
            1 ≤ i.val ∧ i.val < c3_in) then 1 else 0) := by
      funext i; dsimp only [dg, ec]
      by_cases h0 : i.val = 0
      · simp [h0]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        clear * - h0 hc3lo; split_ifs <;> omega
    rw [hSc, ofFn_ind_23 (by clear * - hM_eq hM4; omega) _ (by simp),
      fin_Ico_card le_rfl (by clear * - hc3lo; omega)
        (by clear * - hM_eq hc3hi; dsimp only [M] at *; omega)]
    simp only [List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one, add_zero]
    rw [hc_eq]
    have h3r : Multiset.replicate (1 + (c3_in - 1)) 3 + Multiset.replicate (c₃ - c3_in) 3 =
        Multiset.replicate c₃ 3 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hc3lo hc3hi; omega
    have h2r : Multiset.replicate (p + 1 + q - 2 - 1 - (c3_in - 1)) 2 +
        Multiset.replicate (rc - c₃ - (M - c3_in) - 2 * j) 2 + Multiset.replicate (j + j) 2 =
        Multiset.replicate (rc - c₃) 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
      clear * - hM_eq hc3lo hc3hi hC_card_eq; dsimp only [M] at *; omega
    dsimp only [C_in]
    calc (Multiset.replicate (1 + (c3_in - 1)) 3 +
            Multiset.replicate (p + 1 + q - 2 - 1 - (c3_in - 1)) 2) +
          (Multiset.replicate (c₃ - c3_in) 3 +
            Multiset.replicate (rc - c₃ - (M - c3_in) - 2 * j) 2 + Multiset.replicate c₁ 1) +
          Multiset.replicate (j + j) 2
        = (Multiset.replicate (1 + (c3_in - 1)) 3 + Multiset.replicate (c₃ - c3_in) 3) +
          (Multiset.replicate (p + 1 + q - 2 - 1 - (c3_in - 1)) 2 +
            Multiset.replicate (rc - c₃ - (M - c3_in) - 2 * j) 2 + Multiset.replicate (j + j) 2) +
          Multiset.replicate c₁ 1 := by abel
      _ = _ := by rw [h3r, h2r]

private lemma pillar123_3A_mt {d p q t s rb rc a₃ c₃ b₁ c₁ : ℕ}
    (sd j : ℕ)
    {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hdA : p + q + t + s = d)
    (ha3_le : a₃ ≤ rb) (hc3_le : c₃ ≤ rc) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdB : 2 * rb + a₃ + b₁ = d) (hdC : 2 * rc + c₃ + c₁ = d)
    (heuler_f : p + q + t = rb + b₁ + rc + c₁ + 1)
    (hM_rb : p + q - 1 ≤ rb) (hM_rc : p + q - 1 ≤ rc) (h3A_t : p + q - 1 ≤ t)
    (hlt : sd + j < s) (hMsum : 1 + sd + 1 + j = p + q - 1)
    (ha3M : p + q - 1 ≤ a₃) (hc3lo : 1 + sd + 1 ≤ c₃)
    (hja : j ≤ a₃ - (p + q - 1)) (hMrbj : (p + q - 1) + j ≤ rb)
    (hC2_ok : ((p + q - 1) - (1 + sd + 1)) + 2 * j ≤ rc - c₃) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hM_rb; have _ := hM_rc
  let M := p + q - 1
  have hM_eq : p + 1 + q - 2 = M := by clear * - hp2 hq3; dsimp only [M]; omega
  have hM4 : 4 ≤ M := by clear * - hp2 hq3; dsimp only [M]; omega
  have ht_rem : 3 * j + 1 ≤ t - M := by
    clear * - hM_eq hM4 hM_rb hM_rc ha3_le hc3_le hb1 hc1 h3A_t heuler_f hMsum hc3lo hMrbj hC2_ok
    dsimp only [M] at *; omega
  rcases thetaWB_facesState (l₁ := p) (l₂ := 1) (l₃ := q) (by omega) le_rfl (by omega) with
    ⟨adj, hadj_diag, _, _, _, _, _, _, _, hth⟩
  have htouch0 : ∀ i : Fin (p + 1 + q - 2),
      i.val = 0 ∨ (i.val < p ∧ ((0 : Fin 3).val = 0 ∨ (0 : Fin 3).val = 1)) ∨
        (p ≤ i.val ∧ i.val < p + 1 - 1 ∧ ((0 : Fin 3).val = 1 ∨ (0 : Fin 3).val = 2)) ∨
        (p + 1 - 1 ≤ i.val ∧ ((0 : Fin 3).val = 2 ∨ (0 : Fin 3).val = 0)) := fun i => by
    by_cases h0 : i.val = 0
    · exact Or.inl h0
    · by_cases hp : i.val < p
      · exact Or.inr (Or.inl ⟨hp, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr rfl⟩))
  let dg : Fin (p + 1 + q - 2) → ℕ := fun i => if 1 ≤ i.val ∧ i.val < sd + 1 then 1 else 0
  have hdg_sum : ∑ i, dg i = sd := by
    dsimp only [dg]; rw [Finset.sum_boole, Nat.cast_id]
    have := fin_Ico_card (N := p + 1 + q - 2) (u := 1) (v := sd + 1) le_rfl
      (by omega) (by clear * - hM_eq hMsum; dsimp only [M] at *; omega)
    omega
  have h1 := facesState_add_diag_digons hth dg (fun i hi => by
    dsimp only [dg] at hi; split_ifs at hi with hcond
    · exact hadj_diag i hcond.1
    · omega)
  let ech : Fin (p + 1 + q - 2) → ℕ :=
    fun i => if sd + 2 ≤ i.val ∧ i.val < sd + 2 + j then 1 else 0
  have hech_sum : ∑ i, ech i = j := by
    dsimp only [ech]; rw [Finset.sum_boole, Nat.cast_id]
    have := fin_Ico_card (N := p + 1 + q - 2) (u := sd + 2) (v := sd + 2 + j) (by omega)
      (by omega) (by clear * - hM_eq hMsum; dsimp only [M] at *; omega)
    omega
  have h2 := facesState_add_looped_12_list (List.replicate j 1) (0 : Fin 3) ech h1
    (fun i _ => htouch0 i) (by simp [hech_sum])
  let i_piv : Fin (p + 1 + q - 2) := ⟨sd + 1, by clear * - hM_eq hMsum; dsimp only [M] at *; omega⟩
  have h3 := facesState_add_b1 h2 i_piv (0 : Fin 3) (htouch0 i_piv)
  let B_mt : Multiset ℕ :=
    Multiset.replicate (a₃ - M - j) 3 + Multiset.replicate (rb - a₃) 2 +
    Multiset.replicate (b₁ - 1) 1
  let c3_in : ℕ := 1 + sd + 1
  let C_mt : Multiset ℕ :=
    Multiset.replicate (c₃ - c3_in) 3 + Multiset.replicate (rc - c₃ - (M - c3_in) - 2 * j) 2 +
    Multiset.replicate c₁ 1
  let k₂ : ℕ := t - M - 3 * j - 1
  let d₂ : ℕ := k₂ + (s - sd - j)
  have hk₂_eq : (1 ::ₘ B_mt).card + C_mt.card - 1 = k₂ := by
    simp only [B_mt, C_mt, k₂, c3_in, Multiset.card_cons, Multiset.card_add,
      Multiset.card_replicate]
    clear * - hM_eq hM4 hM_rb hM_rc ha3_le hc3_le hb1 hc1 h3A_t heuler_f hMsum ha3M hc3lo hja
      hMrbj hC2_ok ht_rem
    dsimp only [M] at *; omega
  have hB_sum : (1 ::ₘ B_mt).sum = d₂ := by
    simp only [B_mt, d₂, k₂, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul, mul_one]
    clear * - hM_eq hM4 hM_rb ha3_le hb1 h3A_t hdA hdB hlt hMsum ha3M hja hMrbj ht_rem
    dsimp only [M] at *; omega
  have hC_sum : C_mt.sum = d₂ := by
    simp only [C_mt, d₂, k₂, c3_in, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul, mul_one]
    clear * - hM_eq hM4 hM_rc hc3_le hc1 h3A_t hdA hdC hlt hMsum hc3lo hC2_ok ht_rem
    dsimp only [M] at *; omega
  have h1inC : 1 ∈ C_mt :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hc1; omega, rfl⟩))
  have hgcd1 : ((1 ::ₘ B_mt) + C_mt).gcd = 1 :=
    Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr h1inC)))
  have hmt : HasMultiTree d₂ (1 ::ₘ B_mt) C_mt :=
    universal_multiTree ((1 ::ₘ B_mt).card + C_mt.card) rfl (by simp)
      (fun h0 => by rw [h0] at h1inC; exact Multiset.notMem_zero 1 h1inC)
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · omega
        · simp only [B_mt, Multiset.mem_add, Multiset.mem_replicate] at hx'
          rcases hx' with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
      (fun y hy => by
        simp only [C_mt, Multiset.mem_add, Multiset.mem_replicate] at hy
        rcases hy with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega)
      hB_sum hC_sum (by rw [hgcd1, one_mul, hk₂_eq]; dsimp only [d₂, k₂]; clear * - hlt; omega)
  have h4 := facesState_glue_multiTree_W hk₂_eq h3 i_piv (0 : Fin 3) (htouch0 i_piv) hmt
  rcases facesState_to_realizable h4 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdtot : 2 * (p + 1 + q - 2) + 1 + (∑ i, dg i) + 2 * (List.replicate j 1).length +
      2 * (List.replicate j 1).sum + 1 + d₂ = d := by
    rw [hdg_sum, List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one]
    dsimp only [d₂, k₂]; clear * - hM_eq hM4 h3A_t hdA hlt ht_rem hp2 hq3; dsimp only [M] at *; omega
  refine realizable_cast hdtot ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ofFn_three_add _ t p q _
      (by simp only [Function.update_self, Matrix.cons_val_zero, List.length_replicate,
            List.sum_replicate, smul_eq_mul, mul_one]
          dsimp only [k₂]; clear * - hM_eq h3A_t ht_rem hp2 hq3; dsimp only [M] at *; omega)
      (by simp) (by simp), ha_eq]
    have hs_eq : 0 + (∑ i, dg i) + (List.replicate j 1).sum + (d₂ - k₂) = s := by
      rw [hdg_sum, List.sum_replicate, smul_eq_mul, mul_one]; dsimp only [d₂, k₂]; clear * - hlt; omega
    rw [hs_eq]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy]
    have hSb : Function.update (fun i : Fin (p + 1 + q - 2) =>
        (if i.val = 0 then 3 else 2) + dg i + ech i) i_piv
        ((if i_piv.val = 0 then 3 else 2) + dg i_piv + ech i_piv + 1) =
        fun i => (if i.val = 0 then 3 else 2) +
          (if i ∈ Finset.univ.filter (fun i : Fin (p + 1 + q - 2) => 1 ≤ i.val) then 1 else 0) := by
      funext i; dsimp only [dg, ech, i_piv]
      by_cases hi : i = ⟨sd + 1, by clear * - hM_eq hMsum; dsimp only [M] at *; omega⟩
      · subst hi
        simp only [Function.update_self, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ sd + 1 := fun hv => hi (Fin.ext hv)
        have hlti : i.val < p + 1 + q - 2 := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        clear * - hne hlti hM_eq hMsum; dsimp only [M] at *; split_ifs <;> omega
    rw [hSb, ofFn_ind_23 (by clear * - hM_eq hM4; omega) _ (by simp)]
    have hcard_all : (Finset.univ.filter (fun i : Fin (p + 1 + q - 2) => 1 ≤ i.val)).card =
        p + 1 + q - 2 - 1 := by
      have := fin_Ico_card (N := p + 1 + q - 2) (u := 1) (v := p + 1 + q - 2) le_rfl
        (by clear * - hM_eq hM4; omega) le_rfl
      convert this using 2; apply Finset.ext; intro i; simp
    rw [hcard_all]
    have hmap3 : ((List.replicate j 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) =
        Multiset.replicate j 3 := by rw [List.map_replicate]; rfl
    rw [hmap3, add_zero, hb_eq]
    have h3r : Multiset.replicate (1 + (p + 1 + q - 2 - 1)) 3 + Multiset.replicate j 3 +
        Multiset.replicate (a₃ - M - j) 3 = Multiset.replicate a₃ 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
      clear * - hM_eq hM4 ha3M hja; dsimp only [M] at *; omega
    have h1r : ({1} : Multiset ℕ) + Multiset.replicate (b₁ - 1) 1 = Multiset.replicate b₁ 1 := by
      rw [Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1
      clear * - hb1; omega
    have h2z : Multiset.replicate (p + 1 + q - 2 - 1 - (p + 1 + q - 2 - 1)) 2 = 0 := by simp
    rw [h2z, add_zero]
    dsimp only [B_mt]
    calc Multiset.replicate (1 + (p + 1 + q - 2 - 1)) 3 +
          ({1} + Multiset.replicate j 3 +
            (Multiset.replicate (a₃ - M - j) 3 + Multiset.replicate (rb - a₃) 2 +
              Multiset.replicate (b₁ - 1) 1))
        = (Multiset.replicate (1 + (p + 1 + q - 2 - 1)) 3 + Multiset.replicate j 3 +
            Multiset.replicate (a₃ - M - j) 3) +
          Multiset.replicate (rb - a₃) 2 + ({1} + Multiset.replicate (b₁ - 1) 1) := by abel
      _ = _ := by rw [h3r, h1r]
  · rw [hfz]
    have hSc : Function.update (fun i : Fin (p + 1 + q - 2) =>
        (if i.val = 0 then 3 else 2) + dg i) i_piv
        ((if i_piv.val = 0 then 3 else 2) + dg i_piv + 1) =
        fun i => (if i.val = 0 then 3 else 2) +
          (if i ∈ Finset.univ.filter (fun i : Fin (p + 1 + q - 2) =>
            1 ≤ i.val ∧ i.val < c3_in) then 1 else 0) := by
      funext i; dsimp only [dg, i_piv, c3_in]
      by_cases hi : i = ⟨sd + 1, by clear * - hM_eq hMsum; dsimp only [M] at *; omega⟩
      · subst hi
        simp only [Function.update_self, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ sd + 1 := fun hv => hi (Fin.ext hv)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        clear * - hne; split_ifs <;> omega
    rw [hSc, ofFn_ind_23 (by clear * - hM_eq hM4; omega) _ (by simp),
      fin_Ico_card le_rfl (by dsimp only [c3_in]; omega)
        (by clear * - hM_eq hMsum; dsimp only [M, c3_in] at *; omega)]
    simp only [List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one, add_zero]
    rw [hc_eq]
    have h3r : Multiset.replicate (1 + (c3_in - 1)) 3 + Multiset.replicate (c₃ - c3_in) 3 =
        Multiset.replicate c₃ 3 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hc3lo; dsimp only [c3_in]; omega
    have h2r : Multiset.replicate (p + 1 + q - 2 - 1 - (c3_in - 1)) 2 +
        Multiset.replicate (j + j) 2 +
        Multiset.replicate (rc - c₃ - (M - c3_in) - 2 * j) 2 = Multiset.replicate (rc - c₃) 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1
      clear * - hM_eq hMsum hC2_ok; dsimp only [M, c3_in] at *; omega
    dsimp only [C_mt]
    calc (Multiset.replicate (1 + (c3_in - 1)) 3 +
            Multiset.replicate (p + 1 + q - 2 - 1 - (c3_in - 1)) 2) +
          (Multiset.replicate (j + j) 2 +
            (Multiset.replicate (c₃ - c3_in) 3 +
              Multiset.replicate (rc - c₃ - (M - c3_in) - 2 * j) 2 + Multiset.replicate c₁ 1))
        = (Multiset.replicate (1 + (c3_in - 1)) 3 + Multiset.replicate (c₃ - c3_in) 3) +
          (Multiset.replicate (p + 1 + q - 2 - 1 - (c3_in - 1)) 2 +
            Multiset.replicate (j + j) 2 +
            Multiset.replicate (rc - c₃ - (M - c3_in) - 2 * j) 2) + Multiset.replicate c₁ 1 := by
          abel
      _ = _ := by rw [h3r, h2r]

private lemma h2r1_h1_s3_pillar123_3A {d p q t s rb rc a₃ c₃ b₁ c₁ : ℕ} {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hdA : p + q + t + s = d)
    (hrb3 : 3 ≤ rb) (hrb_rc : rb ≤ rc)
    (ha3_ge2 : 2 ≤ a₃) (ha3_le : a₃ ≤ rb) (hc3_ge2 : 2 ≤ c₃) (hc3_le : c₃ ≤ rc)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdB : 2 * rb + a₃ + b₁ = d) (hdC : 2 * rc + c₃ + c₁ = d)
    (heuler_f : p + q + t = rb + b₁ + rc + c₁ + 1)
    (h3A_M : p + q - 1 ≤ rb - (s - (min c₃ rb - 1)))
    (h3A_t : p + q - 1 ≤ t) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hpq; have _ := hqt; have _ := hs1; have _ := hrb3
  have _ := ha3_ge2; have _ := hc3_ge2
  let M := p + q - 1
  have hM_rb : M ≤ rb := by dsimp only [M]; omega
  have hM_rc : M ≤ rc := le_trans hM_rb hrb_rc
  have ha3_s : a₃ - 1 = (rc - rb) + c₁ + s := by omega
  have hc3_s : c₃ + (rc - rb) = b₁ + s + 1 := by omega
  by_cases h1 : s < M - 1 ∧ s ≤ c₃ - 1
  · exact pillar123_3A_s0 s 0 (min a₃ M) (min c₃ M) hp2 hq3 ha_eq hdA ha3_le hc3_le hb1 hc1
      hb_eq hc_eq hdB hdC heuler_f hM_rb hM_rc h3A_t (by omega)
      (by clear * - h1 ha3_s hc1 hp2 hq3; dsimp only [M] at *; omega) le_rfl
      (by clear * - h1 hp2 hq3 hc3_ge2; dsimp only [M] at *; omega) le_rfl (by omega) (by omega)
      (by clear * - hM_rb; dsimp only [M] at *; omega)
      (by clear * - hM_rc; dsimp only [M] at *; omega)
      (fun _ => by clear * - h1 ha3_s hc1 hp2 hq3; dsimp only [M] at *; omega)
  · by_cases h2 : M ≤ c₃
    · exact pillar123_3A_mt (M - 2) 0 hp2 hq3 ha_eq hdA ha3_le hc3_le hb1 hc1 hb_eq hc_eq hdB hdC
        heuler_f hM_rb hM_rc h3A_t (by clear * - h1 h2 hp2 hq3; dsimp only [M] at *; omega)
        (by clear * - hp2 hq3; dsimp only [M] at *; omega)
        (by clear * - h1 h2 ha3_s hc1 hp2 hq3; dsimp only [M] at *; omega)
        (by clear * - h2 hp2 hq3; dsimp only [M] at *; omega)
        (by omega) (by clear * - hM_rb; dsimp only [M] at *; omega)
        (by clear * - hp2 hq3; dsimp only [M] at *; omega)
    · let k := s - (c₃ - 1)
      have hk1 : 1 ≤ k := by dsimp only [k]; clear * - h1 h2 hp2 hq3; dsimp only [M] at *; omega
      have hM_rbk : M ≤ rb - k := by
        have hmin : min c₃ rb = c₃ := Nat.min_eq_left (by clear * - hM_rb h2; omega)
        rw [hmin] at h3A_M; exact h3A_M
      by_cases h3 : c₃ + k + 1 ≤ M
      · let a3_in := max (M - (rb - a₃)) (c₃ + k + 1)
        exact pillar123_3A_s0 (c₃ - 1) k a3_in c₃ hp2 hq3 ha_eq hdA ha3_le hc3_le hb1 hc1
          hb_eq hc_eq hdB hdC heuler_f hM_rb hM_rc h3A_t
          (by clear * - h1 h2 hc3_ge2 hp2 hq3; dsimp only [k, M] at *; omega)
          (by clear * - hc3_ge2; dsimp only [a3_in]; omega)
          (by clear * - h1 h2 h3 hk1 hM_rb ha3_ge2 ha3_le ha3_s hc3_s hb1 hc1 hc3_ge2 hp2 hq3
              dsimp only [a3_in, k, M] at *; omega)
          (by clear * - hc3_ge2; omega)
          (by clear * - h2; dsimp only [M] at *; omega)
          (by clear * - hM_rbk ha3_le ha3_s hc3_s hb1 hc1 hc3_ge2 h2 hp2 hq3
              dsimp only [a3_in, k, M] at *; omega)
          (by clear * - hM_rbk hM_rc hc3_s hb1 h2 hp2 hq3; dsimp only [k, M] at *; omega)
          (by clear * -; dsimp only [a3_in, M] at *; omega)
          (by clear * - hM_rbk hM_rc hc3_s hb1 h2 hp2 hq3; dsimp only [k, M] at *; omega)
          (fun _ => by clear * - hc3_ge2; dsimp only [a3_in]; omega)
      · exact pillar123_3A_mt (c₃ - 2) (M - c₃) hp2 hq3 ha_eq hdA ha3_le hc3_le hb1 hc1 hb_eq hc_eq
          hdB hdC heuler_f hM_rb hM_rc h3A_t
          (by clear * - h1 h2 h3 hc3_ge2 hp2 hq3; dsimp only [k, M] at *; omega)
          (by clear * - h2 hc3_ge2; dsimp only [M] at *; omega)
          (by clear * - h2 h3 ha3_s hc3_s hb1 hc1 hc3_ge2 hp2 hq3; dsimp only [k, M] at *; omega)
          (by clear * - hc3_ge2; omega)
          (by clear * - h2 h3 ha3_s hc3_s hb1 hc1 hc3_ge2 hp2 hq3; dsimp only [k, M] at *; omega)
          (by clear * - h2 h3 hM_rbk; dsimp only [k, M] at *; omega)
          (by clear * - h2 h3 hM_rbk hM_rc hc3_s hb1; dsimp only [k, M] at *; omega)

private lemma fin_3blk_card {l1 l2 l3 a0 b0 a1 b1' a2 b2 : ℕ}
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3)
    (ha0 : 1 ≤ a0) (hab0 : a0 ≤ b0) (hb0 : b0 ≤ l1)
    (ha1 : l1 ≤ a1) (hab1 : a1 ≤ b1') (hb1' : b1' ≤ l1 + l2 - 1)
    (ha2 : l1 + l2 - 1 ≤ a2) (hab2 : a2 ≤ b2) (hb2 : b2 ≤ l1 + l2 + l3 - 2) :
    (Finset.univ.filter (fun i : Fin (l1 + l2 + l3 - 2) =>
      (a0 ≤ i.val ∧ i.val < b0) ∨ (a1 ≤ i.val ∧ i.val < b1') ∨ (a2 ≤ i.val ∧ i.val < b2))).card =
      (b0 - a0) + (b1' - a1) + (b2 - a2) := by
  have _ := hl1; have _ := hl2; have _ := hl3
  let N := l1 + l2 + l3 - 2
  let A0 := Finset.univ.filter (fun i : Fin N => a0 ≤ i.val ∧ i.val < b0)
  let A1 := Finset.univ.filter (fun i : Fin N => a1 ≤ i.val ∧ i.val < b1')
  let A2 := Finset.univ.filter (fun i : Fin N => a2 ≤ i.val ∧ i.val < b2)
  have heq : Finset.univ.filter (fun i : Fin N =>
      (a0 ≤ i.val ∧ i.val < b0) ∨ (a1 ≤ i.val ∧ i.val < b1') ∨ (a2 ≤ i.val ∧ i.val < b2)) =
      A0 ∪ A1 ∪ A2 := by ext i; simp [A0, A1, A2]
  have hd01 : Disjoint A0 A1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hd02 : Disjoint A0 A2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hd12 : Disjoint A1 A2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.card_union_of_disjoint hd01,
    fin_Ico_card ha0 hab0 (by omega), fin_Ico_card (by omega) hab1 (by omega),
    fin_Ico_card (by omega) hab2 hb2]

private lemma fin_3blk_path_sums {l1 l2 l3 a0 p0 a1 p1 a2 p2 : ℕ}
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3)
    (ha0 : 1 ≤ a0) (hb0 : a0 + p0 ≤ l1)
    (ha1 : l1 ≤ a1) (hb1 : a1 + p1 ≤ l1 + l2 - 1)
    (ha2 : l1 + l2 - 1 ≤ a2) (hb2 : a2 + p2 ≤ l1 + l2 + l3 - 2) :
    let N := l1 + l2 + l3 - 2
    let f : Fin N → ℕ := fun i =>
      if (a0 ≤ i.val ∧ i.val < a0 + p0) ∨ (a1 ≤ i.val ∧ i.val < a1 + p1) ∨
         (a2 ≤ i.val ∧ i.val < a2 + p2) then 1 else 0
    (∑ i ∈ Finset.univ.filter (fun i : Fin N => 1 ≤ i.val ∧ i.val < l1), f i = p0) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin N => l1 ≤ i.val ∧ i.val < l1 + l2 - 1), f i = p1) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin N => l1 + l2 - 1 ≤ i.val), f i = p2) := by
  intro N f
  have _ := hl3
  refine ⟨?_, ?_, ?_⟩
  · have hfl : ∀ i ∈ Finset.univ.filter (fun i : Fin N => 1 ≤ i.val ∧ i.val < l1),
        f i = if a0 ≤ i.val ∧ i.val < a0 + p0 then 1 else 0 := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; dsimp only [f]; split_ifs <;> omega
    rw [Finset.sum_congr rfl hfl, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
    have hEq : Finset.univ.filter (fun i : Fin N => (1 ≤ i.val ∧ i.val < l1) ∧ (a0 ≤ i.val ∧ i.val < a0 + p0)) =
        Finset.univ.filter (fun i : Fin N => a0 ≤ i.val ∧ i.val < a0 + p0) := by ext i; simp; omega
    rw [hEq, fin_Ico_card ha0 (by omega) (by omega)]; omega
  · have hfl : ∀ i ∈ Finset.univ.filter (fun i : Fin N => l1 ≤ i.val ∧ i.val < l1 + l2 - 1),
        f i = if a1 ≤ i.val ∧ i.val < a1 + p1 then 1 else 0 := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; dsimp only [f]; split_ifs <;> omega
    rw [Finset.sum_congr rfl hfl, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
    have hEq : Finset.univ.filter (fun i : Fin N =>
        (l1 ≤ i.val ∧ i.val < l1 + l2 - 1) ∧ (a1 ≤ i.val ∧ i.val < a1 + p1)) =
        Finset.univ.filter (fun i : Fin N => a1 ≤ i.val ∧ i.val < a1 + p1) := by ext i; simp; omega
    rw [hEq, fin_Ico_card (by omega) (by omega) (by omega)]; omega
  · have hfl : ∀ i ∈ Finset.univ.filter (fun i : Fin N => l1 + l2 - 1 ≤ i.val),
        f i = if a2 ≤ i.val ∧ i.val < a2 + p2 then 1 else 0 := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; dsimp only [f]; split_ifs <;> omega
    rw [Finset.sum_congr rfl hfl, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
    have hEq : Finset.univ.filter (fun i : Fin N =>
        l1 + l2 - 1 ≤ i.val ∧ (a2 ≤ i.val ∧ i.val < a2 + p2)) =
        Finset.univ.filter (fun i : Fin N => a2 ≤ i.val ∧ i.val < a2 + p2) := by ext i; simp; omega
    rw [hEq, fin_Ico_card (by omega) (by omega) (by omega)]; omega

private lemma ind_4part_sum {v a b c d e : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) :
    (if a ≤ v ∧ v < b then (1 : ℕ) else 0) +
    (if b ≤ v ∧ v < c then 1 else 0) +
    (if c ≤ v ∧ v < d then 1 else 0) +
    (if d ≤ v ∧ v < e then 1 else 0) =
    if a ≤ v ∧ v < e then 1 else 0 := by
  by_cases h1 : v < a
  · simp [show ¬(a ≤ v) by omega, show ¬(b ≤ v) by omega,
      show ¬(c ≤ v) by omega, show ¬(d ≤ v) by omega]
  · by_cases h2 : v < b
    · simp [show a ≤ v by omega, h2, show ¬(b ≤ v) by omega,
        show ¬(c ≤ v) by omega, show ¬(d ≤ v) by omega, show v < e by omega]
    · by_cases h3 : v < c
      · simp [show a ≤ v by omega, h2, show b ≤ v by omega, h3,
          show ¬(c ≤ v) by omega, show ¬(d ≤ v) by omega, show v < e by omega]
      · by_cases h4 : v < d
        · simp [show a ≤ v by omega, h2, h3, show c ≤ v by omega, h4,
            show ¬(d ≤ v) by omega, show v < e by omega]
        · by_cases h5 : v < e
          · simp [show a ≤ v by omega, h2, h3, h4, show d ≤ v by omega, h5]
          · simp [h2, h3, h4, h5]

private lemma pillar1_ind_sum5 {v l1 l2 sd0 sd1 sd2 x01 x11 x12 x22 x03 x23 Pb0 Pb1 Pb2 : ℕ}
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2)
    (hs0 : sd0 + x01 + x11 + Pb0 ≤ l1 - 1)
    (hs1 : sd1 + x12 + x22 + Pb1 ≤ l2 - 1) :
    (if (1 ≤ v ∧ v < 1 + sd0) ∨ (l1 ≤ v ∧ v < l1 + sd1) ∨
        (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) then 1 else 0) +
    (if (1 + sd0 ≤ v ∧ v < 1 + sd0 + x01) ∨
        (l1 + l2 - 1 + sd2 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03) then 1 else 0) +
    (if (1 + sd0 + x01 ≤ v ∧ v < 1 + sd0 + x01 + x11) ∨
        (l1 + sd1 ≤ v ∧ v < l1 + sd1 + x12) then 1 else 0) +
    (if (l1 + sd1 + x12 ≤ v ∧ v < l1 + sd1 + x12 + x22) ∨
        (l1 + l2 - 1 + sd2 + x03 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23) then 1 else 0) +
    (if (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0) ∨
        (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1) ∨
        (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2)
     then 1 else 0) =
    if (1 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0) ∨
       (l1 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1) ∨
       (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2) then 1 else 0 := by
  by_cases hv0 : v = 0
  · subst hv0; simp only [show ¬(1 ≤ 0) by omega, show ¬(l1 ≤ 0) by omega,
      show ¬(l1 + l2 - 1 ≤ 0) by omega, show ¬(1 + sd0 ≤ 0) by omega,
      show ¬(1 + sd0 + x01 ≤ 0) by omega, show ¬(1 + sd0 + x01 + x11 ≤ 0) by omega,
      show ¬(l1 + sd1 ≤ 0) by omega, show ¬(l1 + sd1 + x12 ≤ 0) by omega,
      show ¬(l1 + sd1 + x12 + x22 ≤ 0) by omega,
      show ¬(l1 + l2 - 1 + sd2 ≤ 0) by omega, show ¬(l1 + l2 - 1 + sd2 + x03 ≤ 0) by omega,
      show ¬(l1 + l2 - 1 + sd2 + x03 + x23 ≤ 0) by omega, false_and, or_self, ↓reduceIte]
  · by_cases hv1 : v < l1
    · have e1 : (if (1 ≤ v ∧ v < 1 + sd0) ∨ (l1 ≤ v ∧ v < l1 + sd1) ∨
          (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) then (1 : ℕ) else 0) =
          if 1 ≤ v ∧ v < 1 + sd0 then 1 else 0 := if_congr (by omega) rfl rfl
      have e2 : (if (1 + sd0 ≤ v ∧ v < 1 + sd0 + x01) ∨
          (l1 + l2 - 1 + sd2 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03) then (1 : ℕ) else 0) =
          if 1 + sd0 ≤ v ∧ v < 1 + sd0 + x01 then 1 else 0 := if_congr (by omega) rfl rfl
      have e3 : (if (1 + sd0 + x01 ≤ v ∧ v < 1 + sd0 + x01 + x11) ∨
          (l1 + sd1 ≤ v ∧ v < l1 + sd1 + x12) then (1 : ℕ) else 0) =
          if 1 + sd0 + x01 ≤ v ∧ v < 1 + sd0 + x01 + x11 then 1 else 0 :=
        if_congr (by omega) rfl rfl
      have e4 : (if (l1 + sd1 + x12 ≤ v ∧ v < l1 + sd1 + x12 + x22) ∨
          (l1 + l2 - 1 + sd2 + x03 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23) then (1 : ℕ) else 0) =
          0 := if_neg (by omega)
      have e5 : (if (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0) ∨
          (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1) ∨
          (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2)
          then (1 : ℕ) else 0) =
          if 1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0 then 1 else 0 :=
        if_congr (by omega) rfl rfl
      have e6 : (if (1 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0) ∨
          (l1 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1) ∨
          (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2) then (1 : ℕ) else 0) =
          if 1 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0 then 1 else 0 := if_congr (by omega) rfl rfl
      rw [e1, e2, e3, e4, e5, e6, add_zero]
      exact ind_4part_sum (by omega) (by omega) (by omega) (by omega)
    · by_cases hv2 : v < l1 + l2 - 1
      · have e1 : (if (1 ≤ v ∧ v < 1 + sd0) ∨ (l1 ≤ v ∧ v < l1 + sd1) ∨
            (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) then (1 : ℕ) else 0) =
            if l1 ≤ v ∧ v < l1 + sd1 then 1 else 0 := if_congr (by omega) rfl rfl
        have e2 : (if (1 + sd0 ≤ v ∧ v < 1 + sd0 + x01) ∨
            (l1 + l2 - 1 + sd2 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03) then (1 : ℕ) else 0) =
            0 := if_neg (by omega)
        have e3 : (if (1 + sd0 + x01 ≤ v ∧ v < 1 + sd0 + x01 + x11) ∨
            (l1 + sd1 ≤ v ∧ v < l1 + sd1 + x12) then (1 : ℕ) else 0) =
            if l1 + sd1 ≤ v ∧ v < l1 + sd1 + x12 then 1 else 0 := if_congr (by omega) rfl rfl
        have e4 : (if (l1 + sd1 + x12 ≤ v ∧ v < l1 + sd1 + x12 + x22) ∨
            (l1 + l2 - 1 + sd2 + x03 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23) then (1 : ℕ) else 0) =
            if l1 + sd1 + x12 ≤ v ∧ v < l1 + sd1 + x12 + x22 then 1 else 0 :=
          if_congr (by omega) rfl rfl
        have e5 : (if (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0) ∨
            (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1) ∨
            (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2)
            then (1 : ℕ) else 0) =
            if l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1 then 1 else 0 :=
          if_congr (by omega) rfl rfl
        have e6 : (if (1 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0) ∨
            (l1 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1) ∨
            (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2) then (1 : ℕ) else 0) =
            if l1 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1 then 1 else 0 :=
          if_congr (by omega) rfl rfl
        rw [e1, e2, e3, e4, e5, e6, add_zero]
        exact ind_4part_sum (by omega) (by omega) (by omega) (by omega)
      · have e1 : (if (1 ≤ v ∧ v < 1 + sd0) ∨ (l1 ≤ v ∧ v < l1 + sd1) ∨
            (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) then (1 : ℕ) else 0) =
            if l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2 then 1 else 0 :=
          if_congr (by omega) rfl rfl
        have e2 : (if (1 + sd0 ≤ v ∧ v < 1 + sd0 + x01) ∨
            (l1 + l2 - 1 + sd2 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03) then (1 : ℕ) else 0) =
            if l1 + l2 - 1 + sd2 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 then 1 else 0 :=
          if_congr (by omega) rfl rfl
        have e3 : (if (1 + sd0 + x01 ≤ v ∧ v < 1 + sd0 + x01 + x11) ∨
            (l1 + sd1 ≤ v ∧ v < l1 + sd1 + x12) then (1 : ℕ) else 0) =
            0 := if_neg (by omega)
        have e4 : (if (l1 + sd1 + x12 ≤ v ∧ v < l1 + sd1 + x12 + x22) ∨
            (l1 + l2 - 1 + sd2 + x03 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23) then (1 : ℕ) else 0) =
            if l1 + l2 - 1 + sd2 + x03 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 then 1 else 0 :=
          if_congr (by omega) rfl rfl
        have e5 : (if (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0) ∨
            (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1) ∨
            (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2)
            then (1 : ℕ) else 0) =
            if l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2
            then 1 else 0 := if_congr (by omega) rfl rfl
        have e6 : (if (1 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pb0) ∨
            (l1 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pb1) ∨
            (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2) then (1 : ℕ) else 0) =
            if l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2 then 1 else 0 :=
          if_congr (by omega) rfl rfl
        rw [e1, e2, e3, e4, e5, e6, add_zero]
        exact ind_4part_sum (by omega) (by omega) (by omega) (by omega)

private lemma pillar1_ind_sum2 {v l1 l2 sd0 sd1 sd2 x01 x11 x12 x22 x03 x23 Pc0 Pc1 Pc2 : ℕ}
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2)
    (hs0 : sd0 + x01 + x11 + Pc0 ≤ l1 - 1)
    (hs1 : sd1 + x12 + x22 + Pc1 ≤ l2 - 1) :
    (if (1 ≤ v ∧ v < 1 + sd0) ∨ (l1 ≤ v ∧ v < l1 + sd1) ∨
        (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) then 1 else 0) +
    (if (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pc0) ∨
        (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pc1) ∨
        (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)
     then 1 else 0) =
    if ((1 ≤ v ∧ v < 1 + sd0) ∨
          (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pc0)) ∨
       ((l1 ≤ v ∧ v < l1 + sd1) ∨
          (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pc1)) ∨
       ((l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) ∨
          (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2))
    then 1 else 0 := by
  by_cases ha : (1 ≤ v ∧ v < 1 + sd0) ∨ (l1 ≤ v ∧ v < l1 + sd1) ∨
      (l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2)
  · have hnb : ¬ ((1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pc0) ∨
        (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pc1) ∨
        (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)) := by
      omega
    have hr : ((1 ≤ v ∧ v < 1 + sd0) ∨
          (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pc0)) ∨
       ((l1 ≤ v ∧ v < l1 + sd1) ∨
          (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pc1)) ∨
       ((l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) ∨
          (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)) := by
      rcases ha with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    rw [if_pos ha, if_neg hnb, if_pos hr]
  · by_cases hb : (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pc0) ∨
        (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pc1) ∨
        (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)
    · have hr : ((1 ≤ v ∧ v < 1 + sd0) ∨
            (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pc0)) ∨
         ((l1 ≤ v ∧ v < l1 + sd1) ∨
            (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pc1)) ∨
         ((l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) ∨
            (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)) := by
        rcases hb with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
      rw [if_neg ha, if_pos hb, if_pos hr]
    · have hnr : ¬ (((1 ≤ v ∧ v < 1 + sd0) ∨
            (1 + sd0 + x01 + x11 ≤ v ∧ v < 1 + sd0 + x01 + x11 + Pc0)) ∨
         ((l1 ≤ v ∧ v < l1 + sd1) ∨
            (l1 + sd1 + x12 + x22 ≤ v ∧ v < l1 + sd1 + x12 + x22 + Pc1)) ∨
         ((l1 + l2 - 1 ≤ v ∧ v < l1 + l2 - 1 + sd2) ∨
            (l1 + l2 - 1 + sd2 + x03 + x23 ≤ v ∧ v < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2))) := by
        tauto
      rw [if_neg ha, if_neg hb, if_neg hnr]

private lemma fin_6blk_card {l1 l2 l3 sd0 sd1 sd2 x01 x11 x12 x22 x03 x23 Pc0 Pc1 Pc2 : ℕ}
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3)
    (hsl0 : sd0 + x01 + x11 + Pc0 ≤ l1 - 1)
    (hsl1 : sd1 + x12 + x22 + Pc1 ≤ l2 - 1)
    (hsl2 : sd2 + x03 + x23 + Pc2 ≤ l3 - 1) :
    (Finset.univ.filter (fun j : Fin (l1 + l2 + l3 - 2) =>
      ((1 ≤ j.val ∧ j.val < 1 + sd0) ∨
        (1 + sd0 + x01 + x11 ≤ j.val ∧ j.val < 1 + sd0 + x01 + x11 + Pc0)) ∨
      ((l1 ≤ j.val ∧ j.val < l1 + sd1) ∨
        (l1 + sd1 + x12 + x22 ≤ j.val ∧ j.val < l1 + sd1 + x12 + x22 + Pc1)) ∨
      ((l1 + l2 - 1 ≤ j.val ∧ j.val < l1 + l2 - 1 + sd2) ∨
        (l1 + l2 - 1 + sd2 + x03 + x23 ≤ j.val ∧
          j.val < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)))).card =
    (sd0 + sd1 + sd2) + (Pc0 + Pc1 + Pc2) := by
  let N := l1 + l2 + l3 - 2
  let Sdg := Finset.univ.filter (fun j : Fin N =>
    (1 ≤ j.val ∧ j.val < 1 + sd0) ∨ (l1 ≤ j.val ∧ j.val < l1 + sd1) ∨
    (l1 + l2 - 1 ≤ j.val ∧ j.val < l1 + l2 - 1 + sd2))
  let Sec := Finset.univ.filter (fun j : Fin N =>
    (1 + sd0 + x01 + x11 ≤ j.val ∧ j.val < 1 + sd0 + x01 + x11 + Pc0) ∨
    (l1 + sd1 + x12 + x22 ≤ j.val ∧ j.val < l1 + sd1 + x12 + x22 + Pc1) ∨
    (l1 + l2 - 1 + sd2 + x03 + x23 ≤ j.val ∧ j.val < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2))
  have hun : Finset.univ.filter (fun j : Fin N =>
      ((1 ≤ j.val ∧ j.val < 1 + sd0) ∨
        (1 + sd0 + x01 + x11 ≤ j.val ∧ j.val < 1 + sd0 + x01 + x11 + Pc0)) ∨
      ((l1 ≤ j.val ∧ j.val < l1 + sd1) ∨
        (l1 + sd1 + x12 + x22 ≤ j.val ∧ j.val < l1 + sd1 + x12 + x22 + Pc1)) ∨
      ((l1 + l2 - 1 ≤ j.val ∧ j.val < l1 + l2 - 1 + sd2) ∨
        (l1 + l2 - 1 + sd2 + x03 + x23 ≤ j.val ∧
          j.val < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2))) = Sdg ∪ Sec := by
    ext j; simp only [Sdg, Sec, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((h | h) | (h | h) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro ((h | h | h) | (h | h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hdisj : Disjoint Sdg Sec := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by
    clear * - hl1 hl2 hsl0 hsl1 h1 h2; omega)
  rw [hun, Finset.card_union_of_disjoint hdisj]
  have h1c := fin_3blk_card (l1 := l1) (l2 := l2) (l3 := l3)
    (a0 := 1) (b0 := 1 + sd0) (a1 := l1) (b1' := l1 + sd1)
    (a2 := l1 + l2 - 1) (b2 := l1 + l2 - 1 + sd2)
    hl1 hl2 hl3 le_rfl (by omega) (by clear * - hl1 hsl0; omega)
    le_rfl (by omega) (by clear * - hl1 hl2 hsl1; omega)
    le_rfl (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
  have h2c := fin_3blk_card (l1 := l1) (l2 := l2) (l3 := l3)
    (a0 := 1 + sd0 + x01 + x11) (b0 := 1 + sd0 + x01 + x11 + Pc0)
    (a1 := l1 + sd1 + x12 + x22) (b1' := l1 + sd1 + x12 + x22 + Pc1)
    (a2 := l1 + l2 - 1 + sd2 + x03 + x23) (b2 := l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)
    hl1 hl2 hl3 (by omega) (by omega) (by clear * - hl1 hsl0; omega)
    (by omega) (by omega) (by clear * - hl1 hl2 hsl1; omega)
    (by omega) (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
  dsimp only [Sdg, Sec]; rw [h1c, h2c]; clear * -; omega

private lemma thetaWB_pillar1_from_params
    {d p q t s rb rc a₃ c₃ b₁ c₁ M l1 l2 l3 : ℕ}
    {x01 x11 x12 x22 x03 x23 sd0 sd1 sd2 Pb0 Pb1 Pb2 Pc0 Pc1 Pc2 : ℕ}
    {c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ} {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3) (hM : M = l1 + l2 + l3 - 2)
    (hk : let k := x01 + x11 + x12 + x22 + x03 + x23
          M + k = rb ∧ sd0 + sd1 + sd2 + k = s ∧
          1 + (sd0 + sd1 + sd2) + 2 * k + (Pb0 + Pb1 + Pb2) = a₃ ∧
          1 + (sd0 + sd1 + sd2) + (Pc0 + Pc1 + Pc2) + (c3_0 + c3_1 + c3_2) = c₃ ∧
          M + 2 * k + (c3_0 + c3_1 + c3_2) + (c2_0 + c2_1 + c2_2) = rc)
    (hsl0 : sd0 + x01 + x11 + Pb0 ≤ l1 - 1 ∧ sd0 + x01 + x11 + Pc0 ≤ l1 - 1)
    (hsl1 : sd1 + x12 + x22 + Pb1 ≤ l2 - 1 ∧ sd1 + x12 + x22 + Pc1 ≤ l2 - 1)
    (hsl2 : sd2 + x03 + x23 + Pb2 ≤ l3 - 1 ∧ sd2 + x03 + x23 + Pc2 ≤ l3 - 1)
    (hF0 : l1 + l3 - 1 + 3 * (x01 + x03) + (3 * c3_0 + 2 * c2_0) ≤ t)
    (hF1 : l1 + l2 - 1 + 3 * (x11 + x12) + (3 * c3_1 + 2 * c2_1) ≤ p)
    (hF2 : l2 + l3 - 1 + 3 * (x22 + x23) + (3 * c3_2 + 2 * c2_2) ≤ q)
    (hsum_b : Pb0 + Pb1 + Pb2 = (c3_0 + c2_0) + (c3_1 + c2_1) + (c3_2 + c2_2) + c₁)
    (hsum_c : let m0 := t - (l1 + l3 - 1 + 3 * (x01 + x03))
              let m1 := p - (l1 + l2 - 1 + 3 * (x11 + x12))
              let m2 := q - (l2 + l3 - 1 + 3 * (x22 + x23))
              Pc0 + Pc1 + Pc2 + c₁ =
                (m0 - (3 * c3_0 + 2 * c2_0)) + (m1 - (3 * c3_1 + 2 * c2_1)) +
                (m2 - (3 * c3_2 + 2 * c2_2)) ∧
              (m0 - (c3_0 + c2_0)) + (m1 - (c3_1 + c2_1)) + (m2 - (c3_2 + c2_2)) - c₁ = b₁)
    (hhall : let m0 := t - (l1 + l3 - 1 + 3 * (x01 + x03))
             let m1 := p - (l1 + l2 - 1 + 3 * (x11 + x12))
             let m2 := q - (l2 + l3 - 1 + 3 * (x22 + x23))
             let e0 := m0 - (3 * c3_0 + 2 * c2_0); let M0 := m0 - (2 * c3_0 + c2_0)
             let e1 := m1 - (3 * c3_1 + 2 * c2_1); let M1 := m1 - (2 * c3_1 + c2_1)
             let e2 := m2 - (3 * c3_2 + 2 * c2_2); let M2 := m2 - (2 * c3_2 + c2_2)
             Pb0 + (c3_2 + c2_2) ≤ Pb0 + Pb1 + Pb2 ∧
             Pb1 + (c3_0 + c2_0) ≤ Pb0 + Pb1 + Pb2 ∧
             Pb2 + (c3_1 + c2_1) ≤ Pb0 + Pb1 + Pb2 ∧
             Pc0 ≤ e0 + e1 ∧ Pc1 ≤ e1 + e2 ∧ Pc2 ≤ e2 + e0 ∧
             Pb0 + Pc0 ≤ M0 + M1 ∧ Pb1 + Pc1 ≤ M1 + M2 ∧ Pb2 + Pc2 ≤ M2 + M0)
    (hdA : p + q + t + s = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases thetaWB_facesState hl1 hl2 hl3 with ⟨adj, hadj_diag, _, _, _, _, _, _, _, hth⟩
  have hM' : l1 + l2 + l3 - 2 = M := hM.symm
  subst hM'
  let N := l1 + l2 + l3 - 2
  have hsum_3blk := fun a0 b0 a1 b1' a2 b2 => fin_3blk_card (l1 := l1) (l2 := l2) (l3 := l3)
    (a0 := a0) (b0 := b0) (a1 := a1) (b1' := b1') (a2 := a2) (b2 := b2) hl1 hl2 hl3
  let dg : Fin N → ℕ := fun i =>
    if (1 ≤ i.val ∧ i.val < 1 + sd0) ∨
       (l1 ≤ i.val ∧ i.val < l1 + sd1) ∨
       (l1 + l2 - 1 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2) then 1 else 0
  let e0 : Fin N → ℕ := fun i =>
    if (1 + sd0 ≤ i.val ∧ i.val < 1 + sd0 + x01) ∨
       (l1 + l2 - 1 + sd2 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03) then 1 else 0
  let e1 : Fin N → ℕ := fun i =>
    if (1 + sd0 + x01 ≤ i.val ∧ i.val < 1 + sd0 + x01 + x11) ∨
       (l1 + sd1 ≤ i.val ∧ i.val < l1 + sd1 + x12) then 1 else 0
  let e2 : Fin N → ℕ := fun i =>
    if (l1 + sd1 + x12 ≤ i.val ∧ i.val < l1 + sd1 + x12 + x22) ∨
       (l1 + l2 - 1 + sd2 + x03 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03 + x23) then 1 else 0
  let eb : Fin N → ℕ := fun i =>
    if (1 + sd0 + x01 + x11 ≤ i.val ∧ i.val < 1 + sd0 + x01 + x11 + Pb0) ∨
       (l1 + sd1 + x12 + x22 ≤ i.val ∧ i.val < l1 + sd1 + x12 + x22 + Pb1) ∨
       (l1 + l2 - 1 + sd2 + x03 + x23 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2)
    then 1 else 0
  let ec : Fin N → ℕ := fun i =>
    if (1 + sd0 + x01 + x11 ≤ i.val ∧ i.val < 1 + sd0 + x01 + x11 + Pc0) ∨
       (l1 + sd1 + x12 + x22 ≤ i.val ∧ i.val < l1 + sd1 + x12 + x22 + Pc1) ∨
       (l1 + l2 - 1 + sd2 + x03 + x23 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)
    then 1 else 0
  have hdg_sum : ∑ i, dg i = sd0 + sd1 + sd2 := by
    dsimp only [dg]; rw [Finset.sum_boole, Nat.cast_id]
    have h := hsum_3blk 1 (1 + sd0) l1 (l1 + sd1) (l1 + l2 - 1) (l1 + l2 - 1 + sd2)
      le_rfl (by omega) (by clear * - hl1 hsl0; omega) le_rfl (by omega)
      (by clear * - hl1 hl2 hsl1; omega) le_rfl (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
    rw [h]; clear * -; omega
  have he0_sum : ∑ i, e0 i = x01 + x03 := by
    dsimp only [e0]; rw [Finset.sum_boole, Nat.cast_id]
    have h := hsum_3blk (1 + sd0) (1 + sd0 + x01) l1 l1
      (l1 + l2 - 1 + sd2) (l1 + l2 - 1 + sd2 + x03)
      (by omega) (by omega) (by clear * - hl1 hsl0; omega) le_rfl le_rfl
      (by clear * - hl1 hl2; omega) (by omega) (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
    have heq : Finset.univ.filter (fun i : Fin N =>
        (1 + sd0 ≤ i.val ∧ i.val < 1 + sd0 + x01) ∨
        (l1 + l2 - 1 + sd2 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03)) =
        Finset.univ.filter (fun i : Fin N =>
          (1 + sd0 ≤ i.val ∧ i.val < 1 + sd0 + x01) ∨
          (l1 ≤ i.val ∧ i.val < l1) ∨
          (l1 + l2 - 1 + sd2 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, h]; clear * -; omega
  have he1_sum : ∑ i, e1 i = x11 + x12 := by
    dsimp only [e1]; rw [Finset.sum_boole, Nat.cast_id]
    have h := hsum_3blk (1 + sd0 + x01) (1 + sd0 + x01 + x11)
      (l1 + sd1) (l1 + sd1 + x12) (l1 + l2 - 1) (l1 + l2 - 1)
      (by omega) (by omega) (by clear * - hl1 hsl0; omega) (by omega) (by omega)
      (by clear * - hl1 hl2 hsl1; omega) le_rfl le_rfl (by clear * - hl1 hl2 hl3; omega)
    have heq : Finset.univ.filter (fun i : Fin N =>
        (1 + sd0 + x01 ≤ i.val ∧ i.val < 1 + sd0 + x01 + x11) ∨
        (l1 + sd1 ≤ i.val ∧ i.val < l1 + sd1 + x12)) =
        Finset.univ.filter (fun i : Fin N =>
          (1 + sd0 + x01 ≤ i.val ∧ i.val < 1 + sd0 + x01 + x11) ∨
          (l1 + sd1 ≤ i.val ∧ i.val < l1 + sd1 + x12) ∨
          (l1 + l2 - 1 ≤ i.val ∧ i.val < l1 + l2 - 1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, h]; clear * -; omega
  have he2_sum : ∑ i, e2 i = x22 + x23 := by
    dsimp only [e2]; rw [Finset.sum_boole, Nat.cast_id]
    have h := hsum_3blk 1 1 (l1 + sd1 + x12) (l1 + sd1 + x12 + x22)
      (l1 + l2 - 1 + sd2 + x03) (l1 + l2 - 1 + sd2 + x03 + x23)
      le_rfl le_rfl hl1 (by omega) (by omega) (by clear * - hl1 hl2 hsl1; omega)
      (by omega) (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
    have heq : Finset.univ.filter (fun i : Fin N =>
        (l1 + sd1 + x12 ≤ i.val ∧ i.val < l1 + sd1 + x12 + x22) ∨
        (l1 + l2 - 1 + sd2 + x03 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03 + x23)) =
        Finset.univ.filter (fun i : Fin N =>
          (1 ≤ i.val ∧ i.val < 1) ∨
          (l1 + sd1 + x12 ≤ i.val ∧ i.val < l1 + sd1 + x12 + x22) ∨
          (l1 + l2 - 1 + sd2 + x03 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03 + x23)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, h]; clear * -; omega
  have h1 := facesState_add_diag_digons hth dg (fun i hi => by
    dsimp only [dg] at hi; split_ifs at hi with hc
    · exact hadj_diag i (by clear * - hl1 hl2 hc; omega)
    · omega)
  have h2 := thetaWB_add_chain3_faces hl1 hl2 hl3 rfl h1 e0 e1 e2
    (x01 + x03) (x11 + x12) (x22 + x23)
    (fun i hi => by
      dsimp only [e0] at hi; split_ifs at hi with hc
      · clear * - hl1 hsl0 hc; omega
      · omega)
    (fun i hi => by
      dsimp only [e1] at hi; split_ifs at hi with hc
      · clear * - hl1 hl2 hsl0 hsl1 hc; omega
      · omega)
    (fun i hi => by
      dsimp only [e2] at hi; split_ifs at hi with hc
      · clear * - hl1 hl2 hsl1 hc; omega
      · omega)
    he0_sum he1_sum he2_sum
  have heb_sum : ∑ i, eb i = Pb0 + Pb1 + Pb2 := by
    dsimp only [eb]; rw [Finset.sum_boole, Nat.cast_id]
    have h := hsum_3blk (1 + sd0 + x01 + x11) (1 + sd0 + x01 + x11 + Pb0)
      (l1 + sd1 + x12 + x22) (l1 + sd1 + x12 + x22 + Pb1)
      (l1 + l2 - 1 + sd2 + x03 + x23) (l1 + l2 - 1 + sd2 + x03 + x23 + Pb2)
      (by omega) (by omega) (by clear * - hl1 hsl0; omega)
      (by omega) (by omega) (by clear * - hl1 hl2 hsl1; omega)
      (by omega) (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
    rw [h]; clear * -; omega
  have hec_sum : ∑ i, ec i = Pc0 + Pc1 + Pc2 := by
    dsimp only [ec]; rw [Finset.sum_boole, Nat.cast_id]
    have h := hsum_3blk (1 + sd0 + x01 + x11) (1 + sd0 + x01 + x11 + Pc0)
      (l1 + sd1 + x12 + x22) (l1 + sd1 + x12 + x22 + Pc1)
      (l1 + l2 - 1 + sd2 + x03 + x23) (l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)
      (by omega) (by omega) (by clear * - hl1 hsl0; omega)
      (by omega) (by omega) (by clear * - hl1 hl2 hsl1; omega)
      (by omega) (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
    rw [h]; clear * -; omega
  have hb_ps := fin_3blk_path_sums (a0 := 1 + sd0 + x01 + x11) (p0 := Pb0)
    (a1 := l1 + sd1 + x12 + x22) (p1 := Pb1) (a2 := l1 + l2 - 1 + sd2 + x03 + x23) (p2 := Pb2)
    hl1 hl2 hl3 (by omega) (by clear * - hl1 hsl0; omega) (by omega)
    (by clear * - hl1 hl2 hsl1; omega) (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
  have hc_ps := fin_3blk_path_sums (a0 := 1 + sd0 + x01 + x11) (p0 := Pc0)
    (a1 := l1 + sd1 + x12 + x22) (p1 := Pc1) (a2 := l1 + l2 - 1 + sd2 + x03 + x23) (p2 := Pc2)
    hl1 hl2 hl3 (by omega) (by clear * - hl1 hsl0; omega) (by omega)
    (by clear * - hl1 hl2 hsl1; omega) (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
  let C0 : Multiset ℕ := Multiset.replicate c3_0 3 + Multiset.replicate c2_0 2
  let C1 : Multiset ℕ := Multiset.replicate c3_1 3 + Multiset.replicate c2_1 2
  let C2 : Multiset ℕ := Multiset.replicate c3_2 3 + Multiset.replicate c2_2 2
  let m0 := t - (l1 + l3 - 1 + 3 * (x01 + x03))
  let m1 := p - (l1 + l2 - 1 + 3 * (x11 + x12))
  let m2 := q - (l2 + l3 - 1 + 3 * (x22 + x23))
  have hC_pos : ∀ u v, ∀ y ∈ Multiset.replicate u 3 + Multiset.replicate v 2, 1 ≤ y :=
    fun u v y hy => by
      simp only [Multiset.mem_add, Multiset.mem_replicate] at hy
      rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hC0_cs : C0.card = c3_0 + c2_0 ∧ C0.sum = 3 * c3_0 + 2 * c2_0 := by
    simp [C0, smul_eq_mul, mul_comm]
  have hC1_cs : C1.card = c3_1 + c2_1 ∧ C1.sum = 3 * c3_1 + 2 * c2_1 := by
    simp [C1, smul_eq_mul, mul_comm]
  have hC2_cs : C2.card = c3_2 + c2_2 ∧ C2.sum = 3 * c3_2 + 2 * c2_2 := by
    simp [C2, smul_eq_mul, mul_comm]
  rcases thetaWB_hall3_collapse (m0 := m0) (m1 := m1) (m2 := m2) (c1 := c₁)
    (eb := eb) (ec := ec) (C0 := C0) (C1 := C1) (C2 := C2)
    hl1 hl2 hl3 rfl h2 (hC_pos _ _) (hC_pos _ _) (hC_pos _ _)
    (by rw [hC0_cs.2]; clear * - hF0; dsimp only [m0]; omega)
    (by rw [hC1_cs.2]; clear * - hF1; dsimp only [m1]; omega)
    (by rw [hC2_cs.2]; clear * - hF2; dsimp only [m2]; omega)
    (by rw [heb_sum, hC0_cs.1, hC1_cs.1, hC2_cs.1]; exact hsum_b)
    (by rw [hec_sum, hC0_cs.2, hC1_cs.2, hC2_cs.2]; exact hsum_c.1)
    (by rw [hb_ps.1, heb_sum, hC2_cs.1]; exact hhall.1)
    (by rw [hb_ps.2.1, heb_sum, hC0_cs.1]; exact hhall.2.1)
    (by rw [hb_ps.2.2, heb_sum, hC1_cs.1]; exact hhall.2.2.1)
    (by rw [hc_ps.1, hC0_cs.2, hC1_cs.2]; exact hhall.2.2.2.1)
    (by rw [hc_ps.2.1, hC1_cs.2, hC2_cs.2]; exact hhall.2.2.2.2.1)
    (by rw [hc_ps.2.2, hC2_cs.2, hC0_cs.2]; exact hhall.2.2.2.2.2.1)
    (by rw [hb_ps.1, hc_ps.1, hC0_cs.1, hC0_cs.2, hC1_cs.1, hC1_cs.2]
        have h := hhall.2.2.2.2.2.2.1; clear * - h hF0 hF1; dsimp only [m0, m1] at *; omega)
    (by rw [hb_ps.2.1, hc_ps.2.1, hC1_cs.1, hC1_cs.2, hC2_cs.1, hC2_cs.2]
        have h := hhall.2.2.2.2.2.2.2.1; clear * - h hF1 hF2; dsimp only [m1, m2] at *; omega)
    (by rw [hb_ps.2.2, hc_ps.2.2, hC2_cs.1, hC2_cs.2, hC0_cs.1, hC0_cs.2]
        have h := hhall.2.2.2.2.2.2.2.2; clear * - h hF2 hF0; dsimp only [m2, m0] at *; omega) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdtot : 2 * N + 1 + (∑ i, dg i) + 4 * ((x01 + x03) + (x11 + x12) + (x22 + x23)) +
      m0 + m1 + m2 = d := by
    rw [hdg_sum]; clear * - hl1 hl2 hl3 hk hF0 hF1 hF2 hdA; dsimp only [N, m0, m1, m2]; omega
  refine realizable_cast hdtot ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hdg_sum, ha_eq]
    have ht0 : l1 + l3 - 1 + 3 * (x01 + x03) + m0 = t := by clear * - hF0; dsimp only [m0]; omega
    have hp0 : l1 + l2 - 1 + 3 * (x11 + x12) + m1 = p := by clear * - hF1; dsimp only [m1]; omega
    have hq0 : l2 + l3 - 1 + 3 * (x22 + x23) + m2 = q := by clear * - hF2; dsimp only [m2]; omega
    have hs0 : 0 + (sd0 + sd1 + sd2) + ((x01 + x03) + (x11 + x12) + (x22 + x23)) = s := by
      clear * - hk; omega
    rw [ht0, hp0, hq0, hs0]; simp only [← Multiset.singleton_add]; abel
  · rw [hfy, add_zero, hb_eq]
    have hSb : (fun i : Fin N => (if i.val = 0 then 3 else 2) + dg i + e0 i + e1 i + e2 i + eb i) =
        fun i => (if i.val = 0 then 3 else 2) +
          (if i ∈ Finset.univ.filter (fun i : Fin N =>
            (1 ≤ i.val ∧ i.val < 1 + sd0 + x01 + x11 + Pb0) ∨
            (l1 ≤ i.val ∧ i.val < l1 + sd1 + x12 + x22 + Pb1) ∨
            (l1 + l2 - 1 ≤ i.val ∧ i.val < l1 + l2 - 1 + sd2 + x03 + x23 + Pb2))
          then 1 else 0) := by
      have hadd5 : ∀ w a b c d e f : ℕ, a + b + c + d + e = f → w + a + b + c + d + e = w + f := by
        intro w a b c d e f h; omega
      funext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dg, e0, e1, e2, eb]
      exact hadd5 _ _ _ _ _ _ _ (pillar1_ind_sum5 (v := i.val) hl1 hl2 hsl0.1 hsl1.1)
    rw [hSb, ofFn_ind_23 (by clear * - hl1 hl2 hl3; omega) _
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hl1 hl2; omega)]
    have hcb := hsum_3blk 1 (1 + sd0 + x01 + x11 + Pb0) l1 (l1 + sd1 + x12 + x22 + Pb1)
      (l1 + l2 - 1) (l1 + l2 - 1 + sd2 + x03 + x23 + Pb2)
      le_rfl (by omega) (by clear * - hl1 hsl0; omega) le_rfl (by omega)
      (by clear * - hl1 hl2 hsl1; omega) le_rfl (by omega) (by clear * - hl1 hl2 hl3 hsl2; omega)
    rw [hcb, hC0_cs.1, hC1_cs.1, hC2_cs.1, hsum_c.2]
    have h3r : Multiset.replicate (1 + ((1 + sd0 + x01 + x11 + Pb0 - 1) +
          (l1 + sd1 + x12 + x22 + Pb1 - l1) +
          (l1 + l2 - 1 + sd2 + x03 + x23 + Pb2 - (l1 + l2 - 1)))) 3 +
        Multiset.replicate ((x01 + x03) + (x11 + x12) + (x22 + x23)) 3 =
        Multiset.replicate a₃ 3 := by
      rw [← Multiset.replicate_add]; congr 1; clear * - hk; omega
    have h2r : N - 1 - ((1 + sd0 + x01 + x11 + Pb0 - 1) +
        (l1 + sd1 + x12 + x22 + Pb1 - l1) +
        (l1 + l2 - 1 + sd2 + x03 + x23 + Pb2 - (l1 + l2 - 1))) = rb - a₃ := by
      clear * - hl1 hl2 hl3 hk; dsimp only [N]; omega
    rw [h2r]
    calc (Multiset.replicate (1 + ((1 + sd0 + x01 + x11 + Pb0 - 1) +
              (l1 + sd1 + x12 + x22 + Pb1 - l1) +
              (l1 + l2 - 1 + sd2 + x03 + x23 + Pb2 - (l1 + l2 - 1)))) 3 +
            Multiset.replicate (rb - a₃) 2) + Multiset.replicate b₁ 1 +
            Multiset.replicate ((x01 + x03) + (x11 + x12) + (x22 + x23)) 3
        = (Multiset.replicate (1 + ((1 + sd0 + x01 + x11 + Pb0 - 1) +
              (l1 + sd1 + x12 + x22 + Pb1 - l1) +
              (l1 + l2 - 1 + sd2 + x03 + x23 + Pb2 - (l1 + l2 - 1)))) 3 +
            Multiset.replicate ((x01 + x03) + (x11 + x12) + (x22 + x23)) 3) +
            Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1 := by abel
      _ = _ := by rw [h3r]
  · rw [hfz, add_zero, hc_eq]
    have hSc : (fun j : Fin N => (if j.val = 0 then 3 else 2) + dg j + ec j) =
        fun j => (if j.val = 0 then 3 else 2) +
          (if j ∈ Finset.univ.filter (fun j : Fin N =>
            ((1 ≤ j.val ∧ j.val < 1 + sd0) ∨
              (1 + sd0 + x01 + x11 ≤ j.val ∧ j.val < 1 + sd0 + x01 + x11 + Pc0)) ∨
            ((l1 ≤ j.val ∧ j.val < l1 + sd1) ∨
              (l1 + sd1 + x12 + x22 ≤ j.val ∧ j.val < l1 + sd1 + x12 + x22 + Pc1)) ∨
            ((l1 + l2 - 1 ≤ j.val ∧ j.val < l1 + l2 - 1 + sd2) ∨
              (l1 + l2 - 1 + sd2 + x03 + x23 ≤ j.val ∧
                j.val < l1 + l2 - 1 + sd2 + x03 + x23 + Pc2)))
          then 1 else 0) := by
      have hadd2 : ∀ w a b f : ℕ, a + b = f → w + a + b = w + f := by
        intro w a b f h; omega
      funext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dg, ec]
      exact hadd2 _ _ _ _ (pillar1_ind_sum2 (v := j.val) hl1 hl2 hsl0.2 hsl1.2)
    rw [hSc, ofFn_ind_23 (by clear * - hl1 hl2 hl3; omega) _
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hl1 hl2; omega)]
    rw [fin_6blk_card hl1 hl2 hl3 hsl0.2 hsl1.2 hsl2.2]
    have hC3 : Multiset.replicate (1 + ((sd0 + sd1 + sd2) + (Pc0 + Pc1 + Pc2))) 3 +
        Multiset.replicate c3_0 3 + Multiset.replicate c3_1 3 + Multiset.replicate c3_2 3 =
        Multiset.replicate c₃ 3 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add]
      congr 1; clear * - hk; omega
    have hC2 : Multiset.replicate (N - 1 - ((sd0 + sd1 + sd2) + (Pc0 + Pc1 + Pc2))) 2 +
        Multiset.replicate c2_0 2 + Multiset.replicate c2_1 2 + Multiset.replicate c2_2 2 +
        Multiset.replicate (2 * ((x01 + x03) + (x11 + x12) + (x22 + x23))) 2 =
        Multiset.replicate (rc - c₃) 2 := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add,
        ← Multiset.replicate_add]
      congr 1; clear * - hl1 hl2 hl3 hk hsl0 hsl1 hsl2; dsimp only [N]; omega
    dsimp only [C0, C1, C2]
    calc (Multiset.replicate (1 + ((sd0 + sd1 + sd2) + (Pc0 + Pc1 + Pc2))) 3 +
            Multiset.replicate (N - 1 - ((sd0 + sd1 + sd2) + (Pc0 + Pc1 + Pc2))) 2) +
          ((Multiset.replicate c3_0 3 + Multiset.replicate c2_0 2) +
            (Multiset.replicate c3_1 3 + Multiset.replicate c2_1 2) +
            (Multiset.replicate c3_2 3 + Multiset.replicate c2_2 2)) +
          Multiset.replicate c₁ 1 +
          Multiset.replicate (2 * ((x01 + x03) + (x11 + x12) + (x22 + x23))) 2
        = (Multiset.replicate (1 + ((sd0 + sd1 + sd2) + (Pc0 + Pc1 + Pc2))) 3 +
            Multiset.replicate c3_0 3 + Multiset.replicate c3_1 3 + Multiset.replicate c3_2 3) +
          (Multiset.replicate (N - 1 - ((sd0 + sd1 + sd2) + (Pc0 + Pc1 + Pc2))) 2 +
            Multiset.replicate c2_0 2 + Multiset.replicate c2_1 2 + Multiset.replicate c2_2 2 +
            Multiset.replicate (2 * ((x01 + x03) + (x11 + x12) + (x22 + x23))) 2) +
          Multiset.replicate c₁ 1 := by abel
      _ = _ := by rw [hC3, hC2]

private lemma subset_aligned_box_le_easy
    {B C cb0 cb1 cb2 cc0 cc1 cc2 cap0 cap1 cap2 g0 g1 g2 f0 f1 f2 : ℕ}
    (hCB : C ≤ B) (hcb_cap : cb0 ≤ cap0 ∧ cb1 ≤ cap1 ∧ cb2 ≤ cap2)
    (hB : B ≤ cb0 + cb1 + cb2) (hCf : C ≤ f0 + f1 + f2)
    (hg0 : g0 = min (min cb0 cc0) (cap0 / 2))
    (hg1 : g1 = min (min cb1 cc1) (cap1 / 2))
    (hg2 : g2 = min (min cb2 cc2) (cap2 / 2))
    (hf0 : f0 = min g0 (cap0 - cb0)) (hf1 : f1 = min g1 (cap1 - cb1))
    (hf2 : f2 = min g2 (cap2 - cb2)) :
    ∃ Pb0 Pb1 Pb2 Pc0 Pc1 Pc2 : ℕ,
      Pb0 + Pb1 + Pb2 = B ∧ Pc0 + Pc1 + Pc2 = C ∧
      Pb0 ≤ cb0 ∧ Pb1 ≤ cb1 ∧ Pb2 ≤ cb2 ∧
      Pc0 ≤ cc0 ∧ Pc1 ≤ cc1 ∧ Pc2 ≤ cc2 ∧
      Pb0 + Pc0 ≤ cap0 ∧ Pb1 + Pc1 ≤ cap1 ∧ Pb2 + Pc2 ≤ cap2 ∧
      max Pb0 Pc0 + max Pb1 Pc1 + max Pb2 Pc2 = B := by
  obtain ⟨Pc0, hPc0⟩ : ∃ x, x = min C f0 := ⟨_, rfl⟩
  obtain ⟨Pc1, hPc1⟩ : ∃ x, x = min (C - Pc0) f1 := ⟨_, rfl⟩
  obtain ⟨Pc2, hPc2⟩ : ∃ x, x = C - Pc0 - Pc1 := ⟨_, rfl⟩
  have hPc : Pc0 ≤ f0 ∧ Pc1 ≤ f1 ∧ Pc2 ≤ f2 ∧ Pc0 + Pc1 + Pc2 = C := by
    clear * - hCf hPc0 hPc1 hPc2; omega
  have h0 : Pc0 ≤ cb0 ∧ Pc0 ≤ cc0 ∧ cb0 + Pc0 ≤ cap0 := by clear * - hcb_cap hg0 hf0 hPc; omega
  have h1 : Pc1 ≤ cb1 ∧ Pc1 ≤ cc1 ∧ cb1 + Pc1 ≤ cap1 := by clear * - hcb_cap hg1 hf1 hPc; omega
  have h2 : Pc2 ≤ cb2 ∧ Pc2 ≤ cc2 ∧ cb2 + Pc2 ≤ cap2 := by clear * - hcb_cap hg2 hf2 hPc; omega
  obtain ⟨r0, hr0⟩ : ∃ x, x = min (B - C) (cb0 - Pc0) := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ x, x = min (B - C - r0) (cb1 - Pc1) := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ x, x = (B - C) - r0 - r1 := ⟨_, rfl⟩
  have hr : r0 ≤ cb0 - Pc0 ∧ r1 ≤ cb1 - Pc1 ∧ r2 ≤ cb2 - Pc2 ∧ r0 + r1 + r2 = B - C := by
    clear * - hB hPc h0 h1 h2 hr0 hr1 hr2; omega
  refine ⟨Pc0 + r0, Pc1 + r1, Pc2 + r2, Pc0, Pc1, Pc2,
    by clear * - hCB hPc hr; omega, hPc.2.2.2,
    by clear * - h0 hr; omega, by clear * - h1 hr; omega, by clear * - h2 hr; omega,
    h0.2.1, h1.2.1, h2.2.1,
    by clear * - h0 hr; omega, by clear * - h1 hr; omega, by clear * - h2 hr; omega,
    by rw [max_eq_left (Nat.le_add_right _ _), max_eq_left (Nat.le_add_right _ _),
           max_eq_left (Nat.le_add_right _ _)]; clear * - hCB hPc hr; omega⟩

private lemma subset_aligned_box_le_hard
    {B C cb0 cb1 cb2 cc0 cc1 cc2 cap0 cap1 cap2 g0 g1 g2 w0 w1 w2 f0 f1 f2 : ℕ}
    (hCB : C ≤ B) (hcb_cap : cb0 ≤ cap0 ∧ cb1 ≤ cap1 ∧ cb2 ≤ cap2)
    (hC' : C ≤ g0 + g1 + g2) (hBC' : B + C ≤ w0 + w1 + w2) (hCf : ¬ C ≤ f0 + f1 + f2)
    (hg0 : g0 = min (min cb0 cc0) (cap0 / 2))
    (hg1 : g1 = min (min cb1 cc1) (cap1 / 2))
    (hg2 : g2 = min (min cb2 cc2) (cap2 / 2))
    (hw0 : w0 = min (cb0 + g0) cap0) (hw1 : w1 = min (cb1 + g1) cap1)
    (hw2 : w2 = min (cb2 + g2) cap2)
    (hf0 : f0 = min g0 (cap0 - cb0)) (hf1 : f1 = min g1 (cap1 - cb1))
    (hf2 : f2 = min g2 (cap2 - cb2)) :
    ∃ Pb0 Pb1 Pb2 Pc0 Pc1 Pc2 : ℕ,
      Pb0 + Pb1 + Pb2 = B ∧ Pc0 + Pc1 + Pc2 = C ∧
      Pb0 ≤ cb0 ∧ Pb1 ≤ cb1 ∧ Pb2 ≤ cb2 ∧
      Pc0 ≤ cc0 ∧ Pc1 ≤ cc1 ∧ Pc2 ≤ cc2 ∧
      Pb0 + Pc0 ≤ cap0 ∧ Pb1 + Pc1 ≤ cap1 ∧ Pb2 + Pc2 ≤ cap2 ∧
      max Pb0 Pc0 + max Pb1 Pc1 + max Pb2 Pc2 = B := by
  have hfg : f0 ≤ g0 ∧ f1 ≤ g1 ∧ f2 ≤ g2 := by clear * - hf0 hf1 hf2; omega
  obtain ⟨rem, hrem⟩ : ∃ x, x = C - (f0 + f1 + f2) := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x, x = min rem (g0 - f0) := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ x, x = min (rem - a0) (g1 - f1) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ x, x = rem - a0 - a1 := ⟨_, rfl⟩
  obtain ⟨Pc0, hPc0⟩ : ∃ x, x = f0 + a0 := ⟨_, rfl⟩
  obtain ⟨Pc1, hPc1⟩ : ∃ x, x = f1 + a1 := ⟨_, rfl⟩
  obtain ⟨Pc2, hPc2⟩ : ∃ x, x = f2 + a2 := ⟨_, rfl⟩
  have hPc : f0 ≤ Pc0 ∧ Pc0 ≤ g0 ∧ f1 ≤ Pc1 ∧ Pc1 ≤ g1 ∧ f2 ≤ Pc2 ∧ Pc2 ≤ g2 ∧
      Pc0 + Pc1 + Pc2 = C := by
    clear * - hCf hC' hfg hrem ha0 ha1 ha2 hPc0 hPc1 hPc2; omega
  obtain ⟨u0, hu0⟩ : ∃ x, x = min cb0 (cap0 - Pc0) := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ x, x = min cb1 (cap1 - Pc1) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ x, x = min cb2 (cap2 - Pc2) := ⟨_, rfl⟩
  have hu0w : u0 + Pc0 = w0 := by clear * - hcb_cap hg0 hw0 hf0 hPc hu0; omega
  have hu1w : u1 + Pc1 = w1 := by clear * - hcb_cap hg1 hw1 hf1 hPc hu1; omega
  have hu2w : u2 + Pc2 = w2 := by clear * - hcb_cap hg2 hw2 hf2 hPc hu2; omega
  have hPcu0 : Pc0 ≤ u0 ∧ Pc0 ≤ cc0 ∧ u0 ≤ cb0 ∧ u0 + Pc0 ≤ cap0 := by
    clear * - hg0 hPc hu0; omega
  have hPcu1 : Pc1 ≤ u1 ∧ Pc1 ≤ cc1 ∧ u1 ≤ cb1 ∧ u1 + Pc1 ≤ cap1 := by
    clear * - hg1 hPc hu1; omega
  have hPcu2 : Pc2 ≤ u2 ∧ Pc2 ≤ cc2 ∧ u2 ≤ cb2 ∧ u2 + Pc2 ≤ cap2 := by
    clear * - hg2 hPc hu2; omega
  obtain ⟨r0, hr0⟩ : ∃ x, x = min (B - C) (u0 - Pc0) := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ x, x = min (B - C - r0) (u1 - Pc1) := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ x, x = (B - C) - r0 - r1 := ⟨_, rfl⟩
  have hr : r0 ≤ u0 - Pc0 ∧ r1 ≤ u1 - Pc1 ∧ r2 ≤ u2 - Pc2 ∧ r0 + r1 + r2 = B - C := by
    clear * - hCB hBC' hu0w hu1w hu2w hPc hPcu0 hPcu1 hPcu2 hr0 hr1 hr2; omega
  refine ⟨Pc0 + r0, Pc1 + r1, Pc2 + r2, Pc0, Pc1, Pc2,
    by clear * - hCB hPc hr; omega, hPc.2.2.2.2.2.2,
    by clear * - hPcu0 hr; omega, by clear * - hPcu1 hr; omega, by clear * - hPcu2 hr; omega,
    hPcu0.2.1, hPcu1.2.1, hPcu2.2.1,
    by clear * - hPcu0 hr; omega, by clear * - hPcu1 hr; omega, by clear * - hPcu2 hr; omega,
    by rw [max_eq_left (Nat.le_add_right _ _), max_eq_left (Nat.le_add_right _ _),
           max_eq_left (Nat.le_add_right _ _)]; clear * - hCB hPc hr; omega⟩

private lemma subset_aligned_box_le {B C cb0 cb1 cb2 cc0 cc1 cc2 cap0 cap1 cap2 : ℕ}
    (hCB : C ≤ B)
    (hcb_cap : cb0 ≤ cap0 ∧ cb1 ≤ cap1 ∧ cb2 ≤ cap2)
    (hB : B ≤ cb0 + cb1 + cb2)
    (hC : C ≤ min (min cb0 cc0) (cap0 / 2) + min (min cb1 cc1) (cap1 / 2) +
              min (min cb2 cc2) (cap2 / 2))
    (hBC : B + C ≤ min (cb0 + min (min cb0 cc0) (cap0 / 2)) cap0 +
                   min (cb1 + min (min cb1 cc1) (cap1 / 2)) cap1 +
                   min (cb2 + min (min cb2 cc2) (cap2 / 2)) cap2) :
    ∃ Pb0 Pb1 Pb2 Pc0 Pc1 Pc2 : ℕ,
      Pb0 + Pb1 + Pb2 = B ∧ Pc0 + Pc1 + Pc2 = C ∧
      Pb0 ≤ cb0 ∧ Pb1 ≤ cb1 ∧ Pb2 ≤ cb2 ∧
      Pc0 ≤ cc0 ∧ Pc1 ≤ cc1 ∧ Pc2 ≤ cc2 ∧
      Pb0 + Pc0 ≤ cap0 ∧ Pb1 + Pc1 ≤ cap1 ∧ Pb2 + Pc2 ≤ cap2 ∧
      max Pb0 Pc0 + max Pb1 Pc1 + max Pb2 Pc2 = B := by
  obtain ⟨g0, hg0⟩ : ∃ g, g = min (min cb0 cc0) (cap0 / 2) := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g, g = min (min cb1 cc1) (cap1 / 2) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g, g = min (min cb2 cc2) (cap2 / 2) := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ w, w = min (cb0 + g0) cap0 := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w, w = min (cb1 + g1) cap1 := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w, w = min (cb2 + g2) cap2 := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ f, f = min g0 (cap0 - cb0) := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f, f = min g1 (cap1 - cb1) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f, f = min g2 (cap2 - cb2) := ⟨_, rfl⟩
  have hC' : C ≤ g0 + g1 + g2 := by rw [hg0, hg1, hg2]; exact hC
  have hBC' : B + C ≤ w0 + w1 + w2 := by rw [hw0, hw1, hw2, hg0, hg1, hg2]; exact hBC
  by_cases hCf : C ≤ f0 + f1 + f2
  · exact subset_aligned_box_le_easy hCB hcb_cap hB hCf hg0 hg1 hg2 hf0 hf1 hf2
  · exact subset_aligned_box_le_hard hCB hcb_cap hC' hBC' hCf hg0 hg1 hg2 hw0 hw1 hw2 hf0 hf1 hf2

private lemma subset_aligned_box {B C cb0 cb1 cb2 cc0 cc1 cc2 cap0 cap1 cap2 : ℕ}
    (hcb_cap : cb0 ≤ cap0 ∧ cb1 ≤ cap1 ∧ cb2 ≤ cap2)
    (hcc_cap : cc0 ≤ cap0 ∧ cc1 ≤ cap1 ∧ cc2 ≤ cap2)
    (h_le : C ≤ B →
      B ≤ cb0 + cb1 + cb2 ∧
      C ≤ min (min cb0 cc0) (cap0 / 2) + min (min cb1 cc1) (cap1 / 2) +
          min (min cb2 cc2) (cap2 / 2) ∧
      B + C ≤ min (cb0 + min (min cb0 cc0) (cap0 / 2)) cap0 +
              min (cb1 + min (min cb1 cc1) (cap1 / 2)) cap1 +
              min (cb2 + min (min cb2 cc2) (cap2 / 2)) cap2)
    (h_gt : B < C →
      C ≤ cc0 + cc1 + cc2 ∧
      B ≤ min (min cc0 cb0) (cap0 / 2) + min (min cc1 cb1) (cap1 / 2) +
          min (min cc2 cb2) (cap2 / 2) ∧
      B + C ≤ min (cc0 + min (min cc0 cb0) (cap0 / 2)) cap0 +
              min (cc1 + min (min cc1 cb1) (cap1 / 2)) cap1 +
              min (cc2 + min (min cc2 cb2) (cap2 / 2)) cap2) :
    ∃ Pb0 Pb1 Pb2 Pc0 Pc1 Pc2 : ℕ,
      Pb0 + Pb1 + Pb2 = B ∧ Pc0 + Pc1 + Pc2 = C ∧
      Pb0 ≤ cb0 ∧ Pb1 ≤ cb1 ∧ Pb2 ≤ cb2 ∧
      Pc0 ≤ cc0 ∧ Pc1 ≤ cc1 ∧ Pc2 ≤ cc2 ∧
      Pb0 + Pc0 ≤ cap0 ∧ Pb1 + Pc1 ≤ cap1 ∧ Pb2 + Pc2 ≤ cap2 ∧
      max Pb0 Pc0 + max Pb1 Pc1 + max Pb2 Pc2 = max B C := by
  by_cases hCB : C ≤ B
  · have h := h_le hCB
    rcases subset_aligned_box_le hCB hcb_cap h.1 h.2.1 h.2.2 with
      ⟨Pb0, Pb1, Pb2, Pc0, Pc1, Pc2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨Pb0, Pb1, Pb2, Pc0, Pc1, Pc2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      by rw [h12, max_eq_left hCB]⟩
  · have hBC : B < C := by omega
    have h := h_gt hBC
    rcases subset_aligned_box_le (le_of_lt hBC) hcc_cap h.1 h.2.1
      (by simpa [add_comm B C] using h.2.2) with
      ⟨Pc0, Pc1, Pc2, Pb0, Pb1, Pb2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨Pb0, Pb1, Pb2, Pc0, Pc1, Pc2, h2, h1, h6, h7, h8, h3, h4, h5,
      by omega, by omega, by omega, ?_⟩
    rw [max_comm Pb0 Pc0, max_comm Pb1 Pc1, max_comm Pb2 Pc2, h12, max_eq_right (le_of_lt hBC)]

private lemma waterfill3_spec {d a0 a1 a2 cap0 cap1 cap2 K T : ℕ}
    (hd : d = 2 ∨ d = 3)
    (hK : K ≤ min (a0 / d) cap0 + min (a1 / d) cap1 + min (a2 / d) cap2) :
    ∃ x0 x1 x2 : ℕ,
      d * x0 ≤ a0 ∧ d * x1 ≤ a1 ∧ d * x2 ≤ a2 ∧
      x0 ≤ cap0 ∧ x1 ≤ cap1 ∧ x2 ≤ cap2 ∧
      x0 + x1 + x2 = K ∧
      (((x0 = 0 ∨ T ≤ a0 - d * x0) ∧ (x1 = 0 ∨ T ≤ a1 - d * x1) ∧
        (x2 = 0 ∨ T ≤ a2 - d * x2) ∧
        (x0 = 0 ∨ ((x1 = cap1 ∨ a1 - d * x1 < T + d) ∧ (x2 = cap2 ∨ a2 - d * x2 < T + d))) ∧
        (x2 = 0 ∨ (x1 = cap1 ∨ a1 - d * x1 < T + d))) ∨
       ((x0 = cap0 ∨ a0 - d * x0 < T + d) ∧
        (x1 = cap1 ∨ a1 - d * x1 < T + d) ∧
        (x2 = cap2 ∨ a2 - d * x2 < T + d))) := by
  have ⟨u0, hu0⟩ : ∃ x, x = min (a0 / d) cap0 := ⟨_, rfl⟩
  have ⟨u1, hu1⟩ : ∃ x, x = min (a1 / d) cap1 := ⟨_, rfl⟩
  have ⟨u2, hu2⟩ : ∃ x, x = min (a2 / d) cap2 := ⟨_, rfl⟩
  have hK' : K ≤ u0 + u1 + u2 := by rw [hu0, hu1, hu2]; exact hK
  have hu0b : d * u0 ≤ a0 ∧ u0 ≤ cap0 ∧ (u0 = cap0 ∨ a0 < d * u0 + d) := by
    rcases hd with rfl | rfl <;> (clear * - hu0; omega)
  have hu1b : d * u1 ≤ a1 ∧ u1 ≤ cap1 ∧ (u1 = cap1 ∨ a1 < d * u1 + d) := by
    rcases hd with rfl | rfl <;> (clear * - hu1; omega)
  have hu2b : d * u2 ≤ a2 ∧ u2 ≤ cap2 ∧ (u2 = cap2 ∨ a2 < d * u2 + d) := by
    rcases hd with rfl | rfl <;> (clear * - hu2; omega)
  have ⟨p0, hp0⟩ : ∃ x, x = min u0 ((a0 - T) / d) := ⟨_, rfl⟩
  have ⟨p1, hp1⟩ : ∃ x, x = min u1 ((a1 - T) / d) := ⟨_, rfl⟩
  have ⟨p2, hp2⟩ : ∃ x, x = min u2 ((a2 - T) / d) := ⟨_, rfl⟩
  have hp0b : p0 ≤ u0 ∧ (p0 = 0 ∨ T ≤ a0 - d * p0) ∧ (p0 = u0 ∨ a0 - d * p0 < T + d) := by
    rcases hd with rfl | rfl <;> (clear * - hp0 hu0b; omega)
  have hp1b : p1 ≤ u1 ∧ (p1 = 0 ∨ T ≤ a1 - d * p1) ∧ (p1 = u1 ∨ a1 - d * p1 < T + d) := by
    rcases hd with rfl | rfl <;> (clear * - hp1 hu1b; omega)
  have hp2b : p2 ≤ u2 ∧ (p2 = 0 ∨ T ≤ a2 - d * p2) ∧ (p2 = u2 ∨ a2 - d * p2 < T + d) := by
    rcases hd with rfl | rfl <;> (clear * - hp2 hu2b; omega)
  have hfull : ∀ a cap u p : ℕ,
      (u = cap ∨ a < d * u + d) → (p = u ∨ a - d * p < T + d) →
      (p = cap ∨ a - d * p < T + d) := by
    intro a cap u p hu hp
    rcases hp with rfl | hp
    · rcases hu with huc | hua
      · exact Or.inl huc
      · right; rcases hd with rfl | rfl <;> omega
    · exact Or.inr hp
  by_cases h1 : K ≤ p0 + p1 + p2
  · have ⟨x1, hx1⟩ : ∃ x, x = min K p1 := ⟨_, rfl⟩
    have ⟨x2, hx2⟩ : ∃ x, x = min (K - x1) p2 := ⟨_, rfl⟩
    have ⟨x0, hx0⟩ : ∃ x, x = K - x1 - x2 := ⟨_, rfl⟩
    have hxb : x0 ≤ p0 ∧ x1 ≤ p1 ∧ x2 ≤ p2 ∧ x0 + x1 + x2 = K ∧
        (x0 = 0 ∨ (x1 = p1 ∧ x2 = p2)) ∧ (x2 = 0 ∨ x1 = p1) := by
      clear * - h1 hx0 hx1 hx2; omega
    have hmono : ∀ a x p : ℕ, x ≤ p → (p = 0 ∨ T ≤ a - d * p) → (x = 0 ∨ T ≤ a - d * x) := by
      intro a x p hxp hp; rcases hp with rfl | hp; · left; omega
      · right; rcases hd with rfl | rfl <;> omega
    have hg1 : x0 = 0 ∨ ((x1 = cap1 ∨ a1 - d * x1 < T + d) ∧ (x2 = cap2 ∨ a2 - d * x2 < T + d)) := by
      rcases hxb.2.2.2.2.1 with h0 | ⟨e1, e2⟩
      · exact Or.inl h0
      · rw [e1, e2]; exact Or.inr ⟨hfull a1 cap1 u1 p1 hu1b.2.2 hp1b.2.2,
          hfull a2 cap2 u2 p2 hu2b.2.2 hp2b.2.2⟩
    have hg2 : x2 = 0 ∨ (x1 = cap1 ∨ a1 - d * x1 < T + d) := by
      rcases hxb.2.2.2.2.2 with h2 | e1
      · exact Or.inl h2
      · rw [e1]; exact Or.inr (hfull a1 cap1 u1 p1 hu1b.2.2 hp1b.2.2)
    refine ⟨x0, x1, x2, ?_, ?_, ?_, ?_, ?_, ?_, hxb.2.2.2.1,
      Or.inl ⟨hmono a0 x0 p0 hxb.1 hp0b.2.1, hmono a1 x1 p1 hxb.2.1 hp1b.2.1,
        hmono a2 x2 p2 hxb.2.2.1 hp2b.2.1, hg1, hg2⟩⟩
    · rcases hd with rfl | rfl <;> (clear * - hxb hp0b hu0b; omega)
    · rcases hd with rfl | rfl <;> (clear * - hxb hp1b hu1b; omega)
    · rcases hd with rfl | rfl <;> (clear * - hxb hp2b hu2b; omega)
    · clear * - hxb hp0b hu0b; omega
    · clear * - hxb hp1b hu1b; omega
    · clear * - hxb hp2b hu2b; omega
  · have ⟨rem, hrem⟩ : ∃ x, x = K - (p0 + p1 + p2) := ⟨_, rfl⟩
    have ⟨q1, hq1⟩ : ∃ x, x = min rem (u1 - p1) := ⟨_, rfl⟩
    have ⟨q2, hq2⟩ : ∃ x, x = min (rem - q1) (u2 - p2) := ⟨_, rfl⟩
    have ⟨q0, hq0⟩ : ∃ x, x = rem - q1 - q2 := ⟨_, rfl⟩
    have hqb : p0 + q0 ≤ u0 ∧ p1 + q1 ≤ u1 ∧ p2 + q2 ≤ u2 ∧
        (p0 + q0) + (p1 + q1) + (p2 + q2) = K := by
      clear * - h1 hK' hp0b hp1b hp2b hrem hq0 hq1 hq2; omega
    have hpass2 : ∀ a cap u p q : ℕ, p + q ≤ u →
        (u = cap ∨ a < d * u + d) → (p = u ∨ a - d * p < T + d) →
        (p + q = cap ∨ a - d * (p + q) < T + d) := by
      intro a cap u p q hle hu hp
      rcases hp with rfl | hp
      · have hq0' : q = 0 := by omega
        subst hq0'; rcases hu with huc | hua
        · left; omega
        · right; rcases hd with rfl | rfl <;> omega
      · right; rcases hd with rfl | rfl <;> omega
    refine ⟨p0 + q0, p1 + q1, p2 + q2, ?_, ?_, ?_, ?_, ?_, ?_, hqb.2.2.2,
      Or.inr ⟨hpass2 a0 cap0 u0 p0 q0 hqb.1 hu0b.2.2 hp0b.2.2,
        hpass2 a1 cap1 u1 p1 q1 hqb.2.1 hu1b.2.2 hp1b.2.2,
        hpass2 a2 cap2 u2 p2 q2 hqb.2.2.1 hu2b.2.2 hp2b.2.2⟩⟩
    · rcases hd with rfl | rfl <;> (clear * - hqb hu0b; omega)
    · rcases hd with rfl | rfl <;> (clear * - hqb hu1b; omega)
    · rcases hd with rfl | rfl <;> (clear * - hqb hu2b; omega)
    · clear * - hqb hu0b; omega
    · clear * - hqb hu1b; omega
    · clear * - hqb hu2b; omega

private lemma min2_cases (a b : ℕ) : min a b = a ∨ min a b = b :=
  if h : a ≤ b then Or.inl (by omega) else Or.inr (by omega)

private lemma min4_cases (a b c d : ℕ) :
    min (min a b) (min c d) = a ∨ min (min a b) (min c d) = b ∨
    min (min a b) (min c d) = c ∨ min (min a b) (min c d) = d := by
  rcases min2_cases a b with e1 | e1 <;> rcases min2_cases c d with e2 | e2 <;> rw [e1, e2]
  · rcases min2_cases a c with e | e <;> [exact Or.inl e; exact Or.inr (Or.inr (Or.inl e))]
  · rcases min2_cases a d with e | e <;> [exact Or.inl e; exact Or.inr (Or.inr (Or.inr e))]
  · rcases min2_cases b c with e | e <;> [exact Or.inr (Or.inl e); exact Or.inr (Or.inr (Or.inl e))]
  · rcases min2_cases b d with e | e <;> [exact Or.inr (Or.inl e); exact Or.inr (Or.inr (Or.inr e))]

private lemma co_empty_stageA {M lo hi s0 s1 s2 c0 c1 c2 : ℕ}
    (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ M - 2)
    (hs : s0 + s1 + s2 = M - 1)
    (h0 : 2 * s0 ≤ c0 ∨ c0 = lo + hi)
    (h1 : 2 * s1 ≤ c1 ∨ c1 = lo + hi)
    (h2 : 2 * s2 ≤ c2 ∨ c2 = lo + hi) :
    hi ≤ min s0 c0 + min s1 c1 + min s2 c2 ∧
    lo ≤ min s0 (c0 / 2) + min s1 (c1 / 2) + min s2 (c2 / 2) ∧
    lo + hi ≤ min (2 * s0) c0 + min (2 * s1) c1 + min (2 * s2) c2 := by
  have ha : ∀ s c, (2 * s ≤ c ∨ c = lo + hi) →
      (min s c = s ∨ hi ≤ min s c) ∧
      (min s (c / 2) = s ∨ lo ≤ min s (c / 2)) ∧
      (min (2 * s) c = 2 * s ∨ lo + hi ≤ min (2 * s) c) := fun s c h => by
    rcases h with h | h <;> exact ⟨by omega, by omega, by omega⟩
  have a0 := ha s0 c0 h0; have a1 := ha s1 c1 h1; have a2 := ha s2 c2 h2
  refine ⟨?_, ?_, ?_⟩
  · rcases a0.1 with e0 | g0
    · rcases a1.1 with e1 | g1
      · rcases a2.1 with e2 | g2
        · rw [e0, e1, e2]; clear * - hhi hs; omega
        · exact Nat.le_trans g2 (Nat.le_add_left _ _)
      · exact Nat.le_trans g1 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans g0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rcases a0.2.1 with e0 | g0
    · rcases a1.2.1 with e1 | g1
      · rcases a2.2.1 with e2 | g2
        · rw [e0, e1, e2]; clear * - hlohi hhi hs; omega
        · exact Nat.le_trans g2 (Nat.le_add_left _ _)
      · exact Nat.le_trans g1 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans g0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rcases a0.2.2 with e0 | g0
    · rcases a1.2.2 with e1 | g1
      · rcases a2.2.2 with e2 | g2
        · rw [e0, e1, e2]; clear * - hlo1 hlohi hhi hs; omega
        · exact Nat.le_trans g2 (Nat.le_add_left _ _)
      · exact Nat.le_trans g1 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans g0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private lemma co_empty_stageB_hi1 {M s0 s1 s2 c0 c1 c2 : ℕ}
    (hM4 : 4 ≤ M) (hs : s0 + s1 + s2 = M - 1) (hc : c0 + c1 + c2 = 4)
    (hc0 : c0 ≤ 2) (hc1 : c1 ≤ 2) (hc2 : c2 ≤ 2)
    (hu0 : s0 ≤ c0 ∨ c0 = 2) (hu1 : s1 ≤ c1 ∨ c1 = 2) (hu2 : s2 ≤ c2 ∨ c2 = 2) :
    (1 ≤ s0 ∧ c0 = 2) ∨ (1 ≤ s1 ∧ c1 = 2) ∨ (1 ≤ s2 ∧ c2 = 2) := by
  have hpt : ∀ s c, c ≤ 2 → (s ≤ c ∨ c = 2) → (1 ≤ s ∧ c = 2) ∨ s + c ≤ 2 := fun s c hc' hu => by
    by_cases h1 : 1 ≤ s
    · by_cases h2 : c = 2
      · exact Or.inl ⟨h1, h2⟩
      · right; rcases hu with h | h <;> (clear * - hc' h1 h2 h; omega)
    · right; clear * - hc' h1; omega
  rcases hpt s0 c0 hc0 hu0 with a0 | e0
  · exact Or.inl a0
  · rcases hpt s1 c1 hc1 hu1 with a1 | e1
    · exact Or.inr (Or.inl a1)
    · rcases hpt s2 c2 hc2 hu2 with a2 | e2
      · exact Or.inr (Or.inr a2)
      · exfalso; clear * - hM4 hs hc e0 e1 e2; omega

private lemma co_empty_stageB_sat {M lo hi s0 s1 s2 c0 c1 c2 : ℕ}
    (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ M - 2) (hhi2 : 2 ≤ hi)
    (hs : s0 + s1 + s2 = M - 1) (hc : c0 + c1 + c2 = 2 * (lo + hi))
    (hb0 : c0 ≤ 2 * s0 + 2) (hb1 : c1 ≤ 2 * s1 + 2) (hb2 : c2 ≤ 2 * s2 + 2)
    (hsat : c0 = lo + hi) :
    lo + hi ≤ min (2 * s0) c0 + min (2 * s1) c1 + min (2 * s2) c2 := by
  rcases min2_cases (2 * s0) c0 with e0 | e0 <;>
    rcases min2_cases (2 * s1) c1 with e1 | e1 <;>
    rcases min2_cases (2 * s2) c2 with e2 | e2 <;>
    rw [e0, e1, e2]
  all_goals (clear * - hlo1 hlohi hhi hhi2 hs hc hb0 hb1 hb2 hsat; omega)

private lemma co_empty_stageB {M lo hi s0 s1 s2 c0 c1 c2 : ℕ}
    (hM4 : 4 ≤ M) (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ M - 2)
    (hs : s0 + s1 + s2 = M - 1) (hc : c0 + c1 + c2 = 2 * (lo + hi))
    (hc0 : c0 ≤ lo + hi) (hc1 : c1 ≤ lo + hi) (hc2 : c2 ≤ lo + hi)
    (hb0 : c0 ≤ 2 * s0 + 2) (hb1 : c1 ≤ 2 * s1 + 2) (hb2 : c2 ≤ 2 * s2 + 2)
    (hu0 : s0 ≤ c0 ∨ c0 = lo + hi)
    (hu1 : s1 ≤ c1 ∨ c1 = lo + hi)
    (hu2 : s2 ≤ c2 ∨ c2 = lo + hi) :
    hi ≤ min s0 c0 + min s1 c1 + min s2 c2 ∧
    lo ≤ min s0 (c0 / 2) + min s1 (c1 / 2) + min s2 (c2 / 2) ∧
    lo + hi ≤ min (2 * s0) c0 + min (2 * s1) c1 + min (2 * s2) c2 := by
  refine ⟨?_, ?_, ?_⟩
  · have ha : ∀ s c, (s ≤ c ∨ c = lo + hi) → min s c = s ∨ hi ≤ min s c := fun s c h => by
      rcases h with h | h <;> omega
    rcases ha s0 c0 hu0 with e0 | g0
    · rcases ha s1 c1 hu1 with e1 | g1
      · rcases ha s2 c2 hu2 with e2 | g2
        · rw [e0, e1, e2]; clear * - hhi hs; omega
        · exact Nat.le_trans g2 (Nat.le_add_left _ _)
      · exact Nat.le_trans g1 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    · exact Nat.le_trans g0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · by_cases hhi1 : hi = 1
    · have hlh : lo + hi = 2 := by clear * - hlo1 hlohi hhi1; omega
      rcases co_empty_stageB_hi1 hM4 hs (by omega) (by omega) (by omega) (by omega)
          (hlh ▸ hu0) (hlh ▸ hu1) (hlh ▸ hu2) with ⟨hs0, hc0'⟩ | ⟨hs1, hc1'⟩ | ⟨hs2, hc2'⟩
      · have g0 : 1 ≤ min s0 (c0 / 2) := by clear * - hs0 hc0'; omega
        exact Nat.le_trans (by omega) (Nat.le_trans g0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      · have g1 : 1 ≤ min s1 (c1 / 2) := by clear * - hs1 hc1'; omega
        exact Nat.le_trans (by omega) (Nat.le_trans g1 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
      · have g2 : 1 ≤ min s2 (c2 / 2) := by clear * - hs2 hc2'; omega
        exact Nat.le_trans (by omega) (Nat.le_trans g2 (Nat.le_add_left _ _))
    · have hhi2 : 2 ≤ hi := by clear * - hlo1 hlohi hhi1; omega
      have hq0 : c0 ≤ 2 * (c0 / 2) + 1 := by omega
      have hq1 : c1 ≤ 2 * (c1 / 2) + 1 := by omega
      have hq2 : c2 ≤ 2 * (c2 / 2) + 1 := by omega
      generalize c0 / 2 = q0 at hq0 ⊢
      generalize c1 / 2 = q1 at hq1 ⊢
      generalize c2 / 2 = q2 at hq2 ⊢
      rcases min2_cases s0 q0 with e0 | e0 <;>
        rcases min2_cases s1 q1 with e1 | e1 <;>
        rcases min2_cases s2 q2 with e2 | e2 <;>
        rw [e0, e1, e2]
      all_goals (clear * - hlo1 hlohi hhi hhi2 hs hc hb0 hb1 hb2 hq0 hq1 hq2; omega)
  · by_cases hhi1 : hi = 1
    · have hlh : lo + hi = 2 := by clear * - hlo1 hlohi hhi1; omega
      rcases co_empty_stageB_hi1 hM4 hs (by omega) (by omega) (by omega) (by omega)
          (hlh ▸ hu0) (hlh ▸ hu1) (hlh ▸ hu2) with ⟨hs0, hc0'⟩ | ⟨hs1, hc1'⟩ | ⟨hs2, hc2'⟩
      · have g0 : 2 ≤ min (2 * s0) c0 := by clear * - hs0 hc0'; omega
        exact Nat.le_trans (by omega) (Nat.le_trans g0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      · have g1 : 2 ≤ min (2 * s1) c1 := by clear * - hs1 hc1'; omega
        exact Nat.le_trans (by omega) (Nat.le_trans g1 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
      · have g2 : 2 ≤ min (2 * s2) c2 := by clear * - hs2 hc2'; omega
        exact Nat.le_trans (by omega) (Nat.le_trans g2 (Nat.le_add_left _ _))
    · have hhi2 : 2 ≤ hi := by clear * - hlo1 hlohi hhi1; omega
      rcases hu0 with hu0' | hsat0
      · rcases hu1 with hu1' | hsat1
        · rcases hu2 with hu2' | hsat2
          · rcases min2_cases (2 * s0) c0 with e0 | e0 <;>
              rcases min2_cases (2 * s1) c1 with e1 | e1 <;>
              rcases min2_cases (2 * s2) c2 with e2 | e2 <;>
              rw [e0, e1, e2]
            all_goals (clear * - hlo1 hlohi hhi hhi2 hs hc hc0 hc1 hc2 hb0 hb1 hb2 hu0' hu1' hu2'; omega)
          · have h := co_empty_stageB_sat hlo1 hlohi hhi hhi2 (by omega) (by omega) hb2 hb0 hb1 hsat2
            omega
        · have h := co_empty_stageB_sat hlo1 hlohi hhi hhi2 (by omega) (by omega) hb1 hb2 hb0 hsat1
          omega
      · exact co_empty_stageB_sat hlo1 hlohi hhi hhi2 hs hc hb0 hb1 hb2 hsat0

private lemma co_empty_stageC {M lo hi s0 s1 s2 c0 c1 c2 : ℕ}
    (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ M - 2)
    (hs : s0 + s1 + s2 = M - 1) (hc : c0 + c1 + c2 = 2 * (lo + hi))
    (hc0 : c0 ≤ lo + hi) (hc1 : c1 ≤ lo + hi) (hc2 : c2 ≤ lo + hi)
    (h0 : c0 ≤ s0 + 1) (h1 : c1 ≤ s1 + 1) (h2 : c2 ≤ s2 + 1) :
    hi ≤ min s0 c0 + min s1 c1 + min s2 c2 ∧
    lo ≤ min s0 (c0 / 2) + min s1 (c1 / 2) + min s2 (c2 / 2) ∧
    lo + hi ≤ min (2 * s0) c0 + min (2 * s1) c1 + min (2 * s2) c2 := by
  have _ := hhi
  refine ⟨?_, ?_, ?_⟩
  · rcases min2_cases s0 c0 with e0 | e0 <;>
      rcases min2_cases s1 c1 with e1 | e1 <;>
      rcases min2_cases s2 c2 with e2 | e2 <;>
      rw [e0, e1, e2]
    all_goals (clear * - hlo1 hlohi hhi hs hc hc0 hc1 hc2 h0 h1 h2; omega)
  · have hq0 : c0 ≤ 2 * (c0 / 2) + 1 := by omega
    have hq1 : c1 ≤ 2 * (c1 / 2) + 1 := by omega
    have hq2 : c2 ≤ 2 * (c2 / 2) + 1 := by omega
    generalize c0 / 2 = q0 at hq0 ⊢
    generalize c1 / 2 = q1 at hq1 ⊢
    generalize c2 / 2 = q2 at hq2 ⊢
    rcases min2_cases s0 q0 with e0 | e0 <;>
      rcases min2_cases s1 q1 with e1 | e1 <;>
      rcases min2_cases s2 q2 with e2 | e2 <;>
      rw [e0, e1, e2]
    all_goals (clear * - hlo1 hlohi hhi hs hc hc0 hc1 hc2 h0 h1 h2 hq0 hq1 hq2; omega)
  · rcases min2_cases (2 * s0) c0 with e0 | e0 <;>
      rcases min2_cases (2 * s1) c1 with e1 | e1 <;>
      rcases min2_cases (2 * s2) c2 with e2 | e2 <;>
      rw [e0, e1, e2]
    all_goals (clear * - hlo1 hlohi hhi hs hc hc0 hc1 hc2 h0 h1 h2; omega)

private lemma co_empty_stage_l {M lo1 lo2 lo3 t1 t2 t3 u1p u2p u3p : ℕ}
    (hlo_sum : lo1 + lo2 + lo3 ≤ M + 2)
    (ht_ge : lo1 ≤ t1 ∧ lo2 ≤ t2 ∧ lo3 ≤ t3)
    (hu_ge : t1 ≤ u1p ∧ t2 ≤ u2p ∧ t3 ≤ u3p) :
    ∃ l1 l2 l3 : ℕ,
      lo1 ≤ l1 ∧ lo2 ≤ l2 ∧ lo3 ≤ l3 ∧ l1 + l2 + l3 = M + 2 ∧
      (M + 2 ≤ t1 + t2 + t3 → l1 ≤ t1 ∧ l2 ≤ t2 ∧ l3 ≤ t3) ∧
      (¬ M + 2 ≤ t1 + t2 + t3 → M + 2 ≤ u1p + u2p + u3p →
        t1 ≤ l1 ∧ l1 ≤ u1p ∧ t2 ≤ l2 ∧ l2 ≤ u2p ∧ t3 ≤ l3 ∧ l3 ≤ u3p) ∧
      (¬ M + 2 ≤ t1 + t2 + t3 → ¬ M + 2 ≤ u1p + u2p + u3p →
        u1p ≤ l1 ∧ u2p ≤ l2 ∧ u3p ≤ l3) := by
  obtain ⟨rem0, hrem0⟩ : ∃ x, x = M + 2 - (lo1 + lo2 + lo3) := ⟨_, rfl⟩
  obtain ⟨a3, ha3'⟩ : ∃ x, x = min rem0 (t3 - lo3) := ⟨_, rfl⟩
  obtain ⟨a1, ha1'⟩ : ∃ x, x = min (rem0 - a3) (t1 - lo1) := ⟨_, rfl⟩
  obtain ⟨a2, ha2'⟩ : ∃ x, x = min (rem0 - a3 - a1) (t2 - lo2) := ⟨_, rfl⟩
  obtain ⟨rem1, hrem1⟩ : ∃ x, x = rem0 - a3 - a1 - a2 := ⟨_, rfl⟩
  obtain ⟨b3, hb3'⟩ : ∃ x, x = min rem1 (u3p - (lo3 + a3)) := ⟨_, rfl⟩
  obtain ⟨b1', hb1'⟩ : ∃ x, x = min (rem1 - b3) (u1p - (lo1 + a1)) := ⟨_, rfl⟩
  obtain ⟨b2, hb2'⟩ : ∃ x, x = min (rem1 - b3 - b1') (u2p - (lo2 + a2)) := ⟨_, rfl⟩
  obtain ⟨rem2, hrem2⟩ : ∃ x, x = rem1 - b3 - b1' - b2 := ⟨_, rfl⟩
  have ha_eq : a3 ≤ t3 - lo3 ∧ a1 ≤ t1 - lo1 ∧ a2 ≤ t2 - lo2 ∧ a3 + a1 + a2 + rem1 = rem0 := by
    clear * - ha3' ha1' ha2' hrem1; omega
  have ha_disj : rem1 = 0 ∨ (a3 = t3 - lo3 ∧ a1 = t1 - lo1 ∧ a2 = t2 - lo2) := by
    clear * - ha3' ha1' ha2' hrem1; omega
  have hb_eq : b3 ≤ u3p - (lo3 + a3) ∧ b1' ≤ u1p - (lo1 + a1) ∧ b2 ≤ u2p - (lo2 + a2) ∧
      b3 + b1' + b2 + rem2 = rem1 := by
    clear * - hb3' hb1' hb2' hrem2; omega
  have hb_disj : rem2 = 0 ∨
      (b3 = u3p - (lo3 + a3) ∧ b1' = u1p - (lo1 + a1) ∧ b2 = u2p - (lo2 + a2)) := by
    clear * - hb3' hb1' hb2' hrem2; omega
  refine ⟨lo1 + a1 + b1', lo2 + a2 + b2, lo3 + a3 + b3 + rem2,
    by clear * -; omega, by clear * -; omega, by clear * -; omega,
    by clear * - hlo_sum hrem0 ha_eq hb_eq; omega, ?_, ?_, ?_⟩
  · intro hstA
    have hr1 : rem1 = 0 := by clear * - hstA hlo_sum ht_ge hrem0 ha_eq ha_disj; omega
    clear * - hr1 ht_ge ha_eq hb_eq; omega
  · intro hstA hstB
    have hr1 : a3 = t3 - lo3 ∧ a1 = t1 - lo1 ∧ a2 = t2 - lo2 := by
      clear * - hstA hlo_sum ht_ge hrem0 ha_eq ha_disj; omega
    have hr2 : rem2 = 0 := by
      clear * - hstB hlo_sum ht_ge hu_ge hrem0 ha_eq hr1 hb_eq hb_disj; omega
    clear * - hr1 hr2 ht_ge hu_ge hb_eq; omega
  · intro hstA hstB
    have hr1 : a3 = t3 - lo3 ∧ a1 = t1 - lo1 ∧ a2 = t2 - lo2 := by
      clear * - hstA hlo_sum ht_ge hrem0 ha_eq ha_disj; omega
    have hr2 : b3 = u3p - (lo3 + a3) ∧ b1' = u1p - (lo1 + a1) ∧ b2 = u2p - (lo2 + a2) := by
      clear * - hstB hlo_sum ht_ge hu_ge hrem0 ha_eq hr1 hb_eq hb_disj; omega
    clear * - hr1 hr2 ht_ge hu_ge; omega

private lemma co_empty_stage_dispatch
    {M p q t lo hi lo1 lo2 lo3 t1 t2 t3 u1p u2p u3p l1 l2 l3 s0 s1 s2 c0 c1' c2 : ℕ}
    (hM4 : 4 ≤ M) (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ M - 2)
    (ht1 : t1 = max lo1 ((t + p - M + 2) / 3))
    (ht2 : t2 = max lo2 ((p + q - M + 2) / 3))
    (ht3 : t3 = max lo3 ((q + t - M + 2) / 3))
    (hu1p : u1p = max t1 ((t + p - M + 1) / 2))
    (hu2p : u2p = max t2 ((p + q - M + 1) / 2))
    (hu3p : u3p = max t3 ((q + t - M + 1) / 2))
    (hl_basic : 1 ≤ l1 ∧ 1 ≤ l2 ∧ 1 ≤ l3 ∧ M = l1 + l2 + l3 - 2 ∧
      lo1 ≤ l1 ∧ lo2 ≤ l2 ∧ lo3 ≤ l3)
    (hs0 : s0 = l1 - 1) (hs1' : s1 = l2 - 1) (hs2 : s2 = l3 - 1)
    (hsc_lin : s0 + s1 + s2 = M - 1 ∧ c0 + c1' + c2 = 2 * (lo + hi) ∧
      c0 = t + p - M - l1 ∧ c1' = p + q - M - l2 ∧ c2 = q + t - M - l3 ∧
      c0 ≤ lo + hi ∧ c1' ≤ lo + hi ∧ c2 ≤ lo + hi)
    (hsat1 : l1 = lo1 → s0 = 0 ∨ c0 = lo + hi)
    (hsat2 : l2 = lo2 → s1 = 0 ∨ c1' = lo + hi)
    (hsat3 : l3 = lo3 → s2 = 0 ∨ c2 = lo + hi)
    (hstA_fn : M + 2 ≤ t1 + t2 + t3 → l1 ≤ t1 ∧ l2 ≤ t2 ∧ l3 ≤ t3)
    (hstB_fn : ¬ M + 2 ≤ t1 + t2 + t3 → M + 2 ≤ u1p + u2p + u3p →
      t1 ≤ l1 ∧ l1 ≤ u1p ∧ t2 ≤ l2 ∧ l2 ≤ u2p ∧ t3 ≤ l3 ∧ l3 ≤ u3p)
    (hstC_fn : ¬ M + 2 ≤ t1 + t2 + t3 → ¬ M + 2 ≤ u1p + u2p + u3p →
      u1p ≤ l1 ∧ u2p ≤ l2 ∧ u3p ≤ l3) :
    hi ≤ min s0 c0 + min s1 c1' + min s2 c2 ∧
    lo ≤ min s0 (c0 / 2) + min s1 (c1' / 2) + min s2 (c2 / 2) ∧
    lo + hi ≤ min (2 * s0) c0 + min (2 * s1) c1' + min (2 * s2) c2 := by
  by_cases hstA : M + 2 ≤ t1 + t2 + t3
  · have hle := hstA_fn hstA
    exact co_empty_stageA hlo1 hlohi hhi hsc_lin.1
      (by clear * - hle ht1 hsc_lin hsat1 hs0 hl_basic; omega)
      (by clear * - hle ht2 hsc_lin hsat2 hs1' hl_basic; omega)
      (by clear * - hle ht3 hsc_lin hsat3 hs2 hl_basic; omega)
  · by_cases hstB : M + 2 ≤ u1p + u2p + u3p
    · have hmid := hstB_fn hstA hstB
      exact co_empty_stageB hM4 hlo1 hlohi hhi hsc_lin.1 hsc_lin.2.1
        hsc_lin.2.2.2.2.2.1 hsc_lin.2.2.2.2.2.2.1 hsc_lin.2.2.2.2.2.2.2
        (by clear * - hmid ht1 hsc_lin hs0 hl_basic; omega)
        (by clear * - hmid ht2 hsc_lin hs1' hl_basic; omega)
        (by clear * - hmid ht3 hsc_lin hs2 hl_basic; omega)
        (by clear * - hmid ht1 hu1p hsc_lin hsat1 hs0 hl_basic; omega)
        (by clear * - hmid ht2 hu2p hsc_lin hsat2 hs1' hl_basic; omega)
        (by clear * - hmid ht3 hu3p hsc_lin hsat3 hs2 hl_basic; omega)
    · have hge := hstC_fn hstA hstB
      exact co_empty_stageC hlo1 hlohi hhi hsc_lin.1 hsc_lin.2.1
        hsc_lin.2.2.2.2.2.1 hsc_lin.2.2.2.2.2.2.1 hsc_lin.2.2.2.2.2.2.2
        (by clear * - hge hu1p hsc_lin hs0 hl_basic; omega)
        (by clear * - hge hu2p hsc_lin hs1' hl_basic; omega)
        (by clear * - hge hu3p hsc_lin hs2 hl_basic; omega)

private lemma co_empty_choose_l {M p q t lo hi : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (_hq3 : 3 ≤ q) (hqt : q ≤ t)
    (heuler : p + q + t = 2 * M + (lo + hi) + 1) (hpq_M : M + 2 ≤ p + q)
    (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ M - 2) :
    ∃ l1 l2 l3 : ℕ,
      1 ≤ l1 ∧ 1 ≤ l2 ∧ 1 ≤ l3 ∧ M = l1 + l2 + l3 - 2 ∧
      l1 + l3 - 1 ≤ t ∧ l1 + l2 - 1 ≤ p ∧ l2 + l3 - 1 ≤ q ∧
      (let s0 := l1 - 1; let s1 := l2 - 1; let s2 := l3 - 1
       let c0 := (t - (l1 + l3 - 1)) + (p - (l1 + l2 - 1))
       let c1' := (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1))
       let c2 := (q - (l2 + l3 - 1)) + (t - (l1 + l3 - 1))
       hi ≤ min s0 c0 + min s1 c1' + min s2 c2 ∧
       lo ≤ min s0 (c0 / 2) + min s1 (c1' / 2) + min s2 (c2 / 2) ∧
       lo + hi ≤ min (2 * s0) c0 + min (2 * s1) c1' + min (2 * s2) c2) := by
  obtain ⟨lo1, hlo1'⟩ : ∃ x, x = max 1 (M + 1 - q) := ⟨_, rfl⟩
  obtain ⟨lo2, hlo2'⟩ : ∃ x, x = max 1 (M + 1 - t) := ⟨_, rfl⟩
  obtain ⟨lo3, hlo3'⟩ : ∃ x, x = max 1 (M + 1 - p) := ⟨_, rfl⟩
  have hlo_ge : 1 ≤ lo1 ∧ 1 ≤ lo2 ∧ 1 ≤ lo3 := by clear * - hlo1' hlo2' hlo3'; omega
  have hlo_sum : lo1 + lo2 + lo3 ≤ M + 2 := by
    clear * - hlo1' hlo2' hlo3' hp2 hpq hqt hM4 heuler hpq_M hlo1 hlohi; omega
  obtain ⟨t1, ht1⟩ : ∃ x, x = max lo1 ((t + p - M + 2) / 3) := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ x, x = max lo2 ((p + q - M + 2) / 3) := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ x, x = max lo3 ((q + t - M + 2) / 3) := ⟨_, rfl⟩
  obtain ⟨u1p, hu1p⟩ : ∃ x, x = max t1 ((t + p - M + 1) / 2) := ⟨_, rfl⟩
  obtain ⟨u2p, hu2p⟩ : ∃ x, x = max t2 ((p + q - M + 1) / 2) := ⟨_, rfl⟩
  obtain ⟨u3p, hu3p⟩ : ∃ x, x = max t3 ((q + t - M + 1) / 2) := ⟨_, rfl⟩
  have ht_ge : lo1 ≤ t1 ∧ lo2 ≤ t2 ∧ lo3 ≤ t3 := by clear * - ht1 ht2 ht3; omega
  have hu_ge : t1 ≤ u1p ∧ t2 ≤ u2p ∧ t3 ≤ u3p := by clear * - hu1p hu2p hu3p; omega
  rcases co_empty_stage_l hlo_sum ht_ge hu_ge with
    ⟨l1, l2, l3, hlo1_l, hlo2_l, hlo3_l, hl_sum, hstA_fn, hstB_fn, hstC_fn⟩
  have hl_basic : 1 ≤ l1 ∧ 1 ≤ l2 ∧ 1 ≤ l3 ∧ M = l1 + l2 + l3 - 2 ∧
      lo1 ≤ l1 ∧ lo2 ≤ l2 ∧ lo3 ≤ l3 := by
    clear * - hM4 hlo_ge hlo1_l hlo2_l hlo3_l hl_sum; omega
  have hF_ok : l1 + l3 - 1 ≤ t ∧ l1 + l2 - 1 ≤ p ∧ l2 + l3 - 1 ≤ q := by
    clear * - hl_basic hlo1' hlo2' hlo3'; omega
  obtain ⟨s0, hs0⟩ : ∃ x, x = l1 - 1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1'⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = l3 - 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ x, x = m0 + m1 := ⟨_, rfl⟩
  obtain ⟨c1', hc1'⟩ : ∃ x, x = m1 + m2 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ x, x = m2 + m0 := ⟨_, rfl⟩
  have hs_sum : s0 + s1 + s2 = M - 1 := by clear * - hM4 hl_basic hs0 hs1' hs2; omega
  have hm_id : m0 + l1 + l3 = t + 1 ∧ m1 + l1 + l2 = p + 1 ∧ m2 + l2 + l3 = q + 1 := by
    clear * - hl_basic hF_ok hm0 hm1 hm2; omega
  have hc_id : c0 + c1' + c2 = 2 * (lo + hi) ∧
      c0 = t + p - M - l1 ∧ c1' = p + q - M - l2 ∧ c2 = q + t - M - l3 := by
    clear * - hM4 hl_basic heuler hm_id hc0 hc1' hc2; omega
  have hc_le : c0 ≤ lo + hi ∧ c1' ≤ lo + hi ∧ c2 ≤ lo + hi := by
    clear * - hM4 hl_basic heuler hm_id hc0 hc1' hc2; omega
  have hsc_lin : s0 + s1 + s2 = M - 1 ∧ c0 + c1' + c2 = 2 * (lo + hi) ∧
      c0 = t + p - M - l1 ∧ c1' = p + q - M - l2 ∧ c2 = q + t - M - l3 ∧
      c0 ≤ lo + hi ∧ c1' ≤ lo + hi ∧ c2 ≤ lo + hi :=
    ⟨hs_sum, hc_id.1, hc_id.2.1, hc_id.2.2.1, hc_id.2.2.2, hc_le.1, hc_le.2.1, hc_le.2.2⟩
  have hsat1 : l1 = lo1 → s0 = 0 ∨ c0 = lo + hi := by
    intro h; clear * - h hlo1' hsc_lin hs0 hM4 hl_basic heuler; omega
  have hsat2 : l2 = lo2 → s1 = 0 ∨ c1' = lo + hi := by
    intro h; clear * - h hlo2' hsc_lin hs1' hM4 hl_basic heuler; omega
  have hsat3 : l3 = lo3 → s2 = 0 ∨ c2 = lo + hi := by
    intro h; clear * - h hlo3' hsc_lin hs2 hM4 hl_basic heuler; omega
  refine ⟨l1, l2, l3, hl_basic.1, hl_basic.2.1, hl_basic.2.2.1, hl_basic.2.2.2.1,
    hF_ok.1, hF_ok.2.1, hF_ok.2.2, ?_⟩
  change hi ≤ min (l1 - 1) ((t - (l1 + l3 - 1)) + (p - (l1 + l2 - 1))) +
        min (l2 - 1) ((p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1))) +
        min (l3 - 1) ((q - (l2 + l3 - 1)) + (t - (l1 + l3 - 1))) ∧ _
  rw [← hs0, ← hs1', ← hs2, ← hm0, ← hm1, ← hm2, ← hc0, ← hc1', ← hc2]
  exact co_empty_stage_dispatch hM4 hlo1 hlohi hhi ht1 ht2 ht3 hu1p hu2p hu3p hl_basic
    hs0 hs1' hs2 hsc_lin hsat1 hsat2 hsat3 hstA_fn hstB_fn hstC_fn

private lemma h2r1_h1_s3_pillar123_co_empty {d p q t s M a₃ c₃ b₁ c₁ : ℕ} {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hdA : p + q + t + s = d)
    (hM3 : 3 ≤ M) (ha3_ge2 : 2 ≤ a₃) (ha3_le : a₃ ≤ M) (hc3_ge2 : 2 ≤ c₃) (hc3_le : c₃ ≤ M)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (M - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (M - c₃) 2 + Multiset.replicate c₁ 1)
    (hdB : 2 * M + a₃ + b₁ = d) (hdC : 2 * M + c₃ + c₁ = d)
    (heuler_f : p + q + t = 2 * M + b₁ + c₁ + 1)
    (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    (hne_euc : ¬ (M = 3 ∧ t = 3 ∧ b₁ = 1 ∧ c₁ = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := ha3_ge2; have _ := hc3_ge2
  have ha3_eq : a₃ - 1 = c₁ + s := by clear * - hdA hdB heuler_f ha3_ge2; omega
  have hc3_eq : c₃ - 1 = b₁ + s := by clear * - hdA hdC heuler_f hc3_ge2; omega
  by_cases hM3_eq : M = 3
  · have h3 : p = 2 ∧ q = 3 ∧ t = 4 ∧ b₁ = 1 ∧ c₁ = 1 ∧ s = 1 ∧ a₃ = 3 ∧ c₃ = 3 := by
      clear * - hM3_eq hp2 hpq hq3 hqt hs1 ha3_le hc3_le hb1 hc1 heuler_f hne_euc ha3_eq hc3_eq
      omega
    exact thetaWB_pillar1_from_params (M := M) (l1 := 2) (l2 := 1) (l3 := 2)
      (x01 := 0) (x11 := 0) (x12 := 0) (x22 := 0) (x03 := 0) (x23 := 0)
      (sd0 := 1) (sd1 := 0) (sd2 := 0)
      (Pb0 := 0) (Pb1 := 0) (Pb2 := 1) (Pc0 := 0) (Pc1 := 0) (Pc2 := 1)
      (c3_0 := 0) (c3_1 := 0) (c3_2 := 0) (c2_0 := 0) (c2_1 := 0) (c2_2 := 0)
      ha_eq hb_eq hc_eq (by clear * -; omega) le_rfl (by clear * -; omega)
      (by clear * - hM3_eq; omega)
      (by clear * - hM3_eq h3; omega) (by clear * -; omega) (by clear * -; omega)
      (by clear * -; omega)
      (by clear * - h3; omega) (by clear * - h3; omega) (by clear * - h3; omega)
      (by clear * - h3; omega) (by clear * - h3; omega) (by clear * - h3; omega) hdA
  · have hM4 : 4 ≤ M := by clear * - hM3 hM3_eq; omega
    obtain ⟨lo, hlo⟩ : ∃ x, x = min b₁ c₁ := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ x, x = max b₁ c₁ := ⟨_, rfl⟩
    have hlohi_b : 1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ M - 2 ∧ lo + hi = b₁ + c₁ ∧ s + hi ≤ M - 1 := by
      clear * - hlo hhi hb1 hc1 hs1 ha3_le hc3_le ha3_eq hc3_eq; omega
    have hpq_M : M + 2 ≤ p + q := by clear * - hnot3A heuler_f hp2 hq3 hb1 hc1; omega
    rcases co_empty_choose_l hM4 hp2 hpq hq3 hqt (by clear * - heuler_f hlohi_b; omega) hpq_M
        hlohi_b.1 hlohi_b.2.1 hlohi_b.2.2.1 with
      ⟨l1, l2, l3, hl1, hl2, hl3, hM_eq, hF0, hF1, hF2, h3sums⟩
    obtain ⟨s0, hs0⟩ : ∃ x, x = l1 - 1 := ⟨_, rfl⟩
    obtain ⟨s1, hs1'⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ x, x = l3 - 1 := ⟨_, rfl⟩
    obtain ⟨m0, hm0⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
    obtain ⟨m1, hm1⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
    obtain ⟨m2, hm2⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
    obtain ⟨c0, hc0⟩ : ∃ x, x = m0 + m1 := ⟨_, rfl⟩
    obtain ⟨c1', hc1'⟩ : ∃ x, x = m1 + m2 := ⟨_, rfl⟩
    obtain ⟨c2, hc2⟩ : ∃ x, x = m2 + m0 := ⟨_, rfl⟩
    have h3sums' : hi ≤ min s0 c0 + min s1 c1' + min s2 c2 ∧
        lo ≤ min s0 (c0 / 2) + min s1 (c1' / 2) + min s2 (c2 / 2) ∧
        lo + hi ≤ min (2 * s0) c0 + min (2 * s1) c1' + min (2 * s2) c2 := by
      rw [hs0, hs1', hs2, hc0, hc1', hc2, hm0, hm1, hm2]; exact h3sums
    have hwid : ∀ s' c' : ℕ,
        min (min (min s' c') (min s' c')) (c' / 2) = min s' (c' / 2) ∧
        min (min s' c' + min s' (c' / 2)) c' = min (2 * s') c' := by
      intro s' c'; clear * -; omega
    rcases subset_aligned_box (B := c₁) (C := b₁)
      (cb0 := min s0 c0) (cb1 := min s1 c1') (cb2 := min s2 c2)
      (cc0 := min s0 c0) (cc1 := min s1 c1') (cc2 := min s2 c2)
      (cap0 := c0) (cap1 := c1') (cap2 := c2)
      ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _⟩
      ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _⟩
      (fun hbc => by
        rw [(hwid s0 c0).1, (hwid s1 c1').1, (hwid s2 c2).1,
          (hwid s0 c0).2, (hwid s1 c1').2, (hwid s2 c2).2]
        clear * - hbc hlo hhi h3sums'; omega)
      (fun hcb => by
        rw [(hwid s0 c0).1, (hwid s1 c1').1, (hwid s2 c2).1,
          (hwid s0 c0).2, (hwid s1 c1').2, (hwid s2 c2).2]
        clear * - hcb hlo hhi h3sums'; omega) with
      ⟨Pb0, Pb1, Pb2, Pc0, Pc1, Pc2, hPb_s, hPc_s, hPb0, hPb1, hPb2, hPc0, hPc1, hPc2,
        hcap0, hcap1, hcap2, hmax_eq⟩
    have hPb_le : Pb0 ≤ s0 ∧ Pb0 ≤ c0 ∧ Pb1 ≤ s1 ∧ Pb1 ≤ c1' ∧ Pb2 ≤ s2 ∧ Pb2 ≤ c2 := by
      clear * - hPb0 hPb1 hPb2; omega
    have hPc_le : Pc0 ≤ s0 ∧ Pc0 ≤ c0 ∧ Pc1 ≤ s1 ∧ Pc1 ≤ c1' ∧ Pc2 ≤ s2 ∧ Pc2 ≤ c2 := by
      clear * - hPc0 hPc1 hPc2; omega
    obtain ⟨mp0, hmp0⟩ : ∃ x, x = max Pb0 Pc0 := ⟨_, rfl⟩
    obtain ⟨mp1, hmp1⟩ : ∃ x, x = max Pb1 Pc1 := ⟨_, rfl⟩
    obtain ⟨mp2, hmp2⟩ : ∃ x, x = max Pb2 Pc2 := ⟨_, rfl⟩
    have hmp_b : mp0 ≤ s0 ∧ mp1 ≤ s1 ∧ mp2 ≤ s2 ∧ s + (mp0 + mp1 + mp2) ≤ s0 + s1 + s2 := by
      have hmx : mp0 + mp1 + mp2 = hi := by rw [hmp0, hmp1, hmp2, hmax_eq, hhi, max_comm]
      have hs_s : s0 + s1 + s2 = M - 1 := by clear * - hM4 hl1 hl2 hl3 hM_eq hs0 hs1' hs2; omega
      exact ⟨by rw [hmp0]; exact max_le hPb_le.1 hPc_le.1,
        by rw [hmp1]; exact max_le hPb_le.2.2.1 hPc_le.2.2.1,
        by rw [hmp2]; exact max_le hPb_le.2.2.2.2.1 hPc_le.2.2.2.2.1,
        by clear * - hmx hs_s hlohi_b; omega⟩
    obtain ⟨sd0, hsd0⟩ : ∃ x, x = min s (s0 - mp0) := ⟨_, rfl⟩
    obtain ⟨sd1, hsd1⟩ : ∃ x, x = min (s - sd0) (s1 - mp1) := ⟨_, rfl⟩
    obtain ⟨sd2, hsd2⟩ : ∃ x, x = s - sd0 - sd1 := ⟨_, rfl⟩
    have hsd_ok : sd0 ≤ s0 - mp0 ∧ sd1 ≤ s1 - mp1 ∧ sd2 ≤ s2 - mp2 ∧ sd0 + sd1 + sd2 = s := by
      clear * - hsd0 hsd1 hsd2 hmp_b; omega
    exact thetaWB_pillar1_from_params (M := M) (l1 := l1) (l2 := l2) (l3 := l3)
      (x01 := 0) (x11 := 0) (x12 := 0) (x22 := 0) (x03 := 0) (x23 := 0)
      (sd0 := sd0) (sd1 := sd1) (sd2 := sd2)
      (Pb0 := Pb0) (Pb1 := Pb1) (Pb2 := Pb2) (Pc0 := Pc0) (Pc1 := Pc1) (Pc2 := Pc2)
      (c3_0 := 0) (c3_1 := 0) (c3_2 := 0) (c2_0 := 0) (c2_1 := 0) (c2_2 := 0)
      ha_eq hb_eq hc_eq hl1 hl2 hl3 hM_eq
      (by clear * - ha3_eq hc3_eq hPb_s hPc_s hsd_ok ha3_ge2 hc3_ge2; omega)
      (by clear * - hs0 hsd_ok hmp0 hmp_b; omega)
      (by clear * - hs1' hsd_ok hmp1 hmp_b; omega)
      (by clear * - hs2 hsd_ok hmp2 hmp_b; omega)
      (by clear * - hF0; omega) (by clear * - hF1; omega) (by clear * - hF2; omega)
      (by clear * - hPb_s; omega)
      (by clear * - hPc_s hF0 hF1 hF2 heuler_f hl1 hl2 hl3 hM_eq; omega)
      (by
        dsimp only
        simp only [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]
        rw [← hm0, ← hm1, ← hm2]
        refine ⟨by clear * -; omega, by clear * -; omega, by clear * -; omega,
          by rw [← hc0]; exact hPc_le.2.1, by rw [← hc1']; exact hPc_le.2.2.2.1,
          by rw [← hc2]; exact hPc_le.2.2.2.2.2,
          by rw [← hc0]; exact hcap0, by rw [← hc1']; exact hcap1, by rw [← hc2]; exact hcap2⟩)
      hdA

private lemma pillar1_one_hi2_core {M p q t lo1 lo2 lo3 hi2 l2 tot13 l1 l3 : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t)
    (hsum : 2 * M + 1 ≤ p + q + t) (hpq_M : M + 2 ≤ p + q)
    (hlo1 : lo1 = max 1 (M + 1 - q)) (hlo2 : lo2 = max 1 (M + 1 - t))
    (hlo3 : lo3 = max 1 (M + 1 - p))
    (hl2 : l2 = max lo2 (min (M + 2 - lo1 - lo3) (min hi2 ((M + 2) / 3))))
    (htot : tot13 = M + 2 - l2)
    (hl1 : l1 = max lo1 (min (tot13 - lo3) (tot13 / 2)))
    (hl3 : l3 = tot13 - l1) :
    1 ≤ l1 ∧ 1 ≤ l2 ∧ 1 ≤ l3 ∧ l1 + l2 + l3 = M + 2 ∧
    lo1 ≤ l1 ∧ lo2 ≤ l2 ∧ lo3 ≤ l3 ∧
    (l1 = lo1 ∨ l1 ≤ l3) ∧ (l3 = lo3 ∨ l3 ≤ l1 + 1) ∧
    (l2 = lo2 ∨ l2 ≤ hi2) ∧ (l2 = lo2 ∨ l2 ≤ (M + 2) / 3) ∧
    (hi2 ≤ l2 ∨ (M + 2) / 3 ≤ l2 ∨ lo1 + l2 + lo3 = M + 2) := by
  have hlo1b : 1 ≤ lo1 ∧ M + 1 - q ≤ lo1 ∧ (lo1 = 1 ∨ lo1 = M + 1 - q) := by clear * - hlo1; omega
  have hlo2b : 1 ≤ lo2 ∧ M + 1 - t ≤ lo2 ∧ (lo2 = 1 ∨ lo2 = M + 1 - t) := by clear * - hlo2; omega
  have hlo3b : 1 ≤ lo3 ∧ M + 1 - p ≤ lo3 ∧ (lo3 = 1 ∨ lo3 = M + 1 - p) := by clear * - hlo3; omega
  have hlo_sum : lo1 + lo2 + lo3 ≤ M + 2 := by
    rcases hlo1b.2.2 with e1 | e1 <;> rcases hlo2b.2.2 with e2 | e2 <;> rcases hlo3b.2.2 with e3 | e3 <;>
      (clear * - e1 e2 e3 hp2 hpq hqt hM4 hsum hpq_M; omega)
  have ⟨cap2, hcap2⟩ : ∃ x, x = min hi2 ((M + 2) / 3) := ⟨_, rfl⟩
  have hcap2_b : cap2 ≤ hi2 ∧ cap2 ≤ (M + 2) / 3 ∧ (cap2 = hi2 ∨ cap2 = (M + 2) / 3) := by
    clear * - hcap2; omega
  have ⟨cap2', hcap2'⟩ : ∃ x, x = min (M + 2 - lo1 - lo3) cap2 := ⟨_, rfl⟩
  have hcap2'_b : cap2' ≤ M + 2 - lo1 - lo3 ∧ cap2' ≤ cap2 ∧
      (cap2' = M + 2 - lo1 - lo3 ∨ cap2' = cap2) := by clear * - hcap2'; omega
  have hl2_e : l2 = max lo2 cap2' := by rw [hl2, hcap2', hcap2]
  have hl2_0 : lo2 ≤ l2 ∧ cap2' ≤ l2 ∧ (l2 = lo2 ∨ l2 = cap2') := by clear * - hl2_e; omega
  have hl2_sum : lo1 + l2 + lo3 ≤ M + 2 := by
    rcases hl2_0.2.2 with e | e <;> (clear * - e hlo_sum hcap2'_b; omega)
  have hl2_hi : l2 = lo2 ∨ l2 ≤ hi2 := by
    rcases hl2_0.2.2 with e | e
    · exact Or.inl e
    · exact Or.inr (by clear * - e hcap2'_b hcap2_b; omega)
  have hl2_m : l2 = lo2 ∨ l2 ≤ (M + 2) / 3 := by
    rcases hl2_0.2.2 with e | e
    · exact Or.inl e
    · exact Or.inr (by clear * - e hcap2'_b hcap2_b; omega)
  have hl2_tri : hi2 ≤ l2 ∨ (M + 2) / 3 ≤ l2 ∨ lo1 + l2 + lo3 = M + 2 := by
    rcases hcap2'_b.2.2 with e' | e'
    · right; right; clear * - hl2_0 e' hlo_sum hcap2'_b; omega
    · rcases hcap2_b.2.2 with e | e
      · left; clear * - hl2_0 e' e; omega
      · right; left; clear * - hl2_0 e' e; omega
  have ⟨m13, hm13⟩ : ∃ x, x = min (tot13 - lo3) (tot13 / 2) := ⟨_, rfl⟩
  have hm13_1 : m13 ≤ tot13 - lo3 := by clear * - hm13; omega
  have hm13_2 : m13 ≤ tot13 / 2 := by clear * - hm13; omega
  have hm13_d : m13 = tot13 - lo3 ∨ m13 = tot13 / 2 := by clear * - hm13; omega
  have hl1_e : l1 = max lo1 m13 := by rw [hl1, hm13]
  have hl1_1 : lo1 ≤ l1 := by clear * - hl1_e; omega
  have hl1_2 : m13 ≤ l1 := by clear * - hl1_e; omega
  have hl1_d : l1 = lo1 ∨ l1 = m13 := by clear * - hl1_e; omega
  have h1lo1 : 1 ≤ lo1 := hlo1b.1
  have h1lo2 : 1 ≤ lo2 := hlo2b.1
  have h1lo3 : 1 ≤ lo3 := hlo3b.1
  have hl2_ge : lo2 ≤ l2 := hl2_0.1
  refine ⟨by clear * - hl1_1 h1lo1; omega, by clear * - hl2_ge h1lo2; omega, ?_, ?_,
    hl1_1, hl2_ge, ?_, ?_, ?_, hl2_hi, hl2_m, hl2_tri⟩
  · rcases hl1_d with e | e <;> (clear * - e h1lo1 h1lo3 hl2_sum htot hm13_1 hl3; omega)
  · rcases hl1_d with e | e <;> (clear * - e h1lo1 h1lo3 hl2_sum htot hm13_1 hl3; omega)
  · rcases hl1_d with e | e <;> (clear * - e h1lo1 h1lo3 hl2_sum htot hm13_1 hl3; omega)
  · rcases hl1_d with e | e
    · left; exact e
    · right; clear * - e hm13_2 hl3; omega
  · rcases hm13_d with e | e
    · left; rcases hl1_d with e' | e' <;> (clear * - e e' hl1_2 h1lo3 hl2_sum htot hl3; omega)
    · right; clear * - hl1_2 e hl3; omega

private lemma pillar1_one_hi2_l3_gt {M p q t lo1 lo2 lo3 l1 l2 l3 : ℕ}
    (hM4 : 4 ≤ M) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (hsuml : l1 + l2 + l3 = M + 2)
    (hF : l1 + l3 - 1 ≤ t ∧ l1 + l2 - 1 ≤ p ∧ l2 + l3 - 1 ≤ q)
    (hlo1b : 1 ≤ lo1 ∧ M + 1 - q ≤ lo1 ∧ (lo1 = 1 ∨ lo1 = M + 1 - q))
    (hlo2b : 1 ≤ lo2 ∧ M + 1 - t ≤ lo2 ∧ (lo2 = 1 ∨ lo2 = M + 1 - t))
    (hlo3 : lo3 = max 1 (M + 1 - p))
    (hlo3b : 1 ≤ lo3 ∧ M + 1 - p ≤ lo3 ∧ (lo3 = 1 ∨ lo3 = M + 1 - p))
    (h13a : l1 = lo1 ∨ l1 ≤ l3) (hl2m : l2 = lo2 ∨ l2 ≤ (M + 2) / 3)
    (hm1 : 1 ≤ p - (l1 + l2 - 1)) : max 1 (M + 1 - p) < l3 := by
  rw [← hlo3]
  rcases hlo3b.2.2 with e3 | e3
  · have hl2_le_m : l2 ≤ (M + 2) / 3 ∨ t = l1 + l3 - 1 := by
      rcases hl2m with hlo | hm
      · rcases hlo2b.2.2 with e2 | e2
        · left; clear * - hlo e2 hM4; omega
        · right; clear * - hlo e2 h1 h2 h3 hsuml hF; omega
      · left; exact hm
    have hl1_le : l1 ≤ l3 := by
      rcases h13a with h | h
      · rcases hlo1b.2.2 with e1 | e1
        · clear * - h e1 h3; omega
        · clear * - h e1 e3 hpq h1 h2 h3 hsuml hF hm1; omega
      · exact h
    rcases hl2_le_m with hm | ht'
    · clear * - e3 hl1_le hm hM4 hsuml; omega
    · clear * - e3 hl1_le ht' hM4 hq3 hqt h1 h2 h3 hsuml hF; omega
  · clear * - e3 h1 h2 h3 hsuml hF hm1; omega

private lemma pillar1_one_hi2_L3 {df M p q t lo1 lo3 hi2 l1 l2 l3 : ℕ}
    (hdf : df = 4 ∨ df = 5)
    (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (hsuml : l1 + l2 + l3 = M + 2)
    (hle1 : lo1 ≤ l1) (hle3 : lo3 ≤ l3)
    (hF : l1 + l3 - 1 ≤ t ∧ l1 + l2 - 1 ≤ p ∧ l2 + l3 - 1 ≤ q)
    (hlo1b : 1 ≤ lo1 ∧ M + 1 - q ≤ lo1 ∧ (lo1 = 1 ∨ lo1 = M + 1 - q))
    (hlo3b : 1 ≤ lo3 ∧ M + 1 - p ≤ lo3 ∧ (lo3 = 1 ∨ lo3 = M + 1 - p))
    (hhi2b : (p + q - M + (df - 1)) / df ≤ hi2)
    (hl2tri : hi2 ≤ l2 ∨ (M + 2) / 3 ≤ l2 ∨ lo1 + l2 + lo3 = M + 2) :
    (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) ≤ (df - 1) * (l2 - 1) + (df - 1) ∨
    ((l1 - 1 = 0 ∨ q - (l2 + l3 - 1) = 0) ∧ (l3 - 1 = 0 ∨ p - (l1 + l2 - 1) = 0)) ∨
    (l1 - 1) + (l3 - 1) ≤ 2 * (l2 - 1) + 2 := by
  rcases hl2tri with ha | hb | hc'
  · exact Or.inl (by rcases hdf with rfl | rfl <;> (clear * - ha hhi2b h1 h2 h3 hsuml hF; omega))
  · exact Or.inr (Or.inr (by clear * - hb h1 h2 h3 hsuml; omega))
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rcases hlo1b.2.2 with e1 | e1
      · left; clear * - hc' e1 h1 h2 h3 hle1 hle3 hsuml; omega
      · right; clear * - hc' e1 h1 h2 h3 hle1 hle3 hsuml hF; omega
    · rcases hlo3b.2.2 with e3 | e3
      · left; clear * - hc' e3 h1 h2 h3 hle1 hle3 hsuml; omega
      · right; clear * - hc' e3 h1 h2 h3 hle1 hle3 hsuml hF; omega

private lemma pillar1_one_hi2_L4 {df M p q t lo2 hi2 l1 l2 l3 : ℕ}
    (hdf : df = 4 ∨ df = 5)
    (h1 : 1 ≤ l1) (h2 : 1 ≤ l2) (h3 : 1 ≤ l3) (hsuml : l1 + l2 + l3 = M + 2)
    (hF : l1 + l3 - 1 ≤ t ∧ l1 + l2 - 1 ≤ p ∧ l2 + l3 - 1 ≤ q)
    (hlo2b : 1 ≤ lo2 ∧ M + 1 - t ≤ lo2 ∧ (lo2 = 1 ∨ lo2 = M + 1 - t))
    (hhi2b : hi2 = lo2 ∨ hi2 = (p + q - M + (df - 1)) / df)
    (hl2hi : l2 = lo2 ∨ l2 ≤ hi2) (hl2m : l2 = lo2 ∨ l2 ≤ (M + 2) / 3) :
    t - (l1 + l3 - 1) = 0 ∨ l2 - 1 = 0 ∨
    (2 * (l2 - 1) ≤ (l1 - 1) + (l3 - 1) ∧
     (df - 1) * (l2 - 1) ≤ (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1))) := by
  rcases hl2hi with hlo | hhi
  · rcases hlo2b.2.2 with e2 | e2
    · exact Or.inr (Or.inl (by clear * - hlo e2; omega))
    · exact Or.inl (by clear * - hlo e2 h1 h2 h3 hsuml hF; omega)
  · rcases hl2m with hlo | hm
    · rcases hlo2b.2.2 with e2 | e2
      · exact Or.inr (Or.inl (by clear * - hlo e2; omega))
      · exact Or.inl (by clear * - hlo e2 h1 h2 h3 hsuml hF; omega)
    · rcases hhi2b with e | e
      · rcases hlo2b.2.2 with e2 | e2
        · exact Or.inr (Or.inl (by clear * - hhi e e2 h2; omega))
        · exact Or.inl (by clear * - hhi e e2 h1 h2 h3 hsuml hF; omega)
      · exact Or.inr (Or.inr ⟨by clear * - hm h1 h2 h3 hsuml; omega,
          by rcases hdf with rfl | rfl <;> (clear * - hhi e h1 h2 h3 hsuml hF; omega)⟩)

private lemma pillar1_one_hi2_geom_gen {df M p q t : ℕ}
    (hdf : df = 4 ∨ df = 5)
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hsum : 2 * M + 1 ≤ p + q + t) (hpq_M : M + 2 ≤ p + q) :
    ∃ l1 l2 l3 : ℕ,
      1 ≤ l1 ∧ 1 ≤ l2 ∧ 1 ≤ l3 ∧ l1 + l2 + l3 = M + 2 ∧
      l1 + l3 - 1 ≤ t ∧ l1 + l2 - 1 ≤ p ∧ l2 + l3 - 1 ≤ q ∧
      ((p - (l1 + l2 - 1)) + (l1 - 1) ≤ (q - (l2 + l3 - 1)) + (l3 - 1) ∧
       (q - (l2 + l3 - 1)) + (l2 - 1) ≤ (t - (l1 + l3 - 1)) + (l1 - 1)) ∧
      ((l1 - 1 ≤ l3 - 1 ∨ q - (l2 + l3 - 1) = 0) ∧
       (l3 - 1 ≤ l1 - 1 + 1 ∨ p - (l1 + l2 - 1) = 0)) ∧
      ((p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) ≤ (df - 1) * (l2 - 1) + (df - 1) ∨
       ((l1 - 1 = 0 ∨ q - (l2 + l3 - 1) = 0) ∧ (l3 - 1 = 0 ∨ p - (l1 + l2 - 1) = 0)) ∨
       (l1 - 1) + (l3 - 1) ≤ 2 * (l2 - 1) + 2) ∧
      (t - (l1 + l3 - 1) = 0 ∨ l2 - 1 = 0 ∨
       (2 * (l2 - 1) ≤ (l1 - 1) + (l3 - 1) ∧
        (df - 1) * (l2 - 1) ≤ (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)))) ∧
      (1 ≤ p - (l1 + l2 - 1) → max 1 (M + 1 - p) < l3) := by
  have ⟨lo1, hlo1⟩ : ∃ x, x = max 1 (M + 1 - q) := ⟨_, rfl⟩
  have ⟨lo2, hlo2⟩ : ∃ x, x = max 1 (M + 1 - t) := ⟨_, rfl⟩
  have ⟨lo3, hlo3⟩ : ∃ x, x = max 1 (M + 1 - p) := ⟨_, rfl⟩
  have ⟨hi2, hhi2⟩ : ∃ x, x = max lo2 ((p + q - M + (df - 1)) / df) := ⟨_, rfl⟩
  have ⟨l2, hl2⟩ : ∃ x, x = max lo2 (min (M + 2 - lo1 - lo3) (min hi2 ((M + 2) / 3))) := ⟨_, rfl⟩
  have ⟨tot13, htot⟩ : ∃ x, x = M + 2 - l2 := ⟨_, rfl⟩
  have ⟨l1, hl1⟩ : ∃ x, x = max lo1 (min (tot13 - lo3) (tot13 / 2)) := ⟨_, rfl⟩
  have ⟨l3, hl3⟩ : ∃ x, x = tot13 - l1 := ⟨_, rfl⟩
  rcases pillar1_one_hi2_core hM4 hp2 hpq hqt hsum hpq_M hlo1 hlo2 hlo3 hl2 htot hl1 hl3 with
    ⟨h1, h2, h3, hsuml, hle1, hle2, hle3, h13a, h13b, hl2hi, hl2m, hl2tri⟩
  have hlo1b : 1 ≤ lo1 ∧ M + 1 - q ≤ lo1 ∧ (lo1 = 1 ∨ lo1 = M + 1 - q) := by clear * - hlo1; omega
  have hlo2b : 1 ≤ lo2 ∧ M + 1 - t ≤ lo2 ∧ (lo2 = 1 ∨ lo2 = M + 1 - t) := by clear * - hlo2; omega
  have hlo3b : 1 ≤ lo3 ∧ M + 1 - p ≤ lo3 ∧ (lo3 = 1 ∨ lo3 = M + 1 - p) := by clear * - hlo3; omega
  have hhi2b : lo2 ≤ hi2 ∧ (p + q - M + (df - 1)) / df ≤ hi2 ∧
      (hi2 = lo2 ∨ hi2 = (p + q - M + (df - 1)) / df) := by
    clear * - hhi2; omega
  have hF : l1 + l3 - 1 ≤ t ∧ l1 + l2 - 1 ≤ p ∧ l2 + l3 - 1 ≤ q := by
    clear * - h1 h2 h3 hsuml hle1 hle2 hle3 hlo1b hlo2b hlo3b; omega
  refine ⟨l1, l2, l3, h1, h2, h3, hsuml, hF.1, hF.2.1, hF.2.2, ?_, ?_,
    pillar1_one_hi2_L3 hdf h1 h2 h3 hsuml hle1 hle3 hF hlo1b hlo3b hhi2b.2.1 hl2tri,
    pillar1_one_hi2_L4 hdf h1 h2 h3 hsuml hF hlo2b hhi2b.2.2 hl2hi hl2m,
    pillar1_one_hi2_l3_gt hM4 hpq hq3 hqt h1 h2 h3 hsuml hF hlo1b hlo2b hlo3 hlo3b h13a hl2m⟩
  · clear * - hpq hqt h1 h2 h3 hsuml hF; omega
  · constructor
    · rcases h13a with h | h
      · rcases hlo1b.2.2 with e1 | e1
        · left; clear * - h e1 h1 h3; omega
        · right; clear * - h e1 h1 h2 h3 hsuml hF; omega
      · left; clear * - h h1 h3; omega
    · rcases h13b with h | h
      · rcases hlo3b.2.2 with e3 | e3
        · left; clear * - h e3 h1 h3; omega
        · right; clear * - h e3 h1 h2 h3 hsuml hF; omega
      · left; clear * - h h1 h3; omega

private lemma pillar1_k_pos_from_k
    {d p q t s rb rc a₃ c₃ b₁ c₁ M k sd l1 l2 l3 k0 k1 k2 : ℕ}
    {c2_0 c2_1 c2_2 x01 x11 x12 x22 x03 x23 : ℕ} {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdA : p + q + t + s = d)
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3) (hM : M = l1 + l2 + l3 - 2)
    (hk_rel : M + k = rb ∧ sd + k = s ∧ 1 + sd + 2 * k + (b₁ + c₁) = a₃ ∧
              1 + sd = c₃ ∧ M + 2 * k + b₁ = rc ∧ k + sd + (b₁ + c₁) ≤ M - 1)
    (hF0 : l1 + l3 - 1 + 3 * k0 ≤ t)
    (hF1 : l1 + l2 - 1 + 3 * k1 ≤ p)
    (hF2 : l2 + l3 - 1 + 3 * k2 ≤ q)
    (hk_sum : k0 + k1 + k2 = k)
    (hm_sum : (t - (l1 + l3 - 1) - 3 * k0) + (p - (l1 + l2 - 1) - 3 * k1) +
              (q - (l2 + l3 - 1) - 3 * k2) = 2 * b₁ + c₁)
    (hc2_ok : 2 * c2_0 ≤ t - (l1 + l3 - 1) - 3 * k0 ∧
              2 * c2_1 ≤ p - (l1 + l2 - 1) - 3 * k1 ∧
              2 * c2_2 ≤ q - (l2 + l3 - 1) - 3 * k2 ∧ c2_0 + c2_1 + c2_2 = b₁)
    (hx_ok : x01 + x03 = k0 ∧ x11 + x12 = k1 ∧ x22 + x23 = k2 ∧
             x01 + x11 ≤ l1 - 1 ∧ x12 + x22 ≤ l2 - 1 ∧ x03 + x23 ≤ l3 - 1)
    (hcap_s : b₁ + c₁ ≤
      min ((l1 - 1) - (x01 + x11)) ((t - (l1 + l3 - 1) - 3 * k0 - c2_0) + (p - (l1 + l2 - 1) - 3 * k1 - c2_1)) +
      min ((l2 - 1) - (x12 + x22)) ((p - (l1 + l2 - 1) - 3 * k1 - c2_1) + (q - (l2 + l3 - 1) - 3 * k2 - c2_2)) +
      min ((l3 - 1) - (x03 + x23)) ((q - (l2 + l3 - 1) - 3 * k2 - c2_2) + (t - (l1 + l3 - 1) - 3 * k0 - c2_0))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨av0, hav0⟩ : ∃ x, x = (l1 - 1) - (x01 + x11) := ⟨_, rfl⟩
  obtain ⟨av1, hav1⟩ : ∃ x, x = (l2 - 1) - (x12 + x22) := ⟨_, rfl⟩
  obtain ⟨av2, hav2⟩ : ∃ x, x = (l3 - 1) - (x03 + x23) := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ x, x = t - (l1 + l3 - 1) - 3 * k0 - c2_0 := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ x, x = p - (l1 + l2 - 1) - 3 * k1 - c2_1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ x, x = q - (l2 + l3 - 1) - 3 * k2 - c2_2 := ⟨_, rfl⟩
  obtain ⟨cap0, hcap0⟩ : ∃ x, x = min av0 (M0 + M1) := ⟨_, rfl⟩
  obtain ⟨cap1, hcap1⟩ : ∃ x, x = min av1 (M1 + M2) := ⟨_, rfl⟩
  obtain ⟨cap2, hcap2⟩ : ∃ x, x = min av2 (M2 + M0) := ⟨_, rfl⟩
  have hcap_s' : b₁ + c₁ ≤ cap0 + cap1 + cap2 := by
    rw [hcap0, hcap1, hcap2, hav0, hav1, hav2, hM0, hM1, hM2]; exact hcap_s
  obtain ⟨Pb0, hPb0⟩ : ∃ x, x = min (b₁ + c₁) cap0 := ⟨_, rfl⟩
  obtain ⟨Pb1, hPb1⟩ : ∃ x, x = min (b₁ + c₁ - Pb0) cap1 := ⟨_, rfl⟩
  obtain ⟨Pb2, hPb2⟩ : ∃ x, x = b₁ + c₁ - Pb0 - Pb1 := ⟨_, rfl⟩
  have hPb_cap : Pb0 ≤ cap0 ∧ Pb1 ≤ cap1 ∧ Pb2 ≤ cap2 ∧ Pb0 + Pb1 + Pb2 = b₁ + c₁ := by
    clear * - hcap_s' hPb0 hPb1 hPb2; omega
  have hPb_b : Pb0 ≤ av0 ∧ Pb1 ≤ av1 ∧ Pb2 ≤ av2 ∧
      Pb0 ≤ M0 + M1 ∧ Pb1 ≤ M1 + M2 ∧ Pb2 ≤ M2 + M0 ∧ Pb0 + Pb1 + Pb2 = b₁ + c₁ :=
    ⟨by clear * - hPb_cap hcap0; omega, by clear * - hPb_cap hcap1; omega,
     by clear * - hPb_cap hcap2; omega, by clear * - hPb_cap hcap0; omega,
     by clear * - hPb_cap hcap1; omega, by clear * - hPb_cap hcap2; omega, hPb_cap.2.2.2⟩
  obtain ⟨sd0, hsd0⟩ : ∃ x, x = min sd (av0 - Pb0) := ⟨_, rfl⟩
  obtain ⟨sd1, hsd1⟩ : ∃ x, x = min (sd - sd0) (av1 - Pb1) := ⟨_, rfl⟩
  obtain ⟨sd2, hsd2⟩ : ∃ x, x = sd - sd0 - sd1 := ⟨_, rfl⟩
  have hsd_ok : sd0 ≤ av0 - Pb0 ∧ sd1 ≤ av1 - Pb1 ∧ sd2 ≤ av2 - Pb2 ∧ sd0 + sd1 + sd2 = sd := by
    clear * - hsd0 hsd1 hsd2 hav0 hav1 hav2 hk_rel hM hl1 hl2 hl3 hx_ok hPb_b hk_sum; omega
  exact thetaWB_pillar1_from_params (M := M) (l1 := l1) (l2 := l2) (l3 := l3)
    (x01 := x01) (x11 := x11) (x12 := x12) (x22 := x22) (x03 := x03) (x23 := x23)
    (sd0 := sd0) (sd1 := sd1) (sd2 := sd2)
    (Pb0 := Pb0) (Pb1 := Pb1) (Pb2 := Pb2) (Pc0 := 0) (Pc1 := 0) (Pc2 := 0)
    (c3_0 := 0) (c3_1 := 0) (c3_2 := 0) (c2_0 := c2_0) (c2_1 := c2_1) (c2_2 := c2_2)
    ha_eq hb_eq hc_eq hl1 hl2 hl3 hM
    (by clear * - hk_rel hk_sum hx_ok hsd_ok hPb_b hc2_ok; omega)
    (by clear * - hx_ok hav0 hPb_b hsd_ok; omega)
    (by clear * - hx_ok hav1 hPb_b hsd_ok; omega)
    (by clear * - hx_ok hav2 hPb_b hsd_ok; omega)
    (by clear * - hF0 hx_ok hc2_ok; omega)
    (by clear * - hF1 hx_ok hc2_ok; omega)
    (by clear * - hF2 hx_ok hc2_ok; omega)
    (by clear * - hPb_b hc2_ok; omega)
    (by
      dsimp only
      have heq0 : t - (l1 + l3 - 1 + 3 * (x01 + x03)) = t - (l1 + l3 - 1) - 3 * k0 := by
        rw [← Nat.sub_sub, hx_ok.1]
      have heq1 : p - (l1 + l2 - 1 + 3 * (x11 + x12)) = p - (l1 + l2 - 1) - 3 * k1 := by
        rw [← Nat.sub_sub, hx_ok.2.1]
      have heq2 : q - (l2 + l3 - 1 + 3 * (x22 + x23)) = q - (l2 + l3 - 1) - 3 * k2 := by
        rw [← Nat.sub_sub, hx_ok.2.2.1]
      rw [heq0, heq1, heq2]
      generalize t - (l1 + l3 - 1) - 3 * k0 = r0 at hm_sum hc2_ok ⊢
      generalize p - (l1 + l2 - 1) - 3 * k1 = r1 at hm_sum hc2_ok ⊢
      generalize q - (l2 + l3 - 1) - 3 * k2 = r2 at hm_sum hc2_ok ⊢
      exact ⟨by clear * - hm_sum hc2_ok; omega, by clear * - hm_sum hc2_ok; omega⟩)
    (by
      dsimp only
      have hM0' : t - (l1 + l3 - 1 + 3 * (x01 + x03)) - (2 * 0 + c2_0) = M0 := by
        rw [Nat.mul_zero, Nat.zero_add, ← Nat.sub_sub, hx_ok.1, ← hM0]
      have hM1' : p - (l1 + l2 - 1 + 3 * (x11 + x12)) - (2 * 0 + c2_1) = M1 := by
        rw [Nat.mul_zero, Nat.zero_add, ← Nat.sub_sub, hx_ok.2.1, ← hM1]
      have hM2' : q - (l2 + l3 - 1 + 3 * (x22 + x23)) - (2 * 0 + c2_2) = M2 := by
        rw [Nat.mul_zero, Nat.zero_add, ← Nat.sub_sub, hx_ok.2.2.1, ← hM2]
      rw [hM0', hM1', hM2']
      have hM_rel : M0 + M1 + M2 = b₁ + c₁ ∧ c2_0 ≤ M0 ∧ c2_1 ≤ M1 ∧ c2_2 ≤ M2 := by
        generalize t - (l1 + l3 - 1) - 3 * k0 = r0 at hM0 hm_sum hc2_ok
        generalize p - (l1 + l2 - 1) - 3 * k1 = r1 at hM1 hm_sum hc2_ok
        generalize q - (l2 + l3 - 1) - 3 * k2 = r2 at hM2 hm_sum hc2_ok
        clear * - hM0 hM1 hM2 hm_sum hc2_ok; omega
      refine ⟨by clear * - hPb_b hM_rel; omega,
        by clear * - hPb_b hM_rel; omega,
        by clear * - hPb_b hM_rel; omega,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
        by clear * - hPb_b; omega, by clear * - hPb_b; omega, by clear * - hPb_b; omega⟩)
    hdA

private lemma k_pos_x_cases {s0 s1 s2 k1 k2 x12 x11 x22 x23 : ℕ}
    (hk1' : k1 ≤ s0 + s1) (hk2' : k2 ≤ s1 + s2) (hk12 : k1 + k2 ≤ s0 + s1 + s2)
    (hx12 : x12 = min k1 (s1 - (k2 - s2))) (hx11 : x11 = k1 - x12)
    (hx22 : x22 = min k2 (s1 - x12)) (hx23 : x23 = k2 - x22) :
    x11 ≤ s0 ∧ x23 ≤ s2 ∧
    ((k1 + k2 ≤ s1 ∧ x11 = 0 ∧ x23 = 0 ∧ s1 - x12 - x22 = s1 - k1 - k2) ∨
     (s1 < k1 + k2 ∧ k1 ≤ s1 ∧ k1 + k2 ≤ s1 + s2 ∧ x11 = 0 ∧ x23 = k1 + k2 - s1 ∧ s1 - x12 - x22 = 0) ∨
     (s1 < k1 ∧ k2 ≤ s2 ∧ x11 = k1 - s1 ∧ x23 = k2 ∧ s1 - x12 - x22 = 0) ∨
     (s1 + s2 < k1 + k2 ∧ s2 < k2 ∧ x11 = k1 + k2 - s1 - s2 ∧ x23 = s2 ∧ s1 - x12 - x22 = 0)) := by
  by_cases h2 : k2 ≤ s2
  · have hx12' : x12 = min k1 s1 := by clear * - h2 hx12; omega
    by_cases h1 : k1 ≤ s1
    · have ex12 : x12 = k1 := by clear * - h1 hx12'; omega
      by_cases h12 : k1 + k2 ≤ s1
      · refine ⟨by clear * - ex12 hx11; omega, by clear * - h2 hx23; omega,
          Or.inl (by clear * - h12 ex12 hx11 hx22 hx23; omega)⟩
      · refine ⟨by clear * - ex12 hx11; omega, by clear * - h2 hx23; omega,
          Or.inr (Or.inl (by clear * - h1 h2 h12 ex12 hx11 hx22 hx23; omega))⟩
    · have ex12 : x12 = s1 := by clear * - h1 hx12'; omega
      refine ⟨by clear * - hk1' ex12 hx11; omega, by clear * - h2 hx23; omega,
        Or.inr (Or.inr (Or.inl (by clear * - h1 h2 ex12 hx11 hx22 hx23; omega)))⟩
  · have hx12' : x12 = min k1 (s1 + s2 - k2) := by clear * - h2 hk2' hx12; omega
    by_cases h1 : k1 ≤ s1 + s2 - k2
    · have ex12 : x12 = k1 := by clear * - h1 hx12'; omega
      by_cases h12 : k1 + k2 ≤ s1
      · refine ⟨by clear * - ex12 hx11; omega, by clear * - h12 ex12 hx22 hx23; omega,
          Or.inl (by clear * - h12 ex12 hx11 hx22 hx23; omega)⟩
      · refine ⟨by clear * - ex12 hx11; omega, by clear * - h1 h2 h12 hk2' ex12 hx22 hx23; omega,
          Or.inr (Or.inl (by clear * - h1 h2 h12 hk2' ex12 hx11 hx22 hx23; omega))⟩
    · have ex12 : x12 = s1 + s2 - k2 := by clear * - h1 hx12'; omega
      refine ⟨by clear * - h1 h2 hk1' hk2' hk12 ex12 hx11; omega,
        by clear * - h1 h2 hk2' ex12 hx22 hx23; omega,
        Or.inr (Or.inr (Or.inr (by clear * - h1 h2 hk2' ex12 hx11 hx22 hx23; omega)))⟩

private lemma k_pos_M1_c1_s12
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_1 M1 : ℕ}
    (hb1 : 1 ≤ b1)
    (hcap : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1a : m1 + s0 ≤ m2 + s2) (hL1b : m2 + s1 ≤ m0 + s0)
    (hs20 : s0 ≤ s2 + 1 ∧ s2 ≤ s0 + 1)
    (hl : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hk_sum : k0 + k1 + k2 = k)
    (hk0 : 3 * k0 ≤ m0 ∧ k0 ≤ s0 + s2)
    (hk2' : 3 * k2 ≤ m2 ∧ k2 ≤ s1 + s2)
    (hM1b : M1 + c2_1 + 3 * k1 = m1 ∧ M1 ≤ b1 + c1 ∧ c2_1 ≤ b1 ∧ 2 * c2_1 + 3 * k1 ≤ m1)
    (hc : c2_1 = b1) (h1a : m1 ≤ 3 * k1 + 5)
    (hxa : k1 + k2 ≤ s1) :
    M1 + k1 + k2 ≤ s0 + s1 := by
  by_contra hlt
  have hgt : s0 + s1 + 1 ≤ M1 + k1 + k2 := by clear * - hlt; omega
  have hs1_eq : s1 = 2 := by
    by_contra hne
    have h13 : s1 ≤ 1 ∨ 3 ≤ s1 := by omega
    rcases h13 with h | h <;> rcases hl with hl | hl <;>
      (clear * - hgt h hl hxa hc h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1; linarith)
  have hM1_le : M1 ≤ 4 := by clear * - hc hM1b h1a hb1; omega
  have hs0_le : s0 ≤ 3 := by clear * - hM1_le hxa hgt; omega
  have hM1_cases : M1 = 1 ∨ M1 = 2 ∨ M1 = 3 ∨ M1 = 4 := by clear * - hM1_le hxa hgt; omega
  have hs0_cases : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 ∨ s0 = 3 := by clear * - hs0_le; omega
  rcases hs0_cases with e0 | e0 | e0 | e0 <;> rcases hM1_cases with eM | eM | eM | eM <;>
    rcases hl with hl | hl <;>
    (clear * - e0 eM hs1_eq hgt hl hxa hc h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1; linarith)

private lemma k_pos_M1_c1
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_1 M1 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hs20 : s0 ≤ s2 + 1 ∧ s2 ≤ s0 + 1)
    (hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hk_sum : k0 + k1 + k2 = k)
    (hk0 : 3 * k0 ≤ m0 ∧ k0 ≤ s0 + s2)
    (hk2' : 3 * k2 ≤ m2 ∧ k2 ≤ s1 + s2)
    (hM1b : M1 + c2_1 + 3 * k1 = m1 ∧ M1 ≤ b1 + c1 ∧ c2_1 ≤ b1 ∧ 2 * c2_1 + 3 * k1 ≤ m1)
    (hM1d : c2_1 = b1 ∨ 2 * M1 + 3 * k1 ≤ m1 + 1)
    (hcond : k0 = 0 ∨
      ((m1 ≤ 3 * k1 + 5 ∨ s0 + s1 ≤ k1 + 1) ∧ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ (m1 ≤ 2 ∨ s0 + s1 = 0)) ∨ (k2 = 0 ∧ (m2 ≤ 2 ∨ s1 + s2 = 0)))))
    (hxa : k1 + k2 ≤ s1) :
    M1 + k1 + k2 ≤ s0 + s1 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hM1d with hc | hc <;> rcases hL3' with hl | hl <;>
    rcases hcond with h0 | ⟨h1c, h2c⟩ | ⟨hk01, h12⟩
  · clear * - hxa hc hl h0 hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a
    · exact k_pos_M1_c1_s12 hb1 hcap hm_tot hL1a hL1b hs20 (Or.inl hl) hk_sum hk0 hk2' hM1b hc h1a hxa
    · clear * - hxa hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
    · clear * - hxa hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
    · clear * - hxa hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hxa hc hl hk01 hk1z h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hxa hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
  · clear * - hxa hc hl h0 hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a
    · exact k_pos_M1_c1_s12 hb1 hcap hm_tot hL1a hL1b hs20 (Or.inr hl) hk_sum hk0 hk2' hM1b hc h1a hxa
    · clear * - hxa hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
    · clear * - hxa hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
    · clear * - hxa hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hxa hc hl hk01 hk1z h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hxa hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
  · clear * - hxa hc hl h0 hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxa hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hxa hc hl hk01 hk1z h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hxa hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
  · clear * - hxa hc hl h0 hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxa hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hxa hc hl hk01 hk1z h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hxa hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk0 hk2' hM1b hb1 hc1; linarith)

private lemma k_pos_M1_c2
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_1 M1 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hs20 : s0 ≤ s2 + 1 ∧ s2 ≤ s0 + 1)
    (hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hk_sum : k0 + k1 + k2 = k)
    (hk2' : 3 * k2 ≤ m2 ∧ k2 ≤ s1 + s2)
    (hM1b : M1 + c2_1 + 3 * k1 = m1 ∧ M1 ≤ b1 + c1 ∧ c2_1 ≤ b1 ∧ 2 * c2_1 + 3 * k1 ≤ m1)
    (hM1d : c2_1 = b1 ∨ 2 * M1 + 3 * k1 ≤ m1 + 1)
    (hcond : k0 = 0 ∨
      ((m1 ≤ 3 * k1 + 5 ∨ s0 + s1 ≤ k1 + 1) ∧ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ (m1 ≤ 2 ∨ s0 + s1 = 0)) ∨ (k2 = 0 ∧ (m2 ≤ 2 ∨ s1 + s2 = 0)))))
    (hxb : s1 < k1 + k2 ∧ k1 ≤ s1 ∧ k1 + k2 ≤ s1 + s2) :
    M1 ≤ s0 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hM1d with hc | hc <;> rcases hL3' with hl | hl <;>
    rcases hcond with h0 | ⟨h1c, h2c⟩ | ⟨hk01, h12⟩
  · clear * - hxb hc hl h0 hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxb hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hxb hc hl hk01 hk1z h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hxb hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
  · clear * - hxb hc hl h0 hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxb hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hxb hc hl hk01 hk1z h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hxb hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
  · clear * - hxb hc hl h0 hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxb hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hxb hc hl hk01 hk1z h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hxb hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
  · clear * - hxb hc hl h0 hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxb hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hxb hc hl hk01 hk1z h1a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hxb hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk_sum hk2' hM1b hb1 hc1; linarith)

private lemma k_pos_M1_c3
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_1 M1 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hs20 : s0 ≤ s2 + 1 ∧ s2 ≤ s0 + 1)
    (hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hk1' : 3 * k1 ≤ m1 ∧ k1 ≤ s0 + s1)
    (hM1b : M1 + c2_1 + 3 * k1 = m1 ∧ M1 ≤ b1 + c1 ∧ c2_1 ≤ b1 ∧ 2 * c2_1 + 3 * k1 ≤ m1)
    (hM1d : c2_1 = b1 ∨ 2 * M1 + 3 * k1 ≤ m1 + 1)
    (hcond : k0 = 0 ∨
      ((m1 ≤ 3 * k1 + 5 ∨ s0 + s1 ≤ k1 + 1) ∧ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ (m1 ≤ 2 ∨ s0 + s1 = 0)) ∨ (k2 = 0 ∧ (m2 ≤ 2 ∨ s1 + s2 = 0)))))
    (hxc : s1 < k1 ∧ k2 ≤ s2) :
    M1 + k1 ≤ s0 + s1 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hM1d with hc | hc <;> rcases hL3' with hl | hl <;>
    rcases hcond with h0 | ⟨h1c, h2c⟩ | ⟨hk01, h12⟩
  · clear * - hxc hc hl h0 hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxc hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, _⟩ | ⟨hk2z, h2a⟩
    · clear * - hxc hk1z; linarith
    · rcases h2a with h2a | h2a <;>
        (clear * - hxc hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith)
  · clear * - hxc hc hl h0 hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxc hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, _⟩ | ⟨hk2z, h2a⟩
    · clear * - hxc hk1z; linarith
    · rcases h2a with h2a | h2a <;>
        (clear * - hxc hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith)
  · clear * - hxc hc hl h0 hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxc hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, _⟩ | ⟨hk2z, h2a⟩
    · clear * - hxc hk1z; linarith
    · rcases h2a with h2a | h2a <;>
        (clear * - hxc hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith)
  · clear * - hxc hc hl h0 hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hxc hc hl h1a h2a hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, _⟩ | ⟨hk2z, h2a⟩
    · clear * - hxc hk1z; linarith
    · rcases h2a with h2a | h2a <;>
        (clear * - hxc hc hl hk01 hk2z h2a hL1a hL1b hs20 hcap hm_tot hk1' hM1b hb1 hc1; linarith)

private lemma k_pos_M2_c12
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_1 c2_2 M1 M2 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hs02d : s0 ≤ s2 ∨ (s0 ≤ s2 + 1 ∧ c1 = 1)) (hs20 : s2 ≤ s0 + 1)
    (hL3s : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hk_sum : k0 + k1 + k2 = k)
    (hk0 : 3 * k0 ≤ m0 ∧ k0 ≤ s0 + s2)
    (hk1' : 3 * k1 ≤ m1 ∧ k1 ≤ s0 + s1)
    (hM2b : M1 + c2_1 + 3 * k1 = m1 ∧ M2 + c2_2 + 3 * k2 = m2 ∧
            M1 + M2 ≤ b1 + c1 ∧ c2_1 + c2_2 ≤ b1 ∧
            2 * c2_1 + 3 * k1 ≤ m1 ∧ 2 * c2_2 + 3 * k2 ≤ m2)
    (hM2d : c2_1 + c2_2 = b1 ∨ 2 * M2 + 3 * k2 ≤ m2 + 1)
    (hcond : k0 = 0 ∨
      ((m1 ≤ 3 * k1 + 5 ∨ s0 + s1 ≤ k1 + 1) ∧ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ (m1 ≤ 2 ∨ s0 + s1 = 0)) ∨ (k2 = 0 ∧ (m2 ≤ 2 ∨ s1 + s2 = 0))))) :
    M2 + k1 + k2 ≤ s1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  have hs02 : s0 ≤ s2 + 1 := by clear * - hs02d; omega
  rcases hM2d with hc | hc <;> rcases hL3s with hl | hl <;>
    rcases hcond with h0 | ⟨h1c, h2c⟩ | ⟨hk01, h12⟩
  · clear * - hc hl h0 hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a
    · rcases hs02d with h | h <;>
        (clear * - hc hl h1a h2a hL1a hL1b h hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
    · clear * - hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
    · clear * - hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
    · clear * - hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a
      · rcases hs02d with h | h <;>
          (clear * - hc hl hk01 hk1z h1a hL1a hL1b h hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
      · clear * - hc hl hk01 hk1z h1a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
    · rcases h2a with h2a | h2a <;>
        (clear * - hc hl hk01 hk2z h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
  · clear * - hc hl h0 hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a
    · rcases hs02d with h | h <;>
        (clear * - hc hl h1a h2a hL1a hL1b h hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
    · clear * - hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
    · clear * - hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
    · clear * - hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hc hl hk01 hk1z h1a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hc hl hk01 hk2z h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
  · clear * - hc hl h0 hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hc hl hk01 hk1z h1a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hc hl hk01 hk2z h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
  · clear * - hc hl h0 hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith
  · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
      (clear * - hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
  · rcases h12 with ⟨hk1z, h1a⟩ | ⟨hk2z, h2a⟩
    · rcases h1a with h1a | h1a <;>
        (clear * - hc hl hk01 hk1z h1a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)
    · rcases h2a with h2a | h2a <;>
        (clear * - hc hl hk01 hk2z h2a hL1a hL1b hs02 hs20 hcap hm_tot hk_sum hk0 hk1' hM2b hb1 hc1; linarith)

private lemma k_pos_M2_c34
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_1 c2_2 M1 M2 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hs02 : s0 ≤ s2 + 1) (hs20 : s2 ≤ s0 + 1)
    (hL3s : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hk1' : 3 * k1 ≤ m1 ∧ k1 ≤ s0 + s1)
    (hk2' : 3 * k2 ≤ m2 ∧ k2 ≤ s1 + s2)
    (hM2b : M1 + c2_1 + 3 * k1 = m1 ∧ M2 + c2_2 + 3 * k2 = m2 ∧
            M1 + M2 ≤ b1 + c1 ∧ c2_1 + c2_2 ≤ b1 ∧
            2 * c2_1 + 3 * k1 ≤ m1 ∧ 2 * c2_2 + 3 * k2 ≤ m2)
    (hM2d : c2_1 + c2_2 = b1 ∨ 2 * M2 + 3 * k2 ≤ m2 + 1)
    (hcond : k0 = 0 ∨
      ((m1 ≤ 3 * k1 + 5 ∨ s0 + s1 ≤ k1 + 1) ∧ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ (m1 ≤ 2 ∨ s0 + s1 = 0)) ∨ (k2 = 0 ∧ (m2 ≤ 2 ∨ s1 + s2 = 0))))) :
    (s1 < k1 ∧ k2 ≤ s2 → M2 + k2 ≤ s2) ∧ (s1 + s2 < k1 + k2 ∧ s2 < k2 → M2 = 0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  constructor
  · intro hxc
    rcases hM2d with hc | hc <;> rcases hL3s with hl | hl <;>
      rcases hcond with h0 | ⟨h1c, h2c⟩ | ⟨hk01, h12⟩
    · clear * - hxc hc hl h0 hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith
    · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
        (clear * - hxc hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)
    · rcases h12 with ⟨hk1z, _⟩ | ⟨hk2z, h2a⟩
      · clear * - hxc hk1z; linarith
      · rcases h2a with h2a | h2a <;>
          (clear * - hxc hc hl hk01 hk2z h2a hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)
    · clear * - hxc hc hl h0 hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith
    · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
        (clear * - hxc hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)
    · rcases h12 with ⟨hk1z, _⟩ | ⟨hk2z, h2a⟩
      · clear * - hxc hk1z; linarith
      · rcases h2a with h2a | h2a <;>
          (clear * - hxc hc hl hk01 hk2z h2a hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)
    · clear * - hxc hc hl h0 hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith
    · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
        (clear * - hxc hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)
    · rcases h12 with ⟨hk1z, _⟩ | ⟨hk2z, h2a⟩
      · clear * - hxc hk1z; linarith
      · rcases h2a with h2a | h2a <;>
          (clear * - hxc hc hl hk01 hk2z h2a hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)
    · clear * - hxc hc hl h0 hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith
    · rcases h1c with h1a | h1a <;> rcases h2c with h2a | h2a <;>
        (clear * - hxc hc hl h1a h2a hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)
    · rcases h12 with ⟨hk1z, _⟩ | ⟨hk2z, h2a⟩
      · clear * - hxc hk1z; linarith
      · rcases h2a with h2a | h2a <;>
          (clear * - hxc hc hl hk01 hk2z h2a hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)
  · intro hxd
    rcases hL3s with hl | hl <;>
      (clear * - hxd hl hL1a hL1b hs02 hs20 hcap hm_tot hk1' hk2' hM2b hb1 hc1; linarith)

private lemma k_pos_M2_m1z
    {s0 s1 s2 m0 m2 k b1 c1 k0 k2 c2_2 M2 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hs02d : s0 ≤ s2 ∨ (s0 ≤ s2 + 1 ∧ c1 = 1))
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hk_sum : k0 + k2 = k)
    (hk0 : 3 * k0 ≤ m0 ∧ k0 ≤ s0 + s2)
    (hM2b : M2 + c2_2 + 3 * k2 = m2 ∧ M2 ≤ b1 + c1 ∧ c2_2 ≤ b1 ∧ 2 * c2_2 + 3 * k2 ≤ m2)
    (hM2d : c2_2 = b1 ∨ 2 * M2 + 3 * k2 ≤ m2 + 1)
    (hcond : k0 = 0 ∨ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1) ∨ k0 = 1) :
    M2 + k2 ≤ s1 + s2 := by
  have hs02 : s0 ≤ s2 + 1 := by clear * - hs02d; omega
  rcases hM2d with hc | hc
  · rcases hL3 with hl | hl | hl
    · rcases hcond with h0 | h2c | hk01
      · clear * - hc hl h0 hb1 hc1 hcap hm_tot hL1 hs02 hk_sum hk0 hM2b; linarith
      · rcases h2c with h2 | h2 <;> rcases hs02d with hs | hs <;>
          (clear * - hc hl h2 hs hb1 hc1 hcap hm_tot hL1 hk_sum hk0 hM2b; linarith)
      · rcases hs02d with hs | hs <;>
          (clear * - hc hl hk01 hs hb1 hc1 hcap hm_tot hL1 hk_sum hk0 hM2b; linarith)
    · clear * - hc hl hb1 hc1 hcap hm_tot hL1 hs02 hk_sum hk0 hM2b; linarith
    · rcases hcond with h0 | h2c | hk01
      · clear * - hc hl h0 hb1 hc1 hcap hm_tot hL1 hs02 hk_sum hk0 hM2b; linarith
      · rcases h2c with h2 | h2 <;> rcases hs02d with hs | hs <;>
          (clear * - hc hl h2 hs hb1 hc1 hcap hm_tot hL1 hk_sum hk0 hM2b; linarith)
      · rcases hs02d with hs | hs <;>
          (clear * - hc hl hk01 hs hb1 hc1 hcap hm_tot hL1 hk_sum hk0 hM2b; linarith)
  · rcases hL3 with hl | hl | hl <;>
      (clear * - hc hl hb1 hc1 hcap hm_tot hL1 hs02 hk_sum hk0 hM2b; linarith)

private lemma k_pos_u_sum_B
    {s0 s1 s2 m0 m1 m2 k b1 c1 u0 u1 u2 : ℕ}
    (hk1 : 1 ≤ k) (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ (2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2))
    (hu0 : u0 = min (m0 / 3) (s0 + s2))
    (hu1 : u1 = min (m1 / 3) (s0 + s1))
    (hu2 : u2 = min (m2 / 3) (s1 + s2))
    (husum : ¬ (k ≤ u0 + u1 + u2)) :
    m0 % 3 = 2 ∧ m1 % 3 = 2 ∧ m2 % 3 = 2 ∧ b1 = 1 ∧ c1 = 1 ∧
    u0 = m0 / 3 ∧ u1 = m1 / 3 ∧ u2 = m2 / 3 ∧ u0 + 1 + u1 + u2 = k ∧
    u0 + 1 ≤ s0 + (s2 - 1) ∧ 1 ≤ s2 := by
  have hlt : u0 + u1 + u2 + 1 ≤ k := by clear * - husum; omega
  have hL1a := hL1.1; have hL1b := hL1.2
  have hq0 : 3 * (m0 / 3) ≤ m0 ∧ m0 ≤ 3 * (m0 / 3) + 2 := by omega
  have hq1 : 3 * (m1 / 3) ≤ m1 ∧ m1 ≤ 3 * (m1 / 3) + 2 := by omega
  have hq2 : 3 * (m2 / 3) ≤ m2 ∧ m2 ≤ 3 * (m2 / 3) + 2 := by omega
  have hu0c : u0 = m0 / 3 ∨ u0 = s0 + s2 := by clear * - hu0; omega
  have hu1c : u1 = m1 / 3 ∨ u1 = s0 + s1 := by clear * - hu1; omega
  have hu2c : u2 = m2 / 3 ∨ u2 = s1 + s2 := by clear * - hu2; omega
  have hall : u0 = m0 / 3 ∧ u1 = m1 / 3 ∧ u2 = m2 / 3 := by
    rcases hu0c with e0 | e0 <;> rcases hu1c with e1 | e1 <;> rcases hu2c with e2 | e2
    · exact ⟨e0, e1, e2⟩
    · exfalso; rcases hL2.1 with hs02 | hm2z
      · rcases hL2.2 with hs20 | hm1z
        · rcases hL3 with hl3 | ⟨h3a, h3b⟩ | hl3
          · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hs20 hl3 hq0 hq1 hq2 hb1 hc1; linarith
          · rcases h3a with h3a | h3a <;> rcases h3b with h3b | h3b <;>
              (clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hs20 h3a h3b hq0 hq1 hq2 hb1 hc1; linarith)
          · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hs20 hl3 hq0 hq1 hq2 hb1 hc1; linarith
        · rcases hL3 with hl3 | ⟨h3a, _⟩ | hl3
          · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hm1z hl3 hq0 hq1 hq2 hb1 hc1; linarith
          · rcases h3a with h3a | h3a <;>
              (clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hm1z h3a hq0 hq1 hq2 hb1 hc1; linarith)
          · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hm1z hl3 hq0 hq1 hq2 hb1 hc1; linarith
      · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hm2z hq0 hq1 hq2 hb1 hc1; linarith
    · exfalso; rcases hL2.1 with hs02 | hm2z
      · rcases hL2.2 with hs20 | hm1z
        · rcases hL3 with hl3 | ⟨h3a, h3b⟩ | hl3
          · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hs20 hl3 hq0 hq1 hq2 hb1 hc1; linarith
          · rcases h3a with h3a | h3a <;> rcases h3b with h3b | h3b <;>
              (clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hs20 h3a h3b hq0 hq1 hq2 hb1 hc1; linarith)
          · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hs20 hl3 hq0 hq1 hq2 hb1 hc1; linarith
        · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hs02 hm1z hq0 hq1 hq2 hb1 hc1; linarith
      · rcases hL3 with hl3 | ⟨_, h3b⟩ | hl3
        · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hm2z hl3 hq0 hq1 hq2 hb1 hc1; linarith
        · rcases h3b with h3b | h3b <;>
            (clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hm2z h3b hq0 hq1 hq2 hb1 hc1; linarith)
        · clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hm2z hl3 hq0 hq1 hq2 hb1 hc1; linarith
    · exfalso; clear * - e1 e2 hlt hcap hb1 hc1; linarith
    · exfalso; rcases hL4 with hl4 | hl4 | hl4 <;>
        (clear * - e0 e1 e2 hlt hcap hm_tot hL1a hL1b hl4 hq0 hq1 hq2 hb1 hc1 hk1; linarith)
    · exfalso; clear * - e0 e2 hlt hcap hb1 hc1; linarith
    · exfalso; clear * - e0 e1 hlt hcap hb1 hc1; linarith
    · exfalso; clear * - e0 e1 e2 hlt hcap hb1 hc1; linarith
  have hmod : m0 % 3 = 2 ∧ m1 % 3 = 2 ∧ m2 % 3 = 2 ∧ b1 = 1 ∧ c1 = 1 ∧
      u0 + 1 + u1 + u2 = k := by
    clear * - hall hlt hm_tot hb1 hc1; omega
  have hs2p : 1 ≤ s2 ∧ u0 + 2 ≤ s0 + s2 := by
    have hm1p : 2 ≤ m1 := by clear * - hmod; omega
    have hm2p : 2 ≤ m2 := by clear * - hmod; omega
    have hs02 : s0 ≤ s2 := by clear * - hL2 hm2p; omega
    have hs20 : s2 ≤ s0 + 1 := by clear * - hL2 hm1p; omega
    rcases hL4 with hm0z | hs1z | hl4
    · exfalso; clear * - hm0z hmod; omega
    · refine ⟨by clear * - hs1z hs02 hs20 hcap hk1 hb1 hc1; linarith,
        by clear * - hs1z hcap hmod hall hq0 hq1 hq2 hb1 hc1; linarith⟩
    · refine ⟨by clear * - hs02 hs20 hl4 hm1p hm2p hcap hk1 hb1 hc1 hL1a hL1b hm_tot hmod hall hq0 hq1 hq2; linarith,
        by clear * - hs02 hs20 hl4 hcap hm_tot hmod hall hq0 hq1 hq2 hL1a hL1b; linarith⟩
  refine ⟨hmod.1, hmod.2.1, hmod.2.2.1, hmod.2.2.2.1, hmod.2.2.2.2.1,
    hall.1, hall.2.1, hall.2.2, hmod.2.2.2.2.2, by clear * - hs2p; omega, hs2p.1⟩

private lemma k_pos_cap_M1
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_1 M1 x11 av1 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap' : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ (s0 ≤ s2 + 1 ∧ c1 = 1) ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hk_sum : k0 + k1 + k2 = k)
    (hk0 : 3 * k0 ≤ m0 ∧ k0 ≤ s0 + s2)
    (hk1' : 3 * k1 ≤ m1 ∧ k1 ≤ s0 + s1)
    (hk2' : 3 * k2 ≤ m2 ∧ k2 ≤ s1 + s2)
    (hM1b : M1 + c2_1 + 3 * k1 = m1 ∧ M1 ≤ b1 + c1 ∧ c2_1 ≤ b1 ∧ 2 * c2_1 + 3 * k1 ≤ m1)
    (hM1d : c2_1 = b1 ∨ 2 * M1 + 3 * k1 ≤ m1 + 1)
    (hcond' : k0 = 0 ∨
      ((m1 ≤ 3 * k1 + 5 ∨ s0 + s1 ≤ k1 + 1) ∧ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ (m1 ≤ 2 ∨ s0 + s1 = 0)) ∨ (k2 = 0 ∧ (m2 ≤ 2 ∨ s1 + s2 = 0)))))
    (hxc : (k1 + k2 ≤ s1 ∧ x11 = 0 ∧ av1 = s1 - k1 - k2) ∨
           (s1 < k1 + k2 ∧ k1 ≤ s1 ∧ k1 + k2 ≤ s1 + s2 ∧ x11 = 0 ∧ av1 = 0) ∨
           (s1 < k1 ∧ k2 ≤ s2 ∧ x11 = k1 - s1 ∧ av1 = 0) ∨
           (s1 + s2 < k1 + k2 ∧ s2 < k2 ∧ x11 = k1 + k2 - s1 - s2 ∧ av1 = 0)) :
    M1 ≤ (s0 - x11) + av1 := by
  by_cases hm1z : m1 = 0
  · have : M1 = 0 := by clear * - hm1z hM1b; omega
    omega
  · have hs20 : s2 ≤ s0 + 1 := by clear * - hL2 hm1z; omega
    by_cases hm2z : m2 = 0
    · have hm1_1 : m1 ≤ 1 ∧ k1 = 0 ∧ k2 = 0 ∧ M1 ≤ 1 ∧ 1 ≤ s0 + s1 := by
        clear * - hm1z hm2z hL1 hs20 hM1b hk2' hcap' hb1 hc1; omega
      rcases hxc with hx | hx | hx | hx <;> (clear * - hm1_1 hx; omega)
    · have hs02 : s0 ≤ s2 + 1 := by clear * - hL2 hm2z; omega
      rcases hL3 with hl | ⟨h3a, h3b⟩ | hl
      · rcases hxc with hx | hx | hx | hx
        · have h1 := k_pos_M1_c1 hb1 hc1 hcap' hm_tot hL1 ⟨hs02, hs20⟩ (Or.inl hl)
            hk_sum hk0 hk2' hM1b hM1d hcond' hx.1
          clear * - h1 hx; omega
        · have h1 := k_pos_M1_c2 hb1 hc1 hcap' hm_tot hL1 ⟨hs02, hs20⟩ (Or.inl hl)
            hk_sum hk2' hM1b hM1d hcond' ⟨hx.1, hx.2.1, hx.2.2.1⟩
          clear * - h1 hx; omega
        · have h1 := k_pos_M1_c3 hb1 hc1 hcap' hm_tot hL1 ⟨hs02, hs20⟩ (Or.inl hl)
            hk1' hM1b hM1d hcond' ⟨hx.1, hx.2.1⟩
          clear * - h1 hx; omega
        · have : M1 + k1 + k2 ≤ s0 + s1 + s2 := by clear * - hM1b hk_sum hcap'; omega
          clear * - this hx; omega
      · have hs0z : s0 = 0 ∧ s2 = 0 := by clear * - h3a h3b hm1z hm2z; omega
        have : k1 + k2 + M1 ≤ s1 := by clear * - hs0z hcap' hk_sum hM1b; omega
        rcases hxc with hx | hx | hx | hx <;> (clear * - this hs0z hx; omega)
      · rcases hxc with hx | hx | hx | hx
        · have h1 := k_pos_M1_c1 hb1 hc1 hcap' hm_tot hL1 ⟨hs02, hs20⟩ (Or.inr hl)
            hk_sum hk0 hk2' hM1b hM1d hcond' hx.1
          clear * - h1 hx; omega
        · have h1 := k_pos_M1_c2 hb1 hc1 hcap' hm_tot hL1 ⟨hs02, hs20⟩ (Or.inr hl)
            hk_sum hk2' hM1b hM1d hcond' ⟨hx.1, hx.2.1, hx.2.2.1⟩
          clear * - h1 hx; omega
        · have h1 := k_pos_M1_c3 hb1 hc1 hcap' hm_tot hL1 ⟨hs02, hs20⟩ (Or.inr hl)
            hk1' hM1b hM1d hcond' ⟨hx.1, hx.2.1⟩
          clear * - h1 hx; omega
        · have : M1 + k1 + k2 ≤ s0 + s1 + s2 := by clear * - hM1b hk_sum hcap'; omega
          clear * - this hx; omega

private lemma k_pos_cap_M2
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_1 c2_2 M1 M2 x23 av1 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap' : k + b1 + c1 + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ (s0 ≤ s2 + 1 ∧ c1 = 1) ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hk_sum : k0 + k1 + k2 = k)
    (hk0 : 3 * k0 ≤ m0 ∧ k0 ≤ s0 + s2)
    (hk1' : 3 * k1 ≤ m1 ∧ k1 ≤ s0 + s1)
    (hk2' : 3 * k2 ≤ m2 ∧ k2 ≤ s1 + s2)
    (hM2b : M1 + c2_1 + 3 * k1 = m1 ∧ M2 + c2_2 + 3 * k2 = m2 ∧
            M1 + M2 ≤ b1 + c1 ∧ c2_1 + c2_2 ≤ b1 ∧
            2 * c2_1 + 3 * k1 ≤ m1 ∧ 2 * c2_2 + 3 * k2 ≤ m2)
    (hM2d : c2_1 + c2_2 = b1 ∨ 2 * M2 + 3 * k2 ≤ m2 + 1)
    (hcond' : k0 = 0 ∨
      ((m1 ≤ 3 * k1 + 5 ∨ s0 + s1 ≤ k1 + 1) ∧ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ (m1 ≤ 2 ∨ s0 + s1 = 0)) ∨ (k2 = 0 ∧ (m2 ≤ 2 ∨ s1 + s2 = 0)))))
    (hxc : (k1 + k2 ≤ s1 ∧ x23 = 0 ∧ av1 = s1 - k1 - k2) ∨
           (s1 < k1 + k2 ∧ k1 ≤ s1 ∧ k1 + k2 ≤ s1 + s2 ∧ x23 = k1 + k2 - s1 ∧ av1 = 0) ∨
           (s1 < k1 ∧ k2 ≤ s2 ∧ x23 = k2 ∧ av1 = 0) ∨
           (s1 + s2 < k1 + k2 ∧ s2 < k2 ∧ x23 = s2 ∧ av1 = 0)) :
    M2 ≤ (s2 - x23) + av1 := by
  by_cases hm2z : m2 = 0
  · have : M2 = 0 := by clear * - hm2z hM2b; omega
    omega
  · have hs02d : s0 ≤ s2 ∨ (s0 ≤ s2 + 1 ∧ c1 = 1) := by
      rcases hL2.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hm2z
    have hs02 : s0 ≤ s2 + 1 := by clear * - hs02d; omega
    by_cases hm1z : m1 = 0
    · have hk1z : k1 = 0 ∧ c2_1 = 0 ∧ M1 = 0 := by clear * - hm1z hM2b; omega
      have hL3m : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
        rcases hL3 with hl | ⟨h3a, _⟩ | hl
        · exact Or.inl (by clear * - hl hm1z; omega)
        · exact Or.inr (Or.inl (by clear * - h3a hm2z; omega))
        · exact Or.inr (Or.inr hl)
      have hM2_le := k_pos_M2_m1z hb1 hc1 hcap' (by clear * - hm_tot hm1z; omega)
        ⟨by clear * - hL1 hm1z; omega, hL1.2⟩ hs02d hL3m (by clear * - hk_sum hk1z; omega)
        hk0 ⟨hM2b.2.1, by clear * - hM2b hk1z; omega, by clear * - hM2b hk1z; omega, hM2b.2.2.2.2.2⟩
        (hM2d.imp (fun h => by clear * - h hk1z; omega) id)
        (by
          rcases hcond' with h0 | ⟨_, h2c⟩ | ⟨hk01, _⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h2c)
          · exact Or.inr (Or.inr hk01))
      rcases hxc with hx | hx | hx | hx <;> (clear * - hM2_le hk1z hk2' hx; omega)
    · have hs20 : s2 ≤ s0 + 1 := by clear * - hL2 hm1z; omega
      rcases hL3 with hl | ⟨h3a, h3b⟩ | hl
      · rcases hxc with hx | hx | hx | hx
        · have h2 := k_pos_M2_c12 hb1 hc1 hcap' hm_tot hL1 hs02d hs20 (Or.inl hl)
            hk_sum hk0 hk1' hM2b hM2d hcond'
          clear * - h2 hx; omega
        · have h2 := k_pos_M2_c12 hb1 hc1 hcap' hm_tot hL1 hs02d hs20 (Or.inl hl)
            hk_sum hk0 hk1' hM2b hM2d hcond'
          clear * - h2 hx; omega
        · have h2 := (k_pos_M2_c34 hb1 hc1 hcap' hm_tot hL1 hs02 hs20 (Or.inl hl)
            hk1' hk2' hM2b hM2d hcond').1 ⟨hx.1, hx.2.1⟩
          clear * - h2 hx; omega
        · have h2 := (k_pos_M2_c34 hb1 hc1 hcap' hm_tot hL1 hs02 hs20 (Or.inl hl)
            hk1' hk2' hM2b hM2d hcond').2 ⟨hx.1, hx.2.1⟩
          clear * - h2 hx; omega
      · have hs0z : s0 = 0 ∧ s2 = 0 := by clear * - h3a h3b hm1z hm2z; omega
        have : k1 + k2 + M2 ≤ s1 := by clear * - hs0z hcap' hk_sum hM2b; omega
        rcases hxc with hx | hx | hx | hx <;> (clear * - this hs0z hx; omega)
      · rcases hxc with hx | hx | hx | hx
        · have h2 := k_pos_M2_c12 hb1 hc1 hcap' hm_tot hL1 hs02d hs20 (Or.inr hl)
            hk_sum hk0 hk1' hM2b hM2d hcond'
          clear * - h2 hx; omega
        · have h2 := k_pos_M2_c12 hb1 hc1 hcap' hm_tot hL1 hs02d hs20 (Or.inr hl)
            hk_sum hk0 hk1' hM2b hM2d hcond'
          clear * - h2 hx; omega
        · have h2 := (k_pos_M2_c34 hb1 hc1 hcap' hm_tot hL1 hs02 hs20 (Or.inr hl)
            hk1' hk2' hM2b hM2d hcond').1 ⟨hx.1, hx.2.1⟩
          clear * - h2 hx; omega
        · have h2 := (k_pos_M2_c34 hb1 hc1 hcap' hm_tot hL1 hs02 hs20 (Or.inr hl)
            hk1' hk2' hM2b hM2d hcond').2 ⟨hx.1, hx.2.1⟩
          clear * - h2 hx; omega

private lemma k_pos_c2_bounds
    {m0 m1 m2 k b1 c1 k0 k1 k2 c2_0 c2_1 c2_2 : ℕ}
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hk_sum : k0 + k1 + k2 = k)
    (hk0 : 3 * k0 ≤ m0) (hk1' : 3 * k1 ≤ m1) (hk2' : 3 * k2 ≤ m2)
    (hco2 : b1 ≤ (m0 - 3 * k0) / 2 + (m1 - 3 * k1) / 2 + (m2 - 3 * k2) / 2)
    (hc2_1 : c2_1 = min b1 ((m1 - 3 * k1) / 2))
    (hc2_2 : c2_2 = min (b1 - c2_1) ((m2 - 3 * k2) / 2))
    (hc2_0 : c2_0 = b1 - c2_1 - c2_2) :
    let M1 := (m1 - 3 * k1) - c2_1
    let M2 := (m2 - 3 * k2) - c2_2
    (M1 + c2_1 + 3 * k1 = m1 ∧ M1 ≤ b1 + c1 ∧ c2_1 ≤ b1 ∧ 2 * c2_1 + 3 * k1 ≤ m1) ∧
    (M1 + c2_1 + 3 * k1 = m1 ∧ M2 + c2_2 + 3 * k2 = m2 ∧
     M1 + M2 ≤ b1 + c1 ∧ c2_1 + c2_2 ≤ b1 ∧
     2 * c2_1 + 3 * k1 ≤ m1 ∧ 2 * c2_2 + 3 * k2 ≤ m2) ∧
    (c2_1 = b1 ∨ 2 * M1 + 3 * k1 ≤ m1 + 1) ∧
    (c2_1 + c2_2 = b1 ∨ 2 * M2 + 3 * k2 ≤ m2 + 1) := by
  intro M1 M2
  have hc2_1b : c2_1 ≤ b1 ∧ 2 * c2_1 ≤ m1 - 3 * k1 ∧
      (c2_1 = b1 ∨ m1 - 3 * k1 ≤ 2 * c2_1 + 1) := by clear * - hc2_1; omega
  have hc2_2b : c2_2 ≤ b1 - c2_1 ∧ 2 * c2_2 ≤ m2 - 3 * k2 ∧
      (c2_1 + c2_2 = b1 ∨ m2 - 3 * k2 ≤ 2 * c2_2 + 1) := by clear * - hc2_2 hc2_1b; omega
  have hc2_0b : c2_0 = b1 - c2_1 - c2_2 ∧ 2 * c2_0 ≤ m0 - 3 * k0 := by
    clear * - hco2 hc2_0 hc2_1b hc2_2b; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [M1]; clear * - hm_tot hk_sum hk0 hk1' hk2' hc2_1b hc2_2b hc2_0b; omega
  · dsimp only [M1, M2]; clear * - hm_tot hk_sum hk0 hk1' hk2' hc2_1b hc2_2b hc2_0b; omega
  · dsimp only [M1]; clear * - hk1' hc2_1b; omega
  · dsimp only [M2]; clear * - hk2' hc2_1b hc2_2b; omega

private lemma k_pos_cond_norm {s0 s1 s2 m1 m2 k0 k1 k2 : ℕ}
    (hcond : k0 = 0 ∨
      (k1 + 1 ≥ min (m1 / 3) (s0 + s1) ∧ k2 + 1 ≥ min (m2 / 3) (s1 + s2)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ min (m1 / 3) (s0 + s1) = 0) ∨
                 (k2 = 0 ∧ min (m2 / 3) (s1 + s2) = 0)))) :
    k0 = 0 ∨
    ((m1 ≤ 3 * k1 + 5 ∨ s0 + s1 ≤ k1 + 1) ∧ (m2 ≤ 3 * k2 + 5 ∨ s1 + s2 ≤ k2 + 1)) ∨
    (k0 = 1 ∧ ((k1 = 0 ∧ (m1 ≤ 2 ∨ s0 + s1 = 0)) ∨ (k2 = 0 ∧ (m2 ≤ 2 ∨ s1 + s2 = 0)))) := by
  rcases hcond with h0 | ⟨h1, h2⟩ | ⟨hk01, h12⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨by clear * - h1; omega, by clear * - h2; omega⟩)
  · rcases h12 with ⟨hk1z, h1⟩ | ⟨hk2z, h2⟩
    · exact Or.inr (Or.inr ⟨hk01, Or.inl ⟨hk1z, by clear * - h1; omega⟩⟩)
    · exact Or.inr (Or.inr ⟨hk01, Or.inr ⟨hk2z, by clear * - h2; omega⟩⟩)

private lemma pillar1_k_pos_cap_abstract
    {s0 s1 s2 m0 m1 m2 k b1 c1 k0 k1 k2 c2_0 c2_1 c2_2 x12 x11 x22 x23 : ℕ}
    (hk1 : 1 ≤ k) (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hcap : k + b1 + c1 ≤ s0 + s1 + s2 - 1)
    (hm_tot : m0 + m1 + m2 = 3 * k + 2 * b1 + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ (s0 ≤ s2 + 1 ∧ c1 = 1) ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hk_sum : k0 + k1 + k2 = k)
    (hk0 : 3 * k0 ≤ m0 ∧ k0 ≤ s0 + s2)
    (hk1' : 3 * k1 ≤ m1 ∧ k1 ≤ s0 + s1)
    (hk2' : 3 * k2 ≤ m2 ∧ k2 ≤ s1 + s2)
    (hco2 : b1 ≤ (m0 - 3 * k0) / 2 + (m1 - 3 * k1) / 2 + (m2 - 3 * k2) / 2)
    (hc2_1 : c2_1 = min b1 ((m1 - 3 * k1) / 2))
    (hc2_2 : c2_2 = min (b1 - c2_1) ((m2 - 3 * k2) / 2))
    (hc2_0 : c2_0 = b1 - c2_1 - c2_2)
    (hx12 : x12 = min k1 (s1 - (k2 - s2)))
    (hx11 : x11 = k1 - x12)
    (hx22 : x22 = min k2 (s1 - x12))
    (hx23 : x23 = k2 - x22)
    (hcond : k0 = 0 ∨
      (k1 + 1 ≥ min (m1 / 3) (s0 + s1) ∧ k2 + 1 ≥ min (m2 / 3) (s1 + s2)) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ min (m1 / 3) (s0 + s1) = 0) ∨
                 (k2 = 0 ∧ min (m2 / 3) (s1 + s2) = 0)))) :
    let M1 := (m1 - 3 * k1) - c2_1
    let M2 := (m2 - 3 * k2) - c2_2
    let av1 := s1 - x12 - x22
    x11 ≤ s0 ∧ x23 ≤ s2 ∧ M1 ≤ (s0 - x11) + av1 ∧ M2 ≤ (s2 - x23) + av1 := by
  intro M1 M2 av1
  have hcap' : k + b1 + c1 + 1 ≤ s0 + s1 + s2 := by clear * - hk1 hb1 hc1 hcap; omega
  have hxc := k_pos_x_cases hk1'.2 hk2'.2 (by clear * - hk_sum hcap'; omega) hx12 hx11 hx22 hx23
  rcases k_pos_c2_bounds hm_tot hk_sum hk0.1 hk1'.1 hk2'.1 hco2 hc2_1 hc2_2 hc2_0 with
    ⟨hM1b, hM2b, hM1d, hM2d⟩
  have hcond' := k_pos_cond_norm hcond
  refine ⟨hxc.1, hxc.2.1, ?_, ?_⟩
  · refine k_pos_cap_M1 hb1 hc1 hcap' hm_tot hL1 hL2 hL3 hk_sum hk0 hk1' hk2' hM1b hM1d hcond' ?_
    rcases hxc.2.2 with h | h | h | h
    · exact Or.inl ⟨h.1, h.2.1, h.2.2.2⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩))
  · refine k_pos_cap_M2 hb1 hc1 hcap' hm_tot hL1 hL2 hL3 hk_sum hk0 hk1' hk2' hM2b hM2d hcond' ?_
    rcases hxc.2.2 with h | h | h | h
    · exact Or.inl ⟨h.1, h.2.2.1, h.2.2.2⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩))

private lemma pillar1_k_pos_cap_sum
    {s0 s1 s2 m0 m1 m2 b₁ c₁ k0 k1 k2 c2_1 c2_2 x12 x11 x22 x23 M0 M1 M2 lo hi x01 x03 : ℕ}
    (hk1' : 3 * k1 ≤ m1) (hk2' : 3 * k2 ≤ m2)
    (hc2_1 : c2_1 = min b₁ ((m1 - 3 * k1) / 2))
    (hc2_2 : c2_2 = min (b₁ - c2_1) ((m2 - 3 * k2) / 2))
    (hM0 : M0 = m0 - 3 * k0 - (b₁ - c2_1 - c2_2))
    (hM1 : M1 = m1 - 3 * k1 - c2_1) (hM2 : M2 = m2 - 3 * k2 - c2_2)
    (hlo : lo = k0 - (s2 - x23)) (hhi : hi = min k0 (s0 - x11)) (hlo_hi : lo ≤ hi)
    (hx01 : x01 = max lo (min hi ((s0 - x11) - (M0 + M1)))) (hx03 : x03 = k0 - x01)
    (hx_min : x12 + x22 = min (k1 + k2) s1)
    (hx_ok : x01 + x03 = k0 ∧ x11 + x12 = k1 ∧ x22 + x23 = k2 ∧
             x01 + x11 ≤ s0 ∧ x12 + x22 ≤ s1 ∧ x03 + x23 ≤ s2)
    (hMsum : M0 + M1 + M2 = b₁ + c₁)
    (h1 : M1 ≤ (s0 - x11) + (s1 - x12 - x22)) (h2 : M2 ≤ (s2 - x23) + (s1 - x12 - x22))
    (hsum_s : k0 + b₁ + c₁ + 1 ≤ (s0 - x11) + (s1 - (x12 + x22)) + (s2 - x23))
    (hL4w : m0 = 3 * k0 ∨ s1 ≤ 1 ∨ 3 * s1 ≤ m1 + m2 + 4) :
    b₁ + c₁ ≤
      min (s0 - (x01 + x11)) (M0 + M1) + min (s1 - (x12 + x22)) (M1 + M2) +
      min (s2 - (x03 + x23)) (M2 + M0) := by
  have hm_le : ∀ a b : ℕ, (a ≤ b ∧ min a b = a) ∨ (b ≤ a ∧ min a b = b) := fun a b =>
    if h : a ≤ b then Or.inl ⟨h, by omega⟩ else Or.inr ⟨by omega, by omega⟩
  have hx01_c : (x01 = lo ∧ (hi ≤ lo ∨ s0 - x11 - (M0 + M1) ≤ lo)) ∨
      (x01 = hi ∧ lo ≤ hi ∧ hi ≤ s0 - x11 - (M0 + M1)) ∨
      (x01 = s0 - x11 - (M0 + M1) ∧ lo ≤ x01 ∧ x01 ≤ hi) := by
    clear * - hlo_hi hx01; omega
  have hhi_c : (hi = k0 ∧ k0 ≤ s0 - x11) ∨ (hi = s0 - x11 ∧ s0 - x11 ≤ k0) := by
    clear * - hhi; omega
  have hM0_cap : k0 + b₁ + c₁ ≤ (s0 - x11) + (M1 + M2) + (s2 - x23) := by
    have hc2_leM : c2_1 ≤ M1 ∧ c2_2 ≤ M2 ∧ 3 * k1 + c2_1 + M1 = m1 ∧
        3 * k2 + c2_2 + M2 = m2 := by
      clear * - hc2_1 hc2_2 hM1 hM2 hk1' hk2'; omega
    rcases hL4w with h4 | h4 | h4
    · clear * - h4 hM0 hMsum hlo_hi hlo hhi hx_ok; omega
    · clear * - h4 hsum_s hx_ok; omega
    · clear * - h4 hc2_leM hsum_s hx_min hx_ok; omega
  rcases hm_le (s0 - (x01 + x11)) (M0 + M1) with ⟨p0, e0⟩ | ⟨p0, e0⟩ <;>
    rcases hm_le (s1 - (x12 + x22)) (M1 + M2) with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
    rcases hm_le (s2 - (x03 + x23)) (M2 + M0) with ⟨p2, e2⟩ | ⟨p2, e2⟩ <;>
    rw [e0, e1, e2]
  · clear * - hsum_s hx_ok; omega
  · rcases hx01_c with hx | hx | hx <;> rcases hhi_c with hh | hh <;>
      (clear * - hx hh p0 p2 hlo hx03 h1 hMsum hsum_s hx_ok; omega)
  · clear * - hM0_cap hx_ok; omega
  · clear * - hMsum; omega
  · rcases hx01_c with hx | hx | hx <;> rcases hhi_c with hh | hh <;>
      (clear * - hx hh p0 p2 hlo hx03 h2 hMsum hsum_s hx_ok; omega)
  · clear * - hMsum; omega
  · clear * - hMsum; omega
  · clear * - hMsum; omega

private lemma pillar1_k_pos_build
    {d p q t s rb rc a₃ c₃ b₁ c₁ M k sd l1 l2 l3 k0 k1 k2 : ℕ} {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdA : p + q + t + s = d)
    (hk1 : 1 ≤ k) (hsd1 : 1 ≤ sd) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3) (hM : M = l1 + l2 + l3 - 2)
    (hk_rel : M + k = rb ∧ sd + k = s ∧ 1 + sd + 2 * k + (b₁ + c₁) = a₃ ∧
              1 + sd = c₃ ∧ M + 2 * k + b₁ = rc ∧ k + sd + (b₁ + c₁) ≤ M - 1)
    (hF0 : l1 + l3 - 1 ≤ t) (hF1 : l1 + l2 - 1 ≤ p) (hF2 : l2 + l3 - 1 ≤ q)
    (hm_tot : (t - (l1 + l3 - 1)) + (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) =
      3 * k + 2 * b₁ + c₁)
    (hL1 : (p - (l1 + l2 - 1)) + (l1 - 1) ≤ (q - (l2 + l3 - 1)) + (l3 - 1) ∧
           (q - (l2 + l3 - 1)) + (l2 - 1) ≤ (t - (l1 + l3 - 1)) + (l1 - 1))
    (hL2 : (l1 - 1 ≤ l3 - 1 ∨ (l1 - 1 ≤ l3 - 1 + 1 ∧ c₁ = 1) ∨ q - (l2 + l3 - 1) = 0) ∧
           (l3 - 1 ≤ l1 - 1 + 1 ∨ p - (l1 + l2 - 1) = 0))
    (hL3 : (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) ≤ 3 * (l2 - 1) + 3 ∨
           ((l1 - 1 = 0 ∨ q - (l2 + l3 - 1) = 0) ∧ (l3 - 1 = 0 ∨ p - (l1 + l2 - 1) = 0)) ∨
           (l1 - 1) + (l3 - 1) ≤ 2 * (l2 - 1) + 2)
    (hL4w : t - (l1 + l3 - 1) = 3 * k0 ∨ l2 - 1 ≤ 1 ∨
            3 * (l2 - 1) ≤ (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) + 4)
    (hk_sum : k0 + k1 + k2 = k)
    (hk0 : 3 * k0 ≤ t - (l1 + l3 - 1) ∧ k0 ≤ (l1 - 1) + (l3 - 1))
    (hk1' : 3 * k1 ≤ p - (l1 + l2 - 1) ∧ k1 ≤ (l1 - 1) + (l2 - 1))
    (hk2' : 3 * k2 ≤ q - (l2 + l3 - 1) ∧ k2 ≤ (l2 - 1) + (l3 - 1))
    (hco2 : b₁ ≤ (t - (l1 + l3 - 1) - 3 * k0) / 2 +
                 (p - (l1 + l2 - 1) - 3 * k1) / 2 +
                 (q - (l2 + l3 - 1) - 3 * k2) / 2)
    (hcond : k0 = 0 ∨
      (k1 + 1 ≥ min ((p - (l1 + l2 - 1)) / 3) ((l1 - 1) + (l2 - 1)) ∧
       k2 + 1 ≥ min ((q - (l2 + l3 - 1)) / 3) ((l2 - 1) + (l3 - 1))) ∨
      (k0 = 1 ∧ ((k1 = 0 ∧ min ((p - (l1 + l2 - 1)) / 3) ((l1 - 1) + (l2 - 1)) = 0) ∨
                 (k2 = 0 ∧ min ((q - (l2 + l3 - 1)) / 3) ((l2 - 1) + (l3 - 1)) = 0)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨s0, hs0⟩ : ∃ x, x = l1 - 1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = l3 - 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨c2_1, hc2_1⟩ : ∃ x, x = min b₁ ((m1 - 3 * k1) / 2) := ⟨_, rfl⟩
  obtain ⟨c2_2, hc2_2⟩ : ∃ x, x = min (b₁ - c2_1) ((m2 - 3 * k2) / 2) := ⟨_, rfl⟩
  obtain ⟨c2_0, hc2_0⟩ : ∃ x, x = b₁ - c2_1 - c2_2 := ⟨_, rfl⟩
  obtain ⟨x12, hx12⟩ : ∃ x, x = min k1 (s1 - (k2 - s2)) := ⟨_, rfl⟩
  obtain ⟨x11, hx11⟩ : ∃ x, x = k1 - x12 := ⟨_, rfl⟩
  obtain ⟨x22, hx22⟩ : ∃ x, x = min k2 (s1 - x12) := ⟨_, rfl⟩
  obtain ⟨x23, hx23⟩ : ∃ x, x = k2 - x22 := ⟨_, rfl⟩
  have hcap_ab := pillar1_k_pos_cap_abstract (s0 := s0) (s1 := s1) (s2 := s2)
    (m0 := m0) (m1 := m1) (m2 := m2) (k := k) (b1 := b₁) (c1 := c₁)
    (k0 := k0) (k1 := k1) (k2 := k2) (c2_0 := c2_0) (c2_1 := c2_1) (c2_2 := c2_2)
    (x12 := x12) (x11 := x11) (x22 := x22) (x23 := x23)
    hk1 hb1 hc1 (by clear * - hsd1 hk_rel hM hl1 hl2 hl3 hs0 hs1 hs2; omega)
    (by rw [hm0, hm1, hm2]; exact hm_tot)
    (by rw [hm0, hm1, hm2, hs0, hs1, hs2]; exact hL1)
    (by rw [hm1, hm2, hs0, hs2]; exact hL2)
    (by rw [hm1, hm2, hs0, hs1, hs2]; exact hL3)
    hk_sum (by rw [hm0, hs0, hs2]; exact hk0) (by rw [hm1, hs0, hs1]; exact hk1')
    (by rw [hm2, hs1, hs2]; exact hk2') (by rw [hm0, hm1, hm2]; exact hco2)
    hc2_1 hc2_2 hc2_0 hx12 hx11 hx22 hx23 (by rw [hm1, hm2, hs0, hs1, hs2]; exact hcond)
  obtain ⟨M0, hM0⟩ : ∃ x, x = m0 - 3 * k0 - c2_0 := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ x, x = m1 - 3 * k1 - c2_1 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ x, x = m2 - 3 * k2 - c2_2 := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ x, x = k0 - (s2 - x23) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ x, x = min k0 (s0 - x11) := ⟨_, rfl⟩
  obtain ⟨x01, hx01⟩ : ∃ x, x = max lo (min hi ((s0 - x11) - (M0 + M1))) := ⟨_, rfl⟩
  obtain ⟨x03, hx03⟩ : ∃ x, x = k0 - x01 := ⟨_, rfl⟩
  have hx_min : x12 + x22 = min (k1 + k2) s1 ∧ x11 + x12 = k1 ∧ x22 + x23 = k2 ∧
      x12 + x22 ≤ s1 := by
    clear * - hk1' hk2' hx12 hx11 hx22 hx23 hs0 hs1 hs2; omega
  have hlo_hi : lo ≤ hi := by
    clear * - hlo hhi hx_min hk0 hk_sum hk_rel hM hl1 hl2 hl3 hs0 hs1 hs2 hcap_ab; omega
  have hx_ok : x01 + x03 = k0 ∧ x11 + x12 = k1 ∧ x22 + x23 = k2 ∧
      x01 + x11 ≤ s0 ∧ x12 + x22 ≤ s1 ∧ x03 + x23 ≤ s2 := by
    have hx_rest := hx_min.2
    clear * - hlo hhi hlo_hi hx01 hx03 hx_rest hcap_ab; omega
  have hc2_1b : c2_1 ≤ b₁ ∧ 2 * c2_1 ≤ m1 - 3 * k1 := by clear * - hc2_1; omega
  have hc2_2b : c2_2 ≤ b₁ - c2_1 ∧ 2 * c2_2 ≤ m2 - 3 * k2 := by clear * - hc2_2; omega
  have hc2_0b : c2_0 = b₁ - c2_1 - c2_2 ∧ 2 * c2_0 ≤ m0 - 3 * k0 := by
    have hq : b₁ ≤ (m0 - 3 * k0) / 2 + (m1 - 3 * k1) / 2 + (m2 - 3 * k2) / 2 := by
      rw [hm0, hm1, hm2]; exact hco2
    have h1 : c2_1 = b₁ ∨ m1 - 3 * k1 ≤ 2 * c2_1 + 1 := by clear * - hc2_1; omega
    have h2 : c2_1 + c2_2 = b₁ ∨ m2 - 3 * k2 ≤ 2 * c2_2 + 1 := by clear * - hc2_2 hc2_1b; omega
    clear * - hq hc2_0 hc2_1b hc2_2b h1 h2; omega
  have hMsum : M0 + M1 + M2 = b₁ + c₁ := by
    have hm_t : m0 + m1 + m2 = 3 * k + 2 * b₁ + c₁ := by rw [hm0, hm1, hm2]; exact hm_tot
    clear * - hM0 hM1 hM2 hm_t hk_sum hk0 hk1' hk2' hm0 hm1 hm2 hc2_1b hc2_2b hc2_0b; omega
  have hsum_s : k0 + b₁ + c₁ + 1 ≤ (s0 - x11) + (s1 - (x12 + x22)) + (s2 - x23) := by
    clear * - hsd1 hk_sum hk_rel hM hl1 hl2 hl3 hs0 hs1 hs2 hx_ok; omega
  have hcap_s := pillar1_k_pos_cap_sum (by rw [hm1]; exact hk1'.1) (by rw [hm2]; exact hk2'.1)
    hc2_1 hc2_2 (by rw [← hc2_0]; exact hM0) hM1 hM2 hlo hhi hlo_hi hx01 hx03 hx_min.1 hx_ok
    hMsum (by rw [hM1]; exact hcap_ab.2.2.1) (by rw [hM2]; exact hcap_ab.2.2.2) hsum_s
    (by rw [hm0, hs1, hm1, hm2]; exact hL4w)
  exact pillar1_k_pos_from_k (M := M) (l1 := l1) (l2 := l2) (l3 := l3)
    (k0 := k0) (k1 := k1) (k2 := k2)
    (c2_0 := c2_0) (c2_1 := c2_1) (c2_2 := c2_2)
    (x01 := x01) (x11 := x11) (x12 := x12) (x22 := x22) (x03 := x03) (x23 := x23)
    ha_eq hb_eq hc_eq hdA hl1 hl2 hl3 hM hk_rel
    (by clear * - hF0 hk0; omega) (by clear * - hF1 hk1'; omega) (by clear * - hF2 hk2'; omega)
    hk_sum (by clear * - hm_tot hk_sum hk0 hk1' hk2'; omega)
    (by rw [← hm0, ← hm1, ← hm2]; clear * - hc2_1b hc2_2b hc2_0b; omega)
    (by rw [← hs0, ← hs1, ← hs2]; exact hx_ok)
    (by rw [← hs0, ← hs1, ← hs2, ← hm0, ← hm1, ← hm2, ← hM0, ← hM1, ← hM2]; exact hcap_s)

private lemma pillar1_k_pos_candB
    {d p q t s rb rc a₃ c₃ b₁ c₁ M k sd l1 l2 l3 k0' k1' k2' : ℕ} {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdA : p + q + t + s = d)
    (hk1 : 1 ≤ k) (hsd1 : 1 ≤ sd) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hc1_eq : c₁ = 1)
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (_hl3 : 1 ≤ l3) (hM_eq : M = l1 + l2 + l3 - 2)
    (hk_rel : M + k = rb ∧ sd + k = s ∧ 1 + sd + 2 * k + (b₁ + c₁) = a₃ ∧
              1 + sd = c₃ ∧ M + 2 * k + b₁ = rc ∧ k + sd + (b₁ + c₁) ≤ M - 1)
    (hF0 : l1 + l3 - 1 ≤ t) (hF1 : l1 + l2 - 1 ≤ p) (hF2 : l2 + l3 - 1 ≤ q)
    (hm_tot : (t - (l1 + l3 - 1)) + (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) =
      3 * k + 2 * b₁ + c₁)
    (hL1 : (p - (l1 + l2 - 1)) + (l1 - 1) ≤ (q - (l2 + l3 - 1)) + (l3 - 1) ∧
           (q - (l2 + l3 - 1)) + (l2 - 1) ≤ (t - (l1 + l3 - 1)) + (l1 - 1))
    (hL2 : (l1 - 1 ≤ l3 - 1 ∨ q - (l2 + l3 - 1) = 0) ∧
           (l3 - 1 ≤ l1 - 1 + 1 ∨ p - (l1 + l2 - 1) = 0))
    (hL3 : (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) ≤ 3 * (l2 - 1) + 3 ∨
           ((l1 - 1 = 0 ∨ q - (l2 + l3 - 1) = 0) ∧ (l3 - 1 = 0 ∨ p - (l1 + l2 - 1) = 0)) ∨
           (l1 - 1) + (l3 - 1) ≤ 2 * (l2 - 1) + 2)
    (hm1_pos : 1 ≤ p - (l1 + l2 - 1)) (hl3_b : max 1 (M + 1 - p) < l3)
    (hL4w' : t - (l1 + l3 - 1) + 1 = 3 * k0' ∨ l2 ≤ 1 ∨
             3 * l2 ≤ (p - (l1 + l2 - 1) - 1) + (q - (l2 + l3 - 1)) + 4)
    (hk_sum : k0' + k1' + k2' = k)
    (hk0' : 3 * k0' ≤ (t - (l1 + l3 - 1)) + 1 ∧ k0' ≤ (l1 - 1) + (l3 - 2))
    (hk1' : 3 * k1' ≤ (p - (l1 + l2 - 1)) - 1 ∧ k1' ≤ (l1 - 1) + l2)
    (hk2' : 3 * k2' ≤ q - (l2 + l3 - 1) ∧ k2' ≤ l2 + (l3 - 2))
    (hco2' : b₁ ≤ (t - (l1 + l3 - 1) + 1 - 3 * k0') / 2 +
                  (p - (l1 + l2 - 1) - 1 - 3 * k1') / 2 +
                  (q - (l2 + l3 - 1) - 3 * k2') / 2)
    (hcond' : k0' = 0 ∨
      (k1' + 1 ≥ min ((p - (l1 + l2 - 1) - 1) / 3) ((l1 - 1) + l2) ∧
       k2' + 1 ≥ min ((q - (l2 + l3 - 1)) / 3) (l2 + (l3 - 2)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hl3_ge2 : 2 ≤ l3 := by clear * - hl3_b; omega
  have hm0B : t - (l1 + (l3 - 1) - 1) = (t - (l1 + l3 - 1)) + 1 := by
    clear * - hl1 hl3_ge2 hF0; omega
  have hm1B : p - (l1 + (l2 + 1) - 1) = (p - (l1 + l2 - 1)) - 1 := by
    clear * - hl1 hl2 hF1 hm1_pos; omega
  have hm2B : q - (l2 + 1 + (l3 - 1) - 1) = q - (l2 + l3 - 1) := by
    clear * - hl2 hl3_ge2 hF2; omega
  have hs1B : l2 + 1 - 1 = l2 := Nat.add_sub_cancel l2 1
  have hs2B : l3 - 1 - 1 = l3 - 2 := rfl
  exact pillar1_k_pos_build (l1 := l1) (l2 := l2 + 1) (l3 := l3 - 1)
    (k0 := k0') (k1 := k1') (k2 := k2') ha_eq hb_eq hc_eq hdA hk1 hsd1 hb1 hc1
    hl1 (Nat.succ_le_succ (Nat.zero_le _)) (by clear * - hl3_ge2; omega) (by clear * - hM_eq hl1 hl2 hl3_ge2; omega)
    hk_rel (by clear * - hF0 hl1 hl3_ge2; omega) (by clear * - hF1 hm1_pos hl1 hl2; omega)
    (by clear * - hF2 hl2 hl3_ge2; omega)
    (by rw [hm0B, hm1B, hm2B]; clear * - hm_tot hm1_pos; omega)
    (by rw [hm0B, hm1B, hm2B, hs1B, hs2B]; clear * - hL1 hm1_pos hl2 hl3_ge2; omega)
    ⟨by rw [hm2B, hs2B]
        rcases hL2.1 with h | h
        · exact Or.inr (Or.inl ⟨by clear * - h hl3_ge2; omega, hc1_eq⟩)
        · exact Or.inr (Or.inr h),
     by rw [hm1B, hs2B]
        rcases hL2.2 with h | h
        · exact Or.inl (by clear * - h hl3_ge2; omega)
        · exfalso; clear * - h hm1_pos; omega⟩
    (by rw [hm1B, hm2B, hs1B, hs2B]
        rcases hL3 with hL3a | hL3b | hL3c
        · exact Or.inl (by clear * - hL3a hl2 hm1_pos; omega)
        · exfalso; clear * - hL3b hm1_pos hl3_ge2; omega
        · exact Or.inr (Or.inr (by clear * - hL3c hl2 hl3_ge2; omega)))
    (by rw [hm0B, hm1B, hm2B, hs1B]; exact hL4w')
    hk_sum
    (by rw [hm0B, hs2B]; exact hk0')
    (by rw [hm1B, hs1B]; exact hk1')
    (by rw [hm2B, hs1B, hs2B]; exact hk2')
    (by rw [hm0B, hm1B, hm2B]; exact hco2')
    (by rw [hm1B, hm2B, hs1B, hs2B]; exact hcond'.imp_right Or.inl)

private lemma h2r1_h1_s3_pillar123_k_pos {d p q t s rb rc a₃ c₃ b₁ c₁ : ℕ} {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hdA : p + q + t + s = d)
    (hrb3 : 3 ≤ rb) (hrb_rc : rb ≤ rc)
    (ha3_ge2 : 2 ≤ a₃) (ha3_le : a₃ ≤ rb) (hc3_ge2 : 2 ≤ c₃) (hc3_lt : c₃ ≤ s)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdB : 2 * rb + a₃ + b₁ = d) (hdC : 2 * rc + c₃ + c₁ = d)
    (heuler_f : p + q + t = rb + b₁ + rc + c₁ + 1)
    (hnot3A : ¬ (p + q - 1 ≤ rb - (s - (c₃ - 1)) ∧ p + q - 1 ≤ t)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hs1; have _ := hrb3; have _ := hrb_rc; have _ := ha3_ge2
  obtain ⟨sd, hsd⟩ : ∃ x, x = c₃ - 1 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ x, x = s - sd := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ x, x = rb - k := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by clear * - hsd hk hc3_ge2 hc3_lt; omega
  have hsd1 : 1 ≤ sd := by clear * - hsd hc3_ge2; omega
  have hk_rel : M + k = rb ∧ sd + k = s ∧ 1 + sd + 2 * k + (b₁ + c₁) = a₃ ∧
      1 + sd = c₃ ∧ M + 2 * k + b₁ = rc ∧ k + sd + (b₁ + c₁) ≤ M - 1 := by
    clear * - hsd hk hM ha3_le hc3_ge2 hc3_lt hb1 hc1 hdA hdB hdC heuler_f; omega
  have hM4 : 4 ≤ M := by clear * - hk1 hsd1 hb1 hc1 hk_rel; omega
  have heuler_M : p + q + t = 2 * M + 1 + 3 * k + 2 * b₁ + c₁ := by
    clear * - hk_rel heuler_f; omega
  have hpq_M : M + 2 ≤ p + q := by clear * - hnot3A heuler_M hp2 hq3 hk_rel; omega
  rcases pillar1_one_hi2_geom_gen (Or.inl rfl) hM4 hp2 hpq hq3 hqt
      (by clear * - heuler_M; omega) hpq_M with
    ⟨l1, l2, l3, hl1, hl2, hl3, hl_sum, hF0, hF1, hF2, hL1, hL2, hL3, hL4, hl3_gt⟩
  rw [show (4 : ℕ) - 1 = 3 from rfl] at hL3 hL4
  obtain ⟨s0, hs0⟩ : ∃ x, x = l1 - 1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1'⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = l3 - 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  have hm_tot : m0 + m1 + m2 = 3 * k + 2 * b₁ + c₁ := by
    clear * - hm0 hm1 hm2 hF0 hF1 hF2 hl_sum heuler_M hl1 hl2 hl3; omega
  obtain ⟨u0, hu0⟩ : ∃ x, x = min (m0 / 3) (s0 + s2) := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ x, x = min (m1 / 3) (s0 + s1) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ x, x = min (m2 / 3) (s1 + s2) := ⟨_, rfl⟩
  have hM_eq : M = l1 + l2 + l3 - 2 := by clear * - hl_sum hl1 hl2 hl3; omega
  by_cases husum : k ≤ u0 + u1 + u2
  · obtain ⟨k1, hk1_d⟩ : ∃ x, x = min k u1 := ⟨_, rfl⟩
    obtain ⟨k2, hk2_d⟩ : ∃ x, x = min (k - k1) u2 := ⟨_, rfl⟩
    obtain ⟨k0, hk0_d⟩ : ∃ x, x = k - k1 - k2 := ⟨_, rfl⟩
    have hkb : k0 ≤ u0 ∧ k1 ≤ u1 ∧ k2 ≤ u2 ∧ k0 + k1 + k2 = k ∧
        (k0 = 0 ∨ (k1 = u1 ∧ k2 = u2)) := by
      clear * - husum hk1_d hk2_d hk0_d; omega
    have h3 : 3 * k0 ≤ m0 ∧ 3 * k1 ≤ m1 ∧ 3 * k2 ≤ m2 ∧
        k0 ≤ s0 + s2 ∧ k1 ≤ s0 + s1 ∧ k2 ≤ s1 + s2 := by
      clear * - hkb hu0 hu1 hu2; omega
    by_cases hpar : b₁ ≤ (m0 - 3 * k0) / 2 + (m1 - 3 * k1) / 2 + (m2 - 3 * k2) / 2
    · exact pillar1_k_pos_build ha_eq hb_eq hc_eq hdA hk1 hsd1 hb1 hc1 hl1 hl2 hl3 hM_eq hk_rel
        hF0 hF1 hF2 (by rw [← hm0, ← hm1, ← hm2]; exact hm_tot) hL1
        ⟨hL2.1.imp_right Or.inr, hL2.2⟩ hL3
        (by
          rcases hL4 with h0 | h1 | h2
          · exact Or.inl (by clear * - h0 h3 hm0; omega)
          · exact Or.inr (Or.inl (by clear * - h1; omega))
          · exact Or.inr (Or.inr (by clear * - h2; omega))) hkb.2.2.2.1
        (by clear * - h3 hm0 hs0 hs2; omega)
        (by clear * - h3 hm1 hs0 hs1'; omega)
        (by clear * - h3 hm2 hs1' hs2; omega)
        (by rw [← hm0, ← hm1, ← hm2]; exact hpar)
        (by rw [← hm1, ← hm2, ← hs0, ← hs1', ← hs2, ← hu1, ← hu2]
            exact hkb.2.2.2.2.imp_right (fun ⟨h1, h2⟩ =>
              Or.inl ⟨by clear * - h1; omega, by clear * - h2; omega⟩))
    · have hao : c₁ = 1 ∧ (m0 - 3 * k0) % 2 = 1 ∧ (m1 - 3 * k1) % 2 = 1 ∧ (m2 - 3 * k2) % 2 = 1 := by
        clear * - hpar hm_tot h3 hc1 hkb; omega
      have hm1_pos : 1 ≤ m1 := by clear * - h3 hao; omega
      have hl3_b : max 1 (M + 1 - p) < l3 := hl3_gt (by rw [← hm1]; exact hm1_pos)
      have hk0_lt : k0 ≤ s0 + (s2 - 1) := by
        by_cases hk0z : k0 = 0
        · rw [hk0z]; exact Nat.zero_le _
        · have h12 : k1 = u1 ∧ k2 = u2 := by clear * - hkb hk0z; omega
          have hm0_pos : 1 ≤ m0 := by clear * - h3 hk0z; omega
          rcases hL4 with hm0z | hs1z | h3s1
          · rw [← hm0] at hm0z; clear * - hm0z hm0_pos; omega
          · rw [← hs1'] at hs1z
            clear * - hs1z hk_rel hsd1 hb1 hc1 hM_eq hl1 hl2 hl3 hs0 hs1' hs2 hkb; omega
          · have h3s1' := h3s1.2
            rw [← hm1, ← hm2, ← hs1'] at h3s1'
            clear * - h3s1' h12 hu1 hu2 hkb h3 hao hm_tot hk_rel hsd1 hb1 hc1 hM_eq
              hl1 hl2 hl3 hs0 hs1' hs2; omega
      exact pillar1_k_pos_candB ha_eq hb_eq hc_eq hdA hk1 hsd1 hb1 hc1 hao.1
        hl1 hl2 hl3 hM_eq hk_rel hF0 hF1 hF2
        (by rw [← hm0, ← hm1, ← hm2]; exact hm_tot) hL1 hL2 hL3
        (by rw [← hm1]; exact hm1_pos) hl3_b
        (by
          rcases hL4 with h0 | h1 | h2
          · exfalso; rw [← hm0] at h0; clear * - h0 h3 hao; omega
          · exact Or.inr (Or.inl (by clear * - h1 hl2; omega))
          · exact Or.inr (Or.inr (by clear * - h2 hm1 hm1_pos hl2; omega)))
        hkb.2.2.2.1
        (by rw [← hm0]; clear * - h3 hk0_lt hs0 hs2 hl3_b; omega)
        (by rw [← hm1]; clear * - h3 hao hs0 hs1' hl2; omega)
        (by rw [← hm2]; clear * - h3 hs1' hs2 hl2 hl3_b; omega)
        (by rw [← hm0, ← hm1, ← hm2]; clear * - hm_tot h3 hao hkb; omega)
        (by
          rw [← hm1, ← hm2]
          rcases hkb.2.2.2.2 with h0 | ⟨h1, h2⟩
          · exact Or.inl h0
          · exact Or.inr ⟨by clear * - h1 hu1 hs0 hs1' hl2; omega,
              by clear * - h2 hu2 hs1' hs2 hl2 hl3_b; omega⟩)
  · have huf := k_pos_u_sum_B hk1 hb1 hc1
      (by clear * - hsd1 hk_rel hM_eq hl1 hl2 hl3 hs0 hs1' hs2; omega) hm_tot
      (by rw [hm0, hm1, hm2, hs0, hs1', hs2]; exact hL1)
      (by rw [hm1, hm2, hs0, hs2]; exact hL2)
      (by rw [hm1, hm2, hs0, hs1', hs2]; exact hL3)
      (by rw [hm0, hm1, hm2, hs0, hs1', hs2]; exact hL4) hu0 hu1 hu2 husum
    have hm1_pos : 1 ≤ m1 := by clear * - huf; omega
    have hl3_b : max 1 (M + 1 - p) < l3 := hl3_gt (by rw [← hm1]; exact hm1_pos)
    exact pillar1_k_pos_candB ha_eq hb_eq hc_eq hdA hk1 hsd1 hb1 hc1 huf.2.2.2.2.1
      hl1 hl2 hl3 hM_eq hk_rel hF0 hF1 hF2
      (by rw [← hm0, ← hm1, ← hm2]; exact hm_tot) hL1 hL2 hL3
      (by rw [← hm1]; exact hm1_pos) hl3_b
      (Or.inl (by rw [← hm0]; clear * - huf; omega))
      huf.2.2.2.2.2.2.2.2.1
      (by rw [← hm0]; clear * - huf hs0 hs2 hl3_b; omega)
      (by rw [← hm1]; clear * - huf hu1 hs0 hs1' hl2; omega)
      (by rw [← hm2]; clear * - huf hu2 hs1' hs2 hl2 hl3_b; omega)
      (by rw [← hm0, ← hm1, ← hm2]; clear * - huf; omega)
      (Or.inr (by rw [← hm1, ← hm2]
                  exact ⟨by clear * - huf hu1 hs0 hs1' hl2; omega,
                    by clear * - huf hu2 hs1' hs2 hl2 hl3_b; omega⟩))

private lemma box_g_eq (b c s cap : ℕ) :
    min (min (min b (min cap s)) (min c (min cap s))) (cap / 2) =
      min (min b c) (min s (cap / 2)) := by
  apply Nat.le_antisymm
  · refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨?_, ?_⟩, Nat.le_min.mpr ⟨?_, Nat.min_le_right _ _⟩⟩
    · exact Nat.le_trans (Nat.min_le_left _ _)
        (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
    · exact Nat.le_trans (Nat.min_le_left _ _)
        (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
    · exact Nat.le_trans (Nat.min_le_left _ _)
        (Nat.le_trans (Nat.min_le_left _ _)
          (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)))
  · have hhalf : cap / 2 ≤ cap := by omega
    refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨?_, Nat.le_min.mpr ⟨?_, ?_⟩⟩,
      Nat.le_min.mpr ⟨?_, Nat.le_min.mpr ⟨?_, ?_⟩⟩⟩, ?_⟩
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) hhalf)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) hhalf)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

private lemma box_w_ge (b c s cap : ℕ) :
    min cap (min (min (2 * b) (2 * s)) (min (b + c) (s + c))) ≤
      min (min b (min cap s) +
        min (min (min b (min cap s)) (min c (min cap s))) (cap / 2)) cap := by
  rw [box_g_eq b c s cap]
  have hcb := min3_cases b cap s
  have hg := min4_cases b c s (cap / 2)
  have hle_cb : min (min b c) (min s (cap / 2)) ≤ min b (min cap s) := by
    have hhalf : cap / 2 ≤ cap := by omega
    refine Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
      Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_right _ _) hhalf),
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩⟩
  refine Nat.le_min.mpr ⟨?_, Nat.min_le_left _ _⟩
  rcases hg with eg | eg | eg | eg
  · rw [eg]
    rcases hcb with eb | eb | eb <;> rw [eb]
    · exact Nat.le_trans (Nat.min_le_right _ _)
        (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega)))
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
    · rw [eg] at hle_cb; rw [eb] at hle_cb
      exact Nat.le_trans (Nat.min_le_right _ _)
        (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega)))
  · rw [eg]
    rcases hcb with eb | eb | eb <;> rw [eb]
    · exact Nat.le_trans (Nat.min_le_right _ _)
        (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
    · exact Nat.le_trans (Nat.min_le_right _ _)
        (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
  · rw [eg]
    rcases hcb with eb | eb | eb <;> rw [eb]
    · rw [eg] at hle_cb; rw [eb] at hle_cb
      exact Nat.le_trans (Nat.min_le_right _ _)
        (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) (by omega)))
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
    · exact Nat.le_trans (Nat.min_le_right _ _)
        (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) (by omega)))
  · rw [eg] at hle_cb ⊢
    by_cases hev : cap ≤ min b (min cap s) + cap / 2
    · exact Nat.le_trans (Nat.min_le_left _ _) hev
    · have heq : min b (min cap s) = cap / 2 := by omega
      rcases hcb with eb | eb | eb
      · rw [eb] at heq
        exact Nat.le_trans (Nat.min_le_right _ _)
          (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_left _ _) (by omega)))
      · omega
      · rw [eb] at heq
        exact Nat.le_trans (Nat.min_le_right _ _)
          (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) (by omega)))

private lemma box_w_from_pairs {B C M0 M1 M2 cb0 cb1 cb2 g0 g1 g2 w0 w1 w2 : ℕ}
    (hsum : M0 + M1 + M2 = B + C)
    (hB : B ≤ cb0 + cb1 + cb2) (hC : C ≤ g0 + g1 + g2)
    (hw0 : w0 = min (cb0 + g0) (M0 + M1))
    (hw1 : w1 = min (cb1 + g1) (M1 + M2))
    (hw2 : w2 = min (cb2 + g2) (M2 + M0))
    (hp0 : M2 ≤ w1 + w2) (hp1 : M0 ≤ w2 + w0) (hp2 : M1 ≤ w0 + w1) :
    B + C ≤ w0 + w1 + w2 := by
  rcases min2_cases (cb0 + g0) (M0 + M1) with e0 | e0
  · rcases min2_cases (cb1 + g1) (M1 + M2) with e1 | e1
    · rcases min2_cases (cb2 + g2) (M2 + M0) with e2 | e2
      · rw [hw0, hw1, hw2, e0, e1, e2]; clear * - hB hC; omega
      · rw [hw2, e2]; clear * - hsum hp2; omega
    · rw [hw1, e1]; clear * - hsum hp1; omega
  · rw [hw0, e0]; clear * - hsum hp0; omega

private lemma box_le_pair {B C c1 s1 s2 co0 co1 co2 e0 e1 e2 : ℕ}
    (hCB : C ≤ B) (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hfc2 : co2 ≤ s1 + s2) (hF1b : e2 + co2 ≤ 2 * (s1 + s2))
    (hF4a : 2 * co0 + (e2 + co2) ≤ 2 * B + 2 * s2)
    (hF4b : 2 * co1 + (e2 + co2) ≤ 2 * B + 2 * s1) :
    let u1 := min (min (2 * (B - co0)) (2 * s1)) (min ((B - co0) + (e1 + e2)) (s1 + (e1 + e2)))
    let u2 := min (min (2 * (B - co1)) (2 * s2)) (min ((B - co1) + (e2 + e0)) (s2 + (e2 + e0)))
    e2 + co2 ≤ min ((e1 + co1) + (e2 + co2)) u1 + min ((e2 + co2) + (e0 + co0)) u2 := by
  intro u1 u2
  rcases min2_cases ((e1 + co1) + (e2 + co2)) u1 with e1' | e1'
  · rw [e1']; omega
  · rcases min2_cases ((e2 + co2) + (e0 + co0)) u2 with e2' | e2'
    · rw [e2']; omega
    · rw [e1', e2']
      rcases min4_cases (2 * (B - co0)) (2 * s1) ((B - co0) + (e1 + e2)) (s1 + (e1 + e2))
          with r1 | r1 | r1 | r1 <;>
        rcases min4_cases (2 * (B - co1)) (2 * s2) ((B - co1) + (e2 + e0)) (s2 + (e2 + e0))
          with r2 | r2 | r2 | r2 <;>
        (dsimp only [u1, u2]; rw [r1, r2]
         clear * - hCB hB he hfc2 hF1b hF4a hF4b; omega)

private lemma box_gt_pair {B C c1 s1 s2 co0 co1 co2 e0 e1 e2 : ℕ}
    (hBC : B < C) (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hF1a : e2 ≤ s1 + s2 + c1) (hF1b : e2 + co2 ≤ 2 * (s1 + s2))
    (hF5a : 2 * e0 + (e2 + co2) ≤ 2 * C + 2 * c1 + 2 * s2)
    (hF5b : 2 * e1 + (e2 + co2) ≤ 2 * C + 2 * c1 + 2 * s1) :
    let u1 := min (min (2 * (e1 + e2)) (2 * s1)) (min ((e1 + e2) + (B - co0)) (s1 + (B - co0)))
    let u2 := min (min (2 * (e2 + e0)) (2 * s2)) (min ((e2 + e0) + (B - co1)) (s2 + (B - co1)))
    e2 + co2 ≤ min ((e1 + co1) + (e2 + co2)) u1 + min ((e2 + co2) + (e0 + co0)) u2 := by
  intro u1 u2
  rcases min2_cases ((e1 + co1) + (e2 + co2)) u1 with e1' | e1'
  · rw [e1']; omega
  · rcases min2_cases ((e2 + co2) + (e0 + co0)) u2 with e2' | e2'
    · rw [e2']; omega
    · rw [e1', e2']
      rcases min4_cases (2 * (e1 + e2)) (2 * s1) ((e1 + e2) + (B - co0)) (s1 + (B - co0))
          with r1 | r1 | r1 | r1 <;>
        rcases min4_cases (2 * (e2 + e0)) (2 * s2) ((e2 + e0) + (B - co1)) (s2 + (B - co1))
          with r2 | r2 | r2 | r2 <;>
        (dsimp only [u1, u2]; rw [r1, r2]
         clear * - hBC hB he hF1a hF1b hF5a hF5b; omega)

private lemma box_le_g1 {B C c1 s1 s2 co0 co1 co2 e0 e1 e2 q0 : ℕ}
    (hc1 : 1 ≤ c1) (hCB : C ≤ B) (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hF1b : e2 + co2 ≤ 2 * (s1 + s2))
    (hF2a : co2 + e0 ≤ B + c1 + s2) (hF2b : co2 + e1 ≤ B + c1 + s1)
    (hF4a : 2 * co0 + (e2 + co2) ≤ 2 * B + 2 * s2)
    (hF4b : 2 * co1 + (e2 + co2) ≤ 2 * B + 2 * s1)
    (hq0 : (e0 + co0) + (e1 + co1) ≤ 2 * q0 + 1) :
    C ≤ q0 + min (B - co0) (min (e1 + e2) s1) + min (B - co1) (min (e2 + e0) s2) := by
  rcases min3_cases (B - co0) (e1 + e2) s1 with r1 | r1 | r1 <;>
    rcases min3_cases (B - co1) (e2 + e0) s2 with r2 | r2 | r2 <;>
    (rw [r1, r2]; clear * - hc1 hCB hB he hF1b hF2a hF2b hF4a hF4b hq0; omega)

private lemma box_le_g_all {s0 s1 s2 B C c1 co0 co1 co2 e0 e1 e2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co0 + co1 + co2) (hCB : C ≤ B)
    (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hmax : B ≤ s0 + s1 + s2 - 1)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2 ≤ s1 + s2)
    (hF1a : e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1)
    (hF1b : e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2 ≤ 2 * (s1 + s2))
    (hF2 : co2 + e0 ≤ B + c1 + s2 ∧ co2 + e1 ≤ B + c1 + s1 ∧
           co0 + e2 ≤ B + c1 + s2 ∧ co0 + e1 ≤ B + c1 + s0 ∧
           co1 + e2 ≤ B + c1 + s1 ∧ co1 + e0 ≤ B + c1 + s0)
    (hF3 : C ≤ s0 + ((e1 + co1) + (e2 + co2)) / 2 + ((e2 + co2) + (e0 + co0)) / 2 ∧
           C ≤ s1 + ((e0 + co0) + (e1 + co1)) / 2 + ((e2 + co2) + (e0 + co0)) / 2 ∧
           C ≤ s2 + ((e0 + co0) + (e1 + co1)) / 2 + ((e1 + co1) + (e2 + co2)) / 2)
    (hF4 : 2 * co2 + (e0 + co0) ≤ 2 * B + 2 * s2 ∧ 2 * co2 + (e1 + co1) ≤ 2 * B + 2 * s1 ∧
           2 * co0 + (e2 + co2) ≤ 2 * B + 2 * s2 ∧ 2 * co0 + (e1 + co1) ≤ 2 * B + 2 * s0 ∧
           2 * co1 + (e2 + co2) ≤ 2 * B + 2 * s1 ∧ 2 * co1 + (e0 + co0) ≤ 2 * B + 2 * s0) :
    let cap0 := (e0 + co0) + (e1 + co1); let cap1 := (e1 + co1) + (e2 + co2)
    let cap2 := (e2 + co2) + (e0 + co0)
    C ≤ min (min (B - co2) (e0 + e1)) (min s0 (cap0 / 2)) +
        min (min (B - co0) (e1 + e2)) (min s1 (cap1 / 2)) +
        min (min (B - co1) (e2 + e0)) (min s2 (cap2 / 2)) := by
  intro cap0 cap1 cap2
  have hre : ∀ a b c d : ℕ, min (min a b) (min c d) = min (min a (min b c)) d := fun a b c d => by
    apply Nat.le_antisymm
    · refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _),
          Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩⟩,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩
    · refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
        Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))⟩,
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _)
          (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)), Nat.min_le_right _ _⟩⟩
  rw [hre, hre, hre]
  have hq0 : cap0 ≤ 2 * (cap0 / 2) + 1 := by omega
  have hq1 : cap1 ≤ 2 * (cap1 / 2) + 1 := by omega
  have hq2 : cap2 ≤ 2 * (cap2 / 2) + 1 := by omega
  change C ≤ s0 + cap1 / 2 + cap2 / 2 ∧ C ≤ s1 + cap0 / 2 + cap2 / 2 ∧
      C ≤ s2 + cap0 / 2 + cap1 / 2 at hF3
  generalize cap0 / 2 = q0 at hq0 hF3 ⊢
  generalize cap1 / 2 = q1 at hq1 hF3 ⊢
  generalize cap2 / 2 = q2 at hq2 hF3 ⊢
  rcases min2_cases (min (B - co2) (min (e0 + e1) s0)) q0 with r0 | r0 <;>
    rcases min2_cases (min (B - co0) (min (e1 + e2) s1)) q1 with r1 | r1 <;>
    rcases min2_cases (min (B - co1) (min (e2 + e0) s2)) q2 with r2 | r2 <;>
    rw [r0, r1, r2]
  · rcases min3_cases (B - co2) (e0 + e1) s0 with a0 | a0 | a0
    · rcases min3_cases (B - co0) (e1 + e2) s1 with a1 | a1 | a1 <;>
        rcases min3_cases (B - co1) (e2 + e0) s2 with a2 | a2 | a2 <;>
        (rw [a0, a1, a2]; clear * - hc1 hco hCB hB he hmax hfc hF1a hF2; omega)
    · rcases min3_cases (B - co0) (e1 + e2) s1 with a1 | a1 | a1 <;>
        rcases min3_cases (B - co1) (e2 + e0) s2 with a2 | a2 | a2 <;>
        (rw [a0, a1, a2]; clear * - hc1 hco hCB hB he hmax hfc hF1a hF2; omega)
    · rcases min3_cases (B - co0) (e1 + e2) s1 with a1 | a1 | a1 <;>
        rcases min3_cases (B - co1) (e2 + e0) s2 with a2 | a2 | a2 <;>
        (rw [a0, a1, a2]; clear * - hc1 hco hCB hB he hmax hfc hF1a hF2; omega)
  · have h := box_le_g1 (s1 := s0) (s2 := s1) (co0 := co2) (co1 := co0) (co2 := co1)
      (e0 := e2) (e1 := e0) (e2 := e1) hc1 hCB (by clear * - hB; omega) (by clear * - he; omega)
      hF1b.2.1 hF2.2.2.2.2.1 hF2.2.2.2.2.2 hF4.2.1 hF4.2.2.2.1
      (by dsimp only [cap2] at hq2; omega)
    clear * - h; omega
  · have h := box_le_g1 (s1 := s2) (s2 := s0) (co0 := co1) (co1 := co2) (co2 := co0)
      (e0 := e1) (e1 := e2) (e2 := e0) hc1 hCB (by clear * - hB; omega) (by clear * - he; omega)
      (by clear * - hF1b; omega) hF2.2.2.2.1 hF2.2.2.1 hF4.2.2.2.2.2 hF4.1
      (by dsimp only [cap1] at hq1; omega)
    clear * - h; omega
  · rcases min3_cases (B - co2) (e0 + e1) s0 with a0 | a0 | a0 <;> rw [a0]
    · dsimp only [cap1, cap2] at hq1 hq2; clear * - hc1 hco hCB hB he hq1 hq2; omega
    · dsimp only [cap1, cap2] at hq1 hq2; clear * - hc1 hco hCB hB he hq1 hq2; omega
    · exact hF3.1
  · exact box_le_g1 hc1 hCB hB he hF1b.2.2 hF2.1 hF2.2.1 hF4.2.2.1 hF4.2.2.2.2.1 hq0
  · rcases min3_cases (B - co0) (e1 + e2) s1 with a1 | a1 | a1 <;> rw [a1]
    · dsimp only [cap0, cap2] at hq0 hq2; clear * - hc1 hco hCB hB he hq0 hq2; omega
    · dsimp only [cap0, cap2] at hq0 hq2; clear * - hc1 hco hCB hB he hq0 hq2; omega
    · have := hF3.2.1; omega
  · rcases min3_cases (B - co1) (e2 + e0) s2 with a2 | a2 | a2 <;> rw [a2]
    · dsimp only [cap0, cap1] at hq0 hq1; clear * - hc1 hco hCB hB he hq0 hq1; omega
    · dsimp only [cap0, cap1] at hq0 hq1; clear * - hc1 hco hCB hB he hq0 hq1; omega
    · have := hF3.2.2; omega
  · dsimp only [cap0, cap1, cap2] at hq0 hq1 hq2; clear * - hc1 hco hCB hB he hq0 hq1 hq2; omega

private lemma box_le_h1 {s0 s1 s2 B C c1 co0 co1 co2 e0 e1 e2 : ℕ}
    (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hmax : B ≤ s0 + s1 + s2 - 1)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2 ≤ s1 + s2)
    (hF1c : e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2 ≤ (s1 + s2) + C) :
    B ≤ min (B - co2) (min ((e0 + co0) + (e1 + co1)) s0) +
        min (B - co0) (min ((e1 + co1) + (e2 + co2)) s1) +
        min (B - co1) (min ((e2 + co2) + (e0 + co0)) s2) := by
  have h1c : ∀ b1 b2 s1' s2' co0' co1' co2' e0' e1' e2' : ℕ,
      B = co0' + co1' + co2' + c1 → e0' + e1' + e2' = C + c1 →
      e2' + co2' ≤ (s1' + s2') + C → b1 = B - co0' → b2 = B - co1' →
      B ≤ ((e0' + co0') + (e1' + co1')) + min b1 s1' + min b2 s2' := by
    intro b1 b2 s1' s2' co0' co1' co2' e0' e1' e2' hB' he' hFc hb1 hb2
    rcases min2_cases b1 s1' with r1 | r1 <;> rcases min2_cases b2 s2' with r2 | r2 <;>
      (rw [r1, r2]; clear * - hB' he' hFc hb1 hb2; omega)
  have hre : ∀ a b c : ℕ, min a (min b c) = min (min a c) b := fun a b c => by
    apply Nat.le_antisymm
    · exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩
    · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
        Nat.le_min.mpr ⟨Nat.min_le_right _ _,
          Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)⟩⟩
  rw [hre, hre, hre]
  rcases min2_cases (min (B - co2) s0) ((e0 + co0) + (e1 + co1)) with r0 | r0 <;>
    rcases min2_cases (min (B - co0) s1) ((e1 + co1) + (e2 + co2)) with r1 | r1 <;>
    rcases min2_cases (min (B - co1) s2) ((e2 + co2) + (e0 + co0)) with r2 | r2 <;>
    rw [r0, r1, r2]
  · rcases min2_cases (B - co2) s0 with a0 | a0 <;>
      rcases min2_cases (B - co0) s1 with a1 | a1 <;>
      rcases min2_cases (B - co1) s2 with a2 | a2 <;>
      (rw [a0, a1, a2]; clear * - hB hmax hfc; omega)
  · have h := h1c (B - co2) (B - co0) s0 s1 co2 co0 co1 e2 e0 e1
      (by clear * - hB; omega) (by clear * - he; omega) hF1c.2.1 rfl rfl
    clear * - h; omega
  · have h := h1c (B - co1) (B - co2) s2 s0 co1 co2 co0 e1 e2 e0
      (by clear * - hB; omega) (by clear * - he; omega) (by clear * - hF1c; omega) rfl rfl
    clear * - h; omega
  · clear * - hB he; omega
  · exact h1c (B - co0) (B - co1) s1 s2 co0 co1 co2 e0 e1 e2 hB he hF1c.2.2 rfl rfl
  · clear * - hB he; omega
  · clear * - hB he; omega
  · clear * - hB he; omega

private lemma k0_co_box_le
    {s0 s1 s2 B C c1 co0 co1 co2 e0 e1 e2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co0 + co1 + co2) (hCB : C ≤ B)
    (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hmax : B ≤ s0 + s1 + s2 - 1)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2 ≤ s1 + s2)
    (hF1 : (e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
           (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2 ≤ 2 * (s1 + s2)) ∧
           (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2 ≤ (s1 + s2) + C) ∧
           (e0 + co0 ≤ (s0 + s2) + B ∧ e1 + co1 ≤ (s0 + s1) + B ∧ e2 + co2 ≤ (s1 + s2) + B))
    (hF2 : co2 + e0 ≤ B + c1 + s2 ∧ co2 + e1 ≤ B + c1 + s1 ∧
           co0 + e2 ≤ B + c1 + s2 ∧ co0 + e1 ≤ B + c1 + s0 ∧
           co1 + e2 ≤ B + c1 + s1 ∧ co1 + e0 ≤ B + c1 + s0)
    (hF34 :
      (C ≤ s0 + ((e1 + co1) + (e2 + co2)) / 2 + ((e2 + co2) + (e0 + co0)) / 2 ∧
       C ≤ s1 + ((e0 + co0) + (e1 + co1)) / 2 + ((e2 + co2) + (e0 + co0)) / 2 ∧
       C ≤ s2 + ((e0 + co0) + (e1 + co1)) / 2 + ((e1 + co1) + (e2 + co2)) / 2) ∧
      (2 * co2 + (e0 + co0) ≤ 2 * B + 2 * s2 ∧ 2 * co2 + (e1 + co1) ≤ 2 * B + 2 * s1 ∧
       2 * co0 + (e2 + co2) ≤ 2 * B + 2 * s2 ∧ 2 * co0 + (e1 + co1) ≤ 2 * B + 2 * s0 ∧
       2 * co1 + (e2 + co2) ≤ 2 * B + 2 * s1 ∧ 2 * co1 + (e0 + co0) ≤ 2 * B + 2 * s0)) :
    let cap0 := (e0 + co0) + (e1 + co1); let cap1 := (e1 + co1) + (e2 + co2)
    let cap2 := (e2 + co2) + (e0 + co0)
    let cb0 := min (B - co2) (min cap0 s0); let cb1 := min (B - co0) (min cap1 s1)
    let cb2 := min (B - co1) (min cap2 s2)
    let cc0 := min (e0 + e1) (min cap0 s0); let cc1 := min (e1 + e2) (min cap1 s1)
    let cc2 := min (e2 + e0) (min cap2 s2)
    B ≤ cb0 + cb1 + cb2 ∧
    C ≤ min (min cb0 cc0) (cap0 / 2) + min (min cb1 cc1) (cap1 / 2) +
        min (min cb2 cc2) (cap2 / 2) ∧
    B + C ≤ min (cb0 + min (min cb0 cc0) (cap0 / 2)) cap0 +
            min (cb1 + min (min cb1 cc1) (cap1 / 2)) cap1 +
            min (cb2 + min (min cb2 cc2) (cap2 / 2)) cap2 := by
  intro cap0 cap1 cap2 cb0 cb1 cb2 cc0 cc1 cc2
  have hF3 := hF34.1; have hF4 := hF34.2
  have h1 : B ≤ cb0 + cb1 + cb2 := box_le_h1 hB he hmax hfc hF1.2.2.1
  have h2 : C ≤ min (min cb0 cc0) (cap0 / 2) + min (min cb1 cc1) (cap1 / 2) +
      min (min cb2 cc2) (cap2 / 2) := by
    rw [box_g_eq (B - co2) (e0 + e1) s0 cap0, box_g_eq (B - co0) (e1 + e2) s1 cap1,
      box_g_eq (B - co1) (e2 + e0) s2 cap2]
    exact box_le_g_all hc1 hco hCB hB he hmax hfc hF1.1 hF1.2.1 hF2 hF3 hF4
  refine ⟨h1, h2, ?_⟩
  have hw0 := box_w_ge (B - co2) (e0 + e1) s0 cap0
  have hw1 := box_w_ge (B - co0) (e1 + e2) s1 cap1
  have hw2 := box_w_ge (B - co1) (e2 + e0) s2 cap2
  have hp0 : e2 + co2 ≤ min (cb1 + min (min cb1 cc1) (cap1 / 2)) cap1 +
      min (cb2 + min (min cb2 cc2) (cap2 / 2)) cap2 :=
    Nat.le_trans (box_le_pair (c1 := c1) hCB hB he hfc.2.2 hF1.2.1.2.2 hF4.2.2.1 hF4.2.2.2.2.1)
      (Nat.add_le_add hw1 hw2)
  have hp1 : e0 + co0 ≤ min (cb2 + min (min cb2 cc2) (cap2 / 2)) cap2 +
      min (cb0 + min (min cb0 cc0) (cap0 / 2)) cap0 :=
    Nat.le_trans (box_le_pair (c1 := c1) (s1 := s2) (s2 := s0) (co0 := co1) (co1 := co2) (co2 := co0)
      (e0 := e1) (e1 := e2) (e2 := e0) hCB (by clear * - hB; omega) (by clear * - he; omega)
      (by clear * - hfc; omega) (by clear * - hF1; omega) hF4.2.2.2.2.2 hF4.1)
      (Nat.add_le_add hw2 hw0)
  have hp2 : e1 + co1 ≤ min (cb0 + min (min cb0 cc0) (cap0 / 2)) cap0 +
      min (cb1 + min (min cb1 cc1) (cap1 / 2)) cap1 :=
    Nat.le_trans (box_le_pair (c1 := c1) (s1 := s0) (s2 := s1) (co0 := co2) (co1 := co0) (co2 := co1)
      (e0 := e2) (e1 := e0) (e2 := e1) hCB (by clear * - hB; omega) (by clear * - he; omega)
      hfc.2.1 hF1.2.1.2.1 hF4.2.1 hF4.2.2.2.1)
      (Nat.add_le_add hw0 hw1)
  exact box_w_from_pairs (M0 := e0 + co0) (M1 := e1 + co1) (M2 := e2 + co2)
    (by clear * - hB he; omega) h1 h2 rfl rfl rfl hp0 hp1 hp2

private lemma box_gt_g1 {B C c1 s1 s2 co0 co1 co2 e0 e1 e2 q0 : ℕ}
    (hc1 : 1 ≤ c1) (hBC : B < C) (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hF1b : e2 + co2 ≤ 2 * (s1 + s2))
    (hF2a : co0 + e2 ≤ C + c1 + s2) (hF2b : co1 + e2 ≤ C + c1 + s1)
    (hF5a : 2 * e0 + (e2 + co2) ≤ 2 * C + 2 * c1 + 2 * s2)
    (hF5b : 2 * e1 + (e2 + co2) ≤ 2 * C + 2 * c1 + 2 * s1)
    (hq0 : (e0 + co0) + (e1 + co1) ≤ 2 * q0 + 1) :
    B ≤ q0 + min (e1 + e2) (min (B - co0) s1) + min (e2 + e0) (min (B - co1) s2) := by
  rcases min3_cases (e1 + e2) (B - co0) s1 with r1 | r1 | r1 <;>
    rcases min3_cases (e2 + e0) (B - co1) s2 with r2 | r2 | r2 <;>
    (rw [r1, r2]; clear * - hc1 hBC hB he hF1b hF2a hF2b hF5a hF5b hq0; omega)

private lemma box_gt_g_all {s0 s1 s2 B C c1 co0 co1 co2 e0 e1 e2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co0 + co1 + co2) (hBC : B < C)
    (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hmax : C ≤ s0 + s1 + s2 - 1)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2 ≤ s1 + s2)
    (hF1a : e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1)
    (hF1b : e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2 ≤ 2 * (s1 + s2))
    (hF2 : co2 + e0 ≤ C + c1 + s2 ∧ co2 + e1 ≤ C + c1 + s1 ∧
           co0 + e2 ≤ C + c1 + s2 ∧ co0 + e1 ≤ C + c1 + s0 ∧
           co1 + e2 ≤ C + c1 + s1 ∧ co1 + e0 ≤ C + c1 + s0)
    (hF5 : 2 * e2 + (e0 + co0) ≤ 2 * C + 2 * c1 + 2 * s2 ∧
           2 * e2 + (e1 + co1) ≤ 2 * C + 2 * c1 + 2 * s1 ∧
           2 * e0 + (e2 + co2) ≤ 2 * C + 2 * c1 + 2 * s2 ∧
           2 * e0 + (e1 + co1) ≤ 2 * C + 2 * c1 + 2 * s0 ∧
           2 * e1 + (e2 + co2) ≤ 2 * C + 2 * c1 + 2 * s1 ∧
           2 * e1 + (e0 + co0) ≤ 2 * C + 2 * c1 + 2 * s0) :
    let cap0 := (e0 + co0) + (e1 + co1); let cap1 := (e1 + co1) + (e2 + co2)
    let cap2 := (e2 + co2) + (e0 + co0)
    B ≤ min (min (e0 + e1) (B - co2)) (min s0 (cap0 / 2)) +
        min (min (e1 + e2) (B - co0)) (min s1 (cap1 / 2)) +
        min (min (e2 + e0) (B - co1)) (min s2 (cap2 / 2)) := by
  intro cap0 cap1 cap2
  have hre : ∀ a b c d : ℕ, min (min a b) (min c d) = min (min a (min b c)) d := fun a b c d => by
    apply Nat.le_antisymm
    · refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _),
          Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩⟩,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩
    · refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
        Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _))⟩,
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _)
          (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)), Nat.min_le_right _ _⟩⟩
  rw [hre, hre, hre]
  have hq0 : cap0 ≤ 2 * (cap0 / 2) + 1 := by omega
  have hq1 : cap1 ≤ 2 * (cap1 / 2) + 1 := by omega
  have hq2 : cap2 ≤ 2 * (cap2 / 2) + 1 := by omega
  generalize cap0 / 2 = q0 at hq0 ⊢
  generalize cap1 / 2 = q1 at hq1 ⊢
  generalize cap2 / 2 = q2 at hq2 ⊢
  rcases min2_cases (min (e0 + e1) (min (B - co2) s0)) q0 with r0 | r0 <;>
    rcases min2_cases (min (e1 + e2) (min (B - co0) s1)) q1 with r1 | r1 <;>
    rcases min2_cases (min (e2 + e0) (min (B - co1) s2)) q2 with r2 | r2 <;>
    rw [r0, r1, r2]
  · rcases min3_cases (e0 + e1) (B - co2) s0 with a0 | a0 | a0
    · rcases min3_cases (e1 + e2) (B - co0) s1 with a1 | a1 | a1 <;>
        rcases min3_cases (e2 + e0) (B - co1) s2 with a2 | a2 | a2 <;>
        (rw [a0, a1, a2]; clear * - hc1 hco hBC hB he hmax hfc hF1a hF2; omega)
    · rcases min3_cases (e1 + e2) (B - co0) s1 with a1 | a1 | a1 <;>
        rcases min3_cases (e2 + e0) (B - co1) s2 with a2 | a2 | a2 <;>
        (rw [a0, a1, a2]; clear * - hc1 hco hBC hB he hmax hfc hF1a hF2; omega)
    · rcases min3_cases (e1 + e2) (B - co0) s1 with a1 | a1 | a1 <;>
        rcases min3_cases (e2 + e0) (B - co1) s2 with a2 | a2 | a2 <;>
        (rw [a0, a1, a2]; clear * - hc1 hco hBC hB he hmax hfc hF1a hF2; omega)
  · have h := box_gt_g1 (s1 := s0) (s2 := s1) (co0 := co2) (co1 := co0) (co2 := co1)
      (e0 := e2) (e1 := e0) (e2 := e1) hc1 hBC (by clear * - hB; omega) (by clear * - he; omega)
      hF1b.2.1 hF2.2.1 hF2.2.2.2.1 hF5.2.1 hF5.2.2.2.1
      (by dsimp only [cap2] at hq2; omega)
    clear * - h; omega
  · have h := box_gt_g1 (s1 := s2) (s2 := s0) (co0 := co1) (co1 := co2) (co2 := co0)
      (e0 := e1) (e1 := e2) (e2 := e0) hc1 hBC (by clear * - hB; omega) (by clear * - he; omega)
      (by clear * - hF1b; omega) hF2.2.2.2.2.2 hF2.1 hF5.2.2.2.2.2 hF5.1
      (by dsimp only [cap1] at hq1; omega)
    clear * - h; omega
  · dsimp only [cap1, cap2] at hq1 hq2; clear * - hBC hB he hq1 hq2; omega
  · exact box_gt_g1 hc1 hBC hB he hF1b.2.2 hF2.2.2.1 hF2.2.2.2.2.1 hF5.2.2.1 hF5.2.2.2.2.1 hq0
  · dsimp only [cap0, cap2] at hq0 hq2; clear * - hBC hB he hq0 hq2; omega
  · dsimp only [cap0, cap1] at hq0 hq1; clear * - hBC hB he hq0 hq1; omega
  · dsimp only [cap0, cap1, cap2] at hq0 hq1 hq2; clear * - hBC hB he hq0 hq1 hq2; omega

private lemma box_gt_h1 {s0 s1 s2 B C c1 co0 co1 co2 e0 e1 e2 : ℕ}
    (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hmax : C ≤ s0 + s1 + s2 - 1)
    (hF1a : e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1)
    (hF1d : e0 + co0 ≤ (s0 + s2) + B ∧ e1 + co1 ≤ (s0 + s1) + B ∧ e2 + co2 ≤ (s1 + s2) + B) :
    C ≤ min (e0 + e1) (min ((e0 + co0) + (e1 + co1)) s0) +
        min (e1 + e2) (min ((e1 + co1) + (e2 + co2)) s1) +
        min (e2 + e0) (min ((e2 + co2) + (e0 + co0)) s2) := by
  have h1c : ∀ s1' s2' co0' co1' co2' e0' e1' e2' : ℕ,
      B = co0' + co1' + co2' + c1 → e0' + e1' + e2' = C + c1 →
      e2' + co2' ≤ (s1' + s2') + B →
      C ≤ ((e0' + co0') + (e1' + co1')) + min (e1' + e2') s1' + min (e2' + e0') s2' := by
    intro s1' s2' co0' co1' co2' e0' e1' e2' hB' he' hFd
    rcases min2_cases (e1' + e2') s1' with r1 | r1 <;>
      rcases min2_cases (e2' + e0') s2' with r2 | r2 <;>
      (rw [r1, r2]; clear * - hB' he' hFd; omega)
  have hre : ∀ a b c : ℕ, min a (min b c) = min (min a c) b := fun a b c => by
    apply Nat.le_antisymm
    · exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)⟩,
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩
    · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
        Nat.le_min.mpr ⟨Nat.min_le_right _ _,
          Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)⟩⟩
  rw [hre, hre, hre]
  rcases min2_cases (min (e0 + e1) s0) ((e0 + co0) + (e1 + co1)) with r0 | r0 <;>
    rcases min2_cases (min (e1 + e2) s1) ((e1 + co1) + (e2 + co2)) with r1 | r1 <;>
    rcases min2_cases (min (e2 + e0) s2) ((e2 + co2) + (e0 + co0)) with r2 | r2 <;>
    rw [r0, r1, r2]
  · rcases min2_cases (e0 + e1) s0 with a0 | a0 <;>
      rcases min2_cases (e1 + e2) s1 with a1 | a1 <;>
      rcases min2_cases (e2 + e0) s2 with a2 | a2 <;>
      (rw [a0, a1, a2]; clear * - he hmax hF1a; omega)
  · have h := h1c s0 s1 co2 co0 co1 e2 e0 e1
      (by clear * - hB; omega) (by clear * - he; omega) hF1d.2.1
    clear * - h; omega
  · have h := h1c s2 s0 co1 co2 co0 e1 e2 e0
      (by clear * - hB; omega) (by clear * - he; omega) (by clear * - hF1d; omega)
    clear * - h; omega
  · clear * - hB he; omega
  · exact h1c s1 s2 co0 co1 co2 e0 e1 e2 hB he hF1d.2.2
  · clear * - hB he; omega
  · clear * - hB he; omega
  · clear * - hB he; omega

private lemma k0_co_box_gt
    {s0 s1 s2 B C c1 co0 co1 co2 e0 e1 e2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co0 + co1 + co2) (hBC : B < C)
    (hB : B = co0 + co1 + co2 + c1) (he : e0 + e1 + e2 = C + c1)
    (hmax : C ≤ s0 + s1 + s2 - 1)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2 ≤ s1 + s2)
    (hF1 : (e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
           (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2 ≤ 2 * (s1 + s2)) ∧
           (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2 ≤ (s1 + s2) + C) ∧
           (e0 + co0 ≤ (s0 + s2) + B ∧ e1 + co1 ≤ (s0 + s1) + B ∧ e2 + co2 ≤ (s1 + s2) + B))
    (hF2 : co2 + e0 ≤ C + c1 + s2 ∧ co2 + e1 ≤ C + c1 + s1 ∧
           co0 + e2 ≤ C + c1 + s2 ∧ co0 + e1 ≤ C + c1 + s0 ∧
           co1 + e2 ≤ C + c1 + s1 ∧ co1 + e0 ≤ C + c1 + s0)
    (hF5 : 2 * e2 + (e0 + co0) ≤ 2 * C + 2 * c1 + 2 * s2 ∧
           2 * e2 + (e1 + co1) ≤ 2 * C + 2 * c1 + 2 * s1 ∧
           2 * e0 + (e2 + co2) ≤ 2 * C + 2 * c1 + 2 * s2 ∧
           2 * e0 + (e1 + co1) ≤ 2 * C + 2 * c1 + 2 * s0 ∧
           2 * e1 + (e2 + co2) ≤ 2 * C + 2 * c1 + 2 * s1 ∧
           2 * e1 + (e0 + co0) ≤ 2 * C + 2 * c1 + 2 * s0) :
    let cap0 := (e0 + co0) + (e1 + co1); let cap1 := (e1 + co1) + (e2 + co2)
    let cap2 := (e2 + co2) + (e0 + co0)
    let cb0 := min (B - co2) (min cap0 s0); let cb1 := min (B - co0) (min cap1 s1)
    let cb2 := min (B - co1) (min cap2 s2)
    let cc0 := min (e0 + e1) (min cap0 s0); let cc1 := min (e1 + e2) (min cap1 s1)
    let cc2 := min (e2 + e0) (min cap2 s2)
    C ≤ cc0 + cc1 + cc2 ∧
    B ≤ min (min cc0 cb0) (cap0 / 2) + min (min cc1 cb1) (cap1 / 2) +
        min (min cc2 cb2) (cap2 / 2) ∧
    B + C ≤ min (cc0 + min (min cc0 cb0) (cap0 / 2)) cap0 +
            min (cc1 + min (min cc1 cb1) (cap1 / 2)) cap1 +
            min (cc2 + min (min cc2 cb2) (cap2 / 2)) cap2 := by
  intro cap0 cap1 cap2 cb0 cb1 cb2 cc0 cc1 cc2
  have h1 : C ≤ cc0 + cc1 + cc2 := box_gt_h1 hB he hmax hF1.1 hF1.2.2.2
  have h2 : B ≤ min (min cc0 cb0) (cap0 / 2) + min (min cc1 cb1) (cap1 / 2) +
      min (min cc2 cb2) (cap2 / 2) := by
    rw [box_g_eq (e0 + e1) (B - co2) s0 cap0, box_g_eq (e1 + e2) (B - co0) s1 cap1,
      box_g_eq (e2 + e0) (B - co1) s2 cap2]
    exact box_gt_g_all hc1 hco hBC hB he hmax hfc hF1.1 hF1.2.1 hF2 hF5
  refine ⟨h1, h2, ?_⟩
  have hw0 := box_w_ge (e0 + e1) (B - co2) s0 cap0
  have hw1 := box_w_ge (e1 + e2) (B - co0) s1 cap1
  have hw2 := box_w_ge (e2 + e0) (B - co1) s2 cap2
  have hp0 : e2 + co2 ≤ min (cc1 + min (min cc1 cb1) (cap1 / 2)) cap1 +
      min (cc2 + min (min cc2 cb2) (cap2 / 2)) cap2 :=
    Nat.le_trans (box_gt_pair hBC hB he hF1.1.2.2 hF1.2.1.2.2 hF5.2.2.1 hF5.2.2.2.2.1)
      (Nat.add_le_add hw1 hw2)
  have hp1 : e0 + co0 ≤ min (cc2 + min (min cc2 cb2) (cap2 / 2)) cap2 +
      min (cc0 + min (min cc0 cb0) (cap0 / 2)) cap0 :=
    Nat.le_trans (box_gt_pair (s1 := s2) (s2 := s0) (co0 := co1) (co1 := co2) (co2 := co0)
      (e0 := e1) (e1 := e2) (e2 := e0) hBC (by clear * - hB; omega) (by clear * - he; omega)
      (by clear * - hF1; omega) (by clear * - hF1; omega) hF5.2.2.2.2.2 hF5.1)
      (Nat.add_le_add hw2 hw0)
  have hp2 : e1 + co1 ≤ min (cc0 + min (min cc0 cb0) (cap0 / 2)) cap0 +
      min (cc1 + min (min cc1 cb1) (cap1 / 2)) cap1 :=
    Nat.le_trans (box_gt_pair (s1 := s0) (s2 := s1) (co0 := co2) (co1 := co0) (co2 := co1)
      (e0 := e2) (e1 := e0) (e2 := e1) hBC (by clear * - hB; omega) (by clear * - he; omega)
      hF1.1.2.1 hF1.2.1.2.1 hF5.2.1 hF5.2.2.2.1)
      (Nat.add_le_add hw0 hw1)
  have hres := box_w_from_pairs (B := C) (C := B)
    (M0 := e0 + co0) (M1 := e1 + co1) (M2 := e2 + co2)
    (by clear * - hB he; omega) h1 h2 rfl rfl rfl hp0 hp1 hp2
  rw [Nat.add_comm]; exact hres

private lemma k0_co_F3
    {s0 s1 s2 m0 m1 m2 B C co3 co2 c1 c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co3 + co2) (hB : B = co3 + co2 + c1) (hCB : C ≤ B)
    (hmax : B ≤ s0 + s1 + s2 - 1)
    (hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ 3 * s1 ≤ m1 + m2)
    (hc3_s : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2)
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧
             2 * c2_0 ≤ m0 - 3 * c3_0 ∧ 2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2) :
    let M0 := (m0 - 3 * c3_0 - 2 * c2_0) + (c3_0 + c2_0)
    let M1 := (m1 - 3 * c3_1 - 2 * c2_1) + (c3_1 + c2_1)
    let M2 := (m2 - 3 * c3_2 - 2 * c2_2) + (c3_2 + c2_2)
    C ≤ s0 + (M1 + M2) / 2 + (M2 + M0) / 2 ∧
    C ≤ s1 + (M0 + M1) / 2 + (M2 + M0) / 2 ∧
    C ≤ s2 + (M0 + M1) / 2 + (M1 + M2) / 2 := by
  intro M0 M1 M2
  have hMsum : M0 + M1 + M2 = B + C := by
    dsimp only [M0, M1, M2]; clear * - hB hm_tot hc3_s hc2_s; omega
  have hMle : M0 ≤ m0 ∧ M1 ≤ m1 ∧ M2 ≤ m2 := by
    dsimp only [M0, M1, M2]; clear * - hc3_s hc2_s; omega
  have hMz : (M0 = 0 → m0 = 0) ∧ (M1 = 0 → m1 = 0) ∧ (M2 = 0 → m2 = 0) := by
    dsimp only [M0, M1, M2]; clear * - hc3_s hc2_s; omega
  have hdiv : ∀ sk Ma Mb Mr : ℕ, Ma + Mb + Mr = B + C →
      (sk = 0 ∧ B = C ∧ Mr = 0 → Ma % 2 = 0) →
      C ≤ sk + (Ma + Mr) / 2 + (Mr + Mb) / 2 := by
    intro sk Ma Mb Mr hS hspec
    by_cases hs : sk = 0
    · by_cases hbc : B = C
      · by_cases hmr : Mr = 0
        · have hev := hspec ⟨hs, hbc, hmr⟩; clear * - hs hbc hmr hS hev; omega
        · clear * - hs hbc hmr hS; omega
      · clear * - hCB hbc hS; omega
    · clear * - hs hCB hS; omega
  refine ⟨?_, ?_, ?_⟩
  · exact hdiv s0 M1 M0 M2 (by clear * - hMsum; omega) (fun ⟨hs0, _, hM2z⟩ => by
      have hm2z : m2 = 0 := hMz.2.2 hM2z
      have hm1_le1 : m1 ≤ 1 := by
        rcases hL2.2 with h | h <;> (clear * - hm2z hs0 h hL1; omega)
      have hs1z : s1 = 0 := by
        rcases hL4 with h | h | h <;> (clear * - h hm2z hm1_le1 hm_tot hc1 hco; omega)
      have hm1z : m1 = 0 := by
        rcases hL2.2 with h | h <;> (clear * - h hs0 hs1z hmax hB hc1 hco; omega)
      clear * - hm1z hMle; omega)
  · rw [Nat.add_comm M0 M1, Nat.add_comm M2 M0]
    exact hdiv s1 M1 M2 M0 (by clear * - hMsum; omega) (fun ⟨hs1, hbc, hM0z⟩ => by
      have hm0z : m0 = 0 := hMz.1 hM0z
      by_cases hm2z : m2 = 0
      · exfalso
        have hm1_le1 : m1 ≤ 1 := by
          rcases hL2.2 with h | h <;> (clear * - hm2z h hL1; omega)
        clear * - hm0z hm2z hm1_le1 hm_tot hc1 hco; omega
      · by_cases hm1z : m1 = 0
        · clear * - hm1z hMle; omega
        · exfalso
          rcases hL3 with h | h | h
          · clear * - h hs1 hm0z hm_tot hB hbc hc1 hco; omega
          · have hs0z : s0 = 0 := by rcases h.1 with h' | h' <;> omega
            have hs2z : s2 = 0 := by rcases h.2 with h' | h' <;> omega
            clear * - hs0z hs1 hs2z hmax hB hc1 hco; omega
          · clear * - h hs1 hmax hB hc1 hco; omega)
  · exact hdiv s2 M0 M2 M1 (by clear * - hMsum; omega) (fun ⟨hs2, hbc, hM1z⟩ => by
      have hm1z : m1 = 0 := hMz.2.1 hM1z
      rcases hL2.1 with hs0le | hm2z
      · exfalso
        have hs0z : s0 = 0 := by clear * - hs0le hs2; omega
        have h3s1 : 3 * s1 ≤ m2 := by
          rcases hL4 with hm0z | hs1z | h3
          · clear * - hm0z hs0z hs2 hL1 hmax hB hc1 hco; omega
          · clear * - hs0z hs1z hs2 hmax hB hc1 hco; omega
          · clear * - h3 hm1z; omega
        clear * - hs0z hs2 hm1z h3s1 hL1 hm_tot hmax hB hbc hc1 hco; omega
      · have hM2z : M2 = 0 := by clear * - hm2z hMle; omega
        clear * - hMsum hbc hM1z hM2z; omega)

private lemma k0_co_m2_zero
    {s0 s1 s2 m0 m1 m2 B C co3 co2 c1 c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co3 + co2) (hB : B = co3 + co2 + c1)
    (hmax : max B C ≤ s0 + s1 + s2 - 1)
    (hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ 3 * s1 ≤ m1 + m2)
    (hc3_s : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2)
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧
             2 * c2_0 ≤ m0 - 3 * c3_0 ∧ 2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2)
    (hm2z : m2 = 0) :
    let co0 := c3_0 + c2_0; let co1 := c3_1 + c2_1; let co2' := c3_2 + c2_2
    let e0 := m0 - 3 * c3_0 - 2 * c2_0; let e1 := m1 - 3 * c3_1 - 2 * c2_1
    let e2 := m2 - 3 * c3_2 - 2 * c2_2
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C) ∧
     (e0 + co0 ≤ (s0 + s2) + B ∧ e1 + co1 ≤ (s0 + s1) + B ∧ e2 + co2' ≤ (s1 + s2) + B)) ∧
    (co2' + e0 ≤ max B C + c1 + s2 ∧ co2' + e1 ≤ max B C + c1 + s1 ∧
     co0 + e2 ≤ max B C + c1 + s2 ∧ co0 + e1 ≤ max B C + c1 + s0 ∧
     co1 + e2 ≤ max B C + c1 + s1 ∧ co1 + e0 ≤ max B C + c1 + s0) := by
  intro co0 co1 co2' e0 e1 e2
  have hmaxB : B ≤ s0 + s1 + s2 - 1 := by clear * - hmax; omega
  have hmaxC : C ≤ s0 + s1 + s2 - 1 := by clear * - hmax; omega
  have hm1_le1 : m1 ≤ 1 := by
    rcases hL2.2 with h | h <;> (clear * - hm2z h hL1; omega)
  have hs1z : s1 = 0 := by
    rcases hL4 with h | h | h <;> (clear * - h hm2z hm1_le1 hm_tot hc1 hco; omega)
  have hsmall : co1 = 0 ∧ co2' = 0 ∧ e2 = 0 ∧ co0 = B - c1 ∧ e0 + e1 = C + c1 ∧ e1 ≤ 1 ∧
      (e1 = 1 → 1 ≤ s0) := by
    dsimp only [co0, co1, co2', e0, e1, e2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · clear * - hm1_le1 hc3_s hc2_s; omega
    · clear * - hm2z hc3_s hc2_s; omega
    · clear * - hm2z hc3_s hc2_s; omega
    · clear * - hm1_le1 hm2z hB hc3_s hc2_s; omega
    · clear * - hm1_le1 hm2z hm_tot hc3_s hc2_s; omega
    · clear * - hm1_le1 hc3_s hc2_s; omega
    · intro he1
      rcases hL2.2 with h | h
      · clear * - h hs1z hmaxB hB hc1 hco; omega
      · clear * - h he1; omega
  have hmB : max B C ≥ B := by clear * -; omega
  have hmC : max B C ≥ C := by clear * -; omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · clear * - hsmall hs1z hmaxC hc1; omega
  · by_cases he1 : e1 = 1
    · have hs01 := hsmall.2.2.2.2.2.2 he1
      clear * - hsmall he1 hs01 hs1z hmaxB hmaxC hB hc1 hco; omega
    · clear * - hsmall he1 hs1z hmaxB hmaxC hB hc1 hco; omega
  · by_cases he1 : e1 = 1
    · have hs01 := hsmall.2.2.2.2.2.2 he1
      clear * - hsmall he1 hs01 hs1z hmaxB hB hc1 hco; omega
    · clear * - hsmall he1 hs1z hmaxB hB hc1 hco; omega
  · clear * - hsmall hs1z hmaxC hB hc1 hco; omega
  · clear * - hsmall hmB hmC hB hc1 hco; omega

private lemma k0_co_c3_fail_B
    {s0 s1 s2 m0 m1 m2 B C co3 co2 c1 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co3 + co2) (hB : B = co3 + co2 + c1) (hC3 : 0 < co3 → B ≤ C)
    (hmax : max B C ≤ s0 + s1 + s2 - 1)
    (hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ 3 * s1 ≤ m1 + m2)
    (hu3 : ¬ (co3 ≤ min (m0 / 3) (s0 + s2) + min (m1 / 3) (s0 + s1) + min (m2 / 3) (s1 + s2))) :
    co3 = 1 ∧ co2 = 0 ∧ C = 2 ∧ B = 2 ∧ c1 = 1 ∧
    m0 = 2 ∧ m1 = 2 ∧ m2 = 2 ∧ 2 ≤ s0 + s2 := by
  have hm : ∀ a b : ℕ, min a b = a ∨ min a b = b := fun a b =>
    if h : a ≤ b then Or.inl (by omega) else Or.inr (by omega)
  have hco3_pos : 0 < co3 := by clear * - hu3; omega
  have hBC : B ≤ C := hC3 hco3_pos
  have hmaxC : C ≤ s0 + s1 + s2 - 1 := by clear * - hmax; omega
  have hq0 : 3 * (m0 / 3) ≤ m0 ∧ m0 ≤ 3 * (m0 / 3) + 2 := by omega
  have hq1 : 3 * (m1 / 3) ≤ m1 ∧ m1 ≤ 3 * (m1 / 3) + 2 := by omega
  have hq2 : 3 * (m2 / 3) ≤ m2 ∧ m2 ≤ 3 * (m2 / 3) + 2 := by omega
  generalize m0 / 3 = q0 at hq0 hu3
  generalize m1 / 3 = q1 at hq1 hu3
  generalize m2 / 3 = q2 at hq2 hu3
  have hall : ¬ (co3 ≤ q0 + q1 + q2) := by
    rcases hm q0 (s0 + s2) with e0 | e0 <;> rcases hm q1 (s0 + s1) with e1 | e1 <;>
      rcases hm q2 (s1 + s2) with e2 | e2 <;> rw [e0, e1, e2] at hu3
    · exact hu3
    · exfalso; rcases hL2.1 with h | h <;> (clear * - h hq0 hq1 hq2 hu3 hB hBC hmaxC hm_tot hL1 hc1; omega)
    · exfalso; rcases hL2.2 with h | h <;> (clear * - h hq0 hq1 hq2 hu3 hB hBC hmaxC hm_tot hL1 hc1; omega)
    · exfalso; clear * - hu3 hB hBC hmaxC hc1; omega
    · exfalso; rcases hL4 with h | h | h <;> (clear * - h hq0 hq1 hq2 hu3 hB hBC hmaxC hm_tot hL1 hc1; omega)
    · exfalso; clear * - hu3 hB hBC hmaxC hc1; omega
    · exfalso; clear * - hu3 hB hBC hmaxC hc1; omega
    · exfalso; clear * - hu3 hB hBC hmaxC hc1; omega
  have hval : co3 = 1 ∧ co2 = 0 ∧ C = 2 ∧ B = 2 ∧ c1 = 1 ∧ m0 = 2 ∧ m1 = 2 ∧ m2 = 2 := by
    clear * - hall hco3_pos hBC hB hc1 hco hq0 hq1 hq2 hm_tot; omega
  have hs02 : s0 ≤ s2 ∧ s2 ≤ s0 + 1 := by
    rcases hL2.1 with h1 | h1 <;> rcases hL2.2 with h2 | h2 <;> (clear * - h1 h2 hval; omega)
  have hs0s2 : 2 ≤ s0 + s2 := by
    rcases hL4 with h | h | h <;> (clear * - h hval hs02 hmaxC; omega)
  exact ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
    hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2, hs0s2⟩

private lemma k0_co_c2_fail_B
    {s0 s1 s2 m0 m1 m2 B C co3 co2 c1 c3_0 c3_1 c3_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co3 + co2) (hB : B = co3 + co2 + c1) (hC3 : 0 < co3 → B ≤ C)
    (hmax : max B C ≤ s0 + s1 + s2 - 1)
    (hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ 3 * s1 ≤ m1 + m2)
    (h3s : c3_0 + c3_1 + c3_2 = co3)
    (h3a : 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2)
    (h3c : c3_0 ≤ s0 + s2 ∧ c3_1 ≤ s0 + s1 ∧ c3_2 ≤ s1 + s2)
    (hu2 : ¬ (co2 ≤ min ((m0 - 3 * c3_0) / 2) (s0 + s2 - c3_0) +
                    min ((m1 - 3 * c3_1) / 2) (s0 + s1 - c3_1) +
                    min ((m2 - 3 * c3_2) / 2) (s1 + s2 - c3_2))) :
    co3 = 0 ∧ C = 0 ∧ c1 = 1 ∧ c3_0 = 0 ∧ c3_1 = 0 ∧ c3_2 = 0 ∧
    m0 % 2 = 1 ∧ m1 % 2 = 1 ∧ m2 % 2 = 1 ∧
    m0 / 2 + 2 ≤ s0 + s2 ∧ m1 / 2 ≤ s0 + s1 ∧ m2 / 2 + 1 ≤ s1 + s2 := by
  have hm : ∀ a b : ℕ, (a ≤ b ∧ min a b = a) ∨ (b ≤ a ∧ min a b = b) := fun a b =>
    if h : a ≤ b then Or.inl ⟨h, by omega⟩ else Or.inr ⟨by omega, by omega⟩
  have hmaxB : B + 1 ≤ s0 + s1 + s2 := by clear * - hmax hB hco hc1; omega
  have hmaxC : C + 1 ≤ s0 + s1 + s2 := by clear * - hmax hB hco hc1; omega
  have hq0 : 2 * ((m0 - 3 * c3_0) / 2) + 3 * c3_0 ≤ m0 ∧
      m0 ≤ 2 * ((m0 - 3 * c3_0) / 2) + 3 * c3_0 + 1 := by clear * - h3a; omega
  have hq1 : 2 * ((m1 - 3 * c3_1) / 2) + 3 * c3_1 ≤ m1 ∧
      m1 ≤ 2 * ((m1 - 3 * c3_1) / 2) + 3 * c3_1 + 1 := by clear * - h3a; omega
  have hq2 : 2 * ((m2 - 3 * c3_2) / 2) + 3 * c3_2 ≤ m2 ∧
      m2 ≤ 2 * ((m2 - 3 * c3_2) / 2) + 3 * c3_2 + 1 := by clear * - h3a; omega
  have hu2' := hu2
  generalize (m0 - 3 * c3_0) / 2 = q0 at hq0 hu2'
  generalize (m1 - 3 * c3_1) / 2 = q1 at hq1 hu2'
  generalize (m2 - 3 * c3_2) / 2 = q2 at hq2 hu2'
  have hall : ¬ (co2 ≤ q0 + q1 + q2) := by
    rcases hm q0 (s0 + s2 - c3_0) with ⟨p0, e0⟩ | ⟨p0, e0⟩ <;>
      rcases hm q1 (s0 + s1 - c3_1) with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
      rcases hm q2 (s1 + s2 - c3_2) with ⟨p2, e2⟩ | ⟨p2, e2⟩ <;> rw [e0, e1, e2] at hu2'
    · exact hu2'
    · exfalso
      have hp2' : s1 + s2 ≤ q2 + c3_2 := by clear * - p2 h3c; omega
      have hlt : q0 + q1 + s1 + s2 < co2 + c3_2 := by clear * - hu2' h3c; omega
      by_cases hco3p : 0 < co3
      · have hBC := hC3 hco3p
        rcases hL2.1 with h | h <;>
          (clear * - h hBC hp2' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hmaxC hm_tot hL1 hc1; omega)
      · rcases hL2.1 with h | h
        · rcases hL3 with hl | hl | hl
          · clear * - h hl hco3p hp2' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hm_tot hL1 hc1; omega
          · rcases hl.1 with hl1 | hl1 <;>
              (clear * - h hl1 hco3p hp2' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hm_tot hL1 hc1; omega)
          · clear * - h hl hco3p hp2' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hm_tot hL1 hc1; omega
        · clear * - h hco3p hp2' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hm_tot hL1 hc1; omega
    · exfalso
      have hp1' : s0 + s1 ≤ q1 + c3_1 := by clear * - p1 h3c; omega
      have hlt : q0 + q2 + s0 + s1 < co2 + c3_1 := by clear * - hu2' h3c; omega
      by_cases hco3p : 0 < co3
      · have hBC := hC3 hco3p
        rcases hL2.2 with h | h <;>
          (clear * - h hBC hp1' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hmaxC hm_tot hL1 hc1; omega)
      · rcases hL2.2 with h | h <;>
          (clear * - h hco3p hp1' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hm_tot hL1 hc1; omega)
    · exfalso; clear * - hu2' h3s h3c hB hco hmaxB hc1; omega
    · exfalso
      have hp0' : s0 + s2 ≤ q0 + c3_0 := by clear * - p0 h3c; omega
      have hlt : q1 + q2 + s0 + s2 < co2 + c3_0 := by clear * - hu2' h3c; omega
      rcases hL4 with h | h | h
      · clear * - h hp0' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hm_tot hL1 hc1; omega
      · clear * - h hp0' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hm_tot hL1 hc1; omega
      · by_cases hco3p : 0 < co3
        · have hBC := hC3 hco3p
          clear * - h hBC hp0' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hmaxC hm_tot hL1 hc1; omega
        · clear * - h hco3p hp0' hlt hq0 hq1 hq2 h3s h3a h3c hB hco hmaxB hm_tot hL1 hc1; omega
    · exfalso; clear * - hu2' h3s h3c hB hco hmaxB hc1; omega
    · exfalso; clear * - hu2' h3s h3c hB hco hmaxB hc1; omega
    · exfalso; clear * - hu2' h3s h3c hB hco hmaxB hc1; omega
  have hcz : C = 0 ∧ c1 = 1 ∧ co3 = 0 ∧ c3_0 = 0 ∧ c3_1 = 0 ∧ c3_2 = 0 := by
    have h1 : C = 0 ∧ c1 = 1 := by clear * - hall hq0 hq1 hq2 h3s h3a hm_tot hc1; omega
    have hco3z : co3 = 0 := by
      by_contra hpos
      have hBC := hC3 (by omega)
      clear * - hBC h1 hB hco hc1; omega
    clear * - h1 hco3z h3s; omega
  have hodd : m0 % 2 = 1 ∧ m1 % 2 = 1 ∧ m2 % 2 = 1 := by
    clear * - hall hcz hq0 hq1 hq2 hm_tot; omega
  have hs02 : s0 ≤ s2 ∧ s2 ≤ s0 + 1 := by
    rcases hL2.1 with h1 | h1 <;> rcases hL2.2 with h2 | h2 <;> (clear * - h1 h2 hodd; omega)
  have hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
    rcases hL3 with h | h | h
    · exact Or.inl h
    · exact Or.inr (by rcases h.1 with ha | ha <;> rcases h.2 with hb | hb <;>
        (clear * - ha hb hodd; omega))
    · exact Or.inr h
  refine ⟨hcz.2.2.1, hcz.1, hcz.2.1, hcz.2.2.2.1, hcz.2.2.2.2.1, hcz.2.2.2.2.2,
    hodd.1, hodd.2.1, hodd.2.2, ?_, ?_, ?_⟩
  · rcases hL4 with h | h | h <;> (clear * - h hcz hodd hs02 hmaxB hB hco hm_tot hL1; omega)
  · rcases hL3' with h | h <;> (clear * - h hcz hodd hs02 hmaxB hB hco hm_tot hL1; omega)
  · rcases hL3' with h | h <;> (clear * - h hcz hodd hs02 hmaxB hB hco hm_tot hL1; omega)

private lemma k0_co_F3_df5
    {s0 s1 s2 m0 m1 m2 B C co3 co2 c1 c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : 1 ≤ co3) (hB : B = co3 + co2 + c1) (hCB : C ≤ B) (hBC : B ≤ C)
    (hmax : B ≤ s0 + s1 + s2 - 1)
    (hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ (2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2))
    (hc3_s : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2)
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧
             2 * c2_0 ≤ m0 - 3 * c3_0 ∧ 2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2) :
    let M0 := (m0 - 3 * c3_0 - 2 * c2_0) + (c3_0 + c2_0)
    let M1 := (m1 - 3 * c3_1 - 2 * c2_1) + (c3_1 + c2_1)
    let M2 := (m2 - 3 * c3_2 - 2 * c2_2) + (c3_2 + c2_2)
    C ≤ s0 + (M1 + M2) / 2 + (M2 + M0) / 2 ∧
    C ≤ s1 + (M0 + M1) / 2 + (M2 + M0) / 2 ∧
    C ≤ s2 + (M0 + M1) / 2 + (M1 + M2) / 2 := by
  intro M0 M1 M2
  have hMsum : M0 + M1 + M2 = B + C := by
    dsimp only [M0, M1, M2]; clear * - hB hm_tot hc3_s hc2_s; omega
  have hMle : M0 ≤ m0 ∧ M1 ≤ m1 ∧ M2 ≤ m2 := by
    dsimp only [M0, M1, M2]; clear * - hc3_s hc2_s; omega
  have hMz : (M0 = 0 → m0 = 0) ∧ (M1 = 0 → m1 = 0) ∧ (M2 = 0 → m2 = 0) := by
    dsimp only [M0, M1, M2]; clear * - hc3_s hc2_s; omega
  have hdiv : ∀ sk Ma Mb Mr : ℕ, Ma + Mb + Mr = B + C →
      (sk = 0 ∧ B = C ∧ Mr = 0 → Ma % 2 = 0) →
      C ≤ sk + (Ma + Mr) / 2 + (Mr + Mb) / 2 := by
    intro sk Ma Mb Mr hS hspec
    by_cases hs : sk = 0
    · by_cases hbc : B = C
      · by_cases hmr : Mr = 0
        · have hev := hspec ⟨hs, hbc, hmr⟩; clear * - hs hbc hmr hS hev; omega
        · clear * - hs hbc hmr hS; omega
      · clear * - hCB hbc hS; omega
    · clear * - hs hCB hS; omega
  refine ⟨?_, ?_, ?_⟩
  · exact hdiv s0 M1 M0 M2 (by clear * - hMsum; omega) (fun ⟨hs0, _, hM2z⟩ => by
      have hm2z : m2 = 0 := hMz.2.2 hM2z
      have hm1_le1 : m1 ≤ 1 := by
        rcases hL2.2 with h | h <;> (clear * - hm2z hs0 h hL1; omega)
      have hs1z : s1 = 0 := by
        rcases hL4 with h | h | h <;> (clear * - h hm2z hm1_le1 hm_tot hc1 hco3; omega)
      have hm1z : m1 = 0 := by
        rcases hL2.2 with h | h <;> (clear * - h hs0 hs1z hmax hB hc1 hco3; omega)
      clear * - hm1z hMle; omega)
  · rw [Nat.add_comm M0 M1, Nat.add_comm M2 M0]
    exact hdiv s1 M1 M2 M0 (by clear * - hMsum; omega) (fun ⟨hs1, hbc, hM0z⟩ => by
      have hm0z : m0 = 0 := hMz.1 hM0z
      by_cases hm2z : m2 = 0
      · exfalso
        have hm1_le1 : m1 ≤ 1 := by
          rcases hL2.2 with h | h <;> (clear * - hm2z h hL1; omega)
        clear * - hm0z hm2z hm1_le1 hm_tot hc1 hco3; omega
      · by_cases hm1z : m1 = 0
        · clear * - hm1z hMle; omega
        · exfalso
          rcases hL3 with h | h | h
          · clear * - h hs1 hm0z hm_tot hB hbc hc1 hco3; omega
          · have hs0z : s0 = 0 := by rcases h.1 with h' | h' <;> omega
            have hs2z : s2 = 0 := by rcases h.2 with h' | h' <;> omega
            clear * - hs0z hs1 hs2z hmax hB hc1 hco3; omega
          · clear * - h hs1 hmax hB hc1 hco3; omega)
  · exact hdiv s2 M0 M2 M1 (by clear * - hMsum; omega) (fun ⟨hs2, hbc, hM1z⟩ => by
      have hm1z : m1 = 0 := hMz.2.1 hM1z
      rcases hL2.1 with hs0le | hm2z
      · exfalso
        have hs0z : s0 = 0 := by clear * - hs0le hs2; omega
        have h4s1 : 4 * s1 ≤ m2 := by
          rcases hL4 with hm0z | hs1z | h4
          · clear * - hm0z hs0z hs2 hL1 hmax hB hc1 hco3; omega
          · clear * - hs0z hs1z hs2 hmax hB hc1 hco3; omega
          · clear * - h4 hm1z; omega
        clear * - hs0z hs2 hm1z h4s1 hL1 hm_tot hmax hB hbc hBC hc1 hco3; omega
      · have hM2z : M2 = 0 := by clear * - hm2z hMle; omega
        clear * - hMsum hbc hM1z hM2z; omega)

private lemma k0_co_m0_zero_c0_2A
    {s0 s1 s2 m1 m2 B C co2 c1 c2_1 c2_2 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co2) (hB : B = co2 + c1)
    (hB' : c2_1 + c2_2 + c1 = B) (he : e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m1 = 2 * c2_1 + e1 ∧ m2 = 2 * c2_2 + e2)
    (hL1a : m1 + s0 ≤ m2 + s2) (hL1b : m2 + s1 ≤ s0)
    (_hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hm2p : 1 ≤ m2) (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hw1 : c2_1 = 0 ∨ q2 ≤ e1) (hw2 : c2_2 = 0 ∨ q2 ≤ e2)
    (hwg2 : c2_2 = 0 ∨ (c2_1 = s0 + s1 ∨ e1 < q2 + 2)) :
    e1 + c2_1 ≤ (s0 + s1) + C ∧ c2_2 + e1 ≤ mx + c1 + s1 ∧ c2_1 + e2 ≤ mx + c1 + s1 := by
  rcases hw1 with c1z | hq1 <;> rcases hw2 with c2z | hq2'
  · exfalso; clear * - c1z c2z hB' hB hco; linarith
  · rcases hwg2 with c2z' | hsat1 | he1
    · exfalso; clear * - c1z c2z' hB' hB hco; linarith
    · rcases hL3' with hl3 | hl3 <;>
        (clear * - c1z hsat1 hq2' hl3 hB' he hm hL1a hL1b hs20 hm2p hmax hmxB hmxC hc1 hco hq2;
         refine ⟨by linarith, by linarith, by linarith⟩)
    · rcases hL3' with hl3 | hl3 <;>
        (clear * - c1z he1 hq2' hl3 hB' he hm hL1a hL1b hs20 hm2p hmax hmxB hmxC hc1 hco hq2;
         refine ⟨by linarith, by linarith, by linarith⟩)
  · rcases hL3' with hl3 | hl3 <;>
      (clear * - c2z hq1 hl3 hB' he hm hL1a hL1b hs20 hm2p hmax hmxB hmxC hc1 hco hq2;
       refine ⟨by linarith, by linarith, by linarith⟩)
  · rcases hwg2 with c2z | hsat1 | he1
    · rcases hL3' with hl3 | hl3 <;>
        (clear * - c2z hq1 hq2' hl3 hB' he hm hL1a hL1b hs20 hm2p hmax hmxB hmxC hc1 hco hq2;
         refine ⟨by linarith, by linarith, by linarith⟩)
    · rcases hL3' with hl3 | hl3 <;>
        (clear * - hsat1 hq1 hq2' hl3 hB' he hm hL1a hL1b hs20 hm2p hmax hmxB hmxC hc1 hco hq2;
         refine ⟨by linarith, by linarith, by linarith⟩)
    · rcases hL3' with hl3 | hl3 <;>
        (clear * - he1 hq1 hq2' hl3 hB' he hm hL1a hL1b hs20 hm2p hmax hmxB hmxC hc1 hco hq2;
         refine ⟨by linarith, by linarith, by linarith⟩)

private lemma k0_co_m0_zero_c0_2B
    {s0 s1 s2 m1 m2 B C c1 c2_1 c2_2 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB' : c2_1 + c2_2 + c1 = B) (he : e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m1 = 2 * c2_1 + e1 ∧ m2 = 2 * c2_2 + e2)
    (hL1a : m1 + s0 ≤ m2 + s2) (hL1b : m2 + s1 ≤ s0)
    (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hm2p : 1 ≤ m2) (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hb1 : c2_1 = s0 + s1 ∨ e1 < q2 + 2) (hb2 : c2_2 = s1 + s2 ∨ e2 < q2 + 2) :
    e1 + c2_1 ≤ (s0 + s1) + C ∧ c2_2 + e1 ≤ mx + c1 + s1 ∧ c2_1 + e2 ≤ mx + c1 + s1 := by
  rcases hb1 with hsat1 | he1 <;> rcases hb2 with hsat2 | he2
  · exfalso; clear * - hsat1 hsat2 hB' hmax hmxB hc1; linarith
  · rcases hL3' with hl3 | hl3 <;>
      refine ⟨by linarith, by linarith, by linarith⟩
  · rcases hL3' with hl3 | hl3 <;>
      refine ⟨by linarith, by linarith, by linarith⟩
  · rcases hL3' with hl3 | hl3 <;>
      refine ⟨by linarith, by linarith, by linarith⟩

private lemma k0_co_m0_zero_c0
    {s0 s1 s2 m1 m2 B C co2 c1 c2_0 c2_1 c2_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co2) (hB : B = co2 + c1)
    (hmax : max B C + 1 ≤ s0 + s1 + s2)
    (hm_tot : m1 + m2 = 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧ 2 * c2_0 ≤ 0 ∧ 2 * c2_1 ≤ m1 ∧ 2 * c2_2 ≤ m2)
    (hm2p : 1 ≤ m2)
    (hwf2 : let T := (C + c1) / 3
      ((c2_1 = 0 ∨ T ≤ m1 - 2 * c2_1) ∧ (c2_2 = 0 ∨ T ≤ m2 - 2 * c2_2) ∧
       (c2_2 = 0 ∨ (c2_1 = s0 + s1 ∨ m1 - 2 * c2_1 < T + 2))) ∨
      ((c2_1 = s0 + s1 ∨ m1 - 2 * c2_1 < T + 2) ∧
       (c2_2 = s1 + s2 ∨ m2 - 2 * c2_2 < T + 2))) :
    let e1 := m1 - 2 * c2_1; let e2 := m2 - 2 * c2_2
    ((0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (0 + c2_0 ≤ 2 * (s0 + s2) ∧ e1 + c2_1 ≤ 2 * (s0 + s1) ∧ e2 + c2_2 ≤ 2 * (s1 + s2)) ∧
     (0 + c2_0 ≤ (s0 + s2) + C ∧ e1 + c2_1 ≤ (s0 + s1) + C ∧ e2 + c2_2 ≤ (s1 + s2) + C)) ∧
    (c2_2 + 0 ≤ max B C + c1 + s2 ∧ c2_2 + e1 ≤ max B C + c1 + s1 ∧
     c2_0 + e2 ≤ max B C + c1 + s2 ∧ c2_0 + e1 ≤ max B C + c1 + s0 ∧
     c2_1 + e2 ≤ max B C + c1 + s1 ∧ c2_1 + 0 ≤ max B C + c1 + s0) := by
  intro e1 e2
  set q2 := (C + c1) / 3
  set mx := max B C
  have hmxB : B ≤ mx := le_max_left B C
  have hmxC : C ≤ mx := le_max_right B C
  have hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2 := by clear * -; dsimp [q2]; omega
  have hs02 : s0 ≤ s2 := by clear * - hL2 hm2p; omega
  have hc0z : c2_0 = 0 := by clear * - hc2_s; omega
  have hB' : c2_1 + c2_2 + c1 = B := by clear * - hB hc2_s hc0z; omega
  have he : e1 + e2 = C + c1 := by dsimp only [e1, e2]; clear * - hm_tot hc2_s hc0z; omega
  have hm : m1 = 2 * c2_1 + e1 ∧ m2 = 2 * c2_2 + e2 := by
    dsimp only [e1, e2]; clear * - hc2_s; omega
  by_cases hm1z : m1 = 0
  · have h1z : c2_1 = 0 ∧ e1 = 0 := by clear * - hm1z hm; omega
    clear * - hc0z h1z hB' he hm hL1 hs02 hmxB hmxC hc1 hco
    refine ⟨⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  · have hs20 : s2 ≤ s0 + 1 := by clear * - hL2 hm1z; omega
    have hL1a := hL1.1; have hL1b := hL1.2
    have h12 : e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1 ∧
        e1 + c2_1 ≤ 2 * (s0 + s1) ∧ e2 + c2_2 ≤ 2 * (s1 + s2) ∧
        e2 + c2_2 ≤ (s1 + s2) + C ∧
        c2_2 ≤ mx + c1 + s2 ∧ e2 ≤ mx + c1 + s2 ∧ e1 ≤ mx + c1 + s0 ∧ c2_1 ≤ mx + c1 + s0 := by
      clear * - hc1 hB' he hm hL1a hL1b hs02 hs20 hm2p hmxB hmxC
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith⟩
    have hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
      rcases hL3 with h | ⟨h1, _⟩ | h
      · exact Or.inl h
      · exfalso; have := h1.resolve_right (by clear * - hm2p; omega); clear * - this hm2p hL1b; omega
      · exact Or.inr h
    have h3 : e1 + c2_1 ≤ (s0 + s1) + C ∧ c2_2 + e1 ≤ mx + c1 + s1 ∧ c2_1 + e2 ≤ mx + c1 + s1 := by
      rcases hwf2 with ⟨hw1, hw2, hwg2⟩ | ⟨hb1, hb2⟩
      · exact k0_co_m0_zero_c0_2A hc1 hco hB hB' he hmxB hmxC hmax hm hL1a hL1b hs02 hs20 hL3'
          hm2p hq2 hw1 hw2 hwg2
      · exact k0_co_m0_zero_c0_2B hc1 hB' he hmxB hmxC hmax hm hL1a hL1b hs02 hs20 hL3'
          hm2p hq2 hb1 hb2
    rw [hc0z]
    refine ⟨⟨⟨Nat.zero_le _, h12.1, h12.2.1⟩,
      ⟨Nat.zero_le _, h12.2.2.1, h12.2.2.2.1⟩,
      ⟨Nat.zero_le _, h3.1, h12.2.2.2.2.1⟩⟩,
      ⟨by simpa using h12.2.2.2.2.2.1, h3.2.1,
       by simpa using h12.2.2.2.2.2.2.1, by simpa using h12.2.2.2.2.2.2.2.1,
       h3.2.2, by simpa using h12.2.2.2.2.2.2.2.2⟩⟩

private lemma k0_co_c0_2B_m1z_s0
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (_hco : 1 ≤ co0 + co2') (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h0 : co0 = s0 + s2) (h2 : e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - h0 h2 hl3 hL4 hs02 hm hL1a hL1b hmax hmxB hmxC hB he hfc hc1 hq2;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2B_m1z_s2
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (_hco : 1 ≤ co0 + co2') (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (_hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (_hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h0 : e0 ≤ q2 + 1) (h2 : co2' = s1 + s2) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - h0 h2 hl3 hs02 hm hL1a hL1b hmax hmxB hB he hc1 hq2;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2B_m1z_none
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co0 + co2') (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h0 : e0 ≤ q2 + 1) (h2 : e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - h0 h2 hl3 hL4 hs02 hm hL1a hL1b hmax hmxB hmxC hB he hfc hc1 hco hq2;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2B_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co0 + co2') (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h0 : co0 = s0 + s2 ∨ e0 ≤ q2 + 1) (h2 : co2' = s1 + s2 ∨ e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
  · exfalso; clear * - h0 h2 hB hmxB hmax hc1; linarith
  · exact k0_co_c0_2B_m1z_s0 hc1 hco hB he hmxB hmxC hmax hm hL1 hs02 hL3 hL4 hfc hq2 h0 h2
  · exact k0_co_c0_2B_m1z_s2 hc1 hco hB he hmxB hmxC hmax hm hL1 hs02 hL3 hL4 hfc hq2 h0 h2
  · exact k0_co_c0_2B_m1z_none hc1 hco hB he hmxB hmxC hmax hm hL1 hs02 hL3 hL4 hfc hq2 h0 h2

private lemma k0_co_c0_2B_m1p_none
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (he0 : e0 ≤ q2 + 1) (he1 : e1 ≤ q2 + 1) (he2 : e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     co0 + e2 ≤ mx + c1 + s2 ∧ co0 + e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hl3 hL4 hs02 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hfc hc1 hq2 he0 he1 he2;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2B_m1p_sat0
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hsat : co0 = s0 + s2) (he1 : e1 ≤ q2 + 1) (he2 : e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     co0 + e2 ≤ mx + c1 + s2 ∧ co0 + e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hl3 hL4 hs02 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hfc hc1 hq2 hsat he1 he2;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2B_m1p_sat1
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hsat : co1 = s0 + s1) (he2 : e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     co0 + e2 ≤ mx + c1 + s2 ∧ co0 + e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hl3 hs02 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hq2 hsat he2;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2B_m1p_sat2
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hsat : co2' = s1 + s2) (he0 : e0 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     co0 + e2 ≤ mx + c1 + s2 ∧ co0 + e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hl3 hs02 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hq2 hsat he0;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1z_c0z
    {s0 s1 s2 m0 m2 B C c1 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco2 : 1 ≤ co2') (hB : co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq2' : q2 ≤ e2) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ e2 ≤ mx + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - hco2 hq2' hl3 hL4 hs02 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hq2;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1z_c0p_c2z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq0 : q2 ≤ e0) (c2z : co2' = 0) (he2 : e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - c2z he2 hq0 hl3 hL4 hs02 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hq2;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1z_c0p_s2
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (_hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (_hq0 : q2 ≤ e0) (hq2' : q2 ≤ e2) (hsat2 : co2' = s1 + s2) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - hq2' hsat2 hl3 hs02 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hq2;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1z_c0p_e2
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq0 : q2 ≤ e0) (hq2' : q2 ≤ e2) (he2 : e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - hq2' he2 hq0 hl3 hL4 hs02 hm hL1a hL1b hmax hmxB hmxC hB he hfc hc1 hq2;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1z_c0p
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq0 : q2 ≤ e0) (h2 : co2' = 0 ∨ q2 ≤ e2)
    (hg0 : co2' = s1 + s2 ∨ e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  rcases h2 with c2z | hq2'
  · rcases hg0 with hsat2 | he2
    · exfalso; clear * - c2z hsat2 hs02 hmax hmxB hB hc1; linarith
    · exact k0_co_c0_2A_m1z_c0p_c2z hc1 hB he hmxB hmxC hmax hm hL1 hs02 hL3 hL4 hfc hq2 hq0 c2z he2
  · rcases hg0 with hsat2 | he2
    · exact k0_co_c0_2A_m1z_c0p_s2 hc1 hB he hmxB hmxC hmax hm hL1 hs02 hL3 hL4 hfc hq2 hq0 hq2' hsat2
    · exact k0_co_c0_2A_m1z_c0p_e2 hc1 hB he hmxB hmxC hmax hm hL1 hs02 hL3 hL4 hfc hq2 hq0 hq2' he2

private lemma k0_co_c0_2A_m1p_c0z_c2z
    {s0 s1 s2 m0 m1 m2 B C c1 co1 e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco1 : 1 ≤ co1) (hB : co1 + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq1 : q2 ≤ e1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 ≤ 2 * (s1 + s2)) ∧
     (e0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 ≤ (s1 + s2) + C)) ∧
    (e0 ≤ mx + c1 + s2 ∧ e1 ≤ mx + c1 + s1 ∧
     e2 ≤ mx + c1 + s2 ∧ e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hl3 hs02 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hco1 hq2 hq1;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1p_c0z_c2p_c1z
    {s0 s1 s2 m0 m1 m2 B C c1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco2 : 1 ≤ co2') (hB : co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = e0 ∧ m1 = e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq2' : q2 ≤ e2) (hg2 : (s0 = 0 ∧ s1 = 0) ∨ e1 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 ≤ 2 * (s0 + s2) ∧ e1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 ≤ (s0 + s2) + C ∧ e1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     e2 ≤ mx + c1 + s2 ∧ e1 ≤ mx + c1 + s0 ∧
     e2 ≤ mx + c1 + s1 ∧ e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hg2 with ⟨hs0z, hs1z⟩ | he1
  · exfalso; clear * - hs0z hs1z hs20 hmax hmxB hB hc1 hco2; linarith
  · rcases hL3 with hl3 | hl3 <;>
      (clear * - he1 hq2' hl3 hL4 hs02 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hco2 hq2;
       refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
         ⟨by linarith, by linarith, by linarith⟩⟩,
         ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1p_c0z_c2p_c1p_s1
    {s0 s1 s2 m0 m1 m2 B C c1 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco2 : 1 ≤ co2') (hB : co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (_hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (_hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (_hfc : co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2) (_hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (_hq1 : q2 ≤ e1) (_hq2' : q2 ≤ e2) (hsat1 : co1 = s0 + s1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     e2 ≤ mx + c1 + s2 ∧ e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hsat1 hl3 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hco2;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1p_c0z_c2p_c1p_e1
    {s0 s1 s2 m0 m1 m2 B C c1 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco2 : 1 ≤ co2') (hB : co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hfc : co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2) (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq1 : q2 ≤ e1) (hq2' : q2 ≤ e2) (he1 : e1 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     e2 ≤ mx + c1 + s2 ∧ e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hq1 he1 hq2' hl3 hL4 hs02 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hfc hc1 hco2 hq2;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1p_c0z_c2p_c1p
    {s0 s1 s2 m0 m1 m2 B C c1 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco2 : 1 ≤ co2') (hB : co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hfc : co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2) (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq1 : q2 ≤ e1) (hq2' : q2 ≤ e2) (hg2 : co1 = s0 + s1 ∨ e1 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     e2 ≤ mx + c1 + s2 ∧ e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  rcases hg2 with hsat1 | he1
  · exact k0_co_c0_2A_m1p_c0z_c2p_c1p_s1 hc1 hco2 hB he hmxB hmxC hmax hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq1 hq2' hsat1
  · exact k0_co_c0_2A_m1p_c0z_c2p_c1p_e1 hc1 hco2 hB he hmxB hmxC hmax hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq1 hq2' he1

private lemma k0_co_c0_2A_m1p_c0p_e1e2_e0
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco0 : 1 ≤ co0) (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h1 : co1 = 0 ∨ q2 ≤ e1) (h2 : co2' = 0 ∨ q2 ≤ e2) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧
    co2' + e0 ≤ mx + c1 + s2 ∧ co1 + e0 ≤ mx + c1 + s0 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - h1 h2 hl3 hL4 hs02 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hco0 hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c0_2A_m1p_c0p_e1e2
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco0 : 1 ≤ co0) (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq0 : q2 ≤ e0) (he1 : e1 ≤ q2 + 1) (he2 : e2 ≤ q2 + 1)
    (h1 : co1 = 0 ∨ q2 ≤ e1) (h2 : co2' = 0 ∨ q2 ≤ e2) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     co0 + e2 ≤ mx + c1 + s2 ∧ co0 + e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have he0 := k0_co_c0_2A_m1p_c0p_e1e2_e0 hc1 hco0 hB he hmxB hmxC hmax hm hL1 hs02 hs20 hL3 hL4 hq2 h1 h2
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - he0 hl3 hL4 hs02 hs20 hm hL1a hL1b hmax hmxB hmxC hB he hfc hc1 hco0 hq2 hq0 he1 he2;
     refine ⟨⟨⟨he0.1, by linarith, by linarith⟩, ⟨he0.2.1, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨he0.2.2.1, by linarith, by linarith, by linarith, by linarith, he0.2.2.2⟩⟩)

private lemma k0_co_c0_2A_m1p_c0p_sat1
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco0 : 1 ≤ co0) (hB : co0 + co1 + co2' + c1 = B)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hsat1 : co1 = s0 + s1) (he2 : e2 ≤ q2 + 1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     co0 + e2 ≤ mx + c1 + s2 ∧ co0 + e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hl3 hs20 hm hL1a hL1b hmax hmxB hmxC hB hc1 hco0 hq2 hsat1 he2;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c0_2A_m1p_c0p_sat2
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco0 : 1 ≤ co0) (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hsat2 : co2' = s1 + s2) (h2 : co2' = 0 ∨ q2 ≤ e2) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     co0 + e2 ≤ mx + c1 + s2 ∧ co0 + e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  have hq2' : q2 ≤ e2 := by
    rcases h2 with c2z | hq2'
    · exfalso; clear * - c2z hsat2 hs02 hmax hmxB hB hc1 hco0; linarith
    · exact hq2'
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hq2' hl3 hs02 hm hL1a hL1b hmax hmxB hmxC hB he hc1 hco0 hq2 hsat2;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_bounds_c0_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' e0 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co0 + co2') (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m2 = 2 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hwf2 : ((co0 = 0 ∨ q2 ≤ e0) ∧ (co2' = 0 ∨ q2 ≤ e2) ∧
             (co0 = 0 ∨ (co2' = s1 + s2 ∨ e2 < q2 + 2))) ∨
            ((co0 = s0 + s2 ∨ e0 < q2 + 2) ∧ (co2' = s1 + s2 ∨ e2 < q2 + 2))) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co0 + e2 ≤ mx + c1 + s2) := by
  rcases hwf2 with ⟨hw0, hw2, hwg0⟩ | ⟨hb0, hb2⟩
  · by_cases hc0z : co0 = 0
    · subst hc0z
      have hco2p : 1 ≤ co2' := by clear * - hco; omega
      have hq2' : q2 ≤ e2 := hw2.resolve_left (by clear * - hco2p; omega)
      have hres := k0_co_c0_2A_m1z_c0z hc1 hco2p (by simpa using hB) he hmxB hmxC hmax
        ⟨by simpa using hm.1, hm.2⟩ hL1 hs02 hL3 hL4 hq2 hq2'
      simpa using hres
    · have hq0 : q2 ≤ e0 := hw0.resolve_left hc0z
      have hg0 : co2' = s1 + s2 ∨ e2 ≤ q2 + 1 := by
        rcases hwg0.resolve_left hc0z with h | h
        · exact Or.inl h
        · exact Or.inr (Nat.le_of_lt_succ h)
      exact k0_co_c0_2A_m1z_c0p hc1 hB he hmxB hmxC hmax hm hL1 hs02 hL3 hL4 hfc hq2 hq0 hw2 hg0
  · exact k0_co_c0_2B_m1z hc1 hco hB he hmxB hmxC hmax hm hL1 hs02 hL3 hL4 hfc hq2
      (hb0.imp_right Nat.le_of_lt_succ) (hb2.imp_right Nat.le_of_lt_succ)

private lemma k0_co_bounds_c0_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' e0 e1 e2 q2 mx : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co0 + co1 + co2') (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1)
    (hmxB : B ≤ mx) (hmxC : C ≤ mx) (hmax : mx + 1 ≤ s0 + s1 + s2)
    (hm : m0 = 2 * co0 + e0 ∧ m1 = 2 * co1 + e1 ∧ m2 = 2 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hwf2 : ((co0 = 0 ∨ q2 ≤ e0) ∧ (co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2) ∧
             (co0 = 0 ∨ ((co1 = s0 + s1 ∨ e1 < q2 + 2) ∧ (co2' = s1 + s2 ∨ e2 < q2 + 2))) ∧
             (co2' = 0 ∨ (co1 = s0 + s1 ∨ e1 < q2 + 2))) ∨
            ((co0 = s0 + s2 ∨ e0 < q2 + 2) ∧ (co1 = s0 + s1 ∨ e1 < q2 + 2) ∧
             (co2' = s1 + s2 ∨ e2 < q2 + 2))) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ mx + c1 + s2 ∧ co2' + e1 ≤ mx + c1 + s1 ∧
     co0 + e2 ≤ mx + c1 + s2 ∧ co0 + e1 ≤ mx + c1 + s0 ∧
     co1 + e2 ≤ mx + c1 + s1 ∧ co1 + e0 ≤ mx + c1 + s0) := by
  rcases hwf2 with ⟨hw0, hw1, hw2, hwg0, hwg2⟩ | ⟨hb0, hb1, hb2⟩
  · by_cases hc0z : co0 = 0
    · subst hc0z
      by_cases hc2z : co2' = 0
      · subst hc2z
        have hco1p : 1 ≤ co1 := by clear * - hco; omega
        have hq1 : q2 ≤ e1 := hw1.resolve_left (by clear * - hco1p; omega)
        have hres := k0_co_c0_2A_m1p_c0z_c2z hc1 hco1p (by simpa using hB) he hmxB hmxC hmax
          ⟨by simpa using hm.1, hm.2.1, by simpa using hm.2.2⟩ hL1 hs02 hs20 hL3 hq2 hq1
        simpa using hres
      · have hco2p : 1 ≤ co2' := Nat.pos_of_ne_zero hc2z
        have hq2' : q2 ≤ e2 := hw2.resolve_left hc2z
        have hg2 : co1 = s0 + s1 ∨ e1 ≤ q2 + 1 := (hwg2.resolve_left hc2z).imp_right Nat.le_of_lt_succ
        by_cases hc1z : co1 = 0
        · subst hc1z
          have hg2' : (s0 = 0 ∧ s1 = 0) ∨ e1 ≤ q2 + 1 :=
            hg2.imp_left (fun h => by clear * - h; omega)
          have hres := k0_co_c0_2A_m1p_c0z_c2p_c1z hc1 hco2p (by simpa using hB) he hmxB hmxC hmax
            ⟨by simpa using hm.1, by simpa using hm.2.1, hm.2.2⟩ hL1 hs02 hs20 hL3 hL4 hq2 hq2' hg2'
          simpa using hres
        · have hq1 : q2 ≤ e1 := hw1.resolve_left hc1z
          have hres := k0_co_c0_2A_m1p_c0z_c2p_c1p hc1 hco2p (by simpa using hB) he hmxB hmxC hmax
            ⟨by simpa using hm.1, hm.2.1, hm.2.2⟩ hL1 hs02 hs20 hL3 hL4 ⟨hfc.2.1, hfc.2.2⟩ hq2 hq1 hq2' hg2
          simpa using hres
    · have hco0p : 1 ≤ co0 := Nat.pos_of_ne_zero hc0z
      have hq0 : q2 ≤ e0 := hw0.resolve_left hc0z
      have hg0 := hwg0.resolve_left hc0z
      rcases hg0.1.imp_right Nat.le_of_lt_succ with hsat1 | he1 <;>
        rcases hg0.2.imp_right Nat.le_of_lt_succ with hsat2 | he2
      · exfalso; clear * - hsat1 hsat2 hB hmxB hmax hc1; linarith
      · exact k0_co_c0_2A_m1p_c0p_sat1 hc1 hco0p hB hmxB hmxC hmax hm hL1 hs20 hL3 hq2 hsat1 he2
      · exact k0_co_c0_2A_m1p_c0p_sat2 hc1 hco0p hB he hmxB hmxC hmax hm hL1 hs02 hL3 hq2 hsat2 hw2
      · exact k0_co_c0_2A_m1p_c0p_e1e2 hc1 hco0p hB he hmxB hmxC hmax hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq0 he1 he2 hw1 hw2
  · rcases hb0.imp_right Nat.le_of_lt_succ with s0' | e0' <;>
      rcases hb1.imp_right Nat.le_of_lt_succ with s1' | e1' <;>
      rcases hb2.imp_right Nat.le_of_lt_succ with s2' | e2'
    · exfalso; clear * - s0' s1' hB hmxB hmax hc1; linarith
    · exfalso; clear * - s0' s1' hB hmxB hmax hc1; linarith
    · exfalso; clear * - s0' s2' hB hmxB hmax hc1; linarith
    · exact k0_co_c0_2B_m1p_sat0 hc1 hB he hmxB hmxC hmax hm hL1 hs02 hs20 hL3 hL4 hfc hq2 s0' e1' e2'
    · exfalso; clear * - s1' s2' hB hmxB hmax hc1; linarith
    · exact k0_co_c0_2B_m1p_sat1 hc1 hB he hmxB hmxC hmax hm hL1 hs02 hs20 hL3 hq2 s1' e2'
    · exact k0_co_c0_2B_m1p_sat2 hc1 hB he hmxB hmxC hmax hm hL1 hs02 hL3 hq2 s2' e0'
    · exact k0_co_c0_2B_m1p_none hc1 hB he hmxB hmxC hmax hm hL1 hs02 hs20 hL3 hL4 hfc hq2 e0' e1' e2'

private lemma k0_co_bounds_c0
    {s0 s1 s2 m0 m1 m2 B C co2 c1 c2_0 c2_1 c2_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco : 1 ≤ co2) (hB : B = co2 + c1)
    (hmax : max B C + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ (2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2))
    (hfc : c2_0 ≤ s0 + s2 ∧ c2_1 ≤ s0 + s1 ∧ c2_2 ≤ s1 + s2)
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧ 2 * c2_0 ≤ m0 ∧ 2 * c2_1 ≤ m1 ∧ 2 * c2_2 ≤ m2)
    (hm2p : 1 ≤ m2)
    (hwf2 : let T := (C + c1) / 3
      ((c2_0 = 0 ∨ T ≤ m0 - 2 * c2_0) ∧ (c2_1 = 0 ∨ T ≤ m1 - 2 * c2_1) ∧
       (c2_2 = 0 ∨ T ≤ m2 - 2 * c2_2) ∧
       (c2_0 = 0 ∨ ((c2_1 = s0 + s1 ∨ m1 - 2 * c2_1 < T + 2) ∧
                    (c2_2 = s1 + s2 ∨ m2 - 2 * c2_2 < T + 2))) ∧
       (c2_2 = 0 ∨ (c2_1 = s0 + s1 ∨ m1 - 2 * c2_1 < T + 2))) ∨
      ((c2_0 = s0 + s2 ∨ m0 - 2 * c2_0 < T + 2) ∧
       (c2_1 = s0 + s1 ∨ m1 - 2 * c2_1 < T + 2) ∧
       (c2_2 = s1 + s2 ∨ m2 - 2 * c2_2 < T + 2))) :
    let e0 := m0 - 2 * c2_0; let e1 := m1 - 2 * c2_1; let e2 := m2 - 2 * c2_2
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + c2_0 ≤ 2 * (s0 + s2) ∧ e1 + c2_1 ≤ 2 * (s0 + s1) ∧ e2 + c2_2 ≤ 2 * (s1 + s2)) ∧
     (e0 + c2_0 ≤ (s0 + s2) + C ∧ e1 + c2_1 ≤ (s0 + s1) + C ∧ e2 + c2_2 ≤ (s1 + s2) + C)) ∧
    (c2_2 + e0 ≤ max B C + c1 + s2 ∧ c2_2 + e1 ≤ max B C + c1 + s1 ∧
     c2_0 + e2 ≤ max B C + c1 + s2 ∧ c2_0 + e1 ≤ max B C + c1 + s0 ∧
     c2_1 + e2 ≤ max B C + c1 + s1 ∧ c2_1 + e0 ≤ max B C + c1 + s0) := by
  by_cases hm0z : m0 = 0
  · subst hm0z
    have hwf2' : let T := (C + c1) / 3
      ((c2_1 = 0 ∨ T ≤ m1 - 2 * c2_1) ∧ (c2_2 = 0 ∨ T ≤ m2 - 2 * c2_2) ∧
       (c2_2 = 0 ∨ (c2_1 = s0 + s1 ∨ m1 - 2 * c2_1 < T + 2))) ∨
      ((c2_1 = s0 + s1 ∨ m1 - 2 * c2_1 < T + 2) ∧
       (c2_2 = s1 + s2 ∨ m2 - 2 * c2_2 < T + 2)) := by
      rcases hwf2 with ⟨_, h1, h2, _, hg2⟩ | ⟨_, h1, h2⟩
      · exact Or.inl ⟨h1, h2, hg2⟩
      · exact Or.inr ⟨h1, h2⟩
    simpa only [Nat.zero_sub] using k0_co_m0_zero_c0 hc1 hco hB hmax (by simpa using hm_tot)
      ⟨hL1.1, by simpa using hL1.2⟩ hL2 hL3 hc2_s hm2p hwf2'
  · set e0 := m0 - 2 * c2_0
    set e1 := m1 - 2 * c2_1
    set e2 := m2 - 2 * c2_2
    set q2 := (C + c1) / 3
    set mx := max B C
    have hmxB : B ≤ mx := le_max_left B C
    have hmxC : C ≤ mx := le_max_right B C
    have hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2 := by clear * -; dsimp [q2]; omega
    have hB' : c2_0 + c2_1 + c2_2 + c1 = B := by clear * - hB hc2_s; omega
    have hco' : 1 ≤ c2_0 + c2_1 + c2_2 := by clear * - hco hc2_s; omega
    have he : e0 + e1 + e2 = C + c1 := by
      dsimp only [e0, e1, e2]; clear * - hm_tot hc2_s; omega
    have hm : m0 = 2 * c2_0 + e0 ∧ m1 = 2 * c2_1 + e1 ∧ m2 = 2 * c2_2 + e2 := by
      dsimp only [e0, e1, e2]; clear * - hc2_s; omega
    have hs02 : s0 ≤ s2 := hL2.1.resolve_right (by clear * - hm2p; omega)
    have hL4' : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2 := by
      rcases hL4.resolve_left hm0z with hs1z | h4
      · clear * - hs1z; omega
      · exact h4
    by_cases hm1z : m1 = 0
    · subst hm1z
      have h1z : c2_1 = 0 ∧ e1 = 0 := by clear * - hm; omega
      have hL3' : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
        rcases hL3 with h | ⟨h1, _⟩ | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (Or.inl (h1.resolve_right (by clear * - hm2p; omega)))
        · exact Or.inr (Or.inr h)
      have hwf2' : ((c2_0 = 0 ∨ q2 ≤ e0) ∧ (c2_2 = 0 ∨ q2 ≤ e2) ∧
           (c2_0 = 0 ∨ (c2_2 = s1 + s2 ∨ e2 < q2 + 2))) ∨
          ((c2_0 = s0 + s2 ∨ e0 < q2 + 2) ∧ (c2_2 = s1 + s2 ∨ e2 < q2 + 2)) := by
        rcases hwf2 with ⟨h0, _, h2, hg0, _⟩ | ⟨h0, _, h2⟩
        · exact Or.inl ⟨h0, h2, hg0.imp_right And.right⟩
        · exact Or.inr ⟨h0, h2⟩
      have hcore := k0_co_bounds_c0_m1z hc1 (by clear * - hco' h1z; omega)
        (by clear * - hB' h1z; omega) (by clear * - he h1z; omega) hmxB hmxC hmax
        ⟨hm.1, hm.2.2⟩ ⟨by simpa using hL1.1, hL1.2⟩ hs02 hL3'
        ⟨hL4'.1, by simpa using hL4'.2⟩ ⟨hfc.1, hfc.2.2⟩ hq2 hwf2'
      rw [h1z.1, h1z.2]
      refine ⟨⟨⟨hcore.1.1.1, Nat.zero_le _, hcore.1.1.2⟩,
        ⟨hcore.1.2.1.1, Nat.zero_le _, hcore.1.2.1.2⟩,
        ⟨hcore.1.2.2.1, Nat.zero_le _, hcore.1.2.2.2⟩⟩,
        ⟨hcore.2.1, by clear * - hB' h1z hmxB; omega, hcore.2.2,
         by clear * - hB' h1z hmxB; omega, by clear * - he h1z hmxC; omega,
         by clear * - he h1z hmxC; omega⟩⟩
    · have hs20 : s2 ≤ s0 + 1 := hL2.2.resolve_right hm1z
      have hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
        rcases hL3 with h | ⟨h1, h2⟩ | h
        · exact Or.inl h
        · exfalso
          have hs0z : s0 = 0 := h1.resolve_right (by clear * - hm2p; omega)
          have hs2z : s2 = 0 := h2.resolve_right hm1z
          clear * - hs0z hs2z hL4' hmax hmxB hB' hc1; omega
        · exact Or.inr h
      exact k0_co_bounds_c0_m1p hc1 hco' hB' he hmxB hmxC hmax hm hL1 hs02 hs20 hL3' hL4' hfc hq2 hwf2

private lemma k0_co_c3p_wf_norm
    {fc0 fc1 fc2 m0 m1 m2 co2 C c1 c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ}
    (hfc : c3_0 + c2_0 ≤ fc0 ∧ c3_1 + c2_1 ≤ fc1 ∧ c3_2 + c2_2 ≤ fc2)
    (hc3_s : 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2)
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧
             2 * c2_0 ≤ m0 - 3 * c3_0 ∧ 2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2)
    (hwf3 : let T := (2 * co2 + C + c1) / 3
      ((c3_0 = 0 ∨ T ≤ m0 - 3 * c3_0) ∧ (c3_1 = 0 ∨ T ≤ m1 - 3 * c3_1) ∧
       (c3_2 = 0 ∨ T ≤ m2 - 3 * c3_2) ∧
       (c3_0 = 0 ∨ ((c3_1 = fc1 ∨ m1 - 3 * c3_1 < T + 3) ∧
                    (c3_2 = fc2 ∨ m2 - 3 * c3_2 < T + 3))) ∧
       (c3_2 = 0 ∨ (c3_1 = fc1 ∨ m1 - 3 * c3_1 < T + 3))) ∨
      ((c3_0 = fc0 ∨ m0 - 3 * c3_0 < T + 3) ∧
       (c3_1 = fc1 ∨ m1 - 3 * c3_1 < T + 3) ∧
       (c3_2 = fc2 ∨ m2 - 3 * c3_2 < T + 3)))
    (hwf2 : let T := (C + c1) / 3
      ((c2_0 = 0 ∨ T ≤ m0 - 3 * c3_0 - 2 * c2_0) ∧
       (c2_1 = 0 ∨ T ≤ m1 - 3 * c3_1 - 2 * c2_1) ∧
       (c2_2 = 0 ∨ T ≤ m2 - 3 * c3_2 - 2 * c2_2) ∧
       (c2_0 = 0 ∨ ((c2_1 = fc1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2) ∧
                    (c2_2 = fc2 - c3_2 ∨ m2 - 3 * c3_2 - 2 * c2_2 < T + 2))) ∧
       (c2_2 = 0 ∨ (c2_1 = fc1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2))) ∨
      ((c2_0 = fc0 - c3_0 ∨ m0 - 3 * c3_0 - 2 * c2_0 < T + 2) ∧
       (c2_1 = fc1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2) ∧
       (c2_2 = fc2 - c3_2 ∨ m2 - 3 * c3_2 - 2 * c2_2 < T + 2))) :
    let co0 := c3_0 + c2_0; let co1 := c3_1 + c2_1; let co2' := c3_2 + c2_2
    let e0 := m0 - 3 * c3_0 - 2 * c2_0; let e1 := m1 - 3 * c3_1 - 2 * c2_1
    let e2 := m2 - 3 * c3_2 - 2 * c2_2
    let q2 := (C + c1) / 3; let q3 := (2 * co2 + C + c1) / 3
    ((co0 = fc0 ∨ e0 ≤ q2 + 1) ∧ (co1 = fc1 ∨ e1 ≤ q2 + 1) ∧ (co2' = fc2 ∨ e2 ≤ q2 + 1)) ∨
    (((co0 = fc0 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) ∧
     ((co1 = fc1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2) ∧
     ((co2' = fc2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2) ∧
     (c2_0 = 0 ∨ q2 ≤ e0) ∧ (c2_1 = 0 ∨ q2 ≤ e1) ∧ (c2_2 = 0 ∨ q2 ≤ e2)) ∨
    ((co0 = 0 ∨ q2 ≤ e0) ∧ (co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2) ∧
     (c2_0 = 0 ∨ q2 ≤ e0) ∧ (c2_1 = 0 ∨ q2 ≤ e1) ∧ (c2_2 = 0 ∨ q2 ≤ e2) ∧
     (co0 = 0 ∨ ((co1 = fc1 ∨ e1 ≤ q2 + 1) ∧ (co2' = fc2 ∨ e2 ≤ q2 + 1)) ∨
       (c2_0 = 0 ∧ q3 ≤ e0 ∧
        ((co1 = fc1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2) ∧
        ((co2' = fc2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2))) ∧
     (co2' = 0 ∨ (co1 = fc1 ∨ e1 ≤ q2 + 1) ∨
       (c2_2 = 0 ∧ q3 ≤ e2 ∧ ((co1 = fc1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2)))) := by
  intro co0 co1 co2' e0 e1 e2 q2 q3
  have hq23 : q2 ≤ q3 := by dsimp only [q2, q3]; omega
  have h2b_step : ∀ {fc c3 c2 e : ℕ}, c3 + c2 ≤ fc →
      (c2 = fc - c3 ∨ e < q2 + 2) → (c3 + c2 = fc ∨ e ≤ q2 + 1) := fun hle h => by
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Nat.le_of_lt_succ h)
  have h3b_step : ∀ {fc m c3 c2 : ℕ}, c3 + c2 ≤ fc → 3 * c3 ≤ m → 2 * c2 ≤ m - 3 * c3 →
      (c3 = fc ∨ m - 3 * c3 < q3 + 3) →
      ((c3 + c2 = fc ∧ c2 = 0) ∨ 2 * c2 + (m - 3 * c3 - 2 * c2) ≤ q3 + 2) := fun h1 h2 h3 h => by
    rcases h with h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (by omega)
  have hco_step : ∀ {m c3 c2 : ℕ},
      (c3 = 0 ∨ q3 ≤ m - 3 * c3) → (c2 = 0 ∨ q2 ≤ m - 3 * c3 - 2 * c2) →
      (c3 + c2 = 0 ∨ q2 ≤ m - 3 * c3 - 2 * c2) := fun {_ _ c2} h3 h2 => by
    by_cases hc2 : c2 = 0
    · rcases h3 with h3 | h3
      · exact Or.inl (by omega)
      · exact Or.inr (by clear * - h3 hc2 hq23; omega)
    · exact Or.inr (h2.resolve_left hc2)
  rcases hwf2 with ⟨h20, h21, h22, hg20, hg22⟩ | ⟨hb0, hb1, hb2⟩
  · rcases hwf3 with ⟨h30, h31, h32, hg30, hg32⟩ | ⟨h3b0, h3b1, h3b2⟩
    · refine Or.inr (Or.inr ⟨hco_step h30 h20, hco_step h31 h21, hco_step h32 h22,
        h20, h21, h22, ?_, ?_⟩)
      · by_cases hc20 : c2_0 = 0
        · by_cases hc30 : c3_0 = 0
          · exact Or.inl (by dsimp [co0]; omega)
          · refine Or.inr (Or.inr ⟨hc20, ?_, ?_, ?_⟩)
            · have := h30.resolve_left hc30; dsimp only [e0]; clear * - this hc20; omega
            · exact h3b_step hfc.2.1 hc3_s.2.1 hc2_s.2.2.1 (hg30.resolve_left hc30).1
            · exact h3b_step hfc.2.2 hc3_s.2.2 hc2_s.2.2.2 (hg30.resolve_left hc30).2
        · exact Or.inr (Or.inl ⟨h2b_step hfc.2.1 (hg20.resolve_left hc20).1,
            h2b_step hfc.2.2 (hg20.resolve_left hc20).2⟩)
      · by_cases hc22 : c2_2 = 0
        · by_cases hc32 : c3_2 = 0
          · exact Or.inl (by dsimp [co2']; omega)
          · refine Or.inr (Or.inr ⟨hc22, ?_, ?_⟩)
            · have := h32.resolve_left hc32; dsimp only [e2]; clear * - this hc22; omega
            · exact h3b_step hfc.2.1 hc3_s.2.1 hc2_s.2.2.1 (hg32.resolve_left hc32)
        · exact Or.inr (Or.inl (h2b_step hfc.2.1 (hg22.resolve_left hc22)))
    · exact Or.inr (Or.inl ⟨h3b_step hfc.1 hc3_s.1 hc2_s.2.1 h3b0,
        h3b_step hfc.2.1 hc3_s.2.1 hc2_s.2.2.1 h3b1,
        h3b_step hfc.2.2 hc3_s.2.2 hc2_s.2.2.2 h3b2, h20, h21, h22⟩)
  · exact Or.inl ⟨h2b_step hfc.1 hb0, h2b_step hfc.2.1 hb1, h2b_step hfc.2.2 hb2⟩

private lemma k0_co_c3p_small_m0z
    {s0 s1 s2 m1 m2 B C c1 co1 co2' c2_1 c2_2 e1 e2 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co1 + co2' + c1 = B)
    (he : e1 + e2 = C + c1) (h3B : 3 * B < C)
    (hc2_le : c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ s0) (hs02 : s0 ≤ s2)
    (hL2b : s2 ≤ s0 + 1 ∨ m1 = 0)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hm2p : 1 ≤ m2) :
    ((0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (0 + 0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (0 + 0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + 0 ≤ C + c1 + s2 ∧ co2' + e1 ≤ C + c1 + s1 ∧
     0 + e2 ≤ C + c1 + s2 ∧ 0 + e1 ≤ C + c1 + s0 ∧
     co1 + e2 ≤ C + c1 + s1 ∧ co1 + 0 ≤ C + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL2b with hs20 | hm1z
  · rcases hL3 with hl3 | ⟨hs0, _⟩ | hl3
    · clear * - hc1 hB he h3B hc2_le hm hL1a hL1b hs02 hs20 hl3 hm2p
      refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩,
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
    · exfalso; have := hs0.resolve_right (by omega); clear * - this hm2p hL1b; omega
    · clear * - hc1 hB he h3B hc2_le hm hL1a hL1b hs02 hs20 hl3 hm2p
      refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith⟩⟩,
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩
  · clear * - hc1 hB he h3B hc2_le hm hL1a hL1b hs02 hm1z hm2p
    refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩⟩,
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma k0_co_c3p_small_13_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B)
    (he : e0 + e1 + e2 = C + c1) (h3B : 3 * B < C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2) :
    (e1 ≤ s0 + s1 + c1 ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ C + c1 + s2 ∧ co2' + e1 ≤ C + c1 + s1 ∧
     co0 + e2 ≤ C + c1 + s2 ∧ co0 + e1 ≤ C + c1 + s0 ∧
     co1 + e2 ≤ C + c1 + s1 ∧ co1 + e0 ≤ C + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hc1 hB he h3B hmax hc2_le hm hL1a hL1b hs02 hs20 hl3 hL4;
     refine ⟨⟨by linarith, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c3p_small_13_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' c2_0 c2_2 e0 e2 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co2' + c1 = B)
    (he : e0 + e2 = C + c1) (h3B : 3 * B < C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m2) :
    ((e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ C + c1 + s2 ∧ co0 + e2 ≤ C + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - hc1 hB he h3B hmax hc2_le hm hL1a hL1b hs02 hl3 hL4;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c3p_small_F1a0
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (h3B : 3 * B < C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hreg : (co0 = s0 + s2 ∨ e0 ≤ q2 + 1) ∨
            ((co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) ∨
            ((co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2))) :
    e0 ≤ s0 + s2 + c1 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hreg with (hsat | he0) | (⟨hsat, _⟩ | h3b) | ⟨h1, h2⟩
  · clear * - hsat hB h3B hmax hL4 hc1; linarith
  · clear * - he0 hmax hL4 hq2 hc1; linarith
  · clear * - hsat hB h3B hmax hL4 hc1; linarith
  · clear * - h3b hB h3B hmax hL4 hc2_le hq3 hc1; linarith
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      (clear * - h1 h2 hc1 hB he h3B hmax hc2_le hm hL1a hL1b hL4 hq2; linarith)

private lemma k0_co_c3p_small_F1a2
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_0 + c2_1 + c2_2 + 1 ≤ co0 + co1 + co2')
    (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (h3B : 3 * B < C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ (s0 = 0 ∧ (s2 = 0 ∨ m1 = 0)) ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hreg : (co2' = s1 + s2 ∨ e2 ≤ q2 + 1) ∨
            ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2) ∨
            (co0 = 0 ∧ (co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2))) :
    e2 ≤ s1 + s2 + c1 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hreg with (hsat | he2) | (⟨hsat, _⟩ | h3b) | ⟨hc0z, h1, h2⟩
  · clear * - hsat hB h3B hmax hs02 hc1; linarith
  · clear * - he2 hmax hs02 hq2 hc1; linarith
  · clear * - hsat hB h3B hmax hs02 hc1; linarith
  · rcases hL3 with hl3 | ⟨hl3, _⟩ | hl3 <;>
      (clear * - h3b hl3 hco3 hB he h3B hmax hs02 hc2_le hm hL1a hL1b hq3 hc1; linarith)
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso; clear * - hc0z h1 h2 hco3; linarith
    · rcases hL3 with hl3 | ⟨hl3, _⟩ | hl3 <;>
        (clear * - hc0z h1 h2 hl3 hc1 hco3 hB he h3B hmax hc2_le hm hL1a hL1b hs02 hq2; linarith)
    · rcases hL3 with hl3 | ⟨hl3, _⟩ | hl3 <;>
        (clear * - hc0z h1 h2 hl3 hc1 hco3 hB he h3B hmax hc2_le hm hL1a hL1b hs02 hq2; linarith)
    · rcases hL3 with hl3 | ⟨hl3, _⟩ | hl3 <;>
        (clear * - hc0z h1 h2 hl3 hc1 hco3 hB he h3B hmax hc2_le hm hL1a hL1b hs02 hq2; linarith)

private lemma k0_co_bounds_c3p_small
    {s0 s1 s2 m0 m1 m2 B C co3 co2 c1 c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : 1 ≤ co3) (hB : B = co3 + co2 + c1) (h3B : 3 * B < C)
    (hmax : C + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ (2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2))
    (hfc : c3_0 + c2_0 ≤ s0 + s2 ∧ c3_1 + c2_1 ≤ s0 + s1 ∧ c3_2 + c2_2 ≤ s1 + s2)
    (hc3_s : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2)
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧
             2 * c2_0 ≤ m0 - 3 * c3_0 ∧ 2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2)
    (hm2p : 1 ≤ m2)
    (hwf3 : let T := (2 * co2 + C + c1) / 3
      ((c3_0 = 0 ∨ T ≤ m0 - 3 * c3_0) ∧ (c3_1 = 0 ∨ T ≤ m1 - 3 * c3_1) ∧
       (c3_2 = 0 ∨ T ≤ m2 - 3 * c3_2) ∧
       (c3_0 = 0 ∨ ((c3_1 = s0 + s1 ∨ m1 - 3 * c3_1 < T + 3) ∧
                    (c3_2 = s1 + s2 ∨ m2 - 3 * c3_2 < T + 3))) ∧
       (c3_2 = 0 ∨ (c3_1 = s0 + s1 ∨ m1 - 3 * c3_1 < T + 3))) ∨
      ((c3_0 = s0 + s2 ∨ m0 - 3 * c3_0 < T + 3) ∧
       (c3_1 = s0 + s1 ∨ m1 - 3 * c3_1 < T + 3) ∧
       (c3_2 = s1 + s2 ∨ m2 - 3 * c3_2 < T + 3)))
    (hwf2 : let T := (C + c1) / 3
      ((c2_0 = 0 ∨ T ≤ m0 - 3 * c3_0 - 2 * c2_0) ∧
       (c2_1 = 0 ∨ T ≤ m1 - 3 * c3_1 - 2 * c2_1) ∧
       (c2_2 = 0 ∨ T ≤ m2 - 3 * c3_2 - 2 * c2_2) ∧
       (c2_0 = 0 ∨ ((c2_1 = s0 + s1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2) ∧
                    (c2_2 = s1 + s2 - c3_2 ∨ m2 - 3 * c3_2 - 2 * c2_2 < T + 2))) ∧
       (c2_2 = 0 ∨ (c2_1 = s0 + s1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2))) ∨
      ((c2_0 = s0 + s2 - c3_0 ∨ m0 - 3 * c3_0 - 2 * c2_0 < T + 2) ∧
       (c2_1 = s0 + s1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2) ∧
       (c2_2 = s1 + s2 - c3_2 ∨ m2 - 3 * c3_2 - 2 * c2_2 < T + 2))) :
    let co0 := c3_0 + c2_0; let co1 := c3_1 + c2_1; let co2' := c3_2 + c2_2
    let e0 := m0 - 3 * c3_0 - 2 * c2_0; let e1 := m1 - 3 * c3_1 - 2 * c2_1
    let e2 := m2 - 3 * c3_2 - 2 * c2_2
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ C + c1 + s2 ∧ co2' + e1 ≤ C + c1 + s1 ∧
     co0 + e2 ≤ C + c1 + s2 ∧ co0 + e1 ≤ C + c1 + s0 ∧
     co1 + e2 ≤ C + c1 + s1 ∧ co1 + e0 ≤ C + c1 + s0) := by
  have hwf := k0_co_c3p_wf_norm hfc hc3_s.2 hc2_s hwf3 hwf2
  set co0 := c3_0 + c2_0; set co1 := c3_1 + c2_1; set co2' := c3_2 + c2_2
  set e0 := m0 - 3 * c3_0 - 2 * c2_0; set e1 := m1 - 3 * c3_1 - 2 * c2_1
  set e2 := m2 - 3 * c3_2 - 2 * c2_2
  set q2 := (C + c1) / 3; set q3 := (2 * co2 + C + c1) / 3
  have hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2 := by clear * -; dsimp [q2]; omega
  have hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
      2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2 := by
    have hc2s1 := hc2_s.1; clear * - hc2s1; dsimp [q3]; rw [hc2s1]; omega
  have hco3' : c2_0 + c2_1 + c2_2 + 1 ≤ co0 + co1 + co2' := by
    dsimp only [co0, co1, co2']; clear * - hco3 hc3_s; omega
  have hB' : co0 + co1 + co2' + c1 = B := by
    dsimp only [co0, co1, co2']; clear * - hB hc3_s hc2_s; omega
  have he : e0 + e1 + e2 = C + c1 := by
    dsimp only [e0, e1, e2]; clear * - hm_tot hc3_s hc2_s; omega
  have hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2' := by
    dsimp only [co0, co1, co2']; clear * -; omega
  have hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2 := by
    dsimp only [co0, co1, co2', e0, e1, e2]; clear * - hc3_s hc2_s; omega
  have hs02 : s0 ≤ s2 := hL2.1.resolve_right (by clear * - hm2p; omega)
  by_cases hm0z : m0 = 0
  · subst hm0z
    have h0z : co0 = 0 ∧ e0 = 0 := by clear * - hm hc2_le; omega
    rw [h0z.1, h0z.2]
    exact k0_co_c3p_small_m0z hc1 (by clear * - hB' h0z; omega) (by clear * - he h0z; omega)
      h3B ⟨hc2_le.2.1, hc2_le.2.2⟩ ⟨hm.2.1, hm.2.2⟩ ⟨hL1.1, by simpa using hL1.2⟩
      hs02 hL2.2 hL3 hm2p
  · have hL4' : 2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2 := by
      rcases hL4.resolve_left hm0z with hs1z | h4
      · clear * - hs1z; omega
      · exact h4
    have hL3_0 : m1 + m2 ≤ 3 * s1 + 3 ∨ (s0 = 0 ∧ (s2 = 0 ∨ m1 = 0)) ∨ s0 + s2 ≤ 2 * s1 + 2 := by
      rcases hL3 with h | ⟨h1, h2⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1.resolve_right (by clear * - hm2p; omega), h2⟩)
      · exact Or.inr (Or.inr h)
    have hreg0 : (co0 = s0 + s2 ∨ e0 ≤ q2 + 1) ∨
        ((co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) ∨
        ((co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2)) := by
      rcases hwf with ⟨h0, _, _⟩ | ⟨h0, _, _, _, _, _⟩ | ⟨_, h1, h2, _, _, _, _, _⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hreg2 : (co2' = s1 + s2 ∨ e2 ≤ q2 + 1) ∨
        ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2) ∨
        (co0 = 0 ∧ (co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2)) := by
      rcases hwf with ⟨_, _, h2⟩ | ⟨_, _, h2, _, _, _⟩ | ⟨_, h1, h2, _, _, _, hg0, _⟩
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · rcases hg0 with hc0z | ⟨_, hb2⟩ | ⟨_, _, _, h3b2⟩
        · exact Or.inr (Or.inr ⟨hc0z, h1, h2⟩)
        · exact Or.inl hb2
        · exact Or.inr (Or.inl h3b2)
    have hF1a0 := k0_co_c3p_small_F1a0 hc1 hB' he h3B hmax hc2_le hm hL1 hL4' hq2 hq3 hreg0
    have hF1a2 := k0_co_c3p_small_F1a2 hc1 hco3' hB' he h3B hmax hc2_le hm hL1 hs02 hL3_0 hq2 hq3 hreg2
    by_cases hm1z : m1 = 0
    · subst hm1z
      have h1z : co1 = 0 ∧ c2_1 = 0 ∧ e1 = 0 := by clear * - hm hc2_le; omega
      have hL3' : m2 ≤ 3 * s1 + 3 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
        rcases hL3_0 with h | ⟨h1, _⟩ | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h)
      have h13 := k0_co_c3p_small_13_m1z hc1 (by clear * - hB' h1z; omega)
        (by clear * - he h1z; omega) h3B hmax ⟨hc2_le.1, hc2_le.2.2⟩ ⟨hm.1, hm.2.2⟩
        ⟨by simpa using hL1.1, hL1.2⟩ hs02 hL3' ⟨hL4'.1, by simpa using hL4'.2⟩
      rw [h1z.1, h1z.2.2]
      refine ⟨⟨⟨hF1a0, Nat.zero_le _, hF1a2⟩,
        ⟨h13.1.1.1, Nat.zero_le _, h13.1.1.2⟩,
        ⟨h13.1.2.1, Nat.zero_le _, h13.1.2.2⟩⟩,
        ⟨h13.2.1, by clear * - hB' h3B; omega, h13.2.2, by clear * - hB' h3B; omega,
         by clear * - he; omega, by clear * - he; omega⟩⟩
    · have hs20 : s2 ≤ s0 + 1 := hL2.2.resolve_right hm1z
      have hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
        rcases hL3_0 with h | ⟨h1, h2⟩ | h
        · exact Or.inl h
        · exfalso; have hs2z := h2.resolve_right hm1z; clear * - h1 hs2z hL4' hmax; omega
        · exact Or.inr h
      have h13 := k0_co_c3p_small_13_m1p hc1 hB' he h3B hmax hc2_le hm hL1 hs02 hs20 hL3' hL4'
      exact ⟨⟨⟨hF1a0, h13.1.1, hF1a2⟩, h13.1.2.1, h13.1.2.2⟩, h13.2⟩

private lemma k0_co_c3p_m0z_3
    {s0 s1 s2 m1 m2 B C c1 co1 co2' c2_1 c2_2 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_1 + c2_2 + 1 ≤ co1 + co2') (hB : co1 + co2' + c1 = B)
    (he : e1 + e2 = C + c1) (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (_hm2p : 1 ≤ m2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (_hq3 : 3 * q3 ≤ 2 * (c2_1 + c2_2) + C + c1 ∧ 2 * (c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hwf : ((co1 = s0 + s1 ∨ e1 ≤ q2 + 1) ∧ (co2' = s1 + s2 ∨ e2 ≤ q2 + 1)) ∨
      (((co1 = s0 + s1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2) ∧
       ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2) ∧
       (c2_1 = 0 ∨ q2 ≤ e1) ∧ (c2_2 = 0 ∨ q2 ≤ e2)) ∨
      ((co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2) ∧
       (co2' = 0 ∨ (co1 = s0 + s1 ∨ e1 ≤ q2 + 1) ∨
        (c2_2 = 0 ∧ q3 ≤ e2 ∧ ((co1 = s0 + s1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2))))) :
    e1 + co1 ≤ (s0 + s1) + C ∧ co2' + e1 ≤ C + c1 + s1 ∧ co1 + e2 ≤ C + c1 + s1 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  have hF1c : e1 + co1 ≤ (s0 + s1) + C := by
    clear * - hc1 hco3 hB hBC he hm hc2_le hL1a hL1b hs02 hs20 ; linarith
  refine ⟨hF1c, ?_, ?_⟩
  · -- co2' + e1 ≤ C + c1 + s1
    rcases hwf with ⟨hb1, _⟩ | ⟨h3b1, _, _, h2a2⟩ | ⟨_, hw2, hwg2⟩
    · rcases hb1 with h | h <;> rcases hL3 with hl3 | hl3 <;>
        (clear * - h hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2; linarith)
    · rcases h3b1 with ⟨h, _⟩ | h
      · clear * - h hB hBC he hm hc2_le hL1a hL1b hs02 hs20 hmax hc1; linarith
      · rcases h2a2 with a2 | a2 <;> rcases hL3 with hl3 | hl3 <;>
          (clear * - h a2 hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2 ; linarith)
    · rcases hwg2 with c2z | hb1 | ⟨hc22, hq32, h3b1⟩
      · clear * - c2z he; linarith
      · rcases hb1 with h | h <;> rcases hL3 with hl3 | hl3 <;>
          (clear * - h hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2; linarith)
      · rcases h3b1 with ⟨h, _⟩ | h
        · clear * - h hB hBC he hm hc2_le hL1a hL1b hs02 hs20 hmax hc1; linarith
        · rcases hL3 with hl3 | hl3 <;>
            (clear * - hc22 hq32 h hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2 ; linarith)
  · -- co1 + e2 ≤ C + c1 + s1
    rcases hwf with ⟨_, hb2⟩ | ⟨_, h3b2, h2a1, _⟩ | ⟨hw1, _, _⟩
    · rcases hb2 with h | h <;> rcases hL3 with hl3 | hl3 <;>
        (clear * - h hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2; linarith)
    · rcases h3b2 with ⟨h, _⟩ | h
      · clear * - h hB hBC he hm hc2_le hL1a hL1b hs02 hs20 hmax hc1; linarith
      · rcases h2a1 with a1 | a1 <;> rcases hL3 with hl3 | hl3 <;>
          (clear * - h a1 hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2 ; linarith)
    · rcases hw1 with c1z | hq1
      · clear * - c1z he; linarith
      · rcases hL3 with hl3 | hl3 <;>
          (clear * - hq1 hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2; linarith)

private lemma k0_co_c3p_2B_g0_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (_hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h2b0 : co0 = s0 + s2 ∨ e0 ≤ q2 + 1) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
    co2' + e0 ≤ C + c1 + s2 ∧ co1 + e0 ≤ C + c1 + s0 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2b0 with h0 | h0 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - h0 hl3 hc1 hB he hBC hmax hm hL1a hL1b hs02 hs20 hL4 hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_2B_g0_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' c2_0 c2_2 e0 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co2' + c1 = B) (he : e0 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h2b0 : co0 = s0 + s2 ∨ e0 ≤ q2 + 1) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
    co2' + e0 ≤ C + c1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2b0 with h0 | h0 <;> rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - h0 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_2B_g1_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h2b1 : co1 = s0 + s1 ∨ e1 ≤ q2 + 1) :
    e1 ≤ s0 + s1 + c1 ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e1 + co1 ≤ (s0 + s1) + C ∧
    co2' + e1 ≤ C + c1 + s1 ∧ co0 + e1 ≤ C + c1 + s0 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2b1 with h1 | h1 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - h1 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hL4 hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_2B_g2_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h2b2 : co2' = s1 + s2 ∨ e2 ≤ q2 + 1) :
    e2 ≤ s1 + s2 + c1 ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
    co0 + e2 ≤ C + c1 + s2 ∧ co1 + e2 ≤ C + c1 + s1 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2b2 with h2 | h2 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - h2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hL4 hfc hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_2B_g2_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' c2_0 c2_2 e0 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co2' + c1 = B) (he : e0 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h2b2 : co2' = s1 + s2 ∨ e2 ≤ q2 + 1) :
    e2 ≤ s1 + s2 + c1 ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
    co0 + e2 ≤ C + c1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2b2 with h2 | h2 <;> rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - h2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_3B2A_g0_m1p_bnd
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hb0 : 2 * c2_0 + e0 ≤ q3 + 2) (h2a1 : c2_1 = 0 ∨ q2 ≤ e1) (h2a2 : c2_2 = 0 ∨ q2 ≤ e2) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
    co2' + e0 ≤ C + c1 + s2 ∧ co1 + e0 ≤ C + c1 + s0 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  have hF0 : e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C := by
    rcases hL3 with hl3 | hl3 <;>
      (clear * - hb0 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hL4 hfc hq2 hq3;
       refine ⟨by linarith, by linarith⟩)
  have hF0' : e0 ≤ s0 + s2 + c1 ∧ co2' + e0 ≤ C + c1 + s2 ∧ co1 + e0 ≤ C + c1 + s0 := by
    rcases h2a1 with a1 | a1 <;> rcases h2a2 with a2 | a2 <;> rcases hL3 with hl3 | hl3 <;>
      (clear * - hb0 a1 a2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hL4 hfc hq2 hq3;
       refine ⟨by linarith, by linarith, by linarith⟩)
  exact ⟨hF0'.1, hF0.1, hF0.2, hF0'.2.1, hF0'.2.2⟩

private lemma k0_co_c3p_3B2A_g0_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' c2_0 c2_2 e0 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co2' + c1 = B) (he : e0 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_2) + C + c1 ∧ 2 * (c2_0 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (h3b0 : (co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) (h2a2 : c2_2 = 0 ∨ q2 ≤ e2) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
    co2' + e0 ≤ C + c1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h3b0 with ⟨hsat, _⟩ | hb0
  · exact k0_co_c3p_2B_g0_m1z hc1 hB he hBC hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 (Or.inl hsat)
  · rcases h2a2 with a2 | a2 <;> rcases hL3 with hl3 | hl3 | hl3 <;>
      (clear * - hb0 a2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2 hq3;
       refine ⟨by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_3B2A_g1_m1p_4
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (_hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hb1 : 2 * c2_1 + e1 ≤ q3 + 2) (h2a0 : c2_0 = 0 ∨ q2 ≤ e0) (h2a2 : c2_2 = 0 ∨ q2 ≤ e2) :
    e1 ≤ s0 + s1 + c1 ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e1 + co1 ≤ (s0 + s1) + C ∧
    co2' + e1 ≤ C + c1 + s1 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  have hF1 : e1 + co1 ≤ 2 * (s0 + s1) ∧ e1 + co1 ≤ (s0 + s1) + C := by
    rcases hL3 with hl3 | hl3 <;>
      (clear * - hb1 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2 hq3;
       refine ⟨by linarith, by linarith⟩)
  have hF1' : e1 ≤ s0 + s1 + c1 ∧ co2' + e1 ≤ C + c1 + s1 := by
    rcases h2a0 with a0 | a0 <;> rcases h2a2 with a2 | a2 <;> rcases hL3 with hl3 | hl3 <;>
      (clear * - hb1 a0 a2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hq2 hq3;
       refine ⟨by linarith, by linarith⟩)
  exact ⟨hF1'.1, hF1.1, hF1.2, hF1'.2⟩

private lemma k0_co_c3p_3B2A_g1_m1p_F201
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (_hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hb1 : 2 * c2_1 + e1 ≤ q3 + 2) (h2a0 : c2_0 = 0 ∨ q2 ≤ e0) (h2a2 : c2_2 = 0 ∨ q2 ≤ e2)
    (h0ex : co0 = 0 ∨ (c2_0 = 0 ∧ q3 ≤ e0) ∨ (co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) :
    co0 + e1 ≤ C + c1 + s0 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h0ex with c0z | ⟨hc20, hq30⟩ | ⟨hsat0, hc20⟩ | hb0
  · clear * - c0z he; linarith
  · rcases h2a2 with a2 | a2 <;> rcases hL3 with hl3 | hl3 <;>
      (clear * - hb1 hc20 hq30 a2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs20 hL4 hq2 hq3; linarith)
  · rcases h2a2 with a2 | a2 <;> rcases hL3 with hl3 | hl3 <;>
      (clear * - hb1 hsat0 hc20 a2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs20 hL4 hq2 hq3; linarith)
  · rcases h2a0 with a0 | a0 <;> rcases h2a2 with a2 | a2 <;> rcases hL3 with hl3 | hl3 <;>
      (clear * - hb1 hb0 a0 a2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs20 hL4 hq2 hq3; linarith)

private lemma k0_co_c3p_3B2A_g2_m1p_3
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (_hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hb2 : 2 * c2_2 + e2 ≤ q3 + 2) (h2a0 : c2_0 = 0 ∨ q2 ≤ e0) (h2a1 : c2_1 = 0 ∨ q2 ≤ e1) :
    e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧ co1 + e2 ≤ C + c1 + s1 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2a0 with a0 | a0 <;> rcases h2a1 with a1 | a1 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - hb2 a0 a1 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hfc hq2 hq3;
     refine ⟨by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_3B2A_g2_m1p_2_hb0
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1)
    (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hb2 : 2 * c2_2 + e2 ≤ q3 + 2) (h2a0 : c2_0 = 0 ∨ q2 ≤ e0) (h2a1 : c2_1 = 0 ∨ q2 ≤ e1)
    (hb0 : 2 * c2_0 + e0 ≤ q3 + 2) :
    e2 ≤ s1 + s2 + c1 ∧ co0 + e2 ≤ C + c1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2a0 with a0 | a0 <;> rcases h2a1 with a1 | a1 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - hb2 hb0 a0 a1 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2 hq3;
     refine ⟨by linarith, by linarith⟩)

private lemma k0_co_c3p_3B2A_g2_m1p_2
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (_hco3 : c2_0 + c2_1 + c2_2 + 1 ≤ co0 + co1 + co2')
    (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (_h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (_hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hb2 : 2 * c2_2 + e2 ≤ q3 + 2) (h2a0 : c2_0 = 0 ∨ q2 ≤ e0) (h2a1 : c2_1 = 0 ∨ q2 ≤ e1)
    (h0ex : (c2_0 = 0 ∧ q3 ≤ e0) ∨ (co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) :
    e2 ≤ s1 + s2 + c1 ∧ co0 + e2 ≤ C + c1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h0ex with ⟨hc20, hq30⟩ | ⟨hsat0, hc20⟩ | hb0
  · rcases h2a1 with a1 | a1 <;> rcases hL3 with hl3 | hl3 <;>
      (clear * - hb2 hc20 hq30 a1 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2 hq3;
       refine ⟨by linarith, by linarith⟩)
  · rcases h2a1 with a1 | a1 <;> rcases hL3 with hl3 | hl3 <;>
      (clear * - hb2 hsat0 hc20 a1 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2 hq3;
       refine ⟨by linarith, by linarith⟩)
  · exact k0_co_c3p_3B2A_g2_m1p_2_hb0 hc1 hB he hBC hmax hc2_le hm hL1 hs02
      hL3 hL4 hfc hq2 hq3 hb2 h2a0 h2a1 hb0

private lemma k0_co_c3p_3B2A_g2_m1z_hb0
    {s0 s1 s2 m0 m2 B C c1 co0 co2' c2_0 c2_2 e0 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (_hco3 : c2_0 + c2_2 + 1 ≤ co0 + co2')
    (hB : co0 + co2' + c1 = B) (he : e0 + e2 = C + c1)
    (hBC : B ≤ C) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_2) + C + c1 ∧ 2 * (c2_0 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hb2 : 2 * c2_2 + e2 ≤ q3 + 2) (h2a0 : c2_0 = 0 ∨ q2 ≤ e0) (hb0 : 2 * c2_0 + e0 ≤ q3 + 2) :
    e2 ≤ s1 + s2 + c1 ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
    co0 + e2 ≤ C + c1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2a0 with a0 | a0 <;> rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - hb2 hb0 a0 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2 hq3;
     refine ⟨by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_3B2A_g2_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' c2_0 c2_2 e0 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_0 + c2_2 + 1 ≤ co0 + co2')
    (hB : co0 + co2' + c1 = B) (he : e0 + e2 = C + c1)
    (hBC : B ≤ C) (_h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_2) + C + c1 ∧ 2 * (c2_0 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (h3b2 : (co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2)
    (h2a0 : c2_0 = 0 ∨ q2 ≤ e0)
    (h0ex : (c2_0 = 0 ∧ q3 ≤ e0) ∨ (co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) :
    e2 ≤ s1 + s2 + c1 ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
    co0 + e2 ≤ C + c1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h3b2 with ⟨hsat, _⟩ | hb2
  · exact k0_co_c3p_2B_g2_m1z hc1 hB he hBC hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 (Or.inl hsat)
  · rcases h0ex with ⟨hc20, hq30⟩ | ⟨hsat0, hc20⟩ | hb0
    · rcases hL3 with hl3 | hl3 | hl3 <;>
        (clear * - hb2 hc20 hq30 hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2 hq3;
         refine ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · rcases hL3 with hl3 | hl3 | hl3 <;>
        (clear * - hb2 hsat0 hc20 hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2 hq3;
         refine ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact k0_co_c3p_3B2A_g2_m1z_hb0 hc1 hco3 hB he hBC hmax hc2_le hm hL1 hs02 hL3 hL4 hfc
        hq2 hq3 hb2 h2a0 hb0

private lemma k0_co_c3p_3A2A_c0p_g0_m1p_c1z
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_0 + c2_1 + c2_2 + 1 ≤ co0 + co1 + co2')
    (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (_h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (_hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h1 : co1 = 0) (h2 : co2' = 0 ∨ q2 ≤ e2) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
    co2' + e0 ≤ C + c1 + s2 ∧ co1 + e0 ≤ C + c1 + s0 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2 with h2 | h2 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - h1 h2 hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hfc hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_3A2A_c0p_g0_m1p_c1p
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_0 + c2_1 + c2_2 + 1 ≤ co0 + co1 + co2')
    (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (_h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h1 : q2 ≤ e1) (h2 : co2' = 0 ∨ q2 ≤ e2) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
    co2' + e0 ≤ C + c1 + s2 ∧ co1 + e0 ≤ C + c1 + s0 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2 with h2 | h2 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - h1 h2 hl3 hc1 hco3 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hs20 hL4 hfc hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_3A2A_c0p_g0_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_0 + c2_1 + c2_2 + 1 ≤ co0 + co1 + co2')
    (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (_hq0 : q2 ≤ e0) (h1 : co1 = 0 ∨ q2 ≤ e1) (h2 : co2' = 0 ∨ q2 ≤ e2) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
    co2' + e0 ≤ C + c1 + s2 ∧ co1 + e0 ≤ C + c1 + s0 := by
  rcases h1 with h1 | h1
  · exact k0_co_c3p_3A2A_c0p_g0_m1p_c1z hc1 hco3 hB he hBC h3B hmax hc2_le hm hL1 hs02 hs20 hL3
      hL4 hfc hq2 h1 h2
  · exact k0_co_c3p_3A2A_c0p_g0_m1p_c1p hc1 hco3 hB he hBC h3B hmax hc2_le hm hL1 hs02 hs20 hL3
      hL4 hfc hq2 h1 h2

private lemma k0_co_c3p_3A2A_c0p_g0_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' c2_0 c2_2 e0 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (_hco3 : c2_0 + c2_2 + 1 ≤ co0 + co2')
    (hB : co0 + co2' + c1 = B) (he : e0 + e2 = C + c1)
    (hBC : B ≤ C) (_h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m2)
    (_hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (_hq0 : q2 ≤ e0) (h2 : co2' = 0 ∨ q2 ≤ e2) :
    e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
    co2' + e0 ≤ C + c1 + s2 := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h2 with h2 | h2 <;> rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - h2 hl3 hc1 hB he hBC hmax hc2_le hm hL1a hL1b hs02 hL4 hq2;
     refine ⟨by linarith, by linarith, by linarith, by linarith⟩)

private lemma k0_co_c3p_3A2A_c0z_c2p_g02_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co1 co2' c2_1 c2_2 e0 e1 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_1 + c2_2 + 1 ≤ co1 + co2')
    (hB : co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 = e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (_hfc : co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (h1 : co1 = 0 ∨ q2 ≤ e1) (hq2' : q2 ≤ e2) :
    (e0 ≤ s0 + s2 + c1 ∧ e0 ≤ 2 * (s0 + s2) ∧ e0 ≤ (s0 + s2) + C ∧
     co2' + e0 ≤ C + c1 + s2 ∧ co1 + e0 ≤ C + c1 + s0) ∧
    (e2 ≤ s1 + s2 + c1 ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
     e2 ≤ C + c1 + s2 ∧ co1 + e2 ≤ C + c1 + s1) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases h1 with h1 | h1 <;> rcases hL3 with hl3 | hl3 <;>
    (clear * - h1 hq2' hl3 hc1 hco3 hB he hBC h3B hmax hc2_le hm hL1a hL1b hs02 hs20 hL4 hq2;
     refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_c3p_3A2A_c0z_c2p_m1z
    {s0 s1 s2 m0 m2 B C c1 co2' c2_2 e0 e2 q2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_2 + 1 ≤ co2')
    (hB : co2' + c1 = B) (he : e0 + e2 = C + c1)
    (hBC : B ≤ C) (h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (_hc2_le : c2_2 ≤ co2')
    (hm : m0 = e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m2)
    (_hfc : co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq2' : q2 ≤ e2) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ C + c1 + s2 ∧ e2 ≤ C + c1 + s2) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 | hl3 <;>
    (clear * - hq2' hl3 hc1 hco3 hB he hBC h3B hmax hm hL1a hL1b hs02 hL4 hq2;
     refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith⟩⟩)

private lemma k0_co_c3p_3A2A_c0z_c2z_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co1 c2_1 e0 e1 e2 q2 : ℕ}
    (_hc1 : 1 ≤ c1) (hco3 : c2_1 + 1 ≤ co1)
    (_hB : co1 + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (_hBC : B ≤ C) (_h3B : C ≤ 3 * B) (_hmax : C + 1 ≤ s0 + s1 + s2)
    (_hc2_le : c2_1 ≤ co1)
    (hm : m0 = e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 = e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (_hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (_hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (_hfc : co1 ≤ s0 + s1)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq1 : q2 ≤ e1) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 ≤ 2 * (s1 + s2)) ∧
     (e0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 ≤ (s1 + s2) + C)) ∧
    (e0 ≤ C + c1 + s2 ∧ e1 ≤ C + c1 + s1 ∧
     e2 ≤ C + c1 + s2 ∧ e1 ≤ C + c1 + s0 ∧
     co1 + e2 ≤ C + c1 + s1 ∧ co1 + e0 ≤ C + c1 + s0) := by
  have hL1a := hL1.1; have hL1b := hL1.2
  rcases hL3 with hl3 | hl3 <;>
    (clear * - hq1 hl3 hco3 he hm hL1a hL1b hs20 hq2;
     refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩,
       ⟨by linarith, by linarith, by linarith⟩⟩,
       ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩)

private lemma k0_co_bounds_c3p_big_m1z
    {s0 s1 s2 m0 m2 B C c1 co0 co2' c2_0 c2_2 e0 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_0 + c2_2 + 1 ≤ co0 + co2')
    (hB : co0 + co2' + c1 = B) (he : e0 + e2 = C + c1)
    (hBC : B ≤ C) (h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2)
    (hL3 : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m2)
    (hfc : co0 ≤ s0 + s2 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_2) + C + c1 ∧ 2 * (c2_0 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hwf : ((co0 = s0 + s2 ∨ e0 ≤ q2 + 1) ∧ (co2' = s1 + s2 ∨ e2 ≤ q2 + 1)) ∨
      (((co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) ∧
       ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2) ∧
       (c2_0 = 0 ∨ q2 ≤ e0) ∧ (c2_2 = 0 ∨ q2 ≤ e2)) ∨
      ((co0 = 0 ∨ q2 ≤ e0) ∧ (co2' = 0 ∨ q2 ≤ e2) ∧
       (c2_0 = 0 ∨ q2 ≤ e0) ∧
       (co0 = 0 ∨ (co2' = s1 + s2 ∨ e2 ≤ q2 + 1) ∨
        (c2_0 = 0 ∧ q3 ≤ e0 ∧ ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2))))) :
    ((e0 ≤ s0 + s2 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ C + c1 + s2 ∧ co0 + e2 ≤ C + c1 + s2) := by
  rcases hwf with ⟨hb0, hb2⟩ | ⟨h3b0, h3b2, h2a0, h2a2⟩ | ⟨hw0, hw2, h2a0, hwg0⟩
  · have g0 := k0_co_c3p_2B_g0_m1z hc1 hB he hBC hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 hb0
    have g2 := k0_co_c3p_2B_g2_m1z hc1 hB he hBC hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 hb2
    exact ⟨⟨⟨g0.1, g2.1⟩, ⟨g0.2.1, g2.2.1⟩, ⟨g0.2.2.1, g2.2.2.1⟩⟩, ⟨g0.2.2.2, g2.2.2.2⟩⟩
  · have g0 := k0_co_c3p_3B2A_g0_m1z hc1 hB he hBC hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 hq3 h3b0 h2a2
    have g2 := k0_co_c3p_3B2A_g2_m1z hc1 hco3 hB he hBC h3B hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 hq3
      h3b2 h2a0 (Or.inr h3b0)
    exact ⟨⟨⟨g0.1, g2.1⟩, ⟨g0.2.1, g2.2.1⟩, ⟨g0.2.2.1, g2.2.2.1⟩⟩, ⟨g0.2.2.2, g2.2.2.2⟩⟩
  · by_cases hc0z : co0 = 0
    · subst hc0z
      have hc20 : c2_0 = 0 := by clear * - hc2_le; omega
      subst hc20
      have hq2' : q2 ≤ e2 := hw2.resolve_left (by clear * - hco3; omega)
      have hres := k0_co_c3p_3A2A_c0z_c2p_m1z hc1 (by simpa using hco3) (by simpa using hB) he hBC h3B
        hmax hc2_le.2 ⟨by simpa using hm.1, hm.2⟩ hL1 hs02 hL3 hL4 hfc.2 hq2 hq2'
      simpa using hres
    · have hq0 : q2 ≤ e0 := hw0.resolve_left hc0z
      have g0 := k0_co_c3p_3A2A_c0p_g0_m1z hc1 hco3 hB he hBC h3B hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 hq0 hw2
      have g2 : e2 ≤ s1 + s2 + c1 ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
          co0 + e2 ≤ C + c1 + s2 := by
        rcases hwg0.resolve_left hc0z with hb2 | ⟨hc20, hq30, h3b2⟩
        · exact k0_co_c3p_2B_g2_m1z hc1 hB he hBC hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 hb2
        · exact k0_co_c3p_3B2A_g2_m1z hc1 hco3 hB he hBC h3B hmax hc2_le hm hL1 hs02 hL3 hL4 hfc hq2 hq3
            h3b2 h2a0 (Or.inl ⟨hc20, hq30⟩)
      exact ⟨⟨⟨g0.1, g2.1⟩, ⟨g0.2.1, g2.2.1⟩, ⟨g0.2.2.1, g2.2.2.1⟩⟩, ⟨g0.2.2.2, g2.2.2.2⟩⟩

private lemma k0_co_bounds_c3p_big_m1p
    {s0 s1 s2 m0 m1 m2 B C c1 co0 co1 co2' c2_0 c2_1 c2_2 e0 e1 e2 q2 q3 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : c2_0 + c2_1 + c2_2 + 1 ≤ co0 + co1 + co2')
    (hB : co0 + co1 + co2' + c1 = B) (he : e0 + e1 + e2 = C + c1)
    (hBC : B ≤ C) (h3B : C ≤ 3 * B) (hmax : C + 1 ≤ s0 + s1 + s2)
    (hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2')
    (hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0) (hs02 : s0 ≤ s2) (hs20 : s2 ≤ s0 + 1)
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2)
    (hfc : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2)
    (hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2)
    (hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
           2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2)
    (hwf : ((co0 = s0 + s2 ∨ e0 ≤ q2 + 1) ∧ (co1 = s0 + s1 ∨ e1 ≤ q2 + 1) ∧
            (co2' = s1 + s2 ∨ e2 ≤ q2 + 1)) ∨
      (((co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) ∧
       ((co1 = s0 + s1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2) ∧
       ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2) ∧
       (c2_0 = 0 ∨ q2 ≤ e0) ∧ (c2_1 = 0 ∨ q2 ≤ e1) ∧ (c2_2 = 0 ∨ q2 ≤ e2)) ∨
      ((co0 = 0 ∨ q2 ≤ e0) ∧ (co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2) ∧
       (c2_0 = 0 ∨ q2 ≤ e0) ∧ (c2_1 = 0 ∨ q2 ≤ e1) ∧ (c2_2 = 0 ∨ q2 ≤ e2) ∧
       (co0 = 0 ∨ ((co1 = s0 + s1 ∨ e1 ≤ q2 + 1) ∧ (co2' = s1 + s2 ∨ e2 ≤ q2 + 1)) ∨
         (c2_0 = 0 ∧ q3 ≤ e0 ∧
          ((co1 = s0 + s1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2) ∧
          ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2))) ∧
       (co2' = 0 ∨ (co1 = s0 + s1 ∨ e1 ≤ q2 + 1) ∨
         (c2_2 = 0 ∧ q3 ≤ e2 ∧ ((co1 = s0 + s1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2))))) :
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ C + c1 + s2 ∧ co2' + e1 ≤ C + c1 + s1 ∧
     co0 + e2 ≤ C + c1 + s2 ∧ co0 + e1 ≤ C + c1 + s0 ∧
     co1 + e2 ≤ C + c1 + s1 ∧ co1 + e0 ≤ C + c1 + s0) := by
  have mk15 :
      (e0 ≤ s0 + s2 + c1 ∧ e0 + co0 ≤ 2 * (s0 + s2) ∧ e0 + co0 ≤ (s0 + s2) + C ∧
       co2' + e0 ≤ C + c1 + s2 ∧ co1 + e0 ≤ C + c1 + s0) →
      (e1 ≤ s0 + s1 + c1 ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e1 + co1 ≤ (s0 + s1) + C ∧
       co2' + e1 ≤ C + c1 + s1 ∧ co0 + e1 ≤ C + c1 + s0) →
      (e2 ≤ s1 + s2 + c1 ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
       co0 + e2 ≤ C + c1 + s2 ∧ co1 + e2 ≤ C + c1 + s1) →
      ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
       (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
       (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
      (co2' + e0 ≤ C + c1 + s2 ∧ co2' + e1 ≤ C + c1 + s1 ∧
       co0 + e2 ≤ C + c1 + s2 ∧ co0 + e1 ≤ C + c1 + s0 ∧
       co1 + e2 ≤ C + c1 + s1 ∧ co1 + e0 ≤ C + c1 + s0) := fun g0 g1 g2 =>
    ⟨⟨⟨g0.1, g1.1, g2.1⟩, ⟨g0.2.1, g1.2.1, g2.2.1⟩, ⟨g0.2.2.1, g1.2.2.1, g2.2.2.1⟩⟩,
     ⟨g0.2.2.2.1, g1.2.2.2.1, g2.2.2.2.1, g1.2.2.2.2, g2.2.2.2.2, g0.2.2.2.2⟩⟩
  have run_g1 : ∀
      (h3b1 : (co1 = s0 + s1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2)
      (h2a0 : c2_0 = 0 ∨ q2 ≤ e0) (h2a2 : c2_2 = 0 ∨ q2 ≤ e2)
      (h0ex : co0 = 0 ∨ (c2_0 = 0 ∧ q3 ≤ e0) ∨ (co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2),
      e1 ≤ s0 + s1 + c1 ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e1 + co1 ≤ (s0 + s1) + C ∧
      co2' + e1 ≤ C + c1 + s1 ∧ co0 + e1 ≤ C + c1 + s0 := fun h3b1 h2a0 h2a2 h0ex => by
    rcases h3b1 with ⟨hsat1, _⟩ | hb1
    · exact k0_co_c3p_2B_g1_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 (Or.inl hsat1)
    · have h4 := k0_co_c3p_3B2A_g1_m1p_4 hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq3 hb1 h2a0 h2a2
      have h5 := k0_co_c3p_3B2A_g1_m1p_F201 hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq3 hb1 h2a0 h2a2 h0ex
      exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h5⟩
  have run_g2 : ∀
      (h3b2 : (co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2)
      (h2a0 : c2_0 = 0 ∨ q2 ≤ e0) (h2a1 : c2_1 = 0 ∨ q2 ≤ e1)
      (h0ex : (c2_0 = 0 ∧ q3 ≤ e0) ∨ (co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2),
      e2 ≤ s1 + s2 + c1 ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
      co0 + e2 ≤ C + c1 + s2 ∧ co1 + e2 ≤ C + c1 + s1 := fun h3b2 h2a0 h2a1 h0ex => by
    rcases h3b2 with ⟨hsat2, _⟩ | hb2
    · exact k0_co_c3p_2B_g2_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 (Or.inl hsat2)
    · have h3 := k0_co_c3p_3B2A_g2_m1p_3 hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq3 hb2 h2a0 h2a1
      have h2 := k0_co_c3p_3B2A_g2_m1p_2 hc1 hco3 hB he hBC h3B hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq3 hb2 h2a0 h2a1 h0ex
      exact ⟨h2.1, h3.1, h3.2.1, h2.2, h3.2.2⟩
  rcases hwf with ⟨hb0, hb1, hb2⟩ | ⟨h3b0, h3b1, h3b2, h2a0, h2a1, h2a2⟩ |
      ⟨hw0, hw1, hw2, h2a0, h2a1, h2a2, hwg0, hwg2⟩
  · exact mk15
      (k0_co_c3p_2B_g0_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hb0)
      (k0_co_c3p_2B_g1_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hb1)
      (k0_co_c3p_2B_g2_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hb2)
  · have g0 := match h3b0 with
      | Or.inl ⟨hsat0, _⟩ => k0_co_c3p_2B_g0_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 (Or.inl hsat0)
      | Or.inr hb0 => k0_co_c3p_3B2A_g0_m1p_bnd hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq3 hb0 h2a1 h2a2
    exact mk15 g0 (run_g1 h3b1 h2a0 h2a2 (Or.inr (Or.inr h3b0))) (run_g2 h3b2 h2a0 h2a1 (Or.inr h3b0))
  · by_cases hc0z : co0 = 0
    · subst hc0z
      have hc20 : c2_0 = 0 := by clear * - hc2_le; omega
      subst hc20
      by_cases hc2z : co2' = 0
      · subst hc2z
        have hc22 : c2_2 = 0 := by clear * - hc2_le; omega
        subst hc22
        have hq1 : q2 ≤ e1 := hw1.resolve_left (by clear * - hco3; omega)
        have hres := k0_co_c3p_3A2A_c0z_c2z_m1p hc1 (by simpa using hco3) (by simpa using hB) he
          hBC h3B hmax hc2_le.2.1 ⟨by simpa using hm.1, hm.2.1, by simpa using hm.2.2⟩
          hL1 hs02 hs20 hL3 hL4 hfc.2.1 hq2 hq1
        simpa using hres
      · have hq2' : q2 ≤ e2 := hw2.resolve_left hc2z
        have g02 := k0_co_c3p_3A2A_c0z_c2p_g02_m1p hc1 (by simpa using hco3) (by simpa using hB) he
          hBC h3B hmax ⟨hc2_le.2.1, hc2_le.2.2⟩ ⟨by simpa using hm.1, hm.2.1, hm.2.2⟩
          hL1 hs02 hs20 hL3 hL4 ⟨hfc.2.1, hfc.2.2⟩ hq2 hw1 hq2'
        have g1 : e1 ≤ s0 + s1 + c1 ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e1 + co1 ≤ (s0 + s1) + C ∧
            co2' + e1 ≤ C + c1 + s1 ∧ 0 + e1 ≤ C + c1 + s0 := by
          rcases hwg2.resolve_left hc2z with hb1 | ⟨_, _, h3b1⟩
          · exact k0_co_c3p_2B_g1_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hb1
          · exact run_g1 h3b1 h2a0 h2a2 (Or.inl rfl)
        exact mk15 (by simpa using g02.1) g1 (by simpa using g02.2)
    · have hq0 : q2 ≤ e0 := hw0.resolve_left hc0z
      have g0 := k0_co_c3p_3A2A_c0p_g0_m1p hc1 hco3 hB he hBC h3B hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hq0 hw1 hw2
      rcases hwg0.resolve_left hc0z with ⟨hb1, hb2⟩ | ⟨hc20, hq30, h3b1, h3b2⟩
      · exact mk15 g0
          (k0_co_c3p_2B_g1_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hb1)
          (k0_co_c3p_2B_g2_m1p hc1 hB he hBC hmax hc2_le hm hL1 hs02 hs20 hL3 hL4 hfc hq2 hb2)
      · exact mk15 g0
          (run_g1 h3b1 h2a0 h2a2 (Or.inr (Or.inl ⟨hc20, hq30⟩)))
          (run_g2 h3b2 h2a0 h2a1 (Or.inl ⟨hc20, hq30⟩))

private lemma k0_co_bounds_c3p_big
    {s0 s1 s2 m0 m1 m2 B C co3 co2 c1 c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : 1 ≤ co3) (hB : B = co3 + co2 + c1) (hBC : B ≤ C) (h3B : C ≤ 3 * B)
    (hmax : C + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL3 : m1 + m2 ≤ 4 * s1 + 4 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
           s0 + s2 ≤ 2 * s1 + 2)
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ (2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2))
    (hfc : c3_0 + c2_0 ≤ s0 + s2 ∧ c3_1 + c2_1 ≤ s0 + s1 ∧ c3_2 + c2_2 ≤ s1 + s2)
    (hc3_s : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2)
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧
             2 * c2_0 ≤ m0 - 3 * c3_0 ∧ 2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2)
    (hm2p : 1 ≤ m2)
    (hwf3 : let T := (2 * co2 + C + c1) / 3
      ((c3_0 = 0 ∨ T ≤ m0 - 3 * c3_0) ∧ (c3_1 = 0 ∨ T ≤ m1 - 3 * c3_1) ∧
       (c3_2 = 0 ∨ T ≤ m2 - 3 * c3_2) ∧
       (c3_0 = 0 ∨ ((c3_1 = s0 + s1 ∨ m1 - 3 * c3_1 < T + 3) ∧
                    (c3_2 = s1 + s2 ∨ m2 - 3 * c3_2 < T + 3))) ∧
       (c3_2 = 0 ∨ (c3_1 = s0 + s1 ∨ m1 - 3 * c3_1 < T + 3))) ∨
      ((c3_0 = s0 + s2 ∨ m0 - 3 * c3_0 < T + 3) ∧
       (c3_1 = s0 + s1 ∨ m1 - 3 * c3_1 < T + 3) ∧
       (c3_2 = s1 + s2 ∨ m2 - 3 * c3_2 < T + 3)))
    (hwf2 : let T := (C + c1) / 3
      ((c2_0 = 0 ∨ T ≤ m0 - 3 * c3_0 - 2 * c2_0) ∧
       (c2_1 = 0 ∨ T ≤ m1 - 3 * c3_1 - 2 * c2_1) ∧
       (c2_2 = 0 ∨ T ≤ m2 - 3 * c3_2 - 2 * c2_2) ∧
       (c2_0 = 0 ∨ ((c2_1 = s0 + s1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2) ∧
                    (c2_2 = s1 + s2 - c3_2 ∨ m2 - 3 * c3_2 - 2 * c2_2 < T + 2))) ∧
       (c2_2 = 0 ∨ (c2_1 = s0 + s1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2))) ∨
      ((c2_0 = s0 + s2 - c3_0 ∨ m0 - 3 * c3_0 - 2 * c2_0 < T + 2) ∧
       (c2_1 = s0 + s1 - c3_1 ∨ m1 - 3 * c3_1 - 2 * c2_1 < T + 2) ∧
       (c2_2 = s1 + s2 - c3_2 ∨ m2 - 3 * c3_2 - 2 * c2_2 < T + 2))) :
    let co0 := c3_0 + c2_0; let co1 := c3_1 + c2_1; let co2' := c3_2 + c2_2
    let e0 := m0 - 3 * c3_0 - 2 * c2_0; let e1 := m1 - 3 * c3_1 - 2 * c2_1
    let e2 := m2 - 3 * c3_2 - 2 * c2_2
    ((e0 ≤ s0 + s2 + c1 ∧ e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1) ∧
     (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
     (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
    (co2' + e0 ≤ C + c1 + s2 ∧ co2' + e1 ≤ C + c1 + s1 ∧
     co0 + e2 ≤ C + c1 + s2 ∧ co0 + e1 ≤ C + c1 + s0 ∧
     co1 + e2 ≤ C + c1 + s1 ∧ co1 + e0 ≤ C + c1 + s0) := by
  have hwf := k0_co_c3p_wf_norm hfc hc3_s.2 hc2_s hwf3 hwf2
  set co0 := c3_0 + c2_0; set co1 := c3_1 + c2_1; set co2' := c3_2 + c2_2
  set e0 := m0 - 3 * c3_0 - 2 * c2_0; set e1 := m1 - 3 * c3_1 - 2 * c2_1
  set e2 := m2 - 3 * c3_2 - 2 * c2_2
  set q2 := (C + c1) / 3; set q3 := (2 * co2 + C + c1) / 3
  have hq2 : 3 * q2 ≤ C + c1 ∧ C + c1 ≤ 3 * q2 + 2 := by clear * -; dsimp [q2]; omega
  have hq3 : 3 * q3 ≤ 2 * (c2_0 + c2_1 + c2_2) + C + c1 ∧
      2 * (c2_0 + c2_1 + c2_2) + C + c1 ≤ 3 * q3 + 2 := by
    have hc2s1 := hc2_s.1; clear * - hc2s1; dsimp [q3]; rw [hc2s1]; omega
  have hco3' : c2_0 + c2_1 + c2_2 + 1 ≤ co0 + co1 + co2' := by
    dsimp only [co0, co1, co2']; clear * - hco3 hc3_s; omega
  have hB' : co0 + co1 + co2' + c1 = B := by
    dsimp only [co0, co1, co2']; clear * - hB hc3_s hc2_s; omega
  have he : e0 + e1 + e2 = C + c1 := by
    dsimp only [e0, e1, e2]; clear * - hm_tot hc3_s hc2_s; omega
  have hc2_le : c2_0 ≤ co0 ∧ c2_1 ≤ co1 ∧ c2_2 ≤ co2' := by
    dsimp only [co0, co1, co2']; clear * -; omega
  have hm : m0 + c2_0 = 3 * co0 + e0 ∧ m1 + c2_1 = 3 * co1 + e1 ∧ m2 + c2_2 = 3 * co2' + e2 := by
    dsimp only [co0, co1, co2', e0, e1, e2]; clear * - hc3_s hc2_s; omega
  have hs02 : s0 ≤ s2 := hL2.1.resolve_right (by clear * - hm2p; omega)
  by_cases hm0z : m0 = 0
  · subst hm0z
    have h0z : co0 = 0 ∧ c2_0 = 0 ∧ e0 = 0 := by clear * - hm hc2_le; omega
    rw [h0z.1, h0z.2.2]
    by_cases hm1z : m1 = 0
    · subst hm1z
      have h1z : co1 = 0 ∧ e1 = 0 := by clear * - hm hc2_le; omega
      rw [h1z.1, h1z.2]
      clear * - hc1 hB' hBC he hm hc2_le hL1 hs02 h0z h1z
      refine ⟨⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩⟩,
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
    · have hs20 : s2 ≤ s0 + 1 := hL2.2.resolve_right hm1z
      have hL3' : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
        rcases hL3 with h | ⟨h1, _⟩ | h
        · exact Or.inl h
        · exfalso; have := h1.resolve_right (by clear * - hm2p; omega); clear * - this hm2p hL1; omega
        · exact Or.inr h
      have hwf0 : ((co1 = s0 + s1 ∨ e1 ≤ q2 + 1) ∧ (co2' = s1 + s2 ∨ e2 ≤ q2 + 1)) ∨
          (((co1 = s0 + s1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2) ∧
           ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2) ∧
           (c2_1 = 0 ∨ q2 ≤ e1) ∧ (c2_2 = 0 ∨ q2 ≤ e2)) ∨
          ((co1 = 0 ∨ q2 ≤ e1) ∧ (co2' = 0 ∨ q2 ≤ e2) ∧
           (co2' = 0 ∨ (co1 = s0 + s1 ∨ e1 ≤ q2 + 1) ∨
            (c2_2 = 0 ∧ q3 ≤ e2 ∧ ((co1 = s0 + s1 ∧ c2_1 = 0) ∨ 2 * c2_1 + e1 ≤ q3 + 2)))) := by
        rcases hwf with ⟨_, h1, h2⟩ | ⟨_, h1, h2, _, a1, a2⟩ | ⟨_, h1, h2, _, _, _, _, hg2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2, a1, a2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, hg2⟩)
      have h3 := k0_co_c3p_m0z_3 hc1 (by clear * - hco3' h0z; omega) (by clear * - hB' h0z; omega)
        (by clear * - he h0z; omega) hBC hmax ⟨hc2_le.2.1, hc2_le.2.2⟩ ⟨hm.2.1, hm.2.2⟩
        ⟨hL1.1, by simpa using hL1.2⟩ hs02 hs20 hL3' hm2p hq2 (by clear * - hq3 h0z; omega) hwf0
      have h12 : e1 ≤ s0 + s1 + c1 ∧ e2 ≤ s1 + s2 + c1 ∧
          e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2) ∧ e2 + co2' ≤ (s1 + s2) + C ∧
          co2' + 0 ≤ C + c1 + s2 ∧ 0 + e2 ≤ C + c1 + s2 ∧ 0 + e1 ≤ C + c1 + s0 ∧ co1 + 0 ≤ C + c1 + s0 := by
        have hL1a := hL1.1; have hL1b := hL1.2
        clear * - hc1 hB' hBC he hm hc2_le hL1a hL1b hs02 hs20 hm2p h0z
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨⟨⟨Nat.zero_le _, h12.1, h12.2.1⟩,
        ⟨Nat.zero_le _, h12.2.2.1, h12.2.2.2.1⟩,
        ⟨Nat.zero_le _, h3.1, h12.2.2.2.2.1⟩⟩,
        ⟨h12.2.2.2.2.2.1, h3.2.1, h12.2.2.2.2.2.2.1, h12.2.2.2.2.2.2.2.1,
         h3.2.2, h12.2.2.2.2.2.2.2.2⟩⟩
  · have hL4' : 2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2 := by
      rcases hL4.resolve_left hm0z with hs1z | h4
      · clear * - hs1z; omega
      · exact h4
    by_cases hm1z : m1 = 0
    · subst hm1z
      have h1z : co1 = 0 ∧ c2_1 = 0 ∧ e1 = 0 := by clear * - hm hc2_le; omega
      have hL3' : m2 ≤ 4 * s1 + 4 ∨ s0 = 0 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
        rcases hL3 with h | ⟨h1, _⟩ | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (Or.inl (h1.resolve_right (by clear * - hm2p; omega)))
        · exact Or.inr (Or.inr h)
      have hwf1 : ((co0 = s0 + s2 ∨ e0 ≤ q2 + 1) ∧ (co2' = s1 + s2 ∨ e2 ≤ q2 + 1)) ∨
          (((co0 = s0 + s2 ∧ c2_0 = 0) ∨ 2 * c2_0 + e0 ≤ q3 + 2) ∧
           ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2) ∧
           (c2_0 = 0 ∨ q2 ≤ e0) ∧ (c2_2 = 0 ∨ q2 ≤ e2)) ∨
          ((co0 = 0 ∨ q2 ≤ e0) ∧ (co2' = 0 ∨ q2 ≤ e2) ∧ (c2_0 = 0 ∨ q2 ≤ e0) ∧
           (co0 = 0 ∨ (co2' = s1 + s2 ∨ e2 ≤ q2 + 1) ∨
            (c2_0 = 0 ∧ q3 ≤ e0 ∧ ((co2' = s1 + s2 ∧ c2_2 = 0) ∨ 2 * c2_2 + e2 ≤ q3 + 2)))) := by
        rcases hwf with ⟨h0, _, h2⟩ | ⟨h0, _, h2, a0, _, a2⟩ | ⟨h0, _, h2, a0, _, _, hg0, _⟩
        · exact Or.inl ⟨h0, h2⟩
        · exact Or.inr (Or.inl ⟨h0, h2, a0, a2⟩)
        · exact Or.inr (Or.inr ⟨h0, h2, a0, hg0.imp_right (fun h => h.imp And.right (fun ⟨a, b, _, d⟩ => ⟨a, b, d⟩))⟩)
      have hcore := k0_co_bounds_c3p_big_m1z hc1 (by clear * - hco3' h1z; omega)
        (by clear * - hB' h1z; omega) (by clear * - he h1z; omega) hBC h3B hmax
        ⟨hc2_le.1, hc2_le.2.2⟩ ⟨hm.1, hm.2.2⟩ ⟨by simpa using hL1.1, hL1.2⟩ hs02 hL3'
        ⟨hL4'.1, by simpa using hL4'.2⟩ ⟨hfc.1, hfc.2.2⟩ hq2 (by clear * - hq3 h1z; omega) hwf1
      rw [h1z.1, h1z.2.2]
      refine ⟨⟨⟨hcore.1.1.1, Nat.zero_le _, hcore.1.1.2⟩,
        ⟨hcore.1.2.1.1, Nat.zero_le _, hcore.1.2.1.2⟩,
        ⟨hcore.1.2.2.1, Nat.zero_le _, hcore.1.2.2.2⟩⟩,
        ⟨hcore.2.1, by clear * - hB' hBC; omega, hcore.2.2, by clear * - hB' hBC; omega,
         by clear * - he; omega, by clear * - he; omega⟩⟩
    · have hs20 : s2 ≤ s0 + 1 := hL2.2.resolve_right hm1z
      have hL3' : m1 + m2 ≤ 4 * s1 + 4 ∨ s0 + s2 ≤ 2 * s1 + 2 := by
        rcases hL3 with h | ⟨h1, h2⟩ | h
        · exact Or.inl h
        · exfalso
          have hs0z := h1.resolve_right (by clear * - hm2p; omega)
          have hs2z := h2.resolve_right hm1z
          clear * - hs0z hs2z hL4' hmax; omega
        · exact Or.inr h
      exact k0_co_bounds_c3p_big_m1p hc1 hco3' hB' he hBC h3B hmax hc2_le hm hL1 hs02 hs20 hL3' hL4' hfc hq2 hq3 hwf

private lemma pillar1_k0_co_from_c
    {d p q t s M rc a₃ c₃ b₁ c₁ l1 l2 l3 c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ}
    {Pb0 Pb1 Pb2 Pc0 Pc1 Pc2 : ℕ} {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (M - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdA : p + q + t + s = d)
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3) (hM : M = l1 + l2 + l3 - 2)
    (hrel : 1 + s + (a₃ - 1 - s) = a₃ ∧
            1 + s + (min c₃ M - 1 - s) + (c3_0 + c3_1 + c3_2) = c₃ ∧
            M + (c3_0 + c3_1 + c3_2) + (c2_0 + c2_1 + c2_2) = rc ∧
            a₃ - 1 - s = (c3_0 + c2_0) + (c3_1 + c2_1) + (c3_2 + c2_2) + c₁ ∧
            s + max (a₃ - 1 - s) (min c₃ M - 1 - s) ≤ M - 1)
    (hF0 : l1 + l3 - 1 + (3 * c3_0 + 2 * c2_0) ≤ t)
    (hF1 : l1 + l2 - 1 + (3 * c3_1 + 2 * c2_1) ≤ p)
    (hF2 : l2 + l3 - 1 + (3 * c3_2 + 2 * c2_2) ≤ q)
    (hsum_c : (min c₃ M - 1 - s) + c₁ =
                (t - (l1 + l3 - 1) - (3 * c3_0 + 2 * c2_0)) +
                (p - (l1 + l2 - 1) - (3 * c3_1 + 2 * c2_1)) +
                (q - (l2 + l3 - 1) - (3 * c3_2 + 2 * c2_2)) ∧
              (t - (l1 + l3 - 1) - (c3_0 + c2_0)) +
              (p - (l1 + l2 - 1) - (c3_1 + c2_1)) +
              (q - (l2 + l3 - 1) - (c3_2 + c2_2)) - c₁ = b₁)
    (hPbPc : Pb0 + Pb1 + Pb2 = a₃ - 1 - s ∧ Pc0 + Pc1 + Pc2 = min c₃ M - 1 - s ∧
             max Pb0 Pc0 ≤ l1 - 1 ∧ max Pb1 Pc1 ≤ l2 - 1 ∧ max Pb2 Pc2 ≤ l3 - 1 ∧
             max Pb0 Pc0 + max Pb1 Pc1 + max Pb2 Pc2 ≤ M - 1 - s ∧
             Pb0 + (c3_2 + c2_2) ≤ a₃ - 1 - s ∧ Pb1 + (c3_0 + c2_0) ≤ a₃ - 1 - s ∧
             Pb2 + (c3_1 + c2_1) ≤ a₃ - 1 - s ∧
             Pc0 ≤ (t - (l1 + l3 - 1) - (3 * c3_0 + 2 * c2_0)) +
                   (p - (l1 + l2 - 1) - (3 * c3_1 + 2 * c2_1)) ∧
             Pc1 ≤ (p - (l1 + l2 - 1) - (3 * c3_1 + 2 * c2_1)) +
                   (q - (l2 + l3 - 1) - (3 * c3_2 + 2 * c2_2)) ∧
             Pc2 ≤ (q - (l2 + l3 - 1) - (3 * c3_2 + 2 * c2_2)) +
                   (t - (l1 + l3 - 1) - (3 * c3_0 + 2 * c2_0)) ∧
             Pb0 + Pc0 ≤ (t - (l1 + l3 - 1) - (2 * c3_0 + c2_0)) +
                         (p - (l1 + l2 - 1) - (2 * c3_1 + c2_1)) ∧
             Pb1 + Pc1 ≤ (p - (l1 + l2 - 1) - (2 * c3_1 + c2_1)) +
                         (q - (l2 + l3 - 1) - (2 * c3_2 + c2_2)) ∧
             Pb2 + Pc2 ≤ (q - (l2 + l3 - 1) - (2 * c3_2 + c2_2)) +
                         (t - (l1 + l3 - 1) - (2 * c3_0 + c2_0))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨mp0, hmp0⟩ : ∃ x, x = max Pb0 Pc0 := ⟨_, rfl⟩
  obtain ⟨mp1, hmp1⟩ : ∃ x, x = max Pb1 Pc1 := ⟨_, rfl⟩
  obtain ⟨mp2, hmp2⟩ : ∃ x, x = max Pb2 Pc2 := ⟨_, rfl⟩
  have hPb_s := hPbPc.1
  have hPc_s := hPbPc.2.1
  have hmp0_le := hPbPc.2.2.1
  have hmp1_le := hPbPc.2.2.2.1
  have hmp2_le := hPbPc.2.2.2.2.1
  have hmp_b : mp0 ≤ l1 - 1 ∧ mp1 ≤ l2 - 1 ∧ mp2 ≤ l3 - 1 ∧
      s + (mp0 + mp1 + mp2) ≤ (l1 - 1) + (l2 - 1) + (l3 - 1) := by
    have h1 := hmp0_le; have h2 := hmp1_le; have h3 := hmp2_le
    have h4 := hPbPc.2.2.2.2.2.1; have h5 := hrel.2.2.2.2
    rw [← hmp0] at h1 h4; rw [← hmp1] at h2 h4; rw [← hmp2] at h3 h4
    clear * - hl1 hl2 hl3 hM h1 h2 h3 h4 h5; omega
  obtain ⟨sd0, hsd0⟩ : ∃ x, x = min s ((l1 - 1) - mp0) := ⟨_, rfl⟩
  obtain ⟨sd1, hsd1⟩ : ∃ x, x = min (s - sd0) ((l2 - 1) - mp1) := ⟨_, rfl⟩
  obtain ⟨sd2, hsd2⟩ : ∃ x, x = s - sd0 - sd1 := ⟨_, rfl⟩
  have hsd_ok : sd0 ≤ (l1 - 1) - mp0 ∧ sd1 ≤ (l2 - 1) - mp1 ∧
      sd2 ≤ (l3 - 1) - mp2 ∧ sd0 + sd1 + sd2 = s := by
    clear * - hmp_b hsd0 hsd1 hsd2; omega
  have hsd_s := hsd_ok.2.2.2
  exact thetaWB_pillar1_from_params (M := M) (l1 := l1) (l2 := l2) (l3 := l3)
    (x01 := 0) (x11 := 0) (x12 := 0) (x22 := 0) (x03 := 0) (x23 := 0)
    (sd0 := sd0) (sd1 := sd1) (sd2 := sd2)
    (Pb0 := Pb0) (Pb1 := Pb1) (Pb2 := Pb2) (Pc0 := Pc0) (Pc1 := Pc1) (Pc2 := Pc2)
    (c3_0 := c3_0) (c3_1 := c3_1) (c3_2 := c3_2) (c2_0 := c2_0) (c2_1 := c2_1) (c2_2 := c2_2)
    ha_eq hb_eq hc_eq hl1 hl2 hl3 hM
    (by
      have hr1 := hrel.1; have hr2 := hrel.2.1; have hr3 := hrel.2.2.1
      clear * - hr1 hr2 hr3 hsd_s hPb_s hPc_s; omega)
    (by have h := hsd_ok.1; clear * - h hmp0 hmp_b; omega)
    (by have h := hsd_ok.2.1; clear * - h hmp1 hmp_b; omega)
    (by have h := hsd_ok.2.2.1; clear * - h hmp2 hmp_b; omega)
    (by simpa using hF0) (by simpa using hF1) (by simpa using hF2)
    (by have hr4 := hrel.2.2.2.1; clear * - hr4 hPb_s; omega)
    (by simpa [hPc_s] using hsum_c)
    (by simpa [hPb_s] using hPbPc.2.2.2.2.2.2)
    hdA

private lemma k0_co_c2_fail_c3p
    {s0 s1 s2 m0 m1 m2 B C co3 co2 c1 c3_0 c3_1 c3_2 : ℕ}
    (hc1 : 1 ≤ c1) (hco3 : 1 ≤ co3) (hB : B = co3 + co2 + c1) (hBC : B ≤ C)
    (hmax : C + 1 ≤ s0 + s1 + s2)
    (hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c1)
    (hL1 : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0)
    (hL2 : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0))
    (hL4 : m0 = 0 ∨ s1 = 0 ∨ 3 * s1 ≤ m1 + m2)
    (h3s : c3_0 + c3_1 + c3_2 = co3)
    (h3a : 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2)
    (h3c : c3_0 ≤ s0 + s2 ∧ c3_1 ≤ s0 + s1 ∧ c3_2 ≤ s1 + s2)
    (hu2 : ¬ (co2 ≤ min ((m0 - 3 * c3_0) / 2) (s0 + s2 - c3_0) +
                    min ((m1 - 3 * c3_1) / 2) (s0 + s1 - c3_1) +
                    min ((m2 - 3 * c3_2) / 2) (s1 + s2 - c3_2))) : False := by
  have hm : ∀ a b : ℕ, (a ≤ b ∧ min a b = a) ∨ (b ≤ a ∧ min a b = b) := fun a b =>
    if h : a ≤ b then Or.inl ⟨h, Nat.min_eq_left h⟩
    else Or.inr ⟨Nat.le_of_not_le h, Nat.min_eq_right (Nat.le_of_not_le h)⟩
  have hq0 : 2 * ((m0 - 3 * c3_0) / 2) + 3 * c3_0 ≤ m0 ∧
      m0 ≤ 2 * ((m0 - 3 * c3_0) / 2) + 3 * c3_0 + 1 := by clear * - h3a; omega
  have hq1 : 2 * ((m1 - 3 * c3_1) / 2) + 3 * c3_1 ≤ m1 ∧
      m1 ≤ 2 * ((m1 - 3 * c3_1) / 2) + 3 * c3_1 + 1 := by clear * - h3a; omega
  have hq2 : 2 * ((m2 - 3 * c3_2) / 2) + 3 * c3_2 ≤ m2 ∧
      m2 ≤ 2 * ((m2 - 3 * c3_2) / 2) + 3 * c3_2 + 1 := by clear * - h3a; omega
  have hu2' := hu2
  generalize (m0 - 3 * c3_0) / 2 = q0 at hq0 hu2'
  generalize (m1 - 3 * c3_1) / 2 = q1 at hq1 hu2'
  generalize (m2 - 3 * c3_2) / 2 = q2 at hq2 hu2'
  rcases hm q0 (s0 + s2 - c3_0) with ⟨p0, e0⟩ | ⟨p0, e0⟩ <;>
    rcases hm q1 (s0 + s1 - c3_1) with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;>
    rcases hm q2 (s1 + s2 - c3_2) with ⟨p2, e2⟩ | ⟨p2, e2⟩ <;> rw [e0, e1, e2] at hu2'
  · clear * - hu2' hq0 hq1 hq2 h3s h3a hm_tot hB hBC hco3 hc1; linarith
  · have hp2' : s1 + s2 ≤ q2 + c3_2 := by clear * - p2 h3c; omega
    have hlt : q0 + q1 + s1 + s2 + 1 ≤ co2 + c3_2 := by clear * - hu2' h3c; omega
    rcases hL2.1 with h | h <;>
      (clear * - h hBC hco3 hp2' hlt hq0 hq1 hq2 h3s h3a h3c hB hmax hm_tot hL1 hc1; linarith)
  · have hp1' : s0 + s1 ≤ q1 + c3_1 := by clear * - p1 h3c; omega
    have hlt : q0 + q2 + s0 + s1 + 1 ≤ co2 + c3_1 := by clear * - hu2' h3c; omega
    rcases hL2.2 with h | h <;>
      (clear * - h hBC hco3 hp1' hlt hq0 hq1 hq2 h3s h3a h3c hB hmax hm_tot hL1 hc1; linarith)
  · clear * - hu2' h3s h3c hB hBC hco3 hmax hc1; omega
  · have hp0' : s0 + s2 ≤ q0 + c3_0 := by clear * - p0 h3c; omega
    have hlt : q1 + q2 + s0 + s2 + 1 ≤ co2 + c3_0 := by clear * - hu2' h3c; omega
    rcases hL4 with h | h | h <;>
      (clear * - h hBC hco3 hp0' hlt hq0 hq1 hq2 h3s h3a h3c hB hmax hm_tot hL1 hc1; linarith)
  · clear * - hu2' h3s h3c hB hBC hco3 hmax hc1; omega
  · clear * - hu2' h3s h3c hB hBC hco3 hmax hc1; omega
  · clear * - hu2' h3s h3c hB hBC hco3 hmax hc1; omega

private lemma k0_co_finish_from_bounds
    {d p q t s M rc a₃ c₃ b₁ c₁ B C co3 co2 l1 l2 l3 c3_0 c3_1 c3_2 c2_0 c2_1 c2_2 : ℕ}
    {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (M - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdA : p + q + t + s = d) (heuler_f : p + q + t = M + b₁ + rc + c₁ + 1)
    (hc1 : 1 ≤ c₁) (hB_def : B = a₃ - 1 - s) (hC_def : C = min c₃ M - 1 - s)
    (hrel0 : 4 ≤ M ∧ 1 ≤ co3 + co2 ∧ B = co3 + co2 + c₁ ∧ (0 < co3 → B ≤ C) ∧
             s + max B C ≤ M - 1 ∧ p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ ∧
             1 + s + B = a₃ ∧ 1 + s + C + co3 = c₃ ∧ M + co3 + co2 = rc)
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3) (hM_eq : M = l1 + l2 + l3 - 2)
    (hF0 : l1 + l3 - 1 ≤ t) (hF1 : l1 + l2 - 1 ≤ p) (hF2 : l2 + l3 - 1 ≤ q)
    (hmax_s : max B C ≤ (l1 - 1) + (l2 - 1) + (l3 - 1) - 1)
    (hc3_s : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ t - (l1 + l3 - 1) ∧
             3 * c3_1 ≤ p - (l1 + l2 - 1) ∧ 3 * c3_2 ≤ q - (l2 + l3 - 1))
    (hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧
             2 * c2_0 ≤ t - (l1 + l3 - 1) - 3 * c3_0 ∧
             2 * c2_1 ≤ p - (l1 + l2 - 1) - 3 * c3_1 ∧
             2 * c2_2 ≤ q - (l2 + l3 - 1) - 3 * c3_2)
    (hfc : c3_0 + c2_0 ≤ (l1 - 1) + (l3 - 1) ∧ c3_1 + c2_1 ≤ (l1 - 1) + (l2 - 1) ∧
           c3_2 + c2_2 ≤ (l2 - 1) + (l3 - 1))
    (hbounds :
      let s0 := l1 - 1; let s1 := l2 - 1; let s2 := l3 - 1
      let co0 := c3_0 + c2_0; let co1 := c3_1 + c2_1; let co2' := c3_2 + c2_2
      let e0 := t - (l1 + l3 - 1) - 3 * c3_0 - 2 * c2_0
      let e1 := p - (l1 + l2 - 1) - 3 * c3_1 - 2 * c2_1
      let e2 := q - (l2 + l3 - 1) - 3 * c3_2 - 2 * c2_2
      ((e0 ≤ s0 + s2 + c₁ ∧ e1 ≤ s0 + s1 + c₁ ∧ e2 ≤ s1 + s2 + c₁) ∧
       (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
       (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
      (co2' + e0 ≤ max B C + c₁ + s2 ∧ co2' + e1 ≤ max B C + c₁ + s1 ∧
       co0 + e2 ≤ max B C + c₁ + s2 ∧ co0 + e1 ≤ max B C + c₁ + s0 ∧
       co1 + e2 ≤ max B C + c₁ + s1 ∧ co1 + e0 ≤ max B C + c₁ + s0))
    (hF3_cb : C ≤ B →
      let M0 := (t - (l1 + l3 - 1) - 3 * c3_0 - 2 * c2_0) + (c3_0 + c2_0)
      let M1 := (p - (l1 + l2 - 1) - 3 * c3_1 - 2 * c2_1) + (c3_1 + c2_1)
      let M2 := (q - (l2 + l3 - 1) - 3 * c3_2 - 2 * c2_2) + (c3_2 + c2_2)
      C ≤ (l1 - 1) + (M1 + M2) / 2 + (M2 + M0) / 2 ∧
      C ≤ (l2 - 1) + (M0 + M1) / 2 + (M2 + M0) / 2 ∧
      C ≤ (l3 - 1) + (M0 + M1) / 2 + (M1 + M2) / 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hco_pos : 1 ≤ co3 + co2 := hrel0.2.1
  have hB_eq : B = co3 + co2 + c₁ := hrel0.2.2.1
  have hmax_M : s + max B C ≤ M - 1 := hrel0.2.2.2.2.1
  have hpqt : p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ := hrel0.2.2.2.2.2.1
  have ha3_eq : 1 + s + B = a₃ := hrel0.2.2.2.2.2.2.1
  have hc3_eq : 1 + s + C + co3 = c₃ := hrel0.2.2.2.2.2.2.2.1
  have hrc_eq : M + co3 + co2 = rc := hrel0.2.2.2.2.2.2.2.2
  obtain ⟨s0, hs0⟩ : ∃ x, x = l1 - 1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = l3 - 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨co0, hco0⟩ : ∃ x, x = c3_0 + c2_0 := ⟨_, rfl⟩
  obtain ⟨co1, hco1⟩ : ∃ x, x = c3_1 + c2_1 := ⟨_, rfl⟩
  obtain ⟨co2', hco2'⟩ : ∃ x, x = c3_2 + c2_2 := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ x, x = m0 - 3 * c3_0 - 2 * c2_0 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ x, x = m1 - 3 * c3_1 - 2 * c2_1 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ x, x = m2 - 3 * c3_2 - 2 * c2_2 := ⟨_, rfl⟩
  have hmax_s' : max B C ≤ s0 + s1 + s2 - 1 := by rw [hs0, hs1, hs2]; exact hmax_s
  have hc3_m : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2 := by
    rw [hm0, hm1, hm2]; exact hc3_s
  have hc2_m : c2_0 + c2_1 + c2_2 = co2 ∧ 2 * c2_0 ≤ m0 - 3 * c3_0 ∧
      2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2 := by
    rw [hm0, hm1, hm2]; exact hc2_s
  have hfc_s : co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2 := by
    rw [hco0, hco1, hco2', hs0, hs1, hs2]; exact hfc
  have hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c₁ := by
    clear * - hm0 hm1 hm2 hF0 hF1 hF2 hM_eq hl1 hl2 hl3 hpqt; omega
  have hco_sum : co0 + co1 + co2' = co3 + co2 := by
    clear * - hco0 hco1 hco2' hc3_m hc2_m; omega
  have he_id : e0 + 3 * c3_0 + 2 * c2_0 = m0 ∧ e1 + 3 * c3_1 + 2 * c2_1 = m1 ∧
      e2 + 3 * c3_2 + 2 * c2_2 = m2 :=
    ⟨by clear * - he0 hc3_m hc2_m; omega,
     by clear * - he1 hc3_m hc2_m; omega,
     by clear * - he2 hc3_m hc2_m; omega⟩
  have hco_e : 1 ≤ co0 + co1 + co2' ∧ B = co0 + co1 + co2' + c₁ ∧
      e0 + e1 + e2 = C + c₁ ∧ co0 ≤ s0 + s2 ∧ co1 ≤ s0 + s1 ∧ co2' ≤ s1 + s2 :=
    ⟨by clear * - hco_pos hco_sum; omega,
     by clear * - hB_eq hco_sum; omega,
     by clear * - he_id hm_tot hc3_m hc2_m; omega,
     hfc_s.1, hfc_s.2.1, hfc_s.2.2⟩
  have hbounds' : ((e0 ≤ s0 + s2 + c₁ ∧ e1 ≤ s0 + s1 + c₁ ∧ e2 ≤ s1 + s2 + c₁) ∧
      (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
      (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C)) ∧
      (co2' + e0 ≤ max B C + c₁ + s2 ∧ co2' + e1 ≤ max B C + c₁ + s1 ∧
       co0 + e2 ≤ max B C + c₁ + s2 ∧ co0 + e1 ≤ max B C + c₁ + s0 ∧
       co1 + e2 ≤ max B C + c₁ + s1 ∧ co1 + e0 ≤ max B C + c₁ + s0) := by
    rw [he0, he1, he2, hm0, hm1, hm2, hco0, hco1, hco2', hs0, hs1, hs2]; exact hbounds
  have hF1abc := hbounds'.1
  have hF2' := hbounds'.2
  have hF1d : e0 + co0 ≤ (s0 + s2) + B ∧ e1 + co1 ≤ (s0 + s1) + B ∧ e2 + co2' ≤ (s1 + s2) + B := by
    clear * - hF1abc hco_e; omega
  have hF1_all : (e0 ≤ s0 + s2 + c₁ ∧ e1 ≤ s0 + s1 + c₁ ∧ e2 ≤ s1 + s2 + c₁) ∧
      (e0 + co0 ≤ 2 * (s0 + s2) ∧ e1 + co1 ≤ 2 * (s0 + s1) ∧ e2 + co2' ≤ 2 * (s1 + s2)) ∧
      (e0 + co0 ≤ (s0 + s2) + C ∧ e1 + co1 ≤ (s0 + s1) + C ∧ e2 + co2' ≤ (s1 + s2) + C) ∧
      (e0 + co0 ≤ (s0 + s2) + B ∧ e1 + co1 ≤ (s0 + s1) + B ∧ e2 + co2' ≤ (s1 + s2) + B) :=
    ⟨hF1abc.1, hF1abc.2.1, hF1abc.2.2, hF1d⟩
  obtain ⟨cap0, hcap0⟩ : ∃ x, x = (e0 + co0) + (e1 + co1) := ⟨_, rfl⟩
  obtain ⟨cap1, hcap1⟩ : ∃ x, x = (e1 + co1) + (e2 + co2') := ⟨_, rfl⟩
  obtain ⟨cap2, hcap2⟩ : ∃ x, x = (e2 + co2') + (e0 + co0) := ⟨_, rfl⟩
  rcases subset_aligned_box (B := B) (C := C)
    (cb0 := min (B - co2') (min cap0 s0)) (cb1 := min (B - co0) (min cap1 s1))
    (cb2 := min (B - co1) (min cap2 s2))
    (cc0 := min (e0 + e1) (min cap0 s0)) (cc1 := min (e1 + e2) (min cap1 s1))
    (cc2 := min (e2 + e0) (min cap2 s2))
    (cap0 := cap0) (cap1 := cap1) (cap2 := cap2)
    ⟨le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (min_le_right _ _) (min_le_left _ _)⟩
    ⟨le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (min_le_right _ _) (min_le_left _ _)⟩
    (fun hCB => by
      have hF2le : co2' + e0 ≤ B + c₁ + s2 ∧ co2' + e1 ≤ B + c₁ + s1 ∧
          co0 + e2 ≤ B + c₁ + s2 ∧ co0 + e1 ≤ B + c₁ + s0 ∧
          co1 + e2 ≤ B + c₁ + s1 ∧ co1 + e0 ≤ B + c₁ + s0 := by
        clear * - hF2' hCB; omega
      have hF4a : 2 * co2' + (e0 + co0) ≤ 2 * B + 2 * s2 ∧ 2 * co2' + (e1 + co1) ≤ 2 * B + 2 * s1 ∧
          2 * co0 + (e2 + co2') ≤ 2 * B + 2 * s2 ∧ 2 * co0 + (e1 + co1) ≤ 2 * B + 2 * s0 ∧
          2 * co1 + (e2 + co2') ≤ 2 * B + 2 * s1 ∧ 2 * co1 + (e0 + co0) ≤ 2 * B + 2 * s0 := by
        clear * - hF2le hco_e; omega
      have hF3' : C ≤ s0 + ((e1 + co1) + (e2 + co2')) / 2 + ((e2 + co2') + (e0 + co0)) / 2 ∧
          C ≤ s1 + ((e0 + co0) + (e1 + co1)) / 2 + ((e2 + co2') + (e0 + co0)) / 2 ∧
          C ≤ s2 + ((e0 + co0) + (e1 + co1)) / 2 + ((e1 + co1) + (e2 + co2')) / 2 := by
        rw [hs0, hs1, hs2, he0, he1, he2, hm0, hm1, hm2, hco0, hco1, hco2']; exact hF3_cb hCB
      rw [hcap0, hcap1, hcap2]
      exact k0_co_box_le hc1 hco_e.1 hCB hco_e.2.1 hco_e.2.2.1
        (by clear * - hCB hmax_s'; omega) hco_e.2.2.2 hF1_all hF2le ⟨hF3', hF4a⟩)
    (fun hBC => by
      have hF2gt : co2' + e0 ≤ C + c₁ + s2 ∧ co2' + e1 ≤ C + c₁ + s1 ∧
          co0 + e2 ≤ C + c₁ + s2 ∧ co0 + e1 ≤ C + c₁ + s0 ∧
          co1 + e2 ≤ C + c₁ + s1 ∧ co1 + e0 ≤ C + c₁ + s0 := by
        clear * - hF2' hBC; omega
      have hF5a : 2 * e2 + (e0 + co0) ≤ 2 * C + 2 * c₁ + 2 * s2 ∧
          2 * e2 + (e1 + co1) ≤ 2 * C + 2 * c₁ + 2 * s1 ∧
          2 * e0 + (e2 + co2') ≤ 2 * C + 2 * c₁ + 2 * s2 ∧
          2 * e0 + (e1 + co1) ≤ 2 * C + 2 * c₁ + 2 * s0 ∧
          2 * e1 + (e2 + co2') ≤ 2 * C + 2 * c₁ + 2 * s1 ∧
          2 * e1 + (e0 + co0) ≤ 2 * C + 2 * c₁ + 2 * s0 := by
        clear * - hF2gt hco_e; omega
      rw [hcap0, hcap1, hcap2]
      exact k0_co_box_gt hc1 hco_e.1 hBC hco_e.2.1 hco_e.2.2.1
        (by clear * - hBC hmax_s'; omega) hco_e.2.2.2 hF1_all hF2gt hF5a) with
    ⟨Pb0, Pb1, Pb2, Pc0, Pc1, Pc2, hPbs, hPcs, hPb0, hPb1, hPb2, hPc0, hPc1, hPc2,
      hc0, hc1', hc2, hmax_eq⟩
  have hPble : Pb0 ≤ B - co2' ∧ Pb0 ≤ s0 ∧ Pb1 ≤ B - co0 ∧ Pb1 ≤ s1 ∧
      Pb2 ≤ B - co1 ∧ Pb2 ≤ s2 := by clear * - hPb0 hPb1 hPb2; omega
  have hPcle : Pc0 ≤ e0 + e1 ∧ Pc0 ≤ s0 ∧ Pc1 ≤ e1 + e2 ∧ Pc1 ≤ s1 ∧
      Pc2 ≤ e2 + e0 ∧ Pc2 ≤ s2 := by clear * - hPc0 hPc1 hPc2; omega
  have hcap_eq : cap0 = (m0 - (2 * c3_0 + c2_0)) + (m1 - (2 * c3_1 + c2_1)) ∧
      cap1 = (m1 - (2 * c3_1 + c2_1)) + (m2 - (2 * c3_2 + c2_2)) ∧
      cap2 = (m2 - (2 * c3_2 + c2_2)) + (m0 - (2 * c3_0 + c2_0)) := by
    have ha0 : e0 + co0 = m0 - (2 * c3_0 + c2_0) := by clear * - he_id hco0; omega
    have ha1 : e1 + co1 = m1 - (2 * c3_1 + c2_1) := by clear * - he_id hco1; omega
    have ha2 : e2 + co2' = m2 - (2 * c3_2 + c2_2) := by clear * - he_id hco2'; omega
    clear * - hcap0 hcap1 hcap2 ha0 ha1 ha2; omega
  have he_sub : m0 - (3 * c3_0 + 2 * c2_0) = e0 ∧ m1 - (3 * c3_1 + 2 * c2_1) = e1 ∧
      m2 - (3 * c3_2 + 2 * c2_2) = e2 :=
    ⟨by clear * - he_id; omega, by clear * - he_id; omega, by clear * - he_id; omega⟩
  have hsum_c_ok : (min c₃ M - 1 - s) + c₁ =
      (t - (l1 + l3 - 1) - (3 * c3_0 + 2 * c2_0)) +
      (p - (l1 + l2 - 1) - (3 * c3_1 + 2 * c2_1)) +
      (q - (l2 + l3 - 1) - (3 * c3_2 + 2 * c2_2)) ∧
      (t - (l1 + l3 - 1) - (c3_0 + c2_0)) +
      (p - (l1 + l2 - 1) - (c3_1 + c2_1)) +
      (q - (l2 + l3 - 1) - (c3_2 + c2_2)) - c₁ = b₁ := by
    rw [← hC_def, ← hm0, ← hm1, ← hm2]
    refine ⟨by rw [he_sub.1, he_sub.2.1, he_sub.2.2]; exact hco_e.2.2.1.symm, ?_⟩
    rw [← hco0, ← hco1, ← hco2']
    have hle_m : co0 ≤ m0 ∧ co1 ≤ m1 ∧ co2' ≤ m2 :=
      ⟨by clear * - he_id hco0; omega, by clear * - he_id hco1; omega,
       by clear * - he_id hco2'; omega⟩
    clear * - hle_m hco_sum hm_tot hpqt hrc_eq heuler_f; omega
  have hPbPc_ok : Pb0 + Pb1 + Pb2 = a₃ - 1 - s ∧ Pc0 + Pc1 + Pc2 = min c₃ M - 1 - s ∧
      max Pb0 Pc0 ≤ l1 - 1 ∧ max Pb1 Pc1 ≤ l2 - 1 ∧ max Pb2 Pc2 ≤ l3 - 1 ∧
      max Pb0 Pc0 + max Pb1 Pc1 + max Pb2 Pc2 ≤ M - 1 - s ∧
      Pb0 + (c3_2 + c2_2) ≤ a₃ - 1 - s ∧ Pb1 + (c3_0 + c2_0) ≤ a₃ - 1 - s ∧
      Pb2 + (c3_1 + c2_1) ≤ a₃ - 1 - s ∧
      Pc0 ≤ (t - (l1 + l3 - 1) - (3 * c3_0 + 2 * c2_0)) +
            (p - (l1 + l2 - 1) - (3 * c3_1 + 2 * c2_1)) ∧
      Pc1 ≤ (p - (l1 + l2 - 1) - (3 * c3_1 + 2 * c2_1)) +
            (q - (l2 + l3 - 1) - (3 * c3_2 + 2 * c2_2)) ∧
      Pc2 ≤ (q - (l2 + l3 - 1) - (3 * c3_2 + 2 * c2_2)) +
            (t - (l1 + l3 - 1) - (3 * c3_0 + 2 * c2_0)) ∧
      Pb0 + Pc0 ≤ (t - (l1 + l3 - 1) - (2 * c3_0 + c2_0)) +
                  (p - (l1 + l2 - 1) - (2 * c3_1 + c2_1)) ∧
      Pb1 + Pc1 ≤ (p - (l1 + l2 - 1) - (2 * c3_1 + c2_1)) +
                  (q - (l2 + l3 - 1) - (2 * c3_2 + c2_2)) ∧
      Pb2 + Pc2 ≤ (q - (l2 + l3 - 1) - (2 * c3_2 + c2_2)) +
                  (t - (l1 + l3 - 1) - (2 * c3_0 + c2_0)) := by
    rw [← hB_def, ← hC_def, ← hs0, ← hs1, ← hs2, ← hm0, ← hm1, ← hm2, ← hco0, ← hco1, ← hco2']
    refine ⟨hPbs, hPcs,
      max_le hPble.2.1 hPcle.2.1,
      max_le hPble.2.2.2.1 hPcle.2.2.2.1,
      max_le hPble.2.2.2.2.2 hPcle.2.2.2.2.2,
      by rw [hmax_eq]; clear * - hmax_M; omega,
      by clear * - hPble hco_e; omega,
      by clear * - hPble hco_e; omega,
      by clear * - hPble hco_e; omega,
      by rw [he_sub.1, he_sub.2.1]; exact hPcle.1,
      by rw [he_sub.2.1, he_sub.2.2]; exact hPcle.2.2.1,
      by rw [he_sub.2.2, he_sub.1]; exact hPcle.2.2.2.2.1,
      by rw [← hcap_eq.1]; exact hc0,
      by rw [← hcap_eq.2.1]; exact hc1',
      by rw [← hcap_eq.2.2]; exact hc2⟩
  exact pillar1_k0_co_from_c (l1 := l1) (l2 := l2) (l3 := l3)
    (c3_0 := c3_0) (c3_1 := c3_1) (c3_2 := c3_2) (c2_0 := c2_0) (c2_1 := c2_1) (c2_2 := c2_2)
    (Pb0 := Pb0) (Pb1 := Pb1) (Pb2 := Pb2) (Pc0 := Pc0) (Pc1 := Pc1) (Pc2 := Pc2)
    ha_eq hb_eq hc_eq hdA hl1 hl2 hl3 hM_eq
    (by rw [← hB_def, ← hC_def]
        exact ⟨ha3_eq, by clear * - hc3_eq hc3_m; omega,
          by clear * - hrc_eq hc3_m hc2_m; omega,
          by clear * - hB_eq hco_sum hco0 hco1 hco2'; omega, hmax_M⟩)
    (by clear * - hF0 hm0 he_id; omega)
    (by clear * - hF1 hm1 he_id; omega)
    (by clear * - hF2 hm2 he_id; omega)
    hsum_c_ok hPbPc_ok

private lemma pillar123_k0_co_c0 {d p q t s M rc a₃ c₃ b₁ c₁ B C co2 : ℕ} {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (M - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdA : p + q + t + s = d) (heuler_f : p + q + t = M + b₁ + rc + c₁ + 1)
    (hc1 : 1 ≤ c₁) (hB_def : B = a₃ - 1 - s) (hC_def : C = min c₃ M - 1 - s)
    (hrel0 : 4 ≤ M ∧ 1 ≤ 0 + co2 ∧ B = 0 + co2 + c₁ ∧ (0 < 0 → B ≤ C) ∧
             s + max B C ≤ M - 1 ∧ p + q + t = 2 * M + 1 + 3 * 0 + 2 * co2 + C + c₁ ∧
             1 + s + B = a₃ ∧ 1 + s + C + 0 = c₃ ∧ M + 0 + co2 = rc)
    (hpq_M : M + 2 ≤ p + q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hco2p : 1 ≤ co2 := by have h := hrel0.2.1; clear * - h; omega
  have hB_eq : B = co2 + c₁ := by have h := hrel0.2.2.1; clear * - h; omega
  have hmaxM : s + max B C ≤ M - 1 := hrel0.2.2.2.2.1
  have hpqt : p + q + t = 2 * M + 1 + 2 * co2 + C + c₁ := by
    have h := hrel0.2.2.2.2.2.1; clear * - h; omega
  have ha3_eq : 1 + s + B = a₃ := hrel0.2.2.2.2.2.2.1
  have hc3_eq : 1 + s + C = c₃ := by have h := hrel0.2.2.2.2.2.2.2.1; clear * - h; omega
  have hrc_eq : M + co2 = rc := by have h := hrel0.2.2.2.2.2.2.2.2; clear * - h; omega
  rcases pillar1_one_hi2_geom_gen (Or.inl rfl) hrel0.1 hp2 hpq hq3 hqt
      (by clear * - hpqt; omega) hpq_M with
    ⟨l1, l2, l3, hl1, hl2, hl3, hl_sum, hF0, hF1, hF2, hL1, hL2, hL3, hL4, hl3_gt⟩
  rw [show (4 : ℕ) - 1 = 3 from rfl] at hL3 hL4
  obtain ⟨s0, hs0⟩ : ∃ x, x = l1 - 1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1'⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = l3 - 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  have hm_tot : m0 + m1 + m2 = 2 * co2 + C + c₁ := by
    clear * - hm0 hm1 hm2 hF0 hF1 hF2 hl_sum hl1 hl2 hl3 hpqt; omega
  have hmax_s : max B C ≤ s0 + s1 + s2 - 1 := by
    clear * - hs0 hs1' hs2 hs1 hmaxM hl_sum hl1 hl2 hl3; omega
  have hM_eq : M = l1 + l2 + l3 - 2 := by clear * - hl_sum hl1 hl2 hl3; omega
  have hL1' : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0 := by
    rw [hm0, hm1, hm2, hs0, hs1', hs2]; exact hL1
  have hL2' : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0) := by
    rw [hm1, hm2, hs0, hs2]; exact hL2
  have hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
      s0 + s2 ≤ 2 * s1 + 2 := by
    rw [hm1, hm2, hs0, hs1', hs2]; exact hL3
  have hL4' : m0 = 0 ∨ s1 = 0 ∨ (2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2) := by
    rw [hm0, hm1, hm2, hs0, hs1', hs2]; exact hL4
  have hL4_3 : m0 = 0 ∨ s1 = 0 ∨ 3 * s1 ≤ m1 + m2 :=
    hL4'.imp_right (fun h => h.imp_right And.right)
  by_cases hu2 : co2 ≤ min (m0 / 2) (s0 + s2) + min (m1 / 2) (s0 + s1) + min (m2 / 2) (s1 + s2)
  · rcases waterfill3_spec (d := 2) (a0 := m0) (a1 := m1) (a2 := m2)
      (cap0 := s0 + s2) (cap1 := s0 + s1) (cap2 := s1 + s2)
      (K := co2) (T := (C + c₁) / 3) (Or.inl rfl) hu2 with
      ⟨c2_0, c2_1, c2_2, h2a0, h2a1, h2a2, h2c0, h2c1, h2c2, h2s, hwf2⟩
    have hc3_s : 0 + 0 + 0 = 0 ∧ 3 * 0 ≤ m0 ∧ 3 * 0 ≤ m1 ∧ 3 * 0 ≤ m2 :=
      ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧ 2 * c2_0 ≤ m0 - 3 * 0 ∧ 2 * c2_1 ≤ m1 - 3 * 0 ∧
        2 * c2_2 ≤ m2 - 3 * 0 := ⟨h2s, h2a0, h2a1, h2a2⟩
    exact k0_co_finish_from_bounds ha_eq hb_eq hc_eq hdA heuler_f hc1 hB_def hC_def hrel0
      hl1 hl2 hl3 hM_eq hF0 hF1 hF2 (by rw [← hs0, ← hs1', ← hs2]; exact hmax_s)
      (by rw [← hm0, ← hm1, ← hm2]; exact hc3_s)
      (by rw [← hm0, ← hm1, ← hm2]; exact hc2_s)
      (by rw [← hs0, ← hs1', ← hs2]; clear * - h2c0 h2c1 h2c2; omega)
      (by
        dsimp only
        rw [← hs0, ← hs1', ← hs2, ← hm0, ← hm1, ← hm2]
        by_cases hm2z : m2 = 0
        · have hz := k0_co_m2_zero hc1 hrel0.2.1 hrel0.2.2.1 hmax_s
            (by simpa only [Nat.mul_zero, Nat.zero_add] using hm_tot)
            hL1' hL2' hL4_3 hc3_s hc2_s hm2z
          exact ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2.1⟩, hz.2⟩
        · have hb := k0_co_bounds_c0 hc1 hco2p hB_eq
            (by clear * - hmax_s hco2p hB_eq hc1; omega) hm_tot hL1' hL2' hL3' hL4'
            ⟨h2c0, h2c1, h2c2⟩ ⟨h2s, h2a0, h2a1, h2a2⟩ (Nat.pos_of_ne_zero hm2z) hwf2
          simpa only [Nat.zero_add, Nat.mul_zero, Nat.sub_zero] using hb)
      (fun hCB => by
        rw [← hs0, ← hs1', ← hs2, ← hm0, ← hm1, ← hm2]
        exact k0_co_F3 hc1 hrel0.2.1 hrel0.2.2.1 hCB (by clear * - hCB hmax_s; omega)
          (by simpa only [Nat.mul_zero, Nat.zero_add] using hm_tot)
          hL1' hL2' hL3' hL4_3 hc3_s hc2_s)
  · have h2f := k0_co_c2_fail_B (c3_0 := 0) (c3_1 := 0) (c3_2 := 0)
      hc1 hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2.1 hmax_s
      (by simpa only [Nat.mul_zero, Nat.zero_add] using hm_tot) hL1' hL2' hL3' hL4_3
      rfl ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ (by simpa using hu2)
    have hl3_b : max 1 (M + 1 - p) < l3 := hl3_gt (by rw [← hm1]; clear * - h2f; omega)
    obtain ⟨c2_0, hc2_0⟩ : ∃ x, x = (m0 + 1) / 2 := ⟨_, rfl⟩
    obtain ⟨c2_1, hc2_1⟩ : ∃ x, x = (m1 - 1) / 2 := ⟨_, rfl⟩
    obtain ⟨c2_2, hc2_2⟩ : ∃ x, x = m2 / 2 := ⟨_, rfl⟩
    have hc2_eq : 2 * c2_0 = m0 + 1 ∧ 2 * c2_1 = m1 - 1 ∧ 2 * c2_2 = m2 - 1 ∧
        c2_0 + c2_1 + c2_2 = co2 ∧ c2_0 + 1 ≤ s0 + s2 ∧ c2_1 ≤ s0 + s1 ∧
        c2_2 + 1 ≤ s1 + s2 := by
      clear * - h2f hc2_0 hc2_1 hc2_2 hm_tot; omega
    obtain ⟨cap0, hcap0⟩ : ∃ x, x = min (B - (c2_2 + 1)) s0 := ⟨_, rfl⟩
    obtain ⟨cap1, hcap1⟩ : ∃ x, x = min (B - c2_0) (s1 + 1) := ⟨_, rfl⟩
    obtain ⟨cap2, hcap2⟩ : ∃ x, x = min (B - c2_1) (s2 - 1) := ⟨_, rfl⟩
    have hcap0_s : B ≤ cap0 + cap1 + cap2 := by
      rcases min2_cases (B - (c2_2 + 1)) s0 with e0 | e0 <;>
        rcases min2_cases (B - c2_0) (s1 + 1) with e1 | e1 <;>
        rcases min2_cases (B - c2_1) (s2 - 1) with e2 | e2 <;>
        rw [hcap0, hcap1, hcap2, e0, e1, e2]
      all_goals (clear * - h2f hc2_eq hB_eq hmax_s hl3_b hs2; omega)
    obtain ⟨Pb0, hPb0⟩ : ∃ x, x = min B cap0 := ⟨_, rfl⟩
    obtain ⟨Pb1, hPb1⟩ : ∃ x, x = min (B - Pb0) cap1 := ⟨_, rfl⟩
    obtain ⟨Pb2, hPb2⟩ : ∃ x, x = B - Pb0 - Pb1 := ⟨_, rfl⟩
    have hPb_ok : Pb0 + Pb1 + Pb2 = B ∧ Pb0 ≤ cap0 ∧ Pb1 ≤ cap1 ∧ Pb2 ≤ cap2 := by
      clear * - hcap0_s hPb0 hPb1 hPb2; omega
    have hPb_le : Pb0 ≤ B - (c2_2 + 1) ∧ Pb0 ≤ s0 ∧ Pb1 ≤ B - c2_0 ∧ Pb1 ≤ s1 + 1 ∧
        Pb2 ≤ B - c2_1 ∧ Pb2 ≤ s2 - 1 := by
      clear * - hPb_ok hcap0 hcap1 hcap2; omega
    have hmB_eq : t - (l1 + (l3 - 1) - 1) = m0 + 1 ∧ p - (l1 + (l2 + 1) - 1) = m1 - 1 ∧
        q - (l2 + 1 + (l3 - 1) - 1) = m2 := by
      exact ⟨by clear * - hm0 hF0 hl3_b; omega,
        by clear * - hm1 hF1 h2f hl1 hl2; omega,
        by clear * - hm2 hF2 hl3_b; omega⟩
    exact pillar1_k0_co_from_c (l1 := l1) (l2 := l2 + 1) (l3 := l3 - 1)
      (c3_0 := 0) (c3_1 := 0) (c3_2 := 0) (c2_0 := c2_0) (c2_1 := c2_1) (c2_2 := c2_2)
      (Pb0 := Pb0) (Pb1 := Pb1) (Pb2 := Pb2) (Pc0 := 0) (Pc1 := 0) (Pc2 := 0)
      ha_eq hb_eq hc_eq hdA hl1 (Nat.succ_le_succ (Nat.zero_le _)) (by clear * - hl3_b; omega)
      (by clear * - hM_eq hl3_b; omega)
      (by rw [← hB_def, ← hC_def]
          exact ⟨ha3_eq, by clear * - hc3_eq; omega,
            by clear * - hrc_eq hc2_eq; omega, by clear * - hB_eq hc2_eq; omega, hmaxM⟩)
      (by clear * - hF0 hm0 hc2_eq hl3_b; omega)
      (by clear * - hF1 hm1 hc2_eq h2f; omega)
      (by clear * - hF2 hm2 hc2_eq hl3_b; omega)
      (by rw [← hC_def, hmB_eq.1, hmB_eq.2.1, hmB_eq.2.2]
          exact ⟨by clear * - h2f hc2_eq; omega,
            by clear * - hm_tot h2f hc2_eq hpqt hrc_eq heuler_f; omega⟩)
      (by rw [← hB_def, ← hC_def, hmB_eq.1, hmB_eq.2.1, hmB_eq.2.2]
          refine ⟨hPb_ok.1, by clear * - h2f; omega,
            by rw [max_eq_left (Nat.zero_le _), ← hs0]; exact hPb_le.2.1,
            by rw [max_eq_left (Nat.zero_le _)]; clear * - hPb_le hs1' hl2; omega,
            by rw [max_eq_left (Nat.zero_le _)]; clear * - hPb_le hs2 hl3_b; omega,
            by rw [max_eq_left (Nat.zero_le _), max_eq_left (Nat.zero_le _),
                   max_eq_left (Nat.zero_le _), hPb_ok.1]; clear * - hmaxM h2f; omega,
            by clear * - hPb_le hB_eq hc2_eq; omega,
            by clear * - hPb_le hB_eq hc2_eq; omega,
            by clear * - hPb_le hB_eq hc2_eq; omega,
            Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
            by clear * - hPb_le hc2_eq hB_eq h2f; omega,
            by clear * - hPb_le hc2_eq hB_eq h2f; omega,
            by clear * - hPb_le hc2_eq hB_eq h2f; omega⟩)

private lemma pillar123_k0_co_c3p_small
    {d p q t s M rc a₃ c₃ b₁ c₁ B C co3 co2 : ℕ} {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (M - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdA : p + q + t + s = d) (heuler_f : p + q + t = M + b₁ + rc + c₁ + 1)
    (hc1 : 1 ≤ c₁) (hB_def : B = a₃ - 1 - s) (hC_def : C = min c₃ M - 1 - s)
    (hrel0 : 4 ≤ M ∧ 1 ≤ co3 + co2 ∧ B = co3 + co2 + c₁ ∧ (0 < co3 → B ≤ C) ∧
             s + max B C ≤ M - 1 ∧ p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ ∧
             1 + s + B = a₃ ∧ 1 + s + C + co3 = c₃ ∧ M + co3 + co2 = rc)
    (hpq_M : M + 2 ≤ p + q) (hco3p : 1 ≤ co3) (hBC : B ≤ C) (h3B : 3 * B < C) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmax_C : max B C = C := max_eq_right hBC
  have hB_eq : B = co3 + co2 + c₁ := hrel0.2.2.1
  have hmaxM : s + max B C ≤ M - 1 := hrel0.2.2.2.2.1
  have hpqt : p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ := hrel0.2.2.2.2.2.1
  rcases pillar1_one_hi2_geom_gen (Or.inl rfl) hrel0.1 hp2 hpq hq3 hqt
      (by clear * - hpqt; omega) hpq_M with
    ⟨l1, l2, l3, hl1, hl2, hl3, hl_sum, hF0, hF1, hF2, hL1, hL2, hL3, hL4, _⟩
  rw [show (4 : ℕ) - 1 = 3 from rfl] at hL3 hL4
  obtain ⟨s0, hs0⟩ : ∃ x, x = l1 - 1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1'⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = l3 - 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  have hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c₁ := by
    clear * - hm0 hm1 hm2 hF0 hF1 hF2 hl_sum hl1 hl2 hl3 hpqt; omega
  have hmax_s : max B C ≤ s0 + s1 + s2 - 1 := by
    clear * - hs0 hs1' hs2 hs1 hmaxM hl_sum hl1 hl2 hl3; omega
  have hmaxC : C + 1 ≤ s0 + s1 + s2 := by clear * - hmax_s hmax_C h3B hB_eq hc1; omega
  have hM_eq : M = l1 + l2 + l3 - 2 := by clear * - hl_sum hl1 hl2 hl3; omega
  have hL1' : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0 := by
    rw [hm0, hm1, hm2, hs0, hs1', hs2]; exact hL1
  have hL2' : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0) := by
    rw [hm1, hm2, hs0, hs2]; exact hL2
  have hL3' : m1 + m2 ≤ 3 * s1 + 3 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
      s0 + s2 ≤ 2 * s1 + 2 := by
    rw [hm1, hm2, hs0, hs1', hs2]; exact hL3
  have hL4' : m0 = 0 ∨ s1 = 0 ∨ (2 * s1 ≤ s0 + s2 ∧ 3 * s1 ≤ m1 + m2) := by
    rw [hm0, hm1, hm2, hs0, hs1', hs2]; exact hL4
  have hL4_3 : m0 = 0 ∨ s1 = 0 ∨ 3 * s1 ≤ m1 + m2 :=
    hL4'.imp_right (fun h => h.imp_right And.right)
  have hu3 : co3 ≤ min (m0 / 3) (s0 + s2) + min (m1 / 3) (s0 + s1) + min (m2 / 3) (s1 + s2) := by
    by_contra hnu3
    have h3f := k0_co_c3_fail_B hc1 hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2.1 hmax_s hm_tot
      hL1' hL2' hL4_3 hnu3
    clear * - h3f h3B; omega
  rcases waterfill3_spec (d := 3) (a0 := m0) (a1 := m1) (a2 := m2)
      (cap0 := s0 + s2) (cap1 := s0 + s1) (cap2 := s1 + s2)
      (K := co3) (T := (2 * co2 + C + c₁) / 3) (Or.inr rfl) hu3 with
    ⟨c3_0, c3_1, c3_2, h3a0, h3a1, h3a2, h3c0, h3c1, h3c2, h3s, hwf3⟩
  have hu2 : co2 ≤ min ((m0 - 3 * c3_0) / 2) (s0 + s2 - c3_0) +
      min ((m1 - 3 * c3_1) / 2) (s0 + s1 - c3_1) +
      min ((m2 - 3 * c3_2) / 2) (s1 + s2 - c3_2) := by
    by_contra hnu2
    exact k0_co_c2_fail_c3p hc1 hco3p hrel0.2.2.1 hBC hmaxC hm_tot hL1' hL2' hL4_3
      h3s ⟨h3a0, h3a1, h3a2⟩ ⟨h3c0, h3c1, h3c2⟩ hnu2
  rcases waterfill3_spec (d := 2) (a0 := m0 - 3 * c3_0) (a1 := m1 - 3 * c3_1)
      (a2 := m2 - 3 * c3_2) (cap0 := s0 + s2 - c3_0) (cap1 := s0 + s1 - c3_1)
      (cap2 := s1 + s2 - c3_2) (K := co2) (T := (C + c₁) / 3) (Or.inl rfl) hu2 with
    ⟨c2_0, c2_1, c2_2, h2a0, h2a1, h2a2, h2c0, h2c1, h2c2, h2s, hwf2⟩
  have hfc : c3_0 + c2_0 ≤ s0 + s2 ∧ c3_1 + c2_1 ≤ s0 + s1 ∧ c3_2 + c2_2 ≤ s1 + s2 := by
    clear * - h3c0 h3c1 h3c2 h2c0 h2c1 h2c2; omega
  have hc3_s : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2 :=
    ⟨h3s, h3a0, h3a1, h3a2⟩
  have hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧ 2 * c2_0 ≤ m0 - 3 * c3_0 ∧
      2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2 := ⟨h2s, h2a0, h2a1, h2a2⟩
  exact k0_co_finish_from_bounds ha_eq hb_eq hc_eq hdA heuler_f hc1 hB_def hC_def hrel0
    hl1 hl2 hl3 hM_eq hF0 hF1 hF2 (by rw [← hs0, ← hs1', ← hs2]; exact hmax_s)
    (by rw [← hm0, ← hm1, ← hm2]; exact hc3_s)
    (by rw [← hm0, ← hm1, ← hm2]; exact hc2_s)
    (by rw [← hs0, ← hs1', ← hs2]; exact hfc)
    (by
      dsimp only
      rw [← hs0, ← hs1', ← hs2, ← hm0, ← hm1, ← hm2]
      by_cases hm2z : m2 = 0
      · have hz := k0_co_m2_zero hc1 hrel0.2.1 hrel0.2.2.1 hmax_s hm_tot
          hL1' hL2' hL4_3 hc3_s hc2_s hm2z
        exact ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2.1⟩, hz.2⟩
      · have hb := k0_co_bounds_c3p_small hc1 hco3p hrel0.2.2.1 h3B hmaxC hm_tot hL1' hL2' hL3'
          hL4' hfc hc3_s hc2_s (Nat.pos_of_ne_zero hm2z) hwf3 hwf2
        simpa only [hmax_C] using hb)
    (fun hCB => absurd hCB (by clear * - h3B hB_eq hc1; omega))

private lemma pillar123_k0_co_c3p_big
    {d p q t s M rc a₃ c₃ b₁ c₁ B C co3 co2 : ℕ} {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (M - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdA : p + q + t + s = d) (heuler_f : p + q + t = M + b₁ + rc + c₁ + 1)
    (hc1 : 1 ≤ c₁) (hB_def : B = a₃ - 1 - s) (hC_def : C = min c₃ M - 1 - s)
    (hrel0 : 4 ≤ M ∧ 1 ≤ co3 + co2 ∧ B = co3 + co2 + c₁ ∧ (0 < co3 → B ≤ C) ∧
             s + max B C ≤ M - 1 ∧ p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ ∧
             1 + s + B = a₃ ∧ 1 + s + C + co3 = c₃ ∧ M + co3 + co2 = rc)
    (hpq_M : M + 2 ≤ p + q) (hco3p : 1 ≤ co3) (hBC : B ≤ C) (h3B_le : C ≤ 3 * B) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hmax_C : max B C = C := max_eq_right hBC
  have hB_eq : B = co3 + co2 + c₁ := hrel0.2.2.1
  have hmaxM : s + max B C ≤ M - 1 := hrel0.2.2.2.2.1
  have hpqt : p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ := hrel0.2.2.2.2.2.1
  have ha3_eq : 1 + s + B = a₃ := hrel0.2.2.2.2.2.2.1
  have hc3_eq : 1 + s + C + co3 = c₃ := hrel0.2.2.2.2.2.2.2.1
  have hrc_eq : M + co3 + co2 = rc := hrel0.2.2.2.2.2.2.2.2
  rcases pillar1_one_hi2_geom_gen (Or.inr rfl) hrel0.1 hp2 hpq hq3 hqt
      (by clear * - hpqt; omega) hpq_M with
    ⟨l1, l2, l3, hl1, hl2, hl3, hl_sum, hF0, hF1, hF2, hL1, hL2, hL3, hL4, hl3_gt⟩
  rw [show (5 : ℕ) - 1 = 4 from rfl] at hL3 hL4
  obtain ⟨s0, hs0⟩ : ∃ x, x = l1 - 1 := ⟨_, rfl⟩
  obtain ⟨s1, hs1'⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ x, x = l3 - 1 := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ x, x = t - (l1 + l3 - 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  have hm_tot : m0 + m1 + m2 = 3 * co3 + 2 * co2 + C + c₁ := by
    clear * - hm0 hm1 hm2 hF0 hF1 hF2 hl_sum hl1 hl2 hl3 hpqt; omega
  have hmax_s : max B C ≤ s0 + s1 + s2 - 1 := by
    clear * - hs0 hs1' hs2 hs1 hmaxM hl_sum hl1 hl2 hl3; omega
  have hmaxC : C + 1 ≤ s0 + s1 + s2 := by clear * - hmax_s hmax_C hBC hB_eq hc1; omega
  have hM_eq : M = l1 + l2 + l3 - 2 := by clear * - hl_sum hl1 hl2 hl3; omega
  have hL1' : m1 + s0 ≤ m2 + s2 ∧ m2 + s1 ≤ m0 + s0 := by
    rw [hm0, hm1, hm2, hs0, hs1', hs2]; exact hL1
  have hL2' : (s0 ≤ s2 ∨ m2 = 0) ∧ (s2 ≤ s0 + 1 ∨ m1 = 0) := by
    rw [hm1, hm2, hs0, hs2]; exact hL2
  have hL3' : m1 + m2 ≤ 4 * s1 + 4 ∨ ((s0 = 0 ∨ m2 = 0) ∧ (s2 = 0 ∨ m1 = 0)) ∨
      s0 + s2 ≤ 2 * s1 + 2 := by
    rw [hm1, hm2, hs0, hs1', hs2]; exact hL3
  have hL4' : m0 = 0 ∨ s1 = 0 ∨ (2 * s1 ≤ s0 + s2 ∧ 4 * s1 ≤ m1 + m2) := by
    rw [hm0, hm1, hm2, hs0, hs1', hs2]; exact hL4
  have hL4_3 : m0 = 0 ∨ s1 = 0 ∨ 3 * s1 ≤ m1 + m2 :=
    hL4'.imp_right (fun h => h.imp_right (fun h4 => by clear * - h4; omega))
  by_cases hu3 : co3 ≤ min (m0 / 3) (s0 + s2) + min (m1 / 3) (s0 + s1) + min (m2 / 3) (s1 + s2)
  · rcases waterfill3_spec (d := 3) (a0 := m0) (a1 := m1) (a2 := m2)
        (cap0 := s0 + s2) (cap1 := s0 + s1) (cap2 := s1 + s2)
        (K := co3) (T := (2 * co2 + C + c₁) / 3) (Or.inr rfl) hu3 with
      ⟨c3_0, c3_1, c3_2, h3a0, h3a1, h3a2, h3c0, h3c1, h3c2, h3s, hwf3⟩
    have hu2 : co2 ≤ min ((m0 - 3 * c3_0) / 2) (s0 + s2 - c3_0) +
        min ((m1 - 3 * c3_1) / 2) (s0 + s1 - c3_1) +
        min ((m2 - 3 * c3_2) / 2) (s1 + s2 - c3_2) := by
      by_contra hnu2
      exact k0_co_c2_fail_c3p hc1 hco3p hrel0.2.2.1 hBC hmaxC hm_tot hL1' hL2' hL4_3
        h3s ⟨h3a0, h3a1, h3a2⟩ ⟨h3c0, h3c1, h3c2⟩ hnu2
    rcases waterfill3_spec (d := 2) (a0 := m0 - 3 * c3_0) (a1 := m1 - 3 * c3_1)
        (a2 := m2 - 3 * c3_2) (cap0 := s0 + s2 - c3_0) (cap1 := s0 + s1 - c3_1)
        (cap2 := s1 + s2 - c3_2) (K := co2) (T := (C + c₁) / 3) (Or.inl rfl) hu2 with
      ⟨c2_0, c2_1, c2_2, h2a0, h2a1, h2a2, h2c0, h2c1, h2c2, h2s, hwf2⟩
    have hfc : c3_0 + c2_0 ≤ s0 + s2 ∧ c3_1 + c2_1 ≤ s0 + s1 ∧ c3_2 + c2_2 ≤ s1 + s2 := by
      clear * - h3c0 h3c1 h3c2 h2c0 h2c1 h2c2; omega
    have hc3_s : c3_0 + c3_1 + c3_2 = co3 ∧ 3 * c3_0 ≤ m0 ∧ 3 * c3_1 ≤ m1 ∧ 3 * c3_2 ≤ m2 :=
      ⟨h3s, h3a0, h3a1, h3a2⟩
    have hc2_s : c2_0 + c2_1 + c2_2 = co2 ∧ 2 * c2_0 ≤ m0 - 3 * c3_0 ∧
        2 * c2_1 ≤ m1 - 3 * c3_1 ∧ 2 * c2_2 ≤ m2 - 3 * c3_2 := ⟨h2s, h2a0, h2a1, h2a2⟩
    exact k0_co_finish_from_bounds ha_eq hb_eq hc_eq hdA heuler_f hc1 hB_def hC_def hrel0
      hl1 hl2 hl3 hM_eq hF0 hF1 hF2 (by rw [← hs0, ← hs1', ← hs2]; exact hmax_s)
      (by rw [← hm0, ← hm1, ← hm2]; exact hc3_s)
      (by rw [← hm0, ← hm1, ← hm2]; exact hc2_s)
      (by rw [← hs0, ← hs1', ← hs2]; exact hfc)
      (by
        dsimp only
        rw [← hs0, ← hs1', ← hs2, ← hm0, ← hm1, ← hm2]
        by_cases hm2z : m2 = 0
        · have hz := k0_co_m2_zero hc1 hrel0.2.1 hrel0.2.2.1 hmax_s hm_tot
            hL1' hL2' hL4_3 hc3_s hc2_s hm2z
          exact ⟨⟨hz.1.1, hz.1.2.1, hz.1.2.2.1⟩, hz.2⟩
        · have hb := k0_co_bounds_c3p_big hc1 hco3p hrel0.2.2.1 hBC h3B_le hmaxC hm_tot hL1' hL2'
            hL3' hL4' hfc hc3_s hc2_s (Nat.pos_of_ne_zero hm2z) hwf3 hwf2
          simpa only [hmax_C] using hb)
      (fun hCB => by
        rw [← hs0, ← hs1', ← hs2, ← hm0, ← hm1, ← hm2]
        exact k0_co_F3_df5 hc1 hco3p hrel0.2.2.1 hCB hBC (by clear * - hCB hmax_s; omega)
          hm_tot hL1' hL2' hL3' hL4' hc3_s hc2_s)
  · have h3f := k0_co_c3_fail_B hc1 hrel0.2.1 hrel0.2.2.1 hrel0.2.2.2.1 hmax_s hm_tot
      hL1' hL2' hL4_3 hu3
    have hl3_b : max 1 (M + 1 - p) < l3 := hl3_gt (by rw [← hm1]; clear * - h3f; omega)
    have hmB_eq : t - (l1 + (l3 - 1) - 1) = 3 ∧ p - (l1 + (l2 + 1) - 1) = 1 ∧
        q - (l2 + 1 + (l3 - 1) - 1) = 2 := by
      exact ⟨by clear * - hm0 hF0 h3f hl3_b; omega,
        by clear * - hm1 hF1 h3f hl1 hl2; omega,
        by clear * - hm2 hF2 h3f hl3_b; omega⟩
    have hfinish_c3f : ∀ (Pb0 Pb1 Pb2 : ℕ),
        Pb0 + Pb1 + Pb2 = 2 → Pb0 ≤ 1 → Pb1 ≤ 1 → Pb2 ≤ 1 →
        Pb0 ≤ s0 → Pb1 ≤ s1 + 1 → Pb2 ≤ s2 - 1 →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
          x * y * z = 1 ∧ Transitive x y z := fun Pb0 Pb1 Pb2 hPs hP0 hP1 hP2 hs0' hs1'' hs2' =>
      pillar1_k0_co_from_c (l1 := l1) (l2 := l2 + 1) (l3 := l3 - 1)
        (c3_0 := 1) (c3_1 := 0) (c3_2 := 0) (c2_0 := 0) (c2_1 := 0) (c2_2 := 0)
        (Pb0 := Pb0) (Pb1 := Pb1) (Pb2 := Pb2) (Pc0 := Pb0) (Pc1 := Pb1) (Pc2 := Pb2)
        ha_eq hb_eq hc_eq hdA hl1 (Nat.succ_le_succ (Nat.zero_le _)) (by clear * - hl3_b; omega)
        (by clear * - hM_eq hl3_b; omega)
        (by rw [← hB_def, ← hC_def]
            exact ⟨ha3_eq, by clear * - hc3_eq h3f; omega,
              by clear * - hrc_eq h3f; omega, by clear * - hB_eq h3f; omega, hmaxM⟩)
        (by clear * - hF0 hm0 h3f hl3_b; omega)
        (by clear * - hF1 hm1 h3f; omega)
        (by clear * - hF2 hm2 h3f hl3_b; omega)
        (by rw [← hC_def, hmB_eq.1, hmB_eq.2.1, hmB_eq.2.2]
            exact ⟨by clear * - h3f; omega, by clear * - h3f hpqt hrc_eq heuler_f; omega⟩)
        (by rw [← hB_def, ← hC_def, hmB_eq.1, hmB_eq.2.1, hmB_eq.2.2]
            refine ⟨by clear * - hPs h3f; omega, by clear * - hPs h3f; omega,
              by rw [max_self, ← hs0]; exact hs0',
              by rw [max_self]; clear * - hs1'' hs1' hl2; omega,
              by rw [max_self]; clear * - hs2' hs2 hl3_b; omega,
              by simp only [max_self]; rw [hPs]; clear * - hmaxM h3f; omega,
              by clear * - hP0 h3f; omega,
              by clear * - hP1 h3f; omega,
              by clear * - hP2 h3f; omega,
              by clear * - hP0; omega,
              by clear * - hP1; omega,
              by clear * - hP2; omega,
              by clear * - hP0; omega,
              by clear * - hP1; omega,
              by clear * - hP2; omega⟩)
    by_cases hs2_ge2 : 2 ≤ s2
    · exact hfinish_c3f 0 1 1 rfl (Nat.zero_le 1) le_rfl le_rfl (Nat.zero_le s0)
        (Nat.le_add_left 1 s1) (by clear * - hs2_ge2; omega)
    · exact hfinish_c3f 1 1 0 rfl le_rfl le_rfl (Nat.zero_le 1)
        (by clear * - h3f hs2_ge2; omega) (Nat.le_add_left 1 s1) (Nat.zero_le _)

private lemma h2r1_h1_s3_pillar123_k0_co {d p q t s M rc a₃ c₃ b₁ c₁ : ℕ} {a b c : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hdA : p + q + t + s = d)
    (hM3 : 3 ≤ M) (hM_lt : M < rc)
    (ha3_ge2 : 2 ≤ a₃) (ha3_le : a₃ ≤ M) (hc3_ge2 : 2 ≤ c₃) (hc3_le : c₃ ≤ rc)
    (hs_le : s ≤ min c₃ M - 1)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hb_eq : b = Multiset.replicate a₃ 3 + Multiset.replicate (M - a₃) 2 + Multiset.replicate b₁ 1)
    (hc_eq : c = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 + Multiset.replicate c₁ 1)
    (hdB : 2 * M + a₃ + b₁ = d) (hdC : 2 * rc + c₃ + c₁ = d)
    (heuler_f : p + q + t = M + b₁ + rc + c₁ + 1)
    (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hM3; have _ := ha3_ge2; have _ := hc3_ge2
  obtain ⟨B, hB⟩ : ∃ x, x = a₃ - 1 - s := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ x, x = min c₃ M - 1 - s := ⟨_, rfl⟩
  obtain ⟨co3, hco3⟩ : ∃ x, x = c₃ - M := ⟨_, rfl⟩
  obtain ⟨co2, hco2⟩ : ∃ x, x = (rc - M) - co3 := ⟨_, rfl⟩
  have hmin : (c₃ ≤ M ∧ C = c₃ - 1 - s ∧ s ≤ c₃ - 1 ∧ co3 = 0) ∨
      (M < c₃ ∧ C = M - 1 - s ∧ s ≤ M - 1 ∧ M + co3 = c₃) := by
    by_cases h : c₃ ≤ M
    · left; have hm : min c₃ M = c₃ := Nat.min_eq_left h
      rw [hm] at hC hs_le; exact ⟨h, hC, hs_le, by clear * - hco3 h; omega⟩
    · right; have hm : min c₃ M = M := Nat.min_eq_right (by clear * - h; omega)
      rw [hm] at hC hs_le; exact ⟨by clear * - h; omega, hC, hs_le, by clear * - hco3 h; omega⟩
  have hrel0 : 4 ≤ M ∧ 1 ≤ co3 + co2 ∧ B = co3 + co2 + c₁ ∧ (0 < co3 → B ≤ C) ∧
      s + max B C ≤ M - 1 ∧ p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ ∧
      1 + s + B = a₃ ∧ 1 + s + C + co3 = c₃ ∧ M + co3 + co2 = rc := by
    rcases hmin with ⟨hcm, hC', hsl', hc3z⟩ | ⟨hcm, hC', hsl', hc3e⟩
    · have hlin : 4 ≤ M ∧ 1 ≤ co3 + co2 ∧ B = co3 + co2 + c₁ ∧ s + B ≤ M - 1 ∧ s + C ≤ M - 1 ∧
          p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ ∧
          1 + s + B = a₃ ∧ 1 + s + C + co3 = c₃ ∧ M + co3 + co2 = rc := by
        clear * - hB hC' hsl' hc3z hcm hco2 hs1 hM_lt ha3_le hc3_le hb1 hc1 hdA hdB hdC heuler_f
        omega
      exact ⟨hlin.1, hlin.2.1, hlin.2.2.1, fun h => absurd hc3z (by clear * - h; omega),
        by have := max_le hlin.2.2.2.1 hlin.2.2.2.2.1; clear * - this; omega,
        hlin.2.2.2.2.2.1, hlin.2.2.2.2.2.2.1, hlin.2.2.2.2.2.2.2.1, hlin.2.2.2.2.2.2.2.2⟩
    · have hlin : 4 ≤ M ∧ 1 ≤ co3 + co2 ∧ B = co3 + co2 + c₁ ∧ B ≤ C ∧
          s + B ≤ M - 1 ∧ s + C ≤ M - 1 ∧
          p + q + t = 2 * M + 1 + 3 * co3 + 2 * co2 + C + c₁ ∧
          1 + s + B = a₃ ∧ 1 + s + C + co3 = c₃ ∧ M + co3 + co2 = rc := by
        clear * - hB hC' hsl' hc3e hcm hco2 hs1 hM_lt ha3_le hc3_le hb1 hc1 hdA hdB hdC heuler_f
        omega
      exact ⟨hlin.1, hlin.2.1, hlin.2.2.1, fun _ => hlin.2.2.2.1,
        by rw [max_eq_right hlin.2.2.2.1]; exact hlin.2.2.2.2.2.1,
        hlin.2.2.2.2.2.2.1, hlin.2.2.2.2.2.2.2.1, hlin.2.2.2.2.2.2.2.2.1, hlin.2.2.2.2.2.2.2.2.2⟩
  have hpq_M : M + 2 ≤ p + q := by
    have hpqt := hrel0.2.2.2.2.2.1
    clear * - hnot3A hpqt hp2 hq3; omega
  by_cases hco3z : co3 = 0
  · subst hco3z
    exact pillar123_k0_co_c0 hp2 hpq hq3 hqt hs1 ha_eq hb_eq hc_eq hdA heuler_f hc1 hB hC hrel0 hpq_M
  · have hco3p : 1 ≤ co3 := Nat.pos_of_ne_zero hco3z
    have hBC : B ≤ C := hrel0.2.2.2.1 hco3p
    by_cases h3B : 3 * B < C
    · exact pillar123_k0_co_c3p_small hp2 hpq hq3 hqt hs1 ha_eq hb_eq hc_eq hdA heuler_f hc1
        hB hC hrel0 hpq_M hco3p hBC h3B
    · exact pillar123_k0_co_c3p_big hp2 hpq hq3 hqt hs1 ha_eq hb_eq hc_eq hdA heuler_f hc1
        hB hC hrel0 hpq_M hco3p hBC (by clear * - h3B; omega)

private lemma h2r1_h1_s3_pillar123 {d p q t s : ℕ} {a b c : Multiset ℕ}
    (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (heuler : a.card + b.card + c.card = d + 2)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hdA : p + q + t + s = d)
    (hbr3 : 3 ≤ (b.filter (2 ≤ ·)).card) (hcr3 : 3 ≤ (c.filter (2 ≤ ·)).card)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c)
    (hb_le3 : ∀ x ∈ b, x ≤ 3) (hc_le3 : ∀ y ∈ c, y ≤ 3)
    (hb_ge2_3 : 2 ≤ b.count 3) (hc_ge2_3 : 2 ≤ c.count 3)
    (hlcm : (1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := ha
  have h123_decomp : ∀ (m : Multiset ℕ), Branch d m → (∀ x ∈ m, x ≤ 3) →
      let r := (m.filter (2 ≤ ·)).card
      let c3 := m.count 3
      let c1 := m.count 1
      c3 ≤ r ∧ m = Multiset.replicate c3 3 + Multiset.replicate (r - c3) 2 + Multiset.replicate c1 1 ∧
      2 * r + c3 + c1 = d ∧ m.card = r + c1 := by
    intro m hm hle3 r c3 c1
    have hsplit : m = Multiset.replicate c3 3 + Multiset.replicate (m.count 2) 2 +
        Multiset.replicate c1 1 := by
      apply Multiset.ext.mpr; intro k
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        Multiset.count_replicate, Multiset.count_replicate]
      by_cases hk1 : k = 1
      · subst hk1; simp [c1]
      · by_cases hk2 : k = 2
        · subst hk2; simp
        · by_cases hk3 : k = 3
          · subst hk3; simp [c3]
          · simp [Ne.symm hk1, Ne.symm hk2, Ne.symm hk3]
            intro hkm; have hpos := hm.1 k hkm; have hle := hle3 k hkm; omega
    have hfilt : m.filter (2 ≤ ·) = Multiset.replicate c3 3 + Multiset.replicate (m.count 2) 2 := by
      conv_lhs => rw [hsplit]
      rw [Multiset.filter_add, Multiset.filter_add,
        Multiset.filter_eq_self.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega),
        Multiset.filter_eq_self.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]),
        Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega),
        add_zero]
    have hr_eq : r = c3 + m.count 2 := by
      have := congrArg Multiset.card hfilt; simpa [r] using this
    have hc2_eq : m.count 2 = r - c3 := by omega
    rw [hc2_eq] at hsplit
    have hsum := congrArg Multiset.sum hsplit
    rw [hm.2.1] at hsum
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    have hcard := congrArg Multiset.card hsplit
    simp only [Multiset.card_add, Multiset.card_replicate] at hcard
    exact ⟨by omega, hsplit, by omega, by omega⟩
  have hmain : ∀ (b' c' : Multiset ℕ),
      Branch d b' → Branch d c' →
      a.card + b'.card + c'.card = d + 2 →
      3 ≤ (b'.filter (2 ≤ ·)).card → (b'.filter (2 ≤ ·)).card ≤ (c'.filter (2 ≤ ·)).card →
      1 ∈ b' → 1 ∈ c' →
      (∀ x ∈ b', x ≤ 3) → (∀ y ∈ c', y ≤ 3) →
      2 ≤ b'.count 3 → 2 ≤ c'.count 3 →
      ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b'.lcm : ℚ)) + (1 - 1 / (c'.lcm : ℚ)) ≠ 2) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b' ∧ fullCycleType z = c' ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro b' c' hb' hc' heul' hrb3' hle_r h1b' h1c' hble' hcle' ha3_2 hc3_2 hlcm'
    have hbd := h123_decomp b' hb' hble'
    have hcd := h123_decomp c' hc' hcle'
    let rb := (b'.filter (2 ≤ ·)).card; let rc := (c'.filter (2 ≤ ·)).card
    let a₃ := b'.count 3; let c₃ := c'.count 3
    let b₁ := b'.count 1; let c₁ := c'.count 1
    have hb1 : 1 ≤ b₁ := Multiset.count_pos.mpr h1b'
    have hc1 : 1 ≤ c₁ := Multiset.count_pos.mpr h1c'
    have ha_card : a.card = s + 3 := by rw [ha_eq]; simp
    have heul_f : p + q + t = rb + b₁ + rc + c₁ + 1 := by
      have hbc := hbd.2.2.2; have hcc := hcd.2.2.2
      clear * - heul' ha_card hdA hbc hcc; omega
    by_cases h3A : p + q - 1 ≤ rb - (s - (min c₃ rb - 1)) ∧ p + q - 1 ≤ t
    · exact h2r1_h1_s3_pillar123_3A hp2 hpq hq3 hqt hs1 ha_eq hdA hrb3' hle_r
        ha3_2 hbd.1 hc3_2 hcd.1 hb1 hc1 hbd.2.1 hcd.2.1 hbd.2.2.1 hcd.2.2.1 heul_f h3A.1 h3A.2
    · by_cases hk : c₃ ≤ s
      · have hmin : min c₃ rb = c₃ := Nat.min_eq_left (by
          have h1 := hbd.2.2.1; have h3 := hbd.1
          clear * - hk hle_r hc1 hdA heul_f h1 h3; omega)
        rw [hmin] at h3A
        exact h2r1_h1_s3_pillar123_k_pos hp2 hpq hq3 hqt hs1 ha_eq hdA hrb3' hle_r
          ha3_2 hbd.1 hc3_2 hk hb1 hc1 hbd.2.1 hcd.2.1 hbd.2.2.1 hcd.2.2.1 heul_f h3A
      · have hs_le : s ≤ min c₃ rb - 1 := by
          have h1 := hbd.2.2.1; have h2 := hcd.2.2.1; have h3 := hbd.1; have h4 := hcd.1
          clear * - hk hrb3' hle_r ha3_2 hc3_2 hb1 hc1 hdA heul_f h1 h2 h3 h4; omega
        have h3A' : ¬ (p + q - 1 ≤ rb ∧ p + q - 1 ≤ t) := by
          intro h; apply h3A; exact ⟨by clear * - hs_le h; omega, h.2⟩
        by_cases hrc_eq : rb = rc
        · have hne_euc : ¬ (rb = 3 ∧ t = 3 ∧ b₁ = 1 ∧ c₁ = 1) := by
            rintro ⟨hr3, ht3, hb11, hc11⟩
            have hq3' : q = 3 := by clear * - hq3 hqt ht3; omega
            have hp3 : p = 3 := by clear * - heul_f hrc_eq hr3 ht3 hb11 hc11 hq3'; omega
            have ha3_3 : a₃ = 3 := by
              have h1 := hbd.2.2.1; have h3 := hbd.1
              clear * - h1 h3 hdA hp3 hq3' ht3 hs1 hr3 hb11; omega
            have hc3_3 : c₃ = 3 := by
              have h2 := hcd.2.2.1; have h4 := hcd.1
              clear * - h2 h4 hdA hp3 hq3' ht3 hs1 hr3 hrc_eq hc11; omega
            have hrep1 : ∀ n : ℕ, (Multiset.replicate n 1).lcm = 1 := fun n => by
              induction n with
              | zero => simp
              | succ n ih => rw [Multiset.replicate_succ, Multiset.lcm_cons, ih]; norm_num
            have hal : a.lcm = 3 := by
              rw [ha_eq, hp3, hq3', ht3, Multiset.lcm_cons, Multiset.lcm_cons, Multiset.lcm_cons,
                hrep1]; norm_num
            have hbl : b'.lcm = 3 := by
              have hb_eq' : b' = Multiset.replicate a₃ 3 + Multiset.replicate (rb - a₃) 2 +
                  Multiset.replicate b₁ 1 := hbd.2.1
              rw [hb_eq', hr3, ha3_3, hb11]; simp [Multiset.lcm_cons]
            have hcl : c'.lcm = 3 := by
              have hc_eq' : c' = Multiset.replicate c₃ 3 + Multiset.replicate (rc - c₃) 2 +
                  Multiset.replicate c₁ 1 := hcd.2.1
              rw [hc_eq', ← hrc_eq, hr3, hc3_3, hc11]; simp [Multiset.lcm_cons]
            rw [hal, hbl, hcl] at hlcm'
            norm_num at hlcm'
          exact h2r1_h1_s3_pillar123_co_empty (M := rb) hp2 hpq hq3 hqt hs1 ha_eq hdA hrb3'
            ha3_2 hbd.1 hc3_2 (hrc_eq ▸ hcd.1) hb1 hc1 hbd.2.1 (hrc_eq ▸ hcd.2.1) hbd.2.2.1
            (hrc_eq ▸ hcd.2.2.1) (by clear * - heul_f hrc_eq; omega) h3A' hne_euc
        · exact h2r1_h1_s3_pillar123_k0_co hp2 hpq hq3 hqt hs1 ha_eq hdA hrb3'
            (by clear * - hle_r hrc_eq; omega)
            ha3_2 hbd.1 hc3_2 hcd.1 hs_le hb1 hc1 hbd.2.1 hcd.2.1 hbd.2.2.1 hcd.2.2.1
            heul_f h3A'
  by_cases hle : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card
  · exact hmain b c hb hc heuler hbr3 hle h1b h1c hb_le3 hc_le3 hb_ge2_3 hc_ge2_3 hlcm
  · exact realizable_swap_bc (hmain c b hc hb (by clear * - heuler; omega) hcr3
      (by clear * - hle; omega) h1c h1b hc_le3 hb_le3
      hc_ge2_3 hb_ge2_3 (by ring_nf at hlcm ⊢; exact hlcm))

private def h23_insertNatDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | hd :: tl => if x ≥ hd then x :: hd :: tl else hd :: h23_insertNatDesc x tl

private def h23_sortNatDesc : List ℕ → List ℕ
  | [] => []
  | x :: tl => h23_insertNatDesc x (h23_sortNatDesc tl)

private lemma h23_insertNatDesc_props (x : ℕ) (L : List ℕ) (hpw : List.Pairwise (· ≥ ·) L) :
    (h23_insertNatDesc x L).length = L.length + 1 ∧
    ((h23_insertNatDesc x L : Multiset ℕ) = x ::ₘ (L : Multiset ℕ)) ∧
    List.Pairwise (· ≥ ·) (h23_insertNatDesc x L) := by
  induction L with
  | nil => simp [h23_insertNatDesc]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    rcases ih htl with ⟨hlen, hms, hpw'⟩
    simp only [h23_insertNatDesc]
    split_ifs with h
    · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · exact le_trans (hhd z hzt) h
    · refine ⟨by simp [hlen], by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap], List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (h23_insertNatDesc x tl : Multiset ℕ) := Multiset.mem_coe.mpr hz
      rw [hms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma h23_sortNatDesc_props (L : List ℕ) :
    (h23_sortNatDesc L).length = L.length ∧
    ((h23_sortNatDesc L : Multiset ℕ) = (L : Multiset ℕ)) ∧
    List.Pairwise (· ≥ ·) (h23_sortNatDesc L) := by
  induction L with
  | nil => simp [h23_sortNatDesc]
  | cons x tl ih =>
    rcases ih with ⟨hlen, hms, hpw⟩
    rcases h23_insertNatDesc_props x (h23_sortNatDesc tl) hpw with ⟨h1, h2, h3⟩
    exact ⟨by simp [h23_sortNatDesc, h1, hlen], by simp [h23_sortNatDesc, h2, hms], h3⟩

private lemma h23_branch_to_desc {d : ℕ} {m : Multiset ℕ} (hm : Branch d m) :
    ∃ (L : List ℕ),
      L.length = (m.filter (2 ≤ ·)).card ∧ List.Pairwise (· ≥ ·) L ∧ (∀ x ∈ L, 2 ≤ x) ∧
      (L : Multiset ℕ) = m.filter (2 ≤ ·) ∧
      m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 ∧
      L.sum + m.count 1 = d ∧ m.card = L.length + m.count 1 := by
  rcases Quotient.exists_rep (m.filter (2 ≤ ·)) with ⟨raw, hraw⟩
  let L := h23_sortNatDesc raw
  rcases h23_sortNatDesc_props raw with ⟨hlen, hms, hpw⟩
  have hL_eq : (L : Multiset ℕ) = m.filter (2 ≤ ·) := by dsimp only [L]; rw [hms]; exact hraw
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx =>
    (Multiset.mem_filter.mp (by rw [← hL_eq]; exact Multiset.mem_coe.mpr hx)).2
  have hm_split : m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 := by
    rw [hL_eq]; apply Multiset.ext.mpr; intro k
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
  exact ⟨L, by have := congrArg Multiset.card hL_eq; simpa using this, hpw, hL_ge2, hL_eq, hm_split, hsum.symm, hcard⟩

private lemma h2_r1_h3_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro d _ a b c ha hb hc ha4 heuler har3 hbr3 hcr3 ha2le1 ⟨h1b, h1c⟩ hble3 hcle3 hb23 hc23 hlcm
  rcases h23_branch_to_desc ha with ⟨aL, haL_len, haL_pw, haL_ge2, _, ha_split, haL_sum, ha_card⟩
  rw [har3] at haL_len
  rcases aL with _ | ⟨t, _ | ⟨q, _ | ⟨p, _ | _⟩⟩⟩ <;> simp at haL_len
  have hqt : q ≤ t := (List.pairwise_cons.mp haL_pw).1 q (by simp)
  have hpq : p ≤ q := (List.pairwise_cons.mp (List.pairwise_cons.mp haL_pw).2).1 p (by simp)
  have hp2 : 2 ≤ p := haL_ge2 p (by simp)
  set s := a.count 1
  have ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 := by
    rw [ha_split]; simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, Multiset.zero_add]
    rw [Multiset.cons_swap t q, Multiset.cons_swap t p, Multiset.cons_swap q p]
  have hdA : p + q + t + s = d := by
    simp only [List.sum_cons, List.sum_nil, add_zero] at haL_sum; clear * - haL_sum; omega
  have hs1 : 1 ≤ s := by
    simp only [List.length_cons, List.length_nil] at ha_card; clear * - ha_card ha4; omega
  have hq3 : 3 ≤ q := by
    by_contra hlt; have hq2 : q = 2 := by clear * - hp2 hpq hlt; omega
    have hp2e : p = 2 := by clear * - hp2 hpq hq2; omega
    have hcnt2 : 2 ≤ a.count 2 := by
      rw [ha_eq, hp2e, hq2, Multiset.count_cons_self, Multiset.count_cons_self]; omega
    clear * - hcnt2 ha2le1; omega
  exact h2r1_h1_s3_pillar123 ha hb hc heuler hp2 hpq hq3 hqt hs1 ha_eq hdA hbr3 hcr3
    h1b h1c hble3 hcle3 hb23 hc23 hlcm

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3.h2_r1_h3_main
