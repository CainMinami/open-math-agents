import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

-- Exit A OA-0 low regime with 3 <= maxOpDF (Family I)
-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3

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



private def attS (att : List (ℕ × ℕ)) : ℕ := (att.map Prod.snd).sum

private def attB (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.2 + 1)).sum

private def attB1 (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.1 - 1 - p.2)).sum

private def attDF (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.1 - p.2)).sum

private def attC (att : List (ℕ × ℕ)) : Multiset ℕ := (att.map Prod.fst : Multiset ℕ)

private def attValid (att : List (ℕ × ℕ)) : Prop := ∀ p ∈ att, 1 ≤ p.2 ∧ p.2 ≤ p.1 - 1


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

/-- Universal applicator for arbitrarily nested `S5Op` trees on any `HasFacesState`,
    proved by strong induction on `s5OpNodes` using ONLY leaf additions, digons,
    `facesState_partial_attach_C`, and `facesState_trim_last_W`/`_C`. -/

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

/-- Apply a list of `(S5Op, Fin 3)` white ops onto `i₀` across arbitrary faces! -/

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

/-- Symmetric applicator for a list of `(S5Op, Fin 3)` black ops onto `j₀` across arbitrary faces! -/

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

/-! ##### Section 5.2: Stage 1 (`b_cur`-Based `attach_first`) & Branch 4 (`looped_12_pair`) -/


private lemma list_head_rel_of_pairwise {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) (hne : L ≠ []) {z : α} (hz : z ∈ L) :
    z = L.head hne ∨ r (L.head hne) z := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    rcases List.mem_cons.mp hz with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr ((List.pairwise_cons.mp hpw).1 z htl)

/-- Lexicographic order for Stage 1: descending by `deg`, tie-breaking ascending by `attDF`. -/

private def s5LexStage1 (a b : ℕ × List (ℕ × ℕ)) : Prop :=
  a.1 > b.1 ∨ (a.1 = b.1 ∧ attDF a.2 ≤ attDF b.2)

/-- Insert `(deg, att)` into a list sorted descending by `deg`, tie-breaking ascending by `attDF`. -/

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

/-- Stage 1 (`b_cur`-based `attach_first`): drains `co` against `sr` by attaching `y = co.head`
    onto the current min-`dF` maximum `b_cur[0] ≥ 4` and re-sorting lexicographically. Preserves
    both the sharp op-size invariant and the monotonic Monster-3 `deg = 2` `dF` invariant. -/

private lemma s5_attach_first_op_size {M c₁ Y_top c_in_sum b₁_fin sr_fin : ℕ}
    {b_fin : List (ℕ × List (ℕ × ℕ))}
    (hM3 : 3 ≤ M) (hc1 : 1 ≤ c₁) (hf_len : b_fin.length = M)
    (hf_all : ∀ it ∈ b_fin, 2 ≤ it.1 ∧ attValid it.2)
    (hcin : M * Y_top ≤ c_in_sum)
    (hf_s1 : (b_fin.map Prod.fst).sum = (2 * M + 1) + sr_fin + c₁)
    (hf_s2 : (b_fin.map Prod.fst).sum + b₁_fin = c_in_sum + c₁)
    (hf_att : ∀ it ∈ b_fin, ∀ p ∈ it.2,
      p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr_fin = 0 ∨
        ((∀ z ∈ b_fin, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_fin, z.1 ≤ 3)))) :
    ∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 ≤ b₁_fin + c₁ + 1 := by
  intro it hit p hp
  have hpv := (hf_all it hit).2 p hp
  rcases hf_att it hit p hp with ⟨hpY, h1 | hsr0 | ⟨hdom, ⟨z3, hz3_in, hz3_le⟩⟩⟩
  · clear * - hpv h1 hc1; omega
  · by_cases hp2 : p.1 ≤ 2
    · clear * - hpv hp2 hc1; omega
    · have hMy : M * p.1 ≤ c_in_sum := le_trans (Nat.mul_le_mul_left M hpY) hcin
      have hp1 : 3 ≤ p.1 := by omega
      have h3m : 3 * (p.1 - 2) ≤ M * (p.1 - 2) := Nat.mul_le_mul_right _ hM3
      have hmeq : M * (p.1 - 2) + 2 * M = M * p.1 := by
        rw [Nat.mul_comm 2 M, ← Nat.mul_add]; congr 1; omega
      clear * - h3m hmeq hMy hf_s1 hf_s2 hsr0 hc1 hp1 hpv; omega
  · by_cases hdiff : p.1 - p.2 ≤ 2
    · clear * - hdiff hc1; omega
    · have hsum_le : (b_fin.map Prod.fst).sum ≤ (M - 1) * (p.2 + 3) + 3 := by
        have haux : ∀ (L : List (ℕ × List (ℕ × ℕ))) (B : ℕ),
            (∀ z ∈ L, z.1 ≤ B) → (∃ z ∈ L, z.1 ≤ 3) → 3 ≤ B →
            (L.map Prod.fst).sum ≤ (L.length - 1) * B + 3 := by
          intro L B hB ⟨w, hw, hw3⟩ h3B
          rcases List.append_of_mem hw with ⟨l1, l2, rfl⟩
          have hbd : ∀ l : List (ℕ × List (ℕ × ℕ)), (∀ z ∈ l, z.1 ≤ B) →
              (l.map Prod.fst).sum ≤ l.length * B := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a r ihr =>
              intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons]
              have := ha a (by simp); have := ihr (fun z hz => ha z (by simp [hz]))
              nlinarith only [this, ‹a.1 ≤ B›]
          have h1 := hbd l1 (fun z hz => hB z (by simp [hz]))
          have h2 := hbd l2 (fun z hz => hB z (by simp [hz]))
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
            List.length_append, List.length_cons]
          have hsub : l1.length + (l2.length + 1) - 1 = l1.length + l2.length := by omega
          rw [hsub]
          nlinarith only [h1, h2, hw3, h3B]
        have h1 := haux b_fin (p.2 + 3) hdom ⟨z3, hz3_in, hz3_le⟩ (by omega)
        simpa [hf_len] using h1
      have hMy : M * p.1 ≤ c_in_sum := le_trans (Nat.mul_le_mul_left M hpY) hcin
      have hp1_eq : p.1 = p.2 + 3 + (p.1 - p.2 - 3) := by omega
      have hq_eq : p.1 - p.2 = (p.1 - p.2 - 3) + 3 := by omega
      have hM_eq : M = (M - 1) + 1 := by omega
      have h3_le_M : 3 * (p.1 - p.2 - 3) ≤ M * (p.1 - p.2 - 3) := Nat.mul_le_mul_right _ hM3
      nlinarith only [hMy, hsum_le, hf_s2, hM3, hc1, hpv.1, hp1_eq, hq_eq, hM_eq, h3_le_M]


/-! ##### Section 5.2b: Unified `S5Item` Accounting, Sorting/Pop Helpers, and Branch 4 -/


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


private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij


private lemma list_sum_sub2_items (L : List S5Item) (h2 : ∀ it ∈ L, 2 ≤ it.deg) :
    (L.map (fun it => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
    have hu := h2 u (by simp); have hr := ih (fun z hz => h2 z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega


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

/-- Apply placed white `S5Op`s on all `nb` vertices of a `HasFacesState`. -/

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

/-- Apply placed black `S5Op`s on vertices `0 .. k - 1` of a `HasFacesState`. -/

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

/-- Apply placed black `S5Op`s on all `nc` vertices of a `HasFacesState`. -/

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

/-- Explicit adjacency predicate guaranteed by `thetaWB_facesState` on `Theta_WB(l₁, l₂, l₃)`. -/

private def s5ThetaAdj (l₁ l₂ l₃ M : ℕ) (i j : Fin M) : Prop :=
  (1 ≤ i.val ∧ i = j) ∨
  ((l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1) ∧ i.val = 0 ∧ j.val = 0) ∨
  (2 ≤ l₁ ∧ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = l₁ - 1 ∧ j.val = 0))) ∨
  (2 ≤ l₂ ∧ ((i.val = 0 ∧ j.val = l₁) ∨ (i.val = l₁ + l₂ - 2 ∧ j.val = 0))) ∨
  (2 ≤ l₃ ∧ ((i.val = 0 ∧ j.val = l₁ + l₂ - 1) ∨ (i.val = M - 1 ∧ j.val = 0))) ∨
  (∃ m, m + 1 < l₁ - 1 ∧ i.val = 1 + m ∧ j.val = 1 + m + 1) ∨
  (∃ m, m + 1 < l₂ - 1 ∧ i.val = l₁ + m ∧ j.val = l₁ + m + 1) ∨
  (∃ m, m + 1 < l₃ - 1 ∧ i.val = l₁ + l₂ - 1 + m ∧ j.val = l₁ + l₂ - 1 + m + 1)

/-- Exact face-touching predicate of `Theta_WB(l₁, l₂, l₃)`. -/

private def s5ThetaTouch (l₁ l₂ : ℕ) {M : ℕ} (i : Fin M) (t : Fin 3) : Prop :=
  i.val = 0 ∨
    (i.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
    (l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
    (l₁ + l₂ - 1 ≤ i.val ∧ (t.val = 2 ∨ t.val = 0))

/-- Helper: sum of per-face `s5OpDF` across `t : Fin 3` equals `s5OpsDF`. -/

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

/-- Universal `Theta_WB(l₁, l₂, l₃)` finisher combining:
    1. `thetaWB_facesState` + `facesState_add_digons_mat` (arbitrary `dg` supported on `s5ThetaAdj`),
    2. `facesState_apply_s5W_all` + `facesState_apply_s5C_all` (arbitrary face-placed `S5Op`s),
    3. `thetaWB_hall3_collapse` (exact Hall-3 `s = 0` forest/outer-`co` completion). -/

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

/-- Greedy prefix allocation `u[i] ≤ L[i]` with `u.sum = min rem L.sum` (spends on earlier/larger
    indices first, zeroing `u[i]` past the cutoff). -/

private lemma s5_nodup_fin_equiv {n : ℕ} (P : List (Fin n)) (hlen : P.length = n) (hnd : P.Nodup) :
    ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, σ i = P[i.val]'(by omega) := by
  let f : Fin n → Fin n := fun i => P[i.val]'(by omega)
  have hinj : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun _ => rfl⟩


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

/-- Pad `(O1, O2, O3)` with slices of `Z` to lengths `(l₁ - 1, l₂ - 1, l₃ - 1)` and build `σ`. -/

private lemma s5_list_move_head {α : Type*} [DecidableEq α] (P : List α) (a : α) (ha : a ∈ P) :
    ∃ Q : List α, Q.Perm P ∧ Q.length = P.length ∧ ∃ R, Q = a :: R := by
  rcases List.append_of_mem ha with ⟨l1, l2, rfl⟩
  refine ⟨a :: (l1 ++ l2), ?_, by simp; omega, l1 ++ l2, rfl⟩
  exact List.perm_middle.symm

/-- Move an element `b ∈ P` to the last position of `P` preserving permutation and length. -/

private lemma s5_list_move_last {α : Type*} [DecidableEq α] (P : List α) (b : α) (hb : b ∈ P) :
    ∃ Q : List α, Q.Perm P ∧ Q.length = P.length ∧ ∃ R, Q = R ++ [b] := by
  rcases List.append_of_mem hb with ⟨l1, l2, rfl⟩
  refine ⟨(l1 ++ l2) ++ [b], ?_, by simp, l1 ++ l2, rfl⟩
  have h1 : (l1 ++ b :: l2).Perm (b :: (l1 ++ l2)) := List.perm_middle
  have h2 : ((l1 ++ l2) ++ [b]).Perm (b :: (l1 ++ l2)) := by
    simpa using List.perm_append_singleton b (l1 ++ l2)
  exact h2.trans h1.symm

/-- Reorder any `Nodup` list `P` to place `js` at index `0` (if `js ∈ P`) and `je` at the last
    index (if `je ∈ P`), whenever `js ≠ je` (or at most one is active). -/

private lemma s5_list_place_ends {α : Type*} [DecidableEq α] (P : List α) (hnd : P.Nodup)
    (js je : α) (hds : Bool) (hde : Bool) (hne : hds = true → hde = true → js ≠ je) :
    ∃ Q : List α, Q.Perm P ∧ Q.length = P.length ∧
      (hds = true → js ∈ P → ∀ h : 0 < Q.length, Q[0]'h = js) ∧
      (hde = true → je ∈ P → ∀ h : 0 < Q.length, Q[Q.length - 1]'(by omega) = je) := by
  by_cases h1 : hds = true ∧ js ∈ P
  · rcases h1 with ⟨hs_t, hjs_in⟩
    rcases s5_list_move_head P js hjs_in with ⟨Q1, hQ1p, hQ1l, R, rfl⟩
    have hnd1 : (js :: R).Nodup := hQ1p.nodup_iff.mpr hnd
    by_cases h2 : hde = true ∧ je ∈ P
    · rcases h2 with ⟨he_t, hje_in⟩
      have hne_s : js ≠ je := hne hs_t he_t
      have hje_R : je ∈ R := by
        have hmem : je ∈ js :: R := hQ1p.mem_iff.mpr hje_in
        rcases List.mem_cons.mp hmem with rfl | hR
        · exact (hne_s rfl).elim
        · exact hR
      rcases s5_list_move_last R je hje_R with ⟨R', hR'p, hR'l, R0, rfl⟩
      refine ⟨js :: (R0 ++ [je]), (hR'p.cons js).trans hQ1p, by simp at hQ1l hR'l ⊢; omega,
        fun _ _ _ => rfl, fun _ _ hpos => ?_⟩
      have heq : js :: (R0 ++ [je]) = (js :: R0) ++ [je] := rfl
      simp only [heq, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      simp [List.getElem_append_right]
    · refine ⟨js :: R, hQ1p, hQ1l, fun _ _ _ => rfl, fun he hje => (h2 ⟨he, hje⟩).elim⟩
  · by_cases h2 : hde = true ∧ je ∈ P
    · rcases h2 with ⟨he_t, hje_in⟩
      rcases s5_list_move_last P je hje_in with ⟨Q1, hQ1p, hQ1l, R0, rfl⟩
      refine ⟨R0 ++ [je], hQ1p, hQ1l, fun hs hjs => (h1 ⟨hs, hjs⟩).elim, fun _ _ _ => ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      simp [List.getElem_append_right]
    · exact ⟨P, List.Perm.refl _, rfl, fun hs hjs => (h1 ⟨hs, hjs⟩).elim,
        fun he hje => (h2 ⟨he, hje⟩).elim⟩

/-- General diagonal + hub + unpinned path-end digon matrix on `Fin M`: places `d_00` on `(0, 0)`,
    `d_start` on `(0, ks)` (`1 ≤ ks`), `d_end` on `(ke, 0)` (`1 ≤ ke`), and `d_fn` on `(i, i)`. -/

private def s5GenDgMat {M : ℕ} (d_00 d_start d_end : ℕ) (ks ke : Fin M)
    (d_fn : Fin (M - 1) → ℕ) (i j : Fin M) : ℕ :=
  if i.val = 0 ∧ j.val = 0 then d_00
  else if i.val = 0 ∧ j = ks then d_start
  else if i = ke ∧ j.val = 0 then d_end
  else if h : 1 ≤ i.val ∧ i = j then d_fn ⟨i.val - 1, by omega⟩
  else 0


private lemma s5GenDgMat_row {M : ℕ} (d_00 d_start d_end : ℕ) {ks ke : Fin M}
    (hks : 1 ≤ ks.val) (hke : 1 ≤ ke.val) (d_fn : Fin (M - 1) → ℕ) (i : Fin M) :
    (∑ j : Fin M, s5GenDgMat d_00 d_start d_end ks ke d_fn i j) =
      if _ : i.val = 0 then d_00 + d_start
      else (if i = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩ := by
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte]
    have h0_ne_ks : (⟨0, by omega⟩ : Fin M) ≠ ks := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun j => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
    have hks_mem : ks ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin M) :=
      Finset.mem_erase.mpr ⟨h0_ne_ks.symm, Finset.mem_univ ks⟩
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin M))
      (fun j => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) hks_mem
    have hrest : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin M)).erase ks,
        s5GenDgMat d_00 d_start d_end ks ke d_fn i j = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have hj1 := (Finset.mem_erase.mp hj).1
        have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjv : j.val ≠ 0 := fun h => hj2 (Fin.ext h)
        simp [s5GenDgMat, hi0, hjv, hj1])
    have hv0 : s5GenDgMat d_00 d_start d_end ks ke d_fn i ⟨0, by omega⟩ = d_00 := by
      simp [s5GenDgMat, hi0]
    have hvks : s5GenDgMat d_00 d_start d_end ks ke d_fn i ks = d_start := by
      simp [s5GenDgMat, hi0, show ks.val ≠ 0 by omega]
    rw [← hsum1, ← hsum2, hrest, hv0, hvks, add_zero]
  · simp only [hi0, ↓reduceDIte]
    have h0_ne_i : (⟨0, by omega⟩ : Fin M) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun j => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
    have hi_mem : i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin M) :=
      Finset.mem_erase.mpr ⟨h0_ne_i.symm, Finset.mem_univ i⟩
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin M))
      (fun j => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) hi_mem
    have hrest : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin M)).erase i,
        s5GenDgMat d_00 d_start d_end ks ke d_fn i j = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have hj1 := (Finset.mem_erase.mp hj).1
        have hj2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjv : j.val ≠ 0 := fun h => hj2 (Fin.ext h)
        simp [s5GenDgMat, hi0, hjv, Ne.symm hj1])
    have hv0 : s5GenDgMat d_00 d_start d_end ks ke d_fn i ⟨0, by omega⟩ =
        if i = ke then d_end else 0 := by
      simp [s5GenDgMat, hi0, show i ≠ ⟨0, by omega⟩ from h0_ne_i.symm]
    have hvi : s5GenDgMat d_00 d_start d_end ks ke d_fn i i = d_fn ⟨i.val - 1, by omega⟩ := by
      simp [s5GenDgMat, hi0, show 1 ≤ i.val by omega]
    rw [← hsum1, ← hsum2, hrest, hv0, hvi, add_zero]


private lemma s5GenDgMat_col {M : ℕ} (d_00 d_start d_end : ℕ) {ks ke : Fin M}
    (hks : 1 ≤ ks.val) (hke : 1 ≤ ke.val) (d_fn : Fin (M - 1) → ℕ) (j : Fin M) :
    (∑ i : Fin M, s5GenDgMat d_00 d_start d_end ks ke d_fn i j) =
      if _ : j.val = 0 then d_00 + d_end
      else (if j = ks then d_start else 0) + d_fn ⟨j.val - 1, by omega⟩ := by
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceDIte]
    have h0_ne_ke : (⟨0, by omega⟩ : Fin M) ≠ ke := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun i => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
    have hke_mem : ke ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin M) :=
      Finset.mem_erase.mpr ⟨h0_ne_ke.symm, Finset.mem_univ ke⟩
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin M))
      (fun i => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) hke_mem
    have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin M)).erase ke,
        s5GenDgMat d_00 d_start d_end ks ke d_fn i j = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        have hi1 := (Finset.mem_erase.mp hi).1
        have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hiv : i.val ≠ 0 := fun h => hi2 (Fin.ext h)
        have hne_ij : i ≠ j := fun h => hiv (h ▸ hj0)
        simp [s5GenDgMat, hj0, hiv, hi1, hne_ij])
    have hv0 : s5GenDgMat d_00 d_start d_end ks ke d_fn ⟨0, by omega⟩ j = d_00 := by
      simp [s5GenDgMat, hj0]
    have hvke : s5GenDgMat d_00 d_start d_end ks ke d_fn ke j = d_end := by
      simp [s5GenDgMat, hj0, show ke.val ≠ 0 by omega]
    rw [← hsum1, ← hsum2, hrest, hv0, hvke, add_zero]
  · simp only [hj0, ↓reduceDIte]
    have h0_ne_j : (⟨0, by omega⟩ : Fin M) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
    have hsum1 := Finset.add_sum_erase Finset.univ
      (fun i => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) (Finset.mem_univ (⟨0, by omega⟩ : Fin M))
    have hj_mem : j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin M) :=
      Finset.mem_erase.mpr ⟨h0_ne_j.symm, Finset.mem_univ j⟩
    have hsum2 := Finset.add_sum_erase (Finset.univ.erase (⟨0, by omega⟩ : Fin M))
      (fun i => s5GenDgMat d_00 d_start d_end ks ke d_fn i j) hj_mem
    have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin M)).erase j,
        s5GenDgMat d_00 d_start d_end ks ke d_fn i j = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        have hi1 := (Finset.mem_erase.mp hi).1
        have hi2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hiv : i.val ≠ 0 := fun h => hi2 (Fin.ext h)
        simp [s5GenDgMat, hj0, hiv, hi1])
    have hv0 : s5GenDgMat d_00 d_start d_end ks ke d_fn ⟨0, by omega⟩ j =
        if j = ks then d_start else 0 := by
      simp [s5GenDgMat, hj0]
    have hvj : s5GenDgMat d_00 d_start d_end ks ke d_fn j j = d_fn ⟨j.val - 1, by omega⟩ := by
      simp [s5GenDgMat, hj0, show 1 ≤ j.val by omega]
    rw [← hsum1, ← hsum2, hrest, hv0, hvj, add_zero]


private lemma s5GenDgMat_tot {M : ℕ} (hM2 : 2 ≤ M) (d_00 d_start d_end : ℕ) {ks ke : Fin M}
    (hks : 1 ≤ ks.val) (hke : 1 ≤ ke.val) (d_fn : Fin (M - 1) → ℕ) :
    (∑ i : Fin M, ∑ j : Fin M, s5GenDgMat d_00 d_start d_end ks ke d_fn i j) =
      d_00 + d_start + d_end + ∑ u : Fin (M - 1), d_fn u := by
  simp_rw [s5GenDgMat_row d_00 d_start d_end hks hke d_fn]
  have hM1 : M = (M - 1) + 1 := by omega
  have h1 : (∑ i : Fin M,
      if h0 : i.val = 0 then d_00 + d_start
      else (if i = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩) =
      (d_00 + d_start) + ∑ u : Fin (M - 1),
        ((if (⟨u.val + 1, by omega⟩ : Fin M) = ke then d_end else 0) + d_fn u) := by
    have hs := Fin.sum_univ_succ (fun i : Fin ((M - 1) + 1) =>
      if h0 : i.val = 0 then d_00 + d_start
      else (if (⟨i.val, by omega⟩ : Fin M) = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩)
    have hl : (∑ i : Fin M,
        if h0 : i.val = 0 then d_00 + d_start
        else (if i = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩) =
        ∑ i : Fin ((M - 1) + 1),
        if h0 : i.val = 0 then d_00 + d_start
        else (if (⟨i.val, by omega⟩ : Fin M) = ke then d_end else 0) + d_fn ⟨i.val - 1, by omega⟩ :=
      Fintype.sum_equiv (finCongr hM1) _ _ (fun _ => rfl)
    rw [hl, hs]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [h1, Finset.sum_add_distrib]
  have hke_sum : (∑ u : Fin (M - 1),
      if (⟨u.val + 1, by omega⟩ : Fin M) = ke then d_end else 0) = d_end := by
    have hke_u : (⟨ke.val - 1, by omega⟩ : Fin (M - 1)) ∈ (Finset.univ : Finset (Fin (M - 1))) :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨ke.val - 1, by omega⟩]
    · have : (⟨ke.val - 1 + 1, by omega⟩ : Fin M) = ke := Fin.ext (by simp; omega)
      simp [this]
    · intro u _ hne
      have : (⟨u.val + 1, by omega⟩ : Fin M) ≠ ke := fun h =>
        hne (Fin.ext (by have := congrArg Fin.val h; simp at this ⊢; omega))
      simp [this]
    · intro h; exact (h hke_u).elim
  rw [hke_sum]; omega

/-- For any descending list `L` and `a + b = L.length - 1`, the tail sums satisfy
    `(L.drop a).sum + (L.drop b).sum ≤ L.sum + L[max a b]`. -/

private lemma s5_hub_perm_sum {n : ℕ} (L : List ℕ) (hL : L.length = n) (σ : Fin n ≃ Fin n) :
    (∑ u : Fin n, L[(σ u).val]'(by omega)) = L.sum := by
  calc (∑ u : Fin n, L[(σ u).val]'(by omega))
      = ∑ u : Fin n, L[u.val]'(by omega) :=
          Fintype.sum_equiv σ _ (fun u => L[u.val]'(by omega)) (fun _ => rfl)
    _ = L.sum := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [hL]); intro i hi _; simp


private lemma s5_hub_sum_0_tail {M : ℕ} (hM2 : 2 ≤ M) (v0 : ℕ) (L : List ℕ) (hL : L.length = M - 1)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) :
    (∑ i : Fin M, if hi : i.val = 0 then v0 else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)) =
      v0 + L.sum := by
  have hM1 : M = (M - 1) + 1 := by clear * - hM2; omega
  have h1 := Fintype.sum_equiv (finCongr hM1)
    (fun i : Fin M => if hi : i.val = 0 then v0 else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega))
    (fun i : Fin ((M - 1) + 1) =>
      if hi : i.val = 0 then v0 else L[(σ ⟨i.val - 1, by omega⟩).val]'(by omega))
    (fun _ => rfl)
  rw [h1, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  rw [s5_hub_perm_sum L hL σ]


private lemma s5_hub_slice_sum {M a k : ℕ} (hM3 : 3 ≤ M) (ha1 : 1 ≤ a) (hak : a + k ≤ M)
    (eb0 ec0 : ℕ) (eb_int ec_int : List ℕ) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (σ : Fin (M - 1) ≃ Fin (M - 1)) (Q : List (Fin (M - 1))) (hQl : Q.length = k)
    (hQσ : ∀ r (hr : r < k), σ ⟨a - 1 + r, by omega⟩ = Q[r]'(by omega)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
        if hi : i.val = 0 then eb0 else eb_int[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin M => a ≤ j.val ∧ j.val < a + k),
        if hj : j.val = 0 then ec0 else ec_int[(σ ⟨j.val - 1, by omega⟩).val]'(by omega)) =
    (Q.map (fun u => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))).sum := by
  rw [← Finset.sum_add_distrib]
  have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
      ((if hi : i.val = 0 then eb0 else eb_int[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)) +
       (if hi : i.val = 0 then ec0 else ec_int[(σ ⟨i.val - 1, by omega⟩).val]'(by omega)))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k),
        (fun u : Fin (M - 1) => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))
          (σ ⟨i.val - 1, by omega⟩) :=
    Finset.sum_congr rfl (fun i hi => by
      have hia : a ≤ i.val := (Finset.mem_filter.mp hi).2.1
      have hi0 : i.val ≠ 0 := by omega
      simp [hi0])
  rw [hcongr]
  exact s5_filter_slice_sum (by clear * - hM3; omega) ha1 hak Q σ hQl hQσ
    (fun u : Fin (M - 1) => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))


private lemma s5_originA1_hub_apply_theta_aux {d M p q t sr b₁ c₁ l₁ l₂ l₃ m0 m1 m2 : ℕ}
    (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃) (hM_eq : M = l₁ + l₂ + l₃ - 2)
    (b_cur c_in : List S5Item) (b_fn c_fn : Fin M → S5Item)
    (hb_val : ∀ i, (b_fn i).valid true) (hc_val : ∀ j, (c_fn j).valid false)
    (dg : Fin M → Fin M → ℕ) (hdg_adj : ∀ i j, 0 < dg i j → s5ThetaAdj l₁ l₂ l₃ M i j)
    (eb ec : Fin M → ℕ)
    (hbw_eq : ∀ i : Fin M, (if i.val = 0 then 3 else 2) + (∑ j, dg i j) + eb i = (b_fn i).deg)
    (hbc_eq : ∀ j : Fin M, (if j.val = 0 then 3 else 2) + (∑ i, dg i j) + ec j = (c_fn j).deg)
    (wOps cOps : Fin M → List (S5Op × Fin 3))
    (hw_ops : ∀ i, (wOps i).map Prod.fst = (b_fn i).ops)
    (hc_ops : ∀ j, (cOps j).map Prod.fst = (c_fn j).ops)
    (hw_t : ∀ i, ∀ op ∈ wOps i, s5ThetaTouch l₁ l₂ i op.2)
    (hc_t : ∀ j, ∀ op ∈ cOps j, s5ThetaTouch l₁ l₂ j op.2)
    (hF0 : (l₁ + l₃ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : (l₁ + l₂ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : (l₂ + l₃ - 1) +
      (∑ i : Fin M, ((wOps i).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ j : Fin M, ((cOps j).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (hE_eq : m0 + m1 + m2 = b₁ + c₁)
    (hdg_tot : (∑ i : Fin M, ∑ j : Fin M, dg i j) = sr)
    (hsum_eb : (∑ i : Fin M, eb i) = c₁)
    (hsum_ec : (∑ j : Fin M, ec j) = b₁)
    (hW1' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤ m0 + m1)
    (hW2' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤ m1 + m2)
    (hW3' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤ m2 + m0)
    (hre_b_ds : (∑ i : Fin M, (b_fn i).ds) = s5ItemsDS b_cur)
    (hre_c_ds : (∑ j : Fin M, (c_fn j).ds) = s5ItemsDS c_in)
    (hre_b_wms : (List.ofFn (fun i : Fin M => (b_fn i).deg + (b_fn i).dbw) : Multiset ℕ) = s5ItemsWMs b_cur)
    (hre_c_cms : (List.ofFn (fun j : Fin M => (c_fn j).deg + (c_fn j).dbc) : Multiset ℕ) = s5ItemsCMs c_in)
    (hre_b_bext : (∑ i : Fin M, (b_fn i).bExt) = s5ItemsBExt b_cur)
    (hre_c_bext : (∑ j : Fin M, (c_fn j).bExt) = s5ItemsBExt c_in)
    (hre_b_cext : (∑ i : Fin M, (b_fn i).cExt) = s5ItemsCExt b_cur)
    (hre_c_cext : (∑ j : Fin M, (c_fn j).cExt) = s5ItemsCExt c_in)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hres := s5_thetaWB_finish (d := d) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (M := M)
    (p := p) (q := q) (t := t) (m0 := m0) (m1 := m1) (m2 := m2) (c1 := c₁)
    (C0 := 0) (C1 := 0) (C2 := 0)
    hl1 hl2 hl3 hM_eq b_fn c_fn hb_val hc_val dg hdg_adj eb ec hbw_eq hbc_eq
    wOps cOps hw_ops hc_ops hw_t hc_t
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    hF0 hF1 hF2
    (by simpa using hsum_eb)
    (by simp only [Multiset.sum_zero, Nat.sub_zero, hsum_ec]; clear * - hE_eq; omega)
    (by simp only [Multiset.card_zero, add_zero]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    (by simp only [Multiset.card_zero, add_zero]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    (by simp only [Multiset.card_zero, add_zero]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    (by simp only [Multiset.sum_zero, Nat.sub_zero]; clear * - hW1'; omega)
    (by simp only [Multiset.sum_zero, Nat.sub_zero]; clear * - hW2'; omega)
    (by simp only [Multiset.sum_zero, Nat.sub_zero]; clear * - hW3'; omega)
    (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero]; exact hW1')
    (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero]; exact hW2')
    (by simp only [Multiset.sum_zero, Multiset.card_zero, Nat.sub_zero]; exact hW3')
    (by rw [hdg_tot, hre_b_ds, hre_c_ds]; clear * - hd; omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hdg_tot, hre_b_ds, hre_c_ds]
  · rw [hfy, hre_b_wms, hre_b_bext, hre_c_bext]
    simp only [Multiset.card_zero, Nat.sub_zero]
    have hb1_eq : m0 + m1 + m2 - c₁ = b₁ := by clear * - hE_eq; omega
    rw [hb1_eq]; abel
  · rw [hfz, hre_c_cms, hre_b_cext, hre_c_cext]
    simp only [add_zero]; abel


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

/-- Greedy 3-bin op placement into `(f_1, f_2, f_0)` (preferring `f_1` and `f_2` before spilling
    to `f_0`): succeeds whenever `ops.dF + 2 * (D_max - 1) ≤ cap1 + cap2 + cap0`. -/

private lemma s5_place_ops_3 (ops : List S5Op) {f1 f2 f0 : Fin 3}
    (h12 : f1 ≠ f2) (h10 : f1 ≠ f0) (h20 : f2 ≠ f0)
    {D_max : ℕ} (hD1 : 1 ≤ D_max) (hbd : ∀ op ∈ ops, s5OpDF op ≤ D_max) :
    ∀ {cap1 cap2 cap0 : ℕ},
      (ops.map s5OpDF).sum + 2 * (D_max - 1) ≤ cap1 + cap2 + cap0 →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        (placed.map (fun p => if p.2 = f1 then s5OpDF p.1 else 0)).sum ≤ cap1 ∧
        (placed.map (fun p => if p.2 = f2 then s5OpDF p.1 else 0)).sum ≤ cap2 ∧
        (placed.map (fun p => if p.2 = f0 then s5OpDF p.1 else 0)).sum ≤ cap0 := by
  induction ops with
  | nil =>
    intro cap1 cap2 cap0 _
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | cons op r ih =>
    intro cap1 cap2 cap0 hcap
    have hop_le : s5OpDF op ≤ D_max := hbd op (by simp)
    have hr_bd : ∀ z ∈ r, s5OpDF z ≤ D_max := fun z hz => hbd z (by simp [hz])
    simp only [List.map_cons, List.sum_cons] at hcap
    by_cases h1 : s5OpDF op ≤ cap1
    · rcases ih hr_bd (cap1 := cap1 - s5OpDF op) (cap2 := cap2) (cap0 := cap0) (by omega) with
        ⟨pl, hmap, hc1, hc2, hc0⟩
      refine ⟨(op, f1) :: pl, by simp [hmap], ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, if_true]; omega
      · simp only [List.map_cons, List.sum_cons, if_neg h12, zero_add]; exact hc2
      · simp only [List.map_cons, List.sum_cons, if_neg h10, zero_add]; exact hc0
    · by_cases h2 : s5OpDF op ≤ cap2
      · rcases ih hr_bd (cap1 := cap1) (cap2 := cap2 - s5OpDF op) (cap0 := cap0) (by omega) with
          ⟨pl, hmap, hc1, hc2, hc0⟩
        refine ⟨(op, f2) :: pl, by simp [hmap], ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, if_neg h12.symm, zero_add]; exact hc1
        · simp only [List.map_cons, List.sum_cons, if_true]; omega
        · simp only [List.map_cons, List.sum_cons, if_neg h20, zero_add]; exact hc0
      · -- Both `cap1 < D_max` and `cap2 < D_max`, so all of `op :: r` fits in `cap0`!
        refine ⟨(op :: r).map (fun z => (z, f0)), by rw [List.map_map]; simp [Function.comp_def], ?_, ?_, ?_⟩
        · rw [List.map_map]
          have : ∀ L : List S5Op, (L.map (fun z => if f0 = f1 then s5OpDF z else 0)).sum = 0 := by
            intro L; induction L with | nil => simp | cons _ _ _ => simp [h10.symm]
          simpa [Function.comp_def] using (this (op :: r)).trans_le (Nat.zero_le _)
        · rw [List.map_map]
          have : ∀ L : List S5Op, (L.map (fun z => if f0 = f2 then s5OpDF z else 0)).sum = 0 := by
            intro L; induction L with | nil => simp | cons _ _ _ => simp [h20.symm]
          simpa [Function.comp_def] using (this (op :: r)).trans_le (Nat.zero_le _)
        · rw [List.map_map]; simp only [Function.comp_def, if_true]
          change s5OpDF op + (r.map s5OpDF).sum ≤ cap0; omega


private lemma s5e1_s5OpsValid_iff (side : Bool) (L : List S5Op) :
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


private lemma s5e1_list_swap_ms {α : Type*} (L : List α) (i j : ℕ)
    (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    (((L.set i (L[j]'hj)).set j (L[i]'hi) : List α) : Multiset α) = (L : Multiset α) := by
  have h1 : (L.set i (L[j]'hj)).set j (L[i]'hi) = L.swap i j := by
    apply List.ext_getElem (by simp)
    intro r hr1 hr2
    by_cases hri : r = i
    · subst hri
      rw [List.getElem_set_ne hne.symm, List.getElem_set_self, List.getElem_swap_left]
      simp [hj]
    · by_cases hrj : r = j
      · subst hrj
        rw [List.getElem_set_self, List.getElem_swap_right]
        simp [hi]
      · rw [List.getElem_set_ne (Ne.symm hrj), List.getElem_set_ne (Ne.symm hri),
          List.getElem_swap_of_ne hri hrj]
  rw [h1]; exact Multiset.coe_eq_coe.mpr (List.swap_perm L i j)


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


private lemma s5e1_map_deg_sum_cons (L : List S5Item) (hpos : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hpos).deg + (L.tail.map S5Item.deg).sum := by
  cases L with
  | nil => simp at hpos
  | cons a r => simp


private lemma s5_place_sigma_gen {M l₁ l₂ l₃ d_start d_end : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃)
    (hM_eq : M = l₁ + l₂ + l₃ - 2)
    (js je : Fin (M - 1)) (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (P1_0 P2_0 P3_0 : List (Fin (M - 1)))
    (hP1l : P1_0.length = l₁ - 1) (hP2l : P2_0.length = l₂ - 1) (hP3l : P3_0.length = l₃ - 1)
    (hP_ms : (P1_0 : Multiset (Fin (M - 1))) + (P2_0 : Multiset (Fin (M - 1))) +
      (P3_0 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1)))) :
    ∃ (σ : Fin (M - 1) ≃ Fin (M - 1)) (ks ke : Fin M) (P1 P2 P3 : List (Fin (M - 1)))
      (_ : P1.length = l₁ - 1) (_ : P2.length = l₂ - 1) (_ : P3.length = l₃ - 1),
      1 ≤ ks.val ∧ 1 ≤ ke.val ∧
      σ ⟨ks.val - 1, by omega⟩ = js ∧ σ ⟨ke.val - 1, by omega⟩ = je ∧
      P1.Perm P1_0 ∧ P2.Perm P2_0 ∧ P3.Perm P3_0 ∧
      (∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega)) ∧
      (∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega)) ∧
      (∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega)) ∧
      (0 < d_start → s5ThetaAdj l₁ l₂ l₃ M ⟨0, by omega⟩ ks) ∧
      (0 < d_end → s5ThetaAdj l₁ l₂ l₃ M ke ⟨0, by omega⟩) := by
  have hP0_perm : (P1_0 ++ P2_0 ++ P3_0).Perm (List.finRange (M - 1)) :=
    Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hP_ms)
  have hP0_nd : (P1_0 ++ P2_0 ++ P3_0).Nodup := hP0_perm.nodup_iff.mpr (List.nodup_finRange _)
  have hnd1 : P1_0.Nodup := (List.nodup_append.mp (List.nodup_append.mp hP0_nd).1).1
  have hnd2 : P2_0.Nodup := (List.nodup_append.mp (List.nodup_append.mp hP0_nd).1).2.1
  have hnd3 : P3_0.Nodup := (List.nodup_append.mp hP0_nd).2.1
  have hne_b : decide (0 < d_start) = true → decide (0 < d_end) = true → js ≠ je := fun hs he =>
    hjs_ne (of_decide_eq_true hs) (of_decide_eq_true he)
  rcases s5_list_place_ends P1_0 hnd1 js je (decide (0 < d_start)) (decide (0 < d_end)) hne_b with
    ⟨P1, hP1p, hP1len, hP1_s, hP1_e⟩
  rcases s5_list_place_ends P2_0 hnd2 js je (decide (0 < d_start)) (decide (0 < d_end)) hne_b with
    ⟨P2, hP2p, hP2len, hP2_s, hP2_e⟩
  rcases s5_list_place_ends P3_0 hnd3 js je (decide (0 < d_start)) (decide (0 < d_end)) hne_b with
    ⟨P3, hP3p, hP3len, hP3_s, hP3_e⟩
  have hP1len' : P1.length = l₁ - 1 := hP1len.trans hP1l
  have hP2len' : P2.length = l₂ - 1 := hP2len.trans hP2l
  have hP3len' : P3.length = l₃ - 1 := hP3len.trans hP3l
  let P := P1 ++ P2 ++ P3
  have hP_perm : P.Perm (List.finRange (M - 1)) :=
    ((hP1p.append hP2p).append hP3p).trans hP0_perm
  have hP_len : P.length = M - 1 := by rw [hP_perm.length_eq, List.length_finRange]
  have hP_nd : P.Nodup := hP_perm.nodup_iff.mpr (List.nodup_finRange _)
  rcases s5_nodup_fin_equiv P hP_len hP_nd with ⟨σ, hσ⟩
  let ks : Fin M := ⟨(σ.symm js).val + 1, by omega⟩
  let ke : Fin M := ⟨(σ.symm je).val + 1, by omega⟩
  have hσ_ks : σ ⟨ks.val - 1, by omega⟩ = js := by
    have : (⟨ks.val - 1, by omega⟩ : Fin (M - 1)) = σ.symm js := by ext; simp [ks]
    rw [this, Equiv.apply_symm_apply]
  have hσ_ke : σ ⟨ke.val - 1, by omega⟩ = je := by
    have : (⟨ke.val - 1, by omega⟩ : Fin (M - 1)) = σ.symm je := by ext; simp [ke]
    rw [this, Equiv.apply_symm_apply]
  have hP_get1 : ∀ r (hr : r < l₁ - 1), σ ⟨r, by omega⟩ = P1[r]'(by omega) := by
    intro r hr; rw [hσ]; dsimp only [P]
    rw [List.getElem_append_left (by simp [hP1len', hP2len']; omega),
      List.getElem_append_left (by omega)]
  have hP_get2 : ∀ r (hr : r < l₂ - 1), σ ⟨l₁ - 1 + r, by omega⟩ = P2[r]'(by omega) := by
    intro r hr; rw [hσ]; dsimp only [P]
    rw [List.getElem_append_left (by simp [hP1len', hP2len']; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  have hP_get3 : ∀ r (hr : r < l₃ - 1), σ ⟨l₁ + l₂ - 2 + r, by omega⟩ = P3[r]'(by omega) := by
    intro r hr; rw [hσ]; dsimp only [P]
    rw [List.getElem_append_right (by simp [hP1len', hP2len']; omega)]
    congr 1; simp [hP1len', hP2len']; omega
  have hjs_adj : 0 < d_start → s5ThetaAdj l₁ l₂ l₃ M ⟨0, by omega⟩ ks := by
    intro hds
    have hmem : js ∈ P1 ++ P2 ++ P3 := hP_perm.mem_iff.mpr (List.mem_finRange js)
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · have hl1_2 : 2 ≤ l₁ := by
        have := List.length_pos_of_mem h1; omega
      have h0 := hP1_s (decide_eq_true hds) (hP1p.mem_iff.mp h1) (by omega)
      have hidx : σ ⟨0, by omega⟩ = js := by rw [hP_get1 0 (by omega)]; exact h0
      have hval : ks.val = 1 := by
        have hsy : σ.symm js = ⟨0, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ks, hsy]
      exact Or.inr (Or.inr (Or.inl ⟨hl1_2, Or.inl ⟨rfl, hval⟩⟩))
    · have hl2_2 : 2 ≤ l₂ := by
        have := List.length_pos_of_mem h2; omega
      have h0 := hP2_s (decide_eq_true hds) (hP2p.mem_iff.mp h2) (by omega)
      have hidx : σ ⟨l₁ - 1, by omega⟩ = js := by
        simpa using (hP_get2 0 (by omega)).trans h0
      have hval : ks.val = l₁ := by
        have hsy : σ.symm js = ⟨l₁ - 1, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ks, hsy]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl2_2, Or.inl ⟨rfl, hval⟩⟩)))
    · have hl3_2 : 2 ≤ l₃ := by
        have := List.length_pos_of_mem h3; omega
      have h0 := hP3_s (decide_eq_true hds) (hP3p.mem_iff.mp h3) (by omega)
      have hidx : σ ⟨l₁ + l₂ - 2, by omega⟩ = js := by
        simpa using (hP_get3 0 (by omega)).trans h0
      have hval : ks.val = l₁ + l₂ - 1 := by
        have hsy : σ.symm js = ⟨l₁ + l₂ - 2, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ks, hsy]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl3_2, Or.inl ⟨rfl, hval⟩⟩))))
  have hje_adj : 0 < d_end → s5ThetaAdj l₁ l₂ l₃ M ke ⟨0, by omega⟩ := by
    intro hde
    have hmem : je ∈ P1 ++ P2 ++ P3 := hP_perm.mem_iff.mpr (List.mem_finRange je)
    simp only [List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · have hl1_2 : 2 ≤ l₁ := by
        have := List.length_pos_of_mem h1; omega
      have hlast := hP1_e (decide_eq_true hde) (hP1p.mem_iff.mp h1) (by omega)
      have hidx : σ ⟨l₁ - 2, by omega⟩ = je := by
        rw [hP_get1 (l₁ - 2) (by omega)]; convert hlast using 2; clear * - hP1len' hl1_2; omega
      have hval : ke.val = l₁ - 1 := by
        have hsy : σ.symm je = ⟨l₁ - 2, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ke, hsy]; omega
      exact Or.inr (Or.inr (Or.inl ⟨hl1_2, Or.inr ⟨hval, rfl⟩⟩))
    · have hl2_2 : 2 ≤ l₂ := by
        have := List.length_pos_of_mem h2; omega
      have hlast := hP2_e (decide_eq_true hde) (hP2p.mem_iff.mp h2) (by omega)
      have hidx : σ ⟨l₁ + l₂ - 3, by omega⟩ = je := by
        have hstep : l₁ - 1 + (l₂ - 2) = l₁ + l₂ - 3 := by omega
        have h1' := hP_get2 (l₂ - 2) (by omega)
        have h2' : P2[l₂ - 2]'(by omega) = je := by convert hlast using 2; clear * - hP2len' hl2_2; omega
        convert h1'.trans h2' using 2; ext; exact hstep.symm
      have hval : ke.val = l₁ + l₂ - 2 := by
        have hsy : σ.symm je = ⟨l₁ + l₂ - 3, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ke, hsy]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl2_2, Or.inr ⟨hval, rfl⟩⟩)))
    · have hl3_2 : 2 ≤ l₃ := by
        have := List.length_pos_of_mem h3; omega
      have hlast := hP3_e (decide_eq_true hde) (hP3p.mem_iff.mp h3) (by omega)
      have hidx : σ ⟨M - 2, by omega⟩ = je := by
        have hstep : l₁ + l₂ - 2 + (l₃ - 2) = M - 2 := by omega
        have h1' := hP_get3 (l₃ - 2) (by omega)
        have h2' : P3[l₃ - 2]'(by omega) = je := by convert hlast using 2; clear * - hP3len' hl3_2; omega
        convert h1'.trans h2' using 2; ext; exact hstep.symm
      have hval : ke.val = M - 1 := by
        have hsy : σ.symm je = ⟨M - 2, by omega⟩ := σ.injective (by rw [Equiv.apply_symm_apply, hidx])
        simp [ke, hsy]; omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl3_2, Or.inr ⟨hval, rfl⟩⟩))))
  exact ⟨σ, ks, ke, P1, P2, P3, hP1len', hP2len', hP3len', by simp [ks], by simp [ke], hσ_ks, hσ_ke,
    hP1p, hP2p, hP3p, hP_get1, hP_get2, hP_get3, hjs_adj, hje_adj⟩

/-- Universal `Theta_WB(l₁, l₂, l₃)` applicator for `co = []` with arbitrary `1 ≤ l₁, 1 ≤ l₂, 1 ≤ l₃`
    and arbitrary per-vertex placed ops on hub `0` and all interior vertices `u : Fin (M - 1)`. -/

private lemma s5_originA1_apply_theta {d M p q t sr b₁ c₁ l₁ l₂ l₃ m0 m1 m2
    d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃)
    (hM_eq : M = l₁ + l₂ + l₃ - 2) (hd00_ok : l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1 ∨ d_00 = 0)
    (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (wOps0 cOps0 : List (S5Op × Fin 3))
    (hw0_map : wOps0.map Prod.fst = (b_cur[0]'(by clear * - hblen hM3; omega)).ops)
    (hc0_map : cOps0.map Prod.fst = (c_in[0]'(by clear * - hclen hM3; omega)).ops)
    (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3))
    (hwI_map : ∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(by clear * - hblen u; omega)).ops)
    (hcI_map : ∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(by clear * - hclen u; omega)).ops)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (P1_0 P2_0 P3_0 : List (Fin (M - 1)))
    (hP1l : P1_0.length = l₁ - 1) (hP2l : P2_0.length = l₂ - 1) (hP3l : P3_0.length = l₃ - 1)
    (hP_ms : (P1_0 : Multiset (Fin (M - 1))) + (P2_0 : Multiset (Fin (M - 1))) +
      (P3_0 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hP1_t : ∀ u ∈ P1_0, (∀ p ∈ wOpsI u, p.2.val = 0 ∨ p.2.val = 1) ∧
      (∀ p ∈ cOpsI u, p.2.val = 0 ∨ p.2.val = 1))
    (hP2_t : ∀ u ∈ P2_0, (∀ p ∈ wOpsI u, p.2.val = 1 ∨ p.2.val = 2) ∧
      (∀ p ∈ cOpsI u, p.2.val = 1 ∨ p.2.val = 2))
    (hP3_t : ∀ u ∈ P3_0, (∀ p ∈ wOpsI u, p.2.val = 2 ∨ p.2.val = 0) ∧
      (∀ p ∈ cOpsI u, p.2.val = 2 ∨ p.2.val = 0))
    (hF0 : (l₁ + l₃ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : (l₁ + l₂ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : (l₂ + l₃ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (hE_eq : m0 + m1 + m2 = b₁ + c₁)
    (hW1 : (P1_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m0 + m1)
    (hW2 : (P2_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m1 + m2)
    (hW3 : (P3_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m2 + m0)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hM2 : 2 ≤ M := by clear * - hM3; omega
  rcases s5_place_sigma_gen hM3 hl1 hl2 hl3 hM_eq js je hjs_ne P1_0 P2_0 P3_0
      hP1l hP2l hP3l hP_ms with
    ⟨σ, ks, ke, P1, P2, P3, hP1len, hP2len, hP3len, hks_ge, hke_ge, hσ_ks, hσ_ke,
      hP1p, hP2p, hP3p, hP_get1, hP_get2, hP_get3, hjs_adj, hje_adj⟩
  let b_fn : Fin M → S5Item := fun i =>
    if hi : i.val = 0 then b_cur[0]'(by clear * - hblen hM3; omega)
    else b_cur[(σ ⟨i.val - 1, by clear * - hi i; omega⟩).val + 1]'(by clear * - hblen; omega)
  let c_fn : Fin M → S5Item := fun j =>
    if hj : j.val = 0 then c_in[0]'(by clear * - hclen hM3; omega)
    else c_in[(σ ⟨j.val - 1, by clear * - hj j; omega⟩).val + 1]'(by clear * - hclen; omega)
  let d_fn : Fin (M - 1) → ℕ := fun u => d_int[(σ u).val]'(by clear * - hdil; omega)
  let dg := s5GenDgMat d_00 d_start d_end ks ke d_fn
  let eb : Fin M → ℕ := fun i =>
    if hi : i.val = 0 then eb0 else eb_int[(σ ⟨i.val - 1, by clear * - hi i; omega⟩).val]'(by clear * - hebl; omega)
  let ec : Fin M → ℕ := fun j =>
    if hj : j.val = 0 then ec0 else ec_int[(σ ⟨j.val - 1, by clear * - hj j; omega⟩).val]'(by clear * - hecl; omega)
  let wOps : Fin M → List (S5Op × Fin 3) := fun i =>
    if hi : i.val = 0 then wOps0 else wOpsI (σ ⟨i.val - 1, by clear * - hi i; omega⟩)
  let cOps : Fin M → List (S5Op × Fin 3) := fun j =>
    if hj : j.val = 0 then cOps0 else cOpsI (σ ⟨j.val - 1, by clear * - hj j; omega⟩)
  have hdg_adj : ∀ i j : Fin M, 0 < dg i j → s5ThetaAdj l₁ l₂ l₃ M i j := by
    intro i j hpos; dsimp only [dg, s5GenDgMat] at hpos
    split_ifs at hpos with h1 h2 h3 h4
    · rcases hd00_ok with hl1_1 | hl2_1 | hl3_1 | h0
      · exact Or.inr (Or.inl ⟨Or.inl hl1_1, h1.1, h1.2⟩)
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inl hl2_1), h1.1, h1.2⟩)
      · exact Or.inr (Or.inl ⟨Or.inr (Or.inr hl3_1), h1.1, h1.2⟩)
      · clear * - hpos h0; omega
    · have hi0 : i = ⟨0, by clear * - hM3; omega⟩ := Fin.ext h2.1
      rw [hi0, h2.2]; exact hjs_adj hpos
    · have hj0 : j = ⟨0, by clear * - hM3; omega⟩ := Fin.ext h3.2
      rw [h3.1, hj0]; exact hje_adj hpos
    · exact Or.inl h4
    · clear * - hpos; omega
  have hbw_eq : ∀ i : Fin M, (if i.val = 0 then 3 else 2) + (∑ j, dg i j) + eb i = (b_fn i).deg := by
    intro i; rw [s5GenDgMat_row d_00 d_start d_end hks_ge hke_ge d_fn i]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, eb, b_fn]; clear * - hb0_eq; omega
    · simp only [hi0, ↓reduceDIte, ↓reduceIte, eb, b_fn, d_fn]
      have hiff : i = ke ↔ (σ ⟨i.val - 1, by clear * - hi0 i; omega⟩).val = je.val := by
        constructor
        · intro heq; subst heq; rw [hσ_ke]
        · intro hval
          have hs : σ ⟨i.val - 1, by clear * - hi0 i; omega⟩ = je := Fin.ext hval
          have h3 : i.val - 1 = (σ.symm je).val :=
            congrArg Fin.val ((σ.symm_apply_apply _).symm.trans (congrArg σ.symm hs))
          have h4 : ke.val - 1 = (σ.symm je).val :=
            congrArg Fin.val (σ.injective (hσ_ke.trans (Equiv.apply_symm_apply σ je).symm))
          exact Fin.ext (by clear * - hi0 hke_ge h3 h4; omega)
      have hpi := (hpt (σ ⟨i.val - 1, by clear * - hi0 i; omega⟩).val (σ _).isLt).1
      by_cases hike : i = ke
      · rw [if_pos hike]; rw [if_pos (hiff.mp hike)] at hpi; clear * - hpi; omega
      · rw [if_neg hike]; rw [if_neg (mt hiff.mpr hike)] at hpi; clear * - hpi; omega
  have hbc_eq : ∀ j : Fin M, (if j.val = 0 then 3 else 2) + (∑ i, dg i j) + ec j = (c_fn j).deg := by
    intro j; rw [s5GenDgMat_col d_00 d_start d_end hks_ge hke_ge d_fn j]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, ec, c_fn]; clear * - hc0_eq; omega
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, ec, c_fn, d_fn]
      have hiff : j = ks ↔ (σ ⟨j.val - 1, by clear * - hj0 j; omega⟩).val = js.val := by
        constructor
        · intro heq; subst heq; rw [hσ_ks]
        · intro hval
          have hs : σ ⟨j.val - 1, by clear * - hj0 j; omega⟩ = js := Fin.ext hval
          have h3 : j.val - 1 = (σ.symm js).val :=
            congrArg Fin.val ((σ.symm_apply_apply _).symm.trans (congrArg σ.symm hs))
          have h4 : ks.val - 1 = (σ.symm js).val :=
            congrArg Fin.val (σ.injective (hσ_ks.trans (Equiv.apply_symm_apply σ js).symm))
          exact Fin.ext (by clear * - hj0 hks_ge h3 h4; omega)
      have hpj := (hpt (σ ⟨j.val - 1, by clear * - hj0 j; omega⟩).val (σ _).isLt).2
      by_cases hjks : j = ks
      · rw [if_pos hjks]; rw [if_pos (hiff.mp hjks)] at hpj; clear * - hpj; omega
      · rw [if_neg hjks]; rw [if_neg (mt hiff.mpr hjks)] at hpj; clear * - hpj; omega
  have hsum_ops : ∀ (f0 : List (S5Op × Fin 3)) (fI : Fin (M - 1) → List (S5Op × Fin 3)) (t0 : Fin 3),
      (∑ i : Fin M, ((if hi : i.val = 0 then f0 else fI (σ ⟨i.val - 1, by clear * - hi i; omega⟩)).map
        (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum) =
      (f0.map (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((fI u).map (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum) := by
    intro f0 fI t0
    have hM1 : M = (M - 1) + 1 := by clear * - hM3; omega
    have h1 := Fintype.sum_equiv (finCongr hM1)
      (fun i : Fin M => ((if hi : i.val = 0 then f0 else fI (σ ⟨i.val - 1, by clear * - hi i; omega⟩)).map
        (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum)
      (fun i : Fin ((M - 1) + 1) => ((if hi : i.val = 0 then f0 else fI (σ ⟨i.val - 1, by clear * - hi i; omega⟩)).map
        (fun z => if z.2 = t0 then s5OpDF z.1 else 0)).sum) (fun _ => rfl)
    rw [h1, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    congr 1
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have htouch : ∀ (i : Fin M) (hi0 : i.val ≠ 0) (fI : Fin (M - 1) → List (S5Op × Fin 3)),
      (∀ u ∈ P1_0, ∀ p ∈ fI u, p.2.val = 0 ∨ p.2.val = 1) →
      (∀ u ∈ P2_0, ∀ p ∈ fI u, p.2.val = 1 ∨ p.2.val = 2) →
      (∀ u ∈ P3_0, ∀ p ∈ fI u, p.2.val = 2 ∨ p.2.val = 0) →
      ∀ p ∈ fI (σ ⟨i.val - 1, by clear * - hi0 i; omega⟩), s5ThetaTouch l₁ l₂ i p.2 := by
    intro i hi0 fI ht1 ht2 ht3 p hp
    by_cases h1 : i.val < l₁
    · have hget := hP_get1 (i.val - 1) (by clear * - hi0 h1; omega)
      have hmem : σ ⟨i.val - 1, by clear * - hi0 i; omega⟩ ∈ P1_0 := hP1p.mem_iff.mp (hget ▸ List.getElem_mem _)
      exact Or.inr (Or.inl ⟨h1, ht1 _ hmem p hp⟩)
    · by_cases h2 : i.val < l₁ + l₂ - 1
      · have hget := hP_get2 (i.val - l₁) (by clear * - h1 h2; omega)
        have hstep : (⟨l₁ - 1 + (i.val - l₁), by clear * - h1 h2 hM_eq hl1 hl2 hl3; omega⟩ : Fin (M - 1)) =
            ⟨i.val - 1, by clear * - hi0 i; omega⟩ := by
          ext; dsimp only; clear * - h1 hl1; omega
        rw [hstep] at hget
        have hmem : σ ⟨i.val - 1, by clear * - hi0 i; omega⟩ ∈ P2_0 := hP2p.mem_iff.mp (hget ▸ List.getElem_mem _)
        exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1; omega, h2, ht2 _ hmem p hp⟩))
      · have hget := hP_get3 (i.val - (l₁ + l₂ - 1)) (by clear * - h2 i hM_eq hl1 hl2 hl3; omega)
        have hstep : (⟨l₁ + l₂ - 2 + (i.val - (l₁ + l₂ - 1)), by clear * - h2 i hM_eq hl1 hl2 hl3; omega⟩ : Fin (M - 1)) =
            ⟨i.val - 1, by clear * - hi0 i; omega⟩ := by ext; dsimp only; clear * - h2 hl1 hl2; omega
        rw [hstep] at hget
        have hmem : σ ⟨i.val - 1, by clear * - hi0 i; omega⟩ ∈ P3_0 := hP3p.mem_iff.mp (hget ▸ List.getElem_mem _)
        exact Or.inr (Or.inr (Or.inr ⟨by clear * - h2; omega, ht3 _ hmem p hp⟩))
  have hslice_w : ∀ (a k : ℕ) (ha1 : 1 ≤ a) (hak : a + k ≤ M)
      (Q Q0 : List (Fin (M - 1))) (hQl : Q.length = k) (hQp : Q.Perm Q0)
      (hQσ : ∀ r (hr : r < k), σ ⟨a - 1 + r, by clear * - ha1 hak hr; omega⟩ = Q[r]'(by clear * - hQl hr; omega)),
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => a ≤ i.val ∧ i.val < a + k), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => a ≤ j.val ∧ j.val < a + k), ec j) =
      (Q0.map (fun u => eb_int[u.val]'(by clear * - hebl; omega) + ec_int[u.val]'(by clear * - hecl; omega))).sum := by
    intro a k ha1 hak Q Q0 hQl hQp hQσ
    have h1 := s5_hub_slice_sum hM3 ha1 hak eb0 ec0 eb_int ec_int hebl hecl σ Q hQl hQσ
    exact h1.trans (hQp.map _).sum_eq
  have hW1' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ i.val < l₁), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), ec j) ≤ m0 + m1 := by
    have h1 := hslice_w 1 (l₁ - 1) le_rfl (by clear * - hM_eq hl1 hl2 hl3; omega) P1 P1_0 hP1len hP1p (fun r hr => by simpa using hP_get1 r hr)
    rw [show 1 + (l₁ - 1) = l₁ by clear * - hl1; omega] at h1; rw [h1]; exact hW1
  have hW2' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ ≤ i.val ∧ i.val < l₁ + l₂ - 1), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), ec j) ≤ m1 + m2 := by
    have h1 := hslice_w l₁ (l₂ - 1) hl1 (by clear * - hM_eq hl1 hl2 hl3; omega) P2 P2_0 hP2len hP2p hP_get2
    rw [show l₁ + (l₂ - 1) = l₁ + l₂ - 1 by clear * - hl1 hl2; omega] at h1; rw [h1]; exact hW2
  have hW3' : (∑ i ∈ Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val), eb i) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), ec j) ≤ m2 + m0 := by
    have hfilt : Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val) =
        Finset.univ.filter (fun i : Fin M => l₁ + l₂ - 1 ≤ i.val ∧ i.val < (l₁ + l₂ - 1) + (l₃ - 1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h, by have := i.isLt; clear * - hM_eq hl1 hl2 hl3 this; omega⟩, And.left⟩
    rw [hfilt]
    have h1 := hslice_w (l₁ + l₂ - 1) (l₃ - 1) (by clear * - hl1 hl2; omega) (by clear * - hM_eq hl1 hl2 hl3; omega) P3 P3_0 hP3len hP3p
      (fun r hr => by simpa [show l₁ + l₂ - 1 - 1 = l₁ + l₂ - 2 by clear * - hl1 hl2; omega] using hP_get3 r hr)
    rw [h1]; exact hW3
  exact s5_originA1_hub_apply_theta_aux hl1 hl2 hl3 hM_eq b_cur c_in b_fn c_fn
    (fun i => by dsimp only [b_fn]; split_ifs <;> exact hb_all _ (List.getElem_mem _))
    (fun j => by dsimp only [c_fn]; split_ifs <;> exact hc_all _ (List.getElem_mem _))
    dg hdg_adj eb ec hbw_eq hbc_eq wOps cOps
    (fun i => by dsimp only [wOps, b_fn]; split_ifs with hi0; exact hw0_map; exact hwI_map _)
    (fun j => by dsimp only [cOps, c_fn]; split_ifs with hj0; exact hc0_map; exact hcI_map _)
    (fun i op hop => by
      dsimp only [wOps] at hop; by_cases hi0 : i.val = 0
      · exact Or.inl hi0
      · rw [dif_neg hi0] at hop
        exact htouch i hi0 wOpsI (fun u hu => (hP1_t u hu).1) (fun u hu => (hP2_t u hu).1)
          (fun u hu => (hP3_t u hu).1) op hop)
    (fun j op hop => by
      dsimp only [cOps] at hop; by_cases hj0 : j.val = 0
      · exact Or.inl hj0
      · rw [dif_neg hj0] at hop
        exact htouch j hj0 cOpsI (fun u hu => (hP1_t u hu).2) (fun u hu => (hP2_t u hu).2)
          (fun u hu => (hP3_t u hu).2) op hop)
    (by dsimp only [wOps, cOps]; rw [hsum_ops wOps0 wOpsI 0, hsum_ops cOps0 cOpsI 0]; clear * - hF0; omega)
    (by dsimp only [wOps, cOps]; rw [hsum_ops wOps0 wOpsI 1, hsum_ops cOps0 cOpsI 1]; clear * - hF1; omega)
    (by dsimp only [wOps, cOps]; rw [hsum_ops wOps0 wOpsI 2, hsum_ops cOps0 cOpsI 2]; clear * - hF2; omega)
    hE_eq
    (by rw [s5GenDgMat_tot hM2 d_00 d_start d_end hks_ge hke_ge d_fn,
          show (∑ u : Fin (M - 1), d_fn u) = d_int.sum from s5_hub_perm_sum d_int hdil σ, hd_tot])
    (by dsimp only [eb]; rw [s5_hub_sum_0_tail hM2 eb0 eb_int hebl σ, heb_tot])
    (by dsimp only [ec]; rw [s5_hub_sum_0_tail hM2 ec0 ec_int hecl σ, hec_tot])
    hW1' hW2' hW3'
    (s5_perm_items_recombine hM2 b_cur hblen σ S5Item.ds).2
    (s5_perm_items_recombine hM2 c_in hclen σ S5Item.ds).2
    (s5_perm_items_recombine hM2 b_cur hblen σ (fun it => it.deg + it.dbw)).1
    (s5_perm_items_recombine hM2 c_in hclen σ (fun it => it.deg + it.dbc)).1
    (s5_perm_items_recombine hM2 b_cur hblen σ S5Item.bExt).2
    (s5_perm_items_recombine hM2 c_in hclen σ S5Item.bExt).2
    (s5_perm_items_recombine hM2 b_cur hblen σ S5Item.cExt).2
    (s5_perm_items_recombine hM2 c_in hclen σ S5Item.cExt).2
    hd


/-! ##### Section 5.5b: Origin A1 `D = 0` Generalized Finisher and `M = t` Universal Finisher -/

/-- Extract a partition of `List.finRange n` matching an exact multiset split of `(List.finRange n).map w`. -/

private lemma s5e1_itemsDF_split {M : ℕ} (L : List S5Item) (hL : L.length = M) (hM1 : 1 ≤ M) :
    (L[0]'(by omega)).dF +
    ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (L[u.val + 1]'(by omega)).dF)).sum =
    s5ItemsDF L := by
  rcases List.exists_cons_of_ne_nil (show L ≠ [] by intro h; rw [h] at hL; simp at hL; omega) with ⟨a, tl, rfl⟩
  simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
  congr 1; conv_rhs => rw [← List.ofFn_getElem (xs := tl.map S5Item.dF)]
  congr 1; apply List.ext_getElem (by simp at hL ⊢; omega)
  intro i hi _; simp [List.getElem_cons_succ]

/-- Universal `M = t` finisher for Origin A1 (`co = []`, arbitrary `S5Op`s):
    requires `b_cur` and `c_in` sorted by `s5LexItems` (descending `(deg, dF)`). -/

private def s5ArgMinBy {α : Type*} (f : α → ℕ) : (L : List α) → L ≠ [] → α
  | [x], _ => x
  | x :: y :: rest, _ =>
    let m := s5ArgMinBy f (y :: rest) (by simp)
    if f x ≤ f m then x else m


private lemma s5ArgMinBy_props {α : Type*} (f : α → ℕ) :
    ∀ (L : List α) (hne : L ≠ []),
      s5ArgMinBy f L hne ∈ L ∧ ∀ x ∈ L, f (s5ArgMinBy f L hne) ≤ f x := by
  intro L
  induction L with
  | nil => intro hne; exact (hne rfl).elim
  | cons a rest ih =>
    intro hne
    cases rest with
    | nil => simp [s5ArgMinBy]
    | cons b tl =>
      rcases ih (by simp) with ⟨hm_mem, hm_le⟩
      simp only [s5ArgMinBy]
      split_ifs with hle
      · refine ⟨by simp, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_rfl
        · exact hle.trans (hm_le x hxr)
      · refine ⟨List.mem_cons_of_mem _ hm_mem, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · omega
        · exact hm_le x hxr

/-- Phase 1 head-ordered min-`dF` `pairW`/`pairC` reducer for `attach_first` (`co = []`,
    `sr + 3 ≤ M + b₁`): reduces `M` until `M = 3 ∨ sr ≤ s5DcapAll ∨ sr ≤ s5DcapInt + s5EndCap`,
    preserving `s5LexItems`, `sr + 3 ≤ M + c₁`, `sr + 3 ≤ M + b₁`, `hfilt`, and all conservation laws. -/

private lemma s5_hall3_tokens_1_clean {hi0 hi1 hi2 F0 F1 F2 D_gt1 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hFsum : F0 + F1 + F2 = D_gt1)
    (hHisum : hi0 + hi1 + hi2 = D_gt1 + (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hF0 : F0 ≤ hi0) (hF1 : F1 ≤ hi1) (hF2 : F2 ≤ hi2)
    (hC0 : hi0 - F0 ≤ W0 + W1 + W3 + u0 + u1 + u3)
    (hC1 : hi1 - F1 ≤ W0 + W1 + u0 + u1 + n0)
    (hC2 : hi2 - F2 ≤ W0 + W3 + u0 + u3 + n0) :
    ∃ n0_1 n0_3 m0 m1 m2 a0 a1 a2 b0 b1 c0 c2 : ℕ,
      n0_1 + n0_3 = n0 ∧
      m0 + m1 + m2 = W0 + W1 + W3 ∧
      W1 ≤ m0 + m1 ∧ W3 ≤ m2 + m0 ∧
      a0 + a1 + a2 = u0 ∧ b0 + b1 = u1 ∧ c0 + c2 = u3 ∧
      F0 + m0 + a0 + b0 + c0 = hi0 ∧
      F1 + n0_1 + m1 + a1 + b1 = hi1 ∧
      F2 + n0_3 + m2 + a2 + c2 = hi2 := by
  have hstepA : ∃ n0_1 n0_3 ta0 ta1 ta2 tb0 tb1 tc0 tc2 : ℕ,
      n0_1 + n0_3 = n0 ∧
      ta0 + ta1 + ta2 = W0 + u0 ∧ tb0 + tb1 = W1 + u1 ∧ tc0 + tc2 = W3 + u3 ∧
      F0 + ta0 + tb0 + tc0 = hi0 ∧
      F1 + n0_1 + ta1 + tb1 = hi1 ∧
      F2 + n0_3 + ta2 + tc2 = hi2 := by
    let r0 := hi0 - F0; let r1 := hi1 - F1; let r2 := hi2 - F2
    let P0 := W0 + u0; let P1 := W1 + u1; let P3 := W3 + u3
    have hn0_ex : ∃ n0_1 n0_3 : ℕ, n0_1 + n0_3 = n0 ∧ n0_1 ≤ r1 ∧ n0_3 ≤ r2 ∧
        r1 - n0_1 ≤ P0 + P1 ∧ r2 - n0_3 ≤ P0 + P3 := by
      refine ⟨max (r1 - (P0 + P1)) (n0 - r2), n0 - max (r1 - (P0 + P1)) (n0 - r2), ?_, ?_, ?_, ?_, ?_⟩ <;>
        (dsimp only [r0, r1, r2, P0, P1, P3]; clear * - hFsum hHisum hF0 hF1 hF2 hC0 hC1 hC2; omega)
    rcases hn0_ex with ⟨n0_1, n0_3, hn0s, hn1r, hn3r, hr1', hr2'⟩
    have hr_sum : r0 + (r1 - n0_1) + (r2 - n0_3) = P0 + P1 + P3 := by
      dsimp only [r0, r1, r2, P0, P1, P3]; clear * - hn0s hn1r hn3r hFsum hHisum hF0 hF1 hF2; omega
    let tb1 := min P1 (r1 - n0_1); let tb0 := P1 - tb1
    let tc2 := min P3 (r2 - n0_3); let tc0 := P3 - tc2
    let ta1 := (r1 - n0_1) - tb1; let ta2 := (r2 - n0_3) - tc2; let ta0 := P0 - ta1 - ta2
    refine ⟨n0_1, n0_3, ta0, ta1, ta2, tb0, tb1, tc0, tc2, hn0s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ta0, ta1, ta2, tb1, tc2]; clear * - hr_sum hr1' hr2'; omega
    · dsimp only [tb0, tb1]; omega
    · dsimp only [tc0, tc2]; omega
    · dsimp only [ta0, ta1, ta2, tb0, tb1, tc0, tc2, r0]; clear * - hr_sum hr1' hr2' hF0; omega
    · dsimp only [ta1, tb1, r1]; clear * - hn1r hr1' hF1; omega
    · dsimp only [ta2, tc2, r2]; clear * - hn3r hr2' hF2; omega
  rcases hstepA with ⟨n0_1, n0_3, ta0, ta1, ta2, tb0, tb1, tc0, tc2,
    hn0s, hta, htb, htc, hF0e, hF1e, hF2e⟩
  have hsplit3 : ∀ {x0 x1 x2 U W : ℕ}, x0 + x1 + x2 = W + U →
      ∃ a0 a1 a2 w0 w1 w2 : ℕ, a0 + a1 + a2 = U ∧ w0 + w1 + w2 = W ∧
        a0 + w0 = x0 ∧ a1 + w1 = x1 ∧ a2 + w2 = x2 := by
    intro x0 x1 x2 U W h
    have ha0 : ∃ a0 w0 : ℕ, a0 ≤ U ∧ a0 + w0 = x0 ∧ U - a0 ≤ x1 + x2 :=
      ⟨min U x0, x0 - min U x0, by omega, by omega, by omega⟩
    rcases ha0 with ⟨a0, w0, ha0U, h0, hrem⟩
    refine ⟨a0, min (U - a0) x1, (U - a0) - min (U - a0) x1, w0, x1 - min (U - a0) x1,
      x2 - ((U - a0) - min (U - a0) x1), ?_, ?_, h0, ?_, ?_⟩ <;> (clear * - h ha0U h0 hrem; omega)
  have hsplit2 : ∀ {x0 x1 U W : ℕ}, x0 + x1 = W + U →
      ∃ a0 a1 w0 w1 : ℕ, a0 + a1 = U ∧ w0 + w1 = W ∧ a0 + w0 = x0 ∧ a1 + w1 = x1 := by
    intro x0 x1 U W h
    refine ⟨min U x0, U - min U x0, x0 - min U x0, x1 - (U - min U x0), ?_, ?_, ?_, ?_⟩ <;>
      (clear * - h; omega)
  rcases hsplit3 hta with ⟨a0, a1, a2, w0_0, w0_1, w0_2, haU, haW, ha0, ha1, ha2⟩
  rcases hsplit2 htb with ⟨b0, b1, w1_0, w1_1, hbU, hbW, hb0, hb1⟩
  rcases hsplit2 htc with ⟨c0, c2, w3_0, w3_2, hcU, hcW, hc0, hc2⟩
  refine ⟨n0_1, n0_3, w0_0 + w1_0 + w3_0, w0_1 + w1_1, w0_2 + w3_2, a0, a1, a2, b0, b1, c0, c2,
    hn0s, by clear * - haW hbW hcW; omega, by clear * - hbW; omega, by clear * - hcW; omega,
    haU, hbU, hcU, by clear * - hF0e ha0 hb0 hc0; omega,
    by clear * - hF1e ha1 hb1; omega, by clear * - hF2e ha2 hc2; omega⟩

/-- Pull back a multiset-matched list of placed ops `bag` to match the exact order of `ops`. -/

private lemma s5_pullback_ops_placed :
    ∀ (ops : List S5Op) (bag : List (S5Op × Fin 3)),
      (bag.map Prod.fst : Multiset S5Op) = (ops : Multiset S5Op) →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        (placed : Multiset (S5Op × Fin 3)) = (bag : Multiset (S5Op × Fin 3)) := by
  intro ops
  induction ops with
  | nil =>
    intro bag h
    have hnil : bag = [] := by
      have := congrArg Multiset.card h; simpa using this
    subst hnil; exact ⟨[], rfl, rfl⟩
  | cons op rest ih =>
    intro bag h
    have hmem : op ∈ bag.map Prod.fst := Multiset.mem_coe.mp (by rw [h]; simp)
    rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_fst⟩
    rcases List.append_of_mem hp_mem with ⟨A, B, rfl⟩
    have hms_bag : ((A ++ p :: B : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) =
        p ::ₘ ((A ++ B : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) := by
      simp
    have h' : ((A ++ B).map Prod.fst : Multiset S5Op) = (rest : Multiset S5Op) := by
      have h1 := congrArg (Multiset.map Prod.fst) hms_bag
      simp only [Multiset.map_cons, Multiset.map_coe, hp_fst] at h1
      rw [h1, ← Multiset.cons_coe] at h
      exact (Multiset.cons_inj_right op).mp h
    rcases ih (A ++ B) h' with ⟨pl, hpl_fst, hpl_ms⟩
    refine ⟨p :: pl, by simp [hp_fst, hpl_fst], ?_⟩
    rw [hms_bag, ← Multiset.cons_coe, hpl_ms]

/-- Split a multiset-matched list of placed ops across a list of vertex op-lists. -/

private lemma s5_split_placed_over_lists :
    ∀ (Ls : List (List S5Op)) (bag : List (S5Op × Fin 3)),
      (bag.map Prod.fst : Multiset S5Op) = (Ls.flatten : Multiset S5Op) →
      ∃ (pls : List (List (S5Op × Fin 3))) (_ : pls.length = Ls.length),
        (∀ i (hi : i < Ls.length), (pls[i]'(by omega)).map Prod.fst = Ls[i]'hi) ∧
        (pls.flatten : Multiset (S5Op × Fin 3)) = (bag : Multiset (S5Op × Fin 3)) := by
  intro Ls
  induction Ls with
  | nil =>
    intro bag h
    have hnil : bag = [] := by
      have := congrArg Multiset.card h; simpa using this
    subst hnil; exact ⟨[], rfl, fun _ hi => by simp at hi, rfl⟩
  | cons L rest ih =>
    intro bag h
    have haux : ∀ (A B : List S5Op) (bg : List (S5Op × Fin 3)),
        (bg.map Prod.fst : Multiset S5Op) = ((A ++ B : List S5Op) : Multiset S5Op) →
        ∃ bg1 bg2 : List (S5Op × Fin 3),
          (bg1 : Multiset (S5Op × Fin 3)) + (bg2 : Multiset (S5Op × Fin 3)) = (bg : Multiset (S5Op × Fin 3)) ∧
          (bg1.map Prod.fst : Multiset S5Op) = (A : Multiset S5Op) ∧
          (bg2.map Prod.fst : Multiset S5Op) = (B : Multiset S5Op) := by
      intro A
      induction A with
      | nil => intro B bg hb; exact ⟨[], bg, by simp, rfl, by simpa using hb⟩
      | cons a ar iha =>
        intro B bg hb
        have hmem : a ∈ bg.map Prod.fst := Multiset.mem_coe.mp (by rw [hb]; simp)
        rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_fst⟩
        rcases List.append_of_mem hp_mem with ⟨X, Y, rfl⟩
        have hms : ((X ++ p :: Y : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) =
            p ::ₘ ((X ++ Y : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) := by
          simp
        have h' : ((X ++ Y).map Prod.fst : Multiset S5Op) = ((ar ++ B : List S5Op) : Multiset S5Op) := by
          have h1 := congrArg (Multiset.map Prod.fst) hms
          simp only [Multiset.map_cons, Multiset.map_coe, hp_fst] at h1
          rw [h1, List.cons_append, ← Multiset.cons_coe] at hb
          exact (Multiset.cons_inj_right a).mp hb
        rcases iha B (X ++ Y) h' with ⟨bg1, bg2, hsum, h1, h2⟩
        refine ⟨p :: bg1, bg2, ?_, ?_, h2⟩
        · rw [hms, ← Multiset.cons_coe, Multiset.cons_add, hsum]
        · simp only [List.map_cons, ← Multiset.cons_coe, hp_fst, h1]
    rcases haux L rest.flatten bag (by simpa [List.flatten_cons] using h) with ⟨bg1, bg2, hbg_sum, hbg1, hbg2⟩
    rcases s5_pullback_ops_placed L bg1 hbg1 with ⟨pl1, hpl1_fst, hpl1_ms⟩
    rcases ih bg2 hbg2 with ⟨pls, hplsl, hpls_get, hpls_ms⟩
    refine ⟨pl1 :: pls, by simp [hplsl], ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa using hpl1_fst
      | succ j => exact hpls_get j (by simp at hi; omega)
    · rw [List.flatten_cons, ← Multiset.coe_add, hpl1_ms, hpls_ms, hbg_sum]

/-- Assign a list of `1`-ops to 2 faces `(f0, f1)` with exact counts `c0 + c1 = L.length`. -/

private lemma s5_assign_1ops_2 (L : List S5Op) (f0 f1 : Fin 3) (hne : f0 ≠ f1)
    (h1 : ∀ op ∈ L, s5OpDF op = 1) {c0 c1 : ℕ} (hsum : c0 + c1 = L.length) :
    ∃ pl : List (S5Op × Fin 3),
      pl.map Prod.fst = L ∧
      (∀ p ∈ pl, p.2 = f0 ∨ p.2 = f1) ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = f0 then s5OpDF p.1 else 0)).sum = c0 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = f1 then s5OpDF p.1 else 0)).sum = c1 ∧
      (∀ f : Fin 3, f ≠ f0 → f ≠ f1 → (pl.map (fun p : S5Op × Fin 3 => if p.2 = f then s5OpDF p.1 else 0)).sum = 0) := by
  let L0 := L.take c0
  let L1 := L.drop c0
  let pl := L0.map (fun op => (op, f0)) ++ L1.map (fun op => (op, f1))
  have hlen0 : L0.length = c0 := by simp [L0]; omega
  have hlen1 : L1.length = c1 := by simp [L1]; omega
  have hsum_1 : ∀ (K : List S5Op), (∀ op ∈ K, s5OpDF op = 1) → (K.map s5OpDF).sum = K.length := by
    intro K hK; induction K with | nil => simp | cons a r ih =>
      simp [hK a (by simp), ih (fun x hx => hK x (by simp [hx]))]; omega
  have hmap_f : ∀ (K : List S5Op) (t f : Fin 3), (∀ op ∈ K, s5OpDF op = 1) →
      ((K.map (fun op => (op, t))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if t = f then K.length else 0 := by
    intro K t f hK; induction K with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hK a (by simp),
        ih (fun x hx => hK x (by simp [hx]))]; split_ifs <;> omega
  refine ⟨pl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pl, L0, L1, List.map_append, Function.comp_def, List.take_append_drop]
  · intro p hp; simp only [pl, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f0 (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f0 (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hlen0, hne.symm]
  · simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f1 (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f1 (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hlen1, hne]
  · intro f hf0 hf1
    simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hf0.symm, hf1.symm]

/-- Assign a list of `1`-ops to all 3 faces `(0, 1, 2)` with exact counts `c0 + c1 + c2 = L.length`. -/

private lemma s5_assign_1ops_3 (L : List S5Op)
    (h1 : ∀ op ∈ L, s5OpDF op = 1) {c0 c1 c2 : ℕ} (hsum : c0 + c1 + c2 = L.length) :
    ∃ pl : List (S5Op × Fin 3),
      pl.map Prod.fst = L ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum = c0 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum = c1 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum = c2 := by
  let L0 := L.take c0
  let L12 := L.drop c0
  rcases s5_assign_1ops_2 L12 1 2 (by decide) (fun op hop => h1 op (List.mem_of_mem_drop hop))
      (c0 := c1) (c1 := c2) (by simp [L12]; omega) with ⟨pl12, hfst12, _, h1s, h2s, h0s⟩
  have hmap_f : ∀ (K : List S5Op) (t f : Fin 3), (∀ op ∈ K, s5OpDF op = 1) →
      ((K.map (fun op => (op, t))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if t = f then K.length else 0 := by
    intro K t f hK; induction K with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hK a (by simp),
        ih (fun x hx => hK x (by simp [hx]))]; split_ifs <;> omega
  refine ⟨L0.map (fun op => (op, (0 : Fin 3))) ++ pl12, ?_, ?_, ?_, ?_⟩
  · simp [List.map_append, Function.comp_def, hfst12, L0, L12, List.take_append_drop]
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 0 (fun op hop => h1 op (List.mem_of_mem_take hop)), h0s 0 (by decide) (by decide)]
    simp [L0]; omega
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 1 (fun op hop => h1 op (List.mem_of_mem_take hop)), h1s]; simp
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 2 (fun op hop => h1 op (List.mem_of_mem_take hop)), h2s]; simp

/-- Subset-sum interval lemma: extracts a sub-multiset `L1` of `L` with sum in `[lo, min hi (lo + D_max - 1)]`. -/

private lemma list_subset_sum_interval :
    ∀ (L : List S5Op) {D_max lo hi : ℕ},
      1 ≤ D_max → (∀ op ∈ L, s5OpDF op ≤ D_max) →
      lo ≤ (L.map s5OpDF).sum → lo + (D_max - 1) ≤ hi →
      ∃ L1 L2 : List S5Op,
        (L1 : Multiset S5Op) + (L2 : Multiset S5Op) = (L : Multiset S5Op) ∧
        lo ≤ (L1.map s5OpDF).sum ∧ (L1.map s5OpDF).sum ≤ hi ∧
        (L1.map s5OpDF).sum ≤ lo + (D_max - 1) := by
  intro L
  induction L with
  | nil =>
    intro D_max lo hi _ _ hlo hhi
    simp at hlo; subst hlo
    exact ⟨[], [], by simp, le_rfl, by simp, by simp⟩
  | cons op rest ih =>
    intro D_max lo hi hD1 hbd hlo hhi
    by_cases h0 : lo = 0
    · subst h0; exact ⟨[], op :: rest, by simp, le_rfl, by simp, by simp⟩
    · have hop := hbd op (by simp)
      simp only [List.map_cons, List.sum_cons] at hlo
      by_cases hge : lo ≤ s5OpDF op
      · exact ⟨[op], rest, by simp [← Multiset.cons_coe], by simpa using hge, by simp; omega, by simp; omega⟩
      · rcases ih (D_max := D_max) (lo := lo - s5OpDF op) (hi := hi - s5OpDF op) hD1
            (fun x hx => hbd x (by simp [hx])) (by omega) (by omega) with ⟨L1, L2, hms, h1, h2, h3⟩
        refine ⟨op :: L1, L2, ?_, ?_, ?_, ?_⟩
        · simp only [← Multiset.cons_coe, Multiset.cons_add, hms]
        · simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons]; omega

/-- Helper: flip one op from face `f_src` to face `0` in a placed list, reducing its `f_src`-sum
    by `v ∈ [1, D_src]` and increasing its `0`-sum by `v`. -/

private lemma s5_flip_one_to_0 {f_src : Fin 3} (hfne : f_src ≠ 0) {D_src : ℕ} :
    ∀ (pl : List (S5Op × Fin 3)),
      (∀ p ∈ pl, (p.2 = 0 ∨ p.2 = f_src) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D_src) →
      0 < (pl.map (fun p : S5Op × Fin 3 => if p.2 = f_src then s5OpDF p.1 else 0)).sum →
      ∃ (pl' : List (S5Op × Fin 3)) (v : ℕ),
        1 ≤ v ∧ v ≤ D_src ∧
        pl'.map Prod.fst = pl.map Prod.fst ∧
        (∀ p ∈ pl', p.2 = 0 ∨ p.2 = f_src) ∧
        (pl'.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum =
          (pl.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum + v ∧
        (pl'.map (fun p : S5Op × Fin 3 => if p.2 = f_src then s5OpDF p.1 else 0)).sum + v =
          (pl.map (fun p : S5Op × Fin 3 => if p.2 = f_src then s5OpDF p.1 else 0)).sum ∧
        (∀ f : Fin 3, f ≠ 0 → f ≠ f_src →
          (pl'.map (fun p : S5Op × Fin 3 => if p.2 = f then s5OpDF p.1 else 0)).sum =
            (pl.map (fun p : S5Op × Fin 3 => if p.2 = f then s5OpDF p.1 else 0)).sum) := by
  intro pl
  induction pl with
  | nil => intro _ hpos; simp at hpos
  | cons p rest ih =>
    intro hvalid hpos
    have hp := hvalid p (by simp)
    rcases hp.1 with hp0 | hpf
    · simp only [List.map_cons, List.sum_cons, hp0, hfne.symm, ↓reduceIte, zero_add] at hpos
      rcases ih (fun q hq => hvalid q (by simp [hq])) hpos with ⟨rest', v, hv1, hvD, hfst, hfac, hs0, hsf, hso⟩
      refine ⟨p :: rest', v, hv1, hvD, by simp [hfst], ?_, ?_, ?_, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr; exact Or.inl hp0; exact hfac q hqr
      · simp only [List.map_cons, List.sum_cons, hs0]; omega
      · simp only [List.map_cons, List.sum_cons, hp0, hfne.symm, ↓reduceIte, zero_add]; exact hsf
      · intro f hf0 hff; simp only [List.map_cons, List.sum_cons, hso f hf0 hff]
    · refine ⟨(p.1, 0) :: rest, s5OpDF p.1, hp.2.1, hp.2.2, by simp, ?_, ?_, ?_, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr; exact Or.inl rfl; exact (hvalid q (by simp [hqr])).1
      · simp only [List.map_cons, List.sum_cons, hpf, hfne, ↓reduceIte, zero_add]; omega
      · simp only [List.map_cons, List.sum_cons, hpf, hfne.symm, ↓reduceIte, zero_add]; omega
      · intro f hf0 hff; simp only [List.map_cons, List.sum_cons, hpf, hf0.symm, hff.symm, ↓reduceIte]

/-- Safe shifting loop from faces `1` and `2` into face `0` while `F0 < lo0`, never dropping `F1`
    below `lo1` or `F2` below `lo2` and never exceeding `hi0`. -/

private lemma s5_shift_face_to_0 {D1 D3 lo0 hi0 lo1 lo2 : ℕ}
    (hD1 : 1 ≤ D1) (hD3 : 1 ≤ D3) (hCap0_1 : lo0 + (D1 - 1) ≤ hi0) (hCap0_3 : lo0 + (D3 - 1) ≤ hi0) :
    ∀ (fuel : ℕ) (pl1 pl3 : List (S5Op × Fin 3)),
      let F0 := (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let F1 := (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let F2 := (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      F1 + F2 ≤ fuel →
      (∀ p ∈ pl1, (p.2 = 0 ∨ p.2 = 1) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D1) →
      (∀ p ∈ pl3, (p.2 = 0 ∨ p.2 = 2) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D3) →
      F0 ≤ hi0 →
      ∃ pl1' pl3' : List (S5Op × Fin 3),
        let F0' := (pl1'.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
          (pl3'.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
        let F1' := (pl1'.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
        let F2' := (pl3'.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
        pl1'.map Prod.fst = pl1.map Prod.fst ∧ pl3'.map Prod.fst = pl3.map Prod.fst ∧
        (∀ p ∈ pl1', p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3', p.2 = 0 ∨ p.2 = 2) ∧
        F0' + F1' + F2' = F0 + F1 + F2 ∧ F0' ≤ hi0 ∧ F1' ≤ F1 ∧ F2' ≤ F2 ∧
        (lo1 ≤ F1 → lo1 ≤ F1') ∧ (lo2 ≤ F2 → lo2 ≤ F2') ∧
        (F1 < lo1 → F1' = F1) ∧ (F2 < lo2 → F2' = F2) ∧
        (lo0 ≤ F0' ∨
          ((lo1 = 0 → F1' = 0) ∧ (lo2 = 0 → F2' = 0) ∧
           F1' < lo1 + D1 ∧ F2' < lo2 + D3)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pl1 pl3 F0 F1 F2 hfuel h1 h3 hF0
    have hF1 : F1 = 0 := by clear * - hfuel; omega
    have hF2 : F2 = 0 := by clear * - hfuel; omega
    exact ⟨pl1, pl3, rfl, rfl, fun p hp => (h1 p hp).1, fun p hp => (h3 p hp).1,
      rfl, hF0, le_rfl, le_rfl, id, id, fun _ => rfl, fun _ => rfl,
      Or.inr ⟨fun _ => hF1, fun _ => hF2, by omega, by omega⟩⟩
  | succ fuel ih =>
    intro pl1 pl3 F0 F1 F2 hfuel h1 h3 hF0
    by_cases hdone : lo0 ≤ F0
    · exact ⟨pl1, pl3, rfl, rfl, fun p hp => (h1 p hp).1, fun p hp => (h3 p hp).1,
        rfl, hF0, le_rfl, le_rfl, id, id, fun _ => rfl, fun _ => rfl, Or.inl hdone⟩
    · by_cases hflip2 : (lo2 = 0 ∧ 0 < F2) ∨ (lo2 + D3 ≤ F2)
      · have hF2_pos : 0 < F2 := by rcases hflip2 with ⟨_, h⟩ | h; exact h; omega
        rcases s5_flip_one_to_0 (f_src := 2) (by decide) pl3 h3 hF2_pos with
          ⟨pl3_next, v, hv1, hvD, hfst3, hfac3, hs0_3, hsf_3, _⟩
        have h3' : ∀ p ∈ pl3_next, (p.2 = 0 ∨ p.2 = 2) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D3 := by
          intro p hp
          have hmem : p.1 ∈ pl3.map Prod.fst := hfst3 ▸ List.mem_map_of_mem hp
          rcases List.mem_map.mp hmem with ⟨q, hq, hqeq⟩
          exact ⟨hfac3 p hp, by rw [← hqeq]; exact (h3 q hq).2.1, by rw [← hqeq]; exact (h3 q hq).2.2⟩
        rcases ih pl1 pl3_next (by dsimp only [F1, F2] at hfuel ⊢; omega) h1 h3'
            (by dsimp only [F0] at hdone ⊢; omega) with
          ⟨pl1', pl3', h1f, h3f, hf1, hf3, htot, hF0', hF1le, hF2le, hlo1, hlo2, hlt1, hlt2, hexit⟩
        refine ⟨pl1', pl3', h1f, h3f.trans hfst3, hf1, hf3, by dsimp only [F0, F1, F2] at *; omega,
          hF0', hF1le, by dsimp only [F2] at *; omega, hlo1,
          fun h => hlo2 (by rcases hflip2 with ⟨hz, _⟩ | hge <;> (dsimp only [F2] at *; omega)),
          hlt1, fun h => by exfalso; rcases hflip2 with ⟨hz, _⟩ | hge <;> (dsimp only [F2] at *; omega), hexit⟩
      · by_cases hflip1 : (lo1 = 0 ∧ 0 < F1) ∨ (lo1 + D1 ≤ F1)
        · have hF1_pos : 0 < F1 := by rcases hflip1 with ⟨_, h⟩ | h; exact h; omega
          rcases s5_flip_one_to_0 (f_src := 1) (by decide) pl1 h1 hF1_pos with
            ⟨pl1_next, v, hv1, hvD, hfst1, hfac1, hs0_1, hsf_1, _⟩
          have h1' : ∀ p ∈ pl1_next, (p.2 = 0 ∨ p.2 = 1) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D1 := by
            intro p hp
            have hmem : p.1 ∈ pl1.map Prod.fst := hfst1 ▸ List.mem_map_of_mem hp
            rcases List.mem_map.mp hmem with ⟨q, hq, hqeq⟩
            exact ⟨hfac1 p hp, by rw [← hqeq]; exact (h1 q hq).2.1, by rw [← hqeq]; exact (h1 q hq).2.2⟩
          rcases ih pl1_next pl3 (by dsimp only [F1, F2] at hfuel ⊢; omega) h1' h3
              (by dsimp only [F0] at hdone ⊢; omega) with
            ⟨pl1', pl3', h1f, h3f, hf1, hf3, htot, hF0', hF1le, hF2le, hlo1, hlo2, hlt1, hlt2, hexit⟩
          refine ⟨pl1', pl3', h1f.trans hfst1, h3f, hf1, hf3, by dsimp only [F0, F1, F2] at *; omega,
            hF0', by dsimp only [F1] at *; omega, hF2le,
            fun h => hlo1 (by rcases hflip1 with ⟨hz, _⟩ | hge <;> (dsimp only [F1] at *; omega)),
            hlo2, fun h => by exfalso; rcases hflip1 with ⟨hz, _⟩ | hge <;> (dsimp only [F1] at *; omega), hlt2, hexit⟩
        · exact ⟨pl1, pl3, rfl, rfl, fun p hp => (h1 p hp).1, fun p hp => (h3 p hp).1,
            rfl, hF0, le_rfl, le_rfl, id, id, fun _ => rfl, fun _ => rfl,
            Or.inr ⟨fun h => by dsimp only [F1] at *; omega, fun h => by dsimp only [F2] at *; omega,
              by dsimp only [F1] at *; omega, by dsimp only [F2] at *; omega⟩⟩

/-- Helper for `s5_place_gt1_box`: places hub ops `ops0` into `(0, 1, 2)` meeting lower bounds
    `(need0, need1, need2)` and upper bounds `(cap0, cap1, cap2)` via `list_subset_sum_interval`
    and `s5_place_ops_3`. -/

private lemma s5_place_hub_ops_box (ops0 : List S5Op) {D0 need0 need1 need2 cap0 cap1 cap2 slack : ℕ}
    (hD0 : 1 ≤ D0) (hbd : ∀ op ∈ ops0, s5OpDF op ≤ D0)
    (hsum : cap0 + cap1 + cap2 = (ops0.map s5OpDF).sum + slack)
    (hn0 : need0 ≤ cap0) (hn1 : need1 ≤ cap1) (hn2 : need2 ≤ cap2)
    (h2D : 2 * (D0 - 1) ≤ slack)
    (hw0 : 0 < need0 → D0 - 1 ≤ cap0 - need0)
    (hw1 : 0 < need1 → D0 - 1 ≤ cap1 - need1)
    (hw2 : 0 < need2 → D0 - 1 ≤ cap2 - need2)
    (hsum0 : need0 ≤ (ops0.map s5OpDF).sum)
    (hsum1 : need1 ≤ (ops0.map s5OpDF).sum)
    (hsum2 : need2 ≤ (ops0.map s5OpDF).sum)
    (h01 : 0 < need0 → 0 < need1 → need0 + need1 + (D0 - 1) ≤ (ops0.map s5OpDF).sum)
    (h02 : 0 < need0 → 0 < need2 → need0 + need2 + (D0 - 1) ≤ (ops0.map s5OpDF).sum)
    (h12 : 0 < need1 → 0 < need2 → need1 + need2 + (D0 - 1) ≤ (ops0.map s5OpDF).sum)
    (h012 : 0 < need0 → 0 < need1 → 0 < need2 → need0 + need1 + need2 + 2 * (D0 - 1) ≤ (ops0.map s5OpDF).sum) :
    ∃ pl0 : List (S5Op × Fin 3),
      pl0.map Prod.fst = ops0 ∧
      need0 ≤ (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ∧
      (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ cap0 ∧
      need1 ≤ (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ∧
      (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ cap1 ∧
      need2 ≤ (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ∧
      (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ cap2 := by
  have hmap_const : ∀ (L : List S5Op) (f0 f : Fin 3),
      ((L.map (fun op => (op, f0))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if f0 = f then (L.map s5OpDF).sum else 0 := by
    intro L f0 f; induction L with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
  -- Extract L0 (for face 0) if need0 > 0, then L1 (for face 1) if need1 > 0, then L2 (for face 2) if need2 > 0.
  have hstep0 : ∃ L0 R0 : List S5Op,
      (L0 : Multiset S5Op) + (R0 : Multiset S5Op) = (ops0 : Multiset S5Op) ∧
      need0 ≤ (L0.map s5OpDF).sum ∧ (L0.map s5OpDF).sum ≤ cap0 ∧
      (need0 = 0 → L0 = []) ∧
      (0 < need0 → (L0.map s5OpDF).sum ≤ need0 + (D0 - 1)) := by
    by_cases h0 : need0 = 0
    · exact ⟨[], ops0, by simp, by simp; omega, by simp, fun _ => rfl, fun hp => by omega⟩
    · rcases list_subset_sum_interval ops0 (hi := cap0) hD0 hbd hsum0 (by have := hw0 (by omega); omega) with
        ⟨L0, R0, hms, h1, h2, h3⟩
      exact ⟨L0, R0, hms, h1, h2, fun hz => by omega, fun _ => h3⟩
  rcases hstep0 with ⟨L0, R0, hms0, hL0_lo, hL0_hi, hL0_z, hL0_tight⟩
  have hR0_sum : (L0.map s5OpDF).sum + (R0.map s5OpDF).sum = (ops0.map s5OpDF).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m => (m.map s5OpDF).sum) hms0
  have hR0_bd : ∀ op ∈ R0, s5OpDF op ≤ D0 := fun op hop =>
    hbd op (Multiset.mem_coe.mp (by rw [← hms0]; simp [hop]))
  have hstep1 : ∃ L1 R1 : List S5Op,
      (L1 : Multiset S5Op) + (R1 : Multiset S5Op) = (R0 : Multiset S5Op) ∧
      need1 ≤ (L1.map s5OpDF).sum ∧ (L1.map s5OpDF).sum ≤ cap1 ∧
      (need1 = 0 → L1 = []) ∧
      (0 < need1 → (L1.map s5OpDF).sum ≤ need1 + (D0 - 1)) := by
    by_cases h1 : need1 = 0
    · exact ⟨[], R0, by simp, by simp; omega, by simp, fun _ => rfl, fun hp => by omega⟩
    · have hR0_ge : need1 ≤ (R0.map s5OpDF).sum := by
        by_cases h0 : need0 = 0
        · rw [hL0_z h0] at hR0_sum; simp at hR0_sum; omega
        · have := hL0_tight (by omega); have := h01 (by omega) (by omega); omega
      rcases list_subset_sum_interval R0 (hi := cap1) hD0 hR0_bd hR0_ge (by have := hw1 (by omega); omega) with
        ⟨L1, R1, hms, ha, hb, hc⟩
      exact ⟨L1, R1, hms, ha, hb, fun hz => by omega, fun _ => hc⟩
  rcases hstep1 with ⟨L1, R1, hms1, hL1_lo, hL1_hi, hL1_z, hL1_tight⟩
  have hR1_sum : (L1.map s5OpDF).sum + (R1.map s5OpDF).sum = (R0.map s5OpDF).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m => (m.map s5OpDF).sum) hms1
  have hR1_bd : ∀ op ∈ R1, s5OpDF op ≤ D0 := fun op hop =>
    hR0_bd op (Multiset.mem_coe.mp (by rw [← hms1]; simp [hop]))
  have hstep2 : ∃ L2 R2 : List S5Op,
      (L2 : Multiset S5Op) + (R2 : Multiset S5Op) = (R1 : Multiset S5Op) ∧
      need2 ≤ (L2.map s5OpDF).sum ∧ (L2.map s5OpDF).sum ≤ cap2 := by
    by_cases h2 : need2 = 0
    · exact ⟨[], R1, by simp, by simp; omega, by simp⟩
    · have hR1_ge : need2 ≤ (R1.map s5OpDF).sum := by
        by_cases h0 : need0 = 0
        · rw [hL0_z h0] at hR0_sum; simp at hR0_sum
          by_cases h1 : need1 = 0
          · rw [hL1_z h1] at hR1_sum; simp at hR1_sum; omega
          · have := hL1_tight (by omega); have := h12 (by omega) (by omega); omega
        · have ht0 := hL0_tight (by omega)
          by_cases h1 : need1 = 0
          · rw [hL1_z h1] at hR1_sum; simp at hR1_sum
            have := h02 (by omega) (by omega); omega
          · have ht1 := hL1_tight (by omega)
            have := h012 (by omega) (by omega) (by omega); omega
      rcases list_subset_sum_interval R1 (hi := cap2) hD0 hR1_bd hR1_ge (by have := hw2 (by omega); omega) with
        ⟨L2, R2, hms, ha, hb, _⟩
      exact ⟨L2, R2, hms, ha, hb⟩
  rcases hstep2 with ⟨L2, R2, hms2, hL2_lo, hL2_hi⟩
  have hR2_sum : (L2.map s5OpDF).sum + (R2.map s5OpDF).sum = (R1.map s5OpDF).sum := by
    simpa [Multiset.map_add, Multiset.sum_add] using congrArg (fun m => (m.map s5OpDF).sum) hms2
  have hR2_bd : ∀ op ∈ R2, s5OpDF op ≤ D0 := fun op hop =>
    hR1_bd op (Multiset.mem_coe.mp (by rw [← hms2]; simp [hop]))
  rcases s5_place_ops_3 R2 (f1 := 1) (f2 := 2) (f0 := 0) (by decide) (by decide) (by decide)
      hD0 hR2_bd (cap1 := cap1 - (L1.map s5OpDF).sum) (cap2 := cap2 - (L2.map s5OpDF).sum)
      (cap0 := cap0 - (L0.map s5OpDF).sum)
      (by clear * - hsum hR0_sum hR1_sum hR2_sum hL0_hi hL1_hi hL2_hi h2D; omega) with
    ⟨plR, hplR_fst, hplR1, hplR2, hplR0⟩
  let bag := L0.map (fun op => (op, (0 : Fin 3))) ++ L1.map (fun op => (op, (1 : Fin 3))) ++
    L2.map (fun op => (op, (2 : Fin 3))) ++ plR
  have hbag_fst : (bag.map Prod.fst : Multiset S5Op) = (ops0 : Multiset S5Op) := by
    have h1 : (bag.map Prod.fst : Multiset S5Op) =
        (L0 : Multiset S5Op) + ((L1 : Multiset S5Op) + ((L2 : Multiset S5Op) + (R2 : Multiset S5Op))) := by
      simp only [bag, List.map_append, ← Multiset.coe_add, List.map_map, Function.comp_def, List.map_id', hplR_fst]
      abel
    rw [h1, hms2, hms1, hms0]
  rcases s5_pullback_ops_placed ops0 bag hbag_fst with ⟨pl0, hpl0_fst, hpl0_ms⟩
  have hpl0_sum : ∀ f : Fin 3,
      (pl0.map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      (bag.map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum := fun f => by
    simpa using congrArg (fun m : Multiset (S5Op × Fin 3) =>
      (m.map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum) hpl0_ms
  refine ⟨pl0, hpl0_fst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpl0_sum 0]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 0, hmap_const L1 1 0, hmap_const L2 2 0]; simp; omega
  · rw [hpl0_sum 0]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 0, hmap_const L1 1 0, hmap_const L2 2 0]; simp; omega
  · rw [hpl0_sum 1]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 1, hmap_const L1 1 1, hmap_const L2 2 1]; simp; omega
  · rw [hpl0_sum 1]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 1, hmap_const L1 1 1, hmap_const L2 2 1]; simp; omega
  · rw [hpl0_sum 2]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 2, hmap_const L1 1 2, hmap_const L2 2 2]; simp; omega
  · rw [hpl0_sum 2]; dsimp only [bag]; simp only [List.map_append, List.sum_append]
    rw [hmap_const L0 0 2, hmap_const L1 1 2, hmap_const L2 2 2]; simp; omega

/-- Step 1 of `s5_place_gt1_box`: initial placement of `ops1` into `{1, 0}` and `ops3` into `{2, 0}`. -/

private lemma s5_place_gt1_step1 (ops0 ops1 ops3 : List S5Op)
    {D0 D1 D3 hi0 hi1 hi2 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hD1 : 1 ≤ D1) (hD3 : 1 ≤ D3)
    (hbd1 : ∀ op ∈ ops1, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D1)
    (hbd3 : ∀ op ∈ ops3, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D3)
    (hHisum : hi0 + hi1 + hi2 =
      (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum +
      (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hCap1 : 0 < hi1 - (W0 + W1 + u0 + u1 + n0) →
      max D0 D1 - 1 ≤ W0 + W1 + u0 + u1 + n0)
    (hCap2 : 0 < hi2 - (W0 + W3 + u0 + u3 + n0) →
      max D0 D3 - 1 ≤ W0 + W3 + u0 + u3 + n0)
    (hD13_ov : hi1 < (ops1.map s5OpDF).sum → hi2 < (ops3.map s5OpDF).sum →
      min hi1 (D1 - 1) + min hi2 (D3 - 1) ≤ (ops0.map s5OpDF).sum + (W0 + W1 + W3 + u0 + u1 + u3) + n0 ∨
      ∃ pl1 pl3 : List (S5Op × Fin 3),
        pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
        (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ hi1 ∧
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ hi2 ∧
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
        hi1 - (W0 + W1 + u0 + u1 + n0) ≤ (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ∧
        hi2 - (W0 + W3 + u0 + u3 + n0) ≤ (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum)
    (hO1ov : hi1 < (ops1.map s5OpDF).sum →
      ((ops1.map s5OpDF).sum + (D1 - 1) ≤ hi0 + hi1 ∨
        ((ops1.map s5OpDF).sum ≤ hi0 ∧ hi1 ≤ W0 + W1 + u0 + u1 + n0 ∧ (ops3.map s5OpDF).sum ≤ hi2)) ∨
      ((ops3.map s5OpDF).sum ≤ hi2 ∧
        ∃ pl1 : List (S5Op × Fin 3), pl1.map Prod.fst = ops1 ∧ (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧
          (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
          (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ hi1 ∧
          hi1 - (W0 + W1 + u0 + u1 + n0) ≤ (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum))
    (hO3ov : hi2 < (ops3.map s5OpDF).sum →
      ((ops3.map s5OpDF).sum + (D3 - 1) ≤ hi0 + hi2 ∨
        ((ops3.map s5OpDF).sum ≤ hi0 ∧ hi2 ≤ W0 + W3 + u0 + u3 + n0 ∧ (ops1.map s5OpDF).sum ≤ hi1)) ∨
      ((ops1.map s5OpDF).sum ≤ hi1 ∧
        ∃ pl3 : List (S5Op × Fin 3), pl3.map Prod.fst = ops3 ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ hi2 ∧
          hi2 - (W0 + W3 + u0 + u3 + n0) ≤ (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum)) :
    let Cap1 := W0 + W1 + u0 + u1 + n0
    let Cap2 := W0 + W3 + u0 + u3 + n0
    ∃ pl1_a pl3_a : List (S5Op × Fin 3),
      pl1_a.map Prod.fst = ops1 ∧ pl3_a.map Prod.fst = ops3 ∧
      (∀ p ∈ pl1_a, (p.2 = 0 ∨ p.2 = 1) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D1) ∧
      (∀ p ∈ pl3_a, (p.2 = 0 ∨ p.2 = 2) ∧ 1 ≤ s5OpDF p.1 ∧ s5OpDF p.1 ≤ D3) ∧
      let f0_1 := (pl1_a.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let f1_1 := (pl1_a.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let f0_3 := (pl3_a.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let f2_3 := (pl3_a.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      f0_1 + f1_1 = (ops1.map s5OpDF).sum ∧ f0_3 + f2_3 = (ops3.map s5OpDF).sum ∧
      f1_1 ≤ hi1 ∧ f2_3 ≤ hi2 ∧ f0_1 + f0_3 ≤ hi0 ∧
      (0 < f0_1 → hi1 - Cap1 ≤ f1_1) ∧ (0 < f0_3 → hi2 - Cap2 ≤ f2_3) := by
  intro Cap1 Cap2
  let O1 := (ops1.map s5OpDF).sum; let O3 := (ops3.map s5OpDF).sum
  let lo1 := hi1 - Cap1; let lo2 := hi2 - Cap2
  have hmap_c : ∀ (L : List S5Op) (t f : Fin 3),
      ((L.map (fun op => (op, t))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if t = f then (L.map s5OpDF).sum else 0 := by
    intro L t f; induction L with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
  have hsum_2 : ∀ (L : List (S5Op × Fin 3)) (fa fb : Fin 3), fa ≠ fb →
      (∀ p ∈ L, p.2 = fa ∨ p.2 = fb) →
      (L.map (fun p => if p.2 = fa then s5OpDF p.1 else 0)).sum +
      (L.map (fun p => if p.2 = fb then s5OpDF p.1 else 0)).sum = (L.map (fun p => s5OpDF p.1)).sum := by
    intro L fa fb hne hL; induction L with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons]
      have ihr := ih (fun q hq => hL q (by simp [hq]))
      rcases hL a (by simp) with ha | hb
      · simp only [ha, ↓reduceIte, hne]; omega
      · simp only [hb, ↓reduceIte, hne.symm]; omega
  by_cases h1le : O1 ≤ hi1
  · by_cases h3le : O3 ≤ hi2
    · refine ⟨ops1.map (fun op => (op, 1)), ops3.map (fun op => (op, 2)),
        by simp [Function.comp_def], by simp [Function.comp_def],
        fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd1 op hop⟩,
        fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd3 op hop⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hmap_c]; simp
      · simp only [hmap_c]; simp
      · simp only [hmap_c]; simpa [O1] using h1le
      · simp only [hmap_c]; simpa [O3] using h3le
      · simp only [hmap_c]; simp
      · simp only [hmap_c]; simp
      · simp only [hmap_c]; simp
    · rcases hO3ov (by omega) with (h3ov | ⟨h3hi0, hhi2_le, _⟩) | ⟨_, pl3, hfst3, hfac3, h0le, h2le, h2lo⟩
      · rcases s5_place_ops_2 ops3 (f_pref := 2) (f_alt := 0) (by decide) hD3 (fun op hop => (hbd3 op hop).2)
            (cap_pref := hi2) (cap_alt := hi0) (by clear * - h3ov; omega) with ⟨pl3, hfst3, hfac3, h2le, h0le, htight⟩
        have hsum3 : (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O3 := by
          rw [hsum_2 pl3 0 2 (by decide) (fun p hp => (hfac3 p hp).symm)]
          dsimp only [O3]; rw [← hfst3, List.map_map]; rfl
        refine ⟨ops1.map (fun op => (op, 1)), pl3, by simp [Function.comp_def], hfst3,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd1 op hop⟩,
          fun p hp => ⟨(hfac3 p hp).symm, hbd3 p.1 (hfst3 ▸ List.mem_map_of_mem hp)⟩,
          by simp only [hmap_c]; simp, hsum3, by simp only [hmap_c]; simpa [O1] using h1le, h2le,
          by simp only [hmap_c]; simpa using h0le, by simp only [hmap_c]; simp,
          fun hpos => by
            have ht := htight.resolve_left (by clear * - hpos; omega)
            by_cases hlo2z : lo2 = 0
            · clear * - hlo2z; dsimp only [lo2, Cap2] at hlo2z ⊢; omega
            · have := hCap2 (by dsimp only [lo2, Cap2] at hlo2z; omega)
              clear * - ht this hD3; omega⟩
      · refine ⟨ops1.map (fun op => (op, 1)), ops3.map (fun op => (op, 0)),
          by simp [Function.comp_def], by simp [Function.comp_def],
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd1 op hop⟩,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inl rfl, hbd3 op hop⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simpa [O1] using h1le
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simpa using h3hi0
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simp [Cap2]; clear * - hhi2_le; omega
      · have hsum3 : (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O3 := by
          rw [hsum_2 pl3 0 2 (by decide) hfac3]; dsimp only [O3]; rw [← hfst3, List.map_map]; rfl
        refine ⟨ops1.map (fun op => (op, 1)), pl3, by simp [Function.comp_def], hfst3,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd1 op hop⟩,
          fun p hp => ⟨hfac3 p hp, hbd3 p.1 (hfst3 ▸ List.mem_map_of_mem hp)⟩,
          by simp only [hmap_c]; simp, hsum3, by simp only [hmap_c]; simpa [O1] using h1le, h2le,
          by simp only [hmap_c]; simpa using h0le, by simp only [hmap_c]; simp, fun _ => h2lo⟩
  · by_cases h3le : O3 ≤ hi2
    · rcases hO1ov (by omega) with (h1ov | ⟨h1hi0, hhi1_le, _⟩) | ⟨_, pl1, hfst1, hfac1, h0le, h1le', h1lo⟩
      · rcases s5_place_ops_2 ops1 (f_pref := 1) (f_alt := 0) (by decide) hD1 (fun op hop => (hbd1 op hop).2)
            (cap_pref := hi1) (cap_alt := hi0) (by clear * - h1ov; omega) with ⟨pl1, hfst1, hfac1, h1le', h0le, htight⟩
        have hsum1 : (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum = O1 := by
          rw [hsum_2 pl1 0 1 (by decide) (fun p hp => (hfac1 p hp).symm)]
          dsimp only [O1]; rw [← hfst1, List.map_map]; rfl
        refine ⟨pl1, ops3.map (fun op => (op, 2)), hfst1, by simp [Function.comp_def],
          fun p hp => ⟨(hfac1 p hp).symm, hbd1 p.1 (hfst1 ▸ List.mem_map_of_mem hp)⟩,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd3 op hop⟩,
          hsum1, by simp only [hmap_c]; simp, h1le', by simp only [hmap_c]; simpa [O3] using h3le,
          by simp only [hmap_c]; simpa using h0le,
          fun hpos => by
            have ht := htight.resolve_left (by clear * - hpos; omega)
            by_cases hlo1z : lo1 = 0
            · clear * - hlo1z; dsimp only [lo1, Cap1] at hlo1z ⊢; omega
            · have := hCap1 (by dsimp only [lo1, Cap1] at hlo1z; omega)
              clear * - ht this hD1; omega,
          by simp only [hmap_c]; simp⟩
      · refine ⟨ops1.map (fun op => (op, 0)), ops3.map (fun op => (op, 2)),
          by simp [Function.comp_def], by simp [Function.comp_def],
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inl rfl, hbd1 op hop⟩,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd3 op hop⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simp
        · simp only [hmap_c]; simpa [O3] using h3le
        · simp only [hmap_c]; simpa using h1hi0
        · simp only [hmap_c]; simp [Cap1]; clear * - hhi1_le; omega
        · simp only [hmap_c]; simp
      · have hsum1 : (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum = O1 := by
          rw [hsum_2 pl1 0 1 (by decide) hfac1]; dsimp only [O1]; rw [← hfst1, List.map_map]; rfl
        refine ⟨pl1, ops3.map (fun op => (op, 2)), hfst1, by simp [Function.comp_def],
          fun p hp => ⟨hfac1 p hp, hbd1 p.1 (hfst1 ▸ List.mem_map_of_mem hp)⟩,
          fun p hp => by rcases List.mem_map.mp hp with ⟨op, hop, rfl⟩; exact ⟨Or.inr rfl, hbd3 op hop⟩,
          hsum1, by simp only [hmap_c]; simp, h1le', by simp only [hmap_c]; simpa [O3] using h3le,
          by simp only [hmap_c]; simpa using h0le, fun _ => h1lo, by simp only [hmap_c]; simp⟩
    · rcases hD13_ov (by clear * - h1le; omega) (by clear * - h3le; omega) with hd13 |
          ⟨pl1, pl3, hfst1, hfst3, hfac1, hfac3, h1le', h2le', h0le, h1lo, h2lo⟩
      · have h1ov : O1 + (D1 - 1) ≤ hi0 + hi1 := by
          rcases hO1ov (by clear * - h1le; omega) with (h | ⟨_, _, h⟩) | ⟨h, _⟩
          · exact h
          · exfalso; clear * - h3le h; omega
          · exfalso; clear * - h3le h; omega
        have h3ov : O3 + (D3 - 1) ≤ hi0 + hi2 := by
          rcases hO3ov (by clear * - h3le; omega) with (h | ⟨_, _, h⟩) | ⟨h, _⟩
          · exact h
          · exfalso; clear * - h1le h; omega
          · exfalso; clear * - h1le h; omega
        rcases s5_place_ops_2 ops1 (f_pref := 1) (f_alt := 0) (by decide) hD1 (fun op hop => (hbd1 op hop).2)
            (cap_pref := hi1) (cap_alt := hi0) (by clear * - h1ov; omega) with ⟨pl1, hfst1, hfac1, h1le', h0le1, htight1⟩
        rcases s5_place_ops_2 ops3 (f_pref := 2) (f_alt := 0) (by decide) hD3 (fun op hop => (hbd3 op hop).2)
            (cap_pref := hi2) (cap_alt := hi0) (by clear * - h3ov; omega) with ⟨pl3, hfst3, hfac3, h2le', h0le3, htight3⟩
        have hsum1 : (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum = O1 := by
          rw [hsum_2 pl1 0 1 (by decide) (fun p hp => (hfac1 p hp).symm)]
          dsimp only [O1]; rw [← hfst1, List.map_map]; rfl
        have hsum3 : (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O3 := by
          rw [hsum_2 pl3 0 2 (by decide) (fun p hp => (hfac3 p hp).symm)]
          dsimp only [O3]; rw [← hfst3, List.map_map]; rfl
        have ht1 := htight1.resolve_left (by clear * - h1le hsum1 h1le'; omega)
        have ht3 := htight3.resolve_left (by clear * - h3le hsum3 h2le'; omega)
        refine ⟨pl1, pl3, hfst1, hfst3,
          fun p hp => ⟨(hfac1 p hp).symm, hbd1 p.1 (hfst1 ▸ List.mem_map_of_mem hp)⟩,
          fun p hp => ⟨(hfac3 p hp).symm, hbd3 p.1 (hfst3 ▸ List.mem_map_of_mem hp)⟩,
          hsum1, hsum3, h1le', h2le',
          by dsimp only [O1, O3] at *; clear * - hsum1 hsum3 ht1 ht3 h1le' h2le' hHisum hd13; omega,
          fun _ => by
            by_cases hlo1z : lo1 = 0
            · clear * - hlo1z; dsimp only [lo1, Cap1] at hlo1z ⊢; omega
            · have := hCap1 (by dsimp only [lo1, Cap1] at hlo1z; omega); clear * - ht1 this hD1; omega,
          fun _ => by
            by_cases hlo2z : lo2 = 0
            · clear * - hlo2z; dsimp only [lo2, Cap2] at hlo2z ⊢; omega
            · have := hCap2 (by dsimp only [lo2, Cap2] at hlo2z; omega); clear * - ht3 this hD3; omega⟩
      · have hsum1 : (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum = O1 := by
          rw [hsum_2 pl1 0 1 (by decide) hfac1]; dsimp only [O1]; rw [← hfst1, List.map_map]; rfl
        have hsum3 : (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
            (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O3 := by
          rw [hsum_2 pl3 0 2 (by decide) hfac3]; dsimp only [O3]; rw [← hfst3, List.map_map]; rfl
        refine ⟨pl1, pl3, hfst1, hfst3,
          fun p hp => ⟨hfac1 p hp, hbd1 p.1 (hfst1 ▸ List.mem_map_of_mem hp)⟩,
          fun p hp => ⟨hfac3 p hp, hbd3 p.1 (hfst3 ▸ List.mem_map_of_mem hp)⟩,
          hsum1, hsum3, h1le', h2le', h0le, fun _ => h1lo, fun _ => h2lo⟩

/-- Complete 5-step gap-free box placement theorem for `≥ 2`-ops on hub (`ops0`),
    Path 1 (`ops1`), and Path 3 (`ops3`). -/

private lemma s5_place_gt1_box (ops0 ops1 ops3 : List S5Op)
    {D0 D1 D3 hi0 hi1 hi2 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hD0 : 1 ≤ D0) (hD1 : 1 ≤ D1) (hD3 : 1 ≤ D3)
    (hbd0 : ∀ op ∈ ops0, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D0)
    (hbd1 : ∀ op ∈ ops1, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D1)
    (hbd3 : ∀ op ∈ ops3, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ D3)
    (hHisum : hi0 + hi1 + hi2 =
      (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum +
      (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hB1 : (ops1.map s5OpDF).sum + W1 + u1 ≤ hi0 + hi1)
    (hB3 : (ops3.map s5OpDF).sum + W3 + u3 ≤ hi0 + hi2)
    (hn0_lt : n0 < hi1 + hi2)
    (hCap0 : 0 < hi0 - (W0 + W1 + W3 + u0 + u1 + u3) →
      max D0 (max D1 D3) - 1 ≤ W0 + W1 + W3 + u0 + u1 + u3)
    (hCap1 : 0 < hi1 - (W0 + W1 + u0 + u1 + n0) →
      max D0 D1 - 1 ≤ W0 + W1 + u0 + u1 + n0)
    (hCap2 : 0 < hi2 - (W0 + W3 + u0 + u3 + n0) →
      max D0 D3 - 1 ≤ W0 + W3 + u0 + u3 + n0)
    (h2D0 : 2 * (D0 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hD13_ov : hi1 < (ops1.map s5OpDF).sum → hi2 < (ops3.map s5OpDF).sum →
      min hi1 (D1 - 1) + min hi2 (D3 - 1) ≤ (ops0.map s5OpDF).sum + (W0 + W1 + W3 + u0 + u1 + u3) + n0 ∨
      ∃ pl1 pl3 : List (S5Op × Fin 3),
        pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
        (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ hi1 ∧
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ hi2 ∧
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
        hi1 - (W0 + W1 + u0 + u1 + n0) ≤ (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ∧
        hi2 - (W0 + W3 + u0 + u3 + n0) ≤ (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum)
    (hD13 : (D1 - 1) + (D3 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0)
    (hD03 : (D0 - 1) + (D3 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0)
    (hD01 : (D0 - 1) + (D1 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0)
    (h3b : 0 < hi1 - (W0 + W1 + u0 + u1 + n0) → 0 < hi2 - (W0 + W3 + u0 + u3 + n0) →
      D0 - 1 ≤ hi0 + W0 + u0 + n0)
    (hO1ov : hi1 < (ops1.map s5OpDF).sum →
      ((ops1.map s5OpDF).sum + (D1 - 1) ≤ hi0 + hi1 ∨
        ((ops1.map s5OpDF).sum ≤ hi0 ∧ hi1 ≤ W0 + W1 + u0 + u1 + n0 ∧ (ops3.map s5OpDF).sum ≤ hi2)) ∨
      ((ops3.map s5OpDF).sum ≤ hi2 ∧
        ∃ pl1 : List (S5Op × Fin 3), pl1.map Prod.fst = ops1 ∧ (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧
          (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
          (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum ≤ hi1 ∧
          hi1 - (W0 + W1 + u0 + u1 + n0) ≤ (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum))
    (hO3ov : hi2 < (ops3.map s5OpDF).sum →
      ((ops3.map s5OpDF).sum + (D3 - 1) ≤ hi0 + hi2 ∨
        ((ops3.map s5OpDF).sum ≤ hi0 ∧ hi2 ≤ W0 + W3 + u0 + u3 + n0 ∧ (ops1.map s5OpDF).sum ≤ hi1)) ∨
      ((ops1.map s5OpDF).sum ≤ hi1 ∧
        ∃ pl3 : List (S5Op × Fin 3), pl3.map Prod.fst = ops3 ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum ≤ hi0 ∧
          (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum ≤ hi2 ∧
          hi2 - (W0 + W3 + u0 + u3 + n0) ≤ (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum))
    (h4a : hi1 ≤ W0 + W1 + u0 + u1 + n0 → 0 < hi2 - (W0 + W3 + u0 + u3 + n0) →
      0 < hi0 - (W0 + W1 + W3 + u0 + u1 + u3) →
      max D0 D3 - 1 ≤ hi1 + W0 + W3 + u0 + u3)
    (h4b : hi2 ≤ W0 + W3 + u0 + u3 + n0 → 0 < hi1 - (W0 + W1 + u0 + u1 + n0) →
      0 < hi0 - (W0 + W1 + W3 + u0 + u1 + u3) →
      max D0 D1 - 1 ≤ hi2 + W0 + W1 + u0 + u1) :
    let Cap0 := W0 + W1 + W3 + u0 + u1 + u3
    let Cap1 := W0 + W1 + u0 + u1 + n0
    let Cap2 := W0 + W3 + u0 + u3 + n0
    ∃ pl0 pl1 pl3 : List (S5Op × Fin 3),
      pl0.map Prod.fst = ops0 ∧ pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
      (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
      let F0 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let F1 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum +
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let F2 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      F0 + F1 + F2 = (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum ∧
      hi0 - Cap0 ≤ F0 ∧ F0 ≤ hi0 ∧
      hi1 - Cap1 ≤ F1 ∧ F1 ≤ hi1 ∧
      hi2 - Cap2 ≤ F2 ∧ F2 ≤ hi2 := by
  intro Cap0 Cap1 Cap2
  let O0 := (ops0.map s5OpDF).sum
  let O1 := (ops1.map s5OpDF).sum
  let O3 := (ops3.map s5OpDF).sum
  let lo0 := hi0 - Cap0
  let lo1 := hi1 - Cap1
  let lo2 := hi2 - Cap2
  rcases s5_place_gt1_step1 ops0 ops1 ops3 (D0 := D0) hD1 hD3 hbd1 hbd3 hHisum hCap1 hCap2 hD13_ov hO1ov hO3ov with
    ⟨pl1_a, pl3_a, hfst1a, hfst3a, hv1a, hv3a, hs1a, hs3a, hf1a, hf2a, hf0a, hov1, hov3⟩
  have hstep2 : ∃ pl1 pl3 : List (S5Op × Fin 3),
      pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
      (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
      let F0 := (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let F1 := (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let F2 := (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      F0 + F1 + F2 = O1 + O3 ∧ F0 ≤ hi0 ∧ F1 ≤ hi1 ∧ F2 ≤ hi2 ∧
      (F1 < lo1 → F1 = O1) ∧ (F2 < lo2 → F2 = O3) ∧
      (lo0 ≤ F0 ∨ ((lo1 = 0 → F1 = 0) ∧ (lo2 = 0 → F2 = 0) ∧ F1 < lo1 + D1 ∧ F2 < lo2 + D3)) := by
    by_cases hlo0z : lo0 = 0
    · refine ⟨pl1_a, pl3_a, hfst1a, hfst3a, fun p hp => (hv1a p hp).1, fun p hp => (hv3a p hp).1,
        by omega, hf0a, hf1a, hf2a,
        fun hlt => by
          have hz : (pl1_a.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum = 0 := by
            by_contra hp; have := hov1 (by omega); omega
          omega,
        fun hlt => by
          have hz : (pl3_a.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum = 0 := by
            by_contra hp; have := hov3 (by omega); omega
          omega,
        Or.inl (by omega)⟩
    · have hC0_bd := hCap0 (by dsimp only [lo0, Cap0] at hlo0z; omega)
      rcases s5_shift_face_to_0 (D1 := D1) (D3 := D3) (lo0 := lo0) (hi0 := hi0) (lo1 := lo1) (lo2 := lo2)
          hD1 hD3
          (by dsimp only [lo0, Cap0] at hlo0z ⊢; clear * - hlo0z hC0_bd hD1; omega)
          (by dsimp only [lo0, Cap0] at hlo0z ⊢; clear * - hlo0z hC0_bd hD3; omega)
          _ pl1_a pl3_a le_rfl hv1a hv3a hf0a with
        ⟨pl1, pl3, h1f, h3f, hf1, hf3, htot, hF0', hF1le, hF2le, hlo1p, hlo2p, hlt1, hlt2, hexit⟩
      refine ⟨pl1, pl3, h1f.trans hfst1a, h3f.trans hfst3a, hf1, hf3, by omega, hF0', by omega, by omega, ?_, ?_, hexit⟩
      · intro hlt
        have hprev : (pl1_a.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum < lo1 := by
          by_contra hge; exact absurd (hlo1p (by omega)) (by omega)
        have hz : (pl1_a.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum = 0 := by
          by_contra hp; have := hov1 (by omega); omega
        rw [hlt1 hprev]; omega
      · intro hlt
        have hprev : (pl3_a.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum < lo2 := by
          by_contra hge; exact absurd (hlo2p (by omega)) (by omega)
        have hz : (pl3_a.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum = 0 := by
          by_contra hp; have := hov3 (by omega); omega
        rw [hlt2 hprev]; omega
  rcases hstep2 with ⟨pl1, pl3, hfst1, hfst3, hfac1, hfac3, htot13, hF0_le, hF1_le, hF2_le, hF1_lt, hF2_lt, hexit⟩
  let F0_i := (pl1.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
    (pl3.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum
  let F1_i := (pl1.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum
  let F2_i := (pl3.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum
  let need0 := lo0 - F0_i
  let need1 := lo1 - F1_i
  let need2 := lo2 - F2_i
  let cap0 := hi0 - F0_i
  let cap1 := hi1 - F1_i
  let cap2 := hi2 - F2_i
  have hsum_caps : cap0 + cap1 + cap2 = O0 + (Cap0 + n0) := by
    clear * - hHisum htot13 hF0_le hF1_le hF2_le
    dsimp only [cap0, cap1, cap2, F0_i, F1_i, F2_i, O0, O1, O3, Cap0] at *; omega
  have hneed0_le : need0 ≤ O0 := by
    by_cases hz : need0 = 0; · clear * - hz; omega
    rcases hexit with hdone | ⟨hlo1z, hlo2z, hF1lt, hF2lt⟩
    · clear * - hz hdone; dsimp only [need0] at hz; omega
    · by_cases h1 : lo1 = 0
      · by_cases h2 : lo2 = 0
        · have hf1z := hlo1z h1; have hf2z := hlo2z h2
          clear * - hz htot13 hf1z hf2z hHisum hn0_lt
          dsimp only [need0, lo0, Cap0, F0_i, O0, O1, O3] at *; omega
        · have hf1z := hlo1z h1
          have h4 := h4a (by clear * - h1; dsimp only [lo1, Cap1] at h1; omega)
            (by clear * - h2; dsimp only [lo2, Cap2] at h2; omega)
            (by clear * - hz; dsimp only [need0, lo0, Cap0] at hz; omega)
          clear * - hz h2 htot13 hf1z hF2lt hHisum h4 hD3
          dsimp only [need0, lo0, lo2, Cap0, Cap2, F0_i, O0, O1, O3] at *; omega
      · by_cases h2 : lo2 = 0
        · have hf2z := hlo2z h2
          have h4 := h4b (by clear * - h2; dsimp only [lo2, Cap2] at h2; omega)
            (by clear * - h1; dsimp only [lo1, Cap1] at h1; omega)
            (by clear * - hz; dsimp only [need0, lo0, Cap0] at hz; omega)
          clear * - hz h1 htot13 hf2z hF1lt hHisum h4 hD1
          dsimp only [need0, lo0, lo1, Cap0, Cap1, F0_i, O0, O1, O3] at *; omega
        · clear * - hz h1 h2 htot13 hF1lt hF2lt hHisum hD13 hD1 hD3
          dsimp only [need0, lo0, lo1, lo2, Cap0, Cap1, Cap2, F0_i, O0, O1, O3] at *; omega
  have hneed1_le : need1 ≤ O0 := by
    by_cases hz : need1 = 0; · clear * - hz; omega
    have h1eq := hF1_lt (by clear * - hz; dsimp only [need1] at hz; omega)
    clear * - hz h1eq hHisum hB3
    dsimp only [need1, lo1, Cap1, F1_i, O0, O1] at *; omega
  have hneed2_le : need2 ≤ O0 := by
    by_cases hz : need2 = 0; · clear * - hz; omega
    have h2eq := hF2_lt (by clear * - hz; dsimp only [need2] at hz; omega)
    clear * - hz h2eq hHisum hB1
    dsimp only [need2, lo2, Cap2, F2_i, O0, O3] at *; omega
  have h01 : 0 < need0 → 0 < need1 → need0 + need1 + (D0 - 1) ≤ O0 := by
    intro hn0' hn1'
    rcases hexit with hdone | ⟨_, hlo2z, _, hF2lt⟩
    · clear * - hn0' hdone; dsimp only [need0] at hn0'; omega
    · by_cases h2 : lo2 = 0
      · have hf2z := hlo2z h2
        have h4 := h4b (by clear * - h2; dsimp only [lo2, Cap2] at h2; omega)
          (by clear * - hn1'; dsimp only [need1, lo1, Cap1] at hn1'; omega)
          (by clear * - hn0'; dsimp only [need0, lo0, Cap0] at hn0'; omega)
        clear * - hn0' hn1' htot13 hf2z hHisum h4 hF0_le hF1_le hF2_le hD0
        dsimp only [need0, need1, lo0, lo1, Cap0, Cap1, F0_i, F1_i, O0, O1, O3] at *; omega
      · clear * - hn0' hn1' h2 htot13 hF2lt hHisum hD03 hF0_le hF1_le hF2_le hD0 hD3
        dsimp only [need0, need1, lo0, lo1, lo2, Cap0, Cap1, Cap2, F0_i, F1_i, O0, O1, O3] at *; omega
  have h02 : 0 < need0 → 0 < need2 → need0 + need2 + (D0 - 1) ≤ O0 := by
    intro hn0' hn2'
    rcases hexit with hdone | ⟨hlo1z, _, hF1lt, _⟩
    · clear * - hn0' hdone; dsimp only [need0] at hn0'; omega
    · by_cases h1 : lo1 = 0
      · have hf1z := hlo1z h1
        have h4 := h4a (by clear * - h1; dsimp only [lo1, Cap1] at h1; omega)
          (by clear * - hn2'; dsimp only [need2, lo2, Cap2] at hn2'; omega)
          (by clear * - hn0'; dsimp only [need0, lo0, Cap0] at hn0'; omega)
        clear * - hn0' hn2' htot13 hf1z hHisum h4 hF0_le hF1_le hF2_le hD0
        dsimp only [need0, need2, lo0, lo2, Cap0, Cap2, F0_i, F2_i, O0, O1, O3] at *; omega
      · clear * - hn0' hn2' h1 htot13 hF1lt hHisum hD01 hF0_le hF1_le hF2_le hD0 hD1
        dsimp only [need0, need2, lo0, lo1, lo2, Cap0, Cap1, Cap2, F0_i, F2_i, O0, O1, O3] at *; omega
  have h12 : 0 < need1 → 0 < need2 → need1 + need2 + (D0 - 1) ≤ O0 := by
    intro hn1' hn2'
    have h1eq := hF1_lt (by clear * - hn1'; dsimp only [need1] at hn1'; omega)
    have h2eq := hF2_lt (by clear * - hn2'; dsimp only [need2] at hn2'; omega)
    have h3 := h3b (by clear * - hn1'; dsimp only [need1, lo1, Cap1] at hn1'; omega)
      (by clear * - hn2'; dsimp only [need2, lo2, Cap2] at hn2'; omega)
    clear * - hn1' hn2' htot13 h1eq h2eq hHisum h3
    dsimp only [need1, need2, lo1, lo2, Cap1, Cap2, F1_i, F2_i, O0, O1, O3] at *; omega
  have h012 : 0 < need0 → 0 < need1 → 0 < need2 → need0 + need1 + need2 + 2 * (D0 - 1) ≤ O0 := by
    intro hn0' hn1' hn2'
    clear * - htot13 hHisum h2D0 hn0' hn1' hn2'
    dsimp only [need0, need1, need2, lo0, lo1, lo2, Cap0, Cap1, Cap2, F0_i, F1_i, F2_i, O0, O1, O3] at *; omega
  rcases s5_place_hub_ops_box ops0 (D0 := D0) (need0 := need0) (need1 := need1) (need2 := need2)
      (cap0 := cap0) (cap1 := cap1) (cap2 := cap2) (slack := Cap0 + n0)
      hD0 (fun op hop => (hbd0 op hop).2) hsum_caps
      (by clear * -; dsimp only [need0, cap0, lo0]; omega)
      (by clear * -; dsimp only [need1, cap1, lo1]; omega)
      (by clear * -; dsimp only [need2, cap2, lo2]; omega)
      h2D0
      (fun h => by have := hCap0 (by clear * - h; dsimp only [need0, lo0, Cap0] at h; omega); clear * - h this; dsimp only [need0, cap0, lo0, Cap0] at h ⊢; omega)
      (fun h => by have := hCap1 (by clear * - h; dsimp only [need1, lo1, Cap1] at h; omega); clear * - h this; dsimp only [need1, cap1, lo1, Cap1] at h ⊢; omega)
      (fun h => by have := hCap2 (by clear * - h; dsimp only [need2, lo2, Cap2] at h; omega); clear * - h this; dsimp only [need2, cap2, lo2, Cap2] at h ⊢; omega)
      hneed0_le hneed1_le hneed2_le h01 h02 h12 h012 with
    ⟨pl0, hfst0, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
  have hsum_pl0 : (pl0.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
      (pl0.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum +
      (pl0.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = O0 := by
    have h3 : ∀ L : List (S5Op × Fin 3),
        (L.map (fun p => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (L.map (fun p => if p.2 = 1 then s5OpDF p.1 else 0)).sum +
        (L.map (fun p => if p.2 = 2 then s5OpDF p.1 else 0)).sum = (L.map (fun p => s5OpDF p.1)).sum := by
      intro L; induction L with | nil => simp | cons a r ih =>
        rcases a with ⟨op, f⟩; simp only [List.map_cons, List.sum_cons]
        fin_cases f <;> simp <;> omega
    rw [h3 pl0]; dsimp only [O0]; rw [← hfst0, List.map_map]; rfl
  refine ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, hfac1, hfac3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hsum_pl0 htot13; dsimp only [O0, O1, O3] at hsum_pl0 htot13 ⊢; omega
  · clear * - h0lo; dsimp only [need0, lo0, Cap0, F0_i] at h0lo ⊢; omega
  · clear * - h0hi hF0_le; dsimp only [cap0, F0_i] at h0hi ⊢; omega
  · clear * - h1lo; dsimp only [need1, lo1, Cap1, F1_i] at h1lo ⊢; omega
  · clear * - h1hi hF1_le; dsimp only [cap1, F1_i] at h1hi ⊢; omega
  · clear * - h2lo; dsimp only [need2, lo2, Cap2, F2_i] at h2lo ⊢; omega
  · clear * - h2hi hF2_le; dsimp only [cap2, F2_i] at h2hi ⊢; omega



/-- Clean `pairXY` step: applies `S5Op.attachC y []` to `b_cur[0]` and `S5Op.attachW x []` to
    `c_in[0]` popping `b_cur[jb]` (`ops = []`) and `c_in[jc]` (`ops = []`), adding only `1`-ops. -/

private def s5TwoBinRun {α : Type*} (cost : α → ℕ) (cap1_len cap1_sum cap3_len cap3_sum : ℕ)
    (choose1 : List α → List α → α → Bool) :
    List α → List α → List α → Option (List α × List α)
  | [], P1, P3 => some (P1, P3)
  | u :: rest, P1, P3 =>
    let can1 := P1.length + 1 ≤ cap1_len ∧ (P1.map cost).sum + cost u ≤ cap1_sum
    let can3 := P3.length + 1 ≤ cap3_len ∧ (P3.map cost).sum + cost u ≤ cap3_sum
    if can1 ∧ can3 then
      if choose1 P1 P3 u then s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest (u :: P1) P3
      else s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest P1 (u :: P3)
    else if can1 then
      s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest (u :: P1) P3
    else if can3 then
      s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest P1 (u :: P3)
    else none


private lemma s5TwoBinRun_sound {α : Type*} (cost : α → ℕ) (l1 s1 l3 s3 : ℕ)
    (choose1 : List α → List α → α → Bool) :
    ∀ (L P1 P3 : List α),
      P1.length ≤ l1 → (P1.map cost).sum ≤ s1 →
      P3.length ≤ l3 → (P3.map cost).sum ≤ s3 →
      (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 L P1 P3 = some (P1', P3') →
        (P1' : Multiset α) + (P3' : Multiset α) = (L : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
        P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧
        P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
      (s5TwoBinRun cost l1 s1 l3 s3 choose1 L P1 P3 = none →
        ∃ (v : α) (pref suf Q1 Q3 : List α),
          L = pref ++ v :: suf ∧
          (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧
          Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
          ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
          ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
  intro L
  induction L with
  | nil =>
    intro P1 P3 hl1 hs1 hl3 hs3
    constructor
    · intro P1' P3' h; simp only [s5TwoBinRun, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, hl1, hs1, hl3, hs3⟩
    · intro h; simp [s5TwoBinRun] at h
  | cons u rest ih =>
    intro P1 P3 hl1 hs1 hl3 hs3
    have hstep1 : ∀ (h1 : P1.length + 1 ≤ l1 ∧ (P1.map cost).sum + cost u ≤ s1),
        (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 rest (u :: P1) P3 = some (P1', P3') →
          (P1' : Multiset α) + (P3' : Multiset α) =
            ((u :: rest : List α) : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧ P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
        (s5TwoBinRun cost l1 s1 l3 s3 choose1 rest (u :: P1) P3 = none →
          ∃ (v : α) (pref suf Q1 Q3 : List α),
            u :: rest = pref ++ v :: suf ∧
            (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
            Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧ Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
            ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
            ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
      intro h1
      have hih := ih (u :: P1) P3 (by simp; omega) (by simp; omega) hl3 hs3
      refine ⟨fun P1' P3' hs => ?_, fun hn => ?_⟩
      · rcases hih.1 P1' P3' hs with ⟨hms, a, b, c, d⟩
        refine ⟨?_, a, b, c, d⟩; rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      · rcases hih.2 hn with ⟨v, pref, suf, Q1, Q3, hsp, hms, a, b, c, d, e, f⟩
        refine ⟨v, u :: pref, suf, Q1, Q3, by simp [hsp], ?_, a, b, c, d, e, f⟩
        rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    have hstep3 : ∀ (h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3),
        (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 rest P1 (u :: P3) = some (P1', P3') →
          (P1' : Multiset α) + (P3' : Multiset α) =
            ((u :: rest : List α) : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧ P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
        (s5TwoBinRun cost l1 s1 l3 s3 choose1 rest P1 (u :: P3) = none →
          ∃ (v : α) (pref suf Q1 Q3 : List α),
            u :: rest = pref ++ v :: suf ∧
            (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
            Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧ Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
            ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
            ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
      intro h3
      have hih := ih P1 (u :: P3) hl1 hs1 (by simp; omega) (by simp; omega)
      refine ⟨fun P1' P3' hs => ?_, fun hn => ?_⟩
      · rcases hih.1 P1' P3' hs with ⟨hms, a, b, c, d⟩
        refine ⟨?_, a, b, c, d⟩; rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      · rcases hih.2 hn with ⟨v, pref, suf, Q1, Q3, hsp, hms, a, b, c, d, e, f⟩
        refine ⟨v, u :: pref, suf, Q1, Q3, by simp [hsp], ?_, a, b, c, d, e, f⟩
        rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    simp only [s5TwoBinRun]
    by_cases h1 : P1.length + 1 ≤ l1 ∧ (P1.map cost).sum + cost u ≤ s1
    · by_cases h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, and_self, ↓reduceIte]
        by_cases hc : choose1 P1 P3 u = true
        · simp only [hc, ↓reduceIte]; exact hstep1 h1
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hstep3 h3
      · simp only [h1, h3, and_false, ↓reduceIte]; exact hstep1 h1
    · by_cases h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, false_and, ↓reduceIte]; exact hstep3 h3
      · simp only [h1, h3, and_self, ↓reduceIte]
        exact ⟨fun _ _ h => by simp at h, fun _ => ⟨u, [], rest, P1, P3, rfl, by simp, hl1, hs1, hl3, hs3, h1, h3⟩⟩

/-- Exact universal 2-bin greedy theorem for Origin A1 (`M + 1 ≤ t`, `M ≤ p + q - 2`):
    succeeds for ANY tie-breaking rule `choose1` except the single `M = 4, p = q = t` symmetric case. -/

private lemma s5_2bin_greedy {M p q t C0 O0 u0 W0 n0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hC0 : C0 = t - M)
    (cost : Fin (M - 1) → ℕ) (nt : List (Fin (M - 1)))
    (hnt_pw : List.Pairwise (fun a b => cost a ≥ cost b) nt)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_leB : ∀ u ∈ nt, cost u ≤ C0 + q - 1)
    (hnt_len : nt.length + n0 = M - 1)
    (hnt_sum : (nt.map cost).sum + n0 + (O0 + u0 + W0) = (p - 1) + (q - 1) + C0)
    (choose1 : List (Fin (M - 1)) → List (Fin (M - 1)) → Fin (M - 1) → Bool) :
    (∃ P1 P3 : List (Fin (M - 1)),
      (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      P1.length ≤ p - 1 ∧ (P1.map cost).sum ≤ C0 + p - 1 ∧
      P3.length ≤ q - 1 ∧ (P3.map cost).sum ≤ C0 + q - 1 ∧
      s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] [] = some (P1, P3)) ∨
    (M = 4 ∧ p = q ∧ q = t ∧ O0 + u0 + W0 = 0 ∧ n0 = 0 ∧ ∀ u ∈ nt, cost u = t - 2) := by
  have hC0_1 : 1 ≤ C0 := by clear * - hMt1 hC0; omega
  have hsound := s5TwoBinRun_sound cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] []
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  cases hrun : s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] [] with
  | some res =>
    rcases res with ⟨P1, P3⟩
    rcases hsound.1 P1 P3 hrun with ⟨hms, hl1, hs1, hl3, hs3⟩
    exact Or.inl ⟨P1, P3, by simpa using hms, hl1, hs1, hl3, hs3, rfl⟩
  | none =>
    rcases hsound.2 hrun with ⟨v, pref, suf, Q1, Q3, hsp, hms, hl1, hs1, hl3, hs3, hno1, hno3⟩
    simp only [Multiset.coe_nil, add_zero] at hms
    have hv_in : v ∈ nt := by rw [hsp]; simp
    have hcv2 : 2 ≤ cost v := hnt_ge2 v hv_in
    have hcvB : cost v ≤ C0 + q - 1 := hnt_leB v hv_in
    have hpref_ge : ∀ x ∈ pref, cost v ≤ cost x := fun x hx => by
      rw [hsp] at hnt_pw
      exact (List.pairwise_append.mp hnt_pw).2.2 x hx v (by simp)
    have hQ1_ge : ∀ x ∈ Q1, cost v ≤ cost x := fun x hx =>
      hpref_ge x (Multiset.mem_coe.mp (by rw [← hms]; simp [hx]))
    have hQ3_ge : ∀ x ∈ Q3, cost v ≤ cost x := fun x hx =>
      hpref_ge x (Multiset.mem_coe.mp (by rw [← hms]; simp [hx]))
    have hQ1_lb : Q1.length * cost v ≤ (Q1.map cost).sum := by
      simpa using list_length_mul_le_sum (L := Q1.map cost) (a := cost v) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hQ1_ge x hx)
    have hQ3_lb : Q3.length * cost v ≤ (Q3.map cost).sum := by
      simpa using list_length_mul_le_sum (L := Q3.map cost) (a := cost v) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hQ3_ge x hx)
    have hsuf_lb : suf.length * 2 ≤ (suf.map cost).sum := by
      simpa using list_length_mul_le_sum (L := suf.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hnt_ge2 x (by rw [hsp]; simp [hx]))
    have hQ_len : Q1.length + Q3.length = pref.length := by
      have := congrArg Multiset.card hms; simpa using this
    have hQ_sum : (Q1.map cost).sum + (Q3.map cost).sum = (pref.map cost).sum := by
      have := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms
      simpa [Multiset.map_add, Multiset.sum_add] using this
    have hnt_sp_len : pref.length + 1 + suf.length = nt.length := by
      have := congrArg List.length hsp; simp at this; omega
    have hnt_sp_sum : (pref.map cost).sum + cost v + (suf.map cost).sum = (nt.map cost).sum := by
      rw [hsp]; simp [List.map_append, List.sum_append]; omega
    have hfail1 : Q1.length = p - 1 ∨ C0 + p - 1 < (Q1.map cost).sum + cost v := by
      clear * - hl1 hno1; omega
    have hfail3 : Q3.length = q - 1 ∨ C0 + q - 1 < (Q3.map cost).sum + cost v := by
      clear * - hl3 hno3; omega
    rcases hfail1 with hlen1 | hsum1'
    · rcases hfail3 with hlen3 | hsum3'
      · exfalso; clear * - hlen1 hlen3 hQ_len hnt_sp_len hnt_len hMpq hM3; omega
      · exfalso; rw [hlen1] at hQ1_lb
        have : 2 * (p - 1) ≤ (p - 1) * cost v := by nlinarith only [hcv2, hp2]
        clear * - this hQ1_lb hsum3' hQ_sum hnt_sp_sum hnt_sum hp2 hC0_1; omega
    · rcases hfail3 with hlen3 | hsum3'
      · exfalso; rw [hlen3] at hQ3_lb
        have : 2 * (q - 1) ≤ (q - 1) * cost v := by nlinarith only [hcv2, hq3]
        clear * - this hQ3_lb hsum1' hQ_sum hnt_sp_sum hnt_sum hq3 hC0_1; omega
      · let k := pref.length
        have hk_ge1 : 1 ≤ k := by
          by_contra hk0
          have hkz : k = 0 := by omega
          have hQ3_nil : Q3 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hQ3_nil] at hsum3'; simp at hsum3'; clear * - hsum3' hcvB; omega
        by_cases hk1 : k = 1
        · exfalso
          have hcv_gtA : C0 + p - 1 < cost v := by
            by_cases hq10 : Q1.length = 0
            · have hQ1_nil : Q1 = [] := List.eq_nil_of_length_eq_zero hq10
              rw [hQ1_nil] at hsum1'; simpa using hsum1'
            · have hq30 : Q3.length = 0 := by omega
              have hQ3_nil : Q3 = [] := List.eq_nil_of_length_eq_zero hq30
              rw [hQ3_nil] at hsum3'; simp at hsum3'; omega
          have hpref_lb : cost v ≤ (pref.map cost).sum := by
            have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
              rw [Nat.add_mul, ← hQ_sum]; omega
            rw [hQ_len] at this; change k * cost v ≤ _ at this; rw [hk1, one_mul] at this; exact this
          clear * - hcv_gtA hpref_lb hsuf_lb hnt_sp_len hnt_sp_sum hnt_len hnt_sum hC0 hqt hp2 hM3 hk1; omega
        · by_cases hk2 : k = 2
          · right
            have hpref_lb : 2 * cost v ≤ (pref.map cost).sum := by
              have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
                rw [Nat.add_mul, ← hQ_sum]; omega
              rw [hQ_len] at this; change k * cost v ≤ _ at this; rw [hk2] at this; exact this
            have hcv_lb : C0 + (O0 + u0 + W0) + n0 + (suf.map cost).sum + 2 ≤ cost v := by
              clear * - hsum1' hsum3' hQ_sum hnt_sp_sum hnt_sum hC0_1 hp2 hq3; omega
            have hM_eq : M = 4 ∧ p = q ∧ q = t ∧ O0 + u0 + W0 = 0 ∧ n0 = 0 ∧
                suf.length = 0 ∧ cost v = t - 2 ∧ (pref.map cost).sum = 2 * (t - 2) := by
              clear * - hpref_lb hcv_lb hsuf_lb hnt_sp_len hnt_sp_sum hnt_len hnt_sum hC0 hpq hqt hM3 hMt1 hk2
              omega
            rcases hM_eq with ⟨hM4, hpq_eq, hqt_eq, h0z, hn0z, hsuf0, hcv_t2, hpref_eq⟩
            have hsuf_nil : suf = [] := List.eq_nil_of_length_eq_zero hsuf0
            refine ⟨hM4, hpq_eq, hqt_eq, h0z, hn0z, fun u hu => ?_⟩
            rw [hsp, hsuf_nil] at hu
            rcases List.mem_append.mp hu with hup | huv
            · have hge : cost v ≤ cost u := hpref_ge u hup
              have hpref2 : pref.length = 2 := hk2
              rcases List.length_eq_two.mp hpref2 with ⟨a, b, rfl⟩
              have ha := hpref_ge a (by simp); have hb := hpref_ge b (by simp)
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hpref_eq
              rcases List.mem_cons.mp hup with rfl | hmem_b
              · clear * - ha hb hpref_eq hcv_t2; omega
              · simp at hmem_b; subst hmem_b; clear * - ha hb hpref_eq hcv_t2; omega
            · simp at huv; subst huv; exact hcv_t2
          · exfalso
            have hk3 : 3 ≤ k := by omega
            have hpref_lb : k * cost v ≤ (pref.map cost).sum := by
              have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
                rw [Nat.add_mul, ← hQ_sum]; omega
              rw [hQ_len] at this; exact this
            have hcv_lb : C0 + 2 + suf.length + n0 ≤ cost v := by
              clear * - hsum1' hsum3' hQ_sum hnt_sp_sum hnt_sum hsuf_lb hC0_1 hp2 hq3; omega
            have hbound : (k + 1) * (C0 + 2 + suf.length + n0) + suf.length + n0 ≤
                2 * (M + C0 - 1) + C0 := by
              have h1 : (k + 1) * cost v ≤ (pref.map cost).sum + cost v := by
                rw [Nat.add_mul, one_mul]; omega
              have h2 : (k + 1) * (C0 + 2 + suf.length + n0) ≤ (k + 1) * cost v :=
                Nat.mul_le_mul_left _ hcv_lb
              clear * - h1 h2 hsuf_lb hnt_sp_sum hnt_sum hpq hqt hC0 hM3; omega
            have hbound' : (k + 1) * (C0 + 2 + suf.length + n0) + suf.length + n0 + 2 ≤
                2 * M + 3 * C0 := by clear * - hbound hM3 hC0_1; omega
            have hM_k : M = k + 2 + suf.length + n0 := by
              clear * - hnt_sp_len hnt_len hM3; omega
            nlinarith only [hbound', hM_k, hk3, hC0_1]

/-- Closes the single `M = 4, p = q = t` symmetric exception of `s5_2bin_greedy` for arbitrary
    `S5Op`s via `Theta_WB(2, 2, 2)` (`P1 = [0], P2 = [1], P3 = [2]`, `d_00 = 0`). -/

private lemma s5_originA1_M4_sym {d t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (ht5 : 5 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = 4) (hclen : c_in.length = 4)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin 3) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = 3) (hebl : eb_int.length = 3) (hecl : ec_int.length = 3)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg)
    (hpt : ∀ i (hi : i < 3),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hdom_d00 : 0 < d_00 → ∀ i (hi : i < 3), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0)
    (hO0_z : (b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF = 0)
    (hW0_z : eb0 + ec0 = 0)
    (hcost : ∀ u : Fin 3,
      1 + ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = t - 2)
    (hd : d = t + t + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ t ::ₘ t ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd00_z : d_00 = 0 := by
    by_contra hpos
    have h0 := hdom_d00 (by omega) 0 (by decide)
    have h1 := hdom_d00 (by omega) 1 (by decide)
    have h2 := hdom_d00 (by omega) 2 (by decide)
    rcases List.length_eq_three.mp hebl with ⟨a0, a1, a2, ha⟩
    rcases List.length_eq_three.mp hecl with ⟨b0', b1', b2', hb⟩
    simp [ha, hb] at h0 h1 h2 heb_tot hec_tot
    clear * - h0 h1 h2 heb_tot hec_tot hW0_z hb1 hc1; omega
  have hnil_of_dF0 : ∀ (side : Bool) (it : S5Item), it.valid side → it.dF = 0 → it.ops = [] := by
    intro side it hv hd0
    cases h : it.ops with
    | nil => rfl
    | cons op r =>
      exfalso
      have hopv : s5OpValid op := by have := hv.2; rw [h] at this; exact this.2.1
      have hpos : 1 ≤ s5OpDF op := by
        cases op with
        | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
        | loop12 _ => simp [s5OpDF]; omega
        | pairW _ _ _ _ => simp [s5OpDF]; omega
        | attachC _ _ => simp [s5OpDF]
        | pairC _ _ _ _ => simp [s5OpDF]; omega
        | attachW _ _ => simp [s5OpDF]
        | b2c1 _ => simp [s5OpDF]; omega
      simp [S5Item.dF, h, s5OpsDF] at hd0; omega
  have hb0_ops : (b_cur[0]'(by omega)).ops = [] :=
    hnil_of_dF0 true _ (hb_all _ (List.getElem_mem _)) (by omega)
  have hc0_ops : (c_in[0]'(by omega)).ops = [] :=
    hnil_of_dF0 false _ (hc_all _ (List.getElem_mem _)) (by omega)
  let wOpsI : Fin 3 → List (S5Op × Fin 3) := fun u => (b_cur[u.val + 1]'(by omega)).ops.map (fun op => (op, u))
  let cOpsI : Fin 3 → List (S5Op × Fin 3) := fun u => (c_in[u.val + 1]'(by omega)).ops.map (fun op => (op, u))
  let m0 := eb_int[0]'(by omega) + ec_int[0]'(by omega)
  let m1 := eb_int[1]'(by omega) + ec_int[1]'(by omega)
  let m2 := eb_int[2]'(by omega) + ec_int[2]'(by omega)
  have hmap_op : ∀ (L : List S5Op) (u f : Fin 3),
      ((L.map (fun op => (op, u))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
      if u = f then s5OpsDF L else 0 := by
    intro L u f; induction L with
    | nil => simp [s5OpsDF]
    | cons op r ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
  have hW_sum : m0 + m1 + m2 = b₁ + c₁ := by
    rcases List.length_eq_three.mp hebl with ⟨a0, a1, a2, ha⟩
    rcases List.length_eq_three.mp hecl with ⟨b0', b1', b2', hb⟩
    dsimp only [m0, m1, m2]; simp [ha, hb] at heb_tot hec_tot ⊢
    clear * - heb_tot hec_tot hW0_z; omega
  have hPms : (([⟨0, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) +
      (([⟨1, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) +
      (([⟨2, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) =
      (List.finRange 3 : Multiset (Fin 3)) := by decide
  have hF_eval : ∀ f : Fin 3,
      (∑ u : Fin 3, ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin 3, ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) =
      (b_cur[f.val + 1]'(by omega)).dF + (c_in[f.val + 1]'(by omega)).dF := by
    intro f; dsimp only [wOpsI, cOpsI, S5Item.dF]
    simp_rw [hmap_op]; simp
  exact s5_originA1_apply_theta (l₁ := 2) (l₂ := 2) (l₃ := 2) (m0 := m0) (m1 := m1) (m2 := m2)
    (by decide) (by decide) (by decide) (by decide) rfl (Or.inr (Or.inr (Or.inr hd00_z)))
    b_cur c_in hblen hclen hb_all hc_all [] [] (by simp [hb0_ops]) (by simp [hc0_ops])
    wOpsI cOpsI (fun u => by simp [wOpsI, Function.comp_def]) (fun u => by simp [cOpsI, Function.comp_def])
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
    [⟨0, by decide⟩] [⟨1, by decide⟩] [⟨2, by decide⟩] rfl rfl rfl hPms
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h0 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) =
            (b_cur[1]'(by omega)).dF + (c_in[1]'(by omega)).dF := hF_eval 0
        have hc0 := hcost 0; simp only [Fin.val_zero, zero_add] at hc0; dsimp only [m0] at *
        clear * - h0 hc0 ht5; omega)
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h1 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) =
            (b_cur[2]'(by omega)).dF + (c_in[2]'(by omega)).dF := hF_eval 1
        have hc1' := hcost 1; simp only [Fin.val_one, Nat.reduceAdd] at hc1'; dsimp only [m1] at *
        clear * - h1 hc1' ht5; omega)
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h2 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
            (b_cur[3]'(by omega)).dF + (c_in[3]'(by omega)).dF := hF_eval 2
        have hc2 := hcost 2; simp only [Fin.val_two, Nat.reduceAdd] at hc2; dsimp only [m2] at *
        clear * - h2 hc2 ht5; omega)
    hW_sum
    (by simp [m0]) (by simp [m1]) (by simp [m2]) hd


private lemma s5_op_df_ge1 (side : Bool) (it : S5Item) (hv : it.valid side) :
    ∀ op ∈ it.ops, 1 ≤ s5OpDF op := by
  intro op hop
  have hopv := ((s5e1_s5OpsValid_iff side it.ops).mp hv.2 op hop).2
  cases op with
  | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
  | loop12 _ => simp [s5OpDF]; omega
  | pairW _ _ _ _ => simp [s5OpDF]; omega
  | attachC _ _ => simp [s5OpDF]
  | pairC _ _ _ _ => simp [s5OpDF]; omega
  | attachW _ _ => simp [s5OpDF]
  | b2c1 _ => simp [s5OpDF]; omega


private lemma s5_ops_split_2_1 (L : List S5Op) (hL : ∀ op ∈ L, 1 ≤ s5OpDF op) :
    ((L.filter (fun op => decide (2 ≤ s5OpDF op)) : Multiset S5Op) +
      (L.filter (fun op => decide (s5OpDF op = 1)) : Multiset S5Op) = (L : Multiset S5Op)) ∧
    ((L.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
      (L.filter (fun op => decide (s5OpDF op = 1))).length = s5OpsDF L := by
  induction L with
  | nil => simp [s5OpsDF]
  | cons op r ih =>
    have hp := hL op (by simp); rcases ih (fun x hx => hL x (by simp [hx])) with ⟨hms, hsum⟩
    by_cases h1 : s5OpDF op = 1
    · refine ⟨by simp only [List.filter_cons, h1, show ¬ (2 ≤ 1) by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, ← Multiset.cons_coe, Multiset.add_cons, hms],
        by simp only [List.filter_cons, h1, show ¬ (2 ≤ 1) by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, s5OpsDF]; omega⟩
    · have h2 : 2 ≤ s5OpDF op := by omega
      refine ⟨by simp only [List.filter_cons, h1, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, ← Multiset.cons_coe, Multiset.cons_add, hms],
        by simp only [List.filter_cons, h1, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.sum_cons, s5OpsDF]; omega⟩


private lemma s5_box_l1_split_ops {M : ℕ} (hM3 : 3 ≤ M) (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops = [] ∧
      (c_in[u.val + 1]'(by clear * - hclen; omega)).ops = [])
    (bag0 bag1 bag3 : List (S5Op × Fin 3))
    (hbag0 : (bag0.map Prod.fst : Multiset S5Op) = ((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops : Multiset S5Op))
    (hbag1 : (bag1.map Prod.fst : Multiset S5Op) =
      ((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten : Multiset S5Op))
    (hbag3 : (bag3.map Prod.fst : Multiset S5Op) =
      ((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten : Multiset S5Op))
    (hbag1_fac : ∀ p ∈ bag1, p.2 = 0 ∨ p.2 = 1) (hbag3_fac : ∀ p ∈ bag3, p.2 = 0 ∨ p.2 = 2) :
    ∃ (wOps0 cOps0 : List (S5Op × Fin 3)) (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3)),
      wOps0.map Prod.fst = (b_cur[0]'(by clear * - hblen hM3; omega)).ops ∧
      cOps0.map Prod.fst = (c_in[0]'(by clear * - hclen hM3; omega)).ops ∧
      (∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops) ∧
      (∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(by clear * - hclen; omega)).ops) ∧
      (∀ u ∈ P1_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 1)) ∧
      (∀ u ∈ P3_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 2) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 2)) ∧
      (∀ u ∈ cl, wOpsI u = [] ∧ cOpsI u = []) ∧
      (∀ f : Fin 3, (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum =
        (bag0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) ∧
      (∀ f : Fin 3,
        (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) +
        (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) =
        (bag1.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (bag3.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) := by
  rcases s5_split_placed_over_lists [(b_cur[0]'(by clear * - hblen hM3; omega)).ops, (c_in[0]'(by clear * - hclen hM3; omega)).ops] bag0
      (by simpa using hbag0) with ⟨pls0, hpls0_len, hpls0_get, hpls0_ms⟩
  let wOps0 := pls0[0]'(by simp [hpls0_len]); let cOps0 := pls0[1]'(by simp [hpls0_len])
  let L1_pairs := (P1_nt.map (fun u => [(b_cur[u.val + 1]'(by clear * - hblen; omega)).ops, (c_in[u.val + 1]'(by clear * - hclen; omega)).ops])).flatten
  let L3_pairs := (P3_nt.map (fun u => [(b_cur[u.val + 1]'(by clear * - hblen; omega)).ops, (c_in[u.val + 1]'(by clear * - hclen; omega)).ops])).flatten
  have hL1_flat : L1_pairs.flatten = (P1_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]
  have hL3_flat : L3_pairs.flatten = (P3_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]
  have hL1_len : L1_pairs.length = 2 * P1_nt.length := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL3_len : L3_pairs.length = 2 * P3_nt.length := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL_get_gen : ∀ (L : List (Fin (M - 1))) (j : ℕ) (hj : j < L.length),
      let K := (L.map (fun u => [(b_cur[u.val + 1]'(by clear * - hblen; omega)).ops, (c_in[u.val + 1]'(by clear * - hclen; omega)).ops])).flatten
      ∀ (h1 : 2 * j < K.length) (h2 : 2 * j + 1 < K.length),
        K[2 * j]'h1 = (b_cur[(L[j]'hj).val + 1]'(by have := (L[j]'hj).isLt; clear * - this hblen; omega)).ops ∧
        K[2 * j + 1]'h2 = (c_in[(L[j]'hj).val + 1]'(by have := (L[j]'hj).isLt; clear * - this hclen; omega)).ops := by
    intro L; induction L with
    | nil => intro _ hj; simp at hj
    | cons a r ih =>
      intro j hj K h1 h2; cases j with
      | zero => simp [K]
      | succ j' =>
        have hj' : j' < r.length := by simp at hj; omega
        have hK : K = (b_cur[a.val + 1]'(by clear * - hblen; omega)).ops :: (c_in[a.val + 1]'(by clear * - hclen; omega)).ops ::
            (r.map (fun u => [(b_cur[u.val + 1]'(by clear * - hblen; omega)).ops, (c_in[u.val + 1]'(by clear * - hclen; omega)).ops])).flatten := by simp [K]
        have := ih j' hj' (by rw [hK, List.length_cons, List.length_cons] at h1; omega)
          (by rw [hK, List.length_cons, List.length_cons] at h2; omega)
        simpa [hK, show 2 * (j' + 1) = (2 * j') + 2 by omega, show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega] using this
  rcases s5_split_placed_over_lists L1_pairs bag1 (by rw [hL1_flat]; exact hbag1) with ⟨pls1, hpls1_len, hpls1_get, hpls1_ms⟩
  rcases s5_split_placed_over_lists L3_pairs bag3 (by rw [hL3_flat]; exact hbag3) with ⟨pls3, hpls3_len, hpls3_get, hpls3_ms⟩
  have hnd_all : (P1_nt ++ P3_nt ++ cl).Nodup :=
    (Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hpart)).nodup_iff.mpr (List.nodup_finRange _)
  have hnd1 : P1_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
  have hdisj13 : ∀ u ∈ P1_nt, u ∉ P3_nt := fun u h1 h3 => (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 u h1 u h3 rfl
  have hdisj1c : ∀ u ∈ P1_nt, u ∉ cl := fun u h1 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h1]) u hc rfl
  have hdisj3c : ∀ u ∈ P3_nt, u ∉ cl := fun u h3 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h3]) u hc rfl
  let wOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h1; clear * - this hpls1_len hL1_len; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h3; clear * - this hpls3_len hL3_len; omega)
    else []
  let cOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h1; clear * - this hpls1_len hL1_len; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h3; clear * - this hpls3_len hL3_len; omega)
    else []
  have hmem_all : ∀ u : Fin (M - 1), u ∈ P1_nt ∨ u ∈ P3_nt ∨ u ∈ cl := fun u => by
    have hm : u ∈ ((P1_nt ++ P3_nt ++ cl : List _) : Multiset _) := by
      rw [← Multiset.coe_add, ← Multiset.coe_add, hpart]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
    simpa [List.mem_append, or_assoc] using Multiset.mem_coe.mp hm
  refine ⟨wOps0, cOps0, wOpsI, cOpsI, hpls0_get 0 (by simp), hpls0_get 1 (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; dsimp only [wOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u) (by clear * - hidx hL1_len; omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; clear * - hidx hL1_len; omega)
          (by change 2 * _ + 1 < L1_pairs.length; clear * - hidx hL1_len; omega)).1]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u) (by clear * - hidx hL3_len; omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; clear * - hidx hL3_len; omega)
            (by change 2 * _ + 1 < L3_pairs.length; clear * - hidx hL3_len; omega)).1]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        have huc : u ∈ cl := (hmem_all u).resolve_left h1 |>.resolve_left h3
        simp [(hcl_ops_nil u huc).1]
  · intro u; dsimp only [cOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u + 1) (by clear * - hidx hL1_len; omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; clear * - hidx hL1_len; omega)
          (by change 2 * _ + 1 < L1_pairs.length; clear * - hidx hL1_len; omega)).2]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u + 1) (by clear * - hidx hL3_len; omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; clear * - hidx hL3_len; omega)
            (by change 2 * _ + 1 < L3_pairs.length; clear * - hidx hL3_len; omega)).2]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        have huc : u ∈ cl := (hmem_all u).resolve_left h1 |>.resolve_left h3
        simp [(hcl_ops_nil u huc).2]
  · intro u h1
    have hidx := List.idxOf_lt_length_of_mem h1
    have hm1 : ∀ p ∈ pls1[2 * P1_nt.idxOf u]'(by clear * - hidx hpls1_len hL1_len; omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls1[2 * P1_nt.idxOf u + 1]'(by clear * - hidx hpls1_len hL1_len; omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm2 p hp)⟩
  · intro u h3
    have hn1 : u ∉ P1_nt := fun h => hdisj13 u h h3
    have hidx := List.idxOf_lt_length_of_mem h3
    have hm1 : ∀ p ∈ pls3[2 * P3_nt.idxOf u]'(by clear * - hidx hpls3_len hL3_len; omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls3[2 * P3_nt.idxOf u + 1]'(by clear * - hidx hpls3_len hL3_len; omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm2 p hp)⟩
  · intro u huc
    have h1 : u ∉ P1_nt := fun h => hdisj1c u h huc
    have h3 : u ∉ P3_nt := fun h => hdisj3c u h huc
    simp [wOpsI, cOpsI, h1, h3]
  · intro f
    have hms0 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls0_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms0
    rcases List.length_eq_two.mp hpls0_len with ⟨A0, B0, hAB⟩
    have hfl : pls0.flatten = A0 ++ B0 := by simp [hAB]
    rw [hfl, List.map_append, List.sum_append] at hms0; simpa [wOps0, cOps0, hAB] using hms0
  · intro f
    let g : Fin (M - 1) → ℕ := fun u =>
      ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
      ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
    rw [← Finset.sum_add_distrib]
    have hfr : (∑ u : Fin (M - 1), g u) = ((List.finRange (M - 1)).map g).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfr]
    have hp_g := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map g).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_g
    rw [← hp_g]
    have hcl_g : (cl.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have h1 : u ∉ P1_nt := fun h => hdisj1c u h hu
      have h3 : u ∉ P3_nt := fun h => hdisj3c u h hu
      simp [g, wOpsI, cOpsI, h1, h3])
    have hflat_g : ∀ (L : List (Fin (M - 1))) (pls : List (List (S5Op × Fin 3)))
        (hnd : L.Nodup) (hlp : pls.length = 2 * L.length)
        (hget : ∀ u (hu : u ∈ L), g u = ((pls[2 * L.idxOf u]'(by have := List.idxOf_lt_length_of_mem hu; clear * - this hlp; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
            ((pls[2 * L.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem hu; clear * - this hlp; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum),
        (L.map g).sum = (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum := by
      intro L pls hnd hlp hget
      let phi : List (S5Op × Fin 3) → ℕ := fun K => (K.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
      have hfl : (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum = (pls.map phi).sum := by
        clear * - ; induction pls with | nil => simp [phi] | cons a r ih =>
          simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]; rfl
      rw [hfl]
      have hL_of : (L.map g).sum = ∑ i : Fin L.length, (phi (pls[2 * i.val]'(by clear * - hlp; omega)) + phi (pls[2 * i.val + 1]'(by clear * - hlp; omega))) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]
        have hm : L[i]'(by simpa using hi) ∈ L := List.getElem_mem _
        have hidx : L.idxOf (L[i]'(by simpa using hi)) = i := List.Nodup.idxOf_getElem hnd i (by simpa using hi)
        simpa [hidx, phi] using hget _ hm
      rw [hL_of]
      have h2sum : ∀ (n : ℕ) (K : List ℕ) (hK : K.length = 2 * n),
          (∑ i : Fin n, (K[2 * i.val]'(by clear * - hK; omega) + K[2 * i.val + 1]'(by clear * - hK; omega))) = K.sum := by
        intro n; induction n with
        | zero => intro K hK; have := List.eq_nil_of_length_eq_zero hK; subst this; simp
        | succ n ihn =>
          intro K hK
          cases K with
          | nil => simp at hK
          | cons a r1 => cases r1 with
            | nil => simp at hK; omega
            | cons b r2 =>
              rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, mul_zero, zero_add, Fin.val_succ,
                List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
              have hr2 := ihn r2 (by simp at hK; omega)
              have hcongr : (∑ i : Fin n, ((a :: b :: r2)[2 * (i.val + 1)]'(by simp at hK ⊢; omega) +
                  (b :: r2)[2 * (i.val + 1)]'(by simp at hK ⊢; omega))) =
                  ∑ i : Fin n, (r2[2 * i.val]'(by simp at hK; omega) + r2[2 * i.val + 1]'(by simp at hK; omega)) :=
                Finset.sum_congr rfl (fun i _ => by
                  simp only [show 2 * (i.val + 1) = (2 * i.val) + 2 by omega, List.getElem_cons_succ])
              rw [hcongr, hr2]; omega
      simpa using h2sum L.length (pls.map phi) (by simp [hlp])
    have hP1_g := hflat_g P1_nt pls1 hnd1 (by clear * - hpls1_len hL1_len; omega) (fun u hu => by simp [g, wOpsI, cOpsI, hu])
    have hP3_g := hflat_g P3_nt pls3 hnd3 (by clear * - hpls3_len hL3_len; omega) (fun u hu => by
      have hn1 : u ∉ P1_nt := fun h => hdisj13 u h hu
      simp [g, wOpsI, cOpsI, hn1, hu])
    have hms1 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls1_ms
    have hms3 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls3_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms1 hms3
    rw [hcl_g, add_zero, hP1_g, hP3_g, hms1, hms3]

/-- Master Hall3 box applicator for Origin A1 (`l₂ = 1`, `M + 1 ≤ t`, `M ≤ p + q - 2`):
    given ANY valid diag allocation, partition `P1_nt ⊔ P3_nt ⊔ cl = Fin (M - 1)`, and placed
    `≥ 2`-op lists `(pl0, pl1, pl3)` landing inside `[hi_f - Cap_f, hi_f]`, assigns all `1`-ops,
    clean vertices, and `W` tokens via `s5_hall3_tokens_1_clean`, reconstructs exact per-vertex
    `(wOps0, cOps0, wOpsI, cOpsI)`, and invokes `s5_originA1_apply_theta`. -/

private lemma s5_originA1_box_apply {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0_fst : (pl0.map Prod.fst : Multiset S5Op) =
      (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fst : (pl1.map Prod.fst : Multiset S5Op) =
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl3_fst : (pl3.map Prod.fst : Multiset S5Op) =
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fac : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1)
    (hpl3_fac : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    (hF0_lo : (t - M) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hF0_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ t - M)
    (hF1_lo : (p - 1 - P1_nt.length) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hF1_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤ p - 1 - P1_nt.length)
    (hF2_lo : (q - 1 - P3_nt.length) - ((eb0 + ec0) +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hF2_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤ q - 1 - P3_nt.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hop_pos := s5_op_df_ge1
  have hsplit_ops := s5_ops_split_2_1
  let ops0_all := (b_cur[0]'(by clear * - hblen hM3; omega)).ops ++ (c_in[0]'(by clear * - hclen hM3; omega)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten
  let u0L := ops0_all.filter (fun op => decide (s5OpDF op = 1))
  let u1L := ops1_all.filter (fun op => decide (s5OpDF op = 1))
  let u3L := ops3_all.filter (fun op => decide (s5OpDF op = 1))
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let W0 := eb0 + ec0; let W1 := (P1_nt.map W).sum; let W3 := (P3_nt.map W).sum
  let F0 := (pl0.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum
  let F1 := (pl0.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum
  let F2 := (pl0.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum
  have hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops = [] ∧ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops = [] := by
    intro u hu
    have hz := hcl_z u hu
    constructor
    · cases h : (b_cur[u.val + 1]'(by clear * - hblen; omega)).ops with
      | nil => rfl
      | cons op r =>
        exfalso; have := hop_pos true _ (hb_all _ (List.getElem_mem _)) op (by rw [h]; simp)
        simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
    · cases h : (c_in[u.val + 1]'(by clear * - hclen; omega)).ops with
      | nil => rfl
      | cons op r =>
        exfalso; have := hop_pos false _ (hc_all _ (List.getElem_mem _)) op (by rw [h]; simp)
        simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
  have hW_tot : W0 + W1 + W3 = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; clear * - this; omega)
    have hfr_W : ((List.finRange (M - 1)).map W).sum = eb_int.sum + ec_int.sum := by
      have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
        congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
      have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
        congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
      have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
          (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
        clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, h1, h2]
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero, hfr_W] at hp_W
    dsimp only [W0, W1, W3]; clear * - hp_W heb_tot hec_tot; omega
  have hD_tot : s5OpsDF ops0_all + s5OpsDF ops1_all + s5OpsDF ops3_all = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have hflat_df : ∀ L : List (List S5Op), s5OpsDF L.flatten = (L.map s5OpsDF).sum := by
      clear * - ; intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
        simp only [List.flatten_cons, List.map_cons, List.sum_cons, ← ih]
        induction a with | nil => simp [s5OpsDF] | cons x xs ihx => simp [s5OpsDF, ihx]; omega
    have happ_df : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have h0 : s5OpsDF ops0_all = (b_cur[0]'(by clear * - hblen hM3; omega)).dF + (c_in[0]'(by clear * - hclen hM3; omega)).dF := happ_df _ _
    have h1 : s5OpsDF ops1_all = (P1_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum := by
      dsimp only [ops1_all]; rw [hflat_df, List.map_map]; congr 1
      exact List.map_congr_left (fun u _ => happ_df _ _)
    have h3 : s5OpsDF ops3_all = (P3_nt.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum := by
      dsimp only [ops3_all]; rw [hflat_df, List.map_map]; congr 1
      exact List.map_congr_left (fun u _ => happ_df _ _)
    have hcl_df : (cl.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; clear * - this; omega)
    have hsp_b : (b_cur[0]'(by clear * - hblen hM3; omega)).dF +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(by clear * - hclen hM3; omega)).dF +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hp_D := congrArg (fun m : Multiset (Fin (M - 1)) =>
      (m.map (fun u => (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_D
    rw [hcl_df, add_zero, hadd (List.finRange (M - 1))] at hp_D
    rw [h0, h1, h3]; clear * - hp_D hsp_b hsp_c; omega
  have hsum_pl3 : ∀ L : List (S5Op × Fin 3),
      (L.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (L.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (L.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = ((L.map Prod.fst).map s5OpDF).sum := by
    clear * - ; intro L; induction L with | nil => simp | cons a r ih =>
      rcases a with ⟨op, f⟩; simp only [List.map_cons, List.sum_cons]
      have h012 : (if f = 0 then s5OpDF op else 0) + (if f = 1 then s5OpDF op else 0) +
          (if f = 2 then s5OpDF op else 0) = s5OpDF op := by fin_cases f <;> simp
      linarith only [ih, h012]
  have hpl1_z2 : (pl1.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases hpl1_fac z hz with h | h <;> simp [h])
  have hpl3_z1 : (pl3.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases hpl3_fac z hz with h | h <;> simp [h])
  have hsp0 := hsplit_ops ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp1 := hsplit_ops ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩
    rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp3 := hsplit_ops ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩
    rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hF_tot : F0 + F1 + F2 + u0L.length + u1L.length + u3L.length = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have h0 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl0_fst
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl1_fst
    have h3 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl3_fst
    simp only [Multiset.map_coe, Multiset.sum_coe] at h0 h1 h3
    have hs0 := hsum_pl3 pl0; have hs1 := hsum_pl3 pl1; have hs3 := hsum_pl3 pl3
    rw [hpl1_z2, add_zero] at hs1; rw [hpl3_z1, add_zero] at hs3
    dsimp only [F0, F1, F2, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all] at *
    clear * - h0 h1 h3 hs0 hs1 hs3 hsp0 hsp1 hsp3 hD_tot; omega
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  rcases s5_hall3_tokens_1_clean (hi0 := t - M) (hi1 := p - 1 - P1_nt.length)
      (hi2 := q - 1 - P3_nt.length) (F0 := F0) (F1 := F1) (F2 := F2) (D_gt1 := F0 + F1 + F2)
      (W0 := W0) (W1 := W1) (W3 := W3) (u0 := u0L.length) (u1 := u1L.length) (u3 := u3L.length)
      (n0 := cl.length) rfl
      (by clear * - hsum_f hF_tot hW_tot hpart_len hMt1 hP1_len hP3_len hp2 hq3 hM3; omega)
      hF0_hi hF1_hi hF2_hi
      (by clear * - hF0_lo; dsimp only [F0, W0, W1, W3, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all, W]; omega)
      (by clear * - hF1_lo; dsimp only [F1, W0, W1, u0L, u1L, ops0_all, ops1_all, W]; omega)
      (by clear * - hF2_lo; dsimp only [F2, W0, W3, u0L, u3L, ops0_all, ops3_all, W]; omega) with
    ⟨n0_1, n0_3, m0, m1, m2, a0, a1, a2, b0', b1', c0', c2',
      hn0_sum, hm_sum, hW1_le, hW3_le, ha_sum, hb_sum, hc_sum, hF0_eq, hF1_eq, hF2_eq⟩
  rcases s5_assign_1ops_3 u0L (fun op hop => by simpa using (List.mem_filter.mp hop).2) ha_sum with
    ⟨pl0_1, hpl01_fst, h01_0, h01_1, h01_2⟩
  rcases s5_assign_1ops_2 u1L 0 1 (by decide) (fun op hop => by simpa using (List.mem_filter.mp hop).2) hb_sum with
    ⟨pl1_1, hpl11_fst, hpl11_fac, h11_0, h11_1, h11_other⟩
  rcases s5_assign_1ops_2 u3L 0 2 (by decide) (fun op hop => by simpa using (List.mem_filter.mp hop).2) hc_sum with
    ⟨pl3_1, hpl31_fst, hpl31_fac, h31_0, h31_2, h31_other⟩
  have hbag0_fst : ((pl0 ++ pl0_1).map Prod.fst : Multiset S5Op) = (ops0_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl0_fst, hpl01_fst]; exact hsp0.1
  have hbag1_fst : ((pl1 ++ pl1_1).map Prod.fst : Multiset S5Op) = (ops1_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl1_fst, hpl11_fst]; exact hsp1.1
  have hbag3_fst : ((pl3 ++ pl3_1).map Prod.fst : Multiset S5Op) = (ops3_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl3_fst, hpl31_fst]; exact hsp3.1
  rcases s5_box_l1_split_ops hM3 b_cur c_in hblen hclen P1_nt P3_nt cl hpart hcl_ops_nil
      (pl0 ++ pl0_1) (pl1 ++ pl1_1) (pl3 ++ pl3_1) hbag0_fst hbag1_fst hbag3_fst
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl1_fac p h; exact hpl11_fac p h)
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl3_fac p h; exact hpl31_fac p h) with
    ⟨wOps0, cOps0, wOpsI, cOpsI, hw0_fst, hc0_fst, hwI_fst, hcI_fst, hP1_fac, hP3_fac, hcl_opsI,
     hsum_face_0, hsum_face_I⟩
  let cl1 := cl.take n0_1; let cl3 := cl.drop n0_1
  let P1 := P1_nt ++ cl1; let P3 := P3_nt ++ cl3
  have hcl1_len : cl1.length = n0_1 := by simp [cl1]; clear * - hn0_sum; omega
  have hcl3_len : cl3.length = n0_3 := by simp [cl3]; clear * - hn0_sum; omega
  have hPms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have hsp : (cl1 : Multiset (Fin (M - 1))) + (cl3 : Multiset (Fin (M - 1))) = (cl : Multiset (Fin (M - 1))) := by
      rw [Multiset.coe_add, List.take_append_drop]
    dsimp only [P1, P3]
    calc _ = (P1_nt : Multiset _) + (P3_nt : Multiset _) + ((cl1 : Multiset _) + (cl3 : Multiset _)) := by
          simp only [← Multiset.coe_add]; abel
      _ = _ := by rw [hsp]; exact hpart
  have hP13_len : P1.length + P3.length = M - 1 := by
    have := congrArg Multiset.card hPms; simp at this; clear * - this; omega
  have hcl_W_fn : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, u ∈ cl) → (L.map W).sum = 0 := fun L hL =>
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u (hL u hu); dsimp only [W]; clear * - this; omega)
  exact s5_originA1_apply_theta (l₁ := P1.length + 1) (l₂ := 1) (l₃ := P3.length + 1)
    (m0 := m0) (m1 := m1) (m2 := m2) hM3 (by clear * - ; omega) le_rfl (by clear * - ; omega)
    (by clear * - hP13_len hM3; omega) (Or.inr (Or.inl rfl))
    b_cur c_in hblen hclen hb_all hc_all wOps0 cOps0 hw0_fst hc0_fst wOpsI cOpsI hwI_fst hcI_fst
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
    P1 [] P3 (by clear * - ; omega) rfl (by clear * - ; omega) (by simpa using hPms)
    (fun u hu => by
      rcases List.mem_append.mp hu with h1 | hc1'
      · exact ⟨fun p hp => by rcases (hP1_fac u h1).1 p hp with h | h <;> simp [h],
          fun p hp => by rcases (hP1_fac u h1).2 p hp with h | h <;> simp [h]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_take hc1'); simp [h0.1, h0.2])
    (fun _ h => (List.not_mem_nil h).elim)
    (fun u hu => by
      rcases List.mem_append.mp hu with h3 | hc3'
      · exact ⟨fun p hp => by rcases (hP3_fac u h3).1 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])],
          fun p hp => by rcases (hP3_fac u h3).2 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_drop hc3'); simp [h0.1, h0.2])
    (by have h0 := hsum_face_0 0; have hI := hsum_face_I 0
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_0] at h0; rw [h11_0, h31_0] at hI
        dsimp only [F0] at hF0_eq
        clear * - h0 hI hF0_eq hP13_len hMt1 hM3; omega)
    (by have h0 := hsum_face_0 1; have hI := hsum_face_I 1
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_1] at h0; rw [h11_1, hpl3_z1, h31_other 1 (by decide) (by decide)] at hI
        have hP1l : P1.length = P1_nt.length + n0_1 := by simp [P1, hcl1_len]
        dsimp only [F1] at hF1_eq
        clear * - h0 hI hF1_eq hP1l hP1_len hp2; omega)
    (by have h0 := hsum_face_0 2; have hI := hsum_face_I 2
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_2] at h0; rw [hpl1_z2, h11_other 2 (by decide) (by decide), h31_2] at hI
        have hP3l : P3.length = P3_nt.length + n0_3 := by simp [P3, hcl3_len]
        dsimp only [F2] at hF2_eq
        clear * - h0 hI hF2_eq hP3l hP3_len hq3; omega)
    (by rw [hm_sum]; exact hW_tot)
    (by change (P1.map W).sum ≤ m0 + m1
        simp only [P1, List.map_append, List.sum_append, hcl_W_fn cl1 (fun u hu => List.mem_of_mem_take hu), add_zero]
        exact hW1_le)
    (by simp)
    (by change (P3.map W).sum ≤ m2 + m0
        simp only [P3, List.map_append, List.sum_append, hcl_W_fn cl3 (fun u hu => List.mem_of_mem_drop hu), add_zero]
        exact hW3_le)
    hd

/-- Closes ALL `D_gt1 = 0` (`∀ op, s5OpDF op = 1`) instances for Origin A1 (`M + 1 ≤ t`,
    `M ≤ p + q - 2`) unconditionally via `s5_2bin_greedy`, `s5_originA1_M4_sym`, and `s5_originA1_box_apply`. -/

private lemma s5e1_list_eq_of_le_sum (U V : List ℕ) (hUV : U.length = V.length)
    (hle : ∀ j (hj : j < U.length), U[j]'hj ≤ V[j]'(hUV ▸ hj)) (hs : U.sum = V.sum) :
    ∀ j (hj : j < U.length), U[j]'hj = V[j]'(hUV ▸ hj) := by
  induction U generalizing V with
  | nil => intro j hj; simp at hj
  | cons a r ih =>
    cases V with
    | nil => simp at hUV
    | cons b s =>
      have h0 : a ≤ b := hle 0 (by simp)
      have hsum_le : ∀ (X Y : List ℕ) (hXY : X.length = Y.length),
          (∀ k (hk : k < X.length), X[k]'hk ≤ Y[k]'(by clear * - hXY hk; omega)) → X.sum ≤ Y.sum := by
        intro X; induction X with
        | nil => intro Y h _; cases Y with | nil => simp | cons _ _ => simp at h
        | cons x xs ihx =>
          intro Y h hxy; cases Y with | nil => simp at h | cons y ys =>
            have hx := hxy 0 (by simp)
            have hy := ihx ys (by simp at h; omega) (fun k hk => hxy (k + 1) (by simp; omega))
            simp at hx ⊢; omega
      have hrs := hsum_le r s (by simp at hUV; omega) (fun k hk => hle (k + 1) (by simp; omega))
      simp only [List.sum_cons] at hs
      intro j hj; cases j with
      | zero => simp; omega
      | succ k => exact ih s (by simp at hUV; omega) (fun t ht => hle (t + 1) (by simp; omega)) (by omega) k (by simp at hj; omega)

/-- Exact `s5FullCap` diagonal + path-end + hub-digon allocator:
    saturates `d_int` first, then `d_start` / `d_end`, then `d_00`. When `0 < d_00`,
    every interior index satisfies `eb_int[i] = 0 ∨ ec_int[i] = 0`, `eb_int[i] ≤ d_end`,
    and `ec_int[i] ≤ d_start`. -/

private lemma s5_2bin_room_props {α : Type*} (cost : α → ℕ) {p q C0 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hC0 : 1 ≤ C0) :
    let ch : List α → List α → α → Bool :=
      fun Q1 Q3 _ => decide (C0 + q - 1 - (Q3.map cost).sum < C0 + p - 1 - (Q1.map cost).sum)
    ∀ (L Q1 Q3 P1 P3 : List α),
      (∀ u ∈ L, 2 ≤ cost u) → (∀ u ∈ Q3, 2 ≤ cost u) →
      (Q1.map cost).sum ≤ C0 + p - 1 → (Q3.map cost).sum ≤ C0 + q - 1 →
      s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) ch L Q1 Q3 = some (P1, P3) →
      (Q3 ≠ [] ∨ (L ≠ [] ∧ Q1 = [] ∧ Q3 = []) → P3 ≠ []) ∧
      (Q1 = [] → P1 = [] →
        (Q3.length ≤ 1 ∨ 2 * (Q3.length - 1) ≤ q - p) →
        P3.length < q - 1) := by
  intro ch L
  have hlen_mono : ∀ (M A1 A3 B1 B3 : List α),
      s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) ch M A1 A3 = some (B1, B3) →
      A1.length ≤ B1.length := by
    intro M; induction M with
    | nil => intro A1 A3 B1 B3 h; simp [s5TwoBinRun] at h; rw [h.1]
    | cons x xs ihx =>
      intro A1 A3 B1 B3 h; simp only [s5TwoBinRun] at h
      split_ifs at h
      · have := ihx (x :: A1) A3 B1 B3 h; simp at this; omega
      · exact ihx A1 (x :: A3) B1 B3 h
      · have := ihx (x :: A1) A3 B1 B3 h; simp at this; omega
      · exact ihx A1 (x :: A3) B1 B3 h
  induction L with
  | nil =>
    intro Q1 Q3 P1 P3 _ _ _ _ hrun
    simp [s5TwoBinRun] at hrun; rcases hrun with ⟨rfl, rfl⟩
    refine ⟨fun h => by rcases h with h3 | ⟨hL, _, _⟩; exact h3; exact (hL rfl).elim,
      fun _ _ h => by
        rcases h with h1 | h2
        · clear * - h1 hp2 hpq hq3; omega
        · clear * - h2 hp2 hpq hq3; omega⟩
  | cons u rest ih =>
    intro Q1 Q3 P1 P3 hge2 hQ3_ge2 hs1 hs3 hrun
    have hu2 : 2 ≤ cost u := hge2 u (by simp)
    have hrest2 : ∀ v ∈ rest, 2 ≤ cost v := fun v hv => hge2 v (by simp [hv])
    have huQ3_ge2 : ∀ v ∈ u :: Q3, 2 ≤ cost v := fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hr; exact hu2; exact hQ3_ge2 v hr
    have hQ3_lb : 2 * Q3.length ≤ (Q3.map cost).sum := by
      simpa [Nat.mul_comm] using list_length_mul_le_sum (L := Q3.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hQ3_ge2 x hx)
    simp only [s5TwoBinRun] at hrun
    by_cases h1 : Q1.length + 1 ≤ p - 1 ∧ (Q1.map cost).sum + cost u ≤ C0 + p - 1
    · by_cases h3 : Q3.length + 1 ≤ q - 1 ∧ (Q3.map cost).sum + cost u ≤ C0 + q - 1
      · simp only [h1, h3, and_self, ↓reduceIte] at hrun
        by_cases hch : ch Q1 Q3 u = true
        · simp only [hch, ↓reduceIte] at hrun
          have hne_P1 : P1 ≠ [] := by
            intro hP1; subst hP1; have := hlen_mono rest (u :: Q1) Q3 [] P3 hrun; simp at this
          have hih := ih (u :: Q1) Q3 P1 P3 hrest2 hQ3_ge2 (by simp; omega) hs3 hrun
          refine ⟨fun h => ?_, fun _ hP1 _ => (hne_P1 hP1).elim⟩
          rcases h with h3ne | ⟨_, hQ1nil, hQ3nil⟩
          · exact hih.1 (Or.inl h3ne)
          · exfalso; subst hQ1nil hQ3nil; dsimp only [ch] at hch; simp at hch; clear * - hch hpq hp2 hC0; omega
        · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hrun
          have hih := ih Q1 (u :: Q3) P1 P3 hrest2 huQ3_ge2 hs1 (by simp; omega) hrun
          refine ⟨fun _ => hih.1 (Or.inl (by simp)), fun hQ1nil hP1nil _ => ?_⟩
          have hle_sum : (Q3.map cost).sum ≤ q - p := by
            dsimp only [ch] at hch; rw [hQ1nil] at hch; simp at hch
            clear * - hch hs3 hp2 hpq hC0; omega
          exact hih.2 hQ1nil hP1nil (Or.inr (by simp; clear * - hQ3_lb hle_sum; omega))
      · simp only [h1, h3, and_false, ↓reduceIte] at hrun
        have hne_P1 : P1 ≠ [] := by
          intro hP1; subst hP1; have := hlen_mono rest (u :: Q1) Q3 [] P3 hrun; simp at this
        have hih := ih (u :: Q1) Q3 P1 P3 hrest2 hQ3_ge2 (by simp; omega) hs3 hrun
        refine ⟨fun h => ?_, fun _ hP1 _ => (hne_P1 hP1).elim⟩
        rcases h with h3ne | ⟨_, hQ1nil, hQ3nil⟩
        · exact hih.1 (Or.inl h3ne)
        · exfalso; subst hQ1nil hQ3nil; simp at h1 h3; clear * - h1 h3 hpq; omega
    · by_cases h3 : Q3.length + 1 ≤ q - 1 ∧ (Q3.map cost).sum + cost u ≤ C0 + q - 1
      · simp only [h1, h3, false_and, ↓reduceIte] at hrun
        have hih := ih Q1 (u :: Q3) P1 P3 hrest2 huQ3_ge2 hs1 (by simp; omega) hrun
        refine ⟨fun _ => hih.1 (Or.inl (by simp)), fun hQ1nil hP1nil _ => ?_⟩
        have hcu_gt : C0 + p ≤ cost u := by
          rw [hQ1nil] at h1; simp at h1; have := h1 (by clear * - hp2; omega); omega
        exact hih.2 hQ1nil hP1nil (Or.inr (by simp; clear * - hQ3_lb h3 hcu_gt hp2 hpq hC0; omega))
      · simp only [h1, h3, and_self, ↓reduceIte] at hrun; simp at hrun

/-- Unconditional 1-item move from `P3` to `P1` when `n0 = 0 ∧ P1 = []` (`M ≥ 3, p ≥ 2, C0 ≥ 1`):
    guarantees `P1' ≠ [] ∧ P3' ≠ []` while preserving partition and both bin limits. -/

private lemma s5_2bin_move_P1_nonempty {M p q t C0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t) (hC0 : C0 = t - M)
    (cost : Fin (M - 1) → ℕ) (nt P3 : List (Fin (M - 1)))
    (hnt_len : nt.length = M - 1)
    (hP3_ms : (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hP3_l : P3.length ≤ q - 1)
    (hP3_sum : (P3.map cost).sum ≤ C0 + q - 1) :
    ∃ P1' P3' : List (Fin (M - 1)),
      P1' ≠ [] ∧ P3' ≠ [] ∧
      (P1' : Multiset (Fin (M - 1))) + (P3' : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      P1'.length ≤ p - 1 ∧ (P1'.map cost).sum ≤ C0 + p - 1 ∧
      P3'.length ≤ q - 1 ∧ (P3'.map cost).sum ≤ C0 + q - 1 := by
  have hP3_len : P3.length = M - 1 := by
    have := congrArg Multiset.card hP3_ms; simp at this; omega
  have hP3_ne : P3 ≠ [] := by intro h; rw [h] at hP3_len; simp at hP3_len; omega
  let u_min := s5ArgMinBy cost P3 hP3_ne
  rcases s5ArgMinBy_props cost P3 hP3_ne with ⟨hu_mem, hu_min⟩
  have hmul_le : (M - 1) * cost u_min ≤ (P3.map cost).sum := by
    have h1 := list_length_mul_le_sum (L := P3.map cost) (a := cost u_min) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hu_min x hx)
    simp only [List.length_map, hP3_len] at h1; exact h1
  have hcost_le : cost u_min ≤ C0 + p - 1 := by
    by_contra hgt
    have h1 : (M - 1) * (C0 + p) ≤ (M - 1) * cost u_min := Nat.mul_le_mul_left _ (by omega)
    have h2 : (M - 1) * (C0 + p) ≤ 2 * C0 + (M - 1) := by clear * - h1 hmul_le hP3_sum hqt hMt1 hC0; omega
    have hC0_1 : 1 ≤ C0 := by clear * - hMt1 hC0; omega
    have hM2 : 2 ≤ M - 1 := by clear * - hM3; omega
    nlinarith only [h2, hM2, hp2, hC0_1]
  let P3' := P3.erase u_min
  have hms_eq : ([u_min] : Multiset (Fin (M - 1))) + (P3' : Multiset (Fin (M - 1))) = (P3 : Multiset (Fin (M - 1))) := by
    simpa [P3', Multiset.singleton_add] using Multiset.cons_erase (Multiset.mem_coe.mpr hu_mem)
  have hlen3' : P3'.length + 1 = M - 1 := by
    have := congrArg Multiset.card hms_eq; simp at this; clear * - this hP3_len; omega
  have hsum3' : (P3'.map cost).sum + cost u_min = (P3.map cost).sum := by
    have := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms_eq
    simp at this; clear * - this; omega
  refine ⟨[u_min], P3', by simp, by intro h; rw [h] at hlen3'; simp at hlen3'; clear * - hlen3' hM3; omega,
    by rw [hms_eq, hP3_ms], by simp; clear * - hp2; omega, by simp; exact hcost_le,
    by clear * - hlen3' hP3_len hP3_l; omega, by clear * - hsum3' hP3_sum; omega⟩

/-- Water-filling allocator for `s5_Fam1_diag_alloc`: allocates `min rem caps.sum` units across
    `caps`, always incrementing an unsaturated index maximizing `w_raw[i] - 2 * d[i]`, guaranteeing
    `d[i] < caps[i] → 0 < d[j] → w_raw[i] - 2 * d[i] ≤ w_raw[j] - 2 * d[j] + 2`. -/

private lemma s5e1_balanced_alloc {n : ℕ} (caps w_raw : List ℕ)
    (hcap_l : caps.length = n) (hw_l : w_raw.length = n)
    (h2c : ∀ i (hi : i < n), 2 * caps[i]'(hcap_l.symm ▸ hi) ≤ w_raw[i]'(hw_l.symm ▸ hi))
    (rem : ℕ) :
    ∃ (d : List ℕ) (hdl : d.length = n),
      (∀ i (hi : i < n), d[i]'(hdl.symm ▸ hi) ≤ caps[i]'(hcap_l.symm ▸ hi)) ∧
      d.sum = min rem caps.sum ∧
      (caps.sum < rem → ∀ i (hi : i < n), d[i]'(hdl.symm ▸ hi) = caps[i]'(hcap_l.symm ▸ hi)) ∧
      (∀ i (hi : i < n) j (hj : j < n),
        d[i]'(hdl.symm ▸ hi) < caps[i]'(hcap_l.symm ▸ hi) → 0 < d[j]'(hdl.symm ▸ hj) →
        w_raw[i]'(hw_l.symm ▸ hi) - 2 * d[i]'(hdl.symm ▸ hi) ≤
          w_raw[j]'(hw_l.symm ▸ hj) - 2 * d[j]'(hdl.symm ▸ hj) + 2) := by
  induction rem with
  | zero =>
    refine ⟨List.replicate n 0, by simp, fun i hi => by simp, by simp, fun h => by omega,
      fun i hi j hj _ hpos => by simp at hpos⟩
  | succ r ih =>
    rcases ih with ⟨d, hdl, hdle, hdsum, _, hbal⟩
    by_cases hfull : caps.sum ≤ r
    · have hsum_eq : d.sum = caps.sum := by clear * - hdsum hfull; omega
      have hall_eq : ∀ i (hi : i < n), d[i]'(hdl.symm ▸ hi) = caps[i]'(hcap_l.symm ▸ hi) := fun i hi =>
        s5e1_list_eq_of_le_sum d caps (by clear * - hdl hcap_l; omega)
          (fun k hk => hdle k (by clear * - hk hdl; omega)) hsum_eq i (by clear * - hi hdl; omega)
      exact ⟨d, hdl, hdle, by clear * - hdsum hfull; omega, fun _ => hall_eq, hbal⟩
    · have hrem_lt : r < caps.sum := by clear * - hfull; omega
      let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => d[k.val]'(hdl.symm ▸ k.isLt) < caps[k.val]'(hcap_l.symm ▸ k.isLt))
      have hS_ne : S.Nonempty := by
        by_contra hempty
        have hall : ∀ i (hi : i < n), d[i]'(hdl.symm ▸ hi) = caps[i]'(hcap_l.symm ▸ hi) := fun i hi => by
          have hnot : (⟨i, hi⟩ : Fin n) ∉ S := fun h => hempty ⟨⟨i, hi⟩, h⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have hle := hdle i hi; clear * - hnot hle; omega
        have heq_l : d = caps := List.ext_getElem (by clear * - hdl hcap_l; omega) (fun i hi _ => hall i (by clear * - hi hdl; omega))
        rw [heq_l] at hdsum; clear * - hdsum hrem_lt; omega
      obtain ⟨k, hkS, hk_max⟩ := Finset.exists_max_image S
        (fun i : Fin n => w_raw[i.val]'(hw_l.symm ▸ i.isLt) - 2 * d[i.val]'(hdl.symm ▸ i.isLt)) hS_ne
      have hk_lt : d[k.val]'(hdl.symm ▸ k.isLt) < caps[k.val]'(hcap_l.symm ▸ k.isLt) :=
        (Finset.mem_filter.mp hkS).2
      let d' := d.set k.val (d[k.val]'(hdl.symm ▸ k.isLt) + 1)
      have hdl' : d'.length = n := by simp [d', hdl]
      have hd'_sum : d'.sum = d.sum + 1 := by
        have hof : ∀ (L : List ℕ) (hL : L.length = n), L.sum = ∑ i : Fin n, L[i.val]'(hL.symm ▸ i.isLt) := fun L hL => by
          have heq : L = List.ofFn (fun i : Fin n => L[i.val]'(hL.symm ▸ i.isLt)) :=
            List.ext_getElem (by simp [hL]) (fun i hi _ => by simp)
          conv_lhs => rw [heq]
          rw [List.sum_ofFn]
        rw [hof d' hdl', hof d hdl, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest : ∑ i ∈ Finset.univ.erase k, d'[i.val]'(hdl'.symm ▸ i.isLt) =
            ∑ i ∈ Finset.univ.erase k, d[i.val]'(hdl.symm ▸ i.isLt) := by
          apply Finset.sum_congr rfl; intro i hi
          have hne : k.val ≠ i.val := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h.symm)
          simp only [d', List.getElem_set_ne hne]
        rw [hrest]; simp only [d', List.getElem_set_self]; omega
      refine ⟨d', hdl', fun i hi => ?_, by clear * - hd'_sum hdsum hrem_lt; omega,
        fun hgt => by clear * - hgt hrem_lt; omega, fun i hi j hj hi_lt hj_pos => ?_⟩
      · by_cases hik : i = k.val
        · subst hik; simp only [d', List.getElem_set_self]; clear * - hk_lt; omega
        · simp only [d', List.getElem_set_ne (Ne.symm hik)]; exact hdle i hi
      · by_cases hjk : j = k.val
        · subst hjk
          by_cases hik : i = k.val
          · subst hik; omega
          · simp only [d', List.getElem_set_ne (Ne.symm hik), List.getElem_set_self] at hi_lt ⊢
            have hiS : (⟨i, hi⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩
            have hle := hk_max ⟨i, hi⟩ hiS
            have h2k := h2c k.val k.isLt
            dsimp only at hle
            clear * - hle h2k hk_lt; omega
        · simp only [d', List.getElem_set_ne (Ne.symm hjk)] at hj_pos ⊢
          by_cases hik : i = k.val
          · subst hik; simp only [d', List.getElem_set_self]
            have hle := hbal k.val k.isLt j hj hk_lt hj_pos
            clear * - hle; omega
          · simp only [d', List.getElem_set_ne (Ne.symm hik)] at hi_lt ⊢
            exact hbal i hi j hj hi_lt hj_pos

/-- Uniform `best_k` hub-swap + balanced diagonal allocator for `Fam 1` (`sr = 0 ∨ ∀ i, b[i].deg ≤ c[i].deg`):
    always sets `d_start = d_end = 0`, sets `eb0 = c₁` and `eb_int = 0` when `0 < d_00`, and balances
    `d_int` via `s5e1_balanced_alloc` so `0 < eb_int[i] → 0 < d_int[j] → W[i] ≤ W[j] + 2`. -/

private lemma s5_Fam1_diag_alloc {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hdom : sr = 0 ∨ ∀ it ∈ b_cur, ∀ z ∈ c_in, it.deg ≤ z.deg)
    (k : ℕ) (hkM : k < M) (hbk3 : 3 ≤ (b_cur[k]'(by omega)).deg) :
    let b_sw := if k = 0 then b_cur else (b_cur.set 0 (b_cur[k]'(by omega))).set k (b_cur[0]'(by clear * - hblen hM3; omega))
    ∃ (d_00 : ℕ) (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      b_sw.length = M ∧
      (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) ∧
      b_sw[0]'(by dsimp only [b_sw]; split_ifs <;> simp [hblen] <;> omega) = b_cur[k]'(by omega) ∧
      (k ≠ 0 → b_sw[k]'(by dsimp only [b_sw]; split_ifs <;> simp [hblen] <;> omega) = b_cur[0]'(by clear * - hblen hM3; omega)) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ k → b_sw[i]'(by dsimp only [b_sw]; split_ifs <;> simp [hblen] <;> omega) = b_cur[i]'(by omega)) ∧
      d_00 + d_int.sum = sr ∧
      3 + d_00 + eb0 = (b_sw[0]'(by dsimp only [b_sw]; split_ifs <;> simp [hblen] <;> omega)).deg ∧
      3 + d_00 + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by clear * - hdil hi; omega) + eb_int[i]'(by clear * - hebl hi; omega) = (b_sw[i + 1]'(by dsimp only [b_sw]; split_ifs <;> simp [hblen] <;> omega)).deg ∧
        2 + d_int[i]'(by clear * - hdil hi; omega) + ec_int[i]'(by clear * - hecl hi; omega) = (c_in[i + 1]'(by clear * - hclen hi; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_00 → eb0 = c₁ ∧ ∀ i (hi : i < M - 1), eb_int[i]'(by omega) = 0) ∧
      (∀ i (hi : i < M - 1) j (hj : j < M - 1),
        0 < eb_int[i]'(hebl.symm ▸ hi) → 0 < d_int[j]'(hdil.symm ▸ hj) →
        eb_int[i]'(hebl.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) ≤
          eb_int[j]'(hebl.symm ▸ hj) + ec_int[j]'(hecl.symm ▸ hj) + 2) := by
  intro b_sw
  have hbsw_len : b_sw.length = M := by dsimp only [b_sw]; split_ifs <;> simp [hblen]
  have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := by
    dsimp only [b_sw]; split_ifs with hk0
    · rfl
    · exact s5e1_list_swap_ms b_cur 0 k (by omega) (by omega) (Ne.symm hk0)
  have hbsw0 : b_sw[0]'(by omega) = b_cur[k]'(by omega) := by
    dsimp only [b_sw]; split_ifs with hk0
    · subst hk0; rfl
    · rw [List.getElem_set_ne hk0, List.getElem_set_self]
  have hbswk : k ≠ 0 → b_sw[k]'(by omega) = b_cur[0]'(by omega) := fun hk0 => by
    dsimp only [b_sw]; split_ifs with h
    · exact (hk0 h).elim
    · simp
  have hbswo : ∀ i (hi : i < M), i ≠ 0 → i ≠ k → b_sw[i]'(by omega) = b_cur[i]'(by omega) := fun i hi hi0 hik => by
    dsimp only [b_sw]; split_ifs with hk0; rfl
    rw [List.getElem_set_ne (Ne.symm hik), List.getElem_set_ne (Ne.symm hi0)]
  have hbsw_sum : (b_sw.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ := by
    have := congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbsw_ms
    simpa [Multiset.map_coe, Multiset.sum_coe] using this.trans hsum1
  have hbsw_mem : ∀ it ∈ b_sw, it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit)
  have hcap_ge : ∀ i (hi : i < M - 1), sr = 0 ∨ (b_sw[i + 1]'(by omega)).deg ≤ (c_in[i + 1]'(by omega)).deg := fun i hi =>
    hdom.imp id (fun h => h _ (hbsw_mem _ (List.getElem_mem _)) _ (List.getElem_mem _))
  let caps : List ℕ := List.ofFn (fun i : Fin (M - 1) => (b_sw[i.val + 1]'(by omega)).deg - 2)
  have hcaps_len : caps.length = M - 1 := by simp [caps]
  have hcaps_sum : caps.sum + (b_sw[0]'(by omega)).deg + 2 * (M - 1) = (b_sw.map S5Item.deg).sum := by
    have hsp := s5e1_map_deg_sum_cons b_sw (by clear * - hbsw_len hM3; omega)
    have htl : (b_sw.tail.map (fun it => it.deg - 2)).sum + 2 * b_sw.tail.length = (b_sw.tail.map S5Item.deg).sum :=
      list_sum_sub2_items b_sw.tail (fun it hit => hb2 it (hbsw_mem it (List.mem_of_mem_tail hit)))
    have hce : caps = b_sw.tail.map (fun it => it.deg - 2) := by
      apply List.ext_getElem (by simp [caps, hbsw_len]); intro i hi _; simp [caps]
    rw [hce, hsp]; simp only [List.length_tail, hbsw_len] at htl; clear * - htl; omega
  let w_raw : List ℕ := List.ofFn (fun i : Fin (M - 1) =>
    ((b_sw[i.val + 1]'(by omega)).deg - 2) + ((c_in[i.val + 1]'(by omega)).deg - 2))
  have hw_len : w_raw.length = M - 1 := by simp [w_raw]
  have hd_ex : ∃ (d : List ℕ) (hdl : d.length = M - 1),
      (∀ i (hi : i < M - 1), d[i]'(hdl.symm ▸ hi) ≤ caps[i]'(hcaps_len.symm ▸ hi)) ∧
      d.sum = min sr caps.sum ∧
      (caps.sum < sr → ∀ i (hi : i < M - 1), d[i]'(hdl.symm ▸ hi) = caps[i]'(hcaps_len.symm ▸ hi)) ∧
      (∀ i (hi : i < M - 1) j (hj : j < M - 1),
        d[i]'(hdl.symm ▸ hi) < caps[i]'(hcaps_len.symm ▸ hi) → 0 < d[j]'(hdl.symm ▸ hj) →
        w_raw[i]'(hw_len.symm ▸ hi) - 2 * d[i]'(hdl.symm ▸ hi) ≤
          w_raw[j]'(hw_len.symm ▸ hj) - 2 * d[j]'(hdl.symm ▸ hj) + 2) := by
    by_cases hsr0 : sr = 0
    · subst hsr0
      exact ⟨List.replicate (M - 1) 0, by simp, fun i hi => by simp, by simp, fun h => by omega,
        fun i hi j hj _ hpos => by simp at hpos⟩
    · exact s5e1_balanced_alloc caps w_raw hcaps_len hw_len (fun i hi => by
        have hle := (hcap_ge i hi).resolve_left hsr0
        simp only [caps, w_raw, List.getElem_ofFn]; clear * - hle; omega) sr
  rcases hd_ex with ⟨d_int, hdil', hdle, hdsum, hdfull, hbal_d⟩
  have hb0_3 : 3 ≤ (b_sw[0]'(by omega)).deg := by rw [hbsw0]; exact hbk3
  let d_00 := sr - d_int.sum
  let eb0 := (b_sw[0]'(by omega)).deg - 3 - d_00
  let ec0 := (c_in[0]'(by omega)).deg - 3 - d_00
  let eb_int := List.ofFn (fun i : Fin (M - 1) => (b_sw[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt))
  let ec_int := List.ofFn (fun i : Fin (M - 1) => (c_in[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt))
  have hd00_le_b0 : 3 + d_00 ≤ (b_sw[0]'(by omega)).deg := by
    dsimp only [d_00]; clear * - hdsum hcaps_sum hbsw_sum hb0_3 hM3; omega
  have hd00_le_c0 : 3 + d_00 ≤ (c_in[0]'(by omega)).deg := by
    rcases hdom with rfl | hle
    · have : d_00 = 0 := by dsimp only [d_00]; omega
      clear * - this hc0; omega
    · have := hle _ (hbsw_mem _ (List.getElem_mem (n := 0) (by omega))) _ (List.getElem_mem (n := 0) (by omega))
      clear * - hd00_le_b0 this; omega
  have hdi_le_b : ∀ i (hi : i < M - 1), 2 + d_int[i]'(by omega) ≤ (b_sw[i + 1]'(by omega)).deg := fun i hi => by
    have h1 := hdle i (by omega); simp only [caps, List.getElem_ofFn] at h1
    have h2 := hb2 _ (hbsw_mem _ (List.getElem_mem (n := i + 1) (by omega))); clear * - h1 h2; omega
  have hdi_le_c : ∀ i (hi : i < M - 1), 2 + d_int[i]'(by omega) ≤ (c_in[i + 1]'(by omega)).deg := fun i hi => by
    rcases hcap_ge i hi with hsr0 | hle
    · have h0 : d_int[i]'(by omega) = 0 := by
        have := List.le_sum_of_mem (List.getElem_mem (l := d_int) (n := i) (by omega)); clear * - this hdsum hsr0; omega
      have h2 := hc2 _ (List.getElem_mem (n := i + 1) (by omega)); clear * - h0 h2; omega
    · have := hdi_le_b i hi; clear * - this hle; omega
  have hdi_ofFn : (List.ofFn (fun i : Fin (M - 1) => d_int[i.val]'(hdil'.symm ▸ i.isLt))).sum = d_int.sum := by
    have heq : List.ofFn (fun i : Fin (M - 1) => d_int[i.val]'(hdil'.symm ▸ i.isLt)) = d_int := by
      apply List.ext_getElem (by simp [hdil']); intro i hi _; simp
    rw [heq]
  have hsum_eb : eb0 + eb_int.sum = c₁ := by
    have h1 : (eb_int.sum + d_int.sum) = caps.sum := by
      have hpair : ∀ (n : ℕ) (f g : Fin n → ℕ), (List.ofFn (fun i => f i + g i)).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
        intro n f g; simp only [List.sum_ofFn]; exact Finset.sum_add_distrib
      have heq : caps = List.ofFn (fun i : Fin (M - 1) =>
          ((b_sw[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt)) + d_int[i.val]'(hdil'.symm ▸ i.isLt)) := by
        apply List.ext_getElem (by simp [caps]); intro i hi _
        have := hdle i (by omega); simp only [caps, List.getElem_ofFn] at this ⊢; omega
      rw [congrArg List.sum heq, hpair, hdi_ofFn]
    dsimp only [eb0, d_00] at *; clear * - h1 hdsum hcaps_sum hbsw_sum hd00_le_b0 hM3; omega
  have hsum_ec : ec0 + ec_int.sum = b₁ := by
    have hcc : (c_in.map S5Item.deg).sum = (c_in[0]'(by omega)).deg +
        (List.ofFn (fun i : Fin (M - 1) => (c_in[i.val + 1]'(by omega)).deg - 2)).sum + 2 * (M - 1) := by
      have hsp := s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega)
      have htl := list_sum_sub2_items c_in.tail (fun it hit => hc2 it (List.mem_of_mem_tail hit))
      have hce : List.ofFn (fun i : Fin (M - 1) => (c_in[i.val + 1]'(by omega)).deg - 2) = c_in.tail.map (fun it => it.deg - 2) := by
        apply List.ext_getElem (by simp [hclen]); intro i hi _; simp
      rw [hce, hsp]; simp only [List.length_tail, hclen] at htl; clear * - htl; omega
    have h1 : ec_int.sum + d_int.sum = (List.ofFn (fun i : Fin (M - 1) => (c_in[i.val + 1]'(by omega)).deg - 2)).sum := by
      have hpair : ∀ (n : ℕ) (f g : Fin n → ℕ), (List.ofFn (fun i => f i + g i)).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
        intro n f g; simp only [List.sum_ofFn]; exact Finset.sum_add_distrib
      have heq : List.ofFn (fun i : Fin (M - 1) => (c_in[i.val + 1]'(by omega)).deg - 2) =
          List.ofFn (fun i : Fin (M - 1) => ((c_in[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt)) + d_int[i.val]'(hdil'.symm ▸ i.isLt)) := by
        apply List.ext_getElem (by simp); intro i hi _
        have := hdi_le_c i (by simp at hi; omega); simp only [List.getElem_ofFn]; omega
      rw [congrArg List.sum heq, hpair, hdi_ofFn]
    dsimp only [ec0, d_00] at *; clear * - h1 hdsum hcc hsum1 hsum2 hd00_le_c0 hM3; omega
  refine ⟨d_00, d_int, eb_int, ec_int, eb0, ec0, by omega, by simp [eb_int], by simp [ec_int],
    hbsw_len, hbsw_ms, hbsw0, hbswk, hbswo,
    by dsimp only [d_00]; clear * - hdsum; omega,
    by dsimp only [eb0]; clear * - hd00_le_b0; omega,
    by dsimp only [ec0]; clear * - hd00_le_c0; omega,
    fun i hi => ⟨by simp only [eb_int, List.getElem_ofFn]; have := hdi_le_b i hi; omega,
      by simp only [ec_int, List.getElem_ofFn]; have := hdi_le_c i hi; omega⟩,
    hsum_eb, hsum_ec, fun hd00_pos => ?_, fun i hi j hj hebi hdj => ?_⟩
  · have hlt_sr : caps.sum < sr := by dsimp only [d_00] at hd00_pos; clear * - hd00_pos hdsum; omega
    have hzi : ∀ i (hi : i < M - 1), eb_int[i]'(by simp [eb_int]; omega) = 0 := fun i hi => by
      have := hdfull hlt_sr i (by omega)
      simp only [eb_int, caps, List.getElem_ofFn] at this ⊢; omega
    have hsum0 : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; exact hzi i (by simp [eb_int] at hi; omega))
    exact ⟨by clear * - hsum_eb hsum0; omega, hzi⟩
  · have hlt_i : d_int[i]'(hdil'.symm ▸ hi) < caps[i]'(hcaps_len.symm ▸ hi) := by
      simp only [eb_int, caps, List.getElem_ofFn] at hebi ⊢; clear * - hebi; omega
    have hbal := hbal_d i hi j hj hlt_i hdj
    have hbi := hdi_le_b i hi; have hci := hdi_le_c i hi
    have hbj := hdi_le_b j hj; have hcj := hdi_le_c j hj
    simp only [eb_int, ec_int, w_raw, List.getElem_ofFn] at hbal ⊢
    clear * - hbal hbi hci hbj hcj; omega

/-- Arithmetic helper proving `hO1ov` / `hO3ov` for `s5_place_gt1_box` when a single bin fails
    `D_side - 1 ≤ W_side + u_side` by at most `1` (the `b_sw[u+1].deg = 3, k' = 1` corner). -/

private lemma s5_box_ov_tight_helper {M hi0 hi1 hi2 O0 O1 O3 W0 W1 W3 u0 u1 u3 n0 D1 : ℕ}
    (hHisum : hi0 + hi1 + hi2 = O0 + O1 + O3 + (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hB1 : O1 + W1 + u1 ≤ hi0 + hi1)
    (hgt : hi1 < O1)
    (hcase : D1 - 1 ≤ W1 + u1 ∨ (O1 = D1 ∧ 2 ≤ D1 ∧ D1 - 2 ≤ W1 + u1 ∧ D1 - 2 ≤ W0 + u0 ∧
      (hi1 = D1 - 1 ∧ hi0 = D1 - 1 → False))) :
    O1 + (D1 - 1) ≤ hi0 + hi1 ∨ (O1 ≤ hi0 ∧ hi1 ≤ W0 + W1 + u0 + u1 + n0 ∧ O3 ≤ hi2) := by
  have _ := M
  rcases hcase with hle | ⟨hO1, hD1, hW1, hW0, hne⟩
  · exact Or.inl (by clear * - hB1 hle; omega)
  · by_cases hov : O1 + (D1 - 1) ≤ hi0 + hi1
    · exact Or.inl hov
    · right
      have heq : hi0 + hi1 = O1 + W1 + u1 := by clear * - hB1 hov hW1; omega
      have hO3 : O3 ≤ hi2 := by clear * - hHisum heq; omega
      have hhi1_le : hi1 ≤ D1 - 2 := by
        by_contra hlt; have h1 : hi1 = D1 - 1 := by clear * - hgt hO1 hlt; omega
        have h0 : hi0 = D1 - 1 := by clear * - heq h1 hO1 hW1 hov; omega
        exact hne ⟨h1, h0⟩
      exact ⟨by clear * - heq hO1 hW1 hhi1_le hD1; omega, by clear * - hhi1_le hW0 hW1 hD1; omega, hO3⟩

/-- Helper 1 for `s5_originA1_Fam1_finish`: proves `2 * (O u + W u) ≤ D_tot + (b₁ + c₁) + 2`. -/

private lemma s5_Fam1_2OW_bound {M sr b₁ c₁ Y_top d_00 eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hY4 : 4 ≤ Y_top)
    (b_cur b_sw c_in : List S5Item) (hbswl : b_sw.length = M) (hclen : c_in.length = M)
    (hbswms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item))
    (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_geY : ∀ it ∈ c_in, Y_top ≤ it.deg)
    (hfam1 : sr = 0 ∨ ∀ it ∈ b_cur, it.deg ≤ Y_top)
    (hpartC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧ y ≤ Y_top ∧
      (k = y - 1 ∨ sr = 0 ∨ ((∀ z ∈ b_cur, z.deg ≤ k + 3) ∧ (∃ z ∈ b_cur, z.deg ≤ 3))))
    (hdeg2 : ∀ it ∈ b_cur, it.deg = 2 → it.dF = 0 ∨ ∃ op ∈ it.ops, 2 * it.dF ≤ s5ItemsDF b_cur + s5OpDF op)
    (hbk_max : 0 < sr → ∀ z ∈ b_cur, 3 ≤ z.deg → z.dF ≤ (b_sw[0]'(by omega)).dF)
    (hbk_sr0 : sr = 0 → ∀ z ∈ b_cur, 3 ≤ z.deg → z.dF + z.deg ≤ (b_sw[0]'(by omega)).dF + (b_sw[0]'(by omega)).deg)
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + eb0 = (b_sw[0]'(by omega)).deg)
    (hc0_eq : 3 + d_00 + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hi; omega) + eb_int[i]'(by clear * - hebl hi; omega) = (b_sw[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil hi; omega) + ec_int[i]'(by clear * - hecl hi; omega) = (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (hec_tot : ec0 + ec_int.sum = b₁)
    (hd00_eb : 0 < d_00 → eb0 = c₁ ∧ ∀ i (hi : i < M - 1), eb_int[i]'(by clear * - hebl hi; omega) = 0)
    (hbal : ∀ i (hi : i < M - 1) j (hj : j < M - 1),
      0 < eb_int[i]'(hebl.symm ▸ hi) → 0 < d_int[j]'(hdil.symm ▸ hj) →
      eb_int[i]'(hebl.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) ≤
        eb_int[j]'(hebl.symm ▸ hj) + ec_int[j]'(hecl.symm ▸ hj) + 2)
    (hsrc : sr + 3 ≤ M + c₁)
    (hD_sp : (b_sw[0]'(by omega)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(by omega)).dF)).sum = s5ItemsDF b_cur)
    (hW_sp : (eb0 + ec0) + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = b₁ + c₁) :
    ∀ u : Fin (M - 1),
      2 * ((b_sw[u.val + 1]'(by omega)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))) ≤
        s5ItemsDF b_cur + (b₁ + c₁) + 2 := by
  intro u
  let O : Fin (M - 1) → ℕ := fun v => (b_sw[v.val + 1]'(by omega)).dF
  let W : Fin (M - 1) → ℕ := fun v => eb_int[v.val]'(by omega) + ec_int[v.val]'(by omega)
  let O0 := (b_sw[0]'(by omega)).dF
  let W0 := eb0 + ec0
  have hbsw_mem : ∀ it ∈ b_sw, it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hD_sp' : O0 + ((List.finRange (M - 1)).map O).sum = s5ItemsDF b_cur := hD_sp
  have hW_sp' : W0 + ((List.finRange (M - 1)).map W).sum = b₁ + c₁ := hW_sp
  have hsum_fin : ∀ (L : List ℕ) (hL : L.length = M - 1),
      L.sum = ∑ v : Fin (M - 1), L[v.val]'(hL.symm ▸ v.isLt) := fun L hL => by
    have heq : L = List.ofFn (fun v : Fin (M - 1) => L[v.val]'(hL.symm ▸ v.isLt)) :=
      List.ext_getElem (by simp [hL]) (fun i hi _ => by simp)
    conv_lhs => rw [heq]
    rw [List.sum_ofFn]
  have hW_pair : ∀ v : Fin (M - 1), v ≠ u → W u + W v ≤ ((List.finRange (M - 1)).map W).sum := fun v hvu => by
    have hof : ((List.finRange (M - 1)).map W).sum = ∑ x : Fin (M - 1), W x := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hof]
    have hle := Finset.sum_le_sum_of_subset (f := W) (Finset.subset_univ ({u, v} : Finset (Fin (M - 1))))
    rw [Finset.sum_pair hvu.symm] at hle; exact hle
  have hex_v_ne : ∃ v : Fin (M - 1), v ≠ u := by
    by_cases hu0 : u.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  change 2 * (O u + W u) ≤ s5ItemsDF b_cur + (b₁ + c₁) + 2
  by_cases hsr0 : sr = 0
  · have hd0 : d_00 = 0 := by clear * - hd_tot hsr0; omega
    have hdu : d_int[u.val]'(hdil.symm ▸ u.isLt) = 0 := by
      have := List.le_sum_of_mem (List.getElem_mem (l := d_int) (n := u.val) (hdil.symm ▸ u.isLt)); clear * - this hd_tot hsr0; omega
    have hptu := hpt u.val u.isLt
    have hcu_le : (c_in[u.val + 1]'(by clear * - hclen; omega)).deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg :=
      list_pairwise_ge_getElem hcpw (i := 0) (j := u.val + 1) (by omega) (by omega)
    have hOu_sum := List.le_sum_of_mem (List.mem_map_of_mem (f := O) (List.mem_finRange u))
    have hWu_sum := List.le_sum_of_mem (List.mem_map_of_mem (f := W) (List.mem_finRange u))
    by_cases h3 : 3 ≤ (b_sw[u.val + 1]'(by clear * - hbswl; omega)).deg
    · have hmax := hbk_sr0 hsr0 _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega))) h3
      have hOW_le : O u + W u ≤ O0 + W0 + 2 := by
        dsimp only [O, O0, W, W0]; clear * - hmax hptu hb0_eq hc0_eq hcu_le hd0 hdu; omega
      clear * - hOW_le hOu_sum hWu_sum hD_sp' hW_sp'; omega
    · have h2 : (b_sw[u.val + 1]'(by clear * - hbswl; omega)).deg = 2 := by
        have := (hb_all _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega)))).1
        clear * - this h3; omega
      have hWu_W0 : W u ≤ W0 + 1 := by
        dsimp only [W, W0]; clear * - hptu hb0_eq hc0_eq hcu_le hd0 hdu h2; omega
      rcases hex_v_ne with ⟨v, hvu⟩
      have hWv : Y_top - 2 ≤ W v := by
        have hptv := hpt v.val v.isLt
        have hcv := hc_geY _ (List.getElem_mem (l := c_in) (n := v.val + 1) (by clear * - hclen; omega))
        have hdv0 : d_int[v.val]'(hdil.symm ▸ v.isLt) = 0 := by
          have := List.le_sum_of_mem (List.getElem_mem (l := d_int) (n := v.val) (hdil.symm ▸ v.isLt)); clear * - this hd_tot hsr0; omega
        dsimp only [W]; clear * - hptv hcv hdv0; omega
      have h2s := hW_pair v hvu
      have h2O : 2 * O u ≤ s5ItemsDF b_cur + Y_top - 1 := by
        rcases hdeg2 _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega))) h2 with h0 | ⟨op, hop, hle⟩
        · dsimp only [O]; clear * - h0 hY4; omega
        · rcases hpartC _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega))) op hop with ⟨y, k, rfl, hk1, hky, hyY, _⟩
          simp only [s5OpDF] at hle; dsimp only [O]; clear * - hle hk1 hyY hY4; omega
      clear * - h2O hWu_W0 hWv h2s hW_sp' hY4; omega
  · have hsr_pos : 0 < sr := by clear * - hsr0; omega
    have hbu_leY : (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤ Y_top :=
      (hfam1.resolve_left hsr0) _ (hbsw_mem _ (List.getElem_mem _))
    have hptu := hpt u.val u.isLt
    have hcu_le := list_pairwise_ge_getElem hcpw (i := 0) (j := u.val + 1) (Nat.succ_pos _) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)
    have hW_u_sum := List.le_sum_of_mem (List.mem_map_of_mem (f := W) (List.mem_finRange u))
    by_cases h3 : 3 ≤ (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg
    · have hOu : O u ≤ O0 := hbk_max hsr_pos _ (hbsw_mem _ (List.getElem_mem (n := u.val + 1) (hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt))) h3
      have hOu_sum := List.le_sum_of_mem (List.mem_map_of_mem (f := O) (List.mem_finRange u))
      have h2W : 2 * W u ≤ b₁ + c₁ + 2 := by
        by_cases hd0 : d_00 = 0
        · by_cases hebu : eb_int[u.val]'(hebl.symm ▸ u.isLt) = 0
          · dsimp only [W, W0] at hW_u_sum hW_sp' ⊢
            clear * - hptu hc0_eq hcu_le hd0 hebu h3 hW_u_sum hW_sp'; omega
          · by_cases hex_j : ∃ j : Fin (M - 1), j ≠ u ∧ 0 < d_int[j.val]'(hdil.symm ▸ j.isLt)
            · rcases hex_j with ⟨j, hju, hdj⟩
              have hle := hbal u.val u.isLt j.val j.isLt (by clear * - hebu; omega) hdj
              have hpair := hW_pair j hju
              dsimp only [W] at hpair hW_sp' ⊢; clear * - hle hpair hW_sp'; omega
            · have hdu_eq : d_int[u.val]'(hdil.symm ▸ u.isLt) = d_int.sum := by
                rw [hsum_fin d_int hdil, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
                have hz : ∑ j ∈ Finset.univ.erase u, d_int[j.val]'(hdil.symm ▸ j.isLt) = 0 :=
                  Finset.sum_eq_zero (fun j hj => by by_contra hne; exact hex_j ⟨j, Finset.ne_of_mem_erase hj, by omega⟩)
                omega
              have hdu_pos : 1 ≤ d_int[u.val]'(hdil.symm ▸ u.isLt) := by clear * - hdu_eq hd_tot hd0 hsr_pos; omega
              rcases hex_v_ne with ⟨v, hvu⟩
              have hdv0 : d_int[v.val]'(hdil.symm ▸ v.isLt) = 0 := by by_contra hne; exact hex_j ⟨v, hvu, by omega⟩
              have hptv := hpt v.val v.isLt
              have hcv := hc_geY _ (List.getElem_mem (l := c_in) (n := v.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt))
              have hpair := hW_pair v hvu
              dsimp only [W, W0] at hpair hW_sp' ⊢
              clear * - hdu_pos hdv0 hptu hptv hcv hc0_eq hcu_le hbu_leY hpair hW_sp' hd0; omega
        · rcases hd00_eb (by clear * - hd0; omega) with ⟨heb0_eq, hebi0⟩
          have hzu := hebi0 u.val u.isLt
          have hb0_leY : (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ≤ Y_top :=
            (hfam1.resolve_left hsr0) _ (hbsw_mem _ (List.getElem_mem _))
          by_cases hex_v : ∃ v : Fin (M - 1), v ≠ u ∧ d_int[v.val]'(hdil.symm ▸ v.isLt) = 0
          · rcases hex_v with ⟨v, hvu, hdv0⟩
            have hptv := hpt v.val v.isLt
            have hcv := hc_geY _ (List.getElem_mem (l := c_in) (n := v.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt))
            have hpair := hW_pair v hvu
            dsimp only [W, W0] at hpair hW_sp' ⊢
            clear * - hzu heb0_eq hb0_eq hb0_leY hc0_eq hcu_le hptu hptv hcv hdv0 hpair hW_sp'; omega
          · have hd_ge : (M - 2) + d_int[u.val]'(hdil.symm ▸ u.isLt) ≤ d_int.sum := by
              rw [hsum_fin d_int hdil, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
              have h1 : ∑ v ∈ Finset.univ.erase u, 1 ≤ ∑ v ∈ Finset.univ.erase u, d_int[v.val]'(hdil.symm ▸ v.isLt) :=
                Finset.sum_le_sum (fun v hv => by by_contra h0; exact hex_v ⟨v, Finset.ne_of_mem_erase hv, by omega⟩)
              simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin] at h1
              clear * - h1; omega
            dsimp only [W, W0] at hW_u_sum hW_sp' ⊢
            clear * - hd_ge hd_tot hsrc hzu heb0_eq hc0_eq hcu_le hptu hW_u_sum hW_sp' hM3; omega
      clear * - hOu hOu_sum hD_sp' h2W; omega
    · have h2 : (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2 := by
        have := (hb_all _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)))).1; clear * - this h3; omega
      have hdu0 : d_int[u.val]'(hdil.symm ▸ u.isLt) = 0 := by clear * - hptu h2; omega
      have hebu0 : eb_int[u.val]'(hebl.symm ▸ u.isLt) = 0 := by clear * - hptu h2; omega
      have hsum_er : (M - 2) * (Y_top - 2) ≤
          (∑ v ∈ Finset.univ.erase u, d_int[v.val]'(hdil.symm ▸ v.isLt)) +
          (∑ v ∈ Finset.univ.erase u, ec_int[v.val]'(hecl.symm ▸ v.isLt)) := by
        rw [← Finset.sum_add_distrib]
        have hle : ∑ _v ∈ Finset.univ.erase u, (Y_top - 2) ≤
            ∑ v ∈ Finset.univ.erase u, (d_int[v.val]'(hdil.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt)) :=
          Finset.sum_le_sum (fun v _ => by
            have hptv := hpt v.val v.isLt
            have hcv := hc_geY _ (List.getElem_mem (l := c_in) (n := v.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt))
            clear * - hptv hcv; omega)
        simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin] at hle
        exact hle
      have hd_er : ∑ v ∈ Finset.univ.erase u, d_int[v.val]'(hdil.symm ▸ v.isLt) = d_int.sum := by
        rw [hsum_fin d_int hdil, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdu0, zero_add]
      have hec_er : ec_int[u.val]'(hecl.symm ▸ u.isLt) +
          ∑ v ∈ Finset.univ.erase u, ec_int[v.val]'(hecl.symm ▸ v.isLt) = ec_int.sum := by
        rw [hsum_fin ec_int hecl, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hmul_lb : (M - 2) + (Y_top - 3) ≤ (M - 2) * (Y_top - 2) := by
        have h1 : 1 * (Y_top - 3) ≤ (M - 2) * (Y_top - 3) := Nat.mul_le_mul_right _ (by clear * - hM3; omega)
        have h2' : (M - 2) * (Y_top - 2) = (M - 2) * (Y_top - 3) + (M - 2) := by
          rw [← Nat.mul_add_one]; congr 1; clear * - hY4; omega
        clear * - h1 h2'; omega
      have h2O : 2 * O u ≤ s5ItemsDF b_cur + Y_top - 1 := by
        rcases hdeg2 _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt))) h2 with h0 | ⟨op, hop, hle⟩
        · dsimp only [O]; clear * - h0 hY4; omega
        · rcases hpartC _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt))) op hop with ⟨y, k, rfl, hk1, hky, hyY, _⟩
          simp only [s5OpDF] at hle; dsimp only [O]; clear * - hle hk1 hyY hY4; omega
      dsimp only [W]
      clear * - hsum_er hd_er hec_er hmul_lb hd_tot hec_tot hc0_eq hcu_le hptu hdu0 hebu0 hsrc h2O hM3 hY4; omega

/-- Helper 2 for `s5_originA1_Fam1_finish`: proves `2 * (Dm - 1) ≤ (b₁ + c₁) + u_tot + cl.length`. -/

private lemma s5_Fam1_2Dm_bound {M sr b₁ c₁ Y_top d_00 eb0 ec0 ym km Dm u_tot : ℕ}
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hY4 : 4 ≤ Y_top)
    (b_cur b_sw c_in : List S5Item) (hblen : b_cur.length = M) (hbswl : b_sw.length = M) (hclen : c_in.length = M)
    (hbswms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item))
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_geY : ∀ it ∈ c_in, Y_top ≤ it.deg)
    (hfam1 : sr = 0 ∨ ∀ it ∈ b_cur, it.deg ≤ Y_top)
    (htail1 : 0 < sr → ∀ it ∈ b_cur, (4 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ op rest, it.ops = op :: rest → ∀ q ∈ rest, s5OpDF q = 1))
    (hb0_ge3 : 3 ≤ (b_sw[0]'(by omega)).deg)
    (hbk_max : 0 < sr → ∀ z ∈ b_cur, 3 ≤ z.deg → z.dF ≤ (b_sw[0]'(by omega)).dF)
    (it_m : S5Item) (hit_m : it_m ∈ b_cur) (hop_m : S5Op.partC ym km ∈ it_m.ops)
    (hDm_eq : ym - km = Dm) (hDm_ge3 : 3 ≤ Dm) (hkm1 : 1 ≤ km) (hymY : ym ≤ Y_top)
    (hkm_inv : km = ym - 1 ∨ sr = 0 ∨ ((∀ z ∈ b_cur, z.deg ≤ km + 3) ∧ (∃ z ∈ b_cur, z.deg ≤ 3)))
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hb0_eq : 3 + d_00 + eb0 = (b_sw[0]'(by omega)).deg)
    (hc0_eq : 3 + d_00 + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hi; omega) + eb_int[i]'(by clear * - hebl hi; omega) = (b_sw[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil hi; omega) + ec_int[i]'(by clear * - hecl hi; omega) = (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hW_sp : (eb0 + ec0) + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = b₁ + c₁)
    (hu_ge : ∀ i (hi : i < M), ((b_sw[i]'(by omega)).ops.filter (fun op : S5Op => decide (s5OpDF op = 1))).length ≤ u_tot)
    (cl : List (Fin (M - 1)))
    (hcl_mem_of : ∀ u : Fin (M - 1), (b_sw[u.val + 1]'(by omega)).dF = 0 → eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0 → u ∈ cl) :
    2 * (Dm - 1) ≤ (b₁ + c₁) + u_tot + cl.length := by
  have hbsw_mem : ∀ it ∈ b_sw, it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hb_cur_mem : ∀ it ∈ b_cur, it ∈ b_sw := fun it hit => Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit)
  have hc0_geY : Y_top ≤ (c_in[0]'(by omega)).deg := hc_geY _ (List.getElem_mem _)
  have hc_sum_ge : M * Y_top ≤ (c_in.map S5Item.deg).sum := by
    simpa [hclen] using list_length_mul_le_sum (L := c_in.map S5Item.deg) (a := Y_top)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; exact hc_geY it hit)
  have hsr0_close : sr = 0 → 2 * (Dm - 1) ≤ (b₁ + c₁) + u_tot + cl.length := fun hsr0 => by
    have hmul2 : M * (Y_top - 2) + 2 * M = M * Y_top := by
      rw [Nat.mul_comm 2 M, ← Nat.mul_add]; congr 1; clear * - hY4; omega
    have hb1_ge : M * (Y_top - 2) ≤ b₁ + c₁ := by clear * - hc_sum_ge hmul2 hsum1 hsum2 hsr0 hc1 hY4; omega
    have h3Y : 3 * (Y_top - 2) ≤ b₁ + c₁ := le_trans (Nat.mul_le_mul_right _ hM3) hb1_ge
    clear * - h3Y hDm_eq hkm1 hymY hY4; omega
  by_cases hsr0 : sr = 0
  · exact hsr0_close hsr0
  rcases hkm_inv with hk_eq | hsr0' | ⟨hble_k3, ⟨z3, hz3_in, hz3_le3⟩⟩
  · clear * - hk_eq hDm_eq hDm_ge3; omega
  · exact (hsr0 hsr0').elim
  · have hb_sum_le : (b_cur.map S5Item.deg).sum + km ≤ M * (km + 3) := by
      rcases List.mem_iff_getElem.mp hz3_in with ⟨iz, hiz, hiz_eq⟩
      have h1 : (b_cur.map S5Item.deg).sum = ∑ i : Fin M, (b_cur[i.val]'(by omega)).deg := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hblen]); intro i hi _; simp
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨iz, by omega⟩ : Fin M))]
      have hrest : ∑ i ∈ Finset.univ.erase (⟨iz, by omega⟩ : Fin M), (b_cur[i.val]'(by omega)).deg ≤ (M - 1) * (km + 3) := by
        have := Finset.sum_le_card_nsmul (Finset.univ.erase (⟨iz, by omega⟩ : Fin M))
          (fun i : Fin M => (b_cur[i.val]'(by omega)).deg) (km + 3) (fun i _ => hble_k3 _ (List.getElem_mem _))
        simp at this; exact this
      have hiz_le : (b_cur[iz]'(by omega)).deg ≤ 3 := by rw [hiz_eq]; exact hz3_le3
      have hM_mul : (M - 1) * (km + 3) + (km + 3) = M * (km + 3) := by
        have : M = (M - 1) + 1 := by omega
        conv_rhs => rw [this, Nat.add_mul, one_mul]
      dsimp only; clear * - hrest hiz_le hM_mul; omega
    have hW_ge : M * (Y_top - (km + 3)) + km + 2 * c₁ ≤ b₁ + c₁ := by
      by_cases hle : km + 3 ≤ Y_top
      · have hmul : M * (km + 3) + M * (Y_top - (km + 3)) = M * Y_top := by rw [← Nat.mul_add]; congr 1; omega
        clear * - hb_sum_le hc_sum_ge hsum2 hmul; omega
      · have : Y_top - (km + 3) = 0 := by omega
        rw [this, mul_zero, zero_add]
        have hb_le_Y : (b_cur.map S5Item.deg).sum + (Y_top - 3) ≤ M * Y_top := by
          rcases List.mem_iff_getElem.mp hz3_in with ⟨iz, hiz, hiz_eq⟩
          have h1 : (b_cur.map S5Item.deg).sum = ∑ i : Fin M, (b_cur[i.val]'(by omega)).deg := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hblen]); intro i hi _; simp
          rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨iz, by omega⟩ : Fin M))]
          have hrest : ∑ i ∈ Finset.univ.erase (⟨iz, by omega⟩ : Fin M), (b_cur[i.val]'(by omega)).deg ≤ (M - 1) * Y_top := by
            have := Finset.sum_le_card_nsmul (Finset.univ.erase (⟨iz, by omega⟩ : Fin M))
              (fun i : Fin M => (b_cur[i.val]'(by omega)).deg) Y_top
              (fun i _ => (hfam1.resolve_left hsr0) _ (List.getElem_mem _))
            simp at this; exact this
          have hiz_le : (b_cur[iz]'(by omega)).deg ≤ 3 := by rw [hiz_eq]; exact hz3_le3
          have hM_mul : (M - 1) * Y_top + Y_top = M * Y_top := by
            have : M = (M - 1) + 1 := by omega
            conv_rhs => rw [this, Nat.add_mul, one_mul]
          dsimp only; clear * - hrest hiz_le hM_mul hY4; omega
        clear * - hb_le_Y hc_sum_ge hsum2 hle hkm1 hymY hDm_eq hDm_ge3; omega
    by_cases h4 : 4 ≤ Dm
    · have h3m : 3 * (Dm - 3) ≤ M * (Y_top - (km + 3)) :=
        le_trans (Nat.mul_le_mul_left 3 (by clear * - hDm_eq hymY; omega)) (Nat.mul_le_mul_right _ hM3)
      clear * - hW_ge h3m hkm1 hc1 h4; omega
    · have hDm3_eq : Dm = 3 := by omega
      by_cases hge4 : 4 ≤ b₁ + c₁ + u_tot
      · clear * - hge4 hDm3_eq; omega
      · have hY4_eq : Y_top = 4 ∧ km = 1 ∧ c₁ = 1 ∧ b₁ = 2 ∧ u_tot = 0 := by
          have h3m := Nat.mul_le_mul_right (Y_top - (km + 3)) hM3
          clear * - hW_ge h3m hge4 hkm1 hymY hDm_eq hDm3_eq hY4 hc1 hb1; omega
        have hsr_pos : 0 < sr := by clear * - hsr0; omega
        have hb_all_le4 : ∀ it ∈ b_sw, it.deg ≤ 4 := fun it hit => by
          have := hble_k3 it (hbsw_mem it hit); omega
        have hcl_pos : 1 ≤ cl.length := by
          by_contra hcl0
          have hclz : cl.length = 0 := by omega
          have hsum_b : (b_sw.map S5Item.deg).sum = 4 * M - 1 := by
            have hs : (b_sw.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
              have := congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbswms; simpa using this
            have hc4 : 4 * M ≤ (c_in.map S5Item.deg).sum := by rw [Nat.mul_comm, ← hY4_eq.1]; exact hc_sum_ge
            have hb4 : (b_cur.map S5Item.deg).sum + 1 ≤ 4 * M := by
              rw [Nat.mul_comm, show 4 = km + 3 by clear * - hY4_eq; omega]; clear * - hb_sum_le hY4_eq; omega
            clear * - hs hb4 hc4 hsum2 hY4_eq; omega
          have h4_df0 : ∀ i (hi : i < M), (b_sw[i]'(by omega)).deg = 4 → (b_sw[i]'(by omega)).dF = 0 := fun i hi h4i => by
            have h1 := (htail1 hsr_pos _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := i) (by omega)))).1 (by omega)
            have hsub : (b_sw[i]'(by omega)).ops.filter (fun op => decide (s5OpDF op = 1)) = (b_sw[i]'(by omega)).ops :=
              List.filter_eq_self.mpr (fun op hop => by simp [h1 op hop])
            have hlen_op : ∀ L : List S5Op, (∀ op ∈ L, s5OpDF op = 1) → s5OpsDF L = L.length := by
              clear * - ; intro L; induction L with
              | nil => intro _; simp [s5OpsDF]
              | cons a r ih => intro h; simp [s5OpsDF, h a (by simp), ih (fun x hx => h x (by simp [hx]))]; omega
            have hdf_eq : (b_sw[i]'(by omega)).dF = (b_sw[i]'(by omega)).ops.length := hlen_op _ h1
            have hle := hu_ge i hi; rw [hsub] at hle; clear * - hdf_eq hle hY4_eq; omega
          have hnt_d4 : ∀ i (hi : i < M), i ≠ 0 → (b_sw[i]'(by omega)).deg = 4 := by
            by_contra hall; push Not at hall
            rcases hall with ⟨j, hj, hj0, hne4⟩
            have hbj3 : (b_sw[j]'(by omega)).deg ≤ 3 := by have := hb_all_le4 _ (List.getElem_mem (l := b_sw) (n := j) (by omega)); omega
            have h0_deg3 : (b_sw[0]'(by omega)).deg = 3 := by
              by_contra hne3
              have h04 : (b_sw[0]'(by omega)).deg = 4 := by have := hb_all_le4 _ (List.getElem_mem (l := b_sw) (n := 0) (by omega)); omega
              have h0_df0 := h4_df0 0 (by omega) h04
              have hitm_2 : it_m.deg = 2 := by
                by_contra hne2; have h3' : 3 ≤ it_m.deg := by have := (hb_all it_m hit_m).1; omega
                have hz0 : it_m.dF = 0 := by have := hbk_max hsr_pos it_m hit_m h3'; clear * - this h0_df0; omega
                have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := s5OpDF) hop_m)
                have hsum_op : ∀ L : List S5Op, s5OpsDF L = (L.map s5OpDF).sum := by
                  clear * - ; intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih => simp [s5OpsDF, ih]
                have := hsum_op it_m.ops
                simp only [S5Item.dF, this] at hz0; simp only [s5OpDF] at hle; clear * - hz0 hle hDm_eq hDm3_eq; omega
              have hsum_le2 : (b_sw.map S5Item.deg).sum ≤ 4 * M - 2 := by
                rcases List.mem_iff_getElem.mp (hb_cur_mem it_m hit_m) with ⟨im, him, him_eq⟩
                have h1 : (b_sw.map S5Item.deg).sum = ∑ i : Fin M, (b_sw[i.val]'(by omega)).deg := by
                  rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbswl]); intro i hi _; simp
                rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨im, by omega⟩ : Fin M))]
                have hrest := Finset.sum_le_card_nsmul (Finset.univ.erase (⟨im, by omega⟩ : Fin M))
                  (fun i : Fin M => (b_sw[i.val]'(by omega)).deg) 4 (fun i _ => hb_all_le4 _ (List.getElem_mem _))
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hrest
                simp only [smul_eq_mul] at hrest
                have him2 : (b_sw[im]'(by omega)).deg = 2 := by rw [him_eq]; exact hitm_2
                dsimp only; clear * - hrest him2 hM3; omega
              clear * - hsum_b hsum_le2 hM3; omega
            have hsum_le2 : (b_sw.map S5Item.deg).sum ≤ 4 * M - 2 := by
              have h1 : (b_sw.map S5Item.deg).sum = ∑ i : Fin M, (b_sw[i.val]'(by omega)).deg := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbswl]); intro i hi _; simp
              rw [h1]
              have hsub : ({⟨0, by omega⟩, ⟨j, by omega⟩} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
              have hne_f : (⟨0, by omega⟩ : Fin M) ≠ ⟨j, by omega⟩ := fun h => hj0 (by have := congrArg Fin.val h; simp at this; omega)
              rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne_f]
              have hrest := Finset.sum_le_card_nsmul (Finset.univ \ {⟨0, by omega⟩, ⟨j, by omega⟩})
                (fun i : Fin M => (b_sw[i.val]'(by omega)).deg) 4 (fun i _ => hb_all_le4 _ (List.getElem_mem _))
              have hcard : (Finset.univ \ ({⟨0, by omega⟩, ⟨j, by omega⟩} : Finset (Fin M))).card = M - 2 := by
                rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne_f, Finset.card_univ, Fintype.card_fin]
              rw [hcard] at hrest; simp only [smul_eq_mul] at hrest
              dsimp only; clear * - hrest h0_deg3 hbj3 hM3; omega
            clear * - hsum_b hsum_le2 hM3; omega
          have h0_deg3 : (b_sw[0]'(by omega)).deg = 3 := by
            have hsp := s5e1_map_deg_sum_cons b_sw (by clear * - hbswl hM3; omega)
            have htl : (b_sw.tail.map S5Item.deg).sum = ∑ i : Fin (M - 1), (b_sw[i.val + 1]'(by omega)).deg := by
              rw [← List.sum_ofFn]; congr 1
              apply List.ext_getElem (by simp [hbswl]); intro i hi _; simp [List.getElem_tail]
            have hall4 : ∑ i : Fin (M - 1), (b_sw[i.val + 1]'(by omega)).deg = 4 * (M - 1) := by
              have := Finset.sum_congr rfl (fun (i : Fin (M - 1)) (_ : i ∈ Finset.univ) => hnt_d4 (i.val + 1) (by omega) (by omega))
              rw [this]; simp; omega
            clear * - hsp htl hall4 hsum_b hM3; omega
          have hW0_ge1 : 1 ≤ eb0 + ec0 := by
            have hd00_z : d_00 = 0 := by clear * - hb0_eq h0_deg3; omega
            clear * - hc0_eq hc0_geY hY4_eq hd00_z; omega
          have hW_int_le2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))).sum ≤ 2 := by
            clear * - hW_sp hW0_ge1 hY4_eq; omega
          have hW_even : ∀ u : Fin (M - 1), eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega) = 2 * eb_int[u.val]'(by omega) := fun u => by
            have hptu := hpt u.val u.isLt; have h4u := hnt_d4 (u.val + 1) (by omega) (by omega)
            have hc4u : (c_in[u.val + 1]'(by omega)).deg = 4 := by
              have hc4 : 4 * M ≤ (c_in.map S5Item.deg).sum := by rw [Nat.mul_comm, ← hY4_eq.1]; exact hc_sum_ge
              have hcsum : (c_in.map S5Item.deg).sum = 4 * M := by
                have hs : (b_sw.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
                  have := congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbswms; simpa using this
                clear * - hs hsum_b hsum2 hY4_eq hc4 hM3; omega
              have hge4 := hc_geY _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by omega))
              by_contra hne; have hgt4 : 5 ≤ (c_in[u.val + 1]'(by omega)).deg := by clear * - hge4 hne hY4_eq; omega
              have h1 : (c_in.map S5Item.deg).sum = ∑ i : Fin M, (c_in[i.val]'(by omega)).deg := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hclen]); intro i hi _; simp
              rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u.val + 1, by omega⟩ : Fin M))] at hcsum
              have hrest : (M - 1) * 4 ≤ ∑ i ∈ Finset.univ.erase (⟨u.val + 1, by omega⟩ : Fin M), (c_in[i.val]'(by omega)).deg := by
                have := Finset.card_nsmul_le_sum (Finset.univ.erase (⟨u.val + 1, by omega⟩ : Fin M))
                  (fun i : Fin M => (c_in[i.val]'(by omega)).deg) 4 (fun i _ => by rw [← hY4_eq.1]; exact hc_geY _ (List.getElem_mem _))
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
                simp only [smul_eq_mul] at this; exact this
              dsimp only at hcsum; clear * - hcsum hrest hgt4 hM3; omega
            clear * - hptu h4u hc4u; omega
          have hex_z : ∃ u : Fin (M - 1), eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega) = 0 := by
            by_contra hall; push Not at hall
            have hge2 : ∀ u : Fin (M - 1), 2 ≤ eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega) := fun u => by
              have := hW_even u; have := hall u; omega
            have hsum_ge : (M - 1) * 2 ≤ ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))).sum := by
              simpa using list_length_mul_le_sum (L := (List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))) (a := 2)
                (fun x hx => by rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact hge2 u)
            clear * - hsum_ge hW_int_le2 hM3; omega
          rcases hex_z with ⟨uz, hWz⟩
          have hcl_mem := hcl_mem_of uz (h4_df0 (uz.val + 1) (by omega) (hnt_d4 (uz.val + 1) (by omega) (by omega))) hWz
          rw [List.eq_nil_of_length_eq_zero hclz] at hcl_mem; simp at hcl_mem
        clear * - hcl_pos hY4_eq hDm3_eq; omega

/-- Helper 3 for `s5_originA1_Fam1_finish`: proves the side-overflow alternative `hov_side`. -/

private lemma s5_Fam1_hov_side {M p q t sr b₁ c₁ Y_top d_00 eb0 ec0 u0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hc1 : 1 ≤ c₁) (hY4 : 4 ≤ Y_top)
    (b_cur b_sw c_in : List S5Item) (hbswl : b_sw.length = M) (hclen : c_in.length = M)
    (hbswms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item))
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_geY : ∀ it ∈ c_in, Y_top ≤ it.deg)
    (hpartC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧ y ≤ Y_top ∧
      (k = y - 1 ∨ sr = 0 ∨ ((∀ z ∈ b_cur, z.deg ≤ k + 3) ∧ (∃ z ∈ b_cur, z.deg ≤ 3))))
    (htail1 : 0 < sr → ∀ it ∈ b_cur, (4 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ op rest, it.ops = op :: rest → ∀ q ∈ rest, s5OpDF q = 1))
    (hbk_max : 0 < sr → ∀ z ∈ b_cur, 3 ≤ z.deg → z.dF ≤ (b_sw[0]'(by omega)).dF)
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + eb0 = (b_sw[0]'(by omega)).deg)
    (hc0_eq : 3 + d_00 + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hi; omega) + eb_int[i]'(by clear * - hebl hi; omega) = (b_sw[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil hi; omega) + ec_int[i]'(by clear * - hecl hi; omega) = (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁)
    (hd00_eb : 0 < d_00 → eb0 = c₁ ∧ ∀ i (hi : i < M - 1), eb_int[i]'(by clear * - hebl hi; omega) = 0)
    (hD_sp : (b_sw[0]'(by omega)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(by omega)).dF)).sum = s5ItemsDF b_cur)
    (hW_sp : (eb0 + ec0) + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = b₁ + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁)
    (P : List (Fin (M - 1))) (hP_nd : P.Nodup)
    (hP_nt : ∀ v ∈ P, 1 ≤ (b_sw[v.val + 1]'(by omega)).dF + (eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt)))
    (opsP : List S5Op) (DP WP uP : ℕ)
    (hopsP : opsP = ((P.map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(by omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter (fun op : S5Op => decide (2 ≤ s5OpDF op)))
    (hDP_ex : 2 ≤ DP → ∃ op ∈ opsP, s5OpDF op = DP)
    (hWP : WP = (P.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum)
    (huP : uP = (((P.map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(by omega)).ops ++ (c_in[u.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter (fun op : S5Op => decide (s5OpDF op = 1))).length) :
    DP - 1 ≤ WP + uP ∨ ((opsP.map s5OpDF).sum = DP ∧ 2 ≤ DP ∧ DP - 2 ≤ WP + uP ∧ DP - 2 ≤ (eb0 + ec0) + u0 ∧
      (∀ hiA hiB, hiA = DP - 1 → hiB = DP - 1 → hiA = t - M →
        (hiB = p - 1 - P.length ∨ hiB = q - 1 - P.length) → False)) := by
  let O : Fin (M - 1) → ℕ := fun v => (b_sw[v.val + 1]'(by omega)).dF
  let W : Fin (M - 1) → ℕ := fun v => eb_int[v.val]'(by omega) + ec_int[v.val]'(by omega)
  let O0 := (b_sw[0]'(by omega)).dF
  let W0 := eb0 + ec0
  have hbsw_mem : ∀ it ∈ b_sw, it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hc0_geY : Y_top ≤ (c_in[0]'(by omega)).deg := hc_geY _ (List.getElem_mem _)
  by_cases hle : DP - 1 ≤ WP + uP
  · exact Or.inl hle
  · right
    have hDP2 : 2 ≤ DP := by omega
    rcases hDP_ex hDP2 with ⟨op, hop, hop_eq⟩
    rw [hopsP] at hop
    rcases List.mem_filter.mp hop with ⟨hop_fl, _⟩
    rcases List.mem_flatten.mp hop_fl with ⟨L, hLm, hopL⟩
    rcases List.mem_map.mp hLm with ⟨u, hu_in_P, rfl⟩
    have hop_b : op ∈ (b_sw[u.val + 1]'(by clear * - hbswl; omega)).ops := by
      rcases List.mem_append.mp hopL with h | h; exact h; rw [(hc_all _ (List.getElem_mem _)).2] at h; simp at h
    rcases hpartC _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega))) op hop_b with ⟨yp, kp, rfl, hkp1, hkpy, hypY, hkp_inv⟩
    have hWP' : WP = (P.map W).sum := hWP
    have hWu_le : W u ≤ WP := by rw [hWP']; exact List.le_sum_of_mem (List.mem_map_of_mem (f := W) hu_in_P)
    have hptu := hpt u.val u.isLt; have hcu := hc_geY _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - hclen; omega))
    change yp - kp = DP at hop_eq
    have hsr_pos : 0 < sr := by
      by_contra h0
      have hdu0 : d_int[u.val]'(hdil.symm ▸ u.isLt) = 0 := by
        have := List.le_sum_of_mem (List.getElem_mem (l := d_int) (n := u.val) (hdil.symm ▸ u.isLt)); clear * - this hd_tot h0; omega
      have : Y_top - 2 ≤ W u := by dsimp only [W]; clear * - hptu hcu hdu0; omega
      clear * - this hWu_le hle hop_eq hkp1 hypY; omega
    have hbu_le3 : (b_sw[u.val + 1]'(by clear * - hbswl; omega)).deg ≤ 3 := by
      by_contra h4; have h1 := (htail1 hsr_pos _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega)))).1 (by omega) (S5Op.partC yp kp) hop_b
      change yp - kp = 1 at h1; clear * - h1 hop_eq hDP2; omega
    have hbu_eq3 : (b_sw[u.val + 1]'(by clear * - hbswl; omega)).deg = 3 := by
      by_contra hne3; have h2 : (b_sw[u.val + 1]'(by clear * - hbswl; omega)).deg = 2 := by
        have := (hb_all _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega)))).1; clear * - this hbu_le3 hne3; omega
      have hdu0 : d_int[u.val]'(hdil.symm ▸ u.isLt) = 0 := by clear * - hptu h2; omega
      have : Y_top - 2 ≤ W u := by dsimp only [W]; clear * - hptu hcu hdu0; omega
      clear * - this hWu_le hle hop_eq hkp1 hypY; omega
    have hkp_eq1 : kp = 1 ∧ yp = Y_top ∧ W u = DP - 2 ∧ WP = DP - 2 ∧ uP = 0 ∧ eb_int[u.val]'(hebl.symm ▸ u.isLt) = 0 := by
      have hdu1 : d_int[u.val]'(hdil.symm ▸ u.isLt) ≤ 1 := by clear * - hptu hbu_eq3; omega
      have h1 : Y_top - 3 + eb_int[u.val]'(hebl.symm ▸ u.isLt) ≤ W u := by dsimp only [W]; clear * - hptu hcu hdu1; omega
      clear * - h1 hWu_le hle hop_eq hkp1 hypY hbu_eq3; omega
    have hP_sing : P = [u] := by
      have hall_u : ∀ v ∈ P, v = u := fun v hvP => by
        by_contra hne
        have h2sum : W u + W v ≤ WP := by
          have hu_in : u ∈ (P : Multiset (Fin (M - 1))) := Multiset.mem_coe.mpr hu_in_P
          have hv_in : v ∈ ((P : Multiset (Fin (M - 1))).erase u) :=
            (Multiset.mem_erase_of_ne hne).mpr (Multiset.mem_coe.mpr hvP)
          have hs1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) (Multiset.cons_erase hu_in)
          have hs2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) (Multiset.cons_erase hv_in)
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hs1 hs2
          clear * - hWP' hs1 hs2; omega
        have hWv0 : W v = 0 := by clear * - h2sum hkp_eq1; omega
        have hOv1 : 1 ≤ O v := by have := hP_nt v hvP; dsimp only [O, W] at hWv0 ⊢; clear * - this hWv0; omega
        have hptv := hpt v.val v.isLt; have hcv := hc_geY _ (List.getElem_mem (l := c_in) (n := v.val + 1) (by clear * - hclen; omega))
        have hbv4 : 4 ≤ (b_sw[v.val + 1]'(by clear * - hbswl; omega)).deg := by dsimp only [W] at hWv0; clear * - hptv hcv hWv0 hY4; omega
        have hv_1 := (htail1 hsr_pos _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := v.val + 1) (by clear * - hbswl; omega)))).1 hbv4
        cases hvops : (b_sw[v.val + 1]'(by clear * - hbswl; omega)).ops with
        | nil => simp [O, S5Item.dF, hvops, s5OpsDF] at hOv1
        | cons op1 r1 =>
          have h1mem : op1 ∈ ((P.map (fun w => (b_sw[w.val + 1]'(by clear * - hbswl; omega)).ops ++ (c_in[w.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
              (fun op => decide (s5OpDF op = 1)) :=
            List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hvP, List.mem_append_left _ (by rw [hvops]; simp)⟩,
              by simp [hv_1 op1 (by rw [hvops]; simp)]⟩
          have hpos := List.length_pos_of_mem h1mem
          rw [← huP] at hpos; clear * - hpos hkp_eq1; omega
      cases hP : P with
      | nil => rw [hP] at hu_in_P; simp at hu_in_P
      | cons a r =>
        have ha : a = u := hall_u a (by rw [hP]; simp)
        have hr : r = [] := by
          cases r with
          | nil => rfl
          | cons b rb =>
            exfalso; have hb : b = u := hall_u b (by rw [hP]; simp)
            rw [hP, ha, hb] at hP_nd; simp at hP_nd
        rw [ha, hr]
    have hbu_sing : (b_sw[u.val + 1]'(by clear * - hbswl; omega)).ops = [S5Op.partC yp kp] := by
      cases huops : (b_sw[u.val + 1]'(by clear * - hbswl; omega)).ops with
      | nil => rw [huops] at hop_b; simp at hop_b
      | cons a rest =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons q rq =>
            exfalso
            have hq1 := (htail1 hsr_pos _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega)))).2 a (q :: rq) huops q (by simp)
            have hqmem : q ∈ ((P.map (fun w => (b_sw[w.val + 1]'(by clear * - hbswl; omega)).ops ++ (c_in[w.val + 1]'(by clear * - hclen; omega)).ops)).flatten).filter
                (fun op => decide (s5OpDF op = 1)) :=
              List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hu_in_P, List.mem_append_left _ (by rw [huops]; simp)⟩,
                by simp [hq1]⟩
            have hpos := List.length_pos_of_mem hqmem
            rw [← huP] at hpos; clear * - hpos hkp_eq1; omega
        rw [huops, hrest_nil] at hop_b; simp at hop_b; rw [hop_b, hrest_nil]
    have hopsP_sum : (opsP.map s5OpDF).sum = DP := by
      have hcu_nil : (c_in[u.val + 1]'(by clear * - hclen; omega)).ops = [] :=
        (hc_all _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - hclen; omega))).2
      have hge2 : 2 ≤ yp - kp := by clear * - hop_eq hDP2; omega
      rw [hopsP, hP_sing]; simp [hbu_sing, hcu_nil, s5OpDF, hge2]; exact hop_eq
    have hd00_z : d_00 = 0 := by
      rcases hkp_inv with hk_eq | hsr0 | ⟨hble4, _⟩
      · clear * - hk_eq hkp_eq1 hY4; omega
      · clear * - hsr0 hsr_pos; omega
      · by_contra hpos
        rcases hd00_eb (by omega) with ⟨heb0_e, _⟩
        have hb04 : (b_sw[0]'(by clear * - hbswl hM3; omega)).deg ≤ 4 := by
          have := hble4 _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := 0) (by clear * - hbswl hM3; omega))); clear * - this hkp_eq1; omega
        clear * - hb0_eq heb0_e hb04 hpos hc1; omega
    have hW0_ge : DP - 2 ≤ W0 + u0 := by
      dsimp only [W0]; clear * - hc0_eq hc0_geY hd00_z hkp_eq1 hop_eq; omega
    refine ⟨hopsP_sum, hDP2, by clear * - hkp_eq1; omega, hW0_ge, fun hiA hiB hA hB hAt hBp => ?_⟩
    have hOu_eq : O u = DP := by dsimp only [O, S5Item.dF]; rw [hbu_sing]; simp [s5OpsDF, s5OpDF]; exact hop_eq
    have hO0_ge : DP ≤ O0 := by
      have := hbk_max hsr_pos _ (hbsw_mem _ (List.getElem_mem (l := b_sw) (n := u.val + 1) (by clear * - hbswl; omega))) (by clear * - hbu_eq3; omega)
      dsimp only [O, O0] at hOu_eq ⊢; clear * - this hOu_eq; omega
    have hD_sp' : O0 + ((List.finRange (M - 1)).map O).sum = s5ItemsDF b_cur := hD_sp
    have hW_sp' : W0 + ((List.finRange (M - 1)).map W).sum = b₁ + c₁ := hW_sp
    have hD_ge : 2 * DP ≤ s5ItemsDF b_cur := by
      have hOu_le := List.le_sum_of_mem (List.mem_map_of_mem (f := O) (List.mem_finRange u))
      clear * - hD_sp' hO0_ge hOu_eq hOu_le; omega
    have hW_ge : 2 * DP - 3 ≤ b₁ + c₁ := by
      by_cases heb0_pos : 1 ≤ eb0
      · have hW0_1 : DP - 1 ≤ W0 := by dsimp only [W0]; clear * - hc0_eq hc0_geY hd00_z heb0_pos hkp_eq1 hop_eq; omega
        have hWu_le2 := List.le_sum_of_mem (List.mem_map_of_mem (f := W) (List.mem_finRange u))
        clear * - hW_sp' hW0_1 hWu_le2 hkp_eq1; omega
      · have heb_sum_pos : 1 ≤ eb_int.sum := by clear * - heb_tot heb0_pos hc1; omega
        have hex_v : ∃ v : Fin (M - 1), v ≠ u ∧ 1 ≤ W v := by
          by_contra hno; push Not at hno
          have hall0 : ∀ x ∈ eb_int, x = 0 := fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            by_cases hiu : i = u.val
            · subst hiu; exact hkp_eq1.2.2.2.2.2
            · have hne : (⟨i, by omega⟩ : Fin (M - 1)) ≠ u := fun h => hiu (congrArg Fin.val h)
              have := hno ⟨i, by omega⟩ hne; dsimp only [W] at this; omega
          have hsz : eb_int.sum = 0 := List.sum_eq_zero hall0
          clear * - hsz heb_sum_pos; omega
        rcases hex_v with ⟨v, hvu, hWv1⟩
        have h2s : W u + W v ≤ ((List.finRange (M - 1)).map W).sum := by
          have hof : ((List.finRange (M - 1)).map W).sum = ∑ x : Fin (M - 1), W x := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
          rw [hof]
          have hle := Finset.sum_le_sum_of_subset (f := W) (Finset.subset_univ ({u, v} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair hvu.symm] at hle; exact hle
        have hW0_0 : DP - 2 ≤ W0 := by dsimp only [W0]; clear * - hc0_eq hc0_geY hd00_z hkp_eq1 hop_eq; omega
        clear * - hW_sp' hW0_0 h2s hWv1 hkp_eq1; omega
    have hP_len1 : P.length = 1 := by rw [hP_sing]; rfl
    have hpqt_le : p + q + t ≤ 2 * M + 3 * DP - 1 := by
      rcases hBp with hB_eq | hB_eq <;>
        clear * - hA hB hAt hB_eq hP_len1 hpq hqt hp2 hq3 hMt1 hM3 hDP2 <;> omega
    clear * - hsum_f hD_ge hW_ge hpqt_le hDP2; omega

/-- Reusable helpers for `s5_place_gt1_box` callers (`Fam1`, `b4`, `F3B`, `F3A`). -/

private def s5MaxOpDF (L : List S5Op) : ℕ := (L.map s5OpDF).foldr max 1


private lemma s5MaxOpDF_props (L : List S5Op) :
    1 ≤ s5MaxOpDF L ∧ (∀ op ∈ L, s5OpDF op ≤ s5MaxOpDF L) ∧
    (2 ≤ s5MaxOpDF L → ∃ op ∈ L, s5OpDF op = s5MaxOpDF L) := by
  induction L with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h, fun h => by simp [s5MaxOpDF] at h⟩
  | cons a r ih =>
    rcases ih with ⟨h1, hall, hex⟩
    refine ⟨by dsimp only [s5MaxOpDF] at h1 ⊢; simp only [List.map_cons, List.foldr_cons]; omega, fun op hop => ?_, fun h2 => ?_⟩
    · rcases List.mem_cons.mp hop with rfl | hr
      · simp [s5MaxOpDF]
      · have := hall op hr; dsimp only [s5MaxOpDF] at this ⊢; simp only [List.map_cons, List.foldr_cons]; omega
    · simp only [s5MaxOpDF, List.map_cons, List.foldr_cons] at h2 ⊢
      by_cases hge : s5OpDF a ≥ s5MaxOpDF r
      · exact ⟨a, by simp, by dsimp only [s5MaxOpDF] at hge ⊢; omega⟩
      · rcases hex (by dsimp only [s5MaxOpDF] at hge h2 ⊢; omega) with ⟨op, hop, heq⟩
        exact ⟨op, List.mem_cons_of_mem _ hop, by dsimp only [s5MaxOpDF] at hge heq ⊢; omega⟩


private lemma s5OpDF_pos_of_valid {op : S5Op} (hv : s5OpValid op) : 1 ≤ s5OpDF op := by
  cases op with
  | partC y k => simp [s5OpValid] at hv; simp [s5OpDF]; omega
  | loop12 _ => simp [s5OpDF]; omega
  | pairW _ _ _ _ => simp [s5OpDF]; omega
  | attachC _ _ => simp [s5OpDF]
  | pairC _ _ _ _ => simp [s5OpDF]; omega
  | attachW _ _ => simp [s5OpDF]
  | b2c1 _ => simp [s5OpDF]; omega


private lemma s5OpsDF_append (A B : List S5Op) : s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
  induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega


private lemma s5_ops_split_df (L : List S5Op) (hL : ∀ op ∈ L, 1 ≤ s5OpDF op) :
    ((L.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
    (L.filter (fun op : S5Op => decide (s5OpDF op = 1))).length = s5OpsDF L := by
  induction L with
  | nil => simp [s5OpsDF]
  | cons op r ih =>
    have hp := hL op (by simp); have hr := ih (fun x hx => hL x (by simp [hx]))
    by_cases h1 : s5OpDF op = 1
    · simp [h1, show ¬ (2 ≤ 1) by omega, s5OpsDF]; omega
    · simp [h1, show 2 ≤ s5OpDF op by omega, s5OpsDF]; omega


private lemma s5_items_ops_flatten_df {M : ℕ} (b c : List S5Item) (hbl : b.length = M) (hcl : c.length = M)
    (L : List (Fin (M - 1))) :
    s5OpsDF (L.map (fun u : Fin (M - 1) => (b[u.val + 1]'(by omega)).ops ++ ((c)[u.val + 1]'(by omega)).ops)).flatten =
    (L.map (fun u : Fin (M - 1) => (b[u.val + 1]'(by omega)).dF + ((c)[u.val + 1]'(by omega)).dF)).sum := by
  induction L with
  | nil => simp [s5OpsDF]
  | cons a r ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons, s5OpsDF_append, ih]; rfl


private lemma s5_item_ops_valid_of_item {side : Bool} {it : S5Item} (hv : it.valid side) :
    ∀ op ∈ it.ops, s5OpValid op := by
  have h1 := hv.2; generalize it.ops = L at h1
  induction L with
  | nil => intro _ h; simp at h
  | cons op r ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hr
    · exact h1.2.1
    · exact ih h1.2.2 x hr

/-- Helper for `s5_Fam1_finish_part`: finds an op in `b_cur` achieving `Dm = max D0 (max D1 D3) ≥ 3`. -/

private lemma s5_Fam1_max_op_exists {M : ℕ} (hM3 : 3 ≤ M)
    (b_cur b_sw c_in : List S5Item) (hbswl : b_sw.length = M) (hclen : c_in.length = M)
    (hbswms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item))
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hDm3 : ∃ it ∈ b_cur, ∃ op ∈ it.ops, 3 ≤ s5OpDF op)
    (nt cl P1 P3 : List (Fin (M - 1)))
    (hpart_raw : (nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hP_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hcl_z_df : ∀ u ∈ cl, (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF = 0)
    (ops0_all ops1_all ops3_all : List S5Op)
    (h0_def : ops0_all = (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops)
    (h1_def : ops1_all = (P1.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten)
    (h3_def : ops3_all = (P3.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten) :
    let ops0 := ops0_all.filter (fun op => decide (2 ≤ s5OpDF op))
    let ops1 := ops1_all.filter (fun op => decide (2 ≤ s5OpDF op))
    let ops3 := ops3_all.filter (fun op => decide (2 ≤ s5OpDF op))
    let Dm := max (s5MaxOpDF ops0) (max (s5MaxOpDF ops1) (s5MaxOpDF ops3))
    ∃ it ∈ b_cur, ∃ op ∈ it.ops, s5OpDF op = Dm ∧ 3 ≤ Dm := by
  intro ops0 ops1 ops3 Dm
  have hbsw_mem : ∀ it ∈ b_sw, it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hb_cur_mem : ∀ it ∈ b_cur, it ∈ b_sw := fun it hit => Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit)
  have hop_in_flat : ∀ op, (op ∈ ops0_all ∨ op ∈ ops1_all ∨ op ∈ ops3_all) → op ∈ (b_sw.map S5Item.ops).flatten := by
    intro op hop
    rcases hop with h0 | h1 | h3
    · rw [h0_def] at h0; rcases List.mem_append.mp h0 with h | h
      · exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem _), h⟩
      · rw [(hc_all _ (List.getElem_mem _)).2] at h; simp at h
    · rw [h1_def] at h1; rcases List.mem_flatten.mp h1 with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
      rcases List.mem_append.mp hopL with h | h
      · exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem _), h⟩
      · rw [(hc_all _ (List.getElem_mem _)).2] at h; simp at h
    · rw [h3_def] at h3; rcases List.mem_flatten.mp h3 with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
      rcases List.mem_append.mp hopL with h | h
      · exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem _), h⟩
      · rw [(hc_all _ (List.getElem_mem _)).2] at h; simp at h
  rcases hDm3 with ⟨it3, hit3, op3, hop3, hge3⟩
  have h3_in : op3 ∈ ops0 ∨ op3 ∈ ops1 ∨ op3 ∈ ops3 := by
    rcases List.mem_iff_getElem.mp (hb_cur_mem it3 hit3) with ⟨i, hi, heq⟩
    by_cases hi0' : i = 0
    · subst hi0'; left; exact List.mem_filter.mpr ⟨by rw [h0_def]; exact List.mem_append_left _ (heq ▸ hop3), by simp; clear * - hge3; omega⟩
    · let u : Fin (M - 1) := ⟨i - 1, by clear * - hi hbswl hi0'; omega⟩
      have hu_in : u ∈ P1 ∨ u ∈ P3 ∨ u ∈ cl := by
        have hm : u ∈ (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) := by
          rw [hP_ms, hpart_raw]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
        simpa [or_assoc] using hm
      have hbu_eq : b_sw[u.val + 1]'(by clear * - hbswl; omega) = it3 := by
        simp only [u, show i - 1 + 1 = i by clear * - hi0'; omega]; exact heq
      rcases hu_in with h1 | h3 | hc
      · right; left; exact List.mem_filter.mpr ⟨by rw [h1_def]; exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem h1,
          List.mem_append_left _ (hbu_eq ▸ hop3)⟩, by simp; clear * - hge3; omega⟩
      · right; right; exact List.mem_filter.mpr ⟨by rw [h3_def]; exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem h3,
          List.mem_append_left _ (hbu_eq ▸ hop3)⟩, by simp; clear * - hge3; omega⟩
      · exfalso; have hz := hcl_z_df u hc
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := s5OpDF) (hbu_eq ▸ hop3))
        have : (b_sw[u.val + 1]'(by clear * - hbswl; omega)).dF = ((b_sw[u.val + 1]'(by clear * - hbswl; omega)).ops.map s5OpDF).sum := by
          dsimp only [S5Item.dF]; generalize (b_sw[u.val + 1]'(by clear * - hbswl; omega)).ops = ops_u
          induction ops_u with | nil => simp [s5OpsDF] | cons a r ih => simp [s5OpsDF, ih]
        clear * - hz hle this hge3; omega
  have hDm_ge3 : 3 ≤ Dm := by
    rcases h3_in with h | h | h
    · have hle := (s5MaxOpDF_props ops0).2.1 op3 h
      have hm : s5MaxOpDF ops0 ≤ Dm := le_max_left _ _; clear * - hge3 hle hm; omega
    · have hle := (s5MaxOpDF_props ops1).2.1 op3 h
      have hm : s5MaxOpDF ops1 ≤ Dm := le_trans (le_max_left _ _) (le_max_right _ _); clear * - hge3 hle hm; omega
    · have hle := (s5MaxOpDF_props ops3).2.1 op3 h
      have hm : s5MaxOpDF ops3 ≤ Dm := le_trans (le_max_right _ _) (le_max_right _ _); clear * - hge3 hle hm; omega
  have hmax3 : ∀ a b c : ℕ, 3 ≤ max a (max b c) →
      (max a (max b c) = a ∧ 2 ≤ a) ∨ (max a (max b c) = b ∧ 2 ≤ b) ∨ (max a (max b c) = c ∧ 2 ≤ c) := by
    clear * - ; intro a b c h; omega
  have hex_op : ∃ op, (op ∈ ops0_all ∨ op ∈ ops1_all ∨ op ∈ ops3_all) ∧ s5OpDF op = Dm := by
    rcases hmax3 (s5MaxOpDF ops0) (s5MaxOpDF ops1) (s5MaxOpDF ops3) hDm_ge3 with ⟨h0, hD0⟩ | ⟨h1, hD1⟩ | ⟨h3, hD3⟩
    · rcases (s5MaxOpDF_props ops0).2.2 hD0 with ⟨op, hop, heq⟩
      exact ⟨op, Or.inl (List.mem_filter.mp hop).1, heq.trans h0.symm⟩
    · rcases (s5MaxOpDF_props ops1).2.2 hD1 with ⟨op, hop, heq⟩
      exact ⟨op, Or.inr (Or.inl (List.mem_filter.mp hop).1), heq.trans h1.symm⟩
    · rcases (s5MaxOpDF_props ops3).2.2 hD3 with ⟨op, hop, heq⟩
      exact ⟨op, Or.inr (Or.inr (List.mem_filter.mp hop).1), heq.trans h3.symm⟩
  rcases hex_op with ⟨op, hop_any, heq⟩
  rcases List.mem_flatten.mp (hop_in_flat op hop_any) with ⟨os, hos, hop_os⟩
  rcases List.mem_map.mp hos with ⟨it, hit, rfl⟩
  exact ⟨it, hbsw_mem it hit, op, hop_os, heq, hDm_ge3⟩


private lemma s5e1_list_map_sum_one_add {α : Type*} (L : List α) (f g : α → ℕ) :
    (L.map (fun x => 1 + f x + g x)).sum = L.length + (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Helper 3b for `s5_originA1_Fam1_finish`: derives the conservation and `Dm` box-placement bounds
    from a valid 2-bin partition `(P1, P3)` of `nt`. -/

private lemma s5_Fam1_finish_part_bounds {M p q t sr b₁ c₁ Y_top d_00 eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hY4 : 4 ≤ Y_top)
    (b_cur b_sw c_in : List S5Item) (hblen : b_cur.length = M) (hbswl : b_sw.length = M) (hclen : c_in.length = M)
    (hbswms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item))
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_geY : ∀ it ∈ c_in, Y_top ≤ it.deg)
    (hfam1 : sr = 0 ∨ ∀ it ∈ b_cur, it.deg ≤ Y_top)
    (hpartC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧ y ≤ Y_top ∧
      (k = y - 1 ∨ sr = 0 ∨ ((∀ z ∈ b_cur, z.deg ≤ k + 3) ∧ (∃ z ∈ b_cur, z.deg ≤ 3))))
    (htail1 : 0 < sr → ∀ it ∈ b_cur, (4 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ op rest, it.ops = op :: rest → ∀ q ∈ rest, s5OpDF q = 1))
    (hop_sz : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ b₁ + c₁ + 1)
    (hDm3 : ∃ it ∈ b_cur, ∃ op ∈ it.ops, 3 ≤ s5OpDF op)
    (hb0_ge3 : 3 ≤ (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hbk_max_mem : 0 < sr → ∀ z ∈ b_cur, 3 ≤ z.deg →
      z.dF ≤ (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF)
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + eb0 = (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_sw[i + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (hd00_eb : 0 < d_00 → eb0 = c₁ ∧ ∀ i (hi : i < M - 1), eb_int[i]'(hebl.symm ▸ hi) = 0)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁)
    (hD_sp : (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)).sum = s5ItemsDF b_cur)
    (hW_sp : (eb0 + ec0) + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = b₁ + c₁)
    (nt cl P1 P3 : List (Fin (M - 1)))
    (hpart_raw : (nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hP_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hcl_mem_of : ∀ u : Fin (M - 1), (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF = 0 →
      eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0 → u ∈ cl)
    (hP1_l : P1.length ≤ p - 1)
    (hP1_s : (P1.map (fun u : Fin (M - 1) => 1 + (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_l : P3.length ≤ q - 1)
    (hP3_s : (P3.map (fun u : Fin (M - 1) => 1 + (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (ops0_all ops1_all ops3_all : List S5Op)
    (h0_def : ops0_all = (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops)
    (h1_def : ops1_all = (P1.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten)
    (h3_def : ops3_all = (P3.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten) :
    let ops0 := ops0_all.filter (fun op => decide (2 ≤ s5OpDF op))
    let ops1 := ops1_all.filter (fun op => decide (2 ≤ s5OpDF op))
    let ops3 := ops3_all.filter (fun op => decide (2 ≤ s5OpDF op))
    let u0 := (ops0_all.filter (fun op => decide (s5OpDF op = 1))).length
    let u1 := (ops1_all.filter (fun op => decide (s5OpDF op = 1))).length
    let u3 := (ops3_all.filter (fun op => decide (s5OpDF op = 1))).length
    let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
    let W0 := eb0 + ec0
    let W1 := (P1.map W).sum
    let W3 := (P3.map W).sum
    let hi0 := t - M; let hi1 := p - 1 - P1.length; let hi2 := q - 1 - P3.length
    let Dm := max (s5MaxOpDF ops0) (max (s5MaxOpDF ops1) (s5MaxOpDF ops3))
    W0 + W1 + W3 = b₁ + c₁ ∧
    P1.length + P3.length + cl.length = M - 1 ∧
    hi0 + hi1 + hi2 = (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum +
      (W0 + W1 + W3 + u0 + u1 + u3) + cl.length ∧
    (ops1.map s5OpDF).sum + W1 + u1 ≤ hi0 + hi1 ∧
    (ops3.map s5OpDF).sum + W3 + u3 ≤ hi0 + hi2 ∧
    Dm - 1 ≤ b₁ + c₁ ∧
    2 * (Dm - 1) ≤ (b₁ + c₁) + (u0 + u1 + u3) + cl.length ∧
    Dm - 2 ≤ W0 + u0 := by
  intro ops0 ops1 ops3 u0 u1 u3 W W0 W1 W3 hi0 hi1 hi2 Dm
  have hbsw_mem : ∀ it ∈ b_sw, it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hc0_geY : Y_top ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg := hc_geY _ (List.getElem_mem _)
  let O : Fin (M - 1) → ℕ := fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF
  let O0 := (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF
  have hop_in_flat : ∀ op, (op ∈ ops0_all ∨ op ∈ ops1_all ∨ op ∈ ops3_all) → op ∈ (b_sw.map S5Item.ops).flatten := by
    intro op hop
    rcases hop with h0 | h1 | h3
    · rw [h0_def] at h0; rcases List.mem_append.mp h0 with h | h
      · exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem _), h⟩
      · rw [(hc_all _ (List.getElem_mem _)).2] at h; simp at h
    · rw [h1_def] at h1; rcases List.mem_flatten.mp h1 with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
      rcases List.mem_append.mp hopL with h | h
      · exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem _), h⟩
      · rw [(hc_all _ (List.getElem_mem _)).2] at h; simp at h
    · rw [h3_def] at h3; rcases List.mem_flatten.mp h3 with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
      rcases List.mem_append.mp hopL with h | h
      · exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem _), h⟩
      · rw [(hc_all _ (List.getElem_mem _)).2] at h; simp at h
  have hop_pos : ∀ op ∈ (b_sw.map S5Item.ops).flatten, 1 ≤ s5OpDF op := fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨os, hos, hop_os⟩; rcases List.mem_map.mp hos with ⟨it, hit, rfl⟩
    exact s5OpDF_pos_of_valid (s5_item_ops_valid_of_item (hb_all it (hbsw_mem it hit)) op hop_os)
  have hDm_ex : ∃ it ∈ b_cur, ∃ op ∈ it.ops, s5OpDF op = Dm ∧ 3 ≤ Dm :=
    s5_Fam1_max_op_exists hM3 b_cur b_sw c_in hbswl hclen hbswms hc_all hDm3 nt cl P1 P3 hpart_raw hP_ms
      (fun u hu => by have := hcl_z u hu; clear * - this; omega) ops0_all ops1_all ops3_all h0_def h1_def h3_def
  rcases hDm_ex with ⟨it_m, hit_m, op_m, hop_m, hDm_eq, hDm_ge3⟩
  rcases hpartC it_m hit_m op_m hop_m with ⟨ym, km, rfl, hkm1, hkmy, hymY, hkm_inv⟩
  simp only [s5OpDF] at hDm_eq
  have hW_tot_eq : W0 + W1 + W3 = b₁ + c₁ := by
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) (hP_ms ▸ hpart_raw)
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp
    have hclW : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; clear * - this; omega)
    have hW_sp' : W0 + ((List.finRange (M - 1)).map W).sum = b₁ + c₁ := hW_sp
    rw [hclW, add_zero] at hp; dsimp only [W1, W3]; clear * - hp hW_sp'; omega
  have hO0_eq : (ops0.map s5OpDF).sum + u0 = O0 := by
    have hsp0 := s5_ops_split_df ops0_all (fun op hop => hop_pos op (hop_in_flat op (Or.inl hop)))
    have h0 : s5OpsDF ops0_all = O0 := by rw [h0_def]; simp [(hc_all _ (List.getElem_mem _)).2, O0, S5Item.dF]
    dsimp only [ops0, u0]; clear * - hsp0 h0; omega
  have hO1_eq : (ops1.map s5OpDF).sum + u1 = (P1.map O).sum := by
    have hsp1 := s5_ops_split_df ops1_all (fun op hop => hop_pos op (hop_in_flat op (Or.inr (Or.inl hop))))
    have hfl := s5_items_ops_flatten_df b_sw c_in hbswl hclen P1
    have hcongr : P1.map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(by clear * - hbswl; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) = P1.map O :=
      List.map_congr_left (fun u _ => by
        simp only [O, S5Item.dF, (hc_all _ (List.getElem_mem (l := c_in) (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))).2, s5OpsDF, add_zero])
    rw [hcongr] at hfl
    have h1 : s5OpsDF ops1_all = (P1.map O).sum := by rw [h1_def, hfl]
    dsimp only [ops1, u1]; rw [h1] at hsp1; exact hsp1
  have hO3_eq : (ops3.map s5OpDF).sum + u3 = (P3.map O).sum := by
    have hsp3 := s5_ops_split_df ops3_all (fun op hop => hop_pos op (hop_in_flat op (Or.inr (Or.inr hop))))
    have hfl := s5_items_ops_flatten_df b_sw c_in hbswl hclen P3
    have hcongr : P3.map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(by clear * - hbswl; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) = P3.map O :=
      List.map_congr_left (fun u _ => by
        simp only [O, S5Item.dF, (hc_all _ (List.getElem_mem (l := c_in) (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))).2, s5OpsDF, add_zero])
    rw [hcongr] at hfl
    have h3 : s5OpsDF ops3_all = (P3.map O).sum := by rw [h3_def, hfl]
    dsimp only [ops3, u3]; rw [h3] at hsp3; exact hsp3
  have hO_tot : (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum + (u0 + u1 + u3) = s5ItemsDF b_cur := by
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map O).sum) (hP_ms ▸ hpart_raw)
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp
    have hclO : (cl.map O).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [O]; clear * - this; omega)
    have hD_sp' : O0 + ((List.finRange (M - 1)).map O).sum = s5ItemsDF b_cur := hD_sp
    rw [hclO, add_zero] at hp
    exact (by clear * - ; intro a0 a1 a3 x0 x1 x3 o0 o1 o3 ofr df h1 h2 h3 h4 h5; omega :
      ∀ a0 a1 a3 x0 x1 x3 o0 o1 o3 ofr df : ℕ,
        o1 + o3 = ofr → o0 + ofr = df → a0 + x0 = o0 → a1 + x1 = o1 → a3 + x3 = o3 →
        a0 + a1 + a3 + (x0 + x1 + x3) = df)
      (ops0.map s5OpDF).sum (ops1.map s5OpDF).sum (ops3.map s5OpDF).sum u0 u1 u3
      O0 (P1.map O).sum (P3.map O).sum ((List.finRange (M - 1)).map O).sum (s5ItemsDF b_cur)
      hp hD_sp' hO0_eq hO1_eq hO3_eq
  have hP1_len_tot : P1.length + P3.length + cl.length = M - 1 := by
    have := congrArg Multiset.card (hP_ms ▸ hpart_raw); simp only [Multiset.card_add, Multiset.coe_card, List.length_finRange] at this; clear * - this; omega
  have hHisum : hi0 + hi1 + hi2 = (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum +
      (W0 + W1 + W3 + u0 + u1 + u3) + cl.length :=
    (by clear * - ; intro a0 a1 a3 w0 w1 w3 x0 x1 x3 cll l1 l3 p q t M b1 c1 df
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega :
      ∀ a0 a1 a3 w0 w1 w3 x0 x1 x3 cll l1 l3 p q t M b1 c1 df : ℕ,
        p + q + t = (2 * M + 1) + df + b1 + c1 →
        a0 + a1 + a3 + (x0 + x1 + x3) = df →
        w0 + w1 + w3 = b1 + c1 →
        l1 + l3 + cll = M - 1 → l1 ≤ p - 1 → l3 ≤ q - 1 → 2 ≤ p → 3 ≤ q → M + 1 ≤ t → 3 ≤ M →
        (t - M) + (p - 1 - l1) + (q - 1 - l3) = a0 + a1 + a3 + (w0 + w1 + w3 + x0 + x1 + x3) + cll)
      (ops0.map s5OpDF).sum (ops1.map s5OpDF).sum (ops3.map s5OpDF).sum W0 W1 W3 u0 u1 u3
      cl.length P1.length P3.length p q t M b₁ c₁ (s5ItemsDF b_cur)
      hsum_f hO_tot hW_tot_eq hP1_len_tot hP1_l hP3_l hp2 hq3 hMt1 hM3
  have hB1 : (ops1.map s5OpDF).sum + W1 + u1 ≤ hi0 + hi1 :=
    (by clear * - ; intro a1 x1 o1 w1 l1 c1 p t M h1 h2 h3 h4 h5 h6; omega :
      ∀ a1 x1 o1 w1 l1 c1 p t M : ℕ,
        c1 ≤ (t - M) + p - 1 → c1 = l1 + o1 + w1 → a1 + x1 = o1 → l1 ≤ p - 1 → 2 ≤ p → M + 1 ≤ t →
        a1 + w1 + x1 ≤ (t - M) + (p - 1 - l1))
      (ops1.map s5OpDF).sum u1 (P1.map O).sum W1 P1.length
      (P1.map (fun u => 1 + O u + W u)).sum p t M hP1_s (s5e1_list_map_sum_one_add P1 O W) hO1_eq hP1_l hp2 hMt1
  have hB3 : (ops3.map s5OpDF).sum + W3 + u3 ≤ hi0 + hi2 :=
    (by clear * - ; intro a3 x3 o3 w3 l3 c3 q t M h1 h2 h3 h4 h5 h6; omega :
      ∀ a3 x3 o3 w3 l3 c3 q t M : ℕ,
        c3 ≤ (t - M) + q - 1 → c3 = l3 + o3 + w3 → a3 + x3 = o3 → l3 ≤ q - 1 → 3 ≤ q → M + 1 ≤ t →
        a3 + w3 + x3 ≤ (t - M) + (q - 1 - l3))
      (ops3.map s5OpDF).sum u3 (P3.map O).sum W3 P3.length
      (P3.map (fun u => 1 + O u + W u)).sum q t M hP3_s (s5e1_list_map_sum_one_add P3 O W) hO3_eq hP3_l hq3 hMt1
  have hDm_le_W : Dm - 1 ≤ b₁ + c₁ := by
    have := hop_sz it_m hit_m (S5Op.partC ym km) hop_m; simp only [s5OpDF] at this; clear * - this hDm_eq; omega
  have h2Dm : 2 * (Dm - 1) ≤ (b₁ + c₁) + (u0 + u1 + u3) + cl.length :=
    s5_Fam1_2Dm_bound hM3 hb1 hc1 hY4 b_cur b_sw c_in hblen hbswl hclen hbswms hb_all hc_geY hfam1
      htail1 hb0_ge3 hbk_max_mem it_m hit_m hop_m hDm_eq hDm_ge3 hkm1 hymY hkm_inv
      d_int eb_int ec_int hdil hebl hecl hb0_eq hc0_eq hpt hsum1 hsum2 hW_sp
      (fun i hi => by
        by_cases hi0' : i = 0
        · subst hi0'; dsimp only [u0]; rw [h0_def, List.filter_append, List.length_append]; clear * - ; omega
        · let u : Fin (M - 1) := ⟨i - 1, by clear * - hi hi0'; omega⟩
          have hbu_eq : b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt) = b_sw[i]'(hbswl.symm ▸ hi) := by
            simp only [u, show i - 1 + 1 = i by clear * - hi0'; omega]
          have hu_in : u ∈ P1 ∨ u ∈ P3 ∨ u ∈ cl := by
            have hm : u ∈ (P1 : Multiset _) + (P3 : Multiset _) + (cl : Multiset _) := by
              rw [hP_ms, hpart_raw]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
            simpa [or_assoc] using hm
          have hmem_fl : ∀ (P : List (Fin (M - 1))), u ∈ P →
              ((b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length ≤
              (((P.map (fun v => (b_sw[v.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).ops ++
                (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).ops)).flatten).filter
                (fun op => decide (s5OpDF op = 1))).length := fun P huP => by
            clear * - huP; induction P with
            | nil => simp at huP
            | cons a r ih =>
              simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append]
              rcases List.mem_cons.mp huP with rfl | hr; omega; have := ih hr; omega
          rw [← hbu_eq]
          rcases hu_in with h1 | h3 | hc
          · have := hmem_fl P1 h1; dsimp only [u1]; rw [h1_def]; clear * - this; omega
          · have := hmem_fl P3 h3; dsimp only [u3]; rw [h3_def]; clear * - this; omega
          · have hz := hcl_z u hc
            have hnil : (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops = [] := by
              cases hops : (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops with
              | nil => rfl
              | cons a r =>
                exfalso; have ha1 := hop_pos a (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem (n := u.val + 1) (hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)), by rw [hops]; simp⟩)
                simp [S5Item.dF, hops, s5OpsDF] at hz; clear * - hz ha1; omega
            simp [hnil])
      cl hcl_mem_of
  have hW0_u0_ge : Dm - 2 ≤ W0 + u0 := by
    rcases hkm_inv with hk_eq | hsr0 | ⟨hble_k3, _⟩
    · exact (by clear * - ; intro dm ym km w0 u0 h1 h2 h3; omega :
        ∀ dm ym km w0 u0 : ℕ, km = ym - 1 → ym - km = dm → 3 ≤ dm → dm - 2 ≤ w0 + u0)
        Dm ym km W0 u0 hk_eq hDm_eq hDm_ge3
    · have hd0 : d_00 = 0 := by clear * - hd_tot hsr0; omega
      exact (by clear * - ; intro dm ym km yt d0 eb0 ec0 u0 c0d h1 h2 h3 h4 h5 h6; omega :
        ∀ dm ym km yt d0 eb0 ec0 u0 c0d : ℕ,
          3 + d0 + ec0 = c0d → yt ≤ c0d → d0 = 0 → ym ≤ yt → 1 ≤ km → ym - km = dm → dm - 2 ≤ eb0 + ec0 + u0)
        Dm ym km Y_top d_00 eb0 ec0 u0 (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg
        hc0_eq hc0_geY hd0 hymY hkm1 hDm_eq
    · by_cases hd0 : d_00 = 0
      · exact (by clear * - ; intro dm ym km yt d0 eb0 ec0 u0 c0d h1 h2 h3 h4 h5 h6; omega :
          ∀ dm ym km yt d0 eb0 ec0 u0 c0d : ℕ,
            3 + d0 + ec0 = c0d → yt ≤ c0d → d0 = 0 → ym ≤ yt → 1 ≤ km → ym - km = dm → dm - 2 ≤ eb0 + ec0 + u0)
          Dm ym km Y_top d_00 eb0 ec0 u0 (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg
          hc0_eq hc0_geY hd0 hymY hkm1 hDm_eq
      · rcases hd00_eb (by clear * - hd0; omega) with ⟨heb0_eq, _⟩
        have hb0_le : (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ≤ km + 3 := hble_k3 _ (hbsw_mem _ (List.getElem_mem _))
        exact (by clear * - ; intro dm ym km yt d0 eb0 ec0 u0 b0d c0d c1 h1 h2 h3 h4 h5 h6 h7 h8; omega :
          ∀ dm ym km yt d0 eb0 ec0 u0 b0d c0d c1 : ℕ,
            3 + d0 + eb0 = b0d → 3 + d0 + ec0 = c0d → yt ≤ c0d → eb0 = c1 → b0d ≤ km + 3 →
            ym ≤ yt → ym - km = dm → 1 ≤ c1 → dm - 2 ≤ eb0 + ec0 + u0)
          Dm ym km Y_top d_00 eb0 ec0 u0 (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg c₁
          hb0_eq hc0_eq hc0_geY heb0_eq hb0_le hymY hDm_eq hc1
  exact ⟨hW_tot_eq, hP1_len_tot, hHisum, hB1, hB3, hDm_le_W, h2Dm, hW0_u0_ge⟩

/-- Pure arithmetic/box-placement helper for `s5_Fam1_finish_part`: wraps `s5_place_gt1_box`
    with opaque `ℕ`/`List` parameters to prevent kernel `let` zeta-reduction. -/

private lemma s5_Fam1_finish_part_place (ops0 ops1 ops3 : List S5Op)
    {D0 D1 D3 hi0 hi1 hi2 W0 W1 W3 u0 u1 u3 n0 b₁ c₁ : ℕ}
    (hD0 : D0 = s5MaxOpDF ops0) (hD1 : D1 = s5MaxOpDF ops1) (hD3 : D3 = s5MaxOpDF ops3)
    (hge0 : ∀ op ∈ ops0, 2 ≤ s5OpDF op) (hge1 : ∀ op ∈ ops1, 2 ≤ s5OpDF op) (hge3 : ∀ op ∈ ops3, 2 ≤ s5OpDF op)
    (hW_tot_eq : W0 + W1 + W3 = b₁ + c₁)
    (hHisum : hi0 + hi1 + hi2 = (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum +
      (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hB1 : (ops1.map s5OpDF).sum + W1 + u1 ≤ hi0 + hi1)
    (hB3 : (ops3.map s5OpDF).sum + W3 + u3 ≤ hi0 + hi2)
    (hn0_lt : n0 < hi1 + hi2) (hhi0_pos : 1 ≤ hi0)
    (hDm_le_W : max D0 (max D1 D3) - 1 ≤ b₁ + c₁)
    (h2Dm : 2 * (max D0 (max D1 D3) - 1) ≤ (b₁ + c₁) + (u0 + u1 + u3) + n0)
    (hW0_u0_ge : max D0 (max D1 D3) - 2 ≤ W0 + u0)
    (hpos1 : 1 ≤ W1 + u1 + n0) (hpos3 : 1 ≤ W3 + u3 + n0)
    (hpos_hi1 : 1 ≤ hi1 + W3 + u3) (hpos_hi2 : 1 ≤ hi2 + W1 + u1)
    (hO1ov : hi1 < (ops1.map s5OpDF).sum →
      (ops1.map s5OpDF).sum + (D1 - 1) ≤ hi0 + hi1 ∨
        ((ops1.map s5OpDF).sum ≤ hi0 ∧ hi1 ≤ W0 + W1 + u0 + u1 + n0 ∧ (ops3.map s5OpDF).sum ≤ hi2))
    (hO3ov : hi2 < (ops3.map s5OpDF).sum →
      (ops3.map s5OpDF).sum + (D3 - 1) ≤ hi0 + hi2 ∨
        ((ops3.map s5OpDF).sum ≤ hi0 ∧ hi2 ≤ W0 + W3 + u0 + u3 + n0 ∧ (ops1.map s5OpDF).sum ≤ hi1)) :
    let Cap0 := W0 + W1 + W3 + u0 + u1 + u3
    let Cap1 := W0 + W1 + u0 + u1 + n0
    let Cap2 := W0 + W3 + u0 + u3 + n0
    ∃ pl0 pl1 pl3 : List (S5Op × Fin 3),
      pl0.map Prod.fst = ops0 ∧ pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
      (∀ p ∈ pl1, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ pl3, p.2 = 0 ∨ p.2 = 2) ∧
      let F0 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum
      let F1 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum +
        (pl1.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum
      let F2 := (pl0.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum +
        (pl3.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum
      F0 + F1 + F2 = (ops0.map s5OpDF).sum + (ops1.map s5OpDF).sum + (ops3.map s5OpDF).sum ∧
      hi0 - Cap0 ≤ F0 ∧ F0 ≤ hi0 ∧
      hi1 - Cap1 ≤ F1 ∧ F1 ≤ hi1 ∧
      hi2 - Cap2 ≤ F2 ∧ F2 ≤ hi2 := by
  have hDm_pure : max D0 (max D1 D3) - 1 ≤ W0 + W1 + W3 + u0 + u1 + u3 ∧
      2 * (D0 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + n0 ∧
      min hi1 (D1 - 1) + min hi2 (D3 - 1) ≤ (ops0.map s5OpDF).sum + (W0 + W1 + W3 + u0 + u1 + u3) + n0 ∧
      (D1 - 1) + (D3 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0 ∧
      (D0 - 1) + (D3 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0 ∧
      (D0 - 1) + (D1 - 1) ≤ (W0 + W1 + W3 + u0 + u1 + u3) + (W0 + u0) + n0 ∧
      D0 - 1 ≤ hi0 + W0 + u0 + n0 := by
    refine ⟨by clear * - hW_tot_eq hDm_le_W; omega,
      by clear * - hW_tot_eq h2Dm; omega,
      by clear * - hW_tot_eq h2Dm; omega,
      by clear * - hW_tot_eq h2Dm hW0_u0_ge; omega,
      by clear * - hW_tot_eq h2Dm hW0_u0_ge; omega,
      by clear * - hW_tot_eq h2Dm hW0_u0_ge; omega,
      by clear * - hW0_u0_ge hhi0_pos; omega⟩
  exact s5_place_gt1_box ops0 ops1 ops3 (D0 := D0) (D1 := D1) (D3 := D3)
    (hi0 := hi0) (hi1 := hi1) (hi2 := hi2) (W0 := W0) (W1 := W1) (W3 := W3)
    (u0 := u0) (u1 := u1) (u3 := u3) (n0 := n0)
    (hD0 ▸ (s5MaxOpDF_props ops0).1) (hD1 ▸ (s5MaxOpDF_props ops1).1) (hD3 ▸ (s5MaxOpDF_props ops3).1)
    (fun op hop => ⟨by have := hge0 op hop; clear * - this; omega, hD0 ▸ (s5MaxOpDF_props ops0).2.1 op hop⟩)
    (fun op hop => ⟨by have := hge1 op hop; clear * - this; omega, hD1 ▸ (s5MaxOpDF_props ops1).2.1 op hop⟩)
    (fun op hop => ⟨by have := hge3 op hop; clear * - this; omega, hD3 ▸ (s5MaxOpDF_props ops3).2.1 op hop⟩)
    hHisum hB1 hB3 hn0_lt
    (fun _ => hDm_pure.1)
    (fun _ => by clear * - hpos1 hW0_u0_ge; omega)
    (fun _ => by clear * - hpos3 hW0_u0_ge; omega)
    hDm_pure.2.1 (fun _ _ => Or.inl hDm_pure.2.2.1)
    hDm_pure.2.2.2.1 hDm_pure.2.2.2.2.1 hDm_pure.2.2.2.2.2.1 (fun _ _ => hDm_pure.2.2.2.2.2.2)
    (fun hgt => Or.inl (hO1ov hgt)) (fun hgt => Or.inl (hO3ov hgt))
    (fun _ _ _ => by clear * - hpos_hi1 hW0_u0_ge; omega)
    (fun _ _ _ => by clear * - hpos_hi2 hW0_u0_ge; omega)

/-- Opaque-parameter dispatch helper for `s5_Fam1_finish_part`: prevents kernel zeta-reduction
    of `ops0..D3` across `s5_Fam1_finish_part_bounds`, `s5_Fam1_finish_part_place`,
    `s5_Fam1_hov_side`, and `s5_originA1_box_apply`. -/

private lemma s5_Fam1_finish_part_dispatch {d M p q t sr b₁ c₁ Y_top d_00 eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hY4 : 4 ≤ Y_top)
    (b_cur b_sw c_in : List S5Item) (hblen : b_cur.length = M) (hbswl : b_sw.length = M) (hclen : c_in.length = M)
    (hbswms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item))
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_geY : ∀ it ∈ c_in, Y_top ≤ it.deg)
    (hfam1 : sr = 0 ∨ ∀ it ∈ b_cur, it.deg ≤ Y_top)
    (hpartC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧ y ≤ Y_top ∧
      (k = y - 1 ∨ sr = 0 ∨ ((∀ z ∈ b_cur, z.deg ≤ k + 3) ∧ (∃ z ∈ b_cur, z.deg ≤ 3))))
    (htail1 : 0 < sr → ∀ it ∈ b_cur, (4 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ op rest, it.ops = op :: rest → ∀ q ∈ rest, s5OpDF q = 1))
    (hop_sz : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ b₁ + c₁ + 1)
    (hDm3 : ∃ it ∈ b_cur, ∃ op ∈ it.ops, 3 ≤ s5OpDF op)
    (hb0_ge3 : 3 ≤ (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hbk_max_mem : 0 < sr → ∀ z ∈ b_cur, 3 ≤ z.deg →
      z.dF ≤ (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF)
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + eb0 = (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_sw[i + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hd00_eb : 0 < d_00 → eb0 = c₁ ∧ ∀ i (hi : i < M - 1), eb_int[i]'(hebl.symm ▸ hi) = 0)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁)
    (hD_sp : (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)).sum = s5ItemsDF b_cur)
    (hW_sp : (eb0 + ec0) + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = b₁ + c₁)
    (nt cl P1 P3 : List (Fin (M - 1)))
    (hpart_raw : (nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hP_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hnt_ge1 : ∀ u ∈ nt, 1 ≤ (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
    (hcl_z : ∀ u ∈ cl, (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hcl_mem_of : ∀ u : Fin (M - 1), (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF = 0 →
      eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0 → u ∈ cl)
    (hP1_l : P1.length ≤ p - 1)
    (hP1_s : (P1.map (fun u : Fin (M - 1) => 1 + (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_l : P3.length ≤ q - 1)
    (hP3_s : (P3.map (fun u : Fin (M - 1) => 1 + (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (hP3_ne_nt : nt ≠ [] → P3 ≠ [])
    (hcl0_both : cl.length = 0 → P1 ≠ [] ∧ P3 ≠ [])
    (hP1nil_hi2 : P1 = [] → P3.length < q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur)
    (ops0_all ops1_all ops3_all ops0 ops1 ops3 : List S5Op)
    (W0 W1 W3 hi0 hi1 hi2 u0 u1 u3 D0 D1 D3 : ℕ)
    (h0_def : ops0_all = (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops)
    (h1_def : ops1_all = (P1.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten)
    (h3_def : ops3_all = (P3.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten)
    (hops0 : ops0 = ops0_all.filter (fun op => decide (2 ≤ s5OpDF op)))
    (hops1 : ops1 = ops1_all.filter (fun op => decide (2 ≤ s5OpDF op)))
    (hops3 : ops3 = ops3_all.filter (fun op => decide (2 ≤ s5OpDF op)))
    (hu0 : u0 = (ops0_all.filter (fun op => decide (s5OpDF op = 1))).length)
    (hu1 : u1 = (ops1_all.filter (fun op => decide (s5OpDF op = 1))).length)
    (hu3 : u3 = (ops3_all.filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0 : W0 = eb0 + ec0)
    (hW1 : W1 = (P1.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum)
    (hW3 : W3 = (P3.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum)
    (hhi0 : hi0 = t - M) (hhi1 : hi1 = p - 1 - P1.length) (hhi2 : hi2 = q - 1 - P3.length)
    (hD0 : D0 = s5MaxOpDF ops0) (hD1 : D1 = s5MaxOpDF ops1) (hD3 : D3 = s5MaxOpDF ops3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hc_df0 : s5ItemsDF c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.dF, (hc_all it hit).2, s5OpsDF])
  have hc_ds0 : s5ItemsDS c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hc_all it hit).2, s5OpsDS])
  have hms_w : s5ItemsWMs b_sw = s5ItemsWMs b_cur := by
    simpa only [s5ItemsWMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
  have hms_be : s5ItemsBExt b_sw = s5ItemsBExt b_cur := by
    simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
  have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt b_cur := by
    simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
  have hms_df : s5ItemsDF b_sw = s5ItemsDF b_cur := by
    simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
  have hms_ds : s5ItemsDS b_sw = s5ItemsDS b_cur := by
    simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
  have hbsw_mem : ∀ it ∈ b_sw, it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  rcases s5_Fam1_finish_part_bounds hM3 hp2 hq3 hMt1 hb1 hc1 hY4 b_cur b_sw c_in hblen hbswl hclen hbswms
      hb_all hc_all hc_geY hfam1 hpartC htail1 hop_sz hDm3 hb0_ge3 hbk_max_mem d_int eb_int ec_int hdil hebl hecl
      hd_tot hb0_eq hc0_eq hpt hd00_eb hsum1 hsum2 hsum_f hD_sp hW_sp nt cl P1 P3 hpart_raw hP_ms hcl_z hcl_mem_of
      hP1_l hP1_s hP3_l hP3_s ops0_all ops1_all ops3_all h0_def h1_def h3_def with
    ⟨hW_tot_eq, hP1_len_tot, hHisum, hB1, hB3, hDm_le_W, h2Dm, hW0_u0_ge⟩
  rw [← hW0, ← hW1, ← hW3] at hW_tot_eq
  rw [← hhi0, ← hhi1, ← hhi2, ← hops0, ← hops1, ← hops3, ← hW0, ← hW1, ← hW3, ← hu0, ← hu1, ← hu3] at hHisum
  rw [← hops1, ← hW1, ← hu1, ← hhi0, ← hhi1] at hB1
  rw [← hops3, ← hW3, ← hu3, ← hhi0, ← hhi2] at hB3
  rw [← hops0, ← hops1, ← hops3, ← hD0, ← hD1, ← hD3] at hDm_le_W
  rw [← hops0, ← hops1, ← hops3, ← hD0, ← hD1, ← hD3, ← hu0, ← hu1, ← hu3] at h2Dm
  rw [← hops0, ← hops1, ← hops3, ← hD0, ← hD1, ← hD3, ← hW0, ← hu0] at hW0_u0_ge
  have hnt_cap_pos : ∀ u ∈ nt, 1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
      (((b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length := fun u hu => by
    have hge1 := hnt_ge1 u hu
    by_cases hWu : 1 ≤ eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
    · clear * - hWu; omega
    · have hWu0 : eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0 := by clear * - hWu; omega
      have hOu1 : 1 ≤ (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF := by clear * - hge1 hWu0; omega
      have hsr_pos : 0 < sr := by
        by_contra h0
        have hptu := hpt u.val u.isLt
        have hcu := hc_geY _ (List.getElem_mem (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        have hdu0 : d_int[u.val]'(hdil.symm ▸ u.isLt) = 0 := by
          have := List.le_sum_of_mem (List.getElem_mem (l := d_int) (n := u.val) (hdil.symm ▸ u.isLt)); clear * - this hd_tot h0; omega
        clear * - hptu hcu hdu0 hWu0 hY4; omega
      have h4u : 4 ≤ (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg := by
        by_contra hlt4
        have hptu := hpt u.val u.isLt
        have hcu := hc_geY _ (List.getElem_mem (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        clear * - hptu hcu hWu0 hlt4 hY4; omega
      have h1u := (htail1 hsr_pos _ (hbsw_mem _ (List.getElem_mem (n := u.val + 1) (hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)))).1 h4u
      cases hops : (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops with
      | nil => simp [S5Item.dF, hops, s5OpsDF] at hOu1
      | cons op r =>
        simp only [List.cons_append, List.filter_cons, h1u op (by rw [hops]; simp), decide_true, ↓reduceIte, List.length_cons]
        clear * - ; omega
  have hP1_pos_cap : P1 ≠ [] → 1 ≤ W1 + u1 := fun hne => by
    cases hP1 : P1 with | nil => exact (hne hP1).elim | cons a r =>
      have ha_nt : a ∈ nt := Multiset.mem_coe.mp (by rw [← hP_ms, hP1]; simp)
      have hpos := hnt_cap_pos a ha_nt
      have hW1_ge : eb_int[a.val]'(hebl.symm ▸ a.isLt) + ec_int[a.val]'(hecl.symm ▸ a.isLt) ≤ W1 := by
        rw [hW1, hP1]; simp
      have hu1_ge : (((b_sw[a.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub a.isLt)).ops ++
          (c_in[a.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub a.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤ u1 := by
        rw [hu1, h1_def, hP1]; simp [List.filter_append]
      clear * - hpos hW1_ge hu1_ge; omega
  have hP3_pos_cap : P3 ≠ [] → 1 ≤ W3 + u3 := fun hne => by
    cases hP3 : P3 with | nil => exact (hne hP3).elim | cons a r =>
      have ha_nt : a ∈ nt := Multiset.mem_coe.mp (by rw [← hP_ms, hP3]; simp)
      have hpos := hnt_cap_pos a ha_nt
      have hW3_ge : eb_int[a.val]'(hebl.symm ▸ a.isLt) + ec_int[a.val]'(hecl.symm ▸ a.isLt) ≤ W3 := by
        rw [hW3, hP3]; simp
      have hu3_ge : (((b_sw[a.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub a.isLt)).ops ++
          (c_in[a.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub a.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤ u3 := by
        rw [hu3, h3_def, hP3]; simp [List.filter_append]
      clear * - hpos hW3_ge hu3_ge; omega
  have hnt_nd : (nt : Multiset (Fin (M - 1))).Nodup := by
    have hfr : (List.finRange (M - 1) : Multiset (Fin (M - 1))).Nodup := Multiset.coe_nodup.mpr (List.nodup_finRange _)
    rw [← hpart_raw] at hfr; exact (Multiset.nodup_add.mp hfr).1
  have hP1_nd : P1.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_iff_exists_add.mpr ⟨P3, hP_ms.symm⟩) hnt_nd)
  have hP3_nd : P3.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_iff_exists_add.mpr ⟨P1, by rw [add_comm]; exact hP_ms.symm⟩) hnt_nd)
  have hHisum_sw : hi0 + hi2 + hi1 = (ops0.map s5OpDF).sum + (ops3.map s5OpDF).sum + (ops1.map s5OpDF).sum +
      (W0 + W3 + W1 + u0 + u3 + u1) + cl.length := by clear * - hHisum; omega
  have hpos1 : 1 ≤ W1 + u1 + cl.length := by
    by_cases hcl0 : cl.length = 0
    · have := hP1_pos_cap (hcl0_both hcl0).1; clear * - this; omega
    · clear * - hcl0; omega
  have hpos3 : 1 ≤ W3 + u3 + cl.length := by
    by_cases hcl0 : cl.length = 0
    · have := hP3_pos_cap (hcl0_both hcl0).2; clear * - this; omega
    · clear * - hcl0; omega
  have hpos_hi1 : 1 ≤ hi1 + W3 + u3 := by
    by_cases hhi1_p : 1 ≤ hi1; · clear * - hhi1_p; omega
    have hP1ne : P1 ≠ [] := by intro h; rw [hhi1, h] at hhi1_p; simp at hhi1_p; clear * - hhi1_p hp2; omega
    have hnt_ne : nt ≠ [] := fun h => by
      clear * - hP_ms h hP1ne
      rw [h] at hP_ms
      have hcard := congrArg Multiset.card hP_ms
      simp only [Multiset.card_add, Multiset.coe_card, List.length_nil] at hcard
      exact hP1ne (List.eq_nil_of_length_eq_zero (by omega))
    have := hP3_pos_cap (hP3_ne_nt hnt_ne); clear * - this; omega
  have hpos_hi2 : 1 ≤ hi2 + W1 + u1 := by
    by_cases hhi2_p : 1 ≤ hi2; · clear * - hhi2_p; omega
    have hP1ne : P1 ≠ [] := fun h => by have := hP1nil_hi2 h; rw [hhi2] at hhi2_p; clear * - this hhi2_p; omega
    have := hP1_pos_cap hP1ne; clear * - this; omega
  rcases s5_Fam1_finish_part_place ops0 ops1 ops3 hD0 hD1 hD3
      (fun op hop => by rw [hops0] at hop; have := (List.mem_filter.mp hop).2; simp at this; omega)
      (fun op hop => by rw [hops1] at hop; have := (List.mem_filter.mp hop).2; simp at this; omega)
      (fun op hop => by rw [hops3] at hop; have := (List.mem_filter.mp hop).2; simp at this; omega)
      hW_tot_eq hHisum hB1 hB3
      (by clear * - hhi1 hhi2 hMpq hP1_len_tot hP1_l hP3_l hp2 hq3; omega)
      (by clear * - hhi0 hMt1; omega)
      hDm_le_W h2Dm hW0_u0_ge hpos1 hpos3 hpos_hi1 hpos_hi2
      (fun hgt => s5_box_ov_tight_helper (M := M) hHisum hB1 hgt (by
        rcases s5_Fam1_hov_side hM3 hp2 hpq hq3 hqt hMt1 hc1 hY4 b_cur b_sw c_in hbswl hclen hbswms hb_all hc_all
            hc_geY hpartC htail1 hbk_max_mem d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot
            hd00_eb hD_sp hW_sp hsum_f P1 hP1_nd (fun v hv => hnt_ge1 v (Multiset.mem_coe.mp (by rw [← hP_ms]; simp [hv])))
            ops1 D1 W1 u1 (by rw [hops1, h1_def]) (by rw [hD1]; exact (s5MaxOpDF_props ops1).2.2) hW1 (by rw [hu1, h1_def]) with h | ⟨h1, h2, h3, h4, h5⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, by rw [hW0, hu0, h0_def]; exact h4, fun ⟨ha, hb⟩ => h5 hi0 hi1 hb ha hhi0 (Or.inl hhi1)⟩))
      (fun hgt => s5_box_ov_tight_helper (M := M) hHisum_sw hB3 hgt (by
        rcases s5_Fam1_hov_side hM3 hp2 hpq hq3 hqt hMt1 hc1 hY4 b_cur b_sw c_in hbswl hclen hbswms hb_all hc_all
            hc_geY hpartC htail1 hbk_max_mem d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot
            hd00_eb hD_sp hW_sp hsum_f P3 hP3_nd (fun v hv => hnt_ge1 v (Multiset.mem_coe.mp (by rw [← hP_ms]; simp [hv])))
            ops3 D3 W3 u3 (by rw [hops3, h3_def]) (by rw [hD3]; exact (s5MaxOpDF_props ops3).2.2) hW3 (by rw [hu3, h3_def]) with h | ⟨h1, h2, h3, h4, h5⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, by rw [hW0, hu0, h0_def]; exact h4, fun ⟨ha, hb⟩ => h5 hi0 hi2 hb ha hhi0 (Or.inr hhi2)⟩)) with
    ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, hfac1, hfac3, _, hF0_lo, hF0_hi, hF1_lo, hF1_hi, hF2_lo, hF2_hi⟩
  have hres := s5_originA1_box_apply (d := d) (sr := sr) (d_start := 0) (d_end := 0) hM3 hp2 hq3 hMt1 b_sw c_in hbswl hclen
    (fun it hit => hb_all it (hbsw_mem it hit)) (fun it hit => (hc_all it hit).1)
    ⟨0, by clear * - hM3; omega⟩ ⟨0, by clear * - hM3; omega⟩ d_int eb_int ec_int hdil hebl hecl
    (by simpa only [add_zero] using hd_tot) (by simpa only [add_zero] using hb0_eq) (by simpa only [add_zero] using hc0_eq)
    (fun i hi => by have h := hpt i hi; simp only [ite_self, add_zero]; exact h) heb_tot hec_tot (fun h => (Nat.lt_irrefl 0 h).elim)
    (by rw [hms_df, hc_df0, add_zero]; exact hsum_f) P1 P3 cl
    (by rw [hP_ms]; exact hpart_raw) hcl_z hP1_l hP3_l pl0 pl1 pl3
    (by rw [hfst0, hops0, h0_def]) (by rw [hfst1, hops1, h1_def]) (by rw [hfst3, hops3, h3_def]) hfac1 hfac3
    (by rw [hhi0, hW0, hW1, hW3, hu0, hu1, hu3, h0_def, h1_def, h3_def] at hF0_lo; exact hF0_lo)
    (by rw [hhi0] at hF0_hi; exact hF0_hi)
    (by rw [hhi1, hW0, hW1, hu0, hu1, h0_def, h1_def] at hF1_lo; exact hF1_lo)
    (by rw [hhi1] at hF1_hi; exact hF1_hi)
    (by rw [hhi2, hW0, hW3, hu0, hu3, h0_def, h3_def] at hF2_lo; exact hF2_lo)
    (by rw [hhi2] at hF2_hi; exact hF2_hi)
    (by rw [hms_ds, hc_ds0, add_zero]; exact hd)
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hms_ds, hc_ds0, add_zero], by rw [hy, hms_w, hms_be], by rw [hz, hms_ce], hxyz, htr⟩

/-- Helper 4 for `s5_originA1_Fam1_finish`: executes `s5_place_gt1_box` + `s5_originA1_box_apply`
    once a valid 2-bin partition `(P1, P3)` of `nt` has been produced. -/

private lemma s5_Fam1_finish_part {d M p q t sr b₁ c₁ Y_top d_00 eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hY4 : 4 ≤ Y_top)
    (b_cur b_sw c_in : List S5Item) (hblen : b_cur.length = M) (hbswl : b_sw.length = M) (hclen : c_in.length = M)
    (hbswms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item))
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_geY : ∀ it ∈ c_in, Y_top ≤ it.deg)
    (hfam1 : sr = 0 ∨ ∀ it ∈ b_cur, it.deg ≤ Y_top)
    (hpartC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧ y ≤ Y_top ∧
      (k = y - 1 ∨ sr = 0 ∨ ((∀ z ∈ b_cur, z.deg ≤ k + 3) ∧ (∃ z ∈ b_cur, z.deg ≤ 3))))
    (htail1 : 0 < sr → ∀ it ∈ b_cur, (4 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ op rest, it.ops = op :: rest → ∀ q ∈ rest, s5OpDF q = 1))
    (hop_sz : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ b₁ + c₁ + 1)
    (hDm3 : ∃ it ∈ b_cur, ∃ op ∈ it.ops, 3 ≤ s5OpDF op)
    (hb0_ge3 : 3 ≤ (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hbk_max_mem : 0 < sr → ∀ z ∈ b_cur, 3 ≤ z.deg →
      z.dF ≤ (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF)
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + eb0 = (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_sw[i + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hd00_eb : 0 < d_00 → eb0 = c₁ ∧ ∀ i (hi : i < M - 1), eb_int[i]'(hebl.symm ▸ hi) = 0)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁)
    (hD_sp : (b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)).sum = s5ItemsDF b_cur)
    (hW_sp : (eb0 + ec0) + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = b₁ + c₁)
    (nt cl P1 P3 : List (Fin (M - 1)))
    (hpart_raw : (nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hP_ms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hnt_ge1 : ∀ u ∈ nt, 1 ≤ (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
    (hcl_z : ∀ u ∈ cl, (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hcl_mem_of : ∀ u : Fin (M - 1), (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF = 0 →
      eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0 → u ∈ cl)
    (hP1_l : P1.length ≤ p - 1)
    (hP1_s : (P1.map (fun u : Fin (M - 1) => 1 + (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_l : P3.length ≤ q - 1)
    (hP3_s : (P3.map (fun u : Fin (M - 1) => 1 + (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (hP3_ne_nt : nt ≠ [] → P3 ≠ [])
    (hcl0_both : cl.length = 0 → P1 ≠ [] ∧ P3 ≠ [])
    (hP1nil_hi2 : P1 = [] → P3.length < q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z :=
  s5_Fam1_finish_part_dispatch hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hY4 b_cur b_sw c_in hblen hbswl hclen hbswms
    hb_all hc_all hc_geY hfam1 hpartC htail1 hop_sz hDm3 hb0_ge3 hbk_max_mem d_int eb_int ec_int hdil hebl hecl
    hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hd00_eb hsum1 hsum2 hsum_f hD_sp hW_sp nt cl P1 P3 hpart_raw hP_ms
    hnt_ge1 hcl_z hcl_mem_of hP1_l hP1_s hP3_l hP3_s hP3_ne_nt hcl0_both hP1nil_hi2 hd
    ((b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops)
    ((P1.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten)
    ((P3.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten)
    (((b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op)))
    (((P1.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter (fun op => decide (2 ≤ s5OpDF op)))
    (((P3.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter (fun op => decide (2 ≤ s5OpDF op)))
    (eb0 + ec0)
    ((P1.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum)
    ((P3.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum)
    (t - M) (p - 1 - P1.length) (q - 1 - P3.length)
    ((((b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    ((((P1.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter (fun op => decide (s5OpDF op = 1))).length)
    ((((P3.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter (fun op => decide (s5OpDF op = 1))).length)
    (s5MaxOpDF (((b_sw[0]'(hbswl.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))))
    (s5MaxOpDF (((P1.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter (fun op => decide (2 ≤ s5OpDF op))))
    (s5MaxOpDF (((P3.map (fun u => (b_sw[u.val + 1]'(hbswl.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter (fun op => decide (2 ≤ s5OpDF op))))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Complete Origin A1 finisher for `Fam 1a` (`sr = 0`) and `Fam 1b` (`sr > 0 ∧ b_cur[0].deg ≤ Y_top`)
    when `3 ≤ Dm` (maximum `s5OpDF` op in `b_cur`). Uses `best_k` hub swap + `s5_Fam1_diag_alloc` +
    `s5_2bin_greedy` + `s5_2bin_move_P1_nonempty` + `s5_place_gt1_box` + `s5_originA1_box_apply`. -/

private lemma s5_originA1_Fam1_finish {d M p q t sr b₁ c₁ Y_top : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hY4 : 4 ≤ Y_top)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc_geY : ∀ it ∈ c_in, Y_top ≤ it.deg)
    (hfam1 : sr = 0 ∨ ∀ it ∈ b_cur, it.deg ≤ Y_top)
    (hpartC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧ y ≤ Y_top ∧
      (k = y - 1 ∨ sr = 0 ∨ ((∀ z ∈ b_cur, z.deg ≤ k + 3) ∧ (∃ z ∈ b_cur, z.deg ≤ 3))))
    (htail1 : 0 < sr → ∀ it ∈ b_cur, (4 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ op rest, it.ops = op :: rest → ∀ q ∈ rest, s5OpDF q = 1))
    (hgap : ∀ it ∈ b_cur, ∀ z ∈ b_cur, it.deg + Y_top ≤ z.deg → it.dF ≤ z.dF + 1)
    (hop_sz : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ b₁ + c₁ + 1)
    (hdeg2 : ∀ it ∈ b_cur, it.deg = 2 → it.dF = 0 ∨ ∃ op ∈ it.ops, 2 * it.dF ≤ s5ItemsDF b_cur + s5OpDF op)
    (hDm3 : ∃ it ∈ b_cur, ∃ op ∈ it.ops, 3 ≤ s5OpDF op)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hbpw_lex; have _ := hgap; have _ := hsrb
  have hc_df0 : s5ItemsDF c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.dF, (hc_all it hit).2, s5OpsDF])
  have hc_ds0 : s5ItemsDS c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hc_all it hit).2, s5OpsDS])
  have hdom_deg : sr = 0 ∨ ∀ it ∈ b_cur, ∀ z ∈ c_in, it.deg ≤ z.deg :=
    hfam1.imp id (fun h it hit z hz => le_trans (h it hit) (hc_geY z hz))
  have hc0_geY : Y_top ≤ (c_in[0]'(by omega)).deg := hc_geY _ (List.getElem_mem _)
  let cand3 := (List.finRange M).filter (fun u => decide (3 ≤ (b_cur[u.val]'(by omega)).deg))
  have hcand3_ne : cand3 ≠ [] := by
    intro hnil; have hm : (⟨0, by omega⟩ : Fin M) ∈ cand3 := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hb0]⟩
    rw [hnil] at hm; simp at hm
  let key : Fin M → ℕ := fun u =>
    if sr = 0 then (s5ItemsDF b_cur + (b_cur.map S5Item.deg).sum) - ((b_cur[u.val]'(by clear * - hblen; omega)).dF + (b_cur[u.val]'(by clear * - hblen; omega)).deg)
    else s5ItemsDF b_cur - (b_cur[u.val]'(by clear * - hblen; omega)).dF
  let best_u := s5ArgMinBy key cand3 hcand3_ne
  rcases s5ArgMinBy_props key cand3 hcand3_ne with ⟨hb_mem, hb_opt⟩
  let best_k := best_u.val
  have hbk3 : 3 ≤ (b_cur[best_k]'(by clear * - hblen; omega)).deg := by
    have := (List.mem_filter.mp hb_mem).2; simpa [best_k] using this
  have hbk_max : 0 < sr → ∀ i (hi : i < M), 3 ≤ (b_cur[i]'(by clear * - hblen hi; omega)).deg →
      (b_cur[i]'(by clear * - hblen hi; omega)).dF ≤ (b_cur[best_k]'(by clear * - hblen; omega)).dF := fun hsr_pos i hi hi3 => by
    have h1 : key best_u ≤ key ⟨i, hi⟩ := hb_opt ⟨i, hi⟩ (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hi3]⟩)
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := b_cur) (n := i) (by clear * - hblen hi; omega)))
    have h3 := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := b_cur) (n := best_k) (by clear * - hblen; omega)))
    have hne0 : sr ≠ 0 := by omega
    dsimp only [key] at h1; rw [if_neg hne0, if_neg hne0] at h1
    dsimp only [s5ItemsDF, best_k] at h1 h2 h3 ⊢; clear * - h1 h2 h3; omega
  have hbk_sr0 : sr = 0 → ∀ i (hi : i < M), 3 ≤ (b_cur[i]'(by clear * - hblen hi; omega)).deg →
      (b_cur[i]'(by clear * - hblen hi; omega)).dF + (b_cur[i]'(by clear * - hblen hi; omega)).deg ≤
        (b_cur[best_k]'(by clear * - hblen; omega)).dF + (b_cur[best_k]'(by clear * - hblen; omega)).deg := fun hsr0 i hi hi3 => by
    have h1 : key best_u ≤ key ⟨i, hi⟩ := hb_opt ⟨i, hi⟩ (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hi3]⟩)
    have h2a := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := b_cur) (n := i) (by clear * - hblen hi; omega)))
    have h2b := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.deg) (List.getElem_mem (l := b_cur) (n := i) (by clear * - hblen hi; omega)))
    have h3a := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := b_cur) (n := best_k) (by clear * - hblen; omega)))
    have h3b := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.deg) (List.getElem_mem (l := b_cur) (n := best_k) (by clear * - hblen; omega)))
    dsimp only [key] at h1; rw [if_pos hsr0, if_pos hsr0] at h1
    dsimp only [s5ItemsDF, best_k] at h1 h2a h2b h3a h3b ⊢; clear * - h1 h2a h2b h3a h3b; omega
  rcases s5_Fam1_diag_alloc b_cur c_in hM3 hblen hclen (fun it hit => (hb_all it hit).1)
      (fun it hit => (hc_all it hit).1.1) (by omega) hsum1 hsum2 hdom_deg best_k best_u.isLt hbk3 with
    ⟨d_00, d_int, eb_int, ec_int, eb0, ec0, hdil, hebl, hecl, hbswl, hbswms, hbsw0, hbswk, hbswo,
     hd_tot, hb0_eq, hc0_eq, hpt, heb_tot, hec_tot, hd00_eb, hbal⟩
  let b_sw := if best_k = 0 then b_cur else (b_cur.set 0 (b_cur[best_k]'(by omega))).set best_k (b_cur[0]'(by omega))
  have hbswl' : b_sw.length = M := hbswl
  have hms_w : s5ItemsWMs b_sw = s5ItemsWMs b_cur := by
    simpa only [s5ItemsWMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
  have hms_be : s5ItemsBExt b_sw = s5ItemsBExt b_cur := by
    simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
  have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt b_cur := by
    simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
  have hms_df : s5ItemsDF b_sw = s5ItemsDF b_cur := by
    simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
  have hms_ds : s5ItemsDS b_sw = s5ItemsDS b_cur := by
    simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
  have hbsw_mem : ∀ it ∈ b_sw, it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hb_cur_mem : ∀ it ∈ b_cur, it ∈ b_sw := fun it hit => Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit)
  let O : Fin (M - 1) → ℕ := fun u => (b_sw[u.val + 1]'(by clear * - hbswl'; omega)).dF
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let cost : Fin (M - 1) → ℕ := fun u => 1 + O u + W u
  let W0 := eb0 + ec0
  let O0 := (b_sw[0]'(by clear * - hbswl' hM3; omega)).dF
  have hD_sp : O0 + ((List.finRange (M - 1)).map O).sum = s5ItemsDF b_cur := by
    rw [← hms_df]; exact s5e1_itemsDF_split b_sw hbswl (by clear * - hM3; omega)
  have hW_sp : W0 + ((List.finRange (M - 1)).map W).sum = b₁ + c₁ := by
    have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(by omega))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(by omega))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ((List.finRange (M - 1)).map W).sum = eb_int.sum + ec_int.sum := by
      rw [← h1, ← h2]; clear * - ; induction List.finRange (M - 1) with | nil => simp | cons a r ih => simp [W, ih]; omega
    dsimp only [W0]; clear * - hadd heb_tot hec_tot; omega
  have hbk_max_mem : 0 < sr → ∀ z ∈ b_cur, 3 ≤ z.deg → z.dF ≤ (b_sw[0]'(by clear * - hbswl' hM3; omega)).dF := fun hsr_pos z hz hz3 => by
    rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
    rw [hbsw0]; exact hbk_max hsr_pos j (by clear * - hj hblen; omega) hz3
  have hbk_sr0_mem : sr = 0 → ∀ z ∈ b_cur, 3 ≤ z.deg →
      z.dF + z.deg ≤ (b_sw[0]'(by clear * - hbswl' hM3; omega)).dF + (b_sw[0]'(by clear * - hbswl' hM3; omega)).deg := fun hsr0 z hz hz3 => by
    rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
    rw [hbsw0]; exact hbk_sr0 hsr0 j (by clear * - hj hblen; omega) hz3
  have h2OW : ∀ u : Fin (M - 1), 2 * (O u + W u) ≤ s5ItemsDF b_cur + (b₁ + c₁) + 2 :=
    s5_Fam1_2OW_bound hM3 hY4 b_cur b_sw c_in hbswl hclen hbswms hcpw_lex hb_all hc_geY hfam1
      hpartC hdeg2 hbk_max_mem hbk_sr0_mem d_int eb_int ec_int hdil hebl hecl
      hd_tot hb0_eq hc0_eq hpt hec_tot hd00_eb hbal hsrc hD_sp hW_sp
  have hcost_leB : ∀ u : Fin (M - 1), cost u ≤ (t - M) + q - 1 := fun u => by
    have h2 := h2OW u; dsimp only [cost]; clear * - h2 hsum_f hp2 hpq hq3 hqt hMt1 hM3; omega
  let nt_raw := (List.finRange (M - 1)).filter (fun u => decide (2 ≤ cost u))
  let cl := (List.finRange (M - 1)).filter (fun u => decide (cost u = 1))
  let nt := nt_raw.mergeSort (fun a b => decide (cost a ≥ cost b))
  have hnt_pw : List.Pairwise (fun a b => cost a ≥ cost b) nt := by
    simpa [nt] using List.pairwise_mergeSort (le := fun a b : Fin (M - 1) => decide (cost a ≥ cost b))
      (fun _ _ _ h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega) nt_raw
  have hnt_ms : (nt : Multiset (Fin (M - 1))) = (nt_raw : Multiset (Fin (M - 1))) :=
    Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)
  have hpart_raw : (nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    rw [hnt_ms]; dsimp only [nt_raw, cl]
    have h1 : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, 1 ≤ cost u) →
        ((L.filter (fun u => decide (2 ≤ cost u)) : Multiset (Fin (M - 1))) + (L.filter (fun u => decide (cost u = 1)) : Multiset (Fin (M - 1)))) =
        (L : Multiset (Fin (M - 1))) := by
      intro L hL; induction L with
      | nil => simp
      | cons a r ih =>
        have ha := hL a (by simp); have hr := ih (fun x hx => hL x (by simp [hx]))
        by_cases h2 : 2 ≤ cost a
        · simp [h2, show cost a ≠ 1 by omega, ← Multiset.cons_coe, Multiset.cons_add, hr]
        · have h1' : cost a = 1 := by omega
          simp [h1', show ¬ (2 ≤ 1) by omega, ← Multiset.cons_coe, Multiset.add_cons, hr]
    exact h1 _ (fun u _ => by dsimp only [cost]; omega)
  have hnt_len : nt.length + cl.length = M - 1 := by have := congrArg Multiset.card hpart_raw; simp at this; exact this
  have hcl_z : ∀ u ∈ cl, (b_sw[u.val + 1]'(by clear * - hbswl'; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF + W u = 0 := fun u hu => by
    have hc1' : cost u = 1 := by simpa using (List.mem_filter.mp hu).2
    have hcd0 : (c_in[u.val + 1]'(by clear * - hclen; omega)).dF = 0 := by
      simp [S5Item.dF, (hc_all _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - hclen; omega))).2, s5OpsDF]
    dsimp only [cost, O] at hc1'; clear * - hc1' hcd0; omega
  have hnt_sum : (nt.map cost).sum + cl.length + (O0 + 0 + W0) = (p - 1) + (q - 1) + (t - M) := by
    have hcl_sum : (cl.map cost).sum = cl.length := by
      have : cl.map cost = List.replicate cl.length 1 := by
        apply List.ext_getElem (by simp); intro i hi _
        simp; simpa using (List.mem_filter.mp (List.getElem_mem (l := cl) (n := i) (by simp at hi; exact hi))).2
      simp [this]
    have hfr_sum : ((List.finRange (M - 1)).map cost).sum = (M - 1) + ((List.finRange (M - 1)).map O).sum + ((List.finRange (M - 1)).map W).sum := by
      have hadd : ∀ (L : List (Fin (M - 1))), (L.map cost).sum = L.length + (L.map O).sum + (L.map W).sum := by
        intro L; induction L with | nil => simp | cons a r ih => simp [cost, ih]; omega
      simpa using hadd (List.finRange (M - 1))
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hpart_raw
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp
    rw [hcl_sum, hfr_sum] at hp; clear * - hp hD_sp hW_sp hsum_f hp2 hq3 hMt1 hM3; omega
  let C0 := t - M
  let ch : List (Fin (M - 1)) → List (Fin (M - 1)) → Fin (M - 1) → Bool :=
    fun Q1 Q3 _ => decide (C0 + q - 1 - (Q3.map cost).sum < C0 + p - 1 - (Q1.map cost).sum)
  rcases s5_2bin_greedy hM3 hp2 hpq hq3 hqt hMt1 hMpq (C0 := C0) rfl cost nt hnt_pw
      (fun u hu => by have hm : u ∈ nt_raw := Multiset.mem_coe.mp (hnt_ms ▸ Multiset.mem_coe.mpr hu); simpa using (List.mem_filter.mp hm).2)
      (fun u _ => hcost_leB u) hnt_len hnt_sum ch with
    ⟨P1_0, P3_0, hP_ms0, hP1_l0, hP1_s0, hP3_l0, hP3_s0, hrun0⟩ | ⟨hM4, rfl, rfl, hOW0_z, hn0_z, hcost_eq⟩
  · have hroom := s5_2bin_room_props cost hp2 hpq hq3 (by dsimp only [C0]; omega) nt [] [] P1_0 P3_0
      (fun u hu => by have hm : u ∈ nt_raw := Multiset.mem_coe.mp (hnt_ms ▸ Multiset.mem_coe.mpr hu); simpa using (List.mem_filter.mp hm).2)
      (fun _ h => by simp at h) (by simp) (by simp) hrun0
    have hP13_ex : ∃ P1 P3 : List (Fin (M - 1)),
        (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
        P1.length ≤ p - 1 ∧ (P1.map cost).sum ≤ C0 + p - 1 ∧
        P3.length ≤ q - 1 ∧ (P3.map cost).sum ≤ C0 + q - 1 ∧
        (nt ≠ [] → P3 ≠ []) ∧ (cl.length = 0 → P1 ≠ [] ∧ P3 ≠ []) ∧ (P1 = [] → P3.length < q - 1) := by
      by_cases hmv : cl.length = 0 ∧ P1_0 = []
      · rcases hmv with ⟨hcl0, hP1nil⟩
        subst hP1nil
        rcases s5_2bin_move_P1_nonempty hM3 hp2 hqt hMt1 (C0 := C0) rfl cost nt P3_0 (by omega)
            (by simpa using hP_ms0) hP3_l0 hP3_s0 with ⟨P1', P3', h1ne, h3ne, hms', hl1', hs1', hl3', hs3'⟩
        exact ⟨P1', P3', hms', hl1', hs1', hl3', hs3', fun _ => h3ne, fun _ => ⟨h1ne, h3ne⟩, fun h => (h1ne h).elim⟩
      · refine ⟨P1_0, P3_0, hP_ms0, hP1_l0, hP1_s0, hP3_l0, hP3_s0,
          fun hnt_ne => hroom.1 (Or.inr ⟨hnt_ne, rfl, rfl⟩),
          fun hcl0 => ⟨by intro h; exact hmv ⟨hcl0, h⟩, hroom.1 (Or.inr ⟨by
            intro h; rw [h, hcl0] at hnt_len; simp only [List.length_nil, zero_add] at hnt_len; clear * - hnt_len hM3; omega,
            rfl, rfl⟩)⟩,
          fun hP1nil => hroom.2 rfl hP1nil (Or.inl (by simp))⟩
    rcases hP13_ex with ⟨P1, P3, hP_ms, hP1_l, hP1_s, hP3_l, hP3_s, hP3_ne_nt, hcl0_both, hP1nil_hi2⟩
    exact s5_Fam1_finish_part hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hY4 b_cur b_sw c_in hblen hbswl hclen hbswms
      hb_all hc_all hc_geY hfam1 hpartC htail1 hop_sz hDm3 (by rw [hbsw0]; exact hbk3) hbk_max_mem
      d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hd00_eb
      hsum1 hsum2 hsum_f hD_sp hW_sp nt cl P1 P3 hpart_raw hP_ms
      (fun u hu => by
        have hm : u ∈ nt_raw := Multiset.mem_coe.mp (hnt_ms ▸ Multiset.mem_coe.mpr hu)
        have h2 : 2 ≤ cost u := by simpa using (List.mem_filter.mp hm).2
        dsimp only [cost, O, W] at h2; clear * - h2; omega)
      hcl_z (fun u hO0 hW0 => List.mem_filter.mpr ⟨List.mem_finRange u, by simp [cost, O, W, hO0, hW0]⟩)
      hP1_l hP1_s hP3_l hP3_s hP3_ne_nt hcl0_both hP1nil_hi2 hd
  · have hres := s5_originA1_M4_sym (d := d) (t := p) (sr := sr) (d_start := 0) (d_end := 0) (by rw [hM4] at hMt1; exact hMt1) hb1 hc1 b_sw c_in
      (by clear * - hbswl' hM4; omega) (by clear * - hclen hM4; omega)
      (fun it hit => hb_all it (hbsw_mem it hit)) (fun it hit => (hc_all it hit).1)
      ⟨0, by decide⟩ ⟨0, by decide⟩ d_int eb_int ec_int
      (by clear * - hdil hM4; omega) (by clear * - hebl hM4; omega) (by clear * - hecl hM4; omega)
      (by simpa only [add_zero] using hd_tot) (by simpa only [add_zero] using hb0_eq) (by simpa only [add_zero] using hc0_eq)
      (fun i hi => by simpa using hpt i (by clear * - hi hM4; omega)) heb_tot hec_tot (fun h => by omega)
      (fun hd00_p i hi => by rcases hd00_eb hd00_p with ⟨heb0_e, _⟩; dsimp only [W0] at hOW0_z; clear * - heb0_e hOW0_z hc1; omega)
      (by have hc0d : (c_in[0]'(by clear * - hclen hM4; omega)).dF = 0 := by
            simp only [S5Item.dF, (hc_all _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hclen hM4; omega))).2, s5OpsDF]
          dsimp only [O0] at hOW0_z; rw [hc0d, add_zero]; exact (Nat.add_eq_zero_iff.mp hOW0_z).1)
      (by dsimp only [W0] at hOW0_z; clear * - hOW0_z; omega)
      (fun u => by
        let u' : Fin (M - 1) := ⟨u.val, by clear * - hM4; omega⟩
        have hu_in : u' ∈ nt := by
          have hm : u' ∈ (nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) :=
            hpart_raw.symm ▸ Multiset.mem_coe.mpr (List.mem_finRange u')
          rw [List.eq_nil_of_length_eq_zero hn0_z] at hm; simpa using hm
        have hc_d0 : (c_in[u.val + 1]'(by clear * - hclen hM4; omega)).dF = 0 := by
          simp only [S5Item.dF, (hc_all _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - hclen hM4; omega))).2, s5OpsDF]
        have hcu := hcost_eq u' hu_in
        dsimp only [cost, O, W, u'] at hcu; rw [hc_d0]; clear * - hcu; omega)
      (by rw [hms_ds, hc_ds0, add_zero]; exact hd)
    rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hms_ds, hc_ds0, add_zero], by rw [hy, hms_w, hms_be], by rw [hz, hms_ce], hxyz, htr⟩


/-- Greedy 1D subset-sum splitter: scans `L` in order, taking every item `x` that keeps the running
    sum `≤ target` into `A` and placing skipped items into `B`. -/

private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it

/-- Universal high-regime (`¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)`) terminal closer for any `co = []`
    state with `sr ≤ s5DcapAll bf cf ∨ M = 3`: dispatches `p + q - 1 ≤ min M t` to `s5_3A_universal`,
    `M = t` to `s5_originA1_Mt_finish`, and `t < M` to `s5_pk_phase2_all (Y_top := 2)` followed by
    `s5_originA1_Mt_finish` (`b_fin.length = t`) or `s5_t_lt_M_universal` (`t < b_fin.length`). -/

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



private def stage1Step4 (acc : List (ℕ × ℕ) × ℕ × ℕ × ℕ) (y : ℕ) : List (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  if acc.2.2.1 > 0 then (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
  else if acc.2.1 = 0 then (acc.1, 0, 1, acc.2.2.2)
  else match acc.1 with
    | u :: v :: tl =>
      if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
        (acc.1, acc.2.1, 1, acc.2.2.2)
      else
        let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
        let k := min acc.2.1 (min (y - 1) mk)
        let nw := (u.1 - (k + 1), u.2 + (y - k))
        let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
        ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0, max acc.2.2.2 (y - k))
    | _ => (acc.1, acc.2.1, 1, acc.2.2.2)



private lemma stage1Step4_foldl_stopped (L : List ℕ) (b : List (ℕ × ℕ)) (sr r m : ℕ) (hr : 0 < r) :
    L.foldl stage1Step4 (b, sr, r, m) = (b, sr, r + L.length, m) := by
  induction L generalizing r with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, stage1Step4, show r > 0 by omega, if_pos, List.length_cons]
    rw [ih (r + 1) (by omega)]; congr 1; congr 1; congr 1; omega



private lemma s5_attach_first_step_rich {M Y_top b₁ sr y k : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 b_next : List (ℕ × List (ℕ × ℕ))}
    (h0_ge4 : 4 ≤ it0.1) (h1_ge2 : 2 ≤ it1.1) (hy_bd : 2 ≤ y ∧ y ≤ Y_top) (hk1 : 1 ≤ k) (hksr : k ≤ sr) (hky : k ≤ y - 1)
    (hneed_b1 : y - 1 - k ≤ b₁)
    (hbpw : List.Pairwise s5LexStage1 (it0 :: it1 :: b_tl2))
    (h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1)
    (hstop34 : ¬ (it0.1 = 3 ∨ (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
      ∀ z ∈ it1 :: b_tl2, z.1 = 3 → attDF z.2 ≤ attDF it0.2)))
    (hk_def : k = min sr (min (y - 1)
      (if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3)))
    (_hbn_pw : List.Pairwise s5LexStage1 b_next)
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ ((it1 :: b_tl2) : Multiset _))
    (hgap : ∀ it ∈ it0 :: it1 :: b_tl2, ∀ z ∈ it0 :: it1 :: b_tl2, it.1 + Y_top ≤ z.1 → attDF it.2 ≤ attDF z.2 + 1)
    (htail1 : 0 < sr → ∀ it ∈ it0 :: it1 :: b_tl2, (4 ≤ it.1 → ∀ p ∈ it.2, p.1 - p.2 = 1) ∧
      (∀ p rest, it.2 = p :: rest → ∀ q ∈ rest, q.1 - q.2 = 1))
    (hb_gap : ∀ it ∈ it0 :: it1 :: b_tl2, it.2 ≠ [] → it0.1 ≤ it.1 + Y_top)
    (hb_d2 : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      ∀ z ∈ it0 :: it1 :: b_tl2, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ it0 :: it1 :: b_tl2, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1)
    (hb_d2_le2 : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
      ∀ z ∈ it0 :: it1 :: b_tl2, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ it0 :: it1 :: b_tl2, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 2)
    (hb_d2t : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      ∀ z ∈ it0 :: it1 :: b_tl2, z.1 = 2 → z.2 ≠ [] → it0.1 = 2 + Y_top → attDF z.2 ≤ attDF it0.2 + 1)
    (h5_d2b : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1) → 5 ≤ it0.1 →
      3 + sr + 2 * ((it0 :: it1 :: b_tl2).filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length ≤ M + b₁)
    (hu_bud : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
      3 + sr + ((it0 :: it1 :: b_tl2).map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ≤ M + b₁) :
    (∀ it ∈ b_next, ∀ z ∈ b_next, it.1 + Y_top ≤ z.1 → attDF it.2 ≤ attDF z.2 + 1) ∧
    (0 < sr - k → ∀ it ∈ b_next, (4 ≤ it.1 → ∀ p ∈ it.2, p.1 - p.2 = 1) ∧
      (∀ p rest, it.2 = p :: rest → ∀ q ∈ rest, q.1 - q.2 = 1)) ∧
    (∀ it ∈ b_next, it.2 ≠ [] → ∀ hne : b_next ≠ [], (b_next.head hne).1 ≤ it.1 + Y_top) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      ∀ z ∈ b_next, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_next, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
      ∀ z ∈ b_next, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_next, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 2) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      ∀ z ∈ b_next, z.1 = 2 → z.2 ≠ [] → ∀ hne : b_next ≠ [], (b_next.head hne).1 = 2 + Y_top →
        attDF z.2 ≤ attDF (b_next.head hne).2 + 1) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) → ∀ hne : b_next ≠ [], 5 ≤ (b_next.head hne).1 →
      3 + (sr - k) + 2 * (b_next.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length ≤ M + (b₁ - (y - 1 - k))) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
      3 + (sr - k) + (b_next.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ≤ M + (b₁ - (y - 1 - k))) := by
  let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
  let it0' : ℕ × List (ℕ × ℕ) := (it0.1 - (k + 1), (y, k) :: it0.2)
  have hkmk : k ≤ max_k := by dsimp only [max_k]; clear * - hk_def; omega
  have hdf0' : attDF it0'.2 = (y - k) + attDF it0.2 := by simp [it0', attDF]
  have hmem_bn : ∀ z, z ∈ b_next ↔ z = it0' ∨ z ∈ it1 :: b_tl2 := fun z => by
    rw [← Multiset.mem_coe, hbn_ms, Multiset.mem_cons, Multiset.mem_coe]
  have hhd_le0 : ∀ hne : b_next ≠ [], (b_next.head hne).1 ≤ it0.1 := fun hne => by
    rcases (hmem_bn _).mp (List.head_mem hne) with heq | htl
    · rw [heq]; dsimp only [it0']; omega
    · exact h0_dom _ htl
  have hprev_bd : ∀ B : ℕ, (∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 ≤ B) →
      (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 ≤ B) ∧ y - k ≤ B := fun B hB => by
    have hit0' := hB it0' ((hmem_bn _).mpr (Or.inl rfl))
    refine ⟨fun it hit p hp => ?_, hit0' (y, k) (by simp [it0'])⟩
    rcases List.mem_cons.mp hit with rfl | htl
    · exact hit0' p (List.mem_cons_of_mem _ hp)
    · exact hB it ((hmem_bn _).mpr (Or.inr htl)) p hp
  have hprev_eq1 : (∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1) ∧ y - k = 1 := fun h1 => by
    have hit0' := h1 it0' ((hmem_bn _).mpr (Or.inl rfl))
    refine ⟨fun it hit p hp => ?_, hit0' (y, k) (by simp [it0'])⟩
    rcases List.mem_cons.mp hit with rfl | htl
    · exact hit0' p (List.mem_cons_of_mem _ hp)
    · exact h1 it ((hmem_bn _).mpr (Or.inr htl)) p hp
  have hdom_it0_drop : it0'.1 = 2 → ∃ w ∈ it1 :: b_tl2, 3 ≤ w.1 ∧ attDF it0.2 ≤ attDF w.2 := fun h2 => by
    have hmk3 : ¬ ((5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2) := by
      intro hc; dsimp only [max_k] at hkmk; rw [if_pos hc] at hkmk; dsimp only [it0'] at h2; clear * - hkmk h2 h0_ge4; omega
    by_cases heq : it1.1 = it0.1
    · have hlex := (List.pairwise_cons.mp hbpw).1 it1 (by simp)
      exact ⟨it1, by simp, by clear * - heq h0_ge4; omega, by dsimp only [s5LexStage1] at hlex; clear * - hlex heq; omega⟩
    · have h04 : it0.1 = 4 ∧ it1.1 ≤ 3 := by
        have := h0_dom it1 (by simp); clear * - hmk3 h0_ge4 heq this; omega
      have h1_ge3 : 3 ≤ it1.1 := by
        by_contra hlt; exact hmk3 (Or.inr (by clear * - h1_ge2 hlt; omega))
      by_cases h0z : attDF it0.2 = 0
      · exact ⟨it1, by simp, h1_ge3, by clear * - h0z; omega⟩
      · have hex : ∃ w ∈ it1 :: b_tl2, w.1 = 3 ∧ attDF it0.2 < attDF w.2 := by
          by_contra hno; push Not at hno; exact hstop34 (Or.inr ⟨h04.1, h04.2, by clear * - h0z; omega, hno⟩)
        rcases hex with ⟨w, hw_in, hw3, hwgt⟩
        exact ⟨w, hw_in, by clear * - hw3; omega, by clear * - hwgt; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. hgap
    intro it hit z hz hle
    rcases (hmem_bn it).mp hit with rfl | hit_tl <;> rcases (hmem_bn z).mp hz with rfl | hz_tl
    · exfalso; clear * - hle hy_bd; omega
    · have hz0 := h0_dom z hz_tl
      have hzeq : z.1 = it0.1 ∧ y = Y_top ∧ k = y - 1 := by
        dsimp only [it0'] at hle; clear * - hle hz0 hy_bd hky hk1; omega
      have hlex := (List.pairwise_cons.mp hbpw).1 z hz_tl
      have hle_df : attDF it0.2 ≤ attDF z.2 := by dsimp only [s5LexStage1] at hlex; clear * - hlex hzeq; omega
      clear * - hdf0' hzeq hle_df; omega
    · have h1 := hgap it (List.mem_cons_of_mem _ hit_tl) it0 (by simp)
        (by dsimp only [it0'] at hle; clear * - hle; omega)
      clear * - h1 hdf0'; omega
    · exact hgap it (List.mem_cons_of_mem _ hit_tl) z (List.mem_cons_of_mem _ hz_tl) hle
  · -- 2. htail1
    intro hsr_pos' it hit
    have hsr_pos : 0 < sr := by clear * - hsr_pos' hksr; omega
    rcases (hmem_bn it).mp hit with rfl | hit_tl
    · have hit0_1 : ∀ q ∈ it0.2, q.1 - q.2 = 1 := (htail1 hsr_pos it0 (by simp)).1 h0_ge4
      refine ⟨fun h4 p hp => ?_, fun p rest hcons q hq => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hpr
        · have hk_eq_y : k = y - 1 := by
            by_contra hne
            have hk_mk : k = max_k := by dsimp only [max_k]; clear * - hk_def hne hsr_pos'; omega
            dsimp only [it0', max_k] at h4 hk_mk; split_ifs at hk_mk <;> omega
          clear * - hk_eq_y hy_bd; omega
        · exact hit0_1 p hpr
      · simp only [it0', List.cons.injEq] at hcons; rw [← hcons.2] at hq; exact hit0_1 q hq
    · exact htail1 hsr_pos it (List.mem_cons_of_mem _ hit_tl)
  · -- 3. hb_gap
    intro it hit hne_ops hne_bn
    have hhd := hhd_le0 hne_bn
    rcases (hmem_bn it).mp hit with rfl | hit_tl
    · dsimp only [it0']; clear * - hhd hky hy_bd hk1 h0_ge4; omega
    · exact le_trans hhd (hb_gap it (List.mem_cons_of_mem _ hit_tl) hne_ops)
  · -- 4. hb_d2
    intro h1 z hz hz2
    rcases hprev_eq1 h1 with ⟨h1_prev, hyk1⟩
    rcases (hmem_bn z).mp hz with rfl | hz_tl
    · rcases hdom_it0_drop hz2 with ⟨w, hw_in, hw3, hwle⟩
      exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hw_in), hw3, by clear * - hdf0' hyk1 hwle; omega⟩
    · rcases hb_d2 h1_prev z (List.mem_cons_of_mem _ hz_tl) hz2 with h0 | ⟨w, hw_in, hw3, hwle⟩
      · exact Or.inl h0
      · rcases List.mem_cons.mp hw_in with rfl | hwtl
        · by_cases h0'3 : 3 ≤ it0'.1
          · exact Or.inr ⟨it0', (hmem_bn _).mpr (Or.inl rfl), h0'3, by clear * - hwle hdf0'; omega⟩
          · have h0'2 : it0'.1 = 2 := by
              dsimp only [it0', max_k] at hkmk h0'3 ⊢; split_ifs at hkmk <;> omega
            rcases hdom_it0_drop h0'2 with ⟨u, hu_in, hu3, hule⟩
            exact Or.inr ⟨u, (hmem_bn u).mpr (Or.inr hu_in), hu3, by clear * - hwle hule; omega⟩
        · exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hwtl), hw3, hwle⟩
  · -- 5. hb_d2_le2
    intro h2 z hz hz2
    rcases hprev_bd 2 h2 with ⟨h2_prev, hyk2⟩
    rcases (hmem_bn z).mp hz with rfl | hz_tl
    · rcases hdom_it0_drop hz2 with ⟨w, hw_in, hw3, hwle⟩
      exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hw_in), hw3, by clear * - hdf0' hyk2 hwle; omega⟩
    · rcases hb_d2_le2 h2_prev z (List.mem_cons_of_mem _ hz_tl) hz2 with h0 | ⟨w, hw_in, hw3, hwle⟩
      · exact Or.inl h0
      · rcases List.mem_cons.mp hw_in with rfl | hwtl
        · by_cases h0'3 : 3 ≤ it0'.1
          · exact Or.inr ⟨it0', (hmem_bn _).mpr (Or.inl rfl), h0'3, by clear * - hwle hdf0'; omega⟩
          · have h0'2 : it0'.1 = 2 := by
              dsimp only [it0', max_k] at hkmk h0'3 ⊢; split_ifs at hkmk <;> omega
            rcases hdom_it0_drop h0'2 with ⟨u, hu_in, hu3, hule⟩
            exact Or.inr ⟨u, (hmem_bn u).mpr (Or.inr hu_in), hu3, by clear * - hwle hule; omega⟩
        · exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hwtl), hw3, hwle⟩
  · -- 6. hb_d2t
    intro h1 z hz hz2 hzne hne_bn hhd_eq
    rcases hprev_eq1 h1 with ⟨h1_prev, hyk1⟩
    have hit0_eq : it0.1 = 2 + Y_top := by
      have h1' := hhd_le0 hne_bn
      rcases (hmem_bn z).mp hz with rfl | hz_tl
      · dsimp only [it0'] at hz2; clear * - h1' hhd_eq hz2 hky hy_bd hk1; omega
      · have := hb_gap z (List.mem_cons_of_mem _ hz_tl) hzne; clear * - h1' hhd_eq hz2 this; omega
    have hhd_in_tl : b_next.head hne_bn ∈ it1 :: b_tl2 := by
      rcases (hmem_bn _).mp (List.head_mem hne_bn) with heq | htl
      · exfalso; rw [heq] at hhd_eq; dsimp only [it0'] at hhd_eq; clear * - hhd_eq hit0_eq hk1; omega
      · exact htl
    have hhd_df_ge : attDF it0.2 ≤ attDF (b_next.head hne_bn).2 := by
      have hlex := (List.pairwise_cons.mp hbpw).1 (b_next.head hne_bn) hhd_in_tl
      dsimp only [s5LexStage1] at hlex; clear * - hlex hhd_eq hit0_eq; omega
    rcases (hmem_bn z).mp hz with rfl | hz_tl
    · clear * - hdf0' hyk1 hhd_df_ge; omega
    · have := hb_d2t h1_prev z (List.mem_cons_of_mem _ hz_tl) hz2 hzne hit0_eq
      clear * - this hhd_df_ge; omega
  · -- 7. h5_d2b
    intro h1 hne_bn hhd5
    rcases hprev_eq1 h1 with ⟨h1_prev, hyk1⟩
    have h0_ge5 : 5 ≤ it0.1 := le_trans hhd5 (hhd_le0 hne_bn)
    have hprev := h5_d2b h1_prev h0_ge5
    have hb1_eq : b₁ - (y - 1 - k) = b₁ := by clear * - hyk1 hy_bd; omega
    have hflt_eq : (b_next.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length =
        ((it0 :: it1 :: b_tl2).filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length +
          (if it0'.1 = 2 then 1 else 0) := by
      have h1' := congrArg (fun m : Multiset (ℕ × List (ℕ × ℕ)) =>
        (m.filter (fun z => z.1 = 2 ∧ z.2 ≠ [])).card) hbn_ms
      simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card] at h1'
      have h0ne2 : ¬ (it0.1 = 2 ∧ it0.2 ≠ []) := fun h => by clear * - h h0_ge5; omega
      have h0'ne : it0'.2 ≠ [] := by simp [it0']
      rw [List.filter_cons, if_neg (by simpa using h0ne2)]
      by_cases h2 : it0'.1 = 2
      · rw [if_pos (by dsimp only [it0'] at h2 ⊢; simp [h2]), Multiset.card_add, Multiset.card_singleton, Multiset.coe_card] at h1'
        rw [if_pos h2]; clear * - h1'; omega
      · rw [if_neg (by dsimp only [it0'] at h2 ⊢; simp [h2]), Multiset.card_add, Multiset.card_zero, zero_add, Multiset.coe_card] at h1'
        rw [if_neg h2]; clear * - h1'; omega
    rw [hb1_eq, hflt_eq]
    by_cases h2 : it0'.1 = 2
    · rw [if_pos h2]; have hk2 : 2 ≤ k := by dsimp only [it0'] at h2; clear * - h2 h0_ge5; omega
      clear * - hprev hk2 hksr; omega
    · rw [if_neg h2]; clear * - hprev hksr; omega
  · -- 8. hu_bud
    intro h2
    rcases hprev_bd 2 h2 with ⟨h2_prev, hyk2⟩
    have hprev := hu_bud h2_prev
    have hu_eq : (b_next.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum =
        ((it0 :: it1 :: b_tl2).map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum +
          (if y - k = 1 then 1 else 0) := by
      have h1' := congrArg (fun m : Multiset (ℕ × List (ℕ × ℕ)) =>
        (m.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum) hbn_ms
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe,
        List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq] at h1' ⊢
      split_ifs at h1' ⊢ <;> (try simp only [List.length_cons] at h1' ⊢) <;> (clear * - h1'; omega)
    rw [hu_eq]
    by_cases h1 : y - k = 1
    · rw [if_pos h1]; clear * - hprev h1 hy_bd hk1 hksr; omega
    · rw [if_neg h1]; have hyk_eq2 : y - k = 2 := by clear * - h1 hyk2 hky hy_bd; omega
      clear * - hprev hyk_eq2 hy_bd hk1 hksr hneed_b1; omega

/-- Rich Stage-1 loop (`s5_attach_first_loop_rich`): identical execution to `s5_attach_first_loop`,
    additionally preserving `hgap`, `htail1`, `hb_gap`, `hb_d2`, `hb_d2_le2`, `hb_d2t`, `h5_d2b`,
    and `hu_bud` for unified dispatch into `Fam1`, `F3-B`, `F3-A`, `Origin B`, and `Origin C`. -/

private def s5Stage1ToItem (it : ℕ × List (ℕ × ℕ)) : S5Item :=
  ⟨it.1, it.2.map (fun p => S5Op.partC p.1 p.2)⟩


private lemma s5Stage1ToItem_props (it : ℕ × List (ℕ × ℕ)) :
    (s5Stage1ToItem it).deg = it.1 ∧
    ((s5Stage1ToItem it).ops = [] ↔ it.2 = []) ∧
    ((s5Stage1ToItem it).valid true ↔ 2 ≤ it.1 ∧ attValid it.2) ∧
    (s5Stage1ToItem it).dF = attDF it.2 ∧
    (s5Stage1ToItem it).ds = attS it.2 ∧
    (s5Stage1ToItem it).dbw = attB it.2 ∧
    (s5Stage1ToItem it).dbc = 0 ∧
    (s5Stage1ToItem it).bExt = Multiset.replicate (attB1 it.2) 1 ∧
    (s5Stage1ToItem it).cExt = attC it.2 ∧
    (s5Stage1ToItem it).u1 = (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length := by
  have hops : ∀ L : List (ℕ × ℕ),
      (s5OpsValid true (L.map (fun p => S5Op.partC p.1 p.2)) ↔ attValid L) ∧
      s5OpsDF (L.map (fun p => S5Op.partC p.1 p.2)) = attDF L ∧
      s5OpsDS (L.map (fun p => S5Op.partC p.1 p.2)) = attS L ∧
      s5OpsDBW (L.map (fun p => S5Op.partC p.1 p.2)) = attB L ∧
      s5OpsDBC (L.map (fun p => S5Op.partC p.1 p.2)) = 0 ∧
      s5OpsBExt (L.map (fun p => S5Op.partC p.1 p.2)) = Multiset.replicate (attB1 L) 1 ∧
      s5OpsCExt (L.map (fun p => S5Op.partC p.1 p.2)) = attC L ∧
      ((L.map (fun p => S5Op.partC p.1 p.2)).filter (fun op => decide (s5OpDF op = 1))).length =
        (L.filter (fun p => decide (p.1 - p.2 = 1))).length := by
    intro L; induction L with
    | nil => simp [s5OpsValid, attValid, s5OpsDF, attDF, s5OpsDS, attS, s5OpsDBW, attB,
        s5OpsDBC, s5OpsBExt, attB1, s5OpsCExt, attC]
    | cons a r ih =>
      rcases ih with ⟨hval, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, s5OpsValid, S5Op.isW, s5OpValid, true_and, hval, attValid,
          List.mem_cons, forall_eq_or_imp]
      · simp only [List.map_cons, s5OpsDF, s5OpDF, hdf, attDF, List.sum_cons]
      · simp only [List.map_cons, s5OpsDS, s5OpDS, hds, attS, List.sum_cons]
      · simp only [List.map_cons, s5OpsDBW, s5OpDBW, hdbw, attB, List.sum_cons]
      · simp only [List.map_cons, s5OpsDBC, s5OpDBC, hdbc, zero_add]
      · simp only [List.map_cons, s5OpsBExt, s5OpBExt, hbext, attB1, List.sum_cons, Multiset.replicate_add]
      · simp only [List.map_cons, s5OpsCExt, s5OpCExt, hcext, attC, Multiset.singleton_add]; rfl
      · simp only [List.map_cons, List.filter_cons, s5OpDF, decide_eq_true_eq]
        by_cases h : a.1 - a.2 = 1 <;> simp [h, hu1]
  rcases hops it.2 with ⟨hval, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
  refine ⟨rfl, by simp [s5Stage1ToItem], ?_, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
  simp only [S5Item.valid, s5Stage1ToItem, hval]


private lemma s5Stage1ToItems_agg (L : List (ℕ × List (ℕ × ℕ))) :
    (L.map s5Stage1ToItem).length = L.length ∧
    ((L.map s5Stage1ToItem).map S5Item.deg) = L.map Prod.fst ∧
    s5ItemsDF (L.map s5Stage1ToItem) = (L.map (fun it => attDF it.2)).sum ∧
    s5ItemsDS (L.map s5Stage1ToItem) = (L.map (fun it => attS it.2)).sum ∧
    s5ItemsU1 (L.map s5Stage1ToItem) = (L.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ∧
    s5ItemsWMs (L.map s5Stage1ToItem) = (L.map (fun it => it.1 + attB it.2) : Multiset ℕ) ∧
    s5ItemsBExt (L.map s5Stage1ToItem) = Multiset.replicate ((L.map (fun it => attB1 it.2)).sum) 1 ∧
    s5ItemsCExt (L.map s5Stage1ToItem) = (L.map (fun it => attC it.2)).sum := by
  induction L with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsU1, s5ItemsWMs, s5ItemsBExt, s5ItemsCExt]
  | cons a r ih =>
    rcases ih with ⟨hlen, hdeg, hdf, hds, hu1, hwms, hbext, hcext⟩
    rcases s5Stage1ToItem_props a with ⟨ha_deg, _, _, ha_df, ha_ds, ha_dbw, _, ha_bext, ha_cext, ha_u1⟩
    refine ⟨by simp [hlen], by simp [ha_deg, hdeg], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, s5ItemsDF, List.sum_cons, ha_df]; dsimp only [s5ItemsDF] at hdf; rw [hdf]
    · simp only [List.map_cons, s5ItemsDS, List.sum_cons, ha_ds]; dsimp only [s5ItemsDS] at hds; rw [hds]
    · simp only [List.map_cons, s5ItemsU1, List.sum_cons, ha_u1]; dsimp only [s5ItemsU1] at hu1; rw [hu1]
    · simp only [List.map_cons, s5ItemsWMs, ha_deg, ha_dbw, ← Multiset.cons_coe]; dsimp only [s5ItemsWMs] at hwms; rw [hwms]
    · simp only [List.map_cons, s5ItemsBExt, List.sum_cons, ha_bext, Multiset.replicate_add]; dsimp only [s5ItemsBExt] at hbext; rw [hbext]
    · simp only [List.map_cons, s5ItemsCExt, List.sum_cons, ha_cext]; dsimp only [s5ItemsCExt] at hcext; rw [hcext]

/-- Sorting a list of `S5Item`s via `s5SortItems` preserves all multiset/sum aggregates and
    guarantees `b_sorted[0].deg = b_orig[0].deg` and `b_orig[0].dF ≤ b_sorted[0].dF` when `b_orig`
    was already sorted descending by `deg`. -/

private lemma s5SortItems_agg_and_head (L : List S5Item) (hne : L ≠ [])
    (hdeg_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
    let Ls := s5SortItems L
    Ls.length = L.length ∧
    (Ls : Multiset S5Item) = (L : Multiset S5Item) ∧
    List.Pairwise s5LexItems Ls ∧
    (Ls.map S5Item.deg).sum = (L.map S5Item.deg).sum ∧
    s5ItemsDF Ls = s5ItemsDF L ∧
    s5ItemsDS Ls = s5ItemsDS L ∧
    s5ItemsU1 Ls = s5ItemsU1 L ∧
    s5ItemsWMs Ls = s5ItemsWMs L ∧
    s5ItemsCMs Ls = s5ItemsCMs L ∧
    s5ItemsBExt Ls = s5ItemsBExt L ∧
    s5ItemsCExt Ls = s5ItemsCExt L ∧
    (Ls[0]'(by rw [(s5SortItems_props L).1]; exact List.length_pos_of_ne_nil hne)).deg =
      (L.head hne).deg ∧
    (L.head hne).dF ≤
      (Ls[0]'(by rw [(s5SortItems_props L).1]; exact List.length_pos_of_ne_nil hne)).dF := by
  rcases s5SortItems_props L with ⟨hlen, hms, _⟩
  have hlex := s5SortItems_pairwise_lex L
  have hpos : 0 < (s5SortItems L).length := by rw [hlen]; exact List.length_pos_of_ne_nil hne
  have hms_sum : ∀ f : S5Item → ℕ, ((s5SortItems L).map f).sum = (L.map f).sum := fun f => by
    have := congrArg (fun m : Multiset S5Item => (m.map f).sum) hms; simpa using this
  have hms_map : ∀ f : S5Item → ℕ, ((s5SortItems L).map f : Multiset ℕ) = (L.map f : Multiset ℕ) := fun f => by
    have := congrArg (fun m : Multiset S5Item => m.map f) hms; simpa using this
  have hms_sumM : ∀ f : S5Item → Multiset ℕ, ((s5SortItems L).map f).sum = (L.map f).sum := fun f => by
    have := congrArg (fun m : Multiset S5Item => (m.map f).sum) hms; simpa using this
  have hhd_mem : L.head hne ∈ s5SortItems L :=
    Multiset.mem_coe.mp (by rw [hms]; exact Multiset.mem_coe.mpr (List.head_mem hne))
  have hs0_mem : (s5SortItems L)[0]'hpos ∈ L :=
    Multiset.mem_coe.mp (by rw [← hms]; exact Multiset.mem_coe.mpr (List.getElem_mem hpos))
  have hle1 : ((s5SortItems L)[0]'hpos).deg ≤ (L.head hne).deg := by
    rcases list_head_rel_of_pairwise hdeg_pw hne hs0_mem with heq | hrel
    · rw [heq]
    · exact hrel
  have hlex_hd : s5LexItems ((s5SortItems L)[0]'hpos) (L.head hne) ∨ (s5SortItems L)[0]'hpos = L.head hne := by
    have hhs : (s5SortItems L).head (List.ne_nil_of_length_pos hpos) = (s5SortItems L)[0]'hpos :=
      List.head_eq_getElem (List.ne_nil_of_length_pos hpos)
    rcases list_head_rel_of_pairwise hlex (List.ne_nil_of_length_pos hpos) hhd_mem with heq | hrel
    · right; rw [hhs] at heq; exact heq.symm
    · left; rw [hhs] at hrel; exact hrel
  have hhd_eq : ((s5SortItems L)[0]'hpos).deg = (L.head hne).deg ∧ (L.head hne).dF ≤ ((s5SortItems L)[0]'hpos).dF := by
    rcases hlex_hd with hrel | heq
    · dsimp only [s5LexItems] at hrel; clear * - hrel hle1; omega
    · rw [heq]; exact ⟨rfl, le_rfl⟩
  exact ⟨hlen, hms, hlex, hms_sum S5Item.deg, hms_sum S5Item.dF, hms_sum S5Item.ds,
    hms_sum s5ItemU1, hms_map (fun it => it.deg + it.dbw), hms_map (fun it => it.deg + it.dbc),
    hms_sumM S5Item.bExt, hms_sumM S5Item.cExt, hhd_eq.1, hhd_eq.2⟩


/-- Master `Origin A` dispatcher (`co = []`, arbitrary `(p, q, t)`): dispatches `OA-0`
    (`sr ≤ s5DcapAll ∨ M = 3` → `hi_regime_close` / `Dm2_finish` / `Fam1_finish`),
    `F3-B` (`Dm = 2`), and `F3-A` (`Dm ≤ 1`, converting `partC` to `attachC`). -/

private lemma s5_attach_first_loop_rich4 :
    ∀ (n : ℕ) {M c₁ Y_top c_in_sum : ℕ}
      (b_cur : List (ℕ × List (ℕ × ℕ))) (co : List ℕ) (b₁ sr m : ℕ),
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
      (∀ it ∈ b_cur, ∀ z ∈ b_cur, it.1 + Y_top ≤ z.1 → attDF it.2 ≤ attDF z.2 + 1) →
      (0 < sr → ∀ it ∈ b_cur, (4 ≤ it.1 → ∀ p ∈ it.2, p.1 - p.2 = 1) ∧
        (∀ p rest, it.2 = p :: rest → ∀ q ∈ rest, q.1 - q.2 = 1)) →
      (∀ it ∈ b_cur, it.2 ≠ [] → ∀ hne : b_cur ≠ [], (b_cur.head hne).1 ≤ it.1 + Y_top) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 = 1) →
        ∀ z ∈ b_cur, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_cur, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
        ∀ z ∈ b_cur, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_cur, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 2) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 = 1) →
        ∀ z ∈ b_cur, z.1 = 2 → z.2 ≠ [] → ∀ hne : b_cur ≠ [], (b_cur.head hne).1 = 2 + Y_top →
          attDF z.2 ≤ attDF (b_cur.head hne).2 + 1) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 = 1) → ∀ hne : b_cur ≠ [], 5 ≤ (b_cur.head hne).1 →
        3 + sr + 2 * (b_cur.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length ≤ M + b₁) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
        3 + sr + (b_cur.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ≤ M + b₁) →
      (∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 ≤ m) →
      (m = 0 ∨ ∃ it ∈ b_cur, ∃ p ∈ it.2, p.1 - p.2 = m) →
      ∃ (b_fin : List (ℕ × List (ℕ × ℕ))) (co_fin : List ℕ) (b₁_fin sr_fin m_fin : ℕ),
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
        (∀ it ∈ b_fin, ∀ z ∈ b_fin, it.1 + Y_top ≤ z.1 → attDF it.2 ≤ attDF z.2 + 1) ∧
        (0 < sr_fin → ∀ it ∈ b_fin, (4 ≤ it.1 → ∀ p ∈ it.2, p.1 - p.2 = 1) ∧
          (∀ p rest, it.2 = p :: rest → ∀ q ∈ rest, q.1 - q.2 = 1)) ∧
        (∀ it ∈ b_fin, it.2 ≠ [] → ∀ hne : b_fin ≠ [], (b_fin.head hne).1 ≤ it.1 + Y_top) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 = 1) →
          ∀ z ∈ b_fin, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_fin, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
          ∀ z ∈ b_fin, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_fin, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 2) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 = 1) →
          ∀ z ∈ b_fin, z.1 = 2 → z.2 ≠ [] → ∀ hne : b_fin ≠ [], (b_fin.head hne).1 = 2 + Y_top →
            attDF z.2 ≤ attDF (b_fin.head hne).2 + 1) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 = 1) → ∀ hne : b_fin ≠ [], 5 ≤ (b_fin.head hne).1 →
          3 + sr_fin + 2 * (b_fin.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length ≤ M + b₁_fin) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
          3 + sr_fin + (b_fin.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ≤ M + b₁_fin) ∧
        (∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 ≤ m_fin) ∧
        (m_fin = 0 ∨ ∃ it ∈ b_fin, ∃ p ∈ it.2, p.1 - p.2 = m_fin) ∧
        (1 ≤ b₁ → 1 ≤ b₁_fin) ∧
        co.foldl stage1Step4 (b_cur.map (fun r => (r.1, attDF r.2)), sr, 0, m) =
          (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length, m_fin) := by
  intro n; induction n with
  | zero =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr m hlen _ _ hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hgap htail1 hb_gap hb_d2 hb_d2_le2 hb_d2t h5_d2b hu_bud hm_le hm_ex
    have hco_nil : co = [] := List.eq_nil_of_length_eq_zero hlen
    subst hco_nil
    exact ⟨b_cur, [], b₁, sr, m, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
      hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv,
      hgap, htail1, hb_gap, hb_d2, hb_d2_le2, hb_d2t, h5_d2b, hu_bud, hm_le, hm_ex, id, rfl⟩
  | succ n ih =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr m hlen hM3 hc1 hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hgap htail1 hb_gap hb_d2 hb_d2_le2 hb_d2t h5_d2b hu_bud hm_le hm_ex
    cases co with
    | nil => simp at hlen
    | cons y co_tl =>
      by_cases hsr0 : sr = 0
      · subst hsr0
        have hfold : (y :: co_tl).foldl stage1Step4 (b_cur.map (fun r => (r.1, attDF r.2)), 0, 0, m) =
            (b_cur.map (fun r => (r.1, attDF r.2)), 0, (y :: co_tl).length, m) := by
          simp only [List.foldl_cons, stage1Step4, Nat.not_lt_zero, ite_false, ite_true]
          rw [stage1Step4_foldl_stopped co_tl _ 0 1 m (Nat.zero_lt_one)]; simp [Nat.add_comm]
        exact ⟨b_cur, y :: co_tl, b₁, 0, m, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
          hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv,
          hgap, htail1, hb_gap, hb_d2, hb_d2_le2, hb_d2t, h5_d2b, hu_bud, hm_le, hm_ex, id, hfold⟩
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
              have hfold : (y :: co_tl).foldl stage1Step4 (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0, m) =
                  (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, (y :: co_tl).length, m) := by
                simp only [List.foldl_cons, stage1Step4, Nat.not_lt_zero, ite_false, hsr0, List.map_cons]
                rw [if_pos (by simpa only [List.map_cons] using hstop_b)]
                rw [stage1Step4_foldl_stopped co_tl _ sr 1 m (Nat.zero_lt_one)]
                simp [Nat.add_comm]
              exact ⟨it0 :: it1 :: b_tl2, y :: co_tl, b₁, sr, m, hb_len, hbpw, hb_all, hb0,
                hcopw, hco_bd, hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv,
                hgap, htail1, hb_gap, hb_d2, hb_d2_le2, hb_d2t, h5_d2b, hu_bud, hm_le, hm_ex, id, hfold⟩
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
                (hinv (by simp)) (by clear * - hsr0; omega) with ⟨hit1_eq2_sr, _, hk1, hneed_b1, hlt_b1⟩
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
              have hmem_bn : ∀ z, z ∈ b_next ↔ z = it0' ∨ z ∈ it1 :: b_tl2 := fun z => by
                rw [← Multiset.mem_coe, hbn_ms, Multiset.mem_cons, Multiset.mem_coe]
              have hbn_all : ∀ it ∈ b_next, 2 ≤ it.1 ∧ attValid it.2 := fun it hit => by
                rcases (hmem_bn it).mp hit with rfl | htl
                · exact ⟨hit0'_ge2, hit0'_att⟩
                · exact hb_all it (by simp [htl])
              have hbn_head : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).1 := fun hne => by
                have hmem1 : it1 ∈ b_next := (hmem_bn it1).mpr (Or.inr (by simp))
                have hmem0 : it0' ∈ b_next := (hmem_bn it0').mpr (Or.inl rfl)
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
              rcases s5_attach_first_step_rich h0_ge4 (hb_all it1 (by simp)).1 hy_bd hk1 hksr hky hneed_b1 hbpw h0_dom hstop34 rfl
                  hbn_pw hbn_ms hgap htail1 (fun it hit hne => hb_gap it hit hne (by simp))
                  hb_d2 hb_d2_le2 (fun h1 z hz hz2 hzne h0eq => hb_d2t h1 z hz hz2 hzne (by simp) h0eq)
                  (fun h1 h5 => h5_d2b h1 (by simp) h5) hu_bud with
                ⟨hgap', htail1', hb_gap', hb_d2', hb_d2_le2', hb_d2t', h5_d2b', hu_bud'⟩
              have hm_le' : ∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 ≤ max m (y - k) := fun it hit p hp => by
                rcases (hmem_bn it).mp hit with rfl | htl
                · rcases List.mem_cons.mp hp with rfl | hpr
                  · exact le_max_right _ _
                  · exact le_trans (hm_le it0 (by simp) p hpr) (le_max_left _ _)
                · exact le_trans (hm_le it (by simp [htl]) p hp) (le_max_left _ _)
              have hm_ex' : max m (y - k) = 0 ∨ ∃ it ∈ b_next, ∃ p ∈ it.2, p.1 - p.2 = max m (y - k) := by
                rcases le_total m (y - k) with hle | hle
                · rw [max_eq_right hle]
                  exact Or.inr ⟨it0', (hmem_bn it0').mpr (Or.inl rfl), (y, k), by simp [it0'], rfl⟩
                · rw [max_eq_left hle]
                  rcases hm_ex with rfl | ⟨it, hit, p, hp, hpeq⟩
                  · exact Or.inl rfl
                  · rcases List.mem_cons.mp hit with rfl | htl
                    · exact Or.inr ⟨it0', (hmem_bn it0').mpr (Or.inl rfl), p, List.mem_cons_of_mem _ hp, hpeq⟩
                    · exact Or.inr ⟨it, (hmem_bn it).mpr (Or.inr htl), p, hp, hpeq⟩
              rcases ih b_next co_tl (b₁ - (y - 1 - k)) (sr - k) (max m (y - k)) (by simp at hlen; omega)
                hM3 hc1 (by simp at hb_len hbn_len; omega) hbn_pw hbn_all hbn_head
                (List.pairwise_cons.mp hcopw).2 hco_tl_bd hcin hsum1' hsum2' hinv'
                hsrc' hY3' hatt_inv' hdeg2_inv' hgap' htail1' hb_gap' hb_d2' hb_d2_le2' hb_d2t' h5_d2b' hu_bud' hm_le' hm_ex' with
                ⟨b_fin, co_fin, b₁_fin, sr_fin, m_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                 hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2,
                 hf_gap, hf_t1, hf_bgap, hf_bd2, hf_bd2le2, hf_bd2t, hf_5d2b, hf_ubud, hf_mle, hf_mex, hf_b1pos, hf_fold⟩
              rcases s5_attach_first_step_ms it0 (it1 :: b_tl2) y k co_tl b_next
                  (by dsimp only [it0'] at hit0'_ge2; clear * - hit0'_ge2; omega) hbn_ms with
                ⟨hms_b, hms_b1, hms_s, hms_c⟩
              have hstep_eq : stage1Step4 (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0, m) y =
                  (b_next.map (fun r => (r.1, attDF r.2)), sr - k, 0, max m (y - k)) := by
                have h_att : attDF it0'.2 = attDF it0.2 + (y - k) := by
                  simp only [it0', attDF, List.map_cons, List.sum_cons]; omega
                have hins := s5InsertDesc_map_eq_takeWhile_dropWhile it0' (it1 :: b_tl2)
                simp only [stage1Step4, Nat.not_lt_zero, ite_false, hsr0, List.map_cons]
                rw [if_neg (by simpa only [List.map_cons] using hstop_nb)]
                change (((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).takeWhile _ ++
                    (it0.1 - (k + 1), attDF it0.2 + (y - k)) :: ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).dropWhile _,
                  sr - k, 0, max m (y - k)) = (b_next.map (fun r => (r.1, attDF r.2)), sr - k, 0, max m (y - k))
                congr 1; dsimp only [b_next]; rw [hins, ← h_att]
              have hfold : (y :: co_tl).foldl stage1Step4 (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0, m) =
                  (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length, m_fin) := by
                rw [List.foldl_cons, hstep_eq]; exact hf_fold
              exact ⟨b_fin, co_fin, b₁_fin, sr_fin, m_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                hf_s1, hf_s2, hf_b.trans hms_b,
                by clear * - hf_b1 hms_b1 hneed_b1; omega,
                by clear * - hf_s hms_s hksr; omega,
                hf_c.trans hms_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2,
                hf_gap, hf_t1, hf_bgap, hf_bd2, hf_bd2le2, hf_bd2t, hf_5d2b, hf_ubud, hf_mle, hf_mex,
                fun hb1 => hf_b1pos (Nat.sub_pos_of_lt (hlt_b1 hb1)), hfold⟩


private lemma h3_h4_h3_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbl3 hblc h1b h1c hb_ge3 hc_nu3 _hge4 hbL_pw hbL_ms hcL_pw hcL_ms hcond
  have _ := ha; have _ := hs1
  dsimp only at hcond
  set st := (cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)
  set dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
  change st.2.2.1 = 0 ∧ (st.2.1 ≤ dcap ∨ bL.length = 3) ∧ bL.length + 1 ≤ t ∧ bL.length ≤ p + q - 2 ∧ 3 ≤ st.2.2.2 at hcond
  rcases hcond with ⟨hrem0, _hterm_st, hMt1, hMpq, hm3_st⟩
  rcases s5_desc_branch_facts hb hbL_ms with ⟨hbL_len, hbL_ge2, hb_split, hbL_sum, hb_card⟩
  rcases s5_desc_branch_facts hc hcL_ms with ⟨hcL_len, hcL_ge2, hc_split, hcL_sum, hc_card⟩
  set M := bL.length
  set b₁ := b.count 1
  set c₁ := c.count 1
  have hM3 : 3 ≤ M := hbl3
  have hb1 : 1 ≤ b₁ := Multiset.count_pos.mpr h1b
  have hc1 : 1 ≤ c₁ := Multiset.count_pos.mpr h1c
  have ha_card : a.card = s + 3 := by rw [ha_eq]; simp
  let c_in_nat := cL.take M
  let co_init := cL.drop M
  have hc_sp_list : c_in_nat ++ co_init = cL := List.take_append_drop M cL
  have hc_in_len : c_in_nat.length = M := by simp [c_in_nat, hblc]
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
    clear * - heuler ha_card hb_card hc_card hc_len_sp hbL_sum hbL_len hcL_len; omega
  have hsum2_init : bL.sum + b₁ = c_in_nat.sum + co_init.sum + c₁ := by
    clear * - hbL_sum hcL_sum hc_sum_sp; omega
  have hsum_f_init : p + q + t = (2 * M + 1) + b₁ + c₁ + co_init.length := by
    clear * - heuler ha_card hb_card hc_card hc_len_sp hdA hbL_len hcL_len; omega
  have hsrb_init : s + 3 ≤ M + b₁ := by clear * - hab ha_card hb_card hbL_len; omega
  have hsrc_init : s + 3 ≤ M + co_init.length + c₁ := by clear * - hac ha_card hc_card hc_len_sp hcL_len; omega
  have hbL0_ge3 : 3 ≤ bL[0]'(by clear * - hM3; exact Nat.lt_of_lt_of_le (by omega) hM3) := by
    rcases hb_ge3 with ⟨x, hx, hx3⟩
    have hx_in : x ∈ bL := Multiset.mem_coe.mp (by rw [hbL_ms]; exact Multiset.mem_filter.mpr ⟨hx, by clear * - hx3; omega⟩)
    rcases List.getElem_of_mem hx_in with ⟨i, hi, rfl⟩
    cases i with | zero => exact hx3 | succ m =>
      exact le_trans hx3 (list_pairwise_ge_getElem hbL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
  have hc_in0_ge3 : 3 ≤ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) := by
    have h0 : c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) = cL[0]'(by clear * - hM3 hblc; omega) := by simp [c_in_nat]
    rw [h0]
    rcases hc_nu3 with ⟨y, hy, hy4⟩ | h3
    · have hy_in : y ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨hy, by clear * - hy4; omega⟩)
      rcases List.getElem_of_mem hy_in with ⟨i, hi, rfl⟩
      cases i with | zero => omega | succ m =>
        exact le_trans (by omega) (list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
    · have h3m : 3 ∈ c := Multiset.count_pos.mp (by clear * - h3; omega)
      have h3in : 3 ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨h3m, by omega⟩)
      rcases List.getElem_of_mem h3in with ⟨i, hi, heq⟩
      cases i with
      | zero => rw [heq]
      | succ m => rw [← heq]; exact list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  let b_s1_init : List (ℕ × List (ℕ × ℕ)) := bL.map (fun x => (x, []))
  have hbs1_len : b_s1_init.length = M := by simp [b_s1_init, M]
  have hbs1_pw : List.Pairwise s5LexStage1 b_s1_init := by
    dsimp only [b_s1_init]; rw [List.pairwise_map]
    exact hbL_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, attDF]; omega)
  have hbs1_map1 : b_s1_init.map Prod.fst = bL := by simp [b_s1_init, Function.comp_def]
  have hbs1_zero_att : ∀ it ∈ b_s1_init, it.2 = [] := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, _, rfl⟩; rfl
  rcases s5_attach_first_loop_rich4 co_init.length (M := M) (c₁ := c₁) (Y_top := Y_top) (c_in_sum := c_in_nat.sum)
      b_s1_init co_init b₁ s 0 rfl hM3 hc1 hbs1_len hbs1_pw
      (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact ⟨hbL_ge2 x hx, fun _ hp => by simp at hp⟩)
      (fun hne => by rw [List.head_eq_getElem hne]; simp only [b_s1_init, List.getElem_map]; exact hbL0_ge3)
      hco_pw hco_bd hcin_lb (by rw [hbs1_map1]; exact hsum1_init) (by rw [hbs1_map1]; exact hsum2_init)
      (fun _ => Or.inr hsrb_init) hsrc_init (fun _ => hsrb_init)
      (fun it hit p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp)
      (fun it hit _ => Or.inl (by simp [hbs1_zero_att it hit, attDF]))
      (fun it hit _ _ _ => by simp [hbs1_zero_att it hit, attDF])
      (fun _ it hit => ⟨fun _ p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp,
        fun _ _ hc => by rw [hbs1_zero_att it hit] at hc; simp at hc⟩)
      (fun it hit hne => absurd (hbs1_zero_att it hit) hne)
      (fun _ z hz _ => Or.inl (by simp [hbs1_zero_att z hz, attDF]))
      (fun _ z hz _ => Or.inl (by simp [hbs1_zero_att z hz, attDF]))
      (fun _ z hz _ hne => absurd (hbs1_zero_att z hz) hne)
      (fun _ _ _ => by
        have hf0 : (b_s1_init.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp [hbs1_zero_att z hz]
        rw [hf0]; clear * - hsrb_init; omega)
      (fun _ => by
        have hz : (b_s1_init.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum = 0 :=
          List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit])
        rw [hz]; clear * - hsrb_init; omega)
      (fun it hit p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp)
      (Or.inl rfl) with
    ⟨b_fin_raw, co1, b₁_fin, sr1, m_fin, hf_len, hf_pw, hf_all, hf_hd, _, _,
     hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, _, hf_att, hf_d2,
     hf_gap, hf_t1, _, _, _, _, _, _, _, hf_mex, hf_b1pos, hf_fold⟩
  have hmap_init : b_s1_init.map (fun r => (r.1, attDF r.2)) = bL.map (·, 0) := by
    simp [b_s1_init, attDF]
  have hst_eq : st = (b_fin_raw.map (fun r => (r.1, attDF r.2)), sr1, co1.length, m_fin) := by
    dsimp only [st]; change co_init.foldl stage1Step4 (bL.map (·, 0), s, 0, 0) = _
    rw [← hmap_init]; exact hf_fold
  have hco1_nil : co1 = [] := by
    have hlen0 : co1.length = 0 := (congrArg (fun x => x.2.2.1) hst_eq).symm.trans hrem0
    exact List.eq_nil_of_length_eq_zero hlen0
  have hm_ge3 : 3 ≤ m_fin := by
    have hmeq : st.2.2.2 = m_fin := congrArg (fun x => x.2.2.2) hst_eq
    omega
  subst hco1_nil
  simp only [List.length_nil, List.sum_nil, add_zero, Multiset.coe_nil, zero_add] at hf_s1 hf_s2 hf_c hf_src
  have hb1_fin : 1 ≤ b₁_fin := hf_b1pos hb1
  let c_in : List S5Item := c_in_nat.map (fun x => ⟨x, []⟩)
  let b1_unsort : List S5Item := b_fin_raw.map s5Stage1ToItem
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
  have hcin_geY : ∀ it ∈ c_in, Y_top ≤ it.deg := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact hc_in_geY x hx
  have hcin_bext0 : s5ItemsBExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.bExt, (hcin_all it hit).2, s5OpsBExt])
  have hcin_cext0 : s5ItemsCExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.cExt, (hcin_all it hit).2, s5OpsCExt])
  have hcin_cms : s5ItemsCMs c_in = (c_in_nat : Multiset ℕ) := by
    dsimp only [s5ItemsCMs, c_in]; rw [List.map_map]; congr 1
    apply List.ext_getElem (by simp); intro i hi _; simp [S5Item.dbc, s5OpsDBC]
  have hbf_raw_ne : b_fin_raw ≠ [] := by intro h; rw [h] at hf_len; simp at hf_len; omega
  have hb1u_ne : b1_unsort ≠ [] := by simp [b1_unsort, hbf_raw_ne]
  have hb1u_deg_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b1_unsort := by
    dsimp only [b1_unsort]; rw [List.pairwise_map]
    exact hf_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, s5Stage1ToItem] at h ⊢; omega)
  rcases s5Stage1ToItems_agg b_fin_raw with ⟨hb1u_len, hb1u_deg, hb1u_df, hb1u_ds, _, hb1u_wms, hb1u_bext, hb1u_cext⟩
  rcases s5SortItems_agg_and_head b1_unsort hb1u_ne hb1u_deg_pw with
    ⟨hb1_len_u, hb1_ms_u, hb1_lex, hb1_dsum, hb1_df, hb1_ds, _, hb1_wms, _, hb1_bext, hb1_cext, hb1_hd_deg, _⟩
  have hb1_len : b1.length = M := by dsimp only [b1]; rw [hb1_len_u, hb1u_len, hf_len]
  have hb1_mem : ∀ it, it ∈ b1 ↔ ∃ raw ∈ b_fin_raw, it = s5Stage1ToItem raw := fun it => by
    dsimp only [b1]; rw [← Multiset.mem_coe, hb1_ms_u, Multiset.mem_coe]
    simp only [b1_unsort, List.mem_map, eq_comm]
  have hb1_all : ∀ it ∈ b1, it.valid true := fun it hit => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩; exact (s5Stage1ToItem_props r).2.2.1.mpr (hf_all r hr)
  have hb1_hd_deg_raw : (b1[0]'(by clear * - hM3 hb1_len; omega)).deg = (b_fin_raw.head hbf_raw_ne).1 := by
    have h1 : (b1_unsort.head hb1u_ne) = s5Stage1ToItem (b_fin_raw.head hbf_raw_ne) := by simp only [b1_unsort, List.head_map]
    simpa [b1, h1, (s5Stage1ToItem_props _).1] using hb1_hd_deg
  have hb1_0 : 3 ≤ (b1[0]'(by clear * - hM3 hb1_len; omega)).deg := by
    rw [hb1_hd_deg_raw]; exact hf_hd hbf_raw_ne
  have hinit_b : (b_s1_init.map (fun it => it.1 + attB it.2) : Multiset ℕ) = (bL : Multiset ℕ) := by
    dsimp only [b_s1_init]; rw [List.map_map]; congr 1
    apply List.ext_getElem (by simp); intro i hi _; simp [attB]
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
  have hc_ms_back : s5ItemsCMs c_in + s5ItemsCExt b1 + s5ItemsCExt c_in + Multiset.replicate c₁ 1 = c := by
    rw [hcin_cms, hb1_cext, hb1u_cext, hcin_cext0, add_zero, hc_split, ← hc_sp_list, ← Multiset.coe_add]
    have hco_eq : (b_fin_raw.map (fun it => attC it.2)).sum = (co_init : Multiset ℕ) := by
      rw [hinit_c, add_zero] at hf_c; exact hf_c
    rw [add_assoc (c_in_nat : Multiset ℕ), hco_eq, ← add_assoc]
  have hsum1_1 : (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + c₁ := by rw [hb1_dsum, hb1u_deg]; exact hf_s1
  have hsum2_1 : (b1.map S5Item.deg).sum + b₁_fin = (c_in.map S5Item.deg).sum + c₁ := by
    rw [hb1_dsum, hb1u_deg, hcin_deg]; exact hf_s2
  have hdf_b1_eq : s5ItemsDF b1 + b₁_fin = b₁ + co_init.length := by
    have haux_df : ∀ L : List (ℕ × ℕ), attValid L → attDF L = attB1 L + L.length := fun L hL => by
      induction L with | nil => simp [attDF, attB1] | cons p r ihr =>
        have hp := hL p (by simp); have hr := ihr (fun q hq => hL q (by simp [hq]))
        simp only [attDF, attB1, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
        clear * - hp hr; omega
    have hsum_df : (b_fin_raw.map (fun it => attDF it.2)).sum =
        (b_fin_raw.map (fun it => attB1 it.2)).sum + (b_fin_raw.map (fun it => it.2.length)).sum := by
      have h1 : ∀ it ∈ b_fin_raw, attDF it.2 = attB1 it.2 + it.2.length := fun it hit => haux_df it.2 (hf_all it hit).2
      clear * - h1; induction b_fin_raw with | nil => simp | cons a r ih =>
        have ha := h1 a (by simp); have hr := ih (fun x hx => h1 x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons]; clear * - ha hr; omega
    have hcard_c : (b_fin_raw.map (fun it => it.2.length)).sum = co_init.length := by
      have h1 := congrArg Multiset.card hf_c
      rw [hinit_c, add_zero, Multiset.coe_card] at h1
      have h2 : ((b_fin_raw.map (fun it => attC it.2)).sum).card = (b_fin_raw.map (fun it => it.2.length)).sum := by
        clear * - ; induction b_fin_raw with | nil => simp | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih]; simp [attC]
      rw [h2] at h1; exact h1
    rw [hb1_df, hb1u_df, hsum_df]
    rw [hinit_b1, add_zero] at hf_b1; clear * - hf_b1 hcard_c; omega
  have hsum_f_1 : p + q + t = (2 * M + 1) + s5ItemsDF b1 + b₁_fin + c₁ := by
    clear * - hsum_f_init hdf_b1_eq; omega
  have hd_1 : d = p + q + t + sr1 + s5ItemsDS b1 := by clear * - hdA hsr_ds_eq; omega
  have hpartC : ∀ it ∈ b1, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧ y ≤ Y_top ∧
      (k = y - 1 ∨ sr1 = 0 ∨ ((∀ z ∈ b1, z.deg ≤ k + 3) ∧ (∃ z ∈ b1, z.deg ≤ 3))) := fun it hit op hop => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hop with ⟨p, hp, rfl⟩
    have hv := (hf_all r hr).2 p hp; rcases hf_att r hr p hp with ⟨hpY, hc'⟩
    refine ⟨p.1, p.2, rfl, hv.1, hv.2, hpY, ?_⟩
    rcases hc' with h1 | h2 | ⟨hdom, ⟨z, hz, hz3⟩⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨fun w hw => by rcases (hb1_mem w).mp hw with ⟨rw', hrw', rfl⟩; exact hdom rw' hrw',
        ⟨s5Stage1ToItem z, (hb1_mem _).mpr ⟨z, hz, rfl⟩, hz3⟩⟩)
  rcases hf_mex with hm0 | ⟨r_big, hr_big, p_big, hp_big, hpb_eq⟩
  · exfalso; clear * - hm0 hm_ge3; omega
  have hDm3 : ∃ it ∈ b1, ∃ op ∈ it.ops, 3 ≤ s5OpDF op :=
    ⟨s5Stage1ToItem r_big, (hb1_mem _).mpr ⟨r_big, hr_big, rfl⟩, S5Op.partC p_big.1 p_big.2,
      List.mem_map_of_mem hp_big, by simp only [s5OpDF]; omega⟩
  rcases hDm3 with ⟨it_big, hit_big, op_big, hop_big, hbig3⟩
  rcases hpartC it_big hit_big op_big hop_big with ⟨yb, kb, rfl, hkb1, hkby, hybY, hcase⟩
  have hY4 : 4 ≤ Y_top := by simp only [s5OpDF] at hbig3; clear * - hbig3 hkb1 hybY; omega
  have hfam1 : sr1 = 0 ∨ ∀ it ∈ b1, it.deg ≤ Y_top := by
    rcases hcase with hk_eq | hsr0 | ⟨hdom, _⟩
    · exfalso; simp only [s5OpDF] at hbig3; clear * - hbig3 hk_eq hkb1; omega
    · exact Or.inl hsr0
    · right; intro it hit; have := hdom it hit
      simp only [s5OpDF] at hbig3; clear * - this hbig3 hybY; omega
  have hsrb : sr1 + 3 ≤ M + b₁_fin := by
    rcases hf_inv hbf_raw_ne with hleY | hok
    · have hpt : ∀ i (hi : i < M), (b1[i]'(hb1_len.symm ▸ hi)).deg ≤ (c_in[i]'(hcin_len.symm ▸ hi)).deg := fun i hi => by
        have hbpw := hb1_lex.imp (fun {x y} h => (by dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))
        have hle0 : (b1[i]'(hb1_len.symm ▸ hi)).deg ≤ (b1[0]'(by clear * - hM3 hb1_len; omega)).deg := by
          cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (hb1_len.symm ▸ hi)
        exact le_trans hle0 (le_trans (hb1_hd_deg_raw.symm ▸ hleY) (hcin_geY _ (List.getElem_mem _)))
      have hsum_le : (b1.map S5Item.deg).sum ≤ (c_in.map S5Item.deg).sum := by
        have h1 : (b1.map S5Item.deg).sum = ∑ i : Fin M, (b1[i.val]'(hb1_len.symm ▸ i.isLt)).deg := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hb1_len]); intro i hi _; simp
        have h2 : (c_in.map S5Item.deg).sum = ∑ i : Fin M, (c_in[i.val]'(hcin_len.symm ▸ i.isLt)).deg := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcin_len]); intro i hi _; simp
        rw [h1, h2]; exact Finset.sum_le_sum (fun i _ => hpt i.val i.isLt)
      clear * - hsum_le hsum2_1 hf_src; omega
    · exact hok
  have hres := s5_originA1_Fam1_finish hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1_fin hc1 hY4 b1 c_in hb1_len hcin_len
    hb1_lex hcin_lex hb1_all hb1_0 hcin_all hcin_geY hfam1 hpartC
    (fun hsr_pos it hit => by
      rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
      rcases hf_t1 hsr_pos r hr with ⟨h4, hrest⟩
      refine ⟨fun h4d op hop => by rcases List.mem_map.mp hop with ⟨p, hp, rfl⟩; exact h4 h4d p hp,
        fun op rest hcons q hq => by
          cases hro : r.2 with
          | nil => simp [s5Stage1ToItem, hro] at hcons
          | cons p pr =>
            simp only [s5Stage1ToItem, hro, List.map_cons, List.cons.injEq] at hcons
            rw [← hcons.2] at hq; rcases List.mem_map.mp hq with ⟨q', hq', rfl⟩
            exact hrest p pr hro q' hq'⟩)
    (fun it hit z hz hle => by
      rcases (hb1_mem it).mp hit with ⟨ri, hri, rfl⟩; rcases (hb1_mem z).mp hz with ⟨rz, hrz, rfl⟩
      rw [(s5Stage1ToItem_props ri).2.2.2.1, (s5Stage1ToItem_props rz).2.2.2.1]
      exact hf_gap ri hri rz hrz hle)
    (fun it hit op hop => by
      rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩; rcases List.mem_map.mp hop with ⟨p, hp, rfl⟩
      exact s5_attach_first_op_size hM3 hc1 hf_len hf_all hcin_lb (by simpa using hf_s1) (by simpa using hf_s2) hf_att r hr p hp)
    (fun it hit h2 => by
      rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
      rw [(s5Stage1ToItem_props r).2.2.2.1, hb1_df, hb1u_df]
      rcases hf_d2 r hr h2 with h0 | ⟨p, hp, hle⟩
      · exact Or.inl h0
      · exact Or.inr ⟨S5Op.partC p.1 p.2, List.mem_map_of_mem hp, hle⟩)
    ⟨it_big, hit_big, S5Op.partC yb kb, hop_big, hbig3⟩
    hsum1_1 hsum2_1 hsum_f_1 hf_src hsrb hd_1
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, by rw [hy, hb_ms_back], by rw [hz, hc_ms_back], hxyz, htr⟩
  rw [hx, hsr_ds_eq, ha_eq, Multiset.cons_swap t p, Multiset.cons_swap t q]

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3.h3_h4_h3_main
