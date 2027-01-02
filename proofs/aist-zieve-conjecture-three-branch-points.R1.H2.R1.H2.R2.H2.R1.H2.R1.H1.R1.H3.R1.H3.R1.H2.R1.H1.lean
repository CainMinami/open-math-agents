import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Higher-genus h = 1 Zieve conjecture (H3.R1.H2.R1.H1: both spread-1, Regime 1)
-- Credit: @pokemonlover1234
--
-- Proves H1 (max(sB, sC) >= 2 and min(sB, sC) >= 1) via spread-1 gap-controlled discrete IVT and M1/M2 multi-tree edge gluing.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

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

private lemma ext0_inv {m : ℕ} (p : Perm (Fin m)) : (ext0 p)⁻¹ = ext0 p⁻¹ := rfl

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
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; clear * - h1 h2; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by clear * - hb2 hc2; omega
  have hf1 : 1 ≤ f := by clear * - hle; omega
  have hd_eq : d = u + f - 2 := by clear * - hle; omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by clear * - hgt; omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by clear * - hmul h3 hd_eq hu4 hf1; omega
  zify at hu4 hf1 hbound2
  nlinarith only [hu4, hf1, hbound2]

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma dvd_le_of_pos {g x : ℕ} (hx : 0 < x) (hdvd : g ∣ x) : g ≤ x :=
  Nat.le_of_dvd hx hdvd

private lemma multiset_sub_replicate {m : Multiset ℕ} {v k : ℕ} (hk : k ≤ m.count v) :
    ∃ r : Multiset ℕ, m = Multiset.replicate k v + r := by
  induction k generalizing m with
  | zero => exact ⟨m, by simp⟩
  | succ k ih =>
    have hvm : v ∈ m := Multiset.count_pos.mp (by omega)
    have hk' : k ≤ (m.erase v).count v := by
      rw [Multiset.count_erase_self]; omega
    rcases ih hk' with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Multiset.replicate_succ, Multiset.cons_add, ← hr, Multiset.cons_erase hvm]

private lemma multiset_gcd_eq_one_of_mem_two_odd {m : Multiset ℕ}
    (h2 : 2 ∈ m) {u : ℕ} (hu : u ∈ m) (hodd : Odd u) : m.gcd = 1 := by
  have hd2 : m.gcd ∣ 2 := Multiset.gcd_dvd h2
  have hdu : m.gcd ∣ u := Multiset.gcd_dvd hu
  have hle2 : m.gcd ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hne0 : m.gcd ≠ 0 := by
    intro h0; rw [h0] at hd2; exact absurd (zero_dvd_iff.mp hd2) (by decide)
  have hne2 : m.gcd ≠ 2 := by
    intro h2eq; rw [h2eq] at hdu
    rcases hodd with ⟨t, rfl⟩
    rcases hdu with ⟨r, hr⟩
    omega
  omega

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3}`. -/
private lemma multiset_card_sum_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m.card = m.count 1 + m.count 2 + m.count 3 ∧
    m.sum = m.count 1 + 2 * m.count 2 + 3 * m.count 3 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxpos : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 3 := hle3 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle3 y (Multiset.mem_cons_of_mem hy))
    have hx123 : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx123 with rfl | rfl | rfl <;>
      simp <;> omega

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2}`. -/
private lemma multiset_card_sum_12 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle2 : ∀ x ∈ m, x ≤ 2) :
    m.card = m.count 1 + m.count 2 ∧
    m.sum = m.count 1 + 2 * m.count 2 := by
  have ⟨hc, hs⟩ := multiset_card_sum_123 hpos (fun x hx => le_trans (hle2 x hx) (by omega))
  have hc3 : m.count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hle2 3 h; omega)
  omega

/-- Cardinality and sum decomposition for a multiset supported on `{2, 3, 4}`. -/
private lemma multiset_card_sum_234 {m : Multiset ℕ}
    (hge2 : ∀ x ∈ m, 2 ≤ x) (hle4 : ∀ x ∈ m, x ≤ 4) :
    m.card = m.count 2 + m.count 3 + m.count 4 ∧
    m.sum = 2 * m.count 2 + 3 * m.count 3 + 4 * m.count 4 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxge : 2 ≤ x := hge2 x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 4 := hle4 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hge2 y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle4 y (Multiset.mem_cons_of_mem hy))
    have hx234 : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx234 with rfl | rfl | rfl <;>
      simp <;> omega

/-- Helper: split `Multiset.replicate n x` into cardinality `k` and `n - k` when `k ≤ n`. -/
private lemma replicate_split_card (n k x : ℕ) (hk : k ≤ n) :
    Multiset.replicate n x = Multiset.replicate k x + Multiset.replicate (n - k) x := by
  rw [← Multiset.replicate_add, Nat.add_sub_of_le hk]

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

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; exact hg.imp id Or.inl)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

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

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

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

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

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
    simp only [oL]; congr 1; apply Finset.ext; intro v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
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
      dsimp only [x']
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

private def inflateXp {d g : ℕ} (hg : 1 ≤ g) (x : Perm (Fin d)) : Perm (Fin d × Fin g) :=
  let z0 : Fin g := ⟨0, by omega⟩
  { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
    invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
    left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
    right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }

private def inflateYp {d g : ℕ} (hg : 2 ≤ g) (y : Perm (Fin d)) : Perm (Fin d × Fin g) :=
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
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

private def inflateZp {d g : ℕ} (hg : 2 ≤ g) (z : Perm (Fin d)) : Perm (Fin d × Fin g) :=
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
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

private lemma inflate_yz_props {d g : ℕ} (hg2 : 2 ≤ g) (y z : Perm (Fin d)) :
    let z0 : Fin g := ⟨0, by clear * - hg2; omega⟩
    let Yp := inflateYp hg2 y
    let Zp := inflateZp hg2 z
    (∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩)) ∧
    (∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0)) ∧
    (∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0)) ∧
    (∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2) ∧
    (∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2) := by
  intro z0 Yp Zp
  let glast : Fin g := ⟨g - 1, by clear * - hg2; omega⟩
  have hnot0 : ¬ (0 < z0.val) := Nat.not_lt_zero 0
  have hg : 1 ≤ g := by clear * - hg2; omega
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by clear * - hj; omega)]
      simp only [Yp, inflateYp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by clear * - hg2; omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by clear * - hg2; omega
    simp only [Yp, inflateYp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]; rfl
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
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by clear * - hg2; omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by clear * - hj; omega)]
      have hpos : 0 < g - 1 - j := by clear * - hj; omega
      simp only [Zp, inflateZp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); clear * -; omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, inflateZp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]; rfl
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by clear * - hg2; omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; clear * -; omega))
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
      have h := hZp_pow_down e (g - 1 - k.val) (by clear * - hg2; omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by clear * - hg2; omega⟩ : Fin g) = k :=
        Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; have := k.isLt; clear * - this hg2; omega)
      simpa [heq] using h⟩
  refine ⟨hYp_pow, hYp_g, hZp_g, ?_, ?_⟩
  · intro e1 e2 k1 k2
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
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by clear * - hr0 hrg; omega)] at hm
      exact ⟨q, congrArg Prod.fst hm⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  · intro e1 e2 k1 k2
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
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by clear * - hr0 hr_zero; omega
        have hr_lt : r.toNat - 1 < g := by clear * - hr0 hrg; omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, inflateZp, z0]; rfl
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp only [z0] at h2; clear * - h2 hr0 hrg hr_zero hg2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩

private lemma inflate_map_fct {d g : ℕ} (hg2 : 2 ≤ g)
    (φ : Fin d × Fin g ≃ Fin (d * g))
    (Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)))
    (hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), oL (Φ P) (φ u) = oL P u)
    (P : Perm (Fin d × Fin g)) (p : Perm (Fin d))
    (hoL_P : ∀ e k, oL P (e, k) = g * oL p e) :
    fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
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

private lemma inflate_fx_eq {d g : ℕ} {b c : Multiset ℕ} (hg : 1 ≤ g)
    (φ : Fin d × Fin g ≃ Fin (d * g))
    (Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)))
    (hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), oL (Φ P) (φ u) = oL P u)
    (x : Perm (Fin d)) (Xp : Perm (Fin d × Fin g))
    (hfx : fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1)
    (hoL_X0 : ∀ e : Fin d, oL Xp (e, ⟨0, by omega⟩) = oL x e)
    (hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ ⟨0, by omega⟩ → oL Xp (e, k) = 1) :
    fullCycleType (Φ Xp) = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
  classical
  let z0 : Fin g := ⟨0, by omega⟩
  have hX_add : fullCycleType (Φ Xp) = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ Xp)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
        simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
        exact Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ Xp) u = m)).card =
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
        · subst hk; simp [z0, hoL_X0]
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
        · subst hk; simp [z0, hoL_X0]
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

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp := inflateXp hg x
  let Yp := inflateYp hg2 y
  let Zp := inflateZp hg2 z
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, inflateZp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, inflateXp, z0, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, inflateZp, hk, glast]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp, inflateXp, z0]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have ⟨hYp_pow, hYp_g, hZp_g, hYp_sc_iff, hZp_sc_iff⟩ :
      (∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩)) ∧
      (∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0)) ∧
      (∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0)) ∧
      (∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2) ∧
      (∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2) :=
    inflate_yz_props hg2 y z
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp, inflateXp, z0]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp, inflateXp, z0]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, inflateXp, z0, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp; let Y := Φ Yp; let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1; rw [← map_mul, ← map_mul, hXYZ, map_one]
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
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by change (Φ Yp ^ g) (φ (e, z0)) = _; rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by change (Φ Zp ^ g) (φ (e, z0)) = _; rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩; rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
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
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := fun P u v =>
    ⟨fun ⟨n, hn⟩ => ⟨n, φ.injective (by rwa [← map_zpow, hΦ_apply] at hn)⟩,
     fun ⟨n, hn⟩ => ⟨n, by rw [← map_zpow, hΦ_apply, hn]⟩⟩
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), oL (Φ P) (φ u) = oL P u := by
    intro P u; simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ (fun _ _ _ _ h => φ.symm.injective h) ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢; exact (hsc_congr P u (φ.symm a)).mp (by simpa using ha)
    · intro v hv; exact ⟨φ v, by rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv, φ.symm_apply_apply v⟩
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := fun e k => by
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp only [Finset.mem_product, Finset.mem_univ, and_true, mem_orbSet]; exact hYp_sc_iff e e' k k'
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := fun e k => by
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp only [Finset.mem_product, Finset.mem_univ, and_true, mem_orbSet]; exact hZp_sc_iff e e' k k'
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e; simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq; rw [mem_orbSet, hXp_sc0] at h1 h2; exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact inflate_fx_eq hg φ Φ hoL_congr x Xp hfx hoL_X0 hoL_Xk
  · rw [← hfy]; exact inflate_map_fct hg2 φ Φ hoL_congr Yp y hoL_Y
  · rw [← hfz]; exact inflate_map_fct hg2 φ Φ hoL_congr Zp z hoL_Z
  · intro u; rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩; rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]; congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u; rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩; rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]; congr 1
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
    dsimp only [b_rest]; clear * - this; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by clear * - hb3; omega) (by clear * - hc3; omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · clear * - hxb_lt; omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt
      have hg1_1 : g1 = 1 := by clear * - hg1_pos hlt; omega
      rw [hg1_1, one_mul] at h1; clear * - h1 hxb_gap hb3 hc3 hle; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this
      simp only [Multiset.card_zero, Nat.pred_eq_sub_one] at this; clear * - this hc3; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by clear * - hxb_lt; omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; clear * - this hg1_ge2; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      clear * - hle2 hne2; omega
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
            · clear * - hxb_lt2; omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt
        have hg2_1 : g2 = 1 := by clear * - hg2_pos hlt; omega
        rw [hg2_1, one_mul] at h2; clear * - h2 hxb_gap hb3 hc3 hle; omega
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
          have : xb = yc - (yc - xb) := by clear * - hxb_lt; omega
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
        simp only [Nat.pred_eq_sub_one]; clear * - hc3; omega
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
        dsimp only [c_rem]; clear * - h1' h2' hyc_pos hxb_lt hxb_lt2; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; clear * - hcr_ge hcr_sum_le; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; clear * - hb3 hc3; omega
        clear * - hA hB hC; omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; clear * - this hg1_ge2; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by clear * - hg1_ge2 hg2_ge2; omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by clear * - hle' hne_g hg1_ge2; omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by clear * - hle' hg2_ge2; omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; clear * - h1; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; clear * - h2; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        clear * - hL hL' hR' hsum_ineq hmn_lt; omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      clear * - hcontra3 hb3 hc3; omega

private lemma universal_multiTree_star_left {n d : ℕ} {c : Multiset ℕ}
    (hn : ({d} : Multiset ℕ).card + c.card = n) (hc0 : c ≠ 0)
    (hbpos : ∀ x ∈ ({d} : Multiset ℕ), 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hcsum : c.sum = d) (hgcd : (({d} : Multiset ℕ) + c).gcd = 1)
    (ih : ∀ m < n, ∀ {d : ℕ} {b c : Multiset ℕ},
      b.card + c.card = m → b ≠ 0 → c ≠ 0 →
      (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) → b.sum = d → c.sum = d →
      (b + c).gcd * (b.card + c.card - 1) ≤ d → HasMultiTree d b c) :
    HasMultiTree d {d} c := by
  have hn1 : 1 + c.card = n := by simpa using hn
  have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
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

private lemma universal_multiTree_card2_alt {n d b1 b2 cmax x : ℕ} {c' : Multiset ℕ}
    (hc'2 : 2 ≤ c'.card) (hn'' : 2 + c'.card = n) (hle' : ({b1, b2} : Multiset ℕ).card + c'.card - 1 ≤ d)
    (hb1_pos : 0 < b1) (hb12_sum : b1 + b2 = d)
    (hc'pos : ∀ z ∈ c', 0 < z) (hc'sum : c'.sum = d) (hgcd' : (({b1, b2} : Multiset ℕ) + c').gcd = 1)
    (hcmax_ge : ∀ z ∈ c', z ≤ cmax) (hlt_max : ¬ b1 < cmax)
    (hx_in : x ∈ c') (hx_le : ∀ z ∈ c', x ≤ z) (hx_lt_b2 : x < b2)
    (hx_le_gap : x ≤ d + 2 - (2 + c'.card))
    (hgd1 : ¬ (({b1, b2 - x} : Multiset ℕ) + c'.erase x).gcd * (2 + (c'.erase x).card - 1) ≤ d - x)
    (ih : ∀ m < n, ∀ {d : ℕ} {b c : Multiset ℕ},
      b.card + c.card = m → b ≠ 0 → c ≠ 0 →
      (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) → b.sum = d → c.sum = d →
      (b + c).gcd * (b.card + c.card - 1) ≤ d → HasMultiTree d b c) :
    HasMultiTree d {b1, b2} c' := by
  have hpair_card : ({b1, b2} : Multiset ℕ).card = 2 := rfl
  rw [hpair_card] at hle'
  set c_er := c'.erase x
  have hcer_ne : c_er ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this
    simp only [Multiset.card_zero, Nat.pred_eq_sub_one] at this; clear * - this hc'2; omega
  have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
  have hcer_sum : c_er.sum = d - x := by
    have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
    rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; clear * - this; omega
  have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
  set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
  have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
  have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
    rcases Multiset.mem_add.mp hz with h | h
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hb1_pos
      · clear * - hx_lt_b2; omega
    · exact hcer_pos z h)
  have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
  have hg1_ge : c_er.card * g1 ≤ d - x := by
    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
  have hg1_dvd_sum : g1 ∣ d - x := by
    have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
    have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
    have : d - x = b1 + (b2 - x) := by clear * - hb12_sum hx_lt_b2; omega
    rw [this]; exact Nat.dvd_add h1 h2
  have hcer_eq_g1 : d - x = c_er.card * g1 := by
    rcases hg1_dvd_sum with ⟨q, hq⟩
    have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
    have hq2 : q < c_er.card + 1 := by
      have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
      have := Nat.lt_of_mul_lt_mul_left this; clear * - this; omega
    have hqe : q = c_er.card := by clear * - hq1 hq2; omega
    rw [hq, hqe, mul_comm]
  have hall_g1 : ∀ z ∈ c_er, z = g1 := by
    intro z hz
    have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
    by_contra hne
    have hz_gt : g1 + 1 ≤ z := by clear * - hz_ge hne; omega
    have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
      (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
        (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
    have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
    have hc' := Multiset.card_erase_of_mem hz
    rw [hc', Nat.pred_eq_sub_one] at hrest
    rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
    have hsplit : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
      have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
      conv_lhs => rw [(by clear * - h1; omega : c_er.card = (c_er.card - 1) + 1)]
      rw [Nat.add_mul, one_mul]
    clear * - hrest hs hsplit hz_gt; omega
  have hg1_ndvd_x : ¬ g1 ∣ x := by
    intro hdx
    have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
    have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
    have hdb2 : g1 ∣ b2 := by
      have : b2 = (b2 - x) + x := by clear * - hx_lt_b2; omega
      rw [this]; exact Nat.dvd_add hdb2x hdx
    have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
      intro z hz
      rcases Multiset.mem_add.mp hz with h | h
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hdb1
        · exact hdb2
      · by_cases hzx : z = x
        · rwa [hzx]
        · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
    have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
    have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; clear * - this hg1_pos; omega
    rw [hg1_1, one_mul] at hgd1_gt; clear * - hgd1_gt hx_le_gap hcer_card hc'2 hle'; omega
  have hx_lt_b1 : x < b1 := by
    rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
    have hz0_eq : z0 = g1 := hall_g1 z0 hz0
    have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
    have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
    have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
    have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
    clear * - hle1 hne1 hle2; omega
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
      have : d - x = b2 + (b1 - x) := by clear * - hb12_sum hx_lt_b1; omega
      rw [this]; exact Nat.dvd_add h1 h2'
    rcases hg2_dvd_sum with ⟨q, hq⟩
    have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
      rcases Multiset.mem_add.mp hz with h | h
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
        rcases h with rfl | rfl
        · clear * - hx_lt_b2; omega
        · clear * - hx_lt_b1; omega
      · exact hcer_pos z h)
    have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
    have hq2 : q < c_er.card + 1 := by
      have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
      have := Nat.lt_of_mul_lt_mul_left this; clear * - this; omega
    have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by clear * - hq1 hq2; omega : q = c_er.card), mul_comm]
    have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
    have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
    have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
    have : x = b2 - (b2 - x) := by clear * - hx_lt_b2; omega
    exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
  have hsub := ih (n - 1) (by clear * - hn'' hc'2; omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
    (by rw [show ({b2, b1 - x} : Multiset ℕ).card = 2 from rfl, hcer_card]; clear * - hn'' hc'2; omega)
    (by simp) hcer_ne
    (fun z hz => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · clear * - hx_lt_b2; omega
      · clear * - hx_lt_b1; omega) hcer_pos
    (by simp only [Multiset.sum_pair]; clear * - hb12_sum hx_lt_b1; omega) hcer_sum
    (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
  have hsub_s := multiTree_symm hsub
  have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
  rw [hpair_sw] at hsub_s
  have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
    (hc'pos x hx_in) hx_lt_b1
    (by rw [hcer_card, Multiset.card_singleton]; clear * - hx_le_gap hc'2 hle'; omega) hsub_s
  have hres := multiTree_symm (multiTree_cast (d' := d) (by clear * - hb12_sum hx_lt_b1; omega) hatt)
  have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
  rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres

private lemma universal_multiTree_card2 {n d : ℕ} {b' c' : Multiset ℕ}
    (hb'2 : b'.card = 2) (hc'2 : 2 ≤ c'.card) (hn' : b'.card + c'.card = n)
    (hb'pos : ∀ x ∈ b', 0 < x) (hc'pos : ∀ x ∈ c', 0 < x)
    (hb'sum : b'.sum = d) (hc'sum : c'.sum = d) (hgcd' : (b' + c').gcd = 1) (hle' : b'.card + c'.card - 1 ≤ d)
    (ih : ∀ m < n, ∀ {d : ℕ} {b c : Multiset ℕ},
      b.card + c.card = m → b ≠ 0 → c ≠ 0 →
      (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) → b.sum = d → c.sum = d →
      (b + c).gcd * (b.card + c.card - 1) ≤ d → HasMultiTree d b c) :
    HasMultiTree d b' c' := by
  rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
  have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
    by_cases h12 : u1 ≤ u2
    · exact ⟨u1, u2, rfl, h12⟩
    · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by clear * - h12; omega⟩
  rcases hord with ⟨b1, b2, hpair, hb12⟩
  rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
  have hn'' : 2 + c'.card = n := by simpa using hn'
  have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by clear * - hc'2; omega)
  rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
  have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
  have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
  have hb12_sum : b1 + b2 = d := by simpa using hb'sum
  by_cases hlt_max : b1 < cmax
  · set c_er := c'.erase cmax
    set c2 := (cmax - b1) ::ₘ c_er
    have hc2_sum : c2.sum = d - b1 := by
      have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
      rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]
      clear * - this hlt_max; omega
    have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
      rcases Multiset.mem_cons.mp hz with rfl | h'
      · clear * - hlt_max; omega
      · exact hc'pos z (Multiset.mem_of_mem_erase h')
    have hc2_card : c2.card = c'.card := by
      simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]
      clear * - hc'2; omega
    have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
      have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
        multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
      simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
      have : 1 + c2.card - 1 = c2.card := by clear * -; omega
      rw [this, mul_comm]; exact h1
    have hsub := ih (n - 1) (by clear * - hn'' hc'2; omega) (d := d - b1) (b := {b2}) (c := c2)
      (by rw [Multiset.card_singleton, hc2_card]; clear * - hn''; omega) (by simp) (by simp [c2])
      (fun z hz => by rw [Multiset.mem_singleton.mp hz]; exact hb2_pos) hc2_pos
      (by rw [Multiset.sum_singleton]; clear * - hb12_sum; omega) hc2_sum hgd2
    have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
      have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
      simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
      simp only [Multiset.card_singleton]; clear * - h1; omega
    have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
      hb1_pos hlt_max hle_att hsub
    have hres := multiTree_cast (d' := d) (by clear * - hb12_sum; omega) hatt
    have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
    rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
  · rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
    set c_er := c'.erase x
    have hcer_ne : c_er ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this
      simp only [Multiset.card_zero, Nat.pred_eq_sub_one] at this; clear * - this hc'2; omega
    have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
    have hcer_sum : c_er.sum = d - x := by
      have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
      rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; clear * - this; omega
    have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
    have hx_lt_b2 : x < b2 := by
      by_contra hge
      have hx_cmax := hx_le cmax hcmax_in
      have hxe : x = b2 := by clear * - hge hx_cmax hlt_max hb12; omega
      have hb1e : b1 = b2 := by clear * - hge hx_cmax hlt_max hb12; omega
      have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
        have h1 := hx_le z hz; have h2 := hcmax_ge z hz; clear * - h1 h2 hxe hlt_max hb12; omega
      have hcs : c'.sum = c'.card * b2 := by
        have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
        conv_lhs => rw [h1]; simp [smul_eq_mul]
      have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
          rcases h with rfl | rfl
          · rw [hb1e]
          · exact dvd_refl _
        · rw [hcall z h])
      rw [hgcd'] at hgcd_all
      have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; clear * - this hb2_pos; omega
      rw [hb2_1] at hb1e hcs hb12_sum hle'
      simp only [mul_one, show ({b1, 1} : Multiset ℕ).card = 2 from rfl] at hle' hcs hb12_sum
      clear * - hb1e hcs hc'sum hb12_sum hle' hc'2; omega
    have hle'' : 2 + c'.card - 1 ≤ d := by
      simpa [show ({b1, b2} : Multiset ℕ).card = 2 from rfl] using hle'
    have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
      multiset_min_le_gap (b := {b1, b2}) (c := c')
        (by rw [show ({b1, b2} : Multiset ℕ).card = 2 from rfl]) hc'2
        (by rw [Multiset.sum_pair]; exact hb12_sum) hc'sum hle'
        (fun z hz => by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          have hcm := hx_le cmax hcmax_in
          rcases hz with rfl | rfl
          · clear * - hcm hlt_max; omega
          · clear * - hx_lt_b2; omega) hx_le
    by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
    · have hsub := ih (n - 1) (by clear * - hn'' hc'2; omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
        (by rw [show ({b1, b2 - x} : Multiset ℕ).card = 2 from rfl, hcer_card]; clear * - hn'' hc'2; omega)
        (by simp) hcer_ne
        (fun z hz => by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hb1_pos
          · clear * - hx_lt_b2; omega) hcer_pos
        (by simp only [Multiset.sum_pair]; clear * - hb12_sum hx_lt_b2; omega) hcer_sum (by simpa using hgd1)
      have hsub_s := multiTree_symm hsub
      have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
      rw [hpair_sw] at hsub_s
      have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
        (hc'pos x hx_in) hx_lt_b2
        (by rw [hcer_card, Multiset.card_singleton]; clear * - hx_le_gap hc'2 hle''; omega) hsub_s
      have hres := multiTree_symm (multiTree_cast (d' := d) (by clear * - hb12_sum hx_lt_b2; omega) hatt)
      have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
      rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
    · exact universal_multiTree_card2_alt hc'2 hn'' hle' hb1_pos hb12_sum hc'pos hc'sum hgcd'
        hcmax_ge hlt_max hx_in hx_le hx_lt_b2 hx_le_gap hgd1 ih

private lemma universal_multiTree_ge3_side {n d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card) (hn : b.card + c.card = n)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hgcd : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_le : ∀ z ∈ b, xb ≤ z) (hxb_le_c : ∀ z ∈ c, xb ≤ z)
    (hyc_in : yc ∈ c) (hxb_lt_yc : xb < yc)
    (ih : ∀ m < n, ∀ {d : ℕ} {b c : Multiset ℕ},
      b.card + c.card = m → b ≠ 0 → c ≠ 0 →
      (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) → b.sum = d → c.sum = d →
      (b + c).gcd * (b.card + c.card - 1) ≤ d → HasMultiTree d b c) :
    HasMultiTree d b c := by
  rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
      hxb_in hxb_le hxb_le_c hyc_in hxb_lt_yc with
    ⟨y, hy_in, hxb_lty, hgd_next⟩
  set b_er := b.erase xb
  set c_er := c.erase y
  have hber_sum : b_er.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_er]; clear * - this; omega
  have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
    simp only [Multiset.sum_cons, c_er]; clear * - this hxb_lty; omega
  have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
  have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
    multiset_min_le_gap (by clear * - hb3; omega) (by clear * - hc3; omega) hbsum hcsum hle hxb_le hxb_le_c
  have hsub := ih (n - 1) (by clear * - hn hb3 hc3; omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
    (by simp only [Multiset.card_cons, hber_card, hcer_card]; clear * - hn hb3 hc3; omega)
    (Multiset.card_pos.mp (by clear * - hber_card hb3; omega)) Multiset.cons_ne_zero
    (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
    (fun z hz => by
      rcases Multiset.mem_cons.mp hz with rfl | h'
      · clear * - hxb_lty; omega
      · exact hcpos z (Multiset.mem_of_mem_erase h'))
    hber_sum hcer_sum
    (by simpa [hber_card, hcer_card, (by clear * - hb3 hc3; omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
  have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
    (hbpos xb hxb_in) hxb_lty (by clear * - hber_card hcer_card hxb_gap hb3 hc3 hle; omega) hsub
  have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
  have hres := multiTree_cast (d' := d) (by clear * - hxb_le_d; omega) hatt
  rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres

private lemma universal_multiTree_gcd1 {n d : ℕ} {b c : Multiset ℕ}
    (hn : b.card + c.card = n) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hgcd : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (ih : ∀ m < n, ∀ {d : ℕ} {b c : Multiset ℕ},
      b.card + c.card = m → b ≠ 0 → c ≠ 0 →
      (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) → b.sum = d → c.sum = d →
      (b + c).gcd * (b.card + c.card - 1) ≤ d → HasMultiTree d b c) :
    HasMultiTree d b c := by
  have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
  have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
  by_cases hb1 : b.card = 1
  · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
    have hbv : bv = d := by simpa using hbsum
    subst bv
    exact universal_multiTree_star_left hn hc0 hbpos hcpos hcsum hgcd ih
  · by_cases hc1 : c.card = 1
    · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
      have hcv : cv = d := by simpa using hcsum
      subst cv
      exact multiTree_symm (universal_multiTree_star_left (by clear * - hn; omega) hb0 hcpos hbpos hbsum
        (by rwa [add_comm]) (fun m hm {d' b' c'} hn' hb' hc' hbp hcp hbs hcs hgd =>
          multiTree_symm (ih m hm (by clear * - hn'; omega) hc' hb' hcp hbp hcs hbs (by rwa [add_comm, add_comm c'.card]))))
    · have hb2 : 2 ≤ b.card := by clear * - hb_pos_c hb1; omega
      have hc2 : 2 ≤ c.card := by clear * - hc_pos_c hc1; omega
      by_cases hb2' : b.card = 2
      · exact universal_multiTree_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle ih
      · by_cases hc2' : c.card = 2
        · exact multiTree_symm (universal_multiTree_card2 hc2' hb2 (by clear * - hn; omega) hcpos hbpos hcsum hbsum
            (by rwa [add_comm]) (by clear * - hle; omega) (fun m hm {d' b' c'} hn' hb' hc' hbp hcp hbs hcs hgd =>
              multiTree_symm (ih m hm (by clear * - hn'; omega) hc' hb' hcp hbp hcs hbs (by rwa [add_comm, add_comm c'.card]))))
        · have hb3 : 3 ≤ b.card := by clear * - hb2 hb2'; omega
          have hc3 : 3 ≤ c.card := by clear * - hc2 hc2'; omega
          rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
          rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
          rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
          rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
          have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
            rintro ⟨h1, h2⟩
            have hall : ∀ z ∈ b + c, z = xb := by
              intro z hz
              rcases Multiset.mem_add.mp hz with h | h
              · have ha := hxb_le z h; have hb := hyb_ge z h; have hc := hxc_le yc hyc_in
                clear * - ha hb hc h1 h2; omega
              · have ha := hxc_le z h; have hb := hyc_ge z h; have hc := hxb_le yb hyb_in
                clear * - ha hb hc h1 h2; omega
            have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
            rw [hgcd] at hgd_xb
            have hxb1 : xb = 1 := by
              have ha := hbpos xb hxb_in; have hb := Nat.le_of_dvd (by decide) hgd_xb; clear * - ha hb; omega
            have hbs : b.sum = b.card := by
              have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
              conv_lhs => rw [h1']; simp
            have hcs : c.sum = c.card := by
              have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
              conv_lhs => rw [h1']; simp
            clear * - hbs hcs hbsum hcsum hle hb3 hc3; omega
          by_cases hside : xb ≤ xc ∧ xb < yc
          · exact universal_multiTree_ge3_side hb3 hc3 hn hbpos hcpos hbsum hcsum hgcd hle
              hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 ih
          · have hside2 : xc ≤ xb ∧ xc < yb := by
              have h1 : xb ≤ yb := hxb_le yb hyb_in
              have h2 : xc ≤ yc := hxc_le yc hyc_in
              clear * - h1 h2 hside hnot_all_eq; omega
            exact multiTree_symm (universal_multiTree_ge3_side hc3 hb3 (by clear * - hn; omega) hcpos hbpos hcsum hbsum
              (by rwa [add_comm]) (by clear * - hle; omega) hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2
              (fun m hm {d' b' c'} hn' hb' hc' hbp hcp hbs hcs hgd =>
                multiTree_symm (ih m hm (by clear * - hn'; omega) hc' hb' hcp hbp hcs hbs (by rwa [add_comm, add_comm c'.card]))))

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
    have ht' := universal_multiTree_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle' ih
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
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
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp only [Multiset.sum_zero, add_zero] at hbsum
    clear * - hbsum hcsum hv2; omega
  have hd_pos : 1 ≤ d := by clear * - hbsum; omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; clear * -; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      Multiset.cons_ne_zero hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · clear * - hv2; omega
      · exact hcr_pos y hyc
    · clear * - hbsum; omega
    · simp only [Multiset.sum_cons]; clear * - hcsum hv2; omega
    · rw [hgcd, one_mul, hcard_sub]; clear * - hle; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by clear * -; omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by clear * - hv2; omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by clear * - hd_pos; omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; clear * - hv2; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; clear * -; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by clear * - hd_pos; omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; clear * -; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      Multiset.cons_ne_zero Multiset.cons_ne_zero
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · clear * - hw2; omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · clear * - hv2; omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    clear * - hew h1_ew hw2; omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; clear * - this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; clear * - this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; clear * - hb_card; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      Multiset.cons_ne_zero hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; clear * - hbsum; omega
    · clear * - hcsum; omega
    · rw [hgcd, one_mul, hcard0]; clear * - hle; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by
      clear * - hf4; omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by clear * - hf4; omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    clear * - hoL_x1 hf4; omega
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by clear * - hbsum; omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; clear * -; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by clear * - hbsum; omega]
  exact hfx₂_eq

private lemma universal_multiTree_edgeAt_peel_left {d w' v' : ℕ} {br cr : Multiset ℕ}
    (hw'2 : 2 ≤ w') (hv'2 : 2 ≤ v') (hf'4 : 4 ≤ br.card + cr.card + 1)
    (hdf' : d = br.card + cr.card + 1)
    (hbr' : ∀ x ∈ br, 0 < x) (hcr' : ∀ y ∈ cr, 0 < y)
    (hbs' : w' + br.sum = d) (hcs' : v' + cr.sum = d)
    (h1br : 1 ∈ br) (hyb : ∃ y ∈ cr, 2 ≤ y)
    (ih : ∀ m < d, ∀ {w v : ℕ} {b_rem c_rem : Multiset ℕ},
      3 ≤ b_rem.card + c_rem.card + 1 → 1 ≤ w → 1 ≤ v → 3 ≤ w + v →
      (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
      w + b_rem.sum = m → v + c_rem.sum = m →
      b_rem.card + c_rem.card + 1 ≤ m → (1 ∈ b_rem ∨ 1 ∈ c_rem) →
      HasMultiTreeEdgeAt m (w ::ₘ b_rem) (v ::ₘ c_rem) w v) :
    HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
  rcases hyb with ⟨yb, hyb_mem, hyb2⟩
  let br_sub := br.erase 1
  let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
  have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
  have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
  have hbr_card : br_sub.card + 1 = br.card := by
    have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; clear * - this; omega
  have hcr_card : cr_sub.card = cr.card := by
    have := congrArg Multiset.card hcr_eq
    simp only [cr_sub, Multiset.card_cons] at this ⊢; clear * - this; omega
  have hbr_sum : 1 + br_sub.sum = br.sum := by
    have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; clear * - this; omega
  have hcr_sum : cr_sub.sum + 1 = cr.sum := by
    have := congrArg Multiset.sum hcr_eq
    simp only [cr_sub, Multiset.sum_cons] at this ⊢; clear * - this hyb2; omega
  have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
    by_contra hno1
    push Not at hno1
    have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t iht =>
        simp only [Multiset.card_cons, Multiset.sum_cons]
        have ha := hs a (Multiset.mem_cons_self _ _)
        have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
        clear * - ha ht; omega
    have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
      have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
      have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
      clear * - hxp hx1; omega)
    have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
      have hyp : 0 < y := by
        rcases Multiset.mem_cons.mp hy with rfl | hy2
        · clear * - hyb2; omega
        · exact hcr' y (Multiset.mem_of_mem_erase hy2)
      have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
      clear * - hyp hy1; omega)
    clear * - hsb2 hsc2 hbr_card hcr_card hbr_sum hcr_sum hbs' hcs' hdf' hw'2 hv'2; omega
  have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
    apply ih (d - 1) (by clear * - hdf' hf'4; omega)
      (by clear * - hbr_card hcr_card hf'4; omega) (by clear * - hw'2; omega)
      (by clear * - hv'2; omega) (by clear * - hw'2 hv'2; omega)
    · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
      · clear * - hyb2; omega
      · exact hcr' y (Multiset.mem_of_mem_erase hy2)
    · clear * - hbs' hbr_sum; omega
    · clear * - hcs' hcr_sum; omega
    · clear * - hdf' hbr_card hcr_card; omega
    · exact h1_sub
  rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
  have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
    simp only [Multiset.card_cons]; clear * - hdf' hbr_card hcr_card; omega
  have hfx0_sing : fullCycleType x₀ = {d - 1} := by
    rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
  have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
    rw [hzu, hfz₀]
  rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
  have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
  have hB := lift_opB hxyz₀ htr₀ u₀
  rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
    rw [hoL_x0, hfx0_sing] at hfx₁
    have hinc : d - 1 + 1 = d := by clear * - hdf' hf'4; omega
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
          = {d - 1} + {d - 1 + 1} := hfx₁
        _ = {d} + {d - 1} := by rw [hinc, add_comm]
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
    rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
    rw [hu₀, hfz₀, show yb - 1 + 1 = yb by clear * - hyb2; omega] at hfz₁
    have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
        (v' ::ₘ cr) + {yb - 1} := by
      calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
          = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
        _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
        _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
        _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by clear * - hdf' hf'4; omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
  · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
      simp only [Multiset.card_cons]; clear * - hdf'; omega
    rw [hcard1, show d - 1 + 1 - d = 0 by clear * - hdim; omega, Multiset.replicate_zero]; exact hfx_eq
  · rw [(hy1_pres u_edge).1, hyu]
  · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]

/-- Universal genus-0 marked-edge multi-tree theorem: any valid profile with a leaf in `b_rem ∨ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by clear * - hwv3; omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by clear * - hwv3; omega) (by clear * - hf3; omega) hcr_pos hbr_pos hcsum hbsum
        (by clear * - hle; omega) h1.symm)
    have hw2 : 2 ≤ w := by clear * - hw1 hw_one; omega
    have hv2 : 2 ≤ v := by clear * - hv1 hv_one; omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by clear * - hle; omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; clear * - this hx_big_ne1; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; clear * - this hy_big_ne1; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := hx_big_ne1
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          clear * - hce hcp; omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        clear * - hcb hcc; omega
      · have hne : y_big ≠ 1 := hy_big_ne1
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          clear * - hce hcp; omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        clear * - hcb hcc; omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · by_cases hwv5 : 5 ≤ w + v
      · have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by clear * - hs_pos hf3; omega) hf3
            (by clear * - hw2; omega) (by clear * - hv2; omega) (by clear * - hwv5 hw2 hv2; omega)
            hbr_pos hcr_pos
            (by clear * - hbsum hw2; omega) (by clear * - hcsum hv2; omega) (by clear * - hs_pos; omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; clear * -; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; clear * -; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by
            clear * - hs_pos; omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by clear * - hw2; omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by clear * - hv2; omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by clear * - hs_pos hf3; omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by clear * - hdim; omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; clear * - hw2; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; clear * - hv2; omega
      · have hw_eq2 : w = 2 := by clear * - hw2 hv2 hwv5; omega
        have hv_eq2 : v = 2 := by clear * - hw2 hv2 hwv5; omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by clear * - hf4; omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by clear * - hle; omega))
    · have hdf : d = b_rem.card + c_rem.card + 1 := by clear * - hle hs_pos; omega
      rcases h1 with h1b | h1c
      · exact universal_multiTree_edgeAt_peel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩ ih
      · exact edgeAt_symm (universal_multiTree_edgeAt_peel_left hv2 hw2 (by clear * - hf4; omega) (by clear * - hdf; omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩
          (fun m hm {w' v' br' cr'} hf' hw' hv' hwv' hbp hcp hbs hcs hle' h1' =>
            edgeAt_symm (ih m hm (by clear * - hf'; omega) hv' hw' (by clear * - hwv'; omega) hcp hbp hcs hbs (by clear * - hle'; omega) h1'.symm)))

private def formPermProd {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
  | [] => 1
  | l :: ls => l.formPerm * formPermProd ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
    (hne : formPermProd L x ≠ x) : ∃ l ∈ L, x ∈ l := by
  induction L with
  | nil => simp [formPermProd] at hne
  | cons l ls ih =>
    by_cases hls : formPermProd ls x = x
    · refine ⟨l, by simp, ?_⟩
      by_contra hnot
      have hl : l.formPerm x ≠ x := by
        simpa [formPermProd, Perm.mul_apply, hls] using hne
      exact hl (List.formPerm_apply_of_notMem hnot)
    · rcases ih hls with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    (formPermProd L).cycleType = (L.map List.length : Multiset ℕ) := by
  induction L with
  | nil => simp [formPermProd]
  | cons l ls ih =>
    rw [List.pairwise_cons] at hdisj
    have hl_nd : l.Nodup := hnodup l (by simp)
    have hl_len : 2 ≤ l.length := hlen l (by simp)
    have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (formPermProd ls) := by
      intro x
      by_cases hx : x ∈ l
      · right; by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left; exact List.formPerm_apply_of_notMem hx
    have hcyc : l.formPerm.cycleType = {l.length} := by
      have hc := (List.isCycle_formPerm hl_nd hl_len).cycleType
      have hcard : l.formPerm.support.card = l.length := by
        rw [List.support_formPerm_of_nodup l hl_nd
          (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
        exact List.toFinset_card_of_nodup hl_nd
      rw [hc, hcard]
    have hih := ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
    simp only [formPermProd, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
      Multiset.singleton_add]
    rfl

/-- Merge two distinct `y`-cycles and two distinct `z`-cycles via a single swap at fixed `d`,
preserving `x`, `x * y * z = 1`, and `Transitive` unconditionally while raising genus by 1. -/
private lemma raise_genus_merge_yz {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {u v : Fin d} (hny : ¬ y.SameCycle u v) (hnz : ¬ z.SameCycle u v) :
    let t := swap u v
    let y' := y * t
    let z' := t * z
    x * y' * z' = 1 ∧ Transitive x y' z' ∧
    fullCycleType y' + {oL y u, oL y v} = fullCycleType y + {oL y u + oL y v} ∧
    fullCycleType z' + {oL z u, oL z v} = fullCycleType z + {oL z u + oL z v} := by
  intro t y' z'
  have hxyz' : x * y' * z' = 1 := by
    calc x * (y * t) * (t * z) = x * y * (t * t) * z := by group
      _ = x * y * z := by simp [t]
      _ = 1 := hxyz
  have htr' : Transitive x y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G' := Subgroup.closure ({y', z'} : Set (Perm (Fin d)))
    have hy' : y' ∈ G' := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G' := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ a b : Fin d, y.SameCycle a b → ∃ g ∈ G', g a = b := by
      intro a b hab
      have hsc : y'.SameCycle a b := by
        by_cases ha1 : y.SameCycle u a
        · have hb1 : y.SameCycle u b := ha1.trans hab
          have h1 := (sameCycle_mul_swap y hny a).mpr (Or.inl ha1)
          have h2 := (sameCycle_mul_swap y hny b).mpr (Or.inl hb1)
          exact h1.symm.trans h2
        · by_cases ha2 : y.SameCycle v a
          · have hb2 : y.SameCycle v b := ha2.trans hab
            have h1 := (sameCycle_mul_swap y hny a).mpr (Or.inr ha2)
            have h2 := (sameCycle_mul_swap y hny b).mpr (Or.inr hb2)
            exact h1.symm.trans h2
          · exact (sameCycle_mul_swap_other y ha1 ha2).mpr hab
      rcases hsc with ⟨k, hk⟩
      exact ⟨y' ^ k, Subgroup.zpow_mem G' hy' k, hk⟩
    have hstep_z : ∀ a b : Fin d, z.SameCycle a b → ∃ g ∈ G', g a = b := by
      intro a b hab
      have hsc : z'.SameCycle a b := by
        by_cases ha1 : z.SameCycle u a
        · have hb1 : z.SameCycle u b := ha1.trans hab
          have h1 := (sameCycle_swap_mul z hnz a).mpr (Or.inl ha1)
          have h2 := (sameCycle_swap_mul z hnz b).mpr (Or.inl hb1)
          exact h1.symm.trans h2
        · by_cases ha2 : z.SameCycle v a
          · have hb2 : z.SameCycle v b := ha2.trans hab
            have h1 := (sameCycle_swap_mul z hnz a).mpr (Or.inr ha2)
            have h2 := (sameCycle_swap_mul z hnz b).mpr (Or.inr hb2)
            exact h1.symm.trans h2
          · exact (sameCycle_swap_mul_other z ha1 ha2).mpr hab
      rcases hsc with ⟨k, hk⟩
      exact ⟨z' ^ k, Subgroup.zpow_mem G' hz' k, hk⟩
    intro i j
    rcases htr_yz i j with ⟨g0, hg0, rfl⟩
    induction hg0 using Subgroup.closure_induction generalizing i with
    | mem s hs =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact hstep_y i (s i) ⟨1, by simp⟩
      · exact hstep_z i (s i) ⟨1, by simp⟩
    | one => exact ⟨1, G'.one_mem, rfl⟩
    | mul f1 f2 _ _ ih1 ih2 =>
      rcases ih2 i with ⟨g2, hg2, heq2⟩
      rcases ih1 (f2 i) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, G'.mul_mem hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv f _ ih =>
      rcases ih (f⁻¹ i) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, G'.inv_mem hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  exact ⟨hxyz', htr', fullCycleType_mul_swap y hny, fullCycleType_swap_mul z hnz⟩

/-- A transitive single-non-digon constellation of arbitrary genus (`x` has cycle type `{f, 1^(d-f)}`). -/
private def HasR1 (d f : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ x y z : Perm (Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c

private lemma hasR1_cast {d d' f f' : ℕ} {b c : Multiset ℕ}
    (hd : d = d') (hf : f = f') (hr : HasR1 d f b c) : HasR1 d' f' b c := by
  subst hd; subst hf; exact hr

private lemma hasR1_symm {d f : ℕ} {b c : Multiset ℕ} (hr : HasR1 d f b c) : HasR1 d f c b := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases realizable_swap_bc ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ with
    ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩
  exact ⟨x', y', z', hxyz', htr', hfx', hfy', hfz'⟩

private lemma hasR1_of_multiTree {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasR1 d (b.card + c.card - 1) b c := by
  rcases ht with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩

/-- In a single-non-digon permutation `fullCycleType x = f ::ₘ replicate (d - f) 1` (`2 ≤ f`),
every element outside the unique `f`-cycle is a fixed point of `x`. -/
private lemma x_fix_of_not_sameCycle_r1 {d f : ℕ} {x : Perm (Fin d)} {g : Fin d}
    (hf2 : 2 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (w : Fin d) (hn : ¬ x.SameCycle g w) : x w = w := by
  have hct_eq : x.cycleType = {f} := by
    have h1 := congrArg (Multiset.filter (2 ≤ ·)) hfx
    have hlhs : (fullCycleType x).filter (2 ≤ ·) = x.cycleType := by
      simp only [fullCycleType, Multiset.filter_add]
      have hf1 : x.cycleType.filter (2 ≤ ·) = x.cycleType :=
        Multiset.filter_eq_self.mpr (fun m hm => two_le_of_mem_cycleType hm)
      have hf2' : (Multiset.replicate (d - x.cycleType.sum) 1).filter (2 ≤ ·) = 0 := by
        ext m; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        split_ifs <;> omega
      rw [hf1, hf2', add_zero]
    have hrhs : (f ::ₘ Multiset.replicate (d - f) 1).filter (2 ≤ ·) = {f} := by
      rw [Multiset.filter_cons_of_pos _ hf2]
      have hf2' : (Multiset.replicate (d - f) 1).filter (2 ≤ ·) = 0 := by
        ext m; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
        split_ifs <;> omega
      rw [hf2']; rfl
    rw [hlhs, hrhs] at h1
    exact h1
  have hsupp_card : x.support.card = f := by
    rw [← Perm.sum_cycleType, hct_eq]; simp
  have hsub : orbSet x g ⊆ x.support := by
    intro v hv
    rw [Perm.mem_support]
    intro hvfix
    have hsc : x.SameCycle g v := mem_orbSet.mp hv
    have hov : oL x v = 1 := (oL_eq_one_iff x v).mpr hvfix
    have := oL_of_sameCycle hsc
    omega
  have horb_eq : orbSet x g = x.support :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hsupp_card]; exact le_of_eq hg.symm)
  by_contra hne
  have hw_supp : w ∈ x.support := Perm.mem_support.mpr hne
  rw [← horb_eq, mem_orbSet] at hw_supp
  exact hn hw_supp

private lemma fullCycleType_sum_eq {d : ℕ} (p : Perm (Fin d)) : (fullCycleType p).sum = d := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  omega

private lemma fullCycleType_pos {d : ℕ} (p : Perm (Fin d)) : ∀ m ∈ fullCycleType p, 0 < m := by
  intro m hm
  simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
  rcases hm with h | ⟨_, rfl⟩
  · have := two_le_of_mem_cycleType h; omega
  · omega

/-- If `x` has a single non-digon cycle `f >= 2` and `|fullCycleType y| >= 2`, then every
`y`-cycle touches the unique `f`-cycle of `x`. -/
private lemma exists_face_dart_y {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf2 : 2 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (hy2 : 2 ≤ (fullCycleType y).card) (u : Fin d) :
    ∃ e : Fin d, y.SameCycle u e ∧ x.SameCycle g (y e) := by
  by_contra hnone
  push Not at hnone
  have hzinv : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hzy : ∀ e : Fin d, y.SameCycle u e → z⁻¹ e = y e := by
    intro e he
    have hfix : x (y e) = y e := x_fix_of_not_sameCycle_r1 hf2 hfx hg (y e) (hnone e he)
    rw [hzinv, Perm.mul_apply, hfix]
  have hy_inv : ∀ a : Fin d, a ∈ orbSet y u ↔ y a ∈ orbSet y u := by
    intro a
    simp only [mem_orbSet]
    exact ⟨fun h => h.trans ⟨1, rfl⟩, fun h => h.trans ⟨-1, by simp⟩⟩
  have hzin_sub : (orbSet y u).image (⇑z⁻¹) ⊆ orbSet y u := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    rw [hzy a (mem_orbSet.mp ha)]
    exact (hy_inv a).mp ha
  have hzin_eq : (orbSet y u).image (⇑z⁻¹) = orbSet y u :=
    Finset.eq_of_subset_of_card_le hzin_sub (by rw [Finset.card_image_of_injective _ z⁻¹.injective])
  have hz_inv : ∀ a : Fin d, a ∈ orbSet y u ↔ z a ∈ orbSet y u := by
    intro a
    constructor
    · intro ha
      have ha' : a ∈ (orbSet y u).image (⇑z⁻¹) := hzin_eq.symm ▸ ha
      rcases Finset.mem_image.mp ha' with ⟨b, hb, hba⟩
      have hzb : z a = b := by rw [← hba, perm_apply_inv z]
      rw [hzb]; exact hb
    · intro hza
      have h1 : z⁻¹ (z a) ∈ (orbSet y u).image (⇑z⁻¹) := Finset.mem_image_of_mem (⇑z⁻¹) hza
      rw [perm_inv_apply z, hzin_eq] at h1
      exact h1
  have hall : ∀ v : Fin d, v ∈ orbSet y u := by
    intro v
    rcases (transitive_iff_yz hxyz).mp htr u v with ⟨p, hp, rfl⟩
    have hpres : ∀ a : Fin d, a ∈ orbSet y u → p a ∈ orbSet y u := by
      induction hp using Subgroup.closure_induction with
      | mem s hs =>
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact (hy_inv a).mp ha
        · exact (hz_inv a).mp ha
      | one => intro a ha; exact ha
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a ha
        rw [Perm.mul_apply]
        exact ih1 (f2 a) (ih2 a ha)
      | inv f _ ih =>
        intro a ha
        have himg : (orbSet y u).image (⇑f) = orbSet y u :=
          Finset.eq_of_subset_of_card_le
            (fun b hb => by rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩; exact ih c hc)
            (by rw [Finset.card_image_of_injective _ f.injective])
        have ha' : a ∈ (orbSet y u).image (⇑f) := himg.symm ▸ ha
        rcases Finset.mem_image.mp ha' with ⟨c, hc, hca⟩
        have hfc : f⁻¹ a = c := by rw [← hca, perm_inv_apply f]
        rw [hfc]; exact hc
    exact hpres u (self_mem_orbSet y u)
  have hoL_d : oL y u = d := by
    have huniv : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    simp [oL, huniv]
  have hd_mem : d ∈ fullCycleType y := by
    have hmem := oL_mem_fullCycleType y u
    rw [hoL_d] at hmem
    exact hmem
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
  have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
  rw [Multiset.sum_cons] at hsum
  have hrest0 : rest = 0 := by
    by_contra hne
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨m, hm⟩
    have hm_pos : 0 < m := fullCycleType_pos y m (by rw [hrest]; exact Multiset.mem_cons_of_mem hm)
    have hm_le : m ≤ rest.sum := Multiset.le_sum_of_mem hm
    omega
  have hcard1 : (fullCycleType y).card = 1 := by rw [hrest, hrest0]; simp
  omega

private lemma transitive_of_single_cycle_pow {d : ℕ} [NeZero d] {x y z : Perm (Fin d)}
    (hpow : ∀ k : Fin d, (x ^ k.val) 0 = k) : Transitive x y z := by
  let G := Subgroup.closure ({x, y, z} : Set (Perm (Fin d)))
  have hx : x ∈ G := Subgroup.subset_closure (by simp)
  intro i j
  refine ⟨x ^ j.val * (x ^ i.val)⁻¹, G.mul_mem (G.pow_mem hx j.val) (G.inv_mem (G.pow_mem hx i.val)), ?_⟩
  rw [Perm.mul_apply]
  have hinv : (x ^ i.val)⁻¹ i = 0 := by
    calc (x ^ i.val)⁻¹ i = (x ^ i.val)⁻¹ ((x ^ i.val) 0) := by rw [hpow i]
      _ = 0 := perm_inv_apply (x ^ i.val) 0
  rw [hinv, hpow j]

private lemma oL_eq_two_of_involution {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (hne : p u ≠ u) (h2 : p (p u) = u) : oL p u = 2 := by
  have horb : orbSet p u = {u, p u} := by
    ext v
    simp only [mem_orbSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      have haux : ∀ m : ℤ, (p ^ m) u = u ∨ (p ^ m) u = p u := by
        intro m
        have hpi : p⁻¹ u = p u := (Perm.inv_eq_iff_eq).mpr h2.symm
        induction m using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr rfl
          · exact Or.inl h2
        | pred n ih =>
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact Or.inr hpi
          · exact Or.inl (perm_inv_apply p u)
      exact haux k
    · rintro (hv | hv)
      · rw [hv]
      · rw [hv]; exact ⟨1, by simp⟩
  simp only [oL, horb, Finset.card_pair hne.symm]

/-- A transitive single-non-digon constellation of arbitrary genus possessing a marked dart
    incident to a white `w`-cycle and a black `v`-cycle. -/
private def HasR1Edge (d f : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma hasR1Edge_cast {d d' f f' : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hd : d = d') (hf : f = f') (hr : HasR1Edge d f b c w v) : HasR1Edge d' f' b c w v := by
  subst hd; subst hf; exact hr

private lemma hasR1Edge_symm {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (hr : HasR1Edge d f b c w v) : HasR1Edge d f c b v w := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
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
      rcases hs with rfl | rfl | rfl
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', by rw [fullCycleType_inv, hfx],
    by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hzu], by rw [oL_inv, hyu]⟩

private lemma hasR1Edge_of_multiTreeEdgeAt {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasR1Edge d (b.card + c.card - 1) b c w v := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

private lemma hasR1Edge_of_star_left {d f v : ℕ} {cr : Multiset ℕ}
    (hr : HasR1 d f {d} (v ::ₘ cr)) : HasR1Edge d f {d} (v ::ₘ cr) d v := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v cr) with ⟨u, hu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, oL_eq_of_fullCycleType_singleton hfy u, hu⟩

/-- Generalized face-dart existence for `y`, allowing `f = 1` or `|y| = 1`. -/
private lemma exists_face_dart_y_gen {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (u : Fin d) :
    ∃ e : Fin d, y.SameCycle u e ∧ x.SameCycle g (y e) := by
  by_cases hy2 : 2 ≤ (fullCycleType y).card
  · have hf2 : 2 ≤ f := by
      by_contra hlt
      have hf_eq1 : f = 1 := by omega
      have hx1 : x = 1 := Equiv.ext fun v => by
        have hv_mem := oL_mem_fullCycleType x v
        rw [hfx, hf_eq1] at hv_mem
        have hv1 : oL x v = 1 := by
          rcases Multiset.mem_cons.mp hv_mem with h | h
          · exact h
          · exact (Multiset.mem_replicate.mp h).2
        exact (oL_eq_one_iff x v).mp hv1
      have hzy : z = y⁻¹ := by
        rw [hx1, one_mul] at hxyz
        exact eq_inv_of_mul_eq_one_right hxyz
      have htr_y : ∀ a b : Fin d, y.SameCycle a b := by
        intro a b
        rcases (transitive_iff_yz hxyz).mp htr a b with ⟨p, hp, rfl⟩
        induction hp using Subgroup.closure_induction generalizing a with
        | mem s hs =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl
          · exact ⟨1, by simp⟩
          · rw [hzy]; exact ⟨-1, by simp⟩
        | one => exact SameCycle.refl _ _
        | mul f1 f2 _ _ ih1 ih2 => exact (ih2 a).trans (ih1 (f2 a))
        | inv f _ ih =>
          have h := (ih (f⁻¹ a)).symm
          rw [perm_apply_inv] at h
          exact h
      have hoLd : oL y u = d := by
        have hu : orbSet y u = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun v => mem_orbSet.mpr (htr_y u v))
        simp [oL, hu]
      have hd_mem : d ∈ fullCycleType y := by
        have h := oL_mem_fullCycleType y u
        rw [hoLd] at h
        exact h
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hd_mem
      have hsum : (d ::ₘ rest).sum = d := hrest ▸ fullCycleType_sum_eq y
      rw [Multiset.sum_cons] at hsum
      have hrest0 : rest = 0 := by
        by_contra hne
        rcases Multiset.exists_mem_of_ne_zero hne with ⟨m, hm⟩
        have hm_pos := fullCycleType_pos y m (hrest ▸ Multiset.mem_cons_of_mem hm)
        have hm_le := Multiset.le_sum_of_mem hm
        omega
      have hcard1 : (fullCycleType y).card = 1 := by rw [hrest, hrest0]; simp
      omega
    exact exists_face_dart_y hxyz htr hf2 hfx hg hy2 u
  · have hy_pos : 1 ≤ (fullCycleType y).card :=
      Multiset.card_pos.mpr (multiset_ne_zero_of_mem (oL_mem_fullCycleType y u))
    have hy1 : (fullCycleType y).card = 1 := by omega
    rcases Multiset.card_eq_one.mp hy1 with ⟨m, hm⟩
    have hsum : m = d := by
      have := fullCycleType_sum_eq y; rw [hm, Multiset.sum_singleton] at this; exact this
    have hoLd : oL y u = d := by
      rw [hsum] at hm
      exact oL_eq_of_fullCycleType_singleton hm u
    have horb_univ : orbSet y u = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLd)
    refine ⟨y⁻¹ g, mem_orbSet.mp (horb_univ ▸ Finset.mem_univ _), ?_⟩
    rw [perm_apply_inv]

/-- Symmetric `z`-cycle version of `exists_face_dart_y_gen`. -/
private lemma exists_face_dart_z_gen {d f : ℕ} {x y z : Perm (Fin d)} {g : Fin d}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hf1 : 1 ≤ f)
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    (hg : oL x g = f) (u : Fin d) :
    ∃ e : Fin d, z.SameCycle u e ∧ x.SameCycle g (y e) := by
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
      rcases hs with rfl | rfl | rfl
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv s ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hfx' : fullCycleType x⁻¹ = f ::ₘ Multiset.replicate (d - f) 1 := by
    rw [fullCycleType_inv]; exact hfx
  rcases exists_face_dart_y_gen hxyz' htr' hf1 hfx' (by rw [oL_inv]; exact hg) u with ⟨e, hez, hex⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hex' : x.SameCycle g (y e) := by
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply] at hex
    exact hex.trans ⟨-1, by simp⟩
  exact ⟨e, (sameCycle_inv_iff z u e).mp hez, hex'⟩

private lemma subdiv_z2_add_y2_alg {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) {a b : Fin d} (hab : a ≠ b) (hza : z a = b) (hzb : z b = a) :
    let p0 : Fin (d + 2) := 0
    let p1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
    let a' : Fin (d + 2) := a.succ.succ
    let b' : Fin (d + 2) := b.succ.succ
    let x0 := ext0 (ext0 x)
    let y0 := ext0 (ext0 y)
    let z0 := ext0 (ext0 z)
    let x' := swap b' p0 * swap a' p1 * x0
    let y' := y0 * swap p0 p1
    let z' := (swap b' p0 * z0 * swap b' p0) * swap b' p1
    x' * y' * z' = 1 := by
  intro p0 p1 a' b' x0 y0 z0 x' y' z'
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hxinv : x⁻¹ = y * z := by
    calc x⁻¹ = x⁻¹ * (x * y * z) := by rw [hxyz, mul_one]
      _ = y * z := by group
  have hyz_eq : y' * z' = x0⁻¹ * swap a' p1 * swap b' p0 := by
    apply Equiv.ext; intro v
    have h0 : x0⁻¹ = y0 * z0 := by
      simp only [x0, y0, z0, ext0_inv, ← ext0_mul, hxinv]
    refine Fin.cases ?_ (fun v1 => Fin.cases ?_ (fun u => ?_) v1) v
    · show (y' * z') p0 = (x0⁻¹ * swap a' p1 * swap b' p0) p0
      simp only [Perm.mul_apply, y', z', h0,
        swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right,
        swap_apply_of_ne_of_ne ha'b'.symm hb'1]
      have hz0b : z0 b' = a' := by simp only [z0, b', a', ext0_succ, hzb]
      rw [hz0b, swap_apply_of_ne_of_ne ha'b' ha'0, swap_apply_of_ne_of_ne ha'0 ha'1]
    · show (y' * z') p1 = (x0⁻¹ * swap a' p1 * swap b' p0) p1
      simp only [Perm.mul_apply, y', z', h0,
        swap_apply_right, swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
      have hz0p0 : z0 p0 = p0 := ext0_zero _
      have hz0a : z0 a' = b' := by simp only [z0, a', b', ext0_succ, hza]
      rw [hz0p0, swap_apply_right, swap_apply_of_ne_of_ne hb'0 hb'1, hz0a]
    · by_cases hua : u = a
      · subst hua
        show (y' * z') a' = (x0⁻¹ * swap a' p1 * swap b' p0) a'
        simp only [Perm.mul_apply, y', z', h0,
          swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0, swap_apply_left]
        have hz0a : z0 a' = b' := by simp only [z0, a', b', ext0_succ, hza]
        have hz0p1 : z0 p1 = p1 := by simp only [z0, p1, ext0_succ, ext0_zero]
        rw [hz0a, swap_apply_left, swap_apply_left, hz0p1]
      · by_cases hub : u = b
        · subst hub
          show (y' * z') b' = (x0⁻¹ * swap a' p1 * swap b' p0) b'
          simp only [Perm.mul_apply, y', z', h0,
            swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm,
            swap_apply_of_ne_of_ne ha'0.symm hp01]
          have hz0p1 : z0 p1 = p1 := by simp only [z0, p1, ext0_succ, ext0_zero]
          have hz0p0 : z0 p0 = p0 := ext0_zero _
          rw [hz0p1, swap_apply_of_ne_of_ne hb'1.symm hp01.symm, swap_apply_right, hz0p0]
        · have hu'a : u.succ.succ ≠ a' := fun h => hua (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hu'0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
          have hu'1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
          have hzub : (z u).succ.succ ≠ b' := fun h => by
            have := Fin.succ_injective _ (Fin.succ_injective _ h)
            exact hua (z.injective (this.trans hza.symm))
          have hzu0 : (z u).succ.succ ≠ p0 := Fin.succ_ne_zero _
          have hzu1 : (z u).succ.succ ≠ p1 := fun h => Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
          simp only [Perm.mul_apply, z0, y', z', h0,
            swap_apply_of_ne_of_ne hu'b hu'1, swap_apply_of_ne_of_ne hu'b hu'0,
            swap_apply_of_ne_of_ne hu'a hu'1, swap_apply_of_ne_of_ne hzub hzu0,
            swap_apply_of_ne_of_ne hzu0 hzu1, ext0_succ]
  rw [mul_assoc, hyz_eq]
  calc (swap b' p0 * swap a' p1 * x0) * (x0⁻¹ * swap a' p1 * swap b' p0)
      = swap b' p0 * swap a' p1 * (x0 * x0⁻¹) * swap a' p1 * swap b' p0 := by group
    _ = swap b' p0 * (swap a' p1 * swap a' p1) * swap b' p0 := by simp [mul_assoc]
    _ = 1 := by simp

private lemma subdiv_z2_add_y2_trans {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {a b : Fin d} (hab : a ≠ b) (hza : z a = b) (hzb : z b = a) :
    let p0 : Fin (d + 2) := 0
    let p1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
    let a' : Fin (d + 2) := a.succ.succ
    let b' : Fin (d + 2) := b.succ.succ
    let x0 := ext0 (ext0 x)
    let y0 := ext0 (ext0 y)
    let z0 := ext0 (ext0 z)
    let x' := swap b' p0 * swap a' p1 * x0
    let y' := y0 * swap p0 p1
    let z' := (swap b' p0 * z0 * swap b' p0) * swap b' p1
    Transitive x' y' z' := by
  intro p0 p1 a' b' x0 y0 z0 x' y' z'
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hxyz' : x' * y' * z' = 1 := subdiv_z2_add_y2_alg hxyz hab hza hzb
  rw [transitive_iff_yz hxyz']
  have htr_yz := (transitive_iff_yz hxyz).mp htr
  let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
  have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
  have hz'p0 : z' p0 = a' := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right, ext0_succ, hzb, swap_apply_of_ne_of_ne ha'b' ha'0]
  have hy'p0 : y' p0 = p1 := by
    simp only [y', y0, Perm.mul_apply, swap_apply_left, p1, ext0_succ, ext0_zero]
  have hz'p1 : z' p1 = b' := by
    simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_right, swap_apply_left, ext0_zero]
  have hz'a' : z' a' = p0 := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0,
      ext0_succ, hza, swap_apply_left]
  have hz'b' : z' b' = p1 := by
    simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_left,
      swap_apply_of_ne_of_ne hb'1.symm hp01.symm, ext0_zero, ext0_succ]
  have hstep : ∀ u : Fin d,
      (∃ g ∈ G, g u.succ.succ = (y u).succ.succ) ∧
      (∃ g ∈ G, g u.succ.succ = (z u).succ.succ) := by
    intro u
    have hu0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
    have hu1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
    refine ⟨⟨y', hy', by simp only [y', y0, Perm.mul_apply, swap_apply_of_ne_of_ne hu0 hu1, ext0_succ]⟩, ?_⟩
    by_cases hua : u = a
    · subst hua
      refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
      simp only [Perm.mul_apply, hza]
      change z' (y' (z' a')) = b'
      rw [hz'a', hy'p0, hz'p1]
    · by_cases hub : u = b
      · subst hub
        have hy'p1 : y' p1 = p0 := by
          simp only [y', y0, Perm.mul_apply, swap_apply_right, p0, ext0_zero]
        refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz' hy') hz', ?_⟩
        simp only [Perm.mul_apply, hzb]
        change z' (y' (z' b')) = a'
        rw [hz'b', hy'p1, hz'p0]
      · have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
        have hzub : (z u).succ.succ ≠ b' := fun h =>
          hua (z.injective ((Fin.succ_injective _ (Fin.succ_injective _ h)).trans hza.symm))
        have hzu0 : (z u).succ.succ ≠ p0 := Fin.succ_ne_zero _
        refine ⟨z', hz', ?_⟩
        simp only [z', z0, p0, p1, b', Perm.mul_apply, swap_apply_of_ne_of_ne hu'b hu1,
          swap_apply_of_ne_of_ne hu'b hu0, ext0_succ, swap_apply_of_ne_of_ne hzub hzu0]
  have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
      ∀ u : Fin d, ∃ g ∈ G, g u.succ.succ = (g0 u).succ.succ := by
    intro g0 hg0
    induction hg0 using Subgroup.closure_induction with
    | mem s hs =>
      intro u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact (hstep u).1
      · exact (hstep u).2
    | one => intro u; exact ⟨1, G.one_mem, rfl⟩
    | mul f1 f2 _ _ ih1 ih2 =>
      intro u
      rcases ih2 u with ⟨g2, hg2, h2⟩
      rcases ih1 (f2 u) with ⟨g1, hg1, h1⟩
      exact ⟨g1 * g2, G.mul_mem hg1 hg2, by rw [Perm.mul_apply, h2, h1, Perm.mul_apply]⟩
    | inv f _ ih =>
      intro u
      rcases ih (f⁻¹ u) with ⟨g, hg, h⟩
      refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
      rw [perm_apply_inv] at h
      exact (Perm.inv_eq_iff_eq).mpr h.symm
  have hreach0 : ∀ v : Fin (d + 2), ∃ g ∈ G, g p0 = v := by
    intro v
    refine Fin.cases ⟨1, G.one_mem, rfl⟩ (fun v1 => Fin.cases ⟨y', hy', hy'p0⟩ (fun u => ?_) v1) v
    rcases htr_yz a u with ⟨g0, hg0, hga⟩
    rcases hlift g0 hg0 a with ⟨g, hg, hgg⟩
    exact ⟨g * z', G.mul_mem hg hz', by rw [Perm.mul_apply, hz'p0, hgg, hga]⟩
  intro i j
  rcases hreach0 i with ⟨gi, hgi, hi⟩
  rcases hreach0 j with ⟨gj, hgj, hj⟩
  exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by rw [Perm.mul_apply, ← hi, perm_inv_apply, hj]⟩

private lemma subdiv_z2_add_y2_z {d : ℕ} {z : Perm (Fin d)}
    {a b : Fin d} (hab : a ≠ b) (hza : z a = b) (hzb : z b = a) :
    let p0 : Fin (d + 2) := 0
    let p1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
    let b' : Fin (d + 2) := b.succ.succ
    let z0 := ext0 (ext0 z)
    let z' := (swap b' p0 * z0 * swap b' p0) * swap b' p1
    fullCycleType z' = 2 ::ₘ fullCycleType z ∧ oL z' p0 = 2 ∧
    (∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u) := by
  intro p0 p1 b' z0 z'
  let a' : Fin (d + 2) := a.succ.succ
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  set z1 := swap b' p0 * z0 * swap b' p0
  have hz1_b' : z1 b' = b' := by simp [z1, z0, p0, b', ext0_zero]
  have hz1_p1 : z1 p1 = p1 := by
    simp only [z1, z0, Perm.mul_apply, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
    have hz0p1 : ext0 (ext0 z) p1 = p1 := by simp only [p1, ext0_succ, ext0_zero]
    rw [hz0p1, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
  have hnz1 : ¬ z1.SameCycle b' p1 := by
    intro hsc
    have := orbSet_eq_singleton hz1_b'
    have hmem : p1 ∈ orbSet z1 b' := mem_orbSet.mpr hsc
    rw [this, Finset.mem_singleton] at hmem
    exact hb'1 hmem.symm
  have hoz1_b' : oL z1 b' = 1 := (oL_eq_one_iff z1 b').mpr hz1_b'
  have hoz1_p1 : oL z1 p1 = 1 := (oL_eq_one_iff z1 p1).mpr hz1_p1
  have hfz1 : fullCycleType z1 = fullCycleType z + {1} + {1} := by
    have hinv : swap b' p0 = (swap b' p0)⁻¹ := by simp
    rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], fullCycleType_conj,
      ext0_fullCycleType, ext0_fullCycleType]
  have hfz' : fullCycleType z' = 2 ::ₘ fullCycleType z := by
    have h := fullCycleType_mul_swap z1 hnz1
    rw [hoz1_b', hoz1_p1, hfz1] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h1 : fullCycleType z' + ({1} + {1}) = (2 ::ₘ fullCycleType z) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hz'p0 : z' p0 = a' := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right, ext0_succ, hzb, swap_apply_of_ne_of_ne ha'b' ha'0]
  have hz'a' : z' a' = p0 := by
    simp only [z', z0, p0, p1, a', b', Perm.mul_apply,
      swap_apply_of_ne_of_ne ha'b' ha'1, swap_apply_of_ne_of_ne ha'b' ha'0,
      ext0_succ, hza, swap_apply_left]
  have hoLz'0 : oL z' p0 = 2 := oL_eq_two_of_involution (by rw [hz'p0]; exact ha'0) (by rw [hz'p0, hz'a'])
  refine ⟨hfz', hoLz'0, ?_⟩
  intro u hua hub
  have hu'b : u.succ.succ ≠ b' := fun h => hub (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hu'1 : u.succ.succ ≠ p1 := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have h1 : ¬ z1.SameCycle b' u.succ.succ := by
    intro hsc; have hmem : u.succ.succ ∈ orbSet z1 b' := mem_orbSet.mpr hsc
    rw [orbSet_eq_singleton hz1_b', Finset.mem_singleton] at hmem; exact hu'b hmem
  have h2 : ¬ z1.SameCycle p1 u.succ.succ := by
    intro hsc; have hmem : u.succ.succ ∈ orbSet z1 p1 := mem_orbSet.mpr hsc
    rw [orbSet_eq_singleton hz1_p1, Finset.mem_singleton] at hmem; exact hu'1 hmem
  rw [oL_mul_swap_other z1 h1 h2]
  have hu'0 : u.succ.succ ≠ p0 := Fin.succ_ne_zero _
  have hfix : swap b' p0 u.succ.succ = u.succ.succ := swap_apply_of_ne_of_ne hu'b hu'0
  have hinv : swap b' p0 = (swap b' p0)⁻¹ := by simp
  have hcard : (orbSet z1 u.succ.succ).card = (orbSet z0 u.succ.succ).card := by
    refine Finset.card_bij (fun w _ => swap b' p0 w) ?_ (fun _ _ _ _ h => (swap b' p0).injective h) ?_
    · intro w hw
      rcases mem_orbSet.mp hw with ⟨k, hk⟩
      rw [mem_orbSet]; refine ⟨k, ?_⟩
      rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], conj_zpow,
        Perm.mul_apply, Perm.mul_apply, ← hinv, hfix] at hk
      have := congrArg (swap b' p0) hk
      simpa using this
    · intro w hw
      rcases mem_orbSet.mp hw with ⟨k, hk⟩
      refine ⟨swap b' p0 w, mem_orbSet.mpr ⟨k, ?_⟩, by simp⟩
      rw [show z1 = swap b' p0 * z0 * (swap b' p0)⁻¹ by rw [← hinv], conj_zpow,
        Perm.mul_apply, Perm.mul_apply, ← hinv, hfix, hk]
  change (orbSet z1 u.succ.succ).card = oL z u
  rw [hcard, show (orbSet z0 u.succ.succ).card = oL z0 u.succ.succ from rfl,
    ext0_oL_succ, ext0_oL_succ]

/-- Subdividing a `2`-cycle `(a, b)` of `z` by adding a parallel `(2, 2)` digon edge `(p0, p1)`:
    creates a marked `(2, 2)` edge at `0`, preserves all other cycles of `y` and `z`, and
    extends `x` by `+2` on `a`'s cycle (if `x.SameCycle a b`) or `(+1, +1)` on `a`'s and `b`'s cycles. -/
private lemma subdiv_z2_add_y2 {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {a b : Fin d} (hab : a ≠ b) (hza : z a = b) (hzb : z b = a) :
    let p0 : Fin (d + 2) := 0
    let p1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
    let a' : Fin (d + 2) := a.succ.succ
    let b' : Fin (d + 2) := b.succ.succ
    let x0 := ext0 (ext0 x)
    let y0 := ext0 (ext0 y)
    let z0 := ext0 (ext0 z)
    let x' := swap b' p0 * swap a' p1 * x0
    let y' := y0 * swap p0 p1
    let z' := (swap b' p0 * z0 * swap b' p0) * swap b' p1
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType y' = 2 ::ₘ fullCycleType y ∧
    fullCycleType z' = 2 ::ₘ fullCycleType z ∧
    oL y' p0 = 2 ∧ oL z' p0 = 2 ∧
    (∀ u : Fin d, oL y' u.succ.succ = oL y u) ∧
    (∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u) ∧
    (x.SameCycle a b → fullCycleType x' + {oL x a} = fullCycleType x + {oL x a + 2}) ∧
    (¬ x.SameCycle a b →
      fullCycleType x' + {oL x a, oL x b} = fullCycleType x + {oL x a + 1, oL x b + 1}) := by
  intro p0 p1 a' b' x0 y0 z0 x' y' z'
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have hxyz' : x' * y' * z' = 1 := subdiv_z2_add_y2_alg hxyz hab hza hzb
  have htr' : Transitive x' y' z' := subdiv_z2_add_y2_trans hxyz htr hab hza hzb
  have ⟨hfz', hoLz'0, hoLz'_succ⟩ := subdiv_z2_add_y2_z hab hza hzb
  have hny0 : ¬ y0.SameCycle p0 p1 := fun h => ext0_not_sameCycle_zero (ext0 y) 0 h.symm
  have hoy0 : oL y0 p0 = 1 := ext0_oL_zero (ext0 y)
  have hoy1 : oL y0 p1 = 1 := by rw [show oL y0 p1 = oL (ext0 y) 0 from ext0_oL_succ (ext0 y) 0, ext0_oL_zero]
  have hfy' : fullCycleType y' = 2 ::ₘ fullCycleType y := by
    have h := fullCycleType_mul_swap y0 hny0
    rw [hoy0, hoy1, ext0_fullCycleType, ext0_fullCycleType] at h
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at h
    have h1 : fullCycleType y' + ({1} + {1}) = (2 ::ₘ fullCycleType y) + ({1} + {1}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hoLy'0 : oL y' p0 = 2 := by rw [oL_mul_swap_left y0 hny0, hoy0, hoy1]
  have hoLy'_succ : ∀ u : Fin d, oL y' u.succ.succ = oL y u := by
    intro u
    have h1 : ¬ y0.SameCycle p0 u.succ.succ := fun h => ext0_not_sameCycle_zero (ext0 y) u.succ h.symm
    have h2 : ¬ y0.SameCycle p1 u.succ.succ := fun h =>
      ext0_not_sameCycle_zero y u ((ext0_sameCycle_succ (ext0 y) 0 u.succ).mp h).symm
    rw [oL_mul_swap_other y0 h1 h2, ext0_oL_succ, ext0_oL_succ]
  set x1 := swap a' p1 * x0
  have hnx0 : ¬ x0.SameCycle a' p1 := fun h =>
    ext0_not_sameCycle_zero x a ((ext0_sameCycle_succ (ext0 x) a.succ 0).mp h)
  have hox0_a : oL x0 a' = oL x a := by rw [ext0_oL_succ, ext0_oL_succ]
  have hox0_b : oL x0 b' = oL x b := by rw [ext0_oL_succ, ext0_oL_succ]
  have hox0_p1 : oL x0 p1 = 1 := by rw [ext0_oL_succ, ext0_oL_zero]
  have hfx1 : fullCycleType x1 + {oL x a} = fullCycleType x + {oL x a + 1} + {1} := by
    have h := fullCycleType_swap_mul x0 hnx0
    rw [hox0_a, hox0_p1, ext0_fullCycleType, ext0_fullCycleType] at h
    have hpair : ({oL x a, 1} : Multiset ℕ) = {oL x a} + {1} := rfl
    rw [hpair] at h
    have h1 : (fullCycleType x1 + {oL x a}) + {1} = (fullCycleType x + {oL x a + 1} + {1}) + {1} := by
      rw [add_assoc, h]; abel
    exact add_right_cancel h1
  have hx1_p0 : x1 p0 = p0 := by
    simp only [x1, x0, Perm.mul_apply]
    have hx0p0 : ext0 (ext0 x) p0 = p0 := ext0_zero _
    rw [hx0p0, swap_apply_of_ne_of_ne ha'0.symm hp01]
  have hnx1 : ¬ x1.SameCycle b' p0 := by
    intro hsc; have hmem : b' ∈ orbSet x1 p0 := mem_orbSet.mpr hsc.symm
    rw [orbSet_eq_singleton hx1_p0, Finset.mem_singleton] at hmem; exact hb'0 hmem
  have hox1_p0 : oL x1 p0 = 1 := (oL_eq_one_iff x1 p0).mpr hx1_p0
  have hx'_eq : x' = swap b' p0 * x1 := mul_assoc _ _ _
  have hfx'_step := fullCycleType_swap_mul x1 hnx1
  rw [← hx'_eq, hox1_p0] at hfx'_step
  refine ⟨hxyz', htr', hfy', hfz', hoLy'0, hoLz'0, hoLy'_succ, hoLz'_succ, ?_, ?_⟩
  · intro hsc
    have hsc0 : x0.SameCycle a' b' :=
      (ext0_sameCycle_succ (ext0 x) a.succ b.succ).mpr ((ext0_sameCycle_succ x a b).mpr hsc)
    have hsc1 : x1.SameCycle a' b' := (sameCycle_swap_mul x0 hnx0 b').mpr (Or.inl hsc0)
    have hox1_b : oL x1 b' = oL x a + 1 := by
      rw [← oL_of_sameCycle hsc1, oL_swap_mul_left x0 hnx0, hox0_a, hox0_p1]
    rw [hox1_b] at hfx'_step
    have hpair : ({oL x a + 1, 1} : Multiset ℕ) = {oL x a + 1} + {1} := rfl
    rw [hpair] at hfx'_step
    have h1 : (fullCycleType x' + {oL x a}) + ({oL x a + 1} + {1}) =
        (fullCycleType x + {oL x a + 2}) + ({oL x a + 1} + {1}) := by
      calc (fullCycleType x' + {oL x a}) + ({oL x a + 1} + {1})
          = (fullCycleType x' + ({oL x a + 1} + {1})) + {oL x a} := by abel
        _ = (fullCycleType x1 + {oL x a}) + {oL x a + 1 + 1} := by rw [hfx'_step]; abel
        _ = (fullCycleType x + {oL x a + 2}) + ({oL x a + 1} + {1}) := by
            rw [hfx1, show oL x a + 1 + 1 = oL x a + 2 by omega]; abel
    exact add_right_cancel h1
  · intro hnsc
    have hna : ¬ x0.SameCycle a' b' := fun h =>
      hnsc ((ext0_sameCycle_succ x a b).mp ((ext0_sameCycle_succ (ext0 x) a.succ b.succ).mp h))
    have hnp1 : ¬ x0.SameCycle p1 b' := fun h =>
      ext0_not_sameCycle_zero x b ((ext0_sameCycle_succ (ext0 x) 0 b.succ).mp h).symm
    have hox1_b : oL x1 b' = oL x b := by rw [oL_swap_mul_other x0 hna hnp1, hox0_b]
    rw [hox1_b] at hfx'_step
    have hpair1 : ({oL x b, 1} : Multiset ℕ) = {oL x b} + {1} := rfl
    have hpair2 : ({oL x a, oL x b} : Multiset ℕ) = {oL x a} + {oL x b} := rfl
    have hpair3 : ({oL x a + 1, oL x b + 1} : Multiset ℕ) = {oL x a + 1} + {oL x b + 1} := rfl
    rw [hpair1] at hfx'_step; rw [hpair2, hpair3]
    have h1 : (fullCycleType x' + ({oL x a} + {oL x b})) + {1} =
        (fullCycleType x + ({oL x a + 1} + {oL x b + 1})) + {1} := by
      calc (fullCycleType x' + ({oL x a} + {oL x b})) + {1}
          = (fullCycleType x' + ({oL x b} + {1})) + {oL x a} := by abel
        _ = (fullCycleType x1 + {oL x a}) + {oL x b + 1} := by rw [hfx'_step]; abel
        _ = (fullCycleType x + ({oL x a + 1} + {oL x b + 1})) + {1} := by rw [hfx1]; abel
    exact add_right_cancel h1

/-- Applying `subdiv_z2_add_y2` to a single-cycle `HasR1 d d b (2 ::ₘ cr)` creates a `(2, 2)` edge
    and adds `2` to `b` and `c`. -/
private lemma hasR1Edge_subdiv_z2_create22 {d : ℕ} {b cr : Multiset ℕ}
    (hr : HasR1 d d b (2 ::ₘ cr)) :
    HasR1Edge (d + 2) (d + 2) (2 ::ₘ b) (2 ::ₘ 2 ::ₘ cr) 2 2 := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  have hfx_sing : fullCycleType x = {d} := by simpa using hfx
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self 2 cr) with ⟨a, ha⟩
  set b0 := z a
  have hab : a ≠ b0 := by
    intro heq
    have := (oL_eq_one_iff z a).mpr heq.symm; omega
  have hzb : z b0 = a := by
    have hsub : ({a, b0} : Finset (Fin d)) ⊆ orbSet z a := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rw [hv]; exact self_mem_orbSet z a
      · rw [hv]; exact mem_orbSet.mpr ⟨1, by simp [b0]⟩
    have heq : ({a, b0} : Finset (Fin d)) = orbSet z a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact le_of_eq ha)
    have hzb_mem : z b0 ∈ ({a, b0} : Finset (Fin d)) := by
      rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [b0, pow_two]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzb_mem
    rcases hzb_mem with h | h
    · exact h
    · exact absurd (z.injective h) hab.symm
  rcases subdiv_z2_add_y2 hxyz htr hab rfl hzb with
    ⟨hxyz', htr', hfy', hfz', hoLy0, hoLz0, _, _, hfx_same, _⟩
  have hsc_x : x.SameCycle a b0 := by
    have hoLa : oL x a = d := oL_eq_of_fullCycleType_singleton hfx_sing a
    have huniv : orbSet x a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLa)
    exact mem_orbSet.mp (huniv ▸ Finset.mem_univ b0)
  have hfx_s := hfx_same hsc_x
  rw [oL_eq_of_fullCycleType_singleton hfx_sing a, hfx_sing] at hfx_s
  have hfx' : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) =
      (d + 2) ::ₘ Multiset.replicate (d + 2 - (d + 2)) 1 := by
    have h1 : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) + {d} =
        ({d + 2} : Multiset ℕ) + {d} := by rw [hfx_s, add_comm]
    have h2 := add_right_cancel h1
    simpa using h2
  exact ⟨_, _, _, 0, hxyz', htr', hfx', by rw [hfy', hfy], by rw [hfz', hfz], hoLy0, hoLz0⟩

/-- Applying `subdiv_z2_add_y2` to `HasR1Edge d d (w ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v`
    preserves the marked edge `(w, v)` and adds `2` to both `b` and `c`. -/
private lemma hasR1Edge_subdiv_z2_preserve {d w v : ℕ} {br cr : Multiset ℕ}
    (hr : HasR1Edge d d (w ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v) :
    HasR1Edge (d + 2) (d + 2) (w ::ₘ 2 ::ₘ br) (v ::ₘ 2 ::ₘ 2 ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hfx_sing : fullCycleType x = {d} := by simpa using hfx
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨a, hnz_u, ha⟩
  set b0 := z a
  have hab : a ≠ b0 := fun heq => by have := (oL_eq_one_iff z a).mpr heq.symm; omega
  have hzb : z b0 = a := by
    have hsub : ({a, b0} : Finset (Fin d)) ⊆ orbSet z a := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq
      · rw [hq]; exact self_mem_orbSet z a
      · rw [hq]; exact mem_orbSet.mpr ⟨1, by simp [b0]⟩
    have heq : ({a, b0} : Finset (Fin d)) = orbSet z a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact le_of_eq ha)
    have hzb_mem : z b0 ∈ ({a, b0} : Finset (Fin d)) := by
      rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [b0, pow_two]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzb_mem
    rcases hzb_mem with h | h
    · exact h
    · exact absurd (z.injective h) hab.symm
  have hua : u ≠ a := fun h => hnz_u (h ▸ SameCycle.refl z u)
  have hub : u ≠ b0 := fun h => hnz_u (h ▸ ⟨1, by simpa using hzb⟩)
  rcases subdiv_z2_add_y2 hxyz htr hab rfl hzb with
    ⟨hxyz', htr', hfy', hfz', _, _, hoLy_s, hoLz_s, hfx_same, _⟩
  have hsc_x : x.SameCycle a b0 := by
    have hoLa : oL x a = d := oL_eq_of_fullCycleType_singleton hfx_sing a
    have huniv : orbSet x a = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hoLa)
    exact mem_orbSet.mp (huniv ▸ Finset.mem_univ b0)
  have hfx_s := hfx_same hsc_x
  rw [oL_eq_of_fullCycleType_singleton hfx_sing a, hfx_sing] at hfx_s
  have hfx' : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) =
      (d + 2) ::ₘ Multiset.replicate (d + 2 - (d + 2)) 1 := by
    have h1 : fullCycleType (swap b0.succ.succ 0 * swap a.succ.succ (0 : Fin (d + 1)).succ * ext0 (ext0 x)) + {d} =
        ({d + 2} : Multiset ℕ) + {d} := by rw [hfx_s, add_comm]
    simpa using add_right_cancel h1
  refine ⟨_, _, _, u.succ.succ, hxyz', htr', hfx', ?_, ?_, (hoLy_s u).trans hyu, (hoLz_s u hua hub).trans hzu⟩
  · rw [hfy', hfy, Multiset.cons_swap]
  · rw [hfz', hfz, Multiset.cons_swap]

/-- Generalized genus-raising handle lift: works for any `1 ≤ f ≤ d` and arbitrary `b_rem, c_rem`
    (possibly empty), returning a marked edge `(w + 2, v + 2)` at dart `0`. -/
private lemma hasR1_lift_handle_2_gen {d f w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1 d f (w ::ₘ b_rem) (v ::ₘ c_rem)) :
    HasR1Edge (d + 2) (f + 2) ((w + 2) ::ₘ b_rem) ((v + 2) ::ₘ c_rem) (w + 2) (v + 2) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨u₁, hu₁⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₂, hu₂⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₂ with ⟨e₂, he₂_z, he₂_x⟩
  have hoe₁_y : oL y e₁ = w := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₂_z : oL z e₂ = v := (oL_of_sameCycle he₂_z).symm.trans hu₂
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  rcases lift_opW hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hoLy₁_0, hoLz₁_0, _, _, _, hoLz₁_succ⟩
  set t₁ := swap e₁.succ (0 : Fin (d + 1))
  set ty₁ := swap (y e₁).succ (0 : Fin (d + 1))
  set x₁ := ext0 x * ty₁
  set y₁ := ext0 y * t₁
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
    rw [hoe₁_x, hfx] at hfx₁
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = (w + 1) ::ₘ b_rem := by
    rw [hoe₁_y, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ c_rem := by rw [hfz₁, hfz, multiset_add_singleton]
  have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
  have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ) = f + 1 := by
    have hleft : oL x₁ (y e₁).succ = f + 1 := by
      rw [oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hoe₁_x]
    by_cases heq : e₂ = e₁
    · subst heq
      have hy1_val : y₁ e₂.succ = 0 := by
        show ext0 y (swap e₂.succ 0 e₂.succ) = 0; rw [swap_apply_left, ext0_zero]
      rw [hy1_val]
      have hsc0 : x₁.SameCycle (y e₂).succ 0 :=
        (sameCycle_mul_swap (ext0 x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
      rw [← oL_of_sameCycle hsc0, hleft]
    · have hne : e₂.succ ≠ e₁.succ := fun h => heq (Fin.succ_injective _ h)
      have hy1_val : y₁ e₂.succ = (y e₂).succ := by
        show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
        rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂), ext0_succ]
      rw [hy1_val]
      have hsc_e : (ext0 x).SameCycle (y e₁).succ (y e₂).succ :=
        (ext0_sameCycle_succ x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
      have hsc1 : x₁.SameCycle (y e₁).succ (y e₂).succ :=
        (sameCycle_mul_swap (ext0 x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
      rw [← oL_of_sameCycle hsc1, hleft]
  have hoLz₁_e₂ : oL z₁ e₂.succ = v := (hoLz₁_succ e₂).1.trans hoe₂_z
  rcases lift_opB hxyz₁ htr₁ e₂.succ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoLy₂_0, hoLz₂_0, hz₂_sc0, hz₂_other, _, hy₂_succ⟩
  set t₂ := swap e₂.succ.succ (0 : Fin (d + 2))
  set ty₂ := swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
  set x₂ := ext0 x₁ * ty₂
  set y₂ := ext0 y₁
  set z₂ := t₂ * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
    rw [hoLx₁_ye₂, hfx₁_eq] at hfx₂
    have hsub : d + 2 - (f + 2) = d - f := by omega
    rw [hsub]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ (w + 1) ::ₘ b_rem := by rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ (v + 1) ::ₘ c_rem := by
    rw [hoLz₁_e₂, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
  have hz₂_p₁ := hz₂_other (0 : Fin (d + 1)) hnz₁
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
  have hoLy₂_p₁ : oL y₂ p₁ = w + 1 := by rw [(hy₂_succ 0).1, hoLy₁_0, hoe₁_y]
  have hoLz₂_p₁ : oL z₂ p₁ = 1 := by rw [hz₂_p₁.1, hoLz₁_0]
  have hoLz₂_p₂ : oL z₂ p₂ = v + 1 := by rw [hoLz₂_0, hoLz₁_e₂]
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = (w + 2) ::ₘ b_rem := by
    rw [hoLy₂_p₁, hoLy₂_0, hfy₂_eq] at hfy₃
    have hpair : ({w + 1, 1} : Multiset ℕ) = {w + 1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = (v + 2) ::ₘ c_rem := by
    rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
    have hpair : ({1, v + 1} : Multiset ℕ) = {1} + {v + 1} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 1 + (v + 1) = v + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hoLy₃_p₂ : oL (y₂ * swap p₁ p₂) p₂ = w + 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hoLy₂_0]
  have hoLz₃_p₂ : oL (swap p₁ p₂ * z₂) p₂ = v + 2 := by
    have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
    hoLy₃_p₂, hoLz₃_p₂⟩

/-- Iterate `lift_opA` `t` times on a marked edge `(w, v)` of `HasR1Edge` (preserving `f`, adding `t`
    to `d`, `w`, `v`). -/
private lemma hasR1Edge_lift_opA_iter (t : ℕ) :
    ∀ {d f w v : ℕ} {br cr : Multiset ℕ}, f ≤ d →
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v →
    HasR1Edge (d + t) f ((w + t) ::ₘ br) ((v + t) ::ₘ cr) (w + t) (v + t) := by
  induction t with
  | zero => intro d f w v br cr _ hr; simpa using hr
  | succ t ih =>
    intro d f w v br cr hfd hr
    rcases ih hfd hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
    have hfx_eq : fullCycleType (swap u.succ 0 * ext0 x * swap u.succ 0) =
        f ::ₘ Multiset.replicate (d + t + 1 - f) 1 := by
      rw [hfx', hfx, Multiset.cons_add]
      have hrep : Multiset.replicate (d + t - f) 1 + {1} = Multiset.replicate (d + t + 1 - f) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    have hfy_eq : fullCycleType (swap u.succ 0 * ext0 y) = (w + t + 1) ::ₘ br := by
      rw [hyu, hfy] at hfy'
      exact add_right_cancel (by rw [hfy']; simp only [← Multiset.singleton_add]; abel)
    have hfz_eq : fullCycleType (ext0 z * swap u.succ 0) = (v + t + 1) ::ₘ cr := by
      rw [hzu, hfz] at hfz'
      exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
    exact hasR1Edge_cast (by omega) rfl ⟨_, _, _, u.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
      by rw [(hy_same u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_same u (SameCycle.refl _ _)).1, hzu]; omega⟩

/-- Lift a disjoint cycle pair `(w', v')` by a handle lift (`+2` to `d, f, w', v'`) followed by `t`
    applications of `lift_opA` (`+t` to `d, w', v'`), while preserving a marked edge `(w, v)`. -/
private lemma hasR1Edge_lift_handle_2_opA_preserve (t : ℕ) {d f w v w' v' : ℕ}
    {br cr : Multiset ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) (v ::ₘ v' ::ₘ cr) w v) :
    HasR1Edge (d + 2 + t) (f + 2) (w ::ₘ (w' + 2 + t) ::ₘ br) (v ::ₘ (v' + 2 + t) ::ₘ cr) w v := by
  have hstep0 : ∃ (x y z : Perm (Fin (d + 2))) (u e : Fin (d + 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 ∧
      fullCycleType y = w ::ₘ (w' + 2) ::ₘ br ∧
      fullCycleType z = v ::ₘ (v' + 2) ::ₘ cr ∧
      oL y u = w ∧ oL z u = v ∧ oL y e = w' + 2 ∧ oL z e = v' + 2 ∧
      ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u := by
    rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
    rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₁, hny_u, hu₁⟩
    rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨u₂, hnz_u, hu₂⟩
    rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
    rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₂ with ⟨e₂, he₂_z, he₂_x⟩
    have hoe₁_y : oL y e₁ = w' := (oL_of_sameCycle he₁_y).symm.trans hu₁
    have hoe₂_z : oL z e₂ = v' := (oL_of_sameCycle he₂_z).symm.trans hu₂
    have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
    have hny_e1u : ¬ y.SameCycle e₁ u := fun h => hny_u (he₁_y.trans h).symm
    have hnz_e2u : ¬ z.SameCycle e₂ u := fun h => hnz_u (he₂_z.trans h).symm
    rcases lift_opW hxyz htr e₁ with
      ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hoLy₁_0, hoLz₁_0, hy1_sc0, hy1_other, _, hoLz₁_succ⟩
    set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
    set y₁ := ext0 y * swap e₁.succ (0 : Fin (d + 1))
    set z₁ := ext0 z
    have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d - f) 1 := by
      rw [hoe₁_x, hfx] at hfx₁
      exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
    have hfy₁_eq : fullCycleType y₁ = w ::ₘ (w' + 1) ::ₘ br := by
      rw [hoe₁_y, hfy] at hfy₁
      exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
    have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ v' ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
    have hnx₁ : ¬ (ext0 x).SameCycle (y e₁).succ 0 := ext0_not_sameCycle_zero x (y e₁)
    have hoLx₁_ye₂ : oL x₁ (y₁ e₂.succ) = f + 1 := by
      have hleft : oL x₁ (y e₁).succ = f + 1 := by
        rw [oL_mul_swap_left (ext0 x) hnx₁, ext0_oL_succ, ext0_oL_zero, hoe₁_x]
      by_cases heq : e₂ = e₁
      · subst heq
        have hy1_val : y₁ e₂.succ = 0 := by
          show ext0 y (swap e₂.succ 0 e₂.succ) = 0; rw [swap_apply_left, ext0_zero]
        rw [hy1_val]
        have hsc0 : x₁.SameCycle (y e₂).succ 0 :=
          (sameCycle_mul_swap (ext0 x) hnx₁ 0).mpr (Or.inr (SameCycle.refl _ 0))
        rw [← oL_of_sameCycle hsc0, hleft]
      · have hne : e₂.succ ≠ e₁.succ := fun h => heq (Fin.succ_injective _ h)
        have hy1_val : y₁ e₂.succ = (y e₂).succ := by
          show ext0 y (swap e₁.succ 0 e₂.succ) = (y e₂).succ
          rw [swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e₂), ext0_succ]
        rw [hy1_val]
        have hsc_e : (ext0 x).SameCycle (y e₁).succ (y e₂).succ :=
          (ext0_sameCycle_succ x (y e₁) (y e₂)).mpr (he₁_x.symm.trans he₂_x)
        have hsc1 : x₁.SameCycle (y e₁).succ (y e₂).succ :=
          (sameCycle_mul_swap (ext0 x) hnx₁ (y e₂).succ).mpr (Or.inl hsc_e)
        rw [← oL_of_sameCycle hsc1, hleft]
    have hoLz₁_e₂ : oL z₁ e₂.succ = v' := (hoLz₁_succ e₂).1.trans hoe₂_z
    rcases lift_opB hxyz₁ htr₁ e₂.succ with
      ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hoLy₂_0, hoLz₂_0, hz₂_sc0, hz₂_other, _, hy₂_succ⟩
    set x₂ := ext0 x₁ * swap (y₁ e₂.succ).succ (0 : Fin (d + 2))
    set y₂ := ext0 y₁
    set z₂ := swap e₂.succ.succ (0 : Fin (d + 2)) * ext0 z₁
    have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
      rw [hoLx₁_ye₂, hfx₁_eq] at hfx₂
      rw [show d + 2 - (f + 2) = d - f by omega]
      exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
    have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ w ::ₘ (w' + 1) ::ₘ br := by
      rw [hfy₂, hfy₁_eq, multiset_add_singleton]
    have hfz₂_eq : fullCycleType z₂ = 1 ::ₘ v ::ₘ (v' + 1) ::ₘ cr := by
      rw [hoLz₁_e₂, hfz₁_eq] at hfz₂
      exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
    set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
    set p₂ : Fin (d + 2) := 0
    have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
    have hnz₁ : ¬ z₁.SameCycle e₂.succ 0 := ext0_not_sameCycle_zero z e₂
    have hz₂_p₁ := hz₂_other (0 : Fin (d + 1)) hnz₁
    have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz₂_sc0.trans hsc.symm)
    have hoLy₂_p₁ : oL y₂ p₁ = w' + 1 := by rw [(hy₂_succ 0).1, hoLy₁_0, hoe₁_y]
    have hoLz₂_p₁ : oL z₂ p₁ = 1 := by rw [hz₂_p₁.1, hoLz₁_0]
    have hoLz₂_p₂ : oL z₂ p₂ = v' + 1 := by rw [hoLz₂_0, hoLz₁_e₂]
    rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
    have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = w ::ₘ (w' + 2) ::ₘ br := by
      rw [hoLy₂_p₁, hoLy₂_0, hfy₂_eq] at hfy₃
      have hpair : ({w' + 1, 1} : Multiset ℕ) = {w' + 1} + {1} := rfl
      rw [hpair] at hfy₃
      exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
    have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = v ::ₘ (v' + 2) ::ₘ cr := by
      rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
      have hpair : ({1, v' + 1} : Multiset ℕ) = {1} + {v' + 1} := rfl
      rw [hpair] at hfz₃
      exact add_right_cancel (by rw [hfz₃, show 1 + (v' + 1) = v' + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
    have hny₂_p1u : ¬ y₂.SameCycle p₁ u.succ.succ := by
      intro hsc
      have h1 : y₁.SameCycle 0 u.succ := ((hy₂_succ 0).2 u.succ).mp hsc
      exact (hy1_other u hny_e1u).2 (hy1_sc0.trans h1)
    have hny₂_p2u : ¬ y₂.SameCycle p₂ u.succ.succ := fun h => ext0_not_sameCycle_zero y₁ u.succ h.symm
    have hnz1_e2u : ¬ z₁.SameCycle e₂.succ u.succ := fun h => hnz_e2u ((hoLz₁_succ e₂).2 u |>.mp h)
    have hnz₂_u := hz₂_other u.succ hnz1_e2u
    have hnz₂_p1u : ¬ z₂.SameCycle p₁ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_swap_zero_mul_iff z₁ e₂.succ 0 u.succ).mp hsc
      exact ext0_not_sameCycle_zero z u h1.symm
    have hnz₂_p2u : ¬ z₂.SameCycle p₂ u.succ.succ := fun h => hnz₂_u.2 (hz₂_sc0.trans h)
    have hoLy₃_u : oL (y₂ * swap p₁ p₂) u.succ.succ = w := by
      rw [oL_mul_swap_other y₂ hny₂_p1u hny₂_p2u, (hy₂_succ u.succ).1, (hy1_other u hny_e1u).1, hyu]
    have hoLz₃_u : oL (swap p₁ p₂ * z₂) u.succ.succ = v := by
      rw [oL_swap_mul_other z₂ hnz₂_p1u hnz₂_p2u, hnz₂_u.1, (hoLz₁_succ u).1, hzu]
    have hoLy₃_p2 : oL (y₂ * swap p₁ p₂) p₂ = w' + 2 := by
      have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hoLy₂_0]
    have hoLz₃_p2 : oL (swap p₁ p₂ * z₂) p₂ = v' + 2 := by
      have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
    have hny₃_p2u : ¬ (y₂ * swap p₁ p₂).SameCycle p₂ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rcases (sameCycle_mul_swap y₂ hny₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
      · exact hny₂_p1u ha
      · exact hny₂_p2u hb
    have hnz₃_p2u : ¬ (swap p₁ p₂ * z₂).SameCycle p₂ u.succ.succ := by
      intro hsc
      have h1 := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
      rcases (sameCycle_swap_mul z₂ hnz₂ u.succ.succ).mp (h1.trans hsc) with ha | hb
      · exact hnz₂_p1u ha
      · exact hnz₂_p2u hb
    exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, u.succ.succ, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
      hoLy₃_u, hoLz₃_u, hoLy₃_p2, hoLz₃_p2, hny₃_p2u, hnz₃_p2u⟩
  have hiter : ∀ k : ℕ, ∃ (x y z : Perm (Fin (d + 2 + k))) (u e : Fin (d + 2 + k)),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (f + 2) ::ₘ Multiset.replicate (d + 2 + k - (f + 2)) 1 ∧
      fullCycleType y = w ::ₘ (w' + 2 + k) ::ₘ br ∧
      fullCycleType z = v ::ₘ (v' + 2 + k) ::ₘ cr ∧
      oL y u = w ∧ oL z u = v ∧ oL y e = w' + 2 + k ∧ oL z e = v' + 2 + k ∧
      ¬ y.SameCycle e u ∧ ¬ z.SameCycle e u := by
    intro k
    induction k with
    | zero => simpa using hstep0
    | succ k ih =>
      rcases ih with ⟨x, y, z, u, e, hxyz, htr, hfx, hfy, hfz, hyu, hzu, hye, hze, hny, hnz⟩
      rcases lift_opA hxyz htr e with
        ⟨hxyz', htr', hfx', hfy', hfz', hy_other, hy_same, hz_other, hz_same⟩
      have hfx_eq : fullCycleType (swap e.succ 0 * ext0 x * swap e.succ 0) =
          (f + 2) ::ₘ Multiset.replicate (d + 2 + k + 1 - (f + 2)) 1 := by
        rw [hfx', hfx, Multiset.cons_add]
        have hrep : Multiset.replicate (d + 2 + k - (f + 2)) 1 + {1} =
            Multiset.replicate (d + 2 + k + 1 - (f + 2)) 1 := by
          rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
        rw [hrep]
      have hfy_eq : fullCycleType (swap e.succ 0 * ext0 y) = w ::ₘ (w' + 2 + (k + 1)) ::ₘ br := by
        rw [hye, hfy] at hfy'
        exact add_right_cancel (by rw [hfy', show w' + 2 + (k + 1) = w' + 2 + k + 1 by omega]; simp only [← Multiset.singleton_add]; abel)
      have hfz_eq : fullCycleType (ext0 z * swap e.succ 0) = v ::ₘ (v' + 2 + (k + 1)) ::ₘ cr := by
        rw [hze, hfz] at hfz'
        exact add_right_cancel (by rw [hfz', show v' + 2 + (k + 1) = v' + 2 + k + 1 by omega]; simp only [← Multiset.singleton_add]; abel)
      refine ⟨_, _, _, u.succ, e.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
        (hy_other u hny).1.trans hyu, (hz_other u hnz).1.trans hzu,
        by rw [(hy_same e (SameCycle.refl _ _)).1, hye]; omega,
        by rw [(hz_same e (SameCycle.refl _ _)).1, hze]; omega,
        (hy_other u hny).2, (hz_other u hnz).2⟩
  rcases hiter t with ⟨x, y, z, u, _, hxyz, htr, hfx, hfy, hfz, hyu, hzu, _, _, _, _⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

/-- Generalized single-cycle torus gluing onto `HasR1`, allowing `f = 1` and `b_rem = 0`. -/
private lemma hasR1_glue_torus_gen {d d₂ f w w₂ : ℕ} {b_rem c b₂_rem c₂ : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1 d f (w ::ₘ b_rem) c)
    {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = {d₂})
    (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
    (hfz₂ : fullCycleType z₂ = c₂)
    (hou₂ : oL y₂ u₂ = w₂) :
    HasR1 (d + d₂) (f + d₂) ((w + w₂) ::ₘ (b_rem + b₂_rem)) (c + c₂) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨u₁, hu₁⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  have hoe₁_y : oL y e₁ = w := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  have hox₂ : oL x₂ (y₂ u₂) = d₂ := oL_eq_of_fullCycleType_singleton hfx₂ (y₂ u₂)
  set i₁ := finSumFinEquiv (Sum.inl e₁)
  set i₂ := finSumFinEquiv (Sum.inr u₂)
  set j₁ := finSumFinEquiv (Sum.inl (y e₁))
  set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
  have hnx : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y e₁) (y₂ u₂)
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ e₁ u₂
  have hfx' : fullCycleType (permSum x x₂ * swap j₁ j₂) =
      (f + d₂) ::ₘ Multiset.replicate (d + d₂ - (f + d₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_x, hox₂, hfx, hfx₂] at h
    have hpair : ({f, d₂} : Multiset ℕ) = {f} + {d₂} := rfl
    rw [hpair] at h; rw [show d + d₂ - (f + d₂) = d - f by omega]
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType (permSum y y₂ * swap i₁ i₂) = (w + w₂) ::ₘ (b_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_y, hou₂, hfy, hfy₂] at h
    have hpair : ({w, w₂} : Multiset ℕ) = {w} + {w₂} := rfl
    rw [hpair] at h
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨permSum x x₂ * swap j₁ j₂, permSum y y₂ * swap i₁ i₂, permSum z z₂,
    permSum_glue_alg hxyz hxyz₂ e₁ u₂, permSum_glue_transitive hxyz hxyz₂ htr htr₂ e₁ u₂,
    hfx', hfy', by rw [permSum_fullCycleType, hfz, hfz₂]⟩

/-- Concrete genus-1 torus `T4 = ({4}, {4}, {2, 2})`. -/
private lemma torus_T4_data :
    ∃ (x y z : Perm (Fin 4)) (u : Fin 4),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {4} ∧ fullCycleType y = 4 ::ₘ 0 ∧ fullCycleType z = {2, 2} ∧ oL y u = 4 := by
  let x : Perm (Fin 4) := formPermProd [[0, 1, 2, 3]]
  let y : Perm (Fin 4) := formPermProd [[0, 1, 2, 3]]
  let z : Perm (Fin 4) := formPermProd [[0, 2], [1, 3]]
  have hfx : fullCycleType x = {4} := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3]] : List (List (Fin 4))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  refine ⟨x, y, z, 0, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    hfx, hfx, ?_, oL_eq_of_fullCycleType_singleton hfx 0⟩
  have hc := cycleType_formPermProd ([[0, 2], [1, 3]] : List (List (Fin 4))) (by decide) (by decide) (by decide)
  simp only [fullCycleType, z, hc]; decide

/-- Concrete genus-1 torus `T6 = ({6}, {4, 2}, {2, 2, 2})`. -/
private lemma torus_T6_data :
    ∃ (x y z : Perm (Fin 6)) (u : Fin 6),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {6} ∧ fullCycleType y = 2 ::ₘ {4} ∧ fullCycleType z = {2, 2, 2} ∧ oL y u = 2 := by
  let x : Perm (Fin 6) := formPermProd [[0, 1, 2, 3, 4, 5]]
  let y : Perm (Fin 6) := formPermProd [[0, 3], [1, 2, 4, 5]]
  let z : Perm (Fin 6) := formPermProd [[0, 4], [1, 3], [2, 5]]
  refine ⟨x, y, z, 0, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    ?_, ?_, ?_, oL_eq_two_of_involution (by decide) (by decide)⟩
  · have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 3], [1, 2, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 4], [1, 3], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide

/-- Concrete genus-1 torus `T8 = ({8}, {3, 3, 2}, {2, 2, 2, 2})`. -/
private lemma torus_T8_data :
    ∃ (x y z : Perm (Fin 8)) (u : Fin 8),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = {8} ∧ fullCycleType y = 2 ::ₘ {3, 3} ∧ fullCycleType z = {2, 2, 2, 2} ∧ oL y u = 2 := by
  let x : Perm (Fin 8) := formPermProd [[0, 1, 2, 3, 4, 5, 6, 7]]
  let y : Perm (Fin 8) := formPermProd [[0, 3, 5], [1, 4, 7], [2, 6]]
  let z : Perm (Fin 8) := formPermProd [[0, 4], [1, 5], [2, 7], [3, 6]]
  refine ⟨x, y, z, 2, Equiv.ext (fun v => by fin_cases v <;> decide),
    transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide),
    ?_, ?_, ?_, oL_eq_two_of_involution (by decide) (by decide)⟩
  · have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5, 6, 7]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 3, 5], [1, 4, 7], [2, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  · have hc := cycleType_formPermProd ([[0, 4], [1, 5], [2, 7], [3, 6]] : List (List (Fin 8))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide

/-- Explicit genus-1 base map `T5 = ({5}, {2, 3}, {3, 2})` with marked edge `(2, 3)`. -/
private lemma hasR1Edge_T5_23 : HasR1Edge 5 5 {2, 3} {3, 2} 2 3 := by
  let x : Perm (Fin 5) := formPermProd [[0, 1, 2, 3, 4]]
  let y : Perm (Fin 5) := formPermProd [[0, 2], [1, 3, 4]]
  let z : Perm (Fin 5) := formPermProd [[0, 3], [1, 2, 4]]
  have hxyz : x * y * z = 1 := Equiv.ext (fun v => by fin_cases v <;> decide)
  have htr : Transitive x y z := transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide)
  have hfx : fullCycleType x = 5 ::ₘ Multiset.replicate (5 - 5) 1 := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  have hfy : fullCycleType y = {2, 3} := by
    have hc := cycleType_formPermProd ([[0, 2], [1, 3, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  have hfz : fullCycleType z = {3, 2} := by
    have hc := cycleType_formPermProd ([[0, 3], [1, 2, 4]] : List (List (Fin 5))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide
  have hy2 : oL y 2 = 2 := oL_eq_two_of_involution (by decide) (by decide)
  have hz2 : oL z 2 = 3 := by
    have hmem : oL z 2 ∈ ({3, 2} : Multiset ℕ) := hfz ▸ oL_mem_fullCycleType z 2
    have hne2 : oL z 2 ≠ 2 := by
      intro h2
      have hsub : ({2, z 2} : Finset (Fin 5)) ⊆ orbSet z 2 := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv
        · rw [hv]; exact self_mem_orbSet z 2
        · rw [hv]; exact mem_orbSet.mpr ⟨1, by simp⟩
      have hne : (2 : Fin 5) ≠ z 2 := by decide
      have heq : ({2, z 2} : Finset (Fin 5)) = orbSet z 2 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact le_of_eq h2)
      have hz22 : z (z 2) ∈ ({2, z 2} : Finset (Fin 5)) := by
        rw [heq]; exact mem_orbSet.mpr ⟨2, by simp [pow_two]⟩
      have hne_a : z (z 2) ≠ 2 := by decide
      have hne_b : z (z 2) ≠ z 2 := by decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz22
      exact hz22.elim hne_a hne_b
    simp at hmem; omega
  exact ⟨x, y, z, 2, hxyz, htr, hfx, hfy, hfz, hy2, hz2⟩

/-- Explicit genus-1 base map `T6_33 = ({6}, {2, 2, 2}, {3, 3})` with marked edge `(2, 3)`. -/
private lemma hasR1Edge_T6_33 : HasR1Edge 6 6 {2, 2, 2} {3, 3} 2 3 := by
  let x : Perm (Fin 6) := formPermProd [[0, 1, 2, 3, 4, 5]]
  let y : Perm (Fin 6) := formPermProd [[0, 3], [1, 4], [2, 5]]
  let z : Perm (Fin 6) := formPermProd [[0, 2, 4], [1, 3, 5]]
  have hxyz : x * y * z = 1 := Equiv.ext (fun v => by fin_cases v <;> decide)
  have htr : Transitive x y z := transitive_of_single_cycle_pow (fun k => by fin_cases k <;> decide)
  have hfx : fullCycleType x = 6 ::ₘ Multiset.replicate (6 - 6) 1 := by
    have hc := cycleType_formPermProd ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, x, hc]; decide
  have hfy : fullCycleType y = {2, 2, 2} := by
    have hc := cycleType_formPermProd ([[0, 3], [1, 4], [2, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, y, hc]; decide
  have hfz : fullCycleType z = {3, 3} := by
    have hc := cycleType_formPermProd ([[0, 2, 4], [1, 3, 5]] : List (List (Fin 6))) (by decide) (by decide) (by decide)
    simp only [fullCycleType, z, hc]; decide
  have hy0 : oL y 0 = 2 := oL_eq_two_of_involution (by decide) (by decide)
  have hz0 : oL z 0 = 3 := by
    have hmem : oL z 0 ∈ ({3, 3} : Multiset ℕ) := hfz ▸ oL_mem_fullCycleType z 0
    simp at hmem; omega
  exact ⟨x, y, z, 0, hxyz, htr, hfx, hfy, hfz, hy0, hz0⟩

/-- `lift_opB` on `HasR1`, creating a marked `(1, v + 1)` edge at dart `0`. -/
private lemma hasR1_lift_opB {d f v : ℕ} {b cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1 d f b (v ::ₘ cr)) :
    HasR1Edge (d + 1) (f + 1) (1 ::ₘ b) ((v + 1) ::ₘ cr) 1 (v + 1) := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v cr) with ⟨u₀, hu₀⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hez, hex⟩
  have hoe_z : oL z e = v := (oL_of_sameCycle hez).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  rcases lift_opB hxyz htr e with ⟨hxyz', htr', hfx', hfy', hfz', hoLy0, hoLz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x * swap (y e).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx'; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType (ext0 y) = 1 ::ₘ b := by rw [hfy', hfy, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap e.succ 0 * ext0 z) = (v + 1) ::ₘ cr := by
    rw [hoe_z, hfz] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, 0, hxyz', htr', hfx_eq, hfy_eq, hfz_eq, hoLy0, by rw [hoLz0, hoe_z]⟩

/-- `lift_opB` on `HasR1Edge`, adding `1` to `b` and `+1` to a disjoint `v' ∈ cr`, preserving `(w, v)`. -/
private lemma hasR1Edge_lift_opB_preserve {d f w v v' : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1Edge d f (w ::ₘ br) (v ::ₘ v' ::ₘ cr) w v) :
    HasR1Edge (d + 1) (f + 1) (w ::ₘ 1 ::ₘ br) (v ::ₘ (v' + 1) ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType z u (by rw [hzu, hfz]) with ⟨u₀, hnz_u, hu₀⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hez, hex⟩
  have hoe_z : oL z e = v' := (oL_of_sameCycle hez).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  have hnz_eu : ¬ z.SameCycle e u := fun h => hnz_u (hez.trans h).symm
  rcases lift_opB hxyz htr e with ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, hz_other, _, hy_succ⟩
  have hfx_eq : fullCycleType (ext0 x * swap (y e).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx'; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType (ext0 y) = w ::ₘ 1 ::ₘ br := by
    rw [hfy', hfy, multiset_add_singleton, Multiset.cons_swap]
  have hfz_eq : fullCycleType (swap e.succ 0 * ext0 z) = v ::ₘ (v' + 1) ::ₘ cr := by
    rw [hoe_z, hfz] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, u.succ, hxyz', htr', hfx_eq, hfy_eq, hfz_eq,
    (hy_succ u).1.trans hyu, (hz_other u hnz_eu).1.trans hzu⟩

/-- Composite `lift_opA ∘ lift_opW` on `HasR1`: adds `+2` to `d` and `w`, `+1` to `f`, and `2` to `c`. -/
private lemma hasR1_lift_opWA {d f w : ℕ} {br c : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1 d f (w ::ₘ br) c) :
    HasR1 (d + 2) (f + 1) ((w + 2) ::ₘ br) (2 ::ₘ c) := by
  have h1 := hasR1Edge_symm (hasR1_lift_opB hf1 hfd (hasR1_symm hr))
  have h2 := hasR1Edge_lift_opA_iter 1 (by omega) h1
  rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  exact ⟨x, y, z, hxyz, htr, hfx, by simpa [add_assoc] using hfy, by simpa using hfz⟩

/-- Composite `lift_opA ∘ lift_opW` preserving a disjoint marked edge `(w, v)`. -/
private lemma hasR1Edge_lift_opWA_preserve {d f w v w' : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) (v ::ₘ cr) w v) :
    HasR1Edge (d + 2) (f + 1) (w ::ₘ (w' + 2) ::ₘ br) (v ::ₘ 2 ::ₘ cr) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₀, hny_u, hu₀⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₀ with ⟨e, hey, hex⟩
  have hoe_y : oL y e = w' := (oL_of_sameCycle hey).symm.trans hu₀
  have hoe_x : oL x (y e) = f := (oL_of_sameCycle hex).symm.trans hg
  have hny_eu : ¬ y.SameCycle e u := fun h => hny_u (hey.trans h).symm
  rcases lift_opW hxyz htr e with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, hy1_sc0, hy1_other, _, hz1_succ⟩
  set x₁ := ext0 x * swap (y e).succ (0 : Fin (d + 1))
  set y₁ := ext0 y * swap e.succ (0 : Fin (d + 1))
  set z₁ := ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe_x, hfx] at hfx₁; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = w ::ₘ (w' + 1) ::ₘ br := by
    rw [hoe_y, hfy] at hfy₁
    exact add_right_cancel (by rw [hfy₁]; simp only [← Multiset.singleton_add]; abel)
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ v ::ₘ cr := by rw [hfz₁, hfz, multiset_add_singleton]
  have hny1 : ¬ y₁.SameCycle 0 u.succ := fun h => (hy1_other u hny_eu).2 (hy1_sc0.trans h)
  have hnz1 : ¬ z₁.SameCycle 0 u.succ := fun h => ext0_not_sameCycle_zero z u h.symm
  rcases lift_opA hxyz₁ htr₁ 0 with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_other, _, hz2_other, _⟩
  have hfx₂_eq : fullCycleType (swap (0 : Fin (d + 1)).succ 0 * ext0 x₁ * swap (0 : Fin (d + 1)).succ 0) =
      (f + 1) ::ₘ Multiset.replicate (d + 2 - (f + 1)) 1 := by
    rw [hfx₂, hfx₁_eq, Multiset.cons_add]
    have hrep : Multiset.replicate (d + 1 - (f + 1)) 1 + {1} = Multiset.replicate (d + 2 - (f + 1)) 1 := by
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep]
  have hfy₂_eq : fullCycleType (swap (0 : Fin (d + 1)).succ 0 * ext0 y₁) = w ::ₘ (w' + 2) ::ₘ br := by
    rw [hy1_0, hoe_y, hfy₁_eq] at hfy₂
    exact add_right_cancel (by rw [hfy₂, show w' + 1 + 1 = w' + 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  have hfz₂_eq : fullCycleType (ext0 z₁ * swap (0 : Fin (d + 1)).succ 0) = v ::ₘ 2 ::ₘ cr := by
    rw [hz1_0, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂]; simp only [← Multiset.singleton_add]; abel)
  exact ⟨_, _, _, u.succ.succ, hxyz₂, htr₂, hfx₂_eq, hfy₂_eq, hfz₂_eq,
    (hy2_other u.succ hny1).1.trans ((hy1_other u hny_eu).1.trans hyu),
    (hz2_other u.succ hnz1).1.trans ((hz1_succ u).1.trans hzu)⟩

/-- Construct a marked `(2, v)` edge for `v ≥ 4` from `HasR1 d f br (1 ::ₘ (v - 3) ::ₘ cr)` via
    two `lift_opB` steps and `raise_genus_merge_yz`. -/
private lemma hasR1Edge_w2_ge4 {d f v : ℕ} {br cr : Multiset ℕ}
    (hf1 : 1 ≤ f) (hfd : f ≤ d) (hv4 : 4 ≤ v)
    (hr : HasR1 d f br (1 ::ₘ (v - 3) ::ₘ cr)) :
    HasR1Edge (d + 2) (f + 2) (2 ::ₘ br) (v ::ₘ cr) 2 v := by
  rcases hr with ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self 1 _) with ⟨u₁, hu₁⟩
  rcases exists_face_dart_z_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_z, he₁_x⟩
  have hoe₁_z : oL z e₁ = 1 := (oL_of_sameCycle he₁_z).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  rcases lift_opB hxyz htr e₁ with
    ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  set x₁ := ext0 x * swap (y e₁).succ (0 : Fin (d + 1))
  set y₁ := ext0 y
  set z₁ := swap e₁.succ (0 : Fin (d + 1)) * ext0 z
  have hfx₁_eq : fullCycleType x₁ = (f + 1) ::ₘ Multiset.replicate (d + 1 - (f + 1)) 1 := by
    rw [hoe₁_x, hfx] at hfx₁; rw [show d + 1 - (f + 1) = d - f by omega]
    exact add_right_cancel (by rw [hfx₁]; simp only [← Multiset.singleton_add]; abel)
  have hfy₁_eq : fullCycleType y₁ = 1 ::ₘ br := by rw [hfy₁, hfy, multiset_add_singleton]
  have hfz₁_eq : fullCycleType z₁ = 2 ::ₘ (v - 3) ::ₘ cr := by
    rw [hoe₁_z, hfz] at hfz₁
    exact add_right_cancel (by rw [hfz₁]; simp only [← Multiset.singleton_add]; abel)
  have hz1_0_eq : oL z₁ 0 = 2 := by rw [hz1_0, hoe₁_z]
  rcases exists_mem_oL_of_mem_fullCycleType (hfx₁_eq ▸ Multiset.mem_cons_self (f + 1) _) with ⟨g₁, hg₁⟩
  rcases exists_other_elem_of_fullCycleType z₁ 0 (by rw [hz1_0_eq, hfz₁_eq]) with ⟨u₂, hnz₁_0, hu₂⟩
  rcases exists_face_dart_z_gen hxyz₁ htr₁ (by omega) hfx₁_eq hg₁ u₂ with ⟨e₂, he₂_z, he₂_x⟩
  have hoe₂_z : oL z₁ e₂ = v - 3 := (oL_of_sameCycle he₂_z).symm.trans hu₂
  have hoe₂_x : oL x₁ (y₁ e₂) = f + 1 := (oL_of_sameCycle he₂_x).symm.trans hg₁
  have hnz₁_e20 : ¬ z₁.SameCycle e₂ 0 := fun h => hnz₁_0 (he₂_z.trans h).symm
  rcases lift_opB hxyz₁ htr₁ e₂ with
    ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_0, hz2_0, hz2_sc0, hz2_other, _, hy2_succ⟩
  set x₂ := ext0 x₁ * swap (y₁ e₂).succ (0 : Fin (d + 2))
  set y₂ := ext0 y₁
  set z₂ := swap e₂.succ (0 : Fin (d + 2)) * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ = (f + 2) ::ₘ Multiset.replicate (d + 2 - (f + 2)) 1 := by
    rw [hoe₂_x, hfx₁_eq] at hfx₂; rw [show d + 2 - (f + 2) = d + 1 - (f + 1) by omega]
    exact add_right_cancel (by rw [hfx₂]; simp only [← Multiset.singleton_add]; abel)
  have hfy₂_eq : fullCycleType y₂ = 1 ::ₘ 1 ::ₘ br := by rw [hfy₂, hfy₁_eq, multiset_add_singleton]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ (v - 2) ::ₘ cr := by
    rw [hoe₂_z, hfz₁_eq] at hfz₂
    exact add_right_cancel (by rw [hfz₂, show v - 3 + 1 = v - 2 by omega]; simp only [← Multiset.singleton_add]; abel)
  set p₁ : Fin (d + 2) := (0 : Fin (d + 1)).succ
  set p₂ : Fin (d + 2) := 0
  have hny₂ : ¬ y₂.SameCycle p₁ p₂ := ext0_not_sameCycle_zero y₁ 0
  have hz₂_p₁ := hz2_other 0 hnz₁_e20
  have hnz₂ : ¬ z₂.SameCycle p₁ p₂ := fun hsc => hz₂_p₁.2 (hz2_sc0.trans hsc.symm)
  have hoLy₂_p₁ : oL y₂ p₁ = 1 := by rw [(hy2_succ 0).1, hy1_0]
  have hoLz₂_p₁ : oL z₂ p₁ = 2 := by rw [hz₂_p₁.1, hz1_0_eq]
  have hoLz₂_p₂ : oL z₂ p₂ = v - 2 := by rw [hz2_0, hoe₂_z]; omega
  rcases raise_genus_merge_yz hxyz₂ htr₂ hny₂ hnz₂ with ⟨hxyz₃, htr₃, hfy₃, hfz₃⟩
  have hfy₃_eq : fullCycleType (y₂ * swap p₁ p₂) = 2 ::ₘ br := by
    rw [hoLy₂_p₁, hy2_0, hfy₂_eq] at hfy₃
    have hpair : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hpair] at hfy₃
    exact add_right_cancel (by rw [hfy₃]; simp only [← Multiset.singleton_add]; abel)
  have hfz₃_eq : fullCycleType (swap p₁ p₂ * z₂) = v ::ₘ cr := by
    rw [hoLz₂_p₁, hoLz₂_p₂, hfz₂_eq] at hfz₃
    have hpair : ({2, v - 2} : Multiset ℕ) = {2} + {v - 2} := rfl
    rw [hpair] at hfz₃
    exact add_right_cancel (by rw [hfz₃, show 2 + (v - 2) = v by omega]; simp only [← Multiset.singleton_add]; abel)
  have hoLy₃_0 : oL (y₂ * swap p₁ p₂) p₂ = 2 := by
    have hsc := (sameCycle_mul_swap y₂ hny₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left y₂ hny₂, hoLy₂_p₁, hy2_0]
  have hoLz₃_0 : oL (swap p₁ p₂ * z₂) p₂ = v := by
    have hsc := (sameCycle_swap_mul z₂ hnz₂ p₂).mpr (Or.inr (SameCycle.refl _ p₂))
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left z₂ hnz₂, hoLz₂_p₁, hoLz₂_p₂]; omega
  exact ⟨x₂, y₂ * swap p₁ p₂, swap p₁ p₂ * z₂, p₂, hxyz₃, htr₃, hfx₂_eq, hfy₃_eq, hfz₃_eq,
    hoLy₃_0, hoLz₃_0⟩

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3, 4}`. -/
private lemma multiset_card_sum_1234_u {b : Multiset ℕ}
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hb_le4 : ∀ x ∈ b, x ≤ 4) :
    b.card = b.count 1 + b.count 2 + b.count 3 + b.count 4 ∧
    b.sum = b.count 1 + 2 * b.count 2 + 3 * b.count 3 + 4 * b.count 4 := by
  have hpart := (Multiset.filter_add_not (2 ≤ ·) b).symm
  have hlt : b.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (b.count 1) 1 := by
    ext x; rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with hx2
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := hbpos x hm; omega)
  rcases multiset_card_sum_234
      (fun x hx => (Multiset.mem_filter.mp hx).2)
      (fun x hx => hb_le4 x (Multiset.mem_filter.mp hx).1) with ⟨hge_c, hge_s⟩
  have hcnt_f : ∀ v, 2 ≤ v → (b.filter (2 ≤ ·)).count v = b.count v := fun v hv => by
    rw [Multiset.count_filter]; simp [hv]
  rw [hcnt_f 2 (by decide), hcnt_f 3 (by decide), hcnt_f 4 (by decide)] at hge_c hge_s
  have hc_eq := congrArg Multiset.card hpart
  have hs_eq := congrArg Multiset.sum hpart
  rw [hlt] at hc_eq hs_eq
  simp only [Multiset.card_add, Multiset.card_replicate, Multiset.sum_add,
    Multiset.sum_replicate, smul_eq_mul, mul_one] at hc_eq hs_eq
  rw [hge_c] at hc_eq; rw [hge_s] at hs_eq
  exact ⟨by omega, by omega⟩

/-- Star case (`|b| = 1`) of universal `HasR1` for all `h ≥ 0`, `1 ≤ f ≤ d`. -/
private lemma hasR1_star_left (h : ℕ) :
    ∀ {d f : ℕ} {c : Multiset ℕ},
    1 ≤ f → f ≤ d → c ≠ 0 → (∀ y ∈ c, 1 ≤ y) → c.sum = d →
    1 + c.card + 2 * h = f + 1 → HasR1 d f {d} c := by
  induction h with
  | zero =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    have hg_le : ({d} + c).gcd * c.card ≤ d := by
      have hge : ∀ y ∈ c, ({d} + c).gcd ≤ y := fun y hy =>
        dvd_le_of_pos (hcpos y hy) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hy)))
      have := multiset_sum_ge_mul_card hge
      rw [hcsum, mul_comm] at this; exact this
    have hmt := universal_multiTree (({d} : Multiset ℕ).card + c.card) rfl (Multiset.singleton_ne_zero _) hc0
      (by intro x hx; rw [Multiset.mem_singleton.mp hx]; clear * - hf1 hfd; omega) hcpos (by simp) hcsum
      (by simp only [Multiset.card_singleton]; simpa [show 1 + c.card - 1 = c.card by clear * -; omega] using hg_le)
    exact hasR1_cast rfl (by simp only [Multiset.card_singleton]; clear * - hrh; omega) (hasR1_of_multiTree hmt)
  | succ h ih =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    by_cases hge3 : ∃ v ∈ c, 3 ≤ v
    · rcases hge3 with ⟨v, hv_mem, hv3⟩
      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_mem
      have hc'pos : ∀ y ∈ (v - 2) ::ₘ cr, 1 ≤ y := fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · clear * - hv3; omega
        · exact hcpos y (Multiset.mem_cons_of_mem hy')
      have hc'sum : ((v - 2) ::ₘ cr).sum = d - 2 := by
        rw [Multiset.sum_cons] at hcsum ⊢; clear * - hcsum hv3; omega
      have hprev := ih (d := d - 2) (f := f - 2) (c := (v - 2) ::ₘ cr)
        (by rw [Multiset.card_cons] at hrh; clear * - hrh; omega) (by clear * - hfd; omega)
        Multiset.cons_ne_zero hc'pos hc'sum
        (by rw [Multiset.card_cons] at hrh ⊢; clear * - hrh; omega)
      have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (w := d - 2) (v := v - 2) (b_rem := 0) (c_rem := cr)
        (by rw [Multiset.card_cons] at hrh; clear * - hrh; omega) (by clear * - hfd; omega) hprev
      rcases hl with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
      have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hcsum; clear * - hcsum hv3; omega
      have hf2 : f - 2 + 2 = f := by rw [Multiset.card_cons] at hrh; clear * - hrh; omega
      have hv2 : v - 2 + 2 = v := by clear * - hv3; omega
      exact hasR1_cast hd2 hf2 ⟨x, y, z, hxyz, htr, hfx, by simpa [hd2] using hfy, by simpa [hv2] using hfz⟩
    · push Not at hge3
      have hcle2 : ∀ y ∈ c, y ≤ 2 := fun y hy => by have := hge3 y hy; clear * - this; omega
      have hcs := multiset_card_sum_12 hcpos hcle2
      have hk2 : 2 ≤ c.count 2 := by clear * - hcs hcsum hfd hrh; omega
      rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) hk2 with ⟨c', hc'_eq⟩
      have hc'_card : c'.card + 2 = c.card := by
        have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this
        clear * - this; omega
      have hc'_sum : c'.sum + 4 = d := by
        have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; clear * - this; omega
      by_cases hc'0 : c' = 0
      · subst hc'0
        have hd4 : d = 4 := by simpa using hc'_sum.symm
        have hf4 : f = 4 := by
          have : c.card = 2 := by simpa using hc'_card.symm
          clear * - hfd hrh hd4 this; omega
        rcases torus_T4_data with ⟨x₂, y₂, z₂, _, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _⟩
        have hrep : c = {2, 2} := by simpa using hc'_eq
        exact hasR1_cast hd4.symm hf4.symm ⟨x₂, y₂, z₂, hxyz₂, htr₂, by simpa using hfx₂,
          by simpa [hd4] using hfy₂, hrep ▸ hfz₂⟩
      · have hc'pos : ∀ y ∈ c', 1 ≤ y := fun y hy => hcpos y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))
        have hc'c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'0
        have hprev := ih (d := d - 4) (f := f - 4) (c := c')
          (by clear * - hrh hc'_card hc'c1; omega) (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega)
          hc'0 hc'pos (by clear * - hc'_sum; omega) (by clear * - hrh hc'_card; omega)
        rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
        have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4) (w := d - 4) (b_rem := 0)
          (by clear * - hrh hc'_card hc'c1; omega)
          (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega) hprev
          u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
        have hd4 : d - 4 + 4 = d := by clear * - hc'_sum; omega
        have hf4 : f - 4 + 4 = f := by clear * - hrh hc'_card hc'c1; omega
        have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
        have hres := hasR1_cast hd4 hf4 hgl
        rw [hd4, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
        exact hres

private lemma hasR1_h1_c_le2_T4 {d f w : ℕ} {b c : Multiset ℕ}
    (hfd : f ≤ d) (hb2 : 2 ≤ b.card)
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hc12 : ∀ y ∈ c, 1 ≤ y ∧ y ≤ 2)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hrh : b.card + c.card + 2 = f + 1)
    (hcs : c.card = c.count 1 + c.count 2 ∧ c.sum = c.count 1 + 2 * c.count 2)
    (hk_eq : c.count 2 = b.card + (d - f) + 1)
    (hodd : ∃ u ∈ b + c, Odd u) (hw_mem : w ∈ b) (hw5 : 5 ≤ w) :
    HasR1 d f b c := by
  obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
  have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
  rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) (by clear * - hk3; omega) with ⟨c', hc'_eq⟩
  have h2c' : 2 ∈ c' := Multiset.count_pos.mp (by
    have := congrArg (Multiset.count 2) hc'_eq
    simp only [Multiset.count_add, Multiset.count_replicate_self] at this; clear * - this hk3; omega)
  have hodd' : ∃ u ∈ ((w - 4) ::ₘ br) + c', Odd u := by
    rcases hodd with ⟨u, hu_mem, hu_odd⟩
    rcases Multiset.mem_add.mp hu_mem with hub | huc
    · rcases Multiset.mem_cons.mp hub with huw | hub'
      · rw [huw] at hu_odd
        exact ⟨w - 4, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
          by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 2, by clear * - hm hw5; omega⟩⟩
      · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
    · rw [hc'_eq] at huc
      rcases Multiset.mem_add.mp huc with h2 | huc'
      · have h2e := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; clear * - h2e hm; omega
      · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
  have hgcd1 : (((w - 4) ::ₘ br) + c').gcd = 1 := by
    rcases hodd' with ⟨u, hu_m, hu_o⟩
    exact multiset_gcd_eq_one_of_mem_two_odd (Multiset.mem_add.mpr (Or.inr h2c')) hu_m hu_o
  have hc'_card : c'.card + 2 = c.card := by
    have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this
    clear * - this; omega
  have hc'_sum : c'.sum + 4 = d := by
    have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; clear * - this; omega
  have hmt := universal_multiTree (((w - 4) ::ₘ br).card + c'.card) (d := d - 4) rfl
    Multiset.cons_ne_zero (multiset_ne_zero_of_mem h2c')
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw5; omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
    (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
    (by rw [Multiset.sum_cons] at hbsum ⊢; clear * - hbsum hw5; omega) (by clear * - hc'_sum; omega)
    (by rw [hgcd1, one_mul, Multiset.card_cons] at *; clear * - hrh hc'_card hfd hc'_sum; omega)
  rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
  have hr0 : HasR1 (d - 4) (f - 4) ((w - 4) ::ₘ br) c' :=
    hasR1_cast rfl (by rw [Multiset.card_cons] at hrh ⊢; clear * - hrh hc'_card; omega)
      (hasR1_of_multiTree hmt)
  have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
    (by clear * - hrh hb2 hcs hk_eq; omega)
    (by clear * - hfd hrh hb2 hcs hk_eq; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
  have hres := hasR1_cast (d' := d) (f' := f) (by clear * - hc'_sum; omega)
    (by clear * - hrh hb2 hcs hk_eq; omega) hgl
  have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
  rw [show w - 4 + 4 = w by clear * - hw5; omega, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
  exact hres

private lemma hasR1_h1_c_le2_T8 {d f : ℕ} {b c : Multiset ℕ}
    (hfd : f ≤ d)
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hc12 : ∀ y ∈ c, 1 ≤ y ∧ y ≤ 2)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hrh : b.card + c.card + 2 = f + 1)
    (hk_eq : c.count 2 = b.card + (d - f) + 1)
    (hb_cs : b.card = b.count 1 + b.count 2 + b.count 3 + b.count 4 ∧
      b.sum = b.count 1 + 2 * b.count 2 + 3 * b.count 3 + 4 * b.count 4)
    (hb3 : 3 ≤ b.count 3) :
    HasR1 d f b c := by
  rcases multiset_sub_replicate (m := b) (v := 3) (k := 3) hb3 with ⟨br, hbr_eq⟩
  have hk4 : 4 ≤ c.count 2 := by
    have : 3 ≤ b.card := by clear * - hb_cs hb3; omega
    clear * - hk_eq this; omega
  rcases multiset_sub_replicate (m := c) (v := 2) (k := 4) hk4 with ⟨c', hc'_eq⟩
  have hbr_card : br.card + 3 = b.card := by
    have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this
    clear * - this; omega
  have hbr_sum : br.sum + 9 = d := by
    have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; clear * - this; omega
  have hc'_card : c'.card + 4 = c.card := by
    have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this
    clear * - this; omega
  have hc'_sum : c'.sum + 8 = d := by
    have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; clear * - this; omega
  have hc'_ne : c' ≠ 0 := by
    intro h0; subst h0; simp only [Multiset.sum_zero, zero_add] at hc'_sum; clear * - hc'_sum hbr_sum; omega
  have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
  have hgcd1 : ((1 ::ₘ br) + c').gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 br)))
  have hmt := universal_multiTree ((1 ::ₘ br).card + c'.card) (d := d - 8) rfl
    Multiset.cons_ne_zero hc'_ne
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h; omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
    (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
    (by rw [Multiset.sum_cons]; clear * - hbr_sum; omega) (by clear * - hc'_sum; omega)
    (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
  rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
  have hr0 : HasR1 (d - 8) (f - 8) (1 ::ₘ br) c' :=
    hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
      (hasR1_of_multiTree hmt)
  have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
    (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
    (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
  have hres := hasR1_cast (d' := d) (f' := f) (by clear * - hc'_sum; omega)
    (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
  have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
  have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
  rw [show (1 + 2) ::ₘ (br + {3, 3}) = b by rw [hbr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
    show c' + {2, 2, 2, 2} = c by rw [add_comm, ← hrep4, ← hc'_eq]] at hres
  exact hres

private lemma hasR1_h1_c_le2_T6 {d f : ℕ} {b c : Multiset ℕ}
    (hfd : f ≤ d) (hb2 : 2 ≤ b.card)
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hc12 : ∀ y ∈ c, 1 ≤ y ∧ y ≤ 2)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hrh : b.card + c.card + 2 = f + 1)
    (hk_eq : c.count 2 = b.card + (d - f) + 1)
    (hodd : ∃ u ∈ b + c, Odd u) (hb4 : 2 ≤ b.count 4) :
    HasR1 d f b c := by
  rcases multiset_sub_replicate (m := b) (v := 4) (k := 2) hb4 with ⟨br, hbr_eq⟩
  have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
  rcases multiset_sub_replicate (m := c) (v := 2) (k := 3) hk3 with ⟨c', hc'_eq⟩
  have hbr_card : br.card + 2 = b.card := by
    have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this
    clear * - this; omega
  have hbr_sum : br.sum + 8 = d := by
    have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; clear * - this; omega
  have hc'_card : c'.card + 3 = c.card := by
    have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this
    clear * - this; omega
  have hc'_sum : c'.sum + 6 = d := by
    have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; clear * - this; omega
  have hodd' : ∃ u ∈ (2 ::ₘ br) + c', Odd u := by
    rcases hodd with ⟨u, hu_mem, hu_odd⟩
    rcases Multiset.mem_add.mp hu_mem with hub | huc
    · rw [hbr_eq] at hub
      rcases Multiset.mem_add.mp hub with h4 | hub'
      · have h4e := (Multiset.mem_replicate.mp h4).2; rcases hu_odd with ⟨m, hm⟩; clear * - h4e hm; omega
      · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
    · rw [hc'_eq] at huc
      rcases Multiset.mem_add.mp huc with h2 | huc'
      · have h2e := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; clear * - h2e hm; omega
      · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
  have hgcd1 : ((2 ::ₘ br) + c').gcd = 1 := by
    rcases hodd' with ⟨u, hu_m, hu_o⟩
    exact multiset_gcd_eq_one_of_mem_two_odd
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 br))) hu_m hu_o
  have hc'_ne : c' ≠ 0 := by
    intro h0; subst h0; simp only [Multiset.sum_zero, zero_add] at hc'_sum; clear * - hc'_sum hbr_sum; omega
  have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
  have hmt := universal_multiTree ((2 ::ₘ br).card + c'.card) (d := d - 6) rfl
    Multiset.cons_ne_zero hc'_ne
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h; omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
    (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
    (by rw [Multiset.sum_cons]; clear * - hbr_sum; omega) (by clear * - hc'_sum; omega)
    (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
  rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
  have hr0 : HasR1 (d - 6) (f - 6) (2 ::ₘ br) c' :=
    hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
      (hasR1_of_multiTree hmt)
  have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
    (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
    (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
  have hres := hasR1_cast (d' := d) (f' := f) (by clear * - hc'_sum; omega)
    (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
  have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
  have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
  rw [show (2 + 2) ::ₘ (br + {4}) = b by rw [hbr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
    show c' + {2, 2, 2} = c by rw [add_comm, ← hrep3_2, ← hc'_eq]] at hres
  exact hres

private lemma hasR1_h1_c_le2_odd_rem {d f : ℕ} {b c : Multiset ℕ}
    (hfd : f ≤ d) (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hc12 : ∀ y ∈ c, 1 ≤ y ∧ y ≤ 2)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hrh : b.card + c.card + 2 = f + 1)
    (hcs : c.card = c.count 1 + c.count 2 ∧ c.sum = c.count 1 + 2 * c.count 2)
    (hk_eq : c.count 2 = b.card + (d - f) + 1)
    (hble4 : ∀ x ∈ b, x ≤ 4)
    (hb_cs : b.card = b.count 1 + b.count 2 + b.count 3 + b.count 4 ∧
      b.sum = b.count 1 + 2 * b.count 2 + 3 * b.count 3 + 4 * b.count 4)
    (hbal : 2 * b.count 4 + b.count 3 = b.count 1 + 2 * (d - f) + 2 + c.count 1)
    (hb3 : ¬ 3 ≤ b.count 3) (hb4 : ¬ 2 ≤ b.count 4)
    (ih : ∀ m < d, ∀ {f : ℕ} {b c : Multiset ℕ},
      2 ≤ f → f ≤ m → 1 ≤ b.card → 1 ≤ c.card →
      (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y ∧ y ≤ 2) →
      b.sum = m → c.sum = m →
      b.card + c.card + 2 = f + 1 → HasR1 m f b c) :
    HasR1 d f b c := by
  by_cases hs : f < d
  · have hs1 : d - f = 1 := by clear * - hbal hb3 hb4 hs; omega
    have hb4_1 : b.count 4 = 1 := by clear * - hbal hb3 hb4 hs; omega
    have h4b : 4 ∈ b := Multiset.count_pos.mp (by clear * - hb4_1; omega)
    have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
    obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
    obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
    have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
      (f := f - 1) (b := 2 ::ₘ br) (c := cr)
      (by clear * - hrh hb2 hc2; omega) (by clear * - hs; omega) (by simp)
      (by rw [Multiset.card_cons] at hc2; clear * - hc2; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h; omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
      (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
      (by rw [Multiset.sum_cons] at hbsum ⊢; clear * - hbsum; omega)
      (by rw [Multiset.sum_cons] at hcsum; clear * - hcsum; omega)
      (by simp only [Multiset.card_cons] at hrh ⊢; clear * - hrh; omega)
    have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by clear * - hs; omega) hprev
    exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
  · have hfd_eq : f = d := by clear * - hfd hs; omega
    subst f
    by_cases h2b : 2 ∈ b
    · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
      obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h2b
      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
      have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
        (f := d - 2) (b := br) (c := cr)
        (by clear * - hrh hb2 hc2; omega) le_rfl
        (by rw [Multiset.card_cons] at hb2; clear * - hb2; omega)
        (by rw [Multiset.card_cons] at hc2; clear * - hc2; omega)
        (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
        (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
        (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
        (by rw [Multiset.sum_cons] at hcsum; clear * - hcsum; omega)
        (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; clear * - hrh; omega)
      have h2c' : 2 ∈ cr := Multiset.count_pos.mp (by
        have := Multiset.count_cons_self 2 cr
        clear * - hk_eq hb2 this; omega)
      obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c'
      rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
      exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
        (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
    · by_cases h1b : 1 ∈ b
      · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
        obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h1b
        obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
        have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
          (f := d - 1) (b := br) (c := 1 ::ₘ cr)
          (by clear * - hrh hb2 hc2; omega) le_rfl
          (by rw [Multiset.card_cons] at hb2; clear * - hb2; omega) (by simp)
          (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
          (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h; omega) (fun hy' => hc12 y (Multiset.mem_cons_of_mem hy')))
          (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
          (by rw [Multiset.sum_cons] at hcsum ⊢; clear * - hcsum; omega)
          (by simp only [Multiset.card_cons] at hrh ⊢; clear * - hrh; omega)
        rcases hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl hprev with
          ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
        exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
          (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
      · by_cases h1c : 1 ∈ c
        · have hb4_1 : b.count 4 = 1 := by
            have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
            have hc1_pos : 1 ≤ c.count 1 := Multiset.count_pos.mpr h1c
            clear * - hbal hb3 hb4 h1z hc1_pos; omega
          have h4b : 4 ∈ b := Multiset.count_pos.mp (by clear * - hb4_1; omega)
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
          obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h1c
          have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
            (f := d - 1) (b := 3 ::ₘ br) (c := cr)
            (by clear * - hrh hb2 hc2; omega) le_rfl
            (by simp) (by rw [Multiset.card_cons] at hc2; clear * - hc2; omega)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h; omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by rw [Multiset.sum_cons] at hbsum ⊢; clear * - hbsum; omega)
            (by rw [Multiset.sum_cons] at hcsum; clear * - hcsum; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; clear * - hrh; omega)
          rcases hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl (hasR1_symm hprev)) with
            ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
            (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
        · have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
          have h2z : b.count 2 = 0 := Multiset.count_eq_zero.mpr h2b
          have hc1z : c.count 1 = 0 := Multiset.count_eq_zero.mpr h1c
          have hb3_2 : b.count 3 = 2 := by clear * - hbal hb_cs hb2 h1z h2z hc1z hb3 hb4; omega
          have hb4_0 : b.count 4 = 0 := by clear * - hbal h1z hc1z hb3_2; omega
          have hd6 : d = 6 := by clear * - hb_cs hbsum h1z h2z hb3_2 hb4_0; omega
          have hb_eq : b = {3, 3} := by
            have hall : ∀ x ∈ b, x = 3 := fun x hx => by
              have h1 := hbpos x hx; have h4 := hble4 x hx
              have hn1 : x ≠ 1 := fun h => h1b (h ▸ hx)
              have hn2 : x ≠ 2 := fun h => h2b (h ▸ hx)
              have hn4 : x ≠ 4 := fun h => by
                have := Multiset.count_pos.mpr (h ▸ hx); clear * - this hb4_0; omega
              clear * - h1 h4 hn1 hn2 hn4; omega
            rw [multiset_eq_replicate_of_all_eq hall, show b.card = 2 by clear * - hb_cs h1z h2z hb3_2 hb4_0; omega]; rfl
          have hc_eq : c = {2, 2, 2} := by
            have hall : ∀ y ∈ c, y = 2 := fun y hy => by
              have h12 := hc12 y hy
              have hn1 : y ≠ 1 := fun h => h1c (h ▸ hy); clear * - h12 hn1; omega
            rw [multiset_eq_replicate_of_all_eq hall, show c.card = 3 by clear * - hcs hcsum hc1z hd6; omega]; rfl
          rcases hasR1Edge_symm hasR1Edge_T6_33 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          exact hasR1_cast hd6.symm hd6.symm ⟨x, y, z, hxyz, htr, hfx, hb_eq.symm ▸ hfy, hc_eq.symm ▸ hfz⟩

private lemma hasR1_h1_c_le2_even {d f : ℕ} {b c : Multiset ℕ}
    (hfd : f ≤ d) (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hc12 : ∀ y ∈ c, 1 ≤ y ∧ y ≤ 2)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hrh : b.card + c.card + 2 = f + 1)
    (hodd : ¬ ∃ u ∈ b + c, Odd u)
    (ih : ∀ m < d, ∀ {f : ℕ} {b c : Multiset ℕ},
      2 ≤ f → f ≤ m → 1 ≤ b.card → 1 ≤ c.card →
      (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y ∧ y ≤ 2) →
      b.sum = m → c.sum = m →
      b.card + c.card + 2 = f + 1 → HasR1 m f b c) :
    HasR1 d f b c := by
  push Not at hodd
  have hb_even : ∀ x ∈ b, Even x := fun x hx =>
    Nat.not_odd_iff_even.mp (hodd x (Multiset.mem_add.mpr (Or.inl hx)))
  have hc_eq2 : ∀ y ∈ c, y = 2 := fun y hy => by
    have hev := Nat.not_odd_iff_even.mp (hodd y (Multiset.mem_add.mpr (Or.inr hy)))
    have h12 := hc12 y hy; rcases hev with ⟨m, hm⟩; clear * - h12 hm; omega
  have hb_ge2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
    have hp := hbpos x hx; rcases hb_even x hx with ⟨m, hm⟩; clear * - hp hm; omega
  have h4b : ∃ w ∈ b, 4 ≤ w := by
    by_contra hno; push Not at hno
    have h2b : ∀ x ∈ b, x = 2 := fun x hx => by
      have ha := hb_ge2 x hx; have hb := hno x hx; rcases hb_even x hx with ⟨m, hm⟩; clear * - ha hb hm; omega
    have hbs : b.sum = 2 * b.card := by
      rw [multiset_eq_replicate_of_all_eq h2b]; simp [mul_comm]
    have hcs2 : c.sum = 2 * c.card := by
      rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp [mul_comm]
    clear * - hbs hcs2 hbsum hcsum hfd hrh; omega
  rcases h4b with ⟨w, hw_mem, hw4⟩
  obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
  have h2c : 2 ∈ c := by
    have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by clear * - hc2; omega)
    rcases Multiset.exists_mem_of_ne_zero hc_ne with ⟨y, hy⟩
    exact hc_eq2 y hy ▸ hy
  obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
  by_cases hs : f < d
  · have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum hw4; omega)
      (f := f - 1) (b := (w - 2) ::ₘ br) (c := cr)
      (by clear * - hrh hb2 hc2; omega) (by clear * - hs; omega) (by simp)
      (by rw [Multiset.card_cons] at hc2; clear * - hc2; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw4; omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
      (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
      (by rw [Multiset.sum_cons] at hbsum ⊢; clear * - hbsum hw4; omega)
      (by rw [Multiset.sum_cons] at hcsum; clear * - hcsum; omega)
      (by simp only [Multiset.card_cons] at hrh ⊢; clear * - hrh; omega)
    have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by clear * - hs; omega) hprev
    have hres' : HasR1 d f ((w - 2 + 2) ::ₘ br) (2 ::ₘ cr) :=
      hasR1_cast (by rw [Multiset.sum_cons] at hbsum; clear * - hbsum hw4; omega) (by clear * - hrh hb2 hc2; omega) hres
    rwa [show w - 2 + 2 = w by clear * - hw4; omega] at hres'
  · have hfd_eq : f = d := by clear * - hfd hs; omega
    subst f
    have h2br : 2 ∈ br := by
      by_contra hn2
      have hge4 : ∀ x ∈ br, 4 ≤ x := fun x hx => by
        have ha := hb_ge2 x (Multiset.mem_cons_of_mem hx)
        have hev := hb_even x (Multiset.mem_cons_of_mem hx)
        have hne : x ≠ 2 := fun h => hn2 (h ▸ hx)
        rcases hev with ⟨m, hm⟩; clear * - ha hm hne; omega
      have hbrs := multiset_sum_ge_mul_card hge4
      have hcs2 : (2 ::ₘ cr).sum = 2 * (2 ::ₘ cr).card := by
        rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp [mul_comm]; clear * -; omega
      rw [Multiset.sum_cons] at hbsum
      rw [Multiset.card_cons] at hrh hb2
      clear * - hbrs hbsum hcs2 hcsum hrh hb2 hw4; omega
    obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2br
    have h2cr : 2 ∈ cr := by
      have hcr_ne : cr ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_cons] at hc2; clear * - hc2; omega)
      rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y, hy⟩
      exact hc_eq2 y (Multiset.mem_cons_of_mem hy) ▸ hy
    obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2cr
    have hprev := ih (d - 2) (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
      (f := d - 2) (b := w ::ₘ br') (c := 2 ::ₘ cr')
      (by clear * - hrh hb2 hc2; omega) le_rfl (by simp) (by simp)
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · clear * - hw4; omega
        · exact hbpos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx')))
      (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
      (by simp only [Multiset.sum_cons] at hbsum ⊢; clear * - hbsum; omega)
      (by simp only [Multiset.sum_cons] at hcsum ⊢; clear * - hcsum; omega)
      (by simp only [Multiset.card_cons] at hrh ⊢; clear * - hrh; omega)
    rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
    exact hasR1_cast (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
      (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; clear * - hbsum; omega)
      ⟨x, y, z, hxyz, htr, hfx, by rw [hfy, Multiset.cons_swap], hfz⟩

/-- Helper: genus-1 `HasR1` when `c ⊆ {1, 2}` and `d` is arbitrary (`s ≥ 0`, any `gcd`). -/
private lemma hasR1_h1_c_le2 :
    ∀ (d : ℕ) {f : ℕ} {b c : Multiset ℕ},
    2 ≤ f → f ≤ d → 1 ≤ b.card → 1 ≤ c.card →
    (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y ∧ y ≤ 2) →
    b.sum = d → c.sum = d →
    b.card + c.card + 2 = f + 1 → HasR1 d f b c := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro f b c hf2 hfd hb1 hc1 hbpos hc12 hbsum hcsum hrh
    by_cases hbc1 : b.card = 1 ∨ c.card = 1
    · rcases hbc1 with hb_eq1 | hc_eq1
      · rcases Multiset.card_eq_one.mp hb_eq1 with ⟨w, rfl⟩
        have hwd : w = d := by simpa using hbsum
        subst hwd
        exact hasR1_star_left 1 (by omega) hfd (Multiset.card_pos.mp (by omega))
          (fun y hy => (hc12 y hy).1) hcsum (by simpa using hrh)
      · rcases Multiset.card_eq_one.mp hc_eq1 with ⟨v, rfl⟩
        have hvd : v = d := by simpa using hcsum
        subst hvd
        exact hasR1_symm (hasR1_star_left 1 (by omega) hfd (Multiset.card_pos.mp (by omega))
          hbpos hbsum (by simpa [add_comm] using hrh))
    · have hb2 : 2 ≤ b.card := by omega
      have hc2 : 2 ≤ c.card := by omega
      have hcs := multiset_card_sum_12 (fun y hy => (hc12 y hy).1) (fun y hy => (hc12 y hy).2)
      have hk_eq : c.count 2 = b.card + (d - f) + 1 := by clear * - hcs hcsum hfd hrh; omega
      by_cases hodd : ∃ u ∈ b + c, Odd u
      · by_cases h5 : ∃ w ∈ b, 5 ≤ w
        · rcases h5 with ⟨w, hw_mem, hw5⟩
          exact hasR1_h1_c_le2_T4 hfd hb2 hbpos hc12 hbsum hcsum hrh hcs hk_eq hodd hw_mem hw5
        · push Not at h5
          have hble4 : ∀ x ∈ b, x ≤ 4 := fun x hx => by have := h5 x hx; omega
          have hb_cs := multiset_card_sum_1234_u hbpos hble4
          have hbal : 2 * b.count 4 + b.count 3 = b.count 1 + 2 * (d - f) + 2 + c.count 1 := by
            clear * - hb_cs hbsum hcs hcsum hk_eq; omega
          by_cases hb3 : 3 ≤ b.count 3
          · exact hasR1_h1_c_le2_T8 hfd hbpos hc12 hbsum hcsum hrh hk_eq hb_cs hb3
          · by_cases hb4 : 2 ≤ b.count 4
            · exact hasR1_h1_c_le2_T6 hfd hb2 hbpos hc12 hbsum hcsum hrh hk_eq hodd hb4
            · exact hasR1_h1_c_le2_odd_rem hfd hb2 hc2 hbpos hc12 hbsum hcsum hrh hcs hk_eq hble4 hb_cs hbal hb3 hb4 ih
      · exact hasR1_h1_c_le2_even hfd hb2 hc2 hbpos hc12 hbsum hcsum hrh hodd ih

private lemma hasR1_h1_ge3_even {d f : ℕ} {b c : Multiset ℕ}
    (_hfd : f ≤ d) (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hcpos : ∀ y ∈ c, 1 ≤ y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hrh : b.card + c.card + 2 = f + 1)
    (hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v))
    (heven : 2 ∣ (b + c).gcd) :
    HasR1 d f b c := by
  rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
  obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
  obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
  have h2dvd : ∀ x ∈ (w ::ₘ br) + (v ::ₘ cr), 2 ∣ x := fun x hx =>
    heven.trans (Multiset.gcd_dvd hx)
  have hw4 : 4 ≤ w := by
    rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩
    clear * - hm hw3; omega
  have hv4 : 4 ≤ v := by
    rcases h2dvd v (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩
    clear * - hm hv3; omega
  have hs1 : f < d := by
    have hge2 : ∀ x ∈ br + cr, 2 ≤ x := fun x hx => by
      have hx' : x ∈ (w ::ₘ br) + (v ::ₘ cr) := by
        rcases Multiset.mem_add.mp hx with h | h
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h))
      rcases h2dvd x hx' with ⟨m, hm⟩
      have hpos : 1 ≤ x := by
        rcases Multiset.mem_add.mp hx' with h | h
        · exact hbpos x h
        · exact hcpos x h
      clear * - hm hpos; omega
    have htot := multiset_sum_ge_mul_card hge2
    rw [Multiset.sum_add, Multiset.card_add] at htot
    rw [Multiset.sum_cons] at hbsum hcsum
    rw [Multiset.card_cons, Multiset.card_cons] at hrh
    clear * - htot hbsum hcsum hrh hw4 hv4; omega
  set B0 := (w - 3) ::ₘ br
  set C0 := (v - 3) ::ₘ cr
  set g0 := (B0 + C0).gcd
  have hg0_odd : Odd g0 := by
    have hdvd : g0 ∣ w - 3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
    have hw_odd : Odd (w - 3) := by
      rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩
      exact ⟨m - 2, by clear * - hm hw4; omega⟩
    exact Odd.of_dvd_nat hw_odd hdvd
  have hg0_le : g0 * (B0.card + C0.card - 1) ≤ d - 3 := by
    have hcop2 : Nat.Coprime 2 g0 := by
      rcases hg0_odd with ⟨m, hm⟩; rw [hm, Nat.coprime_two_left]; exact ⟨m, rfl⟩
    have hrest_ge : ∀ x ∈ br + cr, 2 * g0 ≤ x := fun x hx => by
      have h2x : 2 ∣ x := h2dvd x (by
        rcases Multiset.mem_add.mp hx with h | h
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
      have hgx : g0 ∣ x := Multiset.gcd_dvd (by
        rcases Multiset.mem_add.mp hx with h | h
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
      have hxpos : 0 < x := by
        rcases Multiset.mem_add.mp hx with h | h
        · exact hbpos x (Multiset.mem_cons_of_mem h)
        · exact hcpos x (Multiset.mem_cons_of_mem h)
      exact dvd_le_of_pos hxpos (hcop2.mul_dvd_of_dvd_of_dvd h2x hgx)
    have hsum_rc := multiset_sum_ge_mul_card hrest_ge
    have hw_ge : g0 ≤ w - 3 := dvd_le_of_pos (by clear * - hw4; omega)
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
    have hv_ge : g0 ≤ v - 3 := dvd_le_of_pos (by clear * - hv4; omega)
      (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
    have hw_ge' : g0 + 3 ≤ w := by clear * - hw_ge hw4; omega
    have hv_ge' : g0 + 3 ≤ v := by clear * - hv_ge hv4; omega
    rw [Multiset.sum_add] at hsum_rc
    rw [Multiset.sum_cons] at hbsum hcsum
    simp only [B0, C0, Multiset.card_cons, Multiset.card_add] at hsum_rc ⊢
    have hle2 : 2 * (g0 * (br.card + cr.card + 1) + 3) ≤ 2 * d := by
      nlinarith only [hsum_rc, hw_ge', hv_ge', hbsum, hcsum]
    rw [show br.card + 1 + (cr.card + 1) - 1 = br.card + cr.card + 1 by clear * -; omega]
    clear * - hle2; omega
  have hmt := universal_multiTree (B0.card + C0.card) (d := d - 3) rfl
    Multiset.cons_ne_zero Multiset.cons_ne_zero
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw4; omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv4; omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
    (by simp only [B0, Multiset.sum_cons]; rw [Multiset.sum_cons] at hbsum; clear * - hbsum hw4; omega)
    (by simp only [C0, Multiset.sum_cons]; rw [Multiset.sum_cons] at hcsum; clear * - hcsum hv4; omega) hg0_le
  have hr0 : HasR1 (d - 3) (f - 2) B0 C0 :=
    hasR1_cast rfl (by simp only [B0, C0, Multiset.card_cons] at *; clear * - hrh; omega) (hasR1_of_multiTree hmt)
  have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2)
    (by clear * - hrh hb2 hc2; omega) (by clear * - hs1; omega) hr0
  have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2)
    (by clear * - hs1 hrh hb2 hc2; omega) h1
  rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
  exact hasR1_cast (by clear * - hs1 hrh hb2 hc2; omega) (by clear * - hrh hb2 hc2; omega)
    ⟨x, y, z, hxyz, htr, hfx, by rwa [show w - 3 + 2 + 1 = w by clear * - hw4; omega] at hfy,
      by rwa [show v - 3 + 2 + 1 = v by clear * - hv4; omega] at hfz⟩

private lemma hasR1_h1_ge3_odd_ge3 {d f vY u : ℕ} {X Yr : Multiset ℕ}
    (hfd : f ≤ d) (hX2 : 2 ≤ X.card)
    (hXp : ∀ x ∈ X, 1 ≤ x) (hYp : ∀ y ∈ vY ::ₘ Yr, 1 ≤ y)
    (hXs : X.sum = d) (hYs : (vY ::ₘ Yr).sum = d)
    (hrhXY : X.card + (vY ::ₘ Yr).card + 2 = f + 1)
    (hvY3 : 3 ≤ vY) (hu_m : u ∈ X) (hu_odd : Odd u)
    (hX3 : ∀ x ∈ X, 3 ≤ x)
    (hlift_from : ∀ (w0 : ℕ) (Xr : Multiset ℕ), X = w0 ::ₘ Xr → 3 ≤ w0 →
      (((w0 - 2) ::ₘ Xr) + ((vY - 2) ::ₘ Yr)).gcd * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2 →
      HasR1 d f X (vY ::ₘ Yr)) :
    HasR1 d f X (vY ::ₘ Yr) := by
  set Y0 := (vY - 2) ::ₘ Yr
  obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hu_m
  have hu3 : 3 ≤ u := hX3 u hu_m
  by_cases hu_eq3 : u = 3
  · have hg1 : (((u - 2) ::ₘ Xr) + Y0).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (by rw [hu_eq3]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 Xr)))
    exact hlift_from u Xr hXeq hu3 (by rw [hg1, one_mul]; clear * - hrhXY hfd; omega)
  · have hXr_ne : Xr ≠ 0 := Multiset.card_pos.mp (by rw [hXeq, Multiset.card_cons] at hX2; clear * - hX2; omega)
    rcases Multiset.exists_mem_of_ne_zero hXr_ne with ⟨w2, hw2_m⟩
    have hw2_3 : 3 ≤ w2 := hX3 w2 (hXeq ▸ Multiset.mem_cons_of_mem hw2_m)
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hw2_m
    set g1 := (((u - 2) ::ₘ w2 ::ₘ R) + Y0).gcd
    set g2 := (((w2 - 2) ::ₘ u ::ₘ R) + Y0).gcd
    have hcop : Nat.Coprime g1 g2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set k := Nat.gcd g1 g2
      have hk1 : k ∣ g1 := Nat.gcd_dvd_left g1 g2
      have hk2 : k ∣ g2 := Nat.gcd_dvd_right g1 g2
      have hku1 : k ∣ u - 2 := hk1.trans (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hku2 : k ∣ u := hk2.trans (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
      have hk2_dvd : k ∣ 2 := by rw [show 2 = u - (u - 2) by clear * - hu3; omega]; exact Nat.dvd_sub hku2 hku1
      have hk_odd : Odd k := Odd.of_dvd_nat hu_odd hku2
      have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk2_dvd
      rcases hk_odd with ⟨m, hm⟩; clear * - hk_le hm; omega
    by_cases hg1_1 : g1 = 1
    · exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by change g1 * _ ≤ _; rw [hg1_1, one_mul]; clear * - hrhXY hfd; omega)
    · by_cases hg2_1 : g2 = 1
      · exact hlift_from w2 (u ::ₘ R) (by rw [hXeq, Multiset.cons_swap]) hw2_3
          (by change g2 * _ ≤ _; rw [hg2_1, one_mul]; clear * - hrhXY hfd; omega)
      · have hg1_odd : Odd g1 := Odd.of_dvd_nat (by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by clear * - hm hu3; omega⟩)
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
        have hg2_odd : Odd g2 := Odd.of_dvd_nat hu_odd
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
        have hg1_3 : 3 ≤ g1 := by rcases hg1_odd with ⟨m, hm⟩; clear * - hm hg1_1; omega
        have hg2_3 : 3 ≤ g2 := by rcases hg2_odd with ⟨m, hm⟩; clear * - hm hg2_1; omega
        have hRY_ge : ∀ x ∈ R + Y0, g1 * g2 ≤ x := fun x hx => by
          have h1 : g1 ∣ x := Multiset.gcd_dvd (by
            rcases Multiset.mem_add.mp hx with h | h
            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
            · exact Multiset.mem_add.mpr (Or.inr h))
          have h2 : g2 ∣ x := Multiset.gcd_dvd (by
            rcases Multiset.mem_add.mp hx with h | h
            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)))
            · exact Multiset.mem_add.mpr (Or.inr h))
          have hpos : 0 < x := by
            rcases Multiset.mem_add.mp hx with h | h
            · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
            · rcases Multiset.mem_cons.mp h with rfl | hy'
              · clear * - hvY3; omega
              · exact hYp x (Multiset.mem_cons_of_mem hy')
          exact dvd_le_of_pos hpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
        have hsum_RY := multiset_sum_ge_mul_card hRY_ge
        have hu1_ge : g1 ≤ u - 2 := dvd_le_of_pos (by clear * - hu3; omega)
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
        have hw2_ge : g1 ≤ w2 := dvd_le_of_pos (by clear * - hw2_3; omega)
          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
        rw [Multiset.sum_add, Multiset.card_add] at hsum_RY
        rw [hXeq, Multiset.sum_cons, Multiset.sum_cons] at hXs
        rw [Multiset.sum_cons] at hYs
        have hY0s : Y0.sum + 2 = d := by simp only [Y0, Multiset.sum_cons]; clear * - hYs hvY3; omega
        have hY0c : Y0.card = (vY ::ₘ Yr).card := by simp only [Y0, Multiset.card_cons]
        have hu1_ge' : g1 + 2 ≤ u := by clear * - hu1_ge hu3; omega
        rw [hXeq, Multiset.card_cons, Multiset.card_cons] at hX2
        have h3g : 3 * g1 ≤ g1 * g2 := by
          rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        have hsum3 : (R.card + Y0.card) * (3 * g1) ≤ R.sum + Y0.sum :=
          le_trans (Nat.mul_le_mul_left _ h3g) hsum_RY
        have hle2 : 2 * (g1 * (R.card + Y0.card + 1) + 2) ≤ 2 * d := by
          nlinarith only [hsum3, hu1_ge', hw2_ge, hXs, hY0s]
        have hgd1 : g1 * (R.card + 1 + 1 + (vY ::ₘ Yr).card - 1) ≤ d - 2 := by
          rw [← hY0c, show R.card + 1 + 1 + Y0.card - 1 = R.card + Y0.card + 1 by clear * -; omega]
          clear * - hle2; omega
        exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by
          change g1 * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2
          rw [hXeq, Multiset.card_cons, Multiset.card_cons]; exact hgd1)

private lemma hasR1_h1_ge3_odd_side {d f : ℕ} (hfd : f ≤ d)
    (X Y : Multiset ℕ) (hX2 : 2 ≤ X.card) (hY2 : 2 ≤ Y.card)
    (hXp : ∀ x ∈ X, 1 ≤ x) (hYp : ∀ y ∈ Y, 1 ≤ y) (hXs : X.sum = d) (hYs : Y.sum = d)
    (hrhXY : X.card + Y.card + 2 = f + 1)
    (hgeX : ∃ w ∈ X, 3 ≤ w) (hgeY : ∃ v ∈ Y, 3 ≤ v) (hoddX : ∃ u ∈ X, Odd u) :
    HasR1 d f X Y := by
  rcases hgeX with ⟨wX, hwX_m, hwX3⟩
  rcases hgeY with ⟨vY, hvY_m, hvY3⟩
  rcases hoddX with ⟨u, hu_m, hu_odd⟩
  obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hvY_m
  set Y0 := (vY - 2) ::ₘ Yr
  have hlift_from : ∀ (w0 : ℕ) (Xr : Multiset ℕ), X = w0 ::ₘ Xr → 3 ≤ w0 →
      (((w0 - 2) ::ₘ Xr) + Y0).gcd * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2 →
      HasR1 d f X (vY ::ₘ Yr) := by
    intro w0 Xr hXeq hw03 hgd
    have hmt := universal_multiTree (((w0 - 2) ::ₘ Xr).card + Y0.card) (d := d - 2) rfl
      Multiset.cons_ne_zero Multiset.cons_ne_zero
      (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · clear * - hw03; omega
        · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem hx'))
      (fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'
        · clear * - hvY3; omega
        · exact hYp y (Multiset.mem_cons_of_mem hy'))
      (by rw [hXeq, Multiset.sum_cons] at hXs; simp only [Multiset.sum_cons]; clear * - hXs hw03; omega)
      (by rw [Multiset.sum_cons] at hYs; simp only [Y0, Multiset.sum_cons]; clear * - hYs hvY3; omega)
      (by simpa [hXeq, Y0] using hgd)
    have hr0 : HasR1 (d - 2) (f - 2) ((w0 - 2) ::ₘ Xr) Y0 :=
      hasR1_cast rfl (by simp only [Y0, Multiset.card_cons] at *; rw [hXeq, Multiset.card_cons] at hrhXY; clear * - hrhXY; omega)
        (hasR1_of_multiTree hmt)
    rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2)
        (by clear * - hrhXY hX2 hY2; omega) (by clear * - hfd; omega) hr0 with
      ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
    have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hYs; clear * - hYs hvY3; omega
    have hf2' : f - 2 + 2 = f := by clear * - hrhXY hX2 hY2; omega
    rw [show w0 - 2 + 2 = w0 by clear * - hw03; omega, ← hXeq] at hfy
    rw [show vY - 2 + 2 = vY by clear * - hvY3; omega] at hfz
    exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
  by_cases h1X : 1 ∈ X
  · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
    have h1Xr : 1 ∈ Xr := by
      rw [hXeq] at h1X
      exact (Multiset.mem_cons.mp h1X).elim (fun h => by clear * - h hwX3; omega) (fun h => h)
    have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1Xr)))
    exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; clear * - hrhXY hfd; omega)
  · by_cases h2X : 2 ∈ X
    · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
      have h2Xr : 2 ∈ Xr := by
        rw [hXeq] at h2X
        exact (Multiset.mem_cons.mp h2X).elim (fun h => by clear * - h hwX3; omega) (fun h => h)
      have hodd_X0 : ∃ z ∈ (wX - 2) ::ₘ Xr, Odd z := by
        rw [hXeq] at hu_m
        rcases Multiset.mem_cons.mp hu_m with huw | hu'
        · rw [huw] at hu_odd
          exact ⟨wX - 2, Multiset.mem_cons_self _ _, by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by clear * - hm hwX3; omega⟩⟩
        · exact ⟨u, Multiset.mem_cons_of_mem hu', hu_odd⟩
      rcases hodd_X0 with ⟨z0, hz0_m, hz0_o⟩
      have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
        multiset_gcd_eq_one_of_mem_two_odd
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2Xr)))
          (Multiset.mem_add.mpr (Or.inl hz0_m)) hz0_o
      exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; clear * - hrhXY hfd; omega)
    · have hX3 : ∀ x ∈ X, 3 ≤ x := fun x hx => by
        have hp := hXp x hx; have hn1 : x ≠ 1 := fun h => h1X (h ▸ hx)
        have hn2 : x ≠ 2 := fun h => h2X (h ▸ hx); clear * - hp hn1 hn2; omega
      exact hasR1_h1_ge3_odd_ge3 hfd hX2 hXp hYp hXs hYs hrhXY hvY3 hu_m hu_odd hX3 hlift_from

/-- Universal Plain `HasR1` Theorem: every higher-genus (`h ≥ 1`) single-non-digon profile
    `(d, f, b, c)` with `2 ≤ f ≤ d`, `b ≠ 0`, `c ≠ 0`, `|b| + |c| + 2h = f + 1` is realizable
    (unconditionally for ALL `s ≥ 0` and ALL `gcd ≥ 1`). -/
private lemma hasR1_universal {d f : ℕ} {b c : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f ≤ d) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hbpos : ∀ x ∈ b, 1 ≤ x) (hcpos : ∀ y ∈ c, 1 ≤ y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hrh : b.card + c.card + 2 = f + 1) : HasR1 d f b c := by
  by_cases hstar : b.card = 1 ∨ c.card = 1
  · rcases hstar with hb1 | hc1
    · rcases Multiset.card_eq_one.mp hb1 with ⟨w, rfl⟩
      have hwd : w = d := by simpa using hbsum
      subst hwd
      exact hasR1_star_left 1 (by clear * - hf2; omega) hfd hc0 hcpos hcsum (by simpa using hrh)
    · rcases Multiset.card_eq_one.mp hc1 with ⟨v, rfl⟩
      have hvd : v = d := by simpa using hcsum
      subst hvd
      exact hasR1_symm (hasR1_star_left 1 (by clear * - hf2; omega) hfd hb0 hbpos hbsum (by simpa [add_comm] using hrh))
  · have hb2 : 2 ≤ b.card := by have := Multiset.card_pos.mpr hb0; clear * - this hstar; omega
    have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; clear * - this hstar; omega
    by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
    · by_cases heven : 2 ∣ (b + c).gcd
      · exact hasR1_h1_ge3_even hfd hb2 hc2 hbpos hcpos hbsum hcsum hrh hge3 heven
      · have hodd_ex : (∃ u ∈ b, Odd u) ∨ (∃ u ∈ c, Odd u) := by
          by_contra hno; push Not at hno
          apply heven
          rw [Multiset.dvd_gcd]
          intro x hx
          rcases Multiset.mem_add.mp hx with h | h
          · rcases Nat.not_odd_iff_even.mp (hno.1 x h) with ⟨m, rfl⟩; exact ⟨m, by clear * -; omega⟩
          · rcases Nat.not_odd_iff_even.mp (hno.2 x h) with ⟨m, rfl⟩; exact ⟨m, by clear * -; omega⟩
        rcases hodd_ex with hodd_b | hodd_c
        · exact hasR1_h1_ge3_odd_side hfd b c hb2 hc2 hbpos hcpos hbsum hcsum hrh hge3.1 hge3.2 hodd_b
        · exact hasR1_symm (hasR1_h1_ge3_odd_side hfd c b hc2 hb2 hcpos hbpos hcsum hbsum (by clear * - hrh; omega) hge3.2 hge3.1 hodd_c)
    · by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
      · exact hasR1_h1_c_le2 d hf2 hfd (by clear * - hb2; omega) (by clear * - hc2; omega) hbpos
          (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
      · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
          intro x hx; by_contra hgt
          apply hc_le2; intro y hy; by_contra hgt2
          exact hge3 ⟨⟨x, hx, by clear * - hgt; omega⟩, ⟨y, hy, by clear * - hgt2; omega⟩⟩
        exact hasR1_symm (hasR1_h1_c_le2 d hf2 hfd (by clear * - hc2; omega) (by clear * - hb2; omega) hcpos
          (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by clear * - hrh; omega))

private lemma hasR1Edge_23_s0_ge33 {d : ℕ} {br cr : Multiset ℕ}
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbs : 2 + br.sum = d) (hcs : 3 + cr.sum = d)
    (hrh' : br.card + cr.card + 3 = d)
    (h33 : (∃ w' ∈ br, 3 ≤ w') ∧ (∃ v' ∈ cr, 3 ≤ v')) :
    HasR1Edge d d (2 ::ₘ br) (3 ::ₘ cr) 2 3 := by
  rcases h33 with ⟨⟨w', hw'_m, hw'3⟩, ⟨v', hv'_m, hv'3⟩⟩
  obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
  obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
  have h1in : 1 ∈ (w' - 2) ::ₘ br' ∨ 1 ∈ (v' - 2) ::ₘ cr' := by
    by_contra hno; push Not at hno
    have hb2 : ∀ x ∈ (w' - 2) ::ₘ br', 2 ≤ x := fun x hx => by
      have hpos : 1 ≤ x :=
        (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw'3; omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx'))
      have hne : x ≠ 1 := fun heq => hno.1 (heq ▸ hx); clear * - hpos hne; omega
    have hc2 : ∀ y ∈ (v' - 2) ::ₘ cr', 2 ≤ y := fun y hy => by
      have hpos : 1 ≤ y :=
        (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv'3; omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy'))
      have hne : y ≠ 1 := fun heq => hno.2 (heq ▸ hy); clear * - hpos hne; omega
    have hs1 := multiset_sum_ge_mul_card hb2
    have hs2 := multiset_sum_ge_mul_card hc2
    rw [Multiset.sum_cons] at hbs hcs hs1 hs2
    simp only [Multiset.card_cons] at hrh' hs1 hs2
    clear * - hbs hcs hs1 hs2 hrh' hw'3 hv'3; omega
  have hmt := universal_multiTree_edgeAt (d - 2) (w := 2) (v := 3)
    (b_rem := (w' - 2) ::ₘ br') (c_rem := (v' - 2) ::ₘ cr')
    (by simp only [Multiset.card_cons]; clear * -; omega) (by decide) (by decide) (by decide)
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw'3; omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv'3; omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
    (by rw [Multiset.sum_cons] at hbs ⊢; clear * - hbs hw'3; omega)
    (by rw [Multiset.sum_cons] at hcs ⊢; clear * - hcs hv'3; omega)
    (by simp only [Multiset.card_cons] at hrh' ⊢; clear * - hrh'; omega) h1in
  have hprev : HasR1Edge (d - 2) (d - 2) (2 ::ₘ (w' - 2) ::ₘ br') (3 ::ₘ (v' - 2) ::ₘ cr') 2 3 :=
    hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrh' ⊢; clear * - hrh'; omega)
      (hasR1Edge_of_multiTreeEdgeAt hmt)
  have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := d - 2)
    (by simp only [Multiset.card_cons] at hrh'; clear * - hrh'; omega) le_rfl hprev
  have hl' := hasR1Edge_cast (d' := d) (f' := d)
    (by simp only [Multiset.card_cons] at hrh'; clear * - hrh'; omega)
    (by simp only [Multiset.card_cons] at hrh'; clear * - hrh'; omega) hl
  rwa [show w' - 2 + 2 + 0 = w' by clear * - hw'3; omega, show v' - 2 + 2 + 0 = v' by clear * - hv'3; omega] at hl'

private lemma hasR1Edge_23_s0_all2_right {d : ℕ} {br cr : Multiset ℕ}
    (hbr1 : 1 ≤ br.card) (hcr1 : 1 ≤ cr.card)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbr2 : ∀ x ∈ br, 2 ≤ x) (hcr_all2 : ∀ y ∈ cr, y = 2)
    (hbs : 2 + br.sum = d) (hcs : 3 + cr.sum = d)
    (hrh' : br.card + cr.card + 3 = d)
    (ih : ∀ m < d, ∀ {br cr : Multiset ℕ},
      (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
      2 + br.sum = m → 3 + cr.sum = m →
      (2 ::ₘ br).card + (3 ::ₘ cr).card + 2 = m + 1 →
      HasR1Edge m m (2 ::ₘ br) (3 ::ₘ cr) 2 3) :
    HasR1Edge d d (2 ::ₘ br) (3 ::ₘ cr) 2 3 := by
  by_cases h2b : 2 ∈ br
  · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
    have hcr_ge2 : 2 ≤ cr.card := by
      by_contra hlt
      have hcr1' : cr.card = 1 := by clear * - hcr1 hlt; omega
      have hcs_eq : cr.sum = 2 := by
        rw [multiset_eq_replicate_of_all_eq hcr_all2, hcr1']; rfl
      have hd5 : d = 5 := by clear * - hcs hcs_eq; omega
      rw [Multiset.sum_cons] at hbs
      have hbr'_ne : br' ≠ 0 := by
        intro h0; subst h0; simp only [Multiset.sum_zero, add_zero] at hbs; clear * - hbs hd5; omega
      rcases Multiset.exists_mem_of_ne_zero hbr'_ne with ⟨x, hx⟩
      have hx2 := hbr2 x (Multiset.mem_cons_of_mem hx)
      have hxle := Multiset.le_sum_of_mem hx
      clear * - hbs hd5 hx2 hxle; omega
    have hcr_cnt : 2 ≤ cr.count 2 := by
      rw [multiset_eq_replicate_of_all_eq hcr_all2, Multiset.count_replicate_self]; exact hcr_ge2
    rcases multiset_sub_replicate (m := cr) (v := 2) (k := 2) hcr_cnt with ⟨cr'', hcr_eq⟩
    have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
    rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hcr_eq
    subst hcr_eq
    have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbs; clear * - hbs; omega) (br := br') (cr := 2 ::ₘ cr'')
      (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
      (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
      (by rw [Multiset.sum_cons] at hbs; clear * - hbs; omega)
      (by rw [Multiset.sum_cons] at hcs; clear * - hcs; omega)
      (by simp only [Multiset.card_cons] at hrh' ⊢; clear * - hrh'; omega)
    exact hasR1Edge_cast (by clear * - hrh'; omega) (by clear * - hrh'; omega) (hasR1Edge_subdiv_z2_preserve hprev)
  · have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
      have ha := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2b (heq ▸ hx); clear * - ha hn; omega
    have hcs_eq : cr.sum = 2 * cr.card := by
      rw [multiset_eq_replicate_of_all_eq hcr_all2]; simp [mul_comm]
    have hbr_ge := multiset_sum_ge_mul_card hbr3
    have hbr_c1 : br.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr1; omega
    have hcr_c1 : cr.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr_c1; omega
    have hd5 : d = 5 := by clear * - hcs hcs_eq hcr_c1; omega
    rcases Multiset.card_eq_one.mp hbr_c1 with ⟨x, rfl⟩
    rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
    have hx3 : x = 3 := by simp only [Multiset.sum_singleton, hd5] at hbs; clear * - hbs; omega
    have hy2 : y = 2 := by simp only [Multiset.sum_singleton, hd5] at hcs; clear * - hcs; omega
    subst hx3; subst hy2
    exact hasR1Edge_cast hd5.symm hd5.symm hasR1Edge_T5_23

private lemma hasR1Edge_23_s0_all2_left {d : ℕ} {br cr : Multiset ℕ}
    (hbr1 : 1 ≤ br.card) (hcr1 : 1 ≤ cr.card)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hcr2 : ∀ y ∈ cr, 2 ≤ y) (hbr_all2 : ∀ x ∈ br, x = 2)
    (hbs : 2 + br.sum = d) (hcs : 3 + cr.sum = d)
    (hrh' : br.card + cr.card + 3 = d)
    (ih : ∀ m < d, ∀ {br cr : Multiset ℕ},
      (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
      2 + br.sum = m → 3 + cr.sum = m →
      (2 ::ₘ br).card + (3 ::ₘ cr).card + 2 = m + 1 →
      HasR1Edge m m (2 ::ₘ br) (3 ::ₘ cr) 2 3) :
    HasR1Edge d d (2 ::ₘ br) (3 ::ₘ cr) 2 3 := by
  by_cases h2c : 2 ∈ cr
  · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
    have hbr_ge2 : 2 ≤ br.card := by
      by_contra hlt
      have hbr1' : br.card = 1 := by clear * - hbr1 hlt; omega
      have hbs_eq : br.sum = 2 := by
        rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr1']; rfl
      have hd4 : d = 4 := by clear * - hbs hbs_eq; omega
      rw [Multiset.sum_cons] at hcs; clear * - hcs hd4; omega
    have hbr_cnt : 2 ≤ br.count 2 := by
      rw [multiset_eq_replicate_of_all_eq hbr_all2, Multiset.count_replicate_self]; exact hbr_ge2
    rcases multiset_sub_replicate (m := br) (v := 2) (k := 2) hbr_cnt with ⟨br'', hbr_eq⟩
    have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
    rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hbr_eq
    subst hbr_eq
    have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hcs; clear * - hcs; omega) (br := 2 ::ₘ br'') (cr := cr')
      (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
      (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
      (by rw [Multiset.sum_cons] at hbs; clear * - hbs; omega)
      (by rw [Multiset.sum_cons] at hcs; clear * - hcs; omega)
      (by simp only [Multiset.card_cons] at hrh' ⊢; clear * - hrh'; omega)
    exact hasR1Edge_cast (by clear * - hrh'; omega) (by clear * - hrh'; omega)
      (hasR1Edge_symm (hasR1Edge_subdiv_z2_preserve (hasR1Edge_symm hprev)))
  · have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
      have ha := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2c (heq ▸ hy); clear * - ha hn; omega
    have hbs_eq : br.sum = 2 * br.card := by
      rw [multiset_eq_replicate_of_all_eq hbr_all2]; simp [mul_comm]
    have hcr_ge := multiset_sum_ge_mul_card hcr3
    have hcr_c1 : cr.card = 1 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr1; omega
    have hbr_c2 : br.card = 2 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr_c1; omega
    have hd6 : d = 6 := by clear * - hbs hbs_eq hbr_c2; omega
    rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
    have hy3 : y = 3 := by simp only [Multiset.sum_singleton, hd6] at hcs; clear * - hcs; omega
    subst hy3
    have hbr_eq : br = {2, 2} := by
      rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr_c2]; rfl
    subst hbr_eq
    exact hasR1Edge_cast hd6.symm hd6.symm hasR1Edge_T6_33

/-- Marked `(2, 3)` edge for `s = 0`, `h ≥ 1`, all `d`. -/
private lemma hasR1Edge_23_s0 :
    ∀ (d : ℕ) {br cr : Multiset ℕ},
    (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 3 + cr.sum = d →
    (2 ::ₘ br).card + (3 ::ₘ cr).card + 2 = d + 1 →
    HasR1Edge d d (2 ::ₘ br) (3 ::ₘ cr) 2 3 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro br cr hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 3 = d := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; clear * - hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp only [Multiset.sum_zero, add_zero] at hbs
        simp only [Multiset.card_zero] at hrh'
        clear * - hbs hrh'; omega
      · simp only [Multiset.sum_zero, add_zero] at hcs
        have hbr_ne : br ≠ 0 := by intro h0; subst h0; simp only [Multiset.sum_zero, add_zero] at hbs; clear * - hbs hcs; omega
        have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
        simp only [Multiset.card_zero] at hrh'
        clear * - hcs hrh' hbr1; omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      by_cases h33 : (∃ w' ∈ br, 3 ≤ w') ∧ (∃ v' ∈ cr, 3 ≤ v')
      · exact hasR1Edge_23_s0_ge33 hbrp hcrp hbs hcs hrh' h33
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have ha := hcrp y hy; have hb := hno y hy; clear * - ha hb; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; clear * - hcs hcs1 hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by clear * - hrh'; omega) (br := br') (cr := (v' - 1) ::ₘ cr')
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv'2; omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; clear * - hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; clear * - hcs hv'2; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; clear * - hrh'; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by clear * - hrh'; omega) le_rfl hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := d) (by clear * - hrh'; omega) (by clear * - hrh'; omega) hl
          rwa [show v' - 1 + 1 = v' by clear * - hv'2; omega] at hl'
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have ha := hbrp x hx; have hb := hno x hx; clear * - ha hb; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; clear * - hbs hbs1 hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by clear * - hrh'; omega) (br := (w' - 1) ::ₘ br') (cr := cr')
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw'2; omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; clear * - hbs hw'2; omega)
              (by rw [Multiset.sum_cons] at hcs; clear * - hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; clear * - hrh'; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by clear * - hrh'; omega) le_rfl (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := d) (by clear * - hrh'; omega) (by clear * - hrh'; omega) hl
            rwa [show w' - 1 + 1 = w' by clear * - hw'2; omega] at hl'
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have ha := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); clear * - ha hn; omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have ha := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); clear * - ha hn; omega
            by_cases hcr_all2 : ∀ y ∈ cr, y = 2
            · exact hasR1Edge_23_s0_all2_right hbr1 hcr1 hbrp hcrp hbr2 hcr_all2 hbs hcs hrh' ih
            · have hbr_all2 : ∀ x ∈ br, x = 2 := by
                intro x hx; by_contra hne
                have hx3 : 3 ≤ x := by have ha := hbr2 x hx; clear * - ha hne; omega
                apply hcr_all2; intro y hy; by_contra hne2
                have hy3 : 3 ≤ y := by have ha := hcr2 y hy; clear * - ha hne2; omega
                exact h33 ⟨⟨x, hx, hx3⟩, ⟨y, hy, hy3⟩⟩
              exact hasR1Edge_23_s0_all2_left hbr1 hcr1 hbrp hcrp hcr2 hbr_all2 hbs hcs hrh' ih

private lemma hasR1Edge_22_wa_side {d f : ℕ} (hs1 : f < d)
    (ih : ∀ m < d, ∀ {f : ℕ} {br cr : Multiset ℕ},
      2 ≤ f → f ≤ m →
      (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
      2 + br.sum = m → 2 + cr.sum = m →
      (2 ::ₘ br).card + (2 ::ₘ cr).card + 2 = f + 1 →
      HasR1Edge m f (2 ::ₘ br) (2 ::ₘ cr) 2 2)
    (X Y : Multiset ℕ) (hX1 : 1 ≤ X.card) (hY1 : 1 ≤ Y.card)
    (hX2 : ∀ x ∈ X, 2 ≤ x) (hY2 : ∀ y ∈ Y, 2 ≤ y)
    (hXs : 2 + X.sum = d) (hYs : 2 + Y.sum = d)
    (hrhXY : X.card + Y.card + 3 = f) (hX3 : ∃ w' ∈ X, 3 ≤ w') (h2Y : 2 ∈ Y) :
    HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
  rcases hX3 with ⟨w', hw'_m, hw'3⟩
  obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
  obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem h2Y
  have hprev : HasR1Edge (d - 2) (f - 1) (2 ::ₘ (w' - 2) ::ₘ Xr) (2 ::ₘ Yr) 2 2 := by
    by_cases hYr0 : Yr = 0
    · subst hYr0; simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hYs
      rw [Multiset.sum_cons] at hXs; clear * - hXs hYs hw'3 hX1 hrhXY hs1; omega
    · exact ih (d - 2) (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'3; omega)
        (f := f - 1) (br := (w' - 2) ::ₘ Xr) (cr := Yr)
        (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; clear * - hrhXY; omega)
        (by clear * - hs1; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw'3; omega) (fun hx' => by have := hX2 x (Multiset.mem_cons_of_mem hx'); clear * - this; omega))
        (fun y hy => by have := hY2 y (Multiset.mem_cons_of_mem hy); clear * - this; omega)
        (by rw [Multiset.sum_cons] at hXs ⊢; clear * - hXs hw'3; omega)
        (by rw [Multiset.sum_cons] at hYs; clear * - hYs; omega)
        (by simp only [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY; omega)
  have hl := hasR1Edge_lift_opWA_preserve (d := d - 2) (f := f - 1)
    (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; clear * - hrhXY; omega)
    (by clear * - hs1; omega) hprev
  have hl' := hasR1Edge_cast (d' := d) (f' := f)
    (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'3; omega)
    (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; clear * - hrhXY; omega) hl
  rwa [show w' - 2 + 2 = w' by clear * - hw'3; omega] at hl'

private lemma hasR1Edge_22_h1_ge3_side {d f : ℕ} (hfd : f ≤ d)
    (X Y : Multiset ℕ) (m1 m2 : ℕ)
    (hX1 : 1 ≤ X.card) (hY1 : 1 ≤ Y.card) (hm1_m : m1 ∈ X) (hm2_m : m2 ∈ Y)
    (hm1_min : ∀ x ∈ X, m1 ≤ x) (hm2_min : ∀ y ∈ Y, m2 ≤ y)
    (hm1_3 : 3 ≤ m1) (hm12 : m1 ≤ m2) (hXs : 2 + X.sum = d) (hYs : 2 + Y.sum = d)
    (hrhXY : X.card + Y.card + 3 = f) :
    HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
  obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hm1_m
  obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hm2_m
  set t := m1 - 3
  have hXge := multiset_sum_ge_mul_card hm1_min
  have hYge := multiset_sum_ge_mul_card (fun y hy => hm12.trans (hm2_min y hy))
  have ht_le : t ≤ d - f := by
    have hK2 : 2 ≤ (m1 ::ₘ Xr).card + (m2 ::ₘ Yr).card := by clear * - hX1 hY1; omega
    have hm1_eq : m1 = t + 3 := by clear * - hm1_3; omega
    have hle2 : 2 * (t + f) ≤ 2 * d := by
      nlinarith only [hXge, hYge, hXs, hYs, hrhXY, hK2, hm1_eq]
    clear * - hle2; omega
  have hmt := universal_multiTree_edgeAt (d - 2 - t) (w := 2) (v := 2)
    (b_rem := 1 ::ₘ Xr) (c_rem := (m2 - m1 + 1) ::ₘ Yr)
    (by simp only [Multiset.card_cons]; clear * -; omega) (by decide) (by decide) (by decide)
    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h; omega) (fun hx' => by have := hm1_min x (Multiset.mem_cons_of_mem hx'); clear * - this hm1_3; omega))
    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h; omega) (fun hy' => by have := hm2_min y (Multiset.mem_cons_of_mem hy'); clear * - this hm12 hm1_3; omega))
    (by rw [Multiset.sum_cons] at hXs ⊢; clear * - hXs hm1_3; omega)
    (by rw [Multiset.sum_cons] at hYs ⊢; clear * - hYs hm1_3 hm12; omega)
    (by simp only [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY ht_le hfd; omega)
    (Or.inl (Multiset.mem_cons_self 1 Xr))
  have hr0 : HasR1Edge (d - 2 - t) (f - 2) (2 ::ₘ 1 ::ₘ Xr) (2 ::ₘ (m2 - m1 + 1) ::ₘ Yr) 2 2 :=
    hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY; omega)
      (hasR1Edge_of_multiTreeEdgeAt hmt)
  have hl := hasR1Edge_lift_handle_2_opA_preserve t (d := d - 2 - t) (f := f - 2)
    (by simp only [Multiset.card_cons] at hrhXY; clear * - hrhXY; omega)
    (by clear * - ht_le hfd; omega) hr0
  have hl' := hasR1Edge_cast (d' := d) (f' := f)
    (by rw [Multiset.sum_cons] at hXs; clear * - hXs hm1_3; omega)
    (by simp only [Multiset.card_cons] at hrhXY; clear * - hrhXY; omega) hl
  rwa [show 1 + 2 + t = m1 by clear * - hm1_3; omega, show m2 - m1 + 1 + 2 + t = m2 by clear * - hm1_3 hm12; omega] at hl'

private lemma hasR1Edge_22_one_left {d f : ℕ} {br cr : Multiset ℕ}
    (hfd : f ≤ d)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbs : 2 + br.sum = d) (hcs : 2 + cr.sum = d)
    (hrh' : br.card + cr.card + 3 = f) (h1b : 1 ∈ br)
    (ih : ∀ m < d, ∀ {f : ℕ} {br cr : Multiset ℕ},
      2 ≤ f → f ≤ m →
      (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
      2 + br.sum = m → 2 + cr.sum = m →
      (2 ::ₘ br).card + (2 ::ₘ cr).card + 2 = f + 1 →
      HasR1Edge m f (2 ::ₘ br) (2 ::ₘ cr) 2 2) :
    HasR1Edge d f (2 ::ₘ br) (2 ::ₘ cr) 2 2 := by
  obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
  have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
    by_contra hno; push Not at hno
    have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have ha := hcrp y hy; have hb := hno y hy; clear * - ha hb; omega
    have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
    rw [Multiset.card_cons] at hrh'; clear * - hcs hcs1 hrh' hfd; omega
  rcases hv2 with ⟨v', hv'_m, hv'2⟩
  obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
  have hprev := ih (d - 1) (by clear * - hrh' hfd; omega) (f := f - 1) (br := br') (cr := (v' - 1) ::ₘ cr')
    (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; clear * - hrh'; omega)
    (by clear * - hfd; omega)
    (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv'2; omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
    (by rw [Multiset.sum_cons] at hbs; clear * - hbs; omega)
    (by rw [Multiset.sum_cons] at hcs ⊢; clear * - hcs hv'2; omega)
    (by simp only [Multiset.card_cons] at hrh' ⊢; clear * - hrh'; omega)
  have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
    (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; clear * - hrh'; omega)
    (by clear * - hfd; omega) hprev
  have hl' := hasR1Edge_cast (d' := d) (f' := f)
    (by clear * - hrh' hfd; omega) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; clear * - hrh'; omega) hl
  rwa [show v' - 1 + 1 = v' by clear * - hv'2; omega] at hl'

/-- Marked `(2, 2)` edge for `h ≥ 1`, all `2 ≤ f ≤ d`. -/
private lemma hasR1Edge_22 :
    ∀ (d : ℕ) {f : ℕ} {br cr : Multiset ℕ},
    2 ≤ f → f ≤ d →
    (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 2 + cr.sum = d →
    (2 ::ₘ br).card + (2 ::ₘ cr).card + 2 = f + 1 →
    HasR1Edge d f (2 ::ₘ br) (2 ::ₘ cr) 2 2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro f br cr hf2 hfd hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 3 = f := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; clear * - hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp only [Multiset.sum_zero, add_zero] at hbs; clear * - hbs hfd hrh'; omega
      · simp only [Multiset.sum_zero, add_zero] at hcs; clear * - hcs hfd hrh'; omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      by_cases hs2 : f = d ∧ (2 ∈ cr ∨ 2 ∈ br)
      · rcases hs2 with ⟨hfd_eq, h2c | h2b⟩
        · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
          have hplain := hasR1_universal (d := d - 2) (f := d - 2) (b := br) (c := 2 ::ₘ cr')
            (by clear * - hfd_eq hrh' hbr1 hcr1; omega) le_rfl (fun h0 => hstar (Or.inl h0)) Multiset.cons_ne_zero
            hbrp hcrp (by clear * - hbs; omega) (by rw [Multiset.sum_cons] at hcs ⊢; clear * - hcs; omega)
            (by rw [Multiset.card_cons] at hrh' ⊢; clear * - hrh' hfd_eq; omega)
          exact hasR1Edge_cast (by clear * - hbs; omega) (by clear * - hfd_eq hbs; omega) (hasR1Edge_subdiv_z2_create22 hplain)
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
          have hplain := hasR1_universal (d := d - 2) (f := d - 2) (b := cr) (c := 2 ::ₘ br')
            (by clear * - hfd_eq hrh' hbr1 hcr1; omega) le_rfl (fun h0 => hstar (Or.inr h0)) Multiset.cons_ne_zero
            hcrp hbrp (by clear * - hcs; omega) (by rw [Multiset.sum_cons] at hbs ⊢; clear * - hbs; omega)
            (by rw [Multiset.card_cons] at hrh' ⊢; clear * - hrh' hfd_eq; omega)
          exact hasR1Edge_cast (by clear * - hcs; omega) (by clear * - hfd_eq hcs; omega) (hasR1Edge_symm (hasR1Edge_subdiv_z2_create22 hplain))
      · by_cases h1b : 1 ∈ br
        · exact hasR1Edge_22_one_left hfd hbrp hcrp hbs hcs hrh' h1b ih
        · by_cases h1c : 1 ∈ cr
          · exact hasR1Edge_symm (hasR1Edge_22_one_left hfd hcrp hbrp hcs hbs (by clear * - hrh'; omega) h1c
              (fun m hm {f' br' cr'} hf' hfd' hxp hyp hxs hys hr =>
                hasR1Edge_symm (ih m hm hf' hfd' hyp hxp hys hxs (by clear * - hr; omega))))
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have ha := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); clear * - ha hn; omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have ha := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); clear * - ha hn; omega
            by_cases h2in : 2 ∈ cr ∨ 2 ∈ br
            · have hs1 : f < d := by
                by_contra hge; exact hs2 ⟨by clear * - hfd hge; omega, h2in⟩
              have hpair : ((∃ w' ∈ br, 3 ≤ w') ∧ 2 ∈ cr) ∨ ((∃ v' ∈ cr, 3 ≤ v') ∧ 2 ∈ br) := by
                have hnot_both2 : ¬ ((∀ x ∈ br, x = 2) ∧ (∀ y ∈ cr, y = 2)) := by
                  rintro ⟨h1, h2⟩
                  have hbs2 : br.sum = 2 * br.card := by rw [multiset_eq_replicate_of_all_eq h1]; simp [mul_comm]
                  have hcs2 : cr.sum = 2 * cr.card := by rw [multiset_eq_replicate_of_all_eq h2]; simp [mul_comm]
                  clear * - hbs hbs2 hcs hcs2 hrh' hs1; omega
                rcases h2in with h2c | h2b
                · by_cases h3b : ∃ w' ∈ br, 3 ≤ w'
                  · exact Or.inl ⟨h3b, h2c⟩
                  · push Not at h3b
                    have hbr_all2 : ∀ x ∈ br, x = 2 := fun x hx => by have ha := hbr2 x hx; have hb := h3b x hx; clear * - ha hb; omega
                    have h2b : 2 ∈ br := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hbr1) with ⟨x, hx⟩
                      exact hbr_all2 x hx ▸ hx
                    have h3c : ∃ v' ∈ cr, 3 ≤ v' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨hbr_all2, fun y hy => by have ha := hcr2 y hy; have hb := hno y hy; clear * - ha hb; omega⟩
                    exact Or.inr ⟨h3c, h2b⟩
                · by_cases h3c : ∃ v' ∈ cr, 3 ≤ v'
                  · exact Or.inr ⟨h3c, h2b⟩
                  · push Not at h3c
                    have hcr_all2 : ∀ y ∈ cr, y = 2 := fun y hy => by have ha := hcr2 y hy; have hb := h3c y hy; clear * - ha hb; omega
                    have h2c : 2 ∈ cr := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcr1) with ⟨y, hy⟩
                      exact hcr_all2 y hy ▸ hy
                    have h3b : ∃ w' ∈ br, 3 ≤ w' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨fun x hx => by have ha := hbr2 x hx; have hb := hno x hx; clear * - ha hb; omega, hcr_all2⟩
                    exact Or.inl ⟨h3b, h2c⟩
              rcases hpair with ⟨h3b, h2c⟩ | ⟨h3c, h2b⟩
              · exact hasR1Edge_22_wa_side hs1 ih br cr hbr1 hcr1 hbr2 hcr2 hbs hcs hrh' h3b h2c
              · exact hasR1Edge_symm (hasR1Edge_22_wa_side hs1
                  (fun m hm {f' br' cr'} hf' hfd' hxp hyp hxs hys hr =>
                    hasR1Edge_symm (ih m hm hf' hfd' hyp hxp hys hxs (by clear * - hr; omega)))
                  cr br hcr1 hbr1 hcr2 hbr2 hcs hbs (by clear * - hrh'; omega) h3c h2b)
            · push Not at h2in
              have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                have ha := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2in.2 (heq ▸ hx); clear * - ha hn; omega
              have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                have ha := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2in.1 (heq ▸ hy); clear * - ha hn; omega
              rcases multiset_min_exists (Multiset.card_pos.mp hbr1) with ⟨mb, hmb_m, hmb_min⟩
              rcases multiset_min_exists (Multiset.card_pos.mp hcr1) with ⟨mc, hmc_m, hmc_min⟩
              have hmb3 : 3 ≤ mb := hbr3 mb hmb_m
              have hmc3 : 3 ≤ mc := hcr3 mc hmc_m
              by_cases hle_m : mb ≤ mc
              · exact hasR1Edge_22_h1_ge3_side hfd br cr mb mc hbr1 hcr1 hmb_m hmc_m hmb_min hmc_min hmb3 hle_m hbs hcs hrh'
              · exact hasR1Edge_symm (hasR1Edge_22_h1_ge3_side hfd cr br mc mb hcr1 hbr1 hmc_m hmb_m hmc_min hmb_min hmc3
                  (by clear * - hle_m; omega) hcs hbs (by clear * - hrh'; omega))

private lemma hasR1Edge_universal_h1_ge33 {d f w v : ℕ} {br cr : Multiset ℕ}
    (hfd : f ≤ d) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hbr1 : 1 ≤ br.card) (hcr1 : 1 ≤ cr.card)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hrh' : br.card + cr.card + 3 = f) :
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := by
  set B1 := (w - 2) ::ₘ br
  set C1 := (v - 2) ::ₘ cr
  set g1 := (B1 + C1).gcd
  set K := br.card + cr.card + 1
  have hR4a : g1 * K ≤ d - 2 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
    have hmt := universal_multiTree (B1.card + C1.card) (d := d - 2) rfl
      Multiset.cons_ne_zero Multiset.cons_ne_zero
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw3; omega) (fun hx' => hbrp x hx'))
      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv3; omega) (fun hy' => hcrp y hy'))
      (by simp only [B1, Multiset.sum_cons]; clear * - hbs hw3; omega)
      (by simp only [C1, Multiset.sum_cons]; clear * - hcs hv3; omega)
      (by rw [show B1.card + C1.card - 1 = K by simp only [B1, C1, K, Multiset.card_cons]; clear * -; omega]; exact hgd)
    have hr0 : HasR1 (d - 2) (f - 2) B1 C1 :=
      hasR1_cast rfl (by simp only [B1, C1, Multiset.card_cons]; clear * - hrh'; omega) (hasR1_of_multiTree hmt)
    have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2)
      (by clear * - hrh' hbr1 hcr1; omega) (by clear * - hfd; omega) hr0
    have hl' := hasR1Edge_cast (d' := d) (f' := f)
      (by clear * - hbs hw3; omega) (by clear * - hrh' hbr1 hcr1; omega) hl
    rwa [show w - 2 + 2 = w by clear * - hw3; omega, show v - 2 + 2 = v by clear * - hv3; omega] at hl'
  by_cases hg1_le : g1 * K ≤ d - 2
  · exact hR4a hg1_le
  · have hg1_ge2 : 2 ≤ g1 := by
      by_contra hlt
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [B1]) (fun x hx => by
        rcases Multiset.mem_add.mp hx with h | h
        · exact (Multiset.mem_cons.mp h).elim (fun h' => by clear * - h' hw3; omega) (fun hx' => hbrp x hx')
        · exact (Multiset.mem_cons.mp h).elim (fun h' => by clear * - h' hv3; omega) (fun hy' => hcrp x hy'))
      have hg1_1 : g1 = 1 := by clear * - hg1_pos hlt; omega
      rw [hg1_1, one_mul] at hg1_le; clear * - hg1_le hrh' hfd; omega
    have hw4 : 4 ≤ w := by
      have hg_w : g1 ≤ w - 2 := dvd_le_of_pos (by clear * - hw3; omega)
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self (w - 2) br))))
      clear * - hg_w hg1_ge2 hw3; omega
    have hv4 : 4 ≤ v := by
      have hg_v : g1 ≤ v - 2 := dvd_le_of_pos (by clear * - hv3; omega)
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self (v - 2) cr))))
      clear * - hg_v hg1_ge2 hv3; omega
    have hs1 : f + 1 ≤ d := by
      have hge := multiset_sum_ge_mul_card (s := B1 + C1) (m := 2) (fun x hx => by
        have hpos : 0 < x := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact (Multiset.mem_cons.mp h).elim (fun h' => by clear * - h' hw3; omega) (fun hx' => hbrp x hx')
          · exact (Multiset.mem_cons.mp h).elim (fun h' => by clear * - h' hv3; omega) (fun hy' => hcrp x hy')
        exact le_trans hg1_ge2 (dvd_le_of_pos hpos (Multiset.gcd_dvd hx)))
      simp only [B1, C1, Multiset.sum_add, Multiset.sum_cons, Multiset.card_add, Multiset.card_cons] at hge
      clear * - hge hbs hcs hrh' hw4 hv4; omega
    set B2 := (w - 3) ::ₘ br
    set C2 := (v - 3) ::ₘ cr
    set g2 := (B2 + C2).gcd
    have hcop : Nat.Coprime g1 g2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set k := Nat.gcd g1 g2
      have hk1 : k ∣ w - 2 := (Nat.gcd_dvd_left g1 g2).trans
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hk2 : k ∣ w - 3 := (Nat.gcd_dvd_right g1 g2).trans
        (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hk_dvd1 : k ∣ 1 := by rw [show 1 = (w - 2) - (w - 3) by clear * - hw4; omega]; exact Nat.dvd_sub hk1 hk2
      exact Nat.eq_one_of_dvd_one hk_dvd1
    have hR4b : g2 * K ≤ d - 3 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
      have hmt := universal_multiTree (B2.card + C2.card) (d := d - 3) rfl
        Multiset.cons_ne_zero Multiset.cons_ne_zero
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hw4; omega) (fun hx' => hbrp x hx'))
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv4; omega) (fun hy' => hcrp y hy'))
        (by simp only [B2, Multiset.sum_cons]; clear * - hbs hw4; omega)
        (by simp only [C2, Multiset.sum_cons]; clear * - hcs hv4; omega)
        (by rw [show B2.card + C2.card - 1 = K by simp only [B2, C2, K, Multiset.card_cons]; clear * -; omega]; exact hgd)
      have hr0 : HasR1 (d - 3) (f - 2) B2 C2 :=
        hasR1_cast rfl (by simp only [B2, C2, Multiset.card_cons]; clear * - hrh'; omega) (hasR1_of_multiTree hmt)
      have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2)
        (by clear * - hrh' hbr1 hcr1; omega) (by clear * - hs1; omega) hr0
      have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2)
        (by clear * - hs1 hrh' hbr1 hcr1; omega) h1
      have h2' := hasR1Edge_cast (d' := d) (f' := f)
        (by clear * - hbs hw4; omega) (by clear * - hrh' hbr1 hcr1; omega) h2
      rwa [show w - 3 + 2 + 1 = w by clear * - hw4; omega, show v - 3 + 2 + 1 = v by clear * - hv4; omega] at h2'
    by_cases hg2_le : g2 * K ≤ d - 3
    · exact hR4b hg2_le
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        by_contra hlt
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [B2]) (fun x hx => by
          rcases Multiset.mem_add.mp hx with h | h
          · exact (Multiset.mem_cons.mp h).elim (fun h' => by clear * - h' hw4; omega) (fun hx' => hbrp x hx')
          · exact (Multiset.mem_cons.mp h).elim (fun h' => by clear * - h' hv4; omega) (fun hy' => hcrp x hy'))
        have hg2_1 : g2 = 1 := by clear * - hg2_pos hlt; omega
        rw [hg2_1, one_mul] at hg2_le; clear * - hg2_le hs1 hrh'; omega
      have hrest_ge : ∀ x ∈ br + cr, g1 * g2 ≤ x := fun x hx => by
        have h1 : g1 ∣ x := Multiset.gcd_dvd (by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
        have h2 : g2 ∣ x := Multiset.gcd_dvd (by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h)))
        have hxpos : 0 < x := by
          rcases Multiset.mem_add.mp hx with h | h; exact hbrp x h; exact hcrp x h
        exact dvd_le_of_pos hxpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
      have hsum_rc := multiset_sum_ge_mul_card hrest_ge
      rw [Multiset.sum_add, Multiset.card_add] at hsum_rc
      have hw1_ge : g1 ≤ w - 2 := dvd_le_of_pos (by clear * - hw3; omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hv1_ge : g1 ≤ v - 2 := dvd_le_of_pos (by clear * - hv3; omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
      have hw2_ge : g2 ≤ w - 3 := dvd_le_of_pos (by clear * - hw4; omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
      have hv2_ge : g2 ≤ v - 3 := dvd_le_of_pos (by clear * - hv4; omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
      have hmax3 : 3 ≤ g1 ∨ 3 ≤ g2 := by
        by_contra hno; push Not at hno
        have h1 : g1 = 2 := by clear * - hg1_ge2 hno; omega
        have h2 : g2 = 2 := by clear * - hg2_ge2 hno; omega
        rw [h1, h2] at hcop; exact absurd hcop (by decide)
      rcases hmax3 with hg1_3 | hg2_3
      · have hw2_ge' : g2 + 3 ≤ w := by clear * - hw2_ge hw4; omega
        have hv2_ge' : g2 + 3 ≤ v := by clear * - hv2_ge hv4; omega
        have h3g : 3 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_3
        have hsum3 : (br.card + cr.card) * (3 * g2) ≤ br.sum + cr.sum :=
          le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
        have hle2 : 2 * (g2 * K + 3) ≤ 2 * d := by
          dsimp only [K]; nlinarith only [hsum3, hw2_ge', hv2_ge', hbs, hcs]
        exact hg2_le (by clear * - hle2; omega)
      · have hw1_ge' : g1 + 2 ≤ w := by clear * - hw1_ge hw3; omega
        have hv1_ge' : g1 + 2 ≤ v := by clear * - hv1_ge hv3; omega
        have h3g : 3 * g1 ≤ g1 * g2 := by rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        have hsum3 : (br.card + cr.card) * (3 * g1) ≤ br.sum + cr.sum :=
          le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
        have hle2 : 2 * (g1 * K + 2) ≤ 2 * d := by
          dsimp only [K]; nlinarith only [hsum3, hw1_ge', hv1_ge', hbs, hcs]
        exact hg1_le (by clear * - hle2; omega)

private lemma hasR1Edge_universal_w2 {d f v0 : ℕ} {X Y : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f ≤ d) (hv02 : 2 ≤ v0)
    (hX1 : 1 ≤ X.card) (hY1 : 1 ≤ Y.card)
    (hXp : ∀ x ∈ X, 1 ≤ x) (hYp : ∀ y ∈ Y, 1 ≤ y)
    (hXs : 2 + X.sum = d) (hYs : v0 + Y.sum = d)
    (hrhXY : X.card + Y.card + 3 = f) :
    HasR1Edge d f (2 ::ₘ X) (v0 ::ₘ Y) 2 v0 := by
  by_cases hv4 : 4 ≤ v0
  · have hg1 : (X + (1 ::ₘ (v0 - 3) ::ₘ Y)).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 1 _)))
    have hmt := universal_multiTree (X.card + (1 ::ₘ (v0 - 3) ::ₘ Y).card) (d := d - 2) rfl
      (Multiset.card_pos.mp hX1) Multiset.cons_ne_zero hXp
      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h; omega)
        (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by clear * - h hv4; omega) (fun hy2 => hYp y hy2)))
      (by clear * - hXs; omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; clear * - hYs hv4; omega)
      (by rw [hg1, one_mul, Multiset.card_cons, Multiset.card_cons]; clear * - hrhXY hfd; omega)
    have hr0 : HasR1 (d - 2) (f - 2) X (1 ::ₘ (v0 - 3) ::ₘ Y) :=
      hasR1_cast rfl (by simp only [Multiset.card_cons]; clear * - hrhXY; omega) (hasR1_of_multiTree hmt)
    exact hasR1Edge_cast (by clear * - hXs; omega) (by clear * - hrhXY; omega)
      (hasR1Edge_w2_ge4 (d := d - 2) (f := f - 2) (by clear * - hrhXY hX1 hY1; omega) (by clear * - hfd; omega) hv4 hr0)
  · by_cases hv3 : v0 = 3
    · subst hv3
      by_cases hs1 : f < d
      · have hplain := hasR1_universal (d := d - 2) (f := f - 1) (b := X) (c := 1 ::ₘ Y)
          (by clear * - hrhXY hX1 hY1; omega) (by clear * - hs1; omega)
          (Multiset.card_pos.mp hX1) Multiset.cons_ne_zero hXp
          (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h; omega) (fun hy' => hYp y hy'))
          (by clear * - hXs; omega) (by rw [Multiset.sum_cons]; clear * - hYs; omega)
          (by rw [Multiset.card_cons]; clear * - hrhXY; omega)
        have h1 := hasR1_lift_opB (d := d - 2) (f := f - 1) (by clear * - hrhXY hX1 hY1; omega) (by clear * - hs1; omega) hplain
        have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 2 + 1) (f := f - 1 + 1) (by clear * - hs1 hrhXY; omega) h1
        exact hasR1Edge_cast (by clear * - hXs; omega) (by clear * - hrhXY; omega) h2
      · exact hasR1Edge_cast rfl (by clear * - hfd hs1; omega)
          (hasR1Edge_23_s0 d hXp hYp hXs hYs (by simp only [Multiset.card_cons]; clear * - hrhXY hfd hs1; omega))
    · have hv_eq2 : v0 = 2 := by clear * - hv02 hv4 hv3; omega
      subst hv_eq2
      exact hasR1Edge_22 d hf2 hfd hXp hYp hXs hYs (by simp only [Multiset.card_cons]; clear * - hrhXY; omega)

/-- Universal Higher-Genus Marked-Edge Theorem: every higher-genus (`h ≥ 1`) single-non-digon
    profile `(d, f, w ::ₘ br, v ::ₘ cr)` with `2 ≤ f ≤ d`, `w, v ≥ 1`, `(w, v) ≠ (1, 1)` admits a
    transitive realization with a marked `(w, v)` edge (unconditionally for ALL `s ≥ 0`, ALL `gcd`). -/
private lemma hasR1Edge_universal {d f w v : ℕ} {br cr : Multiset ℕ}
    (hf2 : 2 ≤ f) (hfd : f ≤ d)
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv3 : 3 ≤ w + v)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hrh : (w ::ₘ br).card + (v ::ₘ cr).card + 2 = f + 1) :
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := by
  have hrh' : br.card + cr.card + 3 = f := by
    rw [Multiset.card_cons, Multiset.card_cons] at hrh; clear * - hrh; omega
  by_cases hstar : br = 0 ∨ cr = 0
  · rcases hstar with rfl | rfl
    · have hwd : w = d := by simpa using hbs
      subst hwd
      exact hasR1Edge_of_star_left (hasR1_universal hf2 hfd (Multiset.singleton_ne_zero _) Multiset.cons_ne_zero
        (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hw1)
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h' => by clear * - h' hv1; omega) (fun hy' => hcrp y hy'))
        (by simp) (by simpa using hcs) hrh)
    · have hvd : v = d := by simpa using hcs
      subst hvd
      exact hasR1Edge_symm (hasR1Edge_of_star_left (hasR1_universal hf2 hfd (Multiset.singleton_ne_zero _) Multiset.cons_ne_zero
        (fun y hy => by rw [Multiset.mem_singleton.mp hy]; exact hv1)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h' => by clear * - h' hw1; omega) (fun hx' => hbrp x hx'))
        (by simp) (by simpa using hbs) (by rw [add_comm ({v} : Multiset ℕ).card]; exact hrh)))
  · have hbr_ne : br ≠ 0 := fun h0 => hstar (Or.inl h0)
    have hcr_ne : cr ≠ 0 := fun h0 => hstar (Or.inr h0)
    have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
    have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr hcr_ne
    by_cases hw_eq1 : w = 1
    · subst hw_eq1
      have hplain := hasR1_universal (d := d - 1) (f := f - 1) (b := br) (c := (v - 1) ::ₘ cr)
        (by clear * - hrh' hbr1 hcr1; omega) (by clear * - hfd; omega) hbr_ne Multiset.cons_ne_zero hbrp
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hwv3; omega) (fun hy' => hcrp y hy'))
        (by clear * - hbs; omega) (by rw [Multiset.sum_cons]; clear * - hcs hv1; omega)
        (by rw [Multiset.card_cons]; clear * - hrh'; omega)
      have hl := hasR1_lift_opB (d := d - 1) (f := f - 1) (by clear * - hrh' hbr1 hcr1; omega) (by clear * - hfd; omega) hplain
      have hl' := hasR1Edge_cast (d' := d) (f' := f) (by clear * - hbs; omega) (by clear * - hrh'; omega) hl
      rwa [show v - 1 + 1 = v by clear * - hv1; omega] at hl'
    · by_cases hv_eq1 : v = 1
      · subst hv_eq1
        have hplain := hasR1_universal (d := d - 1) (f := f - 1) (b := cr) (c := (w - 1) ::ₘ br)
          (by clear * - hrh' hbr1 hcr1; omega) (by clear * - hfd; omega) hcr_ne Multiset.cons_ne_zero hcrp
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hwv3; omega) (fun hx' => hbrp x hx'))
          (by clear * - hcs; omega) (by rw [Multiset.sum_cons]; clear * - hbs hw1; omega)
          (by rw [Multiset.card_cons]; clear * - hrh'; omega)
        have hl := hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := f - 1) (by clear * - hrh' hbr1 hcr1; omega) (by clear * - hfd; omega) hplain)
        have hl' := hasR1Edge_cast (d' := d) (f' := f) (by clear * - hcs; omega) (by clear * - hrh'; omega) hl
        rwa [show w - 1 + 1 = w by clear * - hw1; omega] at hl'
      · by_cases h33 : 3 ≤ w ∧ 3 ≤ v
        · exact hasR1Edge_universal_h1_ge33 hfd h33.1 h33.2 hbr1 hcr1 hbrp hcrp hbs hcs hrh'
        · have hw2_or_v2 : w = 2 ∨ v = 2 := by clear * - hw1 hv1 hw_eq1 hv_eq1 h33; omega
          rcases hw2_or_v2 with rfl | rfl
          · exact hasR1Edge_universal_w2 hf2 hfd (by clear * - hv1 hv_eq1; omega) hbr1 hcr1 hbrp hcrp hbs hcs hrh'
          · exact hasR1Edge_symm (hasR1Edge_universal_w2 hf2 hfd (by clear * - hw1 hw_eq1; omega) hcr1 hbr1 hcrp hbrp hcs hbs (by clear * - hrh'; omega))

/-- A genus-0 map on `Fin d` with arbitrary face profile `a` and a marked edge `(w, v)`. -/
private def HasEdgeAt (d : ℕ) (a b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

/-- 2-edge gluing of an arbitrary `HasEdgeAt` base map onto a `HasMultiTreeEdgeAt`. -/
private lemma glue_2edge_gen {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {a₁ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      a₁ + ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + ({w₁} + {w₂}) = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
      calc fullCycleType y' + ({w₁} + {w₂})
          = fullCycleType y' + {w₁, w₂} := rfl
        _ = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + ({w₁} + {w₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + ({v₁} + {v₂}) = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
      calc fullCycleType z' + ({v₁} + {v₂})
          = fullCycleType z' + {v₁, v₂} := rfl
        _ = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + ({v₁} + {v₂}) := by
          simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Excess above 2: `e2 m = ∑ (x - 2)` over `x ∈ m`. -/
private def e2 (m : Multiset ℕ) : ℕ := (m.map (fun x => x - 2)).sum

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma sum_finset_take {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val]) = minSum L k := by
  classical
  induction L generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [minSum]
  | cons a t ih =>
    cases k with
    | zero => simp [minSum]
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
          (t.take k').sum := by
        simpa [minSum] using ih hk'
      rw [minSum, List.take_succ_cons, List.sum_cons, ← hih]
      have h0 : (0 : Fin (a :: t).length) ∈
          Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1) := by simp
      rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]
      congr 1
      let e : Fin t.length ↪ Fin (a :: t).length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.sum_map]
      rfl

private lemma sum_finset_drop {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)).sum (fun i => L[i.val]) =
      maxSum L k := by
  classical
  have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val]) = L.sum := by
    have h1 := sum_finset_take (L := L) (k := L.length) le_rfl
    have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length) = Finset.univ := by
      ext i; simp
    rw [h2, minSum, List.take_length] at h1; exact h1
  have hsum := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val])
  rw [hcomp, htot, sum_finset_take (by omega : L.length - k ≤ L.length)] at hsum
  have htd := congrArg List.sum (List.take_append_drop (L.length - k) L)
  rw [List.sum_append] at htd
  rw [minSum] at hsum; rw [maxSum]; omega

private lemma finset_card_take {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' ≤ n := by omega
      have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1) := by simp
      rw [← Finset.card_erase_add_one h0]
      let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin n => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.card_map, ih hk']

private lemma finset_card_drop {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
  have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < n - k))
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [hcomp, Finset.card_univ, Fintype.card_fin, finset_card_take (by omega : n - k ≤ n)] at h
  omega

private lemma finset_exists_adj_step {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hcard : S.card = k)
    (hne : S ≠ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), i ∈ S ∧ ⟨i.val + 1, hi⟩ ∉ S := by
  by_contra hall
  push Not at hall
  have hup : ∀ i : Fin n, i ∈ S → ∀ j : Fin n, i.val ≤ j.val → j ∈ S := by
    intro i hi j hij
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      exact this ▸ hi
    | succ d ih =>
      have hlt : i.val + d < n := by omega
      have hprev : (⟨i.val + d, hlt⟩ : Fin n) ∈ S := ih ⟨i.val + d, hlt⟩ (Nat.le_add_right _ _) rfl
      have hnext := hall ⟨i.val + d, hlt⟩ (by dsimp; omega) hprev
      have : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
      exact this ▸ hnext
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hge : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆ S := by
      intro j hj; exact hup i hi j (Finset.mem_filter.mp hj).2
    have hc1 := Finset.card_le_card hge
    have hc2 : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
      have := finset_card_drop (n := n) (k := n - i.val) (by omega)
      have heq : n - (n - i.val) = i.val := by omega
      rwa [heq] at this
    rw [hc2, hcard] at hc1; omega
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [finset_card_drop hk, hcard]))

private lemma multiset_split_of_finset {L : List ℕ} (S : Finset (Fin L.length)) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = S.card ∧ s₁.sum = S.sum (fun i => L[i.val]) := by
  classical
  let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val])
  let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val])
  refine ⟨s₁, s₂, ?_, ?_, ?_⟩
  · have hval : S.val + (Finset.univ \ S).val = (Finset.univ : Finset (Fin L.length)).val := by
      have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff = Finset.univ := by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      exact congrArg Finset.val hu
    have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) := by
      dsimp only [s₁, s₂]; rw [← Multiset.map_add, hval]
    rw [hmap]
    have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) = (L : Multiset ℕ) := by
      have h1 : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset (Fin L.length)) := by
        simp [Fin.univ_def]
      have hmap_eq : (List.finRange L.length).map (fun i => L[i.val]) = L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [h1, Multiset.map_coe, hmap_eq]
    exact hfl.symm
  · simp [s₁]
  · rfl

private lemma discrete_ivt_sorted {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hAB : A ≤ B)
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hstep : A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  classical
  rcases hstep with hlo | hhi | hG
  · let S := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_take hk], by rw [hsum, sum_finset_take hk]; exact hlo,
      by rw [hsum, sum_finset_take hk]; exact hmin_le⟩
  · let S := Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_drop hk], by rw [hsum, sum_finset_drop hk]; exact hmax_ge,
      by rw [hsum, sum_finset_drop hk]; exact hhi⟩
  · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
        S.card = k → S.sum (fun i => L[i.val]) ≤ B →
        k * L.length - S.sum (fun i => i.val) ≤ rem →
        ∃ T : Finset (Fin L.length), T.card = k ∧
          A ≤ T.sum (fun i => L[i.val]) ∧ T.sum (fun i => L[i.val]) ≤ B := by
      intro rem
      induction rem with
      | zero =>
        intro S hcard hle hrem
        have hSmax : S.sum (fun i => i.val) < k * L.length ∨ k = 0 := by
          by_cases hk0 : k = 0
          · exact Or.inr hk0
          · left
            have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
            simpa [hcard] using this
        rcases hSmax with hlt | rfl
        · omega
        · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0
          have hA0 : A = 0 := by
            have := hmax_ge; simp [maxSum] at this; omega
          exact ⟨∅, rfl, by simp [hA0], by simp⟩
      | succ rem ih =>
        intro S hcard hle hrem
        by_cases hge : A ≤ S.sum (fun i => L[i.val])
        · exact ⟨S, hcard, hge, hle⟩
        · have hne : S ≠ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
            intro heq; rw [heq, sum_finset_drop hk] at hge; exact hge hmax_ge
          rcases finset_exists_adj_step hk S hcard hne with ⟨i, hi, hi_in, hj_not⟩
          let j : Fin L.length := ⟨i.val + 1, hi⟩
          let S' := insert j (S.erase i)
          have hj_ne_i : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          have hj_not_er : j ∉ S.erase i := fun h => hj_not (Finset.mem_of_mem_erase h)
          have hcard' : S'.card = k := by
            rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi_in, hcard]
            have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
            omega
          have hsum_er : (S.erase i).sum (fun x => L[x.val]) + L[i.val] = S.sum (fun x => L[x.val]) :=
            Finset.sum_erase_add S (fun x => L[x.val]) hi_in
          have hsum' : S'.sum (fun x => L[x.val]) = (S.erase i).sum (fun x => L[x.val]) + L[i.val + 1] := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hgap_ij : L[i.val + 1] ≤ L[i.val] + G := hgap i.val hi
          have hle' : S'.sum (fun x => L[x.val]) ≤ B := by omega
          have hidx_er : (S.erase i).sum (fun x => x.val) + i.val = S.sum (fun x => x.val) :=
            Finset.sum_erase_add S (fun x => x.val) hi_in
          have hidx' : S'.sum (fun x => x.val) = S.sum (fun x => x.val) + 1 := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hlt_tot : S.sum (fun x => x.val) < k * L.length := by
            have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty ⟨i, hi_in⟩ (fun x _ => x.isLt)
            simpa [hcard] using this
          exact ih S' hcard' hle' (by omega)
    let S0 := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases hwalk (k * L.length) S0 (finset_card_take hk) (by rw [sum_finset_take hk]; exact hmin_le) (by omega)
      with ⟨T, hTcard, hTge, hTle⟩
    rcases multiset_split_of_finset (L := L) T with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, hTcard], by rw [hsum]; exact hTge, by rw [hsum]; exact hTle⟩

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

private lemma minSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : minSum L j ≤ minSum L k := by
  rw [minSum, minSum]
  have h : (L.take k).take j = L.take j := by rw [List.take_take, Nat.min_eq_left hjk]
  rw [← h]
  have := congrArg List.sum (List.take_append_drop j (L.take k))
  rw [List.sum_append] at this; omega

private lemma maxSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : maxSum L j ≤ maxSum L k := by
  rw [maxSum, maxSum]
  have h : (L.drop (L.length - k)).drop (L.length - j - (L.length - k)) = L.drop (L.length - j) := by
    rw [List.drop_drop]; congr 1; omega
  rw [← h]
  have := congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)))
  rw [List.sum_append] at this; omega

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k ≤ maxSum L k := by
  have h1 : minSum L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
    rw [minSum]
    have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [ht]
  have h2 : maxSum L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
    rw [maxSum]
    have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_drop]; omega
      · intro i h1 h2; simp
    rw [hd]
  rw [h1, h2]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := ih (fun x hx => hfg x (by simp [hx]))
      omega
  exact hsum_le (List.finRange k) _ _ (fun i _ => by
    have hi := i.isLt
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega))

private lemma mul_minSum_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    L.length * minSum L k ≤ k * L.sum := by
  by_cases hk0 : k = 0
  · subst hk0; simp [minSum]
  · by_cases hkl : k = L.length
    · subst hkl; simp [minSum]
    · set A := L.take k
      set B := L.drop k
      have hAlen : A.length = k := by simp only [A, List.length_take, Nat.min_eq_left hk]
      have hBlen : B.length = L.length - k := by simp only [B, List.length_drop]
      have hAB : A.sum + B.sum = L.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hmid : L[k - 1]'(by clear * - hk hk0; omega) ∈ A ∧
          (∀ a ∈ A, a ≤ L[k - 1]'(by clear * - hk hk0; omega)) ∧
          (∀ b ∈ B, L[k - 1]'(by clear * - hk hk0; omega) ≤ b) := by
        refine ⟨?_, ?_, ?_⟩
        · have : A[k - 1]'(by rw [hAlen]; clear * - hk0; omega) = L[k - 1]'(by clear * - hk hk0; omega) := List.getElem_take
          rw [← this]; exact List.getElem_mem (by rw [hAlen]; clear * - hk0; omega)
        · intro a ha
          rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
          rw [hAlen] at hi
          rw [List.getElem_take]
          exact list_getElem_mono_of_pairwise hsort (by clear * - hi hk0; omega) (by clear * - hk hk0; omega)
        · intro b hb
          rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
          rw [hBlen] at hj
          rw [List.getElem_drop]
          exact list_getElem_mono_of_pairwise hsort (by clear * - hk0; omega) (by clear * - hj hk; omega)
      have hlist_le : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, x ≤ m) → l.sum ≤ l.length * m := by
        intro l m hm; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have ha := hm x (by simp); have hb := ih (fun y hy => hm y (by simp [hy])); clear * - ha hb; omega
      have hlist_ge : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, m ≤ x) → l.length * m ≤ l.sum := by
        intro l m hm; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have ha := hm x (by simp); have hb := ih (fun y hy => hm y (by simp [hy])); clear * - ha hb; omega
      have hA_le := hlist_le A (L[k - 1]'(by clear * - hk hk0; omega)) hmid.2.1
      have hB_ge := hlist_ge B (L[k - 1]'(by clear * - hk hk0; omega)) hmid.2.2
      rw [hAlen] at hA_le; rw [hBlen] at hB_ge
      have hcross : (L.length - k) * A.sum ≤ k * B.sum := by
        calc (L.length - k) * A.sum
            ≤ (L.length - k) * (k * L[k - 1]'(by clear * - hk hk0; omega)) := Nat.mul_le_mul_left _ hA_le
          _ = k * ((L.length - k) * L[k - 1]'(by clear * - hk hk0; omega)) := by ring
          _ ≤ k * B.sum := Nat.mul_le_mul_left _ hB_ge
      have hlen : L.length = (L.length - k) + k := by clear * - hk; omega
      change L.length * A.sum ≤ k * L.sum
      calc L.length * A.sum
          = (L.length - k + k) * A.sum := by rw [← hlen]
        _ = (L.length - k) * A.sum + k * A.sum := Nat.add_mul _ _ _
        _ ≤ k * B.sum + k * A.sum := Nat.add_le_add_right hcross _
        _ = k * (A.sum + B.sum) := by ring
        _ = k * L.sum := by rw [hAB]

private lemma mul_maxSum_ge {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    k * L.sum ≤ L.length * maxSum L k := by
  have h1 := mul_minSum_le hsort (show L.length - k ≤ L.length by omega)
  have h2 := minSum_add_maxSum_compl L (show L.length - k ≤ L.length by omega)
  rw [show L.length - (L.length - k) = k by omega] at h2
  have hlen : L.length = (L.length - k) + k := by omega
  nlinarith only [h1, h2, hlen]

private lemma exists_max_below {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (hab : a ≤ b) (ha : P a) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ P k ∧ (k < b → ¬ P (k + 1)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact ⟨0, le_rfl, le_rfl, ha, by omega⟩
  | succ b ih =>
    by_cases hPb : P (b + 1)
    · exact ⟨b + 1, hab, le_rfl, hPb, by omega⟩
    · by_cases heq : a = b + 1
      · subst heq; exact absurd ha hPb
      · rcases ih (by omega) with ⟨k, hak, hkb, hPk, hnext⟩
        refine ⟨k, hak, by omega, hPk, fun hlt => ?_⟩
        by_cases hkb' : k = b
        · subst hkb'; exact hPb
        · exact hnext (by omega)

/-- Strict unit increase of `maxSum` for positive lists when `k < L.length`. -/
private lemma maxSum_succ_ge_add_one {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    {k : ℕ} (hk : k < L.length) :
    maxSum L k + 1 ≤ maxSum L (k + 1) := by
  have hi : L.length - (k + 1) < L.length := by omega
  have hdrop : L.drop (L.length - (k + 1)) =
      L[L.length - (k + 1)]'hi :: L.drop (L.length - (k + 1) + 1) :=
    List.drop_eq_getElem_cons hi
  have hidx : L.length - (k + 1) + 1 = L.length - k := by omega
  simp only [maxSum]
  rw [hdrop, hidx, List.sum_cons]
  have h1 : 1 ≤ L[L.length - (k + 1)]'hi := hpos _ (List.getElem_mem hi)
  omega

/-- Pointwise comparison of equal-length lists implies sum comparison. -/
private lemma list_sum_le_of_getElem_le {A B : List ℕ} (hAB : A.length = B.length)
    (hle : ∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(hAB ▸ hi)) : A.sum ≤ B.sum := by
  induction A generalizing B with
  | nil => cases B with | nil => simp | cons _ _ => simp at hAB
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      simp only [List.sum_cons]
      have h0 : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have htl : as.sum ≤ bs.sum := ih (Nat.succ.inj hAB) (fun i hi => hle (i + 1) (Nat.succ_lt_succ hi))
      omega

/-- Head Golden Crossing for sorted lists: `minSum L (k + 1) ≤ maxSum L k + L[0]`. -/
private lemma head_golden_crossing {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ maxSum L k + L[0]'(by omega) := by
  have htake : L.take (k + 1) = L[0]'(by omega) :: (L.tail).take k := by
    cases L with
    | nil => simp at hk
    | cons a t => simp
  rw [minSum, htake, List.sum_cons, maxSum]
  suffices h : ((L.tail).take k).sum ≤ (L.drop (L.length - k)).sum by omega
  have hlen1 : ((L.tail).take k).length = k := by
    rw [List.length_take, List.length_tail]; omega
  have hlen2 : (L.drop (L.length - k)).length = k := by
    rw [List.length_drop]; omega
  apply list_sum_le_of_getElem_le (by omega)
  intro i hi
  rw [hlen1] at hi
  rw [List.getElem_take, List.getElem_tail, List.getElem_drop]
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

private lemma perm_apply_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (h2 : oL p u = 2) : p (p u) = u ∧ p u ≠ u := by
  have hne : p u ≠ u := fun hf => by have := (oL_eq_one_iff p u).mpr hf; omega
  have hcy : (p.cycleOf u).IsCycle := Equiv.Perm.isCycle_cycleOf p hne
  have hord : orderOf (p.cycleOf u) = 2 := by
    rw [Equiv.Perm.IsCycle.orderOf hcy, ← oL_eq_card_cycleOf hne]; exact h2
  have hpow : (p.cycleOf u) ^ 2 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hpp : (p ^ 2) u = u := by
    have := congrArg (fun q : Perm (Fin d) => q u) hpow
    simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
  exact ⟨by simpa [sq] using hpp, hne⟩

private lemma sameCycle_eq_or_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u v : Fin d}
    (h2 : oL p u = 2) (hsc : p.SameCycle u v) : v = u ∨ v = p u := by
  rcases perm_apply_apply_of_oL_two h2 with ⟨hpp, _⟩
  rcases hsc with ⟨k, rfl⟩
  have hpow : ∀ n : ℕ, (p ^ n) u = u ∨ (p ^ n) u = p u := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, hpp])
  have hinv : p⁻¹ u = p u := by rw [inv_eq_iff_eq]; exact hpp.symm
  cases k with
  | ofNat n => simpa using hpow n
  | negSucc n =>
    have hneg : ∀ m : ℕ, (p⁻¹ ^ m) u = u ∨ (p⁻¹ ^ m) u = p u := by
      intro m; induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h
        · exact Or.inr (by rw [h, hinv])
        · exact Or.inl (by rw [h, perm_inv_apply])
    simpa [zpow_negSucc, inv_pow] using hneg (n + 1)

/-- Genus-0 multi-tree with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`
    (lying on distinct `y`-cycles and distinct `z`-cycles). -/
private def HasMultiTreeTwoEdges (d : ℕ) (b c : Multiset ℕ) (w₁ v₁ w₂ v₂ : ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧
    oL y u₂ = w₂ ∧ oL z u₂ = v₂ ∧
    ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

/-- Arbitrary-face map with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private def HasTwoEdges (d : ℕ) (a b c : Multiset ℕ) (w₁ v₁ w₂ v₂ : ℕ) : Prop :=
  ∃ x y z : Perm (Fin d), ∃ u₁ u₂ : Fin d,
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u₁ = w₁ ∧ oL z u₁ = v₁ ∧
    oL y u₂ = w₂ ∧ oL z u₂ = v₂ ∧
    ¬ y.SameCycle u₁ u₂ ∧ ¬ z.SameCycle u₁ u₂

private lemma hasMultiTreeTwoEdges_cast {d d' : ℕ} (hd : d = d') {b c : Multiset ℕ}
    {w₁ v₁ w₂ v₂ : ℕ} (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d' b c w₁ v₁ w₂ v₂ := by
  subst hd; exact h

private lemma hasMultiTreeTwoEdges_swap_edges {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d b c w₂ v₂ w₁ v₁ := by
  rcases h with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  exact ⟨x, y, z, u₂, u₁, hxyz, htr, hfx, hfy, hfz, hy2, hz2, hy1, hz1,
    fun hc => hny hc.symm, fun hc => hnz hc.symm⟩

private lemma hasMultiTreeTwoEdges_symm {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d c b v₁ w₁ v₂ w₂ := by
  rcases h with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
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
  have hfx' : fullCycleType x⁻¹ =
      (c.card + b.card - 1) ::ₘ Multiset.replicate (d - (c.card + b.card - 1)) 1 := by
    rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  exact ⟨x⁻¹, z⁻¹, y⁻¹, u₁, u₂, hxyz', htr', hfx',
    by rw [fullCycleType_inv, hfz], by rw [fullCycleType_inv, hfy],
    by rw [oL_inv, hz1], by rw [oL_inv, hy1],
    by rw [oL_inv, hz2], by rw [oL_inv, hy2],
    fun hc => hnz ((sameCycle_inv_iff z u₁ u₂).mp hc),
    fun hc => hny ((sameCycle_inv_iff y u₁ u₂).mp hc)⟩

private lemma hasTwoEdges_of_multiTreeTwoEdges {d : ℕ} {b c : Multiset ℕ} {w₁ v₁ w₂ v₂ : ℕ}
    (h : HasMultiTreeTwoEdges d b c w₁ v₁ w₂ v₂) :
    HasTwoEdges d ((b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1)
      b c w₁ v₁ w₂ v₂ := by
  rcases h with ⟨x, y, z, u₁, u₂, rest⟩
  exact ⟨x, y, z, u₁, u₂, rest⟩

private lemma hasEdgeAt_of_r1Edge {d f : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (h : HasR1Edge d f b c w v) :
    HasEdgeAt d (f ::ₘ Multiset.replicate (d - f) 1) b c w v := by
  rcases h with ⟨x, y, z, u, rest⟩
  exact ⟨x, y, z, u, rest⟩

private lemma multiset_pair_eq_add (a b : ℕ) : ({a, b} : Multiset ℕ) = {a} + {b} := by
  rw [Multiset.singleton_add]; rfl

private lemma finset_inv_mem_of_mapsTo {α : Type*} [DecidableEq α] (S : Finset α) (a : Perm α)
    (hmaps : ∀ v ∈ S, a v ∈ S) {u : α} (hu : u ∈ S) : a⁻¹ u ∈ S := by
  have hsub : S.image a ⊆ S := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩; exact hmaps v hv
  have hcard : S.card ≤ (S.image a).card := by
    rw [Finset.card_image_of_injective S a.injective]
  have heq : S.image a = S := Finset.eq_of_subset_of_card_le hsub hcard
  have hu' : u ∈ S.image a := by rw [heq]; exact hu
  rcases Finset.mem_image.mp hu' with ⟨v, hv, hav⟩
  rw [← hav, perm_inv_apply]; exact hv

/-- Helper: in any genus-0 multi-tree (`fullCycleType x = f ::ₘ replicate (d - f) 1`),
    `oL x v = f` whenever `v` is NOT fixed by `x` (`x v ≠ v`). -/
private lemma oL_eq_f_of_multiTree {d f : ℕ} {x : Perm (Fin d)}
    (hfx : fullCycleType x = f ::ₘ Multiset.replicate (d - f) 1)
    {v : Fin d} (hxv : x v ≠ v) : oL x v = f := by
  have hmem : oL x v ∈ fullCycleType x := oL_mem_fullCycleType x v
  rw [hfx, Multiset.mem_cons] at hmem
  rcases hmem with h | h
  · exact h
  · exfalso
    have h1 : oL x v = 1 := Multiset.eq_of_mem_replicate h
    exact hxv ((oL_eq_one_iff x v).mp h1)

/-- If `oL p u = 2`, then `p (p u) = u`. -/
private lemma apply_apply_of_oL_two {d : ℕ} {p : Perm (Fin d)} {u : Fin d}
    (h2 : oL p u = 2) : p (p u) = u := by
  have hne : p u ≠ u := fun h => by have := (oL_eq_one_iff p u).mpr h; omega
  have hsc : p.SameCycle u (p (p u)) := sameCycle_of_nat_pow (k := 2) (by simp [pow_two])
  rcases sameCycle_eq_or_apply_of_oL_two h2 hsc with h | h
  · exact h
  · exact absurd (p.injective h) hne

/-- For any positive multiset `M`, `2 * M.card ≤ M.sum + M.count 1`. -/
private lemma multiset_sum_add_count1_ge_two_card (M : Multiset ℕ)
    (hpos : ∀ x ∈ M, 0 < x) : 2 * M.card ≤ M.sum + M.count 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx => hpos x (Multiset.mem_cons_of_mem hx))
    by_cases ha1 : a = 1
    · subst ha1
      simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self]
      omega
    · simp only [Multiset.card_cons, Multiset.sum_cons,
        Multiset.count_cons_of_ne (Ne.symm ha1)]
      omega

/-- In a transitive triple `(x, y, z)`, if `u₁` and `u₂` lie on distinct `z`-cycles,
    then `u₁`'s `z`-cycle contains a dart `u` with `x (y u) ≠ y u`. -/
private lemma exists_nonfixed_on_z_cycle {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    {u₁ u₂ : Fin d} (hnz : ¬ z.SameCycle u₁ u₂) :
    ∃ u : Fin d, z.SameCycle u₁ u ∧ x (y u) ≠ y u := by
  by_contra hall
  push Not at hall
  have hy_eq_zinv : ∀ u : Fin d, z.SameCycle u₁ u → y u = z⁻¹ u := by
    intro u hu
    have h1 : (x * y * z) (z⁻¹ u) = z⁻¹ u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply, perm_apply_inv] at h1
    rw [hall u hu] at h1
    exact h1
  have hstab : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
      ∀ u : Fin d, z.SameCycle u₁ u → z.SameCycle u₁ (g u) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; intro u hu
        have hzu : z.SameCycle u₁ (z u) := hu.trans ⟨1, rfl⟩
        have hyzu : y (z u) = u := by rw [hy_eq_zinv (z u) hzu, perm_inv_apply]
        have h1 : x u = u := by
          have := hall (z u) hzu; rwa [hyzu] at this
        rwa [h1]
      · rw [hg]; intro u hu; rw [hy_eq_zinv u hu]; exact hu.trans ⟨-1, rfl⟩
      · rw [hg]; intro u hu; exact hu.trans ⟨1, rfl⟩
    | one => intro u hu; exact hu
    | mul a b _ _ ha hb => intro u hu; exact ha (b u) (hb u hu)
    | inv a _ ha =>
      intro u hu
      have hmaps : ∀ v ∈ orbSet z u₁, a v ∈ orbSet z u₁ :=
        fun v hv => mem_orbSet.mpr (ha v (mem_orbSet.mp hv))
      exact mem_orbSet.mp (finset_inv_mem_of_mapsTo (orbSet z u₁) a hmaps (mem_orbSet.mpr hu))
  rcases htr u₁ u₂ with ⟨g, hg, hgu⟩
  exact hnz (by rw [← hgu]; exact hstab g hg u₁ (SameCycle.refl z u₁))

/-- In a transitive triple `(x, y, z)` on `Fin d` with `3 ≤ d`, if `oL y u = 2` and `oL z u = 2`,
    then neither `u` nor `z u` is fixed by `x` (otherwise `{u, z u}` would be invariant). -/
private lemma x_ne_self_of_22_edge {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z) (hd3 : 3 ≤ d)
    {u : Fin d} (hy2 : oL y u = 2) (hz2 : oL z u = 2) :
    x u ≠ u ∧ x (z u) ≠ z u := by
  have hzu_ne : z u ≠ u := fun h => by
    have := (oL_eq_one_iff z u).mpr h; omega
  have hzzu : z (z u) = u := apply_apply_of_oL_two hz2
  have hyyu : y (y u) = u := apply_apply_of_oL_two hy2
  have hinv_aux : y u ≠ z u := by
    intro hyz
    have hinv : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
        g u = u ∨ g u = z u := by
      have hset : ∀ g ∈ ({x, y, z} : Set (Perm (Fin d))),
          (g u = u ∨ g u = z u) ∧ (g (z u) = u ∨ g (z u) = z u) := by
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with hg | hg | hg
        · rw [hg]
          have hx1 : x (z u) = z u := by
            have h2 : (x * y * z) (z u) = z u := by rw [hxyz]; rfl
            simp only [Perm.mul_apply, hzzu, hyz] at h2
            exact h2
          have hx0 : x u = u := by
            have h1 : (x * y * z) u = u := by rw [hxyz]; rfl
            simp only [Perm.mul_apply, ← hyz, hyyu] at h1
            exact h1
          exact ⟨Or.inl hx0, Or.inr hx1⟩
        · rw [hg]; exact ⟨Or.inr hyz, Or.inl (by rw [← hyz, hyyu])⟩
        · rw [hg]; exact ⟨Or.inr rfl, Or.inl hzzu⟩
      let S : Set (Fin d) := {u, z u}
      have hstab : ∀ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))),
          g u ∈ S ∧ g (z u) ∈ S := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem g hg =>
          rcases hset g hg with ⟨h1, h2⟩
          exact ⟨by simpa [S] using h1, by simpa [S] using h2⟩
        | one => exact ⟨by simp [S], by simp [S]⟩
        | mul a b _ _ ha hb =>
          constructor
          · simp only [Perm.mul_apply]
            rcases hb.1 with hb1 | hb1 <;> rw [hb1]
            · exact ha.1
            · exact ha.2
          · simp only [Perm.mul_apply]
            rcases hb.2 with hb2 | hb2 <;> rw [hb2]
            · exact ha.1
            · exact ha.2
        | inv a _ ha =>
          have hsurj : ∀ t ∈ S, ∃ s ∈ S, a s = t := by
            by_cases h1 : a u = u
            · have h2 : a (z u) = z u := by
                rcases ha.2 with h2 | h2
                · exact absurd (a.injective (h2.trans h1.symm)) hzu_ne
                · exact h2
              intro t ht; rcases ht with ht | ht
              · rw [ht]; exact ⟨u, Or.inl rfl, h1⟩
              · rw [ht]; exact ⟨z u, Or.inr rfl, h2⟩
            · have h1' : a u = z u := (ha.1).resolve_left h1
              have h2 : a (z u) = u := by
                rcases ha.2 with h2 | h2
                · exact h2
                · exact absurd (a.injective (h2.trans h1'.symm)) hzu_ne
              intro t ht; rcases ht with ht | ht
              · rw [ht]; exact ⟨z u, Or.inr rfl, h2⟩
              · rw [ht]; exact ⟨u, Or.inl rfl, h1'⟩
          constructor
          · rcases hsurj u (Or.inl rfl) with ⟨s, hs, has⟩
            rw [← has, perm_inv_apply]; exact hs
          · rcases hsurj (z u) (Or.inr rfl) with ⟨s, hs, has⟩
            rw [← has, perm_inv_apply]; exact hs
      intro g hg
      exact (hstab g hg).1
    have hex : ∃ v : Fin d, v ≠ u ∧ v ≠ z u := by
      by_contra hall
      push Not at hall
      have hcard : Fintype.card (Fin d) ≤ ({u, z u} : Finset (Fin d)).card := by
        refine Finset.card_le_card ?_
        intro v _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : v = u
        · exact Or.inl h1
        · exact Or.inr (hall v h1)
      have hle2 : ({u, z u} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
      simp only [Fintype.card_fin] at hcard
      omega
    rcases hex with ⟨v, hvu, hvz⟩
    rcases htr u v with ⟨g, hg, hguv⟩
    rcases hinv g hg with h1 | h1 <;> rw [hguv] at h1
    · exact hvu h1
    · exact hvz h1
  constructor
  · intro hxu
    have h1 : (x * y * z) u = u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply] at h1
    have hyzu : y (z u) = u := x.injective (h1.trans hxu.symm)
    have hyz : y u = z u := y.injective (by rw [hyyu, hyzu])
    exact hinv_aux hyz
  · intro hxzu
    have h1 : (x * y * z) (z u) = z u := by rw [hxyz]; rfl
    simp only [Perm.mul_apply, hzzu] at h1
    have hyz : y u = z u := x.injective (h1.trans hxzu.symm)
    exact hinv_aux hyz

/-- `lift_opA` on `u₁` (preserving `u₂`, incrementing `w₁` and `v₁` by `+1` and `d` by `+1`). -/
private lemma twoEdges_lift_opA_first {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges (d + 1) ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem) ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem)
      (w₁ + 1) (v₁ + 1) w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  obtain ⟨hxyz', htr', hfx', hfy', hfz', hy_ne, hy_eq, hz_ne, hz_eq⟩ :=
    lift_opA hxyz htr u₁
  have hcard : (w₁ ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  have hcard' : ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem).card + ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, u₁.succ, u₂.succ, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard', hfx', hfx, hcard]
    have hrep : d + 1 - (b_rem.card + c_rem.card + 3) =
        (d - (b_rem.card + c_rem.card + 3)) + 1 := by omega
    rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
  · rw [hfy, hy1] at hfy'
    have hc : fullCycleType (swap u₁.succ 0 * ext0 y) + {w₁} =
        ((w₁ + 1) ::ₘ w₂ ::ₘ b_rem) + {w₁} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfz, hz1] at hfz'
    have hc : fullCycleType (ext0 z * swap u₁.succ 0) + {v₁} =
        ((v₁ + 1) ::ₘ v₂ ::ₘ c_rem) + {v₁} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [(hy_eq u₁ (SameCycle.refl y u₁)).1, hy1]
  · rw [(hz_eq u₁ (SameCycle.refl z u₁)).1, hz1]
  · rw [(hy_ne u₂ hny).1, hy2]
  · rw [(hz_ne u₂ hnz).1, hz2]
  · exact (hy_ne u₂ hny).2
  · exact (hz_ne u₂ hnz).2

/-- `lift_opW` on `u₁` when `d = f` (`fullCycleType x = {d - 1}`), adding `1` to `c_rem`
    and incrementing `w₁ - 1 ↦ w₁` and `d - 1 ↦ d`. -/
private lemma twoEdges_lift_opW_first {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw₁ : 2 ≤ w₁) (hdf : b_rem.card + c_rem.card + 4 = d)
    (ht : HasMultiTreeTwoEdges (d - 1) ((w₁ - 1) ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem)
      (w₁ - 1) v₁ w₂ v₂) :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ (1 ::ₘ c_rem)) w₁ v₁ w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  have hcard_old : ((w₁ - 1) ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 = d - 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_old, Nat.sub_self, Multiset.replicate_zero] at hfx
  have hox : oL x (y u₁) = d - 1 := oL_eq_of_fullCycleType_singleton hfx (y u₁)
  obtain ⟨hxyz', htr', hfx', hfy', hfz', _, _, _, hy_ne, hy_eq, hz_eq⟩ :=
    lift_opW hxyz htr u₁
  apply hasMultiTreeTwoEdges_cast (show (d - 1) + 1 = d by omega)
  have hcard_new : (w₁ ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ (1 ::ₘ c_rem)).card - 1 =
      (d - 1) + 1 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, u₁.succ, u₂.succ, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_new, Nat.sub_self, Multiset.replicate_zero]
    rw [hfx, hox] at hfx'
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  · rw [hfy, hy1, show w₁ - 1 + 1 = w₁ by omega] at hfy'
    have hc : fullCycleType (ext0 y * swap u₁.succ 0) + {w₁ - 1} =
        (w₁ ::ₘ w₂ ::ₘ b_rem) + {w₁ - 1} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfz', hfz]; simp only [← Multiset.singleton_add]; abel
  · rw [(hy_eq u₁ (SameCycle.refl y u₁)).1, hy1]; omega
  · rw [(hz_eq u₁).1, hz1]
  · rw [(hy_ne u₂ hny).1, hy2]
  · rw [(hz_eq u₂).1, hz2]
  · exact (hy_ne u₂ hny).2
  · intro hsc; exact hnz (((hz_eq u₁).2 u₂).mp hsc)

/-- Boundary-leaf wrapper (`w₁ = 1`): peels `(1, v₁)` via `lift_opB` from `HasMultiTreeEdgeAt`
    on `(w₂, v₂)` with `(v₁ - 1) ::ₘ c_rem`. -/
private lemma twoEdges_of_w1_eq_one {d v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv₁ : 2 ≤ v₁) (_hw₂ : 1 ≤ w₂) (_hv₂ : 1 ≤ v₂)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ b_rem) (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem) w₂ v₂) :
    HasMultiTreeTwoEdges d (1 ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) 1 v₁ w₂ v₂ := by
  rcases ht with ⟨x, y, z, u₂, hxyz, htr, hfx, hfy, hfz, hy2, hz2⟩
  obtain ⟨u₁, hnz_u2, hzu₁⟩ :=
    exists_other_elem_of_fullCycleType z u₂ (k := v₁ - 1) (rest := c_rem) (by rw [hz2]; exact hfz)
  have hnz : ¬ z.SameCycle u₁ u₂ := fun h => hnz_u2 h.symm
  rcases exists_nonfixed_on_z_cycle hxyz htr hnz with ⟨u, hsc_u, hxyu⟩
  have hzu : oL z u = v₁ - 1 := by rw [← oL_of_sameCycle hsc_u, hzu₁]
  have hnz' : ¬ z.SameCycle u u₂ := fun h => hnz (hsc_u.trans h)
  have hf_old : (w₂ ::ₘ b_rem).card + (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 2 := by
    simp only [Multiset.card_cons]; omega
  have hox : oL x (y u) = b_rem.card + c_rem.card + 2 := by
    rw [hf_old] at hfx
    exact oL_eq_f_of_multiTree hfx hxyu
  obtain ⟨hxyz', htr', hfx', hfy', hfz', hy0, hz0, hsc0, hz_ne, _, hy_eq⟩ :=
    lift_opB hxyz htr u
  apply hasMultiTreeTwoEdges_cast (show (d - 1) + 1 = d by omega)
  have hcard' : (1 ::ₘ w₂ ::ₘ b_rem).card + (v₁ ::ₘ v₂ ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  refine ⟨_, _, _, (0 : Fin ((d - 1) + 1)), u₂.succ, hxyz', htr', ?_, ?_, ?_, hy0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_old] at hfx
    rw [hcard']
    rw [hfx, hox] at hfx'
    have hrep : (d - 1) + 1 - (b_rem.card + c_rem.card + 3) =
        d - 1 - (b_rem.card + c_rem.card + 2) := by omega
    rw [hrep]
    have hc : fullCycleType (ext0 x * swap (y u).succ 0) + {b_rem.card + c_rem.card + 2} =
        ((b_rem.card + c_rem.card + 3) ::ₘ
          Multiset.replicate (d - 1 - (b_rem.card + c_rem.card + 2)) 1) +
        {b_rem.card + c_rem.card + 2} := by
      rw [hfx']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfy', hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, hzu, show v₁ - 1 + 1 = v₁ by omega] at hfz'
    have hc : fullCycleType (swap u.succ 0 * ext0 z) + {v₁ - 1} =
        (v₁ ::ₘ v₂ ::ₘ c_rem) + {v₁ - 1} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hz0, hzu]; omega
  · rw [(hy_eq u₂).1, hy2]
  · rw [(hz_ne u₂ hnz').1, hz2]
  · exact fun hsc => ext0_not_sameCycle_zero y u₂ hsc.symm
  · intro hsc; exact (hz_ne u₂ hnz').2 (hsc0.trans hsc)

/-- Symmetric boundary-leaf wrapper (`v₁ = 1`). -/
private lemma twoEdges_of_v1_eq_one {d w₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw₁ : 2 ≤ w₁) (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ (w₁ - 1) ::ₘ b_rem) (v₂ ::ₘ c_rem) w₂ v₂) :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (1 ::ₘ v₂ ::ₘ c_rem) w₁ 1 w₂ v₂ :=
  hasMultiTreeTwoEdges_symm (twoEdges_of_w1_eq_one hw₁ hv₂ hw₂ (by omega) (edgeAt_symm ht))

/-- Singleton-white genus-0 star with two black cycles `{v₁, v₂}`. -/
private lemma edgeAt_star_B {d v₁ v₂ : ℕ} (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) (hs : v₁ + v₂ = d) :
    HasMultiTreeEdgeAt d {d} {v₁, v₂} d v₁ := by
  have hr : HasR1 d 2 {d} {v₁, v₂} :=
    hasR1_star_left 0 (by omega) (by omega) (by simp)
      (fun y hy => by
        simp at hy
        rcases hy with rfl | rfl <;> omega)
      (by simp; omega) (by simp)
  rcases hasR1Edge_of_star_left (v := v₁) (cr := {v₂}) hr with
    ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  refine ⟨x, y, z, u, hxyz, htr, ?_, hfy, hfz, hyu, hzu⟩
  simpa using hfx

/-- Exact `f = 3` base (`b_rem = 0, c_rem = 0`, `w₁ + w₂ = v₁ + v₂ = d ≥ 3`, `w₁ ≠ v₁`):
    built by strong induction on `d` (peeling `lift_opA` whenever all four parts are `≥ 2`,
    and closing the 1-endpoint base via `twoEdges_of_w1_eq_one` + `edgeAt_star_B`). -/
private lemma twoEdges_f3 :
    ∀ (d : ℕ) {w₁ v₁ w₂ v₂ : ℕ},
    1 ≤ w₁ → 1 ≤ v₁ → 1 ≤ w₂ → 1 ≤ v₂ →
    3 ≤ w₁ + v₁ → 3 ≤ w₂ + v₂ →
    w₁ + w₂ = d → v₁ + v₂ = d → w₁ ≠ v₁ →
    HasMultiTreeTwoEdges d {w₁, w₂} {v₁, v₂} w₁ v₁ w₂ v₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w₁ v₁ w₂ v₂ hw1 hv1 hw2 hv2 hwv1 hwv2 hbs hcs hne
    by_cases hw1_1 : w₁ = 1
    · subst hw1_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₂} {v₂, v₁ - 1} w₂ v₂ := by
        rw [show w₂ = d - 1 by clear * - hbs; omega]
        exact edgeAt_star_B hv2 (by clear * - hwv1; omega) (by clear * - hcs hv1; omega)
      exact twoEdges_of_w1_eq_one (by clear * - hwv1; omega) hw2 hv2 (by simp; clear * - hcs hv2 hwv1; omega) hsub
    by_cases hv1_1 : v₁ = 1
    · subst hv1_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₂, w₁ - 1} {v₂} w₂ v₂ := by
        rw [show v₂ = d - 1 by clear * - hcs; omega]
        exact edgeAt_symm (edgeAt_star_B hw2 (by clear * - hwv1; omega) (by clear * - hbs hw1; omega))
      exact twoEdges_of_v1_eq_one (by clear * - hwv1; omega) hw2 hv2 (by simp; clear * - hbs hw2 hwv1; omega) hsub
    by_cases hw2_1 : w₂ = 1
    · subst hw2_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₁} {v₁, v₂ - 1} w₁ v₁ := by
        rw [show w₁ = d - 1 by clear * - hbs; omega]
        exact edgeAt_star_B hv1 (by clear * - hwv2; omega) (by clear * - hcs hv2; omega)
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_w1_eq_one (by clear * - hwv2; omega) hw1 hv1 (by simp; clear * - hcs hv1 hwv2; omega) hsub)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap v₂ v₁] at hres
    by_cases hv2_1 : v₂ = 1
    · subst hv2_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₁, w₂ - 1} {v₁} w₁ v₁ := by
        rw [show v₁ = d - 1 by clear * - hcs; omega]
        exact edgeAt_symm (edgeAt_star_B hw1 (by clear * - hwv2; omega) (by clear * - hbs hw2; omega))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_v1_eq_one (by clear * - hwv2; omega) hw1 hv1 (by simp; clear * - hbs hw1 hwv2; omega) hsub)
      rwa [Multiset.cons_swap w₂ w₁, Multiset.cons_swap 1 v₁] at hres
    have hsub := ih (d - 1) (by clear * - hbs hw1 hw2; omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
      (by clear * - hw1 hw1_1; omega) (by clear * - hv1 hv1_1; omega) hw2 hv2
      (by clear * - hw1 hw1_1 hv1 hv1_1 hne; omega) hwv2
      (by clear * - hbs hw1; omega) (by clear * - hcs hv1; omega) (by clear * - hne hw1 hv1; omega)
    have hlift := twoEdges_lift_opA_first (b_rem := 0) (c_rem := 0) (by simp; clear * - hbs hw1 hw1_1 hw2 hw2_1; omega) hsub
    have hres := hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by clear * - hbs hw1; omega) hlift
    simpa [show w₁ - 1 + 1 = w₁ by clear * - hw1; omega, show v₁ - 1 + 1 = v₁ by clear * - hv1; omega] using hres

/-- Case 2 helper for `universal_multiTree_twoEdges`: `(w₁, v₁, w₂, v₂) = (2, 2, 2, 2)` via
    `subdiv_z2_add_y2` applied to `universal_multiTree_edgeAt (d - 2) (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2`. -/
private lemma twoEdges_2222 {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbs : 2 + 2 + b_rem.sum = d) (hcs : 2 + 2 + c_rem.sum = d)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeTwoEdges d (2 ::ₘ 2 ::ₘ b_rem) (2 ::ₘ 2 ::ₘ c_rem) 2 2 2 2 := by
  have hd_ge5 : 5 ≤ d := by
    rcases h1 with h1b | h1c
    · have := Multiset.le_sum_of_mem h1b; clear * - this hbs; omega
    · have := Multiset.le_sum_of_mem h1c; clear * - this hcs; omega
  have hf_sub : 3 ≤ b_rem.card + c_rem.card + 1 := by
    rcases h1 with h1b | h1c
    · have hc1 : 1 ≤ b_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1b)
      have hc2 : 1 ≤ c_rem.card := by
        by_contra h0
        have hc0 : c_rem = 0 := Multiset.card_eq_zero.mp (by clear * - h0; omega)
        subst hc0; simp only [Multiset.sum_zero, add_zero] at hcs
        have := Multiset.le_sum_of_mem h1b; clear * - this hbs hcs; omega
      clear * - hc1 hc2; omega
    · have hc1 : 1 ≤ c_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1c)
      have hc2 : 1 ≤ b_rem.card := by
        by_contra h0
        have hb0 : b_rem = 0 := Multiset.card_eq_zero.mp (by clear * - h0; omega)
        subst hb0; simp only [Multiset.sum_zero, add_zero] at hbs
        have := Multiset.le_sum_of_mem h1c; clear * - this hbs hcs; omega
      clear * - hc1 hc2; omega
  have hcard' : (2 ::ₘ 2 ::ₘ b_rem).card + (2 ::ₘ 2 ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; clear * -; omega
  have hrep : (d - 2) + 2 - (b_rem.card + c_rem.card + 3) =
      d - 2 - (b_rem.card + c_rem.card + 1) := by clear * - hd_ge5; omega
  have hsub : HasMultiTreeEdgeAt (d - 2) (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 :=
    universal_multiTree_edgeAt (d - 2) hf_sub (by decide) (by decide) (by decide)
      hbr_pos hcr_pos (by clear * - hbs; omega) (by clear * - hcs; omega) (by clear * - hfd; omega) h1
  rcases hsub with ⟨x, y, z, a, hxyz, htr, hfx, hfy, hfz, hya, hza⟩
  set b := z a
  have hab : a ≠ b := fun h => by
    have := (oL_eq_one_iff z a).mpr h.symm; clear * - this hza; omega
  have hzb : z b = a := apply_apply_of_oL_two hza
  have ⟨hxa, hxb⟩ := x_ne_self_of_22_edge hxyz htr (by clear * - hd_ge5; omega) hya hza
  have hf_old : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; clear * -; omega
  rw [hf_old] at hfx
  have hoxa : oL x a = b_rem.card + c_rem.card + 1 := oL_eq_f_of_multiTree hfx hxa
  have hsc_ab : x.SameCycle a b := by
    by_contra hns
    exact hxb (x_fix_of_not_sameCycle_r1 (by clear * - hf_sub; omega) hfx hoxa b hns)
  obtain ⟨hxyz', htr', hfy', hfz', hyp0, hzp0, hy_old, _, hfx_same, _⟩ :=
    subdiv_z2_add_y2 hxyz htr hab rfl hzb
  apply hasMultiTreeTwoEdges_cast (show (d - 2) + 2 = d by clear * - hd_ge5; omega)
  let p0 : Fin ((d - 2) + 2) := 0
  let p1 : Fin ((d - 2) + 2) := (0 : Fin ((d - 2) + 1)).succ
  let a' : Fin ((d - 2) + 2) := a.succ.succ
  let b' : Fin ((d - 2) + 2) := b.succ.succ
  let x' := swap b' p0 * swap a' p1 * ext0 (ext0 x)
  let y' := ext0 (ext0 y) * swap p0 p1
  let z' := (swap b' p0 * ext0 (ext0 z) * swap b' p0) * swap b' p1
  have hp01 : p0 ≠ p1 := (Fin.succ_ne_zero _).symm
  have ha'0 : a' ≠ p0 := Fin.succ_ne_zero _
  have hb'0 : b' ≠ p0 := Fin.succ_ne_zero _
  have ha'1 : a' ≠ p1 := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
  have hb'1 : b' ≠ p1 := fun h => Fin.succ_ne_zero b (Fin.succ_injective _ h)
  have ha'b' : a' ≠ b' := fun h => hab (Fin.succ_injective _ (Fin.succ_injective _ h))
  have hyp0_val : y' p0 = p1 := by
    simp only [y', Perm.mul_apply, swap_apply_left, p1, ext0_succ, ext0_zero]
  have hyp1_val : y' p1 = p0 := by
    simp only [y', Perm.mul_apply, swap_apply_right, p0, ext0_zero]
  have hyp1 : oL y' p1 = 2 := by
    rw [← oL_of_sameCycle ⟨1, by simpa using hyp0_val⟩, hyp0]
  have hya' : oL y' a' = 2 := by rw [hy_old a, hya]
  have hny : ¬ y'.SameCycle p1 a' := by
    intro hsc
    rcases sameCycle_eq_or_apply_of_oL_two hyp1 hsc with h | h
    · exact ha'1 h
    · rw [hyp1_val] at h; exact ha'0 h
  have hz_p0 : z' p0 = a' := by
    simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hb'0.symm hp01, swap_apply_right]
    have : ext0 (ext0 z) b' = a' := by simp only [b', a', ext0_succ, hzb]
    rw [this, swap_apply_of_ne_of_ne ha'b' ha'0]
  have hz_p1 : z' p1 = b' := by
    simp only [z', Perm.mul_apply, swap_apply_right, swap_apply_left]
    have : ext0 (ext0 z) p0 = p0 := by simp only [p0, ext0_zero]
    rw [this, swap_apply_right]
  have hz_b' : z' b' = p1 := by
    simp only [z', Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
    have : ext0 (ext0 z) p1 = p1 := by simp only [p1, ext0_succ, ext0_zero]
    rw [this, swap_apply_of_ne_of_ne hb'1.symm hp01.symm]
  have hza' : oL z' a' = 2 := by
    rw [← oL_of_sameCycle ⟨1, by simpa using hz_p0⟩, hzp0]
  have hzp1 : oL z' p1 = 2 :=
    oL_eq_two_of_involution (by rw [hz_p1]; exact hb'1) (by rw [hz_p1, hz_b'])
  have hnz : ¬ z'.SameCycle p1 a' := by
    intro hsc
    rcases sameCycle_eq_or_apply_of_oL_two hzp1 hsc with h | h
    · exact ha'1 h
    · rw [hz_p1] at h; exact ha'b' h
  refine ⟨x', y', z', p1, a', hxyz', htr', ?_, ?_, ?_, hyp1, hzp1, hya', hza', hny, hnz⟩
  · rw [hcard', hrep]
    have hfx_s := hfx_same hsc_ab
    rw [hoxa, hfx] at hfx_s
    have hc : fullCycleType x' + {b_rem.card + c_rem.card + 1} =
        ((b_rem.card + c_rem.card + 3) ::ₘ
          Multiset.replicate (d - 2 - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card + 1} := by
      rw [hfx_s]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  · rw [hfy', hfy]
  · rw [hfz', hfz]

/-- Boundary helper for `universal_multiTree_twoEdges`: `w₁ = 1`. -/
private lemma twoEdges_step_w1_one {d v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv₁ : 2 ≤ v₁) (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂) (hwv2 : 3 ≤ w₂ + v₂)
    (hbrp : ∀ x ∈ b_rem, 0 < x) (hcrp : ∀ y ∈ c_rem, 0 < y)
    (hbs : 1 + w₂ + b_rem.sum = d) (hcs : v₁ + v₂ + c_rem.sum = d)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeTwoEdges d (1 ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) 1 v₁ w₂ v₂ := by
  have hcard_pos : 1 ≤ b_rem.card + c_rem.card := by
    rcases h1 with h1b | h1c
    · have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1b); omega
    · have := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1c); omega
  have hsub : HasMultiTreeEdgeAt (d - 1) (w₂ ::ₘ b_rem) (v₂ ::ₘ (v₁ - 1) ::ₘ c_rem) w₂ v₂ :=
    universal_multiTree_edgeAt (d - 1) (by simp; omega) hw₂ hv₂ hwv2
      hbrp (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hcrp y))
      (by omega) (by simp; omega) (by simp; omega)
      (h1.elim Or.inl (fun h => Or.inr (Multiset.mem_cons_of_mem h)))
  exact twoEdges_of_w1_eq_one hv₁ hw₂ hv₂ hfd hsub

/-- Subcase 3b helper for `universal_multiTree_twoEdges`: `d = f`, all four endpoints `≥ 2`,
    and not all four equal to `2`. -/
private lemma twoEdges_step_df {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw1_2 : 2 ≤ w₁) (hv1_2 : 2 ≤ v₁) (hw2_2 : 2 ≤ w₂) (hv2_2 : 2 ≤ v₂)
    (hnot2222 : ¬ (w₁ = 2 ∧ v₁ = 2 ∧ w₂ = 2 ∧ v₂ = 2))
    (hbrp : ∀ x ∈ b_rem, 0 < x) (hcrp : ∀ y ∈ c_rem, 0 < y)
    (hbs : w₁ + w₂ + b_rem.sum = d) (hcs : v₁ + v₂ + c_rem.sum = d)
    (hdf : d = b_rem.card + c_rem.card + 3) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (ih : ∀ {w₁' v₁' w₂' v₂' : ℕ} {b' c' : Multiset ℕ},
      1 ≤ w₁' → 1 ≤ v₁' → 1 ≤ w₂' → 1 ≤ v₂' →
      3 ≤ w₁' + v₁' → 3 ≤ w₂' + v₂' →
      (∀ x ∈ b', 0 < x) → (∀ y ∈ c', 0 < y) →
      w₁' + w₂' + b'.sum = d - 1 → v₁' + v₂' + c'.sum = d - 1 →
      b'.card + c'.card + 3 ≤ d - 1 → (1 ∈ b' ∨ 1 ∈ c') →
      HasMultiTreeTwoEdges (d - 1) (w₁' ::ₘ w₂' ::ₘ b') (v₁' ::ₘ v₂' ::ₘ c') w₁' v₁' w₂' v₂') :
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ := by
  have h9 : 9 ≤ w₁ + v₁ + w₂ + v₂ := by
    by_contra hlt
    exact hnot2222 ⟨by clear * - hw1_2 hv1_2 hw2_2 hv2_2 hlt; omega,
      by clear * - hw1_2 hv1_2 hw2_2 hv2_2 hlt; omega,
      by clear * - hw1_2 hv1_2 hw2_2 hv2_2 hlt; omega,
      by clear * - hw1_2 hv1_2 hw2_2 hv2_2 hlt; omega⟩
  have hcnt1_ge : 2 ≤ b_rem.count 1 + c_rem.count 1 := by
    have hb_ge := multiset_sum_add_count1_ge_two_card b_rem hbrp
    have hc_ge := multiset_sum_add_count1_ge_two_card c_rem hcrp
    clear * - hb_ge hc_ge hbs hcs hdf h9; omega
  by_cases hc1 : 1 ∈ c_rem
  · let c_rem' := c_rem.erase 1
    have hc_eq : 1 ::ₘ c_rem' = c_rem := Multiset.cons_erase hc1
    have hc_card : c_rem'.card + 1 = c_rem.card := by
      have := congrArg Multiset.card hc_eq; simp only [Multiset.card_cons] at this; clear * - this; omega
    have hc_sum : c_rem'.sum + 1 = c_rem.sum := by
      have := congrArg Multiset.sum hc_eq; simp only [Multiset.sum_cons] at this; clear * - this; omega
    have hc_pos' : ∀ y ∈ c_rem', 0 < y := fun y hy => hcrp y (Multiset.mem_of_mem_erase hy)
    have h1' : 1 ∈ b_rem ∨ 1 ∈ c_rem' := by
      have hcnt : c_rem'.count 1 = c_rem.count 1 - 1 := by simp [c_rem']
      by_cases hcb : 0 < b_rem.count 1
      · exact Or.inl (Multiset.count_pos.mp hcb)
      · exact Or.inr (Multiset.count_pos.mp (by clear * - hcnt hcnt1_ge hcb; omega))
    have hsub := ih (w₁' := w₁ - 1) (v₁' := v₁) (w₂' := w₂) (v₂' := v₂)
      (by clear * - hw1_2; omega) (by clear * - hv1_2; omega)
      (by clear * - hw2_2; omega) (by clear * - hv2_2; omega)
      (by clear * - hw1_2 hv1_2; omega) (by clear * - hw2_2 hv2_2; omega) hbrp hc_pos'
      (by clear * - hbs hw1_2; omega) (by clear * - hcs hc_sum; omega)
      (by clear * - hdf hc_card; omega) h1'
    have hlift := twoEdges_lift_opW_first hw1_2 (by clear * - hdf hc_card; omega) hsub
    rwa [hc_eq] at hlift
  · have hb1 : 1 ∈ b_rem := h1.resolve_right hc1
    have hcc0 : c_rem.count 1 = 0 := Multiset.count_eq_zero.mpr hc1
    let b_rem' := b_rem.erase 1
    have hb_eq : 1 ::ₘ b_rem' = b_rem := Multiset.cons_erase hb1
    have hb_card : b_rem'.card + 1 = b_rem.card := by
      have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; clear * - this; omega
    have hb_sum : b_rem'.sum + 1 = b_rem.sum := by
      have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; clear * - this; omega
    have hb_pos' : ∀ x ∈ b_rem', 0 < x := fun x hx => hbrp x (Multiset.mem_of_mem_erase hx)
    have h1' : 1 ∈ c_rem ∨ 1 ∈ b_rem' := by
      have hcnt : b_rem'.count 1 = b_rem.count 1 - 1 := by simp [b_rem']
      exact Or.inr (Multiset.count_pos.mp (by clear * - hcnt hcnt1_ge hcc0; omega))
    have hsub := ih (w₁' := v₁ - 1) (v₁' := w₁) (w₂' := v₂) (v₂' := w₂)
      (by clear * - hv1_2; omega) (by clear * - hw1_2; omega)
      (by clear * - hv2_2; omega) (by clear * - hw2_2; omega)
      (by clear * - hw1_2 hv1_2; omega) (by clear * - hw2_2 hv2_2; omega) hcrp hb_pos'
      (by clear * - hcs hv1_2; omega) (by clear * - hbs hb_sum; omega)
      (by clear * - hdf hb_card; omega) h1'
    have hlift := twoEdges_lift_opW_first hv1_2 (by clear * - hdf hb_card; omega) hsub
    rw [hb_eq] at hlift
    exact hasMultiTreeTwoEdges_symm hlift

/-- Universal Multi-Tree Two-Edges Theorem: every genus-0 multi-tree profile
    `(w₁ :: w₂ :: b_rem, v₁ :: v₂ :: c_rem)` with `w₁, v₁, w₂, v₂ ≥ 1`, `w₁ + v₁ ≥ 3`,
    `w₂ + v₂ ≥ 3`, `f = |b_rem| + |c_rem| + 3 ≤ d`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization with TWO disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private lemma universal_multiTree_twoEdges :
    ∀ (d : ℕ) {w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ},
    1 ≤ w₁ → 1 ≤ v₁ → 1 ≤ w₂ → 1 ≤ v₂ →
    3 ≤ w₁ + v₁ → 3 ≤ w₂ + v₂ →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w₁ + w₂ + b_rem.sum = d → v₁ + v₂ + c_rem.sum = d →
    b_rem.card + c_rem.card + 3 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w₁ v₁ w₂ v₂ b_rem c_rem hw1 hv1 hw2 hv2 hwv1 hwv2 hbrp hcrp hbs hcs hfd h1
    by_cases hw1_1 : w₁ = 1
    · subst hw1_1
      exact twoEdges_step_w1_one (by clear * - hwv1; omega) hw2 hv2 hwv2 hbrp hcrp hbs hcs hfd h1
    by_cases hv1_1 : v₁ = 1
    · subst hv1_1
      exact hasMultiTreeTwoEdges_symm (twoEdges_step_w1_one (v₁ := w₁) (by clear * - hwv1; omega) hv2 hw2
        (by clear * - hwv2; omega) hcrp hbrp hcs hbs (by clear * - hfd; omega) h1.symm)
    by_cases hw2_1 : w₂ = 1
    · subst hw2_1
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_step_w1_one (v₁ := v₂) (by clear * - hwv2; omega) hw1 hv1 hwv1 hbrp hcrp
          (by clear * - hbs; omega) (by clear * - hcs; omega) hfd h1)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap v₂ v₁] at hres
    by_cases hv2_1 : v₂ = 1
    · subst hv2_1
      have hres := hasMultiTreeTwoEdges_swap_edges (hasMultiTreeTwoEdges_symm
        (twoEdges_step_w1_one (d := d) (v₁ := w₂) (by clear * - hwv2; omega) hv1 hw1 (by clear * - hwv1; omega) hcrp hbrp
          (by clear * - hcs; omega) (by clear * - hbs; omega) (by clear * - hfd; omega) h1.symm))
      rwa [Multiset.cons_swap w₂ w₁, Multiset.cons_swap 1 v₁] at hres
    by_cases h2222 : w₁ = 2 ∧ v₁ = 2 ∧ w₂ = 2 ∧ v₂ = 2
    · rcases h2222 with ⟨rfl, rfl, rfl, rfl⟩
      exact twoEdges_2222 hbrp hcrp hbs hcs hfd h1
    by_cases hgt : b_rem.card + c_rem.card + 3 < d
    · by_cases hsum1 : 5 ≤ w₁ + v₁
      · have hsub := ih (d - 1) (by clear * - hgt; omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
          (by clear * - hw1 hw1_1; omega) (by clear * - hv1 hv1_1; omega) hw2 hv2
          (by clear * - hsum1 hw1 hv1; omega) hwv2 hbrp hcrp
          (by clear * - hbs hw1; omega) (by clear * - hcs hv1; omega) (by clear * - hgt; omega) h1
        have hlift := twoEdges_lift_opA_first (by clear * - hgt; omega) hsub
        have hres := hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by clear * - hgt; omega) hlift
        simpa [show w₁ - 1 + 1 = w₁ by clear * - hw1; omega, show v₁ - 1 + 1 = v₁ by clear * - hv1; omega] using hres
      · have hsub := ih (d - 1) (by clear * - hgt; omega) (w₁ := w₂ - 1) (v₁ := v₂ - 1) (w₂ := w₁) (v₂ := v₁)
          (by clear * - hw2 hw2_1; omega) (by clear * - hv2 hv2_1; omega) hw1 hv1
          (by clear * - h2222 hsum1 hw1 hw1_1 hv1 hv1_1 hw2 hw2_1 hv2 hv2_1; omega) hwv1 hbrp hcrp
          (by clear * - hbs hw2; omega) (by clear * - hcs hv2; omega) (by clear * - hgt; omega) h1
        have hlift := twoEdges_lift_opA_first (by clear * - hgt; omega) hsub
        have hres := hasMultiTreeTwoEdges_swap_edges
          (hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by clear * - hgt; omega) hlift)
        rw [Multiset.cons_swap (w₂ - 1 + 1) w₁, Multiset.cons_swap (v₂ - 1 + 1) v₁] at hres
        simpa [show w₂ - 1 + 1 = w₂ by clear * - hw2; omega, show v₂ - 1 + 1 = v₂ by clear * - hv2; omega] using hres
    · exact twoEdges_step_df (by clear * - hw1 hw1_1; omega) (by clear * - hv1 hv1_1; omega)
        (by clear * - hw2 hw2_1; omega) (by clear * - hv2 hv2_1; omega) h2222
        hbrp hcrp hbs hcs (by clear * - hfd hgt; omega) h1 (ih (d - 1) (by clear * - hfd; omega))

-- ============================================================================
-- Composable 2-Edge & 3-Edge Gluing (Chain2Hub, Triangle3Tree, 2Cycle+Tail)
-- ============================================================================

/-- Glue a `HasEdgeAt` map `M₁` onto the FIRST edge of a `HasTwoEdges` map `M₂`,
    preserving `M₂`'s SECOND disjoint edge as the new `HasEdgeAt` marked edge. -/
private lemma glue_edgeAt_twoEdges_at {d₁ d₂ w₁ w₂ v₁ v₂ w₃ v₃ : ℕ}
    {a₁ a₂ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasEdgeAt d₁ a₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasTwoEdges d₂ a₂ (w₂ ::ₘ w₃ ::ₘ b₂') (v₂ ::ₘ v₃ ::ₘ c₂') w₂ v₂ w₃ v₃) :
    HasEdgeAt (d₁ + d₂) (a₁ + a₂)
      (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂')) (v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂')) w₃ v₃ := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, u₃, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂, hyu₃, hzu₃, hny₂, hnz₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let e₃ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₃ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' = a₁ + a₂ := by
    rw [show x' = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂]
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₂
  have hfy' : fullCycleType y' = w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hmerge
    have hcancel : fullCycleType y' + {w₁, w₂} =
        (w₃ ::ₘ (w₁ + w₂) ::ₘ (b₁' + b₂')) + {w₁, w₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁, hzu₂] at hmerge
    have hcancel : fullCycleType z' + {v₁, v₂} =
        (v₃ ::ₘ (v₁ + v₂) ::ₘ (c₁' + c₂')) + {v₁, v₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hy_e3 : oL y' e₃ = w₃ := by
    have hne1 : ¬ (permSum y₁ y₂).SameCycle e₁ e₃ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₃
    have hne2 : ¬ (permSum y₁ y₂).SameCycle e₂ e₃ :=
      fun h => hny₂ ((permSum_sameCycle_inr y₁ y₂ u₂ u₃).mp h)
    rw [show y' = permSum y₁ y₂ * swap e₁ e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hne1 hne2, permSum_oL_inr, hyu₃]
  have hz_e3 : oL z' e₃ = v₃ := by
    have hne1 : ¬ (permSum z₁ z₂).SameCycle e₁ e₃ := permSum_not_sameCycle_lr z₁ z₂ u₁ u₃
    have hne2 : ¬ (permSum z₁ z₂).SameCycle e₂ e₃ :=
      fun h => hnz₂ ((permSum_sameCycle_inr z₁ z₂ u₂ u₃).mp h)
    rw [show z' = swap e₁ e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hne1 hne2, permSum_oL_inr, hzu₃]
  exact ⟨x', y', z', e₃, hxyz', htr', hfx', hfy', hfz', hy_e3, hz_e3⟩

/-- `Chain2Hub` gluing: glues `HasR1Edge` + `HasMultiTreeTwoEdges` + `HasMultiTreeEdgeAt`
    in a 2-hub chain into a realizable triple on `Fin (d₀ + d₁ + d₂)`. -/
private lemma chain2hub_glue {d₀ d₁ d₂ f₀ f₁ f₂ s w₀ v₀ w₁ v₁ w₁' v₁' w₂ v₂ : ℕ}
    {B₀' B₁' B₂' C₀' C₁' C₂' : Multiset ℕ}
    (hf₁ : B₁'.card + C₁'.card + 3 = f₁)
    (hf₂ : B₂'.card + C₂'.card + 1 = f₂)
    (hs : (d₀ - f₀) + (d₁ - f₁) + (d₂ - f₂) = s)
    (ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ B₀') (v₀ ::ₘ C₀') w₀ v₀)
    (ht₁ : HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ B₁') (v₁ ::ₘ v₁' ::ₘ C₁') w₁ v₁ w₁' v₁')
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₀ + d₁ + d₂)),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = (w₀ + w₁) ::ₘ (w₁' + w₂) ::ₘ (B₀' + B₁' + B₂') ∧
      fullCycleType z = (v₀ + v₁) ::ₘ (v₁' + v₂) ::ₘ (C₀' + C₁' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard₁ : (w₁ ::ₘ w₁' ::ₘ B₁').card + (v₁ ::ₘ v₁' ::ₘ C₁').card - 1 = f₁ := by
    simp only [Multiset.card_cons]; omega
  have h1 := hasTwoEdges_of_multiTreeTwoEdges ht₁
  rw [hcard₁] at h1
  have h01 := glue_edgeAt_twoEdges_at (hasEdgeAt_of_r1Edge ht₀) h1
  rcases glue_2edge_gen h01 ht₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hf₂]
    calc (f₀ ::ₘ Multiset.replicate (d₀ - f₀) 1) + (f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1) +
          (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1)
        = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ (Multiset.replicate (d₀ - f₀) 1 +
            Multiset.replicate (d₁ - f₁) 1 + Multiset.replicate (d₂ - f₂) 1) := by
          simp only [← Multiset.singleton_add]; abel
      _ = f₀ ::ₘ f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, hs]
  · rw [hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz]; simp only [← Multiset.singleton_add]; abel

private lemma h1_build_M1_twoEdges {d₁ w₁ v₁ w₁' v₁' : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs : w₁ + w₁' + B₁'.sum = d₁) (hcs : v₁ + v₁' + C₁'.sum = d₁)
    (hfd : B₁'.card + C₁'.card + 3 ≤ d₁)
    (hok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (w₁' = 1 ∧ v₁' = 2) ∨ (v₁' = 1 ∧ w₁' = 2)) :
    HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ B₁') (v₁ ::ₘ v₁' ::ₘ C₁') w₁ v₁ w₁' v₁' := by
  rcases hok with h1in | ⟨hw1p, hv1p⟩ | ⟨hv1p, hw1p⟩
  · exact universal_multiTree_twoEdges d₁ hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd h1in
  · subst hw1p; subst hv1p
    by_cases h0 : B₁'.card + C₁'.card = 0
    · have hB0 : B₁' = 0 := Multiset.card_eq_zero.mp (by clear * - h0; omega)
      have hC0 : C₁' = 0 := Multiset.card_eq_zero.mp (by clear * - h0; omega)
      subst hB0; subst hC0
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using
        twoEdges_f3 d₁ hw₁ hv₁ le_rfl (by decide) hwv₁ (by decide) hbs hcs (by clear * - hbs hcs; omega)
    · have hsub : HasMultiTreeEdgeAt (d₁ - 1) (w₁ ::ₘ B₁') (v₁ ::ₘ 1 ::ₘ C₁') w₁ v₁ :=
        universal_multiTree_edgeAt (d₁ - 1) (by simp only [Multiset.card_cons]; clear * - h0; omega)
          hw₁ hv₁ hwv₁ hBp
          (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h; omega) (hCp y))
          (by clear * - hbs; omega) (by simp only [Multiset.sum_cons]; clear * - hcs; omega)
          (by simp only [Multiset.card_cons]; clear * - hfd; omega) (Or.inr (Multiset.mem_cons_self 1 C₁'))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_w1_eq_one (d := d₁) (v₁ := 2) (w₂ := w₁) (v₂ := v₁)
          le_rfl hw₁ hv₁ (by clear * - hfd; omega) hsub)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap 2 v₁] at hres
  · subst hv1p; subst hw1p
    by_cases h0 : B₁'.card + C₁'.card = 0
    · have hB0 : B₁' = 0 := Multiset.card_eq_zero.mp (by clear * - h0; omega)
      have hC0 : C₁' = 0 := Multiset.card_eq_zero.mp (by clear * - h0; omega)
      subst hB0; subst hC0
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using
        twoEdges_f3 d₁ hw₁ hv₁ (by decide) le_rfl hwv₁ (by decide) hbs hcs (by clear * - hbs hcs; omega)
    · have hsub : HasMultiTreeEdgeAt (d₁ - 1) (w₁ ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ C₁') w₁ v₁ :=
        universal_multiTree_edgeAt (d₁ - 1) (by simp only [Multiset.card_cons]; clear * - h0; omega)
          hw₁ hv₁ hwv₁
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h; omega) (hBp x)) hCp
          (by simp only [Multiset.sum_cons]; clear * - hbs; omega) (by clear * - hcs; omega)
          (by simp only [Multiset.card_cons]; clear * - hfd; omega) (Or.inl (Multiset.mem_cons_self 1 B₁'))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_v1_eq_one (d := d₁) (w₁ := 2) (w₂ := w₁) (v₂ := v₁)
          le_rfl hw₁ hv₁ (by clear * - hfd; omega) hsub)
      rwa [Multiset.cons_swap 2 w₁, Multiset.cons_swap 1 v₁] at hres

private lemma h1_build_M1_twoEdges_either {d₁ w₁ v₁ w₁' v₁' : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs : w₁ + w₁' + B₁'.sum = d₁) (hcs : v₁ + v₁' + C₁'.sum = d₁)
    (hfd : B₁'.card + C₁'.card + 3 ≤ d₁)
    (hok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨ (w₁ = 1 ∧ v₁ = 2) ∨ (v₁ = 1 ∧ w₁ = 2) ∨
      (w₁' = 1 ∧ v₁' = 2) ∨ (v₁' = 1 ∧ w₁' = 2)) :
    HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ B₁') (v₁ ::ₘ v₁' ::ₘ C₁') w₁ v₁ w₁' v₁' := by
  rcases hok with h1 | h12a | h21a | h12b | h21b
  · exact h1_build_M1_twoEdges hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd (Or.inl h1)
  · have hsw := h1_build_M1_twoEdges hw₁' hv₁' hw₁ hv₁ hwv₁' hwv₁ hBp hCp
      (by clear * - hbs; omega) (by clear * - hcs; omega) hfd (Or.inr (Or.inl h12a))
    have hres := hasMultiTreeTwoEdges_swap_edges hsw
    rwa [Multiset.cons_swap w₁' w₁, Multiset.cons_swap v₁' v₁] at hres
  · have hsw := h1_build_M1_twoEdges hw₁' hv₁' hw₁ hv₁ hwv₁' hwv₁ hBp hCp
      (by clear * - hbs; omega) (by clear * - hcs; omega) hfd (Or.inr (Or.inr h21a))
    have hres := hasMultiTreeTwoEdges_swap_edges hsw
    rwa [Multiset.cons_swap w₁' w₁, Multiset.cons_swap v₁' v₁] at hres
  · exact h1_build_M1_twoEdges hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd (Or.inr (Or.inl h12b))
  · exact h1_build_M1_twoEdges hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hBp hCp hbs hcs hfd (Or.inr (Or.inr h21b))

/-! ### Section 4B.0: Zero-`1`s `M₁` Builder, `HasEdgeAt` + `hasR1Edge_universal` Gluing, & Concrete Genus-0 Atoms -/

/-- Build `HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v` with zero `1`s in `b_rem` or `c_rem`
    using `universal_multiTree` on `Fin (d - 1)` + `lift_opB`. -/

private lemma edgeAt_of_w_eq_one_no1 {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hb_ne : b_rem ≠ 0)
    (hbp : ∀ x ∈ b_rem, 0 < x) (hcp : ∀ y ∈ c_rem, 0 < y)
    (hbs : 1 + b_rem.sum = d) (hcs : v + c_rem.sum = d)
    (hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd * (b_rem.card + c_rem.card) ≤ d - 1) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hb_sum_pos : 1 ≤ b_rem.sum := by
    rcases Multiset.exists_mem_of_ne_zero hb_ne with ⟨a, ha⟩
    exact le_trans (hbp a ha) (Multiset.le_sum_of_mem ha)
  have hd_eq : d - 1 + 1 = d := by clear * - hbs hb_sum_pos; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) :=
    universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) (d := d - 1) rfl
      hb_ne Multiset.cons_ne_zero hbp
      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hv2; omega) (hcp y))
      (by clear * - hbs; omega) (by rw [Multiset.sum_cons]; clear * - hcs hv2; omega)
      (by rw [Multiset.card_cons]; simpa using hgcd)
  rcases hmt with ⟨x, y, z, g, hxyz, htr, hgx, hfx, hfy, hfz, _, hzg⟩
  have hv_mem : v - 1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv_mem with ⟨u₀, hu₀⟩
  rcases hzg u₀ with ⟨w, hzw, hxgw⟩
  have hzw_oL : oL z w = v - 1 := by rw [← oL_of_sameCycle hzw, hu₀]
  have hxw_oL : oL x (y w) = b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 := by
    rw [← oL_of_sameCycle hxgw, hgx]
  have hcard_f : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    rw [Multiset.card_cons]; clear * -; omega
  rcases lift_opB hxyz htr w with ⟨hxyz', htr', hfx', hfy', hfz', hy0, hz0, _, _, _, _⟩
  let t := swap w.succ (0 : Fin (d - 1 + 1))
  let ty := swap (y w).succ (0 : Fin (d - 1 + 1))
  let x' := ext0 x * ty
  let y' := ext0 y
  let z' := t * ext0 z
  have hfx_eq : fullCycleType x' = (b_rem.card + c_rem.card + 1) ::ₘ
      Multiset.replicate (d - 1 + 1 - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x' + {oL x (y w)} = fullCycleType x + {oL x (y w) + 1} at hfx'
    rw [hxw_oL, hcard_f, hfx, hcard_f] at hfx'
    have hsub : d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - 1 - (b_rem.card + c_rem.card) := by clear * -; omega
    rw [hsub]
    exact add_right_cancel (by rw [hfx']; simp only [← Multiset.singleton_add]; abel)
  have hfy_eq : fullCycleType y' = 1 ::ₘ b_rem := by
    change fullCycleType y' = fullCycleType y + {1} at hfy'
    rw [hfy', hfy, add_comm, Multiset.singleton_add]
  have hfz_eq : fullCycleType z' = v ::ₘ c_rem := by
    change fullCycleType z' + {oL z w} = fullCycleType z + {oL z w + 1} at hfz'
    rw [hzw_oL, hfz, show v - 1 + 1 = v by clear * - hv2; omega] at hfz'
    exact add_right_cancel (by rw [hfz']; simp only [← Multiset.singleton_add]; abel)
  have hz0' : oL z' 0 = v := by change oL z' 0 = oL z w + 1 at hz0; rw [hz0, hzw_oL]; clear * - hv2; omega
  have hcard_out : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; clear * -; omega
  exact edgeAt_cast hd_eq ⟨x', y', z', 0, hxyz', htr', by rw [hcard_out]; exact hfx_eq, hfy_eq, hfz_eq, hy0, hz0'⟩

/-- Iterated `twoEdges_lift_opA_first` (`r` steps on edge 1). -/

private lemma twoEdges_lift_opA_first_iter (r : ℕ) :
    ∀ {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ},
    b_rem.card + c_rem.card + 3 ≤ d →
    HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂ →
    HasMultiTreeTwoEdges (d + r) ((w₁ + r) ::ₘ w₂ ::ₘ b_rem) ((v₁ + r) ::ₘ v₂ ::ₘ c_rem)
      (w₁ + r) (v₁ + r) w₂ v₂ := by
  induction r with
  | zero => intro d w₁ v₁ w₂ v₂ b_rem c_rem _ ht; simpa using ht
  | succ r ih =>
    intro d w₁ v₁ w₂ v₂ b_rem c_rem hfd ht
    have h1 := ih hfd ht
    have h2 := twoEdges_lift_opA_first (by omega) h1
    simpa [Nat.add_assoc] using h2

/-- Iterated `twoEdges_lift_opA_first` on edge 2 (`r` steps). -/

private lemma twoEdges_lift_opA_second_iter (r : ℕ) {d w₁ v₁ w₂ v₂ : ℕ} {b_rem c_rem : Multiset ℕ}
    (hfd : b_rem.card + c_rem.card + 3 ≤ d)
    (ht : HasMultiTreeTwoEdges d (w₁ ::ₘ w₂ ::ₘ b_rem) (v₁ ::ₘ v₂ ::ₘ c_rem) w₁ v₁ w₂ v₂) :
    HasMultiTreeTwoEdges (d + r) (w₁ ::ₘ (w₂ + r) ::ₘ b_rem) (v₁ ::ₘ (v₂ + r) ::ₘ c_rem)
      w₁ v₁ (w₂ + r) (v₂ + r) := by
  have h1 := hasMultiTreeTwoEdges_swap_edges ht
  rw [Multiset.cons_swap w₁ w₂, Multiset.cons_swap v₁ v₂] at h1
  have h2 := twoEdges_lift_opA_first_iter r hfd h1
  have h3 := hasMultiTreeTwoEdges_swap_edges h2
  rwa [Multiset.cons_swap (w₂ + r) w₁, Multiset.cons_swap (v₂ + r) v₁] at h3

/-- Base case for zero-`1`s `M₁` after peeling `r₁ = min w₁ v₁ - 1` and `r₂ = min w₂ v₂ - 1`
    so `min w₁' v₁' = 1` and `min w₂' v₂' = 1`. -/

private lemma h1_build_M1_twoEdges_no1_base {d' w₁' v₁' w₂' v₂' : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁') (hw₂' : 1 ≤ w₂') (hv₂' : 1 ≤ v₂')
    (hmin1 : min w₁' v₁' = 1) (hmin2 : min w₂' v₂' = 1)
    (hne1 : w₁' ≠ v₁') (hne2 : w₂' ≠ v₂')
    (hnot0 : ¬ (B₁' = 0 ∧ C₁' = 0))
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs' : w₁' + w₂' + B₁'.sum = d') (hcs' : v₁' + v₂' + C₁'.sum = d')
    (hfd' : B₁'.card + C₁'.card + 3 ≤ d')
    (hneB : w₁' < v₁' → w₂' < v₂' → B₁' ≠ 0 ∨ C₁' = 0)
    (hneC : v₁' < w₁' → v₂' < w₂' → C₁' ≠ 0 ∨ B₁' = 0)
    (hgcd : (B₁' + C₁' + {if w₁' < v₁' then v₁' - w₁' else w₁' - v₁',
      if w₂' < v₂' then v₂' - w₂' else w₂' - v₂'}).gcd * (B₁'.card + C₁'.card + 1) ≤ d' - 2) :
    HasMultiTreeTwoEdges d' (w₁' ::ₘ w₂' ::ₘ B₁') (v₁' ::ₘ v₂' ::ₘ C₁') w₁' v₁' w₂' v₂' := by
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
  · have hBne : B₁' ≠ 0 := (hneB hlt1 hlt2).elim id (fun hC0 hB0 => hnot0 ⟨hB0, hC0⟩)
    have hw1 : w₁' = 1 := by clear * - hmin1 hlt1; omega
    have hw2 : w₂' = 1 := by clear * - hmin2 hlt2; omega
    subst hw1; subst hw2
    have hsub : HasMultiTreeEdgeAt (d' - 1) (1 ::ₘ B₁') (v₂' ::ₘ (v₁' - 1) ::ₘ C₁') 1 v₂' :=
      edgeAt_of_w_eq_one_no1 (by clear * - hlt2; omega) hBne hBp
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hlt1; omega) (hCp y))
        (by clear * - hbs'; omega) (by rw [Multiset.sum_cons]; clear * - hcs' hlt1; omega)
        (by rw [Multiset.card_cons]
            have heq : B₁' + ((v₂' - 1) ::ₘ (v₁' - 1) ::ₘ C₁') =
                B₁' + C₁' + {if 1 < v₁' then v₁' - 1 else 1 - v₁',
                  if 1 < v₂' then v₂' - 1 else 1 - v₂'} := by
              rw [if_pos hlt1, if_pos hlt2]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [heq]; clear * - hgcd; omega)
    exact twoEdges_of_w1_eq_one (by clear * - hlt1; omega) le_rfl (by clear * - hlt2; omega) hfd' hsub
  · have hw1 : w₁' = 1 := by clear * - hmin1 hlt1; omega
    have hv2 : v₂' = 1 := by clear * - hmin2 hgt2; omega
    subst hw1; subst hv2
    have hsub : HasMultiTreeEdgeAt (d' - 1) (w₂' ::ₘ B₁') (1 ::ₘ (v₁' - 1) ::ₘ C₁') w₂' 1 :=
      edgeAt_symm (edgeAt_of_w_eq_one_no1 (by clear * - hgt2; omega) Multiset.cons_ne_zero
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h hlt1; omega) (hCp y)) hBp
        (by rw [Multiset.sum_cons]; clear * - hcs' hlt1; omega) (by clear * - hbs'; omega)
        (by rw [Multiset.card_cons]
            have heq : ((v₁' - 1) ::ₘ C₁') + ((w₂' - 1) ::ₘ B₁') =
                B₁' + C₁' + {if 1 < v₁' then v₁' - 1 else 1 - v₁',
                  if w₂' < 1 then 1 - w₂' else w₂' - 1} := by
              rw [if_pos hlt1, if_neg (by clear * - hgt2; omega)]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [heq, show C₁'.card + 1 + B₁'.card = B₁'.card + C₁'.card + 1 by clear * -; omega]
            clear * - hgcd; omega))
    exact twoEdges_of_w1_eq_one (by clear * - hlt1; omega) (by clear * - hgt2; omega) le_rfl hfd' hsub
  · have hv1 : v₁' = 1 := by clear * - hmin1 hgt1; omega
    have hw2 : w₂' = 1 := by clear * - hmin2 hlt2; omega
    subst hv1; subst hw2
    have hsub : HasMultiTreeEdgeAt (d' - 1) (1 ::ₘ (w₁' - 1) ::ₘ B₁') (v₂' ::ₘ C₁') 1 v₂' :=
      edgeAt_of_w_eq_one_no1 (by clear * - hlt2; omega) Multiset.cons_ne_zero
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hgt1; omega) (hBp x)) hCp
        (by rw [Multiset.sum_cons]; clear * - hbs' hgt1; omega) (by clear * - hcs'; omega)
        (by rw [Multiset.card_cons]
            have heq : ((w₁' - 1) ::ₘ B₁') + ((v₂' - 1) ::ₘ C₁') =
                B₁' + C₁' + {if w₁' < 1 then 1 - w₁' else w₁' - 1,
                  if 1 < v₂' then v₂' - 1 else 1 - v₂'} := by
              rw [if_neg (by clear * - hgt1; omega), if_pos hlt2]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [heq, show B₁'.card + 1 + C₁'.card = B₁'.card + C₁'.card + 1 by clear * -; omega]
            clear * - hgcd; omega)
    exact twoEdges_of_v1_eq_one (by clear * - hgt1; omega) le_rfl (by clear * - hlt2; omega) hfd' hsub
  · have hCne : C₁' ≠ 0 := (hneC hgt1 hgt2).elim id (fun hB0 hC0 => hnot0 ⟨hB0, hC0⟩)
    have hv1 : v₁' = 1 := by clear * - hmin1 hgt1; omega
    have hv2 : v₂' = 1 := by clear * - hmin2 hgt2; omega
    subst hv1; subst hv2
    have hsub : HasMultiTreeEdgeAt (d' - 1) (w₂' ::ₘ (w₁' - 1) ::ₘ B₁') (1 ::ₘ C₁') w₂' 1 :=
      edgeAt_symm (edgeAt_of_w_eq_one_no1 (by clear * - hgt2; omega) hCne hCp
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h hgt1; omega) (hBp x))
        (by clear * - hcs'; omega) (by rw [Multiset.sum_cons]; clear * - hbs' hgt1; omega)
        (by rw [Multiset.card_cons]
            have heq : C₁' + ((w₂' - 1) ::ₘ (w₁' - 1) ::ₘ B₁') =
                B₁' + C₁' + {if w₁' < 1 then 1 - w₁' else w₁' - 1,
                  if w₂' < 1 then 1 - w₂' else w₂' - 1} := by
              rw [if_neg (by clear * - hgt1; omega), if_neg (by clear * - hgt2; omega)]
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
            rw [heq, show C₁'.card + (B₁'.card + 1) = B₁'.card + C₁'.card + 1 by clear * -; omega]
            clear * - hgcd; omega))
    exact twoEdges_of_v1_eq_one (by clear * - hgt1; omega) (by clear * - hgt2; omega) le_rfl hfd' hsub

/-- Full `M₁` two-edge genus-0 builder supporting `1 ∈ B₁' ∨ 1 ∈ C₁'`, `|w - v| = 1`, or
    general zero-`1`s `w₁ ≠ v₁ ∧ w₂ ≠ v₂` with exact `gcd` and non-empty check. -/

private lemma h1_build_M1_twoEdges_full {d₁ w₁ v₁ w₂ v₂ : ℕ} {B₁' C₁' : Multiset ℕ}
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₂ : 1 ≤ w₂) (hv₂ : 1 ≤ v₂)
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₂ : 3 ≤ w₂ + v₂)
    (hBp : ∀ x ∈ B₁', 0 < x) (hCp : ∀ y ∈ C₁', 0 < y)
    (hbs : w₁ + w₂ + B₁'.sum = d₁) (hcs : v₁ + v₂ + C₁'.sum = d₁)
    (hfd : B₁'.card + C₁'.card + 3 ≤ d₁)
    (hok : (1 ∈ B₁' ∨ 1 ∈ C₁') ∨
      (w₁ + 1 = v₁ ∧ w₁ - 1 ≤ d₁ - (B₁'.card + C₁'.card + 3)) ∨
      (v₁ + 1 = w₁ ∧ v₁ - 1 ≤ d₁ - (B₁'.card + C₁'.card + 3)) ∨
      (w₂ + 1 = v₂ ∧ w₂ - 1 ≤ d₁ - (B₁'.card + C₁'.card + 3)) ∨
      (v₂ + 1 = w₂ ∧ v₂ - 1 ≤ d₁ - (B₁'.card + C₁'.card + 3)) ∨
      (w₁ ≠ v₁ ∧ w₂ ≠ v₂ ∧
        (min w₁ v₁ - 1) + (min w₂ v₂ - 1) ≤ d₁ - (B₁'.card + C₁'.card + 3) ∧
        (w₁ < v₁ → w₂ < v₂ → B₁' ≠ 0 ∨ C₁' = 0) ∧
        (v₁ < w₁ → v₂ < w₂ → C₁' ≠ 0 ∨ B₁' = 0) ∧
        (B₁' + C₁' + {if w₁ < v₁ then v₁ - w₁ else w₁ - v₁,
          if w₂ < v₂ then v₂ - w₂ else w₂ - v₂}).gcd * (B₁'.card + C₁'.card + 1) ≤
          d₁ - min w₁ v₁ - min w₂ v₂)) :
    HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₂ ::ₘ B₁') (v₁ ::ₘ v₂ ::ₘ C₁') w₁ v₁ w₂ v₂ := by
  rcases hok with h1in | ⟨hdiff, hsl⟩ | ⟨hdiff, hsl⟩ | ⟨hdiff, hsl⟩ | ⟨hdiff, hsl⟩ |
      ⟨hne1, hne2, hsl, hneB, hneC, hgcd⟩
  · exact h1_build_M1_twoEdges_either hw₁ hv₁ hw₂ hv₂ hwv₁ hwv₂ hBp hCp hbs hcs hfd (Or.inl h1in)
  · set r := w₁ - 1
    have hbase := h1_build_M1_twoEdges_either (d₁ := d₁ - r) (w₁ := 1) (v₁ := 2) (w₁' := w₂) (v₁' := v₂)
      le_rfl (by decide) hw₂ hv₂ (by decide) hwv₂ hBp hCp (by clear * - hbs hw₁; omega)
      (by clear * - hcs hdiff hw₁; omega) (by clear * - hfd hsl; omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hcast := hasMultiTreeTwoEdges_cast (show d₁ - r + r = d₁ by clear * - hbs hw₁; omega)
      (twoEdges_lift_opA_first_iter r (by clear * - hfd hsl; omega) hbase)
    rwa [show 1 + r = w₁ by clear * - hw₁; omega, show 2 + r = v₁ by clear * - hdiff hw₁; omega] at hcast
  · set r := v₁ - 1
    have hbase := h1_build_M1_twoEdges_either (d₁ := d₁ - r) (w₁ := 2) (v₁ := 1) (w₁' := w₂) (v₁' := v₂)
      (by decide) le_rfl hw₂ hv₂ (by decide) hwv₂ hBp hCp (by clear * - hbs hdiff hv₁; omega)
      (by clear * - hcs hv₁; omega) (by clear * - hfd hsl; omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hcast := hasMultiTreeTwoEdges_cast (show d₁ - r + r = d₁ by clear * - hcs hv₁; omega)
      (twoEdges_lift_opA_first_iter r (by clear * - hfd hsl; omega) hbase)
    rwa [show 2 + r = w₁ by clear * - hdiff hv₁; omega, show 1 + r = v₁ by clear * - hv₁; omega] at hcast
  · set r := w₂ - 1
    have hbase := h1_build_M1_twoEdges_either (d₁ := d₁ - r) (w₁ := w₁) (v₁ := v₁) (w₁' := 1) (v₁' := 2)
      hw₁ hv₁ le_rfl (by decide) hwv₁ (by decide) hBp hCp (by clear * - hbs hw₂; omega)
      (by clear * - hcs hdiff hw₂; omega) (by clear * - hfd hsl; omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hcast := hasMultiTreeTwoEdges_cast (show d₁ - r + r = d₁ by clear * - hbs hw₂; omega)
      (twoEdges_lift_opA_second_iter r (by clear * - hfd hsl; omega) hbase)
    rwa [show 1 + r = w₂ by clear * - hw₂; omega, show 2 + r = v₂ by clear * - hdiff hw₂; omega] at hcast
  · set r := v₂ - 1
    have hbase := h1_build_M1_twoEdges_either (d₁ := d₁ - r) (w₁ := w₁) (v₁ := v₁) (w₁' := 2) (v₁' := 1)
      hw₁ hv₁ (by decide) le_rfl hwv₁ (by decide) hBp hCp (by clear * - hbs hdiff hv₂; omega)
      (by clear * - hcs hv₂; omega) (by clear * - hfd hsl; omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    have hcast := hasMultiTreeTwoEdges_cast (show d₁ - r + r = d₁ by clear * - hcs hv₂; omega)
      (twoEdges_lift_opA_second_iter r (by clear * - hfd hsl; omega) hbase)
    rwa [show 2 + r = w₂ by clear * - hdiff hv₂; omega, show 1 + r = v₂ by clear * - hv₂; omega] at hcast
  · by_cases h0 : B₁' = 0 ∧ C₁' = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using twoEdges_f3 d₁ hw₁ hv₁ hw₂ hv₂ hwv₁ hwv₂ hbs hcs hne1
    · set r₁ := min w₁ v₁ - 1
      set r₂ := min w₂ v₂ - 1
      set d' := d₁ - r₁ - r₂
      set w₁' := w₁ - r₁; set v₁' := v₁ - r₁
      set w₂' := w₂ - r₂; set v₂' := v₂ - r₂
      have hdiff1 : (if w₁' < v₁' then v₁' - w₁' else w₁' - v₁') = (if w₁ < v₁ then v₁ - w₁ else w₁ - v₁) := by
        dsimp only [w₁', v₁', r₁]; clear * - hw₁ hv₁; split_ifs <;> omega
      have hdiff2 : (if w₂' < v₂' then v₂' - w₂' else w₂' - v₂') = (if w₂ < v₂ then v₂ - w₂ else w₂ - v₂) := by
        dsimp only [w₂', v₂', r₂]; clear * - hw₂ hv₂; split_ifs <;> omega
      have hbase := h1_build_M1_twoEdges_no1_base (d' := d') (w₁' := w₁') (v₁' := v₁') (w₂' := w₂') (v₂' := v₂')
        (by clear * - hw₁ hv₁; omega) (by clear * - hw₁ hv₁; omega)
        (by clear * - hw₂ hv₂; omega) (by clear * - hw₂ hv₂; omega)
        (by clear * - hw₁ hv₁; omega) (by clear * - hw₂ hv₂; omega)
        (by clear * - hne1 hw₁ hv₁; omega) (by clear * - hne2 hw₂ hv₂; omega) h0 hBp hCp
        (by clear * - hbs hw₁ hv₁ hw₂ hv₂; omega) (by clear * - hcs hw₁ hv₁ hw₂ hv₂; omega)
        (by clear * - hfd hsl; omega)
        (fun h1 h2 => hneB (by clear * - h1 hw₁ hv₁; omega) (by clear * - h2 hw₂ hv₂; omega))
        (fun h1 h2 => hneC (by clear * - h1 hw₁ hv₁; omega) (by clear * - h2 hw₂ hv₂; omega))
        (by rw [hdiff1, hdiff2]; clear * - hgcd hw₁ hv₁ hw₂ hv₂ hbs; omega)
      have hlift1 := twoEdges_lift_opA_first_iter r₁ (by clear * - hfd hsl; omega) hbase
      have hlift2 := twoEdges_lift_opA_second_iter r₂ (by clear * - hfd hsl; omega) hlift1
      have hcast := hasMultiTreeTwoEdges_cast (show d' + r₁ + r₂ = d₁ by clear * - hbs hw₁ hv₁ hw₂ hv₂; omega) hlift2
      rwa [show w₁' + r₁ = w₁ by clear * - hw₁ hv₁; omega, show v₁' + r₁ = v₁ by clear * - hw₁ hv₁; omega,
           show w₂' + r₂ = w₂ by clear * - hw₂ hv₂; omega, show v₂' + r₂ = v₂ by clear * - hw₂ hv₂; omega] at hcast

/-- Smallest `k ≤ L.length` with `t ≤ maxSum L k + (w - 1)` (or `L.length + 1` if none). -/
private noncomputable def gcMinK (L : List ℕ) (w t : ℕ) : ℕ := by
  classical
  exact if h : ∃ k ≤ L.length, t ≤ maxSum L k + (w - 1) then Nat.find h else L.length + 1

/-- Largest `k ≤ L.length` with `minSum L k + 1 ≤ t`, dual to `gcMinK`. -/
private noncomputable def gcMaxK (L : List ℕ) (w t : ℕ) : ℕ :=
  L.length - gcMinK L w (L.sum + w - t)

private lemma gcMinK_spec {L : List ℕ} {w t : ℕ} (ht : t ≤ L.sum + (w - 1)) :
    gcMinK L w t ≤ L.length ∧ t ≤ maxSum L (gcMinK L w t) + (w - 1) ∧
    ∀ k < gcMinK L w t, maxSum L k + (w - 1) < t := by
  classical
  have hex : ∃ k ≤ L.length, t ≤ maxSum L k + (w - 1) :=
    ⟨L.length, le_rfl, by simpa [maxSum] using ht⟩
  have hdef : gcMinK L w t = Nat.find hex := dif_pos hex
  rw [hdef]
  have h1 := Nat.find_spec hex
  refine ⟨h1.1, h1.2, fun k hk => ?_⟩
  by_contra hge
  exact Nat.find_min hex hk ⟨le_trans (le_of_lt hk) h1.1, not_lt.mp hge⟩

private lemma gcMaxK_spec {L : List ℕ} {w t : ℕ} (hw1 : 1 ≤ w) (ht1 : 1 ≤ t) (ht : t ≤ L.sum + w) :
    gcMaxK L w t ≤ L.length ∧ minSum L (gcMaxK L w t) + 1 ≤ t ∧
    ∀ k ≤ L.length, gcMaxK L w t < k → t < minSum L k + 1 := by
  have ht' : L.sum + w - t ≤ L.sum + (w - 1) := by omega
  rcases gcMinK_spec (L := L) (w := w) ht' with ⟨hk_le, hk_ge, hk_min⟩
  set m := gcMinK L w (L.sum + w - t)
  have hmax : gcMaxK L w t = L.length - m := rfl
  rw [hmax]
  refine ⟨Nat.sub_le _ _, ?_, ?_⟩
  · have hcomp := minSum_add_maxSum_compl L (Nat.sub_le L.length m)
    rw [show L.length - (L.length - m) = m by omega] at hcomp
    omega
  · intro k hkl hgt
    have hlt : L.length - k < m := by omega
    have hstrict := hk_min (L.length - k) hlt
    have hcomp := minSum_add_maxSum_compl L hkl
    omega

private lemma gcMinK_mono {L : List ℕ} {w t₁ t₂ : ℕ}
    (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ L.sum + (w - 1)) :
    gcMinK L w t₁ ≤ gcMinK L w t₂ := by
  rcases gcMinK_spec (L := L) (w := w) (le_trans ht12 ht2) with ⟨_, _, hmin₁⟩
  rcases gcMinK_spec (L := L) (w := w) ht2 with ⟨_, hge₂, _⟩
  by_contra hlt
  have := hmin₁ (gcMinK L w t₂) (not_le.mp hlt)
  omega

private lemma gcMaxK_mono {L : List ℕ} {w t₁ t₂ : ℕ} (hw1 : 1 ≤ w)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ L.sum + w) :
    gcMaxK L w t₁ ≤ gcMaxK L w t₂ := by
  have hm := gcMinK_mono (L := L) (w := w) (t₁ := L.sum + w - t₂) (t₂ := L.sum + w - t₁)
    (by omega) (by omega)
  simp only [gcMaxK]; omega

private lemma gcMinK_step_le {L : List ℕ} {w t : ℕ}
    (hpos : ∀ x ∈ L, 1 ≤ x) (ht : t + 1 ≤ L.sum + (w - 1)) :
    gcMinK L w (t + 1) ≤ gcMinK L w t + 1 := by
  rcases gcMinK_spec (L := L) (w := w) (by omega : t ≤ L.sum + (w - 1)) with ⟨hle, hge, _⟩
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨hle', _, hmin'⟩
  by_cases hfull : gcMinK L w t = L.length
  · omega
  · have hlt : gcMinK L w t < L.length := by omega
    have hstep := maxSum_succ_ge_add_one hpos hlt
    by_contra hgt
    have := hmin' (gcMinK L w t + 1) (by omega)
    omega

/-- Mean-bound inequality for `gcMinK`: `gcMinK L w t * (L.sum + w) ≤ (L.length + 1) * t`. -/
private lemma gcMinK_mul_le {L : List ℕ} {w t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hle : ∀ x ∈ L, x ≤ w) (hw1 : 1 ≤ w)
    (ht : t ≤ L.sum + (w - 1)) :
    gcMinK L w t * (L.sum + w) ≤ (L.length + 1) * t := by
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨hk_le, _, hk_min⟩
  set k := gcMinK L w t
  by_cases hk0 : k = 0
  · rw [hk0, zero_mul]; exact Nat.zero_le _
  · have hlt := hk_min (k - 1) (by omega)
    have hbound : maxSum L (k - 1) + w ≤ t := by omega
    let L' := L ++ [w]
    have hsort' : L'.Pairwise (· ≤ ·) :=
      List.pairwise_append.mpr ⟨hsort, List.pairwise_singleton _ _, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact hle a ha⟩
    have hlen' : L'.length = L.length + 1 := by simp [L']
    have hsum' : L'.sum = L.sum + w := by simp [L']
    have hmax' : maxSum L' k = maxSum L (k - 1) + w := by
      simp only [maxSum, L', List.length_append, List.length_singleton]
      have hsub : L.length + 1 - k = L.length - (k - 1) := by omega
      rw [hsub, List.drop_append_of_le_length (Nat.sub_le _ _), List.sum_append, List.sum_singleton]
    have hm := mul_maxSum_ge hsort' (k := k) (by rw [hlen']; omega)
    rw [hsum', hlen', hmax'] at hm
    exact le_trans hm (Nat.mul_le_mul_left _ hbound)

/-- Non-emptiness of `[gcMinK, gcMaxK]` whenever `L` is not constantly equal to `w`. -/
private lemma gcMinK_le_gcMaxK {L : List ℕ} {w t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ L, 1 ≤ x) (hle : ∀ x ∈ L, x ≤ w)
    (hw2 : 2 ≤ w) (ht1 : 1 ≤ t) (ht : t ≤ L.sum + (w - 1))
    (hnot_all : L = [] ∨ ∃ x ∈ L, x < w) :
    gcMinK L w t ≤ gcMaxK L w t := by
  rcases gcMinK_spec (L := L) (w := w) ht with ⟨_, _, hmin⟩
  rcases gcMaxK_spec (L := L) (w := w) (by omega) ht1 (by omega) with ⟨hk_le, _, hk_max⟩
  set k := gcMaxK L w t
  by_contra hgt
  have hstrict := hmin k (not_le.mp hgt)
  by_cases hfull : k = L.length
  · rw [hfull] at hstrict; simp only [maxSum, Nat.sub_self, List.drop_zero] at hstrict; omega
  · have hkl : k < L.length := by omega
    have hsucc := hk_max (k + 1) (by omega) (by omega)
    have hne : L ≠ [] := by intro h; subst h; simp at hkl
    have h0_lt : L[0]'(by omega) < w := by
      rcases hnot_all with rfl | ⟨x, hx, hxw⟩
      · exact absurd rfl hne
      · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        exact lt_of_le_of_lt (list_getElem_mono_of_pairwise hsort (Nat.zero_le i) hi) hxw
    have hgc := head_golden_crossing hsort hkl
    omega

/-- Single-list interval hit condition for `discrete_ivt_sorted`. -/
private def gcCanHit (L : List ℕ) (G k A B : ℕ) : Prop :=
  A ≤ B ∧ minSum L k ≤ B ∧ A ≤ maxSum L k ∧ (A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1)

private lemma gcCanHit_split {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hhit : gcCanHit L G k A B) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧ s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B :=
  discrete_ivt_sorted hsort hgap hk hhit.1 hhit.2.1 hhit.2.2.1 hhit.2.2.2

/-- Four-option `avoid11` check returning `(b1, b2, w1, w2, c1, c2, v1, v2)` with `w1 + w2 = w`,
    `v1 + v2 = v`, `3 ≤ w1 + v1`, and `3 ≤ w2 + v2`. -/
private lemma gc_avoid11_split {Lb Lc : List ℕ} {Gb Gc w v kb kc tb tc : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hgb : maxGapOk Gb Lb) (hgc : maxGapOk Gc Lc)
    (hkb : kb ≤ Lb.length) (hkc : kc ≤ Lc.length)
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v) (htb : 1 ≤ tb) (htc : 1 ≤ tc)
    (hopt :
      (gcCanHit Lb Gb kb (tb - (w - 2)) (tb - 2) ∧ gcCanHit Lc Gc kc (tc - (v - 1)) (tc - 1) ∧ 2 ≤ tb) ∨
      (gcCanHit Lc Gc kc (tc - (v - 2)) (tc - 2) ∧ gcCanHit Lb Gb kb (tb - (w - 1)) (tb - 1) ∧ 2 ≤ tc) ∨
      (gcCanHit Lb Gb kb (tb - (w - 1)) (tb - 2) ∧ gcCanHit Lc Gc kc (tc - (v - 2)) (tc - 1) ∧ 2 ≤ tb) ∨
      (gcCanHit Lb Gb kb (tb - (w - 2)) (tb - 1) ∧ gcCanHit Lc Gc kc (tc - (v - 1)) (tc - 2) ∧ 2 ≤ tc)) :
    ∃ (b₁ b₂ c₁ c₂ : Multiset ℕ) (w₁ w₂ v₁ v₂ : ℕ),
      (Lb : Multiset ℕ) = b₁ + b₂ ∧ (Lc : Multiset ℕ) = c₁ + c₂ ∧
      b₁.card = kb ∧ c₁.card = kc ∧
      w₁ + b₁.sum = tb ∧ v₁ + c₁.sum = tc ∧
      w₁ + w₂ = w ∧ v₁ + v₂ = v ∧
      1 ≤ w₁ ∧ 1 ≤ w₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      3 ≤ w₁ + v₁ ∧ 3 ≤ w₂ + v₂ := by
  rcases hopt with ⟨hb, hc, htb2⟩ | ⟨hc, hb, htc2⟩ | ⟨hb, hc, htb2⟩ | ⟨hb, hc, htc2⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by clear * - hbu; omega, by clear * - hcu; omega,
      by clear * - hbl hw2; omega, by clear * - hcl hv2; omega,
      by clear * - hbu htb2; omega, by clear * - hbl hw2; omega,
      by clear * - hcu htc; omega, by clear * - hcl hv2; omega,
      by clear * - hbu hcu htb2 htc; omega, by clear * - hbl hcl hw2 hv2; omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by clear * - hbu; omega, by clear * - hcu; omega,
      by clear * - hbl hw2; omega, by clear * - hcl hv2; omega,
      by clear * - hbu htb; omega, by clear * - hbl hw2; omega,
      by clear * - hcu htc2; omega, by clear * - hcl hv2; omega,
      by clear * - hbu hcu htb htc2; omega, by clear * - hbl hcl hw2 hv2; omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by clear * - hbu; omega, by clear * - hcu; omega,
      by clear * - hbl hw2; omega, by clear * - hcl hv2; omega,
      by clear * - hbu htb2; omega, by clear * - hbl hw2; omega,
      by clear * - hcu htc; omega, by clear * - hcl hv2; omega,
      by clear * - hbu hcu htb2 htc; omega, by clear * - hbl hcl hw2 hv2; omega⟩
  · rcases gcCanHit_split hsb hgb hkb hb with ⟨b₁, b₂, hbe, hbc, hbl, hbu⟩
    rcases gcCanHit_split hsc hgc hkc hc with ⟨c₁, c₂, hce, hcc, hcl, hcu⟩
    refine ⟨b₁, b₂, c₁, c₂, tb - b₁.sum, w - (tb - b₁.sum), tc - c₁.sum, v - (tc - c₁.sum),
      hbe, hce, hbc, hcc, by clear * - hbu; omega, by clear * - hcu; omega,
      by clear * - hbl hw2; omega, by clear * - hcl hv2; omega,
      by clear * - hbu htb; omega, by clear * - hbl hw2; omega,
      by clear * - hcu htc2; omega, by clear * - hcl hv2; omega,
      by clear * - hbu hcu htb htc2; omega, by clear * - hbl hcl hw2 hv2; omega⟩

private lemma minSum_succ_ge_add_one {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    {k : ℕ} (hk : k < L.length) :
    minSum L k + 1 ≤ minSum L (k + 1) := by
  unfold minSum
  rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]
  have := hpos L[k] (List.getElem_mem hk)
  omega

private lemma h2_avoid11_of_strict {Lb Lc : List ℕ} {w v kb kc tb tc : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (htb1 : 1 ≤ tb) (htc1 : 1 ≤ tc)
    (hkb_le : kb ≤ Lb.length) (hkc_le : kc ≤ Lc.length)
    (hkb_lo : tb ≤ maxSum Lb kb + (w - 1)) (hkb_hi : minSum Lb kb + 1 ≤ tb)
    (hkc_lo : tc ≤ maxSum Lc kc + (v - 1)) (hkc_hi : minSum Lc kc + 1 ≤ tc)
    (hnot_lt : tb < maxSum Lb kb + (w - 1) ∨ tc < maxSum Lc kc + (v - 1))
    (hnot_rt : minSum Lb kb + 1 < tb ∨ minSum Lc kc + 1 < tc) :
    (gcCanHit Lb (w - 2) kb (tb - (w - 2)) (tb - 2) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 1)) (tc - 1) ∧ 2 ≤ tb) ∨
    (gcCanHit Lc (v - 2) kc (tc - (v - 2)) (tc - 2) ∧ gcCanHit Lb (w - 2) kb (tb - (w - 1)) (tb - 1) ∧ 2 ≤ tc) ∨
    (gcCanHit Lb (w - 2) kb (tb - (w - 1)) (tb - 2) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 2)) (tc - 1) ∧ 2 ≤ tb) ∨
    (gcCanHit Lb (w - 2) kb (tb - (w - 2)) (tb - 1) ∧ gcCanHit Lc (v - 2) kc (tc - (v - 1)) (tc - 2) ∧ 2 ≤ tc) := by
  have hmb : minSum Lb kb ≤ maxSum Lb kb := minSum_le_maxSum hsb hkb_le
  have hmc : minSum Lc kc ≤ maxSum Lc kc := minSum_le_maxSum hsc hkc_le
  dsimp only [gcCanHit]
  clear hsb hsc hkb_le hkc_le
  generalize minSum Lb kb = mb at *
  generalize maxSum Lb kb = Mb at *
  generalize minSum Lc kc = mc at *
  generalize maxSum Lc kc = Mc at *
  clear Lb Lc kb kc
  by_cases hcr : mc + 1 < tc
  · by_cases hbl : tb < Mb + (w - 1)
    · right; right; right
      refine ⟨⟨by clear * - hw3 htb1; omega, by clear * - hkb_hi; omega, by clear * - hbl hw3; omega, ?_⟩,
        ⟨by clear * - hv3 hcr; omega, by clear * - hcr; omega, by clear * - hkc_lo hv3; omega, ?_⟩,
        by clear * - hcr; omega⟩
      · by_cases h1 : tb - (w - 2) ≤ mb
        · left; exact h1
        · right; right; clear * - h1 hw3 htb1; omega
      · by_cases h1 : tc - (v - 1) ≤ mc
        · left; exact h1
        · right; right; clear * - h1 hv3 hcr; omega
    · have hcl : tc < Mc + (v - 1) := by clear * - hnot_lt hbl; omega
      have hbr : mb + 1 < tb := by clear * - hkb_lo hbl hmb hw3; omega
      right; right; left
      refine ⟨⟨by clear * - hw3 hbr; omega, by clear * - hbr; omega, by clear * - hkb_lo hw3; omega, ?_⟩,
        ⟨by clear * - hv3 htc1; omega, by clear * - hkc_hi; omega, by clear * - hcl hv3; omega, ?_⟩,
        by clear * - hbr; omega⟩
      · by_cases h1 : tb - (w - 1) ≤ mb
        · left; exact h1
        · right; right; clear * - h1 hw3 hbr; omega
      · by_cases h1 : tc - (v - 2) ≤ mc
        · left; exact h1
        · right; right; clear * - h1 hv3 htc1; omega
  · have hcl : tc < Mc + (v - 1) := by clear * - hkc_hi hcr hmc hv3; omega
    have hbr : mb + 1 < tb := by clear * - hnot_rt hcr; omega
    right; right; left
    refine ⟨⟨by clear * - hw3 hbr; omega, by clear * - hbr; omega, by clear * - hkb_lo hw3; omega, ?_⟩,
      ⟨by clear * - hv3 htc1; omega, by clear * - hkc_hi; omega, by clear * - hcl hv3; omega, ?_⟩,
      by clear * - hbr; omega⟩
    · by_cases h1 : tb - (w - 1) ≤ mb
      · left; exact h1
      · right; right; clear * - h1 hw3 hbr; omega
    · by_cases h1 : tc - (v - 2) ≤ mc
      · left; exact h1
      · right; right; clear * - h1 hv3 htc1; omega

private lemma h2_gc_shift_point {Lb Lc : List ℕ} {w v sb sc d2 target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : Lb = [] ∨ ∃ x ∈ Lb, x < w) (hnot_all_c : Lc = [] ∨ ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (htb1 : 1 ≤ d2 - sb) (htc1 : 1 ≤ d2 - sc)
    (htb_hi : d2 - sb ≤ Lb.sum + (w - 1)) (htc_hi : d2 - sc ≤ Lc.sum + (v - 1))
    (hlo : gcMinK Lb w (d2 - sb) + gcMinK Lc v (d2 - sc) ≤ target)
    (hhi : target ≤ gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc))
    (hnot_lt : gcMinK Lb w (d2 - sb) + gcMinK Lc v (d2 - sc) = target →
      d2 - sb < maxSum Lb (gcMinK Lb w (d2 - sb)) + (w - 1) ∨
      d2 - sc < maxSum Lc (gcMinK Lc v (d2 - sc)) + (v - 1))
    (hnot_rt : gcMaxK Lb w (d2 - sb) + gcMaxK Lc v (d2 - sc) = target →
      minSum Lb (gcMaxK Lb w (d2 - sb)) + 1 < d2 - sb ∨
      minSum Lc (gcMaxK Lc v (d2 - sc)) + 1 < d2 - sc) :
    ∃ (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
      b2.card + c2.card = target ∧
      w2 + b2.sum = d2 - sb ∧ v2 + c2.sum = d2 - sc ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  set tb := d2 - sb
  set tc := d2 - sc
  set kbm := gcMinK Lb w tb
  set kbM := gcMaxK Lb w tb
  set kcm := gcMinK Lc v tc
  set kcM := gcMaxK Lc v tc
  have hbm_le : kbm ≤ kbM := gcMinK_le_gcMaxK hsb hbp hble (by clear * - hw3; omega) htb1 htb_hi hnot_all_b
  have hcm_le : kcm ≤ kcM := gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega) htc1 htc_hi hnot_all_c
  have hbm_sp : kbm ≤ Lb.length ∧ tb ≤ maxSum Lb kbm + (w - 1) ∧
      ∀ k < kbm, maxSum Lb k + (w - 1) < tb := gcMinK_spec (L := Lb) (w := w) (t := tb) htb_hi
  have hbM_sp : kbM ≤ Lb.length ∧ minSum Lb kbM + 1 ≤ tb ∧
      ∀ k ≤ Lb.length, kbM < k → tb < minSum Lb k + 1 :=
    gcMaxK_spec (L := Lb) (w := w) (t := tb) (by clear * - hw3; omega) htb1 (by clear * - htb_hi; omega)
  have hcm_sp : kcm ≤ Lc.length ∧ tc ≤ maxSum Lc kcm + (v - 1) ∧
      ∀ k < kcm, maxSum Lc k + (v - 1) < tc := gcMinK_spec (L := Lc) (w := v) (t := tc) htc_hi
  have hcM_sp : kcM ≤ Lc.length ∧ minSum Lc kcM + 1 ≤ tc ∧
      ∀ k ≤ Lc.length, kcM < k → tc < minSum Lc k + 1 :=
    gcMaxK_spec (L := Lc) (w := v) (t := tc) (by clear * - hv3; omega) htc1 (by clear * - htc_hi; omega)
  set kb := max kbm (target - kcM)
  set kc := target - kb
  have hkb_ge : kbm ≤ kb := le_max_left _ _
  have hkb_le : kb ≤ kbM := max_le hbm_le (by clear * - hhi; omega)
  have hkc_ge : kcm ≤ kc := by clear * - hlo hhi hbm_le hcm_le; omega
  have hkc_le : kc ≤ kcM := by clear * - hlo hhi hbm_le hcm_le; omega
  have hkb_lo : tb ≤ maxSum Lb kb + (w - 1) :=
    le_trans hbm_sp.2.1 (by have := maxSum_mono Lb hkb_ge; clear * - this; omega)
  have hkb_hi : minSum Lb kb + 1 ≤ tb :=
    le_trans (by have := minSum_mono Lb hkb_le; clear * - this; omega) hbM_sp.2.1
  have hkc_lo : tc ≤ maxSum Lc kc + (v - 1) :=
    le_trans hcm_sp.2.1 (by have := maxSum_mono Lc hkc_ge; clear * - this; omega)
  have hkc_hi : minSum Lc kc + 1 ≤ tc :=
    le_trans (by have := minSum_mono Lc hkc_le; clear * - this; omega) hcM_sp.2.1
  have hnlt : tb < maxSum Lb kb + (w - 1) ∨ tc < maxSum Lc kc + (v - 1) := by
    by_cases heq : kbm + kcm = target
    · have hkb_e : kb = kbm := by clear * - heq hkb_ge hkc_ge; omega
      have hkc_e : kc = kcm := by clear * - heq hkb_e; omega
      rw [hkb_e, hkc_e]; exact hnot_lt heq
    · by_cases hb_gt : kbm < kb
      · left
        have h1 : maxSum Lb kbm + 1 ≤ maxSum Lb kb := by
          have hs1 := maxSum_succ_ge_add_one hbp (k := kbm) (by have hlen := hbM_sp.1; clear * - hb_gt hkb_le hlen; omega)
          have hs2 := maxSum_mono Lb (by clear * - hb_gt; omega : kbm + 1 ≤ kb)
          clear * - hs1 hs2; omega
        have hbm2 := hbm_sp.2.1
        clear * - h1 hbm2; omega
      · right
        have hc_gt : kcm < kc := by clear * - heq hb_gt hkb_ge hkc_ge hlo; omega
        have h1 : maxSum Lc kcm + 1 ≤ maxSum Lc kc := by
          have hs1 := maxSum_succ_ge_add_one hcp (k := kcm) (by have hlen := hcM_sp.1; clear * - hc_gt hkc_le hlen; omega)
          have hs2 := maxSum_mono Lc (by clear * - hc_gt; omega : kcm + 1 ≤ kc)
          clear * - hs1 hs2; omega
        have hcm2 := hcm_sp.2.1
        clear * - h1 hcm2; omega
  have hnrt : minSum Lb kb + 1 < tb ∨ minSum Lc kc + 1 < tc := by
    by_cases heq : kbM + kcM = target
    · have hkb_e : kb = kbM := by clear * - heq hkb_le hkc_le hlo hhi; omega
      have hkc_e : kc = kcM := by clear * - heq hkb_e; omega
      rw [hkb_e, hkc_e]; exact hnot_rt heq
    · by_cases hb_lt : kb < kbM
      · left
        have h1 : minSum Lb kb + 1 ≤ minSum Lb kbM := by
          have hs1 := minSum_succ_ge_add_one hbp (k := kb) (by have hlen := hbM_sp.1; clear * - hb_lt hlen; omega)
          have hs2 := minSum_mono Lb (by clear * - hb_lt; omega : kb + 1 ≤ kbM)
          clear * - hs1 hs2; omega
        have hbM2 := hbM_sp.2.1
        clear * - h1 hbM2; omega
      · right
        have hc_lt : kc < kcM := by clear * - heq hb_lt hkb_le hkc_le hlo hhi; omega
        have h1 : minSum Lc kc + 1 ≤ minSum Lc kcM := by
          have hs1 := minSum_succ_ge_add_one hcp (k := kc) (by have hlen := hcM_sp.1; clear * - hc_lt hlen; omega)
          have hs2 := minSum_mono Lc (by clear * - hc_lt; omega : kc + 1 ≤ kcM)
          clear * - hs1 hs2; omega
        have hcM2 := hcM_sp.2.1
        clear * - h1 hcM2; omega
  have hopt := h2_avoid11_of_strict hsb hsc hw3 hv3 htb1 htc1
    (le_trans hkb_le hbM_sp.1) (le_trans hkc_le hcM_sp.1) hkb_lo hkb_hi hkc_lo hkc_hi hnlt hnrt
  rcases gc_avoid11_split hsb hsc hgb hgc (le_trans hkb_le hbM_sp.1) (le_trans hkc_le hcM_sp.1)
      (by clear * - hw3; omega) (by clear * - hv3; omega) htb1 htc1 hopt with
    ⟨b2, b1, c2, c1, w2, w1, v2, v1, hspb, hspc, hcb, hcc, hwb, hvc, hww, hvv,
      hw21, hw11, hv21, hv11, hwv2, hwv1⟩
  exact ⟨b1, b2, c1, c2, w1, w2, v1, v2, by rw [hspb, add_comm], by rw [hspc, add_comm],
    by clear * - hcb hcc hlo hhi hbm_le hcm_le; omega, hwb, hvc,
    by clear * - hww; omega, by clear * - hvv; omega, hw11, hw21, hv11, hv21, hwv1, hwv2⟩

/-! ## Section 1: `f₂ = 3` Engines, `M₂` Atoms, `M1q4`, and Spread-1 Decomposition -/

private lemma h3_m2_2121 :
    HasMultiTreeEdgeAt 3 (2 ::ₘ {1}) (2 ::ₘ {1}) 2 2 := by
  exact universal_multiTree_edgeAt 3 (w := 2) (v := 2) (b_rem := {1}) (c_rem := {1})
    (by simp) (by omega) (by omega) (by omega)
    (by intro x hx; simp at hx; omega) (by intro y hy; simp at hy; omega)
    (by simp) (by simp) (by simp) (Or.inl (by simp))

private lemma h3_m2_star3B :
    HasMultiTreeEdgeAt 3 (3 ::ₘ 0) (1 ::ₘ ({1, 1} : Multiset ℕ)) 3 1 := by
  exact universal_multiTree_edgeAt 3 (w := 3) (v := 1) (b_rem := 0) (c_rem := {1, 1})
    (by simp) (by omega) (by omega) (by omega)
    (by simp) (by intro y hy; simp at hy; omega)
    (by simp) (by simp) (by simp) (Or.inr (by simp))

private lemma h3_m2_star3C :
    HasMultiTreeEdgeAt 3 (1 ::ₘ ({1, 1} : Multiset ℕ)) (3 ::ₘ 0) 1 3 :=
  edgeAt_symm h3_m2_star3B

private lemma h3_m2_x1 {x w₂ : ℕ} (hx : 1 ≤ x) (hw₂ : 1 ≤ w₂) (hd3 : 3 ≤ x + w₂) :
    HasMultiTreeEdgeAt (x + w₂) (w₂ ::ₘ {x}) ((x + w₂ - 1) ::ₘ {1}) w₂ (x + w₂ - 1) := by
  exact universal_multiTree_edgeAt (x + w₂) (w := w₂) (v := x + w₂ - 1)
    (b_rem := {x}) (c_rem := {1})
    (by simp) hw₂ (by omega) (by omega)
    (by intro t ht; simp at ht; omega) (by intro t ht; simp at ht; omega)
    (by simp; omega) (by simp; omega) (by simp; omega) (Or.inr (by simp))

private lemma h3_decomp_a {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a)
    (hr2 : (a.filter (2 ≤ ·)).card = 3)
    (h2 : 2 ∉ a) (h3 : 3 ∈ a) (hc3 : a.count 3 = 1) (hnot6 : ¬ ∀ x ∈ a, x ≤ 6) :
    ∃ p q sA : ℕ, 4 ≤ q ∧ q ≤ p ∧ 7 ≤ p ∧
      a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      p + q + 3 + sA = d ∧ a.count 1 = sA := by
  have hpos : ∀ x ∈ a, 1 ≤ x := ha.1
  have hsum : a.sum = d := ha.2.1
  set sA := a.count 1
  set A2 := a.filter (2 ≤ ·)
  have ha_split : a = A2 + Multiset.replicate sA 1 := by
    apply Multiset.ext.mpr; intro x
    simp only [A2, sA, Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · by_cases hx2 : 2 ≤ x
      · simp [hx2, Ne.symm hx1]
      · have hx0 : x = 0 := by omega
        subst hx0
        have h0 : a.count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hpos 0 h; omega)
        simp [h0]
  have h3A2 : 3 ∈ A2 := Multiset.mem_filter.mpr ⟨h3, by omega⟩
  set R := A2.erase 3
  have hA2_eq : A2 = 3 ::ₘ R := (Multiset.cons_erase h3A2).symm
  have hR_card : R.card = 2 := by
    have := congrArg Multiset.card hA2_eq
    simp only [Multiset.card_cons] at this; omega
  obtain ⟨u, v, hR_eq⟩ := Multiset.card_eq_two.mp hR_card
  have huA2 : u ∈ A2 := by rw [hA2_eq, hR_eq]; simp
  have hvA2 : v ∈ A2 := by rw [hA2_eq, hR_eq]; simp
  have hu_mem : u ∈ a := (Multiset.mem_filter.mp huA2).1
  have hv_mem : v ∈ a := (Multiset.mem_filter.mp hvA2).1
  have hu2 : 2 ≤ u := (Multiset.mem_filter.mp huA2).2
  have hv2 : 2 ≤ v := (Multiset.mem_filter.mp hvA2).2
  have hu_ne2 : u ≠ 2 := fun h => h2 (h ▸ hu_mem)
  have hv_ne2 : v ≠ 2 := fun h => h2 (h ▸ hv_mem)
  have hu_ne3 : u ≠ 3 := by
    intro h; subst h
    have hcA2 : 2 ≤ A2.count 3 := by
      rw [hA2_eq, hR_eq]; simp only [Multiset.insert_eq_cons, Multiset.count_cons_self]; omega
    have : A2.count 3 = a.count 3 := by simp [A2]
    omega
  have hv_ne3 : v ≠ 3 := by
    intro h; subst h
    have hcA2 : 2 ≤ A2.count 3 := by
      rw [hA2_eq, hR_eq]
      simp only [Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_cons,
        Multiset.count_singleton_self]; omega
    have : A2.count 3 = a.count 3 := by simp [A2]
    omega
  have hu4 : 4 ≤ u := by omega
  have hv4 : 4 ≤ v := by omega
  have ha_uv : a = u ::ₘ v ::ₘ 3 ::ₘ Multiset.replicate sA 1 := by
    rw [ha_split, hA2_eq, hR_eq]
    change (3 ::ₘ u ::ₘ v ::ₘ (0 : Multiset ℕ)) + Multiset.replicate sA 1 =
      u ::ₘ v ::ₘ 3 ::ₘ Multiset.replicate sA 1
    simp only [Multiset.cons_add, zero_add]
    rw [Multiset.cons_swap 3 u]
    congr 1
    exact Multiset.cons_swap 3 v _
  have hmax7 : 7 ≤ max u v := by
    by_contra hlt; push Not at hlt
    apply hnot6; intro x hx
    rw [ha_uv] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · clear * - hlt; omega
    · rcases Multiset.mem_cons.mp hx with rfl | hx
      · clear * - hlt; omega
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · rw [Multiset.eq_of_mem_replicate hx]; omega
  refine ⟨max u v, min u v, sA, by omega, min_le_max, hmax7, ?_, ?_, rfl⟩
  · rw [ha_uv]
    rcases le_total u v with h | h
    · rw [max_eq_right h, min_eq_left h, Multiset.cons_swap]
    · rw [max_eq_left h, min_eq_right h]
  · have := congrArg Multiset.sum ha_uv
    rw [hsum] at this
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    omega

/-- Decompose a non-`const+1` spread-1 branch multiset `b` into
    `replicate aW W + replicate bW (W - 1) + replicate sB 1`. -/
private lemma h3_decomp_spread1 {d W : ℕ} {b : Multiset ℕ}
    (hb : Branch d b)
    (hr2 : 3 ≤ (b.filter (2 ≤ ·)).card)
    (hr3 : 2 ≤ (b.filter (3 ≤ ·)).card)
    (hnot_c1 : ¬ ∃ W', ∀ x ∈ b, x = 1 ∨ x = W')
    (hsp : ∀ x ∈ b, x = 1 ∨ x = W ∨ x = W - 1) :
    3 ≤ W ∧ 1 ≤ b.count W ∧ 1 ≤ b.count (W - 1) ∧
    3 ≤ b.count W + b.count (W - 1) ∧ (W = 3 → 2 ≤ b.count W) ∧
    b = Multiset.replicate (b.count W) W + Multiset.replicate (b.count (W - 1)) (W - 1) +
        Multiset.replicate (b.count 1) 1 ∧
    b.count W * W + b.count (W - 1) * (W - 1) + b.count 1 = d ∧
    b.card = b.count W + b.count (W - 1) + b.count 1 := by
  have hW3 : 3 ≤ W := by
    have hne : (b.filter (3 ≤ ·)) ≠ 0 := fun h => by rw [h] at hr3; simp at hr3
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    rcases Multiset.mem_filter.mp hx with ⟨hxb, hx3⟩
    rcases hsp x hxb with rfl | rfl | rfl <;> omega
  have haW1 : 1 ≤ b.count W := by
    by_contra h0; have hc0 : b.count W = 0 := by omega
    apply hnot_c1; refine ⟨W - 1, fun x hx => ?_⟩
    rcases hsp x hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx (Multiset.count_eq_zero.mp hc0)
    · exact Or.inr rfl
  have hbW1 : 1 ≤ b.count (W - 1) := by
    by_contra h0; have hc0 : b.count (W - 1) = 0 := by omega
    apply hnot_c1; refine ⟨W, fun x hx => ?_⟩
    rcases hsp x hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hx (Multiset.count_eq_zero.mp hc0)
  have hbeq : b = Multiset.replicate (b.count W) W + Multiset.replicate (b.count (W - 1)) (W - 1) +
      Multiset.replicate (b.count 1) 1 := by
    apply Multiset.ext.mpr; intro x
    simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases h1 : x = 1
    · subst h1; simp [show W ≠ 1 by omega, show W - 1 ≠ 1 by omega]
    · by_cases hW : x = W
      · rw [hW]; simp [show (1 : ℕ) ≠ W by omega, show W - 1 ≠ W by omega]
      · by_cases hWm : x = W - 1
        · subst hWm; simp [show W ≠ W - 1 by omega, show (1 : ℕ) ≠ W - 1 by omega]
        · have hxnot : x ∉ b := fun h => by
            rcases hsp x h with rfl | rfl | rfl <;> contradiction
          simp [Multiset.count_eq_zero.mpr hxnot, Ne.symm h1, Ne.symm hW, Ne.symm hWm]
  have hfil2 : b.filter (2 ≤ ·) = Multiset.replicate (b.count W) W +
      Multiset.replicate (b.count (W - 1)) (W - 1) := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.count_filter]
    conv_lhs => rw [hbeq]
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  have hab3 : 3 ≤ b.count W + b.count (W - 1) := by
    have := congrArg Multiset.card hfil2
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    omega
  have hW3a : W = 3 → 2 ≤ b.count W := fun hW => by
    subst hW
    have hfil3 : b.filter (3 ≤ ·) = Multiset.replicate (b.count 3) 3 := by
      apply Multiset.ext.mpr; intro x
      rw [Multiset.count_filter]
      conv_lhs => rw [hbeq]
      simp only [Multiset.count_add, Multiset.count_replicate]
      split_ifs <;> omega
    have := congrArg Multiset.card hfil3
    simp only [Multiset.card_replicate] at this
    omega
  have hsum : b.count W * W + b.count (W - 1) * (W - 1) + b.count 1 = d := by
    have := congrArg Multiset.sum hbeq
    rw [hb.2.1] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    omega
  have hcard : b.card = b.count W + b.count (W - 1) + b.count 1 := by
    have := congrArg Multiset.card hbeq
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    exact this
  exact ⟨hW3, haW1, hbW1, hab3, hW3a, hbeq, hsum, hcard⟩

/-- Swap `b` and `c` on a `Realizable` witness. -/
private lemma h3_3C_symm_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, z, y, hfx, hfz, hfy, hxzy, htr⟩
  refine ⟨x⁻¹, y⁻¹, z⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fullCycleType, Equiv.Perm.cycleType_inv]; exact hfx
  · simp only [fullCycleType, Equiv.Perm.cycleType_inv]; exact hfy
  · simp only [fullCycleType, Equiv.Perm.cycleType_inv]; exact hfz
  · have hzy : z * y = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxzy)
    have hyz : y⁻¹ * z⁻¹ = x := by rw [← mul_inv_rev, hzy, inv_inv]
    rw [mul_assoc, hyz, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, (Subgroup.closure_le _).mpr ?_ hg, hgj⟩
    intro s hs
    rcases hs with rfl | rfl | rfl
    · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (by simp))
    · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (by simp))
    · exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure (by simp))

/-- Universal `Chain2Hub` driver for `f₂ = 3` taking sorted lists `Lb, Lc`, an `M₂` atom,
    and an `avoid11` split `(d₀, b₁, b₀, c₁, c₀, w₁, w₀, v₁, v₀)`. -/
private lemma h3_c2h_f3_list_both
    {d f₀ f₁ sA hW pW hV pV w₂ v₂ d₂ rB rC d₀ w₁ w₀ v₁ v₀ : ℕ}
    {B₂' C₂' b₁ b₀ c₁ c₀ : Multiset ℕ} {Lb Lc : List ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hd₂_ge3 : 3 ≤ d₂) (hd₂_le : d₂ ≤ 3 + sA)
    (hw₂_lt : w₂ < pW) (hv₂_lt : v₂ < pV)
    (hwv₁' : 3 ≤ (pW - w₂) + (pV - v₂))
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = d₂) (hM₂_cs : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hcard : Lb.length + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : Lb.sum + rB + hW + pW + B₂'.sum = d)
    (hcsum : Lc.sum + rC + hV + pV + C₂'.sum = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ d - d₂ - f₁)
    (hspb : (Lb : Multiset ℕ) = b₁ + b₀) (hspc : (Lc : Multiset ℕ) = c₁ + c₀)
    (hk0 : b₀.card + c₀.card = f₀ - 3)
    (hwb : w₀ + b₀.sum = d₀) (hvc : v₀ + c₀.sum = d₀)
    (hww : w₁ + w₀ = hW) (hvv : v₁ + v₀ = hV)
    (hw₁1 : 1 ≤ w₁) (hw₀1 : 1 ≤ w₀) (hv₁1 : 1 ≤ v₁) (hv₀1 : 1 ≤ v₀)
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₀ : 3 ≤ w₀ + v₀)
    (hm1_ok :
      1 ≤ rB + rC ∨
      ((pW - w₂) = 1 ∧ (pV - v₂) = 2) ∨
      ((pW - w₂) = 2 ∧ (pV - v₂) = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1 + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1 + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁ := d - d₀ - d₂
  have hd_sum : d₀ + d₁ + d₂ = d := by clear * - hd₀_lo hd₀_hi hf₀3 hf₁3; omega
  set B₁' := b₁ + Multiset.replicate rB 1
  set C₁' := c₁ + Multiset.replicate rC 1
  have hb0_pos : ∀ x ∈ b₀, 1 ≤ x := fun x hx =>
    hb1 x (Multiset.mem_coe.mp (by rw [hspb]; exact Multiset.mem_add.mpr (Or.inr hx)))
  have hc0_pos : ∀ y ∈ c₀, 1 ≤ y := fun y hy =>
    hc1 y (Multiset.mem_coe.mp (by rw [hspc]; exact Multiset.mem_add.mpr (Or.inr hy)))
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · exact hb1 x (Multiset.mem_coe.mp (by rw [hspb]; exact Multiset.mem_add.mpr (Or.inl h)))
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact hc1 y (Multiset.mem_coe.mp (by rw [hspc]; exact Multiset.mem_add.mpr (Or.inl h)))
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hLb_sum : b₁.sum + b₀.sum = Lb.sum := by
    have := congrArg Multiset.sum hspb; simpa [Multiset.sum_add] using this.symm
  have hLc_sum : c₁.sum + c₀.sum = Lc.sum := by
    have := congrArg Multiset.sum hspc; simpa [Multiset.sum_add] using this.symm
  have hLb_card : b₁.card + b₀.card = Lb.length := by
    have := congrArg Multiset.card hspb; simpa [Multiset.card_add] using this.symm
  have hLc_card : c₁.card + c₀.card = Lc.length := by
    have := congrArg Multiset.card hspc; simpa [Multiset.card_add] using this.symm
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ b₀) (v₀ ::ₘ c₀) w₀ v₀ :=
    hasR1Edge_universal (by clear * - hf₀3; omega) hd₀_lo hw₀1 hv₀1 hwv₀
      hb0_pos hc0_pos hwb hvc
      (by simp only [Multiset.card_cons]; clear * - hk0 hf₀3; omega)
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]
    clear * - hcard hLb_card hLc_card hk0 hf₀3 hf₁3; omega
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁ ::ₘ (pW - w₂) ::ₘ B₁')
      (v₁ ::ₘ (pV - v₂) ::ₘ C₁') w₁ v₁ (pW - w₂) (pV - v₂) :=
    h1_build_M1_twoEdges_full hw₁1 hv₁1 (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega)
      hwv₁ hwv₁' hB₁'_pos hC₁'_pos
      (by simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hLb_sum hbsum hd_sum hwb hww hM₂_bs hw₂_lt; omega)
      (by simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hLc_sum hcsum hd_sum hvc hvv hM₂_cs hv₂_lt; omega)
      (by clear * - hcard₁ hd₀_lo hd₀_hi hf₀3 hd_sum; omega)
      (by rcases hm1_ok with hr1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            by_cases hrB1 : 1 ≤ rB
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
          · right; right; right; left; exact ⟨by omega, by omega⟩
          · right; right; right; right; left; exact ⟨by omega, by omega⟩)
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 3) (s := sA)
    hcard₁ (by clear * - hM₂_card; omega)
    (by clear * - hd_eq hd_sum hd₂_ge3 hd₂_le hd₀_lo hd₀_hi hf₁3; omega)
    ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + w₁ = hW by omega, show pW - w₂ + w₂ = pW by clear * - hw₂_lt; omega]
    congr 1; congr 1
    simp only [B₁']; rw [hspb]; ac_rfl
  · rw [hfz, show v₀ + v₁ = hV by omega, show pV - v₂ + v₂ = pV by clear * - hv₂_lt; omega]
    congr 1; congr 1
    simp only [C₁']; rw [hspc]; ac_rfl

/-- Universal `M1_f3` driver: glues `HasR1Edge d₀ f₀`, `twoEdges_f3 d₁`, and `universal_multiTree_edgeAt d₂`. -/
private lemma h3_M1_f3_driver
    {d f₀ f₂ sA W₁ W₂ V₁ V₂ w₁ v₁ w₁' v₁' d₀ d₁ : ℕ}
    {B₀' B₂' C₀' C₂' : Multiset ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₂3 : 3 ≤ f₂)
    (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hw₁_sum : w₁ + w₁' = d₁) (hv₁_sum : v₁ + v₁' = d₁) (hne₁ : w₁ ≠ v₁)
    (hw₁_lt : w₁ < W₁) (hv₁_lt : v₁ < V₁) (hw₁'_lt : w₁' < W₂) (hv₁'_lt : v₁' < V₂)
    (hwv₀ : 3 ≤ (W₁ - w₁) + (V₁ - v₁)) (hwv₂ : 3 ≤ (W₂ - w₁') + (V₂ - v₁'))
    (hB₀p : ∀ x ∈ B₀', 1 ≤ x) (hC₀p : ∀ y ∈ C₀', 1 ≤ y)
    (hB₂p : ∀ x ∈ B₂', 0 < x) (hC₂p : ∀ y ∈ C₂', 0 < y)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ + d₁ + f₂ ≤ d)
    (hcard₀ : B₀'.card + C₀'.card + 3 = f₀) (hcard₂ : B₂'.card + C₂'.card + 1 = f₂)
    (hB₀s : (W₁ - w₁) + B₀'.sum = d₀) (hC₀s : (V₁ - v₁) + C₀'.sum = d₀)
    (hB₂s : (W₂ - w₁') + B₂'.sum = d - d₀ - d₁) (hC₂s : (V₂ - v₁') + C₂'.sum = d - d₀ - d₁)
    (h1_M₂ : 1 ∈ B₂' ∨ 1 ∈ C₂') :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (B₀' + B₂') ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (C₀' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₂ := d - d₀ - d₁
  have hd_sum : d₀ + d₁ + d₂ = d := by clear * - hd₀_hi hf₂3; omega
  have ht₀ : HasR1Edge d₀ f₀ ((W₁ - w₁) ::ₘ B₀') ((V₁ - v₁) ::ₘ C₀') (W₁ - w₁) (V₁ - v₁) :=
    hasR1Edge_universal (by clear * - hf₀3; omega) hd₀_lo
      (by clear * - hw₁_lt; omega) (by clear * - hv₁_lt; omega) hwv₀
      hB₀p hC₀p hB₀s hC₀s (by simp only [Multiset.card_cons]; clear * - hcard₀; omega)
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ 0) (v₁ ::ₘ v₁' ::ₘ 0) w₁ v₁ w₁' v₁' :=
    twoEdges_f3 d₁ hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hw₁_sum hv₁_sum hne₁
  have ht₂ : HasMultiTreeEdgeAt d₂ ((W₂ - w₁') ::ₘ B₂') ((V₂ - v₁') ::ₘ C₂') (W₂ - w₁') (V₂ - v₁') :=
    universal_multiTree_edgeAt d₂ (by clear * - hcard₂ hf₂3; omega)
      (by clear * - hw₁'_lt; omega) (by clear * - hv₁'_lt; omega) hwv₂
      hB₂p hC₂p hB₂s hC₂s (by clear * - hcard₂ hd₀_hi hd_sum; omega) h1_M₂
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := 3) (f₂ := f₂) (s := sA)
    (by simp) hcard₂
    (by clear * - hd_eq hd_sum hd₀_lo hd₀_hi hw₁_sum hv₁_sum hw₁ hw₁' hwv₁ hwv₁' hf₂3; omega)
    ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; congr 1; exact Multiset.cons_swap 3 f₂ _
  · rw [hfy, show W₁ - w₁ + w₁ = W₁ by clear * - hw₁_lt; omega,
      show w₁' + (W₂ - w₁') = W₂ by clear * - hw₁'_lt; omega, add_zero]
  · rw [hfz, show V₁ - v₁ + v₁ = V₁ by clear * - hv₁_lt; omega,
      show v₁' + (V₂ - v₁') = V₂ by clear * - hv₁'_lt; omega, add_zero]

/-- Zero-IVT `M1q4` driver for `q = 4`: puts `f₀ = p`, `f₁ = 4` (with `B₁' = {b1}`), `f₂ = 3`. -/
private lemma h3_3C_M1q4_driver
    {d p sA W₁ W₂ V₁ V₂ w₀ v₀ w₂ v₂ b1 d₁ d₂ : ℕ}
    {B₀' B₂' C₀' C₂' : Multiset ℕ}
    (hp4 : 4 ≤ p) (hd_eq : p + 4 + 3 + sA = d)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W₁) (hv₀1 : 1 ≤ v₀) (hv₀_lt : v₀ < V₁)
    (_hw₂1 : 1 ≤ w₂) (hw₂_lt : w₂ < W₂) (_hv₂1 : 1 ≤ v₂) (hv₂_lt : v₂ < V₂)
    (hwv₀ : 3 ≤ w₀ + v₀) (hwv₁ : 3 ≤ (W₁ - w₀) + (V₁ - v₀))
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hb1_pos : 1 ≤ b1)
    (hd₁_b : (W₁ - w₀) + (W₂ - w₂) + b1 = d₁)
    (hd₁_c : (V₁ - v₀) + (V₂ - v₂) = d₁)
    (hd₁_ge4 : 4 ≤ d₁)
    (hd₂_ge3 : 3 ≤ d₂) (hd₀_ge : p + d₁ + d₂ ≤ d)
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = d₂) (hM₂_cs : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hB₀p : ∀ x ∈ B₀', 1 ≤ x) (hC₀p : ∀ y ∈ C₀', 1 ≤ y)
    (hcard₀ : B₀'.card + C₀'.card + 3 = p)
    (hbsum : W₁ + W₂ + B₀'.sum + b1 + B₂'.sum = d)
    (hcsum : V₁ + V₂ + C₀'.sum + C₂'.sum = d)
    (hm1_ok :
      b1 = 1 ∨
      ((W₁ - w₀) + 1 = V₁ - v₀ ∧ (W₁ - w₀) - 1 ≤ d₁ - 4) ∨
      ((V₁ - v₀) + 1 = W₁ - w₀ ∧ (V₁ - v₀) - 1 ≤ d₁ - 4) ∨
      ((W₂ - w₂) + 1 = V₂ - v₂ ∧ (W₂ - w₂) - 1 ≤ d₁ - 4) ∨
      ((V₂ - v₂) + 1 = W₂ - w₂ ∧ (V₂ - v₂) - 1 ≤ d₁ - 4)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (B₀' + (b1 ::ₘ 0) + B₂') ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (C₀' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₀ := d - d₁ - d₂
  have hd_sum : d₀ + d₁ + d₂ = d := by clear * - hd₀_ge hp4; omega
  have ht₀ : HasR1Edge d₀ p (w₀ ::ₘ B₀') (v₀ ::ₘ C₀') w₀ v₀ :=
    hasR1Edge_universal (by clear * - hp4; omega) (by clear * - hd₀_ge hd_sum; omega)
      hw₀1 hv₀1 hwv₀ hB₀p hC₀p
      (by clear * - hbsum hd₁_b hM₂_bs hd_sum hw₀_lt hw₂_lt; omega)
      (by clear * - hcsum hd₁_c hM₂_cs hd_sum hv₀_lt hv₂_lt; omega)
      (by simp only [Multiset.card_cons]; clear * - hcard₀; omega)
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - w₀) ::ₘ (W₂ - w₂) ::ₘ (b1 ::ₘ 0))
      ((V₁ - v₀) ::ₘ (V₂ - v₂) ::ₘ 0) (W₁ - w₀) (V₁ - v₀) (W₂ - w₂) (V₂ - v₂) :=
    h1_build_M1_twoEdges_full (by clear * - hw₀_lt; omega) (by clear * - hv₀_lt; omega)
      (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega) hwv₁ hwv₁'
      (by intro x hx; rw [Multiset.mem_singleton.mp hx]; exact hb1_pos) (by simp)
      (by simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]; exact hd₁_b)
      (by simp only [Multiset.sum_zero, add_zero]; exact hd₁_c)
      (by simp only [Multiset.card_cons, Multiset.card_zero]; exact hd₁_ge4)
      (by simp only [Multiset.card_cons, Multiset.card_zero, zero_add]
          rcases hm1_ok with rfl | h1 | h2 | h3 | h4
          · left; left; simp
          · right; left; exact ⟨h1.1, by clear * - h1; omega⟩
          · right; right; left; exact ⟨h2.1, by clear * - h2; omega⟩
          · right; right; right; left; exact ⟨h3.1, by clear * - h3; omega⟩
          · right; right; right; right; left; exact ⟨h4.1, by clear * - h4; omega⟩)
  have hgl := chain2hub_glue (f₀ := p) (f₁ := 4) (f₂ := 3) (s := sA)
    (by simp) (by clear * - hM₂_card; omega)
    (by clear * - hd_eq hd_sum hd₀_ge hd₁_ge4 hd₂_ge3; omega)
    ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + (W₁ - w₀) = W₁ by clear * - hw₀_lt; omega,
      show W₂ - w₂ + w₂ = W₂ by clear * - hw₂_lt; omega]
  · rw [hfz, show v₀ + (V₁ - v₀) = V₁ by clear * - hv₀_lt; omega,
      show V₂ - v₂ + v₂ = V₂ by clear * - hv₂_lt; omega]
    congr 1; congr 1; simp

/-- Zero-IVT `M1q4` witness for `q = 4, W = 5, V = 3, 2 ≤ aV, 1 ≤ bV, 1 ≤ sB, 1 ≤ sC`. -/
private lemma h3_3C_M1q4_53 {d p sA aW bW sB aV bV sC : ℕ}
    (hp7 : 7 ≤ p) (hd_eq : p + 4 + 3 + sA = d)
    (haW1 : 1 ≤ aW) (hbW1 : 1 ≤ bW) (hsB1 : 1 ≤ sB)
    (haV2 : 2 ≤ aV) (hbV1 : 1 ≤ bV) (hsC1 : 1 ≤ sC)
    (hcard : aW + bW + sB + aV + bV + sC = p + 4)
    (hbsum : aW * 5 + bW * 4 + sB = d)
    (hcsum : aV * 3 + bV * 2 + sC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ 4 ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 5 + Multiset.replicate bW 4 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate aV 3 + Multiset.replicate bV 2 + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  apply h3_3C_symm_bc
  set B₀' : Multiset ℕ := Multiset.replicate (aV - 2) 3 + Multiset.replicate (bV - 1) 2 + Multiset.replicate (sC - 1) 1
  set C₀' : Multiset ℕ := Multiset.replicate (aW - 1) 5 + Multiset.replicate (bW - 1) 4 + Multiset.replicate (sB - 1) 1
  have hres := h3_3C_M1q4_driver (d := d) (p := p) (sA := sA)
    (W₁ := 3) (W₂ := 3) (V₁ := 5) (V₂ := 4)
    (w₀ := 2) (v₀ := 3) (w₂ := 2) (v₂ := 2) (b1 := 2) (d₁ := 4) (d₂ := 3)
    (B₀' := B₀') (B₂' := {1}) (C₀' := C₀') (C₂' := {1})
    (by clear * - hp7; omega) hd_eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by clear * - hd_eq; omega)
    (by simp) (by simp) (by simp) h3_m2_2121
    (by intro x hx; rcases Multiset.mem_add.mp hx with h | h
        · rcases Multiset.mem_add.mp h with h1 | h1 <;> (rw [Multiset.eq_of_mem_replicate h1]; decide)
        · rw [Multiset.eq_of_mem_replicate h])
    (by intro y hy; rcases Multiset.mem_add.mp hy with h | h
        · rcases Multiset.mem_add.mp h with h1 | h1 <;> (rw [Multiset.eq_of_mem_replicate h1]; decide)
        · rw [Multiset.eq_of_mem_replicate h])
    (by simp only [B₀', C₀', Multiset.card_add, Multiset.card_replicate]
        clear * - hcard haW1 hbW1 hsB1 haV2 hbV1 hsC1; omega)
    (by simp only [B₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.sum_singleton]
        clear * - hcsum haV2 hbV1 hsC1; omega)
    (by simp only [C₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.sum_singleton]
        clear * - hbsum haW1 hbW1 hsB1; omega)
    (Or.inr (Or.inl ⟨by decide, by decide⟩))
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show aV = 1 + (1 + (aV - 2)) by clear * - haV2; omega,
        show bV = (bV - 1) + 1 by clear * - hbV1; omega, show sC = (sC - 1) + 1 by clear * - hsC1; omega]
    simp only [B₀', Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add,
      add_zero]
    ac_rfl
  · rw [hfz, show aW = 1 + (aW - 1) by clear * - haW1; omega,
        show bW = 1 + (bW - 1) by clear * - hbW1; omega, show sB = (sB - 1) + 1 by clear * - hsB1; omega]
    simp only [C₀', Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
    ac_rfl

/-! ## Section 2: `sp1List` Algebra, Step-Free Golden Crossing, and Chebyshev / Cancellation Bounds -/

private def sp1List (n1 b1 a1 W : ℕ) : List ℕ :=
  List.replicate n1 1 ++ List.replicate b1 (W - 1) ++ List.replicate a1 W

private lemma sp1List_length (n1 b1 a1 W : ℕ) :
    (sp1List n1 b1 a1 W).length = n1 + b1 + a1 := by
  simp [sp1List, add_assoc]

private lemma sp1List_sum (n1 b1 a1 W : ℕ) :
    (sp1List n1 b1 a1 W).sum = n1 + b1 * (W - 1) + a1 * W := by
  simp [sp1List, List.sum_replicate, smul_eq_mul, add_assoc]

private lemma sp1List_coe (n1 b1 a1 W : ℕ) :
    (sp1List n1 b1 a1 W : Multiset ℕ) =
      Multiset.replicate a1 W + Multiset.replicate b1 (W - 1) + Multiset.replicate n1 1 := by
  simp only [sp1List]
  ac_rfl

private lemma sp1List_mem {n1 b1 a1 W x : ℕ} (hx : x ∈ sp1List n1 b1 a1 W) :
    x = 1 ∨ x = W - 1 ∨ x = W := by
  simp only [sp1List, List.mem_append, List.mem_replicate] at hx
  rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma sp1List_pos {n1 b1 a1 W : ℕ} (hW3 : 3 ≤ W) :
    ∀ x ∈ sp1List n1 b1 a1 W, 1 ≤ x := fun x hx => by
  rcases sp1List_mem hx with rfl | rfl | rfl <;> omega

private lemma sp1List_le {n1 b1 a1 W : ℕ} (hW3 : 3 ≤ W) :
    ∀ x ∈ sp1List n1 b1 a1 W, x ≤ W := fun x hx => by
  rcases sp1List_mem hx with rfl | rfl | rfl <;> omega

private lemma sp1List_pairwise {n1 b1 a1 W : ℕ} (hW3 : 3 ≤ W) :
    (sp1List n1 b1 a1 W).Pairwise (· ≤ ·) := by
  unfold sp1List
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩,
    List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  · intro x hx y hy
    rw [List.mem_replicate] at hx hy; omega
  · intro x hx y hy
    rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hx
    rw [List.mem_replicate] at hy
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

private lemma sp1List_maxGapOk {n1 b1 a1 W : ℕ} (hW3 : 3 ≤ W)
    (hmid : n1 = 0 ∨ 1 ≤ b1 ∨ a1 = 0) :
    maxGapOk (W - 2) (sp1List n1 b1 a1 W) := by
  intro i hi
  have hlen : (sp1List n1 b1 a1 W).length = n1 + b1 + a1 := sp1List_length n1 b1 a1 W
  simp only [sp1List, List.getElem_append, List.length_append, List.length_replicate,
    List.getElem_replicate]
  split_ifs <;> omega

private lemma sp1List_not_all_mem {n1 b1 a1 W : ℕ} (hW3 : 3 ≤ W) (h : 1 ≤ n1 ∨ 1 ≤ b1) :
    ∃ x ∈ sp1List n1 b1 a1 W, x < W := by
  rcases h with h1 | h2
  · refine ⟨1, ?_, by omega⟩
    simp [sp1List, show n1 ≠ 0 by omega]
  · refine ⟨W - 1, ?_, by omega⟩
    simp [sp1List, show b1 ≠ 0 by omega]

private lemma sp1List_maxSum_eq (n1 b1 a1 W k : ℕ) (hk : k ≤ n1 + b1 + a1) :
    maxSum (sp1List n1 b1 a1 W) k =
      min k a1 * W + min (k - min k a1) b1 * (W - 1) + (k - min k (a1 + b1)) := by
  unfold maxSum
  rw [sp1List_length]
  set r := n1 + b1 + a1 - k
  have hdrop : (sp1List n1 b1 a1 W).drop r =
      List.replicate (n1 - r) 1 ++ List.replicate (b1 - (r - n1)) (W - 1) ++
      List.replicate (a1 - (r - (n1 + b1))) W := by
    simp only [sp1List, List.drop_append, List.length_append, List.length_replicate,
      List.drop_replicate]
  rw [hdrop]
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  have ha : a1 - (r - (n1 + b1)) = min k a1 := by clear * - hk; omega
  have hb : b1 - (r - n1) = min (k - min k a1) b1 := by clear * - hk; omega
  have hc : n1 - r = k - min k (a1 + b1) := by clear * - hk; omega
  rw [ha, hb, hc]; omega

private lemma sp1List_minSum_eq (n1 b1 a1 W k : ℕ) (hk : k ≤ n1 + b1 + a1) :
    minSum (sp1List n1 b1 a1 W) k =
      min k n1 + min (k - min k n1) b1 * (W - 1) + (k - min k (n1 + b1)) * W := by
  unfold minSum
  have htake : (sp1List n1 b1 a1 W).take k =
      List.replicate (min k n1) 1 ++ List.replicate (min (k - n1) b1) (W - 1) ++
      List.replicate (min (k - (n1 + b1)) a1) W := by
    simp only [sp1List, List.take_append, List.length_append, List.length_replicate,
      List.take_replicate]
  rw [htake]
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  have hb : min (k - n1) b1 = min (k - min k n1) b1 := by clear * - hk; omega
  have ha : min (k - (n1 + b1)) a1 = k - min k (n1 + b1) := by clear * - hk; omega
  rw [hb, ha]

private lemma sp1List_maxSum_ge_non1 {n1 b1 a1 W k : ℕ} (hW3 : 3 ≤ W) (hk : k ≤ b1 + a1) :
    k * (W - 1) ≤ maxSum (sp1List n1 b1 a1 W) k := by
  rw [sp1List_maxSum_eq n1 b1 a1 W k (by omega)]
  have h1 : k - min k (a1 + b1) = 0 := by omega
  have h2 : min (k - min k a1) b1 = k - min k a1 := by omega
  rw [h1, h2, add_zero]
  have hle : min k a1 ≤ k := Nat.min_le_left _ _
  have h3 : min k a1 * (W - 1) + (k - min k a1) * (W - 1) = k * (W - 1) := by
    rw [← add_mul, Nat.add_sub_of_le hle]
  have h4 : min k a1 * (W - 1) ≤ min k a1 * W := Nat.mul_le_mul_left _ (by omega)
  omega

private lemma sp1List_maxSum_gt_non1 {n1 b1 a1 W k : ℕ}
    (hklo : b1 + a1 ≤ k) (hkhi : k ≤ n1 + b1 + a1) :
    maxSum (sp1List n1 b1 a1 W) k = b1 * (W - 1) + a1 * W + (k - (b1 + a1)) := by
  rw [sp1List_maxSum_eq n1 b1 a1 W k hkhi]
  have h1 : min k a1 = a1 := by omega
  have h2 : min (k - a1) b1 = b1 := by omega
  have h3 : min k (a1 + b1) = a1 + b1 := by omega
  rw [h1, h2, h3]; omega

/-- For any sorted list `L` with `∃ x ∈ L, x < w`, `minSum L (k + 1) ≤ maxSum L k + (w - 1)`. -/
private lemma minSum_succ_le_maxSum_add_pred {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {w k : ℕ} (hk : k < L.length) (hnot_all : ∃ x ∈ L, x < w) :
    minSum L (k + 1) ≤ maxSum L k + (w - 1) := by
  have hne : L ≠ [] := fun h => by subst h; simp at hk
  have h0_lt : L[0]'(List.length_pos_of_ne_nil hne) ≤ w - 1 := by
    rcases hnot_all with ⟨x, hx, hxw⟩
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hle0 : L[0]'(List.length_pos_of_ne_nil hne) ≤ L[i]'hi := by
      by_cases hi0 : i = 0
      · subst hi0; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort 0 i (by omega) hi (by omega)
    omega
  cases L with
  | nil => contradiction
  | cons a t =>
    simp only [List.length_cons] at hk
    simp only [List.getElem_cons_zero] at h0_lt
    have hpw_t : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hmin_eq : minSum (a :: t) (k + 1) = a + minSum t k := by
      simp [minSum, List.take_succ_cons]
    have hmt : minSum t k ≤ maxSum t k := minSum_le_maxSum hpw_t (by omega)
    have hmax_eq : maxSum (a :: t) k = maxSum t k := by
      unfold maxSum
      simp only [List.length_cons]
      rw [show t.length + 1 - k = (t.length - k) + 1 by omega, List.drop_succ_cons]
    rw [hmin_eq, hmax_eq]
    omega

/-- Chebyshev average inequality on any sorted list: `k * L.sum ≤ L.length * maxSum L k`. -/
private lemma sorted_chebyshev_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k ≤ L.length) :
    k * L.sum ≤ L.length * maxSum L k := by
  set m := L.length - k
  have hsp : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
  have hsum : L.sum = (L.take m).sum + (L.drop m).sum := by
    conv_lhs => rw [hsp]
    exact List.sum_append
  have hlen_t : (L.take m).length = m := List.length_take_of_le (by omega)
  have hlen_d : (L.drop m).length = k := by rw [List.length_drop]; omega
  change k * L.sum ≤ L.length * (L.drop m).sum
  rw [hsum, show L.length = m + k by omega]
  suffices hcross : k * (L.take m).sum ≤ m * (L.drop m).sum by nlinarith only [hcross]
  by_cases hm0 : m = 0
  · rw [hm0]; simp
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hbd : ∀ x ∈ L.take m, ∀ y ∈ L.drop m, x ≤ y := by
    intro x hx y hy
    have hpw := hsort
    rw [hsp, List.pairwise_append] at hpw
    exact hpw.2.2 x hx y hy
  have hne_d : L.drop m ≠ [] := by
    intro h; rw [h] at hlen_d; simp at hlen_d; omega
  set piv := (L.drop m)[0]'(List.length_pos_of_ne_nil hne_d)
  have hpiv_mem : piv ∈ L.drop m := List.getElem_mem _
  have htake_le : (L.take m).sum ≤ m * piv := by
    calc (L.take m).sum ≤ (L.take m).length * piv :=
          List.sum_le_card_nsmul (L.take m) piv (fun x hx => hbd x hx piv hpiv_mem)
      _ = m * piv := by rw [hlen_t]
  have hdrop_ge : k * piv ≤ (L.drop m).sum := by
    have hpw_d : (L.drop m).Pairwise (· ≤ ·) := by
      have hpw := hsort; rw [hsp, List.pairwise_append] at hpw; exact hpw.2.1
    have hge : ∀ y ∈ L.drop m, piv ≤ y := by
      intro y hy
      rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw_d 0 i (by omega) hi (by omega)
    calc k * piv = (L.drop m).length * piv := by rw [hlen_d]
      _ ≤ (L.drop m).sum := List.card_nsmul_le_sum (L.drop m) piv hge
  have h1 : k * (L.take m).sum ≤ k * (m * piv) := Nat.mul_le_mul_left k htake_le
  have h2 : m * (k * piv) ≤ m * (L.drop m).sum := Nat.mul_le_mul_left m hdrop_ge
  nlinarith only [h1, h2]

/-- For any sorted list `L` with `1 ∈ L` and `∀ x ∈ L, 1 ≤ x`, `minSum L (k + 1) ≤ maxSum L k + 1`. -/
private lemma h3_minSum_succ_le_maxSum_add_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) (h1 : 1 ∈ L) {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ maxSum L k + 1 := by
  cases L with
  | nil => simp at h1
  | cons a t =>
    simp only [List.length_cons] at hk
    have ha1 : a = 1 := by
      have ha_ge : 1 ≤ a := hpos a (by simp)
      rcases List.mem_cons.mp h1 with rfl | h1t
      · rfl
      · have hle := (List.pairwise_cons.mp hsort).1 1 h1t; omega
    subst ha1
    have hpw_t : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hmin_eq : minSum (1 :: t) (k + 1) = 1 + minSum t k := by
      simp [minSum, List.take_succ_cons]
    have hmt : minSum t k ≤ maxSum t k := minSum_le_maxSum hpw_t (by omega)
    have hmax_eq : maxSum (1 :: t) k = maxSum t k := by
      unfold maxSum
      simp only [List.length_cons]
      rw [show t.length + 1 - k = (t.length - k) + 1 by omega, List.drop_succ_cons]
    rw [hmin_eq, hmax_eq]; omega

private lemma h3_3C_gc_point_branch_lt {Lb Lc : List ℕ} {w v d_lo d_hi d₂ target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd_lo1 : 1 ≤ d_lo) (hd_lo : d_lo ≤ d₂) (hd_hi : d₂ ≤ d_hi)
    (hhi_b : d_hi ≤ Lb.sum + (w - 1)) (hhi_c : d_hi ≤ Lc.sum + (v - 1))
    (hP : gcMinK Lb w d₂ + gcMinK Lc v d₂ ≤ target)
    (hmax : ∀ d', d₂ < d' → d' ≤ d_hi → ¬ (gcMinK Lb w d' + gcMinK Lc v d' ≤ target))
    (hleft_ok : gcMinK Lb w d_lo + gcMinK Lc v d_lo = target →
      d_lo < maxSum Lb (gcMinK Lb w d_lo) + (w - 1) ∨
      d_lo < maxSum Lc (gcMinK Lc v d_lo) + (v - 1) ∨
      (d_lo < d_hi ∧ gcMinK Lb w (d_lo + 1) + gcMinK Lc v (d_lo + 1) ≤ target))
    (hlt_bad : gcMinK Lb w d₂ + gcMinK Lc v d₂ = target ∧
      d₂ = maxSum Lb (gcMinK Lb w d₂) + (w - 1) ∧
      d₂ = maxSum Lc (gcMinK Lc v d₂) + (v - 1)) :
    ∃ d0, d_lo ≤ d0 ∧ d0 ≤ d_hi ∧
      gcMinK Lb w d0 + gcMinK Lc v d0 ≤ target ∧
      target ≤ gcMaxK Lb w d0 + gcMaxK Lc v d0 ∧
      (gcMinK Lb w d0 + gcMinK Lc v d0 = target →
        d0 < maxSum Lb (gcMinK Lb w d0) + (w - 1) ∨
        d0 < maxSum Lc (gcMinK Lc v d0) + (v - 1)) ∧
      (gcMaxK Lb w d0 + gcMaxK Lc v d0 = target →
        minSum Lb (gcMaxK Lb w d0) + 1 < d0 ∨
        minSum Lc (gcMaxK Lc v d0) + 1 < d0) := by
  by_cases hd_eq_lo : d₂ = d_lo
  · subst hd_eq_lo
    rcases hleft_ok hlt_bad.1 with h1 | h2 | ⟨hlt_d, hP1⟩
    · clear * - h1 hlt_bad; omega
    · clear * - h2 hlt_bad; omega
    · exact absurd hP1 (hmax (d₂ + 1) (by omega) (by clear * - hlt_d; omega))
  · have hd2_ge2 : 2 ≤ d₂ := by clear * - hd_lo hd_lo1 hd_eq_lo; omega
    have hbm_prev : gcMinK Lb w (d₂ - 1) ≤ gcMinK Lb w d₂ :=
      gcMinK_mono (by omega) (le_trans hd_hi hhi_b)
    have hcm_prev : gcMinK Lc v (d₂ - 1) ≤ gcMinK Lc v d₂ :=
      gcMinK_mono (by omega) (le_trans hd_hi hhi_c)
    have hbm_sp := gcMinK_spec (L := Lb) (w := w) (t := d₂) (le_trans hd_hi hhi_b)
    have hcm_sp := gcMinK_spec (L := Lc) (w := v) (t := d₂) (le_trans hd_hi hhi_c)
    have hmb_le := minSum_le_maxSum hsb hbm_sp.1
    have hmc_le := minSum_le_maxSum hsc hcm_sp.1
    have hkbM_prev : gcMinK Lb w d₂ ≤ gcMaxK Lb w (d₂ - 1) := by
      by_contra hgt
      have hsp := gcMaxK_spec (L := Lb) (w := w) (t := d₂ - 1)
        (by clear * - hw3; omega) (by clear * - hd2_ge2; omega)
        (by clear * - hd_hi hhi_b hw3; omega)
      have h2 := hsp.2.2 (gcMinK Lb w d₂) hbm_sp.1 (by clear * - hgt; omega)
      clear * - h2 hmb_le hlt_bad hw3; omega
    have hkcM_prev : gcMinK Lc v d₂ ≤ gcMaxK Lc v (d₂ - 1) := by
      by_contra hgt
      have hsp := gcMaxK_spec (L := Lc) (w := v) (t := d₂ - 1)
        (by clear * - hv3; omega) (by clear * - hd2_ge2; omega)
        (by clear * - hd_hi hhi_c hv3; omega)
      have h2 := hsp.2.2 (gcMinK Lc v d₂) hcm_sp.1 (by clear * - hgt; omega)
      clear * - h2 hmc_le hlt_bad hv3; omega
    refine ⟨d₂ - 1, by clear * - hd_lo hd_eq_lo; omega, by clear * - hd_hi; omega,
      by clear * - hbm_prev hcm_prev hP; omega,
      by clear * - hkbM_prev hkcM_prev hlt_bad; omega,
      fun heq_prev => ?_, fun heq_prev => ?_⟩
    · have hb_e : gcMinK Lb w (d₂ - 1) = gcMinK Lb w d₂ := by
        clear * - heq_prev hbm_prev hcm_prev hlt_bad; omega
      left; rw [hb_e]; clear * - hlt_bad hd2_ge2; omega
    · have hb_e : gcMaxK Lb w (d₂ - 1) = gcMinK Lb w d₂ := by
        clear * - heq_prev hkbM_prev hkcM_prev hlt_bad; omega
      have hc_e : gcMaxK Lc v (d₂ - 1) = gcMinK Lc v d₂ := by
        clear * - heq_prev hkbM_prev hkcM_prev hlt_bad; omega
      rw [hb_e, hc_e]
      by_cases hw4 : 4 ≤ w
      · left; clear * - hmb_le hlt_bad hw4; omega
      · right; clear * - hmc_le hlt_bad hw4 hwv7; omega

private lemma h3_3C_gc_point_branch_rt_false {Lb Lc : List ℕ} {w v d_lo d_hi d₂ target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hd_lo1 : 1 ≤ d_lo) (hd_lo : d_lo ≤ d₂) (hd_hi : d₂ ≤ d_hi)
    (hhi_b : d_hi ≤ Lb.sum + (w - 1)) (hhi_c : d_hi ≤ Lc.sum + (v - 1))
    (hmax : ∀ d', d₂ < d' → d' ≤ d_hi → ¬ (gcMinK Lb w d' + gcMinK Lc v d' ≤ target))
    (hright_ok : gcMaxK Lb w d_hi + gcMaxK Lc v d_hi = target →
      minSum Lb (gcMaxK Lb w d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc v d_hi) + 1 < d_hi ∨
      (d_lo < d_hi ∧ target ≤ gcMaxK Lb w (d_hi - 1) + gcMaxK Lc v (d_hi - 1)))
    (hrt_bad : gcMaxK Lb w d₂ + gcMaxK Lc v d₂ = target ∧
      minSum Lb (gcMaxK Lb w d₂) + 1 = d₂ ∧
      minSum Lc (gcMaxK Lc v d₂) + 1 = d₂) : False := by
  by_cases hd_eq_hi : d₂ = d_hi
  · subst hd_eq_hi
    rcases hright_ok hrt_bad.1 with h1 | h2 | ⟨hlt_d, hM_prev⟩
    · clear * - h1 hrt_bad; omega
    · clear * - h2 hrt_bad; omega
    · have hd2_ge2 : 2 ≤ d₂ := by clear * - hd_lo1 hlt_d; omega
      have hbM_p := gcMaxK_spec (L := Lb) (w := w) (t := d₂ - 1)
        (by clear * - hw3; omega) (by clear * - hd2_ge2; omega)
        (by clear * - hhi_b hw3; omega)
      have hbM_le := gcMaxK_mono (L := Lb) (w := w)
        (by clear * - hw3; omega) (by clear * - hd2_ge2; omega) (by omega : d₂ - 1 ≤ d₂)
        (by clear * - hhi_b hw3; omega)
      have hcM_le := gcMaxK_mono (L := Lc) (w := v)
        (by clear * - hv3; omega) (by clear * - hd2_ge2; omega) (by omega : d₂ - 1 ≤ d₂)
        (by clear * - hhi_c hv3; omega)
      have hb_e : gcMaxK Lb w (d₂ - 1) = gcMaxK Lb w d₂ := by
        clear * - hM_prev hbM_le hcM_le hrt_bad; omega
      rw [hb_e] at hbM_p; clear * - hbM_p hrt_bad hd2_ge2; omega
  · have hbM_sp := gcMaxK_spec (L := Lb) (w := w) (t := d₂)
      (by clear * - hw3; omega) (by clear * - hd_lo hd_lo1; omega)
      (by clear * - hd_hi hhi_b hw3; omega)
    have hcM_sp := gcMaxK_spec (L := Lc) (w := v) (t := d₂)
      (by clear * - hv3; omega) (by clear * - hd_lo hd_lo1; omega)
      (by clear * - hd_hi hhi_c hv3; omega)
    have hmb_le := minSum_le_maxSum hsb hbM_sp.1
    have hmc_le := minSum_le_maxSum hsc hcM_sp.1
    have hbm1 : gcMinK Lb w (d₂ + 1) ≤ gcMaxK Lb w d₂ := by
      by_contra hgt
      have hsp := gcMinK_spec (L := Lb) (w := w) (t := d₂ + 1)
        (by clear * - hd_hi hd_eq_hi hhi_b; omega)
      have h2 := hsp.2.2 (gcMaxK Lb w d₂) (by clear * - hgt; omega)
      clear * - h2 hmb_le hrt_bad hw3; omega
    have hcm1 : gcMinK Lc v (d₂ + 1) ≤ gcMaxK Lc v d₂ := by
      by_contra hgt
      have hsp := gcMinK_spec (L := Lc) (w := v) (t := d₂ + 1)
        (by clear * - hd_hi hd_eq_hi hhi_c; omega)
      have h2 := hsp.2.2 (gcMaxK Lc v d₂) (by clear * - hgt; omega)
      clear * - h2 hmc_le hrt_bad hv3; omega
    exact hmax (d₂ + 1) (by omega) (by clear * - hd_hi hd_eq_hi; omega)
      (by clear * - hbm1 hcm1 hrt_bad; omega)

private lemma h3_3C_gc_point_branch {Lb Lc : List ℕ} {w v d_lo d_hi d₂ target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : ∃ x ∈ Lb, x < w) (hnot_all_c : ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd_lo1 : 1 ≤ d_lo) (hd_lo : d_lo ≤ d₂) (hd_hi : d₂ ≤ d_hi)
    (hhi_b : d_hi ≤ Lb.sum + (w - 1)) (hhi_c : d_hi ≤ Lc.sum + (v - 1))
    (hP : gcMinK Lb w d₂ + gcMinK Lc v d₂ ≤ target)
    (hM_ge : target ≤ gcMaxK Lb w d₂ + gcMaxK Lc v d₂)
    (hmax : ∀ d', d₂ < d' → d' ≤ d_hi → ¬ (gcMinK Lb w d' + gcMinK Lc v d' ≤ target))
    (hleft_ok : gcMinK Lb w d_lo + gcMinK Lc v d_lo = target →
      d_lo < maxSum Lb (gcMinK Lb w d_lo) + (w - 1) ∨
      d_lo < maxSum Lc (gcMinK Lc v d_lo) + (v - 1) ∨
      (d_lo < d_hi ∧ gcMinK Lb w (d_lo + 1) + gcMinK Lc v (d_lo + 1) ≤ target))
    (hright_ok : gcMaxK Lb w d_hi + gcMaxK Lc v d_hi = target →
      minSum Lb (gcMaxK Lb w d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc v d_hi) + 1 < d_hi ∨
      (d_lo < d_hi ∧ target ≤ gcMaxK Lb w (d_hi - 1) + gcMaxK Lc v (d_hi - 1))) :
    ∃ (d₂ : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d_lo ≤ d₂ ∧ d₂ ≤ d_hi ∧
      (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
      b2.card + c2.card = target ∧
      w2 + b2.sum = d₂ ∧ v2 + c2.sum = d₂ ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := by
  have htry : ∀ d0, d_lo ≤ d0 → d0 ≤ d_hi →
      gcMinK Lb w d0 + gcMinK Lc v d0 ≤ target →
      target ≤ gcMaxK Lb w d0 + gcMaxK Lc v d0 →
      (gcMinK Lb w d0 + gcMinK Lc v d0 = target →
        d0 < maxSum Lb (gcMinK Lb w d0) + (w - 1) ∨
        d0 < maxSum Lc (gcMinK Lc v d0) + (v - 1)) →
      (gcMaxK Lb w d0 + gcMaxK Lc v d0 = target →
        minSum Lb (gcMaxK Lb w d0) + 1 < d0 ∨
        minSum Lc (gcMaxK Lc v d0) + 1 < d0) →
      ∃ (d₂ : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
        d_lo ≤ d₂ ∧ d₂ ≤ d_hi ∧
        (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
        b2.card + c2.card = target ∧
        w2 + b2.sum = d₂ ∧ v2 + c2.sum = d₂ ∧
        w1 + w2 = w ∧ v1 + v2 = v ∧
        1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
        3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2 := fun d0 h0l h0h h0m h0M hnlt hnrt => by
    rcases h2_gc_shift_point (sb := 0) (sc := 0) hsb hsc hbp hcp hble hcle
        (Or.inr hnot_all_b) (Or.inr hnot_all_c) hgb hgc
        hw3 hv3 (by clear * - hd_lo1 h0l; omega) (by clear * - hd_lo1 h0l; omega)
        (by clear * - h0h hhi_b; omega) (by clear * - h0h hhi_c; omega) h0m h0M hnlt hnrt with
      ⟨b1, b2, c1, c2, w1, w2, v1, v2, rest⟩
    exact ⟨d0, b1, b2, c1, c2, w1, w2, v1, v2, h0l, h0h, rest⟩
  by_cases hlt_bad : gcMinK Lb w d₂ + gcMinK Lc v d₂ = target ∧
      d₂ = maxSum Lb (gcMinK Lb w d₂) + (w - 1) ∧
      d₂ = maxSum Lc (gcMinK Lc v d₂) + (v - 1)
  · rcases h3_3C_gc_point_branch_lt hsb hsc hw3 hv3 hwv7 hd_lo1 hd_lo hd_hi hhi_b hhi_c
      hP hmax hleft_ok hlt_bad with ⟨d0, h1, h2, h3, h4, h5, h6⟩
    exact htry d0 h1 h2 h3 h4 h5 h6
  · by_cases hrt_bad : gcMaxK Lb w d₂ + gcMaxK Lc v d₂ = target ∧
        minSum Lb (gcMaxK Lb w d₂) + 1 = d₂ ∧
        minSum Lc (gcMaxK Lc v d₂) + 1 = d₂
    · exact False.elim (h3_3C_gc_point_branch_rt_false hsb hsc hw3 hv3 hd_lo1 hd_lo hd_hi hhi_b hhi_c
        hmax hright_ok hrt_bad)
    · exact htry d₂ hd_lo hd_hi hP hM_ge
        (fun heq => by
          have hb_sp := gcMinK_spec (L := Lb) (w := w) (t := d₂) (le_trans hd_hi hhi_b)
          have hc_sp := gcMinK_spec (L := Lc) (w := v) (t := d₂) (le_trans hd_hi hhi_c)
          by_contra h; push Not at h
          exact hlt_bad ⟨heq, by clear * - hb_sp h; omega, by clear * - hc_sp h; omega⟩)
        (fun heq => by
          have hb_sp := gcMaxK_spec (L := Lb) (w := w) (t := d₂)
            (by clear * - hw3; omega) (by clear * - hd_lo hd_lo1; omega)
            (by clear * - hd_hi hhi_b hw3; omega)
          have hc_sp := gcMaxK_spec (L := Lc) (w := v) (t := d₂)
            (by clear * - hv3; omega) (by clear * - hd_lo hd_lo1; omega)
            (by clear * - hd_hi hhi_c hv3; omega)
          by_contra h; push Not at h
          exact hrt_bad ⟨heq, by clear * - hb_sp h; omega, by clear * - hc_sp h; omega⟩)

private lemma h3_3C_gc_jump_branch {Lb Lc : List ℕ} {w v d_lo d_hi d₂ target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : ∃ x ∈ Lb, x < w) (hnot_all_c : ∃ y ∈ Lc, y < v)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hd_lo1 : 1 ≤ d_lo)
    (hd_lo : d_lo ≤ d₂) (hd_hi : d₂ ≤ d_hi)
    (hhi_b : d_hi ≤ Lb.sum + (w - 1)) (hhi_c : d_hi ≤ Lc.sum + (v - 1))
    (hhi : target ≤ gcMaxK Lb w d_hi + gcMaxK Lc v d_hi)
    (hM_ge : ¬ target ≤ gcMaxK Lb w d₂ + gcMaxK Lc v d₂)
    (hmax : ∀ d', d₂ < d' → d' ≤ d_hi → ¬ (gcMinK Lb w d' + gcMinK Lc v d' ≤ target)) :
    ∃ (d₂ kb kc : ℕ),
      d_lo ≤ d₂ ∧ d₂ < d_hi ∧ kb < Lb.length ∧ kc < Lc.length ∧
      1 ∉ Lb ∧ 1 ∉ Lc ∧
      kb + kc + 1 = target ∧
      maxSum Lb kb + (w - 1) = d₂ ∧ maxSum Lc kc + (v - 1) = d₂ := by
  have hd_lt : d₂ < d_hi := by
    by_contra hge; have heq : d₂ = d_hi := by clear * - hd_hi hge; omega
    rw [heq] at hM_ge; exact hM_ge hhi
  have hgt : target < gcMinK Lb w (d₂ + 1) + gcMinK Lc v (d₂ + 1) :=
    lt_of_not_ge (hmax (d₂ + 1) (by omega) (by clear * - hd_lt; omega))
  set kb := gcMaxK Lb w d₂
  set kc := gcMaxK Lc v d₂
  have hstepB : gcMinK Lb w (d₂ + 1) ≤ kb + 1 :=
    le_trans (gcMinK_step_le hbp (w := w) (t := d₂) (by clear * - hd_lt hhi_b; omega))
      (Nat.add_le_add_right (gcMinK_le_gcMaxK hsb hbp hble (by clear * - hw3; omega)
        (by clear * - hd_lo hd_lo1; omega) (le_trans hd_hi hhi_b) (Or.inr hnot_all_b)) 1)
  have hstepC : gcMinK Lc v (d₂ + 1) ≤ kc + 1 :=
    le_trans (gcMinK_step_le hcp (w := v) (t := d₂) (by clear * - hd_lt hhi_c; omega))
      (Nat.add_le_add_right (gcMinK_le_gcMaxK hsc hcp hcle (by clear * - hv3; omega)
        (by clear * - hd_lo hd_lo1; omega) (le_trans hd_hi hhi_c) (Or.inr hnot_all_c)) 1)
  have hkb1 : gcMinK Lb w (d₂ + 1) = kb + 1 := by clear * - hM_ge hgt hstepB hstepC; omega
  have hkc1 : gcMinK Lc v (d₂ + 1) = kc + 1 := by clear * - hM_ge hgt hstepB hstepC; omega
  have hsum_k : kb + kc + 1 = target := by clear * - hM_ge hgt hstepB hstepC; omega
  have hspB1 := gcMinK_spec (L := Lb) (w := w) (t := d₂ + 1) (by clear * - hd_lt hhi_b; omega)
  have hspC1 := gcMinK_spec (L := Lc) (w := v) (t := d₂ + 1) (by clear * - hd_lt hhi_c; omega)
  have hkb_lt : kb < Lb.length := by have h1 := hspB1.1; rw [hkb1] at h1; clear * - h1; omega
  have hkc_lt : kc < Lc.length := by have h1 := hspC1.1; rw [hkc1] at h1; clear * - h1; omega
  have hB_le : maxSum Lb kb + (w - 1) ≤ d₂ := by
    have h1 := hspB1.2.2 kb (by rw [hkb1]; omega); clear * - h1; omega
  have hC_le : maxSum Lc kc + (v - 1) ≤ d₂ := by
    have h1 := hspC1.2.2 kc (by rw [hkc1]; omega); clear * - h1; omega
  have hspBM := gcMaxK_spec (L := Lb) (w := w) (t := d₂)
    (by clear * - hw3; omega) (by clear * - hd_lo hd_lo1; omega) (by clear * - hd_hi hhi_b hw3; omega)
  have hspCM := gcMaxK_spec (L := Lc) (w := v) (t := d₂)
    (by clear * - hv3; omega) (by clear * - hd_lo hd_lo1; omega) (by clear * - hd_hi hhi_c hv3; omega)
  have hB_ge : d₂ ≤ minSum Lb (kb + 1) := by
    have h1 := hspBM.2.2 (kb + 1) (by clear * - hkb_lt; omega) (by omega); clear * - h1; omega
  have hC_ge : d₂ ≤ minSum Lc (kc + 1) := by
    have h1 := hspCM.2.2 (kc + 1) (by clear * - hkc_lt; omega) (by omega); clear * - h1; omega
  have hB_top := minSum_succ_le_maxSum_add_pred hsb hkb_lt hnot_all_b
  have hC_top := minSum_succ_le_maxSum_add_pred hsc hkc_lt hnot_all_c
  have h1notB : 1 ∉ Lb := fun h1 => by
    have h2 := h3_minSum_succ_le_maxSum_add_one hsb hbp h1 hkb_lt
    clear * - h2 hB_le hB_ge hw3; omega
  have h1notC : 1 ∉ Lc := fun h1 => by
    have h2 := h3_minSum_succ_le_maxSum_add_one hsc hcp h1 hkc_lt
    clear * - h2 hC_le hC_ge hv3; omega
  exact ⟨d₂, kb, kc, hd_lo, hd_lt, hkb_lt, hkc_lt, h1notB, h1notC, hsum_k,
    by clear * - hB_le hB_ge hB_top; omega, by clear * - hC_le hC_ge hC_top; omega⟩

/-- Step-free Golden Crossing theorem: requires NO `hstep` hypothesis! Returns EITHER an `avoid11`
    split on `[d_lo, d_hi]` OR an exact simultaneous jump `(d₂, kb, kc)` with `1 ∉ Lb ∧ 1 ∉ Lc`. -/
private lemma h3_3C_gc_or_jump {Lb Lc : List ℕ} {w v d_lo d_hi target : ℕ}
    (hsb : Lb.Pairwise (· ≤ ·)) (hsc : Lc.Pairwise (· ≤ ·))
    (hbp : ∀ x ∈ Lb, 1 ≤ x) (hcp : ∀ y ∈ Lc, 1 ≤ y)
    (hble : ∀ x ∈ Lb, x ≤ w) (hcle : ∀ y ∈ Lc, y ≤ v)
    (hnot_all_b : ∃ x ∈ Lb, x < w) (hnot_all_c : ∃ y ∈ Lc, y < v)
    (hgb : maxGapOk (w - 2) Lb) (hgc : maxGapOk (v - 2) Lc)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hd_le : d_lo ≤ d_hi) (hd_lo1 : 1 ≤ d_lo)
    (hhi_b : d_hi ≤ Lb.sum + (w - 1)) (hhi_c : d_hi ≤ Lc.sum + (v - 1))
    (hlo : gcMinK Lb w d_lo + gcMinK Lc v d_lo ≤ target)
    (hhi : target ≤ gcMaxK Lb w d_hi + gcMaxK Lc v d_hi)
    (hleft_ok : gcMinK Lb w d_lo + gcMinK Lc v d_lo = target →
      d_lo < maxSum Lb (gcMinK Lb w d_lo) + (w - 1) ∨
      d_lo < maxSum Lc (gcMinK Lc v d_lo) + (v - 1) ∨
      (d_lo < d_hi ∧ gcMinK Lb w (d_lo + 1) + gcMinK Lc v (d_lo + 1) ≤ target))
    (hright_ok : gcMaxK Lb w d_hi + gcMaxK Lc v d_hi = target →
      minSum Lb (gcMaxK Lb w d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc v d_hi) + 1 < d_hi ∨
      (d_lo < d_hi ∧ target ≤ gcMaxK Lb w (d_hi - 1) + gcMaxK Lc v (d_hi - 1))) :
    (∃ (d₂ : ℕ) (b1 b2 c1 c2 : Multiset ℕ) (w1 w2 v1 v2 : ℕ),
      d_lo ≤ d₂ ∧ d₂ ≤ d_hi ∧
      (Lb : Multiset ℕ) = b1 + b2 ∧ (Lc : Multiset ℕ) = c1 + c2 ∧
      b2.card + c2.card = target ∧
      w2 + b2.sum = d₂ ∧ v2 + c2.sum = d₂ ∧
      w1 + w2 = w ∧ v1 + v2 = v ∧
      1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      3 ≤ w1 + v1 ∧ 3 ≤ w2 + v2) ∨
    (∃ (d₂ kb kc : ℕ),
      d_lo ≤ d₂ ∧ d₂ < d_hi ∧ kb < Lb.length ∧ kc < Lc.length ∧
      1 ∉ Lb ∧ 1 ∉ Lc ∧
      kb + kc + 1 = target ∧
      maxSum Lb kb + (w - 1) = d₂ ∧ maxSum Lc kc + (v - 1) = d₂) := by
  let P : ℕ → Prop := fun d0 => gcMinK Lb w d0 + gcMinK Lc v d0 ≤ target
  rcases exists_max_below (P := P) hd_le hlo with ⟨d₂, hd_lo, hd_hi, hP, hmax⟩
  have hmax' : ∀ d', d₂ < d' → d' ≤ d_hi → ¬ (gcMinK Lb w d' + gcMinK Lc v d' ≤ target) := by
    intro d' hgt hle hPd'
    have hstep : d₂ + 1 ≤ d' := hgt
    have hmB : gcMinK Lb w (d₂ + 1) ≤ gcMinK Lb w d' := gcMinK_mono hstep (le_trans hle hhi_b)
    have hmC : gcMinK Lc v (d₂ + 1) ≤ gcMinK Lc v d' := gcMinK_mono hstep (le_trans hle hhi_c)
    exact hmax (lt_of_lt_of_le hgt hle) (by dsimp only [P]; clear * - hmB hmC hPd'; omega)
  by_cases hM_ge : target ≤ gcMaxK Lb w d₂ + gcMaxK Lc v d₂
  · exact Or.inl (h3_3C_gc_point_branch hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c
      hgb hgc hw3 hv3 hwv7 hd_lo1 hd_lo hd_hi hhi_b hhi_c hP hM_ge hmax' hleft_ok hright_ok)
  · exact Or.inr (h3_3C_gc_jump_branch hsb hsc hbp hcp hble hcle hnot_all_b hnot_all_c
      hw3 hv3 hd_lo1 hd_lo hd_hi hhi_b hhi_c hhi hM_ge hmax')

/-- Instant jump killer via `h3_M1_f3_driver` (`d₁ = 3, w₁ = 2, w₁' = 1, v₁ = 1, v₁' = 2`)
    for `2121` with `rB + rC = 1` (works symmetrically for `(rB = 1, rC = 0)` and `(rB = 0, rC = 1)`). -/
private lemma h3_3C_jump_to_M1_f3_2121
    {d f₀ f₂ sA hW pW hV pV rB rC d₂ kb kc : ℕ} {Lb Lc : List ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₂3 : 3 ≤ f₂) (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hW3 : 3 ≤ hW) (hpW3 : 3 ≤ pW) (hV3 : 3 ≤ hV) (hpV3 : 3 ≤ pV)
    (hwv7 : 7 ≤ hW + hV) (hpwv7 : 7 ≤ pW + pV)
    (hr1 : rB + rC = 1)
    (hb1 : ∀ x ∈ Lb, 1 ≤ x) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hcard : Lb.length + Lc.length = f₀ + f₂ - 7)
    (hbsum : Lb.sum + rB + hW + pW + 1 = d)
    (hcsum : Lc.sum + rC + hV + pV + 1 = d)
    (hd₂_lo : f₀ ≤ d₂) (hd₂_hi : d₂ + 3 + f₂ ≤ d)
    (hkb_lt : kb < Lb.length) (hkc_lt : kc < Lc.length)
    (hsum_k : kb + kc + 1 = f₀ - 3)
    (hB_eq : maxSum Lb kb + (hW - 1) = d₂)
    (hC_eq : maxSum Lc kc + (hV - 1) = d₂) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate rB 1 + {1}) ∧
      fullCycleType z = hV ::ₘ pV ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1 + {1}) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set mb := Lb.length - kb
  set mc := Lc.length - kc
  set B_hi : Multiset ℕ := Multiset.ofList (Lb.drop mb)
  set B_lo : Multiset ℕ := Multiset.ofList (Lb.take mb)
  set C_hi : Multiset ℕ := Multiset.ofList (Lc.drop mc)
  set C_lo : Multiset ℕ := Multiset.ofList (Lc.take mc)
  have hB_sp : (Lb : Multiset ℕ) = B_hi + B_lo := by
    have h1 : Lb.take mb ++ Lb.drop mb = Lb := List.take_append_drop mb Lb
    rw [← h1, ← Multiset.coe_add, add_comm]
  have hC_sp : (Lc : Multiset ℕ) = C_hi + C_lo := by
    have h1 : Lc.take mc ++ Lc.drop mc = Lc := List.take_append_drop mc Lc
    rw [← h1, ← Multiset.coe_add, add_comm]
  have hB_hi_card : B_hi.card = kb := by
    simp only [B_hi, Multiset.coe_card, List.length_drop, mb]; clear * - hkb_lt; omega
  have hB_lo_card : B_lo.card = Lb.length - kb := by
    simp only [B_lo, Multiset.coe_card, List.length_take, mb, Nat.min_eq_left (Nat.sub_le _ _)]
  have hC_hi_card : C_hi.card = kc := by
    simp only [C_hi, Multiset.coe_card, List.length_drop, mc]; clear * - hkc_lt; omega
  have hC_lo_card : C_lo.card = Lc.length - kc := by
    simp only [C_lo, Multiset.coe_card, List.length_take, mc, Nat.min_eq_left (Nat.sub_le _ _)]
  have hB_hi_sum : B_hi.sum = maxSum Lb kb := by simp only [B_hi, maxSum, Multiset.sum_coe, mb]
  have hC_hi_sum : C_hi.sum = maxSum Lc kc := by simp only [C_hi, maxSum, Multiset.sum_coe, mc]
  have hB_tot : B_hi.sum + B_lo.sum = Lb.sum := by
    have := congrArg Multiset.sum hB_sp; simpa [Multiset.sum_add] using this.symm
  have hC_tot : C_hi.sum + C_lo.sum = Lc.sum := by
    have := congrArg Multiset.sum hC_sp; simpa [Multiset.sum_add] using this.symm
  by_cases hrB1 : rB = 1
  · have hrC0 : rC = 0 := by clear * - hr1 hrB1; omega
    subst hrB1; subst hrC0
    have hres := h3_M1_f3_driver (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
      (W₁ := hW) (W₂ := pW) (V₁ := hV) (V₂ := pV)
      (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (d₀ := d₂) (d₁ := 3)
      (B₀' := B_hi + {1}) (B₂' := B_lo + {1}) (C₀' := C_hi) (C₂' := C_lo + {1})
      hf₀3 hf₂3 hd_eq (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by clear * - hW3; omega) (by clear * - hV3; omega) (by clear * - hpW3; omega) (by clear * - hpV3; omega)
      (by clear * - hwv7 hW3 hV3; omega) (by clear * - hpwv7 hpW3 hpV3; omega)
      (by intro x hx; rcases Multiset.mem_add.mp hx with h | h
          · exact hb1 x (Multiset.mem_coe.mp (by rw [hB_sp]; exact Multiset.mem_add.mpr (Or.inl h)))
          · rw [Multiset.mem_singleton.mp h])
      (by intro y hy
          exact hc1 y (Multiset.mem_coe.mp (by rw [hC_sp]; exact Multiset.mem_add.mpr (Or.inl hy))))
      (by intro x hx; rcases Multiset.mem_add.mp hx with h | h
          · exact hb1 x (Multiset.mem_coe.mp (by rw [hB_sp]; exact Multiset.mem_add.mpr (Or.inr h)))
          · rw [Multiset.mem_singleton.mp h]; decide)
      (by intro y hy; rcases Multiset.mem_add.mp hy with h | h
          · exact hc1 y (Multiset.mem_coe.mp (by rw [hC_sp]; exact Multiset.mem_add.mpr (Or.inr h)))
          · rw [Multiset.mem_singleton.mp h]; decide)
      hd₂_lo hd₂_hi
      (by simp only [Multiset.card_add, Multiset.card_singleton, hB_hi_card, hC_hi_card]
          clear * - hsum_k hf₀3; omega)
      (by simp only [Multiset.card_add, Multiset.card_singleton, hB_lo_card, hC_lo_card]
          clear * - hcard hkb_lt hkc_lt hsum_k hf₀3 hf₂3; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_singleton, hB_hi_sum]
          clear * - hB_eq hW3; omega)
      (by rw [hC_hi_sum, add_comm]; exact hC_eq)
      (by simp only [Multiset.sum_add, Multiset.sum_singleton]
          clear * - hB_tot hB_hi_sum hB_eq hbsum hW3 hpW3 hd₂_hi; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_singleton]
          clear * - hC_tot hC_hi_sum hC_eq hcsum hV3 hpV3 hd₂_hi; omega)
      (Or.inl (by simp))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy]; congr 1; congr 1; rw [hB_sp]; simp only [Multiset.replicate_one]; ac_rfl
    · rw [hfz]; congr 1; congr 1; rw [hC_sp]; simp only [Multiset.replicate_zero, add_zero]; ac_rfl
  · have hrB0 : rB = 0 := by clear * - hr1 hrB1; omega
    have hrC1 : rC = 1 := by clear * - hr1 hrB0; omega
    subst hrB0; subst hrC1
    have hres := h3_M1_f3_driver (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
      (W₁ := hW) (W₂ := pW) (V₁ := hV) (V₂ := pV)
      (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (d₀ := d₂) (d₁ := 3)
      (B₀' := B_hi) (B₂' := B_lo + {1}) (C₀' := C_hi + {1}) (C₂' := C_lo + {1})
      hf₀3 hf₂3 hd_eq (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by clear * - hW3; omega) (by clear * - hV3; omega) (by clear * - hpW3; omega) (by clear * - hpV3; omega)
      (by clear * - hwv7 hW3 hV3; omega) (by clear * - hpwv7 hpW3 hpV3; omega)
      (by intro x hx
          exact hb1 x (Multiset.mem_coe.mp (by rw [hB_sp]; exact Multiset.mem_add.mpr (Or.inl hx))))
      (by intro y hy; rcases Multiset.mem_add.mp hy with h | h
          · exact hc1 y (Multiset.mem_coe.mp (by rw [hC_sp]; exact Multiset.mem_add.mpr (Or.inl h)))
          · rw [Multiset.mem_singleton.mp h])
      (by intro x hx; rcases Multiset.mem_add.mp hx with h | h
          · exact hb1 x (Multiset.mem_coe.mp (by rw [hB_sp]; exact Multiset.mem_add.mpr (Or.inr h)))
          · rw [Multiset.mem_singleton.mp h]; decide)
      (by intro y hy; rcases Multiset.mem_add.mp hy with h | h
          · exact hc1 y (Multiset.mem_coe.mp (by rw [hC_sp]; exact Multiset.mem_add.mpr (Or.inr h)))
          · rw [Multiset.mem_singleton.mp h]; decide)
      hd₂_lo hd₂_hi
      (by simp only [Multiset.card_add, Multiset.card_singleton, hB_hi_card, hC_hi_card]
          clear * - hsum_k hf₀3; omega)
      (by simp only [Multiset.card_add, Multiset.card_singleton, hB_lo_card, hC_lo_card]
          clear * - hcard hkb_lt hkc_lt hsum_k hf₀3 hf₂3; omega)
      (by rw [hB_hi_sum, add_comm]; exact hB_eq)
      (by simp only [Multiset.sum_add, Multiset.sum_singleton, hC_hi_sum]
          clear * - hC_eq hV3; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_singleton]
          clear * - hB_tot hB_hi_sum hB_eq hbsum hW3 hpW3 hd₂_hi; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_singleton]
          clear * - hC_tot hC_hi_sum hC_eq hcsum hV3 hpV3 hd₂_hi; omega)
      (Or.inl (by simp))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy]; congr 1; congr 1; rw [hB_sp]; simp only [Multiset.replicate_zero, add_zero]; ac_rfl
    · rw [hfz]; congr 1; congr 1; rw [hC_sp]; simp only [Multiset.replicate_one]; ac_rfl

/-- Helper: from `1 ≤ k → k * (W - 1) < t` and `m ≤ W - 1` and `t ≤ (c + 1) * m`, deduce `k ≤ c`. -/
private lemma h3_le_of_mul_lt {k W t m c : ℕ}
    (h1 : 1 ≤ k → k * (W - 1) < t) (hW : m ≤ W - 1) (ht : t ≤ (c + 1) * m) : k ≤ c := by
  by_contra hgt
  have hk1 : 1 ≤ k := by omega
  have hlt := h1 hk1
  have hm1 : (c + 1) * m ≤ k * (W - 1) := Nat.mul_le_mul (by omega) hW
  omega

/-- Helper: algebraic bound for `hhi(q)` in the unclamped case (both sides in non-`1`s). -/
private lemma h3_3C_hhi_q_non1_arith {p r hW hV tB tC kb' kc' : ℕ}
    (hp7 : 7 ≤ p) (hr1 : r ≤ 1)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (htB_le : tB ≤ p - 1) (htC_le : tC ≤ p - 1) (ht_sum : tB + tC ≤ 2 * p - 3 - r)
    (hkb : 1 ≤ kb' → kb' * (hW - 1) < tB)
    (hkc : 1 ≤ kc' → kc' * (hV - 1) < tC) :
    kb' + kc' ≤ p - 3 - r ∧
    (kb' + kc' = p - 3 - r →
      (1 ≤ kb' ∧ tB < kb' * (hW - 1) + (hW - 1)) ∨
      (1 ≤ kc' ∧ tC < kc' * (hV - 1) + (hV - 1)) ∨
      (kb' = 0 ∧ tB < hW - 1) ∨ (kc' = 0 ∧ tC < hV - 1)) := by
  by_cases hW4 : 4 ≤ hW
  · have hkb' : 1 ≤ kb' → 3 * kb' < tB := fun h =>
      lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kb' (by clear * - hW4; omega : 3 ≤ hW - 1)) (hkb h)
    have hkc' : 1 ≤ kc' → 2 * kc' < tC := fun h =>
      lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kc' (by clear * - hV3; omega : 2 ≤ hV - 1)) (hkc h)
    by_cases hb0 : kb' = 0
    · subst hb0
      by_cases hc0 : kc' = 0
      · subst hc0; exact ⟨by clear * - hp7 hr1; omega, fun h => by clear * - h hp7 hr1; omega⟩
      · have h1 := hkc' (by clear * - hc0; omega)
        exact ⟨by clear * - h1 htC_le hp7 hr1; omega, fun heq => by clear * - h1 htC_le heq hp7 hr1; omega⟩
    · by_cases hc0 : kc' = 0
      · subst hc0
        have h1 := hkb' (by clear * - hb0; omega)
        exact ⟨by clear * - h1 htB_le hp7 hr1; omega, fun heq => by clear * - h1 htB_le heq hp7 hr1; omega⟩
      · have h1 := hkb' (by clear * - hb0; omega); have h2 := hkc' (by clear * - hc0; omega)
        refine ⟨by clear * - h1 h2 ht_sum hp7 hr1 hb0 hc0; omega, fun heq => ?_⟩
        left; refine ⟨by clear * - hb0; omega, ?_⟩
        have h3 : tB < 3 * kb' + 3 := by clear * - h1 h2 ht_sum heq hp7 hr1 hb0; omega
        have h4 : 3 * kb' ≤ kb' * (hW - 1) := by simpa [mul_comm] using Nat.mul_le_mul_left kb' (by clear * - hW4; omega : 3 ≤ hW - 1)
        clear * - h3 h4 hW4; omega
  · have hV4 : 4 ≤ hV := by clear * - hwv7 hW4; omega
    have hkb' : 1 ≤ kb' → 2 * kb' < tB := fun h =>
      lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kb' (by clear * - hW3; omega : 2 ≤ hW - 1)) (hkb h)
    have hkc' : 1 ≤ kc' → 3 * kc' < tC := fun h =>
      lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kc' (by clear * - hV4; omega : 3 ≤ hV - 1)) (hkc h)
    by_cases hb0 : kb' = 0
    · subst hb0
      by_cases hc0 : kc' = 0
      · subst hc0; exact ⟨by clear * - hp7 hr1; omega, fun h => by clear * - h hp7 hr1; omega⟩
      · have h1 := hkc' (by clear * - hc0; omega)
        exact ⟨by clear * - h1 htC_le hp7 hr1; omega, fun heq => by clear * - h1 htC_le heq hp7 hr1; omega⟩
    · by_cases hc0 : kc' = 0
      · subst hc0
        have h1 := hkb' (by clear * - hb0; omega)
        exact ⟨by clear * - h1 htB_le hp7 hr1; omega, fun heq => by clear * - h1 htB_le heq hp7 hr1; omega⟩
      · have h1 := hkb' (by clear * - hb0; omega); have h2 := hkc' (by clear * - hc0; omega)
        refine ⟨by clear * - h1 h2 ht_sum hp7 hr1 hb0 hc0; omega, fun heq => ?_⟩
        right; left; refine ⟨by clear * - hc0; omega, ?_⟩
        have h3 : tC < 3 * kc' + 3 := by clear * - h1 h2 ht_sum heq hp7 hr1 hc0; omega
        have h4 : 3 * kc' ≤ kc' * (hV - 1) := by simpa [mul_comm] using Nat.mul_le_mul_left kc' (by clear * - hV4; omega : 3 ≤ hV - 1)
        clear * - h3 h4 hV4; omega

/-- When `b1 + a1 < gcMinK`, `gcMinK + L ≤ t + 1` where `L = b1*(W-2) + a1*(W-1) + W`. -/
private lemma sp1List_gcMinK_gt_non1_bound {n1 b1 a1 W t : ℕ}
    (hW3 : 3 ≤ W) (ht : t ≤ (sp1List n1 b1 a1 W).sum + (W - 1))
    (hgt : b1 + a1 < gcMinK (sp1List n1 b1 a1 W) W t) :
    gcMinK (sp1List n1 b1 a1 W) W t + (b1 * (W - 2) + a1 * (W - 1) + W) ≤ t + 1 := by
  set L := sp1List n1 b1 a1 W
  set k := gcMinK L W t
  have hsp := gcMinK_spec (L := L) (w := W) (t := t) ht
  have hlt := hsp.2.2 (k - 1) (by omega)
  have hlen : L.length = n1 + b1 + a1 := sp1List_length n1 b1 a1 W
  have hms := sp1List_maxSum_gt_non1 (n1 := n1) (b1 := b1) (a1 := a1) (W := W) (k := k - 1)
    (by omega) (by have := hsp.1; omega)
  have hmul_b : b1 * (W - 1) = b1 * (W - 2) + b1 := by
    nth_rw 1 [show W - 1 = (W - 2) + 1 by omega]; rw [mul_add, mul_one]
  have hmul_a : a1 * W = a1 * (W - 1) + a1 := by
    nth_rw 1 [show W = (W - 1) + 1 by omega]; rw [mul_add, mul_one]
  rw [hms] at hlt
  clear * - hlt hmul_b hmul_a hgt hW3; omega

/-- When `1 ≤ gcMinK ≤ b1 + a1`, `gcMinK * (W - 1) < t`. -/
private lemma sp1List_gcMinK_le_non1_bound {n1 b1 a1 W t : ℕ}
    (hW3 : 3 ≤ W) (ht : t ≤ (sp1List n1 b1 a1 W).sum + (W - 1))
    (hpos : 1 ≤ gcMinK (sp1List n1 b1 a1 W) W t)
    (hle : gcMinK (sp1List n1 b1 a1 W) W t ≤ b1 + a1) :
    gcMinK (sp1List n1 b1 a1 W) W t * (W - 1) < t := by
  set L := sp1List n1 b1 a1 W
  set k := gcMinK L W t
  have hsp := gcMinK_spec (L := L) (w := W) (t := t) ht
  have hlt := hsp.2.2 (k - 1) (by omega)
  have hge : (k - 1) * (W - 1) ≤ maxSum L (k - 1) :=
    sp1List_maxSum_ge_non1 (n1 := n1) (b1 := b1) (a1 := a1) (W := W) (k := k - 1) hW3 (by omega)
  have hmul : (k - 1) * (W - 1) + (W - 1) = k * (W - 1) := by
    rw [← add_one_mul, Nat.sub_add_cancel hpos]
  clear * - hlt hge hmul; omega

private lemma h3_3C_gc_hhi_q_clamped
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 d_hi : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV)
    (hdw_le : dw ≤ hW - 1) (hdv1 : 1 ≤ dv) (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnotB : 1 ≤ n1B ∨ 1 ≤ b1)
    (hd_hi_ge : q ≤ d_hi)
    (hclB : d_hi = (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hd_hi_C : d_hi ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1)) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    q - 3 ≤ gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi ∧
    minSum Lb (gcMaxK Lb hW d_hi) + 1 < d_hi := by
  intro Lb Lc
  change d_hi = Lb.sum + (hW - 1) at hclB
  change d_hi ≤ Lc.sum + (hV - 1) at hd_hi_C
  have hLb_len : Lb.length = n1B + b1 + a1 := sp1List_length n1B b1 a1 hW
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hLb_sum : Lb.sum = n1B + b1 * (hW - 1) + a1 * hW := sp1List_sum n1B b1 a1 hW
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  have hLb_pos : 1 ≤ Lb.sum := by
    rw [hLb_sum]; rcases hnotB with h | h
    · omega
    · have : 1 * (hW - 1) ≤ b1 * (hW - 1) := Nat.mul_le_mul_right _ h; omega
  have hLb_len1 : 1 ≤ Lb.length := by rw [hLb_len]; rcases hnotB with h | h <;> omega
  have htB_eq : Lb.sum + hW - d_hi = 1 := by clear * - hclB hW3; omega
  have hkb0 : gcMinK Lb hW (Lb.sum + hW - d_hi) = 0 := by
    rw [htB_eq]
    have hsp := gcMinK_spec (L := Lb) (w := hW) (t := 1) (by clear * - hW3; omega)
    by_contra hne
    have h0 := hsp.2.2 0 (by clear * - hne; omega)
    simp [maxSum] at h0; clear * - h0 hW3; omega
  set tC := Lc.sum + hV - d_hi
  have htC_hi : tC ≤ Lc.sum + (hV - 1) := by clear * - hd_hi_ge hq4 hV3; omega
  have hkc'_le : gcMinK Lc hV tC ≤ Lc.length := (gcMinK_spec (L := Lc) (w := hV) (t := tC) htC_hi).1
  have htC_le_dhi : tC ≤ d_hi := by
    clear * - hclB hbsum hcsum hLb_sum hLc_sum hdw_le hdv1 hr_le hLb_pos hW3 hV3; omega
  have h2tC : 2 * tC ≤ Lc.sum + hV := by clear * - htC_le_dhi hd_hi_C hV3; omega
  have hcheb := gcMinK_mul_le (sp1List_pairwise hV3) (sp1List_le hV3) (by clear * - hV3; omega) htC_hi
  have h2kc : 2 * gcMinK Lc hV tC ≤ Lc.length + 1 := by
    have hpos : 0 < Lc.sum + hV := by clear * - hV3; omega
    have hmul : 2 * gcMinK Lc hV tC * (Lc.sum + hV) ≤ (Lc.length + 1) * (Lc.sum + hV) := by
      nlinarith only [hcheb, h2tC]
    exact Nat.le_of_mul_le_mul_right hmul hpos
  have hkc_bd : gcMinK Lc hV tC ≤ p - 3 - (rB + rC) := by
    clear * - h2kc hcard hLb_len hLc_len hLb_len1 hqp hr_le hp7 hq4; omega
  have hmaxB : gcMaxK Lb hW d_hi = Lb.length := by
    unfold gcMaxK; rw [hkb0, Nat.sub_zero]
  have hmaxC : gcMaxK Lc hV d_hi = Lc.length - gcMinK Lc hV tC := rfl
  refine ⟨?_, ?_⟩
  · rw [hmaxB, hmaxC]; clear * - hkc_bd hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega
  · rw [hmaxB]
    have hms : minSum Lb Lb.length = Lb.sum := by simp [minSum]
    rw [hms, hclB]; clear * - hW3; omega

private lemma h3_3C_gc_hhi_q_unclamped
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdv1 : 1 ≤ dv) (hdwv3 : 3 ≤ dw + dv) (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hdhi_B : q + remS ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hdhi_C : q + remS ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1)) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    let d_hi := q + remS
    q - 3 ≤ gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi ∧
    (gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi = q - 3 →
      minSum Lb (gcMaxK Lb hW d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc hV d_hi) + 1 < d_hi) := by
  intro Lb Lc d_hi
  change d_hi ≤ Lb.sum + (hW - 1) at hdhi_B
  change d_hi ≤ Lc.sum + (hV - 1) at hdhi_C
  have hLb_len : Lb.length = n1B + b1 + a1 := sp1List_length n1B b1 a1 hW
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hLb_sum : Lb.sum = n1B + b1 * (hW - 1) + a1 * hW := sp1List_sum n1B b1 a1 hW
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  have htB_eq : Lb.sum + hW - d_hi = p - dw - rB := by
    clear * - hbsum hLb_sum hdhi_B hW3; omega
  have htC_eq : Lc.sum + hV - d_hi = p - dv - rC := by
    clear * - hcsum hLc_sum hdhi_C hV3; omega
  have htB_lo : 1 ≤ Lb.sum + hW - d_hi := by clear * - hdhi_B hW3; omega
  have htC_lo : 1 ≤ Lc.sum + hV - d_hi := by clear * - hdhi_C hV3; omega
  have htB_hi : Lb.sum + hW - d_hi ≤ Lb.sum + (hW - 1) := by clear * - hq4 hW3; omega
  have htC_hi : Lc.sum + hV - d_hi ≤ Lc.sum + (hV - 1) := by clear * - hq4 hV3; omega
  set kb' := gcMinK Lb hW (Lb.sum + hW - d_hi)
  set kc' := gcMinK Lc hV (Lc.sum + hV - d_hi)
  have hkb'_le : kb' ≤ Lb.length := (gcMinK_spec (L := Lb) (w := hW) (t := Lb.sum + hW - d_hi) htB_hi).1
  have hkc'_le : kc' ≤ Lc.length := (gcMinK_spec (L := Lc) (w := hV) (t := Lc.sum + hV - d_hi) htC_hi).1
  have hmaxB : gcMaxK Lb hW d_hi = Lb.length - kb' := rfl
  have hmaxC : gcMaxK Lc hV d_hi = Lc.length - kc' := rfl
  by_cases hgtB : b1 + a1 < kb'
  · have hbd : kb' + (b1 * (hW - 2) + a1 * (hW - 1) + hW) ≤ Lb.sum + hW - d_hi + 1 :=
      sp1List_gcMinK_gt_non1_bound hW3 htB_hi hgtB
    rw [htB_eq] at hbd
    have hmul_b : b1 * (hW - 1) = b1 * (hW - 2) + b1 := by
      nth_rw 1 [show hW - 1 = (hW - 2) + 1 by omega]; rw [mul_add, mul_one]
    have hmul_a : a1 * hW = a1 * (hW - 1) + a1 := by
      nth_rw 1 [show hW = (hW - 1) + 1 by omega]; rw [mul_add, mul_one]
    have hstrict : kb' + kc' < p - 3 - (rB + rC) := by
      clear * - hbd hkc'_le hLc_len hcard hbsum hmul_b hmul_a hp7 hq4 hr_le hdw1 htB_lo htB_eq; omega
    refine ⟨by rw [hmaxB, hmaxC]; clear * - hstrict hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega,
      fun heq => by rw [hmaxB, hmaxC] at heq; clear * - heq hstrict hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega⟩
  by_cases hgtC : b2 + a2 < kc'
  · have hbd : kc' + (b2 * (hV - 2) + a2 * (hV - 1) + hV) ≤ Lc.sum + hV - d_hi + 1 :=
      sp1List_gcMinK_gt_non1_bound hV3 htC_hi hgtC
    rw [htC_eq] at hbd
    have hmul_b : b2 * (hV - 1) = b2 * (hV - 2) + b2 := by
      nth_rw 1 [show hV - 1 = (hV - 2) + 1 by omega]; rw [mul_add, mul_one]
    have hmul_a : a2 * hV = a2 * (hV - 1) + a2 := by
      nth_rw 1 [show hV = (hV - 1) + 1 by omega]; rw [mul_add, mul_one]
    have hstrict : kb' + kc' < p - 3 - (rB + rC) := by
      clear * - hbd hkb'_le hLb_len hcard hcsum hmul_b hmul_a hp7 hq4 hr_le hdv1 htC_lo htC_eq; omega
    refine ⟨by rw [hmaxB, hmaxC]; clear * - hstrict hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega,
      fun heq => by rw [hmaxB, hmaxC] at heq; clear * - heq hstrict hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega⟩
  have hleB : kb' ≤ b1 + a1 := by clear * - hgtB; omega
  have hleC : kc' ≤ b2 + a2 := by clear * - hgtC; omega
  have hkb_bd : 1 ≤ kb' → kb' * (hW - 1) < Lb.sum + hW - d_hi := fun h =>
    sp1List_gcMinK_le_non1_bound hW3 htB_hi h hleB
  have hkc_bd : 1 ≤ kc' → kc' * (hV - 1) < Lc.sum + hV - d_hi := fun h =>
    sp1List_gcMinK_le_non1_bound hV3 htC_hi h hleC
  have har := h3_3C_hhi_q_non1_arith (r := rB + rC) hp7 hr_le hW3 hV3 hwv7
    (by clear * - htB_eq hdw1; omega) (by clear * - htC_eq hdv1; omega)
    (by clear * - htB_eq htC_eq hdwv3 hp7 hdw1 hdv1 hr_le htB_lo htC_lo; omega)
    hkb_bd hkc_bd
  refine ⟨by rw [hmaxB, hmaxC]; clear * - har hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega, fun heq => ?_⟩
  rw [hmaxB, hmaxC] at heq ⊢
  have heq' : kb' + kc' = p - 3 - (rB + rC) := by
    clear * - heq hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega
  have hcb := minSum_add_maxSum_compl Lb (k := Lb.length - kb') (by omega)
  have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - kc') (by omega)
  rw [show Lb.length - (Lb.length - kb') = kb' by clear * - hkb'_le; omega] at hcb
  rw [show Lc.length - (Lc.length - kc') = kc' by clear * - hkc'_le; omega] at hcc
  rcases har.2 heq' with ⟨_, hlt⟩ | ⟨_, hlt⟩ | ⟨h0, hlt⟩ | ⟨h0, hlt⟩
  · left
    have hge : kb' * (hW - 1) ≤ maxSum Lb kb' :=
      sp1List_maxSum_ge_non1 (n1 := n1B) (b1 := b1) (a1 := a1) (W := hW) (k := kb') hW3 hleB
    clear * - hge hlt hcb htB_lo hq4 hW3; omega
  · right
    have hge : kc' * (hV - 1) ≤ maxSum Lc kc' :=
      sp1List_maxSum_ge_non1 (n1 := n1C) (b1 := b2) (a1 := a2) (W := hV) (k := kc') hV3 hleC
    clear * - hge hlt hcc htC_lo hq4 hV3; omega
  · left; rw [h0] at hcb ⊢; simp [maxSum] at hcb ⊢; clear * - hlt hcb htB_lo hq4 hW3; omega
  · right; rw [h0] at hcc ⊢; simp [maxSum] at hcc ⊢; clear * - hlt hcc htC_lo hq4 hV3; omega

/-- Universal `hhi(q)` and `hright_ok(q)` for ANY `M₂` gadget on spread-1 lists (`p ≥ 7`). -/
private lemma h3_3C_gc_hhi_q
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdw_le : dw ≤ hW - 1)
    (hdv1 : 1 ≤ dv) (hdv_le : dv ≤ hV - 1)
    (hdwv3 : 3 ≤ dw + dv) (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnotB : 1 ≤ n1B ∨ 1 ≤ b1) (hnotC : 1 ≤ n1C ∨ 1 ≤ b2) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    let d_hi := min (q + remS) (min (Lb.sum + (hW - 1)) (Lc.sum + (hV - 1)))
    q ≤ d_hi ∧
    q - 3 ≤ gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi ∧
    (gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi = q - 3 →
      minSum Lb (gcMaxK Lb hW d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc hV d_hi) + 1 < d_hi ∨
      (q < d_hi ∧ q - 3 ≤ gcMaxK Lb hW (d_hi - 1) + gcMaxK Lc hV (d_hi - 1))) := by
  intro Lb Lc d_hi
  have hLb_sum : Lb.sum = n1B + b1 * (hW - 1) + a1 * hW := sp1List_sum n1B b1 a1 hW
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  have hLb_pos : 1 ≤ Lb.sum := by
    rw [hLb_sum]; rcases hnotB with h | h
    · omega
    · have : 1 * (hW - 1) ≤ b1 * (hW - 1) := Nat.mul_le_mul_right _ h; omega
  have hLc_pos : 1 ≤ Lc.sum := by
    rw [hLc_sum]; rcases hnotC with h | h
    · omega
    · have : 1 * (hV - 1) ≤ b2 * (hV - 1) := Nat.mul_le_mul_right _ h; omega
  have hd_hi_ge_q : q ≤ d_hi := by
    simp only [d_hi, le_min_iff]
    refine ⟨by omega, ?_, ?_⟩
    · by_cases hqW : q ≤ hW
      · clear * - hqW hLb_pos hW3; omega
      · clear * - hqW hqp hdw_le hr_le hbsum hLb_sum; omega
    · by_cases hqV : q ≤ hV
      · clear * - hqV hLc_pos hV3; omega
      · clear * - hqV hqp hdv_le hr_le hcsum hLc_sum; omega
  have hd_hi_1 : d_hi ≤ q + remS := min_le_left _ _
  have hd_hi_2 : d_hi ≤ Lb.sum + (hW - 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd_hi_3 : d_hi ≤ Lc.sum + (hV - 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨hd_hi_ge_q, ?_⟩
  by_cases hclB : d_hi = Lb.sum + (hW - 1)
  · have hres := h3_3C_gc_hhi_q_clamped hp7 hq4 hqp hW3 hV3 hdw_le hdv1 hr_le hcard hbsum hcsum
      hnotB hd_hi_ge_q hclB hd_hi_3
    exact ⟨hres.1, fun _ => Or.inl hres.2⟩
  by_cases hclC : d_hi = Lc.sum + (hV - 1)
  · have hres := h3_3C_gc_hhi_q_clamped hp7 hq4 hqp hV3 hW3 hdv_le hdw1 (by clear * - hr_le; omega)
      (by clear * - hcard; omega) hcsum hbsum hnotC hd_hi_ge_q hclC hd_hi_2
    have hres' : q - 3 ≤ gcMaxK Lc hV d_hi + gcMaxK Lb hW d_hi ∧
        minSum Lc (gcMaxK Lc hV d_hi) + 1 < d_hi := hres
    exact ⟨by clear * - hres'; omega, fun _ => Or.inr (Or.inl hres'.2)⟩
  have hdhi_eq : d_hi = q + remS := by
    have h1 : d_hi = q + remS ∨ d_hi = Lb.sum + (hW - 1) ∨ d_hi = Lc.sum + (hV - 1) := by
      simp only [d_hi]
      rcases min_choice (q + remS) (min (Lb.sum + (hW - 1)) (Lc.sum + (hV - 1))) with h | h
      · exact Or.inl h
      · rcases min_choice (Lb.sum + (hW - 1)) (Lc.sum + (hV - 1)) with h2 | h2
        · exact Or.inr (Or.inl (h.trans h2))
        · exact Or.inr (Or.inr (h.trans h2))
    rcases h1 with h | h | h
    · exact h
    · exact absurd h hclB
    · exact absurd h hclC
  rw [hdhi_eq] at hd_hi_2 hd_hi_3 ⊢
  have hres := h3_3C_gc_hhi_q_unclamped hp7 hq4 hW3 hV3 hwv7 hdw1 hdv1 hdwv3 hr_le
    hcard hbsum hcsum hd_hi_2 hd_hi_3
  exact ⟨hres.1, fun heq => by rcases hres.2 heq with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩

private lemma h3_3C_hlo_q_run1_not_tight
    {q hW hV dw n1C b2 a2 b1 a1 LB kb kc : ℕ}
    (_hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw_le : dw ≤ hW - 1) (hnon1_B : 1 ≤ b1 + a1)
    (hLB_def : LB = b1 * (hW - 2) + a1 * (hW - 1) + hW)
    (hgap : dw + 3 ≤ LB)
    (hgtB : b1 + a1 < kb)
    (hkb_bd : kb + LB ≤ q + 1) (hkc_bd : kc ≤ LB - 4) (heq : kb + kc = q - 3)
    (hkc1 : 1 ≤ kc) (hkc_le : kc ≤ b2 + a2)
    (hLc_len_le : (sp1List n1C b2 a2 hV).length + 6 ≤ LB + dw)
    (h2q : 2 * (q - hV) ≤ (sp1List n1C b2 a2 hV).sum)
    (hmaxC_eq : maxSum (sp1List n1C b2 a2 hV) kc + (hV - 1) = q) :
    False := by
  set Lc := sp1List n1C b2 a2 hV
  change Lc.length + 6 ≤ LB + dw at hLc_len_le
  change 2 * (q - hV) ≤ Lc.sum at h2q
  change maxSum Lc kc + (hV - 1) = q at hmaxC_eq
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hkc_eq : kc = LB - 4 := by clear * - hkb_bd hkc_bd heq hkc1; omega
  have hcheb : kc * Lc.sum ≤ Lc.length * maxSum Lc kc :=
    sorted_chebyshev_maxSum (sp1List_pairwise (n1 := n1C) (b1 := b2) (a1 := a2) hV3)
      (k := kc) (by rw [sp1List_length]; clear * - hkc_le; omega)
  have hge_non1 : kc * (hV - 1) ≤ maxSum Lc kc :=
    sp1List_maxSum_ge_non1 (n1 := n1C) (b1 := b2) (a1 := a2) (W := hV) hV3 hkc_le
  have hq_ge_hV : hV ≤ q := by
    have : 1 * (hV - 1) ≤ kc * (hV - 1) := Nat.mul_le_mul_right _ hkc1
    clear * - this hge_non1 hmaxC_eq hV3; omega
  have hlen_bd : Lc.length ≤ 2 * kc - 1 := by clear * - hLc_len_le hgap hkc_eq; omega
  have hmul_cheb : kc * (2 * (q - hV)) ≤ (2 * kc - 1) * (q - (hV - 1)) := by
    have h1 : kc * (2 * (q - hV)) ≤ kc * Lc.sum := Nat.mul_le_mul_left kc h2q
    have h2 : Lc.length * maxSum Lc kc ≤ (2 * kc - 1) * (q - (hV - 1)) :=
      Nat.mul_le_mul hlen_bd (by clear * - hmaxC_eq; omega)
    exact le_trans (le_trans h1 hcheb) h2
  have hq_ub : q ≤ 2 * kc + hV - 1 := by
    have h1 : 2 * kc * (q - hV) ≤ (2 * kc - 1) * (q - hV + 1) := by
      have hsub : q - (hV - 1) = q - hV + 1 := by clear * - hq_ge_hV hV3; omega
      rw [hsub] at hmul_cheb; linarith
    have h2k1 : 1 ≤ 2 * kc := by clear * - hkc1; omega
    zify [hq_ge_hV, h2k1] at h1
    have h1' : (q : ℤ) ≤ 2 * (kc : ℤ) + (hV : ℤ) - 1 := by nlinarith only [h1, hkc1]
    omega
  have hq_lb : (kc + 1) * (hV - 1) ≤ q := by
    have : (kc + 1) * (hV - 1) = kc * (hV - 1) + (hV - 1) := by ring
    clear * - this hge_non1 hmaxC_eq; omega
  have hV3e : hV = 3 := by
    by_contra h4
    have hV4 : 4 ≤ hV := by clear * - hV3 h4; omega
    have h2 : 2 * kc + hV - 1 < (kc + 1) * (hV - 1) := by
      have h3 : kc * 3 ≤ kc * (hV - 1) := Nat.mul_le_mul_left kc (by clear * - hV4; omega)
      have h4' : (kc + 1) * (hV - 1) = kc * (hV - 1) + (hV - 1) := by ring
      clear * - h3 h4' hkc1 hV4; omega
    clear * - h2 hq_ub hq_lb; omega
  have hW4 : 4 ≤ hW := by clear * - hV3e hwv7; omega
  by_cases hgap4 : dw + 4 ≤ LB
  · have hlen_bd2 : Lc.length ≤ 2 * kc - 2 := by clear * - hLc_len_le hgap4 hkc_eq; omega
    have hmul2 : kc * (2 * (q - 3)) ≤ (2 * kc - 2) * (q - 2) := by
      have h1 : kc * (2 * (q - 3)) ≤ kc * Lc.sum := by
        rw [hV3e] at h2q; exact Nat.mul_le_mul_left kc h2q
      have h2 : Lc.length * maxSum Lc kc ≤ (2 * kc - 2) * (q - 2) :=
        Nat.mul_le_mul hlen_bd2 (by rw [hV3e] at hmaxC_eq; omega)
      exact le_trans (le_trans h1 hcheb) h2
    have hq_ge3 : 3 ≤ q := by rw [hV3e] at hq_ge_hV; exact hq_ge_hV
    have hq_lb3 : 2 * kc + 2 ≤ q := by rw [hV3e] at hq_lb; linarith
    have h2k_ge2 : 2 ≤ 2 * kc := by clear * - hkc1; omega
    zify [hq_ge3, h2k_ge2, show 2 ≤ q by omega] at hmul2
    nlinarith only [hmul2, hq_lb3, hkc1]
  · have hLB_eq : LB = dw + 3 := by clear * - hgap hgap4; omega
    have hsum_le2 : b1 * (hW - 2) + a1 * (hW - 1) ≤ 2 := by clear * - hLB_def hLB_eq hdw_le hW4; omega
    have ha10 : a1 = 0 := by
      by_contra h1
      have : 1 * (hW - 1) ≤ a1 * (hW - 1) := Nat.mul_le_mul_right _ (by omega)
      clear * - this hsum_le2 hW4; omega
    have hb11 : b1 = 1 ∧ hW = 4 := by
      have hb1_pos : 1 ≤ b1 := by clear * - hnon1_B ha10; omega
      have h1 : 1 * (hW - 2) ≤ b1 * (hW - 2) := Nat.mul_le_mul_right _ hb1_pos
      have h2 : b1 * 2 ≤ b1 * (hW - 2) := Nat.mul_le_mul_left _ (by clear * - hW4; omega)
      clear * - h1 h2 hsum_le2 ha10 hb1_pos hW4; omega
    have hLB6 : LB = 6 := by rw [hLB_def, ha10, hb11.1, hb11.2]
    clear * - hLB6 hkc_eq heq hgtB ha10 hb11 hq_ub hV3e; omega

/-- Helper: Chebyshev proof that if `b1 + a1 < gcMinK Lb hW q` (B runs into `1`s at `q`),
    then `gcMinK Lb hW q + gcMinK Lc hV q ≤ q - 3` (and not both-left-tight)! -/
private lemma h3_3C_gc_hlo_q_run1
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (_hdw1 : 1 ≤ dw) (hdw_le : dw ≤ hW - 1)
    (_hdv1 : 1 ≤ dv) (hdv_le : dv ≤ hV - 1)
    (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnon1_B : 1 ≤ b1 + a1) (hnon1_C : 1 ≤ b2 + a2)
    (hq_hiB : q ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hq_hiC : q ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1))
    (hgtB : b1 + a1 < gcMinK (sp1List n1B b1 a1 hW) hW q) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    gcMinK Lb hW q + gcMinK Lc hV q ≤ q - 3 ∧
    (gcMinK Lb hW q + gcMinK Lc hV q = q - 3 →
      q < maxSum Lb (gcMinK Lb hW q) + (hW - 1) ∨
      q < maxSum Lc (gcMinK Lc hV q) + (hV - 1)) := by
  intro Lb Lc
  set kb := gcMinK Lb hW q
  set kc := gcMinK Lc hV q
  have hLb_len : Lb.length = n1B + b1 + a1 := sp1List_length n1B b1 a1 hW
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  set LB := b1 * (hW - 2) + a1 * (hW - 1) + hW with hLB_def
  have hkb_bd : kb + LB ≤ q + 1 := sp1List_gcMinK_gt_non1_bound hW3 hq_hiB hgtB
  have hmul_b : b1 * (hW - 1) = b1 * (hW - 2) + b1 := by
    nth_rw 1 [show hW - 1 = (hW - 2) + 1 by omega]; rw [mul_add, mul_one]
  have hmul_a : a1 * hW = a1 * (hW - 1) + a1 := by
    nth_rw 1 [show hW = (hW - 1) + 1 by omega]; rw [mul_add, mul_one]
  have hLc_eq : Lc.length + 6 + remS + rC = LB + dw := by
    clear * - hcard hbsum hLc_len hmul_b hmul_a hq4 hqp hLB_def; omega
  have hLB_ge4 : 4 ≤ LB := by
    have h1 : 1 ≤ b1 * (hW - 2) + a1 * (hW - 1) := by
      rcases (show 1 ≤ b1 ∨ 1 ≤ a1 by clear * - hnon1_B; omega) with h | h
      · have : 1 * (hW - 2) ≤ b1 * (hW - 2) := Nat.mul_le_mul_right _ h; clear * - this hW3; omega
      · have : 1 * (hW - 1) ≤ a1 * (hW - 1) := Nat.mul_le_mul_right _ h; clear * - this hW3; omega
    clear * - h1 hLB_def hW3; omega
  by_cases hkc0 : kc = 0
  · refine ⟨by clear * - hkb_bd hLB_ge4 hkc0 hq4; omega, fun heq => ?_⟩
    have hLB4 : LB = 4 := by clear * - heq hkb_bd hLB_ge4 hkc0 hq4; omega
    have hW3e : hW = 3 := by
      by_contra h4
      have h1 : 2 ≤ b1 * (hW - 2) + a1 * (hW - 1) := by
        rcases (show 1 ≤ b1 ∨ 1 ≤ a1 by clear * - hnon1_B; omega) with h | h
        · have : 1 * (hW - 2) ≤ b1 * (hW - 2) := Nat.mul_le_mul_right _ h; clear * - this h4 hW3; omega
        · have : 1 * (hW - 1) ≤ a1 * (hW - 1) := Nat.mul_le_mul_right _ h; clear * - this h4 hW3; omega
      clear * - h1 hLB_def hLB4 h4 hW3; omega
    have hLc_len0 : Lc.length = 0 := by clear * - hLc_eq hLB4 hdw_le hW3e; omega
    clear * - hLc_len0 hLc_len hnon1_C; omega
  · have hspC := gcMinK_spec (L := Lc) (w := hV) (t := q) hq_hiC
    have hspC1 : kc ≤ Lc.length := hspC.1
    have hspC2 : q ≤ maxSum Lc kc + (hV - 1) := hspC.2.1
    have hltC : maxSum Lc (kc - 1) + (hV - 1) < q := hspC.2.2 (kc - 1) (by clear * - hkc0; omega)
    have hcheb : (kc - 1) * Lc.sum ≤ Lc.length * maxSum Lc (kc - 1) :=
      sorted_chebyshev_maxSum (sp1List_pairwise (n1 := n1C) (b1 := b2) (a1 := a2) hV3)
        (k := kc - 1) (by change kc - 1 ≤ Lc.length; clear * - hspC1; omega)
    have h2q : 2 * (q - hV) ≤ Lc.sum := by
      clear * - hcsum hLc_sum hqp hdv_le hr_le hV3; omega
    have hLc_pos : 1 ≤ Lc.sum := by
      rw [hLc_sum]
      rcases (show 1 ≤ b2 ∨ 1 ≤ a2 by clear * - hnon1_C; omega) with h | h
      · have : 1 * (hV - 1) ≤ b2 * (hV - 1) := Nat.mul_le_mul_right _ h; clear * - this hV3; omega
      · have : 1 * hV ≤ a2 * hV := Nat.mul_le_mul_right _ h; clear * - this hV3; omega
    have h2kc : 2 * (kc - 1) ≤ Lc.length := by
      have h1 : 2 * (kc - 1) * Lc.sum ≤ Lc.length * Lc.sum := by
        have hm1 : 2 * ((kc - 1) * Lc.sum) ≤ 2 * (Lc.length * maxSum Lc (kc - 1)) :=
          Nat.mul_le_mul_left 2 hcheb
        have hm2 : 2 * maxSum Lc (kc - 1) ≤ Lc.sum := by clear * - hltC h2q hV3; omega
        nlinarith only [hm1, hm2]
      exact Nat.le_of_mul_le_mul_right h1 (by clear * - hLc_pos; omega)
    have hdw_gap : dw + 3 ≤ LB ∨ (hW = 3 ∧ LB = 4) := by
      by_cases hW4 : 4 ≤ hW
      · left
        have h1 : 2 ≤ b1 * (hW - 2) + a1 * (hW - 1) := by
          rcases (show 1 ≤ b1 ∨ 1 ≤ a1 by clear * - hnon1_B; omega) with h | h
          · have : 1 * (hW - 2) ≤ b1 * (hW - 2) := Nat.mul_le_mul_right _ h; clear * - this hW4; omega
          · have : 1 * (hW - 1) ≤ a1 * (hW - 1) := Nat.mul_le_mul_right _ h; clear * - this hW4; omega
        clear * - h1 hLB_def hdw_le hW4; omega
      · have hW3e : hW = 3 := by clear * - hW3 hW4; omega
        have hLB3 : LB = b1 + 2 * a1 + 3 := by simp only [LB, hW3e]; omega
        by_cases h1 : 2 ≤ b1 + 2 * a1
        · left; clear * - h1 hLB3 hW3e hdw_le; omega
        · right; exact ⟨hW3e, by clear * - h1 hLB3 hnon1_B; omega⟩
    rcases hdw_gap with hgap | ⟨hW3e, hLB4⟩
    · have hkc_bd : kc ≤ LB - 4 := by clear * - h2kc hLc_eq hgap; omega
      refine ⟨by clear * - hkb_bd hkc_bd hLB_ge4 hq4; omega, fun heq => ?_⟩
      by_contra hboth; push Not at hboth
      have hmaxC_eq : maxSum Lc kc + (hV - 1) = q := by clear * - hboth hspC2; omega
      by_cases hkc_gt : b2 + a2 < kc
      · set LC := b2 * (hV - 2) + a2 * (hV - 1) + hV with hLC_def
        have hkc_bd2 : kc + LC ≤ q + 1 := sp1List_gcMinK_gt_non1_bound hV3 hq_hiC hkc_gt
        have hmul_b2 : b2 * (hV - 1) = b2 * (hV - 2) + b2 := by
          nth_rw 1 [show hV - 1 = (hV - 2) + 1 by omega]; rw [mul_add, mul_one]
        have hmul_a2 : a2 * hV = a2 * (hV - 1) + a2 := by
          nth_rw 1 [show hV = (hV - 1) + 1 by omega]; rw [mul_add, mul_one]
        have hLb_eq : Lb.length + 6 + remS + rB = LC + dv := by
          clear * - hcard hcsum hLb_len hmul_b2 hmul_a2 hq4 hqp hLC_def; omega
        have hLC_gap : dv + 2 ≤ LC := by
          have h1 : 1 ≤ b2 * (hV - 2) + a2 * (hV - 1) := by
            rcases (show 1 ≤ b2 ∨ 1 ≤ a2 by clear * - hnon1_C; omega) with h | h
            · have : 1 * (hV - 2) ≤ b2 * (hV - 2) := Nat.mul_le_mul_right _ h; clear * - this hV3; omega
            · have : 1 * (hV - 1) ≤ a2 * (hV - 1) := Nat.mul_le_mul_right _ h; clear * - this hV3; omega
          clear * - h1 hLC_def hdv_le hV3; omega
        have hsum_L : q + 6 ≤ LB + LC := by
          clear * - hLc_eq hLb_eq hcard hLb_len hLc_len hgap hLC_gap hqp hq4; omega
        clear * - heq hkb_bd hkc_bd2 hsum_L hq4; omega
      · exact h3_3C_hlo_q_run1_not_tight hW3 hV3 hwv7 hdw_le hnon1_B hLB_def hgap hgtB
          hkb_bd hkc_bd heq (by clear * - hkc0; omega) (by clear * - hkc_gt; omega)
          (by change Lc.length + 6 ≤ LB + dw; clear * - hLc_eq; omega) h2q hmaxC_eq
    · have hLc_len0 : Lc.length = 0 := by clear * - hLc_eq hLB4 hW3e hdw_le; omega
      clear * - hLc_len0 hLc_len hnon1_C; omega

/-- Helper: algebraic bound for `hlo(q) ∧ hleft_ok(q)` when both sides stay in non-`1`s and `8 ≤ q`. -/
private lemma h3_3C_hlo_non1_ge8 {q hW hV kb kc : ℕ}
    (hq8 : 8 ≤ q) (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hkb : 1 ≤ kb → kb * (hW - 1) < q)
    (hkc : 1 ≤ kc → kc * (hV - 1) < q) :
    kb + kc ≤ q - 3 ∧
    (kb + kc = q - 3 →
      (1 ≤ kb ∧ q < kb * (hW - 1) + (hW - 1)) ∨
      (1 ≤ kc ∧ q < kc * (hV - 1) + (hV - 1)) ∨
      (kb = 0 ∧ q < hW - 1) ∨ (kc = 0 ∧ q < hV - 1)) := by
  by_cases hW4 : 4 ≤ hW
  · have hkb' : 1 ≤ kb → 3 * kb < q := fun h =>
      lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kb (by clear * - hW4; omega : 3 ≤ hW - 1)) (hkb h)
    have hkc' : 1 ≤ kc → 2 * kc < q := fun h =>
      lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kc (by clear * - hV3; omega : 2 ≤ hV - 1)) (hkc h)
    by_cases hb0 : kb = 0
    · subst hb0
      by_cases hc0 : kc = 0
      · subst hc0; exact ⟨by clear * - hq8; omega, fun h => by clear * - h hq8; omega⟩
      · have h1 := hkc' (by clear * - hc0; omega)
        exact ⟨by clear * - h1 hq8; omega, fun heq => by clear * - h1 heq hq8; omega⟩
    · by_cases hc0 : kc = 0
      · subst hc0
        have h1 := hkb' (by clear * - hb0; omega)
        exact ⟨by clear * - h1 hq8; omega, fun heq => by clear * - h1 heq hq8; omega⟩
      · have h1 := hkb' (by clear * - hb0; omega); have h2 := hkc' (by clear * - hc0; omega)
        refine ⟨by clear * - h1 h2 hq8 hb0 hc0; omega, fun heq => ?_⟩
        by_cases h3 : q < 3 * kb + 3
        · left; refine ⟨by clear * - hb0; omega, ?_⟩
          have h4 : 3 * kb ≤ kb * (hW - 1) := by simpa [mul_comm] using Nat.mul_le_mul_left kb (by clear * - hW4; omega : 3 ≤ hW - 1)
          clear * - h3 h4 hW4; omega
        · right; left; refine ⟨by clear * - hc0; omega, ?_⟩
          have h3c : q < 2 * kc + 2 := by clear * - h1 h2 heq hq8 h3; omega
          have h4 : 2 * kc ≤ kc * (hV - 1) := by simpa [mul_comm] using Nat.mul_le_mul_left kc (by clear * - hV3; omega : 2 ≤ hV - 1)
          clear * - h3c h4 hV3; omega
  · have hV4 : 4 ≤ hV := by clear * - hwv7 hW4; omega
    have hkb' : 1 ≤ kb → 2 * kb < q := fun h =>
      lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kb (by clear * - hW3; omega : 2 ≤ hW - 1)) (hkb h)
    have hkc' : 1 ≤ kc → 3 * kc < q := fun h =>
      lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kc (by clear * - hV4; omega : 3 ≤ hV - 1)) (hkc h)
    by_cases hb0 : kb = 0
    · subst hb0
      by_cases hc0 : kc = 0
      · subst hc0; exact ⟨by clear * - hq8; omega, fun h => by clear * - h hq8; omega⟩
      · have h1 := hkc' (by clear * - hc0; omega)
        exact ⟨by clear * - h1 hq8; omega, fun heq => by clear * - h1 heq hq8; omega⟩
    · by_cases hc0 : kc = 0
      · subst hc0
        have h1 := hkb' (by clear * - hb0; omega)
        exact ⟨by clear * - h1 hq8; omega, fun heq => by clear * - h1 heq hq8; omega⟩
      · have h1 := hkb' (by clear * - hb0; omega); have h2 := hkc' (by clear * - hc0; omega)
        refine ⟨by clear * - h1 h2 hq8 hb0 hc0; omega, fun heq => ?_⟩
        by_cases h3 : q < 3 * kc + 3
        · right; left; refine ⟨by clear * - hc0; omega, ?_⟩
          have h4 : 3 * kc ≤ kc * (hV - 1) := by simpa [mul_comm] using Nat.mul_le_mul_left kc (by clear * - hV4; omega : 3 ≤ hV - 1)
          clear * - h3 h4 hV4; omega
        · left; refine ⟨by clear * - hb0; omega, ?_⟩
          have h3b : q < 2 * kb + 2 := by clear * - h1 h2 heq hq8 h3; omega
          have h4 : 2 * kb ≤ kb * (hW - 1) := by simpa [mul_comm] using Nat.mul_le_mul_left kb (by clear * - hW3; omega : 2 ≤ hW - 1)
          clear * - h3b h4 hW3; omega

/-- Universal `hlo(q)` & `hleft_ok(q)` for `q ≥ 8`. -/
private lemma h3_3C_gc_hlo_q_ge8
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hq8 : 8 ≤ q) (hqp : q ≤ p)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdw_le : dw ≤ hW - 1)
    (hdv1 : 1 ≤ dv) (hdv_le : dv ≤ hV - 1)
    (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnon1_B : 1 ≤ b1 + a1) (hnon1_C : 1 ≤ b2 + a2)
    (hq_hiB : q ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hq_hiC : q ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1)) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    gcMinK Lb hW q + gcMinK Lc hV q ≤ q - 3 ∧
    (gcMinK Lb hW q + gcMinK Lc hV q = q - 3 →
      q < maxSum Lb (gcMinK Lb hW q) + (hW - 1) ∨
      q < maxSum Lc (gcMinK Lc hV q) + (hV - 1)) := by
  dsimp only
  by_cases hgtB : b1 + a1 < gcMinK (sp1List n1B b1 a1 hW) hW q
  · exact h3_3C_gc_hlo_q_run1 (by omega) hqp hW3 hV3 hwv7 hdw1 hdw_le hdv1 hdv_le hr_le
      hcard hbsum hcsum hnon1_B hnon1_C hq_hiB hq_hiC hgtB
  by_cases hgtC : b2 + a2 < gcMinK (sp1List n1C b2 a2 hV) hV q
  · have hsym := h3_3C_gc_hlo_q_run1 (by omega) hqp hV3 hW3 (by omega) hdv1 hdv_le hdw1 hdw_le
      (by omega) (by omega) hcsum hbsum hnon1_C hnon1_B hq_hiC hq_hiB hgtC
    dsimp only at hsym
    exact ⟨by clear * - hsym; omega, fun heq => (hsym.2 (by clear * - heq; omega)).symm⟩
  have har := h3_3C_hlo_non1_ge8 hq8 hW3 hV3 hwv7
    (fun h => sp1List_gcMinK_le_non1_bound hW3 hq_hiB h (by clear * - hgtB; omega))
    (fun h => sp1List_gcMinK_le_non1_bound hV3 hq_hiC h (by clear * - hgtC; omega))
  refine ⟨har.1, fun heq => ?_⟩
  rcases har.2 heq with ⟨_, hlt⟩ | ⟨_, hlt⟩ | ⟨h0, hlt⟩ | ⟨h0, hlt⟩
  · left
    have hge := sp1List_maxSum_ge_non1 (n1 := n1B) (b1 := b1) (a1 := a1) (W := hW)
      (k := gcMinK (sp1List n1B b1 a1 hW) hW q) hW3 (by clear * - hgtB; omega)
    clear * - hge hlt; omega
  · right
    have hge := sp1List_maxSum_ge_non1 (n1 := n1C) (b1 := b2) (a1 := a2) (W := hV)
      (k := gcMinK (sp1List n1C b2 a2 hV) hV q) hV3 (by clear * - hgtC; omega)
    clear * - hge hlt; omega
  · left; rw [h0]; simp [maxSum]; clear * - hlt; omega
  · right; rw [h0]; simp [maxSum]; clear * - hlt; omega

private lemma h3_3C_gc_qfail_q4 {hW hV kb kc : ℕ}
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV)
    (hkb_bd : 1 ≤ kb → kb * (hW - 1) < 4)
    (hkc_bd : 1 ≤ kc → kc * (hV - 1) < 4)
    (htight : kb + kc > 4 - 3 ∨
      (kb + kc = 4 - 3 ∧ kb * (hW - 1) + (hW - 1) ≤ 4 ∧ kc * (hV - 1) + (hV - 1) ≤ 4)) :
    (hW = 3 ∧ hV ≤ 5) ∨ (hV = 3 ∧ hW ≤ 5) ∨ (hW = 4 ∧ hV = 4) := by
  have hkb1 : kb ≤ 1 := h3_le_of_mul_lt hkb_bd (by clear * - hW3; omega : 2 ≤ hW - 1) (by omega)
  have hkc1 : kc ≤ 1 := h3_le_of_mul_lt hkc_bd (by clear * - hV3; omega : 2 ≤ hV - 1) (by omega)
  by_cases hW3e : hW = 3
  · left; refine ⟨hW3e, ?_⟩
    by_contra h6
    have hkc0 : kc = 0 := Nat.eq_zero_of_le_zero (h3_le_of_mul_lt hkc_bd (by clear * - h6; omega : 5 ≤ hV - 1) (by omega))
    rcases htight with hgt | ⟨heq, h1, h2⟩
    · clear * - hgt hkb1 hkc0; omega
    · rw [hkc0] at h2; clear * - h2 h6; omega
  · by_cases hV3e : hV = 3
    · right; left; refine ⟨hV3e, ?_⟩
      by_contra h6
      have hkb0 : kb = 0 := Nat.eq_zero_of_le_zero (h3_le_of_mul_lt hkb_bd (by clear * - h6; omega : 5 ≤ hW - 1) (by omega))
      rcases htight with hgt | ⟨heq, h1, h2⟩
      · clear * - hgt hkb0 hkc1; omega
      · rw [hkb0] at h1; clear * - h1 h6; omega
    · right; right
      have hW4 : 4 ≤ hW := by clear * - hW3 hW3e; omega
      have hV4 : 4 ≤ hV := by clear * - hV3 hV3e; omega
      have hW4e : hW = 4 := by
        by_contra h5
        have hkb0 : kb = 0 := Nat.eq_zero_of_le_zero (h3_le_of_mul_lt hkb_bd (by clear * - hW4 h5; omega : 4 ≤ hW - 1) (by omega))
        rcases htight with hgt | ⟨heq, h1, h2⟩
        · clear * - hgt hkb0 hkc1; omega
        · have hkc1e : kc = 1 := by clear * - heq hkb0; omega
          rw [hkc1e] at h2; clear * - h2 hV4; omega
      have hV4e : hV = 4 := by
        by_contra h5
        have hkc0 : kc = 0 := Nat.eq_zero_of_le_zero (h3_le_of_mul_lt hkc_bd (by clear * - hV4 h5; omega : 4 ≤ hV - 1) (by omega))
        rcases htight with hgt | ⟨heq, h1, h2⟩
        · clear * - hgt hkb1 hkc0; omega
        · have hkb1e : kb = 1 := by clear * - heq hkc0; omega
          rw [hkb1e] at h1; clear * - h1 hW4; omega
      exact ⟨hW4e, hV4e⟩

private lemma h3_3C_gc_qfail_q5 {hW hV kb kc : ℕ}
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV)
    (hkb_bd : 1 ≤ kb → kb * (hW - 1) < 5)
    (hkc_bd : 1 ≤ kc → kc * (hV - 1) < 5)
    (htight : kb + kc > 5 - 3 ∨
      (kb + kc = 5 - 3 ∧ kb * (hW - 1) + (hW - 1) ≤ 5 ∧ kc * (hV - 1) + (hV - 1) ≤ 5)) :
    (hW = 3 ∧ hV ≤ 5) ∨ (hV = 3 ∧ hW ≤ 5) := by
  have hkb2 : kb ≤ 2 := h3_le_of_mul_lt hkb_bd (by clear * - hW3; omega : 2 ≤ hW - 1) (by omega)
  have hkc2 : kc ≤ 2 := h3_le_of_mul_lt hkc_bd (by clear * - hV3; omega : 2 ≤ hV - 1) (by omega)
  by_cases hW3e : hW = 3
  · left; refine ⟨hW3e, ?_⟩
    by_contra h6
    have hkc0 : kc = 0 := Nat.eq_zero_of_le_zero (h3_le_of_mul_lt hkc_bd (by clear * - h6; omega : 5 ≤ hV - 1) (by omega))
    rcases htight with hgt | ⟨heq, h1, h2⟩
    · clear * - hgt hkb2 hkc0; omega
    · have hkb2e : kb = 2 := by clear * - heq hkc0; omega
      rw [hkb2e, hW3e] at h1; clear * - h1; omega
  · by_cases hV3e : hV = 3
    · right; refine ⟨hV3e, ?_⟩
      by_contra h6
      have hkb0 : kb = 0 := Nat.eq_zero_of_le_zero (h3_le_of_mul_lt hkb_bd (by clear * - h6; omega : 5 ≤ hW - 1) (by omega))
      rcases htight with hgt | ⟨heq, h1, h2⟩
      · clear * - hgt hkb0 hkc2; omega
      · have hkc2e : kc = 2 := by clear * - heq hkb0; omega
        rw [hkc2e, hV3e] at h2; clear * - h2; omega
    · exfalso
      have hkb1 : kb ≤ 1 := h3_le_of_mul_lt hkb_bd (by clear * - hW3 hW3e; omega : 3 ≤ hW - 1) (by omega)
      have hkc1 : kc ≤ 1 := h3_le_of_mul_lt hkc_bd (by clear * - hV3 hV3e; omega : 3 ≤ hV - 1) (by omega)
      rcases htight with hgt | ⟨heq, h1, h2⟩
      · clear * - hgt hkb1 hkc1; omega
      · have h11 : kb = 1 ∧ kc = 1 := by clear * - heq hkb1 hkc1; omega
        rw [h11.1] at h1; clear * - h1 hW3 hW3e; omega

private lemma h3_3C_gc_qfail_q6 {hW hV kb kc : ℕ}
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hkb_bd : 1 ≤ kb → kb * (hW - 1) < 6)
    (hkc_bd : 1 ≤ kc → kc * (hV - 1) < 6)
    (htight : kb + kc > 6 - 3 ∨
      (kb + kc = 6 - 3 ∧ kb * (hW - 1) + (hW - 1) ≤ 6 ∧ kc * (hV - 1) + (hV - 1) ≤ 6)) :
    (hW = 3 ∧ hV = 4) ∨ (hW = 4 ∧ hV = 3) ∨ (hW = 4 ∧ hV = 4) := by
  have hkb2 : kb ≤ 2 := h3_le_of_mul_lt hkb_bd (by clear * - hW3; omega : 2 ≤ hW - 1) (by omega)
  have hkc2 : kc ≤ 2 := h3_le_of_mul_lt hkc_bd (by clear * - hV3; omega : 2 ≤ hV - 1) (by omega)
  by_cases hW3e : hW = 3
  · left; refine ⟨hW3e, ?_⟩
    by_contra hV5
    have hkc1 : kc ≤ 1 := h3_le_of_mul_lt hkc_bd (by clear * - hW3e hwv7 hV5; omega : 4 ≤ hV - 1) (by omega)
    rcases htight with hgt | ⟨heq, h1, h2⟩
    · clear * - hgt hkb2 hkc1; omega
    · have hkc1e : kc = 1 := by clear * - heq hkb2 hkc1; omega
      rw [hkc1e] at h2; clear * - h2 hW3e hwv7 hV5; omega
  · by_cases hV3e : hV = 3
    · right; left; refine ⟨?_, hV3e⟩
      by_contra hW5
      have hkb1 : kb ≤ 1 := h3_le_of_mul_lt hkb_bd (by clear * - hV3e hwv7 hW5; omega : 4 ≤ hW - 1) (by omega)
      rcases htight with hgt | ⟨heq, h1, h2⟩
      · clear * - hgt hkb1 hkc2; omega
      · have hkb1e : kb = 1 := by clear * - heq hkb1 hkc2; omega
        rw [hkb1e] at h1; clear * - h1 hV3e hwv7 hW5; omega
    · right; right
      have hW4e : hW = 4 := by
        by_contra h5
        have hkb1 : kb ≤ 1 := h3_le_of_mul_lt hkb_bd (by clear * - hW3 hW3e h5; omega : 4 ≤ hW - 1) (by omega)
        have hkc1 : kc ≤ 1 := h3_le_of_mul_lt hkc_bd (by clear * - hV3 hV3e; omega : 3 ≤ hV - 1) (by omega)
        rcases htight with hgt | ⟨heq, _, _⟩
        · clear * - hkb1 hkc1 hgt; omega
        · clear * - hkb1 hkc1 heq; omega
      have hV4e : hV = 4 := by
        by_contra h5
        have hkb1 : kb ≤ 1 := h3_le_of_mul_lt hkb_bd (by clear * - hW3 hW3e; omega : 3 ≤ hW - 1) (by omega)
        have hkc1 : kc ≤ 1 := h3_le_of_mul_lt hkc_bd (by clear * - hV3 hV3e h5; omega : 4 ≤ hV - 1) (by omega)
        rcases htight with hgt | ⟨heq, _, _⟩
        · clear * - hkb1 hkc1 hgt; omega
        · clear * - hkb1 hkc1 heq; omega
      exact ⟨hW4e, hV4e⟩

private lemma h3_3C_gc_qfail_q7 {hW hV kb kc : ℕ}
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hkb_bd : 1 ≤ kb → kb * (hW - 1) < 7)
    (hkc_bd : 1 ≤ kc → kc * (hV - 1) < 7)
    (htight : kb + kc > 7 - 3 ∨
      (kb + kc = 7 - 3 ∧ kb * (hW - 1) + (hW - 1) ≤ 7 ∧ kc * (hV - 1) + (hV - 1) ≤ 7)) :
    (hW = 3 ∧ hV = 4) ∨ (hW = 4 ∧ hV = 3) := by
  have hkb3 : kb ≤ 3 := h3_le_of_mul_lt hkb_bd (by clear * - hW3; omega : 2 ≤ hW - 1) (by omega)
  have hkc3 : kc ≤ 3 := h3_le_of_mul_lt hkc_bd (by clear * - hV3; omega : 2 ≤ hV - 1) (by omega)
  by_cases hW3e : hW = 3
  · left; refine ⟨hW3e, ?_⟩
    by_contra hV5
    have hkc1 : kc ≤ 1 := h3_le_of_mul_lt hkc_bd (by clear * - hW3e hwv7 hV5; omega : 4 ≤ hV - 1) (by omega)
    rcases htight with hgt | ⟨heq, h1, h2⟩
    · clear * - hgt hkb3 hkc1; omega
    · have hkc1e : kc = 1 := by clear * - heq hkb3 hkc1; omega
      rw [hkc1e] at h2; clear * - h2 hW3e hwv7 hV5; omega
  · by_cases hV3e : hV = 3
    · right; refine ⟨?_, hV3e⟩
      by_contra hW5
      have hkb1 : kb ≤ 1 := h3_le_of_mul_lt hkb_bd (by clear * - hV3e hwv7 hW5; omega : 4 ≤ hW - 1) (by omega)
      rcases htight with hgt | ⟨heq, h1, h2⟩
      · clear * - hgt hkb1 hkc3; omega
      · have hkb1e : kb = 1 := by clear * - heq hkb1 hkc3; omega
        rw [hkb1e] at h1; clear * - h1 hV3e hwv7 hW5; omega
    · exfalso
      have hkb2 : kb ≤ 2 := h3_le_of_mul_lt hkb_bd (by clear * - hW3 hW3e; omega : 3 ≤ hW - 1) (by omega)
      have hkc2 : kc ≤ 2 := h3_le_of_mul_lt hkc_bd (by clear * - hV3 hV3e; omega : 3 ≤ hV - 1) (by omega)
      rcases htight with hgt | ⟨heq, h1, h2⟩
      · clear * - hgt hkb2 hkc2; omega
      · have h22 : kb = 2 ∧ kc = 2 := by clear * - heq hkb2 hkc2; omega
        rw [h22.1] at h1; clear * - h1 hW3 hW3e; omega

/-- Sharp classification of `hlo(q) ∧ hleft_ok(q)` failure: ALWAYS forces `4 ≤ q ≤ 7` AND
    `(hW, hV) ∈ {(3, 4), (4, 3), (4, 4), (3, 5), (5, 3)}` (in particular `hW ≤ 5 ∧ hV ≤ 5`!). -/
private lemma h3_3C_gc_qfail_classify
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdw_le : dw ≤ hW - 1)
    (hdv1 : 1 ≤ dv) (hdv_le : dv ≤ hV - 1)
    (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnon1_B : 1 ≤ b1 + a1) (hnon1_C : 1 ≤ b2 + a2)
    (hq_hiB : q ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hq_hiC : q ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1))
    (hqfail : ¬ (gcMinK (sp1List n1B b1 a1 hW) hW q + gcMinK (sp1List n1C b2 a2 hV) hV q ≤ q - 3 ∧
      (gcMinK (sp1List n1B b1 a1 hW) hW q + gcMinK (sp1List n1C b2 a2 hV) hV q = q - 3 →
        q < maxSum (sp1List n1B b1 a1 hW) (gcMinK (sp1List n1B b1 a1 hW) hW q) + (hW - 1) ∨
        q < maxSum (sp1List n1C b2 a2 hV) (gcMinK (sp1List n1C b2 a2 hV) hV q) + (hV - 1)))) :
    q ≤ 7 ∧
    ((q = 7 ∧ ((hW = 3 ∧ hV = 4) ∨ (hW = 4 ∧ hV = 3))) ∨
     (q = 6 ∧ ((hW = 3 ∧ hV = 4) ∨ (hW = 4 ∧ hV = 3) ∨ (hW = 4 ∧ hV = 4))) ∨
     (q = 5 ∧ ((hW = 3 ∧ hV ≤ 5) ∨ (hV = 3 ∧ hW ≤ 5))) ∨
     (q = 4 ∧ ((hW = 3 ∧ hV ≤ 5) ∨ (hV = 3 ∧ hW ≤ 5) ∨ (hW = 4 ∧ hV = 4)))) := by
  have hq7 : q ≤ 7 := by
    by_contra h8
    exact hqfail (h3_3C_gc_hlo_q_ge8 (by omega) hqp hW3 hV3 hwv7 hdw1 hdw_le hdv1 hdv_le hr_le
      hcard hbsum hcsum hnon1_B hnon1_C hq_hiB hq_hiC)
  have hleB : gcMinK (sp1List n1B b1 a1 hW) hW q ≤ b1 + a1 := by
    by_contra hgt
    exact hqfail (h3_3C_gc_hlo_q_run1 hq4 hqp hW3 hV3 hwv7 hdw1 hdw_le hdv1 hdv_le hr_le
      hcard hbsum hcsum hnon1_B hnon1_C hq_hiB hq_hiC (by clear * - hgt; omega))
  have hleC : gcMinK (sp1List n1C b2 a2 hV) hV q ≤ b2 + a2 := by
    by_contra hgt
    have hsym := h3_3C_gc_hlo_q_run1 hq4 hqp hV3 hW3 (by clear * - hwv7; omega) hdv1 hdv_le hdw1 hdw_le
      (by clear * - hr_le; omega) (by clear * - hcard; omega) hcsum hbsum hnon1_C hnon1_B hq_hiC hq_hiB
      (by clear * - hgt; omega)
    dsimp only at hsym
    exact hqfail ⟨by clear * - hsym; omega, fun heq => (hsym.2 (by clear * - heq; omega)).symm⟩
  set kb := gcMinK (sp1List n1B b1 a1 hW) hW q
  set kc := gcMinK (sp1List n1C b2 a2 hV) hV q
  have hkb_bd : 1 ≤ kb → kb * (hW - 1) < q := fun h => sp1List_gcMinK_le_non1_bound hW3 hq_hiB h hleB
  have hkc_bd : 1 ≤ kc → kc * (hV - 1) < q := fun h => sp1List_gcMinK_le_non1_bound hV3 hq_hiC h hleC
  have hkb_ms : kb * (hW - 1) ≤ maxSum (sp1List n1B b1 a1 hW) kb := sp1List_maxSum_ge_non1 hW3 hleB
  have hkc_ms : kc * (hV - 1) ≤ maxSum (sp1List n1C b2 a2 hV) kc := sp1List_maxSum_ge_non1 hV3 hleC
  have htight : kb + kc > q - 3 ∨
      (kb + kc = q - 3 ∧ kb * (hW - 1) + (hW - 1) ≤ q ∧ kc * (hV - 1) + (hV - 1) ≤ q) := by
    by_contra hnot; push Not at hnot
    apply hqfail; refine ⟨hnot.1, fun heq => ?_⟩
    by_contra h2; push Not at h2
    have h3 := hnot.2 heq; clear * - h2 h3 hkb_ms hkc_ms; omega
  refine ⟨hq7, ?_⟩
  by_cases hq4e : q = 4
  · right; right; right; subst hq4e
    exact ⟨rfl, h3_3C_gc_qfail_q4 hW3 hV3 hkb_bd hkc_bd htight⟩
  by_cases hq5e : q = 5
  · right; right; left; subst hq5e
    exact ⟨rfl, h3_3C_gc_qfail_q5 hW3 hV3 hkb_bd hkc_bd htight⟩
  by_cases hq6e : q = 6
  · right; left; subst hq6e
    exact ⟨rfl, h3_3C_gc_qfail_q6 hW3 hV3 hwv7 hkb_bd hkc_bd htight⟩
  · left
    have hq7e : q = 7 := by clear * - hq4 hq7 hq4e hq5e hq6e; omega
    subst hq7e
    exact ⟨rfl, h3_3C_gc_qfail_q7 hW3 hV3 hwv7 hkb_bd hkc_bd htight⟩

private lemma h3_3C_hlo_p_run1_side
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV)
    (hdw3 : dw ≤ 3) (hdv3 : dv ≤ 3)
    (hdw3_imp : dw = 3 → hW = 5 ∧ hV = 3 ∧ dv = 1)
    (hdv3_imp : dv = 3 → hV = 5 ∧ hW = 3 ∧ dw = 1)
    (hm1_dw3 : dw = 3 → 1 ≤ rB + rC)
    (hp_le_sumB : dw + rB ≤ q + remS - 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnon1_C : 1 ≤ b2 + a2) (hnotC : 1 ≤ n1C ∨ 1 ≤ b2)
    (hp_hiB : p ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hp_hiC : p ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1))
    (hgtB : b1 + a1 < gcMinK (sp1List n1B b1 a1 hW) hW p) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    gcMinK Lb hW p + gcMinK Lc hV p ≤ p - 3 ∧
    (gcMinK Lb hW p + gcMinK Lc hV p = p - 3 →
      p < maxSum Lb (gcMinK Lb hW p) + (hW - 1) ∨
      p < maxSum Lc (gcMinK Lc hV p) + (hV - 1)) := by
  intro Lb Lc
  set kb := gcMinK Lb hW p
  set kc := gcMinK Lc hV p
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  have hspC := gcMinK_spec (L := Lc) (w := hV) (t := p) hp_hiC
  have hspC1 : kc ≤ Lc.length := hspC.1
  set LB := b1 * (hW - 2) + a1 * (hW - 1) + hW with hLB_def
  have hkb_bd : kb + LB ≤ p + 1 := sp1List_gcMinK_gt_non1_bound hW3 hp_hiB hgtB
  have hmul_b : b1 * (hW - 1) = b1 * (hW - 2) + b1 := by
    nth_rw 1 [show hW - 1 = (hW - 2) + 1 by omega]; rw [mul_add, mul_one]
  have hmul_a : a1 * hW = a1 * (hW - 1) + a1 := by
    nth_rw 1 [show hW = (hW - 1) + 1 by omega]; rw [mul_add, mul_one]
  have hLc_eq : Lc.length + 6 + remS + rC = LB + dw := by
    clear * - hcard hbsum hLc_len hmul_b hmul_a hq4 hp7 hLB_def; omega
  by_cases hdw1 : dw ≤ 1
  · have h4 : kb + kc ≤ p - 4 := by clear * - hkb_bd hLc_eq hdw1 hspC1 hp7; omega
    exact ⟨by clear * - h4 hp7; omega, fun heq => by clear * - h4 heq hp7; omega⟩
  by_cases hdw2 : dw = 2
  · have hdv2 : dv ≤ 2 := by
      by_contra h3
      have hdv3e : dv = 3 := by clear * - hdv3 h3; omega
      have := (hdv3_imp hdv3e).2.2; clear * - this hdw2; omega
    refine ⟨by clear * - hkb_bd hLc_eq hdw2 hspC1 hp7; omega, fun heq => ?_⟩
    have htight : remS = 0 ∧ rC = 0 ∧ kc = Lc.length := by
      clear * - heq hkb_bd hLc_eq hdw2 hspC1 hp7; omega
    right
    rw [htight.2.2]
    have hms : maxSum Lc Lc.length = Lc.sum := by simp [maxSum]
    rw [hms]
    clear * - hcsum hLc_sum htight hdv2 hq4 hV3; omega
  · have hdw3e : dw = 3 := by clear * - hdw3 hdw1 hdw2; omega
    rcases hdw3_imp hdw3e with ⟨_, hV3e, hdv1e⟩
    by_cases hrs : 1 ≤ remS + rC
    · refine ⟨by clear * - hkb_bd hLc_eq hdw3e hrs hspC1 hp7; omega, fun heq => ?_⟩
      have htight : remS + rC = 1 ∧ kc = Lc.length := by
        clear * - heq hkb_bd hLc_eq hdw3e hrs hspC1 hp7; omega
      right
      rw [htight.2]
      have hms : maxSum Lc Lc.length = Lc.sum := by simp [maxSum]
      rw [hms]
      clear * - hcsum hLc_sum htight hV3e hdv1e hq4; omega
    · have hrB1 : 1 ≤ rB := by have := hm1_dw3 hdw3e; clear * - this hrs; omega
      have hq5 : 5 ≤ q := by clear * - hp_le_sumB hdw3e hrB1 hrs; omega
      have hLc_ge_p1 : p + 1 ≤ Lc.sum := by clear * - hcsum hLc_sum hq5 hV3e hdv1e hrs; omega
      have hLc_ne : 1 ≤ Lc.length := by rw [hLc_len]; clear * - hnon1_C; omega
      have hcompl := minSum_add_maxSum_compl Lc (k := 1) hLc_ne
      have hmin1 : minSum Lc 1 ≤ 2 := by
        rw [sp1List_minSum_eq n1C b2 a2 hV 1 (by rw [← hLc_len]; exact hLc_ne)]
        rcases hnotC with h1 | h2
        · have hm1 : min 1 n1C = 1 := by clear * - h1; omega
          have hm2 : min (1 - 1) b2 = 0 := by omega
          have hm3 : min 1 (n1C + b2) = 1 := by clear * - h1; omega
          rw [hm1, hm2, hm3]; omega
        · by_cases hn : 1 ≤ n1C
          · have hm1 : min 1 n1C = 1 := by clear * - hn; omega
            have hm2 : min (1 - 1) b2 = 0 := by omega
            have hm3 : min 1 (n1C + b2) = 1 := by clear * - hn; omega
            rw [hm1, hm2, hm3]; omega
          · have hn0 : n1C = 0 := by clear * - hn; omega
            rw [hn0]; simp [min_eq_left h2, hV3e]
      have hkc_lt : kc ≤ Lc.length - 1 := by
        by_contra hgt
        have hlt_prev := hspC.2.2 (Lc.length - 1) (by clear * - hspC1 hgt; omega)
        clear * - hlt_prev hcompl hmin1 hLc_ge_p1 hV3e; omega
      refine ⟨by clear * - hkb_bd hLc_eq hdw3e hkc_lt hLc_ne hp7; omega, fun heq => ?_⟩
      have hkc_eq : kc = Lc.length - 1 := by
        clear * - heq hkb_bd hLc_eq hdw3e hkc_lt hLc_ne hp7; omega
      right; rw [hkc_eq]
      clear * - hcompl hmin1 hLc_ge_p1 hV3e; omega

private lemma h3_3C_hlo_p_non1_p7_34
    {q remS dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hq7 : q ≤ 7)
    (hdw1 : 1 ≤ dw) (hdw_le : dw ≤ 3 - 1) (hdv1 : 1 ≤ dv)
    (hdv3 : dv ≤ 3) (hdv3_imp : dv = 3 → 4 = 5 ∧ 3 = 3 ∧ dw = 1)
    (hm1_ok : 1 ≤ rB + rC ∨ (dw = 1 ∧ dv = 2) ∨ (dw = 2 ∧ dv = 1))
    (hno_00_34 : n1B = 0 → n1C = 0 → 1 ≤ rB + rC ∧ (3 = 3 → dw = 1) ∧ (4 = 3 → dv = 1))
    (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = 7 + q - 6)
    (hbsum : n1B + b1 * (3 - 1) + a1 * 3 + rB + 3 + dw = 7 + q + remS)
    (hcsum : n1C + b2 * (4 - 1) + a2 * 4 + rC + 4 + dv = 7 + q + remS)
    (hp_hiB : 7 ≤ (sp1List n1B b1 a1 3).sum + (3 - 1))
    (hp_hiC : 7 ≤ (sp1List n1C b2 a2 4).sum + (4 - 1))
    (hleB : gcMinK (sp1List n1B b1 a1 3) 3 7 ≤ b1 + a1)
    (hleC : gcMinK (sp1List n1C b2 a2 4) 4 7 ≤ b2 + a2)
    (hp7_not_tight : q = 7 → ¬ (3 = 3 ∧ 4 = 4 ∧ a1 = 0 ∧ a2 = 0 ∧ 3 ≤ b1 ∧ 2 ≤ b2)) :
    let Lb := sp1List n1B b1 a1 3
    let Lc := sp1List n1C b2 a2 4
    gcMinK Lb 3 7 + gcMinK Lc 4 7 ≤ 4 ∧
    (gcMinK Lb 3 7 + gcMinK Lc 4 7 = 4 →
      7 < maxSum Lb (gcMinK Lb 3 7) + (3 - 1) ∨
      7 < maxSum Lc (gcMinK Lc 4 7) + (4 - 1)) := by
  dsimp only
  set Lb := sp1List n1B b1 a1 3
  set Lc := sp1List n1C b2 a2 4
  set kb := gcMinK Lb 3 7
  set kc := gcMinK Lc 4 7
  have hspB := gcMinK_spec (L := Lb) (w := 3) (t := 7) hp_hiB
  have hspC := gcMinK_spec (L := Lc) (w := 4) (t := 7) hp_hiC
  have hkb_bd : 1 ≤ kb → kb * (3 - 1) < 7 := fun h => sp1List_gcMinK_le_non1_bound (by decide) hp_hiB h hleB
  have hkc_bd : 1 ≤ kc → kc * (4 - 1) < 7 := fun h => sp1List_gcMinK_le_non1_bound (by decide) hp_hiC h hleC
  have hkb_ms : kb * (3 - 1) ≤ maxSum Lb kb := sp1List_maxSum_ge_non1 (by decide) hleB
  have hkc_ms : kc * (4 - 1) ≤ maxSum Lc kc := sp1List_maxSum_ge_non1 (by decide) hleC
  have hkb3 : kb ≤ 3 := h3_le_of_mul_lt hkb_bd (by decide : 2 ≤ 3 - 1) (by decide)
  have hkc2 : kc ≤ 2 := h3_le_of_mul_lt hkc_bd (by decide : 3 ≤ 4 - 1) (by decide)
  have hnot32 : ¬ (kb = 3 ∧ kc = 2) := by
    rintro ⟨hkb3e, hkc2e⟩
    have hltB : maxSum Lb 2 + (3 - 1) < 7 := hspB.2.2 2 (by clear * - hkb3e; omega)
    have hltC : maxSum Lc 1 + (4 - 1) < 7 := hspC.2.2 1 (by clear * - hkc2e; omega)
    have ha10 : a1 = 0 := by
      by_contra h1
      have h5 : 5 ≤ maxSum Lb 2 := by
        rw [sp1List_maxSum_eq n1B b1 a1 3 2 (by clear * - hleB hkb3e; omega)]
        have hmin1 : 1 ≤ min 2 a1 := by clear * - h1; omega
        have hmin2 : min (2 - min 2 a1) b1 = 2 - min 2 a1 := by clear * - hleB hkb3e hmin1; omega
        rw [hmin2]; clear * - hmin1; omega
      clear * - h5 hltB; omega
    have ha20 : a2 = 0 := by
      by_contra h1
      have h4 : 4 ≤ maxSum Lc 1 := by
        rw [sp1List_maxSum_eq n1C b2 a2 4 1 (by clear * - hleC hkc2e; omega)]
        have hmin1 : min 1 a2 = 1 := by clear * - h1; omega
        rw [hmin1]; clear * -; omega
      clear * - h4 hltC; omega
    have hb1ge : 3 ≤ b1 := by clear * - ha10 hleB hkb3e; omega
    have hb2ge : 2 ≤ b2 := by clear * - ha20 hleC hkc2e; omega
    have hdv2 : dv ≤ 2 := by
      by_contra h3
      exact absurd (hdv3_imp (by clear * - hdv3 h3; omega)).1 (by decide)
    by_cases hq7e : q = 7
    · exact hp7_not_tight hq7e ⟨rfl, rfl, ha10, ha20, hb1ge, hb2ge⟩
    · rw [ha10] at hbsum; rw [ha20] at hcsum
      by_cases h00 : n1B = 0 ∧ n1C = 0
      · have ⟨hr1, h3B, _⟩ := hno_00_34 h00.1 h00.2
        have hdw1e : dw = 1 := h3B rfl
        clear * - hbsum hcsum hcard ha10 ha20 hb1ge hb2ge hq7e hq7 hdw1e hdv1 hdv2 hr_le hr1 h00; omega
      · rcases hm1_ok with hr1 | ⟨hdw1e, hdv2e⟩ | ⟨hdw2e, hdv1e⟩
        · clear * - hbsum hcsum hcard ha10 ha20 hb1ge hb2ge hq7e hq7 hdw1 hdw_le hdv1 hdv2 hr_le h00 hr1; omega
        · clear * - hbsum hcsum hcard ha10 ha20 hb1ge hb2ge hq7e hq7 hdw1e hdv2e hr_le h00; omega
        · clear * - hbsum hcsum hcard ha10 ha20 hb1ge hb2ge hq7e hq7 hdw2e hdv1e hr_le h00; omega
  refine ⟨by clear * - hkb3 hkc2 hnot32; omega, fun heq => ?_⟩
  by_cases hkc2e : kc = 2
  · right; rw [hkc2e] at hkc_ms ⊢; clear * - hkc_ms; omega
  · have hkb3e : kb = 3 := by clear * - heq hkb3 hkc2 hkc2e; omega
    left; rw [hkb3e] at hkb_ms ⊢; clear * - hkb_ms; omega

private lemma h3_3C_hlo_p_non1_p7
    {q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hq7 : q ≤ 7) (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdw_le : dw ≤ hW - 1) (hdv1 : 1 ≤ dv) (hdv_le : dv ≤ hV - 1)
    (hdw3 : dw ≤ 3) (hdv3 : dv ≤ 3)
    (hdw3_imp : dw = 3 → hW = 5 ∧ hV = 3 ∧ dv = 1)
    (hdv3_imp : dv = 3 → hV = 5 ∧ hW = 3 ∧ dw = 1)
    (hm1_ok : 1 ≤ rB + rC ∨ (dw = 1 ∧ dv = 2) ∨ (dw = 2 ∧ dv = 1))
    (hno_00_34 : n1B = 0 → n1C = 0 → 1 ≤ rB + rC ∧ (hW = 3 → dw = 1) ∧ (hV = 3 → dv = 1))
    (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = 7 + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = 7 + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = 7 + q + remS)
    (hp_hiB : 7 ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hp_hiC : 7 ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1))
    (hleB : gcMinK (sp1List n1B b1 a1 hW) hW 7 ≤ b1 + a1)
    (hleC : gcMinK (sp1List n1C b2 a2 hV) hV 7 ≤ b2 + a2)
    (hp7_not_tight : q = 7 → ¬ (hW = 3 ∧ hV = 4 ∧ a1 = 0 ∧ a2 = 0 ∧ 3 ≤ b1 ∧ 2 ≤ b2))
    (hp7_not_tight' : q = 7 → ¬ (hW = 4 ∧ hV = 3 ∧ a1 = 0 ∧ a2 = 0 ∧ 2 ≤ b1 ∧ 3 ≤ b2)) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    gcMinK Lb hW 7 + gcMinK Lc hV 7 ≤ 4 ∧
    (gcMinK Lb hW 7 + gcMinK Lc hV 7 = 4 →
      7 < maxSum Lb (gcMinK Lb hW 7) + (hW - 1) ∨
      7 < maxSum Lc (gcMinK Lc hV 7) + (hV - 1)) := by
  dsimp only
  by_cases h34 : (hW = 3 ∧ hV = 4) ∨ (hW = 4 ∧ hV = 3)
  · rcases h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h3_3C_hlo_p_non1_p7_34 hq7 hdw1 hdw_le hdv1 hdv3 hdv3_imp hm1_ok hno_00_34
        hr_le hcard hbsum hcsum hp_hiB hp_hiC hleB hleC hp7_not_tight
    · have hsym := h3_3C_hlo_p_non1_p7_34 hq7 hdv1 hdv_le hdw1 hdw3 hdw3_imp
        (by rcases hm1_ok with h | h | h
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
            · exact Or.inr (Or.inl ⟨h.2, h.1⟩))
        (fun hC hB => by
          have ⟨h1, h2, h3⟩ := hno_00_34 hB hC
          exact ⟨by omega, h3, h2⟩)
        (by omega) (by clear * - hcard; omega) hcsum hbsum hp_hiC hp_hiB hleC hleB
        (fun hq ⟨_, _, ha2, ha1, hb2, hb1⟩ => hp7_not_tight' hq ⟨rfl, rfl, ha1, ha2, hb1, hb2⟩)
      dsimp only at hsym
      exact ⟨by clear * - hsym; omega, fun heq => (hsym.2 (by clear * - heq; omega)).symm⟩
  · set Lb := sp1List n1B b1 a1 hW
    set Lc := sp1List n1C b2 a2 hV
    set kb := gcMinK Lb hW 7
    set kc := gcMinK Lc hV 7
    have hkb_bd : 1 ≤ kb → kb * (hW - 1) < 7 := fun h => sp1List_gcMinK_le_non1_bound hW3 hp_hiB h hleB
    have hkc_bd : 1 ≤ kc → kc * (hV - 1) < 7 := fun h => sp1List_gcMinK_le_non1_bound hV3 hp_hiC h hleC
    have hkb_ms : kb * (hW - 1) ≤ maxSum Lb kb := sp1List_maxSum_ge_non1 hW3 hleB
    have hkc_ms : kc * (hV - 1) ≤ maxSum Lc kc := sp1List_maxSum_ge_non1 hV3 hleC
    by_cases hW4 : 4 ≤ hW
    · by_cases hV4 : 4 ≤ hV
      · have hkb2 : kb ≤ 2 := h3_le_of_mul_lt hkb_bd (by clear * - hW4; omega : 3 ≤ hW - 1) (by omega)
        have hkc2 : kc ≤ 2 := h3_le_of_mul_lt hkc_bd (by clear * - hV4; omega : 3 ≤ hV - 1) (by omega)
        refine ⟨by clear * - hkb2 hkc2; omega, fun heq => ?_⟩
        left; have hkb2e : kb = 2 := by clear * - heq hkb2 hkc2; omega
        rw [hkb2e] at hkb_ms ⊢; clear * - hkb_ms hW4; omega
      · have hV3e : hV = 3 := by clear * - hV3 hV4; omega
        have hW5 : 5 ≤ hW := by clear * - hW4 hV3e h34; omega
        have hkb1 : kb ≤ 1 := h3_le_of_mul_lt hkb_bd (by clear * - hW5; omega : 4 ≤ hW - 1) (by omega)
        have hkc3 : kc ≤ 3 := h3_le_of_mul_lt hkc_bd (by clear * - hV3e; omega : 2 ≤ hV - 1) (by omega)
        refine ⟨by clear * - hkb1 hkc3; omega, fun heq => ?_⟩
        left; have hkb1e : kb = 1 := by clear * - heq hkb1 hkc3; omega
        rw [hkb1e] at hkb_ms ⊢; clear * - hkb_ms hW5; omega
    · have hW3e : hW = 3 := by clear * - hW3 hW4; omega
      have hV5 : 5 ≤ hV := by clear * - hW3e hV3 hwv7 h34; omega
      have hkb3 : kb ≤ 3 := h3_le_of_mul_lt hkb_bd (by clear * - hW3e; omega : 2 ≤ hW - 1) (by omega)
      have hkc1 : kc ≤ 1 := h3_le_of_mul_lt hkc_bd (by clear * - hV5; omega : 4 ≤ hV - 1) (by omega)
      refine ⟨by clear * - hkb3 hkc1; omega, fun heq => ?_⟩
      right; have hkc1e : kc = 1 := by clear * - heq hkb3 hkc1; omega
      rw [hkc1e] at hkc_ms ⊢; clear * - hkc_ms hV5; omega

/-- Helper: prove `hlo(p) ∧ hleft_ok(p)` at `f₀ = p` (`7 ≤ p`) after `q ≤ 7` failed `q`
    (so `hW ≤ 5 ∧ hV ≤ 5` and `dw ≤ 3, dv ≤ 3`, with `dw = 3 → hV = 3 ∧ dv = 1` and symmetrically). -/
private lemma h3_3C_gc_hlo_p_of_qfail
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hq7 : q ≤ 7) (_hqp : q ≤ p)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdw_le : dw ≤ hW - 1)
    (hdv1 : 1 ≤ dv) (hdv_le : dv ≤ hV - 1)
    (hdw3 : dw ≤ 3) (hdv3 : dv ≤ 3)
    (hdw3_imp : dw = 3 → hW = 5 ∧ hV = 3 ∧ dv = 1)
    (hdv3_imp : dv = 3 → hV = 5 ∧ hW = 3 ∧ dw = 1)
    (hm1_ok : 1 ≤ rB + rC ∨ (dw = 1 ∧ dv = 2) ∨ (dw = 2 ∧ dv = 1))
    (hno_00_34 : n1B = 0 → n1C = 0 → 1 ≤ rB + rC ∧ (hW = 3 → dw = 1) ∧ (hV = 3 → dv = 1))
    (hp_le_sumB : dw + rB ≤ q + remS - 1) (hp_le_sumC : dv + rC ≤ q + remS - 1)
    (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnon1_B : 1 ≤ b1 + a1) (hnon1_C : 1 ≤ b2 + a2)
    (hnotB : 1 ≤ n1B ∨ 1 ≤ b1) (hnotC : 1 ≤ n1C ∨ 1 ≤ b2)
    (hp_hiB : p ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hp_hiC : p ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1))
    (hp7_not_tight : p = 7 → q = 7 → ¬ (hW = 3 ∧ hV = 4 ∧ a1 = 0 ∧ a2 = 0 ∧ 3 ≤ b1 ∧ 2 ≤ b2))
    (hp7_not_tight' : p = 7 → q = 7 → ¬ (hW = 4 ∧ hV = 3 ∧ a1 = 0 ∧ a2 = 0 ∧ 2 ≤ b1 ∧ 3 ≤ b2)) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    gcMinK Lb hW p + gcMinK Lc hV p ≤ p - 3 ∧
    (gcMinK Lb hW p + gcMinK Lc hV p = p - 3 →
      p < maxSum Lb (gcMinK Lb hW p) + (hW - 1) ∨
      p < maxSum Lc (gcMinK Lc hV p) + (hV - 1)) := by
  dsimp only
  have hm1_dw3 : dw = 3 → 1 ≤ rB + rC := fun h3 => by
    rcases hm1_ok with h | ⟨h1, _⟩ | ⟨h1, _⟩; exact h; omega; omega
  have hm1_dv3 : dv = 3 → 1 ≤ rB + rC := fun h3 => by
    rcases hm1_ok with h | ⟨_, h2⟩ | ⟨_, h2⟩; exact h; omega; omega
  by_cases hgtB : b1 + a1 < gcMinK (sp1List n1B b1 a1 hW) hW p
  · exact h3_3C_hlo_p_run1_side hp7 hq4 hW3 hV3 hdw3 hdv3 hdw3_imp hdv3_imp hm1_dw3 hp_le_sumB
      hcard hbsum hcsum hnon1_C hnotC hp_hiB hp_hiC hgtB
  by_cases hgtC : b2 + a2 < gcMinK (sp1List n1C b2 a2 hV) hV p
  · have hsym := h3_3C_hlo_p_run1_side hp7 hq4 hV3 hW3 hdv3 hdw3 hdv3_imp hdw3_imp
      (fun h => by have := hm1_dv3 h; omega) hp_le_sumC
      (by clear * - hcard; omega) hcsum hbsum hnon1_B hnotB hp_hiC hp_hiB hgtC
    dsimp only at hsym
    exact ⟨by clear * - hsym; omega, fun heq => (hsym.2 (by clear * - heq; omega)).symm⟩
  by_cases hp8 : 8 ≤ p
  · have har := h3_3C_hlo_non1_ge8 hp8 hW3 hV3 hwv7
      (fun h => sp1List_gcMinK_le_non1_bound hW3 hp_hiB h (by clear * - hgtB; omega))
      (fun h => sp1List_gcMinK_le_non1_bound hV3 hp_hiC h (by clear * - hgtC; omega))
    refine ⟨har.1, fun heq => ?_⟩
    rcases har.2 heq with ⟨_, hlt⟩ | ⟨_, hlt⟩ | ⟨h0, hlt⟩ | ⟨h0, hlt⟩
    · left; have hge := sp1List_maxSum_ge_non1 (n1 := n1B) (b1 := b1) (a1 := a1) (W := hW)
        (k := gcMinK (sp1List n1B b1 a1 hW) hW p) hW3 (by clear * - hgtB; omega)
      clear * - hge hlt; omega
    · right; have hge := sp1List_maxSum_ge_non1 (n1 := n1C) (b1 := b2) (a1 := a2) (W := hV)
        (k := gcMinK (sp1List n1C b2 a2 hV) hV p) hV3 (by clear * - hgtC; omega)
      clear * - hge hlt; omega
    · left; rw [h0]; simp [maxSum]; clear * - hlt; omega
    · right; rw [h0]; simp [maxSum]; clear * - hlt; omega
  · have hp7e : p = 7 := by clear * - hp7 hp8; omega
    subst hp7e
    exact h3_3C_hlo_p_non1_p7 hq7 hW3 hV3 hwv7 hdw1 hdw_le hdv1 hdv_le hdw3 hdv3 hdw3_imp hdv3_imp
      hm1_ok hno_00_34 hr_le hcard hbsum hcsum hp_hiB hp_hiC (by clear * - hgtB; omega)
      (by clear * - hgtC; omega) (hp7_not_tight rfl) (hp7_not_tight' rfl)

private lemma h3_3C_hhi_p_non1_arith_q4 {hW hV dw dv rB rC tB tC kb' kc' : ℕ}
    (hr_le : rB + rC ≤ 1) (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdv1 : 1 ≤ dv) (_hdwv3 : 3 ≤ dw + dv)
    (htB_eq : tB = 4 - dw - rB) (htC_eq : tC = 4 - dv - rC)
    (htB_le : tB ≤ 3) (htC_le : tC ≤ 3) (ht_sum : tB + tC ≤ 5 - (rB + rC))
    (hkb : 1 ≤ kb' → kb' * (hW - 1) < tB) (hkc : 1 ≤ kc' → kc' * (hV - 1) < tC)
    (hno_q4_badB : ¬ (4 = 4 ∧ hW = 3 ∧ dw = 1 ∧ rB = 0 ∧ rC = 1))
    (hno_q4_badC : ¬ (4 = 4 ∧ hV = 3 ∧ dv = 1 ∧ rC = 0 ∧ rB = 1)) :
    kb' + kc' ≤ 4 - 3 - (rB + rC) ∧
    (kb' + kc' = 4 - 3 - (rB + rC) →
      tB < kb' * (hW - 1) + (hW - 1) ∨ tC < kc' * (hV - 1) + (hV - 1)) := by
  by_cases hW4 : 4 ≤ hW
  · have hkb0 : kb' = 0 := Nat.eq_zero_of_le_zero (h3_le_of_mul_lt hkb (by clear * - hW4; omega : 3 ≤ hW - 1) (by clear * - htB_le; omega))
    by_cases hkc0 : kc' = 0
    · refine ⟨by clear * - hkb0 hkc0; omega, fun heq => ?_⟩
      by_cases htB2 : tB ≤ 2
      · left; rw [hkb0]; clear * - htB2 hW4; omega
      · right; rw [hkc0]; clear * - htB2 ht_sum hV3 hkb0 hkc0 heq; omega
    · have hkc1 : kc' = 1 ∧ hV = 3 ∧ tC = 3 := by
        have h1 := hkc (by clear * - hkc0; omega)
        have hle : kc' ≤ 1 := h3_le_of_mul_lt hkc (by clear * - hV3; omega : 2 ≤ hV - 1) (by clear * - htC_le; omega)
        have hkc1e : kc' = 1 := by clear * - hle hkc0; omega
        rw [hkc1e, one_mul] at h1; clear * - hkc1e h1 htC_le hV3; omega
      have hdv1e : dv = 1 ∧ rC = 0 := by clear * - htC_eq hkc1 hdv1; omega
      by_cases hrB1 : rB = 1
      · exact absurd ⟨rfl, hkc1.2.1, hdv1e.1, hdv1e.2, hrB1⟩ hno_q4_badC
      · refine ⟨by clear * - hkb0 hkc1 hdv1e hrB1 hr_le; omega,
          fun _ => Or.inr (by rw [hkc1.1, hkc1.2.1, hkc1.2.2]; decide)⟩
  · have hW3e : hW = 3 := by clear * - hW3 hW4; omega
    have hV4 : 4 ≤ hV := by clear * - hwv7 hW3e; omega
    have hkc0 : kc' = 0 := Nat.eq_zero_of_le_zero (h3_le_of_mul_lt hkc (by clear * - hV4; omega : 3 ≤ hV - 1) (by clear * - htC_le; omega))
    by_cases hkb0 : kb' = 0
    · refine ⟨by clear * - hkb0 hkc0; omega, fun heq => ?_⟩
      by_cases htC2 : tC ≤ 2
      · right; rw [hkc0]; clear * - htC2 hV4; omega
      · left; rw [hkb0]; clear * - htC2 ht_sum hW3 hkb0 hkc0 heq; omega
    · have hkb1 : kb' = 1 ∧ tB = 3 := by
        have h1 := hkb (by clear * - hkb0; omega); rw [hW3e] at h1; clear * - h1 htB_le hkb0; omega
      have hdw1e : dw = 1 ∧ rB = 0 := by clear * - htB_eq hkb1 hdw1; omega
      by_cases hrC1 : rC = 1
      · exact absurd ⟨rfl, hW3e, hdw1e.1, hdw1e.2, hrC1⟩ hno_q4_badB
      · refine ⟨by clear * - hkc0 hkb1 hdw1e hrC1 hr_le; omega,
          fun _ => Or.inl (by rw [hkb1.1, hW3e, hkb1.2]; decide)⟩

private lemma h3_3C_hhi_p_non1_arith_q5 {hW hV rB rC tB tC kb' kc' : ℕ}
    (hr_le : rB + rC ≤ 1) (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (htB_le : tB ≤ 4) (htC_le : tC ≤ 4) (ht_sum : tB + tC ≤ 7 - (rB + rC))
    (hkb : 1 ≤ kb' → kb' * (hW - 1) < tB) (hkc : 1 ≤ kc' → kc' * (hV - 1) < tC) :
    kb' + kc' ≤ 5 - 3 - (rB + rC) ∧
    (kb' + kc' = 5 - 3 - (rB + rC) →
      tB < kb' * (hW - 1) + (hW - 1) ∨ tC < kc' * (hV - 1) + (hV - 1)) := by
  by_cases hW4 : 4 ≤ hW
  · have hkb1 : kb' ≤ 1 := h3_le_of_mul_lt hkb (by clear * - hW4; omega : 3 ≤ hW - 1) (by clear * - htB_le; omega)
    have hkc1 : kc' ≤ 1 := h3_le_of_mul_lt hkc (by clear * - hV3; omega : 2 ≤ hV - 1) (by clear * - htC_le; omega)
    have hnot11 : rB + rC = 1 → ¬ (kb' = 1 ∧ kc' = 1) := by
      rintro hr1 ⟨h1, h2⟩
      have hb := hkb (by clear * - h1; omega); have hc := hkc (by clear * - h2; omega)
      rw [h1, one_mul] at hb; rw [h2, one_mul] at hc; clear * - hb hc ht_sum hr1 hW4 hV3; omega
    refine ⟨by by_cases hr1 : rB + rC = 1
               · have := hnot11 hr1; clear * - this hkb1 hkc1 hr1; omega
               · clear * - hkb1 hkc1 hr_le hr1; omega, fun heq => ?_⟩
    by_cases hkb1e : kb' = 1
    · left; rw [hkb1e]; clear * - htB_le hW4; omega
    · have hkb0 : kb' = 0 := by clear * - hkb1 hkb1e; omega
      have hkc1e : kc' = 1 := by clear * - heq hkb0 hkc1 hr_le; omega
      by_cases htB2 : tB ≤ 2
      · left; rw [hkb0]; clear * - htB2 hW4; omega
      · right; rw [hkc1e]; clear * - htB2 ht_sum hV3 heq hkb0 hkc1e; omega
  · have hV4 : 4 ≤ hV := by clear * - hwv7 hW4; omega
    have hkb1 : kb' ≤ 1 := h3_le_of_mul_lt hkb (by clear * - hW3; omega : 2 ≤ hW - 1) (by clear * - htB_le; omega)
    have hkc1 : kc' ≤ 1 := h3_le_of_mul_lt hkc (by clear * - hV4; omega : 3 ≤ hV - 1) (by clear * - htC_le; omega)
    have hnot11 : rB + rC = 1 → ¬ (kb' = 1 ∧ kc' = 1) := by
      rintro hr1 ⟨h1, h2⟩
      have hb := hkb (by clear * - h1; omega); have hc := hkc (by clear * - h2; omega)
      rw [h1, one_mul] at hb; rw [h2, one_mul] at hc; clear * - hb hc ht_sum hr1 hW3 hV4; omega
    refine ⟨by by_cases hr1 : rB + rC = 1
               · have := hnot11 hr1; clear * - this hkb1 hkc1 hr1; omega
               · clear * - hkb1 hkc1 hr_le hr1; omega, fun heq => ?_⟩
    by_cases hkc1e : kc' = 1
    · right; rw [hkc1e]; clear * - htC_le hV4; omega
    · have hkc0 : kc' = 0 := by clear * - hkc1 hkc1e; omega
      have hkb1e : kb' = 1 := by clear * - heq hkc0 hkb1 hr_le; omega
      by_cases htC2 : tC ≤ 2
      · right; rw [hkc0]; clear * - htC2 hV4; omega
      · left; rw [hkb1e]; clear * - htC2 ht_sum hW3 heq hkc0 hkb1e; omega

private lemma h3_3C_hhi_p_non1_arith_q6 {hW hV rB rC tB tC kb' kc' : ℕ}
    (hr_le : rB + rC ≤ 1) (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (htB_le : tB ≤ 5) (htC_le : tC ≤ 5) (ht_sum : tB + tC ≤ 9 - (rB + rC))
    (hkb : 1 ≤ kb' → kb' * (hW - 1) < tB) (hkc : 1 ≤ kc' → kc' * (hV - 1) < tC) :
    kb' + kc' ≤ 6 - 3 - (rB + rC) ∧
    (kb' + kc' = 6 - 3 - (rB + rC) →
      tB < kb' * (hW - 1) + (hW - 1) ∨ tC < kc' * (hV - 1) + (hV - 1)) := by
  by_cases hW4 : 4 ≤ hW
  · have hkb1 : kb' ≤ 1 := h3_le_of_mul_lt hkb (by clear * - hW4; omega : 3 ≤ hW - 1) (by clear * - htB_le; omega)
    have hkc2 : kc' ≤ 2 := h3_le_of_mul_lt hkc (by clear * - hV3; omega : 2 ≤ hV - 1) (by clear * - htC_le; omega)
    have hnot12 : rB + rC = 1 → ¬ (kb' = 1 ∧ kc' = 2) := by
      rintro hr1 ⟨h1, h2⟩
      have hb := hkb (by clear * - h1; omega); have hc := hkc (by clear * - h2; omega)
      rw [h1, one_mul] at hb; rw [h2] at hc; clear * - hb hc ht_sum hr1 hW4 hV3; omega
    refine ⟨by by_cases hr1 : rB + rC = 1
               · have := hnot12 hr1; clear * - this hkb1 hkc2 hr1; omega
               · clear * - hkb1 hkc2 hr_le hr1; omega, fun heq => ?_⟩
    by_cases hkb1e : kb' = 1
    · left; rw [hkb1e]; clear * - htB_le hW4; omega
    · right; have hkc2e : kc' = 2 := by clear * - heq hkb1 hkb1e hkc2 hr_le; omega
      rw [hkc2e]; clear * - htC_le hV3; omega
  · have hV4 : 4 ≤ hV := by clear * - hwv7 hW4; omega
    have hkb2 : kb' ≤ 2 := h3_le_of_mul_lt hkb (by clear * - hW3; omega : 2 ≤ hW - 1) (by clear * - htB_le; omega)
    have hkc1 : kc' ≤ 1 := h3_le_of_mul_lt hkc (by clear * - hV4; omega : 3 ≤ hV - 1) (by clear * - htC_le; omega)
    have hnot21 : rB + rC = 1 → ¬ (kb' = 2 ∧ kc' = 1) := by
      rintro hr1 ⟨h1, h2⟩
      have hb := hkb (by clear * - h1; omega); have hc := hkc (by clear * - h2; omega)
      rw [h1] at hb; rw [h2, one_mul] at hc; clear * - hb hc ht_sum hr1 hW3 hV4; omega
    refine ⟨by by_cases hr1 : rB + rC = 1
               · have := hnot21 hr1; clear * - this hkb2 hkc1 hr1; omega
               · clear * - hkb2 hkc1 hr_le hr1; omega, fun heq => ?_⟩
    by_cases hkc1e : kc' = 1
    · right; rw [hkc1e]; clear * - htC_le hV4; omega
    · left; have hkb2e : kb' = 2 := by clear * - heq hkc1 hkc1e hkb2 hr_le; omega
      rw [hkb2e]; clear * - htB_le hW3; omega

private lemma h3_3C_hhi_p_non1_arith_q7 {hW hV rB rC tB tC kb' kc' : ℕ}
    (hr_le : rB + rC ≤ 1) (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (htB_le : tB ≤ 6) (htC_le : tC ≤ 6) (ht_sum : tB + tC ≤ 11 - (rB + rC))
    (hkb : 1 ≤ kb' → kb' * (hW - 1) < tB) (hkc : 1 ≤ kc' → kc' * (hV - 1) < tC) :
    kb' + kc' ≤ 7 - 3 - (rB + rC) ∧
    (kb' + kc' = 7 - 3 - (rB + rC) →
      tB < kb' * (hW - 1) + (hW - 1) ∨ tC < kc' * (hV - 1) + (hV - 1)) := by
  by_cases hW4 : 4 ≤ hW
  · have hkb1 : kb' ≤ 1 := h3_le_of_mul_lt hkb (by clear * - hW4; omega : 3 ≤ hW - 1) (by clear * - htB_le; omega)
    have hkc2 : kc' ≤ 2 := h3_le_of_mul_lt hkc (by clear * - hV3; omega : 2 ≤ hV - 1) (by clear * - htC_le; omega)
    refine ⟨by clear * - hkb1 hkc2 hr_le; omega, fun heq => ?_⟩
    have h12 : kb' = 1 ∧ kc' = 2 ∧ rB + rC = 1 := by clear * - heq hkb1 hkc2 hr_le; omega
    have hc := hkc (by clear * - h12; omega); rw [h12.2.1] at hc
    left; rw [h12.1]; clear * - hc ht_sum h12 hW4 hV3; omega
  · have hV4 : 4 ≤ hV := by clear * - hwv7 hW4; omega
    have hkb2 : kb' ≤ 2 := h3_le_of_mul_lt hkb (by clear * - hW3; omega : 2 ≤ hW - 1) (by clear * - htB_le; omega)
    have hkc1 : kc' ≤ 1 := h3_le_of_mul_lt hkc (by clear * - hV4; omega : 3 ≤ hV - 1) (by clear * - htC_le; omega)
    refine ⟨by clear * - hkb2 hkc1 hr_le; omega, fun heq => ?_⟩
    have h21 : kb' = 2 ∧ kc' = 1 ∧ rB + rC = 1 := by clear * - heq hkb2 hkc1 hr_le; omega
    have hb := hkb (by clear * - h21; omega); rw [h21.1] at hb
    right; rw [h21.2.1]; clear * - hb ht_sum h21 hW3 hV4; omega

/-- Helper: finite arithmetic for unclamped `hhi(p)` when `4 ≤ q ≤ 7` and neither side runs into `1`s. -/
private lemma h3_3C_hhi_p_non1_arith {q hW hV dw dv rB rC tB tC kb' kc' : ℕ}
    (hq4 : 4 ≤ q) (hq7 : q ≤ 7) (hr_le : rB + rC ≤ 1)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdv1 : 1 ≤ dv) (_hdwv3 : 3 ≤ dw + dv)
    (htB_eq : tB = q - dw - rB) (htC_eq : tC = q - dv - rC)
    (hkb : 1 ≤ kb' → kb' * (hW - 1) < tB)
    (hkc : 1 ≤ kc' → kc' * (hV - 1) < tC)
    (hno_q4_badB : ¬ (q = 4 ∧ hW = 3 ∧ dw = 1 ∧ rB = 0 ∧ rC = 1))
    (hno_q4_badC : ¬ (q = 4 ∧ hV = 3 ∧ dv = 1 ∧ rC = 0 ∧ rB = 1)) :
    kb' + kc' ≤ q - 3 - (rB + rC) ∧
    (kb' + kc' = q - 3 - (rB + rC) →
      tB < kb' * (hW - 1) + (hW - 1) ∨ tC < kc' * (hV - 1) + (hV - 1)) := by
  have htB_le : tB ≤ q - 1 := by omega
  have htC_le : tC ≤ q - 1 := by omega
  have ht_sum : tB + tC ≤ 2 * q - 3 - (rB + rC) := by omega
  by_cases hq4e : q = 4
  · subst hq4e
    exact h3_3C_hhi_p_non1_arith_q4 hr_le hW3 hV3 hwv7 hdw1 hdv1 _hdwv3 htB_eq htC_eq htB_le htC_le ht_sum hkb hkc hno_q4_badB hno_q4_badC
  by_cases hq5e : q = 5
  · subst hq5e
    exact h3_3C_hhi_p_non1_arith_q5 hr_le hW3 hV3 hwv7 htB_le htC_le ht_sum hkb hkc
  by_cases hq6e : q = 6
  · subst hq6e
    exact h3_3C_hhi_p_non1_arith_q6 hr_le hW3 hV3 hwv7 htB_le htC_le ht_sum hkb hkc
  · have hq7e : q = 7 := by omega
    subst hq7e
    exact h3_3C_hhi_p_non1_arith_q7 hr_le hW3 hV3 hwv7 htB_le htC_le ht_sum hkb hkc

private lemma h3_3C_gc_hhi_p_clamped
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 d_hi : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV)
    (hdv1 : 1 ≤ dv) (hdv_le : dv ≤ hV - 1) (hr_le : rB + rC ≤ 1)
    (hdw3 : dw ≤ 3) (hdw3_imp : dw = 3 → hW = 5 ∧ hV = 3 ∧ dv = 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnon1_C : 1 ≤ b2 + a2)
    (hno_q4_badC : ¬ (q = 4 ∧ hV = 3 ∧ dv = 1 ∧ rC = 0 ∧ rB = 1))
    (hp_le_dhi : p ≤ d_hi) (hdhi_le : d_hi ≤ p + remS)
    (hclB : d_hi = (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hdhi_C : d_hi ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1)) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    p - 3 ≤ gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi ∧
    minSum Lb (gcMaxK Lb hW d_hi) + 1 < d_hi := by
  intro Lb Lc
  change d_hi = Lb.sum + (hW - 1) at hclB
  change d_hi ≤ Lc.sum + (hV - 1) at hdhi_C
  have hLb_len : Lb.length = n1B + b1 + a1 := sp1List_length n1B b1 a1 hW
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hLb_sum : Lb.sum = n1B + b1 * (hW - 1) + a1 * hW := sp1List_sum n1B b1 a1 hW
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  have htB_eq : Lb.sum + hW - d_hi = 1 := by clear * - hclB hW3; omega
  have hkb0 : gcMinK Lb hW (Lb.sum + hW - d_hi) = 0 := by
    rw [htB_eq]
    have hsp := gcMinK_spec (L := Lb) (w := hW) (t := 1) (by clear * - hW3; omega)
    by_contra hne
    have h0 := hsp.2.2 0 (by clear * - hne; omega)
    simp [maxSum] at h0; clear * - h0 hW3; omega
  set tC := Lc.sum + hV - d_hi
  have htC_hi : tC ≤ Lc.sum + (hV - 1) := by clear * - hp_le_dhi hp7 hV3; omega
  set kc' := gcMinK Lc hV tC
  have hkc'_le : kc' ≤ Lc.length := (gcMinK_spec (L := Lc) (w := hV) (t := tC) htC_hi).1
  have hkc_bd : kc' ≤ q - 3 - (rB + rC) := by
    by_cases hdwq : dw + rB ≤ q - 1
    · have hdhi_eq : d_hi = p + remS := by clear * - hclB hbsum hLb_sum hdwq hdhi_le hW3 hq4; omega
      have htC_eq : tC = q - dv - rC := by clear * - hdhi_eq hcsum hLc_sum hdhi_C hV3; omega
      by_cases hkc0 : kc' = 0
      · clear * - hkc0 hq4 hr_le; omega
      · by_cases hgtC : b2 + a2 < kc'
        · have hbd : kc' + (b2 * (hV - 2) + a2 * (hV - 1) + hV) ≤ tC + 1 :=
            sp1List_gcMinK_gt_non1_bound hV3 htC_hi hgtC
          have hLC4 : 4 ≤ b2 * (hV - 2) + a2 * (hV - 1) + hV := by
            rcases (show 1 ≤ b2 ∨ 1 ≤ a2 by clear * - hnon1_C; omega) with hb | ha
            · have : 1 * (hV - 2) ≤ b2 * (hV - 2) := Nat.mul_le_mul_right _ hb; clear * - this hV3; omega
            · have : 1 * (hV - 1) ≤ a2 * (hV - 1) := Nat.mul_le_mul_right _ ha; clear * - this hV3; omega
          clear * - hbd hLC4 htC_eq hV3 hdv1 hr_le hq4 hkc0; omega
        · have hkc_pos : 1 ≤ kc' := by clear * - hkc0; omega
          have hkc_le_non1 : kc' ≤ b2 + a2 := by clear * - hgtC; omega
          have hbd : kc' * (hV - 1) < tC :=
            sp1List_gcMinK_le_non1_bound hV3 htC_hi hkc_pos hkc_le_non1
          have h2kc : 2 * kc' < tC :=
            lt_of_le_of_lt (by simpa [mul_comm] using Nat.mul_le_mul_left kc' (by clear * - hV3; omega : 2 ≤ hV - 1)) hbd
          by_cases hq4e : q = 4
          · subst hq4e
            have hkc1e : kc' = 1 := by clear * - h2kc htC_eq hdv1 hkc0; omega
            rw [hkc1e, one_mul] at hbd
            have hcond : hV = 3 ∧ dv = 1 ∧ rC = 0 := by clear * - hbd htC_eq hV3 hdv1 hdv_le hr_le; omega
            by_cases hrB1 : rB = 1
            · exact absurd ⟨rfl, hcond.1, hcond.2.1, hcond.2.2, hrB1⟩ hno_q4_badC
            · clear * - hkc1e hr_le hrB1 hcond; omega
          · clear * - h2kc htC_eq hdv1 hr_le hq4 hq4e hkc0; omega
    · have hq4e : q = 4 ∧ dw = 3 ∧ rB = 1 ∧ rC = 0 := by clear * - hdwq hdw3 hr_le hq4; omega
      rcases hdw3_imp hq4e.2.1 with ⟨_, hV3e, hdv1e⟩
      exact absurd ⟨hq4e.1, hV3e, hdv1e, hq4e.2.2.2, hq4e.2.2.1⟩ hno_q4_badC
  have hmaxB : gcMaxK Lb hW d_hi = Lb.length := by unfold gcMaxK; rw [hkb0, Nat.sub_zero]
  have hmaxC : gcMaxK Lc hV d_hi = Lc.length - kc' := rfl
  refine ⟨?_, ?_⟩
  · rw [hmaxB, hmaxC]; clear * - hkc_bd hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega
  · rw [hmaxB]
    have hms : minSum Lb Lb.length = Lb.sum := by simp [minSum]
    rw [hms, hclB]; clear * - hW3; omega

private lemma h3_3C_gc_hhi_p_run1_side
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hq7 : q ≤ 7)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdw_le : dw ≤ hW - 1) (hdwv3 : 3 ≤ dw + dv) (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnon1_B : 1 ≤ b1 + a1) (hnon1_C : 1 ≤ b2 + a2)
    (hdhi_B : p + remS ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1))
    (hdhi_C : p + remS ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1))
    (hgtB : b1 + a1 < gcMinK (sp1List n1B b1 a1 hW) hW ((sp1List n1B b1 a1 hW).sum + hW - (p + remS))) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    let d_hi := p + remS
    p - 3 ≤ gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi ∧
    (gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi = p - 3 →
      minSum Lc (gcMaxK Lc hV d_hi) + 1 < d_hi) := by
  intro Lb Lc d_hi
  change d_hi ≤ Lb.sum + (hW - 1) at hdhi_B
  change d_hi ≤ Lc.sum + (hV - 1) at hdhi_C
  have hLb_len : Lb.length = n1B + b1 + a1 := sp1List_length n1B b1 a1 hW
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hLb_sum : Lb.sum = n1B + b1 * (hW - 1) + a1 * hW := sp1List_sum n1B b1 a1 hW
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  set tB := Lb.sum + hW - d_hi
  set tC := Lc.sum + hV - d_hi
  have htB_lo : 1 ≤ tB := by clear * - hdhi_B hW3; omega
  have htC_lo : 1 ≤ tC := by clear * - hdhi_C hV3; omega
  have htB_hi : tB ≤ Lb.sum + (hW - 1) := by clear * - hp7 hW3; omega
  have htC_hi : tC ≤ Lc.sum + (hV - 1) := by clear * - hp7 hV3; omega
  have htB_eq : tB = q - dw - rB := by clear * - hbsum hLb_sum htB_lo; omega
  have htC_eq : tC = q - dv - rC := by clear * - hcsum hLc_sum htC_lo; omega
  set kb' := gcMinK Lb hW tB
  set kc' := gcMinK Lc hV tC
  have hkb'_le : kb' ≤ Lb.length := (gcMinK_spec (L := Lb) (w := hW) (t := tB) htB_hi).1
  have hkc'_le : kc' ≤ Lc.length := (gcMinK_spec (L := Lc) (w := hV) (t := tC) htC_hi).1
  have hmaxB : gcMaxK Lb hW d_hi = Lb.length - kb' := rfl
  have hmaxC : gcMaxK Lc hV d_hi = Lc.length - kc' := rfl
  set LB := b1 * (hW - 2) + a1 * (hW - 1) + hW with hLB_def
  have hbd : kb' + LB ≤ tB + 1 := sp1List_gcMinK_gt_non1_bound hW3 htB_hi hgtB
  have hW3e : hW = 3 := by
    by_contra h4
    have hLB6 : 6 ≤ LB := by
      rcases (show 1 ≤ b1 ∨ 1 ≤ a1 by clear * - hnon1_B; omega) with hb | ha
      · have : 1 * (hW - 2) ≤ b1 * (hW - 2) := Nat.mul_le_mul_right _ hb; clear * - this h4 hW3 hLB_def; omega
      · have : 1 * (hW - 1) ≤ a1 * (hW - 1) := Nat.mul_le_mul_right _ ha; clear * - this h4 hW3 hLB_def; omega
    clear * - hbd hLB6 hgtB hnon1_B htB_eq hdw1 hq7; omega
  have hmul_b : b1 * (hW - 1) = b1 * (hW - 2) + b1 := by
    nth_rw 1 [show hW - 1 = (hW - 2) + 1 by omega]; rw [mul_add, mul_one]
  have hmul_a : a1 * hW = a1 * (hW - 1) + a1 := by
    nth_rw 1 [show hW = (hW - 1) + 1 by omega]; rw [mul_add, mul_one]
  have hLc_eq : Lc.length + 6 + remS + rC = LB + dw := by
    clear * - hcard hbsum hLc_len hmul_b hmul_a hq4 hp7 hLB_def; omega
  have hLB5 : 5 ≤ LB := by clear * - hLc_eq hLc_len hnon1_C hdw_le hW3e; omega
  have hq7e : q = 7 ∧ dw = 1 ∧ rB = 0 ∧ kb' = 2 := by
    clear * - hbd hLB5 hgtB hnon1_B htB_eq hdw1 hq7; omega
  have hV4 : 4 ≤ hV := by clear * - hW3e hwv7; omega
  have htC_le5 : tC ≤ 5 - rC := by clear * - htC_eq hq7e hdwv3; omega
  have hkc_le_non1 : kc' ≤ b2 + a2 := by
    by_contra hgtC
    have hgtC' : b2 + a2 < kc' := by clear * - hgtC; omega
    have hbdC : kc' + (b2 * (hV - 2) + a2 * (hV - 1) + hV) ≤ tC + 1 :=
      sp1List_gcMinK_gt_non1_bound hV3 htC_hi hgtC'
    have hLC6 : 6 ≤ b2 * (hV - 2) + a2 * (hV - 1) + hV := by
      rcases (show 1 ≤ b2 ∨ 1 ≤ a2 by clear * - hnon1_C; omega) with hb | ha
      · have : 1 * (hV - 2) ≤ b2 * (hV - 2) := Nat.mul_le_mul_right _ hb; clear * - this hV4; omega
      · have : 1 * (hV - 1) ≤ a2 * (hV - 1) := Nat.mul_le_mul_right _ ha; clear * - this hV4; omega
    clear * - hbdC hLC6 hgtC' hnon1_C htC_le5; omega
  have hkc1 : kc' ≤ 1 := h3_le_of_mul_lt
    (fun h => sp1List_gcMinK_le_non1_bound hV3 htC_hi h hkc_le_non1)
    (by clear * - hV4; omega : 3 ≤ hV - 1) (by clear * - htC_le5; omega)
  refine ⟨by rw [hmaxB, hmaxC]; clear * - hq7e hkc1 hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hr_le; omega,
    fun heq => ?_⟩
  rw [hmaxB, hmaxC] at heq
  rw [hmaxC]
  have hkc1e : kc' = 1 := by clear * - heq hq7e hkc1 hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hr_le; omega
  have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - kc') (by omega)
  rw [show Lc.length - (Lc.length - kc') = kc' by clear * - hkc'_le; omega] at hcc
  have hms : kc' * (hV - 1) ≤ maxSum Lc kc' :=
    sp1List_maxSum_ge_non1 (n1 := n1C) (b1 := b2) (a1 := a2) (W := hV) (k := kc') hV3 hkc_le_non1
  rw [hkc1e] at hms hcc ⊢; clear * - hms hcc htC_lo htC_le5 hV4 hp7; omega

/-- Helper: prove `p ≤ d_hi ∧ hhi(p) ∧ hright_ok(p)` at `f₀ = p` after `q ≤ 7` failed `q`. -/
private lemma h3_3C_gc_hhi_p_of_qfail
    {p q remS hW hV dw dv rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hq7 : q ≤ 7) (_hqp : q ≤ p)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hdw1 : 1 ≤ dw) (hdw_le : dw ≤ hW - 1)
    (hdv1 : 1 ≤ dv) (hdv_le : dv ≤ hV - 1)
    (hdwv3 : 3 ≤ dw + dv) (hr_le : rB + rC ≤ 1)
    (hdw3 : dw ≤ 3) (hdv3 : dv ≤ 3)
    (hdw3_imp : dw = 3 → hW = 5 ∧ hV = 3 ∧ dv = 1)
    (hdv3_imp : dv = 3 → hV = 5 ∧ hW = 3 ∧ dw = 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + dw = p + q + remS)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + dv = p + q + remS)
    (hnon1_B : 1 ≤ b1 + a1) (hnon1_C : 1 ≤ b2 + a2)
    (hno_q4_badB : ¬ (q = 4 ∧ hW = 3 ∧ dw = 1 ∧ rB = 0 ∧ rC = 1))
    (hno_q4_badC : ¬ (q = 4 ∧ hV = 3 ∧ dv = 1 ∧ rC = 0 ∧ rB = 1))
    (hp_le_sumB : dw + rB ≤ q + remS - 1)
    (hp_le_sumC : dv + rC ≤ q + remS - 1) :
    let Lb := sp1List n1B b1 a1 hW
    let Lc := sp1List n1C b2 a2 hV
    let d_hi := min (p + remS) (min (Lb.sum + (hW - 1)) (Lc.sum + (hV - 1)))
    p ≤ d_hi ∧
    p - 3 ≤ gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi ∧
    (gcMaxK Lb hW d_hi + gcMaxK Lc hV d_hi = p - 3 →
      minSum Lb (gcMaxK Lb hW d_hi) + 1 < d_hi ∨
      minSum Lc (gcMaxK Lc hV d_hi) + 1 < d_hi ∨
      (p < d_hi ∧ p - 3 ≤ gcMaxK Lb hW (d_hi - 1) + gcMaxK Lc hV (d_hi - 1))) := by
  intro Lb Lc d_hi
  have hLb_len : Lb.length = n1B + b1 + a1 := sp1List_length n1B b1 a1 hW
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hLb_sum : Lb.sum = n1B + b1 * (hW - 1) + a1 * hW := sp1List_sum n1B b1 a1 hW
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  have hp_le_dhi : p ≤ d_hi := by
    simp only [d_hi, le_min_iff]
    exact ⟨by omega, by clear * - hbsum hLb_sum hp_le_sumB hq4 hW3; omega,
      by clear * - hcsum hLc_sum hp_le_sumC hq4 hV3; omega⟩
  have hd_hi_1 : d_hi ≤ p + remS := min_le_left _ _
  have hd_hi_2 : d_hi ≤ Lb.sum + (hW - 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd_hi_3 : d_hi ≤ Lc.sum + (hV - 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨hp_le_dhi, ?_⟩
  by_cases hclB : d_hi = Lb.sum + (hW - 1)
  · have hres := h3_3C_gc_hhi_p_clamped hp7 hq4 hW3 hV3 hdv1 hdv_le hr_le hdw3 hdw3_imp
      hcard hbsum hcsum hnon1_C hno_q4_badC hp_le_dhi hd_hi_1 hclB hd_hi_3
    exact ⟨hres.1, fun _ => Or.inl hres.2⟩
  by_cases hclC : d_hi = Lc.sum + (hV - 1)
  · have hres : p - 3 ≤ gcMaxK Lc hV d_hi + gcMaxK Lb hW d_hi ∧
        minSum Lc (gcMaxK Lc hV d_hi) + 1 < d_hi :=
      h3_3C_gc_hhi_p_clamped hp7 hq4 hV3 hW3 hdw1 hdw_le (by clear * - hr_le; omega)
        hdv3 hdv3_imp (by clear * - hcard; omega) hcsum hbsum hnon1_B hno_q4_badB
        hp_le_dhi hd_hi_1 hclC hd_hi_2
    exact ⟨by clear * - hres; omega, fun _ => Or.inr (Or.inl hres.2)⟩
  have hdhi_eq : d_hi = p + remS := by
    have h1 : d_hi = p + remS ∨ d_hi = Lb.sum + (hW - 1) ∨ d_hi = Lc.sum + (hV - 1) := by
      simp only [d_hi]
      rcases min_choice (p + remS) (min (Lb.sum + (hW - 1)) (Lc.sum + (hV - 1))) with h | h
      · exact Or.inl h
      · rcases min_choice (Lb.sum + (hW - 1)) (Lc.sum + (hV - 1)) with h2 | h2
        · exact Or.inr (Or.inl (h.trans h2))
        · exact Or.inr (Or.inr (h.trans h2))
    rcases h1 with h | h | h
    · exact h
    · exact absurd h hclB
    · exact absurd h hclC
  rw [hdhi_eq] at hd_hi_2 hd_hi_3 ⊢
  by_cases hgtB : b1 + a1 < gcMinK Lb hW (Lb.sum + hW - (p + remS))
  · have hres := h3_3C_gc_hhi_p_run1_side hp7 hq4 hq7 hW3 hV3 hwv7 hdw1 hdw_le hdwv3 hr_le
      hcard hbsum hcsum hnon1_B hnon1_C hd_hi_2 hd_hi_3 hgtB
    exact ⟨hres.1, fun heq => Or.inr (Or.inl (hres.2 heq))⟩
  by_cases hgtC : b2 + a2 < gcMinK Lc hV (Lc.sum + hV - (p + remS))
  · have hres : p - 3 ≤ gcMaxK Lc hV (p + remS) + gcMaxK Lb hW (p + remS) ∧
        (gcMaxK Lc hV (p + remS) + gcMaxK Lb hW (p + remS) = p - 3 →
          minSum Lb (gcMaxK Lb hW (p + remS)) + 1 < p + remS) :=
      h3_3C_gc_hhi_p_run1_side hp7 hq4 hq7 hV3 hW3 (by clear * - hwv7; omega)
        hdv1 hdv_le (by clear * - hdwv3; omega) (by clear * - hr_le; omega)
        (by clear * - hcard; omega) hcsum hbsum hnon1_C hnon1_B hd_hi_3 hd_hi_2 hgtC
    exact ⟨by clear * - hres; omega, fun heq => Or.inl (hres.2 (by clear * - heq; omega))⟩
  set tB := Lb.sum + hW - (p + remS)
  set tC := Lc.sum + hV - (p + remS)
  have htB_lo : 1 ≤ tB := by clear * - hd_hi_2 hW3; omega
  have htC_lo : 1 ≤ tC := by clear * - hd_hi_3 hV3; omega
  have htB_hi : tB ≤ Lb.sum + (hW - 1) := by clear * - hp7 hW3; omega
  have htC_hi : tC ≤ Lc.sum + (hV - 1) := by clear * - hp7 hV3; omega
  have htB_eq : tB = q - dw - rB := by clear * - hbsum hLb_sum htB_lo; omega
  have htC_eq : tC = q - dv - rC := by clear * - hcsum hLc_sum htC_lo; omega
  set kb' := gcMinK Lb hW tB
  set kc' := gcMinK Lc hV tC
  have hleB : kb' ≤ b1 + a1 := by clear * - hgtB; omega
  have hleC : kc' ≤ b2 + a2 := by clear * - hgtC; omega
  have hkb'_le : kb' ≤ Lb.length := (gcMinK_spec (L := Lb) (w := hW) (t := tB) htB_hi).1
  have hkc'_le : kc' ≤ Lc.length := (gcMinK_spec (L := Lc) (w := hV) (t := tC) htC_hi).1
  have hmaxB : gcMaxK Lb hW (p + remS) = Lb.length - kb' := rfl
  have hmaxC : gcMaxK Lc hV (p + remS) = Lc.length - kc' := rfl
  have hkb_bd : 1 ≤ kb' → kb' * (hW - 1) < tB := fun h =>
    sp1List_gcMinK_le_non1_bound hW3 htB_hi h hleB
  have hkc_bd : 1 ≤ kc' → kc' * (hV - 1) < tC := fun h =>
    sp1List_gcMinK_le_non1_bound hV3 htC_hi h hleC
  have har := h3_3C_hhi_p_non1_arith hq4 hq7 hr_le hW3 hV3 hwv7 hdw1 hdv1 hdwv3 htB_eq htC_eq
    hkb_bd hkc_bd hno_q4_badB hno_q4_badC
  refine ⟨by rw [hmaxB, hmaxC]; clear * - har hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega, fun heq => ?_⟩
  rw [hmaxB, hmaxC] at heq ⊢
  have heq' : kb' + kc' = q - 3 - (rB + rC) := by
    clear * - heq hkb'_le hkc'_le hcard hLb_len hLc_len hp7 hq4 hr_le; omega
  have hcb := minSum_add_maxSum_compl Lb (k := Lb.length - kb') (by omega)
  have hcc := minSum_add_maxSum_compl Lc (k := Lc.length - kc') (by omega)
  rw [show Lb.length - (Lb.length - kb') = kb' by clear * - hkb'_le; omega] at hcb
  rw [show Lc.length - (Lc.length - kc') = kc' by clear * - hkc'_le; omega] at hcc
  rcases har.2 heq' with hltB | hltC
  · left
    have hms : kb' * (hW - 1) ≤ maxSum Lb kb' :=
      sp1List_maxSum_ge_non1 (n1 := n1B) (b1 := b1) (a1 := a1) (W := hW) (k := kb') hW3 hleB
    clear * - hms hltB hcb htB_lo hp7 hW3; omega
  · right; left
    have hms : kc' * (hV - 1) ≤ maxSum Lc kc' :=
      sp1List_maxSum_ge_non1 (n1 := n1C) (b1 := b2) (a1 := a2) (W := hV) (k := kc') hV3 hleC
    clear * - hms hltC hcc htC_lo hp7 hV3; omega

private lemma h3_3C_gc_solve_at_f0
    {d f₀ f₁ sA hW pW hV pV w₂ v₂ d₂ rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    {B₂' C₂' : Multiset ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₁4 : 4 ≤ f₁) (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hpW3 : 3 ≤ pW) (hpV3 : 3 ≤ pV)
    (hw₂_lt : w₂ < pW) (hv₂_lt : v₂ < pV)
    (hdwv3 : 3 ≤ (pW - w₂) + (pV - v₂))
    (hd₂_ge3 : 3 ≤ d₂) (hd₂_le : d₂ ≤ 3 + sA)
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = d₂) (hM₂_cs : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = f₀ + f₁ - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + pW + B₂'.sum = d)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + pV + C₂'.sum = d)
    (hnotB : 1 ≤ n1B ∨ 1 ≤ b1) (hnotC : 1 ≤ n1C ∨ 1 ≤ b2)
    (hmidB : n1B = 0 ∨ 1 ≤ b1 ∨ a1 = 0) (hmidC : n1C = 0 ∨ 1 ≤ b2 ∨ a2 = 0)
    (hm1_ok :
      1 ≤ rB + rC ∨
      ((pW - w₂) = 1 ∧ (pV - v₂) = 2) ∨
      ((pW - w₂) = 2 ∧ (pV - v₂) = 1))
    (hjump_ok :
      1 ≤ n1B ∨ 1 ≤ n1C ∨
      (rB + rC = 1 ∧ d₂ = 3 ∧ w₂ = 2 ∧ v₂ = 2 ∧ B₂' = {1} ∧ C₂' = {1} ∧ 7 ≤ pW + pV))
    (hf₀_le_dhi : f₀ ≤ min (f₀ + (3 + sA - d₂))
      (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1))))
    (hlo : gcMinK (sp1List n1B b1 a1 hW) hW f₀ + gcMinK (sp1List n1C b2 a2 hV) hV f₀ ≤ f₀ - 3)
    (hhi : f₀ - 3 ≤
      gcMaxK (sp1List n1B b1 a1 hW) hW (min (f₀ + (3 + sA - d₂))
        (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1)))) +
      gcMaxK (sp1List n1C b2 a2 hV) hV (min (f₀ + (3 + sA - d₂))
        (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1)))))
    (hleft_ok : gcMinK (sp1List n1B b1 a1 hW) hW f₀ + gcMinK (sp1List n1C b2 a2 hV) hV f₀ = f₀ - 3 →
      f₀ < maxSum (sp1List n1B b1 a1 hW) (gcMinK (sp1List n1B b1 a1 hW) hW f₀) + (hW - 1) ∨
      f₀ < maxSum (sp1List n1C b2 a2 hV) (gcMinK (sp1List n1C b2 a2 hV) hV f₀) + (hV - 1))
    (hright_ok :
      gcMaxK (sp1List n1B b1 a1 hW) hW (min (f₀ + (3 + sA - d₂))
        (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1)))) +
      gcMaxK (sp1List n1C b2 a2 hV) hV (min (f₀ + (3 + sA - d₂))
        (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1)))) = f₀ - 3 →
      minSum (sp1List n1B b1 a1 hW) (gcMaxK (sp1List n1B b1 a1 hW) hW (min (f₀ + (3 + sA - d₂))
        (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1))))) + 1 <
        min (f₀ + (3 + sA - d₂)) (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1))) ∨
      minSum (sp1List n1C b2 a2 hV) (gcMaxK (sp1List n1C b2 a2 hV) hV (min (f₀ + (3 + sA - d₂))
        (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1))))) + 1 <
        min (f₀ + (3 + sA - d₂)) (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1))) ∨
      (f₀ < min (f₀ + (3 + sA - d₂)) (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1))) ∧
        f₀ - 3 ≤
          gcMaxK (sp1List n1B b1 a1 hW) hW (min (f₀ + (3 + sA - d₂))
            (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1))) - 1) +
          gcMaxK (sp1List n1C b2 a2 hV) hV (min (f₀ + (3 + sA - d₂))
            (min ((sp1List n1B b1 a1 hW).sum + (hW - 1)) ((sp1List n1C b2 a2 hV).sum + (hV - 1))) - 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ ((sp1List n1B b1 a1 hW : Multiset ℕ) + Multiset.replicate rB 1 + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ ((sp1List n1C b2 a2 hV : Multiset ℕ) + Multiset.replicate rC 1 + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb := sp1List n1B b1 a1 hW
  set Lc := sp1List n1C b2 a2 hV
  have hLb_len : Lb.length = n1B + b1 + a1 := sp1List_length n1B b1 a1 hW
  have hLc_len : Lc.length = n1C + b2 + a2 := sp1List_length n1C b2 a2 hV
  have hLb_sum : Lb.sum = n1B + b1 * (hW - 1) + a1 * hW := sp1List_sum n1B b1 a1 hW
  have hLc_sum : Lc.sum = n1C + b2 * (hV - 1) + a2 * hV := sp1List_sum n1C b2 a2 hV
  rcases h3_3C_gc_or_jump (sp1List_pairwise hW3) (sp1List_pairwise hV3)
      (sp1List_pos hW3) (sp1List_pos hV3) (sp1List_le hW3) (sp1List_le hV3)
      (sp1List_not_all_mem hW3 hnotB) (sp1List_not_all_mem hV3 hnotC)
      (sp1List_maxGapOk hW3 hmidB) (sp1List_maxGapOk hV3 hmidC)
      hW3 hV3 hwv7 hf₀_le_dhi (by clear * - hf₀4; omega)
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
      hlo hhi (fun heq => by rcases hleft_ok heq with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      hright_ok with
    ⟨d₀, b₁, b₀, c₁, c₀, w₁, w₀, v₁, v₀, hd₀_lo, hd₀_hi, hspb, hspc, hk0, hwb, hvc, hww, hvv, hw₁1, hw₀1, hv₁1, hv₀1, hwv₁, hwv₀⟩ |
    ⟨d₀, kb, kc, hd₀_lo, hd₀_lt, hkb_lt, hkc_lt, h1notB, h1notC, hsum_k, hB_eq, hC_eq⟩
  · have hd₀_hi' : d₀ ≤ d - d₂ - f₁ := by
      have h1 : d₀ ≤ f₀ + (3 + sA - d₂) := le_trans hd₀_hi (min_le_left _ _)
      clear * - h1 hd_eq hd₂_le; omega
    exact h3_c2h_f3_list_both (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
      (hW := hW) (pW := pW) (hV := hV) (pV := pV) (w₂ := w₂) (v₂ := v₂) (d₂ := d₂)
      (rB := rB) (rC := rC) (d₀ := d₀) (w₁ := w₁) (w₀ := w₀) (v₁ := v₁) (v₀ := v₀)
      (B₂' := B₂') (C₂' := C₂') (b₁ := b₁) (b₀ := b₀) (c₁ := c₁) (c₀ := c₀) (Lb := Lb) (Lc := Lc)
      (by clear * - hf₀4; omega) (by clear * - hf₁4; omega) hd_eq hd₂_ge3 hd₂_le hw₂_lt hv₂_lt hdwv3
      hM₂_card hM₂_bs hM₂_cs ht₂ (sp1List_pos hW3) (sp1List_pos hV3)
      (by rw [hLb_len, hLc_len]; exact hcard) (by rw [hLb_sum]; exact hbsum) (by rw [hLc_sum]; exact hcsum)
      hd₀_lo hd₀_hi' hspb hspc hk0 hwb hvc hww hvv hw₁1 hw₀1 hv₁1 hv₀1 hwv₁ hwv₀ hm1_ok
  · rcases hjump_ok with hn1B | hn1C | ⟨hr1, rfl, rfl, rfl, rfl, rfl, hpwv7⟩
    · exact absurd (by simp [sp1List, show n1B ≠ 0 by clear * - hn1B; omega]) h1notB
    · exact absurd (by simp [sp1List, show n1C ≠ 0 by clear * - hn1C; omega]) h1notC
    · have hd₀_hi' : d₀ + 3 + f₁ ≤ d := by
        have h1 : d₀ < f₀ + (3 + sA - 3) := lt_of_lt_of_le hd₀_lt (min_le_left _ _)
        clear * - h1 hd_eq; omega
      exact h3_3C_jump_to_M1_f3_2121 (d := d) (f₀ := f₀) (f₂ := f₁) (sA := sA)
        (hW := hW) (pW := pW) (hV := hV) (pV := pV) (rB := rB) (rC := rC)
        (d₂ := d₀) (kb := kb) (kc := kc) (Lb := Lb) (Lc := Lc)
        (by clear * - hf₀4; omega) (by clear * - hf₁4; omega) hd_eq hW3 hpW3 hV3 hpV3 hwv7 hpwv7 hr1
        (sp1List_pos hW3) (sp1List_pos hV3) (by rw [hLb_len, hLc_len]; clear * - hcard hr1; omega)
        (by rw [hLb_sum]; simpa using hbsum) (by rw [hLc_sum]; simpa using hcsum)
        hd₀_lo hd₀_hi' hkb_lt hkc_lt hsum_k hB_eq hC_eq

/-- Master `q`-or-`p` Golden Crossing solver combining `h3_3C_gc_hhi_q`, `h3_3C_gc_qfail_classify`,
    `h3_3C_gc_hlo_p_of_qfail`, `h3_3C_gc_hhi_p_of_qfail`, `h3_3C_gc_or_jump`, `h3_c2h_f3_list_both`,
    and `h3_3C_jump_to_M1_f3_2121`. -/
private lemma h3_3C_gc_solve_q_or_p
    {d p q sA hW pW hV pV w₂ v₂ d₂ rB rC n1B b1 a1 n1C b2 a2 : ℕ}
    {B₂' C₂' : Multiset ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hW3 : 3 ≤ hW) (hV3 : 3 ≤ hV) (hwv7 : 7 ≤ hW + hV)
    (hpW3 : 3 ≤ pW) (hpV3 : 3 ≤ pV)
    (hw₂_lt : w₂ < pW) (hv₂_lt : v₂ < pV)
    (hdw_le : pW - w₂ ≤ hW - 1) (hdv_le : pV - v₂ ≤ hV - 1)
    (hdwv3 : 3 ≤ (pW - w₂) + (pV - v₂))
    (hd₂_ge3 : 3 ≤ d₂) (hd₂_le : d₂ ≤ 3 + sA)
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = d₂) (hM₂_cs : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hr_le : rB + rC ≤ 1)
    (hcard : (n1B + b1 + a1) + (n1C + b2 + a2) + rB + rC = p + q - 6)
    (hbsum : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + pW + B₂'.sum = d)
    (hcsum : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + pV + C₂'.sum = d)
    (hnon1_B : 1 ≤ b1 + a1) (hnon1_C : 1 ≤ b2 + a2)
    (hnotB : 1 ≤ n1B ∨ 1 ≤ b1) (hnotC : 1 ≤ n1C ∨ 1 ≤ b2)
    (hmidB : n1B = 0 ∨ 1 ≤ b1 ∨ a1 = 0) (hmidC : n1C = 0 ∨ 1 ≤ b2 ∨ a2 = 0)
    (hm1_ok :
      1 ≤ rB + rC ∨
      ((pW - w₂) = 1 ∧ (pV - v₂) = 2) ∨
      ((pW - w₂) = 2 ∧ (pV - v₂) = 1))
    (hjump_ok :
      1 ≤ n1B ∨ 1 ≤ n1C ∨
      (rB + rC = 1 ∧ d₂ = 3 ∧ w₂ = 2 ∧ v₂ = 2 ∧ B₂' = {1} ∧ C₂' = {1} ∧ 7 ≤ pW + pV))
    (hdw3_imp : hW ≤ 5 → hV ≤ 5 → (hW = 5 → hV = 3) → (hV = 5 → hW = 3) →
      pW - w₂ ≤ 3 ∧ (pW - w₂ = 3 → hW = 5 ∧ hV = 3 ∧ pV - v₂ = 1))
    (hdv3_imp : hW ≤ 5 → hV ≤ 5 → (hW = 5 → hV = 3) → (hV = 5 → hW = 3) →
      pV - v₂ ≤ 3 ∧ (pV - v₂ = 3 → hV = 5 ∧ hW = 3 ∧ pW - w₂ = 1))
    (hno_q4_badB : hW ≤ 5 → hV ≤ 5 → ¬ (q = 4 ∧ hW = 3 ∧ pW - w₂ = 1 ∧ rB = 0 ∧ rC = 1))
    (hno_q4_badC : hW ≤ 5 → hV ≤ 5 → ¬ (q = 4 ∧ hV = 3 ∧ pV - v₂ = 1 ∧ rC = 0 ∧ rB = 1))
    (hp_le_sumB : q ≤ 7 → hW ≤ 5 → hV ≤ 5 → (hW = 5 → hV = 3) → (pW - w₂) + rB ≤ q + (3 + sA - d₂) - 1)
    (hp_le_sumC : q ≤ 7 → hW ≤ 5 → hV ≤ 5 → (hV = 5 → hW = 3) → (pV - v₂) + rC ≤ q + (3 + sA - d₂) - 1)
    (hp7_not_tight : p = 7 → q = 7 → ¬ (hW = 3 ∧ hV = 4 ∧ a1 = 0 ∧ a2 = 0 ∧ 3 ≤ b1 ∧ 2 ≤ b2))
    (hp7_not_tight' : p = 7 → q = 7 → ¬ (hW = 4 ∧ hV = 3 ∧ a1 = 0 ∧ a2 = 0 ∧ 2 ≤ b1 ∧ 3 ≤ b2))
    (h00_le : n1B = 0 → n1C = 0 → pW ≤ hW ∧ pV ≤ hV) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ ((sp1List n1B b1 a1 hW : Multiset ℕ) + Multiset.replicate rB 1 + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ ((sp1List n1C b2 a2 hV : Multiset ℕ) + Multiset.replicate rC 1 + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbsum' : n1B + b1 * (hW - 1) + a1 * hW + rB + hW + (pW - w₂) = p + q + (3 + sA - d₂) := by
    clear * - hbsum hM₂_bs hd_eq hd₂_le hw₂_lt; omega
  have hcsum' : n1C + b2 * (hV - 1) + a2 * hV + rC + hV + (pV - v₂) = p + q + (3 + sA - d₂) := by
    clear * - hcsum hM₂_cs hd_eq hd₂_le hv₂_lt; omega
  have hdw1 : 1 ≤ pW - w₂ := by clear * - hw₂_lt; omega
  have hdv1 : 1 ≤ pV - v₂ := by clear * - hv₂_lt; omega
  have hhi_q := h3_3C_gc_hhi_q hp7 hq4 hqp hW3 hV3 hwv7 hdw1 hdw_le hdv1 hdv_le hdwv3 hr_le
    hcard hbsum' hcsum' hnotB hnotC
  dsimp only at hhi_q
  have hq_hiB : q ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1) :=
    le_trans hhi_q.1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hq_hiC : q ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1) :=
    le_trans hhi_q.1 (le_trans (min_le_right _ _) (min_le_right _ _))
  by_cases hq_ok : gcMinK (sp1List n1B b1 a1 hW) hW q + gcMinK (sp1List n1C b2 a2 hV) hV q ≤ q - 3 ∧
      (gcMinK (sp1List n1B b1 a1 hW) hW q + gcMinK (sp1List n1C b2 a2 hV) hV q = q - 3 →
        q < maxSum (sp1List n1B b1 a1 hW) (gcMinK (sp1List n1B b1 a1 hW) hW q) + (hW - 1) ∨
        q < maxSum (sp1List n1C b2 a2 hV) (gcMinK (sp1List n1C b2 a2 hV) hV q) + (hV - 1))
  · rcases h3_3C_gc_solve_at_f0 (d := d) (f₀ := q) (f₁ := p) (sA := sA)
        hq4 (by clear * - hp7; omega) (by clear * - hd_eq; omega)
        hW3 hV3 hwv7 hpW3 hpV3 hw₂_lt hv₂_lt hdwv3 hd₂_ge3 hd₂_le
        hM₂_card hM₂_bs hM₂_cs ht₂ (by clear * - hcard; omega) hbsum hcsum
        hnotB hnotC hmidB hmidC hm1_ok hjump_ok
        hhi_q.1 hq_ok.1 hhi_q.2.1 hq_ok.2 hhi_q.2.2 with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, hfy, hfz, hxyz, htr⟩
    rw [hfx, Multiset.cons_swap]
  · have hcls := h3_3C_gc_qfail_classify hq4 hqp hW3 hV3 hwv7 hdw1 hdw_le hdv1 hdv_le hr_le
      hcard hbsum' hcsum' hnon1_B hnon1_C hq_hiB hq_hiC hq_ok
    have hq7 : q ≤ 7 := hcls.1
    have hW5 : hW ≤ 5 := by
      rcases hcls.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (clear * - h; omega)
    have hV5 : hV ≤ 5 := by
      rcases hcls.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (clear * - h; omega)
    have hW5_V3 : hW = 5 → hV = 3 := by
      intro h; rcases hcls.2 with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ <;> (clear * - h c; omega)
    have hV5_W3 : hV = 5 → hW = 3 := by
      intro h; rcases hcls.2 with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ <;> (clear * - h c; omega)
    have hdw_i := hdw3_imp hW5 hV5 hW5_V3 hV5_W3
    have hdv_i := hdv3_imp hW5 hV5 hW5_V3 hV5_W3
    have hhi_p := h3_3C_gc_hhi_p_of_qfail hp7 hq4 hq7 hqp hW3 hV3 hwv7 hdw1 hdw_le hdv1 hdv_le hdwv3 hr_le
      hdw_i.1 hdv_i.1 hdw_i.2 hdv_i.2 hcard hbsum' hcsum' hnon1_B hnon1_C
      (hno_q4_badB hW5 hV5) (hno_q4_badC hW5 hV5)
      (hp_le_sumB hq7 hW5 hV5 hW5_V3) (hp_le_sumC hq7 hW5 hV5 hV5_W3)
    dsimp only at hhi_p
    have hp_hiB : p ≤ (sp1List n1B b1 a1 hW).sum + (hW - 1) :=
      le_trans hhi_p.1 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hp_hiC : p ≤ (sp1List n1C b2 a2 hV).sum + (hV - 1) :=
      le_trans hhi_p.1 (le_trans (min_le_right _ _) (min_le_right _ _))
    have hlo_p := h3_3C_gc_hlo_p_of_qfail hp7 hq4 hq7 hqp hW3 hV3 hwv7 hdw1 hdw_le hdv1 hdv_le
      hdw_i.1 hdv_i.1 hdw_i.2 hdv_i.2 hm1_ok
      (fun h0B h0C => by
        rcases hjump_ok with h | h | ⟨hr1, _, hw2, hv2, _, _, _⟩
        · exact absurd h0B (by clear * - h; omega)
        · exact absurd h0C (by clear * - h; omega)
        · have ⟨hpleW, hpleV⟩ := h00_le h0B h0C
          exact ⟨by clear * - hr1; omega,
            fun hW3e => by clear * - hpleW hW3e hw2 hw₂_lt; omega,
            fun hV3e => by clear * - hpleV hV3e hv2 hv₂_lt; omega⟩)
      (hp_le_sumB hq7 hW5 hV5 hW5_V3) (hp_le_sumC hq7 hW5 hV5 hV5_W3)
      hr_le hcard hbsum' hcsum' hnon1_B hnon1_C hnotB hnotC
      hp_hiB hp_hiC hp7_not_tight hp7_not_tight'
    dsimp only at hlo_p
    exact h3_3C_gc_solve_at_f0 (d := d) (f₀ := p) (f₁ := q) (sA := sA)
      (by clear * - hp7; omega) hq4 hd_eq hW3 hV3 hwv7 hpW3 hpV3 hw₂_lt hv₂_lt hdwv3 hd₂_ge3 hd₂_le
      hM₂_card hM₂_bs hM₂_cs ht₂ hcard hbsum hcsum hnotB hnotC hmidB hmidC hm1_ok hjump_ok
      hhi_p.1 hlo_p.1 hhi_p.2.1 hlo_p.2 hhi_p.2.2

/-! ## Section 3: Complete Regime 1 (`2 ≤ sB ∧ 1 ≤ sC`) -/

/-- Helper: in `H3.R1.H2`, if `W = 3` (`2 ≤ aW, 1 ≤ bW`), then `4 ≤ aW + bW` (and symmetrically for `V = 3`). -/
private lemma h3_3C_ab_ge4_of_3 {d p q sA aW bW sB aV bV sC : ℕ}
    (hd_eq : p + q + 3 + sA = d)
    (haW2 : 2 ≤ aW) (hbW1 : 1 ≤ bW)
    (habV3 : 3 ≤ aV + bV) (hsBC1 : 1 ≤ sC)
    (hcard : aW + bW + sB + aV + bV + sC = p + q)
    (hbsum : aW * 3 + bW * 2 + sB = d) :
    4 ≤ aW + bW := by
  by_contra hlt
  have haW2e : aW = 2 := by omega
  have hbW1e : bW = 1 := by omega
  clear * - hd_eq haW2e hbW1e habV3 hsBC1 hcard hbsum; omega

private lemma h3_3C_13_split_of_bounds {n3B n1B n3C n1C w0 v0 f0 d0 blo clo S3 : ℕ}
    (hd0_w : w0 ≤ d0) (hd0_v : v0 ≤ d0)
    (hS3 : 2 * S3 + w0 + v0 + (f0 - 3) = 2 * d0)
    (hblo_hi : blo ≤ n3B) (hblo_d : 3 * blo ≤ d0 - w0) (hblo_lo : d0 - w0 ≤ 3 * blo + n1B)
    (hclo_hi : clo ≤ n3C) (hclo_d : 3 * clo ≤ d0 - v0) (hclo_lo : d0 - v0 ≤ 3 * clo + n1C)
    (hS_lo : blo + clo ≤ S3)
    (hS_hi : S3 ≤ min n3B ((d0 - w0) / 3) + min n3C ((d0 - v0) / 3)) :
    ∃ b3 b1 c3 c1 : ℕ,
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = f0 - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  obtain ⟨bhi, hbhi⟩ : ∃ x, x = min n3B ((d0 - w0) / 3) := ⟨_, rfl⟩
  obtain ⟨chi, hchi⟩ : ∃ x, x = min n3C ((d0 - v0) / 3) := ⟨_, rfl⟩
  have hb_lh : blo ≤ bhi := by clear * - hbhi hblo_hi hblo_d; omega
  have hc_lh : clo ≤ chi := by clear * - hchi hclo_hi hclo_d; omega
  rw [← hbhi, ← hchi] at hS_hi
  obtain ⟨b3, hb3_eq⟩ : ∃ x, x = max blo (S3 - chi) := ⟨_, rfl⟩
  obtain ⟨c3, hc3_eq⟩ : ∃ x, x = S3 - b3 := ⟨_, rfl⟩
  have hb3_b : blo ≤ b3 ∧ b3 ≤ bhi := by clear * - hb3_eq hb_lh hc_lh hS_lo hS_hi; omega
  have hc3_b : clo ≤ c3 ∧ c3 ≤ chi := by clear * - hb3_eq hc3_eq hb_lh hc_lh hS_lo hS_hi; omega
  have hbc : b3 + c3 = S3 := by clear * - hb3_eq hc3_eq hb_lh hc_lh hS_lo hS_hi; omega
  have hb3_hi : b3 ≤ n3B ∧ 3 * b3 ≤ d0 - w0 := by clear * - hb3_b hbhi; omega
  have hc3_hi : c3 ≤ n3C ∧ 3 * c3 ≤ d0 - v0 := by clear * - hc3_b hchi; omega
  refine ⟨b3, d0 - w0 - 3 * b3, c3, d0 - v0 - 3 * c3, hb3_hi.1, ?_, hc3_hi.1, ?_, ?_, ?_, ?_⟩ <;>
    (clear * - hd0_w hd0_v hS3 hbc hb3_b hc3_b hb3_hi hc3_hi hblo_lo hclo_lo; omega)

private lemma h3_3C_13_split_ceil3 {n3B n1B n3C n1C w0 v0 f0 d0 : ℕ}
    (hd0_w : w0 ≤ d0) (hd0_v : v0 ≤ d0)
    (heven : (2 * d0 - w0 - v0 - (f0 - 3)) % 2 = 0)
    (hge : w0 + v0 + (f0 - 3) ≤ 2 * d0)
    (hb_lo : d0 - w0 - n1B ≤ 3 * n3B)
    (hc_lo : d0 - v0 - n1C ≤ 3 * n3C)
    (hb_ne : (d0 - w0 - n1B + 2) / 3 ≤ (d0 - w0) / 3)
    (hc_ne : (d0 - v0 - n1C + 2) / 3 ≤ (d0 - v0) / 3)
    (hS_lo : (d0 - w0 - n1B + 2) / 3 + (d0 - v0 - n1C + 2) / 3 ≤
             (2 * d0 - w0 - v0 - (f0 - 3)) / 2)
    (hS_hi : (2 * d0 - w0 - v0 - (f0 - 3)) / 2 ≤
             min n3B ((d0 - w0) / 3) + min n3C ((d0 - v0) / 3)) :
    ∃ b3 b1 c3 c1 : ℕ,
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = f0 - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 :=
  h3_3C_13_split_of_bounds (blo := (d0 - w0 - n1B + 2) / 3) (clo := (d0 - v0 - n1C + 2) / 3)
    (S3 := (2 * d0 - w0 - v0 - (f0 - 3)) / 2) hd0_w hd0_v
    (by clear * - heven hge; omega)
    (by clear * - hb_lo; omega) (by clear * - hb_ne; omega) (by omega)
    (by clear * - hc_lo; omega) (by clear * - hc_ne; omega) (by omega)
    hS_lo hS_hi

private lemma h3_3C_13_split_ceil3_4 {n3B n1B n3C n1C w0 v0 f0 d0 : ℕ}
    (hd0_w : w0 ≤ d0) (hd0_v : v0 ≤ d0)
    (heven : (2 * d0 - w0 - v0 - (f0 - 3)) % 2 = 0)
    (hge : w0 + v0 + (f0 - 3) ≤ 2 * d0)
    (hb_lo : d0 - w0 - n1B ≤ 3 * n3B)
    (hc_lo : d0 - v0 - n1C ≤ 3 * n3C)
    (hb_ne : (d0 - w0 - n1B + 2) / 3 ≤ (d0 - w0) / 3)
    (hc_ne : (d0 - v0 - n1C + 2) / 3 ≤ (d0 - v0) / 3)
    (hS_lo : (d0 - w0 - n1B + 2) / 3 + (d0 - v0 - n1C + 2) / 3 ≤
             (2 * d0 - w0 - v0 - (f0 - 3)) / 2)
    (hS_hi1 : (2 * d0 - w0 - v0 - (f0 - 3)) / 2 ≤ n3B + n3C)
    (hS_hi2 : (2 * d0 - w0 - v0 - (f0 - 3)) / 2 ≤ n3B + (d0 - v0) / 3)
    (hS_hi3 : (2 * d0 - w0 - v0 - (f0 - 3)) / 2 ≤ (d0 - w0) / 3 + n3C)
    (hS_hi4 : (2 * d0 - w0 - v0 - (f0 - 3)) / 2 ≤ (d0 - w0) / 3 + (d0 - v0) / 3) :
    ∃ b3 b1 c3 c1 : ℕ,
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = f0 - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 :=
  h3_3C_13_split_ceil3 hd0_w hd0_v heven hge hb_lo hc_lo hb_ne hc_ne hS_lo
    (by clear * - hS_hi1 hS_hi2 hS_hi3 hS_hi4; omega)

private lemma h3_3C_13_c2h_of_split
    {d f₀ f₁ sA hW pW hV pV w₂ v₂ n3B n1B n3C n1C w0 v0 d0 b3 b1 c3 c1 : ℕ}
    {B₂' C₂' : Multiset ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁) (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hw₂_lt : w₂ < pW) (hv₂_lt : v₂ < pV)
    (hdwv3 : 3 ≤ (pW - w₂) + (pV - v₂))
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = 3) (hM₂_cs : v₂ + C₂'.sum = 3)
    (ht₂ : HasMultiTreeEdgeAt 3 (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hcard : n3B + n1B + n3C + n1C = f₀ + f₁ - 6)
    (hbsum : 3 * n3B + n1B + hW + pW + B₂'.sum = d)
    (hcsum : 3 * n3C + n1C + hV + pV + C₂'.sum = d)
    (hm1_ok : ((pW - w₂) = 1 ∧ (pV - v₂) = 2) ∨ ((pW - w₂) = 2 ∧ (pV - v₂) = 1))
    (hd0_lo : f₀ ≤ d0) (hd0_hi : d0 ≤ f₀ + sA)
    (hw0_lo : 1 ≤ w0) (hw0_hi : w0 < hW) (hv0_lo : 1 ≤ v0) (hv0_hi : v0 < hV)
    (hwv0 : 3 ≤ w0 + v0) (hwv1 : 3 ≤ (hW - w0) + (hV - v0))
    (hb3 : b3 ≤ n3B) (hb1 : b1 ≤ n1B) (hc3 : c3 ≤ n3C) (hc1 : c1 ≤ n1C)
    (hk0 : b3 + b1 + c3 + c1 = f₀ - 3)
    (hwb : w0 + 3 * b3 + b1 = d0) (hvc : v0 + 3 * c3 + c1 = d0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = hW ::ₘ pW ::ₘ (Multiset.replicate n3B 3 + Multiset.replicate n1B 1 + B₂') ∧
      fullCycleType z = hV ::ₘ pV ::ₘ (Multiset.replicate n3C 3 + Multiset.replicate n1C 1 + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lb : List ℕ := List.replicate n1B 1 ++ List.replicate n3B 3
  set Lc : List ℕ := List.replicate n1C 1 ++ List.replicate n3C 3
  set b0M : Multiset ℕ := Multiset.replicate b3 3 + Multiset.replicate b1 1
  set b1M : Multiset ℕ := Multiset.replicate (n3B - b3) 3 + Multiset.replicate (n1B - b1) 1
  set c0M : Multiset ℕ := Multiset.replicate c3 3 + Multiset.replicate c1 1
  set c1M : Multiset ℕ := Multiset.replicate (n3C - c3) 3 + Multiset.replicate (n1C - c1) 1
  have hLb_coe : (Lb : Multiset ℕ) = Multiset.replicate n3B 3 + Multiset.replicate n1B 1 := by
    show ((List.replicate n1B 1 ++ List.replicate n3B 3 : List ℕ) : Multiset ℕ) = _
    rw [← Multiset.coe_add, add_comm]; rfl
  have hLc_coe : (Lc : Multiset ℕ) = Multiset.replicate n3C 3 + Multiset.replicate n1C 1 := by
    show ((List.replicate n1C 1 ++ List.replicate n3C 3 : List ℕ) : Multiset ℕ) = _
    rw [← Multiset.coe_add, add_comm]; rfl
  have hspb : (Lb : Multiset ℕ) = b1M + b0M := by
    rw [hLb_coe]; simp only [b1M, b0M]
    rw [replicate_split_card n3B (n3B - b3) 3 (Nat.sub_le _ _),
        replicate_split_card n1B (n1B - b1) 1 (Nat.sub_le _ _),
        show n3B - (n3B - b3) = b3 by clear * - hb3; omega,
        show n1B - (n1B - b1) = b1 by clear * - hb1; omega]
    ac_rfl
  have hspc : (Lc : Multiset ℕ) = c1M + c0M := by
    rw [hLc_coe]; simp only [c1M, c0M]
    rw [replicate_split_card n3C (n3C - c3) 3 (Nat.sub_le _ _),
        replicate_split_card n1C (n1C - c1) 1 (Nat.sub_le _ _),
        show n3C - (n3C - c3) = c3 by clear * - hc3; omega,
        show n1C - (n1C - c1) = c1 by clear * - hc1; omega]
    ac_rfl
  have hres := h3_c2h_f3_list_both (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
    (hW := hW) (pW := pW) (hV := hV) (pV := pV) (w₂ := w₂) (v₂ := v₂) (d₂ := 3)
    (rB := 0) (rC := 0) (d₀ := d0) (w₁ := hW - w0) (w₀ := w0) (v₁ := hV - v0) (v₀ := v0)
    (B₂' := B₂') (C₂' := C₂') (b₁ := b1M) (b₀ := b0M) (c₁ := c1M) (c₀ := c0M)
    (Lb := Lb) (Lc := Lc)
    hf₀3 hf₁3 hd_eq (by clear * - hw0_lo hw0_hi; omega) (by clear * - hv0_lo hv0_hi; omega) hw₂_lt hv₂_lt hdwv3
    hM₂_card hM₂_bs hM₂_cs ht₂
    (by intro x hx; simp only [Lb, List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    (by intro y hy; simp only [Lc, List.mem_append, List.mem_replicate] at hy
        rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    (by simp only [Lb, Lc, List.length_append, List.length_replicate]; clear * - hcard; omega)
    (by simp only [Lb, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; clear * - hbsum; omega)
    (by simp only [Lc, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; clear * - hcsum; omega)
    hd0_lo (by clear * - hd0_hi hd_eq; omega) hspb hspc
    (by simp only [b0M, c0M, Multiset.card_add, Multiset.card_replicate]; clear * - hk0; omega)
    (by simp only [b0M, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hwb; omega)
    (by simp only [c0M, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hvc; omega)
    (by clear * - hw0_hi; omega) (by clear * - hv0_hi; omega)
    (by clear * - hw0_hi; omega) hw0_lo (by clear * - hv0_hi; omega) hv0_lo hwv1 hwv0
    (Or.inr hm1_ok)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, hLb_coe]; simp only [Multiset.replicate_zero, add_zero]
  · rw [hfz, hLc_coe]; simp only [Multiset.replicate_zero, add_zero]

private lemma h3_3C_13_ge1_odd_cap {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5)
    (hcap : 3 * (p / 2) - 1 ≤ p + sA) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  obtain ⟨dc, hdc⟩ : ∃ x, x = 3 * (p / 2) - 1 := ⟨_, rfl⟩
  rw [← hdc] at hcap
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hp_odd hp7 hq4; omega
  have hb_ne : (dc - 2 - n1B + 2) / 3 ≤ (dc - 2) / 3 := by clear * - hn1B hdc hp7; omega
  have hc_ne : (dc - 2 - n1C + 2) / 3 ≤ (dc - 2) / 3 := by clear * - hn1C hdc hp7; omega
  rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
      (w0 := 2) (v0 := 2) (f0 := p) (d0 := dc)
      (by clear * - hdc hp7; omega) (by clear * - hdc hp7; omega)
      (by clear * - hdc hp7 hp_odd; omega) (by clear * - hdc hp7 hp_odd; omega)
      (by clear * - hbsum hcap hq4; omega) (by clear * - hcsum hcap hq4; omega) hb_ne hc_ne
      (by clear * - hb_ne hc_ne hdc hp7 hp_odd; omega)
      (by clear * - hcard hbsum hcsum hcap hdc hp7 hq4 hp_odd hq_odd; omega)
      (by clear * - hcard hbsum hcsum hcap hdc hp7 hq4 hp_odd hq_odd; omega)
      (by clear * - hcard hbsum hcsum hcap hdc hp7 hq4 hp_odd hq_odd; omega)
      (by clear * - hdc hp7 hp_odd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact ⟨dc, 2, 2, b3, b1, c3, c1, by clear * - hdc hp7 hp_odd; omega, hcap,
    by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_ge1_odd_d0_0 {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5)
    (hncap : ¬ 3 * (p / 2) - 1 ≤ p + sA) (hd : (p + sA) % 3 = 0) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hp_odd hp7 hq4; omega
  have hmod : n1B % 3 = n1C % 3 := by clear * - hbsum hcsum; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  by_cases hr0 : n1B % 3 = 0
  · rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
        (w0 := 1) (v0 := 3) (f0 := p) (d0 := d0)
        (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
        (by clear * - hn1B hr0 hd hd0 hp7; omega) (by clear * - hn1C hmod hr0 hd hd0 hp7; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd hmod hr0 hn1B hn1C; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
        (by clear * - hp7 hp_odd hd0 hncap hd; omega) with
      ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨d0, 1, 3, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩
  · rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
        (w0 := 2) (v0 := 2) (f0 := p) (d0 := d0)
        (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
        (by clear * - hn1B hd hd0 hp7; omega) (by clear * - hn1C hd hd0 hp7; omega)
        (by rcases (show n1B % 3 = 1 ∨ n1B % 3 = 2 by clear * - hr0; omega) with hr | hr <;>
            (clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd hmod hr hn1B hn1C; omega))
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
        (by clear * - hp7 hp_odd hd0 hncap hd; omega) with
      ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨d0, 2, 2, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_ge1_odd_d0_1 {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5)
    (hncap : ¬ 3 * (p / 2) - 1 ≤ p + sA) (hd : (p + sA) % 3 = 1) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hp_odd hp7 hq4; omega
  have hmod : n1B % 3 = n1C % 3 := by clear * - hbsum hcsum; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
      (w0 := 1) (v0 := 3) (f0 := p) (d0 := d0)
      (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
      (by clear * - hn1B hd hd0 hp7; omega) (by clear * - hn1C hd hd0 hp7; omega)
      (by rcases (show n1B % 3 = 0 ∨ n1B % 3 = 1 ∨ n1B % 3 = 2 by clear * -; omega) with hr | hr | hr <;>
          (clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd hmod hr hn1B hn1C; omega))
      (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap; omega)
      (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
      (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
      (by clear * - hp7 hp_odd hd0 hncap hd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact ⟨d0, 1, 3, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
    by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_ge1_odd_d0_2 {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5)
    (hncap : ¬ 3 * (p / 2) - 1 ≤ p + sA) (hd : (p + sA) % 3 = 2) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hp_odd hp7 hq4; omega
  have hmod : n1B % 3 = n1C % 3 := by clear * - hbsum hcsum; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  by_cases hr2 : n1B % 3 = 2
  · rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
        (w0 := 1) (v0 := 3) (f0 := p) (d0 := d0)
        (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
        (by clear * - hn1B hr2 hd hd0 hp7; omega) (by clear * - hn1C hmod hr2 hd hd0 hp7; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd hmod hr2 hn1B hn1C; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
        (by clear * - hp7 hp_odd hd0 hncap hd; omega) with
      ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨d0, 1, 3, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩
  · rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
        (w0 := 2) (v0 := 2) (f0 := p) (d0 := d0)
        (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
        (by clear * - hn1B hd hd0 hp7; omega) (by clear * - hn1C hd hd0 hp7; omega)
        (by rcases (show n1B % 3 = 0 ∨ n1B % 3 = 1 by clear * - hr2; omega) with hr | hr <;>
            (clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd hmod hr hn1B hn1C; omega))
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hncap hd; omega)
        (by clear * - hp7 hp_odd hd0 hncap hd; omega) with
      ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨d0, 2, 2, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_ge1_odd {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp_odd : p % 2 = 1)
    (hn3B : 1 ≤ n3B) (hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  by_cases hcap : 3 * (p / 2) - 1 ≤ p + sA
  · exact h3_3C_13_ge1_odd_cap hp7 hq4 hqp hp_odd hn3B hn3C hn1B hn1C hcard hbsum hcsum hcap
  · rcases (show (p + sA) % 3 = 0 ∨ (p + sA) % 3 = 1 ∨ (p + sA) % 3 = 2 by omega) with hd | hd | hd
    · exact h3_3C_13_ge1_odd_d0_0 hp7 hq4 hqp hp_odd hn3B hn3C hn1B hn1C hcard hbsum hcsum hcap hd
    · exact h3_3C_13_ge1_odd_d0_1 hp7 hq4 hqp hp_odd hn3B hn3C hn1B hn1C hcard hbsum hcsum hcap hd
    · exact h3_3C_13_ge1_odd_d0_2 hp7 hq4 hqp hp_odd hn3B hn3C hn1B hn1C hcard hbsum hcsum hcap hd

private lemma h3_3C_13_ge1_even_cap {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5)
    (hcap : 3 * (p / 2) - 4 ≤ p + sA) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  obtain ⟨dc, hdc⟩ : ∃ x, x = 3 * (p / 2) - 4 := ⟨_, rfl⟩
  rw [← hdc] at hcap
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hp_ev hp7 hq4; omega
  have hb_ne : (dc - 1 - n1B + 2) / 3 ≤ (dc - 1) / 3 := by clear * - hn1B hdc hp7; omega
  have hc_ne : (dc - 2 - n1C + 2) / 3 ≤ (dc - 2) / 3 := by clear * - hn1C hdc hp7; omega
  rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
      (w0 := 1) (v0 := 2) (f0 := p) (d0 := dc)
      (by clear * - hdc hp7; omega) (by clear * - hdc hp7; omega)
      (by clear * - hdc hp7 hp_ev; omega) (by clear * - hdc hp7 hp_ev; omega)
      (by clear * - hbsum hcap hq4; omega) (by clear * - hcsum hcap hq4; omega) hb_ne hc_ne
      (by clear * - hb_ne hc_ne hdc hp7 hp_ev; omega)
      (by clear * - hcard hbsum hcsum hcap hdc hp7 hq4 hp_ev hq_ev; omega)
      (by clear * - hcard hbsum hcsum hcap hdc hp7 hq4 hp_ev hq_ev; omega)
      (by clear * - hcard hbsum hcsum hcap hdc hp7 hq4 hp_ev hq_ev; omega)
      (by clear * - hdc hp7 hp_ev; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact ⟨dc, 1, 2, b3, b1, c3, c1, by clear * - hdc hp7 hp_ev; omega, hcap,
    by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_ge1_even_d0_0 {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5)
    (hncap : ¬ 3 * (p / 2) - 4 ≤ p + sA) (hd : (p + sA) % 3 = 0) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hp_ev hp7 hq4; omega
  have hmod : n1B % 3 = n1C % 3 := by clear * - hbsum hcsum; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  by_cases h2B : 2 ≤ n1B
  · rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
        (w0 := 1) (v0 := 2) (f0 := p) (d0 := d0)
        (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
        (by clear * - h2B hd0 hp7; omega) (by clear * - hn1C hd hd0 hp7; omega)
        (by rcases (show n1B % 3 = 0 ∨ n1B % 3 = 1 ∨ n1B % 3 = 2 by clear * -; omega) with hr | hr | hr <;>
            (clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hmod hr h2B hn1C; omega))
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd; omega)
        (by clear * - hp7 hp_ev hd0 hncap hd; omega) with
      ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨d0, 1, 2, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩
  · have hn1C4 : 4 ≤ n1C := by clear * - hcard hbsum hcsum hncap hp_ev hq4 hn1B h2B hmod hn1C; omega
    rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
        (w0 := 2) (v0 := 1) (f0 := p) (d0 := d0)
        (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
        (by clear * - hn1B hd hd0 hp7; omega) (by clear * - hn1C4 hd0 hp7; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hmod h2B hn1B hn1C; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd; omega)
        (by clear * - hp7 hp_ev hd0 hncap hd; omega) with
      ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨d0, 2, 1, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_ge1_even_d0_1 {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5)
    (hncap : ¬ 3 * (p / 2) - 4 ≤ p + sA) (hd : (p + sA) % 3 = 1) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hp_ev hp7 hq4; omega
  have hmod : n1B % 3 = n1C % 3 := by clear * - hbsum hcsum; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  by_cases h2B : 2 ≤ n1B
  · rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
        (w0 := 2) (v0 := 1) (f0 := p) (d0 := d0)
        (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
        (by clear * - h2B hd0 hp7; omega) (by clear * - hn1C hd hd0 hp7; omega)
        (by rcases (show n1B % 3 = 0 ∨ n1B % 3 = 1 ∨ n1B % 3 = 2 by clear * -; omega) with hr | hr | hr <;>
            (clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hmod hr h2B hn1C; omega))
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hn1B hn1C hmod; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hn1B hn1C hmod; omega)
        (by clear * - hp7 hp_ev hd0 hncap hd; omega) with
      ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨d0, 2, 1, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩
  · have hn1C4 : 4 ≤ n1C := by clear * - hcard hbsum hcsum hncap hp_ev hq4 hn1B h2B hmod hn1C; omega
    rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
        (w0 := 1) (v0 := 2) (f0 := p) (d0 := d0)
        (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
        (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
        (by clear * - hn1B hd hd0 hp7; omega) (by clear * - hn1C4 hd0 hp7; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hmod h2B hn1B hn1C; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hn1B hn1C hmod; omega)
        (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hn1B hn1C hmod; omega)
        (by clear * - hp7 hp_ev hd0 hncap hd; omega) with
      ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨d0, 1, 2, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_ge1_even_d0_2 {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5)
    (hncap : ¬ 3 * (p / 2) - 4 ≤ p + sA) (hd : (p + sA) % 3 = 2) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hp_ev hp7 hq4; omega
  have hmod : n1B % 3 = n1C % 3 := by clear * - hbsum hcsum; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  rcases h3_3C_13_split_ceil3_4 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := n1C)
      (w0 := 1) (v0 := 2) (f0 := p) (d0 := d0)
      (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
      (by clear * - hn1B hd hd0 hp7; omega) (by clear * - hn1C hd hd0 hp7; omega)
      (by rcases (show n1B % 3 = 0 ∨ n1B % 3 = 1 ∨ n1B % 3 = 2 by clear * -; omega) with hr | hr | hr <;>
          (clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd hmod hr hn1B hn1C; omega))
      (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap; omega)
      (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd; omega)
      (by clear * - hcard hbsum hcsum hp7 hq4 hp_ev hq_ev hd0 hncap hd; omega)
      (by clear * - hp7 hp_ev hd0 hncap hd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact ⟨d0, 1, 2, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
    by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_ge1_even {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp_ev : p % 2 = 0)
    (hn3B : 1 ≤ n3B) (hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  by_cases hcap : 3 * (p / 2) - 4 ≤ p + sA
  · exact h3_3C_13_ge1_even_cap hp7 hq4 hqp hp_ev hn3B hn3C hn1B hn1C hcard hbsum hcsum hcap
  · rcases (show (p + sA) % 3 = 0 ∨ (p + sA) % 3 = 1 ∨ (p + sA) % 3 = 2 by omega) with hd | hd | hd
    · exact h3_3C_13_ge1_even_d0_0 hp7 hq4 hqp hp_ev hn3B hn3C hn1B hn1C hcard hbsum hcsum hcap hd
    · exact h3_3C_13_ge1_even_d0_1 hp7 hq4 hqp hp_ev hn3B hn3C hn1B hn1C hcard hbsum hcsum hcap hd
    · exact h3_3C_13_ge1_even_d0_2 hp7 hq4 hqp hp_ev hn3B hn3C hn1B hn1C hcard hbsum hcsum hcap hd

private lemma h3_3C_13_ge1_exists {p q sA n3B n1B n3C n1C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p)
    (hn3B : 1 ≤ n3B) (hn3C : 1 ≤ n3C) (hn1B : 1 ≤ n1B) (hn1C : 1 ≤ n1C)
    (hcard : n3B + n1B + n3C + n1C = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 5)
    (hcsum : 3 * n3C + n1C = p + q + sA - 5) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 3 ∧ 1 ≤ v0 ∧ v0 < 4 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (3 - w0) + (4 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ n1C ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  by_cases hp_odd : p % 2 = 1
  · exact h3_3C_13_ge1_odd hp7 hq4 hqp hp_odd hn3B hn3C hn1B hn1C hcard hbsum hcsum
  · exact h3_3C_13_ge1_even hp7 hq4 hqp (by omega) hn3B hn3C hn1B hn1C hcard hbsum hcsum

private lemma h3_3C_13_star3C_odd {p q sA n3B n1B n3C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 2 ≤ n1B)
    (hcard : n3B + n1B + n3C + 1 = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 6)
    (hcsum : 3 * n3C = p + q + sA - 5) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 4 ∧ 1 ≤ v0 ∧ v0 < 3 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (4 - w0) + (3 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ 1 ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hp_odd hp7 hq4; omega
  have hmodB : n1B % 3 = 2 := by clear * - hbsum hcsum hp7 hq4; omega
  obtain ⟨dc, hdc⟩ : ∃ x, x = 3 * (p / 2) - 1 := ⟨_, rfl⟩
  by_cases hcap : dc ≤ p + sA
  · rcases h3_3C_13_split_ceil3 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := 1)
        (w0 := 2) (v0 := 2) (f0 := p) (d0 := dc)
        (by clear * - hdc hp7; omega) (by clear * - hdc hp7; omega)
        (by clear * - hdc hp7 hp_odd; omega) (by clear * - hdc hp7 hp_odd; omega)
        (by clear * - hbsum hcap hq4; omega) (by clear * - hcsum hcap hq4; omega)
        (by clear * - hn1B hdc hp7; omega) (by clear * - hdc hp7; omega)
        (by clear * - hn1B hdc hp7 hp_odd; omega)
        (by clear * - hcard hbsum hcsum hcap hdc hp7 hq4 hp_odd hq_odd; omega) with ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨dc, 2, 2, b3, b1, c3, c1, by clear * - hdc hp7 hp_odd; omega, hcap,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩
  · obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
    by_cases hm1 : d0 % 3 = 1
    · rcases h3_3C_13_split_ceil3 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := 1)
          (w0 := 3) (v0 := 1) (f0 := p) (d0 := d0)
          (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
          (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
          (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
          (by clear * - hn1B hd0 hp7; omega) (by clear * - hm1 hd0 hp7; omega)
          (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hdc hcap hm1 hmodB hn1B; omega)
          (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hdc hcap hm1; omega) with ⟨b3, b1, c3, c1, hsp⟩
      exact ⟨d0, 3, 1, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
        by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩
    · rcases h3_3C_13_split_ceil3 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := 1)
          (w0 := 2) (v0 := 2) (f0 := p) (d0 := d0)
          (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
          (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
          (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
          (by clear * - hn1B hd0 hp7; omega) (by clear * - hm1 hd0 hp7; omega)
          (by rcases (show d0 % 3 = 0 ∨ d0 % 3 = 2 by clear * - hm1; omega) with hd | hd <;>
              (clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hdc hcap hd hmodB hn1B; omega))
          (by clear * - hcard hbsum hcsum hp7 hq4 hp_odd hq_odd hd0 hdc hcap hm1; omega) with ⟨b3, b1, c3, c1, hsp⟩
      exact ⟨d0, 2, 2, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
        by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_star3C_even {p q sA n3B n1B n3C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp_ev : p % 2 = 0)
    (_hn3B : 1 ≤ n3B) (_hn3C : 1 ≤ n3C) (hn1B : 2 ≤ n1B)
    (hcard : n3B + n1B + n3C + 1 = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 6)
    (hcsum : 3 * n3C = p + q + sA - 5) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 4 ∧ 1 ≤ v0 ∧ v0 < 3 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (4 - w0) + (3 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ 1 ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hp_ev hp7 hq4; omega
  have hmodB : n1B % 3 = 2 := by clear * - hbsum hcsum hp7 hq4; omega
  obtain ⟨dc, hdc⟩ : ∃ x, x = 3 * (p / 2) - 4 := ⟨_, rfl⟩
  by_cases hcap : dc ≤ p + sA
  · rcases h3_3C_13_split_ceil3 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := 1)
        (w0 := 1) (v0 := 2) (f0 := p) (d0 := dc)
        (by clear * - hdc hp7; omega) (by clear * - hdc hp7; omega)
        (by clear * - hdc hp7 hp_ev; omega) (by clear * - hdc hp7 hp_ev; omega)
        (by clear * - hbsum hcsum hcap hdc hq4 hp7; omega) (by clear * - hcsum hcap hq4; omega)
        (by clear * - hn1B hdc hp7; omega) (by clear * - hdc hp7; omega)
        (by clear * - hn1B hdc hp7 hp_ev; omega)
        (by clear * - hcard hbsum hcsum hcap hdc hp7 hq4 hp_ev hq_ev; omega) with ⟨b3, b1, c3, c1, hsp⟩
    exact ⟨dc, 1, 2, b3, b1, c3, c1, by clear * - hdc hp7 hp_ev; omega, hcap,
      by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩
  · obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
    by_cases hm1 : d0 % 3 = 1
    · rcases h3_3C_13_split_ceil3 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := 1)
          (w0 := 2) (v0 := 1) (f0 := p) (d0 := d0)
          (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
          (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
          (by clear * - hbsum hd0 hq4; omega) (by clear * - hcsum hd0 hq4; omega)
          (by clear * - hn1B hd0 hp7; omega) (by clear * - hm1 hd0 hp7; omega)
          (by clear * - hcard hbsum hcsum hp7 hq4 hqp hp_ev hq_ev hd0 hdc hcap hm1 hmodB hn1B; omega)
          (by clear * - hcard hbsum hcsum hp7 hq4 hqp hp_ev hq_ev hd0 hdc hcap hm1; omega) with ⟨b3, b1, c3, c1, hsp⟩
      exact ⟨d0, 2, 1, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
        by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩
    · rcases h3_3C_13_split_ceil3 (n3B := n3B) (n1B := n1B) (n3C := n3C) (n1C := 1)
          (w0 := 1) (v0 := 2) (f0 := p) (d0 := d0)
          (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
          (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
          (by clear * - hbsum hcsum hd0 hq4 hm1 hp7; omega) (by clear * - hcsum hd0 hq4; omega)
          (by clear * - hn1B hd0 hp7; omega) (by clear * - hm1 hd0 hp7; omega)
          (by rcases (show d0 % 3 = 0 ∨ d0 % 3 = 2 by clear * - hm1; omega) with hd | hd <;>
              (clear * - hcard hbsum hcsum hp7 hq4 hqp hp_ev hq_ev hd0 hdc hcap hd hmodB hn1B; omega))
          (by clear * - hcard hbsum hcsum hp7 hq4 hqp hp_ev hq_ev hd0 hdc hcap hm1; omega) with ⟨b3, b1, c3, c1, hsp⟩
      exact ⟨d0, 1, 2, b3, b1, c3, c1, by clear * - hd0; omega, by clear * - hd0; omega,
        by decide, by decide, by decide, by decide, by decide, by decide, hsp⟩

private lemma h3_3C_13_star3C_exists {p q sA n3B n1B n3C : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p)
    (hn3B : 1 ≤ n3B) (hn3C : 1 ≤ n3C) (hn1B : 2 ≤ n1B)
    (hcard : n3B + n1B + n3C + 1 = p + q - 6)
    (hbsum : 3 * n3B + n1B = p + q + sA - 6)
    (hcsum : 3 * n3C = p + q + sA - 5) :
    ∃ d0 w0 v0 b3 b1 c3 c1 : ℕ,
      p ≤ d0 ∧ d0 ≤ p + sA ∧
      1 ≤ w0 ∧ w0 < 4 ∧ 1 ≤ v0 ∧ v0 < 3 ∧
      3 ≤ w0 + v0 ∧ 3 ≤ (4 - w0) + (3 - v0) ∧
      b3 ≤ n3B ∧ b1 ≤ n1B ∧ c3 ≤ n3C ∧ c1 ≤ 1 ∧
      b3 + b1 + c3 + c1 = p - 3 ∧
      w0 + 3 * b3 + b1 = d0 ∧ v0 + 3 * c3 + c1 = d0 := by
  by_cases hp_odd : p % 2 = 1
  · exact h3_3C_13_star3C_odd hp7 hq4 hqp hp_odd hn3B hn3C hn1B hcard hbsum hcsum
  · exact h3_3C_13_star3C_even hp7 hq4 hqp (by omega) hn3B hn3C hn1B hcard hbsum hcsum

private lemma h3_3C_R1_aB_bW1_sC1_x1 {d p q sA aW sB bV f0 f1 d0 w0 v0 b3 b1 c3 : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hfq : f0 = p ∧ f1 = q ∨ f0 = q ∧ f1 = p)
    (hd0_lo : f0 ≤ d0) (hd0_hi : d0 ≤ f0 + sA)
    (hw0_lo : 1 ≤ w0) (hw0_hi : w0 < 3) (hv0_lo : 1 ≤ v0) (hv0_hi : v0 < 4)
    (hwv0 : 3 ≤ w0 + v0) (hwv1 : 3 ≤ (3 - w0) + (4 - v0))
    (hb3 : b3 ≤ aW - 2) (hb1 : b1 ≤ sB) (hc3 : c3 ≤ bV - 1)
    (hk0 : b3 + b1 + c3 = f0 - 3) (hwb : w0 + 3 * b3 + b1 = d0) (hvc : v0 + 3 * c3 = d0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf03 : 3 ≤ f0 := by rcases hfq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hp7 hq4; omega)
  have hf13 : 3 ≤ f1 := by rcases hfq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hp7 hq4; omega)
  have hres := h3_3C_13_c2h_of_split (d := d) (f₀ := f0) (f₁ := f1) (sA := sA)
    (hW := 3) (pW := 3) (hV := 4) (pV := 3) (w₂ := 1) (v₂ := 2)
    (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
    (w0 := w0) (v0 := v0) (d0 := d0) (b3 := b3) (b1 := b1) (c3 := c3) (c1 := 0)
    (B₂' := {2}) (C₂' := {1})
    hf03 hf13 (by rcases hfq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hd_eq; omega))
    (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    (h3_m2_x1 (x := 2) (w₂ := 1) (by decide) (by decide) (by decide))
    (by rcases hfq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hcard haW3 hbV2; omega))
    (by simp only [Multiset.sum_singleton]; clear * - hbsum haW3; omega)
    (by simp only [Multiset.sum_singleton]; clear * - hcsum hbV2; omega)
    (Or.inr ⟨by decide, by decide⟩) hd0_lo hd0_hi hw0_lo hw0_hi hv0_lo hv0_hi hwv0 hwv1
    hb3 hb1 hc3 le_rfl (by clear * - hk0; omega) hwb (by clear * - hvc; omega)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rcases hfq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfx
    · rw [hfx, Multiset.cons_swap]
  · rw [hfy]
    conv_rhs => rw [show aW = 1 + (1 + (aW - 2)) by clear * - haW3; omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
    ac_rfl
  · rw [hfz]
    conv_rhs => rw [show bV = 1 + (bV - 1) by clear * - hbV2; omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, Multiset.replicate_zero,
      ← Multiset.singleton_add, add_zero]
    ac_rfl

private lemma h3_3C_R1_aB_bW1_sC1_odd_cap {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hcap : 3 * (p / 2) - 1 ≤ p + sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by clear * - hbsum hcsum hsB2; omega
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hd_eq hp_odd hp7 hq4; omega
  obtain ⟨dc, hdc⟩ : ∃ x, x = 3 * (p / 2) - 1 := ⟨_, rfl⟩
  rw [← hdc] at hcap
  have hb_ne : (dc - 2 - sB + 2) / 3 ≤ (dc - 2) / 3 := by clear * - hsB3; omega
  have hc_ne : (dc - 2 - 0 + 2) / 3 ≤ (dc - 2) / 3 := by clear * - hdc hp7; omega
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
      (w0 := 2) (v0 := 2) (f0 := p) (d0 := dc)
      (by clear * - hdc hp7; omega) (by clear * - hdc hp7; omega)
      (by clear * - hdc hp7 hp_odd; omega) (by clear * - hdc hp7 hp_odd; omega)
      (by clear * - hbsum hd_eq hcap haW3 hq4; omega)
      (by clear * - hcsum hd_eq hcap hbV2 hq4; omega) hb_ne hc_ne
      (by clear * - hb_ne hc_ne hdc hp7 hp_odd; omega)
      (by clear * - hcard hbsum hcsum hd_eq hcap hdc haW3 hbV2 hp7 hq4 hp_odd hq_odd; omega)
      (by clear * - hcard hbsum hcsum hd_eq hcap hdc haW3 hbV2 hp7 hq4 hp_odd hq_odd; omega)
      (by clear * - hcard hbsum hcsum hd_eq hcap hdc haW3 hbV2 hp7 hq4 hp_odd hq_odd; omega)
      (by clear * - hdc hp7 hp_odd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact h3_3C_R1_aB_bW1_sC1_x1 (d0 := dc) (w0 := 2) (v0 := 2)
    hp7 hq4 hd_eq haW3 hbV2 hcard hbsum hcsum (Or.inl ⟨rfl, rfl⟩)
    (by clear * - hdc hp7 hp_odd; omega) hcap
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp.1 hsp.2.1 hsp.2.2.1 (by clear * - hsp; omega) (by clear * - hsp; omega) (by clear * - hsp; omega)

private lemma h3_3C_R1_aB_bW1_sC1_odd_d0_0 {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hncap : ¬ 3 * (p / 2) - 1 ≤ p + sA) (hd : (p + sA) % 3 = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by clear * - hbsum hcsum hsB2; omega
  have hmodB : sB % 3 = 0 := by clear * - hbsum hcsum; omega
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hd_eq hp_odd hp7 hq4; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
      (w0 := 1) (v0 := 3) (f0 := p) (d0 := d0)
      (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hbsum hd_eq hd0 haW3 hq4; omega)
      (by clear * - hcsum hd_eq hd0 hbV2 hq4; omega)
      (by clear * - hsB3; omega) (by clear * - hd hd0 hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd hmodB hsB3 haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hp7 hp_odd hd0 hncap hd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact h3_3C_R1_aB_bW1_sC1_x1 (d0 := d0) (w0 := 1) (v0 := 3)
    hp7 hq4 hd_eq haW3 hbV2 hcard hbsum hcsum (Or.inl ⟨rfl, rfl⟩)
    (by clear * - hd0; omega) (by clear * - hd0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp.1 hsp.2.1 hsp.2.2.1 (by clear * - hsp; omega) (by clear * - hsp; omega) (by clear * - hsp; omega)

private lemma h3_3C_R1_aB_bW1_sC1_odd_d0_1 {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hncap : ¬ 3 * (p / 2) - 1 ≤ p + sA) (hd : (p + sA) % 3 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by clear * - hbsum hcsum hsB2; omega
  have hmodB : sB % 3 = 0 := by clear * - hbsum hcsum; omega
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hd_eq hp_odd hp7 hq4; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB - 1) (n3C := bV - 1) (n1C := 1)
      (w0 := 1) (v0 := 3) (f0 := p) (d0 := d0)
      (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hbsum hd_eq hd0 haW3 hsB3 hq4 hq_odd; omega)
      (by clear * - hcsum hd_eq hd0 hbV2 hq4; omega)
      (by clear * - hsB3; omega) (by clear * - hd hd0 hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd hmodB hsB3 haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hp7 hp_odd hd0 hncap hd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  set B₀' : Multiset ℕ := Multiset.replicate b3 3 + Multiset.replicate b1 1
  set B₂' : Multiset ℕ := Multiset.replicate (aW - 2 - b3) 3 + Multiset.replicate 1 2 +
    Multiset.replicate (sB - b1) 1
  set C₀' : Multiset ℕ := Multiset.replicate c3 3 + Multiset.replicate c1 1
  set C₂' : Multiset ℕ := Multiset.replicate (bV - 1 - c3) 3 + Multiset.replicate (1 - c1) 1
  have hres := h3_M1_f3_driver (d := d) (f₀ := p) (f₂ := q) (sA := sA)
    (W₁ := 3) (W₂ := 3) (V₁ := 4) (V₂ := 3)
    (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (d₀ := d0) (d₁ := 3)
    (B₀' := B₀') (B₂' := B₂') (C₀' := C₀') (C₂' := C₂')
    (by clear * - hp7; omega) (by clear * - hq4; omega) hd_eq (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro x hx; simp only [B₀', Multiset.mem_add, Multiset.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    (by intro y hy; simp only [C₀', Multiset.mem_add, Multiset.mem_replicate] at hy
        rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    (by intro x hx; simp only [B₂', Multiset.mem_add, Multiset.mem_replicate] at hx
        rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide)
    (by intro y hy; simp only [C₂', Multiset.mem_add, Multiset.mem_replicate] at hy
        rcases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    (by clear * - hd0; omega) (by clear * - hd0 hd_eq; omega)
    (by simp only [B₀', C₀', Multiset.card_add, Multiset.card_replicate]; clear * - hsp; omega)
    (by simp only [B₂', C₂', Multiset.card_add, Multiset.card_replicate]; clear * - hcard haW3 hbV2 hsB3 hsp; omega)
    (by simp only [B₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hsp; omega)
    (by simp only [C₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hsp; omega)
    (by simp only [B₂', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hbsum hd_eq hd0 haW3 hsB3 hsp; omega)
    (by simp only [C₂', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hcsum hd_eq hd0 hbV2 hsp; omega)
    (Or.inl (by simp only [B₂', Multiset.mem_add, Multiset.mem_replicate]; right; exact ⟨by have hb1 := hsp.2.1; clear * - hsB3 hb1; omega, trivial⟩))
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]
    conv_rhs => rw [show aW = 1 + (1 + (b3 + (aW - 2 - b3))) by clear * - haW3 hsp; omega,
      show sB = b1 + (sB - b1) by clear * - hsB3 hsp; omega]
    simp only [B₀', B₂', Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
    ac_rfl
  · rw [hfz]
    conv_rhs => rw [show bV = 1 + (c3 + (bV - 1 - c3)) by clear * - hbV2 hsp; omega,
      show Multiset.replicate 1 (1 : ℕ) = Multiset.replicate c1 1 + Multiset.replicate (1 - c1) 1 by
        rw [← Multiset.replicate_add, show c1 + (1 - c1) = 1 by clear * - hsp; omega]]
    simp only [C₀', C₂', Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
    ac_rfl

private lemma h3_3C_R1_aB_bW1_sC1_odd_d0_2 {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_odd : p % 2 = 1) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hncap : ¬ 3 * (p / 2) - 1 ≤ p + sA) (hd : (p + sA) % 3 = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by clear * - hbsum hcsum hsB2; omega
  have hmodB : sB % 3 = 0 := by clear * - hbsum hcsum; omega
  have hq_odd : q % 2 = 1 := by clear * - hcard hbsum hcsum hd_eq hp_odd hp7 hq4; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
      (w0 := 2) (v0 := 2) (f0 := p) (d0 := d0)
      (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hp7 hp_odd hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hbsum hd_eq hd0 haW3 hq4; omega)
      (by clear * - hcsum hd_eq hd0 hbV2 hq4; omega)
      (by clear * - hsB3; omega) (by clear * - hd hd0 hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd hmodB hsB3 haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_odd hq_odd hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hp7 hp_odd hd0 hncap hd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact h3_3C_R1_aB_bW1_sC1_x1 (d0 := d0) (w0 := 2) (v0 := 2)
    hp7 hq4 hd_eq haW3 hbV2 hcard hbsum hcsum (Or.inl ⟨rfl, rfl⟩)
    (by clear * - hd0; omega) (by clear * - hd0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp.1 hsp.2.1 hsp.2.2.1 (by clear * - hsp; omega) (by clear * - hsp; omega) (by clear * - hsp; omega)

private lemma h3_3C_R1_aB_bW1_sC1_odd {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp_odd : p % 2 = 1) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hcap : 3 * (p / 2) - 1 ≤ p + sA
  · exact h3_3C_R1_aB_bW1_sC1_odd_cap hp7 hq4 hqp hp_odd hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hcap
  · rcases (show (p + sA) % 3 = 0 ∨ (p + sA) % 3 = 1 ∨ (p + sA) % 3 = 2 by omega) with hd | hd | hd
    · exact h3_3C_R1_aB_bW1_sC1_odd_d0_0 hp7 hq4 hqp hp_odd hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hcap hd
    · exact h3_3C_R1_aB_bW1_sC1_odd_d0_1 hp7 hq4 hqp hp_odd hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hcap hd
    · exact h3_3C_R1_aB_bW1_sC1_odd_d0_2 hp7 hq4 hqp hp_odd hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hcap hd

private lemma h3_3C_R1_aB_bW1_sC1_even_cap {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hcap : 3 * (p / 2) - 4 ≤ p + sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by clear * - hbsum hcsum hsB2; omega
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hd_eq hp_ev hp7 hq4; omega
  obtain ⟨dc, hdc⟩ : ∃ x, x = 3 * (p / 2) - 4 := ⟨_, rfl⟩
  rw [← hdc] at hcap
  have hb_ne : (dc - 1 - sB + 2) / 3 ≤ (dc - 1) / 3 := by clear * - hsB3; omega
  have hc_ne : (dc - 2 - 0 + 2) / 3 ≤ (dc - 2) / 3 := by clear * - hdc hp7; omega
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
      (w0 := 1) (v0 := 2) (f0 := p) (d0 := dc)
      (by clear * - hdc hp7; omega) (by clear * - hdc hp7; omega)
      (by clear * - hdc hp7 hp_ev; omega) (by clear * - hdc hp7 hp_ev; omega)
      (by clear * - hbsum hd_eq hcap haW3 hq4; omega)
      (by clear * - hcsum hd_eq hcap hbV2 hq4; omega) hb_ne hc_ne
      (by clear * - hb_ne hc_ne hdc hp7 hp_ev; omega)
      (by clear * - hcard hbsum hcsum hd_eq hcap hdc haW3 hbV2 hp7 hq4 hp_ev hq_ev; omega)
      (by clear * - hcard hbsum hcsum hd_eq hcap hdc haW3 hbV2 hp7 hq4 hp_ev hq_ev; omega)
      (by clear * - hcard hbsum hcsum hd_eq hcap hdc haW3 hbV2 hp7 hq4 hp_ev hq_ev; omega)
      (by clear * - hdc hp7 hp_ev; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact h3_3C_R1_aB_bW1_sC1_x1 (d0 := dc) (w0 := 1) (v0 := 2)
    hp7 hq4 hd_eq haW3 hbV2 hcard hbsum hcsum (Or.inl ⟨rfl, rfl⟩)
    (by clear * - hdc hp7 hp_ev; omega) hcap
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp.1 hsp.2.1 hsp.2.2.1 (by clear * - hsp; omega) (by clear * - hsp; omega) (by clear * - hsp; omega)

private lemma h3_3C_R1_aB_bW1_sC1_even_d0_0_gt {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hncap : ¬ 3 * (p / 2) - 4 ≤ p + sA) (hd : (p + sA) % 3 = 0) (hgt : p < p + sA) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by clear * - hbsum hcsum hsB2; omega
  have hmodB : sB % 3 = 0 := by clear * - hbsum hcsum; omega
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hd_eq hp_ev hp7 hq4; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd hgt
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
      (w0 := 1) (v0 := 2) (f0 := p) (d0 := d0 - 1)
      (by clear * - hp7 hgt; omega) (by clear * - hp7 hgt; omega)
      (by clear * - hp7 hp_ev hgt; omega) (by clear * - hp7 hgt; omega)
      (by clear * - hbsum hd_eq hd0 haW3 hq4; omega)
      (by clear * - hcsum hd_eq hd0 hbV2 hq4; omega)
      (by clear * - hsB3; omega) (by clear * - hd hgt hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hgt hncap hd hmodB hsB3 haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hgt hncap haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hgt hncap hd haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hgt hncap hd haW3 hbV2; omega)
      (by clear * - hp7 hp_ev hd0 hgt hncap hd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact h3_3C_R1_aB_bW1_sC1_x1 (d0 := d0 - 1) (w0 := 1) (v0 := 2)
    hp7 hq4 hd_eq haW3 hbV2 hcard hbsum hcsum (Or.inl ⟨rfl, rfl⟩)
    (by clear * - hgt; omega) (by clear * - hd0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp.1 hsp.2.1 hsp.2.2.1 (by clear * - hsp; omega) (by clear * - hsp; omega) (by clear * - hsp; omega)

private lemma h3_3C_R1_aB_bW1_sC1_even_d0_0_eq {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (_hncap : ¬ 3 * (p / 2) - 4 ≤ p + sA) (hd : (p + sA) % 3 = 0) (hsA0 : sA = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by omega
  have hmodB : sB % 3 = 0 := by omega
  have hq_ev : q % 2 = 0 := by omega
  have hq_mod : q % 3 = 2 := by clear * - hd_eq hcsum hd hsA0; omega
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
      (w0 := 1) (v0 := 2) (f0 := q) (d0 := q)
      (by clear * - hq4; omega) (by clear * - hq4; omega)
      (by clear * - hq_ev hq4; omega) (by clear * - hq4; omega)
      (by clear * - hbsum hd_eq hsA0 haW3 hp7 hq4; omega)
      (by clear * - hcsum hd_eq hsA0 hbV2 hp7 hq4; omega)
      (by clear * - hsB3 hq_mod hq4; omega) (by clear * - hq_mod hq4; omega)
      (by clear * - hcard hbsum hcsum hd_eq hsA0 haW3 hsB3 hmodB hbV2 hq_ev hq_mod hq4 hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hsA0 haW3 hsB3 hbV2 hq_ev hq4 hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hsA0 haW3 hsB3 hbV2 hq_ev hq_mod hq4 hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hsA0 haW3 hsB3 hbV2 hq_ev hq_mod hq4 hp7; omega)
      (by clear * - hq_ev hq_mod hq4; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact h3_3C_R1_aB_bW1_sC1_x1 (d0 := q) (w0 := 1) (v0 := 2)
    hp7 hq4 hd_eq haW3 hbV2 hcard hbsum hcsum (Or.inr ⟨rfl, rfl⟩)
    le_rfl (by clear * - hsA0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp.1 hsp.2.1 hsp.2.2.1 (by clear * - hsp; omega) (by clear * - hsp; omega) (by clear * - hsp; omega)

private lemma h3_3C_R1_aB_bW1_sC1_even_d0_0 {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp_ev : p % 2 = 0) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hncap : ¬ 3 * (p / 2) - 4 ≤ p + sA) (hd : (p + sA) % 3 = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hgt : p < p + sA
  · exact h3_3C_R1_aB_bW1_sC1_even_d0_0_gt hp7 hq4 hqp hp_ev hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hncap hd hgt
  · exact h3_3C_R1_aB_bW1_sC1_even_d0_0_eq hp7 hq4 hqp hp_ev hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hncap hd (by omega)

private lemma h3_3C_R1_aB_bW1_sC1_even_d0_1 {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hncap : ¬ 3 * (p / 2) - 4 ≤ p + sA) (hd : (p + sA) % 3 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by clear * - hbsum hcsum hsB2; omega
  have hmodB : sB % 3 = 0 := by clear * - hbsum hcsum; omega
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hd_eq hp_ev hp7 hq4; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
      (w0 := 2) (v0 := 1) (f0 := p) (d0 := d0)
      (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hbsum hd_eq hd0 haW3 hq4; omega)
      (by clear * - hcsum hd_eq hd0 hbV2 hq4; omega)
      (by clear * - hsB3; omega) (by clear * - hd hd0 hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hncap hd hmodB hsB3 haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hncap haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hp7 hp_ev hd0 hncap hd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact h3_3C_R1_aB_bW1_sC1_x1 (d0 := d0) (w0 := 2) (v0 := 1)
    hp7 hq4 hd_eq haW3 hbV2 hcard hbsum hcsum (Or.inl ⟨rfl, rfl⟩)
    (by clear * - hd0; omega) (by clear * - hd0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp.1 hsp.2.1 hsp.2.2.1 (by clear * - hsp; omega) (by clear * - hsp; omega) (by clear * - hsp; omega)

private lemma h3_3C_R1_aB_bW1_sC1_even_d0_2 {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp_ev : p % 2 = 0) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d)
    (hncap : ¬ 3 * (p / 2) - 4 ≤ p + sA) (hd : (p + sA) % 3 = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB3 : 3 ≤ sB := by clear * - hbsum hcsum hsB2; omega
  have hmodB : sB % 3 = 0 := by clear * - hbsum hcsum; omega
  have hq_ev : q % 2 = 0 := by clear * - hcard hbsum hcsum hd_eq hp_ev hp7 hq4; omega
  obtain ⟨d0, hd0⟩ : ∃ x, x = p + sA := ⟨_, rfl⟩
  rw [← hd0] at hd
  rcases h3_3C_13_split_ceil3_4 (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := 0)
      (w0 := 1) (v0 := 2) (f0 := p) (d0 := d0)
      (by clear * - hp7 hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hp7 hp_ev hd0; omega) (by clear * - hp7 hd0; omega)
      (by clear * - hbsum hd_eq hd0 haW3 hq4; omega)
      (by clear * - hcsum hd_eq hd0 hbV2 hq4; omega)
      (by clear * - hsB3; omega) (by clear * - hd hd0 hp7; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hncap hd hmodB hsB3 haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hncap haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hcard hbsum hcsum hd_eq hp7 hq4 hp_ev hq_ev hd0 hncap hd haW3 hbV2; omega)
      (by clear * - hp7 hp_ev hd0 hncap hd; omega) with
    ⟨b3, b1, c3, c1, hsp⟩
  exact h3_3C_R1_aB_bW1_sC1_x1 (d0 := d0) (w0 := 1) (v0 := 2)
    hp7 hq4 hd_eq haW3 hbV2 hcard hbsum hcsum (Or.inl ⟨rfl, rfl⟩)
    (by clear * - hd0; omega) (by clear * - hd0; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hsp.1 hsp.2.1 hsp.2.2.1 (by clear * - hsp; omega) (by clear * - hsp; omega) (by clear * - hsp; omega)

private lemma h3_3C_R1_aB_bW1_sC1_even {d p q sA aW sB bV : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp_ev : p % 2 = 0) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hsB2 : 2 ≤ sB) (hbV2 : 2 ≤ bV)
    (hcard : aW + 1 + sB + 1 + bV + 1 = p + q)
    (hbsum : aW * 3 + 2 + sB = d) (hcsum : 4 + bV * 3 + 1 = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hcap : 3 * (p / 2) - 4 ≤ p + sA
  · exact h3_3C_R1_aB_bW1_sC1_even_cap hp7 hq4 hqp hp_ev hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hcap
  · rcases (show (p + sA) % 3 = 0 ∨ (p + sA) % 3 = 1 ∨ (p + sA) % 3 = 2 by omega) with hd | hd | hd
    · exact h3_3C_R1_aB_bW1_sC1_even_d0_0 hp7 hq4 hqp hp_ev hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hcap hd
    · exact h3_3C_R1_aB_bW1_sC1_even_d0_1 hp7 hq4 hqp hp_ev hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hcap hd
    · exact h3_3C_R1_aB_bW1_sC1_even_d0_2 hp7 hq4 hqp hp_ev hd_eq haW3 hsB2 hbV2 hcard hbsum hcsum hcap hd

private lemma h3_3C_R1_aB_ge2 {d p q sA aW bW sB bV sC : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hd_eq : p + q + 3 + sA = d)
    (haW2 : 2 ≤ aW) (hbW2 : 2 ≤ bW) (hbV2 : 2 ≤ bV)
    (hsB1 : 1 ≤ sB) (hsC1 : 1 ≤ sC) (hsBC3 : 3 ≤ sB + sC)
    (hcard : aW + bW + sB + 1 + bV + sC = p + q)
    (hbsum : aW * 3 + bW * 2 + sB = d) (hcsum : 4 + bV * 3 + sC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate bW 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hres := h3_3C_gc_solve_q_or_p (d := d) (p := p) (q := q) (sA := sA)
    (hW := 3) (pW := 3) (hV := 4) (pV := 3) (w₂ := 1) (v₂ := 2) (d₂ := 3)
    (rB := 0) (rC := 0) (n1B := sB) (b1 := bW - 1) (a1 := aW - 2)
    (n1C := sC - 1) (b2 := bV - 1) (a2 := 0)
    (B₂' := {2}) (C₂' := {1})
    hp7 hq4 hqp hd_eq (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    (by simp) (by simp) (by simp) (h3_m2_x1 (x := 2) (w₂ := 1) (by decide) (by decide) (by decide))
    (by decide) (by clear * - hcard haW2 hbW2 hbV2 hsC1; omega)
    (by simp only [Multiset.sum_singleton]; clear * - hbsum haW2 hbW2; omega)
    (by simp only [Multiset.sum_singleton]; clear * - hcsum hbV2 hsC1; omega)
    (by clear * - hbW2; omega) (by clear * - hbV2; omega) (Or.inl hsB1) (Or.inr (by clear * - hbV2; omega))
    (Or.inr (Or.inl (by clear * - hbW2; omega))) (Or.inr (Or.inr rfl))
    (Or.inr (Or.inr ⟨by decide, by decide⟩)) (Or.inl hsB1)
    (fun _ _ _ _ => ⟨by decide, fun h => by omega⟩)
    (fun _ _ _ _ => ⟨by decide, fun h => by omega⟩)
    (fun _ _ h => by omega) (fun _ _ h => by omega)
    (fun _ _ _ _ => by clear * - hq4; omega) (fun _ _ _ _ => by clear * - hq4; omega)
    (fun hp7e hq7e h => by
      subst hp7e; subst hq7e
      clear * - hcard hbsum hcsum haW2 hbW2 hbV2 hsB1 hsC1 hsBC3 h hd_eq; omega)
    (fun _ _ h => by omega)
    (fun _ _ => ⟨by decide, by decide⟩)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, sp1List_coe, show (3 - 1 : ℕ) = 2 from rfl]
    conv_rhs => rw [show aW = 1 + (1 + (aW - 2)) by omega, show bW = (bW - 1) + 1 by omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, Multiset.replicate_zero,
      ← Multiset.singleton_add, add_zero]
    ac_rfl
  · rw [hfz, sp1List_coe, show (4 - 1 : ℕ) = 3 from rfl]
    conv_rhs => rw [show bV = 1 + (bV - 1) by omega, show sC = (sC - 1) + 1 by omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, Multiset.replicate_zero,
      ← Multiset.singleton_add, zero_add, add_zero]
    ac_rfl

private lemma h3_3C_R1_aB_eq1 {d p q sA aW sB bV sC : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hd_eq : p + q + 3 + sA = d)
    (haW3 : 3 ≤ aW) (hbV2 : 2 ≤ bV)
    (hsB1 : 1 ≤ sB) (hsC1 : 1 ≤ sC) (hsBC3 : 3 ≤ sB + sC)
    (hcard : aW + 1 + sB + 1 + bV + sC = p + q)
    (hbsum : aW * 3 + 1 * 2 + sB = d) (hcsum : 4 + bV * 3 + sC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate 1 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hsC2 : 2 ≤ sC
  · rcases h3_3C_13_ge1_exists (sA := sA) hp7 hq4 hqp
        (by clear * - haW3; omega : 1 ≤ aW - 2) (by clear * - hbV2; omega : 1 ≤ bV - 1)
        hsB1 (by clear * - hsC2; omega : 1 ≤ sC - 1)
        (by clear * - hcard haW3 hbV2 hsC2; omega)
        (by clear * - hbsum hd_eq haW3; omega)
        (by clear * - hcsum hd_eq hbV2 hsC2; omega) with
      ⟨d0, w0, v0, b3, b1, c3, c1, hd0_lo, hd0_hi, hw0_lo, hw0_hi, hv0_lo, hv0_hi,
       hwv0, hwv1, hb3, hb1, hc3, hc1, hk0, hwb, hvc⟩
    have hres := h3_3C_13_c2h_of_split (d := d) (f₀ := p) (f₁ := q) (sA := sA)
      (hW := 3) (pW := 3) (hV := 4) (pV := 3) (w₂ := 1) (v₂ := 2)
      (n3B := aW - 2) (n1B := sB) (n3C := bV - 1) (n1C := sC - 1)
      (w0 := w0) (v0 := v0) (d0 := d0) (b3 := b3) (b1 := b1) (c3 := c3) (c1 := c1)
      (B₂' := {2}) (C₂' := {1})
      (by clear * - hp7; omega) (by clear * - hq4; omega) hd_eq
      (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
      (h3_m2_x1 (x := 2) (w₂ := 1) (by decide) (by decide) (by decide))
      (by clear * - hcard haW3 hbV2 hsC2; omega)
      (by simp only [Multiset.sum_singleton]; clear * - hbsum haW3; omega)
      (by simp only [Multiset.sum_singleton]; clear * - hcsum hbV2 hsC2; omega)
      (Or.inr ⟨by decide, by decide⟩) hd0_lo hd0_hi hw0_lo hw0_hi hv0_lo hv0_hi hwv0 hwv1
      hb3 hb1 hc3 hc1 hk0 hwb hvc
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy]
      conv_rhs => rw [show aW = 1 + (1 + (aW - 2)) by clear * - haW3; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
      ac_rfl
    · rw [hfz]
      conv_rhs => rw [show bV = 1 + (bV - 1) by clear * - hbV2; omega,
        show sC = (sC - 1) + 1 by clear * - hsC2; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
      ac_rfl
  · have hsC1e : sC = 1 := by clear * - hsC1 hsC2; omega
    subst hsC1e
    by_cases hp_odd : p % 2 = 1
    · exact h3_3C_R1_aB_bW1_sC1_odd hp7 hq4 hqp hp_odd hd_eq haW3 (by clear * - hsBC3; omega) hbV2 hcard
        (by simpa using hbsum) hcsum
    · exact h3_3C_R1_aB_bW1_sC1_even hp7 hq4 hqp (by clear * - hp_odd; omega) hd_eq haW3 (by clear * - hsBC3; omega) hbV2 hcard
        (by simpa using hbsum) hcsum

private lemma h3_3C_R1_aB {d p q sA aW bW sB bV sC : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hd_eq : p + q + 3 + sA = d)
    (haW2 : 2 ≤ aW) (hbW1 : 1 ≤ bW) (hbV2 : 2 ≤ bV)
    (hsB1 : 1 ≤ sB) (hsC1 : 1 ≤ sC) (hsBC3 : 3 ≤ sB + sC)
    (hcard : aW + bW + sB + 1 + bV + sC = p + q)
    (hbsum : aW * 3 + bW * 2 + sB = d) (hcsum : 4 + bV * 3 + sC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW 3 + Multiset.replicate bW 2 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have habW4 : 4 ≤ aW + bW :=
    h3_3C_ab_ge4_of_3 hd_eq haW2 hbW1 (by omega : 3 ≤ 1 + bV) hsC1 (by omega) hbsum
  by_cases hbW2 : 2 ≤ bW
  · exact h3_3C_R1_aB_ge2 hp7 hq4 hqp hd_eq haW2 hbW2 hbV2 hsB1 hsC1 hsBC3 hcard hbsum hcsum
  · have hbW1e : bW = 1 := by omega
    subst hbW1e
    exact h3_3C_R1_aB_eq1 hp7 hq4 hqp hd_eq (by omega) hbV2 hsB1 hsC1 hsBC3 hcard hbsum hcsum

private lemma h3_3C_R1_44 {d p q sA bW sB bV sC : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hbW2 : 2 ≤ bW) (hbV2 : 2 ≤ bV) (hsB2 : 2 ≤ sB) (hsC1 : 1 ≤ sC)
    (hcard : 1 + bW + sB + 1 + bV + sC = p + q)
    (hbsum : 4 + bW * 3 + sB = d) (hcsum : 4 + bV * 3 + sC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate 1 4 + Multiset.replicate bW 3 + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate 1 4 + Multiset.replicate bV 3 + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hsC2 : 2 ≤ sC
  · rcases h3_3C_13_ge1_exists (sA := sA) hp7 hq4 hqp
        (by clear * - hbW2; omega : 1 ≤ bW - 1) (by clear * - hbV2; omega : 1 ≤ bV - 1)
        (by clear * - hsB2; omega : 1 ≤ sB - 1) (by clear * - hsC2; omega : 1 ≤ sC - 1)
        (by clear * - hcard hbW2 hbV2 hsB2 hsC2; omega)
        (by clear * - hbsum hd_eq hbW2 hsB2; omega)
        (by clear * - hcsum hd_eq hbV2 hsC2; omega) with
      ⟨d0, w0, v0, b3, b1, c3, c1, hd0_lo, hd0_hi, hw0_lo, hw0_hi, hv0_lo, hv0_hi,
       hwv0, hwv1, hb3, hb1, hc3, hc1, hk0, hwb, hvc⟩
    have hres := h3_3C_13_c2h_of_split (d := d) (f₀ := p) (f₁ := q) (sA := sA)
      (hW := 3) (pW := 4) (hV := 4) (pV := 3) (w₂ := 2) (v₂ := 2)
      (n3B := bW - 1) (n1B := sB - 1) (n3C := bV - 1) (n1C := sC - 1)
      (w0 := w0) (v0 := v0) (d0 := d0) (b3 := b3) (b1 := b1) (c3 := c3) (c1 := c1)
      (B₂' := {1}) (C₂' := {1})
      (by clear * - hp7; omega) (by clear * - hq4; omega) hd_eq
      (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
      h3_m2_2121 (by clear * - hcard hbW2 hbV2 hsB2 hsC2; omega)
      (by simp only [Multiset.sum_singleton]; clear * - hbsum hbW2 hsB2; omega)
      (by simp only [Multiset.sum_singleton]; clear * - hcsum hbV2 hsC2; omega)
      (Or.inr ⟨by decide, by decide⟩) hd0_lo hd0_hi hw0_lo hw0_hi hv0_lo hv0_hi hwv0 hwv1
      hb3 hb1 hc3 hc1 hk0 hwb hvc
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy]
      conv_rhs => rw [show bW = 1 + (bW - 1) by clear * - hbW2; omega,
        show sB = (sB - 1) + 1 by clear * - hsB2; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
      ac_rfl
    · rw [hfz]
      conv_rhs => rw [show bV = 1 + (bV - 1) by clear * - hbV2; omega,
        show sC = (sC - 1) + 1 by clear * - hsC2; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
      ac_rfl
  · have hsC1e : sC = 1 := by clear * - hsC1 hsC2; omega
    subst hsC1e
    have hsB4 : 4 ≤ sB := by clear * - hbsum hcsum hsB2; omega
    rcases h3_3C_13_star3C_exists (sA := sA) hp7 hq4 hqp
        (by clear * - hbW2; omega : 1 ≤ bW - 1) (by clear * - hbV2; omega : 1 ≤ bV - 1)
        (by clear * - hsB4; omega : 2 ≤ sB - 2)
        (by clear * - hcard hbW2 hbV2 hsB4; omega)
        (by clear * - hbsum hd_eq hbW2 hsB4; omega)
        (by clear * - hcsum hd_eq hbV2; omega) with
      ⟨d0, w0, v0, b3, b1, c3, c1, hd0_lo, hd0_hi, hw0_lo, hw0_hi, hv0_lo, hv0_hi,
       hwv0, hwv1, hb3, hb1, hc3, hc1, hk0, hwb, hvc⟩
    have hres := h3_3C_13_c2h_of_split (d := d) (f₀ := p) (f₁ := q) (sA := sA)
      (hW := 4) (pW := 3) (hV := 3) (pV := 4) (w₂ := 1) (v₂ := 3)
      (n3B := bW - 1) (n1B := sB - 2) (n3C := bV - 1) (n1C := 1)
      (w0 := w0) (v0 := v0) (d0 := d0) (b3 := b3) (b1 := b1) (c3 := c3) (c1 := c1)
      (B₂' := {1, 1}) (C₂' := 0)
      (by clear * - hp7; omega) (by clear * - hq4; omega) hd_eq
      (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
      h3_m2_star3C (by clear * - hcard hbW2 hbV2 hsB4; omega)
      (by simp only [Multiset.sum_pair]; clear * - hbsum hbW2 hsB4; omega)
      (by simp only [Multiset.sum_zero]; clear * - hcsum hbV2; omega)
      (Or.inr ⟨by decide, by decide⟩) hd0_lo hd0_hi hw0_lo hw0_hi hv0_lo hv0_hi hwv0 hwv1
      hb3 hb1 hc3 hc1 hk0 hwb hvc
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
    · rw [hfy]
      conv_rhs => rw [show bW = 1 + (bW - 1) by clear * - hbW2; omega,
        show sB = (sB - 2) + (1 + 1) by clear * - hsB4; omega]
      simp only [Multiset.insert_eq_cons, Multiset.replicate_add, Multiset.replicate_one,
        ← Multiset.singleton_add]
      ac_rfl
    · rw [hfz]
      conv_rhs => rw [show bV = 1 + (bV - 1) by clear * - hbV2; omega]
      simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add, add_zero]
      ac_rfl

private lemma h3_sp1_cons2_eq {W aW bW sB r : ℕ}
    (haW1 : 1 ≤ aW) (hbW1 : 1 ≤ bW) (hsB : 1 + r ≤ sB) :
    let pW := if 2 ≤ aW then W else W - 1
    let b1 := if 2 ≤ aW then bW else bW - 1
    let a1 := if 2 ≤ aW then aW - 2 else 0
    W ::ₘ pW ::ₘ ((sp1List (sB - 1 - r) b1 a1 W : Multiset ℕ) + Multiset.replicate r 1 + {1}) =
      Multiset.replicate aW W + Multiset.replicate bW (W - 1) + Multiset.replicate sB 1 := by
  intro pW b1 a1
  rw [sp1List_coe]
  by_cases h2 : 2 ≤ aW
  · simp only [pW, b1, a1, if_pos h2]
    conv_rhs => rw [show aW = 1 + (1 + (aW - 2)) by omega, show sB = (sB - 1 - r) + r + 1 by omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, ← Multiset.singleton_add]
    ac_rfl
  · simp only [pW, b1, a1, if_neg h2]
    conv_rhs => rw [show aW = 1 by omega, show bW = 1 + (bW - 1) by omega,
        show sB = (sB - 1 - r) + r + 1 by omega]
    simp only [Multiset.replicate_add, Multiset.replicate_one, Multiset.replicate_zero,
      ← Multiset.singleton_add, zero_add]
    ac_rfl

private lemma h3_3C_R1_gen_side_params {W aW bW pW b1 a1 : ℕ}
    (hW3 : 3 ≤ W) (haW1 : 1 ≤ aW) (hbW1 : 1 ≤ bW) (habW3 : 3 ≤ aW + bW) (hW3a : W = 3 → 2 ≤ aW)
    (hpW : pW = if 2 ≤ aW then W else W - 1)
    (hb1 : b1 = if 2 ≤ aW then bW else bW - 1)
    (ha1 : a1 = if 2 ≤ aW then aW - 2 else 0) :
    3 ≤ pW ∧ pW ≤ W ∧ 1 ≤ b1 ∧ b1 + a1 + 2 = aW + bW ∧
    b1 * (W - 1) + a1 * W + W + pW = aW * W + bW * (W - 1) := by
  subst hpW; subst hb1; subst ha1
  split_ifs with h
  · refine ⟨hW3, le_rfl, hbW1, by omega, ?_⟩
    have h2 : (aW - 2) * W + W + W = aW * W := by
      have h3 : aW - 2 + 2 = aW := by clear * - h; omega
      calc (aW - 2) * W + W + W = (aW - 2 + 2) * W := by ring
        _ = aW * W := by rw [h3]
    clear * - h2; omega
  · have haW1e : aW = 1 := by clear * - haW1 h; omega
    have hWne3 : W ≠ 3 := fun hW => h (hW3a hW)
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    have hb1e : (bW - 1) * (W - 1) + (W - 1) = bW * (W - 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel hbW1]
    rw [haW1e]; simp only [zero_mul, add_zero, one_mul]; clear * - hb1e; omega

private lemma h3_3C_R1_gen {d p q sA W aW bW sB V aV bV sC : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hwv7 : 7 ≤ W + V)
    (haW1 : 1 ≤ aW) (hbW1 : 1 ≤ bW) (habW3 : 3 ≤ aW + bW) (hW3a : W = 3 → 2 ≤ aW)
    (haV1 : 1 ≤ aV) (hbV1 : 1 ≤ bV) (habV3 : 3 ≤ aV + bV) (hV3a : V = 3 → 2 ≤ aV)
    (hsB2 : 2 ≤ sB) (hsC1 : 1 ≤ sC)
    (hcard : aW + bW + sB + aV + bV + sC = p + q)
    (hbsum : aW * W + bW * (W - 1) + sB = d)
    (hcsum : aV * V + bV * (V - 1) + sC = d)
    (hq4_53 : ¬ (q = 4 ∧ W = 5 ∧ V = 3))
    (hR1aB : ¬ (W = 3 ∧ V = 4 ∧ aV = 1))
    (hR1aC : ¬ (W = 4 ∧ aW = 1 ∧ V = 3))
    (hR1b44 : ¬ (W = 4 ∧ aW = 1 ∧ V = 4 ∧ aV = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW W + Multiset.replicate bW (W - 1) + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate aV V + Multiset.replicate bV (V - 1) + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set pW := if 2 ≤ aW then W else W - 1
  set b1 := if 2 ≤ aW then bW else bW - 1
  set a1 := if 2 ≤ aW then aW - 2 else 0
  set pV := if 2 ≤ aV then V else V - 1
  set b2 := if 2 ≤ aV then bV else bV - 1
  set a2 := if 2 ≤ aV then aV - 2 else 0
  rcases h3_3C_R1_gen_side_params (pW := pW) (b1 := b1) (a1 := a1)
      hW3 haW1 hbW1 habW3 hW3a rfl rfl rfl with
    ⟨hpW3, hpW_le, hb1_ge1, hlenB, hsumB_rem⟩
  rcases h3_3C_R1_gen_side_params (pW := pV) (b1 := b2) (a1 := a2)
      hV3 haV1 hbV1 habV3 hV3a rfl rfl rfl with
    ⟨hpV3, hpV_le, hb2_ge1, hlenC, hsumC_rem⟩
  have hpwv7 : 7 ≤ pW + pV := by
    by_contra hlt
    have hpW3e : pW = 3 := by clear * - hlt hpW3 hpV3; omega
    have hpV3e : pV = 3 := by clear * - hlt hpW3 hpV3; omega
    by_cases hW3e : W = 3
    · have hV4e : V = 4 ∧ aV = 1 := by simp only [pV] at hpV3e; split_ifs at hpV3e <;> omega
      exact hR1aB ⟨hW3e, hV4e.1, hV4e.2⟩
    · have hW4e : W = 4 ∧ aW = 1 := by simp only [pW] at hpW3e; split_ifs at hpW3e <;> omega
      by_cases hV3e : V = 3
      · exact hR1aC ⟨hW4e.1, hW4e.2, hV3e⟩
      · have hV4e : V = 4 ∧ aV = 1 := by simp only [pV] at hpV3e; split_ifs at hpV3e <;> omega
        exact hR1b44 ⟨hW4e.1, hW4e.2, hV4e.1, hV4e.2⟩
  set rB := if (pW - 2 = 1 ∧ pV - 2 = 2) ∨ (pW - 2 = 2 ∧ pV - 2 = 1) then 0 else 1
  have hrB_le1 : rB ≤ 1 := by simp only [rB]; split_ifs <;> omega
  have hres := h3_3C_gc_solve_q_or_p (d := d) (p := p) (q := q) (sA := sA)
    (hW := W) (pW := pW) (hV := V) (pV := pV) (w₂ := 2) (v₂ := 2) (d₂ := 3)
    (rB := rB) (rC := 0) (n1B := sB - 1 - rB) (b1 := b1) (a1 := a1)
    (n1C := sC - 1) (b2 := b2) (a2 := a2)
    (B₂' := {1}) (C₂' := {1})
    hp7 hq4 hqp hd_eq hW3 hV3 hwv7 hpW3 hpV3
    (by clear * - hpW3; omega) (by clear * - hpV3; omega)
    (by clear * - hpW_le hW3; omega) (by clear * - hpV_le hV3; omega)
    (by clear * - hpwv7 hpW3 hpV3; omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) h3_m2_2121
    (by clear * - hrB_le1; omega)
    (by clear * - hcard hlenB hlenC hsB2 hsC1 hrB_le1; omega)
    (by simp only [Multiset.sum_singleton]; clear * - hbsum hsumB_rem hsB2 hrB_le1; omega)
    (by simp only [Multiset.sum_singleton]; clear * - hcsum hsumC_rem hsC1; omega)
    (by clear * - hb1_ge1; omega) (by clear * - hb2_ge1; omega)
    (Or.inr hb1_ge1) (Or.inr hb2_ge1)
    (Or.inr (Or.inl hb1_ge1)) (Or.inr (Or.inl hb2_ge1))
    (by simp only [rB]; split_ifs with h
        · rcases h with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · exact Or.inl (by omega))
    (by by_cases hr0 : rB = 0
        · exact Or.inl (by clear * - hsB2 hr0; omega)
        · exact Or.inr (Or.inr ⟨by clear * - hrB_le1 hr0; omega, rfl, rfl, rfl, rfl, rfl, hpwv7⟩))
    (fun hW5 _ hW5_V3 _ => by
      refine ⟨by clear * - hpW_le hW5; omega, fun h3 => ?_⟩
      have hW5e : W = 5 := by clear * - hpW_le hW5 h3; omega
      have hV3e : V = 3 := hW5_V3 hW5e
      have hpV3e : pV = 3 := by clear * - hpV3 hpV_le hV3e; omega
      exact ⟨hW5e, hV3e, by clear * - hpV3e; omega⟩)
    (fun _ hV5 _ hV5_W3 => by
      refine ⟨by clear * - hpV_le hV5; omega, fun h3 => ?_⟩
      have hV5e : V = 5 := by clear * - hpV_le hV5 h3; omega
      have hW3e : W = 3 := hV5_W3 hV5e
      have hpW3e : pW = 3 := by clear * - hpW3 hpW_le hW3e; omega
      exact ⟨hV5e, hW3e, by clear * - hpW3e; omega⟩)
    (fun _ _ h => by clear * - h; omega)
    (fun hW5 _ ⟨hq4e, hV3e, hpV3e, _, hrB1⟩ => by
      by_cases hW5e : W = 5
      · exact hq4_53 ⟨hq4e, hW5e, hV3e⟩
      · have hW4e : W = 4 := by clear * - hW5 hW5e hV3e hwv7; omega
        have haW2 : 2 ≤ aW := by by_contra h; exact hR1aC ⟨hW4e, by clear * - haW1 h; omega, hV3e⟩
        have hpW4e : pW = 4 := by simp only [pW, haW2, ↓reduceIte, hW4e]
        have hpV3e' : pV = 3 := by clear * - hpV3 hpV3e; omega
        have hrB0 : rB = 0 := by simp only [rB, hpW4e, hpV3e']; decide
        clear * - hrB0 hrB1; omega)
    (fun _ hW5 _ hW5_V3 => by
      by_cases h3 : pW - 2 = 3
      · have hW5e : W = 5 := by clear * - hpW_le hW5 h3; omega
        have hV3e : V = 3 := hW5_V3 hW5e
        have hq5 : 5 ≤ q := by by_contra h; exact hq4_53 ⟨by clear * - hq4 h; omega, hW5e, hV3e⟩
        clear * - h3 hq5 hrB_le1; omega
      · clear * - hpW_le hW5 h3 hq4 hrB_le1; omega)
    (fun _ _ hV5 _ => by clear * - hpV_le hV5 hq4; omega)
    (fun hp7e hq7e ⟨hW3e, hV4e, ha10, ha20, hb1ge, hb2ge⟩ => by
      subst hp7e; subst hq7e
      have hpW3e : pW = 3 := by clear * - hpW3 hpW_le hW3e; omega
      have haV2 : 2 ≤ aV := by by_contra h; exact hR1aB ⟨hW3e, hV4e, by clear * - haV1 h; omega⟩
      have hpV4e : pV = 4 := by simp only [pV, haV2, ↓reduceIte, hV4e]
      have hrB0 : rB = 0 := by simp only [rB, hpW3e, hpV4e]; decide
      rw [hW3e, hpW3e, ha10] at hsumB_rem
      rw [hW3e] at hbsum
      rw [hV4e, hpV4e, ha20] at hsumC_rem
      rw [hV4e] at hcsum
      clear * - hcard hbsum hcsum hlenB hlenC hsumB_rem hsumC_rem ha10 ha20 hb1ge hb2ge hsB2 hsC1 hrB0 hd_eq; omega)
    (fun hp7e hq7e ⟨hW4e, hV3e, ha10, ha20, hb1ge, hb2ge⟩ => by
      subst hp7e; subst hq7e
      have hpV3e : pV = 3 := by clear * - hpV3 hpV_le hV3e; omega
      have haW2 : 2 ≤ aW := by by_contra h; exact hR1aC ⟨hW4e, by clear * - haW1 h; omega, hV3e⟩
      have hpW4e : pW = 4 := by simp only [pW, haW2, ↓reduceIte, hW4e]
      have hrB0 : rB = 0 := by simp only [rB, hpW4e, hpV3e]; decide
      rw [hW4e, hpW4e, ha10] at hsumB_rem
      rw [hW4e] at hbsum
      rw [hV3e, hpV3e, ha20] at hsumC_rem
      rw [hV3e] at hcsum
      clear * - hcard hbsum hcsum hlenB hlenC hsumB_rem hsumC_rem ha10 ha20 hb1ge hb2ge hsB2 hsC1 hrB0 hd_eq; omega)
    (fun _ _ => ⟨hpW_le, hpV_le⟩)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]
    exact h3_sp1_cons2_eq (W := W) (aW := aW) (bW := bW) (sB := sB) (r := rB)
      haW1 hbW1 (by clear * - hsB2 hrB_le1; omega)
  · rw [hfz]
    simpa [Nat.sub_zero] using h3_sp1_cons2_eq (W := V) (aW := aV) (bW := bV) (sB := sC) (r := 0)
      haV1 hbV1 (by clear * - hsC1; omega)

/-- Complete Regime 1 (`2 ≤ sB ∧ 1 ≤ sC`) for `H3.R1.H2` (`3C`, both spread-1). -/
private lemma h3_3C_R1 {d p q sA W aW bW sB V aV bV sC : ℕ}
    (hp7 : 7 ≤ p) (hq4 : 4 ≤ q) (hqp : q ≤ p) (hd_eq : p + q + 3 + sA = d)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hwv7 : 7 ≤ W + V)
    (haW1 : 1 ≤ aW) (hbW1 : 1 ≤ bW) (habW3 : 3 ≤ aW + bW) (hW3a : W = 3 → 2 ≤ aW)
    (haV1 : 1 ≤ aV) (hbV1 : 1 ≤ bV) (habV3 : 3 ≤ aV + bV) (hV3a : V = 3 → 2 ≤ aV)
    (hsB2 : 2 ≤ sB) (hsC1 : 1 ≤ sC)
    (hcard : aW + bW + sB + aV + bV + sC = p + q)
    (hbsum : aW * W + bW * (W - 1) + sB = d)
    (hcsum : aV * V + bV * (V - 1) + sC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate aW W + Multiset.replicate bW (W - 1) + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate aV V + Multiset.replicate bV (V - 1) + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hq4_53 : q = 4 ∧ W = 5 ∧ V = 3
  · rcases hq4_53 with ⟨rfl, rfl, rfl⟩
    exact h3_3C_M1q4_53 hp7 hd_eq haW1 hbW1 (by clear * - hsB2; omega) (hV3a rfl) hbV1 hsC1 hcard hbsum hcsum
  by_cases hq4_35 : q = 4 ∧ W = 3 ∧ V = 5
  · rcases hq4_35 with ⟨rfl, rfl, rfl⟩
    apply h3_3C_symm_bc
    exact h3_3C_M1q4_53 hp7 hd_eq haV1 hbV1 hsC1 (hW3a rfl) hbW1 (by clear * - hsB2; omega) (by clear * - hcard; omega) hcsum hbsum
  by_cases hR1aB : W = 3 ∧ V = 4 ∧ aV = 1
  · rcases hR1aB with ⟨rfl, rfl, rfl⟩
    exact h3_3C_R1_aB hp7 hq4 hqp hd_eq (hW3a rfl) hbW1 (by clear * - habV3; omega) (by clear * - hsB2; omega) hsC1
      (by clear * - hsB2 hsC1; omega) hcard hbsum (by simpa using hcsum)
  by_cases hR1aC : W = 4 ∧ aW = 1 ∧ V = 3
  · rcases hR1aC with ⟨rfl, rfl, rfl⟩
    apply h3_3C_symm_bc
    exact h3_3C_R1_aB hp7 hq4 hqp hd_eq (hV3a rfl) hbV1 (by clear * - habW3; omega) hsC1 (by clear * - hsB2; omega)
      (by clear * - hsB2 hsC1; omega) (by clear * - hcard; omega) hcsum (by simpa using hbsum)
  by_cases hR1b44 : W = 4 ∧ aW = 1 ∧ V = 4 ∧ aV = 1
  · rcases hR1b44 with ⟨rfl, rfl, rfl, rfl⟩
    exact h3_3C_R1_44 hp7 hq4 hqp hd_eq (by clear * - habW3; omega) (by clear * - habV3; omega) hsB2 hsC1
      hcard (by simpa using hbsum) (by simpa using hcsum)
  exact h3_3C_R1_gen hp7 hq4 hqp hd_eq hW3 hV3 hwv7 haW1 hbW1 habW3 hW3a haV1 hbV1 habV3 hV3a
    hsB2 hsC1 hcard hbsum hcsum hq4_53 hR1aB hR1aC hR1b44

private theorem solution_impl : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by

  intro d hd a b c
  dsimp only
  intro hall ha3 hcard htwo1 hge2 h2a h3a hc3 hnot33 hnot6 hnot_cb hnot_cc hsp1 hsub
  have ha : Branch d a := (hall a (by simp)).1
  have hb : Branch d b ∧ 3 ≤ (b.filter (2 ≤ ·)).card ∧ 2 ≤ (b.filter (3 ≤ ·)).card := hall b (by simp)
  have hc : Branch d c ∧ 3 ≤ (c.filter (2 ≤ ·)).card ∧ 2 ≤ (c.filter (3 ≤ ·)).card := hall c (by simp)
  rcases h3_decomp_a ha ha3 h2a h3a hc3 hnot6 with ⟨p, q, sA, hq4, hqp, hp7, ha_eq, hd_eq, ha_c1⟩
  rcases hsp1 with ⟨W, V, hspB, hspC⟩
  rcases h3_decomp_spread1 hb.1 hb.2.1 hb.2.2 hnot_cb hspB with
    ⟨hW3, haW1, hbW1, habW3, hW3a, hb_eq, hb_sum, hb_card⟩
  rcases h3_decomp_spread1 hc.1 hc.2.1 hc.2.2 hnot_cc hspC with
    ⟨hV3, haV1, hbV1, habV3, hV3a, hc_eq, hc_sum, hc_card⟩
  set aW := b.count W; set bW := b.count (W - 1); set sB := b.count 1
  set aV := c.count V; set bV := c.count (V - 1); set sC := c.count 1
  have hwv7 : 7 ≤ W + V := by
    by_contra hlt
    have hW3e : W = 3 := by omega
    have hV3e : V = 3 := by omega
    exact hnot33 ⟨fun x hx => by rcases hspB x hx with rfl | rfl | rfl <;> omega,
      fun y hy => by rcases hspC y hy with rfl | rfl | rfl <;> omega⟩
  have ha_card : a.card = sA + 3 := by rw [ha_eq]; simp
  have hcard_all : aW + bW + sB + aV + bV + sC = p + q := by
    clear * - hcard ha_card hb_card hc_card hd_eq; omega
  rw [ha_eq, hb_eq, hc_eq]

  rcases hsub with ⟨hsB2, hc1⟩ | ⟨hsC2, hb1⟩
  · have hsC1 : 1 ≤ sC := Multiset.count_pos.mpr hc1
    exact h3_3C_R1 hp7 hq4 hqp hd_eq hW3 hV3 hwv7 haW1 hbW1 habW3 hW3a haV1 hbV1 habV3 hV3a hsB2 hsC1 hcard_all hb_sum hc_sum
  · have hsB1 : 1 ≤ sB := Multiset.count_pos.mpr hb1
    exact h3_3C_symm_bc (h3_3C_R1 hp7 hq4 hqp hd_eq hV3 hW3 (by omega) haV1 hbV1 habV3 hV3a haW1 hbW1 habW3 hW3a hsC2 hsB1
      (by omega) hc_sum hb_sum)

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1.solution_impl
