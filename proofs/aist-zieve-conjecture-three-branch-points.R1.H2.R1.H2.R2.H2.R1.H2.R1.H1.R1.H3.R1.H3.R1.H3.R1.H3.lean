import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Higher-genus h = 1 Zieve conjecture (3B, sB = 0, 4 <= W, sC = 1, W <= y0)
-- Credit: @pokemonlover1234
--
-- Proves H3 of H3.R1.H3.R1.H3.R1 (Branch B1b) via chain-2-hub, Tri3, and M1 edge gluing.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3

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

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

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
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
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
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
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
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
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
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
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
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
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
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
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
    omega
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
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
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
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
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
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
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
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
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
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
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
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

/-- Lift a multi-tree on `d - 1` darts to a marked `(1, v)` edge on `d` darts via `lift_opB`. -/
private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  rcases lift_opB hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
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
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Symmetric lift of a multi-tree on `d - 1` darts to a marked `(w, 1)` edge on `d` darts. -/
private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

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

/-- Subdivision of a `2`-cycle `(a, b)` of `z`: adds a `2`-cycle to `y` and a `2`-cycle to `z`,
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
  have hxyz' : x' * y' * z' = 1 := by
    rw [mul_assoc, hyz_eq]
    calc (swap b' p0 * swap a' p1 * x0) * (x0⁻¹ * swap a' p1 * swap b' p0)
        = swap b' p0 * swap a' p1 * (x0 * x0⁻¹) * swap a' p1 * swap b' p0 := by group
      _ = swap b' p0 * (swap a' p1 * swap a' p1) * swap b' p0 := by simp [mul_assoc]
      _ = 1 := by simp
  have htr' : Transitive x' y' z' := by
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
  -- fullCycleType y'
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
  -- fullCycleType z'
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
  have hoLz'_succ : ∀ u : Fin d, u ≠ a → u ≠ b → oL z' u.succ.succ = oL z u := by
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
  -- fullCycleType x' via x1 = swap a' p1 * x0 and x' = swap b' p0 * x1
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

/-- Single-cycle torus gluing preserving a disjoint marked edge `(w, v)`. -/
private lemma hasR1Edge_glue_torus_preserve {d d₂ f w v w' w₂ : ℕ}
    {br c b₂_rem c₂ : Multiset ℕ} (hf1 : 1 ≤ f) (hfd : f ≤ d)
    (hr : HasR1Edge d f (w ::ₘ w' ::ₘ br) c w v)
    {x₂ y₂ z₂ : Perm (Fin d₂)} (u₂ : Fin d₂)
    (hxyz₂ : x₂ * y₂ * z₂ = 1) (htr₂ : Transitive x₂ y₂ z₂)
    (hfx₂ : fullCycleType x₂ = {d₂}) (hfy₂ : fullCycleType y₂ = w₂ ::ₘ b₂_rem)
    (hfz₂ : fullCycleType z₂ = c₂) (hou₂ : oL y₂ u₂ = w₂) :
    HasR1Edge (d + d₂) (f + d₂) (w ::ₘ (w' + w₂) ::ₘ (br + b₂_rem)) (c + c₂) w v := by
  rcases hr with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfx ▸ Multiset.mem_cons_self f _) with ⟨g, hg⟩
  rcases exists_other_elem_of_fullCycleType y u (by rw [hyu, hfy]) with ⟨u₁, hny_u, hu₁⟩
  rcases exists_face_dart_y_gen hxyz htr hf1 hfx hg u₁ with ⟨e₁, he₁_y, he₁_x⟩
  have hoe₁_y : oL y e₁ = w' := (oL_of_sameCycle he₁_y).symm.trans hu₁
  have hoe₁_x : oL x (y e₁) = f := (oL_of_sameCycle he₁_x).symm.trans hg
  have hox₂ : oL x₂ (y₂ u₂) = d₂ := oL_eq_of_fullCycleType_singleton hfx₂ (y₂ u₂)
  set i₁ := finSumFinEquiv (Sum.inl e₁)
  set i₂ := finSumFinEquiv (Sum.inr u₂)
  set j₁ := finSumFinEquiv (Sum.inl (y e₁))
  set j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
  set u' := finSumFinEquiv (Sum.inl u : Fin d ⊕ Fin d₂)
  have hnx : ¬ (permSum x x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x x₂ (y e₁) (y₂ u₂)
  have hny : ¬ (permSum y y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y y₂ e₁ u₂
  have hfx' : fullCycleType (permSum x x₂ * swap j₁ j₂) =
      (f + d₂) ::ₘ Multiset.replicate (d + d₂ - (f + d₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_x, hox₂, hfx, hfx₂] at h
    have hpair : ({f, d₂} : Multiset ℕ) = {f} + {d₂} := rfl
    rw [hpair] at h; rw [show d + d₂ - (f + d₂) = d - f by omega]
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hfy' : fullCycleType (permSum y y₂ * swap i₁ i₂) = w ::ₘ (w' + w₂) ::ₘ (br + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hoe₁_y, hou₂, hfy, hfy₂] at h
    have hpair : ({w', w₂} : Multiset ℕ) = {w'} + {w₂} := rfl
    rw [hpair] at h
    exact add_right_cancel (by rw [h]; simp only [← Multiset.singleton_add]; abel)
  have hny_u1 : ¬ (permSum y y₂).SameCycle i₁ u' := fun h =>
    hny_u (he₁_y.trans ((permSum_sameCycle_inl y y₂ e₁ u).mp h)).symm
  have hny_u2 : ¬ (permSum y y₂).SameCycle i₂ u' := fun h =>
    permSum_not_sameCycle_lr y y₂ u u₂ h.symm
  exact ⟨permSum x x₂ * swap j₁ j₂, permSum y y₂ * swap i₁ i₂, permSum z z₂, u',
    permSum_glue_alg hxyz hxyz₂ e₁ u₂, permSum_glue_transitive hxyz hxyz₂ htr htr₂ e₁ u₂,
    hfx', hfy', by rw [permSum_fullCycleType, hfz, hfz₂],
    by rw [oL_mul_swap_other (permSum y y₂) hny_u1 hny_u2, permSum_oL_inl, hyu],
    by rw [permSum_oL_inl, hzu]⟩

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
    have hmt := universal_multiTree (({d} : Multiset ℕ).card + c.card) rfl (by simp) hc0
      (by intro x hx; rw [Multiset.mem_singleton.mp hx]; omega) hcpos (by simp) hcsum
      (by simp only [Multiset.card_singleton]; simpa [show 1 + c.card - 1 = c.card by omega] using hg_le)
    exact hasR1_cast rfl (by simp only [Multiset.card_singleton]; omega) (hasR1_of_multiTree hmt)
  | succ h ih =>
    intro d f c hf1 hfd hc0 hcpos hcsum hrh
    by_cases hge3 : ∃ v ∈ c, 3 ≤ v
    · rcases hge3 with ⟨v, hv_mem, hv3⟩
      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_mem
      have hc'pos : ∀ y ∈ (v - 2) ::ₘ cr, 1 ≤ y := fun y hy => by
        rcases Multiset.mem_cons.mp hy with rfl | hy'; · omega
        · exact hcpos y (Multiset.mem_cons_of_mem hy')
      have hc'sum : ((v - 2) ::ₘ cr).sum = d - 2 := by
        rw [Multiset.sum_cons] at hcsum ⊢; omega
      have hprev := ih (d := d - 2) (f := f - 2) (c := (v - 2) ::ₘ cr)
        (by rw [Multiset.card_cons] at hrh; omega) (by omega) (by simp) hc'pos hc'sum
        (by rw [Multiset.card_cons] at hrh ⊢; omega)
      have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (w := d - 2) (v := v - 2) (b_rem := 0) (c_rem := cr)
        (by rw [Multiset.card_cons] at hrh; omega) (by omega) hprev
      rcases hl with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
      have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hcsum; omega
      have hf2 : f - 2 + 2 = f := by rw [Multiset.card_cons] at hrh; omega
      have hv2 : v - 2 + 2 = v := by omega
      exact hasR1_cast hd2 hf2 ⟨x, y, z, hxyz, htr, hfx, by simpa [hd2] using hfy, by simpa [hv2] using hfz⟩
    · push Not at hge3
      have hcle2 : ∀ y ∈ c, y ≤ 2 := fun y hy => by have := hge3 y hy; omega
      have hcs := multiset_card_sum_12 hcpos hcle2
      have hk2 : 2 ≤ c.count 2 := by clear * - hcs hcsum hfd hrh; omega
      rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) hk2 with ⟨c', hc'_eq⟩
      have hc'_card : c'.card + 2 = c.card := by
        have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hc'_sum : c'.sum + 4 = d := by
        have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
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
          hc'0 hc'pos (by omega) (by clear * - hrh hc'_card; omega)
        rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
        have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4) (w := d - 4) (b_rem := 0)
          (by clear * - hrh hc'_card hc'c1; omega)
          (by clear * - hfd hrh hc'_card hc'c1 hc'_sum; omega) hprev
          u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
        have hd4 : d - 4 + 4 = d := by omega
        have hf4 : f - 4 + 4 = f := by clear * - hrh hc'_card hc'c1; omega
        have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
        have hres := hasR1_cast hd4 hf4 hgl
        rw [hd4, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
        exact hres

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
      -- Check if there is an odd element in b + c
      by_cases hodd : ∃ u ∈ b + c, Odd u
      · -- Case 1: max(b) >= 5 -> T4
        by_cases h5 : ∃ w ∈ b, 5 ≤ w
        · rcases h5 with ⟨w, hw_mem, hw5⟩
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
          have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
          rcases multiset_sub_replicate (m := c) (v := 2) (k := 2) (by omega) with ⟨c', hc'_eq⟩
          have h2c' : 2 ∈ c' := Multiset.count_pos.mp (by
            have := congrArg (Multiset.count 2) hc'_eq
            simp only [Multiset.count_add, Multiset.count_replicate_self] at this; omega)
          have hodd' : ∃ u ∈ ((w - 4) ::ₘ br) + c', Odd u := by
            rcases hodd with ⟨u, hu_mem, hu_odd⟩
            rcases Multiset.mem_add.mp hu_mem with hub | huc
            · rcases Multiset.mem_cons.mp hub with huw | hub'
              · rw [huw] at hu_odd
                exact ⟨w - 4, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)),
                  by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩⟩
              · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
            · rw [hc'_eq] at huc
              rcases Multiset.mem_add.mp huc with h2 | huc'
              · have := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; omega
              · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
          have hgcd1 : (((w - 4) ::ₘ br) + c').gcd = 1 := by
            rcases hodd' with ⟨u, hu_m, hu_o⟩
            exact multiset_gcd_eq_one_of_mem_two_odd (Multiset.mem_add.mpr (Or.inr h2c')) hu_m hu_o
          have hc'_card : c'.card + 2 = c.card := by
            have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
          have hc'_sum : c'.sum + 4 = d := by
            have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
          have hmt := universal_multiTree (((w - 4) ::ₘ br).card + c'.card) (d := d - 4) rfl
            (by simp) (multiset_ne_zero_of_mem h2c')
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega) (by omega)
            (by rw [hgcd1, one_mul, Multiset.card_cons] at *; clear * - hrh hc'_card hfd hc'_sum; omega)
          rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
          have hr0 : HasR1 (d - 4) (f - 4) ((w - 4) ::ₘ br) c' :=
            hasR1_cast rfl (by rw [Multiset.card_cons] at hrh ⊢; clear * - hrh hc'_card; omega)
              (hasR1_of_multiTree hmt)
          have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
            (by clear * - hrh hb2 hcs hk_eq; omega)
            (by clear * - hfd hrh hb2 hcs hk_eq; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
          have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrh hb2 hcs hk_eq; omega) hgl
          have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
          rw [show w - 4 + 4 = w by omega, add_zero, add_comm c', ← hrep2, ← hc'_eq] at hres
          exact hres
        · push Not at h5
          have hble4 : ∀ x ∈ b, x ≤ 4 := fun x hx => by have := h5 x hx; omega
          have hb_cs := multiset_card_sum_1234_u hbpos hble4
          have hbal : 2 * b.count 4 + b.count 3 = b.count 1 + 2 * (d - f) + 2 + c.count 1 := by
            clear * - hb_cs hbsum hcs hcsum hk_eq; omega
          -- Case 2: b.count 3 >= 3 -> T8
          by_cases hb3 : 3 ≤ b.count 3
          · rcases multiset_sub_replicate (m := b) (v := 3) (k := 3) hb3 with ⟨br, hbr_eq⟩
            have hk4 : 4 ≤ c.count 2 := by
              have : 3 ≤ b.card := by clear * - hb_cs hb3; omega
              clear * - hk_eq this; omega
            rcases multiset_sub_replicate (m := c) (v := 2) (k := 4) hk4 with ⟨c', hc'_eq⟩
            have hbr_card : br.card + 3 = b.card := by
              have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
            have hbr_sum : br.sum + 9 = d := by
              have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
            have hc'_card : c'.card + 4 = c.card := by
              have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
            have hc'_sum : c'.sum + 8 = d := by
              have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
              simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
            have hc'_ne : c' ≠ 0 := by intro h0; subst h0; simp at hc'_sum; omega
            have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
            have hgcd1 : ((1 ::ₘ br) + c').gcd = 1 :=
              multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 br)))
            have hmt := universal_multiTree ((1 ::ₘ br).card + c'.card) (d := d - 8) rfl
              (by simp) hc'_ne
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
              (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
              (by rw [Multiset.sum_cons]; omega) (by omega)
              (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
            rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
            have hr0 : HasR1 (d - 8) (f - 8) (1 ::ₘ br) c' :=
              hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
                (hasR1_of_multiTree hmt)
            have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
              (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
              (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
            have hres := hasR1_cast (d' := d) (f' := f) (by omega)
              (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
            have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
            have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
            rw [show (1 + 2) ::ₘ (br + {3, 3}) = b by rw [hbr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
              show c' + {2, 2, 2, 2} = c by rw [add_comm, ← hrep4, ← hc'_eq]] at hres
            exact hres
          -- Case 3: b.count 4 >= 2 -> T6
          · by_cases hb4 : 2 ≤ b.count 4
            · rcases multiset_sub_replicate (m := b) (v := 4) (k := 2) hb4 with ⟨br, hbr_eq⟩
              have hk3 : 3 ≤ c.count 2 := by clear * - hk_eq hb2; omega
              rcases multiset_sub_replicate (m := c) (v := 2) (k := 3) hk3 with ⟨c', hc'_eq⟩
              have hbr_card : br.card + 2 = b.card := by
                have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hbr_sum : br.sum + 8 = d := by
                have := congrArg Multiset.sum hbr_eq; rw [hbsum] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hc'_card : c'.card + 3 = c.card := by
                have := congrArg Multiset.card hc'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hc'_sum : c'.sum + 6 = d := by
                have := congrArg Multiset.sum hc'_eq; rw [hcsum] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hodd' : ∃ u ∈ (2 ::ₘ br) + c', Odd u := by
                rcases hodd with ⟨u, hu_mem, hu_odd⟩
                rcases Multiset.mem_add.mp hu_mem with hub | huc
                · rw [hbr_eq] at hub
                  rcases Multiset.mem_add.mp hub with h4 | hub'
                  · have := (Multiset.mem_replicate.mp h4).2; rcases hu_odd with ⟨m, hm⟩; omega
                  · exact ⟨u, Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem hub')), hu_odd⟩
                · rw [hc'_eq] at huc
                  rcases Multiset.mem_add.mp huc with h2 | huc'
                  · have := (Multiset.mem_replicate.mp h2).2; rcases hu_odd with ⟨m, hm⟩; omega
                  · exact ⟨u, Multiset.mem_add.mpr (Or.inr huc'), hu_odd⟩
              have hgcd1 : ((2 ::ₘ br) + c').gcd = 1 := by
                rcases hodd' with ⟨u, hu_m, hu_o⟩
                exact multiset_gcd_eq_one_of_mem_two_odd
                  (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 br))) hu_m hu_o
              have hc'_ne : c' ≠ 0 := by intro h0; subst h0; simp at hc'_sum; omega
              have hc'_c1 : 1 ≤ c'.card := Multiset.card_pos.mpr hc'_ne
              have hmt := universal_multiTree ((2 ::ₘ br).card + c'.card) (d := d - 6) rfl
                (by simp) hc'_ne
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (hbr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                (fun y hy => (hc12 y (hc'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                (by rw [Multiset.sum_cons]; omega) (by omega)
                (by rw [hgcd1, one_mul, Multiset.card_cons]; clear * - hrh hbr_card hc'_card hfd hbr_sum; omega)
              rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
              have hr0 : HasR1 (d - 6) (f - 6) (2 ::ₘ br) c' :=
                hasR1_cast rfl (by rw [Multiset.card_cons]; clear * - hrh hbr_card hc'_card; omega)
                  (hasR1_of_multiTree hmt)
              have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
                (by clear * - hrh hbr_card hc'_card hc'_c1; omega)
                (by clear * - hfd hrh hbr_card hc'_card hbr_sum; omega) hr0 u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
              have hres := hasR1_cast (d' := d) (f' := f) (by omega)
                (by clear * - hrh hbr_card hc'_card hc'_c1; omega) hgl
              have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
              have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
              rw [show (2 + 2) ::ₘ (br + {4}) = b by rw [hbr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
                show c' + {2, 2, 2} = c by rw [add_comm, ← hrep3_2, ← hc'_eq]] at hres
              exact hres
            -- Case 4: b4 <= 1, b3 <= 2 => 2*b4 + b3 <= 4
            · by_cases hs : f < d
              · have hs1 : d - f = 1 := by clear * - hbal hb3 hb4 hs; omega
                have hb4_1 : b.count 4 = 1 := by clear * - hbal hb3 hb4 hs; omega
                have h4b : 4 ∈ b := Multiset.count_pos.mp (by omega)
                have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
                obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
                  (f := f - 1) (b := 2 ::ₘ br) (c := cr)
                  (by clear * - hrh hb2 hc2; omega) (by omega) (by simp)
                  (by rw [Multiset.card_cons] at hc2; omega)
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
                  (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
                  (by rw [Multiset.sum_cons] at hcsum; omega)
                  (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by omega) hprev
                exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
              · have hfd_eq : f = d := by omega
                subst f
                -- Peel 2 in b via subdiv_z2_add_y2
                by_cases h2b : 2 ∈ b
                · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                  obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h2b
                  obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                  have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
                    (f := d - 2) (b := br) (c := cr)
                    (by clear * - hrh hb2 hc2; omega) le_rfl
                    (by rw [Multiset.card_cons] at hb2; omega) (by rw [Multiset.card_cons] at hc2; omega)
                    (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
                    (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                    (by rw [Multiset.sum_cons] at hbsum; omega)
                    (by rw [Multiset.sum_cons] at hcsum; omega)
                    (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega)
                  have h2c' : 2 ∈ cr := Multiset.count_pos.mp (by
                    have := Multiset.count_cons_self 2 cr
                    clear * - hk_eq hb2 this; omega)
                  obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c'
                  rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                  exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                    (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                -- Peel 1 in b via lift_opB (2 -> 1 in c)
                · by_cases h1b : 1 ∈ b
                  · have h2c : 2 ∈ c := Multiset.count_pos.mp (by clear * - hk_eq hb2; omega)
                    obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h1b
                    obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
                    have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; omega)
                      (f := d - 1) (b := br) (c := 1 ::ₘ cr)
                      (by clear * - hrh hb2 hc2; omega) le_rfl
                      (by rw [Multiset.card_cons] at hb2; omega) (by simp)
                      (fun x hx => hbpos x (Multiset.mem_cons_of_mem hx))
                      (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hc12 y (Multiset.mem_cons_of_mem hy')))
                      (by rw [Multiset.sum_cons] at hbsum; omega)
                      (by rw [Multiset.sum_cons] at hcsum ⊢; omega)
                      (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                    rcases hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl hprev with
                      ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                    exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                      (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                  -- Peel 1 in c via lift_opW (4 -> 3 in b, or if b4=0 then b=(3,3), c=(2,2,2))
                  · by_cases h1c : 1 ∈ c
                    · have hb4_1 : b.count 4 = 1 := by
                        have h1z : b.count 1 = 0 := Multiset.count_eq_zero.mpr h1b
                        have hc1_pos : 1 ≤ c.count 1 := Multiset.count_pos.mpr h1c
                        clear * - hbal hb3 hb4 h1z hc1_pos; omega
                      have h4b : 4 ∈ b := Multiset.count_pos.mp (by omega)
                      obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem h4b
                      obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h1c
                      have hprev := ih (d - 1) (by rw [Multiset.sum_cons] at hbsum; omega)
                        (f := d - 1) (b := 3 ::ₘ br) (c := cr)
                        (by clear * - hrh hb2 hc2; omega) le_rfl
                        (by simp) (by rw [Multiset.card_cons] at hc2; omega)
                        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
                        (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
                        (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
                        (by rw [Multiset.sum_cons] at hcsum; omega)
                        (by simp only [Multiset.card_cons] at hrh ⊢; omega)
                      rcases hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := d - 1) (by clear * - hrh hb2 hc2; omega) le_rfl (hasR1_symm hprev)) with
                        ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                      exact hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega)
                        (by rw [Multiset.sum_cons] at hbsum; omega) ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
                    -- Remaining: b1=0, b2=0, c1=0, b4<=1, b3<=2, 2*b4+b3=2 => b={3,3}, c={2,2,2}!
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
                            have := Multiset.count_pos.mpr (h ▸ hx); omega
                          omega
                        rw [multiset_eq_replicate_of_all_eq hall, show b.card = 2 by clear * - hb_cs h1z h2z hb3_2 hb4_0; omega]; rfl
                      have hc_eq : c = {2, 2, 2} := by
                        have hall : ∀ y ∈ c, y = 2 := fun y hy => by
                          have := hc12 y hy
                          have hn1 : y ≠ 1 := fun h => h1c (h ▸ hy); omega
                        rw [multiset_eq_replicate_of_all_eq hall, show c.card = 3 by clear * - hcs hcsum hc1z hd6; omega]; rfl
                      rcases hasR1Edge_symm hasR1Edge_T6_33 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                      exact hasR1_cast hd6.symm hd6.symm ⟨x, y, z, hxyz, htr, hfx, hb_eq.symm ▸ hfy, hc_eq.symm ▸ hfz⟩
      -- Case B: ALL elements of b + c are EVEN (c = 2^k)!
      · push Not at hodd
        have hb_even : ∀ x ∈ b, Even x := fun x hx =>
          Nat.not_odd_iff_even.mp (hodd x (Multiset.mem_add.mpr (Or.inl hx)))
        have hc_eq2 : ∀ y ∈ c, y = 2 := fun y hy => by
          have hev := Nat.not_odd_iff_even.mp (hodd y (Multiset.mem_add.mpr (Or.inr hy)))
          have := hc12 y hy; rcases hev with ⟨m, hm⟩; omega
        have hb_ge2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
          have := hbpos x hx; rcases hb_even x hx with ⟨m, hm⟩; omega
        have h4b : ∃ w ∈ b, 4 ≤ w := by
          by_contra hno; push Not at hno
          have h2b : ∀ x ∈ b, x = 2 := fun x hx => by
            have := hb_ge2 x hx; have := hno x hx; rcases hb_even x hx with ⟨m, hm⟩; omega
          have hbs : b.sum = 2 * b.card := by
            rw [multiset_eq_replicate_of_all_eq h2b]; simp [mul_comm]
          have hcs2 : c.sum = 2 * c.card := by
            rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp [mul_comm]
          clear * - hbs hcs2 hbsum hcsum hfd hrh; omega
        rcases h4b with ⟨w, hw_mem, hw4⟩
        obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_mem
        have h2c : 2 ∈ c := by
          have hc_ne : c ≠ 0 := Multiset.card_pos.mp (by omega)
          rcases Multiset.exists_mem_of_ne_zero hc_ne with ⟨y, hy⟩
          exact hc_eq2 y hy ▸ hy
        obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem h2c
        by_cases hs : f < d
        · have hprev := ih (d - 2) (by rw [Multiset.sum_cons] at hbsum; omega)
            (f := f - 1) (b := (w - 2) ::ₘ br) (c := cr)
            (by clear * - hrh hb2 hc2; omega) (by omega) (by simp) (by rw [Multiset.card_cons] at hc2; omega)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
            (by rw [Multiset.sum_cons] at hcsum; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; omega)
          have hres := hasR1_lift_opWA (d := d - 2) (f := f - 1) (by clear * - hrh hb2 hc2; omega) (by omega) hprev
          have hres' : HasR1 d f ((w - 2 + 2) ::ₘ br) (2 ::ₘ cr) :=
            hasR1_cast (by rw [Multiset.sum_cons] at hbsum; omega) (by clear * - hrh hb2 hc2; omega) hres
          rwa [show w - 2 + 2 = w by omega] at hres'
        · have hfd_eq : f = d := by omega
          subst f
          -- s = 0, all even, c = 2^k => w = 4 and br = 2^r -> T6 + subdiv_z2_add_y2!
          have h2br : 2 ∈ br := by
            by_contra hn2
            have hge4 : ∀ x ∈ br, 4 ≤ x := fun x hx => by
              have := hb_ge2 x (Multiset.mem_cons_of_mem hx)
              have hev := hb_even x (Multiset.mem_cons_of_mem hx)
              have hne : x ≠ 2 := fun h => hn2 (h ▸ hx)
              rcases hev with ⟨m, hm⟩; omega
            have hbrs := multiset_sum_ge_mul_card hge4
            have hcs2 : (2 ::ₘ cr).sum = 2 * (2 ::ₘ cr).card := by
              rw [multiset_eq_replicate_of_all_eq hc_eq2]; simp; omega
            rw [Multiset.sum_cons] at hbsum
            rw [Multiset.card_cons] at hrh hb2
            clear * - hbrs hbsum hcs2 hcsum hrh hb2 hw4; omega
          obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2br
          have h2cr : 2 ∈ cr := by
            have hcr_ne : cr ≠ 0 := Multiset.card_pos.mp (by rw [Multiset.card_cons] at hc2; omega)
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨y, hy⟩
            exact hc_eq2 y (Multiset.mem_cons_of_mem hy) ▸ hy
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2cr
          have hprev := ih (d - 2) (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            (f := d - 2) (b := w ::ₘ br') (c := 2 ::ₘ cr')
            (by clear * - hrh hb2 hc2; omega) le_rfl (by simp) (by simp)
            (fun x hx => by
              rcases Multiset.mem_cons.mp hx with rfl | hx'
              · omega
              · exact hbpos x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx')))
            (fun y hy => hc12 y (Multiset.mem_cons_of_mem hy))
            (by simp only [Multiset.sum_cons] at hbsum ⊢; omega)
            (by simp only [Multiset.sum_cons] at hcsum ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh ⊢; omega)
          rcases hasR1Edge_subdiv_z2_create22 hprev with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          exact hasR1_cast (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            (by rw [Multiset.sum_cons, Multiset.sum_cons] at hbsum; omega)
            ⟨x, y, z, hxyz, htr, hfx, by rw [hfy, Multiset.cons_swap], hfz⟩

/-- Universal Plain `HasR1` Theorem: every higher-genus (`h ≥ 1`) single-non-digon profile
    `(d, f, b, c)` with `2 ≤ f ≤ d`, `b ≠ 0`, `c ≠ 0`, `|b| + |c| + 2h = f + 1` is realizable
    (unconditionally for ALL `s ≥ 0` and ALL `gcd ≥ 1`). -/
private lemma hasR1_universal (h : ℕ) :
    ∀ {d f : ℕ} {b c : Multiset ℕ},
    1 ≤ h → 2 ≤ f → f ≤ d → b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 1 ≤ x) → (∀ y ∈ c, 1 ≤ y) →
    b.sum = d → c.sum = d →
    b.card + c.card + 2 * h = f + 1 → HasR1 d f b c := by
  induction h with
  | zero => intro _ _ _ _ hh; omega
  | succ h ih =>
    intro d f b c _ hf2 hfd hb0 hc0 hbpos hcpos hbsum hcsum hrh
    by_cases hstar : b.card = 1 ∨ c.card = 1
    · rcases hstar with hb1 | hc1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨w, rfl⟩
        have hwd : w = d := by simpa using hbsum
        subst hwd
        exact hasR1_star_left (h + 1) (by omega) hfd hc0 hcpos hcsum (by simpa using hrh)
      · rcases Multiset.card_eq_one.mp hc1 with ⟨v, rfl⟩
        have hvd : v = d := by simpa using hcsum
        subst hvd
        exact hasR1_symm (hasR1_star_left (h + 1) (by omega) hfd hb0 hbpos hbsum (by simpa [add_comm] using hrh))
    · have hb2 : 2 ≤ b.card := by have := Multiset.card_pos.mpr hb0; omega
      have hc2 : 2 ≤ c.card := by have := Multiset.card_pos.mpr hc0; omega
      by_cases hh0 : h = 0
      · subst hh0
        by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
        · -- h = 1, max(b) >= 3 and max(c) >= 3
          by_cases heven : 2 ∣ (b + c).gcd
          · rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
            obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
            obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
            have h2dvd : ∀ x ∈ (w ::ₘ br) + (v ::ₘ cr), 2 ∣ x := fun x hx =>
              heven.trans (Multiset.gcd_dvd hx)
            have hw4 : 4 ≤ w := by
              rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩; omega
            have hv4 : 4 ≤ v := by
              rcases h2dvd v (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩; omega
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
                omega
              have htot := multiset_sum_ge_mul_card hge2
              rw [Multiset.sum_add, Multiset.card_add] at htot
              rw [Multiset.sum_cons] at hbsum hcsum
              rw [Multiset.card_cons, Multiset.card_cons] at hrh
              omega
            set B0 := (w - 3) ::ₘ br
            set C0 := (v - 3) ::ₘ cr
            set g0 := (B0 + C0).gcd
            have hg0_odd : Odd g0 := by
              have hdvd : g0 ∣ w - 3 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
              have hw_odd : Odd (w - 3) := by
                rcases h2dvd w (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) with ⟨m, hm⟩
                exact ⟨m - 2, by omega⟩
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
              have hw_ge : g0 ≤ w - 3 := dvd_le_of_pos (by omega)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
              have hv_ge : g0 ≤ v - 3 := dvd_le_of_pos (by omega)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
              have hw_ge' : g0 + 3 ≤ w := by omega
              have hv_ge' : g0 + 3 ≤ v := by omega
              rw [Multiset.sum_add] at hsum_rc
              rw [Multiset.sum_cons] at hbsum hcsum
              simp only [B0, C0, Multiset.card_cons, Multiset.card_add] at hsum_rc ⊢
              have hle2 : 2 * (g0 * (br.card + cr.card + 1) + 3) ≤ 2 * d := by
                nlinarith only [hsum_rc, hw_ge', hv_ge', hbsum, hcsum]
              rw [show br.card + 1 + (cr.card + 1) - 1 = br.card + cr.card + 1 by omega]
              omega
            have hmt := universal_multiTree (B0.card + C0.card) (d := d - 3) rfl
              (by simp [B0]) (by simp [C0])
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
              (by simp [B0]; rw [Multiset.sum_cons] at hbsum; omega)
              (by simp [C0]; rw [Multiset.sum_cons] at hcsum; omega) hg0_le
            have hr0 : HasR1 (d - 3) (f - 2) B0 C0 :=
              hasR1_cast rfl (by simp only [B0, C0, Multiset.card_cons] at *; omega) (hasR1_of_multiTree hmt)
            have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2) (by omega) (by omega) hr0
            have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2) (by omega) h1
            rcases h2 with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
            exact hasR1_cast (by omega) (by omega)
              ⟨x, y, z, hxyz, htr, hfx, by rwa [show w - 3 + 2 + 1 = w by omega] at hfy,
                by rwa [show v - 3 + 2 + 1 = v by omega] at hfz⟩
          · -- Not all even: WLOG b has an odd element!
            have hodd_ex : (∃ u ∈ b, Odd u) ∨ (∃ u ∈ c, Odd u) := by
              by_contra hno; push Not at hno
              apply heven
              rw [Multiset.dvd_gcd]
              intro x hx
              rcases Multiset.mem_add.mp hx with h | h
              · rcases Nat.not_odd_iff_even.mp (hno.1 x h) with ⟨m, rfl⟩; exact ⟨m, by omega⟩
              · rcases Nat.not_odd_iff_even.mp (hno.2 x h) with ⟨m, rfl⟩; exact ⟨m, by omega⟩
            have hside : ∀ (X Y : Multiset ℕ), 2 ≤ X.card → 2 ≤ Y.card →
                (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y) → X.sum = d → Y.sum = d →
                X.card + Y.card + 2 = f + 1 →
                (∃ w ∈ X, 3 ≤ w) → (∃ v ∈ Y, 3 ≤ v) → (∃ u ∈ X, Odd u) →
                HasR1 d f X Y := by
              intro X Y hX2 hY2 hXp hYp hXs hYs hrhXY ⟨wX, hwX_m, hwX3⟩ ⟨vY, hvY_m, hvY3⟩ ⟨u, hu_m, hu_odd⟩
              obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hvY_m
              set Y0 := (vY - 2) ::ₘ Yr
              have hlift_from : ∀ (w0 : ℕ) (Xr : Multiset ℕ), X = w0 ::ₘ Xr → 3 ≤ w0 →
                  (((w0 - 2) ::ₘ Xr) + Y0).gcd * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2 →
                  HasR1 d f X (vY ::ₘ Yr) := by
                intro w0 Xr hXeq hw03 hgd
                have hmt := universal_multiTree (((w0 - 2) ::ₘ Xr).card + Y0.card) (d := d - 2) rfl
                  (by simp) (by simp [Y0])
                  (fun x hx => by
                    rcases Multiset.mem_cons.mp hx with rfl | hx'; · omega
                    · exact hXp x (hXeq ▸ Multiset.mem_cons_of_mem hx'))
                  (fun y hy => by
                    rcases Multiset.mem_cons.mp hy with rfl | hy'; · omega
                    · exact hYp y (Multiset.mem_cons_of_mem hy'))
                  (by rw [hXeq, Multiset.sum_cons] at hXs; simp; omega)
                  (by rw [Multiset.sum_cons] at hYs; simp [Y0]; omega)
                  (by simpa [hXeq, Y0] using hgd)
                have hr0 : HasR1 (d - 2) (f - 2) ((w0 - 2) ::ₘ Xr) Y0 :=
                  hasR1_cast rfl (by simp only [Y0, Multiset.card_cons] at *; rw [hXeq, Multiset.card_cons] at hrhXY; omega)
                    (hasR1_of_multiTree hmt)
                rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hr0 with
                  ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
                have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hYs; omega
                have hf2' : f - 2 + 2 = f := by omega
                rw [show w0 - 2 + 2 = w0 by omega, ← hXeq] at hfy
                rw [show vY - 2 + 2 = vY by omega] at hfz
                exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
              by_cases h1X : 1 ∈ X
              · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
                have h1Xr : 1 ∈ Xr := by
                  rw [hXeq] at h1X
                  exact (Multiset.mem_cons.mp h1X).elim (fun h => by omega) (fun h => h)
                have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                  multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1Xr)))
                exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; omega)
              · by_cases h2X : 2 ∈ X
                · obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hwX_m
                  have h2Xr : 2 ∈ Xr := by
                    rw [hXeq] at h2X
                    exact (Multiset.mem_cons.mp h2X).elim (fun h => by omega) (fun h => h)
                  have hodd_X0 : ∃ z ∈ (wX - 2) ::ₘ Xr, Odd z := by
                    rw [hXeq] at hu_m
                    rcases Multiset.mem_cons.mp hu_m with huw | hu'
                    · rw [huw] at hu_odd
                      exact ⟨wX - 2, Multiset.mem_cons_self _ _, by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩⟩
                    · exact ⟨u, Multiset.mem_cons_of_mem hu', hu_odd⟩
                  rcases hodd_X0 with ⟨z0, hz0_m, hz0_o⟩
                  have hg1 : (((wX - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                    multiset_gcd_eq_one_of_mem_two_odd
                      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2Xr)))
                      (Multiset.mem_add.mpr (Or.inl hz0_m)) hz0_o
                  exact hlift_from wX Xr hXeq hwX3 (by rw [hg1, one_mul]; omega)
                · have hX3 : ∀ x ∈ X, 3 ≤ x := fun x hx => by
                    have := hXp x hx; have hn1 : x ≠ 1 := fun h => h1X (h ▸ hx)
                    have hn2 : x ≠ 2 := fun h => h2X (h ▸ hx); omega
                  obtain ⟨Xr, hXeq⟩ := Multiset.exists_cons_of_mem hu_m
                  have hu3 : 3 ≤ u := hX3 u hu_m
                  by_cases hu_eq3 : u = 3
                  · have hg1 : (((u - 2) ::ₘ Xr) + Y0).gcd = 1 :=
                      multiset_gcd_eq_one_of_mem_one (by rw [hu_eq3]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 Xr)))
                    exact hlift_from u Xr hXeq hu3 (by rw [hg1, one_mul]; omega)
                  · have hXr_ne : Xr ≠ 0 := Multiset.card_pos.mp (by rw [hXeq, Multiset.card_cons] at hX2; omega)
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
                      have hk2_dvd : k ∣ 2 := by rw [show 2 = u - (u - 2) by omega]; exact Nat.dvd_sub hku2 hku1
                      have hk_odd : Odd k := Odd.of_dvd_nat hu_odd hku2
                      have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk2_dvd
                      rcases hk_odd with ⟨m, hm⟩; omega
                    by_cases hg1_1 : g1 = 1
                    · exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by change g1 * _ ≤ _; rw [hg1_1, one_mul]; omega)
                    · by_cases hg2_1 : g2 = 1
                      · exact hlift_from w2 (u ::ₘ R) (by rw [hXeq, Multiset.cons_swap]) hw2_3
                          (by change g2 * _ ≤ _; rw [hg2_1, one_mul]; omega)
                      · have hg1_odd : Odd g1 := Odd.of_dvd_nat (by rcases hu_odd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                        have hg2_odd : Odd g2 := Odd.of_dvd_nat hu_odd
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                        have hg1_3 : 3 ≤ g1 := by rcases hg1_odd with ⟨m, hm⟩; omega
                        have hg2_3 : 3 ≤ g2 := by rcases hg2_odd with ⟨m, hm⟩; omega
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
                            · rcases Multiset.mem_cons.mp h with rfl | hy'; · omega
                              · exact hYp x (Multiset.mem_cons_of_mem hy')
                          exact dvd_le_of_pos hpos (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
                        have hsum_RY := multiset_sum_ge_mul_card hRY_ge
                        have hu1_ge : g1 ≤ u - 2 := dvd_le_of_pos (by omega)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                        have hw2_ge : g1 ≤ w2 := dvd_le_of_pos (by omega)
                          (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))))
                        rw [Multiset.sum_add, Multiset.card_add] at hsum_RY
                        rw [hXeq, Multiset.sum_cons, Multiset.sum_cons] at hXs
                        rw [Multiset.sum_cons] at hYs
                        have hY0s : Y0.sum + 2 = d := by simp [Y0]; omega
                        have hY0c : Y0.card = (vY ::ₘ Yr).card := by simp [Y0]
                        have hu1_ge' : g1 + 2 ≤ u := by omega
                        rw [hXeq, Multiset.card_cons, Multiset.card_cons] at hX2
                        have h3g : 3 * g1 ≤ g1 * g2 := by
                          rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
                        have hsum3 : (R.card + Y0.card) * (3 * g1) ≤ R.sum + Y0.sum :=
                          le_trans (Nat.mul_le_mul_left _ h3g) hsum_RY
                        have hle2 : 2 * (g1 * (R.card + Y0.card + 1) + 2) ≤ 2 * d := by
                          nlinarith only [hsum3, hu1_ge', hw2_ge, hXs, hY0s]
                        have hgd1 : g1 * (R.card + 1 + 1 + (vY ::ₘ Yr).card - 1) ≤ d - 2 := by
                          rw [← hY0c, show R.card + 1 + 1 + Y0.card - 1 = R.card + Y0.card + 1 by omega]
                          omega
                        exact hlift_from u (w2 ::ₘ R) hXeq hu3 (by
                          change g1 * (X.card + (vY ::ₘ Yr).card - 1) ≤ d - 2
                          rw [hXeq, Multiset.card_cons, Multiset.card_cons]; exact hgd1)
            rcases hodd_ex with hodd_b | hodd_c
            · exact hside b c hb2 hc2 hbpos hcpos hbsum hcsum hrh hge3.1 hge3.2 hodd_b
            · exact hasR1_symm (hside c b hc2 hb2 hcpos hbpos hcsum hbsum (by omega) hge3.2 hge3.1 hodd_c)
        · -- One of b, c is ⊆ {1, 2}
          by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
          · exact hasR1_h1_c_le2 d hf2 hfd (by omega) (by omega) hbpos
              (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
          · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
              intro x hx; by_contra hgt
              apply hc_le2; intro y hy; by_contra hgt2
              exact hge3 ⟨⟨x, hx, by omega⟩, ⟨y, hy, by omega⟩⟩
            exact hasR1_symm (hasR1_h1_c_le2 d hf2 hfd (by omega) (by omega) hcpos
              (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by omega))
      · -- h + 1 >= 2 (i.e. h >= 1)
        have hh1 : 1 ≤ h := by omega
        by_cases hge3 : (∃ w ∈ b, 3 ≤ w) ∧ (∃ v ∈ c, 3 ≤ v)
        · rcases hge3 with ⟨⟨w, hw_m, hw3⟩, ⟨v, hv_m, hv3⟩⟩
          obtain ⟨br, rfl⟩ := Multiset.exists_cons_of_mem hw_m
          obtain ⟨cr, rfl⟩ := Multiset.exists_cons_of_mem hv_m
          have hprev := ih (d := d - 2) (f := f - 2) (b := (w - 2) ::ₘ br) (c := (v - 2) ::ₘ cr)
            hh1 (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega)
            (by omega) (by simp) (by simp)
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbpos x (Multiset.mem_cons_of_mem hx')))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcpos y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbsum ⊢; omega)
            (by rw [Multiset.sum_cons] at hcsum ⊢; omega)
            (by rw [Multiset.card_cons, Multiset.card_cons] at hrh ⊢; omega)
          rcases hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega) (by omega) hprev with
            ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩
          have hd2 : d - 2 + 2 = d := by rw [Multiset.sum_cons] at hbsum; omega
          have hf2' : f - 2 + 2 = f := by rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
          rw [show w - 2 + 2 = w by omega] at hfy
          rw [show v - 2 + 2 = v by omega] at hfz
          exact hasR1_cast hd2 hf2' ⟨x, y, z, hxyz, htr, hfx, hfy, hfz⟩
        · -- h >= 1, one of b, c is ⊆ {1, 2} -> T4, T8, or T6 drops h+1 -> h!
          have hdrop : ∀ (X Y : Multiset ℕ), 2 ≤ X.card → 2 ≤ Y.card →
              (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y ∧ y ≤ 2) → X.sum = d → Y.sum = d →
              X.card + Y.card + 2 * (h + 1) = f + 1 → HasR1 d f X Y := by
            intro X Y hX2 hY2 hXp hY12 hXs hYs hrhXY
            have hYcs := multiset_card_sum_12 (fun y hy => (hY12 y hy).1) (fun y hy => (hY12 y hy).2)
            have hk_eq : Y.count 2 = X.card + (d - f) + 2 * h + 1 := by
              clear * - hYcs hYs hfd hrhXY; omega
            by_cases h5 : ∃ w ∈ X, 5 ≤ w
            · rcases h5 with ⟨w, hw_m, hw5⟩
              obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw_m
              have hk2 : 2 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
              rcases multiset_sub_replicate (m := Y) (v := 2) (k := 2) hk2 with ⟨Y', hY'_eq⟩
              have hY'_card : Y'.card + 2 = Y.card := by
                have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
              have hY'_sum : Y'.sum + 4 = d := by
                have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
              have hprev := ih (d := d - 4) (f := f - 4) (b := (w - 4) ::ₘ Xr) (c := Y')
                hh1 (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1; omega))
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (Multiset.mem_cons_of_mem hx')))
                (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                (by rw [Multiset.sum_cons] at hXs ⊢; omega) (by omega)
                (by rw [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY hY'_card; omega)
              rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
              have hgl := hasR1_glue_torus_gen (d := d - 4) (f := f - 4)
                (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega)
                (by clear * - hfd hrhXY hX2 hY'_card hk_eq hYcs hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
              have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hX2 hY'_card hk_eq hYcs hh1; omega) hgl
              have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
              rw [show w - 4 + 4 = w by omega, add_zero, add_comm Y', ← hrep2, ← hY'_eq] at hres
              exact hres
            · push Not at h5
              have hXle4 : ∀ x ∈ X, x ≤ 4 := fun x hx => by have := h5 x hx; omega
              have hXcs := multiset_card_sum_1234_u hXp hXle4
              have hbal : 2 * X.count 4 + X.count 3 = X.count 1 + 2 * (d - f) + 4 * h + 2 + Y.count 1 := by
                clear * - hXcs hXs hYcs hYs hk_eq; omega
              by_cases hX3 : 3 ≤ X.count 3
              · rcases multiset_sub_replicate (m := X) (v := 3) (k := 3) hX3 with ⟨Xr, hXr_eq⟩
                have hk4 : 4 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
                rcases multiset_sub_replicate (m := Y) (v := 2) (k := 4) hk4 with ⟨Y', hY'_eq⟩
                have hXr_card : Xr.card + 3 = X.card := by
                  have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hXr_sum : Xr.sum + 9 = d := by
                  have := congrArg Multiset.sum hXr_eq; rw [hXs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hY'_card : Y'.card + 4 = Y.card := by
                  have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hY'_sum : Y'.sum + 8 = d := by
                  have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hprev := ih (d := d - 8) (f := f - 8) (b := 1 ::ₘ Xr) (c := Y')
                  hh1 (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hXcs hX3 hh1; omega))
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                  (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                  (by rw [Multiset.sum_cons]; omega) (by omega)
                  (by rw [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card; omega)
                rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
                have hgl := hasR1_glue_torus_gen (d := d - 8) (f := f - 8)
                  (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hXcs hX3 hYcs hk_eq hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
                have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hXcs hX3 hYcs hk_eq hh1; omega) hgl
                have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
                have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
                rw [show (1 + 2) ::ₘ (Xr + {3, 3}) = X by rw [hXr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
                  show Y' + {2, 2, 2, 2} = Y by rw [add_comm, ← hrep4, ← hY'_eq]] at hres
                exact hres
              · have hX4 : 2 ≤ X.count 4 := by clear * - hbal hX3 hh1; omega
                rcases multiset_sub_replicate (m := X) (v := 4) (k := 2) hX4 with ⟨Xr, hXr_eq⟩
                have hk3 : 3 ≤ Y.count 2 := by clear * - hk_eq hX2 hh1; omega
                rcases multiset_sub_replicate (m := Y) (v := 2) (k := 3) hk3 with ⟨Y', hY'_eq⟩
                have hXr_card : Xr.card + 2 = X.card := by
                  have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hXr_sum : Xr.sum + 8 = d := by
                  have := congrArg Multiset.sum hXr_eq; rw [hXs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hY'_card : Y'.card + 3 = Y.card := by
                  have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
                have hY'_sum : Y'.sum + 6 = d := by
                  have := congrArg Multiset.sum hY'_eq; rw [hYs] at this
                  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
                have hprev := ih (d := d - 6) (f := f - 6) (b := 2 ::ₘ Xr) (c := Y')
                  hh1 (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by simp) (Multiset.card_pos.mp (by clear * - hY'_card hk_eq hYcs hX2 hh1; omega))
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hXp x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx'))))
                  (fun y hy => (hY12 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy))).1)
                  (by rw [Multiset.sum_cons]; omega) (by omega)
                  (by rw [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card; omega)
                rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
                have hgl := hasR1_glue_torus_gen (d := d - 6) (f := f - 6)
                  (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega)
                  (by clear * - hfd hrhXY hX2 hYcs hk_eq hh1; omega) hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
                have hres := hasR1_cast (d' := d) (f' := f) (by omega) (by clear * - hrhXY hX2 hYcs hk_eq hh1; omega) hgl
                have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
                have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
                rw [show (2 + 2) ::ₘ (Xr + {4}) = X by rw [hXr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
                  show Y' + {2, 2, 2} = Y by rw [add_comm, ← hrep3_2, ← hY'_eq]] at hres
                exact hres
          by_cases hc_le2 : ∀ y ∈ c, y ≤ 2
          · exact hdrop b c hb2 hc2 hbpos (fun y hy => ⟨hcpos y hy, hc_le2 y hy⟩) hbsum hcsum hrh
          · have hb_le2 : ∀ x ∈ b, x ≤ 2 := by
              intro x hx; by_contra hgt
              apply hc_le2; intro y hy; by_contra hgt2
              exact hge3 ⟨⟨x, hx, by omega⟩, ⟨y, hy, by omega⟩⟩
            exact hasR1_symm (hdrop c b hc2 hb2 hcpos (fun x hx => ⟨hbpos x hx, hb_le2 x hx⟩) hcsum hbsum (by omega))

/-- Torus drop helper for `hasR1Edge_23_s0` when `h ≥ 2`, `X ≥ 3`, and `Y` is all `2`s. -/
private lemma hasR1Edge_23_s0_torus_drop {d h w0 v0 : ℕ} {X Y : Multiset ℕ}
    (hh2 : 2 ≤ h) (hw2 : 2 ≤ w0) (hwv : w0 + v0 = 5)
    (hX3 : ∀ x ∈ X, 3 ≤ x) (hY2 : ∀ y ∈ Y, y = 2)
    (hXs : w0 + X.sum = d) (hYs : v0 + Y.sum = d)
    (hrhXY : X.card + Y.card + 2 * h + 1 = d)
    (ihXY : ∀ {d' h' : ℕ} {X' Y' : Multiset ℕ}, d' < d → 1 ≤ h' →
      (∀ x ∈ X', 1 ≤ x) → (∀ y ∈ Y', 1 ≤ y) →
      w0 + X'.sum = d' → v0 + Y'.sum = d' →
      (w0 ::ₘ X').card + (v0 ::ₘ Y').card + 2 * h' = d' + 1 →
      HasR1Edge d' d' (w0 ::ₘ X') (v0 ::ₘ Y') w0 v0) :
    HasR1Edge d d (w0 ::ₘ X) (v0 ::ₘ Y) w0 v0 := by
  have hYs_eq : Y.sum = 2 * Y.card := by
    rw [multiset_eq_replicate_of_all_eq hY2]; simp [mul_comm]
  have hYc_eq : Y.card = X.card + 2 * h + 1 - v0 := by clear * - hYs hYs_eq hrhXY; omega
  have hYcnt2 : Y.count 2 = Y.card := by
    conv_lhs => rw [multiset_eq_replicate_of_all_eq hY2]
    exact Multiset.count_replicate_self 2 Y.card
  by_cases h5 : ∃ w' ∈ X, 5 ≤ w'
  · rcases h5 with ⟨w', hw'_m, hw'5⟩
    obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
    have hk2 : 2 ≤ Y.count 2 := by
      rw [Multiset.card_cons] at hYc_eq; clear * - hYc_eq hYcnt2 hh2 hw2 hwv; omega
    rcases multiset_sub_replicate (m := Y) (v := 2) (k := 2) hk2 with ⟨Y', hY'_eq⟩
    have hY'_card : Y'.card + 2 = Y.card := by
      have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
    have hY'_sum : Y'.sum + 4 = Y.sum := by
      have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
    have hprev := ihXY (d' := d - 4) (h' := h - 1) (X' := (w' - 4) ::ₘ Xr) (Y' := Y')
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega) (by clear * - hh2; omega)
      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (Multiset.mem_cons_of_mem hx'); omega))
      (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
      (by rw [Multiset.sum_cons] at hXs ⊢; clear * - hXs hw'5; omega) (by clear * - hYs hY'_sum; omega)
      (by simp only [Multiset.card_cons] at hrhXY ⊢; clear * - hrhXY hY'_card hh2; omega)
    rcases torus_T4_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
    have hgl := hasR1Edge_glue_torus_preserve (d := d - 4) (f := d - 4)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5 hw2; omega) le_rfl
      hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
    have hres := hasR1Edge_cast (d' := d) (f' := d)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega)
      (by rw [Multiset.sum_cons] at hXs; clear * - hXs hw'5; omega) hgl
    have hrep2 : Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) := rfl
    rw [show w' - 4 + 4 = w' by omega, add_zero,
      show (v0 ::ₘ Y') + {2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep2, ← hY'_eq]] at hres
    exact hres
  · push Not at h5
    have hXle4 : ∀ x ∈ X, x ≤ 4 := fun x hx => by have := h5 x hx; omega
    have hXcs := multiset_card_sum_234 (fun x hx => by have := hX3 x hx; omega) hXle4
    have hX2z : X.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by have := hX3 2 hm; omega)
    have hbal : 2 * X.count 4 + X.count 3 = 4 * h - 3 := by
      clear * - hXcs hX2z hXs hYs hYs_eq hrhXY hwv hh2; omega
    by_cases hX3_ge : 3 ≤ X.count 3
    · rcases multiset_sub_replicate (m := X) (v := 3) (k := 3) hX3_ge with ⟨Xr, hXr_eq⟩
      have hXc3 : 3 ≤ X.card := by clear * - hXcs hX3_ge; omega
      have hk4 : 4 ≤ Y.count 2 := by clear * - hYc_eq hYcnt2 hXc3 hh2 hw2 hwv; omega
      rcases multiset_sub_replicate (m := Y) (v := 2) (k := 4) hk4 with ⟨Y', hY'_eq⟩
      have hXr_card : Xr.card + 3 = X.card := by
        have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hXr_sum : Xr.sum + 9 = X.sum := by
        have := congrArg Multiset.sum hXr_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hY'_card : Y'.card + 4 = Y.card := by
        have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hY'_sum : Y'.sum + 8 = Y.sum := by
        have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hprev := ihXY (d' := d - 8) (h' := h - 1) (X' := 1 ::ₘ Xr) (Y' := Y')
        (by clear * - hXs hXr_sum; omega) (by clear * - hh2; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx')); omega))
        (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by rw [Multiset.sum_cons]; clear * - hXs hXr_sum; omega) (by clear * - hYs hY'_sum; omega)
        (by simp only [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card hh2; omega)
      rcases torus_T8_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
      have hgl := hasR1Edge_glue_torus_preserve (d := d - 8) (f := d - 8)
        (by clear * - hXs hXr_sum; omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
      have hres := hasR1Edge_cast (d' := d) (f' := d)
        (by clear * - hXs hXr_sum; omega) (by clear * - hXs hXr_sum; omega) hgl
      have hrep3 : Multiset.replicate 3 3 = (3 ::ₘ ({3, 3} : Multiset ℕ)) := rfl
      have hrep4 : Multiset.replicate 4 2 = ({2, 2, 2, 2} : Multiset ℕ) := rfl
      rw [show (1 + 2) ::ₘ (Xr + {3, 3}) = X by rw [hXr_eq, hrep3]; simp only [← Multiset.singleton_add]; abel,
        show (v0 ::ₘ Y') + {2, 2, 2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep4, ← hY'_eq]] at hres
      exact hres
    · have hX4_ge : 2 ≤ X.count 4 := by clear * - hbal hX3_ge hh2; omega
      rcases multiset_sub_replicate (m := X) (v := 4) (k := 2) hX4_ge with ⟨Xr, hXr_eq⟩
      have hXc2 : 2 ≤ X.card := by clear * - hXcs hX4_ge; omega
      have hk3 : 3 ≤ Y.count 2 := by clear * - hYc_eq hYcnt2 hXc2 hh2 hw2 hwv; omega
      rcases multiset_sub_replicate (m := Y) (v := 2) (k := 3) hk3 with ⟨Y', hY'_eq⟩
      have hXr_card : Xr.card + 2 = X.card := by
        have := congrArg Multiset.card hXr_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hXr_sum : Xr.sum + 8 = X.sum := by
        have := congrArg Multiset.sum hXr_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hY'_card : Y'.card + 3 = Y.card := by
        have := congrArg Multiset.card hY'_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
      have hY'_sum : Y'.sum + 6 = Y.sum := by
        have := congrArg Multiset.sum hY'_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this; omega
      have hprev := ihXY (d' := d - 6) (h' := h - 1) (X' := 2 ::ₘ Xr) (Y' := Y')
        (by clear * - hXs hXr_sum; omega) (by clear * - hh2; omega)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX3 x (hXr_eq ▸ Multiset.mem_add.mpr (Or.inr hx')); omega))
        (fun y hy => by have := hY2 y (hY'_eq ▸ Multiset.mem_add.mpr (Or.inr hy)); omega)
        (by rw [Multiset.sum_cons]; clear * - hXs hXr_sum; omega) (by clear * - hYs hY'_sum; omega)
        (by simp only [Multiset.card_cons]; clear * - hrhXY hXr_card hY'_card hh2; omega)
      rcases torus_T6_data with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hou₂⟩
      have hgl := hasR1Edge_glue_torus_preserve (d := d - 6) (f := d - 6)
        (by clear * - hXs hXr_sum; omega) le_rfl hprev u₂ hxyz₂ htr₂ hfx₂ hfy₂ hfz₂ hou₂
      have hres := hasR1Edge_cast (d' := d) (f' := d)
        (by clear * - hXs hXr_sum; omega) (by clear * - hXs hXr_sum; omega) hgl
      have hrep2_4 : Multiset.replicate 2 4 = (4 ::ₘ ({4} : Multiset ℕ)) := rfl
      have hrep3_2 : Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) := rfl
      rw [show (2 + 2) ::ₘ (Xr + {4}) = X by rw [hXr_eq, hrep2_4]; simp only [← Multiset.singleton_add]; abel,
        show (v0 ::ₘ Y') + {2, 2, 2} = v0 ::ₘ Y by rw [Multiset.cons_add, add_comm Y', ← hrep3_2, ← hY'_eq]] at hres
      exact hres

/-- Marked `(2, 3)` edge for `s = 0`, `h ≥ 1`, all `d`. -/
private lemma hasR1Edge_23_s0 :
    ∀ (d : ℕ) {h : ℕ} {br cr : Multiset ℕ},
    1 ≤ h → (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 3 + cr.sum = d →
    (2 ::ₘ br).card + (3 ::ₘ cr).card + 2 * h = d + 1 →
    HasR1Edge d d (2 ::ₘ br) (3 ::ₘ cr) 2 3 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h br cr hh hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 2 * h + 1 = d := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp only [Multiset.sum_zero, add_zero] at hbs
        simp only [Multiset.card_zero] at hrh'
        omega
      · simp only [Multiset.sum_zero, add_zero] at hcs
        have hbr_ne : br ≠ 0 := by intro h0; subst h0; simp at hbs; omega
        have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
        simp only [Multiset.card_zero] at hrh'
        omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      -- Case 1: max(br) >= 3 and max(cr) >= 3 -> handle lift preserve
      by_cases h33 : (∃ w' ∈ br, 3 ≤ w') ∧ (∃ v' ∈ cr, 3 ≤ v')
      · rcases h33 with ⟨⟨w', hw'_m, hw'3⟩, ⟨v', hv'_m, hv'3⟩⟩
        obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
        obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
        have hprev : HasR1Edge (d - 2) (d - 2) (2 ::ₘ (w' - 2) ::ₘ br') (3 ::ₘ (v' - 2) ::ₘ cr') 2 3 := by
          by_cases hh1 : h = 1
          · subst hh1
            have h1in : 1 ∈ (w' - 2) ::ₘ br' ∨ 1 ∈ (v' - 2) ::ₘ cr' := by
              by_contra hno; push Not at hno
              have hb2 : ∀ x ∈ (w' - 2) ::ₘ br', 2 ≤ x := fun x hx => by
                have hpos : 1 ≤ x :=
                  (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx'))
                have hne : x ≠ 1 := fun heq => hno.1 (heq ▸ hx); omega
              have hc2 : ∀ y ∈ (v' - 2) ::ₘ cr', 2 ≤ y := fun y hy => by
                have hpos : 1 ≤ y :=
                  (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy'))
                have hne : y ≠ 1 := fun heq => hno.2 (heq ▸ hy); omega
              have hs1 := multiset_sum_ge_mul_card hb2
              have hs2 := multiset_sum_ge_mul_card hc2
              rw [Multiset.sum_cons] at hbs hcs hs1 hs2
              simp only [Multiset.card_cons] at hrh' hs1 hs2
              omega
            have hmt := universal_multiTree_edgeAt (d - 2) (w := 2) (v := 3)
              (b_rem := (w' - 2) ::ₘ br') (c_rem := (v' - 2) ::ₘ cr')
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega) (by omega) (by omega) (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs ⊢; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega) h1in
            exact hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
              (hasR1Edge_of_multiTreeEdgeAt hmt)
          · exact ih (d - 2) (by omega) (h := h - 1) (br := (w' - 2) ::ₘ br') (cr := (v' - 2) ::ₘ cr')
              (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs ⊢; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
        have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := d - 2) (by omega) le_rfl hprev
        have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
        rwa [show w' - 2 + 2 + 0 = w' by omega, show v' - 2 + 2 + 0 = v' by omega] at hl'
      -- Case 2: 1 in br -> lift_opB_preserve
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have := hcrp y hy; have := hno y hy; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by omega) (h := h) (br := br') (cr := (v' - 1) ::ₘ cr') hh
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by omega) le_rfl hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
          rwa [show v' - 1 + 1 = v' by omega] at hl'
        -- Case 3: 1 in cr -> lift_opW_preserve (via symm + lift_opB_preserve)
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have := hbrp x hx; have := hno x hx; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by omega) (h := h) (br := (w' - 1) ::ₘ br') (cr := cr') hh
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := d - 1) (by omega) le_rfl (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := d) (by omega) (by omega) hl
            rwa [show w' - 1 + 1 = w' by omega] at hl'
          -- Now br >= 2, cr >= 2, and one of br, cr is supported on {2}
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); omega
            by_cases hcr_all2 : ∀ y ∈ cr, y = 2
            · by_cases h2b : 2 ∈ br
              · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
                have hcr_ge2 : 2 ≤ cr.card := by
                  by_contra hlt
                  have hcr1' : cr.card = 1 := by omega
                  have hcs_eq : cr.sum = 2 := by
                    rw [multiset_eq_replicate_of_all_eq hcr_all2, hcr1']; rfl
                  have hd5 : d = 5 := by omega
                  rw [Multiset.sum_cons] at hbs
                  have hbr'_ne : br' ≠ 0 := by intro h0; subst h0; simp at hbs; omega
                  rcases Multiset.exists_mem_of_ne_zero hbr'_ne with ⟨x, hx⟩
                  have hx2 := hbr2 x (Multiset.mem_cons_of_mem hx)
                  have hxle := Multiset.le_sum_of_mem hx
                  omega
                have hcr_cnt : 2 ≤ cr.count 2 := by
                  rw [multiset_eq_replicate_of_all_eq hcr_all2, Multiset.count_replicate_self]; exact hcr_ge2
                rcases multiset_sub_replicate (m := cr) (v := 2) (k := 2) hcr_cnt with ⟨cr'', hcr_eq⟩
                have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
                rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hcr_eq
                subst hcr_eq
                have hprev := ih (d - 2) (by omega) (h := h) (br := br') (cr := 2 ::ₘ cr'') hh
                  (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
                  (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbs; omega)
                  (by rw [Multiset.sum_cons] at hcs; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_subdiv_z2_preserve hprev)
              · have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                  have := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2b (heq ▸ hx); omega
                by_cases hh1 : h = 1
                · subst hh1
                  have hcs_eq : cr.sum = 2 * cr.card := by
                    rw [multiset_eq_replicate_of_all_eq hcr_all2]; simp [mul_comm]
                  have hbr_ge := multiset_sum_ge_mul_card hbr3
                  have hbr_c1 : br.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr1; omega
                  have hcr_c1 : cr.card = 1 := by clear * - hbr_ge hbs hcs hcs_eq hrh' hbr_c1; omega
                  have hd5 : d = 5 := by clear * - hcs hcs_eq hcr_c1; omega
                  rcases Multiset.card_eq_one.mp hbr_c1 with ⟨x, rfl⟩
                  rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
                  have hx3 : x = 3 := by simp [hd5] at hbs; omega
                  have hy2 : y = 2 := by simp [hd5] at hcs; omega
                  subst hx3; subst hy2
                  exact hasR1Edge_cast hd5.symm hd5.symm hasR1Edge_T5_23
                · exact hasR1Edge_23_s0_torus_drop (w0 := 2) (v0 := 3) (by omega) (by omega) (by omega) hbr3 hcr_all2 hbs hcs hrh'
                    (fun hlt hh' hXp hYp hXs' hYs' hrh' => ih _ hlt hh' hXp hYp hXs' hYs' hrh')
            · -- br must be supported on {2}
              have hbr_all2 : ∀ x ∈ br, x = 2 := by
                intro x hx; by_contra hne
                have hx3 : 3 ≤ x := by have := hbr2 x hx; omega
                apply hcr_all2; intro y hy; by_contra hne2
                have hy3 : 3 ≤ y := by have := hcr2 y hy; omega
                exact h33 ⟨⟨x, hx, hx3⟩, ⟨y, hy, hy3⟩⟩
              by_cases h2c : 2 ∈ cr
              · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
                have hbr_ge2 : 2 ≤ br.card := by
                  by_contra hlt
                  have hbr1' : br.card = 1 := by omega
                  have hbs_eq : br.sum = 2 := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr1']; rfl
                  have hd4 : d = 4 := by omega
                  rw [Multiset.sum_cons] at hcs; omega
                have hbr_cnt : 2 ≤ br.count 2 := by
                  rw [multiset_eq_replicate_of_all_eq hbr_all2, Multiset.count_replicate_self]; exact hbr_ge2
                rcases multiset_sub_replicate (m := br) (v := 2) (k := 2) hbr_cnt with ⟨br'', hbr_eq⟩
                have hrep2 : Multiset.replicate 2 2 = (2 ::ₘ 2 ::ₘ (0 : Multiset ℕ)) := rfl
                rw [hrep2, Multiset.cons_add, Multiset.cons_add, zero_add] at hbr_eq
                subst hbr_eq
                have hprev := ih (d - 2) (by omega) (h := h) (br := 2 ::ₘ br'') (cr := cr') hh
                  (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
                  (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
                  (by rw [Multiset.sum_cons] at hbs; omega)
                  (by rw [Multiset.sum_cons] at hcs; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                exact hasR1Edge_cast (by omega) (by omega)
                  (hasR1Edge_symm (hasR1Edge_subdiv_z2_preserve (hasR1Edge_symm hprev)))
              · have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                  have := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2c (heq ▸ hy); omega
                by_cases hh1 : h = 1
                · subst hh1
                  have hbs_eq : br.sum = 2 * br.card := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2]; simp [mul_comm]
                  have hcr_ge := multiset_sum_ge_mul_card hcr3
                  have hcr_c1 : cr.card = 1 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr1; omega
                  have hbr_c2 : br.card = 2 := by clear * - hcr_ge hbs hcs hbs_eq hrh' hcr_c1; omega
                  have hd6 : d = 6 := by clear * - hbs hbs_eq hbr_c2; omega
                  rcases Multiset.card_eq_one.mp hcr_c1 with ⟨y, rfl⟩
                  have hy3 : y = 3 := by simp [hd6] at hcs; omega
                  subst hy3
                  have hbr_eq : br = {2, 2} := by
                    rw [multiset_eq_replicate_of_all_eq hbr_all2, hbr_c2]; rfl
                  subst hbr_eq
                  exact hasR1Edge_cast hd6.symm hd6.symm hasR1Edge_T6_33
                · exact hasR1Edge_symm (hasR1Edge_23_s0_torus_drop (d := d) (h := h) (w0 := 3) (v0 := 2) (by omega) (by omega) (by omega) hcr3 hbr_all2 hcs hbs
                    (by omega) (fun hlt hh' hXp hYp hXs' hYs' hrh' =>
                      hasR1Edge_symm (ih _ hlt hh' hYp hXp hYs' hXs' (by omega))))

/-- Marked `(2, 2)` edge for `h ≥ 1`, all `2 ≤ f ≤ d`. -/
private lemma hasR1Edge_22 :
    ∀ (d : ℕ) {h f : ℕ} {br cr : Multiset ℕ},
    1 ≤ h → 2 ≤ f → f ≤ d →
    (∀ x ∈ br, 1 ≤ x) → (∀ y ∈ cr, 1 ≤ y) →
    2 + br.sum = d → 2 + cr.sum = d →
    (2 ::ₘ br).card + (2 ::ₘ cr).card + 2 * h = f + 1 →
    HasR1Edge d f (2 ::ₘ br) (2 ::ₘ cr) 2 2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro h f br cr hh hf2 hfd hbrp hcrp hbs hcs hrh
    have hrh' : br.card + cr.card + 2 * h + 1 = f := by
      rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
    by_cases hstar : br = 0 ∨ cr = 0
    · rcases hstar with rfl | rfl
      · simp at hbs; omega
      · simp at hcs; omega
    · have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inl h0))
      have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr (fun h0 => hstar (Or.inr h0))
      -- Case 1: s = 0 and (2 in br or 2 in cr) -> subdiv_z2_add_y2 creates (2, 2)!
      by_cases hs2 : f = d ∧ (2 ∈ cr ∨ 2 ∈ br)
      · rcases hs2 with ⟨hfd_eq, h2c | h2b⟩
        · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h2c
          have hplain := hasR1_universal h (d := d - 2) (f := d - 2) (b := br) (c := 2 ::ₘ cr')
            hh (by omega) le_rfl (fun h0 => hstar (Or.inl h0)) (by simp)
            hbrp hcrp (by omega) (by omega) (by omega)
          exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_subdiv_z2_create22 hplain)
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h2b
          have hplain := hasR1_universal h (d := d - 2) (f := d - 2) (b := cr) (c := 2 ::ₘ br')
            hh (by omega) le_rfl (fun h0 => hstar (Or.inr h0)) (by simp)
            hcrp hbrp (by omega) (by omega) (by omega)
          exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_symm (hasR1Edge_subdiv_z2_create22 hplain))
      -- Case 2: 1 in br -> lift_opB_preserve
      · by_cases h1b : 1 ∈ br
        · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem h1b
          have hv2 : ∃ v' ∈ cr, 2 ≤ v' := by
            by_contra hno; push Not at hno
            have h1c : ∀ y ∈ cr, y = 1 := fun y hy => by have := hcrp y hy; have := hno y hy; omega
            have hcs1 : cr.sum = cr.card := by rw [multiset_eq_replicate_of_all_eq h1c]; simp
            rw [Multiset.card_cons] at hrh'; omega
          rcases hv2 with ⟨v', hv'_m, hv'2⟩
          obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hv'_m
          have hprev := ih (d - 1) (by omega) (h := h) (f := f - 1) (br := br') (cr := (v' - 1) ::ₘ cr')
            hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
            (fun x hx => hbrp x (Multiset.mem_cons_of_mem hx))
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y (Multiset.mem_cons_of_mem hy')))
            (by rw [Multiset.sum_cons] at hbs; omega)
            (by rw [Multiset.sum_cons] at hcs ⊢; omega)
            (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
          have hl := hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
            (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) hprev
          have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
          rwa [show v' - 1 + 1 = v' by omega] at hl'
        -- Case 3: 1 in cr -> lift_opW_preserve
        · by_cases h1c : 1 ∈ cr
          · obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem h1c
            have hw2 : ∃ w' ∈ br, 2 ≤ w' := by
              by_contra hno; push Not at hno
              have h1b' : ∀ x ∈ br, x = 1 := fun x hx => by have := hbrp x hx; have := hno x hx; omega
              have hbs1 : br.sum = br.card := by rw [multiset_eq_replicate_of_all_eq h1b']; simp
              rw [Multiset.card_cons] at hrh'; omega
            rcases hw2 with ⟨w', hw'_m, hw'2⟩
            obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hw'_m
            have hprev := ih (d - 1) (by omega) (h := h) (f := f - 1) (br := (w' - 1) ::ₘ br') (cr := cr')
              hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x (Multiset.mem_cons_of_mem hx')))
              (fun y hy => hcrp y (Multiset.mem_cons_of_mem hy))
              (by rw [Multiset.sum_cons] at hbs ⊢; omega)
              (by rw [Multiset.sum_cons] at hcs; omega)
              (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
            have hl := hasR1Edge_symm (hasR1Edge_lift_opB_preserve (d := d - 1) (f := f - 1)
              (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) (hasR1Edge_symm hprev))
            have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
            rwa [show w' - 1 + 1 = w' by omega] at hl'
          -- Now br >= 2, cr >= 2
          · have hbr2 : ∀ x ∈ br, 2 ≤ x := fun x hx => by
              have := hbrp x hx; have hn : x ≠ 1 := fun heq => h1b (heq ▸ hx); omega
            have hcr2 : ∀ y ∈ cr, 2 ≤ y := fun y hy => by
              have := hcrp y hy; have hn : y ≠ 1 := fun heq => h1c (heq ▸ hy); omega
            -- Case 4: 2 in cr or 2 in br (so s >= 1, and other side has >= 3!) -> lift_opWA_preserve
            by_cases h2in : 2 ∈ cr ∨ 2 ∈ br
            · have hs1 : f < d := by
                by_contra hge; exact hs2 ⟨by omega, h2in⟩
              have hwa_step : ∀ (X Y : Multiset ℕ), 1 ≤ X.card → 1 ≤ Y.card →
                  (∀ x ∈ X, 2 ≤ x) → (∀ y ∈ Y, 2 ≤ y) →
                  2 + X.sum = d → 2 + Y.sum = d →
                  X.card + Y.card + 2 * h + 1 = f → (∃ w' ∈ X, 3 ≤ w') → 2 ∈ Y →
                  HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
                intro X Y hX1 hY1 hX2 hY2 hXs hYs hrhXY hX3 h2Y
                rcases hX3 with ⟨w', hw'_m, hw'3⟩
                obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hw'_m
                obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem h2Y
                have hprev : HasR1Edge (d - 2) (f - 1) (2 ::ₘ (w' - 2) ::ₘ Xr) (2 ::ₘ Yr) 2 2 := by
                  by_cases hYr0 : Yr = 0
                  · subst hYr0; simp at hYs; omega
                  · exact ih (d - 2) (by omega) (h := h) (f := f - 1) (br := (w' - 2) ::ₘ Xr) (cr := Yr)
                      hh (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; omega) (by omega)
                      (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hX2 x (Multiset.mem_cons_of_mem hx'); omega))
                      (fun y hy => by have := hY2 y (Multiset.mem_cons_of_mem hy); omega)
                      (by rw [Multiset.sum_cons] at hXs ⊢; omega)
                      (by rw [Multiset.sum_cons] at hYs; omega)
                      (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                have hl := hasR1Edge_lift_opWA_preserve (d := d - 2) (f := f - 1)
                  (by rw [Multiset.card_cons, Multiset.card_cons] at hrhXY; omega) (by omega) hprev
                have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                rwa [show w' - 2 + 2 = w' by omega] at hl'
              have hpair : ((∃ w' ∈ br, 3 ≤ w') ∧ 2 ∈ cr) ∨ ((∃ v' ∈ cr, 3 ≤ v') ∧ 2 ∈ br) := by
                have hnot_both2 : ¬ ((∀ x ∈ br, x = 2) ∧ (∀ y ∈ cr, y = 2)) := by
                  rintro ⟨h1, h2⟩
                  have hbs2 : br.sum = 2 * br.card := by rw [multiset_eq_replicate_of_all_eq h1]; simp [mul_comm]
                  have hcs2 : cr.sum = 2 * cr.card := by rw [multiset_eq_replicate_of_all_eq h2]; simp [mul_comm]
                  omega
                rcases h2in with h2c | h2b
                · by_cases h3b : ∃ w' ∈ br, 3 ≤ w'
                  · exact Or.inl ⟨h3b, h2c⟩
                  · push Not at h3b
                    have hbr_all2 : ∀ x ∈ br, x = 2 := fun x hx => by have := hbr2 x hx; have := h3b x hx; omega
                    have h2b : 2 ∈ br := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hbr1) with ⟨x, hx⟩
                      exact hbr_all2 x hx ▸ hx
                    have h3c : ∃ v' ∈ cr, 3 ≤ v' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨hbr_all2, fun y hy => by have := hcr2 y hy; have := hno y hy; omega⟩
                    exact Or.inr ⟨h3c, h2b⟩
                · by_cases h3c : ∃ v' ∈ cr, 3 ≤ v'
                  · exact Or.inr ⟨h3c, h2b⟩
                  · push Not at h3c
                    have hcr_all2 : ∀ y ∈ cr, y = 2 := fun y hy => by have := hcr2 y hy; have := h3c y hy; omega
                    have h2c : 2 ∈ cr := by
                      rcases Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hcr1) with ⟨y, hy⟩
                      exact hcr_all2 y hy ▸ hy
                    have h3b : ∃ w' ∈ br, 3 ≤ w' := by
                      by_contra hno; push Not at hno
                      exact hnot_both2 ⟨fun x hx => by have := hbr2 x hx; have := hno x hx; omega, hcr_all2⟩
                    exact Or.inl ⟨h3b, h2c⟩
              rcases hpair with ⟨h3b, h2c⟩ | ⟨h3c, h2b⟩
              · exact hwa_step br cr hbr1 hcr1 hbr2 hcr2 hbs hcs hrh' h3b h2c
              · exact hasR1Edge_symm (hwa_step cr br hcr1 hbr1 hcr2 hbr2 hcs hbs (by omega) h3c h2b)
            -- Case 5: ALL of br >= 3 and ALL of cr >= 3!
            · push Not at h2in
              have hbr3 : ∀ x ∈ br, 3 ≤ x := fun x hx => by
                have := hbr2 x hx; have hn : x ≠ 2 := fun heq => h2in.2 (heq ▸ hx); omega
              have hcr3 : ∀ y ∈ cr, 3 ≤ y := fun y hy => by
                have := hcr2 y hy; have hn : y ≠ 2 := fun heq => h2in.1 (heq ▸ hy); omega
              rcases multiset_min_exists (Multiset.card_pos.mp hbr1) with ⟨mb, hmb_m, hmb_min⟩
              rcases multiset_min_exists (Multiset.card_pos.mp hcr1) with ⟨mc, hmc_m, hmc_min⟩
              have hmb3 : 3 ≤ mb := hbr3 mb hmb_m
              have hmc3 : 3 ≤ mc := hcr3 mc hmc_m
              by_cases hh2 : 2 ≤ h
              · obtain ⟨br', rfl⟩ := Multiset.exists_cons_of_mem hmb_m
                obtain ⟨cr', rfl⟩ := Multiset.exists_cons_of_mem hmc_m
                have hprev := ih (d - 2) (by omega) (h := h - 1) (f := f - 2)
                  (br := (mb - 2) ::ₘ br') (cr := (mc - 2) ::ₘ cr')
                  (by omega) (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega)
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hbr3 x (Multiset.mem_cons_of_mem hx'); omega))
                  (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hcr3 y (Multiset.mem_cons_of_mem hy'); omega))
                  (by rw [Multiset.sum_cons] at hbs ⊢; omega)
                  (by rw [Multiset.sum_cons] at hcs ⊢; omega)
                  (by simp only [Multiset.card_cons] at hrh' ⊢; omega)
                have hl := hasR1Edge_lift_handle_2_opA_preserve 0 (d := d - 2) (f := f - 2)
                  (by rw [Multiset.card_cons, Multiset.card_cons] at hrh'; omega) (by omega) hprev
                have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                rwa [show mb - 2 + 2 + 0 = mb by omega, show mc - 2 + 2 + 0 = mc by omega] at hl'
              · -- h = 1: WLOG mb <= mc; then t = mb - 3 <= d - f unconditionally!
                have hh1 : h = 1 := by omega
                subst hh1
                have hsolve : ∀ (X Y : Multiset ℕ) (m1 m2 : ℕ),
                    1 ≤ X.card → 1 ≤ Y.card → m1 ∈ X → m2 ∈ Y →
                    (∀ x ∈ X, m1 ≤ x) → (∀ y ∈ Y, m2 ≤ y) →
                    3 ≤ m1 → m1 ≤ m2 → 2 + X.sum = d → 2 + Y.sum = d →
                    X.card + Y.card + 3 = f → HasR1Edge d f (2 ::ₘ X) (2 ::ₘ Y) 2 2 := by
                  intro X Y m1 m2 hX1 hY1 hm1_m hm2_m hm1_min hm2_min hm1_3 hm12 hXs hYs hrhXY
                  obtain ⟨Xr, rfl⟩ := Multiset.exists_cons_of_mem hm1_m
                  obtain ⟨Yr, rfl⟩ := Multiset.exists_cons_of_mem hm2_m
                  set t := m1 - 3
                  have hXge := multiset_sum_ge_mul_card hm1_min
                  have hYge := multiset_sum_ge_mul_card (fun y hy => hm12.trans (hm2_min y hy))
                  have ht_le : t ≤ d - f := by
                    have hK2 : 2 ≤ (m1 ::ₘ Xr).card + (m2 ::ₘ Yr).card := by omega
                    have hm1_eq : m1 = t + 3 := by omega
                    have hle2 : 2 * (t + f) ≤ 2 * d := by
                      nlinarith only [hXge, hYge, hXs, hYs, hrhXY, hK2, hm1_eq]
                    omega
                  have hmt := universal_multiTree_edgeAt (d - 2 - t) (w := 2) (v := 2)
                    (b_rem := 1 ::ₘ Xr) (c_rem := (m2 - m1 + 1) ::ₘ Yr)
                    (by simp only [Multiset.card_cons] at hrhXY ⊢; omega) (by omega) (by omega) (by omega)
                    (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => by have := hm1_min x (Multiset.mem_cons_of_mem hx'); omega))
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => by have := hm2_min y (Multiset.mem_cons_of_mem hy'); omega))
                    (by rw [Multiset.sum_cons] at hXs ⊢; omega)
                    (by rw [Multiset.sum_cons] at hYs ⊢; omega)
                    (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                    (Or.inl (Multiset.mem_cons_self 1 Xr))
                  have hr0 : HasR1Edge (d - 2 - t) (f - 2) (2 ::ₘ 1 ::ₘ Xr) (2 ::ₘ (m2 - m1 + 1) ::ₘ Yr) 2 2 :=
                    hasR1Edge_cast rfl (by simp only [Multiset.card_cons] at hrhXY ⊢; omega)
                      (hasR1Edge_of_multiTreeEdgeAt hmt)
                  have hl := hasR1Edge_lift_handle_2_opA_preserve t (d := d - 2 - t) (f := f - 2)
                    (by simp only [Multiset.card_cons] at hrhXY; omega) (by omega) hr0
                  have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
                  rwa [show 1 + 2 + t = m1 by omega, show m2 - m1 + 1 + 2 + t = m2 by omega] at hl'
                by_cases hle_m : mb ≤ mc
                · exact hsolve br cr mb mc hbr1 hcr1 hmb_m hmc_m hmb_min hmc_min hmb3 hle_m hbs hcs hrh'
                · exact hasR1Edge_symm (hsolve cr br mc mb hcr1 hbr1 hmc_m hmb_m hmc_min hmb_min hmc3
                    (by omega) hcs hbs (by omega))

/-- Universal Higher-Genus Marked-Edge Theorem: every higher-genus (`h ≥ 1`) single-non-digon
    profile `(d, f, w ::ₘ br, v ::ₘ cr)` with `2 ≤ f ≤ d`, `w, v ≥ 1`, `(w, v) ≠ (1, 1)` admits a
    transitive realization with a marked `(w, v)` edge (unconditionally for ALL `s ≥ 0`, ALL `gcd`). -/
private lemma hasR1Edge_universal {d h f w v : ℕ} {br cr : Multiset ℕ}
    (hh : 1 ≤ h) (hf2 : 2 ≤ f) (hfd : f ≤ d)
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hwv3 : 3 ≤ w + v)
    (hbrp : ∀ x ∈ br, 1 ≤ x) (hcrp : ∀ y ∈ cr, 1 ≤ y)
    (hbs : w + br.sum = d) (hcs : v + cr.sum = d)
    (hrh : (w ::ₘ br).card + (v ::ₘ cr).card + 2 * h = f + 1) :
    HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := by
  have hrh' : br.card + cr.card + 2 * h + 1 = f := by
    rw [Multiset.card_cons, Multiset.card_cons] at hrh; omega
  -- Case 0: star (br = 0 or cr = 0)
  by_cases hstar : br = 0 ∨ cr = 0
  · rcases hstar with rfl | rfl
    · have hwd : w = d := by simpa using hbs
      subst hwd
      exact hasR1Edge_of_star_left (hasR1_universal h hh hf2 hfd (by simp) (by simp)
        (fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hw1)
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h' => by omega) (fun hy' => hcrp y hy'))
        (by simp) (by simpa using hcs) (by exact hrh))
    · have hvd : v = d := by simpa using hcs
      subst hvd
      exact hasR1Edge_symm (hasR1Edge_of_star_left (hasR1_universal h hh hf2 hfd (by simp) (by simp)
        (fun y hy => by rw [Multiset.mem_singleton.mp hy]; exact hv1)
        (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h' => by omega) (fun hx' => hbrp x hx'))
        (by simp) (by simpa using hbs) (by rw [add_comm ({v} : Multiset ℕ).card]; exact hrh)))
  · have hbr_ne : br ≠ 0 := fun h0 => hstar (Or.inl h0)
    have hcr_ne : cr ≠ 0 := fun h0 => hstar (Or.inr h0)
    have hbr1 : 1 ≤ br.card := Multiset.card_pos.mpr hbr_ne
    have hcr1 : 1 ≤ cr.card := Multiset.card_pos.mpr hcr_ne
    -- Case 1: w = 1 or v = 1
    by_cases hw_eq1 : w = 1
    · subst hw_eq1
      have hplain := hasR1_universal h (d := d - 1) (f := f - 1) (b := br) (c := (v - 1) ::ₘ cr)
        hh (by omega) (by omega) hbr_ne (by simp) hbrp
        (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
        (by omega) (by rw [Multiset.sum_cons]; omega)
        (by rw [Multiset.card_cons]; omega)
      have hl := hasR1_lift_opB (d := d - 1) (f := f - 1) (by omega) (by omega) hplain
      have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
      rwa [show v - 1 + 1 = v by omega] at hl'
    · by_cases hv_eq1 : v = 1
      · subst hv_eq1
        have hplain := hasR1_universal h (d := d - 1) (f := f - 1) (b := cr) (c := (w - 1) ::ₘ br)
          hh (by omega) (by omega) hcr_ne (by simp) hcrp
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
          (by omega) (by rw [Multiset.sum_cons]; omega)
          (by rw [Multiset.card_cons]; omega)
        have hl := hasR1Edge_symm (hasR1_lift_opB (d := d - 1) (f := f - 1) (by omega) (by omega) hplain)
        have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
        rwa [show w - 1 + 1 = w by omega] at hl'
      -- Now w >= 2 and v >= 2
      · by_cases h33 : 3 ≤ w ∧ 3 ≤ v
        · rcases h33 with ⟨hw3, hv3⟩
          by_cases hh2 : 2 ≤ h
          · have hplain := hasR1_universal (h - 1) (d := d - 2) (f := f - 2)
              (b := (w - 2) ::ₘ br) (c := (v - 2) ::ₘ cr)
              (by omega) (by omega) (by omega) (by simp) (by simp)
              (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
              (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
              (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.sum_cons]; omega)
              (by simp only [Multiset.card_cons]; omega)
            have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hplain
            have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
            rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega] at hl'
          · -- h = 1, w >= 3, v >= 3: coprime dichotomy between (w-2, v-2) and (w-3, v-3)!
            have hh1 : h = 1 := by omega
            subst hh1
            set B1 := (w - 2) ::ₘ br
            set C1 := (v - 2) ::ₘ cr
            set g1 := (B1 + C1).gcd
            set K := br.card + cr.card + 1
            have hR4a : g1 * K ≤ d - 2 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
              have hmt := universal_multiTree (B1.card + C1.card) (d := d - 2) rfl
                (by simp [B1]) (by simp [C1])
                (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                (by simp [B1]; omega) (by simp [C1]; omega)
                (by rw [show B1.card + C1.card - 1 = K by simp only [B1, C1, K, Multiset.card_cons]; omega]; exact hgd)
              have hr0 : HasR1 (d - 2) (f - 2) B1 C1 :=
                hasR1_cast rfl (by simp only [B1, C1, Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
              have hl := hasR1_lift_handle_2_gen (d := d - 2) (f := f - 2) (by omega) (by omega) hr0
              have hl' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) hl
              rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega] at hl'
            by_cases hg1_le : g1 * K ≤ d - 2
            · exact hR4a hg1_le
            · have hg1_ge2 : 2 ≤ g1 := by
                by_contra hlt
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [B1]) (fun x hx => by
                  rcases Multiset.mem_add.mp hx with h | h
                  · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                  · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                have : g1 = 1 := by omega
                rw [this, one_mul] at hg1_le; omega
              have hw4 : 4 ≤ w := by
                have : g1 ≤ w - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self (w - 2) br))))
                omega
              have hv4 : 4 ≤ v := by
                have : g1 ≤ v - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self (v - 2) cr))))
                omega
              have hs1 : f + 1 ≤ d := by
                have hge := multiset_sum_ge_mul_card (s := B1 + C1) (m := 2) (fun x hx => by
                  have hpos : 0 < x := by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy')
                  exact le_trans hg1_ge2 (dvd_le_of_pos hpos (Multiset.gcd_dvd hx)))
                simp only [B1, C1, Multiset.sum_add, Multiset.sum_cons, Multiset.card_add, Multiset.card_cons] at hge
                omega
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
                have hk_dvd1 : k ∣ 1 := by rw [show 1 = (w - 2) - (w - 3) by omega]; exact Nat.dvd_sub hk1 hk2
                exact Nat.eq_one_of_dvd_one hk_dvd1
              have hR4b : g2 * K ≤ d - 3 → HasR1Edge d f (w ::ₘ br) (v ::ₘ cr) w v := fun hgd => by
                have hmt := universal_multiTree (B2.card + C2.card) (d := d - 3) rfl
                  (by simp [B2]) (by simp [C2])
                  (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (fun hx' => hbrp x hx'))
                  (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hcrp y hy'))
                  (by simp [B2]; omega) (by simp [C2]; omega)
                  (by rw [show B2.card + C2.card - 1 = K by simp only [B2, C2, K, Multiset.card_cons]; omega]; exact hgd)
                have hr0 : HasR1 (d - 3) (f - 2) B2 C2 :=
                  hasR1_cast rfl (by simp only [B2, C2, Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
                have h1 := hasR1_lift_handle_2_gen (d := d - 3) (f := f - 2) (by omega) (by omega) hr0
                have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 3 + 2) (f := f - 2 + 2) (by omega) h1
                have h2' := hasR1Edge_cast (d' := d) (f' := f) (by omega) (by omega) h2
                rwa [show w - 3 + 2 + 1 = w by omega, show v - 3 + 2 + 1 = v by omega] at h2'
              by_cases hg2_le : g2 * K ≤ d - 3
              · exact hR4b hg2_le
              · exfalso
                have hg2_ge2 : 2 ≤ g2 := by
                  by_contra hlt
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [B2]) (fun x hx => by
                    rcases Multiset.mem_add.mp hx with h | h
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hx' => hbrp x hx')
                    · exact (Multiset.mem_cons.mp h).elim (fun h' => by omega) (fun hy' => hcrp x hy'))
                  have : g2 = 1 := by omega
                  rw [this, one_mul] at hg2_le; omega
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
                have hw1_ge : g1 ≤ w - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hv1_ge : g1 ≤ v - 2 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
                have hw2_ge : g2 ≤ w - 3 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))))
                have hv2_ge : g2 ≤ v - 3 := dvd_le_of_pos (by omega) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _))))
                have hmax3 : 3 ≤ g1 ∨ 3 ≤ g2 := by
                  by_contra hno; push Not at hno
                  have h1 : g1 = 2 := by omega
                  have h2 : g2 = 2 := by omega
                  rw [h1, h2] at hcop; exact absurd hcop (by decide)
                rcases hmax3 with hg1_3 | hg2_3
                · have hw2_ge' : g2 + 3 ≤ w := by omega
                  have hv2_ge' : g2 + 3 ≤ v := by omega
                  have h3g : 3 * g2 ≤ g1 * g2 := Nat.mul_le_mul_right g2 hg1_3
                  have hsum3 : (br.card + cr.card) * (3 * g2) ≤ br.sum + cr.sum :=
                    le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                  have hle2 : 2 * (g2 * K + 3) ≤ 2 * d := by
                    dsimp only [K]; nlinarith only [hsum3, hw2_ge', hv2_ge', hbs, hcs]
                  exact hg2_le (by omega)
                · have hw1_ge' : g1 + 2 ≤ w := by omega
                  have hv1_ge' : g1 + 2 ≤ v := by omega
                  have h3g : 3 * g1 ≤ g1 * g2 := by rw [mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
                  have hsum3 : (br.card + cr.card) * (3 * g1) ≤ br.sum + cr.sum :=
                    le_trans (Nat.mul_le_mul_left _ h3g) hsum_rc
                  have hle2 : 2 * (g1 * K + 2) ≤ 2 * d := by
                    dsimp only [K]; nlinarith only [hsum3, hw1_ge', hv1_ge', hbs, hcs]
                  exact hg1_le (by omega)
        -- Now min(w, v) = 2!
        · have hw2_or_v2 : w = 2 ∨ v = 2 := by omega
          have hcase_w2 : ∀ {v0 : ℕ} {X Y : Multiset ℕ}, 2 ≤ v0 →
              1 ≤ X.card → 1 ≤ Y.card → (∀ x ∈ X, 1 ≤ x) → (∀ y ∈ Y, 1 ≤ y) →
              2 + X.sum = d → v0 + Y.sum = d → X.card + Y.card + 2 * h + 1 = f →
              HasR1Edge d f (2 ::ₘ X) (v0 ::ₘ Y) 2 v0 := by
            intro v0 X Y hv02 hX1 hY1 hXp hYp hXs hYs hrhXY
            by_cases hv4 : 4 ≤ v0
            · have hr0 : HasR1 (d - 2) (f - 2) X (1 ::ₘ (v0 - 3) ::ₘ Y) := by
                by_cases hh1 : h = 1
                · subst hh1
                  have hg1 : (X + (1 ::ₘ (v0 - 3) ::ₘ Y)).gcd = 1 :=
                    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self 1 _)))
                  have hmt := universal_multiTree (X.card + (1 ::ₘ (v0 - 3) ::ₘ Y).card) (d := d - 2) rfl
                    (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
                      (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                    (by omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
                    (by rw [hg1, one_mul, Multiset.card_cons, Multiset.card_cons]; omega)
                  exact hasR1_cast rfl (by simp only [Multiset.card_cons]; omega) (hasR1_of_multiTree hmt)
                · exact hasR1_universal (h - 1) (d := d - 2) (f := f - 2)
                    (by omega) (by omega) (by omega) (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega)
                      (fun hy1 => (Multiset.mem_cons.mp hy1).elim (fun h => by omega) (fun hy2 => hYp y hy2)))
                    (by omega) (by rw [Multiset.sum_cons, Multiset.sum_cons]; omega)
                    (by simp only [Multiset.card_cons]; omega)
              exact hasR1Edge_cast (by omega) (by omega) (hasR1Edge_w2_ge4 (d := d - 2) (f := f - 2) (by omega) (by omega) hv4 hr0)
            · by_cases hv3 : v0 = 3
              · subst hv3
                by_cases hs1 : f < d
                · have hplain := hasR1_universal h (d := d - 2) (f := f - 1) (b := X) (c := 1 ::ₘ Y)
                    hh (by omega) (by omega) (Multiset.card_pos.mp hX1) (by simp) hXp
                    (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (fun hy' => hYp y hy'))
                    (by omega) (by rw [Multiset.sum_cons]; omega) (by rw [Multiset.card_cons]; omega)
                  have h1 := hasR1_lift_opB (d := d - 2) (f := f - 1) (by omega) (by omega) hplain
                  have h2 := hasR1Edge_lift_opA_iter 1 (d := d - 2 + 1) (f := f - 1 + 1) (by omega) h1
                  exact hasR1Edge_cast (by omega) (by omega) h2
                · exact hasR1Edge_cast rfl (by omega)
                    (hasR1Edge_23_s0 d hh hXp hYp hXs hYs (by simp only [Multiset.card_cons]; omega))
              · have hv_eq2 : v0 = 2 := by omega
                subst hv_eq2
                exact hasR1Edge_22 d hh hf2 hfd hXp hYp hXs hYs (by simp only [Multiset.card_cons]; omega)
          rcases hw2_or_v2 with rfl | rfl
          · exact hcase_w2 (by omega) hbr1 hcr1 hbrp hcrp hbs hcs hrh'
          · exact hasR1Edge_symm (hcase_w2 (by omega) hcr1 hbr1 hcrp hbrp hcs hbs (by omega))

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
        rw [show w₂ = d - 1 by omega]
        exact edgeAt_star_B hv2 (by omega) (by omega)
      exact twoEdges_of_w1_eq_one (by omega) hw2 hv2 (by simp; omega) hsub
    by_cases hv1_1 : v₁ = 1
    · subst hv1_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₂, w₁ - 1} {v₂} w₂ v₂ := by
        rw [show v₂ = d - 1 by omega]
        exact edgeAt_symm (edgeAt_star_B hw2 (by omega) (by omega))
      exact twoEdges_of_v1_eq_one (by omega) hw2 hv2 (by simp; omega) hsub
    by_cases hw2_1 : w₂ = 1
    · subst hw2_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₁} {v₁, v₂ - 1} w₁ v₁ := by
        rw [show w₁ = d - 1 by omega]
        exact edgeAt_star_B hv1 (by omega) (by omega)
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_w1_eq_one (by omega) hw1 hv1 (by simp; omega) hsub)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap v₂ v₁] at hres
    by_cases hv2_1 : v₂ = 1
    · subst hv2_1
      have hsub : HasMultiTreeEdgeAt (d - 1) {w₁, w₂ - 1} {v₁} w₁ v₁ := by
        rw [show v₁ = d - 1 by omega]
        exact edgeAt_symm (edgeAt_star_B hw1 (by omega) (by omega))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_v1_eq_one (by omega) hw1 hv1 (by simp; omega) hsub)
      rwa [Multiset.cons_swap w₂ w₁, Multiset.cons_swap 1 v₁] at hres
    have hsub := ih (d - 1) (by omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
      (by omega) (by omega) hw2 hv2 (by omega) hwv2 (by omega) (by omega) (by omega)
    have hlift := twoEdges_lift_opA_first (b_rem := 0) (c_rem := 0) (by simp; omega) hsub
    have hres := hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift
    simpa [show w₁ - 1 + 1 = w₁ by omega, show v₁ - 1 + 1 = v₁ by omega] using hres

/-- Case 2 helper for `universal_multiTree_twoEdges`: `(w₁, v₁, w₂, v₂) = (2, 2, 2, 2)` via
    `subdiv_z2_add_y2` applied to `universal_multiTree_edgeAt (d - 2) (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2`. -/
private lemma twoEdges_2222 {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbs : 2 + 2 + b_rem.sum = d) (hcs : 2 + 2 + c_rem.sum = d)
    (hfd : b_rem.card + c_rem.card + 3 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeTwoEdges d (2 ::ₘ 2 ::ₘ b_rem) (2 ::ₘ 2 ::ₘ c_rem) 2 2 2 2 := by
  have hd_ge5 : 5 ≤ d := by
    rcases h1 with h1b | h1c
    · have := Multiset.le_sum_of_mem h1b; omega
    · have := Multiset.le_sum_of_mem h1c; omega
  have hf_sub : 3 ≤ b_rem.card + c_rem.card + 1 := by
    rcases h1 with h1b | h1c
    · have hc1 : 1 ≤ b_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1b)
      have hc2 : 1 ≤ c_rem.card := by
        by_contra h0
        have hc0 : c_rem = 0 := Multiset.card_eq_zero.mp (by omega)
        subst hc0; simp at hcs
        have := Multiset.le_sum_of_mem h1b; omega
      omega
    · have hc1 : 1 ≤ c_rem.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1c)
      have hc2 : 1 ≤ b_rem.card := by
        by_contra h0
        have hb0 : b_rem = 0 := Multiset.card_eq_zero.mp (by omega)
        subst hb0; simp at hbs
        have := Multiset.le_sum_of_mem h1c; omega
      omega
  have hcard' : (2 ::ₘ 2 ::ₘ b_rem).card + (2 ::ₘ 2 ::ₘ c_rem).card - 1 =
      b_rem.card + c_rem.card + 3 := by
    simp only [Multiset.card_cons]; omega
  have hrep : (d - 2) + 2 - (b_rem.card + c_rem.card + 3) =
      d - 2 - (b_rem.card + c_rem.card + 1) := by omega
  have hsub : HasMultiTreeEdgeAt (d - 2) (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 :=
    universal_multiTree_edgeAt (d - 2) hf_sub (by omega) (by omega) (by omega)
      hbr_pos hcr_pos (by omega) (by omega) (by omega) h1
  rcases hsub with ⟨x, y, z, a, hxyz, htr, hfx, hfy, hfz, hya, hza⟩
  set b := z a
  have hab : a ≠ b := fun h => by
    have := (oL_eq_one_iff z a).mpr h.symm; omega
  have hzb : z b = a := apply_apply_of_oL_two hza
  have ⟨hxa, hxb⟩ := x_ne_self_of_22_edge hxyz htr (by omega) hya hza
  have hf_old : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hf_old] at hfx
  have hoxa : oL x a = b_rem.card + c_rem.card + 1 := oL_eq_f_of_multiTree hfx hxa
  have hsc_ab : x.SameCycle a b := by
    by_contra hns
    exact hxb (x_fix_of_not_sameCycle_r1 (by omega) hfx hoxa b hns)
  obtain ⟨hxyz', htr', hfy', hfz', hyp0, hzp0, hy_old, _, hfx_same, _⟩ :=
    subdiv_z2_add_y2 hxyz htr hab rfl hzb
  apply hasMultiTreeTwoEdges_cast (show (d - 2) + 2 = d by omega)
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
    exact hnot2222 ⟨by omega, by omega, by omega, by omega⟩
  have hcnt1_ge : 2 ≤ b_rem.count 1 + c_rem.count 1 := by
    have hb_ge := multiset_sum_add_count1_ge_two_card b_rem hbrp
    have hc_ge := multiset_sum_add_count1_ge_two_card c_rem hcrp
    omega
  by_cases hc1 : 1 ∈ c_rem
  · let c_rem' := c_rem.erase 1
    have hc_eq : 1 ::ₘ c_rem' = c_rem := Multiset.cons_erase hc1
    have hc_card : c_rem'.card + 1 = c_rem.card := by
      have := congrArg Multiset.card hc_eq; simp at this; omega
    have hc_sum : c_rem'.sum + 1 = c_rem.sum := by
      have := congrArg Multiset.sum hc_eq; simp at this; omega
    have hc_pos' : ∀ y ∈ c_rem', 0 < y := fun y hy => hcrp y (Multiset.mem_of_mem_erase hy)
    have h1' : 1 ∈ b_rem ∨ 1 ∈ c_rem' := by
      have hcnt : c_rem'.count 1 = c_rem.count 1 - 1 := by simp [c_rem']
      by_cases hcb : 0 < b_rem.count 1
      · exact Or.inl (Multiset.count_pos.mp hcb)
      · exact Or.inr (Multiset.count_pos.mp (by omega))
    have hsub := ih (w₁' := w₁ - 1) (v₁' := v₁) (w₂' := w₂) (v₂' := v₂)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hbrp hc_pos'
      (by omega) (by omega) (by omega) h1'
    have hlift := twoEdges_lift_opW_first hw1_2 (by omega) hsub
    rwa [hc_eq] at hlift
  · have hb1 : 1 ∈ b_rem := h1.resolve_right hc1
    have hcc0 : c_rem.count 1 = 0 := Multiset.count_eq_zero.mpr hc1
    let b_rem' := b_rem.erase 1
    have hb_eq : 1 ::ₘ b_rem' = b_rem := Multiset.cons_erase hb1
    have hb_card : b_rem'.card + 1 = b_rem.card := by
      have := congrArg Multiset.card hb_eq; simp at this; omega
    have hb_sum : b_rem'.sum + 1 = b_rem.sum := by
      have := congrArg Multiset.sum hb_eq; simp at this; omega
    have hb_pos' : ∀ x ∈ b_rem', 0 < x := fun x hx => hbrp x (Multiset.mem_of_mem_erase hx)
    have h1' : 1 ∈ c_rem ∨ 1 ∈ b_rem' := by
      have hcnt : b_rem'.count 1 = b_rem.count 1 - 1 := by simp [b_rem']
      exact Or.inr (Multiset.count_pos.mp (by omega))
    have hsub := ih (w₁' := v₁ - 1) (v₁' := w₁) (w₂' := v₂) (v₂' := w₂)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcrp hb_pos'
      (by omega) (by omega) (by omega) h1'
    have hlift := twoEdges_lift_opW_first hv1_2 (by omega) hsub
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
      exact twoEdges_step_w1_one (by omega) hw2 hv2 hwv2 hbrp hcrp hbs hcs hfd h1
    by_cases hv1_1 : v₁ = 1
    · subst hv1_1
      exact hasMultiTreeTwoEdges_symm (twoEdges_step_w1_one (v₁ := w₁) (by omega) hv2 hw2 (by omega)
        hcrp hbrp hcs hbs (by omega) h1.symm)
    by_cases hw2_1 : w₂ = 1
    · subst hw2_1
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_step_w1_one (v₁ := v₂) (by omega) hw1 hv1 hwv1 hbrp hcrp (by omega) (by omega)
          hfd h1)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap v₂ v₁] at hres
    by_cases hv2_1 : v₂ = 1
    · subst hv2_1
      have hres := hasMultiTreeTwoEdges_swap_edges (hasMultiTreeTwoEdges_symm
        (twoEdges_step_w1_one (d := d) (v₁ := w₂) (by omega) hv1 hw1 (by omega) hcrp hbrp
          (by omega) (by omega) (by omega) h1.symm))
      rwa [Multiset.cons_swap w₂ w₁, Multiset.cons_swap 1 v₁] at hres
    by_cases h2222 : w₁ = 2 ∧ v₁ = 2 ∧ w₂ = 2 ∧ v₂ = 2
    · rcases h2222 with ⟨rfl, rfl, rfl, rfl⟩
      exact twoEdges_2222 hbrp hcrp hbs hcs hfd h1
    by_cases hgt : b_rem.card + c_rem.card + 3 < d
    · by_cases hsum1 : 5 ≤ w₁ + v₁
      · have hsub := ih (d - 1) (by omega) (w₁ := w₁ - 1) (v₁ := v₁ - 1) (w₂ := w₂) (v₂ := v₂)
          (by omega) (by omega) hw2 hv2 (by omega) hwv2 hbrp hcrp
          (by omega) (by omega) (by omega) h1
        have hlift := twoEdges_lift_opA_first (by omega) hsub
        have hres := hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift
        simpa [show w₁ - 1 + 1 = w₁ by omega, show v₁ - 1 + 1 = v₁ by omega] using hres
      · have hsub := ih (d - 1) (by omega) (w₁ := w₂ - 1) (v₁ := v₂ - 1) (w₂ := w₁) (v₂ := v₁)
          (by omega) (by omega) hw1 hv1 (by omega) hwv1 hbrp hcrp
          (by omega) (by omega) (by omega) h1
        have hlift := twoEdges_lift_opA_first (by omega) hsub
        have hres := hasMultiTreeTwoEdges_swap_edges
          (hasMultiTreeTwoEdges_cast (show d - 1 + 1 = d by omega) hlift)
        rw [Multiset.cons_swap (w₂ - 1 + 1) w₁, Multiset.cons_swap (v₂ - 1 + 1) v₁] at hres
        simpa [show w₂ - 1 + 1 = w₂ by omega, show v₂ - 1 + 1 = v₂ by omega] using hres
    · exact twoEdges_step_df (by omega) (by omega) (by omega) (by omega) h2222
        hbrp hcrp hbs hcs (by omega) h1 (ih (d - 1) (by omega))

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

/-- Glue two `HasTwoEdges` maps by merging the SECOND marked edge `(w₁', v₁')` of `M₁`
    with the FIRST marked edge `(w₂, v₂)` of `M₂`, preserving `M₁`'s first edge `(w₁, v₁)`
    and `M₂`'s second edge `(w₂', v₂')` as disjoint marked edges. -/
private lemma glue_twoEdges_twoEdges_at {d₁ d₂ w₁ v₁ w₁' v₁' w₂ v₂ w₂' v₂' : ℕ}
    {a₁ a₂ b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasTwoEdges d₁ a₁ (w₁ ::ₘ w₁' ::ₘ b₁') (v₁ ::ₘ v₁' ::ₘ c₁') w₁ v₁ w₁' v₁')
    (ht₂ : HasTwoEdges d₂ a₂ (w₂ ::ₘ w₂' ::ₘ b₂') (v₂ ::ₘ v₂' ::ₘ c₂') w₂ v₂ w₂' v₂') :
    HasTwoEdges (d₁ + d₂) (a₁ + a₂)
      (w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂'))
      (v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂'))
      w₁ v₁ w₂' v₂' := by
  rcases ht₁ with
    ⟨x₁, y₁, z₁, u₁, u₁', hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁, hyu₁', hzu₁', hny₁, hnz₁⟩
  rcases ht₂ with
    ⟨x₂, y₂, z₂, u₂, u₂', hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂, hyu₂', hzu₂', hny₂, hnz₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₁' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁' : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let e₂' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂' : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁' e₂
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
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁' u₂
  have hfx' : fullCycleType x' = a₁ + a₂ := by
    rw [show x' = permSum x₁ x₂ from rfl, permSum_fullCycleType, hfx₁, hfx₂]
  have hny : ¬ (permSum y₁ y₂).SameCycle e₁' e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁' u₂
  have hnz : ¬ (permSum z₁ z₂).SameCycle e₁' e₂ := permSum_not_sameCycle_lr z₁ z₂ u₁' u₂
  have hfy' : fullCycleType y' = w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁', hyu₂] at hmerge
    have hcancel : fullCycleType y' + {w₁', w₂} =
        (w₁ ::ₘ w₂' ::ₘ (w₁' + w₂) ::ₘ (b₁' + b₂')) + {w₁', w₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) hnz
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfz₁, hfz₂, hzu₁', hzu₂] at hmerge
    have hcancel : fullCycleType z' + {v₁', v₂} =
        (v₁ ::ₘ v₂' ::ₘ (v₁' + v₂) ::ₘ (c₁' + c₂')) + {v₁', v₂} := by
      rw [hmerge, multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hcancel
  have hye1'1 : ¬ (permSum y₁ y₂).SameCycle e₁' e₁ :=
    fun h => hny₁ ((permSum_sameCycle_inl y₁ y₂ u₁' u₁).mp h).symm
  have hye21 : ¬ (permSum y₁ y₂).SameCycle e₂ e₁ :=
    fun h => permSum_not_sameCycle_lr y₁ y₂ u₁ u₂ h.symm
  have hye1'2' : ¬ (permSum y₁ y₂).SameCycle e₁' e₂' := permSum_not_sameCycle_lr y₁ y₂ u₁' u₂'
  have hye22' : ¬ (permSum y₁ y₂).SameCycle e₂ e₂' :=
    fun h => hny₂ ((permSum_sameCycle_inr y₁ y₂ u₂ u₂').mp h)
  have hze1'1 : ¬ (permSum z₁ z₂).SameCycle e₁' e₁ :=
    fun h => hnz₁ ((permSum_sameCycle_inl z₁ z₂ u₁' u₁).mp h).symm
  have hze21 : ¬ (permSum z₁ z₂).SameCycle e₂ e₁ :=
    fun h => permSum_not_sameCycle_lr z₁ z₂ u₁ u₂ h.symm
  have hze1'2' : ¬ (permSum z₁ z₂).SameCycle e₁' e₂' := permSum_not_sameCycle_lr z₁ z₂ u₁' u₂'
  have hze22' : ¬ (permSum z₁ z₂).SameCycle e₂ e₂' :=
    fun h => hnz₂ ((permSum_sameCycle_inr z₁ z₂ u₂ u₂').mp h)
  refine ⟨x', y', z', e₁, e₂', hxyz', htr', hfx', hfy', hfz', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show y' = permSum y₁ y₂ * swap e₁' e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hye1'1 hye21, permSum_oL_inl, hyu₁]
  · rw [show z' = swap e₁' e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hze1'1 hze21, permSum_oL_inl, hzu₁]
  · rw [show y' = permSum y₁ y₂ * swap e₁' e₂ from rfl,
      oL_mul_swap_other (permSum y₁ y₂) hye1'2' hye22', permSum_oL_inr, hyu₂']
  · rw [show z' = swap e₁' e₂ * permSum z₁ z₂ from rfl,
      oL_swap_mul_other (permSum z₁ z₂) hze1'2' hze22', permSum_oL_inr, hzu₂']
  · intro hsc
    have := (sameCycle_mul_swap_other (permSum y₁ y₂) hye1'1 hye21).mp hsc
    exact permSum_not_sameCycle_lr y₁ y₂ u₁ u₂' this
  · intro hsc
    have := (sameCycle_swap_mul_other (permSum z₁ z₂) hze1'1 hze21).mp hsc
    exact permSum_not_sameCycle_lr z₁ z₂ u₁ u₂' this

/-- Close a `HasTwoEdges` map into a genus-(h+1) realizable triple by merging its TWO
    disjoint marked edges `(w₁, v₁)` and `(w₂, v₂)` with a single swap via `raise_genus_merge_yz`. -/
private lemma close_twoEdges_self_loop {d w₁ v₁ w₂ v₂ : ℕ} {a b' c' : Multiset ℕ}
    (ht : HasTwoEdges d a (w₁ ::ₘ w₂ ::ₘ b') (v₁ ::ₘ v₂ ::ₘ c') w₁ v₁ w₂ v₂) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧
      fullCycleType y = (w₁ + w₂) ::ₘ b' ∧
      fullCycleType z = (v₁ + v₂) ::ₘ c' ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, hz1, hy2, hz2, hny, hnz⟩
  obtain ⟨hxyz', htr', hfy', hfz'⟩ := raise_genus_merge_yz hxyz htr hny hnz
  rw [hfy, hy1, hy2] at hfy'
  rw [hfz, hz1, hz2] at hfz'
  have hfy'' : fullCycleType (y * swap u₁ u₂) = (w₁ + w₂) ::ₘ b' := by
    have hc : fullCycleType (y * swap u₁ u₂) + {w₁, w₂} = ((w₁ + w₂) ::ₘ b') + {w₁, w₂} := by
      rw [hfy', multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz'' : fullCycleType (swap u₁ u₂ * z) = (v₁ + v₂) ::ₘ c' := by
    have hc : fullCycleType (swap u₁ u₂ * z) + {v₁, v₂} = ((v₁ + v₂) ::ₘ c') + {v₁, v₂} := by
      rw [hfz', multiset_pair_eq_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  exact ⟨x, y * swap u₁ u₂, swap u₁ u₂ * z, hfx, hfy'', hfz'', hxyz', htr'⟩

-- ============================================================================
-- HasYEqZ Direct-Sum Monoid (Pure Multiset Addition of Genus-1 Maps!)
-- ============================================================================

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

/-- `Triangle3Tree` gluing: glues THREE `HasMultiTreeTwoEdges` trees in a 3-cycle of hubs
    into a genus-1 realizable triple on `Fin (d₁ + d₂ + d₃)`. -/
private lemma triangle3tree_glue
    {d₁ d₂ d₃ f₁ f₂ f₃ s w₁₂ v₁₂ w₁₃ v₁₃ w₂₁ v₂₁ w₂₃ v₂₃ w₃₂ v₃₂ w₃₁ v₃₁ : ℕ}
    {B₁' B₂' B₃' C₁' C₂' C₃' : Multiset ℕ}
    (hf₁ : B₁'.card + C₁'.card + 3 = f₁)
    (hf₂ : B₂'.card + C₂'.card + 3 = f₂)
    (hf₃ : B₃'.card + C₃'.card + 3 = f₃)
    (hs : (d₁ - f₁) + (d₂ - f₂) + (d₃ - f₃) = s)
    (ht₁ : HasMultiTreeTwoEdges d₁ (w₁₂ ::ₘ w₁₃ ::ₘ B₁') (v₁₂ ::ₘ v₁₃ ::ₘ C₁') w₁₂ v₁₂ w₁₃ v₁₃)
    (ht₂ : HasMultiTreeTwoEdges d₂ (w₂₁ ::ₘ w₂₃ ::ₘ B₂') (v₂₁ ::ₘ v₂₃ ::ₘ C₂') w₂₁ v₂₁ w₂₃ v₂₃)
    (ht₃ : HasMultiTreeTwoEdges d₃ (w₃₂ ::ₘ w₃₁ ::ₘ B₃') (v₃₂ ::ₘ v₃₁ ::ₘ C₃') w₃₂ v₃₂ w₃₁ v₃₁) :
    ∃ x y z : Perm (Fin (d₁ + d₂ + d₃)),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y =
        (w₁₂ + w₂₁) ::ₘ (w₂₃ + w₃₂) ::ₘ (w₃₁ + w₁₃) ::ₘ (B₁' + B₂' + B₃') ∧
      fullCycleType z =
        (v₁₂ + v₂₁) ::ₘ (v₂₃ + v₃₂) ::ₘ (v₃₁ + v₁₃) ::ₘ (C₁' + C₂' + C₃') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := hasTwoEdges_of_multiTreeTwoEdges (hasMultiTreeTwoEdges_swap_edges ht₁)
  rw [show (w₁₂ ::ₘ w₁₃ ::ₘ B₁').card + (v₁₂ ::ₘ v₁₃ ::ₘ C₁').card - 1 = f₁ by
    simp only [Multiset.card_cons]; omega,
    Multiset.cons_swap w₁₂ w₁₃, Multiset.cons_swap v₁₂ v₁₃] at h1
  have h2 := hasTwoEdges_of_multiTreeTwoEdges ht₂
  rw [show (w₂₁ ::ₘ w₂₃ ::ₘ B₂').card + (v₂₁ ::ₘ v₂₃ ::ₘ C₂').card - 1 = f₂ by
    simp only [Multiset.card_cons]; omega] at h2
  have h3 := hasTwoEdges_of_multiTreeTwoEdges ht₃
  rw [show (w₃₂ ::ₘ w₃₁ ::ₘ B₃').card + (v₃₂ ::ₘ v₃₁ ::ₘ C₃').card - 1 = f₃ by
    simp only [Multiset.card_cons]; omega] at h3
  have h12 := glue_twoEdges_twoEdges_at h1 h2
  have h123 := glue_twoEdges_twoEdges_at h12 h3
  rcases close_twoEdges_self_loop h123 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    calc (f₁ ::ₘ Multiset.replicate (d₁ - f₁) 1) + (f₂ ::ₘ Multiset.replicate (d₂ - f₂) 1) +
          (f₃ ::ₘ Multiset.replicate (d₃ - f₃) 1)
        = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ (Multiset.replicate (d₁ - f₁) 1 +
            Multiset.replicate (d₂ - f₂) 1 + Multiset.replicate (d₃ - f₃) 1) := by
          simp only [← Multiset.singleton_add]; abel
      _ = f₁ ::ₘ f₂ ::ₘ f₃ ::ₘ Multiset.replicate s 1 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_add, hs]
  · rw [hfy, add_comm w₁₃ w₃₁]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, add_comm v₁₃ v₃₁]; simp only [← Multiset.singleton_add]; abel

private lemma maxGapOk_of_le_add {G lo hi : ℕ} {L : List ℕ}
    (hlo : ∀ x ∈ L, lo ≤ x) (hhi : ∀ x ∈ L, x ≤ hi) (hG : hi ≤ lo + G) :
    maxGapOk G L := fun i h => by
  have h1 := hlo L[i] (List.getElem_mem (by omega))
  have h2 := hhi L[i + 1] (List.getElem_mem h)
  omega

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
    · have hB0 : B₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      have hC0 : C₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hB0; subst hC0
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using
        twoEdges_f3 d₁ hw₁ hv₁ le_rfl (by omega) hwv₁ (by omega) hbs hcs (by omega)
    · have hsub : HasMultiTreeEdgeAt (d₁ - 1) (w₁ ::ₘ B₁') (v₁ ::ₘ 1 ::ₘ C₁') w₁ v₁ :=
        universal_multiTree_edgeAt (d₁ - 1) (by simp only [Multiset.card_cons]; omega)
          hw₁ hv₁ hwv₁ hBp
          (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by omega) (hCp y))
          (by omega) (by simp only [Multiset.sum_cons]; omega)
          (by simp only [Multiset.card_cons]; omega) (Or.inr (Multiset.mem_cons_self 1 C₁'))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_w1_eq_one (d := d₁) (v₁ := 2) (w₂ := w₁) (v₂ := v₁)
          le_rfl hw₁ hv₁ (by omega) hsub)
      rwa [Multiset.cons_swap 1 w₁, Multiset.cons_swap 2 v₁] at hres
  · subst hv1p; subst hw1p
    by_cases h0 : B₁'.card + C₁'.card = 0
    · have hB0 : B₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      have hC0 : C₁' = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hB0; subst hC0
      simp only [Multiset.sum_zero, add_zero] at hbs hcs
      simpa [Multiset.insert_eq_cons] using
        twoEdges_f3 d₁ hw₁ hv₁ (by omega) le_rfl hwv₁ (by omega) hbs hcs (by omega)
    · have hsub : HasMultiTreeEdgeAt (d₁ - 1) (w₁ ::ₘ 1 ::ₘ B₁') (v₁ ::ₘ C₁') w₁ v₁ :=
        universal_multiTree_edgeAt (d₁ - 1) (by simp only [Multiset.card_cons]; omega)
          hw₁ hv₁ hwv₁
          (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by omega) (hBp x)) hCp
          (by simp only [Multiset.sum_cons]; omega) (by omega)
          (by simp only [Multiset.card_cons]; omega) (Or.inl (Multiset.mem_cons_self 1 B₁'))
      have hres := hasMultiTreeTwoEdges_swap_edges
        (twoEdges_of_v1_eq_one (d := d₁) (w₁ := 2) (w₂ := w₁) (v₂ := v₁)
          le_rfl hw₁ hv₁ (by omega) hsub)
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

/-- `M_8_q6 + T` driver: `x`-glues any `HasMultiTree dT B_T (v_T ::ₘ C_T')` (`fT = q - 6 ≥ 1`)
    onto `atom_M8_q6`'s `(6, 1)` corner, then edge-glues at `(2, 1) ↔ (W - 2, V - 1)`. -/

private def const1BLo (W _mB sB k : ℕ) : ℕ :=
  min k sB + W * (k - min k sB)

private def const1BHi (W mB _sB k : ℕ) : ℕ :=
  W * min k mB + (k - min k mB)

private lemma const1BLo_le_BHi {W mB sB k : ℕ} (hW1 : 1 ≤ W) (hk : k ≤ mB + sB) :
    const1BLo W mB sB k ≤ const1BHi W mB sB k := by
  simp only [const1BLo, const1BHi]
  have h1 : k - min k sB ≤ min k mB := by omega
  zify [Nat.min_le_left k sB, Nat.min_le_left k mB] at hW1 h1 ⊢
  nlinarith only [hW1, h1]

private lemma const1BLo_sB0 (W mB k : ℕ) : const1BLo W mB 0 k = W * k := by
  simp [const1BLo]

private lemma const1BHi_sB0 {W mB k : ℕ} (hk : k ≤ mB) : const1BHi W mB 0 k = W * k := by
  simp [const1BHi, Nat.min_eq_left hk]

private lemma const1_pick_a0_b0_w0 {W mB sB k d₀ : ℕ}
    (hW2 : 2 ≤ W) (hk : k ≤ mB + sB)
    (hlo : const1BLo W mB sB k + 1 ≤ d₀) (hhi : d₀ ≤ const1BHi W mB sB k + W - 1) :
    ∃ a₀ b₀ w₀ : ℕ, a₀ ≤ mB ∧ b₀ ≤ sB ∧ a₀ + b₀ = k ∧ 1 ≤ w₀ ∧ w₀ < W ∧
      a₀ * W + b₀ + w₀ = d₀ := by
  set a_min := k - min k sB
  set a_max := min k mB
  have ha_le : a_min ≤ a_max := by dsimp only [a_min, a_max]; omega
  have hbl : const1BLo W mB sB k = a_min * W + (k - a_min) := by
    simp only [const1BLo, a_min]
    have : k - (k - min k sB) = min k sB := by omega
    rw [this]; ring
  have hbh : const1BHi W mB sB k = a_max * W + (k - a_max) := by
    simp only [const1BHi, a_max]; ring
  set diff := d₀ - 1 - const1BLo W mB sB k
  set qd := diff / (W - 1)
  set rm := diff % (W - 1)
  have hW1 : 0 < W - 1 := by omega
  have hdiv : (W - 1) * qd + rm = diff := Nat.div_add_mod diff (W - 1)
  have hrm_lt : rm < W - 1 := Nat.mod_lt diff hW1
  have hdiff_hi : diff ≤ (a_max - a_min) * (W - 1) + (W - 2) := by
    have h2 := const1BLo_le_BHi (by omega : 1 ≤ W) hk
    have h1 : const1BHi W mB sB k - const1BLo W mB sB k = (a_max - a_min) * (W - 1) := by
      have hle : a_min * W + (k - a_min) ≤ a_max * W + (k - a_max) := by rw [← hbl, ← hbh]; exact h2
      rw [hbh, hbl]
      have hkm : a_max ≤ k := Nat.min_le_left k mB
      have hkn : a_min ≤ k := Nat.sub_le k _
      zify [hle, ha_le, hkm, hkn, show 1 ≤ W by omega]; ring
    dsimp only [diff]; omega
  have hqd_le : qd ≤ a_max - a_min := by
    by_contra hgt
    have hge : a_max - a_min + 1 ≤ qd := by omega
    have hmul : (W - 1) * (a_max - a_min + 1) ≤ (W - 1) * qd := Nat.mul_le_mul_left (W - 1) hge
    have hmul2 : (W - 1) * (a_max - a_min + 1) = (a_max - a_min) * (W - 1) + (W - 1) := by ring
    omega
  refine ⟨a_min + qd, k - (a_min + qd), 1 + rm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [a_min, a_max] at hqd_le ⊢; omega
  · exact le_trans (Nat.sub_le_sub_left (Nat.le_add_right a_min qd) k)
      (by dsimp only [a_min]; clear * -; omega)
  · dsimp only [a_min, a_max] at hqd_le ⊢; omega
  · omega
  · omega
  · have hkm : a_min + qd ≤ k := by dsimp only [a_min, a_max] at hqd_le ⊢; omega
    have hkn : a_min ≤ k := Nat.sub_le k _
    have h1 : (a_min + qd) * W + (k - (a_min + qd)) + (1 + rm) =
        (a_min * W + (k - a_min)) + 1 + ((W - 1) * qd + rm) := by
      zify [hkm, hkn, show 1 ≤ W by omega]; ring
    rw [h1, ← hbl, hdiv]
    dsimp only [diff]; omega

/-- Whenever `d_lo < d_hi` inside `[spLo, spHi]`, one of `d_lo` or `d_lo + 1` ALWAYS yields
    `(a₀, b₀, w₀)` with valid `v_lo..v_hi` window (`cl + v_lo ≤ d₀ ≤ ch + v_hi`). -/

private lemma c1_minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  simp only [minSum, maxSum, show L.length - (L.length - k) = k by omega]
  rw [← List.sum_append, List.take_append_drop]

private def firstGe (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, t => if t ≤ f 0 then 0 else 1 + firstGe (fun i => f (i + 1)) n t

private lemma firstGe_le (f : ℕ → ℕ) (n t : ℕ) : firstGe f n t ≤ n := by
  induction n generalizing f with
  | zero => simp [firstGe]
  | succ n ih =>
    simp only [firstGe]
    split_ifs
    · exact Nat.zero_le _
    · have := ih (fun i => f (i + 1)); omega

private lemma firstGe_le_iff {f : ℕ → ℕ} {n t k : ℕ}
    (hf : ∀ i, i < n → f i ≤ f (i + 1)) (ht : t ≤ f n) (hk : k ≤ n) :
    firstGe f n t ≤ k ↔ t ≤ f k := by
  have hmono : ∀ a b, a ≤ b → b ≤ n → f a ≤ f b := by
    intro a b hab hbn
    obtain ⟨m, rfl⟩ : ∃ m, b = a + m := ⟨b - a, by omega⟩
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact le_trans (ih (by omega) (by omega)) (hf (a + m) (by omega))
  induction n generalizing f k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [firstGe, ht]
  | succ n ih =>
    simp only [firstGe]
    split_ifs with h0
    · exact ⟨fun _ => le_trans h0 (hmono 0 k (Nat.zero_le k) hk), fun _ => Nat.zero_le k⟩
    · cases k with
      | zero => exact ⟨by omega, fun h => absurd h h0⟩
      | succ k' =>
        have h1 : 1 + firstGe (fun i => f (i + 1)) n t ≤ k' + 1 ↔
            firstGe (fun i => f (i + 1)) n t ≤ k' := by omega
        rw [h1]
        exact ih (fun i hi => hf (i + 1) (by omega)) ht (by omega)
          (fun a b hab hbn => hmono (a + 1) (b + 1) (by omega) (by omega))

private def listMinK (L : List ℕ) (t : ℕ) : ℕ :=
  firstGe (maxSum L) L.length t

private def listMaxK (L : List ℕ) (t : ℕ) : ℕ :=
  L.length - listMinK L (L.sum + 1 - t)

private lemma listMinK_le_length (L : List ℕ) (t : ℕ) : listMinK L t ≤ L.length :=
  firstGe_le (maxSum L) L.length t

private lemma listMinK_le_iff {L : List ℕ} {t k : ℕ} (ht : t ≤ L.sum) (hk : k ≤ L.length) :
    listMinK L t ≤ k ↔ t ≤ maxSum L k := by
  have hfull : maxSum L L.length = L.sum := by simp [maxSum]
  exact firstGe_le_iff (fun i _ => maxSum_mono L (Nat.le_succ i)) (hfull ▸ ht) hk

private lemma listMaxK_ge_iff {L : List ℕ} {t k : ℕ}
    (ht1 : 1 ≤ t) (hk : k ≤ L.length) :
    k ≤ listMaxK L t ↔ minSum L k + 1 ≤ t := by
  have hc := c1_minSum_add_maxSum_compl L hk
  have h1 : k ≤ listMaxK L t ↔ listMinK L (L.sum + 1 - t) ≤ L.length - k := by
    simp only [listMaxK]
    have := listMinK_le_length L (L.sum + 1 - t)
    omega
  rw [h1, listMinK_le_iff (by omega) (Nat.sub_le _ _)]
  omega

private lemma listMinK_succ_le_listMaxK_succ {L : List ℕ} {V₁ t : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hV3 : 3 ≤ V₁) (ht1 : 1 ≤ t) (ht : t < L.sum + V₁ - 1) :
    listMinK L (t + 1 - (V₁ - 1)) ≤ listMaxK L t + 1 := by
  set k := listMaxK L t
  by_cases hkf : k = L.length
  · have := listMinK_le_length L (t + 1 - (V₁ - 1)); omega
  · have hlt : k < L.length := by have : k ≤ L.length := Nat.sub_le _ _; omega
    rw [listMinK_le_iff (by omega) (by omega : k + 1 ≤ L.length)]
    have hnot : ¬ (k + 1 ≤ listMaxK L t) := by dsimp only [k]; omega
    rw [listMaxK_ge_iff ht1 (by omega)] at hnot
    have hle := minSum_le_maxSum hsort (k := k + 1) (by omega)
    omega

private lemma const1_pick_or_trapped {W V₁ mB sB k k_c d_lo d_hi d₀ : ℕ} {Lc : List ℕ}
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W + V₁)
    (hk : k ≤ mB + sB) (hcl : minSum Lc (k_c) ≤ maxSum Lc (k_c))
    (hd1 : d_lo ≤ d₀) (hd2 : d₀ ≤ d_hi)
    (hb_lo : const1BLo W mB sB k + 1 ≤ d₀) (hb_hi : d₀ ≤ const1BHi W mB sB k + W - 1)
    (hc_lo : minSum Lc k_c + 1 ≤ d₀) (hc_hi : d₀ ≤ maxSum Lc k_c + V₁ - 1) :
    (∃ d₁ a₀ b₀ w₀ : ℕ, d_lo ≤ d₁ ∧ d₁ ≤ d_hi ∧
      a₀ ≤ mB ∧ b₀ ≤ sB ∧ a₀ + b₀ = k ∧ 1 ≤ w₀ ∧ w₀ < W ∧ a₀ * W + b₀ + w₀ = d₁ ∧
      max 1 (3 - w₀) ≤ min (V₁ - 1) (V₁ + (W - w₀) - 3) ∧
      minSum Lc k_c + max 1 (3 - w₀) ≤ d₁ ∧ d₁ ≤ maxSum Lc k_c + min (V₁ - 1) (V₁ + (W - w₀) - 3)) ∨
    (d₀ = d_hi ∧ minSum Lc k_c + 1 = d₀ ∧ ∃ a₀ b₀, a₀ ≤ mB ∧ b₀ ≤ sB ∧ a₀ + b₀ = k ∧ a₀ * W + b₀ + 1 = d₀) ∨
    (d₀ = d_lo ∧ maxSum Lc k_c + V₁ - 1 = d₀ ∧ ∃ a₀ b₀, a₀ ≤ mB ∧ b₀ ≤ sB ∧ a₀ + b₀ = k ∧ a₀ * W + b₀ + (W - 1) = d₀) := by
  obtain ⟨a₀, b₀, w₀, ha₀, hb₀, hab, hw₀1, hw₀lt, hd₀_eq⟩ :=
    const1_pick_a0_b0_w0 (by omega) hk hb_lo hb_hi
  by_cases hbad1 : w₀ = 1 ∧ minSum Lc k_c + 1 = d₀
  · by_cases hlt : d₀ < d_hi
    · left
      refine ⟨d₀ + 1, a₀, b₀, 2, by omega, by omega, ha₀, hb₀, hab, by decide, by omega, by omega, ?_, ?_, ?_⟩ <;> omega
    · exact Or.inr (Or.inl ⟨by omega, hbad1.2, a₀, b₀, ha₀, hb₀, hab, by rw [← hbad1.1]; exact hd₀_eq⟩)
  · by_cases hbad2 : w₀ = W - 1 ∧ maxSum Lc k_c + V₁ - 1 = d₀
    · by_cases hgt : d_lo < d₀
      · left
        refine ⟨d₀ - 1, a₀, b₀, W - 2, by omega, by omega, ha₀, hb₀, hab, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> omega
      · exact Or.inr (Or.inr ⟨by omega, hbad2.2, a₀, b₀, ha₀, hb₀, hab, by rw [← hbad2.1]; exact hd₀_eq⟩)
    · left
      refine ⟨d₀, a₀, b₀, w₀, hd1, hd2, ha₀, hb₀, hab, hw₀1, hw₀lt, hd₀_eq, ?_, ?_, ?_⟩ <;> omega

/-! ### Three Unconditional Infinite-`d` Impossibility Lemmas for `const1` GC -/

private lemma c1_p42_maxGapOk_of_ge2_le {L : List ℕ} {V : ℕ}
    (hge2 : ∀ y ∈ L, 2 ≤ y) (hleV : ∀ y ∈ L, y ≤ V) :
    maxGapOk (V - 2) L := by
  intro i hi
  have h1 := hge2 L[i] (List.getElem_mem _)
  have h2 := hleV L[i + 1] (List.getElem_mem _)
  clear * - h1 h2; omega

/-- Discrete IVT skipping multiples of `W`, returning either a hit or an exact jump `t` (`W ∣ t`). -/

private lemma c1_gc_discrete_ivt_skip_mul_or_jump {W L R K : ℕ} (lo hi : ℕ → ℕ)
    (hW3 : 3 ≤ W) (hLR : L ≤ R) (hndL : ¬ (W ∣ L)) (hndR : ¬ (W ∣ R))
    (hlo : lo L ≤ K) (hhi : K ≤ hi R)
    (hstep1 : ∀ t, L ≤ t → t < R → ¬ (W ∣ t) → ¬ (W ∣ (t + 1)) → lo (t + 1) ≤ hi t + 1) :
    (∃ t, L ≤ t ∧ t ≤ R ∧ ¬ (W ∣ t) ∧ lo t ≤ K ∧ K ≤ hi t) ∨
    (∃ t, L < t ∧ t < R ∧ W ∣ t ∧ K < lo (t + 1) ∧ hi (t - 1) < K) := by
  suffices h : ∀ n, ∀ L', L' + n = R → L ≤ L' → ¬ (W ∣ L') → lo L' ≤ K →
      (∃ t, L' ≤ t ∧ t ≤ R ∧ ¬ (W ∣ t) ∧ lo t ≤ K ∧ K ≤ hi t) ∨
      (∃ t, L' < t ∧ t < R ∧ W ∣ t ∧ K < lo (t + 1) ∧ hi (t - 1) < K) by
    rcases h (R - L) L (Nat.add_sub_of_le hLR) le_rfl hndL hlo with
      ⟨t, h1, h2, h3, h4, h5⟩ | ⟨t, h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨t, h1, h2, h3, h4, h5⟩
    · exact Or.inr ⟨t, h1, h2, h3, h4, h5⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L' hLn hLL' hndL' hloL'
    by_cases hhit : K ≤ hi L'
    · exact Or.inl ⟨L', le_rfl, by clear * - hLn; omega, hndL', hloL', hhit⟩
    have hlt : L' < R := by
      by_contra hge
      have heq : L' = R := by clear * - hLn hge; omega
      subst heq; exact hhit hhi
    by_cases hnd1 : ¬ (W ∣ (L' + 1))
    · have hlo1 : lo (L' + 1) ≤ K := by
        have hs := hstep1 L' hLL' hlt hndL' hnd1
        clear * - hs hhit; omega
      rcases ih (n - 1) (by clear * - hLn hlt; omega) (L' + 1) (by clear * - hLn hlt; omega)
          (by clear * - hLL'; omega) hnd1 hlo1 with
        ⟨t, h1, h2, h3, h4, h5⟩ | ⟨t, h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨t, by clear * - h1; omega, h2, h3, h4, h5⟩
      · exact Or.inr ⟨t, by clear * - h1; omega, h2, h3, h4, h5⟩
    · push Not at hnd1
      have hlt2 : L' + 1 < R := by
        by_contra hge
        have heq : L' + 1 = R := by clear * - hlt hge; omega
        exact hndR (heq ▸ hnd1)
      have hnd2 : ¬ (W ∣ (L' + 2)) := by
        intro hd2
        have hsub := Nat.dvd_sub hd2 hnd1
        rw [show L' + 2 - (L' + 1) = 1 by omega] at hsub
        have := Nat.le_of_dvd (by decide) hsub
        clear * - this hW3; omega
      by_cases hlo2 : lo (L' + 2) ≤ K
      · rcases ih (n - 2) (by clear * - hLn hlt2; omega) (L' + 2) (by clear * - hLn hlt2; omega)
            (by clear * - hLL'; omega) hnd2 hlo2 with
          ⟨t, h1, h2, h3, h4, h5⟩ | ⟨t, h1, h2, h3, h4, h5⟩
        · exact Or.inl ⟨t, by clear * - h1; omega, h2, h3, h4, h5⟩
        · exact Or.inr ⟨t, by clear * - h1; omega, h2, h3, h4, h5⟩
      · exact Or.inr ⟨L' + 1, by omega, hlt2, hnd1,
          by rw [show L' + 1 + 1 = L' + 2 by omega]; clear * - hlo2; omega,
          by rw [Nat.add_sub_cancel]; clear * - hhit; omega⟩

/-- Exact single-face `sB_av = 0` picker: returns HIT `(d₁, a₀, w₀)`, `LEFT_OVER`, `RIGHT_UNDER`,
    `TRAP_L`, `TRAP_R`, or an exact JUMP `(a, k)` with `maxSum Lc k + V₁ - 1 ≤ a * W ≤ minSum Lc (k + 1) + 1`. -/

private lemma c1_p42_pick_or_jump {W V₁ mB K d_lo d_hi : ℕ} {Lc : List ℕ}
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W + V₁)
    (hsc : Lc.Pairwise (· ≤ ·)) (_hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hd1 : 1 ≤ d_lo) (hLR_gap : d_lo + 2 ≤ d_hi)
    (hdB : d_hi ≤ mB * W + W - 1) (hdC : d_hi ≤ Lc.sum + V₁ - 1) :
    let L := if W ∣ d_lo then d_lo + 1 else d_lo
    let R := if W ∣ d_hi then d_hi - 1 else d_hi
    (∃ d₁ a₀ w₀ : ℕ, d_lo ≤ d₁ ∧ d₁ ≤ d_hi ∧
      a₀ ≤ K ∧ a₀ ≤ mB ∧ K - a₀ ≤ Lc.length ∧
      1 ≤ w₀ ∧ w₀ < W ∧ a₀ * W + w₀ = d₁ ∧
      max 1 (3 - w₀) ≤ min (V₁ - 1) (V₁ + (W - w₀) - 3) ∧
      minSum Lc (K - a₀) + max 1 (3 - w₀) ≤ d₁ ∧
      d₁ ≤ maxSum Lc (K - a₀) + min (V₁ - 1) (V₁ + (W - w₀) - 3)) ∨
    (K < L / W + listMinK Lc (L - (V₁ - 1))) ∨
    (R / W + listMaxK Lc R < K) ∨
    (R % W = 1 ∧ R / W ≤ K ∧ R / W ≤ mB ∧ K - R / W ≤ Lc.length ∧ minSum Lc (K - R / W) + 1 = R) ∨
    (L % W = W - 1 ∧ L / W ≤ K ∧ L / W ≤ mB ∧ K - L / W ≤ Lc.length ∧ maxSum Lc (K - L / W) + V₁ - 1 = L) ∨
    (∃ a k, 1 ≤ a ∧ a ≤ mB ∧ k < Lc.length ∧ a + k = K ∧ L < a * W ∧ a * W < R ∧
      maxSum Lc k + V₁ - 1 ≤ a * W ∧ a * W ≤ minSum Lc (k + 1) + 1) := by
  intro L R
  have hLR : L ≤ R := by
    dsimp only [L, R]; split_ifs <;> (clear * - hLR_gap; omega)
  have hndL : ¬ (W ∣ L) := by
    dsimp only [L]; split_ifs with h
    · intro h1; have hs := Nat.dvd_sub h1 h
      rw [Nat.add_sub_cancel_left] at hs
      have := Nat.le_of_dvd (by decide) hs; clear * - this hW3; omega
    · exact h
  have hndR : ¬ (W ∣ R) := by
    dsimp only [R]; split_ifs with h
    · intro h1; have hs := Nat.dvd_sub h h1
      rw [show d_hi - (d_hi - 1) = 1 by clear * - hd1 hLR_gap; omega] at hs
      have := Nat.le_of_dvd (by decide) hs; clear * - this hW3; omega
    · exact h
  have hL_ge : d_lo ≤ L := by dsimp only [L]; split_ifs <;> omega
  have hR_le : R ≤ d_hi := by dsimp only [R]; split_ifs <;> omega
  by_cases hlo : K < L / W + listMinK Lc (L - (V₁ - 1))
  · exact Or.inr (Or.inl hlo)
  by_cases hhi : R / W + listMaxK Lc R < K
  · exact Or.inr (Or.inr (Or.inl hhi))
  let lo : ℕ → ℕ := fun t => t / W + listMinK Lc (t - (V₁ - 1))
  let hi : ℕ → ℕ := fun t => t / W + listMaxK Lc t
  have hstep1 : ∀ t, L ≤ t → t < R → ¬ (W ∣ t) → ¬ (W ∣ (t + 1)) → lo (t + 1) ≤ hi t + 1 := by
    intro t hLt htR hndt hndt1
    have hdiv : (t + 1) / W = t / W := by
      have hm : t % W ≠ W - 1 := by
        intro heq; apply hndt1
        have hdm := Nat.div_add_mod t W
        refine ⟨t / W + 1, ?_⟩; rw [Nat.mul_add, mul_one]; clear * - hdm heq hW3; omega
      have hdm := Nat.div_add_mod t W
      have hlt := Nat.mod_lt t (by clear * - hW3; omega : 0 < W)
      have h1 : (t + 1) / W = (W * (t / W) + (t % W + 1)) / W := by congr 1; clear * - hdm; omega
      rw [h1, Nat.mul_add_div (by clear * - hW3; omega),
        show (t % W + 1) / W = 0 from Nat.div_eq_of_lt (by clear * - hm hlt hW3; omega), add_zero]
    have hl := listMinK_succ_le_listMaxK_succ (t := t) hsc hV3 (by clear * - hd1 hL_ge hLt; omega)
      (by clear * - htR hR_le hdC; omega)
    dsimp only [lo, hi]; rw [hdiv]; clear * - hl; omega
  rcases c1_gc_discrete_ivt_skip_mul_or_jump lo hi hW3 hLR hndL hndR
      (le_of_not_gt hlo) (le_of_not_gt hhi) hstep1 with
    ⟨t, hLt, htR, hndt, hlot, hhit⟩ | ⟨t, hLt, htR, hdt, hlo1, hhi1⟩
  · -- Hit at `t` (`¬ W ∣ t`): run `const1_pick_or_trapped` at `sB = 0`!
    set a := t / W
    set w := t % W
    have ht_eq : a * W + w = t := by have := Nat.div_add_mod t W; rw [mul_comm] at this; clear * - this; omega
    have hw_pos : 1 ≤ w := by
      have : w ≠ 0 := fun h => hndt (Nat.dvd_of_mod_eq_zero h)
      clear * - this; omega
    have hw_lt : w < W := Nat.mod_lt t (by clear * - hW3; omega)
    have ha_le_mB : a ≤ mB := by
      have h1 : a * W + 2 ≤ mB * W + W := by clear * - ht_eq hw_pos htR hR_le hdB hW3; omega
      nlinarith only [h1, hW3]
    have ha_le_K : a ≤ K := by
      have : a ≤ lo t := Nat.le_add_right _ _
      clear * - this hlot; omega
    have hkc_le : K - a ≤ Lc.length := by
      have h1 : K - a ≤ listMaxK Lc t := by dsimp only [hi] at hhit; clear * - hhit; omega
      exact le_trans h1 (Nat.sub_le _ _)
    have hmin_le : minSum Lc (K - a) + 1 ≤ t :=
      (listMaxK_ge_iff (by clear * - hd1 hL_ge hLt; omega) hkc_le).mp (by dsimp only [hi] at hhit; clear * - hhit; omega)
    have hmax_ge : t ≤ maxSum Lc (K - a) + V₁ - 1 := by
      have h1 : t - (V₁ - 1) ≤ maxSum Lc (K - a) :=
        (listMinK_le_iff (by clear * - htR hR_le hdC; omega) hkc_le).mp (by dsimp only [lo] at hlot; clear * - hlot; omega)
      clear * - h1 hV3; omega
    rcases const1_pick_or_trapped (W := W) (V₁ := V₁) (mB := mB) (sB := 0) (k := a) (k_c := K - a)
        (d_lo := L) (d_hi := R) (d₀ := t) hW3 hV3 hWV7 (by clear * - ha_le_mB; omega)
        (minSum_le_maxSum hsc hkc_le) hLt htR
        (by rw [const1BLo_sB0, mul_comm]; clear * - ht_eq hw_pos; omega)
        (by rw [const1BHi_sB0 ha_le_mB, mul_comm]; clear * - ht_eq hw_lt hW3; omega) hmin_le hmax_ge with
      ⟨d₁, a₀, b₀, w₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ |
      ⟨rfl, hmin_eq, a₀, b₀, ha0, hb0, hab, hBeq⟩ |
      ⟨rfl, hmax_eq, a₀, b₀, ha0, hb0, hab, hBeq⟩
    · have hb0 : b₀ = 0 := by clear * - h4; omega
      subst hb0; rw [add_zero] at h5 h8
      exact Or.inl ⟨d₁, a₀, w₀, le_trans hL_ge h1, le_trans h2 hR_le, h5 ▸ ha_le_K, h3, h5 ▸ hkc_le,
        h6, h7, h8, h9, h5 ▸ h10, h5 ▸ h11⟩
    · have hb0_z : b₀ = 0 := by clear * - hb0; omega
      subst hb0_z; rw [add_zero] at hab hBeq
      have hmod : R % W = 1 := by
        rw [← hBeq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hW3; omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmod, ha_le_K, ha_le_mB, hkc_le, hmin_eq⟩)))
    · have hb0_z : b₀ = 0 := by clear * - hb0; omega
      subst hb0_z; rw [add_zero] at hab hBeq
      have hmod : L % W = W - 1 := by
        rw [← hBeq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by clear * - hW3; omega)]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hmod, ha_le_K, ha_le_mB, hkc_le, hmax_eq⟩))))
  · -- Exact JUMP at `t` (`W ∣ t`, `L < t < R`, `K < lo (t + 1)` and `hi (t - 1) < K`)!
    rcases hdt with ⟨a, rfl⟩
    have ha1 : 1 ≤ a := by
      by_contra h0; have : a = 0 := by clear * - h0; omega
      subst this; simp at hLt
    have hWa : W ≤ W * a := Nat.le_mul_of_pos_right W (by clear * - ha1; omega)
    have ha_mB : a ≤ mB := by
      have h1 : W * a < mB * W + W := by clear * - htR hR_le hdB hW3; omega
      nlinarith only [h1, hW3]
    have hdiv_p1 : (W * a + 1) / W = a := by
      rw [Nat.mul_add_div (by clear * - hW3; omega), Nat.div_eq_of_lt (by clear * - hW3; omega), add_zero]
    have hdiv_m1 : (W * a - 1) / W = a - 1 := by
      have h1 : W * a - 1 = W * (a - 1) + (W - 1) := by
        have := Nat.mul_sub_left_distrib W a 1; rw [mul_one] at this; clear * - this hWa hW3; omega
      rw [h1, Nat.mul_add_div (by clear * - hW3; omega), Nat.div_eq_of_lt (by clear * - hW3; omega), add_zero]
    dsimp only [lo, hi] at hlo1 hhi1
    rw [hdiv_p1] at hlo1; rw [hdiv_m1] at hhi1
    have hmin_le_max1 : listMinK Lc (W * a + 1 - (V₁ - 1)) ≤ listMaxK Lc (W * a - 1) + 1 := by
      set r := listMaxK Lc (W * a - 1)
      have hr_le : r ≤ Lc.length := Nat.sub_le _ _
      by_cases hr_lt : r < Lc.length
      · have hnot : ¬ (r + 1 ≤ listMaxK Lc (W * a - 1)) := by clear * -; omega
        have hgt : W * a - 1 < minSum Lc (r + 1) + 1 := by
          by_contra hle; exact hnot ((listMaxK_ge_iff (by clear * - hWa hW3; omega) (by clear * - hr_lt; omega)).mpr (by clear * - hle; omega))
        have hmax_ge : W * a + 1 - (V₁ - 1) ≤ maxSum Lc (r + 1) := by
          have h1 := minSum_le_maxSum hsc (by clear * - hr_lt; omega : r + 1 ≤ Lc.length)
          clear * - hgt h1 hV3; omega
        exact (listMinK_le_iff (by clear * - htR hR_le hdC hV3; omega) (by clear * - hr_lt; omega)).mpr hmax_ge
      · have heq : r = Lc.length := by clear * - hr_le hr_lt; omega
        rw [heq]; exact le_trans (listMinK_le_length Lc _) (Nat.le_succ _)
    have hK_eq : K = a + listMaxK Lc (W * a - 1) := by clear * - hlo1 hhi1 hmin_le_max1 ha1; omega
    set k := listMaxK Lc (W * a - 1)
    have hk_lt : k < Lc.length := by
      by_contra hge
      have heq : k = Lc.length := le_antisymm (Nat.sub_le _ _) (by clear * - hge; omega)
      have hle := listMinK_le_length Lc (W * a + 1 - (V₁ - 1))
      clear * - hlo1 hK_eq heq hle; omega
    have hmul_c : a * W = W * a := mul_comm a W
    have hmax_le : maxSum Lc k + V₁ - 1 ≤ a * W := by
      have hgt : k < listMinK Lc (W * a + 1 - (V₁ - 1)) := by clear * - hlo1 hK_eq; omega
      have hnot : ¬ (W * a + 1 - (V₁ - 1) ≤ maxSum Lc k) := fun h =>
        Nat.not_le_of_lt hgt ((listMinK_le_iff (by clear * - htR hR_le hdC hV3; omega) (le_of_lt hk_lt)).mpr h)
      clear * - hnot hV3 hmul_c; omega
    have hmin_ge : a * W ≤ minSum Lc (k + 1) + 1 := by
      have hnot : ¬ (k + 1 ≤ listMaxK Lc (W * a - 1)) := by clear * -; omega
      have hgt : ¬ (minSum Lc (k + 1) + 1 ≤ W * a - 1) := fun h =>
        hnot ((listMaxK_ge_iff (by clear * - hWa hW3; omega) (by clear * - hk_lt; omega)).mpr h)
      clear * - hgt hWa hW3 hmul_c; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, k, ha1, ha_mB, hk_lt, by clear * - hK_eq; omega,
      by rw [mul_comm]; exact hLt, by rw [mul_comm]; exact htR, hmax_le, hmin_ge⟩))))

/-! #### Section 4.2B.2: Regime `W = 3` (`5 ≤ q ≤ p, 2 ≤ sA, sB + sC = 1`) -/

private lemma exists_sorted_list (M : Multiset ℕ) :
    ∃ L : List ℕ, (L : Multiset ℕ) = M ∧ L.Pairwise (· ≤ ·) := by
  refine ⟨M.sort (· ≤ ·), Multiset.sort_eq M (· ≤ ·), Multiset.pairwise_sort M (· ≤ ·)⟩

private lemma extract_top2_ge3 {d : ℕ} {B : Multiset ℕ}
    (hB : Branch d B) (hr3 : 2 ≤ (B.filter (3 ≤ ·)).card) :
    ∃ (W₁ W₂ sB : ℕ) (Lb : List ℕ),
      3 ≤ W₂ ∧ W₂ ≤ W₁ ∧
      B = W₁ ::ₘ W₂ ::ₘ ((Lb : Multiset ℕ) + Multiset.replicate sB 1) ∧
      Lb.Pairwise (· ≤ ·) ∧
      (∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂) ∧
      B.count 1 = sB := by
  -- Split B into ≥ 2 part and 1s
  have hBpos : ∀ x ∈ B, 1 ≤ x := fun x hx => hB.1 x hx
  set B2 := B.filter (2 ≤ ·)
  set sB := B.count 1
  have hB_split : B = B2 + Multiset.replicate sB 1 := by
    ext x
    by_cases hx1 : x = 1
    · subst hx1
      simp only [Multiset.count_add, Multiset.count_filter, B2, sB,
        show ¬ (2 ≤ (1 : ℕ)) by omega, if_false, zero_add, Multiset.count_replicate_self]
    · by_cases hx0 : x = 0
      · subst hx0
        have h0 : B.count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hBpos 0 h; omega)
        simp only [Multiset.count_add, Multiset.count_filter, B2, sB,
          show ¬ (2 ≤ (0 : ℕ)) by omega, if_false, zero_add,
          Multiset.count_replicate, if_neg (by omega : (1 : ℕ) ≠ 0), h0]
      · have hx2 : 2 ≤ x := by omega
        simp only [Multiset.count_add, Multiset.count_filter, B2, sB, if_pos hx2,
          Multiset.count_replicate, if_neg (Ne.symm hx1), add_zero]
  rcases exists_sorted_list B2 with ⟨L, hL_eq, hL_sort⟩
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := by
    intro x hx
    have hx' : x ∈ B2 := by rw [← hL_eq]; exact Multiset.mem_coe.mpr hx
    exact (Multiset.mem_filter.mp hx').2
  have hL_len : 2 ≤ L.length := by
    have hsub : B.filter (3 ≤ ·) ≤ B2 := by
      rw [Multiset.le_iff_count]; intro x
      simp only [Multiset.count_filter, B2]
      split_ifs <;> omega
    have hc := Multiset.card_le_card hsub
    have hcl : L.length = B2.card := by rw [← Multiset.coe_card, hL_eq]
    omega
  -- Split L = Lb ++ [W₂, W₁]
  set n := L.length
  set W₁ := L[n - 1]'(by omega)
  set W₂ := L[n - 2]'(by omega)
  set Lb := L.take (n - 2)
  have hL_decomp : L = Lb ++ [W₂, W₁] := by
    have h1 := List.take_append_drop (n - 2) L
    have hdrop : L.drop (n - 2) = [W₂, W₁] := by
      apply List.ext_getElem
      · simp [n]; omega
      · intro i hi1 hi2
        have hi : i = 0 ∨ i = 1 := by simp at hi2; omega
        rcases hi with rfl | rfl
        · simp [W₂]
        · simp [W₁, show n - 2 + 1 = n - 1 by omega]
    rw [← hdrop]; exact h1.symm
  have hW₂_le_W₁ : W₂ ≤ W₁ :=
    List.pairwise_iff_getElem.mp hL_sort (n - 2) (n - 1) (by omega) (by omega) (by omega)
  have hLb_sort : Lb.Pairwise (· ≤ ·) := hL_sort.take
  have hLb_props : ∀ x ∈ Lb, 2 ≤ x ∧ x ≤ W₂ := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hi_len : i < n - 2 := by simp [Lb, n] at hi; omega
    have hget : Lb[i]'hi = L[i]'(by omega) := List.getElem_take
    rw [hget]
    exact ⟨hL_ge2 _ (List.getElem_mem (by omega)),
      List.pairwise_iff_getElem.mp hL_sort i (n - 2) (by omega) (by omega) (by omega)⟩
  have hW₂_ge3 : 3 ≤ W₂ := by
    by_contra hlt
    have hW₂_le2 : W₂ ≤ 2 := by omega
    -- Then at most 1 element of L (namely W₁) is ≥ 3, contradicting hr3!
    have hfilt : (B.filter (3 ≤ ·)).card ≤ 1 := by
      have heq : B.filter (3 ≤ ·) = B2.filter (3 ≤ ·) := by
        ext x; simp only [Multiset.count_filter, B2]; split_ifs <;> omega
      rw [heq, ← hL_eq, hL_decomp]
      have hLb0 : ((Lb : Multiset ℕ).filter (3 ≤ ·)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx
        have := (hLb_props x (Multiset.mem_coe.mp hx)).2; omega
      have hW₂_not : ¬ (3 ≤ W₂) := by omega
      rw [← Multiset.coe_add, Multiset.filter_add, hLb0, zero_add]
      change (({W₂, W₁} : Multiset ℕ).filter (3 ≤ ·)).card ≤ 1
      simp only [Multiset.insert_eq_cons, Multiset.filter_cons, if_neg hW₂_not, Multiset.filter_singleton]
      split_ifs <;> simp
    omega
  refine ⟨W₁, W₂, sB, Lb, hW₂_ge3, hW₂_le_W₁, ?_, hLb_sort, hLb_props, rfl⟩
  rw [hB_split, ← hL_eq, hL_decomp, ← Multiset.coe_add]
  change ((Lb : Multiset ℕ) + (W₂ ::ₘ W₁ ::ₘ 0)) + Multiset.replicate sB 1 = _
  simp only [← Multiset.singleton_add, add_zero]; abel

private lemma decomp_one_const1 {d : ℕ} {b c : Multiset ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (hr2b : 3 ≤ (b.filter (2 ≤ ·)).card) (hr3b : 2 ≤ (b.filter (3 ≤ ·)).card)
    (hr2c : 3 ≤ (c.filter (2 ≤ ·)).card) (hr3c : 2 ≤ (c.filter (3 ≤ ·)).card)
    (hnot_le3 : ¬ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)))
    (hc1b : ∃ W : ℕ, ∀ x ∈ b, x = 1 ∨ x = W)
    (hnot_c1c : ¬ (∃ V : ℕ, ∀ y ∈ c, y = 1 ∨ y = V)) :
    ∃ (W V₁ V₂ mB sB sC : ℕ) (Lc0 : List ℕ),
      3 ≤ W ∧ 3 ≤ V₂ ∧ V₂ ≤ V₁ ∧ 7 ≤ W + V₁ ∧ 1 ≤ mB ∧
      b = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate sB 1) ∧
      c = V₁ ::ₘ V₂ ::ₘ ((Lc0 : Multiset ℕ) + Multiset.replicate sC 1) ∧
      b.count 1 = sB ∧ c.count 1 = sC ∧
      Lc0.Pairwise (· ≤ ·) ∧ (∀ y ∈ Lc0, 2 ≤ y) ∧ (∀ y ∈ Lc0, y ≤ V₂) ∧
      1 ≤ Lc0.length ∧
      ¬ (∃ V, ∀ y ∈ (V₁ ::ₘ V₂ ::ₘ ((Lc0 : Multiset ℕ) + Multiset.replicate sC 1)), y = 1 ∨ y = V) ∧
      b.card = mB + sB + 2 ∧ c.card = Lc0.length + sC + 2 ∧
      mB * W + sB + 2 * W = d ∧ Lc0.sum + sC + V₁ + V₂ = d := by
  rcases extract_top2_ge3 hb hr3b with ⟨W₁, W₂, sB, Lb, hW2_3, hW21, hb_eq, _, hLb_p, hsB_eq⟩
  rcases extract_top2_ge3 hc hr3c with ⟨V₁, V₂, sC, Lc0, hV2_3, hV21, hc_eq, hsc0, hLc0_p, hsC_eq⟩
  rcases hc1b with ⟨W, hW_all⟩
  have hW1_eq : W₁ = W := by
    have hmem : W₁ ∈ b := by rw [hb_eq]; exact Multiset.mem_cons_self _ _
    rcases hW_all W₁ hmem with h | h
    · omega
    · exact h
  have hW2_eq : W₂ = W := by
    have hmem : W₂ ∈ b := by rw [hb_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    rcases hW_all W₂ hmem with h | h
    · omega
    · exact h
  have hLb_allW : ∀ x ∈ (Lb : Multiset ℕ), x = W := by
    intro x hx
    have hx2 := (hLb_p x (Multiset.mem_coe.mp hx)).1
    have hmem : x ∈ b := by
      rw [hb_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))
    rcases hW_all x hmem with h | h
    · omega
    · exact h
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length W := by
    ext x
    by_cases hxW : x = W
    · subst hxW
      rw [Multiset.count_replicate_self, Multiset.coe_count,
        List.count_eq_length.mpr (fun u hu => (hLb_allW u (Multiset.mem_coe.mpr hu)).symm)]
    · rw [Multiset.count_replicate, if_neg (Ne.symm hxW)]
      exact Multiset.count_eq_zero.mpr (fun hm => hxW (hLb_allW x hm))
  have hb_eq' : b = W ::ₘ W ::ₘ (Multiset.replicate Lb.length W + Multiset.replicate sB 1) := by
    rw [hb_eq, hW1_eq, hW2_eq, hLb_rep]
  have hmB1 : 1 ≤ Lb.length := by
    have hf : b.filter (2 ≤ ·) = W ::ₘ W ::ₘ Multiset.replicate Lb.length W := by
      rw [hb_eq', Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega),
        Multiset.filter_add,
        Multiset.filter_eq_self.mpr (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega),
        Multiset.filter_eq_nil.mpr (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega),
        add_zero]
    rw [hf, Multiset.card_cons, Multiset.card_cons, Multiset.card_replicate] at hr2b
    omega
  have hLc0_ne : 1 ≤ Lc0.length := by
    have hf : c.filter (2 ≤ ·) = V₁ ::ₘ V₂ ::ₘ (Lc0 : Multiset ℕ) := by
      rw [hc_eq, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega),
        Multiset.filter_add,
        Multiset.filter_eq_self.mpr (fun y hy => (hLc0_p y (Multiset.mem_coe.mp hy)).1),
        Multiset.filter_eq_nil.mpr (fun y hy => by rw [Multiset.eq_of_mem_replicate hy]; omega),
        add_zero]
    rw [hf, Multiset.card_cons, Multiset.card_cons, Multiset.coe_card] at hr2c
    omega
  have hWV7 : 7 ≤ W + V₁ := by
    by_contra hlt
    apply hnot_le3
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rcases hW_all x hx with rfl | rfl <;> omega
    · rw [hc_eq] at hy
      rcases Multiset.mem_cons.mp hy with rfl | hy; · omega
      rcases Multiset.mem_cons.mp hy with rfl | hy; · omega
      rcases Multiset.mem_add.mp hy with hy | hy
      · have := (hLc0_p y (Multiset.mem_coe.mp hy)).2; omega
      · rw [Multiset.eq_of_mem_replicate hy]; omega
  have hb_card : b.card = Lb.length + sB + 2 := by
    rw [hb_eq']; simp [add_assoc, add_comm, add_left_comm]
  have hc_card : c.card = Lc0.length + sC + 2 := by
    rw [hc_eq]; simp [add_assoc, add_comm, add_left_comm]
  have hbsum : Lb.length * W + sB + 2 * W = d := by
    have hs := hb.2.1; rw [hb_eq'] at hs
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    omega
  have hcsum : Lc0.sum + sC + V₁ + V₂ = d := by
    have hs := hc.2.1; rw [hc_eq] at hs
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    omega
  exact ⟨W, V₁, V₂, Lb.length, sB, sC, Lc0, by omega, hV2_3, hV21, hWV7, hmB1,
    hb_eq', hc_eq, hsB_eq, hsC_eq, hsc0, fun y hy => (hLc0_p y hy).1, fun y hy => (hLc0_p y hy).2,
    hLc0_ne, by rw [← hc_eq]; exact hnot_c1c, hb_card, hc_card, hbsum, hcsum⟩

private lemma fullCycleType_sum {d : ℕ} (p : Perm (Fin d)) : (fullCycleType p).sum = d := by
  simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  have := cycleType_sum_le p; omega

/-- One `lift_opA` step on a marked-edge multi-tree increases both marked degrees by `1`. -/
private lemma edgeAt_lift_opA {d w v : ℕ} {br cr : Multiset ℕ}
    (ht : HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v) :
    HasMultiTreeEdgeAt (d + 1) ((w + 1) ::ₘ br) ((v + 1) ::ₘ cr) (w + 1) (v + 1) := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hcard : (w ::ₘ br).card + (v ::ₘ cr).card - 1 = br.card + cr.card + 1 := by simp; omega
  have hcard' : ((w + 1) ::ₘ br).card + ((v + 1) ::ₘ cr).card - 1 = br.card + cr.card + 1 := by simp; omega
  rw [hcard] at hfx
  rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_same, _, hz_same⟩
  let t := swap u.succ (0 : Fin (d + 1))
  let x' := t * ext0 x * t
  let y' := t * ext0 y
  let z' := ext0 z * t
  have hfx_eq : fullCycleType x' = (br.card + cr.card + 1) ::ₘ Multiset.replicate (d + 1 - (br.card + cr.card + 1)) 1 := by
    change fullCycleType x' = fullCycleType x + {1} at hfx'
    rw [hfx', hfx, Multiset.cons_add]
    have hrep : Multiset.replicate (d - (br.card + cr.card + 1)) 1 + {1} =
        Multiset.replicate (d + 1 - (br.card + cr.card + 1)) 1 := by
      have hle : br.card + cr.card + 1 ≤ d := by
        have hsum_x : (fullCycleType x).sum = d := fullCycleType_sum x
        rw [hfx, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hsum_x; omega
      rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep]
  have hfy_eq : fullCycleType y' = (w + 1) ::ₘ br := by
    change fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} at hfy'
    rw [hfy, hyu] at hfy'
    have h2 : fullCycleType y' + {w} = ((w + 1) ::ₘ br) + {w} := by
      rw [hfy']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz_eq : fullCycleType z' = (v + 1) ::ₘ cr := by
    change fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} at hfz'
    rw [hfz, hzu] at hfz'
    have h2 : fullCycleType z' + {v} = ((v + 1) ::ₘ cr) + {v} := by
      rw [hfz']; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  refine ⟨x', y', z', u.succ, hxyz', htr', ?_, hfy_eq, hfz_eq,
    by rw [(hy_same u (SameCycle.refl _ _)).1, hyu],
    by rw [(hz_same u (SameCycle.refl _ _)).1, hzu]⟩
  rw [hcard']; exact hfx_eq

/-- Iterated `lift_opA` lifts `(w, v)` to `(w + t, v + t)` on `d + t` darts. -/
private lemma edgeAt_shift_iter (t : ℕ) :
    ∀ {d w v : ℕ} {br cr : Multiset ℕ},
    HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v →
    HasMultiTreeEdgeAt (d + t) ((w + t) ::ₘ br) ((v + t) ::ₘ cr) (w + t) (v + t) := by
  induction t with
  | zero => intro d w v br cr ht; simpa using ht
  | succ t ih =>
    intro d w v br cr ht
    have h1 := edgeAt_lift_opA (ih ht)
    simpa [Nat.add_assoc] using h1

private lemma hasMultiTreeEdgeAt_of_ne {d w v : ℕ} {br cr : Multiset ℕ}
    (hw1 : 1 ≤ w) (hv1 : 1 ≤ v) (hne : w ≠ v)
    (hbr_ne : br ≠ 0) (hcr_ne : cr ≠ 0)
    (hbr_pos : ∀ x ∈ br, 0 < x) (hcr_pos : ∀ y ∈ cr, 0 < y)
    (hbsum : w + br.sum = d) (hcsum : v + cr.sum = d)
    (hgcd : ((Int.natAbs ((w : ℤ) - (v : ℤ))) ::ₘ (br + cr)).gcd * (br.card + cr.card) ≤ d - min w v) :
    HasMultiTreeEdgeAt d (w ::ₘ br) (v ::ₘ cr) w v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : min w v = w := Nat.min_eq_left (le_of_lt hlt)
    have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = v - w := by omega
    rw [hmin, habs] at hgcd
    have hpos_g : 0 < ((v - w) ::ₘ (br + cr)).gcd :=
      multiset_gcd_pos Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h'
        · omega
        · rcases Multiset.mem_add.mp h' with hb | hc; exact hbr_pos x hb; exact hcr_pos x hc)
    have hle_d : br.card + cr.card + 1 ≤ d - (w - 1) := by
      have : 1 * (br.card + cr.card) ≤ ((v - w) ::ₘ (br + cr)).gcd * (br.card + cr.card) :=
        Nat.mul_le_mul_right _ hpos_g
      clear * - this hgcd hw1 hbsum; omega
    have hmt : HasMultiTree (d - w) br ((v - w) ::ₘ cr) := by
      apply universal_multiTree (br.card + cr.card + 1)
      · simp; omega
      · exact hbr_ne
      · exact Multiset.cons_ne_zero
      · exact hbr_pos
      · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy'; omega; exact hcr_pos y hy'
      · omega
      · simp only [Multiset.sum_cons]; omega
      · have hcomm : br + ((v - w) ::ₘ cr) = (v - w) ::ₘ (br + cr) := by
          simp only [← Multiset.singleton_add]; abel
        rw [hcomm]; simp only [Multiset.card_cons]; exact hgcd
    have he1 : HasMultiTreeEdgeAt (d - (w - 1)) (1 ::ₘ br) ((v - w + 1) ::ₘ cr) 1 (v - w + 1) :=
      multiTree_to_edge_1v (by omega) (by clear * - hw1 hlt hbsum; omega) hle_d
        (by simpa [show d - (w - 1) - 1 = d - w by omega, show v - w + 1 - 1 = v - w by omega] using hmt)
    have hsh := edgeAt_shift_iter (w - 1) he1
    have h1 : d - (w - 1) + (w - 1) = d := by clear * - hw1 hbsum; omega
    have h2 : 1 + (w - 1) = w := by omega
    have h3 : v - w + 1 + (w - 1) = v := by omega
    rw [h2, h3] at hsh
    exact edgeAt_cast h1 hsh
  · have hmin : min w v = v := Nat.min_eq_right (le_of_lt hgt)
    have habs : Int.natAbs ((w : ℤ) - (v : ℤ)) = w - v := by omega
    rw [hmin, habs] at hgcd
    have hpos_g : 0 < ((w - v) ::ₘ (br + cr)).gcd :=
      multiset_gcd_pos Multiset.cons_ne_zero (fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | h'
        · omega
        · rcases Multiset.mem_add.mp h' with hb | hc; exact hbr_pos x hb; exact hcr_pos x hc)
    have hle_d : cr.card + br.card + 1 ≤ d - (v - 1) := by
      have : 1 * (br.card + cr.card) ≤ ((w - v) ::ₘ (br + cr)).gcd * (br.card + cr.card) :=
        Nat.mul_le_mul_right _ hpos_g
      clear * - this hgcd hv1 hcsum; omega
    have hmt : HasMultiTree (d - v) ((w - v) ::ₘ br) cr := by
      apply universal_multiTree (br.card + cr.card + 1)
      · simp; omega
      · exact Multiset.cons_ne_zero
      · exact hcr_ne
      · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'; omega; exact hbr_pos x hx'
      · exact hcr_pos
      · simp only [Multiset.sum_cons]; omega
      · omega
      · have hcomm : ((w - v) ::ₘ br) + cr = (w - v) ::ₘ (br + cr) := by
          simp only [← Multiset.singleton_add]; abel
        rw [hcomm]; simp only [Multiset.card_cons]
        rwa [show br.card + 1 + cr.card - 1 = br.card + cr.card by omega]
    have he1 : HasMultiTreeEdgeAt (d - (v - 1)) ((w - v + 1) ::ₘ br) (1 ::ₘ cr) (w - v + 1) 1 :=
      multiTree_to_edge_w1 (by omega) (by clear * - hv1 hgt hcsum; omega)
        (by clear * - hle_d; omega)
        (by simpa [show d - (v - 1) - 1 = d - v by omega, show w - v + 1 - 1 = w - v by omega] using hmt)
    have hsh := edgeAt_shift_iter (v - 1) he1
    have h1 : d - (v - 1) + (v - 1) = d := by clear * - hv1 hcsum; omega
    have h2 : w - v + 1 + (v - 1) = w := by omega
    have h3 : 1 + (v - 1) = v := by omega
    rw [h2, h3] at hsh
    exact edgeAt_cast h1 hsh

/-- Pure star multi-tree `HasMultiTree L.sum L {L.sum}` for any nonempty multiset `L` of positives. -/
private lemma star_multiTree {L : Multiset ℕ} (hL_ne : L ≠ 0) (hL_pos : ∀ x ∈ L, 0 < x) :
    HasMultiTree L.sum L {L.sum} := by
  have hS_pos : 0 < L.sum := by
    rcases Multiset.exists_mem_of_ne_zero hL_ne with ⟨a, ha⟩
    have := Multiset.sum_erase ha; have := hL_pos a ha; omega
  apply universal_multiTree (L.card + 1)
  · simp
  · exact hL_ne
  · exact Multiset.singleton_ne_zero _
  · exact hL_pos
  · intro y hy; rw [Multiset.mem_singleton.mp hy]; exact hS_pos
  · rfl
  · simp
  · set g := (L + {L.sum}).gcd
    have hge : ∀ x ∈ L, g ≤ x := fun x hx =>
      dvd_le_of_pos (hL_pos x hx) (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx)))
    have hmul := multiset_sum_ge_mul_card (s := L) (m := g) hge
    simp only [Multiset.card_singleton, Nat.add_sub_cancel]
    rwa [mul_comm]

/-- Singleton star marked-edge multi-tree `({d}, v1 ::ₘ cr)` at marked edge `(d, v1)`. -/
private lemma singleton_star_edgeAt {d v1 : ℕ} {cr : Multiset ℕ}
    (hv1 : 1 ≤ v1) (hcr_pos : ∀ y ∈ cr, 0 < y) (hsum : v1 + cr.sum = d) :
    HasMultiTreeEdgeAt d {d} (v1 ::ₘ cr) d v1 := by
  have hL_ne : (v1 ::ₘ cr) ≠ 0 := Multiset.cons_ne_zero
  have hL_pos : ∀ y ∈ v1 ::ₘ cr, 0 < y := fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hmem
    · clear * - hv1; omega
    · exact hcr_pos y hmem
  have hmt0 : HasMultiTree (v1 ::ₘ cr).sum (v1 ::ₘ cr) {(v1 ::ₘ cr).sum} :=
    star_multiTree hL_ne hL_pos
  have hsum' : (v1 ::ₘ cr).sum = d := by rw [Multiset.sum_cons]; exact hsum
  have hmt : HasMultiTree d {d} (v1 ::ₘ cr) :=
    multiTree_symm (multiTree_cast hsum' (by simpa [hsum'] using hmt0))
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  have hv1_mem : v1 ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hv1_mem with ⟨u, hzu⟩
  have hyu : oL y u = d := oL_eq_of_fullCycleType_singleton hfy u
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩

-- Write your proof section here (keep 'end <namespace>' at the bottom).


-- Write your proof section here (keep 'end <namespace>' at the bottom).

private lemma h3_m2_x1 {x w₂ : ℕ} (hx : 1 ≤ x) (hw₂ : 1 ≤ w₂) (hd3 : 3 ≤ x + w₂) :
    HasMultiTreeEdgeAt (x + w₂) (w₂ ::ₘ {x}) ((x + w₂ - 1) ::ₘ {1}) w₂ (x + w₂ - 1) := by
  exact universal_multiTree_edgeAt (x + w₂) (w := w₂) (v := x + w₂ - 1)
    (b_rem := {x}) (c_rem := {1})
    (by simp) hw₂ (by omega) (by omega)
    (by intro t ht; simp at ht; omega) (by intro t ht; simp at ht; omega)
    (by simp; omega) (by simp; omega) (by simp; omega) (Or.inr (by simp))

private lemma h3_m2_starB {x₁ x₂ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) :
    HasMultiTreeEdgeAt (1 + x₁ + x₂) (1 ::ₘ ({x₁, x₂} : Multiset ℕ)) ((1 + x₁ + x₂) ::ₘ 0)
      1 (1 + x₁ + x₂) := by
  apply edgeAt_of_w_eq_one_no1 (by omega) (by simp)
    (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> omega)
    (by simp) (by simp; omega) (by simp)
  have hmem1 : x₁ ∈ ({x₁, x₂} : Multiset ℕ) + {1 + x₁ + x₂ - 1} := by simp
  have hmem2 : x₂ ∈ ({x₁, x₂} : Multiset ℕ) + {1 + x₁ + x₂ - 1} := by simp
  have hle1 : (({x₁, x₂} : Multiset ℕ) + {1 + x₁ + x₂ - 1}).gcd ≤ x₁ :=
    Nat.le_of_dvd (by omega) (Multiset.gcd_dvd hmem1)
  have hle2 : (({x₁, x₂} : Multiset ℕ) + {1 + x₁ + x₂ - 1}).gcd ≤ x₂ :=
    Nat.le_of_dvd (by omega) (Multiset.gcd_dvd hmem2)
  have hcard : ({x₁, x₂} : Multiset ℕ).card + (0 : Multiset ℕ).card = 2 := by simp
  have heq : ({x₁, x₂} : Multiset ℕ) + ((1 + x₁ + x₂ - 1) ::ₘ 0) =
      ({x₁, x₂} : Multiset ℕ) + {1 + x₁ + x₂ - 1} := rfl
  rw [hcard, heq]; clear * - hle1 hle2; omega

private lemma h3_m2_w1xy {x y : ℕ} (hy1 : 1 ≤ y) (hxy : y < x)
    (hgcd : 2 * Nat.gcd x y ≤ x) :
    HasMultiTreeEdgeAt (1 + x) (1 ::ₘ {x}) ((1 + x - y) ::ₘ {y}) 1 (1 + x - y) := by
  apply edgeAt_of_w_eq_one_no1 (by omega) (by simp)
    (by intro t ht; simp at ht; omega)
    (by intro t ht; simp at ht; omega)
    (by simp) (by simp; omega)
  have hmemx : x ∈ ({x} : Multiset ℕ) + ((1 + x - y - 1) ::ₘ {y}) := by simp
  have hmemy : y ∈ ({x} : Multiset ℕ) + ((1 + x - y - 1) ::ₘ {y}) := by simp
  have hdvd : (({x} : Multiset ℕ) + ((1 + x - y - 1) ::ₘ {y})).gcd ∣ Nat.gcd x y :=
    Nat.dvd_gcd (Multiset.gcd_dvd hmemx) (Multiset.gcd_dvd hmemy)
  have hle : (({x} : Multiset ℕ) + ((1 + x - y - 1) ::ₘ {y})).gcd ≤ Nat.gcd x y :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x (by omega)) hdvd
  simp only [Multiset.card_singleton]
  clear * - hle hgcd; omega

private lemma h3_m2_v1xy {x y : ℕ} (hx1 : 1 ≤ x) (hyx : x < y)
    (hgcd : 2 * Nat.gcd x y ≤ y) :
    HasMultiTreeEdgeAt (1 + y) ((1 + y - x) ::ₘ {x}) (1 ::ₘ {y}) (1 + y - x) 1 :=
  edgeAt_symm (h3_m2_w1xy hx1 hyx (by rwa [Nat.gcd_comm]))

/-- Decompose `a` under `H3` hypotheses into `p ::ₘ q ::ₘ 3 ::ₘ replicate sA 1` with `4 ≤ q ≤ p`, `7 ≤ p`. -/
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

/-- Universal `Chain2Hub` driver for `f₂ = 3` (`A = {f₀, f₁, 3, 1^{sA}}`) with `B` `const+1`
    and `C` an arbitrary sorted list `Lc` (generalizes `h1_r2_chain2hub_post_const1_no1` to `f₂ = 3`). -/
private lemma h3_c2h_f3_const1_list
    {d f₀ f₁ sA W₁ W₂ V₁ V₂ w₂ v₂ d₂ rB rC mB sB_av d₀ kb a₀ b₀ w₀ v_lo v_hi : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lc : List ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hW3 : 3 ≤ W₁) (hV3 : 3 ≤ V₁)
    (hd₂_ge3 : 3 ≤ d₂) (hd₂_le : d₂ ≤ 3 + sA)
    (hw₂_lt : w₂ < W₂) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W₂ - w₂) + (V₂ - v₂))
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = d₂) (hM₂_cs : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hcard : mB + sB_av + Lc.length + rB + rC = f₀ + f₁ - 6)
    (hbsum : mB * W₁ + sB_av + rB + W₁ + W₂ + B₂'.sum = d)
    (hcsum : Lc.sum + rC + V₁ + V₂ + C₂'.sum = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ d - d₂ - f₁)
    (hkb_le : kb ≤ f₀ - 3) (hkc_le : f₀ - 3 - kb ≤ Lc.length)
    (ha₀_le : a₀ ≤ mB) (hb₀_le : b₀ ≤ sB_av) (hab : a₀ + b₀ = kb)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W₁) (hd₀_B : a₀ * W₁ + b₀ + w₀ = d₀)
    (hv_lo_ge : max 1 (3 - w₀) ≤ v_lo) (hv_le : v_lo ≤ v_hi)
    (hv_hi_le : v_hi ≤ min (V₁ - 1) (V₁ + (W₁ - w₀) - 3))
    (hmin_le : minSum Lc (f₀ - 3 - kb) + v_lo ≤ d₀)
    (hmax_ge : d₀ ≤ maxSum Lc (f₀ - 3 - kb) + v_hi)
    (hstep_c : d₀ - v_hi ≤ minSum Lc (f₀ - 3 - kb) ∨ maxSum Lc (f₀ - 3 - kb) ≤ d₀ - v_lo ∨
      maxGapOk (v_hi - v_lo + 1) Lc)
    (hm1_ok : ∀ v₀ : ℕ, v_lo ≤ v₀ → v₀ ≤ v_hi →
      1 ≤ (sB_av - b₀) + rB + rC ∨
      ((W₁ - w₀) + 1 = V₁ - v₀ ∧ (W₁ - w₀) - 1 ≤ (d - d₀ - d₂) - f₁) ∨
      ((V₁ - v₀) + 1 = W₁ - w₀ ∧ (V₁ - v₀) - 1 ≤ (d - d₀ - d₂) - f₁) ∨
      ((W₂ - w₂) + 1 = V₂ - v₂ ∧ (W₂ - w₂) - 1 ≤ (d - d₀ - d₂) - f₁) ∨
      ((V₂ - v₂) + 1 = W₂ - w₂ ∧ (V₂ - v₂) - 1 ≤ (d - d₀ - d₂) - f₁)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (Multiset.replicate mB W₁ + Multiset.replicate (sB_av + rB) 1 + B₂') ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1 + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set kc := f₀ - 3 - kb
  have hAB : d₀ - v_hi ≤ d₀ - v_lo := Nat.sub_le_sub_left hv_le d₀
  have hmin_ivt : minSum Lc kc ≤ d₀ - v_lo := by clear * - hmin_le; omega
  have hmax_ivt : d₀ - v_hi ≤ maxSum Lc kc := by clear * - hmax_ge; omega
  have hgap_ivt : ∃ G, maxGapOk G Lc ∧ (d₀ - v_hi ≤ minSum Lc kc ∨ maxSum Lc kc ≤ d₀ - v_lo ∨
      G ≤ (d₀ - v_lo) - (d₀ - v_hi) + 1) := by
    rcases hstep_c with h1 | h2 | h3
    · refine ⟨d, ?_, Or.inl h1⟩
      have hmax : ∀ y ∈ Lc, y ≤ d := fun y hy => by
        have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hy)
        simp only [Multiset.sum_coe] at this; clear * - this hcsum; omega
      exact maxGapOk_of_le_add (lo := 0) (hi := d) (fun y _ => Nat.zero_le y) hmax (by omega)
    · refine ⟨d, ?_, Or.inr (Or.inl h2)⟩
      have hmax : ∀ y ∈ Lc, y ≤ d := fun y hy => by
        have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hy)
        simp only [Multiset.sum_coe] at this; clear * - this hcsum; omega
      exact maxGapOk_of_le_add (lo := 0) (hi := d) (fun y _ => Nat.zero_le y) hmax (by omega)
    · refine ⟨v_hi - v_lo + 1, h3, ?_⟩
      by_cases hsm : d₀ ≤ v_hi
      · left; rw [show d₀ - v_hi = 0 by clear * - hsm; omega]; exact Nat.zero_le _
      · right; right; clear * - hsm hv_le; omega
  rcases hgap_ivt with ⟨G, hgc, hstep_G⟩
  rcases discrete_ivt_sorted hsc hgc hkc_le hAB hmin_ivt hmax_ivt hstep_G with
    ⟨c0, c1, hLc_sp, hc0_card, hc0_lo, hc0_hi⟩
  set v₀ := d₀ - c0.sum
  have hv₀_lo : v_lo ≤ v₀ := by clear * - hc0_hi hmin_le hv_le; omega
  have hv₀_hi : v₀ ≤ v_hi := by clear * - hc0_lo hmax_ge hv_le; omega
  have hv₀1 : 1 ≤ v₀ := le_trans (le_trans (Nat.le_max_left _ _) hv_lo_ge) hv₀_lo
  have hv₀_lt : v₀ < V₁ := by
    have : v₀ ≤ V₁ - 1 := le_trans hv₀_hi (le_trans hv_hi_le (Nat.min_le_left _ _))
    clear * - this hV3; omega
  have hwv₀ : 3 ≤ w₀ + v₀ := by
    have : 3 - w₀ ≤ v₀ := le_trans (le_trans (Nat.le_max_right _ _) hv_lo_ge) hv₀_lo
    clear * - this; omega
  have hwv₁ : 3 ≤ (W₁ - w₀) + (V₁ - v₀) := by
    have : v₀ ≤ V₁ + (W₁ - w₀) - 3 := le_trans hv₀_hi (le_trans hv_hi_le (Nat.min_le_right _ _))
    clear * - this hw₀_lt hv₀_lt hW3 hV3; omega
  have hc0_sum : v₀ + c0.sum = d₀ := by clear * - hc0_hi hmin_le; omega
  set d₁ := d - d₀ - d₂
  have hd_sum : d₀ + d₁ + d₂ = d := by clear * - hd₀_lo hd₀_hi hf₀3 hf₁3; omega
  set B₀' := Multiset.replicate a₀ W₁ + Multiset.replicate b₀ 1
  set B₁' := Multiset.replicate (mB - a₀) W₁ + Multiset.replicate (sB_av - b₀ + rB) 1
  set C₁' := c1 + Multiset.replicate rC 1
  have hB₀'_pos : ∀ x ∈ B₀', 1 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega
    · rw [Multiset.eq_of_mem_replicate h]
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega)
  have hc0_pos : ∀ y ∈ c0, 1 ≤ y := fun y hy =>
    hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inl hy)))
  have hc1_mem : ∀ y ∈ c1, y ∈ Lc := fun y hy =>
    Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inr hy))
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact hc1 y (hc1_mem y h)
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hLc_sum : c0.sum + c1.sum = Lc.sum := by
    have := congrArg Multiset.sum hLc_sp; simpa [Multiset.sum_add] using this.symm
  have hLc_card : c0.card + c1.card = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simpa [Multiset.card_add] using this.symm
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ B₀') (v₀ ::ₘ c0) w₀ v₀ :=
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hf₀3; omega) hd₀_lo hw₀1 hv₀1 hwv₀
      hB₀'_pos hc0_pos
      (by simp only [B₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hd₀_B; omega)
      hc0_sum
      (by simp only [B₀', Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
          clear * - hab hc0_card hkb_le hf₀3; omega)
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]
    clear * - hcard ha₀_le hb₀_le hab hLc_card hc0_card hkb_le hf₀3 hf₁3; omega
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W₁ - w₀) ::ₘ (W₂ - w₂) ::ₘ B₁')
      ((V₁ - v₀) ::ₘ (V₂ - v₂) ::ₘ C₁') (W₁ - w₀) (V₁ - v₀) (W₂ - w₂) (V₂ - v₂) :=
    h1_build_M1_twoEdges_full (by clear * - hw₀_lt; omega) (by clear * - hv₀_lt; omega)
      (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega) hwv₁ hwv₁'
      hB₁'_pos hC₁'_pos
      (by simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hmul : a₀ * W₁ + (mB - a₀) * W₁ = mB * W₁ := by
            rw [← add_mul, show a₀ + (mB - a₀) = mB by clear * - ha₀_le; omega]
          clear * - hmul hbsum hd_sum hd₀_B hM₂_bs hb₀_le hw₀_lt hw₂_lt; omega)
      (by simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hLc_sum hcsum hd_sum hc0_sum hM₂_cs hv₀_lt hv₂_lt; omega)
      (by clear * - hcard₁ hd₀_lo hd₀_hi hf₀3 hd_sum; omega)
      (by rw [hcard₁]
          rcases hm1_ok v₀ hv₀_lo hv₀_hi with hr1 | h1 | h2 | h3 | h4
          · left
            by_cases h1 : 1 ≤ sB_av - b₀ + rB
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 h1; omega, rfl⟩))
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 3) (s := sA)
    hcard₁ (by clear * - hM₂_card; omega)
    (by clear * - hd_eq hd_sum hd₂_ge3 hd₂_le hd₀_lo hd₀_hi hf₁3; omega)
    ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + (W₁ - w₀) = W₁ by clear * - hw₀_lt; omega,
      show W₂ - w₂ + w₂ = W₂ by clear * - hw₂_lt; omega]
    congr 1; congr 1
    have hrW : Multiset.replicate a₀ W₁ + Multiset.replicate (mB - a₀) W₁ = Multiset.replicate mB W₁ := by
      rw [← Multiset.replicate_add, show a₀ + (mB - a₀) = mB by clear * - ha₀_le; omega]
    have hr1 : Multiset.replicate b₀ 1 + Multiset.replicate (sB_av - b₀ + rB) 1 =
        Multiset.replicate (sB_av + rB) 1 := by
      rw [← Multiset.replicate_add, show b₀ + (sB_av - b₀ + rB) = sB_av + rB by clear * - hb₀_le; omega]
    simp only [B₀', B₁']; rw [← hrW, ← hr1]; ac_rfl
  · rw [hfz, show v₀ + (V₁ - v₀) = V₁ by clear * - hv₀_lt; omega,
      show V₂ - v₂ + v₂ = V₂ by clear * - hv₂_lt; omega]
    congr 1; congr 1
    simp only [C₁']; rw [hLc_sp]; ac_rfl

/-- Proper-order GCD half-bound: for any `1 ≤ y < x`, `2 * Nat.gcd x y ≤ x`. -/
private lemma h3_gcd_le_half_of_lt {x y : ℕ} (hy1 : 1 ≤ y) (hxy : y < x) :
    2 * Nat.gcd x y ≤ x := by
  have hdvd : Nat.gcd x y ∣ x := Nat.gcd_dvd_left x y
  have hle_y : Nat.gcd x y ≤ y := Nat.le_of_dvd (by clear * - hy1; omega) (Nat.gcd_dvd_right x y)
  rcases hdvd with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by clear * - hlt; omega
    rcases hk01 with rfl | rfl
    · simp at hk; clear * - hk hxy hy1; omega
    · simp at hk; clear * - hk hle_y hxy; omega
  have := Nat.mul_le_mul_left (Nat.gcd x y) hk2
  rw [mul_comm] at this
  clear * - this hk; omega

/-- Extract the minimum element `y₀` from a nonempty sorted list `Lc0` (which satisfies `y₀ < V₁`
    under the non-const+1 hypothesis of `decomp_one_const1`). -/
private lemma h3_3B_head_lt_V1 {V₁ V₂ sC : ℕ} {Lc0 : List ℕ}
    (hV21 : V₂ ≤ V₁) (hs0 : Lc0.Pairwise (· ≤ ·))
    (hge2 : ∀ y ∈ Lc0, 2 ≤ y) (hle2 : ∀ y ∈ Lc0, y ≤ V₂) (hlen : 1 ≤ Lc0.length)
    (hnot_c1 : ¬ (∃ V, ∀ y ∈ (V₁ ::ₘ V₂ ::ₘ ((Lc0 : Multiset ℕ) + Multiset.replicate sC 1)), y = 1 ∨ y = V)) :
    ∃ y₀ : ℕ, ∃ Lmid : List ℕ, Lc0 = y₀ :: Lmid ∧ 2 ≤ y₀ ∧ y₀ < V₁ ∧
      Lmid.Pairwise (· ≤ ·) ∧ (∀ y ∈ Lmid, y₀ ≤ y ∧ y ≤ V₂) := by
  cases Lc0 with
  | nil => simp at hlen
  | cons y₀ Lmid =>
    have hy₀2 : 2 ≤ y₀ := hge2 y₀ (List.mem_cons_self ..)
    have hpair := List.pairwise_cons.mp hs0
    have hy₀_lt : y₀ < V₁ := by
      by_contra hge
      have hy₀_eq : y₀ = V₁ := by
        have := hle2 y₀ (List.mem_cons_self ..)
        clear * - hge this hV21; omega
      apply hnot_c1; refine ⟨V₁, fun y hy => ?_⟩
      rcases Multiset.mem_cons.mp hy with rfl | hy1
      · exact Or.inr rfl
      · rcases Multiset.mem_cons.mp hy1 with rfl | hy2
        · right; have := hle2 y₀ (List.mem_cons_self ..); clear * - this hy₀_eq hV21; omega
        · rcases Multiset.mem_add.mp hy2 with hyL | hy1s
          · right
            have hym := Multiset.mem_coe.mp hyL
            rcases List.mem_cons.mp hym with rfl | hy_mid
            · exact hy₀_eq
            · have hlo := hpair.1 y hy_mid
              have hhi := hle2 y (List.mem_cons_of_mem _ hy_mid)
              clear * - hlo hhi hy₀_eq hV21; omega
          · exact Or.inl (Multiset.eq_of_mem_replicate hy1s)
    exact ⟨y₀, Lmid, rfl, hy₀2, hy₀_lt, hpair.2,
      fun y hy => ⟨hpair.1 y hy, hle2 y (List.mem_cons_of_mem _ hy)⟩⟩

/-- Prefix average bound for sorted lists: `L.length * minSum L k ≤ k * L.sum`. -/
private lemma h3_3B_minSum_mul_len_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k ≤ L.length) :
    L.length * minSum L k ≤ k * L.sum := by
  by_cases hk0 : k = 0
  · subst hk0; simp [minSum]
  by_cases hkeq : k = L.length
  · subst hkeq; simp [minSum]
  have hlt : k < L.length := by clear * - hk hkeq; omega
  have hsp : (L.take k).sum + (L.drop k).sum = L.sum := by
    rw [← List.sum_append, List.take_append_drop]
  set x := L[k]'hlt
  have htake_le : (L.take k).sum ≤ k * x := by
    have hall : ∀ y ∈ L.take k, y ≤ x := by
      intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      have hik : i < k := by rw [List.length_take] at hi; clear * - hi; omega
      rw [List.getElem_take]
      exact List.pairwise_iff_getElem.mp hsort i k (by clear * - hik hlt; omega) hlt hik
    have h1 := List.sum_le_card_nsmul (L.take k) x hall
    rw [List.length_take, Nat.min_eq_left hk, smul_eq_mul] at h1
    exact h1
  have hdrop_ge : (L.length - k) * x ≤ (L.drop k).sum := by
    have hall : ∀ y ∈ L.drop k, x ≤ y := by
      intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      rw [List.getElem_drop]
      by_cases hi0 : i = 0
      · subst hi0; simp [x]
      · exact List.pairwise_iff_getElem.mp hsort k (k + i) hlt
          (by rw [List.length_drop] at hi; clear * - hi; omega) (by clear * - hi0; omega)
    have h1 := List.card_nsmul_le_sum (L.drop k) x hall
    rw [List.length_drop, smul_eq_mul] at h1
    exact h1
  have hcross : (L.length - k) * (L.take k).sum ≤ k * (L.drop k).sum := by
    calc (L.length - k) * (L.take k).sum
        ≤ (L.length - k) * (k * x) := Nat.mul_le_mul_left _ htake_le
      _ = k * ((L.length - k) * x) := by ring
      _ ≤ k * (L.drop k).sum := Nat.mul_le_mul_left _ hdrop_ge
  have hlhs : L.length * (L.take k).sum = k * (L.take k).sum + (L.length - k) * (L.take k).sum := by
    rw [← add_mul, Nat.add_sub_of_le hk]
  have hrhs : k * L.sum = k * (L.take k).sum + k * (L.drop k).sum := by
    rw [← mul_add, hsp]
  change L.length * (L.take k).sum ≤ k * L.sum
  clear * - hlhs hrhs hcross; omega

/-- Universal `Tri3` driver (`triangle3tree_glue` + `twoEdges_f3` + `h1_build_M1_twoEdges_full`
    + `discrete_ivt_sorted`) for `A = {f₁, f₂, 3, 1^{sA}}`, `B = W^3 + replicate mB W + replicate sB 1`,
    and `C = {V₁, V₂, V₃} + Lc + replicate (rC1 + rC2) 1`, supporting arbitrary `d₃ = 3 + s₃`. -/
private lemma h3_3B_tri3_driver
    {d f₁ f₂ sA s₃ W V₁ V₂ V₃ u₁ u₂ z₁ z₂ mB sB_av rB1 rB2 rC1 rC2 d₁ a₁ b₁ w₁₂ v_lo v_hi : ℕ}
    {Lc : List ℕ}
    (hf₁3 : 3 ≤ f₁) (hf₂3 : 3 ≤ f₂) (hs₃_le : s₃ ≤ sA)
    (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hW3 : 3 ≤ W) (hV₁3 : 3 ≤ V₁)
    (hu₁1 : 1 ≤ u₁) (hu₂1 : 1 ≤ u₂) (hz₁1 : 1 ≤ z₁) (hz₂1 : 1 ≤ z₂)
    (hu_sum : u₁ + u₂ = 3 + s₃) (hz_sum : z₁ + z₂ = 3 + s₃) (huz_ne : u₁ ≠ z₁)
    (huz₁ : 3 ≤ u₁ + z₁) (huz₂ : 3 ≤ u₂ + z₂)
    (hu₁_lt : u₁ < W) (hu₂_lt : u₂ < W) (hz₁_lt : z₁ < V₂) (hz₂_lt : z₂ < V₃)
    (hwv_13 : 3 ≤ (W - u₁) + (V₂ - z₁)) (hwv_23 : 3 ≤ (W - u₂) + (V₃ - z₂))
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hcard : mB + sB_av + Lc.length + rB1 + rB2 + rC1 + rC2 = f₁ + f₂ - 6)
    (hbsum : mB * W + sB_av + rB1 + rB2 + 3 * W = d)
    (hcsum : Lc.sum + rC1 + rC2 + V₁ + V₂ + V₃ = d)
    (hd₁_lo : f₁ ≤ d₁) (hd₁_hi : d₁ ≤ f₁ + (sA - s₃))
    (ha₁_le : a₁ ≤ mB) (hb₁_le : b₁ ≤ sB_av)
    (hk1_le : a₁ + b₁ + rB1 + rC1 ≤ f₁ - 3)
    (hkc_le : f₁ - 3 - (a₁ + b₁ + rB1 + rC1) ≤ Lc.length)
    (hw₁₂_1 : 1 ≤ w₁₂) (hw₁₂_lt : w₁₂ < W)
    (hB₁_eq : (W - u₁) + w₁₂ + a₁ * W + b₁ + rB1 = d₁)
    (hv_lo_ge : max 1 (3 - w₁₂) ≤ v_lo) (hv_le : v_lo ≤ v_hi)
    (hv_hi_le : v_hi ≤ min (V₁ - 1) (V₁ + (W - w₁₂) - 3))
    (hmin_le : minSum Lc (f₁ - 3 - (a₁ + b₁ + rB1 + rC1)) + (V₂ - z₁) + rC1 + v_lo ≤ d₁)
    (hmax_ge : d₁ ≤ maxSum Lc (f₁ - 3 - (a₁ + b₁ + rB1 + rC1)) + (V₂ - z₁) + rC1 + v_hi)
    (hstep_c : d₁ - (V₂ - z₁) - rC1 - v_hi ≤ minSum Lc (f₁ - 3 - (a₁ + b₁ + rB1 + rC1)) ∨
      maxSum Lc (f₁ - 3 - (a₁ + b₁ + rB1 + rC1)) ≤ d₁ - (V₂ - z₁) - rC1 - v_lo ∨
      maxGapOk (v_hi - v_lo + 1) Lc)
    (hm1_ok : ∀ v₁₂ : ℕ, v_lo ≤ v₁₂ → v₁₂ ≤ v_hi →
      1 ≤ b₁ + rB1 + rC1 ∨
      ((W - u₁) + 1 = V₂ - z₁ ∧ (W - u₁) - 1 ≤ d₁ - f₁) ∨
      ((V₂ - z₁) + 1 = W - u₁ ∧ (V₂ - z₁) - 1 ≤ d₁ - f₁) ∨
      (w₁₂ + 1 = v₁₂ ∧ w₁₂ - 1 ≤ d₁ - f₁) ∨
      (v₁₂ + 1 = w₁₂ ∧ v₁₂ - 1 ≤ d₁ - f₁))
    (hm2_ok : ∀ v₁₂ : ℕ, v_lo ≤ v₁₂ → v₁₂ ≤ v_hi →
      1 ≤ (sB_av - b₁) + rB2 + rC2 ∨
      ((W - u₂) + 1 = V₃ - z₂ ∧ (W - u₂) - 1 ≤ (d - d₁ - (3 + s₃)) - f₂) ∨
      ((V₃ - z₂) + 1 = W - u₂ ∧ (V₃ - z₂) - 1 ≤ (d - d₁ - (3 + s₃)) - f₂) ∨
      ((W - w₁₂) + 1 = V₁ - v₁₂ ∧ (W - w₁₂) - 1 ≤ (d - d₁ - (3 + s₃)) - f₂) ∨
      ((V₁ - v₁₂) + 1 = W - w₁₂ ∧ (V₁ - v₁₂) - 1 ≤ (d - d₁ - (3 + s₃)) - f₂)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate (sB_av + rB1 + rB2) 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ V₃ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate (rC1 + rC2) 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set kc := f₁ - 3 - (a₁ + b₁ + rB1 + rC1)
  set ct := d₁ - (V₂ - z₁) - rC1
  have hct_eq : ct + (V₂ - z₁) + rC1 = d₁ := by clear * - hmin_le; omega
  have hAB : ct - v_hi ≤ ct - v_lo := Nat.sub_le_sub_left hv_le ct
  have hmin_ivt : minSum Lc kc ≤ ct - v_lo := by clear * - hmin_le hct_eq; omega
  have hmax_ivt : ct - v_hi ≤ maxSum Lc kc := by clear * - hmax_ge hct_eq; omega
  have hgap_ivt : ∃ G, maxGapOk G Lc ∧ (ct - v_hi ≤ minSum Lc kc ∨ maxSum Lc kc ≤ ct - v_lo ∨
      G ≤ (ct - v_lo) - (ct - v_hi) + 1) := by
    rcases hstep_c with h1 | h2 | h3
    · refine ⟨d, ?_, Or.inl h1⟩
      have hmax : ∀ y ∈ Lc, y ≤ d := fun y hy => by
        have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hy)
        simp only [Multiset.sum_coe] at this; clear * - this hcsum; omega
      exact maxGapOk_of_le_add (lo := 0) (hi := d) (fun y _ => Nat.zero_le y) hmax (by omega)
    · refine ⟨d, ?_, Or.inr (Or.inl h2)⟩
      have hmax : ∀ y ∈ Lc, y ≤ d := fun y hy => by
        have := Multiset.le_sum_of_mem (Multiset.mem_coe.mpr hy)
        simp only [Multiset.sum_coe] at this; clear * - this hcsum; omega
      exact maxGapOk_of_le_add (lo := 0) (hi := d) (fun y _ => Nat.zero_le y) hmax (by omega)
    · refine ⟨v_hi - v_lo + 1, h3, ?_⟩
      by_cases hsm : ct ≤ v_hi
      · left; rw [show ct - v_hi = 0 by clear * - hsm; omega]; exact Nat.zero_le _
      · right; right; clear * - hsm hv_le; omega
  rcases hgap_ivt with ⟨G, hgc, hstep_G⟩
  rcases discrete_ivt_sorted hsc hgc hkc_le hAB hmin_ivt hmax_ivt hstep_G with
    ⟨c1, c2, hLc_sp, hc1_card, hc1_lo, hc1_hi⟩
  set v₁₂ := ct - c1.sum
  have hv₁₂_lo : v_lo ≤ v₁₂ := by clear * - hc1_hi hmin_le hct_eq hv_le; omega
  have hv₁₂_hi : v₁₂ ≤ v_hi := by clear * - hc1_lo hmax_ge hct_eq hv_le; omega
  have hv₁₂_1 : 1 ≤ v₁₂ := le_trans (le_trans (Nat.le_max_left _ _) hv_lo_ge) hv₁₂_lo
  have hv₁₂_lt : v₁₂ < V₁ := by
    have : v₁₂ ≤ V₁ - 1 := le_trans hv₁₂_hi (le_trans hv_hi_le (Nat.min_le_left _ _))
    clear * - this hV₁3; omega
  have hwv₁₂ : 3 ≤ w₁₂ + v₁₂ := by
    have : 3 - w₁₂ ≤ v₁₂ := le_trans (le_trans (Nat.le_max_right _ _) hv_lo_ge) hv₁₂_lo
    clear * - this; omega
  have hwv₂₁ : 3 ≤ (W - w₁₂) + (V₁ - v₁₂) := by
    have : v₁₂ ≤ V₁ + (W - w₁₂) - 3 := le_trans hv₁₂_hi (le_trans hv_hi_le (Nat.min_le_right _ _))
    clear * - this hw₁₂_lt hv₁₂_lt hW3 hV₁3; omega
  have hc1_sum : v₁₂ + c1.sum = ct := by clear * - hc1_hi hmin_le hct_eq; omega
  have hLc_sum : c1.sum + c2.sum = Lc.sum := by
    have := congrArg Multiset.sum hLc_sp; simpa [Multiset.sum_add] using this.symm
  have hLc_card : c1.card + c2.card = Lc.length := by
    have := congrArg Multiset.card hLc_sp; simpa [Multiset.card_add] using this.symm
  set d₃ := 3 + s₃
  set d₂ := d - d₁ - d₃
  have hd_sum : d₁ + d₂ + d₃ = d := by clear * - hd_eq hs₃_le hd₁_hi hf₂3; omega
  set B₁' := Multiset.replicate a₁ W + Multiset.replicate (b₁ + rB1) 1
  set B₂' := Multiset.replicate (mB - a₁) W + Multiset.replicate (sB_av - b₁ + rB2) 1
  set C₁' := c1 + Multiset.replicate rC1 1
  set C₂' := c2 + Multiset.replicate rC2 1
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega)
  have hB₂'_pos : ∀ x ∈ B₂', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega)
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inl h))))
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hC₂'_pos : ∀ y ∈ C₂', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hc1 y (Multiset.mem_coe.mp (by rw [hLc_sp]; exact Multiset.mem_add.mpr (Or.inr h))))
    · rw [Multiset.eq_of_mem_replicate h]; exact Nat.one_pos
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]
    clear * - hc1_card hk1_le hf₁3; omega
  have hcard₂ : B₂'.card + C₂'.card + 3 = f₂ := by
    simp only [B₂', C₂', Multiset.card_add, Multiset.card_replicate]
    clear * - hcard ha₁_le hb₁_le hLc_card hc1_card hk1_le hf₁3 hf₂3; omega
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁₂ ::ₘ (W - u₁) ::ₘ B₁') (v₁₂ ::ₘ (V₂ - z₁) ::ₘ C₁')
      w₁₂ v₁₂ (W - u₁) (V₂ - z₁) :=
    h1_build_M1_twoEdges_full hw₁₂_1 hv₁₂_1 (by clear * - hu₁_lt; omega) (by clear * - hz₁_lt; omega)
      hwv₁₂ hwv_13 hB₁'_pos hC₁'_pos
      (by simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hB₁_eq; omega)
      (by simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hc1_sum hct_eq; omega)
      (by clear * - hcard₁ hd₁_lo; omega)
      (by rw [hcard₁]
          rcases hm1_ok v₁₂ hv₁₂_lo hv₁₂_hi with h1 | h2 | h3 | h4 | h5
          · left
            by_cases hb : 1 ≤ b₁ + rB1
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hb; omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1 hb; omega, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
          · exact Or.inr (Or.inl h4)
          · exact Or.inr (Or.inr (Or.inl h5)))
  have ht₂ : HasMultiTreeTwoEdges d₂ ((W - w₁₂) ::ₘ (W - u₂) ::ₘ B₂') ((V₁ - v₁₂) ::ₘ (V₃ - z₂) ::ₘ C₂')
      (W - w₁₂) (V₁ - v₁₂) (W - u₂) (V₃ - z₂) :=
    h1_build_M1_twoEdges_full (by clear * - hw₁₂_lt; omega) (by clear * - hv₁₂_lt; omega)
      (by clear * - hu₂_lt; omega) (by clear * - hz₂_lt; omega) hwv₂₁ hwv_23 hB₂'_pos hC₂'_pos
      (by simp only [B₂', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hmul : a₁ * W + (mB - a₁) * W = mB * W := by
            rw [← add_mul, show a₁ + (mB - a₁) = mB by clear * - ha₁_le; omega]
          clear * - hmul hbsum hB₁_eq hd_sum hu_sum hu₁_lt hu₂_lt hw₁₂_lt hb₁_le; omega)
      (by simp only [C₂', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hLc_sum hcsum hc1_sum hct_eq hd_sum hz_sum hz₁_lt hz₂_lt hv₁₂_lt; omega)
      (by clear * - hcard₂ hd_eq hs₃_le hd₁_hi hd_sum; omega)
      (by rw [hcard₂]
          rcases hm2_ok v₁₂ hv₁₂_lo hv₁₂_hi with h1 | h2 | h3 | h4 | h5
          · left
            by_cases hb : 1 ≤ sB_av - b₁ + rB2
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hb; omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1 hb; omega, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
          · exact Or.inr (Or.inl h4)
          · exact Or.inr (Or.inr (Or.inl h5)))
  have ht₃ : HasMultiTreeTwoEdges d₃ (u₂ ::ₘ u₁ ::ₘ 0) (z₂ ::ₘ z₁ ::ₘ 0) u₂ z₂ u₁ z₁ :=
    twoEdges_f3 d₃ hu₂1 hz₂1 hu₁1 hz₁1 huz₂ huz₁ (by clear * - hu_sum; omega) (by clear * - hz_sum; omega)
      (fun heq => huz_ne (by clear * - heq hu_sum hz_sum; omega))
  have hgl := triangle3tree_glue (f₁ := f₁) (f₂ := f₂) (f₃ := 3) (s := sA)
    hcard₁ hcard₂ (by simp)
    (by clear * - hd_eq hd_sum hd₁_lo hd₁_hi hs₃_le hf₂3; omega) ht₁ ht₂ ht₃
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₁₂ + (W - w₁₂) = W by clear * - hw₁₂_lt; omega,
      show W - u₂ + u₂ = W by clear * - hu₂_lt; omega,
      show u₁ + (W - u₁) = W by clear * - hu₁_lt; omega, add_zero]
    congr 1; congr 1; congr 1
    have hrW : Multiset.replicate a₁ W + Multiset.replicate (mB - a₁) W = Multiset.replicate mB W := by
      rw [← Multiset.replicate_add, show a₁ + (mB - a₁) = mB by clear * - ha₁_le; omega]
    have hr1 : Multiset.replicate (b₁ + rB1) 1 + Multiset.replicate (sB_av - b₁ + rB2) 1 =
        Multiset.replicate (sB_av + rB1 + rB2) 1 := by
      rw [← Multiset.replicate_add, show b₁ + rB1 + (sB_av - b₁ + rB2) = sB_av + rB1 + rB2 by clear * - hb₁_le; omega]
    simp only [B₁', B₂']; rw [← hrW, ← hr1]; ac_rfl
  · rw [hfz, show v₁₂ + (V₁ - v₁₂) = V₁ by clear * - hv₁₂_lt; omega,
      show V₃ - z₂ + z₂ = V₃ by clear * - hz₂_lt; omega,
      show z₁ + (V₂ - z₁) = V₂ by clear * - hz₁_lt; omega, add_zero]
    have hsw : V₁ ::ₘ V₃ ::ₘ V₂ ::ₘ (C₁' + C₂') = V₁ ::ₘ V₂ ::ₘ V₃ ::ₘ (C₁' + C₂') := by
      congr 1; exact Multiset.cons_swap V₃ V₂ _
    rw [hsw]; congr 1; congr 1; congr 1
    have hr1 : Multiset.replicate rC1 1 + Multiset.replicate rC2 1 = Multiset.replicate (rC1 + rC2) 1 := by
      rw [← Multiset.replicate_add]
    simp only [C₁', C₂']; rw [← hr1, hLc_sp]; ac_rfl

/-- One-point `sB = 0` `Chain2Hub` realizability wrapper (usable for any peel `M₂`). -/
private lemma h3_3B_sB0_c2h_point
    {d f₀ f₁ sA W V₁ V₂ w₂ v₂ d₂ rC mB d₀ a₀ w₀ : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lc : List ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V₁)
    (hd₂_ge3 : 3 ≤ d₂) (hd₂_le : d₂ ≤ 3 + sA)
    (hw₂_lt : w₂ < W) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W - w₂) + (V₂ - v₂))
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = d₂) (hM₂_cs : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hgap : maxGapOk (V₁ - 2) Lc)
    (hcard : mB + Lc.length + rC = f₀ + f₁ - 6)
    (hbsum : mB * W + W + W + B₂'.sum = d)
    (hcsum : Lc.sum + rC + V₁ + V₂ + C₂'.sum = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ d - d₂ - f₁)
    (ha₀_le_K : a₀ ≤ f₀ - 3) (ha₀_le_mB : a₀ ≤ mB) (hkc_le : f₀ - 3 - a₀ ≤ Lc.length)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W) (hd₀_B : a₀ * W + w₀ = d₀)
    (hv_le : max 1 (3 - w₀) ≤ min (V₁ - 1) (V₁ + (W - w₀) - 3))
    (hmin_le : minSum Lc (f₀ - 3 - a₀) + max 1 (3 - w₀) ≤ d₀)
    (hmax_ge : d₀ ≤ maxSum Lc (f₀ - 3 - a₀) + min (V₁ - 1) (V₁ + (W - w₀) - 3))
    (hm1 : 1 ≤ rC ∨ ((W - w₂) + 1 = V₂ - v₂ ∧ W - w₂ = 1) ∨ ((V₂ - v₂) + 1 = W - w₂ ∧ V₂ - v₂ = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1 + B₂') ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1 + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hwid : V₁ - 2 ≤ min (V₁ - 1) (V₁ + (W - w₀) - 3) - max 1 (3 - w₀) + 1 := by
    clear * - hW3 hV3 hw₀1 hw₀_lt; omega
  have hgap' : maxGapOk (min (V₁ - 1) (V₁ + (W - w₀) - 3) - max 1 (3 - w₀) + 1) Lc :=
    fun i hi => le_trans (hgap i hi) (Nat.add_le_add_left hwid _)
  exact h3_c2h_f3_const1_list (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
    (W₁ := W) (W₂ := W) (V₁ := V₁) (V₂ := V₂) (w₂ := w₂) (v₂ := v₂) (d₂ := d₂)
    (rB := 0) (rC := rC) (mB := mB) (sB_av := 0) (d₀ := d₀) (kb := a₀) (a₀ := a₀) (b₀ := 0)
    (w₀ := w₀) (v_lo := max 1 (3 - w₀)) (v_hi := min (V₁ - 1) (V₁ + (W - w₀) - 3))
    (B₂' := B₂') (C₂' := C₂') (Lc := Lc)
    hf₀3 hf₁3 hd_eq hW3 hV3 hd₂_ge3 hd₂_le hw₂_lt hv₂_lt hwv₁'
    hM₂_card hM₂_bs hM₂_cs ht₂ hsc hc1
    (by clear * - hcard; omega) (by clear * - hbsum; omega) hcsum
    hd₀_lo hd₀_hi ha₀_le_K hkc_le ha₀_le_mB le_rfl (add_zero a₀)
    hw₀1 hw₀_lt (by clear * - hd₀_B; omega) le_rfl hv_le le_rfl hmin_le hmax_ge
    (Or.inr (Or.inr hgap'))
    (fun _ _ _ => by
      rcases hm1 with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (by clear * - hr; omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by clear * - h2; omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by clear * - h2; omega⟩))))

/-- `c1_p42_pick_or_jump` + `h3_3B_sB0_c2h_point` wrapper: either solves directly, or returns
    one of the 5 structured failure certificates (`LO_OVER`, `HI_UNDER`, `TRAP_R`, `TRAP_L`, `JUMP`). -/
private lemma h3_3B_sB0_c2h_pick_or_fail
    {d f₀ f₁ sA W V₁ V₂ w₂ v₂ d₂ rC mB d_hi : ℕ}
    {B₂' C₂' : Multiset ℕ} {Lc : List ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V₁) (hWV7 : 7 ≤ W + V₁)
    (hd₂_ge3 : 3 ≤ d₂) (hd₂_le : d₂ ≤ 3 + sA)
    (hw₂_lt : w₂ < W) (hv₂_lt : v₂ < V₂)
    (hwv₁' : 3 ≤ (W - w₂) + (V₂ - v₂))
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = d₂) (hM₂_cs : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hgap : maxGapOk (V₁ - 2) Lc)
    (hcard : mB + Lc.length + rC = f₀ + f₁ - 6)
    (hbsum : mB * W + W + W + B₂'.sum = d)
    (hcsum : Lc.sum + rC + V₁ + V₂ + C₂'.sum = d)
    (hm1 : 1 ≤ rC ∨ ((W - w₂) + 1 = V₂ - v₂ ∧ W - w₂ = 1) ∨ ((V₂ - v₂) + 1 = W - w₂ ∧ V₂ - v₂ = 1))
    (hLR_gap : f₀ + 2 ≤ d_hi) (hd_hi_le : d_hi ≤ d - d₂ - f₁)
    (hdB : d_hi ≤ mB * W + W - 1) (hdC : d_hi ≤ Lc.sum + V₁ - 1) :
    let L := if W ∣ f₀ then f₀ + 1 else f₀
    let R := if W ∣ d_hi then d_hi - 1 else d_hi
    (∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1 + B₂') ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate rC 1 + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (f₀ - 3 < L / W + listMinK Lc (L - (V₁ - 1))) ∨
    (R / W + listMaxK Lc R < f₀ - 3) ∨
    (R % W = 1 ∧ R / W ≤ f₀ - 3 ∧ R / W ≤ mB ∧ f₀ - 3 - R / W ≤ Lc.length ∧ minSum Lc (f₀ - 3 - R / W) + 1 = R) ∨
    (L % W = W - 1 ∧ L / W ≤ f₀ - 3 ∧ L / W ≤ mB ∧ f₀ - 3 - L / W ≤ Lc.length ∧ maxSum Lc (f₀ - 3 - L / W) + V₁ - 1 = L) ∨
    (∃ a k, 1 ≤ a ∧ a ≤ mB ∧ k < Lc.length ∧ a + k = f₀ - 3 ∧ L < a * W ∧ a * W < R ∧
      maxSum Lc k + V₁ - 1 ≤ a * W ∧ a * W ≤ minSum Lc (k + 1) + 1) := by
  intro L R
  rcases c1_p42_pick_or_jump (W := W) (V₁ := V₁) (mB := mB) (K := f₀ - 3) (d_lo := f₀) (d_hi := d_hi)
      hW3 hV3 hWV7 hsc hc1 (by clear * - hf₀3; omega) hLR_gap hdB hdC with
    ⟨d₁, a₀, w₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ | hlo | hhi | htr | htl | hjp
  · exact Or.inl (h3_3B_sB0_c2h_point hf₀3 hf₁3 hd_eq hW3 hV3 hd₂_ge3 hd₂_le hw₂_lt hv₂_lt hwv₁'
      hM₂_card hM₂_bs hM₂_cs ht₂ hsc hc1 hgap hcard hbsum hcsum h1 (le_trans h2 hd_hi_le)
      h3 h4 h5 h6 h7 h8 h9 h10 h11 hm1)
  · exact Or.inr (Or.inl hlo)
  · exact Or.inr (Or.inr (Or.inl hhi))
  · exact Or.inr (Or.inr (Or.inr (Or.inl htr)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hjp))))

/-- Elementwise comparison implies `List.sum` inequality for equal-length lists. -/
private lemma h3_3B_list_sum_le : ∀ (A B : List ℕ) (hAB : A.length = B.length),
    (∀ i (hi : i < A.length), A[i] ≤ B[i]'(hAB ▸ hi)) → A.sum ≤ B.sum := by
  intro A
  induction A with
  | nil => intro B hB _; cases B <;> simp_all
  | cons a t ih =>
    intro B hB hall
    cases B with
    | nil => simp at hB
    | cons b r =>
      simp only [List.sum_cons]
      have h0 : a ≤ b := hall 0 (by simp)
      have ht := ih r (by simp at hB; exact hB) (fun i hi => hall (i + 1) (by simp; exact hi))
      clear * - h0 ht; omega

/-- Universal `HI_UNDER` / `TRAP_R` eliminator from `(W - 1)` average-bound margin. -/
private lemma h3_3B_sB0_no_hi_of_margin {W T k A B : ℕ} {Lc : List ℕ}
    (_hW3 : 3 ≤ W) (hc1 : ∀ y ∈ Lc, 1 ≤ y) (hLpos : 1 ≤ Lc.length)
    (hk_le : k ≤ Lc.length) (hkT : k ≤ T)
    (havg : Lc.length * T ≤ k * Lc.sum)
    (hcoef : k + A ≤ (W - 1) * (T - k))
    (hdiff : (W - 1) * (Lc.sum - Lc.length) ≤ Lc.length + B)
    (hmargin : B < A ∨ (B ≤ A ∧ k < Lc.length ∧ 1 ≤ A)) : False := by
  have hsum_ge : Lc.length ≤ Lc.sum := by
    have := List.card_nsmul_le_sum Lc 1 hc1; simpa [smul_eq_mul] using this
  have h2 : Lc.length * (T - k) ≤ k * (Lc.sum - Lc.length) := by
    have ha : Lc.length * (T - k) + Lc.length * k = Lc.length * T := by rw [← mul_add, Nat.sub_add_cancel hkT]
    have hc : k * (Lc.sum - Lc.length) + k * Lc.length = k * Lc.sum := by rw [← mul_add, Nat.sub_add_cancel hsum_ge]
    rw [mul_comm Lc.length k] at ha; clear * - havg ha hc; omega
  have h3 : (W - 1) * (T - k) * Lc.length ≤ k * ((W - 1) * (Lc.sum - Lc.length)) := by
    have := Nat.mul_le_mul_left (W - 1) h2
    calc (W - 1) * (T - k) * Lc.length = (W - 1) * (Lc.length * (T - k)) := by ring
      _ ≤ (W - 1) * (k * (Lc.sum - Lc.length)) := this
      _ = k * ((W - 1) * (Lc.sum - Lc.length)) := by ring
  have h4 : (k + A) * Lc.length ≤ k * (Lc.length + B) :=
    le_trans (Nat.mul_le_mul_right Lc.length hcoef) (le_trans h3 (Nat.mul_le_mul_left k hdiff))
  have hl : (k + A) * Lc.length = k * Lc.length + A * Lc.length := by ring
  have hr : k * (Lc.length + B) = k * Lc.length + k * B := by ring
  have hAB : A * Lc.length ≤ k * B := by clear * - h4 hl hr; omega
  rcases hmargin with hlt | ⟨hle, hklt, hA1⟩
  · have : k * B < A * Lc.length := by
      calc k * B ≤ Lc.length * B := Nat.mul_le_mul_right B hk_le
        _ < Lc.length * A := Nat.mul_lt_mul_of_pos_left hlt (by clear * - hLpos; omega)
        _ = A * Lc.length := mul_comm _ _
    clear * - hAB this; omega
  · have : k * B < A * Lc.length := by
      calc k * B ≤ k * A := Nat.mul_le_mul_left k hle
        _ < Lc.length * A := Nat.mul_lt_mul_of_pos_right hklt (by clear * - hA1; omega)
        _ = A * Lc.length := mul_comm _ _
    clear * - hAB this; omega

/-- Helper: `(if W ∣ n then n + 1 else n) % W ≥ 1` for `W ≥ 3`. -/
private lemma h3_3B_sB0_L_mod_pos {W : ℕ} (hW3 : 3 ≤ W) (n : ℕ) :
    1 ≤ (if W ∣ n then n + 1 else n) % W := by
  have hnd : ¬ (W ∣ (if W ∣ n then n + 1 else n)) := by
    split_ifs with hd
    · intro h1; have hs := Nat.dvd_sub h1 hd; rw [Nat.add_sub_cancel_left] at hs
      have := Nat.le_of_dvd (by decide) hs; clear * - this hW3; omega
    · exact hd
  have : (if W ∣ n then n + 1 else n) % W ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  clear * - this; omega

/-- Generalized `M1_f3` driver accepting any `HasMultiTreeEdgeAt` proof for `M₂`
    (enabling zero-`1` `M₂` via `hasMultiTreeEdgeAt_of_gcd_not_mem` / `diff_lt_min` / `pair`). -/
private lemma h3_3B_M1_f3_general
    {d f₀ f₂ sA W₁ W₂ V₁ V₂ w₁ v₁ w₁' v₁' d₀ d₁ : ℕ}
    {B₀' B₂' C₀' C₂' : Multiset ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₂3 : 3 ≤ f₂)
    (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hw₁ : 1 ≤ w₁) (hv₁ : 1 ≤ v₁) (hw₁' : 1 ≤ w₁') (hv₁' : 1 ≤ v₁')
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hw₁_sum : w₁ + w₁' = d₁) (hv₁_sum : v₁ + v₁' = d₁) (hne₁ : w₁ ≠ v₁)
    (hw₁_lt : w₁ < W₁) (hv₁_lt : v₁ < V₁) (hw₁'_lt : w₁' < W₂) (hv₁'_lt : v₁' < V₂)
    (hwv₀ : 3 ≤ (W₁ - w₁) + (V₁ - v₁))
    (hB₀p : ∀ x ∈ B₀', 1 ≤ x) (hC₀p : ∀ y ∈ C₀', 1 ≤ y)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ + d₁ + f₂ ≤ d)
    (hcard₀ : B₀'.card + C₀'.card + 3 = f₀) (hcard₂ : B₂'.card + C₂'.card + 1 = f₂)
    (hB₀s : (W₁ - w₁) + B₀'.sum = d₀) (hC₀s : (V₁ - v₁) + C₀'.sum = d₀)
    (ht₂ : HasMultiTreeEdgeAt (d - d₀ - d₁) ((W₂ - w₁') ::ₘ B₂') ((V₂ - v₁') ::ₘ C₂')
      (W₂ - w₁') (V₂ - v₁')) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W₁ ::ₘ W₂ ::ₘ (B₀' + B₂') ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (C₀' + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hd₁_ge3 : 3 ≤ d₁ := by clear * - hw₁_sum hv₁_sum hwv₁ hwv₁'; omega
  have ht₀ : HasR1Edge d₀ f₀ ((W₁ - w₁) ::ₘ B₀') ((V₁ - v₁) ::ₘ C₀') (W₁ - w₁) (V₁ - v₁) :=
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hf₀3; omega) hd₀_lo
      (by clear * - hw₁_lt; omega) (by clear * - hv₁_lt; omega) hwv₀
      hB₀p hC₀p hB₀s hC₀s
      (by simp only [Multiset.card_cons]; clear * - hcard₀; omega)
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁ ::ₘ w₁' ::ₘ 0) (v₁ ::ₘ v₁' ::ₘ 0) w₁ v₁ w₁' v₁' :=
    twoEdges_f3 d₁ hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hw₁_sum hv₁_sum hne₁
  have hd₀_hi' : d₀ + d₁ + 3 ≤ d := le_trans (Nat.add_le_add_left hf₂3 _) hd₀_hi
  have hgl := chain2hub_glue (d₀ := d₀) (d₁ := d₁) (d₂ := d - d₀ - d₁) (f₀ := f₀) (f₁ := 3) (f₂ := f₂) (s := sA)
    (by simp) hcard₂ (by clear * - hd_eq hd₀_lo hd₀_hi hd₀_hi' hd₁_ge3; omega) ht₀ ht₁ ht₂
  have hcast : d₀ + d₁ + (d - d₀ - d₁) = d := by clear * - hd₀_hi; omega
  rcases realizable_cast hcast hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]; congr 1; exact Multiset.cons_swap 3 f₂ _
  · rw [hfy, show W₁ - w₁ + w₁ = W₁ by clear * - hw₁_lt; omega,
      show w₁' + (W₂ - w₁') = W₂ by clear * - hw₁'_lt; omega, add_zero]
  · rw [hfz, show V₁ - v₁ + v₁ = V₁ by clear * - hv₁_lt; omega,
      show v₁' + (V₂ - v₁') = V₂ by clear * - hv₁'_lt; omega, add_zero]

private lemma h3_3B_C3_minSum_all (L : List ℕ) : minSum L L.length = L.sum := by
  simp [minSum]

private lemma h3_3B_C3_minSum_le_sum {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    minSum L k ≤ L.sum := by
  rw [← h3_3B_C3_minSum_all L]
  exact minSum_mono L hk

/-- Sorted-list `maxSum` overlap lower bound: when `k₁ + k₂ ≥ L.length`,
    `L.sum + lo * (k₁ + k₂ - L.length) ≤ maxSum L k₁ + maxSum L k₂`. -/
private lemma h3_3B_maxSum_add_ge {L : List ℕ} {k₁ k₂ lo : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hlo : ∀ y ∈ L, lo ≤ y)
    (hk₁ : k₁ ≤ L.length) (hk₂ : k₂ ≤ L.length) (hsum : L.length ≤ k₁ + k₂) :
    L.sum + lo * (k₁ + k₂ - L.length) ≤ maxSum L k₁ + maxSum L k₂ := by
  have hsp := congrArg List.sum (List.take_append_drop (L.length - k₁) L)
  rw [List.sum_append] at hsp
  have hle_take : (L.take (L.length - k₁)).sum + lo * (k₁ + k₂ - L.length) ≤ maxSum L k₂ := by
    have hsub := congrArg List.sum (List.take_append_drop (L.length - k₁) (L.drop (L.length - k₂)))
    rw [List.sum_append] at hsub
    have hlen_d : (L.drop (L.length - k₂)).length = k₂ := by rw [List.length_drop]; clear * - hk₂; omega
    have hlen_t1 : (L.take (L.length - k₁)).length = L.length - k₁ := by
      rw [List.length_take]; clear * - hk₁; omega
    have hlen_t2 : ((L.drop (L.length - k₂)).take (L.length - k₁)).length = L.length - k₁ := by
      rw [List.length_take, hlen_d]; clear * - hk₁ hk₂ hsum; omega
    have hcmp : (L.take (L.length - k₁)).sum ≤ ((L.drop (L.length - k₂)).take (L.length - k₁)).sum := by
      refine h3_3B_list_sum_le _ _ (by rw [hlen_t1, hlen_t2]) ?_
      intro i hi
      rw [List.getElem_take, List.getElem_take, List.getElem_drop]
      by_cases h0 : L.length - k₂ = 0
      · simp [h0]
      · exact List.pairwise_iff_getElem.mp hsort i (L.length - k₂ + i)
          (by rw [hlen_t1] at hi; clear * - hi hk₁; omega)
          (by rw [hlen_t1] at hi; clear * - hi hk₁ hk₂ hsum; omega)
          (by clear * - h0; omega)
    have hrem : lo * (k₁ + k₂ - L.length) ≤ ((L.drop (L.length - k₂)).drop (L.length - k₁)).sum := by
      have hcard := List.card_nsmul_le_sum ((L.drop (L.length - k₂)).drop (L.length - k₁)) lo
        (fun y hy => hlo y (List.mem_of_mem_drop (List.mem_of_mem_drop hy)))
      rw [List.length_drop, hlen_d, smul_eq_mul, mul_comm] at hcard
      have heq : k₂ - (L.length - k₁) = k₁ + k₂ - L.length := by clear * - hk₁ hk₂ hsum; omega
      rwa [heq] at hcard
    change _ ≤ (L.drop (L.length - k₂)).sum
    clear * - hsub hcmp hrem; omega
  change _ ≤ (L.drop (L.length - k₁)).sum + maxSum L k₂
  clear * - hsp hle_take; omega

/-- Sorted-list `minSum` non-overlap upper bound: when `a + b ≤ L.length`,
    `minSum L a + minSum L b + lo * (L.length - (a + b)) ≤ L.sum`. -/
private lemma h3_3B_minSum_add_le {L : List ℕ} {a b lo : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hlo : ∀ y ∈ L, lo ≤ y)
    (hab : a + b ≤ L.length) :
    minSum L a + minSum L b + lo * (L.length - (a + b)) ≤ L.sum := by
  have hsp1 := congrArg List.sum (List.take_append_drop a L)
  rw [List.sum_append] at hsp1
  have hsp2 := congrArg List.sum (List.take_append_drop b (L.drop a))
  rw [List.sum_append] at hsp2
  have hlen_d : (L.drop a).length = L.length - a := List.length_drop
  have hlen_tb : (L.take b).length = b := by rw [List.length_take]; clear * - hab; omega
  have hlen_db : ((L.drop a).take b).length = b := by rw [List.length_take, hlen_d]; clear * - hab; omega
  have hcmp : (L.take b).sum ≤ ((L.drop a).take b).sum := by
    refine h3_3B_list_sum_le _ _ (by rw [hlen_tb, hlen_db]) ?_
    intro i hi
    rw [List.getElem_take, List.getElem_take, List.getElem_drop]
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact List.pairwise_iff_getElem.mp hsort i (a + i)
        (by rw [hlen_tb] at hi; clear * - hi hab; omega)
        (by rw [hlen_tb] at hi; clear * - hi hab; omega)
        (by clear * - ha0; omega)
  have hrem : lo * (L.length - (a + b)) ≤ ((L.drop a).drop b).sum := by
    have hcard := List.card_nsmul_le_sum ((L.drop a).drop b) lo
      (fun y hy => hlo y (List.mem_of_mem_drop (List.mem_of_mem_drop hy)))
    rw [List.length_drop, hlen_d, smul_eq_mul, mul_comm,
      show L.length - a - b = L.length - (a + b) by clear * - hab; omega] at hcard
    exact hcard
  change (L.take a).sum + (L.take b).sum + _ ≤ _
  clear * - hsp1 hsp2 hcmp hrem; omega

/-- Sorted-list `minSum` single-overlap upper bound: when `a + b = L.length + 1`,
    `minSum L a + minSum L b ≤ L.sum + hi`. -/
private lemma h3_3B_minSum_add_one_le {L : List ℕ} {a b hi : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hhi : ∀ y ∈ L, y ≤ hi)
    (ha : a ≤ L.length) (hb : b ≤ L.length) (hab : a + b = L.length + 1) :
    minSum L a + minSum L b ≤ L.sum + hi := by
  have hb1 : 1 ≤ b := by clear * - ha hab; omega
  have hle := h3_3B_minSum_add_le hsort (lo := 0) (fun _ _ => Nat.zero_le _)
    (a := a) (b := b - 1) (by clear * - ha hb hab; omega)
  have hstep : minSum L b ≤ minSum L (b - 1) + hi := by
    change (L.take b).sum ≤ (L.take (b - 1)).sum + hi
    have htk : L.take b = L.take (b - 1) ++ [L[b - 1]'(by clear * - hb hb1; omega)] := by
      have := List.take_succ_eq_append_getElem (l := L) (i := b - 1) (by clear * - hb hb1; omega)
      rwa [show b - 1 + 1 = b by clear * - hb1; omega] at this
    rw [htk, List.sum_append, List.sum_singleton]
    have hm : L[b - 1]'(by clear * - hb hb1; omega) ≤ hi :=
      hhi _ (List.getElem_mem (by clear * - hb hb1; omega))
    clear * - hm; omega
  clear * - hle hstep; omega

/-- Sorted-list `maxSum` single-missing lower bound: when `a + b + 1 = L.length`,
    `L.sum ≤ maxSum L a + maxSum L b + hi`. -/
private lemma h3_3B_maxSum_add_missing_one {L : List ℕ} {a b hi : ℕ}
    (hsort : L.Pairwise (· ≤ ·)) (hhi : ∀ y ∈ L, y ≤ hi)
    (hab : a + b + 1 = L.length) :
    L.sum ≤ maxSum L a + maxSum L b + hi := by
  have hsp := congrArg List.sum (List.take_append_drop (L.length - a) L)
  rw [List.sum_append] at hsp
  have hta : L.length - a = b + 1 := by clear * - hab; omega
  rw [hta] at hsp
  have htk : L.take (b + 1) = L.take b ++ [L[b]'(by clear * - hab; omega)] :=
    List.take_succ_eq_append_getElem (by clear * - hab; omega)
  rw [htk, List.sum_append, List.sum_singleton] at hsp
  have hmin_le : (L.take b).sum ≤ maxSum L b := minSum_le_maxSum hsort (by clear * - hab; omega)
  have hbi : L[b]'(by clear * - hab; omega) ≤ hi := hhi _ (List.getElem_mem _)
  change _ ≤ (L.drop (L.length - a)).sum + maxSum L b + hi
  rw [hta]
  clear * - hsp hmin_le hbi; omega

/-- Sorted-list `minSum`/`maxSum` exact complement: `minSum L a + maxSum L b = L.sum` when `a + b = L.length`. -/
private lemma h3_3B_minSum_add_maxSum {L : List ℕ} {a b : ℕ} (hab : a + b = L.length) :
    minSum L a + maxSum L b = L.sum := by
  have h := congrArg List.sum (List.take_append_drop a L)
  rw [List.sum_append] at h
  change (L.take a).sum + (L.drop (L.length - b)).sum = L.sum
  rwa [show L.length - b = a by clear * - hab; omega]

private lemma h3_3B_B1a_listMaxK_ge_iff {L : List ℕ} {t k : ℕ} (ht1 : 1 ≤ t) :
    k ≤ listMaxK L t ↔ k ≤ L.length ∧ minSum L k + 1 ≤ t := by
  constructor
  · intro hk
    have hlen : k ≤ L.length := le_trans hk (Nat.sub_le _ _)
    exact ⟨hlen, (listMaxK_ge_iff ht1 hlen).mp hk⟩
  · rintro ⟨hlen, hmin⟩
    exact (listMaxK_ge_iff ht1 hlen).mpr hmin

private lemma h3_3B_sB0_tri3_gcd_point
    {d f₁ f₂ sA W V₁ V₂ V₃ mB a₁ w₁₂ v₁₂ : ℕ} {Lc₁ Lc₂ : Multiset ℕ}
    (hf₁4 : 4 ≤ f₁) (hf₂4 : 4 ≤ f₂)
    (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hW4 : 4 ≤ W) (hV₁3 : 3 ≤ V₁) (hV₂3 : 3 ≤ V₂) (hV₃2 : 2 ≤ V₃)
    (hmB_a1 : a₁ ≤ mB) (hw₁₂_1 : 1 ≤ w₁₂) (hw₁₂_lt : w₁₂ < W)
    (hv₁₂_1 : 1 ≤ v₁₂) (hv₁₂_lt : v₁₂ < V₁)
    (hwv12 : 3 ≤ w₁₂ + v₁₂) (hwv21 : 3 ≤ (W - w₁₂) + (V₁ - v₁₂))
    (hc1_pos : ∀ y ∈ Lc₁, 0 < y) (hc2_pos : ∀ y ∈ Lc₂, 0 < y)
    (hcard1 : a₁ + Lc₁.card + 4 = f₁)
    (hcard2 : (mB - a₁) + Lc₂.card + 3 = f₂)
    (hbsum : mB * W + 3 * W = d)
    (hd₁_B : (W - 1) + w₁₂ + a₁ * W = (V₂ - 2) + v₁₂ + 1 + Lc₁.sum)
    (hd₂_C : (W - 2) + (W - w₁₂) + (mB - a₁) * W = (V₃ - 1) + (V₁ - v₁₂) + Lc₂.sum)
    (hd₁_lo : f₁ ≤ (W - 1) + w₁₂ + a₁ * W)
    (hd₁_hi : (W - 1) + w₁₂ + a₁ * W + f₂ + 3 ≤ d)
    (hne1 : W - w₁₂ ≠ V₁ - v₁₂) (hne2 : W - 2 ≠ V₃ - 1)
    (hrem2 : (min (W - w₁₂) (V₁ - v₁₂) - 1) + (min (W - 2) (V₃ - 1) - 1) ≤
      (d - ((W - 1) + w₁₂ + a₁ * W) - 3) - f₂)
    (hsign1 : W - w₁₂ < V₁ - v₁₂ → W - 2 < V₃ - 1 → a₁ < mB ∨ Lc₂ = 0)
    (hsign2 : V₁ - v₁₂ < W - w₁₂ → V₃ - 1 < W - 2 → Lc₂ ≠ 0 ∨ a₁ = mB)
    (hgcd : (Multiset.replicate (mB - a₁) W + Lc₂ +
      {if W - w₁₂ < V₁ - v₁₂ then (V₁ - v₁₂) - (W - w₁₂) else (W - w₁₂) - (V₁ - v₁₂),
       if W - 2 < V₃ - 1 then (V₃ - 1) - (W - 2) else (W - 2) - (V₃ - 1)}).gcd * (f₂ - 2) ≤
      (d - ((W - 1) + w₁₂ + a₁ * W) - 3) - min (W - w₁₂) (V₁ - v₁₂) - min (W - 2) (V₃ - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ V₃ ::ₘ (Lc₁ + Lc₂ + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hf₁4; have _ := hV₁3
  set d₁ := (W - 1) + w₁₂ + a₁ * W
  set d₂ := d - d₁ - 3
  have hd₂_eq : (W - w₁₂) + (W - 2) + (Multiset.replicate (mB - a₁) W).sum = d₂ := by
    simp only [Multiset.sum_replicate, smul_eq_mul]
    have hmul : a₁ * W + (mB - a₁) * W = mB * W := by rw [← add_mul, Nat.add_sub_of_le hmB_a1]
    clear * - hmul hbsum hd₁_hi hW4 hw₁₂_lt; omega
  have hd₂_C' : (V₁ - v₁₂) + (V₃ - 1) + Lc₂.sum = d₂ := by
    have hmul : a₁ * W + (mB - a₁) * W = mB * W := by rw [← add_mul, Nat.add_sub_of_le hmB_a1]
    clear * - hd₂_C hmul hbsum hd₁_hi hW4 hw₁₂_lt; omega
  have ht₁ : HasMultiTreeTwoEdges d₁
      (w₁₂ ::ₘ (W - 1) ::ₘ Multiset.replicate a₁ W)
      (v₁₂ ::ₘ (V₂ - 2) ::ₘ (1 ::ₘ Lc₁)) w₁₂ v₁₂ (W - 1) (V₂ - 2) :=
    universal_multiTree_twoEdges d₁ hw₁₂_1 hv₁₂_1 (by clear * - hW4; omega) (by clear * - hV₂3; omega)
      hwv12 (by clear * - hW4 hV₂3; omega)
      (fun x hx => by simp only [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; clear * - hW4; omega)
      (fun y hy => by rcases Multiset.mem_cons.mp hy with rfl | h; decide; exact hc1_pos y h)
      (by simp only [Multiset.sum_replicate, smul_eq_mul]; clear * -; omega)
      (by simp only [Multiset.sum_cons]; clear * - hd₁_B; omega)
      (by simp only [Multiset.card_replicate, Multiset.card_cons]; clear * - hcard1 hd₁_lo; omega)
      (Or.inr (Multiset.mem_cons_self 1 Lc₁))
  have ht₂ : HasMultiTreeTwoEdges d₂
      ((W - w₁₂) ::ₘ (W - 2) ::ₘ Multiset.replicate (mB - a₁) W)
      ((V₁ - v₁₂) ::ₘ (V₃ - 1) ::ₘ Lc₂) (W - w₁₂) (V₁ - v₁₂) (W - 2) (V₃ - 1) :=
    h1_build_M1_twoEdges_full (by clear * - hw₁₂_lt; omega) (by clear * - hv₁₂_lt; omega)
      (by clear * - hW4; omega) (by clear * - hV₃2; omega)
      hwv21 (by clear * - hW4 hV₃2; omega)
      (fun x hx => by simp only [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; clear * - hW4; omega)
      hc2_pos hd₂_eq hd₂_C'
      (by simp only [Multiset.card_replicate]; clear * - hcard2 hd₁_hi; omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2,
        by simp only [Multiset.card_replicate]; rw [show (mB - a₁) + Lc₂.card + 3 = f₂ from hcard2]; exact hrem2,
        fun h1 h2 => by
          rcases hsign1 h1 h2 with hlt | h0
          · exact Or.inl (by intro heq; have := congrArg Multiset.card heq; simp at this; clear * - this hlt; omega)
          · exact Or.inr h0,
        fun h1 h2 => by
          rcases hsign2 h1 h2 with hne | heq
          · exact Or.inl hne
          · exact Or.inr (by rw [heq, Nat.sub_self, Multiset.replicate_zero]),
        by simp only [Multiset.card_replicate]
           rw [show (mB - a₁) + Lc₂.card + 1 = f₂ - 2 by clear * - hcard2 hf₂4; omega]
           exact hgcd⟩)))))
  have ht₃ : HasMultiTreeTwoEdges 3 (2 ::ₘ 1 ::ₘ 0) (1 ::ₘ 2 ::ₘ 0) 2 1 1 2 :=
    twoEdges_f3 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hgl := triangle3tree_glue (d₁ := d₁) (d₂ := d₂) (d₃ := 3) (f₁ := f₁) (f₂ := f₂) (f₃ := 3) (s := sA)
    (by simp only [Multiset.card_replicate, Multiset.card_cons]; clear * - hcard1; omega)
    (by simp only [Multiset.card_replicate]; exact hcard2)
    (by simp)
    (by clear * - hd_eq hd₁_lo hd₁_hi hf₂4; omega)
    ht₁ ht₂ ht₃
  have hcast : d₁ + d₂ + 3 = d := by clear * - hd₁_hi; omega
  rcases realizable_cast hcast hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₁₂ + (W - w₁₂) = W by clear * - hw₁₂_lt; omega,
      show W - 2 + 2 = W by clear * - hW4; omega,
      show 1 + (W - 1) = W by clear * - hW4; omega]
    simp only [add_zero, Multiset.replicate_zero]
    rw [← Multiset.replicate_add, show a₁ + (mB - a₁) = mB by clear * - hmB_a1; omega]
  · rw [hfz, show v₁₂ + (V₁ - v₁₂) = V₁ by clear * - hv₁₂_lt; omega,
      show V₃ - 1 + 1 = V₃ by clear * - hV₃2; omega,
      show 2 + (V₂ - 2) = V₂ by clear * - hV₂3; omega]
    simp only [add_zero, Multiset.replicate_one]
    congr 1; rw [Multiset.cons_swap V₃ V₂]; congr 1; congr 1
    rw [Multiset.cons_add, Multiset.add_comm (Lc₁ + Lc₂), Multiset.singleton_add]

private lemma h3_3B_sB0_B1_apply_M1_d3 {d p q f₀ f₂ sA W mB V₁ V₂ hV pV a : ℕ}
    {Lc_all s₁ s₂ : Multiset ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hW4 : 4 ≤ W) (hmB1 : 1 ≤ mB)
    (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hfp : (f₀ = q ∧ f₂ = p) ∨ (f₀ = p ∧ f₂ = q))
    (hVp : (hV = V₁ ∧ pV = V₂) ∨ (hV = V₂ ∧ pV = V₁))
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + Lc_all.card + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lc_all.sum + 1 + V₁ + V₂ = d)
    (hLc_pos : ∀ y ∈ Lc_all, 2 ≤ y)
    (ha1 : 1 ≤ a) (ha_mB : a ≤ mB) (hhV_le : hV ≤ a * W)
    (hd0_lo : f₀ ≤ a * W - 1) (hd0_hi : a * W + 2 + f₂ ≤ d)
    (hsplit : s₁ + s₂ = Lc_all)
    (hs1_card : a + s₁.card = f₀ - 3)
    (hs1_sum : s₁.sum = a * W - hV)
    (ht2 : HasMultiTreeEdgeAt (d - (a * W - 1) - 3)
      ((W - 2) ::ₘ Multiset.replicate (mB - (a - 1)) W)
      ((pV - 1) ::ₘ s₂) (W - 2) (pV - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (Lc_all + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := hmB1
  have hf04 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
  have hf24 : 4 ≤ f₂ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
  have hdeq' : f₀ + f₂ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
  have hhV3 : 3 ≤ hV := by rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hV23 hV21 <;> omega
  have hpV3 : 3 ≤ pV := by rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hV23 hV21 <;> omega
  have hs_card : s₁.card + s₂.card = Lc_all.card := by
    have := congrArg Multiset.card hsplit; simpa using this
  have hres := h3_3B_M1_f3_general (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := W) (W₂ := W) (V₁ := hV) (V₂ := pV)
    (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (d₀ := a * W - 1) (d₁ := 3)
    (B₀' := Multiset.replicate (a - 1) W) (B₂' := Multiset.replicate (mB - (a - 1)) W)
    (C₀' := 1 ::ₘ s₁) (C₂' := s₂)
    (by clear * - hf04; omega) (by clear * - hf24; omega) hdeq'
    le_rfl (by decide) (by decide) le_rfl (by decide) (by decide)
    rfl rfl (by decide) (by clear * - hW4; omega) (by clear * - hhV3; omega)
    (by clear * - hW4; omega) (by clear * - hpV3; omega)
    (by clear * - hW4 hhV3; omega)
    (fun x hx => by simp only [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; clear * - hW4; omega)
    (fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | hm; exact le_rfl
      exact le_trans (by decide) (hLc_pos y (hsplit ▸ Multiset.mem_add.mpr (Or.inl hm))))
    hd0_lo (by have h1 : 1 ≤ a * W := Nat.mul_pos ha1 (by clear * - hW4; omega); clear * - hd0_hi h1; omega)
    (by simp only [Multiset.card_replicate, Multiset.card_cons]; clear * - hs1_card ha1 hf04; omega)
    (by simp only [Multiset.card_replicate]; clear * - hcard hs_card hs1_card ha1 ha_mB hfp hf04 hf24;
        rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]
        have : (a - 1) * W + W = a * W := by
          calc (a - 1) * W + W = ((a - 1) + 1) * W := by rw [add_mul, one_mul]
            _ = a * W := by rw [Nat.sub_add_cancel ha1]
        clear * - this hW4 ha1; omega)
    (by simp only [Multiset.sum_cons]; rw [hs1_sum]; clear * - hhV_le hhV3; omega)
    ht2
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hfx, Multiset.cons_swap]
    · exact hfx
  · rw [hfy, ← Multiset.replicate_add, show (a - 1) + (mB - (a - 1)) = mB by clear * - ha1 ha_mB; omega,
      Multiset.replicate_zero, add_zero]
  · rw [hfz, Multiset.cons_add, hsplit, Multiset.replicate_one]
    rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · congr 1; congr 1; rw [Multiset.add_comm, Multiset.singleton_add]
    · rw [Multiset.cons_swap]; congr 1; congr 1; rw [Multiset.add_comm, Multiset.singleton_add]

private lemma h3_3B_sB0_B1_M2_edge_d3 {d W mB a pV : ℕ} {s₂ : Multiset ℕ}
    (hW4 : 4 ≤ W) (hpV3 : 3 ≤ pV) (ha1 : 1 ≤ a) (ha_mB : a ≤ mB)
    (hs2_pos : ∀ y ∈ s₂, 2 ≤ y) (hB_eq : (W - 2) + (mB - (a - 1)) * W = d)
    (hC_eq : (pV - 1) + s₂.sum = d) (hne : W - 2 ≠ pV - 1)
    (hgcd_ok : ∀ g : ℕ, g ∣ W → g ∣ Int.natAbs ((W - 2 : ℤ) - (pV - 1 : ℤ)) →
      (∀ y ∈ s₂, g ∣ y) → g * (mB - (a - 1) + s₂.card) ≤ d - min (W - 2) (pV - 1)) :
    HasMultiTreeEdgeAt d ((W - 2) ::ₘ Multiset.replicate (mB - (a - 1)) W)
      ((pV - 1) ::ₘ s₂) (W - 2) (pV - 1) := by
  by_cases hs2_0 : s₂ = 0
  · subst hs2_0
    have hd_eq : d = pV - 1 := by simp at hC_eq; exact hC_eq.symm
    have hst := singleton_star_edgeAt (d := d) (v1 := W - 2) (cr := Multiset.replicate (mB - (a - 1)) W)
      (by clear * - hW4; omega)
      (fun x hx => by simp only [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; clear * - hW4; omega)
      (by simp only [Multiset.sum_replicate, smul_eq_mul]; exact hB_eq)
    rw [← hd_eq]
    simpa [Multiset.cons_zero] using edgeAt_symm hst
  · refine hasMultiTreeEdgeAt_of_ne (by clear * - hW4; omega) (by clear * - hpV3; omega) hne
      (by intro h0; have := congrArg Multiset.card h0; simp at this; clear * - this ha1 ha_mB; omega)
      hs2_0
      (fun x hx => by simp only [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; clear * - hW4; omega)
      (fun y hy => le_trans (by decide) (hs2_pos y hy))
      (by simp only [Multiset.sum_replicate, smul_eq_mul]; exact hB_eq)
      hC_eq ?_
    set g := (Int.natAbs (((W - 2 : ℕ) : ℤ) - ((pV - 1 : ℕ) : ℤ)) ::ₘ (Multiset.replicate (mB - (a - 1)) W + s₂)).gcd
    have hg_diff : g ∣ Int.natAbs ((W - 2 : ℤ) - (pV - 1 : ℤ)) := by
      have h1 : g ∣ Int.natAbs (((W - 2 : ℕ) : ℤ) - ((pV - 1 : ℕ) : ℤ)) :=
        Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
      have hcast : (((W - 2 : ℕ) : ℤ) - ((pV - 1 : ℕ) : ℤ)) = (W - 2 : ℤ) - (pV - 1 : ℤ) := by
        have h1' : (2 : ℕ) ≤ W := by clear * - hW4; omega
        have h2' : (1 : ℕ) ≤ pV := by clear * - hpV3; omega
        omega
      rwa [← hcast]
    have hg_W : g ∣ W := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_replicate.mpr ⟨by clear * - ha1 ha_mB; omega, rfl⟩))))
    have hg_s2 : ∀ y ∈ s₂, g ∣ y := fun y hy =>
      Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
    simpa only [Multiset.card_replicate] using hgcd_ok g hg_W hg_diff hg_s2

private lemma h3_3B_sB0_B1_M2_gcd_of_half {d W a₂ w₂ v₂ g : ℕ} {s₂ : Multiset ℕ}
    (hB_eq : w₂ + a₂ * W = d) (hC_eq : v₂ + s₂.sum = d)
    (h2gW : 2 * g ≤ W) (h2gs : ∀ y ∈ s₂, 2 * g ≤ y) :
    g * (a₂ + s₂.card) ≤ d - min w₂ v₂ := by
  have h1 : 2 * (g * a₂) ≤ a₂ * W := by
    calc 2 * (g * a₂) = (2 * g) * a₂ := by ring
      _ ≤ W * a₂ := Nat.mul_le_mul_right a₂ h2gW
      _ = a₂ * W := by ring
  have h2 : 2 * (g * s₂.card) ≤ s₂.sum := by
    have := Multiset.card_nsmul_le_sum (s := s₂) (a := 2 * g) h2gs
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using this
  have h3 : a₂ * W ≤ d - min w₂ v₂ := by clear * - hB_eq; omega
  have h4 : s₂.sum ≤ d - min w₂ v₂ := by clear * - hC_eq; omega
  rw [mul_add]; clear * - h1 h2 h3 h4; omega

private lemma h3_3B_sB0_B1_apply_M1_d3_easy {d p q f₀ f₂ sA W mB V₁ V₂ hV pV a : ℕ}
    {Lc_all s₁ s₂ : Multiset ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hW4 : 4 ≤ W) (hmB1 : 1 ≤ mB)
    (hV23 : 3 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hfp : (f₀ = q ∧ f₂ = p) ∨ (f₀ = p ∧ f₂ = q))
    (hVp : (hV = V₁ ∧ pV = V₂) ∨ (hV = V₂ ∧ pV = V₁))
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + Lc_all.card + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lc_all.sum + 1 + V₁ + V₂ = d)
    (hLc_pos : ∀ y ∈ Lc_all, 2 ≤ y)
    (ha1 : 1 ≤ a) (ha_mB : a ≤ mB)
    (hhV_le : hV ≤ a * W)
    (hd0_lo : f₀ ≤ a * W - 1) (hd0_hi : a * W + 2 + f₂ ≤ d)
    (hsplit : s₁ + s₂ = Lc_all)
    (hs1_card : a + s₁.card = f₀ - 3)
    (hs1_sum : s₁.sum = a * W - hV)
    (hne : W - 2 ≠ pV - 1)
    (hgcd_ok : ∀ g : ℕ, g ∣ W → g ∣ Int.natAbs ((W - 2 : ℤ) - (pV - 1 : ℤ)) →
      (∀ y ∈ s₂, g ∣ y) → g * (mB - (a - 1) + s₂.card) ≤
        (d - (a * W - 1) - 3) - min (W - 2) (pV - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (Lc_all + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpV3 : 3 ≤ pV := by rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hV23 hV21 <;> omega
  have hVsum : hV + pV = V₁ + V₂ := by rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * -; omega)
  have hs_sum : s₁.sum + s₂.sum = Lc_all.sum := by
    have := congrArg Multiset.sum hsplit; simpa using this
  have hB_eq : (W - 2) + (mB - (a - 1)) * W = d - (a * W - 1) - 3 := by
    have hmul : (a - 1) * W + (mB - (a - 1)) * W = mB * W := by
      rw [← add_mul, Nat.add_sub_of_le (by clear * - ha1 ha_mB; omega)]
    have haW : (a - 1) * W + W = a * W := by
      calc (a - 1) * W + W = ((a - 1) + 1) * W := by rw [add_mul, one_mul]
        _ = a * W := by rw [Nat.sub_add_cancel ha1]
    clear * - hmul haW hbsum hd0_hi hW4 ha1; omega
  have hC_eq : (pV - 1) + s₂.sum = d - (a * W - 1) - 3 := by
    have h1 : 1 ≤ a * W := Nat.mul_pos ha1 (by clear * - hW4; omega)
    clear * - hcsum hs_sum hs1_sum hVsum hhV_le hd0_hi hpV3 h1; omega
  have ht2 := h3_3B_sB0_B1_M2_edge_d3 hW4 hpV3 ha1 ha_mB
    (fun y hy => hLc_pos y (hsplit ▸ Multiset.mem_add.mpr (Or.inr hy)))
    hB_eq hC_eq hne hgcd_ok
  exact h3_3B_sB0_B1_apply_M1_d3 hq4 hp7 hW4 hmB1 hV23 hV21 hfp hVp hd_eq hcard hbsum hcsum
    hLc_pos ha1 ha_mB hhV_le hd0_lo hd0_hi hsplit hs1_card hs1_sum ht2

private lemma h3_3B_sB0_c2h_no_hi_sA {d W f₀ f₁ sA s₂ mB_rem rC b_used B : ℕ} {Lc : List ℕ}
    (hW4 : 4 ≤ W) (hf₀4 : 4 ≤ f₀) (hf₁4 : 4 ≤ f₁) (hs₂_le : s₂ + 2 ≤ sA)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hcard : mB_rem + Lc.length + rC = f₀ + f₁ - 6)
    (hbsum : (mB_rem + 2 + b_used) * W = d)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hdiff : (W - 1) * (Lc.sum - Lc.length) ≤ Lc.length + B)
    (hmargin : B < W * (sA - s₂ + 1))
    (hf1_bnd : (rC + 1) * W + s₂ + 3 < (W - 1) * f₁ + b_used * W)
    (hhi_or_tr :
      let R := if W ∣ (f₀ + (sA - s₂)) then (f₀ + (sA - s₂)) - 1 else (f₀ + (sA - s₂))
      (R / W + listMaxK Lc R < f₀ - 3) ∨
      (R % W = 1 ∧ R / W ≤ f₀ - 3 ∧ f₀ - 3 - R / W ≤ Lc.length ∧ minSum Lc (f₀ - 3 - R / W) + 1 = R)) :
    False := by
  set d_hi := f₀ + (sA - s₂)
  set R := if W ∣ d_hi then d_hi - 1 else d_hi
  have hR_ge : d_hi - 1 ≤ R := by dsimp only [R]; split_ifs <;> (clear * -; omega)
  have hR_pos : 2 ≤ R := by clear * - hR_ge hf₀4 hs₂_le; omega
  have hdm : W * (R / W) + R % W = R := Nat.div_add_mod R W
  have hmod_lt : R % W < W := Nat.mod_lt R (by clear * - hW4; omega)
  rcases hhi_or_tr with hhi | ⟨hrm1, hRK, hk_le, hmin_eq⟩
  · set k := listMaxK Lc R + 1
    have hRk_le : R / W + k ≤ f₀ - 3 := by clear * - hhi; omega
    by_cases hk_gt : Lc.length < k
    · have hRW_le : R / W + f₁ ≤ mB_rem + rC + 2 := by
        have : R / W + Lc.length + 1 ≤ f₀ - 3 := by clear * - hRk_le hk_gt; omega
        clear * - this hcard hf₀4 hf₁4; omega
      have h1 : W * (R / W) + W * f₁ ≤ W * (mB_rem + rC + 2) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left W hRW_le
      have h2 : d - f₁ - s₂ - 4 ≤ R := by clear * - hR_ge hd_eq hs₂_le; omega
      have h3 : W * (R / W) + (W - 1) ≥ R := by clear * - hdm hmod_lt; omega
      have h4 : W * (mB_rem + rC + 2) + b_used * W = d + rC * W := by
        calc W * (mB_rem + rC + 2) + b_used * W = (mB_rem + 2 + b_used) * W + rC * W := by ring
          _ = d + rC * W := by rw [hbsum]
      have h5 : W * f₁ = f₁ + (W - 1) * f₁ := by
        calc W * f₁ = (1 + (W - 1)) * f₁ := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
          _ = f₁ + (W - 1) * f₁ := by rw [add_mul, one_mul]
      have h6 : (rC + 1) * W = rC * W + W := by ring
      clear * - h1 h2 h3 h4 h5 h6 hf1_bnd hW4 hd_eq hs₂_le; omega
    · have hk_le_L : k ≤ Lc.length := by clear * - hk_gt; omega
      have hLpos : 1 ≤ Lc.length := by clear * - hk_le_L; omega
      have hmin_ge : R ≤ minSum Lc k := by
        have hnot : ¬ (k ≤ listMaxK Lc R) := by clear * -; omega
        by_contra hlt
        exact hnot ((h3_3B_B1a_listMaxK_ge_iff (by clear * - hR_pos; omega)).mpr ⟨hk_le_L, by clear * - hlt; omega⟩)
      have havg : Lc.length * R ≤ k * Lc.sum :=
        le_trans (Nat.mul_le_mul_left Lc.length hmin_ge) (h3_3B_minSum_mul_len_le hsc hk_le_L)
      have hkR : k ≤ R := by
        have hkm := ((h3_3B_B1a_listMaxK_ge_iff (L := Lc) (t := R) (k := listMaxK Lc R)
          (by clear * - hR_pos; omega)).mp le_rfl)
        have h1k : listMaxK Lc R ≤ minSum Lc (listMaxK Lc R) := by
          have := List.card_nsmul_le_sum (Lc.take (listMaxK Lc R)) 1
            (fun y hy => hc1 y (List.mem_of_mem_take hy))
          rw [List.length_take, min_eq_left hkm.1, smul_eq_mul, mul_one] at this
          exact this
        have hkm2 := hkm.2
        clear * - h1k hkm2; omega
      have hcoef : k + W * (sA - s₂ + 1) ≤ (W - 1) * (R - k) := by
        have h1 : W * (R / W) + W * k ≤ W * (f₀ - 3) := by rw [← mul_add]; exact Nat.mul_le_mul_left W hRk_le
        have h2 : R + W * k ≤ W * (f₀ - 3) + (W - 1) := by clear * - h1 hdm hmod_lt; omega
        have h3 : W * (f₀ - 3) + (W - 1) + W * (sA - s₂ + 1) = W * (f₀ + (sA - s₂) - 1) - 1 := by
          have : (f₀ - 3) + (sA - s₂ + 1) = f₀ + (sA - s₂) - 2 := by clear * - hf₀4 hs₂_le; omega
          have hmul : W * (f₀ - 3) + W * (sA - s₂ + 1) = W * (f₀ + (sA - s₂) - 2) := by rw [← mul_add, this]
          have hmul2 : W * (f₀ + (sA - s₂) - 2) + W = W * (f₀ + (sA - s₂) - 1) := by
            rw [← mul_add_one]; congr 1; clear * - hf₀4 hs₂_le; omega
          clear * - hmul hmul2 hW4; omega
        have h4 : W * (f₀ + (sA - s₂) - 1) ≤ W * R := Nat.mul_le_mul_left W hR_ge
        have h5 : (W - 1) * (R - k) + (W - 1) * k = (W - 1) * R := by rw [← mul_add, Nat.sub_add_cancel hkR]
        have h6 : W * R = R + (W - 1) * R := by
          calc W * R = (1 + (W - 1)) * R := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
            _ = R + (W - 1) * R := by rw [add_mul, one_mul]
        have h7 : W * k = k + (W - 1) * k := by
          calc W * k = (1 + (W - 1)) * k := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
            _ = k + (W - 1) * k := by rw [add_mul, one_mul]
        clear * - h2 h3 h4 h5 h6 h7 hW4; omega
      exact h3_3B_sB0_no_hi_of_margin (by clear * - hW4; omega) hc1 hLpos hk_le_L hkR havg hcoef hdiff (Or.inl hmargin)
  · by_cases hL0 : Lc.length = 0
    · have hk0 : f₀ - 3 - R / W = 0 := by clear * - hk_le hL0; omega
      rw [hk0, minSum, List.take_zero, List.sum_nil] at hmin_eq; clear * - hmin_eq hR_pos; omega
    have hLpos : 1 ≤ Lc.length := by clear * - hL0; omega
    set k := f₀ - 3 - R / W
    have hR_eq : R = d_hi := by
      dsimp only [R]; split_ifs with hd
      · exfalso
        have h1 : (d_hi - 1) % W = W - 1 := by
          rcases hd with ⟨m, hm⟩
          have hm1 : 1 ≤ m := by
            by_contra h0; have : m = 0 := by clear * - h0; omega
            rw [this, mul_zero] at hm; clear * - hm hf₀4 hs₂_le; omega
          have : d_hi - 1 = W * (m - 1) + (W - 1) := by
            calc d_hi - 1 = W * m - 1 := by rw [hm]
              _ = W * ((m - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hm1]
              _ = W * (m - 1) + (W - 1) := by rw [mul_add, mul_one]; clear * - hW4; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
        have h2 : (d_hi - 1) % W = 1 := by dsimp only [R] at hrm1; rwa [if_pos hd] at hrm1
        clear * - h1 h2 hW4; omega
      · rfl
    set T := R - 1
    have hT_eq : T = minSum Lc k := by clear * - hmin_eq; omega
    have havg : Lc.length * T ≤ k * Lc.sum := by rw [hT_eq]; exact h3_3B_minSum_mul_len_le hsc hk_le
    have hkT : k ≤ T := by
      rw [hT_eq]
      have := List.card_nsmul_le_sum (Lc.take k) 1 (fun y hy => hc1 y (List.mem_of_mem_take hy))
      rw [List.length_take, min_eq_left hk_le, smul_eq_mul, mul_one] at this; exact this
    have hT_div : W * (R / W) = T := by clear * - hdm hrm1; omega
    have hcoef : k + W * (sA - s₂ + 1) ≤ (W - 1) * (T - k) := by
      have h1 : T + W * k = W * (f₀ - 3) := by rw [← hT_div, ← mul_add, Nat.add_sub_of_le hRK]
      have h2 : W * (f₀ - 3) + W * (sA - s₂ + 1) ≤ W * T := by
        rw [← mul_add]; exact Nat.mul_le_mul_left W (by clear * - hR_eq hf₀4 hs₂_le; omega)
      have h5 : (W - 1) * (T - k) + (W - 1) * k = (W - 1) * T := by rw [← mul_add, Nat.sub_add_cancel hkT]
      have h6 : W * T = T + (W - 1) * T := by
        calc W * T = (1 + (W - 1)) * T := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
          _ = T + (W - 1) * T := by rw [add_mul, one_mul]
      have h7 : W * k = k + (W - 1) * k := by
        calc W * k = (1 + (W - 1)) * k := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
          _ = k + (W - 1) * k := by rw [add_mul, one_mul]
      clear * - h1 h2 h5 h6 h7 hW4; omega
    exact h3_3B_sB0_no_hi_of_margin (by clear * - hW4; omega) hc1 hLpos hk_le hkT havg hcoef hdiff (Or.inl hmargin)

private lemma h3_3B_sB0_c2h_diff_L {d p q sA W mB_rem rC b_used C_fixed : ℕ} {Lc : List ℕ}
    (hW4 : 4 ≤ W) (hp7 : 7 ≤ p) (hq4 : 4 ≤ q)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB_rem + Lc.length + rC = p + q - 6)
    (hbsum : (mB_rem + 2 + b_used) * W = d)
    (hcsum : Lc.sum + C_fixed = d)
    (hL_le : Lc.length ≤ Lc.sum) :
    (W - 1) * (Lc.sum - Lc.length) + (W - 1) * C_fixed + b_used * W =
      Lc.length + W * (sA + 7 + rC) := by
  have h1 : W * Lc.length + W * (mB_rem + rC + 6) = W * (p + q) := by
    have : Lc.length + (mB_rem + rC + 6) = p + q := by clear * - hcard hp7 hq4; omega
    rw [← mul_add, this]
  have h2 : W * (p + q) + W * (sA + 3) = W * d := by
    have : (p + q) + (sA + 3) = d := by clear * - hd_eq; omega
    rw [← mul_add, this]
  have h3 : W * (mB_rem + rC + 6) + b_used * W = d + W * (4 + rC) := by
    calc W * (mB_rem + rC + 6) + b_used * W = (mB_rem + 2 + b_used) * W + W * (4 + rC) := by ring
      _ = d + W * (4 + rC) := by rw [hbsum]
  have h4 : W * d = d + (W - 1) * d := by
    calc W * d = (1 + (W - 1)) * d := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
      _ = d + (W - 1) * d := by rw [add_mul, one_mul]
  have h5 : (W - 1) * Lc.sum + (W - 1) * C_fixed = (W - 1) * d := by rw [← mul_add, hcsum]
  have h6 : (W - 1) * (Lc.sum - Lc.length) + (W - 1) * Lc.length = (W - 1) * Lc.sum := by
    rw [← mul_add, Nat.sub_add_cancel hL_le]
  have h7 : W * Lc.length = Lc.length + (W - 1) * Lc.length := by
    calc W * Lc.length = (1 + (W - 1)) * Lc.length := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
      _ = Lc.length + (W - 1) * Lc.length := by rw [add_mul, one_mul]
  have h8 : W * (4 + rC) + W * (sA + 3) = W * (sA + 7 + rC) := by ring
  clear * - h1 h2 h3 h4 h5 h6 h7 h8; omega

-- ============================================================================
-- Branch B1.1: y0 < W and W + 2 <= V2 + y0 (w1Wy on q and p)
-- ============================================================================

private lemma list_sum_drop_le_sum (L : List ℕ) (n : ℕ) : (L.drop n).sum ≤ L.sum := by
  have h := congrArg List.sum (List.take_append_drop n L)
  rw [List.sum_append] at h; rw [← h]; exact Nat.le_add_left _ _

private lemma maxSum_le_sum (L : List ℕ) (k : ℕ) : maxSum L k ≤ L.sum :=
  list_sum_drop_le_sum L (L.length - k)

private lemma listMinK_zero (L : List ℕ) : listMinK L 0 = 0 := by
  cases h : L.length with
  | zero => simp [listMinK, firstGe, h]
  | succ n => simp [listMinK, firstGe, h]

private lemma listMaxK_le_length (L : List ℕ) (t : ℕ) : listMaxK L t ≤ L.length :=
  Nat.sub_le L.length _

-- ============================================================================
-- Section 6B: Branch B1 High-y0 Engines (Tri3_pos + M1_d4) and B1.3, B1.4, B1.5
-- ============================================================================

private lemma h3_3B_sB0_tri3_pick_or_fail_pos
    {d f₁ f₂ sA s₃ W V₁ V₂ V₃ u₁ u₂ z₁ z₂ mB rC1 rC2 b_hi : ℕ} {Lc : List ℕ}
    (hf₁3 : 3 ≤ f₁) (hf₂3 : 3 ≤ f₂) (hs₃_le : s₃ ≤ sA)
    (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hW4 : 4 ≤ W) (hV₁4 : 4 ≤ V₁)
    (hu₁1 : 1 ≤ u₁) (hu₂1 : 1 ≤ u₂) (hz₁1 : 1 ≤ z₁) (hz₂1 : 1 ≤ z₂)
    (hu_sum : u₁ + u₂ = 3 + s₃) (hz_sum : z₁ + z₂ = 3 + s₃) (huz_ne : u₁ ≠ z₁)
    (huz₁ : 3 ≤ u₁ + z₁) (huz₂ : 3 ≤ u₂ + z₂)
    (hu₁_lt : u₁ < W) (hu₂_lt : u₂ < W) (hz₁_lt : z₁ < V₂) (hz₂_lt : z₂ < V₃)
    (hwv_13 : 3 ≤ (W - u₁) + (V₂ - z₁)) (hwv_23 : 3 ≤ (W - u₂) + (V₃ - z₂))
    (hsc : Lc.Pairwise (· ≤ ·)) (hc1 : ∀ y ∈ Lc, 1 ≤ y)
    (hgap : maxGapOk (V₁ - 2) Lc)
    (hcard : mB + Lc.length + rC1 + rC2 = f₁ + f₂ - 6)
    (hbsum : mB * W + 3 * W = d)
    (hcsum : Lc.sum + rC1 + rC2 + V₁ + V₂ + V₃ = d)
    (hrC1_le : rC1 ≤ f₁ - 3)
    (hsh_le : W - u₁ ≤ (V₂ - z₁) + rC1)
    (hLR_gap : max (max 1 (f₁ - (W - u₁))) ((V₂ - z₁) + rC1 - (W - u₁) + 1) + 2 ≤ b_hi)
    (hbhi_s : b_hi + (W - u₁) ≤ f₁ + (sA - s₃))
    (hbhi_B : b_hi ≤ mB * W + W - 1)
    (hbhi_C : b_hi ≤ Lc.sum + V₁ - 1 + ((V₂ - z₁) + rC1 - (W - u₁)))
    (hm1_ok : ∀ d₁ w₁₂ v₁₂ : ℕ, f₁ ≤ d₁ → d₁ ≤ f₁ + (sA - s₃) → 1 ≤ w₁₂ → w₁₂ < W →
      max 1 (3 - w₁₂) ≤ v₁₂ → v₁₂ ≤ min (V₁ - 1) (V₁ + (W - w₁₂) - 3) →
      1 ≤ rC1 ∨ ((W - u₁) + 1 = V₂ - z₁ ∧ (W - u₁) - 1 ≤ d₁ - f₁) ∨
      ((V₂ - z₁) + 1 = W - u₁ ∧ (V₂ - z₁) - 1 ≤ d₁ - f₁) ∨
      (w₁₂ + 1 = v₁₂ ∧ w₁₂ - 1 ≤ d₁ - f₁) ∨ (v₁₂ + 1 = w₁₂ ∧ v₁₂ - 1 ≤ d₁ - f₁))
    (hm2_ok : ∀ d₁ w₁₂ v₁₂ : ℕ, f₁ ≤ d₁ → d₁ ≤ f₁ + (sA - s₃) → 1 ≤ w₁₂ → w₁₂ < W →
      max 1 (3 - w₁₂) ≤ v₁₂ → v₁₂ ≤ min (V₁ - 1) (V₁ + (W - w₁₂) - 3) →
      1 ≤ rC2 ∨ ((W - u₂) + 1 = V₃ - z₂ ∧ (W - u₂) - 1 ≤ (d - d₁ - (3 + s₃)) - f₂) ∨
      ((V₃ - z₂) + 1 = W - u₂ ∧ (V₃ - z₂) - 1 ≤ (d - d₁ - (3 + s₃)) - f₂) ∨
      ((W - w₁₂) + 1 = V₁ - v₁₂ ∧ (W - w₁₂) - 1 ≤ (d - d₁ - (3 + s₃)) - f₂) ∨
      ((V₁ - v₁₂) + 1 = W - w₁₂ ∧ (V₁ - v₁₂) - 1 ≤ (d - d₁ - (3 + s₃)) - f₂)) :
    let shB := W - u₁
    let shift := (V₂ - z₁) + rC1 - shB
    let K₁ := f₁ - 3 - rC1
    let b_lo := max (max 1 (f₁ - shB)) (shift + 1)
    let L := if W ∣ b_lo then b_lo + 1 else b_lo
    let R := if W ∣ b_hi then b_hi - 1 else b_hi
    (∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ V₃ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate (rC1 + rC2) 1) ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    (K₁ < L / W + listMinK Lc (L - shift - (V₁ - 1))) ∨
    (R / W + listMaxK Lc (R - shift) < K₁) ∨
    (R % W = 1 ∧ R / W ≤ K₁ ∧ R / W ≤ mB ∧ K₁ - R / W ≤ Lc.length ∧
      minSum Lc (K₁ - R / W) + 1 = R - shift) ∨
    (L % W = W - 1 ∧ L / W ≤ K₁ ∧ L / W ≤ mB ∧ K₁ - L / W ≤ Lc.length ∧
      maxSum Lc (K₁ - L / W) + V₁ - 1 = L - shift) ∨
    (∃ a k, 1 ≤ a ∧ a ≤ mB ∧ k < Lc.length ∧ a + k = K₁ ∧ L < a * W ∧ a * W < R ∧
      maxSum Lc k + V₁ - 1 ≤ a * W - shift ∧ a * W - shift ≤ minSum Lc (k + 1) + 1) := by
  intro shB shift K₁ b_lo L R
  have hW3 : 3 ≤ W := by clear * - hW4; omega
  have hV₁3 : 3 ≤ V₁ := by clear * - hV₁4; omega
  have hblo_1 : 1 ≤ b_lo := le_trans (le_max_left 1 _) (le_max_left _ _)
  have hblo_f : f₁ - shB ≤ b_lo := le_trans (le_max_right 1 _) (le_max_left _ _)
  have hblo_sh : shift + 1 ≤ b_lo := le_max_right _ _
  have hL_ge : b_lo ≤ L := by dsimp only [L]; split_ifs <;> (clear * -; omega)
  have hR_le : R ≤ b_hi := by dsimp only [R]; split_ifs <;> (clear * -; omega)
  have hLR : L ≤ R := by dsimp only [L, R]; split_ifs <;> (clear * - hLR_gap; omega)
  have hndL : ¬ (W ∣ L) := by
    dsimp only [L]; split_ifs with hd
    · intro h1; have hsub := Nat.dvd_sub h1 hd; rw [Nat.add_sub_cancel_left] at hsub
      have := Nat.le_of_dvd (by decide) hsub; clear * - this hW3; omega
    · exact hd
  have hndR : ¬ (W ∣ R) := by
    dsimp only [R]; split_ifs with hd
    · intro h1; have hsub := Nat.dvd_sub hd h1
      have hpos : 1 ≤ b_hi := by clear * - hblo_1 hLR_gap; omega
      rw [Nat.sub_sub_self hpos] at hsub
      have := Nat.le_of_dvd (by decide) hsub; clear * - this hW3; omega
    · exact hd
  have hpt : ∀ t, b_lo ≤ t → t ≤ b_hi → ¬ (W ∣ t) →
      t / W ≤ K₁ → t / W ≤ mB → K₁ - t / W ≤ Lc.length →
      minSum Lc (K₁ - t / W) + max 1 (3 - t % W) ≤ t - shift →
      t - shift ≤ maxSum Lc (K₁ - t / W) + min (V₁ - 1) (V₁ + (W - t % W) - 3) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = W ::ₘ W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
        fullCycleType z = V₁ ::ₘ V₂ ::ₘ V₃ ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate (rC1 + rC2) 1) ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro t ht1 ht2 hnd haK hamB hkc hml hmg
    set a₁ := t / W; set w₁₂ := t % W; set d₁ := t + shB
    have hw1 : 1 ≤ w₁₂ := by have : t % W ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h); clear * - this; omega
    have hwlt : w₁₂ < W := Nat.mod_lt t (by clear * - hW3; omega)
    have hdiv : a₁ * W + w₁₂ = t := by have := Nat.div_add_mod t W; rw [mul_comm] at this; exact this
    have hv_le : max 1 (3 - w₁₂) ≤ min (V₁ - 1) (V₁ + (W - w₁₂) - 3) := by clear * - hw1 hwlt hW4 hV₁4; omega
    have hd1_lo : f₁ ≤ d₁ := by clear * - ht1 hblo_f; omega
    have hd1_hi : d₁ ≤ f₁ + (sA - s₃) := by clear * - ht2 hbhi_s; omega
    have hk1_le : a₁ + 0 + 0 + rC1 ≤ f₁ - 3 := by clear * - haK hrC1_le; omega
    have hkc_eq : f₁ - 3 - (a₁ + 0 + 0 + rC1) = K₁ - a₁ := by dsimp only [K₁]; clear * - hrC1_le hf₁3; omega
    have hct_eq : d₁ - (V₂ - z₁) - rC1 = t - shift := by clear * - hsh_le ht1 hblo_sh; omega
    have hstep : d₁ - (V₂ - z₁) - rC1 - min (V₁ - 1) (V₁ + (W - w₁₂) - 3) ≤
        minSum Lc (f₁ - 3 - (a₁ + 0 + 0 + rC1)) ∨
        maxSum Lc (f₁ - 3 - (a₁ + 0 + 0 + rC1)) ≤
        d₁ - (V₂ - z₁) - rC1 - max 1 (3 - w₁₂) ∨
        maxGapOk (min (V₁ - 1) (V₁ + (W - w₁₂) - 3) - max 1 (3 - w₁₂) + 1) Lc := by
      have hgw : V₁ - 2 ≤ min (V₁ - 1) (V₁ + (W - w₁₂) - 3) - max 1 (3 - w₁₂) + 1 := by
        clear * - hw1 hwlt hW4 hV₁4; omega
      exact Or.inr (Or.inr (fun i hi => le_trans (hgap i hi) (Nat.add_le_add_left hgw Lc[i])))
    have hres := h3_3B_tri3_driver (d := d) (f₁ := f₁) (f₂ := f₂) (sA := sA) (s₃ := s₃)
      (W := W) (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) (u₁ := u₁) (u₂ := u₂) (z₁ := z₁) (z₂ := z₂)
      (mB := mB) (sB_av := 0) (rB1 := 0) (rB2 := 0) (rC1 := rC1) (rC2 := rC2)
      (d₁ := d₁) (a₁ := a₁) (b₁ := 0) (w₁₂ := w₁₂)
      (v_lo := max 1 (3 - w₁₂)) (v_hi := min (V₁ - 1) (V₁ + (W - w₁₂) - 3)) (Lc := Lc)
      hf₁3 hf₂3 hs₃_le hd_eq hW3 hV₁3 hu₁1 hu₂1 hz₁1 hz₂1 hu_sum hz_sum huz_ne huz₁ huz₂
      hu₁_lt hu₂_lt hz₁_lt hz₂_lt hwv_13 hwv_23 hsc hc1
      (by clear * - hcard; omega) (by clear * - hbsum; omega) hcsum
      hd1_lo hd1_hi hamB le_rfl hk1_le (by rw [hkc_eq]; exact hkc) hw1 hwlt
      (by clear * - hdiv; omega) le_rfl hv_le le_rfl
      (by rw [hkc_eq]; clear * - hml hct_eq hsh_le ht1 hblo_sh; omega)
      (by rw [hkc_eq]; clear * - hmg hct_eq hsh_le ht1 hblo_sh; omega)
      hstep
      (fun v₁₂ h1 h2 => by simpa using hm1_ok d₁ w₁₂ v₁₂ hd1_lo hd1_hi hw1 hwlt h1 h2)
      (fun v₁₂ h1 h2 => by simpa using hm2_ok d₁ w₁₂ v₁₂ hd1_lo hd1_hi hw1 hwlt h1 h2)
    simpa using hres
  set loF : ℕ → ℕ := fun t => t / W + listMinK Lc (t - shift - (V₁ - 1))
  set hiF : ℕ → ℕ := fun t => t / W + listMaxK Lc (t - shift)
  by_cases hlo_bad : K₁ < loF L
  · exact Or.inr (Or.inl hlo_bad)
  by_cases hhi_bad : hiF R < K₁
  · exact Or.inr (Or.inr (Or.inl hhi_bad))
  have hloL : loF L ≤ K₁ := by clear * - hlo_bad; omega
  have hhiR : K₁ ≤ hiF R := by clear * - hhi_bad; omega
  have hstep : ∀ t, L ≤ t → t < R → ¬ (W ∣ t) → ¬ (W ∣ (t + 1)) → loF (t + 1) ≤ hiF t + 1 := by
    intro t htL htR hnd1 hnd2
    have hdiv_eq : (t + 1) / W = t / W := by
      have hm1 : t % W < W - 1 := by
        have hlt := Nat.mod_lt t (y := W) (by clear * - hW3; omega)
        have hne : (t + 1) % W ≠ 0 := fun h => hnd2 (Nat.dvd_of_mod_eq_zero h)
        have : (t + 1) % W = (t % W + 1) % W := by
          rw [Nat.add_mod, show 1 % W = 1 from Nat.mod_eq_of_lt (by clear * - hW3; omega)]
        by_contra hge
        have heq : t % W = W - 1 := by clear * - hlt hge; omega
        rw [heq, show W - 1 + 1 = W by clear * - hW3; omega, Nat.mod_self] at this
        exact hne this
      have hdm := Nat.div_add_mod t W
      have : t + 1 = W * (t / W) + (t % W + 1) := by clear * - hdm; omega
      rw [this, Nat.mul_add_div (by clear * - hW3; omega),
        show (t % W + 1) / W = 0 from Nat.div_eq_of_lt (by clear * - hm1 hW3; omega), add_zero]
    have ht_lo : shift + 1 ≤ t := le_trans hblo_sh (le_trans hL_ge htL)
    have ht_pos : 1 ≤ t - shift := by clear * - ht_lo; omega
    have ht_hi : t - shift < Lc.sum + V₁ - 1 := by clear * - htR hR_le hbhi_C ht_lo; omega
    have h1 := listMinK_succ_le_listMaxK_succ (L := Lc) (V₁ := V₁) (t := t - shift) hsc hV₁3 ht_pos ht_hi
    dsimp only [loF, hiF]; rw [hdiv_eq]
    have heq : t + 1 - shift - (V₁ - 1) = (t - shift + 1) - (V₁ - 1) := by clear * - ht_lo; omega
    rw [heq]; clear * - h1; omega
  rcases c1_gc_discrete_ivt_skip_mul_or_jump (W := W) (L := L) (R := R) (K := K₁) loF hiF
      (by clear * - hW3; omega) hLR hndL hndR hloL hhiR hstep with
    ⟨t, htL, htR, hnd, hlot, hhit⟩ | ⟨t_j, hLt, htR, hdvd, hlo_post, hhi_pre⟩
  · have ht_lo : b_lo ≤ t := le_trans hL_ge htL
    have ht_hi : t ≤ b_hi := le_trans htR hR_le
    have haK : t / W ≤ K₁ := by dsimp only [loF] at hlot; clear * - hlot; omega
    have hamB : t / W ≤ mB := by
      have : t < (mB + 1) * W := by rw [add_mul, one_mul]; clear * - ht_hi hbhi_B hW3; omega
      have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this); clear * - this; omega
    have hct_le : t - shift - (V₁ - 1) ≤ Lc.sum := by clear * - ht_hi hbhi_C ht_lo hblo_sh; omega
    have hpos : 1 ≤ t - shift := by clear * - ht_lo hblo_sh; omega
    have hkc_le : K₁ - t / W ≤ Lc.length := by
      have h2 : K₁ - t / W ≤ listMaxK Lc (t - shift) := by dsimp only [hiF] at hhit; clear * - hhit; omega
      exact le_trans h2 (listMaxK_le_length Lc (t - shift))
    have hmg_raw : t - shift ≤ maxSum Lc (K₁ - t / W) + (V₁ - 1) := by
      have h1 : listMinK Lc (t - shift - (V₁ - 1)) ≤ K₁ - t / W := by dsimp only [loF] at hlot; clear * - hlot; omega
      have h2 := (listMinK_le_iff hct_le hkc_le).mp h1; clear * - h2; omega
    have hml_raw : minSum Lc (K₁ - t / W) + 1 ≤ t - shift := by
      have h1 : K₁ - t / W ≤ listMaxK Lc (t - shift) := by dsimp only [hiF] at hhit; clear * - hhit; omega
      exact (listMaxK_ge_iff hpos hkc_le).mp h1
    have hmod_pos : 1 ≤ t % W := by have : t % W ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h); clear * - this; omega
    have hmod_lt : t % W < W := Nat.mod_lt t (by clear * - hW3; omega)
    by_cases hhit_t : minSum Lc (K₁ - t / W) + max 1 (3 - t % W) ≤ t - shift ∧
        t - shift ≤ maxSum Lc (K₁ - t / W) + min (V₁ - 1) (V₁ + (W - t % W) - 3)
    · exact Or.inl (hpt t ht_lo ht_hi hnd haK hamB hkc_le hhit_t.1 hhit_t.2)
    · by_cases hcase1 : t % W = 1 ∧ minSum Lc (K₁ - t / W) + 1 = t - shift
      · by_cases ht_eqR : t = R
        · subst ht_eqR; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hcase1.1, haK, hamB, hkc_le, hcase1.2⟩)))
        · have ht1_le : t + 1 ≤ b_hi := by clear * - htR ht_eqR hR_le; omega
          have ht1_lo : b_lo ≤ t + 1 := by clear * - ht_lo; omega
          have hdiv1 : (t + 1) / W = t / W := by
            have hdm := Nat.div_add_mod t W; rw [hcase1.1] at hdm
            have : t + 1 = W * (t / W) + 2 := by clear * - hdm; omega
            rw [this, Nat.mul_add_div (by clear * - hW3; omega),
              show 2 / W = 0 from Nat.div_eq_of_lt (by clear * - hW3; omega), add_zero]
          have hmod1 : (t + 1) % W = 2 := by
            have hdm := Nat.div_add_mod t W; rw [hcase1.1] at hdm
            have : t + 1 = W * (t / W) + 2 := by clear * - hdm; omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW3; omega)]
          have hnd1 : ¬ (W ∣ (t + 1)) := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; clear * - this hmod1; omega
          have hml1 : minSum Lc (K₁ - (t + 1) / W) + max 1 (3 - (t + 1) % W) ≤ (t + 1) - shift := by
            rw [hdiv1, hmod1]; clear * - hcase1 hpos; omega
          have hmg1 : (t + 1) - shift ≤ maxSum Lc (K₁ - (t + 1) / W) + min (V₁ - 1) (V₁ + (W - (t + 1) % W) - 3) := by
            rw [hdiv1, hmod1]; have hmm := minSum_le_maxSum hsc hkc_le; clear * - hmm hcase1 hpos hW4 hV₁4; omega
          exact Or.inl (hpt (t + 1) ht1_lo ht1_le hnd1 (by rw [hdiv1]; exact haK) (by rw [hdiv1]; exact hamB)
            (by rw [hdiv1]; exact hkc_le) hml1 hmg1)
      · have hcase2 : t % W = W - 1 ∧ maxSum Lc (K₁ - t / W) + V₁ - 1 = t - shift := by
          clear * - hhit_t hcase1 hml_raw hmg_raw hmod_pos hmod_lt hW4 hV₁4; omega
        by_cases ht_eqL : t = L
        · subst ht_eqL; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hcase2.1, haK, hamB, hkc_le, hcase2.2⟩))))
        · have ht1_lo : b_lo ≤ t - 1 := by clear * - htL ht_eqL hL_ge; omega
          have ht1_hi : t - 1 ≤ b_hi := by clear * - ht_hi; omega
          have hdiv1 : (t - 1) / W = t / W := by
            have hdm := Nat.div_add_mod t W; rw [hcase2.1] at hdm
            have : t - 1 = W * (t / W) + (W - 2) := by clear * - hdm hW3; omega
            rw [this, Nat.mul_add_div (by clear * - hW3; omega),
              show (W - 2) / W = 0 from Nat.div_eq_of_lt (by clear * - hW3; omega), add_zero]
          have hmod1 : (t - 1) % W = W - 2 := by
            have hdm := Nat.div_add_mod t W; rw [hcase2.1] at hdm
            have : t - 1 = W * (t / W) + (W - 2) := by clear * - hdm hW3; omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW3; omega)]
          have hnd1 : ¬ (W ∣ (t - 1)) := by intro hd; have := Nat.mod_eq_zero_of_dvd hd; clear * - this hmod1 hW3; omega
          have hml1 : minSum Lc (K₁ - (t - 1) / W) + max 1 (3 - (t - 1) % W) ≤ (t - 1) - shift := by
            rw [hdiv1, hmod1]; have hmm := minSum_le_maxSum hsc hkc_le; clear * - hmm hcase2 hpos hW4 hV₁4; omega
          have hmg1 : (t - 1) - shift ≤ maxSum Lc (K₁ - (t - 1) / W) + min (V₁ - 1) (V₁ + (W - (t - 1) % W) - 3) := by
            rw [hdiv1, hmod1]; clear * - hcase2 hpos hW4 hV₁4; omega
          exact Or.inl (hpt (t - 1) ht1_lo ht1_hi hnd1 (by rw [hdiv1]; exact haK) (by rw [hdiv1]; exact hamB)
            (by rw [hdiv1]; exact hkc_le) hml1 hmg1)
  · rcases hdvd with ⟨a, ha_eq⟩
    have ht_eq : t_j = a * W := by rw [ha_eq, mul_comm]
    subst ht_eq
    have ha1 : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by clear * - h0; omega
      rw [ha0, zero_mul] at hLt; clear * - hLt hL_ge hblo_1; omega
    have hLa : L < a * W := hLt
    have haR : a * W < R := htR
    have hamB : a ≤ mB := by
      have : a * W < (mB + 1) * W := by rw [add_mul, one_mul]; clear * - haR hR_le hbhi_B hW3; omega
      have hdiv := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
      rw [Nat.mul_div_cancel a (by clear * - hW3; omega)] at hdiv; clear * - hdiv; omega
    have hdiv_pre : (a * W - 1) / W = a - 1 := by
      have : a * W - 1 = W * (a - 1) + (W - 1) := by
        calc a * W - 1 = ((a - 1) + 1) * W - 1 := by rw [Nat.sub_add_cancel ha1]
          _ = W * (a - 1) + (W - 1) := by rw [add_mul, one_mul, mul_comm]; clear * - hW3; omega
      rw [this, Nat.mul_add_div (by clear * - hW3; omega), Nat.div_eq_of_lt (by clear * - hW3; omega), add_zero]
    have hdiv_post : (a * W + 1) / W = a := by
      rw [mul_comm, Nat.mul_add_div (by clear * - hW3; omega), Nat.div_eq_of_lt (by clear * - hW3; omega), add_zero]
    dsimp only [hiF] at hhi_pre; rw [hdiv_pre] at hhi_pre
    dsimp only [loF] at hlo_post; rw [hdiv_post] at hlo_post
    have haK : a ≤ K₁ := by clear * - hhi_pre; omega
    set k := K₁ - a
    have hlt_k : k < Lc.length := by
      have hmin_gt : k < listMinK Lc (a * W + 1 - shift - (V₁ - 1)) := by clear * - hlo_post haK; omega
      exact lt_of_lt_of_le hmin_gt (listMinK_le_length _ _)
    have ha_sh : shift + 2 ≤ a * W := by clear * - hLa hL_ge hblo_sh; omega
    have hmax_bound : maxSum Lc k + V₁ - 1 ≤ a * W - shift := by
      have hmin_gt : k < listMinK Lc (a * W + 1 - shift - (V₁ - 1)) := by clear * - hlo_post haK; omega
      have hnot : ¬ (listMinK Lc (a * W + 1 - shift - (V₁ - 1)) ≤ k) := by clear * - hmin_gt; omega
      have hct_le : a * W + 1 - shift - (V₁ - 1) ≤ Lc.sum := by clear * - haR hR_le hbhi_C ha_sh; omega
      have hnot2 : ¬ (a * W + 1 - shift - (V₁ - 1) ≤ maxSum Lc k) :=
        fun h => hnot ((listMinK_le_iff hct_le (le_of_lt hlt_k)).mpr h)
      clear * - hnot2 ha_sh hV₁4; omega
    have hmin_bound : a * W - shift ≤ minSum Lc (k + 1) + 1 := by
      have hmax_lt : listMaxK Lc (a * W - 1 - shift) < k + 1 := by clear * - hhi_pre haK ha1; omega
      have hnot : ¬ (k + 1 ≤ listMaxK Lc (a * W - 1 - shift)) := by clear * - hmax_lt; omega
      have hpos : 1 ≤ a * W - 1 - shift := by clear * - ha_sh; omega
      have hnot2 : ¬ (minSum Lc (k + 1) + 1 ≤ a * W - 1 - shift) :=
        fun h => hnot ((listMaxK_ge_iff hpos hlt_k).mpr h)
      clear * - hnot2 ha_sh; omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, k, ha1, hamB, hlt_k, by clear * - haK; omega,
      hLa, haR, hmax_bound, hmin_bound⟩))))

private lemma h3_3B_sB0_tri3_pos_no_hi_sA
    {d W f₀ f₁ sA s₃ shB shift mB_tri C_fixed : ℕ} {Lc : List ℕ}
    (hW4 : 4 ≤ W) (hf₀4 : 4 ≤ f₀) (hf₁4 : 4 ≤ f₁) (hsA_ge : s₃ + shB + 1 ≤ sA)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hcard : mB_tri + Lc.length + 1 = f₀ + f₁ - 6)
    (hbsum : mB_tri * W + 3 * W = d)
    (hcsum : Lc.sum + C_fixed = d)
    (hsc : Lc.Pairwise (· ≤ ·)) (hc2 : ∀ y ∈ Lc, 2 ≤ y)
    (hsh_lt : shift + 2 ≤ f₀ + sA - (s₃ + shB))
    (hmargin : W * (s₃ + shB + 5) + (W - 1) * shift < (W - 1) * C_fixed + 1)
    (hf1_bnd : W + (s₃ + shB) + 3 < (W - 1) * f₁)
    (hhi_or_tr :
      let b_hi := f₀ + sA - (s₃ + shB)
      let R := if W ∣ b_hi then b_hi - 1 else b_hi
      (R / W + listMaxK Lc (R - shift) < f₀ - 4) ∨
      (R % W = 1 ∧ R / W ≤ f₀ - 4 ∧ f₀ - 4 - R / W ≤ Lc.length ∧
        minSum Lc (f₀ - 4 - R / W) + 1 = R - shift)) : False := by
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => le_trans (by decide) (hc2 y hy)
  dsimp only at hhi_or_tr
  set b_hi := f₀ + sA - (s₃ + shB) with hb_hi_def
  set R := if W ∣ b_hi then b_hi - 1 else b_hi with hR_def
  change (R / W + listMaxK Lc (R - shift) < f₀ - 4) ∨
    (R % W = 1 ∧ R / W ≤ f₀ - 4 ∧ f₀ - 4 - R / W ≤ Lc.length ∧
      minSum Lc (f₀ - 4 - R / W) + 1 = R - shift) at hhi_or_tr
  have hR_ge : b_hi - 1 ≤ R := by rw [hR_def]; split_ifs <;> (clear * -; omega)
  have hR_pos : 1 ≤ R - shift := by clear * - hR_ge hsh_lt; omega
  have hdm : W * (R / W) + R % W = R := Nat.div_add_mod R W
  have hmod_lt : R % W < W := Nat.mod_lt R (by clear * - hW4; omega)
  have h2L : 2 * Lc.length ≤ Lc.sum := by
    have := List.card_nsmul_le_sum Lc 2 hc2; simpa [smul_eq_mul, mul_comm] using this
  have hL_le : Lc.length ≤ Lc.sum := by clear * - h2L; omega
  have hdiff_eq : (W - 1) * (Lc.sum - Lc.length) + (W - 1) * C_fixed + W = Lc.length + W * (sA + 8) := by
    have h1 : W * Lc.length + W * (mB_tri + 7) = W * (f₀ + f₁) := by
      have : Lc.length + (mB_tri + 7) = f₀ + f₁ := by clear * - hcard hf₀4 hf₁4; omega
      rw [← mul_add, this]
    have h2 : W * (f₀ + f₁) + W * (sA + 3) = W * d := by
      have : (f₀ + f₁) + (sA + 3) = d := by clear * - hd_eq; omega
      rw [← mul_add, this]
    have h3 : W * (mB_tri + 7) + W = d + 5 * W := by
      calc W * (mB_tri + 7) + W = (mB_tri * W + 3 * W) + 5 * W := by ring
        _ = d + 5 * W := by rw [hbsum]
    have h4 : W * d = d + (W - 1) * d := by
      calc W * d = (1 + (W - 1)) * d := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
        _ = d + (W - 1) * d := by rw [add_mul, one_mul]
    have h5 : (W - 1) * Lc.sum + (W - 1) * C_fixed = (W - 1) * d := by rw [← mul_add, hcsum]
    have h6 : (W - 1) * (Lc.sum - Lc.length) + (W - 1) * Lc.length = (W - 1) * Lc.sum := by
      rw [← mul_add, Nat.sub_add_cancel hL_le]
    have h7 : W * Lc.length = Lc.length + (W - 1) * Lc.length := by
      calc W * Lc.length = (1 + (W - 1)) * Lc.length := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
        _ = Lc.length + (W - 1) * Lc.length := by rw [add_mul, one_mul]
    have h8 : 5 * W + W * (sA + 3) = W * (sA + 8) := by ring
    clear * - h1 h2 h3 h4 h5 h6 h7 h8; omega
  have hdiff : (W - 1) * (Lc.sum - Lc.length) ≤ Lc.length + (W * (sA + 8) - (W - 1) * C_fixed - W) := by
    clear * - hdiff_eq; omega
  set A_val := W * (sA + 3) + 1 - W * (s₃ + shB + 1) - (W - 1) * shift
  have hA_nonneg : W * (s₃ + shB + 1) + (W - 1) * shift ≤ W * (sA + 3) := by
    have h1 : W * (sA + 8) = W * (sA + 7) + W := by ring
    have h1b : W * (sA + 7) = W * (sA + 3) + 4 * W := by ring
    have h1c : W * (s₃ + shB + 5) = W * (s₃ + shB + 1) + 4 * W := by ring
    have h2L' : Lc.length ≤ (W - 1) * (Lc.sum - Lc.length) := by
      have : 1 * (Lc.sum - Lc.length) ≤ (W - 1) * (Lc.sum - Lc.length) :=
        Nat.mul_le_mul_right _ (by clear * - hW4; omega)
      rw [one_mul] at this; clear * - this h2L; omega
    have h3 : (W - 1) * C_fixed ≤ W * (sA + 7) := by clear * - hdiff_eq h1 h2L'; omega
    clear * - h1b h1c h3 hmargin; omega
  have hBA : W * (sA + 8) - (W - 1) * C_fixed - W < A_val := by
    have h1 : W * (sA + 8) = W * (sA + 7) + W := by ring
    have h1b : W * (sA + 7) = W * (sA + 3) + 4 * W := by ring
    have h1c : W * (s₃ + shB + 5) = W * (s₃ + shB + 1) + 4 * W := by ring
    clear * - h1 h1b h1c hA_nonneg hmargin; omega
  rcases hhi_or_tr with hhi | ⟨hrm1, hRK, hk_le, hmin_eq⟩
  · set k := listMaxK Lc (R - shift) + 1
    have hRk_le : R / W + k ≤ f₀ - 4 := by clear * - hhi; omega
    by_cases hk_gt : Lc.length < k
    · have hRW_le : R / W + f₁ ≤ mB_tri + 3 := by clear * - hRk_le hk_gt hcard hf₀4 hf₁4; omega
      have h1 : W * (R / W) + W * f₁ ≤ W * (mB_tri + 3) := by rw [← mul_add]; exact Nat.mul_le_mul_left W hRW_le
      have h2 : W * (mB_tri + 3) = d := by rw [← hbsum]; ring
      have h3 : d ≤ R + f₁ + (s₃ + shB) + 4 := by clear * - hR_ge hd_eq hsA_ge; omega
      have h4 : R ≤ W * (R / W) + (W - 1) := by clear * - hdm hmod_lt; omega
      have h5 : W * f₁ = f₁ + (W - 1) * f₁ := by
        calc W * f₁ = (1 + (W - 1)) * f₁ := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
          _ = f₁ + (W - 1) * f₁ := by rw [add_mul, one_mul]
      clear * - h1 h2 h3 h4 h5 hf1_bnd hW4; omega
    · have hk_le_L : k ≤ Lc.length := by clear * - hk_gt; omega
      have hLpos : 1 ≤ Lc.length := by clear * - hk_le_L; omega
      have hmin_ge : R - shift ≤ minSum Lc k := by
        have hnot : ¬ (k ≤ listMaxK Lc (R - shift)) := by clear * -; omega
        by_contra hlt; exact hnot ((listMaxK_ge_iff hR_pos hk_le_L).mpr (by clear * - hlt; omega))
      have havg : Lc.length * (R - shift) ≤ k * Lc.sum :=
        le_trans (Nat.mul_le_mul_left Lc.length hmin_ge) (h3_3B_minSum_mul_len_le hsc hk_le_L)
      have hkT : k ≤ R - shift := by
        have hk1_le : k - 1 ≤ Lc.length := by clear * - hk_le_L; omega
        have h1 : minSum Lc (k - 1) + 1 ≤ R - shift :=
          (listMaxK_ge_iff hR_pos hk1_le).mp (by clear * -; omega)
        have h2 := List.card_nsmul_le_sum (Lc.take (k - 1)) 1 (fun y hy => hc1 y (List.mem_of_mem_take hy))
        rw [List.length_take, min_eq_left hk1_le, smul_eq_mul, mul_one] at h2
        change k - 1 ≤ minSum Lc (k - 1) at h2; clear * - h1 h2; omega
      have hcoef : k + A_val ≤ (W - 1) * ((R - shift) - k) := by
        have h1 : W * (R / W) + W * k ≤ W * (f₀ - 4) := by rw [← mul_add]; exact Nat.mul_le_mul_left W hRk_le
        have h2 : R + W * k + 1 ≤ W * (f₀ - 3) := by
          have : W * (f₀ - 4) + W = W * (f₀ - 3) := by rw [← mul_add_one]; congr 1; clear * - hf₀4; omega
          clear * - h1 hdm hmod_lt this hW4; omega
        have h3 : W * (f₀ + sA) ≤ W * R + W * (s₃ + shB + 1) := by
          rw [← mul_add]; exact Nat.mul_le_mul_left W (by clear * - hR_ge hsA_ge; omega)
        have h4 : W * (f₀ + sA) = W * (f₀ - 3) + W * (sA + 3) := by
          rw [← mul_add]; congr 1; clear * - hf₀4; omega
        have h6 : (W - 1) * ((R - shift) - k) + (W - 1) * k + (W - 1) * shift = (W - 1) * R := by
          rw [← mul_add, Nat.sub_add_cancel hkT, ← mul_add, Nat.sub_add_cancel (by clear * - hR_pos; omega)]
        have h7 : W * R = R + (W - 1) * R := by
          calc W * R = (1 + (W - 1)) * R := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
            _ = R + (W - 1) * R := by rw [add_mul, one_mul]
        have h8 : W * k = k + (W - 1) * k := by
          calc W * k = (1 + (W - 1)) * k := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
            _ = k + (W - 1) * k := by rw [add_mul, one_mul]
        dsimp only [A_val]; clear * - h2 h3 h4 h6 h7 h8 hA_nonneg; omega
      exact h3_3B_sB0_no_hi_of_margin (by clear * - hW4; omega) hc1 hLpos hk_le_L hkT havg hcoef hdiff (Or.inl hBA)
  · have hR_eq : R = b_hi := by
      rw [hR_def]; split_ifs with hd
      · exfalso
        have hm1 : (b_hi - 1) % W = W - 1 := by
          rcases hd with ⟨m, hm⟩
          have hm1' : 1 ≤ m := by
            by_contra h0; have : m = 0 := by clear * - h0; omega
            rw [this, mul_zero] at hm; clear * - hm hsh_lt; omega
          have : b_hi - 1 = W * (m - 1) + (W - 1) := by
            calc b_hi - 1 = W * m - 1 := by rw [hm]
              _ = W * ((m - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hm1']
              _ = W * (m - 1) + (W - 1) := by rw [mul_add, mul_one]; clear * - hW4; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
        have hm2' := hrm1; rw [hR_def, if_pos hd] at hm2'; clear * - hm1 hm2' hW4; omega
      · rfl
    by_cases hL0 : Lc.length = 0
    · have hk0 : f₀ - 4 - R / W = 0 := by clear * - hk_le hL0; omega
      rw [hk0, minSum, List.take_zero, List.sum_nil] at hmin_eq
      have : R - shift ≥ 2 := by rw [hR_eq]; clear * - hsh_lt; omega
      clear * - hmin_eq this; omega
    have hLpos : 1 ≤ Lc.length := by clear * - hL0; omega
    set k := f₀ - 4 - R / W
    set T := R - shift - 1
    have hT_eq : T = minSum Lc k := by clear * - hmin_eq; omega
    have havg : Lc.length * T ≤ k * Lc.sum := by rw [hT_eq]; exact h3_3B_minSum_mul_len_le hsc hk_le
    have hkT : k ≤ T := by
      rw [hT_eq]
      have := List.card_nsmul_le_sum (Lc.take k) 1 (fun y hy => hc1 y (List.mem_of_mem_take hy))
      rw [List.length_take, min_eq_left hk_le, smul_eq_mul, mul_one] at this; exact this
    have hR1 : W * (R / W) = R - 1 := by clear * - hdm hrm1; omega
    have hcoef : k + A_val ≤ (W - 1) * (T - k) := by
      have h1 : (R - 1) + W * k = W * (f₀ - 4) := by rw [← hR1, ← mul_add, Nat.add_sub_of_le hRK]
      have h2 : W * (f₀ + sA) = W * (R - 1) + W * (s₃ + shB + 1) := by
        rw [← mul_add]; congr 1; clear * - hR_eq hsA_ge hsh_lt; omega
      have h3 : W * (f₀ + sA) = W * (f₀ - 4) + W * (sA + 4) := by
        rw [← mul_add]; congr 1; clear * - hf₀4; omega
      have h4 : W * (sA + 4) = W * (sA + 3) + W := by ring
      have h6 : (W - 1) * (T - k) + (W - 1) * k + (W - 1) * shift = (W - 1) * (R - 1) := by
        rw [← mul_add, Nat.sub_add_cancel hkT, ← mul_add]
        congr 1; clear * - hR_eq hsh_lt; omega
      have h7 : W * (R - 1) = (R - 1) + (W - 1) * (R - 1) := by
        calc W * (R - 1) = (1 + (W - 1)) * (R - 1) := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
          _ = (R - 1) + (W - 1) * (R - 1) := by rw [add_mul, one_mul]
      have h8 : W * k = k + (W - 1) * k := by
        calc W * k = (1 + (W - 1)) * k := by rw [Nat.add_sub_of_le (by clear * - hW4; omega)]
          _ = k + (W - 1) * k := by rw [add_mul, one_mul]
      dsimp only [A_val]; clear * - h1 h2 h3 h4 h6 h7 h8 hW4 hA_nonneg; omega
    exact h3_3B_sB0_no_hi_of_margin (by clear * - hW4; omega) hc1 hLpos hk_le hkT havg hcoef hdiff (Or.inl hBA)

private lemma h3_3B_sB0_B1_apply_M1_d4_easy {d p q f₀ f₂ sA W mB V₁ V₂ hV pV a : ℕ}
    {Lc_all s₁ s₂ : Multiset ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p) (hW4 : 4 ≤ W) (_hmB1 : 1 ≤ mB)
    (hV24 : 4 ≤ V₂) (hV21 : V₂ ≤ V₁)
    (hfp : (f₀ = q ∧ f₂ = p) ∨ (f₀ = p ∧ f₂ = q))
    (hVp : (hV = V₁ ∧ pV = V₂) ∨ (hV = V₂ ∧ pV = V₁))
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + Lc_all.card + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lc_all.sum + 1 + V₁ + V₂ = d)
    (hLc_pos : ∀ y ∈ Lc_all, 2 ≤ y)
    (ha1 : 1 ≤ a) (ha_mB : a ≤ mB)
    (hhV_le : hV ≤ a * W + 1)
    (hd0_lo : f₀ ≤ a * W - 1) (hd0_hi : a * W + 3 + f₂ ≤ d)
    (hsplit : s₁ + s₂ = Lc_all)
    (hs1_card : a + s₁.card = f₀ - 3)
    (hs1_sum : s₁.sum = a * W + 1 - hV)
    (hne : W - 3 ≠ pV - 1)
    (hgcd_ok : ∀ g : ℕ, g ∣ W → g ∣ Int.natAbs ((W - 3 : ℤ) - (pV - 1 : ℤ)) →
      (∀ y ∈ s₂, g ∣ y) → g * (mB - (a - 1) + s₂.card) ≤
        (d - (a * W - 1) - 4) - min (W - 3) (pV - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (Lc_all + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hf04 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
  have hf24 : 4 ≤ f₂ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
  have hdeq' : f₀ + f₂ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
  have hhV4 : 4 ≤ hV := by rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hV24 hV21 <;> omega
  have hpV4 : 4 ≤ pV := by rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hV24 hV21 <;> omega
  have hVsum : hV + pV = V₁ + V₂ := by rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * -; omega)
  have hs_card : s₁.card + s₂.card = Lc_all.card := by have := congrArg Multiset.card hsplit; simpa using this
  have hs_sum : s₁.sum + s₂.sum = Lc_all.sum := by have := congrArg Multiset.sum hsplit; simpa using this
  have hB_eq : (W - 3) + (mB - (a - 1)) * W = d - (a * W - 1) - 4 := by
    have hmul : (a - 1) * W + (mB - (a - 1)) * W = mB * W := by
      rw [← add_mul, Nat.add_sub_of_le (by clear * - ha1 ha_mB; omega)]
    have haW : (a - 1) * W + W = a * W := by
      calc (a - 1) * W + W = ((a - 1) + 1) * W := by rw [add_mul, one_mul]
        _ = a * W := by rw [Nat.sub_add_cancel ha1]
    clear * - hmul haW hbsum hd0_hi hW4 ha1; omega
  have haW4 : 4 ≤ a * W := by
    calc 4 ≤ 1 * W := by rw [one_mul]; exact hW4
      _ ≤ a * W := Nat.mul_le_mul_right W ha1
  have hC_eq : (pV - 1) + s₂.sum = d - (a * W - 1) - 4 := by
    clear * - hcsum hs_sum hs1_sum hVsum hhV_le hd0_hi hpV4 haW4; omega
  have ht2 : HasMultiTreeEdgeAt (d - (a * W - 1) - 4)
      ((W - 3) ::ₘ Multiset.replicate (mB - (a - 1)) W) ((pV - 1) ::ₘ s₂) (W - 3) (pV - 1) := by
    by_cases hs2_0 : s₂ = 0
    · subst hs2_0
      have hd_eq2 : d - (a * W - 1) - 4 = pV - 1 := by simp at hC_eq; exact hC_eq.symm
      have hst := singleton_star_edgeAt (d := d - (a * W - 1) - 4) (v1 := W - 3)
        (cr := Multiset.replicate (mB - (a - 1)) W) (by clear * - hW4; omega)
        (fun x hx => by simp only [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; clear * - hW4; omega)
        (by simp only [Multiset.sum_replicate, smul_eq_mul]; exact hB_eq)
      rw [← hd_eq2]; simpa [Multiset.cons_zero] using edgeAt_symm hst
    · refine hasMultiTreeEdgeAt_of_ne (by clear * - hW4; omega) (by clear * - hpV4; omega) hne
        (by intro h0; have := congrArg Multiset.card h0; simp at this; clear * - this ha1 ha_mB; omega)
        hs2_0
        (fun x hx => by simp only [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; clear * - hW4; omega)
        (fun y hy => le_trans (by decide) (hLc_pos y (hsplit ▸ Multiset.mem_add.mpr (Or.inr hy))))
        (by simp only [Multiset.sum_replicate, smul_eq_mul]; exact hB_eq) hC_eq ?_
      set g := (Int.natAbs (((W - 3 : ℕ) : ℤ) - ((pV - 1 : ℕ) : ℤ)) ::ₘ
        (Multiset.replicate (mB - (a - 1)) W + s₂)).gcd
      have hg_diff : g ∣ Int.natAbs ((W - 3 : ℤ) - (pV - 1 : ℤ)) := by
        have h1 : g ∣ Int.natAbs (((W - 3 : ℕ) : ℤ) - ((pV - 1 : ℕ) : ℤ)) :=
          Multiset.gcd_dvd (Multiset.mem_cons_self _ _)
        have hcast : (((W - 3 : ℕ) : ℤ) - ((pV - 1 : ℕ) : ℤ)) = (W - 3 : ℤ) - (pV - 1 : ℤ) := by
          clear * - hW4 hpV4; omega
        rwa [← hcast]
      have hg_W : g ∣ W := Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_replicate.mpr ⟨by clear * - ha1 ha_mB; omega, rfl⟩))))
      have hg_s2 : ∀ y ∈ s₂, g ∣ y := fun y hy =>
        Multiset.gcd_dvd (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
      simpa only [Multiset.card_replicate] using hgcd_ok g hg_W hg_diff hg_s2
  have hres := h3_3B_M1_f3_general (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := W) (W₂ := W) (V₁ := hV) (V₂ := pV)
    (w₁ := 1) (v₁ := 3) (w₁' := 3) (v₁' := 1) (d₀ := a * W - 1) (d₁ := 4)
    (B₀' := Multiset.replicate (a - 1) W) (B₂' := Multiset.replicate (mB - (a - 1)) W)
    (C₀' := 1 ::ₘ s₁) (C₂' := s₂)
    (by clear * - hf04; omega) (by clear * - hf24; omega) hdeq'
    le_rfl (by decide) (by decide) le_rfl (by decide) (by decide)
    rfl rfl (by decide) (by clear * - hW4; omega) (by clear * - hhV4; omega)
    (by clear * - hW4; omega) (by clear * - hpV4; omega) (by clear * - hW4 hhV4; omega)
    (fun x hx => by simp only [Multiset.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; clear * - hW4; omega)
    (fun y hy => by
      rcases Multiset.mem_cons.mp hy with rfl | hm; exact le_rfl
      exact le_trans (by decide) (hLc_pos y (hsplit ▸ Multiset.mem_add.mpr (Or.inl hm))))
    hd0_lo (by clear * - hd0_hi haW4; omega)
    (by simp only [Multiset.card_replicate, Multiset.card_cons]; clear * - hs1_card ha1 hf04; omega)
    (by simp only [Multiset.card_replicate]; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        clear * - hcard hs_card hs1_card ha1 ha_mB hf04 hf24 <;> omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]
        have : (a - 1) * W + W = a * W := by
          calc (a - 1) * W + W = ((a - 1) + 1) * W := by rw [add_mul, one_mul]
            _ = a * W := by rw [Nat.sub_add_cancel ha1]
        clear * - this hW4 ha1; omega)
    (by simp only [Multiset.sum_cons]; rw [hs1_sum]; clear * - hhV_le hhV4; omega)
    ht2
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hfx, Multiset.cons_swap]
    · exact hfx
  · rw [hfy, ← Multiset.replicate_add, show (a - 1) + (mB - (a - 1)) = mB by clear * - ha1 ha_mB; omega,
      Multiset.replicate_zero, add_zero]
  · rw [hfz, Multiset.cons_add, hsplit, Multiset.replicate_one]
    rcases hVp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · congr 1; congr 1; rw [Multiset.add_comm, Multiset.singleton_add]
    · rw [Multiset.cons_swap]; congr 1; congr 1; rw [Multiset.add_comm, Multiset.singleton_add]

-- ============================================================================
-- Branch B1.3: W <= y0 and 2*W + 2 <= V2 (starBWW on q and p)
-- ============================================================================

private lemma h3_3B_sB0_B1_3 {d p q sA W V₁ V₂ y₀ mB : ℕ} {Lmid : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (_hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hV2_ge : 2 * W + 2 ≤ V₂) (hV21 : V₂ ≤ V₁) (hy₀W : W ≤ y₀) (hy₀_le : y₀ ≤ V₂)
    (hmB1 : 1 ≤ mB)
    (hsm : Lmid.Pairwise (· ≤ ·)) (hm2 : ∀ y ∈ Lmid, y₀ ≤ y ∧ y ≤ V₂)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + (Lmid.length + 1) + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lmid.sum + y₀ + 1 + V₁ + V₂ = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((y₀ :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set Lc : List ℕ := y₀ :: Lmid
  have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_cons.mpr ⟨fun y hy => (hm2 y hy).1, hsm⟩
  have hc_bnd : ∀ y ∈ Lc, y₀ ≤ y ∧ y ≤ V₂ := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | h; exact ⟨le_rfl, hy₀_le⟩; exact hm2 y h
  have hcW : ∀ y ∈ Lc, W ≤ y := fun y hy => le_trans hy₀W (hc_bnd y hy).1
  have hc2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => by have := hcW y hy; clear * - this hW4; omega
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => le_trans (by decide) (hc2 y hy)
  have hgap : maxGapOk (V₁ - 2) Lc :=
    c1_p42_maxGapOk_of_ge2_le hc2 (fun y hy => le_trans (hc_bnd y hy).2 hV21)
  have hLc_len : Lc.length = Lmid.length + 1 := List.length_cons
  have hLc_sum : Lc.sum = y₀ + Lmid.sum := List.sum_cons
  have hWL : W * Lc.length ≤ Lc.sum := by
    have := List.card_nsmul_le_sum Lc W hcW; simpa [smul_eq_mul, mul_comm] using this
  have h4L : 4 * Lc.length ≤ Lc.sum := by
    have := List.card_nsmul_le_sum Lc 4 (fun y hy => le_trans hW4 (hcW y hy)); simpa [smul_eq_mul, mul_comm] using this
  have hmB4 : 4 ≤ mB := by
    by_contra hlt; have hm3 : mB ≤ 3 := by clear * - hlt; omega
    have hd_le : d ≤ 5 * W := by
      have : (mB + 2) * W ≤ 5 * W := Nat.mul_le_mul_right W (by clear * - hm3; omega)
      rw [add_mul] at this; clear * - this hbsum; omega
    clear * - hd_le hcsum hV2_ge hV21 hy₀W hW4; omega
  have hsA_ge : 2 * W ≤ sA := by
    have h1 : 4 * (p + q) ≤ 4 * mB + d + 20 - (V₁ + V₂) := by clear * - hcard hcsum hLc_len hLc_sum h4L; omega
    have h2 : 4 * sA + 12 + 4 * (p + q) = 4 * d := by clear * - hd_eq; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h4W : 4 * W ≤ mB * W := Nat.mul_le_mul_right W hmB4
    clear * - h1 h2 hbsum h4m h4W hV2_ge hV21 hW4; omega
  have hmb_W : (mB - 2) * W + 2 * W = mB * W := by
    calc (mB - 2) * W + 2 * W = ((mB - 2) + 2) * W := by rw [add_mul]
      _ = mB * W := by rw [Nat.sub_add_cancel (by clear * - hmB4; omega)]
  have hp_le_B : p + 2 ≤ (mB - 2) * W + W - 1 := by
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h4W : 4 * W ≤ mB * W := Nat.mul_le_mul_right W hmB4
    have h1 : 4 * p ≤ 4 * mB + d + 4 - (V₁ + V₂) := by clear * - hcard hcsum hLc_len hLc_sum h4L hq4; omega
    clear * - h1 hbsum hmb_W h4m h4W hV2_ge hV21 hW4; omega
  have hq_le_C : q + 2 ≤ Lc.sum + V₁ - 1 := by
    have h2q : 2 * q ≤ mB + Lc.length + 5 := by clear * - hcard hqp hLc_len; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h2S : d ≤ 2 * (Lc.sum + V₁) + 1 := by clear * - hcsum hLc_sum hV21; omega
    clear * - h2q h4m h2S h4L hbsum hV2_ge hV21 hy₀W hW4; omega
  have hdiff : (W - 1) * (Lc.sum - Lc.length) ≤
      Lc.length + (W * (sA + 8) - (W - 1) * (V₁ + V₂ + 1) - 2 * W) := by
    have hEq := h3_3B_sB0_c2h_diff_L (Lc := Lc) (mB_rem := mB - 2) (rC := 1) (b_used := 2)
      (C_fixed := V₁ + V₂ + 1) hW4 hp7 hq4 hd_eq (by clear * - hcard hLc_len hmB4 hp7 hq4; omega)
      (by have : (mB - 2 + 2 + 2) * W = (mB + 2) * W := by congr 1; clear * - hmB4; omega
          rw [this, add_mul]; exact hbsum)
      (by clear * - hcsum hLc_sum; omega) (by clear * - h4L; omega)
    rw [show sA + 7 + 1 = sA + 8 by clear * -; omega] at hEq
    clear * - hEq; omega
  have hmargin : W * (sA + 8) - (W - 1) * (V₁ + V₂ + 1) - 2 * W < W * (sA - (2 * W - 2) + 1) := by
    have h1 : (W - 1) * (4 * W + 5) ≤ (W - 1) * (V₁ + V₂ + 1) :=
      Nat.mul_le_mul_left (W - 1) (by clear * - hV2_ge hV21; omega)
    have h2 : (W - 1) * (4 * W + 5) + (4 * W + 5) = W * (4 * W + 5) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by clear * - hW4; omega)]
    have h3 : W * (4 * W + 5) = 4 * (W * W) + 5 * W := by ring
    have h4 : W * (2 * W + 3) = 2 * (W * W) + 3 * W := by ring
    have h4W : 4 * W ≤ W * W := by rw [mul_comm]; exact Nat.mul_le_mul_left W hW4
    have hWs : W * (sA - (2 * W - 2) + 1) + W * (2 * W + 3) = W * (sA + 6) := by
      rw [← mul_add]; congr 1; clear * - hsA_ge hW4; omega
    have hW8 : W * (sA + 8) = W * (sA + 6) + 2 * W := by ring
    have hpos : 1 ≤ W * (sA - (2 * W - 2) + 1) := Nat.mul_pos (by clear * - hW4; omega) (by omega)
    clear * - h1 h2 h3 h4 h4W hWs hW8 hW4 hpos; omega
  have hno_hi_sA : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      let R := if W ∣ (f₀ + (sA - (2 * W - 2))) then (f₀ + (sA - (2 * W - 2))) - 1 else (f₀ + (sA - (2 * W - 2)))
      ¬ ((R / W + listMaxK Lc R < f₀ - 3) ∨
        (R % W = 1 ∧ R / W ≤ f₀ - 3 ∧ f₀ - 3 - R / W ≤ Lc.length ∧ minSum Lc (f₀ - 3 - R / W) + 1 = R)) := by
    intro f₀ f₁ hfp
    have hf04 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hf14 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hdeq' : f₀ + f₁ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
    have hcard' : (mB - 2) + Lc.length + 1 = f₀ + f₁ - 6 := by
      rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hLc_len hmB4 <;> omega
    have hf1_bnd : (1 + 1) * W + (2 * W - 2) + 3 < (W - 1) * f₁ + 2 * W := by
      have : 4 * (W - 1) ≤ (W - 1) * f₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hf14
      clear * - this hW4; omega
    exact h3_3B_sB0_c2h_no_hi_sA (mB_rem := mB - 2) (rC := 1) (b_used := 2) (s₂ := 2 * W - 2)
      hW4 hf04 hf14 (by clear * - hsA_ge hW4; omega) hdeq' hcard'
      (by have : (mB - 2 + 2 + 2) * W = (mB + 2) * W := by congr 1; clear * - hmB4; omega
          rw [this, add_mul]; exact hbsum)
      hsc hc1 hdiff hmargin hf1_bnd
  have ht₂ := h3_m2_starB (x₁ := W) (x₂ := W) (by clear * - hW4; omega) (by clear * - hW4; omega)
  have htry : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      f₀ + 2 ≤ Lc.sum + V₁ - 1 →
      let d_hi := min (f₀ + (sA - (2 * W - 2))) (min ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1))
      let L := if W ∣ f₀ then f₀ + 1 else f₀
      let R := if W ∣ d_hi then d_hi - 1 else d_hi
      (∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
        fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((y₀ :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
        x * y * z = 1 ∧ Transitive x y z) ∨
      (f₀ - 3 < L / W + listMinK Lc (L - (V₁ - 1))) ∨
      (R / W + listMaxK Lc R < f₀ - 3) ∨
      (R % W = 1 ∧ R / W ≤ f₀ - 3 ∧ R / W ≤ mB - 2 ∧ f₀ - 3 - R / W ≤ Lc.length ∧
        minSum Lc (f₀ - 3 - R / W) + 1 = R) ∨
      (L % W = W - 1 ∧ L / W ≤ f₀ - 3 ∧ L / W ≤ mB - 2 ∧ f₀ - 3 - L / W ≤ Lc.length ∧
        maxSum Lc (f₀ - 3 - L / W) + V₁ - 1 = L) ∨
      (∃ a k, 1 ≤ a ∧ a ≤ mB - 2 ∧ k < Lc.length ∧ a + k = f₀ - 3 ∧ L < a * W ∧ a * W < R ∧
        maxSum Lc k + V₁ - 1 ≤ a * W ∧ a * W ≤ minSum Lc (k + 1) + 1) := by
    intro f₀ f₁ hfp hfC
    have hf04 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hf14 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hdeq' : f₀ + f₁ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
    have hcard' : (mB - 2) + Lc.length + 1 = f₀ + f₁ - 6 := by
      rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hLc_len hmB4 <;> omega
    have hf0_le_p : f₀ ≤ p := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hqp; exact le_rfl
    have hres := h3_3B_sB0_c2h_pick_or_fail (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
      (W := W) (V₁ := V₁) (V₂ := V₂) (w₂ := 1) (v₂ := 1 + W + W) (d₂ := 1 + W + W)
      (rC := 1) (mB := mB - 2)
      (d_hi := min (f₀ + (sA - (2 * W - 2))) (min ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1)))
      (B₂' := {W, W}) (C₂' := 0) (Lc := Lc)
      (by clear * - hf04; omega) (by clear * - hf14; omega) hdeq'
      (by clear * - hW4; omega) (by clear * - hV2_ge hV21 hW4; omega) (by clear * - hV2_ge hV21 hW4; omega)
      (by clear * - hW4; omega) (by clear * - hsA_ge hW4; omega)
      (by clear * - hW4; omega) (by clear * - hV2_ge; omega) (by clear * - hW4 hV2_ge; omega)
      (by simp) (by simp; clear * -; omega) (by simp) ht₂
      hsc hc1 hgap hcard' (by simp; clear * - hmb_W hbsum; omega) (by simp; clear * - hcsum hLc_sum; omega)
      (Or.inl le_rfl)
      (le_min (by clear * - hsA_ge hW4; omega) (le_min (by clear * - hp_le_B hf0_le_p; omega) hfC))
      (le_trans (min_le_left _ _) (by clear * - hdeq' hsA_ge hW4; omega))
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ | hrest
    · left
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hfx, Multiset.cons_swap]
        · exact hfx
      · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
        congr 1; congr 1
        rw [Multiset.insert_eq_cons, Multiset.add_cons, Multiset.add_comm, Multiset.singleton_add,
          ← Multiset.replicate_succ, ← Multiset.replicate_succ]
        congr 1; clear * - hmB4; omega
      · rw [hfz]; simp only [add_zero, Multiset.replicate_one, Lc]
    · exact Or.inr hrest
  -- Helper: LO_OVER and TRAP_L are impossible for BOTH q and p (since V1 >= 2*W + 2 >= 10 and every y in Lc is >= W >= 4)!
  have hno_lo_tl : ∀ f₀, 4 ≤ f₀ →
      let L := if W ∣ f₀ then f₀ + 1 else f₀
      ¬ ((f₀ - 3 < L / W + listMinK Lc (L - (V₁ - 1))) ∨
        (L % W = W - 1 ∧ L / W ≤ f₀ - 3 ∧ L / W ≤ mB - 2 ∧ f₀ - 3 - L / W ≤ Lc.length ∧
          maxSum Lc (f₀ - 3 - L / W) + V₁ - 1 = L)) := by
    intro f₀ hf04 L hbad
    have hL_le : L ≤ f₀ + 1 := by dsimp only [L]; split_ifs <;> (clear * -; omega)
    have hmod_pos : 1 ≤ L % W := h3_3B_sB0_L_mod_pos (by clear * - hW4; omega) f₀
    have hdm : W * (L / W) + L % W = L := Nat.div_add_mod L W
    have h4 : 4 * (L / W) + 1 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hmod_pos; omega
    rcases hbad with hlo | htl
    · set k := listMinK Lc (L - (V₁ - 1))
      by_cases hk0 : k = 0
      · rw [hk0, add_zero] at hlo
        by_cases hf4 : f₀ = 4
        · have hdiv : L / W ≤ 1 := by
            have hL5 : L ≤ 5 := by clear * - hL_le hf4; omega
            clear * - h4 hL5; omega
          clear * - hlo hdiv hf4; omega
        · clear * - hlo h4 hL_le hf04 hf4; omega
      · have hmax_lt : maxSum Lc (k - 1) < L - (V₁ - 1) := by
          have hnot : ¬ (listMinK Lc (L - (V₁ - 1)) ≤ k - 1) := by clear * - hk0; omega
          by_cases hct : L - (V₁ - 1) ≤ Lc.sum
          · have hk1 : k - 1 ≤ Lc.length := by have := listMinK_le_length Lc (L - (V₁ - 1)); clear * - this hk0; omega
            by_contra hge; exact hnot ((listMinK_le_iff hct hk1).mpr (by clear * - hge; omega))
          · have := maxSum_le_sum Lc (k - 1); clear * - this hct; omega
        have h4k : 4 * (k - 1) ≤ maxSum Lc (k - 1) := by
          have hk1 : k - 1 ≤ Lc.length := by have := listMinK_le_length Lc (L - (V₁ - 1)); clear * - this hk0; omega
          have hlen : (Lc.drop (Lc.length - (k - 1))).length = k - 1 := by rw [List.length_drop]; clear * - hk1; omega
          have := List.card_nsmul_le_sum (Lc.drop (Lc.length - (k - 1))) 4 (fun y hy => le_trans hW4 (hcW y (List.mem_of_mem_drop hy)))
          rw [hlen, smul_eq_mul, mul_comm] at this; exact this
        clear * - hlo h4 h4k hmax_lt hk0 hL_le hf04 hV2_ge hV21 hW4; omega
    · have hL_eq : L = f₀ := by
        dsimp only [L]; split_ifs with hd
        · exfalso
          have h1 : (f₀ + 1) % W = 1 := by rcases hd with ⟨m, hm⟩; rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
          have h2 : (f₀ + 1) % W = W - 1 := by have := htl.1; dsimp only [L] at this; rwa [if_pos hd] at this
          clear * - h1 h2 hW4; omega
        · rfl
      have h4' : 4 * (L / W) + 3 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; rw [htl.1] at hdm; clear * - this hdm hW4; omega
      set k := f₀ - 3 - L / W
      have h4k : 4 * k ≤ maxSum Lc k := by
        have hlen : (Lc.drop (Lc.length - k)).length = k := by rw [List.length_drop]; have := htl.2.2.2.1; clear * - this; omega
        have := List.card_nsmul_le_sum (Lc.drop (Lc.length - k)) 4 (fun y hy => le_trans hW4 (hcW y (List.mem_of_mem_drop hy)))
        rw [hlen, smul_eq_mul, mul_comm] at this; exact this
      have hEq := htl.2.2.2.2
      clear * - h4' h4k hEq hL_eq htl hf04 hV2_ge hV21 hW4; omega
  have hno_tr_BC : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      let d_hi := min (f₀ + (sA - (2 * W - 2))) (min ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1))
      let R := if W ∣ d_hi then d_hi - 1 else d_hi
      ¬ (R % W = 1 ∧ R / W ≤ f₀ - 3 ∧ R / W ≤ mB - 2 ∧ f₀ - 3 - R / W ≤ Lc.length ∧
        minSum Lc (f₀ - 3 - R / W) + 1 = R) := by
    intro f₀ f₁ hfp; dsimp only; intro htr
    rcases min_choice (f₀ + (sA - (2 * W - 2))) (min ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1)) with h1 | h1
    · rw [h1] at htr
      exact hno_hi_sA f₀ f₁ hfp (Or.inr ⟨htr.1, htr.2.1, htr.2.2.2.1, htr.2.2.2.2⟩)
    · rcases min_choice ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1) with h2 | h2
      · rw [h1, h2] at htr
        have hdm1 : (mB - 2) * W + W - 1 = W * (mB - 2) + (W - 1) := by rw [mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ ((mB - 2) * W + W - 1)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        have hmod : ((mB - 2) * W + W - 1) % W = W - 1 := by rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
        have h1' := htr.1; rw [if_neg hnd, hmod] at h1'; clear * - h1' hW4; omega
      · rw [h1, h2] at htr
        have hR_ge : Lc.sum + V₁ - 2 ≤ (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) := by
          split_ifs <;> (clear * -; omega)
        have hms := h3_3B_C3_minSum_le_sum htr.2.2.2.1
        have hEq := htr.2.2.2.2
        clear * - hR_ge hms hEq hV2_ge hV21 hW4; omega
  -- Evaluate q first! (q ONLY HITs or JUMPs!)
  rcases htry q p (Or.inl ⟨rfl, rfl⟩) hq_le_C with hsol | hq_lo | hq_hi | hq_tr | hq_tl | ⟨a_q, k_q, haq1, haqm, hkq_lt, hkq_eq, _, _, hq_max, hq_min⟩
  · exact hsol
  · exact False.elim (hno_lo_tl q hq4 (Or.inl hq_lo))
  · -- q HI_UNDER: impossible at all 3 bounds!
    exfalso
    rcases min_choice (q + (sA - (2 * W - 2))) (min ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1)) with h1 | h1
    · rw [h1] at hq_hi; exact hno_hi_sA q p (Or.inl ⟨rfl, rfl⟩) (Or.inl hq_hi)
    · rcases min_choice ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1) with h2 | h2
      · rw [h1, h2] at hq_hi
        have hdm1 : (mB - 2) * W + W - 1 = W * (mB - 2) + (W - 1) := by rw [mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ ((mB - 2) * W + W - 1)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        have hdiv : ((mB - 2) * W + W - 1) / W = mB - 2 := by
          rw [hdm1, Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
        rw [if_neg hnd, hdiv] at hq_hi
        set k := listMaxK Lc ((mB - 2) * W + W - 1) + 1
        have hmk : mB - 2 + k ≤ q - 3 := by clear * - hq_hi; omega
        by_cases hgt : Lc.length < k
        · clear * - hmk hgt hcard hLc_len hqp hp7 hq4 hmB4; omega
        · have hk_le : k ≤ Lc.length := by clear * - hgt; omega
          have hmin_ge : (mB - 2) * W + W - 1 ≤ minSum Lc k := by
            have hnot : ¬ (k ≤ listMaxK Lc ((mB - 2) * W + W - 1)) := by clear * -; omega
            by_contra hlt; exact hnot ((listMaxK_ge_iff (by clear * - hmB4 hW4; omega) hk_le).mpr (by clear * - hlt; omega))
          have havg : Lc.length * ((mB - 2) * W + W - 1) ≤ k * Lc.sum :=
            le_trans (Nat.mul_le_mul_left Lc.length hmin_ge) (h3_3B_minSum_mul_len_le hsc hk_le)
          have h2k_le : 2 * k + mB ≤ Lc.length + 3 := by clear * - hmk hcard hLc_len hqp hp7 hq4 hmB4; omega
          have h2k_n : 2 * k ≤ Lc.length := by clear * - h2k_le hmB4; omega
          have hS_lt : Lc.sum ≤ (mB - 2) * W - 5 := by clear * - hcsum hLc_sum hbsum hmb_W hV2_ge hV21; omega
          have h1' : Lc.length * (2 * ((mB - 2) * W + W - 1)) ≤ Lc.length * ((mB - 2) * W - 5) := by
            have ha' : 2 * (Lc.length * ((mB - 2) * W + W - 1)) ≤ 2 * (k * Lc.sum) := Nat.mul_le_mul_left 2 havg
            have hb' : 2 * k * Lc.sum ≤ Lc.length * ((mB - 2) * W - 5) := Nat.mul_le_mul h2k_n hS_lt
            have hc' : 2 * (Lc.length * ((mB - 2) * W + W - 1)) = Lc.length * (2 * ((mB - 2) * W + W - 1)) := by ring
            have hd' : 2 * (k * Lc.sum) = 2 * k * Lc.sum := by ring
            clear * - ha' hb' hc' hd'; omega
          have h2' := Nat.le_of_mul_le_mul_left h1' (by clear * - hk_le; omega)
          clear * - h2' hW4; omega
      · rw [h1, h2] at hq_hi
        have hR_ge : Lc.sum + V₁ - 2 ≤ (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) := by
          split_ifs <;> (clear * -; omega)
        have hlm : listMaxK Lc (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) = Lc.length := by
          have h1' : Lc.length ≤ listMaxK Lc (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) :=
            (listMaxK_ge_iff (by clear * - hR_ge hV2_ge hV21 hW4; omega) le_rfl).mpr
              (by rw [h3_3B_C3_minSum_all]; clear * - hR_ge hV2_ge hV21 hW4; omega)
          have h2' := listMaxK_le_length Lc (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1)
          clear * - h1' h2'; omega
        rw [hlm] at hq_hi
        have hqn : Lc.length < q - 3 := lt_of_le_of_lt (Nat.le_add_left _ _) hq_hi
        set a_q := q - 3 - Lc.length
        have hR_lt : (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) < a_q * W := by
          have h1' : (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) / W < a_q := by clear * - hq_hi hqn; omega
          have hdm := Nat.div_add_mod (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) W
          have hlt := Nat.mod_lt (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) (y := W) (by clear * - hW4; omega)
          have hmul : W * ((if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) / W) + W ≤ a_q * W := by
            rw [← mul_add_one, mul_comm a_q W]; exact Nat.mul_le_mul_left W h1'
          clear * - hdm hlt hmul; omega
        have h2a : 2 * a_q ≤ mB - 1 := by clear * - hcard hLc_len hqp hqn; omega
        have h2aW : 2 * (a_q * W) ≤ (mB - 1) * W := by rw [← mul_assoc]; exact Nat.mul_le_mul_right W h2a
        have h2S : (mB + 2) * W ≤ 2 * (Lc.sum + V₁) + 1 := by rw [add_mul]; clear * - hcsum hLc_sum hbsum hV21; omega
        have hm3 : (mB - 1) * W + 3 * W = (mB + 2) * W := by
          rw [← add_mul]; congr 1; clear * - hmB4; omega
        clear * - hR_ge hR_lt h2aW h2S hm3 hW4; omega
  · exact False.elim (hno_tr_BC q p (Or.inl ⟨rfl, rfl⟩) hq_tr)
  · exact False.elim (hno_lo_tl q hq4 (Or.inr hq_tl))
  · -- q JUMPs! Note q JUMP implies a_q * W <= minSum Lc (k_q + 1) + 1 <= Lc.sum + 1, so p + 2 <= Lc.sum + V1 - 1 holds!
    have hp_le_C : p + 2 ≤ Lc.sum + V₁ - 1 := by
      have h1 : 4 * p ≤ 4 * mB + 4 * Lc.length + 4 := by clear * - hcard hLc_len hq4; omega
      have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
      have h2S : d ≤ 2 * (Lc.sum + V₁) + 1 := by clear * - hcsum hLc_sum hV21; omega
      -- Note: if Lc.length >= 2 (from k_q < Lc.length, or even Lc.length >= 1), 4*Lc.length <= Lc.sum, and 2*Lc.sum + 2*V1 >= d - 1 >= mB*W + 2W - 1!
      clear * - h1 h4m h4L h2S hbsum hV2_ge hV21 hW4; omega
    rcases htry p q (Or.inr ⟨rfl, rfl⟩) hp_le_C with hsol | hp_lo | hp_hi | hp_tr | hp_tl | ⟨a_p, k_p, hap1, hapm, hkp_lt, hkp_eq, _, _, hp_max, hp_min⟩
    · exact hsol
    · exact False.elim (hno_lo_tl p (by clear * - hp7; omega) (Or.inl hp_lo))
    · exfalso
      rcases min_choice (p + (sA - (2 * W - 2))) (min ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1)) with h1 | h1
      · rw [h1] at hp_hi; exact hno_hi_sA p q (Or.inr ⟨rfl, rfl⟩) (Or.inl hp_hi)
      · rcases min_choice ((mB - 2) * W + W - 1) (Lc.sum + V₁ - 1) with h2 | h2
        · rw [h1, h2] at hp_hi
          have hdm1 : (mB - 2) * W + W - 1 = W * (mB - 2) + (W - 1) := by rw [mul_comm]; clear * - hW4; omega
          have hnd : ¬ (W ∣ ((mB - 2) * W + W - 1)) := by
            intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
            rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
          have hdiv : ((mB - 2) * W + W - 1) / W = mB - 2 := by
            rw [hdm1, Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
          rw [if_neg hnd, hdiv] at hp_hi
          set k_p := listMaxK Lc ((mB - 2) * W + W - 1) + 1
          have hkp_sum : mB - 2 + k_p ≤ p - 3 := by clear * - hp_hi; omega
          by_cases hgt : Lc.length < k_p
          · clear * - hkp_sum hgt hcard hLc_len hq4 hmB4; omega
          · have hkp_le : k_p ≤ Lc.length := by clear * - hgt; omega
            have hmin_p : (mB - 2) * W + W - 1 ≤ minSum Lc k_p := by
              have hnot : ¬ (k_p ≤ listMaxK Lc ((mB - 2) * W + W - 1)) := by clear * -; omega
              by_contra hlt; exact hnot ((listMaxK_ge_iff (by clear * - hmB4 hW4; omega) hkp_le).mpr (by clear * - hlt; omega))
            have hksum : k_p + (k_q + 1) ≤ Lc.length + 1 := by clear * - hkp_sum hkq_eq hcard hLc_len haq1 hmB4; omega
            have hms : minSum Lc k_p + minSum Lc (k_q + 1) ≤ Lc.sum + V₂ := by
              by_cases heq : k_p + (k_q + 1) = Lc.length + 1
              · exact h3_3B_minSum_add_one_le hsc (fun y hy => (hc_bnd y hy).2) hkp_le (by clear * - hkq_lt; omega) heq
              · have hle := h3_3B_minSum_add_le (a := k_p) (b := k_q + 1) hsc hc1 (by clear * - hksum heq; omega); clear * - hle; omega
            have haqW : W ≤ a_q * W := by calc W = 1 * W := (one_mul W).symm
              _ ≤ a_q * W := Nat.mul_le_mul_right W haq1
            clear * - hmin_p hq_min hms haqW hmb_W hbsum hcsum hLc_sum hV2_ge hV21 hW4; omega
        · rw [h1, h2] at hp_hi
          have hR_ge : Lc.sum + V₁ - 2 ≤ (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) := by
            split_ifs <;> (clear * -; omega)
          have hlm : listMaxK Lc (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) = Lc.length := by
            have h1' : Lc.length ≤ listMaxK Lc (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) :=
              (listMaxK_ge_iff (by clear * - hR_ge hV2_ge hV21 hW4; omega) le_rfl).mpr
                (by rw [h3_3B_C3_minSum_all]; clear * - hR_ge hV2_ge hV21 hW4; omega)
            have h2' := listMaxK_le_length Lc (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1)
            clear * - h1' h2'; omega
          rw [hlm] at hp_hi
          have hpn : Lc.length < p - 3 := lt_of_le_of_lt (Nat.le_add_left _ _) hp_hi
          set a_p := p - 3 - Lc.length
          have hR_lt : (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) < a_p * W := by
            have h1' : (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) / W < a_p := by clear * - hp_hi hpn; omega
            have hdm := Nat.div_add_mod (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) W
            have hlt := Nat.mod_lt (if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) (y := W) (by clear * - hW4; omega)
            have hmul : W * ((if W ∣ (Lc.sum + V₁ - 1) then Lc.sum + V₁ - 1 - 1 else Lc.sum + V₁ - 1) / W) + W ≤ a_p * W := by
              rw [← mul_add_one, mul_comm a_p W]; exact Nat.mul_le_mul_left W h1'
            clear * - hdm hlt hmul; omega
          have hapq : a_p + a_q ≤ mB - 1 := by clear * - hkq_eq hcard hLc_len hpn hmB4 hp7 hq4; omega
          have hmul : (a_p + a_q) * W ≤ (mB - 1) * W := Nat.mul_le_mul_right W hapq
          rw [add_mul] at hmul
          have hm1 : (mB - 1) * W + W = mB * W := by
            calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
              _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
          clear * - hR_ge hR_lt hq_max hmul hm1 hbsum hcsum hLc_sum hV21 hW4; omega
    · exact False.elim (hno_tr_BC p q (Or.inr ⟨rfl, rfl⟩) hp_tr)
    · exact False.elim (hno_lo_tl p (by clear * - hp7; omega) (Or.inr hp_tl))
    · -- (q JUMP + p JUMP): impossible!
      exfalso
      by_cases hlt : k_q + k_p < Lc.length
      · have hapq : mB ≤ a_q + a_p := by clear * - hkq_eq hkp_eq hcard hLc_len hlt hp7 hq4; omega
        have hmul : mB * W ≤ (a_q + a_p) * W := Nat.mul_le_mul_right W hapq
        rw [add_mul] at hmul
        have hms : minSum Lc (k_q + 1) + minSum Lc (k_p + 1) ≤ Lc.sum + V₂ := by
          by_cases heq : (k_q + 1) + (k_p + 1) = Lc.length + 1
          · exact h3_3B_minSum_add_one_le hsc (fun y hy => (hc_bnd y hy).2) (by clear * - hkq_lt; omega) (by clear * - hkp_lt; omega) heq
          · have hle := h3_3B_minSum_add_le (a := k_q + 1) (b := k_p + 1) hsc hc1 (by clear * - hlt heq; omega); clear * - hle; omega
        clear * - hmul hq_min hp_min hms hcsum hLc_sum hbsum hV2_ge hV21 hW4; omega
      · have hapq : a_q + a_p ≤ mB - 1 := by clear * - hkq_eq hkp_eq hcard hLc_len hlt hmB4 hp7 hq4; omega
        have hmul : (a_q + a_p) * W ≤ (mB - 1) * W := Nat.mul_le_mul_right W hapq
        rw [add_mul] at hmul
        have hm1 : (mB - 1) * W + W = mB * W := by
          calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
            _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
        have hms := h3_3B_maxSum_add_ge hsc hc1 (le_of_lt hkq_lt) (le_of_lt hkp_lt) (by clear * - hlt; omega)
        clear * - hmul hm1 hq_max hp_max hms hcsum hLc_sum hbsum hV21 hW4; omega

-- ============================================================================
-- Branch B1.4: y0 = W and V2 <= 2*W + 1 (Tri3_pos with s3 = W - 3)
-- ============================================================================

private lemma h3_3B_sB0_B1_4 {d p q sA W V₁ V₂ mB : ℕ} {Lmid : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (_hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hW_le : W ≤ V₂) (hV2_hi : V₂ ≤ 2 * W + 1) (hV21 : V₂ ≤ V₁) (hW_lt : W < V₁)
    (hmB1 : 1 ≤ mB)
    (hsm : Lmid.Pairwise (· ≤ ·)) (hm2 : ∀ y ∈ Lmid, W ≤ y ∧ y ≤ V₂)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + (Lmid.length + 1) + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lmid.sum + W + 1 + V₁ + V₂ = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((W :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hV15 : 5 ≤ V₁ := by clear * - hW4 hW_lt; omega
  have hc2 : ∀ y ∈ Lmid, 2 ≤ y := fun y hy => by have := (hm2 y hy).1; clear * - this hW4; omega
  have hc1 : ∀ y ∈ Lmid, 1 ≤ y := fun y hy => le_trans (by decide) (hc2 y hy)
  have hgap : maxGapOk (V₁ - 2) Lmid :=
    c1_p42_maxGapOk_of_ge2_le hc2 (fun y hy => le_trans (hm2 y hy).2 hV21)
  have h4L : 4 * Lmid.length ≤ Lmid.sum := by
    have := List.card_nsmul_le_sum Lmid 4 (fun y hy => le_trans hW4 (hm2 y hy).1); simpa [smul_eq_mul, mul_comm] using this
  have hWL : W * Lmid.length ≤ Lmid.sum := by
    have := List.card_nsmul_le_sum Lmid W (fun y hy => (hm2 y hy).1); simpa [smul_eq_mul, mul_comm] using this
  have hmB3 : 3 ≤ mB := by
    by_contra hlt; have hm2' : mB ≤ 2 := by clear * - hlt; omega
    have h4W : d ≤ 4 * W := by
      have : (mB + 2) * W ≤ 4 * W := Nat.mul_le_mul_right W (by clear * - hm2'; omega)
      rw [add_mul] at this; clear * - this hbsum; omega
    have hn3 : 3 ≤ Lmid.length := by clear * - hcard hm2' hp7 hq4; omega
    have h3W : 3 * W ≤ Lmid.sum := by
      calc 3 * W ≤ Lmid.length * W := Nat.mul_le_mul_right W hn3
        _ = W * Lmid.length := mul_comm _ _
        _ ≤ Lmid.sum := hWL
    clear * - h4W h3W hcsum hW_le hW_lt; omega
  have hsA_ge : 2 * W - 2 ≤ sA := by
    have h1 : 4 * (p + q) ≤ 4 * mB + d + 24 - (V₁ + V₂ + W) := by clear * - hcard hcsum h4L; omega
    have h2 : 4 * sA + 12 + 4 * (p + q) = 4 * d := by clear * - hd_eq; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h3W : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3
    clear * - h1 h2 hbsum h4m h3W hW_le hW_lt hW4; omega
  set shift := V₂ - W
  have hsA_sh : 2 * W + shift - 5 ≤ sA := by
    have h1 : 4 * (p + q) ≤ 4 * mB + d + 24 - (V₁ + V₂ + W) := by clear * - hcard hcsum h4L; omega
    have h2 : 4 * sA + 12 + 4 * (p + q) = 4 * d := by clear * - hd_eq; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h3W : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3
    clear * - h1 h2 hbsum hcsum h4m h3W hW_le hV21 hW4; omega
  have hsh_le : shift ≤ W + 1 := by clear * - hV2_hi; omega
  have hsh_eq : (V₂ - 2) + 1 - (W - 1) = shift := by clear * - hW4 hW_le; omega
  have hb_gap : ∀ f₀, q ≤ f₀ → f₀ ≤ p →
      max (max 1 (f₀ - (W - 1))) (shift + 1) + 2 ≤
        min (f₀ + sA - (2 * W - 4)) (min (mB * W - 1) (Lmid.sum + V₁ - 1 + shift)) := by
    intro f₀ hfq hfp
    have h1 : max (max 1 (f₀ - (W - 1))) (shift + 1) + 2 ≤ f₀ + sA - (2 * W - 4) := by
      clear * - hsA_ge hsA_sh hsh_le hW4 hfq hq4; omega
    have h2 : max (max 1 (f₀ - (W - 1))) (shift + 1) + 2 ≤ mB * W - 1 := by
      have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
      have h3W : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3
      have hp_ub : 4 * p ≤ 4 * mB + d + 8 - (V₁ + V₂ + W) := by clear * - hcard hcsum h4L hq4; omega
      clear * - hp_ub hbsum h4m h3W hsh_le hW_le hW_lt hW4 hfp; omega
    have h3 : max (max 1 (f₀ - (W - 1))) (shift + 1) + 2 ≤ Lmid.sum + V₁ - 1 + shift := by
      have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
      have h2S : d ≤ 2 * (Lmid.sum + V₁) + W + 1 := by clear * - hcsum hV21; omega
      have hp_ub : 4 * p ≤ 4 * mB + 4 * Lmid.length + 8 := by clear * - hcard hq4; omega
      clear * - hp_ub h4m h4L h2S hbsum hV15 hW4 hfp; omega
    exact le_min h1 (le_min h2 h3)
  have hno_hi_sA : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      let b_hi := f₀ + sA - (2 * W - 4)
      let R := if W ∣ b_hi then b_hi - 1 else b_hi
      ¬ ((R / W + listMaxK Lmid (R - shift) < f₀ - 4) ∨
        (R % W = 1 ∧ R / W ≤ f₀ - 4 ∧ f₀ - 4 - R / W ≤ Lmid.length ∧
          minSum Lmid (f₀ - 4 - R / W) + 1 = R - shift)) := by
    intro f₀ f₁ hfp
    have hf04 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hf14 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hdeq' : f₀ + f₁ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
    have hcard' : (mB - 1) + Lmid.length + 1 = f₀ + f₁ - 6 := by
      rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hmB1 <;> omega
    have hmarg : W * ((W - 3) + (W - 1) + 5) + (W - 1) * shift < (W - 1) * (V₁ + V₂ + W + 1) + 1 := by
      have h1 : (W - 1) * (3 * W + 2) ≤ (W - 1) * (V₁ + V₂ + W + 1) - (W - 1) * shift := by
        rw [← Nat.mul_sub]; exact Nat.mul_le_mul_left (W - 1) (by clear * - hW_le hW_lt hV21; omega)
      have h2 : (W - 1) * (3 * W + 2) + (3 * W + 2) = W * (3 * W + 2) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by clear * - hW4; omega)]
      have h3 : W * ((W - 3) + (W - 1) + 5) + W * (W + 1) = W * (3 * W + 2) := by
        rw [← mul_add]; congr 1; clear * - hW4; omega
      have h4W : 4 * (W + 1) ≤ W * (W + 1) := Nat.mul_le_mul_right (W + 1) hW4
      have h4 : (W - 1) * shift ≤ (W - 1) * (V₁ + V₂ + W + 1) :=
        Nat.mul_le_mul_left (W - 1) (by clear * - hW_le; omega)
      clear * - h1 h2 h3 h4 h4W hW4; omega
    have hf1_bnd : W + ((W - 3) + (W - 1)) + 3 < (W - 1) * f₁ := by
      have : 4 * (W - 1) ≤ (W - 1) * f₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hf14
      clear * - this hW4; omega
    have hmbW : (mB - 1) * W + 3 * W = d := by
      have : (mB - 1) * W + W = mB * W := by
        calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
          _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
      clear * - this hbsum; omega
    have hsh_lt : shift + 2 ≤ f₀ + sA - ((W - 3) + (W - 1)) := by clear * - hsA_ge hsA_sh hsh_le hf04 hW4; omega
    have hEq_hi : (W - 3) + (W - 1) = 2 * W - 4 := by clear * - hW4; omega
    rw [← hEq_hi]
    exact h3_3B_sB0_tri3_pos_no_hi_sA (s₃ := W - 3) (shB := W - 1) (shift := shift) (mB_tri := mB - 1)
      (C_fixed := V₁ + V₂ + W + 1) hW4 hf04 hf14 (by clear * - hsA_ge hW4; omega)
      hdeq' hcard' hmbW (by clear * - hcsum; omega) hsm hc2 hsh_lt hmarg hf1_bnd
  have htry : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      let b_hi := min (f₀ + sA - (2 * W - 4)) (min (mB * W - 1) (Lmid.sum + V₁ - 1 + shift))
      let b_lo := max (max 1 (f₀ - (W - 1))) (shift + 1)
      let L := if W ∣ b_lo then b_lo + 1 else b_lo
      let R := if W ∣ b_hi then b_hi - 1 else b_hi
      (∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
        fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((W :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
        x * y * z = 1 ∧ Transitive x y z) ∨
      (f₀ - 4 < L / W + listMinK Lmid (L - shift - (V₁ - 1))) ∨
      (R / W + listMaxK Lmid (R - shift) < f₀ - 4) ∨
      (R % W = 1 ∧ R / W ≤ f₀ - 4 ∧ R / W ≤ mB - 1 ∧ f₀ - 4 - R / W ≤ Lmid.length ∧
        minSum Lmid (f₀ - 4 - R / W) + 1 = R - shift) ∨
      (L % W = W - 1 ∧ L / W ≤ f₀ - 4 ∧ L / W ≤ mB - 1 ∧ f₀ - 4 - L / W ≤ Lmid.length ∧
        maxSum Lmid (f₀ - 4 - L / W) + V₁ - 1 = L - shift) ∨
      (∃ a k, 1 ≤ a ∧ a ≤ mB - 1 ∧ k < Lmid.length ∧ a + k = f₀ - 4 ∧ L < a * W ∧ a * W < R ∧
        maxSum Lmid k + V₁ - 1 ≤ a * W - shift ∧ a * W - shift ≤ minSum Lmid (k + 1) + 1) := by
    intro f₀ f₁ hfp
    have hf04 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hf14 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hdeq' : f₀ + f₁ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
    have hcard' : (mB - 1) + Lmid.length + 1 + 0 = f₀ + f₁ - 6 := by
      rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hmB1 <;> omega
    have hfq : q ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact le_rfl; exact hqp
    have hfple : f₀ ≤ p := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hqp; exact le_rfl
    have hmbW : (mB - 1) * W + 3 * W = d := by
      have : (mB - 1) * W + W = mB * W := by
        calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
          _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
      clear * - this hbsum; omega
    have hres := h3_3B_sB0_tri3_pick_or_fail_pos (d := d) (f₁ := f₀) (f₂ := f₁) (sA := sA) (s₃ := W - 3)
      (W := W) (V₁ := V₁) (V₂ := V₂) (V₃ := W) (u₁ := 1) (u₂ := W - 1) (z₁ := 2) (z₂ := W - 2)
      (mB := mB - 1) (rC1 := 1) (rC2 := 0)
      (b_hi := min (f₀ + sA - (2 * W - 4)) (min (mB * W - 1) (Lmid.sum + V₁ - 1 + shift))) (Lc := Lmid)
      (by clear * - hf04; omega) (by clear * - hf14; omega) (by clear * - hsA_ge hW4; omega) hdeq'
      hW4 (by clear * - hV15; omega) le_rfl (by clear * - hW4; omega) (by decide) (by clear * - hW4; omega)
      (by clear * - hW4; omega) (by clear * - hW4; omega) (by decide) (by decide) (by clear * - hW4; omega)
      (by clear * - hW4; omega) (by clear * - hW4; omega) (by clear * - hW4 hW_le; omega) (by clear * - hW4; omega)
      (by clear * - hW4 hW_le; omega) (by clear * - hW4; omega)
      hsm hc1 hgap hcard' hmbW (by clear * - hcsum; omega) (by clear * - hf04; omega)
      (by clear * - hW4 hW_le; omega) (by rw [hsh_eq]; exact hb_gap f₀ hfq hfple)
      (le_trans (Nat.add_le_add_right (min_le_left _ _) (W - 1)) (by clear * - hsA_ge hW4; omega))
      (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by
        have : (mB - 1) * W + W = mB * W := by
          calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
            _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
        clear * - this; omega)))
      (by rw [hsh_eq]; exact le_trans (min_le_right _ _) (min_le_right _ _))
      (fun _ _ _ _ _ _ _ _ _ => Or.inl le_rfl)
      (fun _ _ _ _ _ _ _ _ _ => Or.inr (Or.inl ⟨by clear * - hW4; omega, by clear * - hW4; omega⟩))
    simp only [hsh_eq, show f₀ - 3 - 1 = f₀ - 4 by clear * - hf04; omega] at hres
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ | hrest
    · left
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hfx, Multiset.cons_swap]
        · exact hfx
      · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
        congr 1; congr 1; rw [← Multiset.replicate_succ, Nat.sub_add_cancel hmB1]
      · rw [hfz]; simp only [add_zero, Multiset.replicate_one]
        congr 1
    · exact Or.inr hrest
  -- Helper: LO_OVER and TRAP_L on p (p >= 7) are impossible; on q, LO_OVER/TRAP_L forces q <= 5!
  have hno_lo_tl : ∀ f₀, 6 ≤ f₀ →
      let b_lo := max (max 1 (f₀ - (W - 1))) (shift + 1)
      let L := if W ∣ b_lo then b_lo + 1 else b_lo
      ¬ ((f₀ - 4 < L / W + listMinK Lmid (L - shift - (V₁ - 1))) ∨
        (L % W = W - 1 ∧ L / W ≤ f₀ - 4 ∧ L / W ≤ mB - 1 ∧ f₀ - 4 - L / W ≤ Lmid.length ∧
          maxSum Lmid (f₀ - 4 - L / W) + V₁ - 1 = L - shift)) := by
    intro f₀ hf6 b_lo L hbad
    have hL_le : L ≤ b_lo + 1 := by dsimp only [L]; split_ifs <;> (clear * -; omega)
    have hmod_pos : 1 ≤ L % W := h3_3B_sB0_L_mod_pos (by clear * - hW4; omega) b_lo
    have hdm : W * (L / W) + L % W = L := Nat.div_add_mod L W
    have h4 : 4 * (L / W) + 1 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hmod_pos; omega
    by_cases hb_sh : b_lo = shift + 1
    · have hL_sh : L ≤ shift + 2 := by clear * - hL_le hb_sh; omega
      have hdiv_le : L / W ≤ 1 := by
        have hlt : L < 2 * W := by clear * - hL_sh hsh_le hW4; omega
        have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt); clear * - this; omega
      have hzero : L - shift - (V₁ - 1) = 0 := by clear * - hL_sh hV15; omega
      rcases hbad with hlo | htl
      · rw [hzero] at hlo
        have h0 : listMinK Lmid 0 = 0 := listMinK_zero Lmid
        rw [h0, add_zero] at hlo; clear * - hlo hdiv_le hf6; omega
      · have hEq := htl.2.2.2.2; clear * - hEq hL_sh hV15; omega
    · have hb_ge : b_lo = max 1 (f₀ - (W - 1)) := by
        rcases max_choice (max 1 (f₀ - (W - 1))) (shift + 1) with h | h; exact h; exact False.elim (hb_sh h)
      by_cases hfW : f₀ ≤ W
      · have hb1 : b_lo = 1 := by rw [hb_ge]; clear * - hfW hW4; omega
        have hL1 : L = 1 := by dsimp only [L]; rw [hb1, if_neg (fun hd => by have := Nat.le_of_dvd (by decide) hd; clear * - this hW4; omega)]
        have hdiv0 : L / W = 0 := by rw [hL1]; exact Nat.div_eq_of_lt (by clear * - hW4; omega)
        have hzero : L - shift - (V₁ - 1) = 0 := by rw [hL1]; clear * - hV15; omega
        rcases hbad with hlo | htl
        · rw [hdiv0, hzero] at hlo
          have h0 : listMinK Lmid 0 = 0 := listMinK_zero Lmid
          rw [h0] at hlo; clear * - hlo hf6; omega
        · have h1 := htl.1; rw [hL1, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at h1; clear * - h1 hW4; omega
      · have hb_eq : b_lo = f₀ - (W - 1) := by rw [hb_ge]; clear * - hfW hW4; omega
        rcases hbad with hlo | htl
        · set k := listMinK Lmid (L - shift - (V₁ - 1))
          by_cases hk0 : k = 0
          · rw [hk0, add_zero] at hlo; clear * - hlo h4 hL_le hb_eq hfW hW4; omega
          · have hmax_lt : maxSum Lmid (k - 1) < L - shift - (V₁ - 1) := by
              have hnot : ¬ (listMinK Lmid (L - shift - (V₁ - 1)) ≤ k - 1) := by clear * - hk0; omega
              by_cases hct : L - shift - (V₁ - 1) ≤ Lmid.sum
              · have hk1 : k - 1 ≤ Lmid.length := by have := listMinK_le_length Lmid (L - shift - (V₁ - 1)); clear * - this hk0; omega
                by_contra hge; exact hnot ((listMinK_le_iff hct hk1).mpr (by clear * - hge; omega))
              · have := maxSum_le_sum Lmid (k - 1); clear * - this hct; omega
            have h4k : 4 * (k - 1) ≤ maxSum Lmid (k - 1) := by
              have hk1 : k - 1 ≤ Lmid.length := by have := listMinK_le_length Lmid (L - shift - (V₁ - 1)); clear * - this hk0; omega
              have hlen : (Lmid.drop (Lmid.length - (k - 1))).length = k - 1 := by rw [List.length_drop]; clear * - hk1; omega
              have := List.card_nsmul_le_sum (Lmid.drop (Lmid.length - (k - 1))) 4 (fun y hy => le_trans hW4 (hm2 y (List.mem_of_mem_drop hy)).1)
              rw [hlen, smul_eq_mul, mul_comm] at this; exact this
            clear * - hlo h4 h4k hmax_lt hk0 hL_le hb_eq hfW hV15 hW4; omega
        · have hL_eq : L = b_lo := by
            dsimp only [L]; split_ifs with hd
            · exfalso
              have h1 : (b_lo + 1) % W = 1 := by rcases hd with ⟨m, hm⟩; rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
              have h2 : (b_lo + 1) % W = W - 1 := by have := htl.1; dsimp only [L] at this; rwa [if_pos hd] at this
              clear * - h1 h2 hW4; omega
            · rfl
          have h4' : 4 * (L / W) + 3 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; rw [htl.1] at hdm; clear * - this hdm hW4; omega
          set k := f₀ - 4 - L / W
          have h4k : 4 * k ≤ maxSum Lmid k := by
            have hlen : (Lmid.drop (Lmid.length - k)).length = k := by rw [List.length_drop]; have := htl.2.2.2.1; clear * - this; omega
            have := List.card_nsmul_le_sum (Lmid.drop (Lmid.length - k)) 4 (fun y hy => le_trans hW4 (hm2 y (List.mem_of_mem_drop hy)).1)
            rw [hlen, smul_eq_mul, mul_comm] at this; exact this
          have hEq := htl.2.2.2.2
          clear * - h4' h4k hEq hL_eq hb_eq hfW hV15 hW4; omega
  have hno_tr_BC : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      let b_hi := min (f₀ + sA - (2 * W - 4)) (min (mB * W - 1) (Lmid.sum + V₁ - 1 + shift))
      let R := if W ∣ b_hi then b_hi - 1 else b_hi
      ¬ (R % W = 1 ∧ R / W ≤ f₀ - 4 ∧ R / W ≤ mB - 1 ∧ f₀ - 4 - R / W ≤ Lmid.length ∧
        minSum Lmid (f₀ - 4 - R / W) + 1 = R - shift) := by
    intro f₀ f₁ hfp; dsimp only; intro htr
    rcases min_choice (f₀ + sA - (2 * W - 4)) (min (mB * W - 1) (Lmid.sum + V₁ - 1 + shift)) with h1 | h1
    · rw [h1] at htr
      exact hno_hi_sA f₀ f₁ hfp (Or.inr ⟨htr.1, htr.2.1, htr.2.2.2.1, htr.2.2.2.2⟩)
    · rcases min_choice (mB * W - 1) (Lmid.sum + V₁ - 1 + shift) with h2 | h2
      · rw [h1, h2] at htr
        have hdm1 : mB * W - 1 = W * (mB - 1) + (W - 1) := by
          calc mB * W - 1 = ((mB - 1) + 1) * W - 1 := by rw [Nat.sub_add_cancel hmB1]
            _ = W * (mB - 1) + (W - 1) := by rw [add_mul, one_mul, mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ (mB * W - 1)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        have hmod : (mB * W - 1) % W = W - 1 := by rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
        have h1' := htr.1; rw [if_neg hnd, hmod] at h1'; clear * - h1' hW4; omega
      · rw [h1, h2] at htr
        have hR_ge : Lmid.sum + V₁ - 2 ≤ (if W ∣ (Lmid.sum + V₁ - 1 + shift) then Lmid.sum + V₁ - 1 + shift - 1 else Lmid.sum + V₁ - 1 + shift) - shift := by
          split_ifs <;> (clear * - hV15; omega)
        have hms := h3_3B_C3_minSum_le_sum htr.2.2.2.1
        have hEq := htr.2.2.2.2
        clear * - hR_ge hms hEq hV15; omega
  have hno_hi_all : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      let b_hi := min (f₀ + sA - (2 * W - 4)) (min (mB * W - 1) (Lmid.sum + V₁ - 1 + shift))
      let R := if W ∣ b_hi then b_hi - 1 else b_hi
      ¬ (R / W + listMaxK Lmid (R - shift) < f₀ - 4) := by
    intro f₀ f₁ hfp; dsimp only; intro hhi
    have hf14 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hcard' : (mB - 1) + Lmid.length = f₀ + f₁ - 7 := by
      rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hmB1 <;> omega
    rcases min_choice (f₀ + sA - (2 * W - 4)) (min (mB * W - 1) (Lmid.sum + V₁ - 1 + shift)) with h1 | h1
    · rw [h1] at hhi; exact hno_hi_sA f₀ f₁ hfp (Or.inl hhi)
    · rcases min_choice (mB * W - 1) (Lmid.sum + V₁ - 1 + shift) with h2 | h2
      · rw [h1, h2] at hhi
        have hdm1 : mB * W - 1 = W * (mB - 1) + (W - 1) := by
          calc mB * W - 1 = ((mB - 1) + 1) * W - 1 := by rw [Nat.sub_add_cancel hmB1]
            _ = W * (mB - 1) + (W - 1) := by rw [add_mul, one_mul, mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ (mB * W - 1)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        have hdiv : (mB * W - 1) / W = mB - 1 := by
          rw [hdm1, Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
        rw [if_neg hnd, hdiv] at hhi
        -- Note Lmid.sum + 1 = mB*W + W - V1 - V2 <= mB*W - 1 - (V2 - W) = mB*W - 1 - shift!
        have hlm : listMaxK Lmid (mB * W - 1 - shift) = Lmid.length := by
          have h1' : Lmid.length ≤ listMaxK Lmid (mB * W - 1 - shift) :=
            (listMaxK_ge_iff (by have : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3; clear * - this hsh_le hW4; omega) le_rfl).mpr
              (by rw [h3_3B_C3_minSum_all]; clear * - hcsum hbsum hW_le hV15; omega)
          have h2' := listMaxK_le_length Lmid (mB * W - 1 - shift)
          clear * - h1' h2'; omega
        rw [hlm] at hhi; clear * - hhi hcard' hf14; omega
      · rw [h1, h2] at hhi
        have hR_ge : Lmid.sum + V₁ - 2 ≤ (if W ∣ (Lmid.sum + V₁ - 1 + shift) then Lmid.sum + V₁ - 1 + shift - 1 else Lmid.sum + V₁ - 1 + shift) - shift := by
          split_ifs <;> (clear * - hV15; omega)
        have hlm : listMaxK Lmid ((if W ∣ (Lmid.sum + V₁ - 1 + shift) then Lmid.sum + V₁ - 1 + shift - 1 else Lmid.sum + V₁ - 1 + shift) - shift) = Lmid.length := by
          have h1' : Lmid.length ≤ listMaxK Lmid ((if W ∣ (Lmid.sum + V₁ - 1 + shift) then Lmid.sum + V₁ - 1 + shift - 1 else Lmid.sum + V₁ - 1 + shift) - shift) :=
            (listMaxK_ge_iff (by clear * - hR_ge hV15; omega) le_rfl).mpr (by rw [h3_3B_C3_minSum_all]; clear * - hR_ge hV15; omega)
          have h2' := listMaxK_le_length Lmid ((if W ∣ (Lmid.sum + V₁ - 1 + shift) then Lmid.sum + V₁ - 1 + shift - 1 else Lmid.sum + V₁ - 1 + shift) - shift)
          clear * - h1' h2'; omega
        rw [hlm] at hhi
        -- R >= Lmid.sum + V1 - 2 + shift = mB*W + 2*W - W - 1 - V2 - 2 + V2 - W = mB*W - 3!
        have hR_geB : (mB - 1) * W ≤ (if W ∣ (Lmid.sum + V₁ - 1 + shift) then Lmid.sum + V₁ - 1 + shift - 1 else Lmid.sum + V₁ - 1 + shift) := by
          have : (mB - 1) * W + W = mB * W := by
            calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
              _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
          clear * - hR_ge this hbsum hcsum hW_le hV15 hW4; omega
        have hdiv_ge : mB - 1 ≤ (if W ∣ (Lmid.sum + V₁ - 1 + shift) then Lmid.sum + V₁ - 1 + shift - 1 else Lmid.sum + V₁ - 1 + shift) / W := by
          have := Nat.div_le_div_right (c := W) hR_geB
          rwa [Nat.mul_div_cancel _ (by clear * - hW4; omega)] at this
        clear * - hhi hdiv_ge hcard' hf14; omega
  -- Evaluate p first (p can ONLY HIT or JUMP!); if p JUMPs, evaluate q (q LO/TL forces q <= 5 -> contradiction with p JUMP!)
  rcases htry p q (Or.inr ⟨rfl, rfl⟩) with hsol | hp_lo | hp_hi | hp_tr | hp_tl | ⟨a_p, k_p, hap1, hapm, hkp_lt, hkp_eq, _, _, hp_max, hp_min⟩
  · exact hsol
  · exact False.elim (hno_lo_tl p (by clear * - hp7; omega) (Or.inl hp_lo))
  · exact False.elim (hno_hi_all p q (Or.inr ⟨rfl, rfl⟩) hp_hi)
  · exact False.elim (hno_tr_BC p q (Or.inr ⟨rfl, rfl⟩) hp_tr)
  · exact False.elim (hno_lo_tl p (by clear * - hp7; omega) (Or.inr hp_tl))
  · rcases htry q p (Or.inl ⟨rfl, rfl⟩) with hsol | hq_lo | hq_hi | hq_tr | hq_tl | ⟨a_q, k_q, haq1, haqm, hkq_lt, hkq_eq, _, _, hq_max, hq_min⟩
    · exact hsol
    · -- q LO_OVER => q <= 5!
      exfalso
      have hq5 : q ≤ 5 := by
        by_contra h6; exact hno_lo_tl q (by clear * - h6; omega) (Or.inl hq_lo)
      by_cases hq4e : q = 4
      · have hape : a_p = mB - 1 := by clear * - hkp_eq hkp_lt hapm hcard hq4e hmB3 hp7; omega
        have hkpe : k_p + 1 = Lmid.length := by clear * - hkp_eq hkp_lt hapm hcard hq4e hmB3 hp7; omega
        have hm1 : (mB - 1) * W + W = mB * W := by
          calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
            _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
        rw [hape, hkpe, h3_3B_C3_minSum_all] at hp_min
        clear * - hp_min hm1 hbsum hcsum hW_le hW_lt hW4; omega
      · have hq5e : q = 5 := by clear * - hq4 hq5 hq4e; omega
        -- At q = 5, LO_OVER needs L/W >= 2, impossible since L <= shift + 2 <= W + 3 < 2*W!
        set b_lo := max (max 1 (q - (W - 1))) (shift + 1)
        set L := if W ∣ b_lo then b_lo + 1 else b_lo
        have hblo_le : b_lo ≤ W + 2 := by dsimp only [b_lo]; clear * - hq5e hsh_le hW4; omega
        have hL_le : L ≤ W + 3 := by dsimp only [L]; split_ifs <;> (clear * - hblo_le; omega)
        have hdiv1 : L / W ≤ 1 := by
          have hlt : L < 2 * W := by clear * - hL_le hW4; omega
          have := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt); clear * - this; omega
        have hzero : L - shift - (V₁ - 1) = 0 := by
          have hb_le : b_lo ≤ shift + 2 := by dsimp only [b_lo]; clear * - hq5e hW4; omega
          have hb_le2 : L ≤ shift + 3 := by dsimp only [L]; split_ifs <;> (clear * - hb_le; omega)
          clear * - hb_le2 hV15; omega
        rw [hzero] at hq_lo
        have h0 : listMinK Lmid 0 = 0 := listMinK_zero Lmid
        rw [h0, add_zero] at hq_lo; clear * - hq_lo hdiv1 hq5e; omega
    · exact False.elim (hno_hi_all q p (Or.inl ⟨rfl, rfl⟩) hq_hi)
    · exact False.elim (hno_tr_BC q p (Or.inl ⟨rfl, rfl⟩) hq_tr)
    · exfalso
      have hq5 : q ≤ 5 := by
        by_contra h6; exact hno_lo_tl q (by clear * - h6; omega) (Or.inr hq_tl)
      set b_lo := max (max 1 (q - (W - 1))) (shift + 1)
      set L := if W ∣ b_lo then b_lo + 1 else b_lo
      have hL_le : L ≤ shift + 3 := by
        dsimp only [L, b_lo]
        have : max 1 (q - (W - 1)) ≤ 2 := by clear * - hq5 hW4; omega
        split_ifs <;> (clear * - this; omega)
      have hEq := hq_tl.2.2.2.2; clear * - hEq hL_le hV15; omega
    · -- (q JUMP + p JUMP): impossible!
      exfalso
      by_cases hlt : k_q + k_p + 1 < Lmid.length
      · have hapq : mB ≤ a_q + a_p := by clear * - hkq_eq hkp_eq hcard hlt hp7 hq4; omega
        have hmul : mB * W ≤ (a_q + a_p) * W := Nat.mul_le_mul_right W hapq
        rw [add_mul] at hmul
        have hms := h3_3B_minSum_add_le (a := k_q + 1) (b := k_p + 1) hsm hc1 (by clear * - hlt; omega)
        clear * - hmul hq_min hp_min hms hcsum hbsum hW_le hV21 hW4; omega
      · have hapq : a_q + a_p + 1 ≤ mB := by clear * - hkq_eq hkp_eq hcard hlt hp7 hq4; omega
        have hmul : (a_q + a_p) * W + W ≤ mB * W := by
          have := Nat.mul_le_mul_right W hapq; rw [add_mul, one_mul] at this; exact this
        rw [add_mul] at hmul
        have hS_le : Lmid.sum ≤ maxSum Lmid k_q + maxSum Lmid k_p + V₂ := by
          by_cases heq : k_q + k_p + 1 = Lmid.length
          · exact h3_3B_maxSum_add_missing_one hsm (fun y hy => (hm2 y hy).2) heq
          · have := h3_3B_maxSum_add_ge hsm hc1 (le_of_lt hkq_lt) (le_of_lt hkp_lt) (by clear * - hlt heq; omega)
            clear * - this; omega
        clear * - hmul hq_max hp_max hS_le hcsum hbsum hW_le hV21 hW4; omega

-- ============================================================================
-- Branch B1.5: W < y0 < 2*W - 1 and V2 <= 2*W + 1 (q-ALONE v1Wy + 1-shot JUMP closure!)
-- ============================================================================

private lemma h3_3B_sB0_B1_5_jump_close {d p q sA W V₁ V₂ y₀ mB a k : ℕ} {Lmid : List ℕ}
    (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hy0_gt : W < y₀) (hy0_lt : y₀ < 2 * W - 1) (hy₀_le : y₀ ≤ V₂)
    (_hV2_hi : V₂ ≤ 2 * W + 1) (hV21 : V₂ ≤ V₁) (hmB1 : 1 ≤ mB)
    (hsm : Lmid.Pairwise (· ≤ ·)) (hm2 : ∀ y ∈ Lmid, y₀ ≤ y ∧ y ≤ V₂)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + (Lmid.length + 1) + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lmid.sum + y₀ + 1 + V₁ + V₂ = d)
    (ha1 : 1 ≤ a) (ha_mB : a ≤ mB - 1) (hk_lt : k < Lmid.length) (hak : a + k = q - 3)
    (haL : q < a * W) (haR : a * W < q + (sA - (y₀ - 2)))
    (hmax : maxSum Lmid k + V₁ - 1 ≤ a * W) (hmin : a * W ≤ minSum Lmid (k + 1) + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((y₀ :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hV25 : 5 ≤ V₂ := by clear * - hW4 hy0_gt hy₀_le; omega
  have hV15 : 5 ≤ V₁ := le_trans hV25 hV21
  have hc1 : ∀ y ∈ Lmid, 1 ≤ y := fun y hy => by have := (hm2 y hy).1; clear * - this hW4 hy0_gt; omega
  set r := a * W - (maxSum Lmid k + V₁ - 1)
  have hr_le2 : r ≤ 2 := by
    have hL0 : 0 < Lmid.length := by clear * - hk_lt; omega
    have hmin_aux : ∀ (L : List ℕ) (h0 : 0 < L.length), L.Pairwise (· ≤ ·) → k < L.length →
        minSum L (k + 1) ≤ L[0]'h0 + maxSum L k := by
      intro L
      cases L with
      | nil => intro h0; simp at h0
      | cons c0 tl =>
        intro _ hpw hkl
        have hk_tl : k ≤ tl.length := by rw [List.length_cons] at hkl; clear * - hkl; omega
        have h1 : minSum (c0 :: tl) (k + 1) = c0 + minSum tl k := by simp [minSum, List.take_succ_cons]
        have h2 : minSum tl k ≤ maxSum tl k := minSum_le_maxSum (List.pairwise_cons.mp hpw).2 hk_tl
        have h3 : maxSum tl k = maxSum (c0 :: tl) k := by
          simp only [maxSum, List.length_cons]
          have : tl.length + 1 - k = (tl.length - k) + 1 := by clear * - hk_tl; omega
          rw [this, List.drop_succ_cons]
        rw [h1, ← h3]; simp only [List.getElem_cons_zero]; clear * - h2; omega
    have hmin_le := hmin_aux Lmid hL0 hsm hk_lt
    have hc0_le : Lmid[0]'hL0 ≤ V₂ := (hm2 _ (List.getElem_mem _)).2
    clear * - hmax hmin hmin_le hc0_le hV21 hV25; omega
  have hsA_ge : y₀ - 2 ≤ sA := by clear * - haL haR; omega
  have hmbW : (mB - 1) * W + 3 * W = d := by
    have : (mB - 1) * W + W = mB * W := by
      calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
        _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
    clear * - this hbsum; omega
  have haW_eq : (a - 1) * W + W = a * W := by
    calc (a - 1) * W + W = ((a - 1) + 1) * W := by rw [add_mul, one_mul]
      _ = a * W := by rw [Nat.sub_add_cancel ha1]
  by_cases hr0 : r = 0
  · -- M1_d4 (w1=1, w1'=3, v1=3, v1'=1): g | W and g | y0 with W < y0 < 2W => 2*g <= W and 2*g <= y for all y in s2!
    set L1 := Lmid.drop (Lmid.length - k)
    set L2 := Lmid.take (Lmid.length - k)
    set s₁ : Multiset ℕ := (L1 : Multiset ℕ)
    set s₂ : Multiset ℕ := y₀ ::ₘ (L2 : Multiset ℕ)
    have hsplit : s₁ + s₂ = (y₀ :: Lmid : Multiset ℕ) := by
      have h1 : (L2 : Multiset ℕ) + (L1 : Multiset ℕ) = (Lmid : Multiset ℕ) := by
        dsimp only [L1, L2]; rw [Multiset.coe_add, List.take_append_drop]
      simp only [s₁, s₂, Multiset.add_cons, multiset_coe_cons_eq]; rw [add_comm, h1]
    have hs1_card : s₁.card = k := by simp only [s₁, L1, Multiset.coe_card, List.length_drop]; clear * - hk_lt; omega
    have hs1_sum : s₁.sum = maxSum Lmid k := by simp [s₁, L1, maxSum]
    have hB2_eq : (W - 3) + (mB - (a - 1)) * W = d - (a * W - 1) - 4 := by
      have hmul : (a - 1) * W + (mB - (a - 1)) * W = mB * W := by
        rw [← add_mul, Nat.add_sub_of_le (by clear * - ha1 ha_mB; omega)]
      clear * - hmul haW_eq hbsum haR hd_eq hsA_ge hy0_gt hW4 ha1; omega
    have hC2_eq : (V₂ - 1) + s₂.sum = d - (a * W - 1) - 4 := by
      have hsum := congrArg Multiset.sum hsplit
      simp only [Multiset.sum_add, Multiset.sum_coe, List.sum_cons] at hsum
      dsimp only [r] at hr0
      rw [hs1_sum] at hsum; clear * - hsum hcsum hmax hr0 haR hd_eq hsA_ge hy0_gt hW4 hV25 hV15; omega
    exact h3_3B_sB0_B1_apply_M1_d4_easy (Lc_all := (y₀ :: Lmid : Multiset ℕ)) (s₁ := s₁) (s₂ := s₂)
      (hV := V₁) (pV := V₂) (a := a)
      hq4 hp7 hW4 hmB1 (by clear * - hV25; omega) hV21 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hd_eq
      (by simp only [Multiset.coe_card, List.length_cons]; exact hcard) hbsum
      (by simp only [Multiset.sum_coe, List.sum_cons]; clear * - hcsum; omega)
      (fun y hy => by
        rcases List.mem_cons.mp (Multiset.mem_coe.mp hy) with rfl | hm
        · clear * - hy0_gt hW4; omega
        · have := (hm2 y hm).1; clear * - this hy0_gt hW4; omega)
      ha1 (by clear * - ha_mB; omega) (by clear * - hmax; omega)
      (by clear * - haL; omega) (by clear * - haR hd_eq hsA_ge hy0_gt hW4; omega)
      hsplit (by rw [hs1_card]; exact hak) (by rw [hs1_sum]; dsimp only [r] at hr0; clear * - hmax hr0 hV15; omega)
      (by clear * - hy0_gt hy₀_le hW4; omega)
      (fun g hgW _ hgs => by
        have hg_y0 : g ∣ y₀ := hgs y₀ (Multiset.mem_cons_self _ _)
        have hg_sub : g ∣ y₀ - W := Nat.dvd_sub hg_y0 hgW
        have hg_ltW : g < W := by
          have := Nat.le_of_dvd (by clear * - hy0_gt; omega) hg_sub
          clear * - this hy0_lt; omega
        have h2gW : 2 * g ≤ W := by
          rcases hgW with ⟨m, hm⟩
          have hm2' : 2 ≤ m := by
            by_contra hlt; have : m ≤ 1 := by clear * - hlt; omega
            have : W ≤ g := by calc W = g * m := hm
              _ ≤ g * 1 := Nat.mul_le_mul_left g this
              _ = g := mul_one g
            clear * - this hg_ltW; omega
          calc 2 * g = g * 2 := by ring
            _ ≤ g * m := Nat.mul_le_mul_left g hm2'
            _ = W := hm.symm
        have h2gs : ∀ y ∈ s₂, 2 * g ≤ y := fun y hy => by
          have hy_ge : y₀ ≤ y := by
            rcases Multiset.mem_cons.mp hy with rfl | hm; exact le_rfl
            exact (hm2 y (List.mem_of_mem_take (Multiset.mem_coe.mp hm))).1
          clear * - h2gW hy0_gt hy_ge; omega
        exact h3_3B_sB0_B1_M2_gcd_of_half hB2_eq hC2_eq h2gW h2gs)
  by_cases hW4y5 : y₀ = W + 1 ∧ W = 4 ∧ r = 1
  · -- W = 4, y0 = 5, r = 1 -> M1_d3 (g | 4 and g | 5 => g = 1!)
    set L1 := Lmid.drop (Lmid.length - k)
    set L2 := Lmid.take (Lmid.length - k)
    set s₁ : Multiset ℕ := (L1 : Multiset ℕ)
    set s₂ : Multiset ℕ := y₀ ::ₘ (L2 : Multiset ℕ)
    have hsplit : s₁ + s₂ = (y₀ :: Lmid : Multiset ℕ) := by
      have h1 : (L2 : Multiset ℕ) + (L1 : Multiset ℕ) = (Lmid : Multiset ℕ) := by
        dsimp only [L1, L2]; rw [Multiset.coe_add, List.take_append_drop]
      simp only [s₁, s₂, Multiset.add_cons, multiset_coe_cons_eq]; rw [add_comm, h1]
    have hs1_card : s₁.card = k := by simp only [s₁, L1, Multiset.coe_card, List.length_drop]; clear * - hk_lt; omega
    have hs1_sum : s₁.sum = maxSum Lmid k := by simp [s₁, L1, maxSum]
    have hB2_eq : (W - 2) + (mB - (a - 1)) * W = d - (a * W - 1) - 3 := by
      have hmul : (a - 1) * W + (mB - (a - 1)) * W = mB * W := by
        rw [← add_mul, Nat.add_sub_of_le (by clear * - ha1 ha_mB; omega)]
      clear * - hmul haW_eq hbsum haR hd_eq hsA_ge hW4y5 ha1; omega
    have hC2_eq : (V₂ - 1) + s₂.sum = d - (a * W - 1) - 3 := by
      have hsum := congrArg Multiset.sum hsplit
      simp only [Multiset.sum_add, Multiset.sum_coe, List.sum_cons] at hsum
      dsimp only [r] at hW4y5
      rw [hs1_sum] at hsum; clear * - hsum hcsum hmax hW4y5 haR hd_eq hsA_ge hV25 hV15; omega
    exact h3_3B_sB0_B1_apply_M1_d3_easy (Lc_all := (y₀ :: Lmid : Multiset ℕ)) (s₁ := s₁) (s₂ := s₂)
      (hV := V₁) (pV := V₂) (a := a)
      hq4 hp7 hW4 hmB1 (by clear * - hV25; omega) hV21 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hd_eq
      (by simp only [Multiset.coe_card, List.length_cons]; exact hcard) hbsum
      (by simp only [Multiset.sum_coe, List.sum_cons]; clear * - hcsum; omega)
      (fun y hy => by
        rcases List.mem_cons.mp (Multiset.mem_coe.mp hy) with rfl | hm
        · clear * - hW4y5; omega
        · have := (hm2 y hm).1; clear * - this hW4y5; omega)
      ha1 (by clear * - ha_mB; omega) (by clear * - hmax hW4y5; omega)
      (by clear * - haL; omega) (by clear * - haR hd_eq hsA_ge hW4y5; omega)
      hsplit (by rw [hs1_card]; exact hak) (by rw [hs1_sum]; dsimp only [r] at hW4y5; clear * - hmax hW4y5 hV15; omega)
      (by clear * - hW4y5 hy₀_le; omega)
      (fun g hgW _ hgs => by
        have hg_y0 : g ∣ 5 := by have := hgs y₀ (Multiset.mem_cons_self _ _); rwa [show y₀ = 5 by clear * - hW4y5; omega] at this
        have hg_4 : g ∣ 4 := by rwa [hW4y5.2.1] at hgW
        have hg1 : g = 1 := by
          have := Nat.dvd_sub hg_y0 hg_4; exact Nat.eq_one_of_dvd_one this
        rw [hg1, one_mul]
        have hs2_2 : 2 * s₂.card ≤ s₂.sum := by
          have := multiset_sum_ge_mul_card (s := s₂) (m := 2) (fun y hy => by
            rcases Multiset.mem_cons.mp hy with rfl | hm; clear * - hW4y5; omega
            have := (hm2 y (List.mem_of_mem_take (Multiset.mem_coe.mp hm))).1; clear * - this hW4y5; omega)
          rw [mul_comm]; exact this
        have ha2W : 4 * (mB - (a - 1)) ≤ (mB - (a - 1)) * W := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hW4
        have hmin' : min (W - 2) (V₂ - 1) = 2 := by clear * - hW4y5 hy₀_le; omega
        rw [hmin']; clear * - hs2_2 hC2_eq ha2W hB2_eq hW4y5 hV25; omega)
  -- Remaining cases: 1-shot explicit h3_3B_tri3_driver!
  by_cases hy2 : W + 2 ≤ y₀
  · -- y0 >= W + 2: u1 = y0 - W + 1, u2 = W - 1, z1 = 2, z2 = y0 - 2, s3 = y0 - 3, d1 = a * W, v12 = (V1 - V2) + r!
    set v₁₂ := (V₁ - V₂) + r
    have hv12_1 : 1 ≤ v₁₂ := by dsimp only [v₁₂]; clear * - hr0; omega
    have hv12_lt : v₁₂ < V₁ := by clear * - hr_le2 hV25 hV21; omega
    have hres := h3_3B_tri3_driver (d := d) (f₁ := q) (f₂ := p) (sA := sA) (s₃ := y₀ - 3)
      (W := W) (V₁ := V₁) (V₂ := V₂) (V₃ := y₀) (u₁ := y₀ - W + 1) (u₂ := W - 1) (z₁ := 2) (z₂ := y₀ - 2)
      (mB := mB - 1) (sB_av := 0) (rB1 := 0) (rB2 := 0) (rC1 := 1) (rC2 := 0)
      (d₁ := a * W) (a₁ := a - 1) (b₁ := 0) (w₁₂ := y₀ - W + 1) (v_lo := v₁₂) (v_hi := v₁₂) (Lc := Lmid)
      (by clear * - hq4; omega) (by clear * - hp7; omega) (by clear * - hsA_ge hy0_gt hW4; omega)
      (by clear * - hd_eq; omega) (by clear * - hW4; omega) (by clear * - hV15; omega)
      (by clear * - hy2; omega) (by clear * - hW4; omega) (by decide) (by clear * - hy2 hW4; omega)
      (by clear * - hy2 hW4; omega) (by clear * - hy2 hW4; omega) (by clear * - hy2; omega)
      (by clear * - hy2; omega) (by clear * - hy2 hW4; omega)
      (by clear * - hy0_lt hW4; omega) (by clear * - hW4; omega) (by clear * - hV25; omega) (by clear * - hy2 hW4; omega)
      (by clear * - hy0_lt hV25 hW4; omega) (by clear * - hW4 hy2; omega)
      hsm hc1 (by clear * - hcard hmB1; omega) (by clear * - hmbW; omega) (by clear * - hcsum; omega)
      (by clear * - haL; omega) (by clear * - haR hsA_ge hy0_gt hW4; omega)
      (by clear * - ha1 ha_mB; omega) le_rfl (by clear * - hak ha1 hq4; omega)
      (by clear * - hak ha1 hk_lt hq4; omega) (by clear * - hy2; omega) (by clear * - hy0_lt hW4; omega)
      (by clear * - haW_eq hy0_lt hy2 hW4; omega) (by clear * - hy2 hv12_1; omega) le_rfl
      (by dsimp only [v₁₂]; clear * - hv12_lt hy0_lt hr_le2 hV25 hV21 hW4; omega)
      (by have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
          rw [this]; have hmm := minSum_le_maxSum hsm (le_of_lt hk_lt)
          clear * - hmm hmax hV25 hV21; omega)
      (by have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
          rw [this]; clear * - hmax hV25 hV21; omega)
      (Or.inr (Or.inl (by
        have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
        rw [this]; clear * - hmax hV25 hV21; omega)))
      (fun _ _ _ => Or.inl (by decide))
      (fun _ _ _ => Or.inr (Or.inl ⟨by clear * - hW4 hy2; omega, by clear * - hW4; omega⟩))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, by rw [hfx, Multiset.cons_swap], ?_, ?_, hxyz, htr⟩
    · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
      congr 1; congr 1; rw [← Multiset.replicate_succ, Nat.sub_add_cancel hmB1]
    · rw [hfz]; simp only [add_zero, Multiset.replicate_one]
      congr 1
  · -- y0 = W + 1: u1 = 3, u2 = W - 2, z1 = 1, z2 = W, s3 = W - 2!
    have hy0_eq : y₀ = W + 1 := by clear * - hy0_gt hy2; omega
    by_cases hW5 : 5 ≤ W
    · -- W >= 5: d1 = a * W + 1, w12 = 4 < W, v12 = (V1 - V2) + r!
      set v₁₂ := (V₁ - V₂) + r
      have hv12_1 : 1 ≤ v₁₂ := by dsimp only [v₁₂]; clear * - hr0; omega
      have hv12_lt : v₁₂ < V₁ := by clear * - hr_le2 hV25 hV21; omega
      have hres := h3_3B_tri3_driver (d := d) (f₁ := q) (f₂ := p) (sA := sA) (s₃ := W - 2)
        (W := W) (V₁ := V₁) (V₂ := V₂) (V₃ := y₀) (u₁ := 3) (u₂ := W - 2) (z₁ := 1) (z₂ := W)
        (mB := mB - 1) (sB_av := 0) (rB1 := 0) (rB2 := 0) (rC1 := 1) (rC2 := 0)
        (d₁ := a * W + 1) (a₁ := a - 1) (b₁ := 0) (w₁₂ := 4) (v_lo := v₁₂) (v_hi := v₁₂) (Lc := Lmid)
        (by clear * - hq4; omega) (by clear * - hp7; omega) (by clear * - hsA_ge hy0_eq hW5; omega)
        (by clear * - hd_eq; omega) (by clear * - hW5; omega) (by clear * - hV15; omega)
        (by decide) (by clear * - hW5; omega) le_rfl (by clear * - hW5; omega)
        (by clear * - hW5; omega) (by clear * - hW5; omega) (by decide)
        (by decide) (by clear * - hW5; omega)
        (by clear * - hW5; omega) (by clear * - hW5; omega) (by clear * - hV25; omega) (by clear * - hy0_eq; omega)
        (by clear * - hW5 hV25; omega) (by clear * - hW5 hy0_eq; omega)
        hsm hc1 (by clear * - hcard hmB1; omega) (by clear * - hmbW; omega) (by clear * - hcsum; omega)
        (by clear * - haL; omega) (by clear * - haR hsA_ge hy0_eq hW5; omega)
        (by clear * - ha1 ha_mB; omega) le_rfl (by clear * - hak ha1 hq4; omega)
        (by clear * - hak ha1 hk_lt hq4; omega) (by decide) (by clear * - hW5; omega)
        (by clear * - haW_eq hW5; omega) (by clear * - hv12_1; omega) le_rfl
        (by dsimp only [v₁₂]; clear * - hv12_lt hW5 hr_le2 hV25 hV21; omega)
        (by have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
            rw [this]; have hmm := minSum_le_maxSum hsm (le_of_lt hk_lt)
            clear * - hmm hmax hV25 hV21; omega)
        (by have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
            rw [this]; clear * - hmax hV25 hV21; omega)
        (Or.inr (Or.inl (by
          have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
          rw [this]; clear * - hmax hV25 hV21; omega)))
        (fun _ _ _ => Or.inl (by decide))
        (fun _ _ _ => Or.inr (Or.inr (Or.inl ⟨by clear * - hW5 hy0_eq; omega, by clear * - hy0_eq; omega⟩)))
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      refine ⟨x, y, z, by rw [hfx, Multiset.cons_swap], ?_, ?_, hxyz, htr⟩
      · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
        congr 1; congr 1; rw [← Multiset.replicate_succ, Nat.sub_add_cancel hmB1]
      · rw [hfz]; simp only [add_zero, Multiset.replicate_one]
        congr 1
    · -- W = 4, y0 = 5, r >= 2: d1 = a * 4, w12 = 3, v12 = (V1 - V2) + r - 1 >= 1!
      have hW4e : W = 4 := by clear * - hW4 hW5; omega
      have hr2 : 2 ≤ r := by clear * - hr0 hW4y5 hy0_eq hW4e; omega
      set v₁₂ := (V₁ - V₂) + r - 1
      have hv12_1 : 1 ≤ v₁₂ := by dsimp only [v₁₂]; clear * - hr2; omega
      have hv12_lt : v₁₂ < V₁ := by clear * - hr_le2 hV25 hV21; omega
      have hres := h3_3B_tri3_driver (d := d) (f₁ := q) (f₂ := p) (sA := sA) (s₃ := 2)
        (W := 4) (V₁ := V₁) (V₂ := V₂) (V₃ := 5) (u₁ := 3) (u₂ := 2) (z₁ := 1) (z₂ := 4)
        (mB := mB - 1) (sB_av := 0) (rB1 := 0) (rB2 := 0) (rC1 := 1) (rC2 := 0)
        (d₁ := a * 4) (a₁ := a - 1) (b₁ := 0) (w₁₂ := 3) (v_lo := v₁₂) (v_hi := v₁₂) (Lc := Lmid)
        (by clear * - hq4; omega) (by clear * - hp7; omega) (by clear * - hsA2; omega)
        (by clear * - hd_eq; omega) (by decide) (by clear * - hV15; omega)
        (by decide) (by decide) le_rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by clear * - hV25; omega) (by decide)
        (by clear * - hV25; omega) (by decide)
        hsm hc1 (by clear * - hcard hmB1; omega) (by rw [← hW4e]; exact hmbW)
        (by rw [show y₀ = 5 by clear * - hy0_eq hW4e; omega] at hcsum; clear * - hcsum; omega)
        (by rw [← hW4e]; clear * - haL; omega)
        (by rw [← hW4e]; rw [show y₀ = 5 by clear * - hy0_eq hW4e; omega] at haR; clear * - haR hsA2; omega)
        (by clear * - ha1 ha_mB; omega) le_rfl (by clear * - hak ha1 hq4; omega)
        (by clear * - hak ha1 hk_lt hq4; omega) (by decide) (by decide)
        (by rw [← hW4e]; clear * - haW_eq hW4e; omega) (by clear * - hv12_1; omega) le_rfl
        (by dsimp only [v₁₂]; clear * - hv12_lt hr_le2 hV25 hV21; omega)
        (by have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
            rw [this]; have hmm := minSum_le_maxSum hsm (le_of_lt hk_lt)
            rw [← hW4e]; clear * - hmm hmax hV25 hV21 hr2; omega)
        (by have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
            rw [this]; rw [← hW4e]; clear * - hmax hV25 hV21 hr2; omega)
        (Or.inr (Or.inl (by
          have : q - 3 - (a - 1 + 0 + 0 + 1) = k := by clear * - hak ha1 hq4; omega
          rw [this]; rw [← hW4e]; clear * - hmax hV25 hV21 hr2; omega)))
        (fun _ _ _ => Or.inl (by decide))
        (fun _ _ _ => Or.inr (Or.inr (Or.inl ⟨by decide, Nat.zero_le _⟩)))
      rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      refine ⟨x, y, z, by rw [hfx, Multiset.cons_swap], ?_, ?_, hxyz, htr⟩
      · rw [hfy, ← hW4e]; simp only [Multiset.replicate_zero, add_zero]
        congr 1; congr 1; rw [← Multiset.replicate_succ, Nat.sub_add_cancel hmB1]
      · rw [hfz, show (5 : ℕ) = y₀ by clear * - hy0_eq hW4e; omega]; simp only [add_zero, Multiset.replicate_one]
        congr 1

private lemma h3_3B_sB0_B1_5 {d p q sA W V₁ V₂ y₀ mB : ℕ} {Lmid : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hy0_gt : W < y₀) (hy0_lt : y₀ < 2 * W - 1) (hy₀_le : y₀ ≤ V₂)
    (hV2_hi : V₂ ≤ 2 * W + 1) (hV21 : V₂ ≤ V₁) (hy₀_lt : y₀ < V₁) (hmB1 : 1 ≤ mB)
    (hsm : Lmid.Pairwise (· ≤ ·)) (hm2 : ∀ y ∈ Lmid, y₀ ≤ y ∧ y ≤ V₂)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + (Lmid.length + 1) + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lmid.sum + y₀ + 1 + V₁ + V₂ = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ ((y₀ :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hV25 : 5 ≤ V₂ := by clear * - hW4 hy0_gt hy₀_le; omega
  have hV15 : 5 ≤ V₁ := le_trans hV25 hV21
  have hV16 : 6 ≤ V₁ := by clear * - hW4 hy0_gt hy₀_lt; omega
  have hc2 : ∀ y ∈ Lmid, 2 ≤ y := fun y hy => by have := (hm2 y hy).1; clear * - this hW4 hy0_gt; omega
  have hc1 : ∀ y ∈ Lmid, 1 ≤ y := fun y hy => le_trans (by decide) (hc2 y hy)
  have hgap : maxGapOk (V₁ - 2) Lmid :=
    c1_p42_maxGapOk_of_ge2_le hc2 (fun y hy => le_trans (hm2 y hy).2 hV21)
  have h5L : 5 * Lmid.length ≤ Lmid.sum := by
    have := List.card_nsmul_le_sum Lmid 5 (fun y hy => by have := (hm2 y hy).1; clear * - this hW4 hy0_gt; omega)
    simpa [smul_eq_mul, mul_comm] using this
  have hWL : (W + 1) * Lmid.length ≤ Lmid.sum := by
    have := List.card_nsmul_le_sum Lmid (W + 1) (fun y hy => by have := (hm2 y hy).1; clear * - this hy0_gt; omega)
    simpa [smul_eq_mul, mul_comm] using this
  have hmB3 : 3 ≤ mB := by
    by_contra hlt; have hm2' : mB ≤ 2 := by clear * - hlt; omega
    have h4W : d ≤ 4 * W := by
      have : (mB + 2) * W ≤ 4 * W := Nat.mul_le_mul_right W (by clear * - hm2'; omega)
      rw [add_mul] at this; clear * - this hbsum; omega
    have hn3 : 3 ≤ Lmid.length := by clear * - hcard hm2' hp7 hq4; omega
    have h3W : 3 * W + 3 ≤ Lmid.sum := by
      have : 3 * (W + 1) ≤ (W + 1) * Lmid.length := by rw [mul_comm]; exact Nat.mul_le_mul_left (W + 1) hn3
      clear * - this hWL; omega
    clear * - h4W h3W hcsum hy0_gt hy₀_le hV21; omega
  set s₂ := y₀ - 2
  have hsA_ge : s₂ + 2 ≤ sA := by
    have h1 : 5 * (p + q) ≤ 5 * mB + d + 30 - (V₁ + V₂ + y₀) := by clear * - hcard hcsum h5L; omega
    have h2 : 5 * sA + 15 + 5 * (p + q) = 5 * d := by clear * - hd_eq; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h3W : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3
    clear * - h1 h2 hbsum h4m h3W hy0_gt hy0_lt hy₀_le hV21 hW4; omega
  have hq_le_B : q + 2 ≤ (mB - 1) * W + W - 1 := by
    have hm1 : (mB - 1) * W + W = mB * W := by
      calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
        _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
    rw [hm1]
    have h2q : 2 * q ≤ mB + Lmid.length + 6 := by clear * - hcard hqp; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h3W : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3
    clear * - h2q hcsum hbsum h5L h4m h3W hy0_gt hy₀_le hV21 hW4; omega
  have hq_le_C : q + 2 ≤ Lmid.sum + V₁ - 1 := by
    have h2q : 2 * q ≤ mB + Lmid.length + 6 := by clear * - hcard hqp; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h2S : d ≤ 2 * (Lmid.sum + V₁) + y₀ + 1 := by clear * - hcsum hV21; omega
    have h3W : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3
    clear * - h2q h4m h5L h2S h3W hbsum hy0_lt hy0_gt hV25 hV21 hW4; omega
  have hdiff : (W - 1) * (Lmid.sum - Lmid.length) ≤
      Lmid.length + (W * (sA + 8) - (W - 1) * (V₁ + V₂ + y₀ + 1) - W) := by
    have hEq := h3_3B_sB0_c2h_diff_L (Lc := Lmid) (mB_rem := mB - 1) (rC := 1) (b_used := 1)
      (C_fixed := V₁ + V₂ + y₀ + 1) hW4 hp7 hq4 hd_eq (by clear * - hcard hmB1 hp7 hq4; omega)
      (by have : (mB - 1 + 2 + 1) * W = (mB + 2) * W := by congr 1; clear * - hmB1; omega
          rw [this, add_mul]; exact hbsum)
      (by clear * - hcsum; omega) (by clear * - h5L; omega)
    rw [show sA + 7 + 1 = sA + 8 by clear * -; omega] at hEq
    clear * - hEq; omega
  have hmargin : W * (sA + 8) - (W - 1) * (V₁ + V₂ + y₀ + 1) - W < W * (sA - s₂ + 1) := by
    have h1 : (W - 1) * (3 * y₀ + 1) ≤ (W - 1) * (V₁ + V₂ + y₀ + 1) :=
      Nat.mul_le_mul_left (W - 1) (by clear * - hy₀_le hV21; omega)
    have h2 : (W - 1) * (3 * y₀ + 1) + (3 * y₀ + 1) = W * (3 * y₀ + 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by clear * - hW4; omega)]
    have h3 : W * (s₂ + 6) + W * (2 * y₀ - 3) = W * (3 * y₀ + 1) := by
      rw [← mul_add]; congr 1; clear * - hy0_gt hW4; omega
    have h4 : 3 * y₀ + 1 < W * (2 * y₀ - 3) := by
      have : 4 * (2 * y₀ - 3) ≤ W * (2 * y₀ - 3) := Nat.mul_le_mul_right _ hW4
      clear * - this hy0_gt hW4; omega
    have hWs : W * (sA - s₂ + 1) + W * (s₂ + 6) = W * (sA + 7) := by
      rw [← mul_add]; congr 1; clear * - hsA_ge; omega
    have hW8 : W * (sA + 8) = W * (sA + 7) + W := by ring
    have hpos : 1 ≤ W * (sA - s₂ + 1) := Nat.mul_pos (by clear * - hW4; omega) (by omega)
    clear * - h1 h2 h3 h4 hWs hW8 hpos; omega
  have hgcd : 2 * Nat.gcd W y₀ ≤ y₀ := by
    rw [Nat.gcd_comm]; exact h3_gcd_le_half_of_lt (by clear * - hW4; omega) hy0_gt
  have ht₂ := h3_m2_v1xy (x := W) (y := y₀) (by clear * - hW4; omega) hy0_gt hgcd
  have hmbW : (mB - 1) * W + W = mB * W := by
    calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
      _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
  have hres := h3_3B_sB0_c2h_pick_or_fail (d := d) (f₀ := q) (f₁ := p) (sA := sA)
    (W := W) (V₁ := V₁) (V₂ := V₂) (w₂ := 1 + y₀ - W) (v₂ := 1) (d₂ := 1 + y₀)
    (rC := 1) (mB := mB - 1)
    (d_hi := min (q + (sA - s₂)) (min (mB * W - 1) (Lmid.sum + V₁ - 1)))
    (B₂' := {W}) (C₂' := {y₀}) (Lc := Lmid)
    (by clear * - hq4; omega) (by clear * - hp7; omega) (by clear * - hd_eq; omega)
    (by clear * - hW4; omega) (by clear * - hV15; omega) (by clear * - hW4 hV15; omega)
    (by clear * - hy0_gt hW4; omega) (by clear * - hsA_ge hy0_gt hW4; omega)
    (by clear * - hy0_lt; omega) (by clear * - hV25; omega) (by clear * - hy0_lt hV25; omega)
    (by simp) (by simp; clear * - hy0_gt; omega) (by simp) ht₂
    hsm hc1 hgap (by clear * - hcard hmB1 hp7 hq4; omega)
    (by simp; clear * - hmbW hbsum; omega) (by simp; clear * - hcsum; omega)
    (Or.inl le_rfl)
    (le_min (by clear * - hsA_ge; omega) (le_min (by clear * - hq_le_B hmbW; omega) hq_le_C))
    (le_trans (min_le_left _ _) (by clear * - hd_eq hsA_ge hy0_gt hW4; omega))
    (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by clear * - hmbW; omega)))
    (le_trans (min_le_right _ _) (min_le_right _ _))
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ | hq_lo | hq_hi | hq_tr | hq_tl | ⟨a_q, k_q, haq1, haqm, hkq_lt, hkq_eq, hqL, hqR, hq_max, hq_min⟩
  · refine ⟨x, y, z, by rw [hfx, Multiset.cons_swap], ?_, ?_, hxyz, htr⟩
    · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
      congr 1; congr 1
      rw [Multiset.add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel hmB1]
    · rw [hfz]; congr 1; congr 1
      rw [Multiset.replicate_one, multiset_coe_cons_eq, ← Multiset.singleton_add]; ac_rfl
  · -- q LO_OVER: impossible (V1 >= 5, every y in Lmid >= 5)!
    exfalso
    set L := if W ∣ q then q + 1 else q
    set k := listMinK Lmid (L - (V₁ - 1))
    change q - 3 < L / W + k at hq_lo
    have hL_le : L ≤ q + 1 := by dsimp only [L]; split_ifs <;> (clear * -; omega)
    have hmod_pos : 1 ≤ L % W := h3_3B_sB0_L_mod_pos (by clear * - hW4; omega) q
    have hdm : W * (L / W) + L % W = L := Nat.div_add_mod L W
    have h4 : 4 * (L / W) + 1 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hmod_pos; omega
    by_cases hk0 : k = 0
    · rw [hk0, add_zero] at hq_lo
      by_cases hq4e : q = 4
      · have hL5 : L ≤ 5 := by clear * - hL_le hq4e; omega
        clear * - hq_lo h4 hL5 hq4e; omega
      · clear * - hq_lo h4 hL_le hq4 hq4e; omega
    · have hmax_lt : maxSum Lmid (k - 1) < L - (V₁ - 1) := by
        have hnot : ¬ (listMinK Lmid (L - (V₁ - 1)) ≤ k - 1) := by clear * - hk0; omega
        by_cases hct : L - (V₁ - 1) ≤ Lmid.sum
        · have hk1 : k - 1 ≤ Lmid.length := by have := listMinK_le_length Lmid (L - (V₁ - 1)); clear * - this hk0; omega
          by_contra hge; exact hnot ((listMinK_le_iff hct hk1).mpr (by clear * - hge; omega))
        · have := maxSum_le_sum Lmid (k - 1); clear * - this hct; omega
      have h5k : 5 * (k - 1) ≤ maxSum Lmid (k - 1) := by
        have hk1 : k - 1 ≤ Lmid.length := by have := listMinK_le_length Lmid (L - (V₁ - 1)); clear * - this hk0; omega
        have hlen : (Lmid.drop (Lmid.length - (k - 1))).length = k - 1 := by rw [List.length_drop]; clear * - hk1; omega
        have := List.card_nsmul_le_sum (Lmid.drop (Lmid.length - (k - 1))) 5 (fun y hy => by
          have := (hm2 y (List.mem_of_mem_drop hy)).1; clear * - this hW4 hy0_gt; omega)
        rw [hlen, smul_eq_mul, mul_comm] at this; exact this
      clear * - hq_lo h4 h5k hmax_lt hk0 hL_le hq4 hV16; omega
  · -- q HI_UNDER: impossible at all 3 bounds!
    exfalso
    rcases min_choice (q + (sA - s₂)) (min (mB * W - 1) (Lmid.sum + V₁ - 1)) with h1 | h1
    · rw [h1] at hq_hi
      have hf1_bnd : (1 + 1) * W + s₂ + 3 < (W - 1) * p + 1 * W := by
        have : 7 * (W - 1) ≤ (W - 1) * p := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hp7
        clear * - this hy0_lt hW4; omega
      exact h3_3B_sB0_c2h_no_hi_sA (d := d) (f₀ := q) (f₁ := p) (sA := sA) (Lc := Lmid) (mB_rem := mB - 1) (rC := 1) (b_used := 1) (s₂ := s₂)
        hW4 hq4 (by clear * - hp7; omega) hsA_ge (by clear * - hd_eq; omega) (by clear * - hcard hmB1 hp7 hq4; omega)
        (by have : (mB - 1 + 2 + 1) * W = (mB + 2) * W := by congr 1; clear * - hmB1; omega
            rw [this, add_mul]; exact hbsum)
        hsm hc1 hdiff hmargin hf1_bnd (Or.inl hq_hi)
    · rcases min_choice (mB * W - 1) (Lmid.sum + V₁ - 1) with h2 | h2
      · rw [h1, h2] at hq_hi
        have hdm1 : mB * W - 1 = W * (mB - 1) + (W - 1) := by
          calc mB * W - 1 = ((mB - 1) + 1) * W - 1 := by rw [Nat.sub_add_cancel hmB1]
            _ = W * (mB - 1) + (W - 1) := by rw [add_mul, one_mul, mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ (mB * W - 1)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        have hdiv : (mB * W - 1) / W = mB - 1 := by
          rw [hdm1, Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
        rw [if_neg hnd, hdiv] at hq_hi
        have hlm : listMaxK Lmid (mB * W - 1) = Lmid.length := by
          have h3W : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3
          have h1' : Lmid.length ≤ listMaxK Lmid (mB * W - 1) :=
            (listMaxK_ge_iff (by clear * - h3W hW4; omega) le_rfl).mpr
              (by rw [h3_3B_C3_minSum_all]; clear * - hcsum hbsum hy0_gt hy₀_le hV21; omega)
          have h2' := listMaxK_le_length Lmid (mB * W - 1)
          clear * - h1' h2'; omega
        rw [hlm] at hq_hi; clear * - hq_hi hcard hqp hp7 hq4 hmB1; omega
      · rw [h1, h2] at hq_hi
        have hR_ge : Lmid.sum + V₁ - 2 ≤ (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) := by
          split_ifs <;> (clear * -; omega)
        have hlm : listMaxK Lmid (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) = Lmid.length := by
          have h1' : Lmid.length ≤ listMaxK Lmid (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) :=
            (listMaxK_ge_iff (by clear * - hR_ge hV15; omega) le_rfl).mpr (by rw [h3_3B_C3_minSum_all]; clear * - hR_ge hV15; omega)
          have h2' := listMaxK_le_length Lmid (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1)
          clear * - h1' h2'; omega
        rw [hlm] at hq_hi
        have hqn : Lmid.length < q - 3 := lt_of_le_of_lt (Nat.le_add_left _ _) hq_hi
        set a_q := q - 3 - Lmid.length
        have hR_lt : (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) < a_q * W := by
          have h1' : (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) / W < a_q := by clear * - hq_hi hqn; omega
          have hdm := Nat.div_add_mod (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) W
          have hlt := Nat.mod_lt (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) (y := W) (by clear * - hW4; omega)
          have hmul : W * ((if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) / W) + W ≤ a_q * W := by
            rw [← mul_add_one, mul_comm a_q W]; exact Nat.mul_le_mul_left W h1'
          clear * - hdm hlt hmul; omega
        by_cases hL0 : Lmid.length = 0
        · have hS0 : Lmid.sum = 0 := by rw [List.eq_nil_of_length_eq_zero hL0, List.sum_nil]
          have hmB5 : 5 ≤ mB := by clear * - hcard hL0 hp7 hq4; omega
          have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
          have h2a : 2 * a_q ≤ mB := by clear * - hcard hqp hqn; omega
          have h2aW : 2 * (a_q * W) ≤ mB * W := by rw [← mul_assoc]; exact Nat.mul_le_mul_right W h2a
          clear * - hR_ge hR_lt h2aW h5W hS0 hcsum hbsum hV2_hi hy0_lt hW4; omega
        · have h2a : 2 * a_q ≤ mB - 1 := by clear * - hcard hqp hqn hL0; omega
          have h2aW : 2 * (a_q * W) ≤ (mB - 1) * W := by rw [← mul_assoc]; exact Nat.mul_le_mul_right W h2a
          have h2S : mB * W + 1 ≤ 2 * (Lmid.sum + V₁) := by clear * - hcsum hbsum hV21 hy0_lt; omega
          clear * - hR_ge hR_lt h2aW h2S hmbW hW4; omega
  · -- q TRAP_R: impossible at all 3 bounds!
    exfalso
    rcases min_choice (q + (sA - s₂)) (min (mB * W - 1) (Lmid.sum + V₁ - 1)) with h1 | h1
    · rw [h1] at hq_tr
      have hf1_bnd : (1 + 1) * W + s₂ + 3 < (W - 1) * p + 1 * W := by
        have : 7 * (W - 1) ≤ (W - 1) * p := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hp7
        clear * - this hy0_lt hW4; omega
      exact h3_3B_sB0_c2h_no_hi_sA (d := d) (f₀ := q) (f₁ := p) (sA := sA) (Lc := Lmid) (mB_rem := mB - 1) (rC := 1) (b_used := 1) (s₂ := s₂)
        hW4 hq4 (by clear * - hp7; omega) hsA_ge (by clear * - hd_eq; omega) (by clear * - hcard hmB1 hp7 hq4; omega)
        (by have : (mB - 1 + 2 + 1) * W = (mB + 2) * W := by congr 1; clear * - hmB1; omega
            rw [this, add_mul]; exact hbsum)
        hsm hc1 hdiff hmargin hf1_bnd (Or.inr ⟨hq_tr.1, hq_tr.2.1, hq_tr.2.2.2.1, hq_tr.2.2.2.2⟩)
    · rcases min_choice (mB * W - 1) (Lmid.sum + V₁ - 1) with h2 | h2
      · rw [h1, h2] at hq_tr
        have hdm1 : mB * W - 1 = W * (mB - 1) + (W - 1) := by
          calc mB * W - 1 = ((mB - 1) + 1) * W - 1 := by rw [Nat.sub_add_cancel hmB1]
            _ = W * (mB - 1) + (W - 1) := by rw [add_mul, one_mul, mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ (mB * W - 1)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        have hmod : (mB * W - 1) % W = W - 1 := by rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
        have h1' := hq_tr.1; rw [if_neg hnd, hmod] at h1'; clear * - h1' hW4; omega
      · rw [h1, h2] at hq_tr
        have hR_ge : Lmid.sum + V₁ - 2 ≤ (if W ∣ (Lmid.sum + V₁ - 1) then Lmid.sum + V₁ - 1 - 1 else Lmid.sum + V₁ - 1) := by
          split_ifs <;> (clear * -; omega)
        have hms := h3_3B_C3_minSum_le_sum hq_tr.2.2.2.1
        have hEq := hq_tr.2.2.2.2
        clear * - hR_ge hms hEq hV15; omega
  · -- q TRAP_L: impossible (V1 >= 5, L % W = W - 1 => L = q)!
    exfalso
    set L := if W ∣ q then q + 1 else q
    have hL_eq : L = q := by
      dsimp only [L]; split_ifs with hd
      · exfalso
        have h1 : (q + 1) % W = 1 := by rcases hd with ⟨m, rfl⟩; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
        have h2 : (q + 1) % W = W - 1 := by have := hq_tl.1; dsimp only [L] at this; rwa [if_pos hd] at this
        clear * - h1 h2 hW4; omega
      · rfl
    have hdm : W * (L / W) + (W - 1) = L := by have := Nat.div_add_mod L W; rw [hq_tl.1] at this; exact this
    have h4 : 4 * (L / W) + 3 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hW4; omega
    set k := q - 3 - L / W
    have h5k : 5 * k ≤ maxSum Lmid k := by
      have hlen : (Lmid.drop (Lmid.length - k)).length = k := by rw [List.length_drop]; have := hq_tl.2.2.2.1; clear * - this; omega
      have := List.card_nsmul_le_sum (Lmid.drop (Lmid.length - k)) 5 (fun y hy => by
        have := (hm2 y (List.mem_of_mem_drop hy)).1; clear * - this hW4 hy0_gt; omega)
      rw [hlen, smul_eq_mul, mul_comm] at this; exact this
    have hEq := hq_tl.2.2.2.2
    clear * - h4 h5k hEq hL_eq hq_tl hq4 hV15; omega
  · -- q JUMPs: close immediately in 1 shot!
    have hqL' : q < a_q * W := by
      have : q ≤ (if W ∣ q then q + 1 else q) := by split_ifs <;> (clear * -; omega)
      clear * - this hqL; omega
    have hqR' : a_q * W < q + (sA - (y₀ - 2)) := by
      have : (if W ∣ min (q + (sA - s₂)) (min (mB * W - 1) (Lmid.sum + V₁ - 1)) then
          min (q + (sA - s₂)) (min (mB * W - 1) (Lmid.sum + V₁ - 1)) - 1 else
          min (q + (sA - s₂)) (min (mB * W - 1) (Lmid.sum + V₁ - 1))) ≤ q + (sA - s₂) := by
        split_ifs
        · exact le_trans (Nat.sub_le _ _) (min_le_left _ _)
        · exact min_le_left _ _
      clear * - this hqR; omega
    exact h3_3B_sB0_B1_5_jump_close hq4 hqp hp7 hsA2 hW4 hy0_gt hy0_lt hy₀_le hV2_hi hV21 hmB1
      hsm hm2 hd_eq hcard hbsum hcsum haq1 haqm hkq_lt hkq_eq hqL' hqR' hq_max hq_min

-- ============================================================================
-- Branch B1.6bc: Unified W1_m1f for V2 = 2*W (6b) and y0 = 2*W, V2 = 2*W+1 (6c)
-- ============================================================================

private lemma h3_3B_sB0_B1_6bc {d p q sA W V₁ mB : ℕ} {Lc : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (_hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hV1_ge : 2 * W ≤ V₁) (hmB1 : 1 ≤ mB) (hLpos : 1 ≤ Lc.length)
    (hsc : Lc.Pairwise (· ≤ ·))
    (hLc_bnd : ∀ y ∈ Lc, 2 * W - 1 ≤ y ∧ y ≤ 2 * W + 1 ∧ y ≤ V₁)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + Lc.length + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lc.sum + 1 + V₁ + 2 * W = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ (2 * W) ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hV18 : 8 ≤ V₁ := by clear * - hW4 hV1_ge; omega
  have hc2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => by have := (hLc_bnd y hy).1; clear * - this hW4; omega
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => le_trans (by decide) (hc2 y hy)
  have hgap : maxGapOk (V₁ - 2) Lc :=
    c1_p42_maxGapOk_of_ge2_le hc2 (fun y hy => (hLc_bnd y hy).2.2)
  have h7L : 7 * Lc.length ≤ Lc.sum := by
    have := List.card_nsmul_le_sum Lc 7 (fun y hy => by have := (hLc_bnd y hy).1; clear * - this hW4; omega)
    simpa [smul_eq_mul, mul_comm] using this
  have h2W1L : (2 * W - 1) * Lc.length ≤ Lc.sum := by
    have := List.card_nsmul_le_sum Lc (2 * W - 1) (fun y hy => (hLc_bnd y hy).1)
    simpa [smul_eq_mul, mul_comm] using this
  have hmB5 : 5 ≤ mB := by
    by_contra hlt; have hm4 : mB ≤ 4 := by clear * - hlt; omega
    have hd_le : d ≤ 6 * W := by
      have : (mB + 2) * W ≤ 6 * W := Nat.mul_le_mul_right W (by clear * - hm4; omega)
      rw [add_mul] at this; clear * - this hbsum; omega
    have hL1 : 2 * W - 1 ≤ Lc.sum := by
      calc 2 * W - 1 = (2 * W - 1) * 1 := (mul_one _).symm
        _ ≤ (2 * W - 1) * Lc.length := Nat.mul_le_mul_left _ hLpos
        _ ≤ Lc.sum := h2W1L
    by_cases hL2 : 2 ≤ Lc.length
    · have : 2 * (2 * W - 1) ≤ Lc.sum := by
        calc 2 * (2 * W - 1) = (2 * W - 1) * 2 := mul_comm _ _
          _ ≤ (2 * W - 1) * Lc.length := Nat.mul_le_mul_left _ hL2
          _ ≤ Lc.sum := h2W1L
      clear * - hd_le this hcsum hV1_ge hW4; omega
    · have hL1e : Lc.length = 1 := by clear * - hLpos hL2; omega
      clear * - hcard hm4 hL1e hp7 hq4; omega
  set s₂ := 2 * W - 4
  have hsA_ge : s₂ + 2 ≤ sA := by
    have h1 : 7 * (p + q) ≤ 7 * mB + d + 35 - (V₁ + 2 * W) := by clear * - hcard hcsum h7L; omega
    have h2 : 7 * sA + 21 + 7 * (p + q) = 7 * d := by clear * - hd_eq; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
    clear * - h1 h2 hbsum h4m h5W hV1_ge hW4; omega
  have hC_eq : Lc.sum + V₁ - 1 = mB * W - 2 := by clear * - hbsum hcsum hV18; omega
  have hp_le_C : p + 2 ≤ mB * W - 2 := by
    have h1 : 4 * (p + q) ≤ 4 * mB + 4 * Lc.length + 20 := by clear * - hcard; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
    clear * - h1 h4m h5W h7L hcsum hbsum hV1_ge hq4 hW4; omega
  have hdiff : (W - 1) * (Lc.sum - Lc.length) ≤
      Lc.length + (W * (sA + 7) - (W - 1) * (V₁ + 2 * W + 1) - W) := by
    have hEq := h3_3B_sB0_c2h_diff_L (Lc := Lc) (mB_rem := mB - 1) (rC := 0) (b_used := 1)
      (C_fixed := V₁ + 2 * W + 1) hW4 hp7 hq4 hd_eq (by clear * - hcard hmB1 hp7 hq4; omega)
      (by have : (mB - 1 + 2 + 1) * W = (mB + 2) * W := by congr 1; clear * - hmB1; omega
          rw [this, add_mul]; exact hbsum)
      (by clear * - hcsum; omega) (by clear * - h7L; omega)
    rw [show sA + 7 + 0 = sA + 7 by clear * -; omega] at hEq
    clear * - hEq; omega
  have hmargin : W * (sA + 7) - (W - 1) * (V₁ + 2 * W + 1) - W < W * (sA - s₂ + 1) := by
    have h1 : (W - 1) * (4 * W + 1) ≤ (W - 1) * (V₁ + 2 * W + 1) :=
      Nat.mul_le_mul_left (W - 1) (by clear * - hV1_ge; omega)
    have h2 : (W - 1) * (4 * W + 1) + (4 * W + 1) = W * (4 * W + 1) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by clear * - hW4; omega)]
    have h3 : W * (4 * W + 1) = 4 * (W * W) + W := by ring
    have h4 : W * (2 * W + 1) = 2 * (W * W) + W := by ring
    have h4W : 4 * W ≤ W * W := by rw [mul_comm]; exact Nat.mul_le_mul_left W hW4
    have hWs : W * (sA - s₂ + 1) + W * (2 * W + 1) = W * (sA + 6) := by
      rw [← mul_add]; congr 1; clear * - hsA_ge hW4; omega
    have hW7 : W * (sA + 7) = W * (sA + 6) + W := by ring
    have hpos : 1 ≤ W * (sA - s₂ + 1) := Nat.mul_pos (by clear * - hW4; omega) (by omega)
    clear * - h1 h2 h3 h4 h4W hWs hW7 hW4 hpos; omega
  have ht₂ := h3_m2_x1 (x := W) (w₂ := W - 1) (by clear * - hW4; omega) (by clear * - hW4; omega)
    (by clear * - hW4; omega)
  have hmbW : (mB - 1) * W + W = mB * W := by
    calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
      _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
  have htry : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      (∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
        fullCycleType z = V₁ ::ₘ (2 * W) ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1) ∧
        x * y * z = 1 ∧ Transitive x y z) ∨
      (∃ a k, 1 ≤ a ∧ a ≤ mB - 1 ∧ k < Lc.length ∧ a + k = f₀ - 3 ∧ f₀ < a * W ∧ a * W < f₀ + (sA - s₂) ∧
        maxSum Lc k + V₁ - 1 ≤ a * W ∧ a * W ≤ minSum Lc (k + 1) + 1) := by
    intro f₀ f₁ hfp
    have hf04 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hf14 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hdeq' : f₀ + f₁ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
    have hcard' : (mB - 1) + Lc.length + 0 = f₀ + f₁ - 6 := by
      rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hmB1 <;> omega
    have hf0_le_p : f₀ ≤ p := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hqp; exact le_rfl
    have hres := h3_3B_sB0_c2h_pick_or_fail (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
      (W := W) (V₁ := V₁) (V₂ := 2 * W) (w₂ := W - 1) (v₂ := 2 * W - 2) (d₂ := 2 * W - 1)
      (rC := 0) (mB := mB - 1)
      (d_hi := min (f₀ + (sA - s₂)) (mB * W - 2))
      (B₂' := {W}) (C₂' := {1}) (Lc := Lc)
      (by clear * - hf04; omega) (by clear * - hf14; omega) hdeq'
      (by clear * - hW4; omega) (by clear * - hV18; omega) (by clear * - hW4 hV18; omega)
      (by clear * - hW4; omega) (by clear * - hsA_ge hW4; omega)
      (by clear * - hW4; omega) (by clear * - hW4; omega) (by clear * - hW4; omega)
      (by simp) (by simp; clear * - hW4; omega) (by simp; clear * - hW4; omega)
      (by have h1 : 2 * W - 1 = W + (W - 1) := by clear * - hW4; omega
          have h2 : 2 * W - 2 = W + (W - 1) - 1 := by clear * - hW4; omega
          rw [h1, h2]; exact ht₂)
      hsc hc1 hgap hcard' (by simp; clear * - hmbW hbsum; omega) (by simp; clear * - hcsum; omega)
      (Or.inr (Or.inl ⟨by clear * - hW4; omega, by clear * - hW4; omega⟩))
      (le_min (by clear * - hsA_ge; omega) (by clear * - hp_le_C hf0_le_p; omega))
      (le_trans (min_le_left _ _) (by clear * - hdeq' hsA_ge hW4; omega))
      (le_trans (min_le_right _ _) (by clear * - hmbW; omega))
      (le_trans (min_le_right _ _) (by rw [hC_eq]))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ | hlo | hhi | htr' | htl | ⟨a, k, ha1, ham, hk_lt, hak, haL, haR, hmax, hmin⟩
    · left
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hfx, Multiset.cons_swap]
        · exact hfx
      · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
        congr 1; congr 1
        rw [Multiset.add_comm, Multiset.singleton_add, ← Multiset.replicate_succ, Nat.sub_add_cancel hmB1]
      · rw [hfz]; simp only [Multiset.replicate_zero, add_zero, Multiset.replicate_one]
    · exfalso
      set L := if W ∣ f₀ then f₀ + 1 else f₀
      set k := listMinK Lc (L - (V₁ - 1))
      have hL_le : L ≤ f₀ + 1 := by dsimp only [L]; split_ifs <;> (clear * -; omega)
      have hmod_pos : 1 ≤ L % W := h3_3B_sB0_L_mod_pos (by clear * - hW4; omega) f₀
      have hdm : W * (L / W) + L % W = L := Nat.div_add_mod L W
      have h4 : 4 * (L / W) + 1 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hmod_pos; omega
      by_cases hk0 : k = 0
      · rw [hk0, add_zero] at hlo
        by_cases hf4e : f₀ = 4
        · clear * - hlo h4 hL_le hf4e; omega
        · clear * - hlo h4 hL_le hf04 hf4e; omega
      · have hmax_lt : maxSum Lc (k - 1) < L - (V₁ - 1) := by
          have hnot : ¬ (listMinK Lc (L - (V₁ - 1)) ≤ k - 1) := by clear * - hk0; omega
          by_cases hct : L - (V₁ - 1) ≤ Lc.sum
          · have hk1 : k - 1 ≤ Lc.length := by have := listMinK_le_length Lc (L - (V₁ - 1)); clear * - this hk0; omega
            by_contra hge; exact hnot ((listMinK_le_iff hct hk1).mpr (by clear * - hge; omega))
          · have := maxSum_le_sum Lc (k - 1); clear * - this hct; omega
        have h7k : 7 * (k - 1) ≤ maxSum Lc (k - 1) := by
          have hk1 : k - 1 ≤ Lc.length := by have := listMinK_le_length Lc (L - (V₁ - 1)); clear * - this hk0; omega
          have hlen : (Lc.drop (Lc.length - (k - 1))).length = k - 1 := by rw [List.length_drop]; clear * - hk1; omega
          have := List.card_nsmul_le_sum (Lc.drop (Lc.length - (k - 1))) 7 (fun y hy => by
            have := (hLc_bnd y (List.mem_of_mem_drop hy)).1; clear * - this hW4; omega)
          rw [hlen, smul_eq_mul, mul_comm] at this; exact this
        clear * - hlo h4 h7k hmax_lt hk0 hL_le hf04 hV18; omega
    · exfalso
      rcases min_choice (f₀ + (sA - s₂)) (mB * W - 2) with h1 | h1
      · rw [h1] at hhi
        have hf1_bnd : (0 + 1) * W + s₂ + 3 < (W - 1) * f₁ + 1 * W := by
          have : 4 * (W - 1) ≤ (W - 1) * f₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hf14
          clear * - this hW4; omega
        exact h3_3B_sB0_c2h_no_hi_sA (mB_rem := mB - 1) (rC := 0) (b_used := 1) (s₂ := s₂)
          hW4 hf04 hf14 hsA_ge hdeq' hcard'
          (by have : (mB - 1 + 2 + 1) * W = (mB + 2) * W := by congr 1; clear * - hmB1; omega
              rw [this, add_mul]; exact hbsum)
          hsc hc1 hdiff hmargin hf1_bnd (Or.inl hhi)
      · rw [h1] at hhi
        have hdm2 : mB * W - 2 = W * (mB - 1) + (W - 2) := by
          calc mB * W - 2 = ((mB - 1) + 1) * W - 2 := by rw [Nat.sub_add_cancel hmB1]
            _ = W * (mB - 1) + (W - 2) := by rw [add_mul, one_mul, mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ (mB * W - 2)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        rw [if_neg hnd] at hhi
        have hdiv : (mB * W - 2) / W = mB - 1 := by
          rw [hdm2, Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
        have hlm : listMaxK Lc (mB * W - 2) = Lc.length := by
          have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
          have h1' : Lc.length ≤ listMaxK Lc (mB * W - 2) :=
            (listMaxK_ge_iff (by clear * - h5W hW4; omega) le_rfl).mpr
              (by rw [h3_3B_C3_minSum_all, ← hC_eq]; clear * - hV18; omega)
          have h2' := listMaxK_le_length Lc (mB * W - 2)
          clear * - h1' h2'; omega
        rw [hdiv, hlm] at hhi; clear * - hhi hcard' hf14; omega
    · exfalso
      rcases min_choice (f₀ + (sA - s₂)) (mB * W - 2) with h1 | h1
      · rw [h1] at htr'
        have hf1_bnd : (0 + 1) * W + s₂ + 3 < (W - 1) * f₁ + 1 * W := by
          have : 4 * (W - 1) ≤ (W - 1) * f₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hf14
          clear * - this hW4; omega
        exact h3_3B_sB0_c2h_no_hi_sA (mB_rem := mB - 1) (rC := 0) (b_used := 1) (s₂ := s₂)
          hW4 hf04 hf14 hsA_ge hdeq' hcard'
          (by have : (mB - 1 + 2 + 1) * W = (mB + 2) * W := by congr 1; clear * - hmB1; omega
              rw [this, add_mul]; exact hbsum)
          hsc hc1 hdiff hmargin hf1_bnd (Or.inr ⟨htr'.1, htr'.2.1, htr'.2.2.2.1, htr'.2.2.2.2⟩)
      · rw [h1] at htr'
        have hdm2 : mB * W - 2 = W * (mB - 1) + (W - 2) := by
          calc mB * W - 2 = ((mB - 1) + 1) * W - 2 := by rw [Nat.sub_add_cancel hmB1]
            _ = W * (mB - 1) + (W - 2) := by rw [add_mul, one_mul, mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ (mB * W - 2)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        have h1' := htr'.1; rw [if_neg hnd, hdm2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at h1'
        clear * - h1' hW4; omega
    · exfalso
      set L := if W ∣ f₀ then f₀ + 1 else f₀
      have hL_eq : L = f₀ := by
        dsimp only [L]; split_ifs with hd
        · exfalso
          have h1 : (f₀ + 1) % W = 1 := by rcases hd with ⟨m, rfl⟩; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
          have h2 : (f₀ + 1) % W = W - 1 := by have := htl.1; dsimp only [L] at this; rwa [if_pos hd] at this
          clear * - h1 h2 hW4; omega
        · rfl
      have hdm : W * (L / W) + (W - 1) = L := by have := Nat.div_add_mod L W; rw [htl.1] at this; exact this
      have h4 : 4 * (L / W) + 3 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hW4; omega
      set k := f₀ - 3 - L / W
      have h7k : 7 * k ≤ maxSum Lc k := by
        have hlen : (Lc.drop (Lc.length - k)).length = k := by rw [List.length_drop]; have := htl.2.2.2.1; clear * - this; omega
        have := List.card_nsmul_le_sum (Lc.drop (Lc.length - k)) 7 (fun y hy => by
          have := (hLc_bnd y (List.mem_of_mem_drop hy)).1; clear * - this hW4; omega)
        rw [hlen, smul_eq_mul, mul_comm] at this; exact this
      have hEq := htl.2.2.2.2; clear * - h4 h7k hEq hL_eq htl hf04 hV18; omega
    · right
      have hL_ge : f₀ ≤ (if W ∣ f₀ then f₀ + 1 else f₀) := by split_ifs <;> (clear * -; omega)
      have hR_le : (if W ∣ min (f₀ + (sA - s₂)) (mB * W - 2) then
          min (f₀ + (sA - s₂)) (mB * W - 2) - 1 else min (f₀ + (sA - s₂)) (mB * W - 2)) ≤ f₀ + (sA - s₂) := by
        split_ifs
        · exact le_trans (Nat.sub_le _ _) (min_le_left _ _)
        · exact min_le_left _ _
      exact ⟨a, k, ha1, ham, hk_lt, hak, by clear * - haL hL_ge; omega, by clear * - haR hR_le; omega, hmax, hmin⟩
  rcases htry q p (Or.inl ⟨rfl, rfl⟩) with hsol | ⟨a_q, k_q, haq1, haqm, hkq_lt, hkq_eq, hqL, hqR, hq_max, hq_min⟩
  · exact hsol
  rcases htry p q (Or.inr ⟨rfl, rfl⟩) with hsol | ⟨a_p, k_p, hap1, hapm, hkp_lt, hkp_eq, hpL, hpR, hp_max, hp_min⟩
  · exact hsol
  -- Both q and p JUMP: force k_q + k_p + 1 = Lc.length, a_q + a_p = mB, and r = 1 on q or p -> apply_M1_d3_easy!
  have hk_sum_eq : k_q + k_p + 1 = Lc.length := by
    by_cases hlt : k_q + k_p + 1 < Lc.length
    · exfalso
      have hap : mB + 1 ≤ a_q + a_p := by clear * - hkq_eq hkp_eq hcard hlt hp7 hq4; omega
      have hmul : (mB + 1) * W ≤ (a_q + a_p) * W := Nat.mul_le_mul_right W hap
      rw [add_mul, one_mul, add_mul] at hmul
      have hms := h3_3B_minSum_add_le (a := k_q + 1) (b := k_p + 1) hsc hc1 (by clear * - hlt; omega)
      clear * - hmul hq_min hp_min hms hbsum hcsum hV1_ge hW4; omega
    · by_cases hgt : Lc.length ≤ k_q + k_p
      · exfalso
        have hap : a_q + a_p + 1 ≤ mB := by clear * - hkq_eq hkp_eq hcard hgt hp7 hq4; omega
        have hmul : (a_q + a_p) * W + W ≤ mB * W := by
          have := Nat.mul_le_mul_right W hap; rw [add_mul, one_mul] at this; exact this
        rw [add_mul] at hmul
        have hmx := h3_3B_maxSum_add_ge hsc hc1 (le_of_lt hkq_lt) (le_of_lt hkp_lt) hgt
        clear * - hmul hq_max hp_max hmx hbsum hcsum hV1_ge hW4; omega
      · clear * - hlt hgt; omega
  have ha_sum_eq : a_q + a_p = mB := by clear * - hkq_eq hkp_eq hcard hk_sum_eq hp7 hq4; omega
  have hS_split_qp : maxSum Lc k_q + minSum Lc (k_p + 1) = Lc.sum := by
    have := h3_3B_minSum_add_maxSum (L := Lc) (a := k_p + 1) (b := k_q) (by clear * - hk_sum_eq; omega)
    clear * - this; omega
  have hS_split_pq : maxSum Lc k_p + minSum Lc (k_q + 1) = Lc.sum := by
    have := h3_3B_minSum_add_maxSum (L := Lc) (a := k_q + 1) (b := k_p) (by clear * - hk_sum_eq; omega)
    clear * - this; omega
  have hmBW_eq : a_q * W + a_p * W = Lc.sum + V₁ + 1 := by
    rw [← add_mul, ha_sum_eq]; clear * - hbsum hcsum; omega
  have hmin_step : minSum Lc (k_q + 1) ≤ maxSum Lc k_q + V₁ := by
    have h1 : minSum Lc (k_q + 1) ≤ minSum Lc k_q + V₁ := by
      simp only [minSum]
      have htake : Lc.take (k_q + 1) = Lc.take k_q ++ [Lc[k_q]'hkq_lt] := List.take_succ_eq_append_getElem hkq_lt
      rw [htake, List.sum_append, List.sum_singleton]
      have hle := (hLc_bnd _ (List.getElem_mem hkq_lt)).2.2
      clear * - hle; omega
    have h2 := minSum_le_maxSum hsc (le_of_lt hkq_lt)
    clear * - h1 h2; omega
  have hr1_or : a_q * W = maxSum Lc k_q + V₁ ∨ a_p * W = maxSum Lc k_p + V₁ := by
    clear * - hmBW_eq hS_split_qp hS_split_pq hmin_step hq_max hq_min hp_max hp_min hV18; omega
  have hclose : ∀ f₀ f₂ a k, (f₀ = q ∧ f₂ = p) ∨ (f₀ = p ∧ f₂ = q) →
      1 ≤ a → a ≤ mB - 1 → k < Lc.length → a + k = f₀ - 3 →
      f₀ < a * W → a * W < f₀ + (sA - s₂) → a * W = maxSum Lc k + V₁ →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
        fullCycleType z = V₁ ::ₘ (2 * W) ::ₘ ((Lc : Multiset ℕ) + Multiset.replicate 1 1) ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro f₀ f₂ a k hfp ha1 ham hk_lt hak hfL hfR hEq
    set L1 := Lc.drop (Lc.length - k); set L2 := Lc.take (Lc.length - k)
    set s₁ : Multiset ℕ := (L1 : Multiset ℕ); set s₂' : Multiset ℕ := (L2 : Multiset ℕ)
    have hsplit : s₁ + s₂' = (Lc : Multiset ℕ) := by
      simp only [s₁, s₂', L1, L2]; rw [add_comm, Multiset.coe_add, List.take_append_drop]
    have hs1_card : s₁.card = k := by simp only [s₁, L1, Multiset.coe_card, List.length_drop]; clear * - hk_lt; omega
    have hs1_sum : s₁.sum = maxSum Lc k := by simp [s₁, L1, maxSum]
    have hdeq' : f₀ + f₂ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
    have hB2 : (W - 2) + (mB - (a - 1)) * W = d - (a * W - 1) - 3 := by
      have h1 : (a - 1) * W + (mB - (a - 1)) * W = mB * W := by rw [← add_mul, Nat.add_sub_of_le (by clear * - ha1 ham; omega)]
      have h2 : (a - 1) * W + W = a * W := by
        calc (a - 1) * W + W = ((a - 1) + 1) * W := by rw [add_mul, one_mul]
          _ = a * W := by rw [Nat.sub_add_cancel ha1]
      clear * - h1 h2 hbsum hfR hdeq' hsA_ge hW4 ha1; omega
    have hC2 : (2 * W - 1) + s₂'.sum = d - (a * W - 1) - 3 := by
      have hsum := congrArg Multiset.sum hsplit
      simp only [Multiset.sum_add, Multiset.sum_coe] at hsum
      rw [hs1_sum] at hsum; clear * - hsum hcsum hEq hfR hdeq' hsA_ge hW4 hV18; omega
    exact h3_3B_sB0_B1_apply_M1_d3_easy (Lc_all := (Lc : Multiset ℕ)) (s₁ := s₁) (s₂ := s₂')
      (hV := V₁) (pV := 2 * W) (a := a)
      hq4 hp7 hW4 hmB1 (by clear * - hW4; omega) hV1_ge hfp (Or.inl ⟨rfl, rfl⟩) hd_eq
      (by simpa [Multiset.coe_card] using hcard) hbsum (by simpa [Multiset.sum_coe] using hcsum)
      (fun y hy => hc2 y (Multiset.mem_coe.mp hy))
      ha1 (by clear * - ham; omega) (by clear * - hEq; omega)
      (by clear * - hfL; omega) (by clear * - hfR hdeq' hsA_ge hW4; omega)
      hsplit (by rw [hs1_card]; exact hak) (by rw [hs1_sum]; clear * - hEq; omega)
      (by clear * - hW4; omega)
      (fun g hgW hgd _ => by
        have hW1 : g ∣ W + 1 := by
          have : Int.natAbs ((W - 2 : ℤ) - ((2 * W : ℕ) - 1 : ℤ)) = W + 1 := by push_cast; clear * - hW4; omega
          rwa [this] at hgd
        have hg1 : g = 1 := by
          have := Nat.dvd_sub hW1 hgW; rw [Nat.add_sub_cancel_left] at this; exact Nat.eq_one_of_dvd_one this
        rw [hg1, one_mul]
        have hs2_2 : 2 * s₂'.card ≤ s₂'.sum := by
          have := multiset_sum_ge_mul_card (s := s₂') (m := 2) (fun y hy =>
            hc2 y (List.mem_of_mem_take (Multiset.mem_coe.mp hy)))
          rw [mul_comm]; exact this
        have ha2W : 4 * (mB - (a - 1)) ≤ (mB - (a - 1)) * W := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hW4
        have hmin' : min (W - 2) (2 * W - 1) = W - 2 := by clear * - hW4; omega
        rw [hmin']; clear * - hs2_2 hC2 ha2W hB2 hW4; omega)
  rcases hr1_or with hq1 | hp1
  · exact hclose q p a_q k_q (Or.inl ⟨rfl, rfl⟩) haq1 haqm hkq_lt hkq_eq hqL hqR hq1
  · exact hclose p q a_p k_p (Or.inr ⟨rfl, rfl⟩) hap1 hapm hkp_lt hkp_eq hpL hpR hp1

-- ============================================================================
-- Branch B1.6a: y0 = 2*W - 1, V2 in {2*W - 1, 2*W + 1} (Tri3_pos, p first!)
-- ============================================================================

private lemma h3_3B_sB0_B1_6a {d p q sA W V₁ V₂ mB : ℕ} {Lmid : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (_hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hV2_case : V₂ = 2 * W - 1 ∨ V₂ = 2 * W + 1) (hV21 : V₂ ≤ V₁) (hmB1 : 1 ≤ mB)
    (hsm : Lmid.Pairwise (· ≤ ·)) (hm2 : ∀ y ∈ Lmid, 2 * W - 1 ≤ y ∧ y ≤ V₂)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + (Lmid.length + 1) + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lmid.sum + (2 * W - 1) + 1 + V₁ + V₂ = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ V₂ ::ₘ (((2 * W - 1) :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hV2_ge : 2 * W - 1 ≤ V₂ := by rcases hV2_case with rfl | rfl <;> (clear * - hW4; omega)
  have hV2_le : V₂ ≤ 2 * W + 1 := by rcases hV2_case with rfl | rfl <;> (clear * - hW4; omega)
  have hV27 : 7 ≤ V₂ := by clear * - hW4 hV2_ge; omega
  have hV17 : 7 ≤ V₁ := le_trans hV27 hV21
  have hc2 : ∀ y ∈ Lmid, 2 ≤ y := fun y hy => by have := (hm2 y hy).1; clear * - this hW4; omega
  have hc1 : ∀ y ∈ Lmid, 1 ≤ y := fun y hy => le_trans (by decide) (hc2 y hy)
  have hgap : maxGapOk (V₁ - 2) Lmid :=
    c1_p42_maxGapOk_of_ge2_le hc2 (fun y hy => le_trans (hm2 y hy).2 hV21)
  have h7L : 7 * Lmid.length ≤ Lmid.sum := by
    have := List.card_nsmul_le_sum Lmid 7 (fun y hy => by have := (hm2 y hy).1; clear * - this hW4; omega)
    simpa [smul_eq_mul, mul_comm] using this
  have h2W1L : (2 * W - 1) * Lmid.length ≤ Lmid.sum := by
    have := List.card_nsmul_le_sum Lmid (2 * W - 1) (fun y hy => (hm2 y hy).1)
    simpa [smul_eq_mul, mul_comm] using this
  have hmB5 : 5 ≤ mB := by
    by_contra hlt; have hm4 : mB ≤ 4 := by clear * - hlt; omega
    have hd_le : d ≤ 6 * W := by
      have : (mB + 2) * W ≤ 6 * W := Nat.mul_le_mul_right W (by clear * - hm4; omega)
      rw [add_mul] at this; clear * - this hbsum; omega
    by_cases hL1 : 1 ≤ Lmid.length
    · have : 2 * W - 1 ≤ Lmid.sum := by
        calc 2 * W - 1 = (2 * W - 1) * 1 := (mul_one _).symm
          _ ≤ (2 * W - 1) * Lmid.length := Nat.mul_le_mul_left _ hL1
          _ ≤ Lmid.sum := h2W1L
      clear * - hd_le this hcsum hV2_ge hV21 hW4; omega
    · have hL0 : Lmid.length = 0 := by clear * - hL1; omega
      clear * - hcard hm4 hL0 hp7 hq4; omega
  set s₃ := 2 * W - 5
  set shift := V₂ - 1
  have hsA_ge : 2 * W - 2 ≤ sA := by
    have h1 : 7 * (p + q) ≤ 7 * mB + d + 42 - (V₁ + V₂ + 2 * W) := by clear * - hcard hcsum h7L hW4; omega
    have h2 : 7 * sA + 21 + 7 * (p + q) = 7 * d := by clear * - hd_eq; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
    clear * - h1 h2 hbsum h4m h5W hV2_ge hV21 hW4; omega
  have hC_eq : Lmid.sum + V₁ - 1 + shift = mB * W - 2 := by clear * - hbsum hcsum hV17 hV27 hW4; omega
  have hp_le_C : max (p - 1) V₂ + 2 ≤ mB * W - 2 := by
    have h1 : 4 * (p + q) ≤ 4 * mB + 4 * Lmid.length + 24 := by clear * - hcard; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
    clear * - h1 h4m h5W h7L hcsum hbsum hV2_ge hV2_le hV21 hq4 hW4; omega
  have hmbW : (mB - 1) * W + 3 * W = d := by
    have : (mB - 1) * W + W = mB * W := by
      calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
        _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
    clear * - this hbsum; omega
  have hmargin : W * (s₃ + 1 + 5) + (W - 1) * shift < (W - 1) * (V₁ + V₂ + (2 * W - 1) + 1) + 1 := by
    have h1 : (W - 1) * (V₂ + 4 * W - 1) ≤ (W - 1) * (V₁ + V₂ + (2 * W - 1) + 1) :=
      Nat.mul_le_mul_left (W - 1) (by clear * - hV2_ge hV21 hW4; omega)
    have h2 : (W - 1) * shift + (W - 1) * (4 * W) = (W - 1) * (V₂ + 4 * W - 1) := by
      rw [← mul_add]; congr 1; clear * - hV27; omega
    have h3 : (W - 1) * (4 * W) + 4 * W = 4 * (W * W) := by
      have : (W - 1 + 1) * (4 * W) = 4 * (W * W) := by rw [Nat.sub_add_cancel (by clear * - hW4; omega)]; ring
      rw [add_mul, one_mul] at this; exact this
    have h4 : W * (s₃ + 1 + 5) = 2 * (W * W) + W := by
      have : s₃ + 1 + 5 = 2 * W + 1 := by clear * - hW4; omega
      calc W * (s₃ + 1 + 5) = W * (2 * W + 1) := by rw [this]
        _ = 2 * (W * W) + W := by ring
    have h4W : 4 * W ≤ W * W := by rw [mul_comm]; exact Nat.mul_le_mul_left W hW4
    clear * - h1 h2 h3 h4 h4W hW4; omega
  have htry : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      (V₂ = 2 * W - 1 → 5 ≤ f₀) → (V₂ = 2 * W + 1 → 6 ≤ f₀) →
      max (f₀ - 1) V₂ + 2 ≤ f₀ + sA - (s₃ + 1) →
      (∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
        fullCycleType z = V₁ ::ₘ V₂ ::ₘ (((2 * W - 1) :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
        x * y * z = 1 ∧ Transitive x y z) ∨
      (∃ a k, 1 ≤ a ∧ a ≤ mB - 1 ∧ k < Lmid.length ∧ a + k = f₀ - 4 ∧
        maxSum Lmid k + V₁ - 1 ≤ a * W - shift ∧ a * W - shift ≤ minSum Lmid (k + 1) + 1) := by
    intro f₀ f₁ hfp hf0_5 hf0_6 hgap_s
    have hf05 : 5 ≤ f₀ := by rcases hV2_case with h | h; exact hf0_5 h; have := hf0_6 h; clear * - this; omega
    have hf14 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hdeq' : f₀ + f₁ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
    have hcard' : (mB - 1) + Lmid.length + 1 + 0 = f₀ + f₁ - 6 := by
      rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hmB1 <;> omega
    have hf0_le_p : f₀ ≤ p := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hqp; exact le_rfl
    have hsh_lt : shift + 2 ≤ f₀ + sA - (s₃ + 1) := by clear * - hgap_s; omega
    have hres := h3_3B_sB0_tri3_pick_or_fail_pos (d := d) (f₁ := f₀) (f₂ := f₁) (sA := sA) (s₃ := s₃)
      (W := W) (V₁ := V₁) (V₂ := V₂) (V₃ := 2 * W - 1) (u₁ := W - 1) (u₂ := W - 1) (z₁ := 1) (z₂ := 2 * W - 3)
      (mB := mB - 1) (rC1 := 1) (rC2 := 0) (b_hi := min (f₀ + sA - (s₃ + 1)) (mB * W - 2)) (Lc := Lmid)
      (by clear * - hf05; omega) (by clear * - hf14; omega) (by clear * - hsA_ge hW4; omega) hdeq'
      hW4 (by clear * - hV17; omega)
      (by clear * - hW4; omega) (by clear * - hW4; omega) le_rfl (by clear * - hW4; omega)
      (by clear * - hW4; omega) (by clear * - hW4; omega) (by clear * - hW4; omega)
      (by clear * - hW4; omega) (by clear * - hW4; omega)
      (by clear * - hW4; omega) (by clear * - hW4; omega) (by clear * - hV27; omega) (by clear * - hW4; omega)
      (by clear * - hV27 hW4; omega) (by clear * - hW4; omega)
      hsm hc1 hgap hcard' hmbW (by clear * - hcsum; omega)
      (by clear * - hf05; omega) (by clear * - hW4 hV27; omega)
      (le_min (by clear * - hgap_s hW4 hV27 hf05; omega) (by clear * - hp_le_C hf0_le_p hW4 hV27 hf05; omega))
      (le_trans (Nat.add_le_add_right (min_le_left _ _) (W - (W - 1))) (by clear * - hsA_ge hW4; omega))
      (le_trans (min_le_right _ _) (by clear * - hmbW hbsum; omega))
      (le_trans (min_le_right _ _) (by rw [← hC_eq]; clear * - hW4 hV27; omega))
      (fun _ _ _ _ _ _ _ _ _ => Or.inl le_rfl)
      (fun _ _ _ _ _ _ _ _ _ => Or.inr (Or.inl ⟨by clear * - hW4; omega, by clear * - hW4; omega⟩))
    have hsh_eq : V₂ - 1 + 1 - (W - (W - 1)) = shift := by clear * - hW4 hV27; omega
    have hb_lo_eq : max (max 1 (f₀ - (W - (W - 1)))) (shift + 1) = max (f₀ - 1) V₂ := by
      clear * - hW4 hV27 hf05; omega
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ | hlo | hhi | htr' | htl | ⟨a, k, ha1, ham, hk_lt, hak, _, _, hmax, hmin⟩
    · left
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hfx, Multiset.cons_swap]
        · exact hfx
      · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
        congr 1; congr 1; rw [← Multiset.replicate_succ, Nat.sub_add_cancel hmB1]
      · rw [hfz]; simp only [add_zero, Multiset.replicate_one]
        congr 1
    · exfalso
      rw [hsh_eq, hb_lo_eq] at hlo
      set b_lo := max (f₀ - 1) V₂
      set L := if W ∣ b_lo then b_lo + 1 else b_lo
      by_cases hV2_win : f₀ - 1 ≤ V₂
      · have hblo_eq : b_lo = V₂ := max_eq_right hV2_win
        have hndV : ¬ (W ∣ V₂) := by
          rcases hV2_case with rfl | rfl <;> intro hd
          · have h1 := Nat.dvd_sub (dvd_mul_left W 2) hd
            rw [Nat.sub_sub_self (by clear * - hW4; omega)] at h1
            have := Nat.le_of_dvd (by decide) h1; clear * - this hW4; omega
          · have h1 := Nat.dvd_sub hd (dvd_mul_left W 2)
            rw [Nat.add_sub_cancel_left] at h1
            have := Nat.le_of_dvd (by decide) h1; clear * - this hW4; omega
        have hL_eq : L = V₂ := by dsimp only [L]; rw [hblo_eq, if_neg hndV]
        rw [hL_eq] at hlo
        have hsub0 : V₂ - shift - (V₁ - 1) = 0 := by clear * - hV27 hV17; omega
        rw [hsub0, listMinK_zero, add_zero] at hlo
        rcases hV2_case with h2m | h2p
        · have hdiv : V₂ / W = 1 := by
            rw [h2m, show 2 * W - 1 = W * 1 + (W - 1) by clear * - hW4; omega,
              Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
          have := hf0_5 h2m; rw [hdiv] at hlo; clear * - this hlo; omega
        · have hdiv : V₂ / W = 2 := by
            rw [h2p, show 2 * W + 1 = W * 2 + 1 by ring,
              Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
          have := hf0_6 h2p; rw [hdiv] at hlo; clear * - this hlo; omega
      · have hblo_eq : b_lo = f₀ - 1 := max_eq_left (by clear * - hV2_win; omega)
        have hL_le : L ≤ f₀ := by dsimp only [L]; rw [hblo_eq]; split_ifs <;> (clear * - hf05; omega)
        have hmod_pos : 1 ≤ L % W := h3_3B_sB0_L_mod_pos (by clear * - hW4; omega) b_lo
        have hdm : W * (L / W) + L % W = L := Nat.div_add_mod L W
        have h4 : 4 * (L / W) + 1 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hmod_pos; omega
        set k := listMinK Lmid (L - shift - (V₁ - 1))
        by_cases hk0 : k = 0
        · rw [hk0, add_zero] at hlo; clear * - hlo h4 hL_le hV2_win hV27; omega
        · have hmax_lt : maxSum Lmid (k - 1) < L - shift - (V₁ - 1) := by
            have hnot : ¬ (listMinK Lmid (L - shift - (V₁ - 1)) ≤ k - 1) := by clear * - hk0; omega
            by_cases hct : L - shift - (V₁ - 1) ≤ Lmid.sum
            · have hk1 : k - 1 ≤ Lmid.length := by have := listMinK_le_length Lmid (L - shift - (V₁ - 1)); clear * - this hk0; omega
              by_contra hge; exact hnot ((listMinK_le_iff hct hk1).mpr (by clear * - hge; omega))
            · have := maxSum_le_sum Lmid (k - 1); clear * - this hct; omega
          have h7k : 7 * (k - 1) ≤ maxSum Lmid (k - 1) := by
            have hk1 : k - 1 ≤ Lmid.length := by have := listMinK_le_length Lmid (L - shift - (V₁ - 1)); clear * - this hk0; omega
            have hlen : (Lmid.drop (Lmid.length - (k - 1))).length = k - 1 := by rw [List.length_drop]; clear * - hk1; omega
            have := List.card_nsmul_le_sum (Lmid.drop (Lmid.length - (k - 1))) 7 (fun y hy => by
              have := (hm2 y (List.mem_of_mem_drop hy)).1; clear * - this hW4; omega)
            rw [hlen, smul_eq_mul, mul_comm] at this; exact this
          clear * - hlo h4 h7k hmax_lt hk0 hL_le hV17 hV27; omega
    · exfalso
      rw [hsh_eq] at hhi
      rcases min_choice (f₀ + sA - (s₃ + 1)) (mB * W - 2) with h1 | h1
      · rw [h1] at hhi
        have hsub : f₀ - 3 - 1 = f₀ - 4 := by clear * - hf05; omega
        rw [hsub] at hhi
        have hf1_bnd : W + (s₃ + 1) + 3 < (W - 1) * f₁ := by
          have : 4 * (W - 1) ≤ (W - 1) * f₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hf14
          clear * - this hW4; omega
        exact h3_3B_sB0_tri3_pos_no_hi_sA (s₃ := s₃) (shB := 1) (shift := shift) (mB_tri := mB - 1)
          (C_fixed := V₁ + V₂ + (2 * W - 1) + 1)
          hW4 (by clear * - hf05; omega) hf14 (by clear * - hsA_ge hW4; omega) hdeq'
          (by clear * - hcard'; omega) hmbW (by clear * - hcsum; omega) hsm hc2 hsh_lt hmargin hf1_bnd
          (Or.inl hhi)
      · rw [h1] at hhi
        have hdm2 : mB * W - 2 = W * (mB - 1) + (W - 2) := by
          calc mB * W - 2 = ((mB - 1) + 1) * W - 2 := by rw [Nat.sub_add_cancel hmB1]
            _ = W * (mB - 1) + (W - 2) := by rw [add_mul, one_mul, mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ (mB * W - 2)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        rw [if_neg hnd] at hhi
        have hdiv : (mB * W - 2) / W = mB - 1 := by
          rw [hdm2, Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
        have hlm : listMaxK Lmid (mB * W - 2 - shift) = Lmid.length := by
          have hpos : 1 ≤ mB * W - 2 - shift := by clear * - hC_eq hV17; omega
          have h1' : Lmid.length ≤ listMaxK Lmid (mB * W - 2 - shift) :=
            (listMaxK_ge_iff hpos le_rfl).mpr (by rw [h3_3B_C3_minSum_all]; clear * - hC_eq hV17; omega)
          have h2' := listMaxK_le_length Lmid (mB * W - 2 - shift)
          clear * - h1' h2'; omega
        rw [hdiv, hlm] at hhi; clear * - hhi hcard' hf14; omega
    · exfalso
      rw [hsh_eq] at htr'
      rcases min_choice (f₀ + sA - (s₃ + 1)) (mB * W - 2) with h1 | h1
      · rw [h1] at htr'
        have hsub : f₀ - 3 - 1 = f₀ - 4 := by clear * - hf05; omega
        rw [hsub] at htr'
        have hf1_bnd : W + (s₃ + 1) + 3 < (W - 1) * f₁ := by
          have : 4 * (W - 1) ≤ (W - 1) * f₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hf14
          clear * - this hW4; omega
        exact h3_3B_sB0_tri3_pos_no_hi_sA (s₃ := s₃) (shB := 1) (shift := shift) (mB_tri := mB - 1)
          (C_fixed := V₁ + V₂ + (2 * W - 1) + 1)
          hW4 (by clear * - hf05; omega) hf14 (by clear * - hsA_ge hW4; omega) hdeq'
          (by clear * - hcard'; omega) hmbW (by clear * - hcsum; omega) hsm hc2 hsh_lt hmargin hf1_bnd
          (Or.inr ⟨htr'.1, htr'.2.1, htr'.2.2.2.1, htr'.2.2.2.2⟩)
      · rw [h1] at htr'
        have hdm2 : mB * W - 2 = W * (mB - 1) + (W - 2) := by
          calc mB * W - 2 = ((mB - 1) + 1) * W - 2 := by rw [Nat.sub_add_cancel hmB1]
            _ = W * (mB - 1) + (W - 2) := by rw [add_mul, one_mul, mul_comm]; clear * - hW4; omega
        have hnd : ¬ (W ∣ (mB * W - 2)) := by
          intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
          rw [hdm2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
        have h1' := htr'.1; rw [if_neg hnd, hdm2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at h1'
        clear * - h1' hW4; omega
    · exfalso
      rw [hsh_eq, hb_lo_eq] at htl
      set b_lo := max (f₀ - 1) V₂
      set L := if W ∣ b_lo then b_lo + 1 else b_lo
      have hL_eq : L = b_lo := by
        dsimp only [L]; split_ifs with hd
        · exfalso
          have h1 : (b_lo + 1) % W = 1 := by rcases hd with ⟨m, hm⟩; rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
          have h2 : (b_lo + 1) % W = W - 1 := by have := htl.1; dsimp only [L] at this; rwa [if_pos hd] at this
          clear * - h1 h2 hW4; omega
        · rfl
      by_cases hV2_win : f₀ - 1 ≤ V₂
      · have hEq := htl.2.2.2.2
        have hL_V2 : L = V₂ := by rw [hL_eq]; exact max_eq_right hV2_win
        rw [hL_V2] at hEq; clear * - hEq hV17 hV27; omega
      · have hL_f : L = f₀ - 1 := by rw [hL_eq]; exact max_eq_left (by clear * - hV2_win; omega)
        have hdm : W * (L / W) + (W - 1) = L := by have := Nat.div_add_mod L W; rw [htl.1] at this; exact this
        have h4 : 4 * (L / W) + 3 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hW4; omega
        set k := f₀ - 3 - 1 - L / W
        have h7k : 7 * k ≤ maxSum Lmid k := by
          have hlen : (Lmid.drop (Lmid.length - k)).length = k := by rw [List.length_drop]; have := htl.2.2.2.1; clear * - this; omega
          have := List.card_nsmul_le_sum (Lmid.drop (Lmid.length - k)) 7 (fun y hy => by
            have := (hm2 y (List.mem_of_mem_drop hy)).1; clear * - this hW4; omega)
          rw [hlen, smul_eq_mul, mul_comm] at this; exact this
        have hEq := htl.2.2.2.2
        clear * - h4 h7k hEq hL_f htl hf05 hV17 hV27; omega
    · right
      rw [hsh_eq] at hmax hmin
      exact ⟨a, k, ha1, ham, hk_lt, by clear * - hak hf05; omega, hmax, hmin⟩
  -- Try p FIRST (p >= 7 always satisfies both q/p lower bounds and gap!)
  have hp_gap_s : max (p - 1) V₂ + 2 ≤ p + sA - (s₃ + 1) := by
    by_cases hV2p : p - 1 ≤ V₂
    · rw [max_eq_right hV2p]
      have h1 : 7 * (p + q) ≤ 7 * mB + d + 42 - (V₁ + V₂ + 2 * W) := by clear * - hcard hcsum h7L hW4; omega
      have h2 : 7 * sA + 21 + 7 * (p + q) = 7 * d := by clear * - hd_eq; omega
      have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
      have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
      clear * - h1 h2 hbsum h4m h5W hV2_ge hV2_le hV21 hp7 hq4 hW4; omega
    · rw [max_eq_left (by clear * - hV2p; omega)]; clear * - hsA_ge hW4; omega
  rcases htry p q (Or.inr ⟨rfl, rfl⟩) (fun _ => by clear * - hp7; omega) (fun _ => by clear * - hp7; omega) hp_gap_s with
    hsol | ⟨a_p, k_p, hap1, hapm, hkp_lt, hkp_eq, hp_max, hp_min⟩
  · exact hsol
  -- p JUMPED: deduce 5 <= q (and 6 <= q if V2 = 2*W + 1) and gap for q!
  have hrB_W : (mB - a_p) * W ≥ (Lmid.length - k_p - 1) * (2 * W - 1) + V₂ := by
    have haW : a_p * W + (mB - a_p) * W = mB * W := by rw [← add_mul, Nat.add_sub_of_le (by clear * - hapm; omega)]
    have hsplit_L := h3_3B_minSum_add_maxSum (L := Lmid) (a := k_p + 1) (b := Lmid.length - (k_p + 1)) (by clear * - hkp_lt; omega)
    have hrem_ge : (Lmid.length - k_p - 1) * (2 * W - 1) ≤ maxSum Lmid (Lmid.length - (k_p + 1)) := by
      have hlen : (Lmid.drop (Lmid.length - (Lmid.length - (k_p + 1)))).length = Lmid.length - (k_p + 1) := by
        rw [List.length_drop]; clear * - hkp_lt; omega
      have := List.card_nsmul_le_sum (Lmid.drop (Lmid.length - (Lmid.length - (k_p + 1)))) (2 * W - 1)
        (fun y hy => (hm2 y (List.mem_of_mem_drop hy)).1)
      rw [hlen, smul_eq_mul, show Lmid.length - (k_p + 1) = Lmid.length - k_p - 1 by clear * -; omega] at this; exact this
    clear * - haW hsplit_L hrem_ge hp_min hbsum hcsum hV21 hV27 hW4 hkp_lt; omega
  have hrB_ge2 : 2 ≤ mB - a_p := by
    by_contra hlt; have h1 : mB - a_p = 1 := by clear * - hapm hmB1 hlt; omega
    rw [h1, one_mul] at hrB_W; clear * - hrB_W hV2_ge hW4; omega
  have hq5 : 5 ≤ q := by clear * - hcard hkp_eq hrB_ge2 hkp_lt hp7; omega
  have hq6_of : V₂ = 2 * W + 1 → 6 ≤ q := fun hV2p => by
    have hrB_ge3 : 3 ≤ mB - a_p := by
      by_contra hlt; have h2 : mB - a_p ≤ 2 := by clear * - hlt; omega
      have hmul : (mB - a_p) * W ≤ 2 * W := Nat.mul_le_mul_right W h2
      clear * - hmul hrB_W hV2p; omega
    clear * - hcard hkp_eq hrB_ge3 hkp_lt hp7; omega
  have hq_gap_s : max (q - 1) V₂ + 2 ≤ q + sA - (s₃ + 1) := by
    by_cases hV2q : q - 1 ≤ V₂
    · rw [max_eq_right hV2q]
      have h1 : 7 * (p + q) ≤ 7 * mB + d + 42 - (V₁ + V₂ + 2 * W) := by clear * - hcard hcsum h7L hW4; omega
      have h2 : 7 * sA + 21 + 7 * (p + q) = 7 * d := by clear * - hd_eq; omega
      have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
      have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
      clear * - h1 h2 hbsum h4m h5W hV2_ge hV2_le hV21 hq5 hW4; omega
    · rw [max_eq_left (by clear * - hV2q; omega)]; clear * - hsA_ge hW4; omega
  rcases htry q p (Or.inl ⟨rfl, rfl⟩) (fun _ => hq5) hq6_of hq_gap_s with
    hsol | ⟨a_q, k_q, haq1, haqm, hkq_lt, hkq_eq, hq_max, hq_min⟩
  · exact hsol
  -- Both p and q JUMP: force k_q + k_p + 2 = Lmid.length, a_q + a_p = mB, V1 = V2, a_q * W = minSum Lmid (k_q + 1) + V1!
  have hk_sum_eq : k_q + k_p + 2 = Lmid.length := by
    by_cases hlt : k_q + k_p + 2 < Lmid.length
    · exfalso
      have hap : mB + 1 ≤ a_q + a_p := by clear * - hkq_eq hkp_eq hcard hlt hp7 hq5; omega
      have hmul : (mB + 1) * W ≤ (a_q + a_p) * W := Nat.mul_le_mul_right W hap
      rw [add_mul, one_mul, add_mul] at hmul
      have hms := h3_3B_minSum_add_le (a := k_q + 1) (b := k_p + 1) hsm hc1 (by clear * - hlt; omega)
      clear * - hmul hq_min hp_min hms hbsum hcsum hV21 hV27 hW4; omega
    · by_cases hgt : Lmid.length ≤ k_q + k_p + 1
      · exfalso
        have hap : a_q + a_p + 1 ≤ mB := by clear * - hkq_eq hkp_eq hcard hgt hp7 hq5; omega
        have hmul : (a_q + a_p) * W + W ≤ mB * W := by
          have := Nat.mul_le_mul_right W hap; rw [add_mul, one_mul] at this; exact this
        rw [add_mul] at hmul
        have hS_le : Lmid.sum ≤ maxSum Lmid k_q + maxSum Lmid k_p + V₂ := by
          by_cases heq : k_q + k_p + 1 = Lmid.length
          · exact h3_3B_maxSum_add_missing_one hsm (fun y hy => (hm2 y hy).2) heq
          · have := h3_3B_maxSum_add_ge hsm hc1 (le_of_lt hkq_lt) (le_of_lt hkp_lt) (by clear * - hgt heq; omega)
            clear * - this; omega
        clear * - hmul hq_max hp_max hS_le hbsum hcsum hV21 hV27 hW4; omega
      · clear * - hlt hgt; omega
  have ha_sum_eq : a_q + a_p = mB := by clear * - hkq_eq hkp_eq hcard hk_sum_eq hp7 hq5; omega
  have hms_sum : minSum Lmid (k_q + 1) + minSum Lmid (k_p + 1) ≤ Lmid.sum := by
    have hle := h3_3B_minSum_add_le (a := k_q + 1) (b := k_p + 1) hsm hc1 (by clear * - hk_sum_eq; omega)
    clear * - hle; omega
  have hmBW_eq : a_q * W + a_p * W = Lmid.sum + V₁ + V₂ := by
    rw [← add_mul, ha_sum_eq]; clear * - hbsum hcsum hW4; omega
  have hV1_eq : V₁ = V₂ := by clear * - hmBW_eq hms_sum hq_min hp_min hV21 hV27; omega
  have haqW_eq : a_q * W = minSum Lmid (k_q + 1) + V₁ := by
    clear * - hmBW_eq hms_sum hq_min hp_min hV1_eq hV27; omega
  have hapW_eq : a_p * W = minSum Lmid (k_p + 1) + V₁ := by
    clear * - hmBW_eq hms_sum hq_min hp_min hV1_eq hV27; omega
  -- Close in 1 shot by apply_M1_d3_easy with s1 = Lmid.take (k_q + 1), s2 = (2*W - 1) :: Lmid.drop (k_q + 1)!
  set L1 := Lmid.take (k_q + 1); set L2 := Lmid.drop (k_q + 1)
  set s₁ : Multiset ℕ := (L1 : Multiset ℕ); set s₂ : Multiset ℕ := (2 * W - 1) ::ₘ (L2 : Multiset ℕ)
  have hsplit : s₁ + s₂ = ((2 * W - 1) :: Lmid : Multiset ℕ) := by
    simp only [s₁, s₂, L1, L2, Multiset.add_cons, multiset_coe_cons_eq]
    rw [Multiset.coe_add, List.take_append_drop]
  have hs1_card : s₁.card = k_q + 1 := by simp only [s₁, L1, Multiset.coe_card, List.length_take]; clear * - hkq_lt; omega
  have hs1_sum : s₁.sum = minSum Lmid (k_q + 1) := by simp [s₁, L1, minSum]
  have h7kq : 7 * (k_q + 1) ≤ minSum Lmid (k_q + 1) := by
    have hlen : (Lmid.take (k_q + 1)).length = k_q + 1 := by rw [List.length_take]; clear * - hkq_lt; omega
    have := List.card_nsmul_le_sum (Lmid.take (k_q + 1)) 7 (fun y hy => by
      have := (hm2 y (List.mem_of_mem_take hy)).1; clear * - this hW4; omega)
    rw [hlen, smul_eq_mul, mul_comm] at this; exact this
  have h7kp : 7 * (k_p + 1) ≤ minSum Lmid (k_p + 1) := by
    have hlen : (Lmid.take (k_p + 1)).length = k_p + 1 := by rw [List.length_take]; clear * - hkp_lt; omega
    have := List.card_nsmul_le_sum (Lmid.take (k_p + 1)) 7 (fun y hy => by
      have := (hm2 y (List.mem_of_mem_take hy)).1; clear * - this hW4; omega)
    rw [hlen, smul_eq_mul, mul_comm] at this; exact this
  have h4aq : 4 * a_q ≤ a_q * W := by rw [mul_comm]; exact Nat.mul_le_mul_left a_q hW4
  have h4ap : 4 * a_p ≤ a_p * W := by rw [mul_comm]; exact Nat.mul_le_mul_left a_p hW4
  have hB2 : (W - 2) + (mB - (a_q - 1)) * W = d - (a_q * W - 1) - 3 := by
    have h1 : (a_q - 1) * W + (mB - (a_q - 1)) * W = mB * W := by rw [← add_mul, Nat.add_sub_of_le (by clear * - haq1 haqm; omega)]
    have h2 : (a_q - 1) * W + W = a_q * W := by
      calc (a_q - 1) * W + W = ((a_q - 1) + 1) * W := by rw [add_mul, one_mul]
        _ = a_q * W := by rw [Nat.sub_add_cancel haq1]
    clear * - h1 h2 hbsum hmBW_eq h7kp h4ap h4aq hapW_eq hkp_eq hV17 hW4 haq1; omega
  have hC2 : (V₂ - 1) + s₂.sum = d - (a_q * W - 1) - 3 := by
    have hsum := congrArg Multiset.sum hsplit
    simp only [Multiset.sum_add, Multiset.sum_coe, List.sum_cons] at hsum
    rw [hs1_sum] at hsum; clear * - hsum hcsum haqW_eq hmBW_eq h7kp h4ap h4aq hapW_eq hkp_eq hV17 hV27 hW4 haq1; omega
  exact h3_3B_sB0_B1_apply_M1_d3_easy (Lc_all := ((2 * W - 1) :: Lmid : Multiset ℕ))
    (s₁ := s₁) (s₂ := s₂) (hV := V₁) (pV := V₂) (a := a_q)
    hq4 hp7 hW4 hmB1 (by clear * - hV27; omega) hV21 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hd_eq
    (by simp only [Multiset.coe_card, List.length_cons]; exact hcard) hbsum
    (by simp only [Multiset.sum_coe, List.sum_cons]; clear * - hcsum; omega)
    (fun y hy => by
      rcases List.mem_cons.mp (Multiset.mem_coe.mp hy) with rfl | hm
      · clear * - hW4; omega
      · exact hc2 y hm)
    haq1 (by clear * - haqm; omega) (by clear * - haqW_eq; omega)
    (by clear * - haqW_eq h7kq h4aq hkq_eq hV17; omega)
    (by have hd_rem : d - a_q * W = a_p * W + 2 * W := by rw [← hbsum, ← ha_sum_eq, add_mul]; clear * -; omega
        clear * - hd_rem hapW_eq h7kp h4ap hkp_eq hV17 hW4; omega)
    hsplit (by rw [hs1_card]; clear * - hkq_eq hq5; omega) (by rw [hs1_sum]; clear * - haqW_eq; omega)
    (by clear * - hV2_ge hW4; omega)
    (fun g hgW _ hgs => by
      have hg_y0 : g ∣ 2 * W - 1 := hgs (2 * W - 1) (Multiset.mem_cons_self _ _)
      have hg1 : g = 1 := by
        have h1 := Nat.dvd_sub (dvd_mul_of_dvd_right hgW 2) hg_y0
        rw [Nat.sub_sub_self (by clear * - hW4; omega)] at h1
        exact Nat.eq_one_of_dvd_one h1
      rw [hg1, one_mul]
      have hs2_2 : 2 * s₂.card ≤ s₂.sum := by
        have := multiset_sum_ge_mul_card (s := s₂) (m := 2) (fun y hy => by
          rcases Multiset.mem_cons.mp hy with rfl | hm
          · clear * - hW4; omega
          · exact hc2 y (List.mem_of_mem_drop (Multiset.mem_coe.mp hm)))
        rw [mul_comm]; exact this
      have ha2W : 4 * (mB - (a_q - 1)) ≤ (mB - (a_q - 1)) * W := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hW4
      have hmin' : min (W - 2) (V₂ - 1) = W - 2 := by clear * - hV2_ge hW4; omega
      rw [hmin']; clear * - hs2_2 hC2 ha2W hB2 hV2_ge hW4; omega)

-- ============================================================================
-- Branch B1.6d: y0 = V2 = 2*W + 1, Lmid = [(2*W + 1)^n], 2*W + 2 <= V1
-- ============================================================================

private lemma h3_3B_sB0_B1_6d_A {d p q sA W V₁ mB n : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (_hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hV1_lo : 2 * W + 2 ≤ V₁) (hcase : q = 4 ∨ V₁ ≤ 3 * W + 2) (_hmB1 : 1 ≤ mB)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + (n + 1) + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : n * (2 * W + 1) + (2 * W + 1) + 1 + V₁ + (2 * W + 1) = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ (2 * W + 1) ::ₘ (((2 * W + 1) :: List.replicate n (2 * W + 1) : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set V₂ := 2 * W + 1
  have hV29 : 9 ≤ V₂ := by clear * - hW4; omega
  set Lc : List ℕ := List.replicate (n + 1) V₂
  have hLc_len : Lc.length = n + 1 := List.length_replicate
  have hLc_sum : Lc.sum = (n + 1) * V₂ := by simp only [Lc, List.sum_replicate, smul_eq_mul]
  have hLc_sc : Lc.Pairwise (· ≤ ·) := List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hc2 : ∀ y ∈ Lc, 2 ≤ y := fun y hy => by rcases List.mem_replicate.mp hy with ⟨_, rfl⟩; clear * - hV29; omega
  have hc1 : ∀ y ∈ Lc, 1 ≤ y := fun y hy => le_trans (by decide) (hc2 y hy)
  have hgap : maxGapOk (V₂ - 2) Lc :=
    c1_p42_maxGapOk_of_ge2_le hc2 (fun y hy => by rcases List.mem_replicate.mp hy with ⟨_, rfl⟩; exact le_rfl)
  have h9L : 9 * (n + 1) ≤ Lc.sum := by rw [hLc_sum, mul_comm]; exact Nat.mul_le_mul_left (n + 1) hV29
  have hcsum' : Lc.sum + 1 + V₂ + V₁ = d := by
    rw [hLc_sum, add_mul, one_mul]; clear * - hcsum; omega
  have hmB5 : 5 ≤ mB := by
    by_contra hlt; have hm4 : mB ≤ 4 := by clear * - hlt; omega
    have hd_le : d ≤ 6 * W := by
      have : (mB + 2) * W ≤ 6 * W := Nat.mul_le_mul_right W (by clear * - hm4; omega)
      rw [add_mul] at this; clear * - this hbsum; omega
    have hV2_le : 2 * (2 * W + 1) ≤ (n + 2) * (2 * W + 1) := Nat.mul_le_mul_right _ (by clear * -; omega)
    clear * - hd_le hV2_le hcsum hV1_lo hW4; omega
  set s₂ := 2 * W - 2
  have hsA_ge : s₂ + 2 ≤ sA := by
    have h1 : 9 * (p + q) ≤ 9 * mB + d + 45 - (V₁ + V₂) := by clear * - hcard hcsum' h9L; omega
    have h2 : 9 * sA + 27 + 9 * (p + q) = 9 * d := by clear * - hd_eq; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
    clear * - h1 h2 hbsum h4m h5W hV1_lo hW4; omega
  have hmbW : (mB - 2) * W + 2 * W = mB * W := by
    calc (mB - 2) * W + 2 * W = ((mB - 2) + 2) * W := by rw [add_mul]
      _ = mB * W := by rw [Nat.sub_add_cancel (by clear * - hmB5; omega)]
  have hp_le_B : p + 2 ≤ (mB - 2) * W + W - 1 := by
    have h1 : 4 * (p + q) ≤ 4 * mB + 4 * (n + 1) + 20 := by clear * - hcard; omega
    have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
    have h5W : 5 * W ≤ mB * W := Nat.mul_le_mul_right W hmB5
    clear * - h1 h4m h5W h9L hcsum' hbsum hmbW hV1_lo hq4 hW4; omega
  have hdiff : (W - 1) * (Lc.sum - Lc.length) ≤
      Lc.length + (W * (sA + 8) - (W - 1) * (V₁ + V₂ + 1) - 2 * W) := by
    have hEq := h3_3B_sB0_c2h_diff_L (Lc := Lc) (mB_rem := mB - 2) (rC := 1) (b_used := 2)
      (C_fixed := V₁ + V₂ + 1) hW4 hp7 hq4 hd_eq (by rw [hLc_len]; clear * - hcard hmB5 hp7 hq4; omega)
      (by have : (mB - 2 + 2 + 2) * W = (mB + 2) * W := by congr 1; clear * - hmB5; omega
          rw [this, add_mul]; exact hbsum)
      (by clear * - hcsum'; omega) (by rw [hLc_len]; clear * - h9L; omega)
    rw [show sA + 7 + 1 = sA + 8 by clear * -; omega] at hEq
    clear * - hEq; omega
  have hmargin : W * (sA + 8) - (W - 1) * (V₁ + V₂ + 1) - 2 * W < W * (sA - s₂ + 1) := by
    have h1 : (W - 1) * (4 * W + 4) ≤ (W - 1) * (V₁ + V₂ + 1) :=
      Nat.mul_le_mul_left (W - 1) (by clear * - hV1_lo; omega)
    have h2 : (W - 1) * (4 * W + 4) + (4 * W + 4) = W * (4 * W + 4) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by clear * - hW4; omega)]
    have h3 : W * (4 * W + 4) = 4 * (W * W) + 4 * W := by ring
    have h4 : W * (2 * W + 3) = 2 * (W * W) + 3 * W := by ring
    have h4W : 4 * W ≤ W * W := by rw [mul_comm]; exact Nat.mul_le_mul_left W hW4
    have hWs : W * (sA - s₂ + 1) + W * (2 * W + 3) = W * (sA + 6) := by
      rw [← mul_add]; congr 1; clear * - hsA_ge hW4; omega
    have hW8 : W * (sA + 8) = W * (sA + 6) + 2 * W := by ring
    have hpos : 1 ≤ W * (sA - s₂ + 1) := Nat.mul_pos (by clear * - hW4; omega) (by omega)
    clear * - h1 h2 h3 h4 h4W hWs hW8 hW4 hpos; omega
  have ht₂ := h3_m2_starB (x₁ := W) (x₂ := W) (by clear * - hW4; omega) (by clear * - hW4; omega)
  have htry : ∀ f₀ f₁, (f₀ = q ∧ f₁ = p) ∨ (f₀ = p ∧ f₁ = q) →
      f₀ + 2 ≤ Lc.sum + V₂ - 1 →
      (f₀ = p → 5 ≤ q ∧ V₁ ≤ 3 * W + 2) →
      (∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
        fullCycleType z = V₁ ::ₘ V₂ ::ₘ (((V₂ :: List.replicate n V₂ : Multiset ℕ)) + Multiset.replicate 1 1) ∧
        x * y * z = 1 ∧ Transitive x y z) ∨
      (∃ a k, 1 ≤ a ∧ a ≤ mB - 2 ∧ k < n + 1 ∧ a + k = f₀ - 3 ∧
        (k + 1) * V₂ - 1 ≤ a * W ∧ a * W ≤ (k + 1) * V₂ + 1) := by
    intro f₀ f₁ hfp hfC hp_cond
    have hf04 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hf14 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hq4 hp7 <;> omega
    have hdeq' : f₀ + f₁ + 3 + sA = d := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hd_eq <;> omega
    have hcard' : (mB - 2) + Lc.length + 1 = f₀ + f₁ - 6 := by
      rw [hLc_len]; rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> clear * - hcard hmB5 <;> omega
    have hf0_le_p : f₀ ≤ p := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hqp; exact le_rfl
    have hres := h3_3B_sB0_c2h_pick_or_fail (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
      (W := W) (V₁ := V₂) (V₂ := V₁) (w₂ := 1) (v₂ := 1 + W + W) (d₂ := 1 + W + W)
      (rC := 1) (mB := mB - 2)
      (d_hi := min (f₀ + (sA - s₂)) (min ((mB - 2) * W + W - 1) (Lc.sum + V₂ - 1)))
      (B₂' := {W, W}) (C₂' := 0) (Lc := Lc)
      (by clear * - hf04; omega) (by clear * - hf14; omega) hdeq'
      (by clear * - hW4; omega) (by clear * - hV29; omega) (by clear * - hW4 hV29; omega)
      (by clear * - hW4; omega) (by clear * - hsA_ge hW4; omega)
      (by clear * - hW4; omega) (by clear * - hV1_lo; omega) (by clear * - hW4 hV1_lo; omega)
      (by simp) (by simp; clear * -; omega) (by simp) ht₂
      hLc_sc hc1 hgap hcard' (by simp; clear * - hmbW hbsum; omega) (by simp; clear * - hcsum'; omega)
      (Or.inl le_rfl)
      (le_min (by clear * - hsA_ge; omega) (le_min (by clear * - hp_le_B hf0_le_p; omega) hfC))
      (le_trans (min_le_left _ _) (by clear * - hdeq' hsA_ge hW4; omega))
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩ | hlo | hhi | htr' | htl | ⟨a, k, ha1, ham, hk_lt, hak, _, _, hmax, hmin⟩
    · left
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hfx, Multiset.cons_swap]
        · exact hfx
      · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
        congr 1; congr 1
        rw [Multiset.insert_eq_cons, Multiset.add_cons, Multiset.add_comm, Multiset.singleton_add,
          ← Multiset.replicate_succ, ← Multiset.replicate_succ,
          show (mB - 2) + 1 + 1 = mB by clear * - hmB5; omega]
      · rw [hfz, Multiset.cons_swap V₂ V₁]; congr 1; congr 1
        simp only [Lc, List.replicate_succ, add_zero]
    · exfalso
      set L := if W ∣ f₀ then f₀ + 1 else f₀
      set k := listMinK Lc (L - (V₂ - 1))
      have hL_le : L ≤ f₀ + 1 := by dsimp only [L]; split_ifs <;> (clear * -; omega)
      have hmod_pos : 1 ≤ L % W := h3_3B_sB0_L_mod_pos (by clear * - hW4; omega) f₀
      have hdm : W * (L / W) + L % W = L := Nat.div_add_mod L W
      have h4 : 4 * (L / W) + 1 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hmod_pos; omega
      by_cases hk0 : k = 0
      · rw [hk0, add_zero] at hlo
        by_cases hf4e : f₀ = 4
        · clear * - hlo h4 hL_le hf4e; omega
        · clear * - hlo h4 hL_le hf04 hf4e; omega
      · have hmax_lt : maxSum Lc (k - 1) < L - (V₂ - 1) := by
          have hnot : ¬ (listMinK Lc (L - (V₂ - 1)) ≤ k - 1) := by clear * - hk0; omega
          by_cases hct : L - (V₂ - 1) ≤ Lc.sum
          · have hk1 : k - 1 ≤ Lc.length := by have := listMinK_le_length Lc (L - (V₂ - 1)); clear * - this hk0; omega
            by_contra hge; exact hnot ((listMinK_le_iff hct hk1).mpr (by clear * - hge; omega))
          · have := maxSum_le_sum Lc (k - 1); clear * - this hct; omega
        have h9k : 9 * (k - 1) ≤ maxSum Lc (k - 1) := by
          have hk1 : k - 1 ≤ Lc.length := by have := listMinK_le_length Lc (L - (V₂ - 1)); clear * - this hk0; omega
          have hlen : (Lc.drop (Lc.length - (k - 1))).length = k - 1 := by rw [List.length_drop]; clear * - hk1; omega
          have := List.card_nsmul_le_sum (Lc.drop (Lc.length - (k - 1))) 9 (fun y hy => by
            rcases List.mem_replicate.mp (List.mem_of_mem_drop hy) with ⟨_, rfl⟩; exact hV29)
          rw [hlen, smul_eq_mul, mul_comm] at this; exact this
        clear * - hlo h4 h9k hmax_lt hk0 hL_le hf04 hV29; omega
    · exfalso
      rcases min_choice (f₀ + (sA - s₂)) (min ((mB - 2) * W + W - 1) (Lc.sum + V₂ - 1)) with h1 | h1
      · rw [h1] at hhi
        have hf1_bnd : (1 + 1) * W + s₂ + 3 < (W - 1) * f₁ + 2 * W := by
          have : 4 * (W - 1) ≤ (W - 1) * f₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hf14
          clear * - this hW4; omega
        exact h3_3B_sB0_c2h_no_hi_sA (mB_rem := mB - 2) (rC := 1) (b_used := 2) (s₂ := s₂)
          hW4 hf04 hf14 hsA_ge hdeq' hcard'
          (by have : (mB - 2 + 2 + 2) * W = (mB + 2) * W := by congr 1; clear * - hmB5; omega
              rw [this, add_mul]; exact hbsum)
          hLc_sc hc1 hdiff hmargin hf1_bnd (Or.inl hhi)
      · rcases min_choice ((mB - 2) * W + W - 1) (Lc.sum + V₂ - 1) with h2 | h2
        · rw [h1, h2] at hhi
          have hdm1 : (mB - 2) * W + W - 1 = W * (mB - 2) + (W - 1) := by rw [mul_comm]; clear * - hW4; omega
          have hnd : ¬ (W ∣ ((mB - 2) * W + W - 1)) := by
            intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
            rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
          rw [if_neg hnd] at hhi
          have hdiv : ((mB - 2) * W + W - 1) / W = mB - 2 := by
            rw [hdm1, Nat.mul_add_div (by clear * - hW4; omega), Nat.div_eq_of_lt (by clear * - hW4; omega), add_zero]
          have hlm : listMaxK Lc ((mB - 2) * W + W - 1) = Lc.length := by
            have h1' : Lc.length ≤ listMaxK Lc ((mB - 2) * W + W - 1) :=
              (listMaxK_ge_iff (by clear * - hmB5 hW4; omega) le_rfl).mpr
                (by rw [h3_3B_C3_minSum_all]; clear * - hcsum' hbsum hmbW hV1_lo hW4; omega)
            have h2' := listMaxK_le_length Lc ((mB - 2) * W + W - 1)
            clear * - h1' h2'; omega
          rw [hdiv, hlm] at hhi; clear * - hhi hcard' hf14; omega
        · rw [h1, h2] at hhi
          have hR_ge : Lc.sum + V₂ - 2 ≤ (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) := by
            split_ifs <;> (clear * -; omega)
          have hlm : listMaxK Lc (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) = Lc.length := by
            have h1' : Lc.length ≤ listMaxK Lc (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) :=
              (listMaxK_ge_iff (by clear * - hR_ge hV29; omega) le_rfl).mpr (by rw [h3_3B_C3_minSum_all]; clear * - hR_ge hV29; omega)
            have h2' := listMaxK_le_length Lc (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1)
            clear * - h1' h2'; omega
          rw [hlm, hLc_len] at hhi
          have hf_gt : n + 1 < f₀ - 3 := lt_of_le_of_lt (Nat.le_add_left _ _) hhi
          set a_f := f₀ - 3 - (n + 1)
          have hR_lt : (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) < a_f * W := by
            have h1' : (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) / W < a_f := by
              clear * - hhi hf_gt; omega
            have hdm := Nat.div_add_mod (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) W
            have hlt := Nat.mod_lt (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) (y := W) (by clear * - hW4; omega)
            have hmul : W * ((if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) / W) + W ≤ a_f * W := by
              rw [← mul_add_one, mul_comm a_f W]; exact Nat.mul_le_mul_left W h1'
            clear * - hdm hlt hmul; omega
          rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- q branch: 2 * a_q <= mB - 3? Even simpler: 2 * (q - 3) <= mB + n => 2 * a_q <= mB - n - 2 <= mB - 2!
            have h2a : 2 * a_f ≤ mB - 2 := by clear * - hcard hqp hf_gt; omega
            have h2aW : 2 * (a_f * W) ≤ (mB - 2) * W := by rw [← mul_assoc]; exact Nat.mul_le_mul_right W h2a
            have h2S : (mB - 2) * W + 2 * W ≤ 2 * (Lc.sum + V₂) := by
              by_cases hV1_sm : V₁ ≤ 3 * W + 2
              · clear * - hcsum' hbsum hmbW hV1_sm hW4; omega
              · rcases hcase with hq4e | hbad
                · exfalso; clear * - hf_gt hq4e; omega
                · exfalso; exact hV1_sm hbad
            clear * - hR_ge hR_lt h2aW h2S hW4; omega
          · -- p branch: hp_cond gives 5 <= q and V1 <= 3*W + 2 => a_p <= mB - 3!
            obtain ⟨hq5, hV1_hi⟩ := hp_cond rfl
            have hap_le : a_f + 3 ≤ mB := by clear * - hcard hq5 hf_gt; omega
            have hmul : a_f * W + 3 * W ≤ mB * W := by
              have := Nat.mul_le_mul_right W hap_le; rw [add_mul] at this; exact this
            clear * - hR_ge hR_lt hmul hbsum hcsum' hV1_hi hW4; omega
    · exfalso
      rcases min_choice (f₀ + (sA - s₂)) (min ((mB - 2) * W + W - 1) (Lc.sum + V₂ - 1)) with h1 | h1
      · rw [h1] at htr'
        have hf1_bnd : (1 + 1) * W + s₂ + 3 < (W - 1) * f₁ + 2 * W := by
          have : 4 * (W - 1) ≤ (W - 1) * f₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left (W - 1) hf14
          clear * - this hW4; omega
        exact h3_3B_sB0_c2h_no_hi_sA (mB_rem := mB - 2) (rC := 1) (b_used := 2) (s₂ := s₂)
          hW4 hf04 hf14 hsA_ge hdeq' hcard'
          (by have : (mB - 2 + 2 + 2) * W = (mB + 2) * W := by congr 1; clear * - hmB5; omega
              rw [this, add_mul]; exact hbsum)
          hLc_sc hc1 hdiff hmargin hf1_bnd (Or.inr ⟨htr'.1, htr'.2.1, htr'.2.2.2.1, htr'.2.2.2.2⟩)
      · rcases min_choice ((mB - 2) * W + W - 1) (Lc.sum + V₂ - 1) with h2 | h2
        · rw [h1, h2] at htr'
          have hdm1 : (mB - 2) * W + W - 1 = W * (mB - 2) + (W - 1) := by rw [mul_comm]; clear * - hW4; omega
          have hnd : ¬ (W ∣ ((mB - 2) * W + W - 1)) := by
            intro hd; have hm0 := Nat.mod_eq_zero_of_dvd hd
            rw [hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at hm0; clear * - hm0 hW4; omega
          have h1' := htr'.1; rw [if_neg hnd, hdm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)] at h1'
          clear * - h1' hW4; omega
        · rw [h1, h2] at htr'
          have hR_ge : Lc.sum + V₂ - 2 ≤ (if W ∣ (Lc.sum + V₂ - 1) then Lc.sum + V₂ - 1 - 1 else Lc.sum + V₂ - 1) := by
            split_ifs <;> (clear * -; omega)
          have hms := h3_3B_C3_minSum_le_sum htr'.2.2.2.1
          have hEq := htr'.2.2.2.2; clear * - hR_ge hms hEq hV29; omega
    · exfalso
      set L := if W ∣ f₀ then f₀ + 1 else f₀
      have hL_eq : L = f₀ := by
        dsimp only [L]; split_ifs with hd
        · exfalso
          have h1 : (f₀ + 1) % W = 1 := by rcases hd with ⟨m, rfl⟩; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by clear * - hW4; omega)]
          have h2 : (f₀ + 1) % W = W - 1 := by have := htl.1; dsimp only [L] at this; rwa [if_pos hd] at this
          clear * - h1 h2 hW4; omega
        · rfl
      have hdm : W * (L / W) + (W - 1) = L := by have := Nat.div_add_mod L W; rw [htl.1] at this; exact this
      have h4 : 4 * (L / W) + 3 ≤ L := by have := Nat.mul_le_mul_right (L / W) hW4; clear * - this hdm hW4; omega
      set k := f₀ - 3 - L / W
      have h9k : 9 * k ≤ maxSum Lc k := by
        have hlen : (Lc.drop (Lc.length - k)).length = k := by rw [List.length_drop]; have := htl.2.2.2.1; clear * - this; omega
        have := List.card_nsmul_le_sum (Lc.drop (Lc.length - k)) 9 (fun y hy => by
          rcases List.mem_replicate.mp (List.mem_of_mem_drop hy) with ⟨_, rfl⟩; exact hV29)
        rw [hlen, smul_eq_mul, mul_comm] at this; exact this
      have hEq := htl.2.2.2.2; clear * - h4 h9k hEq hL_eq htl hf04 hV29; omega
    · right
      rw [hLc_len] at hk_lt
      have hmax_eq : maxSum Lc k = k * V₂ := by
        simp only [maxSum, Lc, List.length_replicate, List.drop_replicate, List.sum_replicate, smul_eq_mul]
        rw [Nat.sub_sub_self (le_of_lt hk_lt)]
      have hmin_eq : minSum Lc (k + 1) = (k + 1) * V₂ := by
        simp only [minSum, Lc, List.take_replicate, List.sum_replicate, smul_eq_mul]
        rw [min_eq_left (by clear * - hk_lt; omega)]
      rw [hmax_eq] at hmax; rw [hmin_eq] at hmin
      exact ⟨a, k, ha1, ham, hk_lt, hak, by rw [add_mul, one_mul]; clear * - hmax hV29; omega, hmin⟩
  by_cases hq4e : q = 4
  · -- q = 4 closes on q ALONE! (JUMP forces a = 1, k = 0 => 2*W <= W, impossible!)
    rcases htry q p (Or.inl ⟨rfl, rfl⟩) (by rw [hq4e]; clear * - h9L hV29; omega) (fun h => by exfalso; clear * - h hq4e hp7; omega) with
      hsol | ⟨a, k, ha1, _, _, hak, hlo, _⟩
    · exact hsol
    · exfalso; have ha_eq : a = 1 := by clear * - ha1 hak hq4e; omega
      rw [ha_eq, one_mul] at hlo; have hge : V₂ ≤ (k + 1) * V₂ := Nat.le_mul_of_pos_left V₂ (Nat.succ_pos _)
      clear * - hlo hge hW4; omega
  · have hq5 : 5 ≤ q := by clear * - hq4 hq4e; omega
    have hV1_hi : V₁ ≤ 3 * W + 2 := by rcases hcase with h | h; exact False.elim (hq4e h); exact h
    have hp_le_C : p + 2 ≤ Lc.sum + V₂ - 1 := by
      have h4m : 4 * mB ≤ mB * W := by rw [mul_comm]; exact Nat.mul_le_mul_left mB hW4
      have hmb : mB * W ≤ Lc.sum + V₂ + W + 3 := by clear * - hbsum hcsum' hV1_hi; omega
      have h3S : 3 * (Lc.sum + V₂) ≥ 12 * W + 6 + 6 * (n * W) := by
        have h1 : Lc.sum + V₂ = (n + 2) * (2 * W + 1) := by rw [hLc_sum]; ring
        have h2 : (n + 2) * (2 * W + 1) = 2 * (n * W) + n + 4 * W + 2 := by ring
        clear * - h1 h2; omega
      have h4n : 4 * n ≤ 6 * (n * W) := by
        have : 4 * n ≤ n * W := by rw [mul_comm]; exact Nat.mul_le_mul_left n hW4
        clear * - this; omega
      clear * - hcard hq5 h4m hmb h3S h4n hW4; omega
    rcases htry q p (Or.inl ⟨rfl, rfl⟩) (by clear * - hp_le_C hqp; omega) (fun h => ⟨hq5, hV1_hi⟩) with
      hsol | ⟨a_q, k_q, haq1, haqm, hkq_lt, hkq_eq, hq_lo, hq_hi⟩
    · exact hsol
    rcases htry p q (Or.inr ⟨rfl, rfl⟩) hp_le_C (fun _ => ⟨hq5, hV1_hi⟩) with
      hsol | ⟨a_p, k_p, hap1, hapm, hkp_lt, hkp_eq, hp_lo, hp_hi⟩
    · exact hsol
    -- Both q and p JUMP: k_q + k_p vs n kills all 3 cases cleanly!
    exfalso
    have hsum_card : a_q + a_p + k_q + k_p = mB + n := by clear * - hkq_eq hkp_eq hcard hp7 hq4; omega
    have hsum_lo : (k_q + k_p + 2) * V₂ ≤ (a_q + a_p) * W + 2 := by
      rw [add_mul a_q a_p W]; have h1 : (k_q + 1) * V₂ + (k_p + 1) * V₂ = (k_q + k_p + 2) * V₂ := by ring
      clear * - h1 hq_lo hp_lo; omega
    have hsum_hi : (a_q + a_p) * W ≤ (k_q + k_p + 2) * V₂ + 2 := by
      rw [add_mul a_q a_p W]; have h1 : (k_q + 1) * V₂ + (k_p + 1) * V₂ = (k_q + k_p + 2) * V₂ := by ring
      clear * - h1 hq_hi hp_hi; omega
    have hd_eqV : mB * W + 2 * W = (n + 2) * V₂ + V₁ + 1 := by
      have : (n + 2) * V₂ = n * V₂ + V₂ + V₂ := by ring
      clear * - this hbsum hcsum; omega
    by_cases hlt : k_q + k_p < n
    · have hap : mB + 1 ≤ a_q + a_p := by clear * - hsum_card hlt; omega
      have hmul1 : (mB + 1) * W ≤ (a_q + a_p) * W := Nat.mul_le_mul_right W hap
      have hmul2 : (k_q + k_p + 2) * V₂ ≤ (n + 1) * V₂ := Nat.mul_le_mul_right V₂ (by clear * - hlt; omega)
      have h1 : (n + 1) * V₂ + V₂ = (n + 2) * V₂ := by ring
      rw [add_mul, one_mul] at hmul1; clear * - hmul1 hmul2 hsum_hi hd_eqV h1 hV1_lo hW4; omega
    · by_cases hgt : n + 1 ≤ k_q + k_p
      · have hap : a_q + a_p + 1 ≤ mB := by clear * - hsum_card hgt; omega
        have hmul1 : (a_q + a_p) * W + W ≤ mB * W := by
          have := Nat.mul_le_mul_right W hap; rw [add_mul, one_mul] at this; exact this
        have hmul2 : (n + 3) * V₂ ≤ (k_q + k_p + 2) * V₂ := Nat.mul_le_mul_right V₂ (by clear * - hgt; omega)
        have h1 : (n + 3) * V₂ = (n + 2) * V₂ + V₂ := by ring
        clear * - hmul1 hmul2 hsum_lo hd_eqV h1 hV1_hi hW4; omega
      · have hk_eq : k_q + k_p = n := by clear * - hlt hgt; omega
        have ha_eq : a_q + a_p = mB := by clear * - hsum_card hk_eq; omega
        rw [ha_eq, hk_eq] at hsum_hi; clear * - hsum_hi hd_eqV hV1_lo hW4; omega

private lemma h3_3B_sB0_B1_6d_B_try {d f₁ f₂ sA W V₁ mB n : ℕ}
    (hf₁5 : 5 ≤ f₁) (hf₂5 : 5 ≤ f₂) (hW4 : 4 ≤ W) (hV1_lo : 3 * W + 3 ≤ V₁) (hmB1 : 1 ≤ mB)
    (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hcard : mB + (n + 1) + 1 = f₁ + f₂ - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : n * (2 * W + 1) + (2 * W + 1) + 1 + V₁ + (2 * W + 1) = d)
    (ha1_lt : max (f₁ - 4 - n) (((f₁ - 3) * (2 * W + 1) - (W + 1) + (W + (2 * W + 1)) - 1) / (W + (2 * W + 1))) < mB - 1)
    (hne : let V₂ := 2 * W + 1
           let a₁ := max (f₁ - 4 - n) (((f₁ - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂))
           W - 2 ≠ V₁ - ((W - 1) + 2 + a₁ * W - (V₂ - 2) - 1 - (f₁ - 4 - a₁) * V₂)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ (2 * W + 1) ::ₘ (((2 * W + 1) :: List.replicate n (2 * W + 1) : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set V₂ := 2 * W + 1
  have hV29 : 9 ≤ V₂ := by clear * - hW4; omega
  set num := (f₁ - 3) * V₂ - (W + 1)
  set a₁ := max (f₁ - 4 - n) ((num + (W + V₂) - 1) / (W + V₂))
  have ha1_le_mB : a₁ ≤ mB - 1 := le_of_lt ha1_lt
  have ha1_le_f : a₁ ≤ f₁ - 4 := by
    have h1 : f₁ - 4 - n ≤ f₁ - 4 := Nat.sub_le _ _
    have h2 : (num + (W + V₂) - 1) / (W + V₂) ≤ f₁ - 4 := by
      have hle : num + (W + V₂) - 1 < (f₁ - 3) * (W + V₂) := by
        have hV : (f₁ - 3) * V₂ + (f₁ - 3) * W = (f₁ - 3) * (W + V₂) := by ring
        have hW2 : 2 * W ≤ (f₁ - 3) * W := Nat.mul_le_mul_right W (by clear * - hf₁5; omega)
        have hV2 : 2 * V₂ ≤ (f₁ - 3) * V₂ := Nat.mul_le_mul_right V₂ (by clear * - hf₁5; omega)
        clear * - hV hW2 hV2 hW4; omega
      have hdiv := Nat.div_lt_of_lt_mul (by rw [mul_comm (W + V₂)]; exact hle)
      clear * - hdiv hf₁5; omega
    exact max_le h1 h2
  set k := f₁ - 4 - a₁
  have hk_le_n : k ≤ n := by have : f₁ - 4 - n ≤ a₁ := le_max_left _ _; clear * - this ha1_le_f; omega
  set d₁ := (W - 1) + 2 + a₁ * W
  set v₁₂ := d₁ - (V₂ - 2) - 1 - k * V₂
  have hnum_ge : num ≤ a₁ * (W + V₂) := by
    have hq : (num + (W + V₂) - 1) / (W + V₂) ≤ a₁ := le_max_right _ _
    have hdm := Nat.div_add_mod (num + (W + V₂) - 1) (W + V₂)
    have hlt := Nat.mod_lt (num + (W + V₂) - 1) (y := W + V₂) (by clear * - hW4; omega)
    have hmul := Nat.mul_le_mul_right (W + V₂) hq
    rw [mul_comm] at hmul; clear * - hdm hlt hmul hW4; omega
  have hnum_pos : 1 ≤ num := by
    have : 2 * V₂ ≤ (f₁ - 3) * V₂ := Nat.mul_le_mul_right V₂ (by clear * - hf₁5; omega)
    clear * - this hW4; omega
  have ha1_pos : 1 ≤ a₁ := by
    by_contra h0; have : a₁ = 0 := by clear * - h0; omega
    rw [this, zero_mul] at hnum_ge; clear * - hnum_ge hnum_pos; omega
  have hv12_ge1 : 1 ≤ v₁₂ := by
    have hakV : a₁ * V₂ + k * V₂ = (f₁ - 4) * V₂ := by rw [← add_mul, Nat.add_sub_of_le ha1_le_f]
    have hf3V : (f₁ - 4) * V₂ + V₂ = (f₁ - 3) * V₂ := by rw [← add_one_mul]; congr 1; clear * - hf₁5; omega
    have hmul : a₁ * (W + V₂) = a₁ * W + a₁ * V₂ := by rw [mul_add]
    clear * - hnum_ge hakV hf3V hmul hW4; omega
  have hv12_lt : v₁₂ < V₁ := by
    by_cases hmax : a₁ = f₁ - 4 - n
    · have hk_eq : k = n := by dsimp only [k]; clear * - hmax ha1_pos ha1_le_f; omega
      have ha1_le : a₁ + 3 ≤ mB := by clear * - hcard hmax ha1_pos hf₁5 hf₂5; omega
      have hmul : a₁ * W + 3 * W ≤ mB * W := by
        have := Nat.mul_le_mul_right W ha1_le; rw [add_mul] at this; exact this
      have hv_eq : v₁₂ + k * V₂ + V₂ - 1 = (W - 1) + 2 + a₁ * W := by
        dsimp only [v₁₂, d₁]; clear * - hv12_ge1 hV29; omega
      rw [hk_eq] at hv_eq
      change n * V₂ + V₂ + 1 + V₁ + V₂ = d at hcsum
      generalize v₁₂ = v_g at hv_eq ⊢
      clear * - hmul hv_eq hbsum hcsum hW4; omega
    · have ha1_eq : a₁ = (num + (W + V₂) - 1) / (W + V₂) := by
        rcases max_choice (f₁ - 4 - n) ((num + (W + V₂) - 1) / (W + V₂)) with h | h
        · exfalso; exact hmax h
        · exact h
      have hlt : a₁ * (W + V₂) < num + (W + V₂) := by
        have hdm := Nat.div_add_mod (num + (W + V₂) - 1) (W + V₂)
        rw [← ha1_eq, mul_comm] at hdm; clear * - hdm hnum_pos hW4; omega
      have hakV : a₁ * V₂ + k * V₂ = (f₁ - 4) * V₂ := by rw [← add_mul, Nat.add_sub_of_le ha1_le_f]
      have hf3V : (f₁ - 4) * V₂ + V₂ = (f₁ - 3) * V₂ := by rw [← add_one_mul]; congr 1; clear * - hf₁5; omega
      have hmul : a₁ * (W + V₂) = a₁ * W + a₁ * V₂ := by rw [mul_add]
      clear * - hlt hakV hf3V hmul hnum_pos hV1_lo hW4; omega
  have hd1_lo : f₁ ≤ d₁ := by
    have h1 : 9 * k ≤ k * V₂ := by rw [mul_comm]; exact Nat.mul_le_mul_left k hV29
    have h2 : 4 * a₁ ≤ a₁ * W := by rw [mul_comm]; exact Nat.mul_le_mul_left a₁ hW4
    have hak : a₁ + k = f₁ - 4 := Nat.add_sub_of_le ha1_le_f
    clear * - hv12_ge1 h1 h2 hak hW4 hf₁5; omega
  have hd2_ge : d₁ + f₂ + 3 ≤ d ∧
      (min (W - 2) (V₁ - v₁₂) - 1) + (min (W - 2) (V₂ - 1) - 1) ≤ (d - d₁ - 3) - f₂ ∧
      2 * (f₂ - 2) ≤ (d - d₁ - 3) - min (W - 2) (V₁ - v₁₂) - min (W - 2) (V₂ - 1) := by
    have ha2_ge1 : 1 ≤ (mB - 1) - a₁ := by clear * - ha1_lt; omega
    have ha2W : (mB - 1 - a₁) * W + (a₁ + 1) * W = mB * W := by
      have h1 : a₁ + ((mB - 1) - a₁) = mB - 1 := Nat.add_sub_of_le ha1_le_mB
      rw [← add_mul]; have : (mB - 1 - a₁) + (a₁ + 1) = mB := by clear * - h1 hmB1; omega
      rw [this]
    have hd2_eq : d - d₁ - 3 = 2 * W - 4 + (mB - 1 - a₁) * W := by
      rw [add_mul, one_mul] at ha2W; clear * - ha2W hbsum hW4; omega
    have hd2_C : (V₁ - v₁₂) + (V₂ - 1) + (n - k) * V₂ = d - d₁ - 3 := by
      have h1 : k * V₂ + (n - k) * V₂ = n * V₂ := by rw [← add_mul, Nat.add_sub_of_le hk_le_n]
      have h2 : v₁₂ + k * V₂ + V₂ - 1 = d₁ := by clear * - hv12_ge1 hV29; omega
      clear * - h1 h2 hcsum hd2_eq ha2W hbsum hv12_lt hW4; omega
    have hf2_eq : (mB - 1 - a₁) + (n - k) + 3 = f₂ := by
      have hak : a₁ + k = f₁ - 4 := Nat.add_sub_of_le ha1_le_f
      clear * - hcard hak ha1_le_mB hk_le_n hmB1 hf₁5 hf₂5; omega
    have h4a2 : 4 * (mB - 1 - a₁) ≤ (mB - 1 - a₁) * W := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hW4
    have h9k2 : 9 * (n - k) ≤ (n - k) * V₂ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hV29
    have hmin1 : min (W - 2) (V₁ - v₁₂) ≤ W - 2 := min_le_left _ _
    have hmin1' : min (W - 2) (V₁ - v₁₂) ≤ V₁ - v₁₂ := min_le_right _ _
    have hmin2 : min (W - 2) (V₂ - 1) = W - 2 := by clear * - hW4; omega
    have ha2W1 : W ≤ (mB - 1 - a₁) * W := by calc W = 1 * W := (one_mul W).symm
      _ ≤ (mB - 1 - a₁) * W := Nat.mul_le_mul_right W ha2_ge1
    refine ⟨?_, ?_, ?_⟩
    · clear * - hd2_eq hd2_C hf2_eq h4a2 h9k2 ha2W1 hW4 hv12_lt; omega
    · rw [hmin2]; clear * - hd2_eq hd2_C hf2_eq h4a2 h9k2 ha2W1 hmin1 hmin1' hW4 hv12_lt; omega
    · rw [hmin2]; clear * - hd2_eq hd2_C hf2_eq h4a2 h9k2 ha2W1 hmin1 hmin1' hW4 hv12_lt; omega
  have hgcd_le2 : (Multiset.replicate ((mB - 1) - a₁) W + Multiset.replicate (n - k) V₂ +
      ({if W - 2 < V₁ - v₁₂ then (V₁ - v₁₂) - (W - 2) else (W - 2) - (V₁ - v₁₂),
        if W - 2 < V₂ - 1 then (V₂ - 1) - (W - 2) else (W - 2) - (V₂ - 1)} : Multiset ℕ)).gcd ≤ 2 := by
    set g := (Multiset.replicate ((mB - 1) - a₁) W + Multiset.replicate (n - k) V₂ +
      ({if W - 2 < V₁ - v₁₂ then (V₁ - v₁₂) - (W - 2) else (W - 2) - (V₁ - v₁₂),
        if W - 2 < V₂ - 1 then (V₂ - 1) - (W - 2) else (W - 2) - (V₂ - 1)} : Multiset ℕ)).gcd
    have hgW : g ∣ W := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
      (Multiset.mem_replicate.mpr ⟨by clear * - ha1_lt; omega, rfl⟩)))))
    have hgW2 : g ∣ W + 2 := by
      have h1 : g ∣ (if W - 2 < V₂ - 1 then (V₂ - 1) - (W - 2) else (W - 2) - (V₂ - 1)) :=
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (by simp)))
      rw [if_pos (by clear * - hW4; omega), show (V₂ - 1) - (W - 2) = W + 2 by clear * - hW4; omega] at h1
      exact h1
    have h2 : g ∣ 2 := by have := Nat.dvd_sub hgW2 hgW; rwa [Nat.add_sub_cancel_left] at this
    exact Nat.le_of_dvd (by decide) h2
  have hres := h3_3B_sB0_tri3_gcd_point (d := d) (f₁ := f₁) (f₂ := f₂) (sA := sA)
    (W := W) (V₁ := V₁) (V₂ := V₂) (V₃ := V₂) (mB := mB - 1) (a₁ := a₁) (w₁₂ := 2) (v₁₂ := v₁₂)
    (Lc₁ := Multiset.replicate k V₂) (Lc₂ := Multiset.replicate (n - k) V₂)
    (by clear * - hf₁5; omega) (by clear * - hf₂5; omega) hd_eq hW4 (by clear * - hW4 hV1_lo; omega) (by clear * - hV29; omega) (by clear * - hV29; omega)
    ha1_le_mB (by decide) (by clear * - hW4; omega) hv12_ge1 hv12_lt
    (by clear * - hv12_ge1; omega) (by clear * - hW4 hv12_lt; omega)
    (fun y hy => by rcases Multiset.mem_replicate.mp hy with ⟨_, rfl⟩; clear * - hV29; omega)
    (fun y hy => by rcases Multiset.mem_replicate.mp hy with ⟨_, rfl⟩; clear * - hV29; omega)
    (by simp only [Multiset.card_replicate]; clear * - ha1_le_f hf₁5; omega)
    (by simp only [Multiset.card_replicate]; have hak : a₁ + k = f₁ - 4 := Nat.add_sub_of_le ha1_le_f
        clear * - hcard hak ha1_le_mB hk_le_n hmB1 hf₁5 hf₂5; omega)
    (by have : (mB - 1) * W + W = mB * W := by
          calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
            _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
        clear * - this hbsum; omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]; clear * - hv12_ge1 hV29; omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]
        have h1 : a₁ * W + ((mB - 1) - a₁) * W = (mB - 1) * W := by rw [← add_mul, Nat.add_sub_of_le ha1_le_mB]
        have h2 : (mB - 1) * W + W = mB * W := by
          calc (mB - 1) * W + W = ((mB - 1) + 1) * W := by rw [add_mul, one_mul]
            _ = mB * W := by rw [Nat.sub_add_cancel hmB1]
        have h3 : k * V₂ + (n - k) * V₂ = n * V₂ := by rw [← add_mul, Nat.add_sub_of_le hk_le_n]
        have h4 : v₁₂ + k * V₂ + V₂ - 1 = d₁ := by clear * - hv12_ge1 hV29; omega
        clear * - h1 h2 h3 h4 hbsum hcsum hW4 hv12_lt; omega)
    hd1_lo hd2_ge.1 hne (by clear * - hW4; omega) hd2_ge.2.1
    (fun _ _ => Or.inl ha1_lt)
    (fun _ h2 => by exfalso; clear * - h2 hW4; omega)
    (le_trans (Nat.mul_le_mul_right (f₂ - 2) hgcd_le2) hd2_ge.2.2)
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]; simp only [Multiset.replicate_zero, add_zero]
    congr 1; congr 1; rw [← Multiset.replicate_succ, Nat.sub_add_cancel hmB1]
  · rw [hfz]; simp only [Multiset.replicate_one]
    congr 1; congr 1
    rw [← Multiset.replicate_add, Nat.add_sub_of_le hk_le_n,
      ← Multiset.cons_add, multiset_coe_cons_eq, Multiset.coe_replicate]

private lemma h3_3B_sB0_B1_6d_B {d p q sA W V₁ mB n : ℕ}
    (hq5 : 5 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (_hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hV1_lo : 3 * W + 3 ≤ V₁) (hmB1 : 1 ≤ mB)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + (n + 1) + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : n * (2 * W + 1) + (2 * W + 1) + 1 + V₁ + (2 * W + 1) = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ (2 * W + 1) ::ₘ (((2 * W + 1) :: List.replicate n (2 * W + 1) : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set V₂ := 2 * W + 1
  have hmB6 : 6 ≤ mB := by
    by_contra hlt; have hm5 : mB ≤ 5 := by clear * - hlt; omega
    have hd_le : d ≤ 7 * W := by
      have : (mB + 2) * W ≤ 7 * W := Nat.mul_le_mul_right W (by clear * - hm5; omega)
      rw [add_mul] at this; clear * - this hbsum; omega
    clear * - hd_le hcsum hV1_lo hW4; omega
  set a1_q := max (q - 4 - n) (((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂))
  have ha1q_lt : a1_q < mB - 1 := by
    have h1 : q - 4 - n < mB - 1 := by clear * - hcard hp7 hq5 hmB6; omega
    have h2 : ((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂) < mB - 1 := by
      have hnum_lt : (q - 3) * V₂ - (W + 1) + (W + V₂) - 1 < (mB - 1) * (W + V₂) := by
        have h2q : 2 * (q - 3) ≤ mB + n := by clear * - hcard hqp; omega
        have h2qV : 2 * ((q - 3) * V₂) ≤ (mB + n) * V₂ := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right V₂ h2q
        have hnV : n * V₂ + 7 * W + 6 ≤ (mB + 2) * W := by
          rw [add_mul]; clear * - hbsum hcsum hV1_lo; omega
        have hRHS : 2 * ((mB - 1) * (W + V₂)) = 6 * (mB * W) + 2 * mB - 6 * W - 2 := by
          have : (mB - 1) * (3 * W + 1) + (3 * W + 1) = mB * (3 * W + 1) := by
            rw [← add_one_mul, Nat.sub_add_cancel hmB1]
          have h1' : W + V₂ = 3 * W + 1 := by clear * -; omega
          have h2' : mB * (3 * W + 1) = 3 * (mB * W) + mB := by ring
          rw [h1']; clear * - this h2' hmB6 hW4; omega
        have hLHS : (mB + n) * V₂ = 2 * (mB * W) + mB + n * V₂ := by rw [add_mul]; ring
        have hmb2 : (mB + 2) * W = mB * W + 2 * W := by ring
        have h3mB : 18 * W ≤ 3 * (mB * W) := by
          have : 6 * W ≤ mB * W := Nat.mul_le_mul_right W hmB6
          clear * - this; omega
        clear * - h2qV hnV hRHS hLHS hmb2 h3mB hW4 hmB6; omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm (W + V₂)]; exact hnum_lt)
    exact max_lt h1 h2
  by_cases hneq : W - 2 ≠ V₁ - ((W - 1) + 2 + a1_q * W - (V₂ - 2) - 1 - (q - 4 - a1_q) * V₂)
  · rcases h3_3B_sB0_B1_6d_B_try (f₁ := q) (f₂ := p) (sA := sA) hq5 (by clear * - hp7; omega) hW4 hV1_lo hmB1
      (by clear * - hd_eq; omega) (by clear * - hcard; omega) hbsum hcsum ha1q_lt hneq with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩
  · push Not at hneq
    set k_q := q - 4 - a1_q
    have ha1q_le_q : a1_q ≤ q - 4 := by
      have h1 : q - 4 - n ≤ q - 4 := Nat.sub_le _ _
      have h2 : ((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂) ≤ q - 4 := by
        have hle : (q - 3) * V₂ - (W + 1) + (W + V₂) - 1 < (q - 3) * (W + V₂) := by
          have hV : (q - 3) * V₂ + (q - 3) * W = (q - 3) * (W + V₂) := by ring
          have hW2 : 2 * W ≤ (q - 3) * W := Nat.mul_le_mul_right W (by clear * - hq5; omega)
          have hV2 : 2 * V₂ ≤ (q - 3) * V₂ := Nat.mul_le_mul_right V₂ (by clear * - hq5; omega)
          clear * - hV hW2 hV2 hW4; omega
        have := Nat.div_lt_of_lt_mul (by rw [mul_comm (W + V₂)]; exact hle); clear * - this hq5; omega
      exact max_le h1 h2
    have hq_eq_W : (a1_q + 2) * W = V₁ + (k_q + 1) * V₂ := by
      have h1 : (q - 3) * V₂ - (W + 1) ≤ a1_q * (W + V₂) := by
        have hq : ((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂) ≤ a1_q := le_max_right _ _
        have hdm := Nat.div_add_mod ((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) (W + V₂)
        have hlt := Nat.mod_lt ((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) (y := W + V₂) (by clear * - hW4; omega)
        have hmul := Nat.mul_le_mul_right (W + V₂) hq
        rw [mul_comm] at hmul; clear * - hdm hlt hmul hW4; omega
      have hakV : a1_q * V₂ + k_q * V₂ = (q - 4) * V₂ := by rw [← add_mul, Nat.add_sub_of_le ha1q_le_q]
      have hq3V : (q - 4) * V₂ + V₂ = (q - 3) * V₂ := by rw [← add_one_mul]; congr 1; clear * - hq5; omega
      have hmul : a1_q * (W + V₂) = a1_q * W + a1_q * V₂ := by rw [mul_add]
      have hv_ge1 : 1 ≤ (W - 1) + 2 + a1_q * W - (V₂ - 2) - 1 - k_q * V₂ := by
        clear * - h1 hakV hq3V hmul hW4; omega
      have ha2W : (a1_q + 2) * W = a1_q * W + 2 * W := by ring
      have hk1V : (k_q + 1) * V₂ = k_q * V₂ + V₂ := by ring
      clear * - hneq hv_ge1 ha2W hk1V hW4; omega
    have hq6 : 6 ≤ q := by
      by_contra hlt; have hq5e : q = 5 := by clear * - hq5 hlt; omega
      have ha1_le1 : a1_q ≤ 1 := by clear * - ha1q_le_q hq5e; omega
      have hmul : (a1_q + 2) * W ≤ 3 * W := Nat.mul_le_mul_right W (by clear * - ha1_le1; omega)
      have hkV : V₂ ≤ (k_q + 1) * V₂ := Nat.le_mul_of_pos_left V₂ (Nat.succ_pos _)
      clear * - hq_eq_W hmul hkV hV1_lo hW4; omega
    set a1_p := max (p - 4 - n) (((p - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂))
    have ha1p_lt : a1_p < mB - 1 := by
      have h1 : p - 4 - n < mB - 1 := by clear * - hcard hq6 hmB6; omega
      have h2 : ((p - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂) < mB - 1 := by
        have hnum_lt : (p - 3) * V₂ - (W + 1) + (W + V₂) - 1 < (mB - 1) * (W + V₂) := by
          have hp_le : p - 3 ≤ mB + n - 3 := by clear * - hcard hq6; omega
          have hpV : (p - 3) * V₂ ≤ (mB + n - 3) * V₂ := Nat.mul_le_mul_right V₂ hp_le
          have hnV : n * V₂ + 7 * W + 6 ≤ (mB + 2) * W := by
            rw [add_mul]; clear * - hbsum hcsum hV1_lo; omega
          have hRHS : (mB - 1) * (W + V₂) = 3 * (mB * W) + mB - 3 * W - 1 := by
            have : (mB - 1) * (3 * W + 1) + (3 * W + 1) = mB * (3 * W + 1) := by
              rw [← add_one_mul, Nat.sub_add_cancel hmB1]
            have h1' : W + V₂ = 3 * W + 1 := by clear * -; omega
            have h2' : mB * (3 * W + 1) = 3 * (mB * W) + mB := by ring
            rw [h1']; clear * - this h2' hmB6 hW4; omega
          have hmnV : (mB + n - 3) * V₂ + 3 * V₂ = 2 * (mB * W) + mB + n * V₂ := by
            rw [← add_mul, Nat.sub_add_cancel (by clear * - hmB6; omega), add_mul]; ring
          have hmb2 : (mB + 2) * W = mB * W + 2 * W := by ring
          clear * - hpV hnV hRHS hmnV hmb2 hW4 hmB6; omega
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm (W + V₂)]; exact hnum_lt)
      exact max_lt h1 h2
    have hnep : W - 2 ≠ V₁ - ((W - 1) + 2 + a1_p * W - (V₂ - 2) - 1 - (p - 4 - a1_p) * V₂) := by
      intro hp_eq
      set k_p := p - 4 - a1_p
      have ha1p_le_p : a1_p ≤ p - 4 := by
        have h1 : p - 4 - n ≤ p - 4 := Nat.sub_le _ _
        have h2 : ((p - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂) ≤ p - 4 := by
          have hle : (p - 3) * V₂ - (W + 1) + (W + V₂) - 1 < (p - 3) * (W + V₂) := by
            have hV : (p - 3) * V₂ + (p - 3) * W = (p - 3) * (W + V₂) := by ring
            have hW2 : 2 * W ≤ (p - 3) * W := Nat.mul_le_mul_right W (by clear * - hp7; omega)
            have hV2 : 2 * V₂ ≤ (p - 3) * V₂ := Nat.mul_le_mul_right V₂ (by clear * - hp7; omega)
            clear * - hV hW2 hV2 hW4; omega
          have := Nat.div_lt_of_lt_mul (by rw [mul_comm (W + V₂)]; exact hle); clear * - this hp7; omega
        exact max_le h1 h2
      have hp_eq_W : (a1_p + 2) * W = V₁ + (k_p + 1) * V₂ := by
        have h1 : (p - 3) * V₂ - (W + 1) ≤ a1_p * (W + V₂) := by
          have hq : ((p - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂) ≤ a1_p := le_max_right _ _
          have hdm := Nat.div_add_mod ((p - 3) * V₂ - (W + 1) + (W + V₂) - 1) (W + V₂)
          have hlt := Nat.mod_lt ((p - 3) * V₂ - (W + 1) + (W + V₂) - 1) (y := W + V₂) (by clear * - hW4; omega)
          have hmul := Nat.mul_le_mul_right (W + V₂) hq
          rw [mul_comm] at hmul; clear * - hdm hlt hmul hW4; omega
        have hakV : a1_p * V₂ + k_p * V₂ = (p - 4) * V₂ := by rw [← add_mul, Nat.add_sub_of_le ha1p_le_p]
        have hp3V : (p - 4) * V₂ + V₂ = (p - 3) * V₂ := by rw [← add_one_mul]; congr 1; clear * - hp7; omega
        have hmul : a1_p * (W + V₂) = a1_p * W + a1_p * V₂ := by rw [mul_add]
        have hv_ge1 : 1 ≤ (W - 1) + 2 + a1_p * W - (V₂ - 2) - 1 - k_p * V₂ := by
          clear * - h1 hakV hp3V hmul hW4; omega
        have ha2W : (a1_p + 2) * W = a1_p * W + 2 * W := by ring
        have hk1V : (k_p + 1) * V₂ = k_p * V₂ + V₂ := by ring
        clear * - hp_eq hv_ge1 ha2W hk1V hW4; omega
      have hcard_s : (a1_q + a1_p) + (k_q + k_p) = mB + n - 2 := by
        have h1 : a1_q + k_q = q - 4 := Nat.add_sub_of_le ha1q_le_q
        have h2 : a1_p + k_p = p - 4 := Nat.add_sub_of_le ha1p_le_p
        clear * - h1 h2 hcard hp7 hq5; omega
      have haddW : (a1_q + a1_p + 4) * W = 2 * V₁ + (k_q + k_p + 2) * V₂ := by
        have h1 : (a1_q + 2) * W + (a1_p + 2) * W = (a1_q + a1_p + 4) * W := by ring
        have h2 : (k_q + 1) * V₂ + (k_p + 1) * V₂ = (k_q + k_p + 2) * V₂ := by ring
        clear * - hq_eq_W hp_eq_W h1 h2; omega
      have hd_W : (mB + 2) * W = V₁ + (n + 2) * V₂ + 1 := by
        have : (n + 2) * V₂ = n * V₂ + V₂ + V₂ := by ring
        rw [add_mul]; clear * - this hbsum hcsum; omega
      have hkn : k_q + k_p < n := by
        by_contra hge
        have hle : a1_q + a1_p + 2 ≤ mB := by clear * - hcard_s hge hmB6; omega
        have hmul1 : (a1_q + a1_p + 4) * W ≤ (mB + 2) * W := Nat.mul_le_mul_right W (by clear * - hle; omega)
        have hmul2 : (n + 2) * V₂ ≤ (k_q + k_p + 2) * V₂ := Nat.mul_le_mul_right V₂ (by clear * - hge; omega)
        clear * - hmul1 hmul2 haddW hd_W hV1_lo hW4; omega
      set δ := n - (k_q + k_p)
      have hδ1 : 1 ≤ δ := by clear * - hkn; omega
      have hV1_eq : V₁ = δ * (W + V₂) + 1 := by
        have ha_eq : a1_q + a1_p + 4 = (mB + 2) + δ := by clear * - hcard_s hkn hmB6; omega
        have hk_eq : (k_q + k_p + 2) + δ = n + 2 := by clear * - hkn; omega
        rw [ha_eq, add_mul] at haddW
        have hmul2 : (k_q + k_p + 2) * V₂ + δ * V₂ = (n + 2) * V₂ := by rw [← add_mul, hk_eq]
        have hmul3 : δ * (W + V₂) = δ * W + δ * V₂ := by rw [mul_add]
        clear * - haddW hd_W hmul2 hmul3; omega
      have hδ2 : 2 ≤ δ := by
        by_contra hlt; have hδ1e : δ = 1 := by clear * - hδ1 hlt; omega
        rw [hδ1e, one_mul] at hV1_eq; clear * - hV1_eq hV1_lo; omega
      have hkq_lt : k_q < n := by clear * - hkn; omega
      have ha1q_pos : 1 ≤ a1_q := by
        by_contra h0; have : a1_q = 0 := by clear * - h0; omega
        rw [this] at hq_eq_W; clear * - hq_eq_W hV1_lo; omega
      have ha1q_ceil : a1_q = ((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂) := by
        rcases max_choice (q - 4 - n) (((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) / (W + V₂)) with h | h
        · exfalso; dsimp only [k_q] at hkq_lt; clear * - h hkq_lt ha1q_le_q ha1q_pos; omega
        · exact h
      have hv_le : V₁ - (W - 2) ≤ W + V₂ := by
        have hnum_pos : 1 ≤ (q - 3) * V₂ - (W + 1) := by
          have : 3 * V₂ ≤ (q - 3) * V₂ := Nat.mul_le_mul_right V₂ (by clear * - hq6; omega)
          clear * - this hW4; omega
        have hlt : a1_q * (W + V₂) < (q - 3) * V₂ - (W + 1) + (W + V₂) := by
          have hdm := Nat.div_add_mod ((q - 3) * V₂ - (W + 1) + (W + V₂) - 1) (W + V₂)
          rw [← ha1q_ceil, mul_comm] at hdm; clear * - hdm hnum_pos hW4; omega
        have hakV : a1_q * V₂ + k_q * V₂ = (q - 4) * V₂ := by rw [← add_mul, Nat.add_sub_of_le ha1q_le_q]
        have hq3V : (q - 4) * V₂ + V₂ = (q - 3) * V₂ := by rw [← add_one_mul]; congr 1; clear * - hq5; omega
        have hmul : a1_q * (W + V₂) = a1_q * W + a1_q * V₂ := by rw [mul_add]
        have ha2W : (a1_q + 2) * W = a1_q * W + 2 * W := by ring
        have hk1V : (k_q + 1) * V₂ = k_q * V₂ + V₂ := by ring
        clear * - hlt hakV hq3V hmul hq_eq_W ha2W hk1V hnum_pos hW4; omega
      have h2d : 2 * (W + V₂) ≤ δ * (W + V₂) := Nat.mul_le_mul_right _ hδ2
      clear * - hV1_eq h2d hv_le hW4; omega
    exact h3_3B_sB0_B1_6d_B_try (f₁ := p) (f₂ := q) (sA := sA) (by clear * - hp7; omega) hq5 hW4 hV1_lo hmB1
      hd_eq hcard hbsum hcsum ha1p_lt hnep

private lemma h3_3B_sB0_B1_6d {d p q sA W V₁ mB : ℕ} {Lmid : List ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA2 : 2 ≤ sA)
    (hW4 : 4 ≤ W) (hV1_lo : 2 * W + 2 ≤ V₁) (hmB1 : 1 ≤ mB)
    (hm2 : ∀ y ∈ Lmid, 2 * W + 1 ≤ y ∧ y ≤ 2 * W + 1)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + (Lmid.length + 1) + 1 = p + q - 4)
    (hbsum : mB * W + 2 * W = d)
    (hcsum : Lmid.sum + (2 * W + 1) + 1 + V₁ + (2 * W + 1) = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate 0 1) ∧
      fullCycleType z = V₁ ::ₘ (2 * W + 1) ::ₘ (((2 * W + 1) :: Lmid : Multiset ℕ) + Multiset.replicate 1 1) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLmid_rep : Lmid = List.replicate Lmid.length (2 * W + 1) := by
    refine List.ext_getElem (by simp) (fun i hi _ => ?_)
    simp only [List.getElem_replicate]
    have := hm2 _ (List.getElem_mem hi); clear * - this; omega
  set n := Lmid.length
  have hS_eq : Lmid.sum = n * (2 * W + 1) := by conv_lhs => rw [hLmid_rep]; simp [n]
  rw [hS_eq] at hcsum
  rw [hLmid_rep]
  by_cases hcase : q = 4 ∨ V₁ ≤ 3 * W + 2
  · exact h3_3B_sB0_B1_6d_A hq4 hqp hp7 hsA2 hW4 hV1_lo hcase hmB1 hd_eq hcard hbsum hcsum
  · exact h3_3B_sB0_B1_6d_B (by clear * - hq4 hcase; omega) hqp hp7 hsA2 hW4 (by clear * - hcase; omega)
      hmB1 hd_eq hcard hbsum hcsum

-- ============================================================================
-- Master Branch B1 Dispatcher: sB = 0, 4 <= W, sC = 1, sA >= 2
-- ============================================================================

private lemma h3_3B_H3_main : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro d _hd a b c
  dsimp only
  intro hall hr2 hcards _h1s h2s _ho2 _hbt h2not h3in hc3 hnot3 hnot6 hc1b hnot_c1c h1notb
  have ha := hall a (by simp)
  have hb := hall b (by simp)
  have hc := hall c (by simp)
  obtain ⟨p, q, sA, hq4, hqp, hp7, ha_eq, hd_eq, ha_c1⟩ :=
    h3_decomp_a ha.1 hr2 h2not h3in hc3 hnot6
  obtain ⟨W, V₁, V₂, mB, sB, sC, Lc0, _hW3, _hV23, hV21, _hWV7, hmB1, hb_eq, hc_eq,
      hb_c1, hc_c1, hsc0, hc0_ge2, hc0_le2, hc0_len, hnot_c1_c', hb_card, hc_card, hbsum, hcsum⟩ :=
    decomp_one_const1 hb.1 hc.1 hb.2.1 hb.2.2 hc.2.1 hc.2.2 hnot3 hc1b hnot_c1c
  have hsB0 : sB = 0 := by rw [← hb_c1]; exact Multiset.count_eq_zero.mpr h1notb
  subst hsB0
  have ha_card : a.card = sA + 3 := by
    rw [ha_eq]; simp [Multiset.card_cons, Multiset.card_replicate]
  have hcard : mB + Lc0.length + sC = p + q - 4 := by
    clear * - hcards ha_card hb_card hc_card hd_eq; omega
  have hs2 : 2 ≤ sA ∨ 2 ≤ sC := by
    rcases h2s with h | h | h
    · left; rw [← ha_c1]; exact h
    · exfalso; rw [hb_c1] at h; clear * - h; omega
    · right; rw [← hc_c1]; exact h
  obtain ⟨y₀, Lmid, hLc0_eq, hy₀2, hy₀_lt, hsm, hm2⟩ :=
    h3_3B_head_lt_V1 hV21 hsc0 hc0_ge2 hc0_le2 hc0_len hnot_c1_c'
  have hy₀_le : y₀ ≤ V₂ := hc0_le2 y₀ (hLc0_eq ▸ List.mem_cons_self ..)
  subst hLc0_eq
  simp only [List.length_cons, List.sum_cons] at hcard hcsum
  intro hb4 hc1_eq hy_ge
  have hW4 : 4 ≤ W := by
    rcases hb4 with ⟨x, hx_mem, hx4⟩
    rw [hb_eq, Multiset.replicate_zero, add_zero] at hx_mem
    rcases Multiset.mem_cons.mp hx_mem with rfl | h1
    · exact hx4
    · rcases Multiset.mem_cons.mp h1 with rfl | h2
      · exact hx4
      · rw [Multiset.eq_of_mem_replicate h2] at hx4; exact hx4
  have hsC1e : sC = 1 := by rw [← hc_c1]; exact hc1_eq
  subst hsC1e
  have hsA2 : 2 ≤ sA := by rcases hs2 with h | h; exact h; clear * - h; omega
  have hy0_geW : W ≤ y₀ := by
    have hy0_mem : y₀ ∈ c := by
      rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_cons_self ..)))))
    have hW_mem : W ∈ b := by rw [hb_eq]; exact Multiset.mem_cons_self ..
    rcases hy_ge y₀ hy0_mem with h1 | hallx
    · clear * - h1 hy₀2; omega
    · rcases hallx W hW_mem with h1 | hle
      · clear * - h1 hW4; omega
      · exact hle
  rw [ha_eq, hb_eq, hc_eq]
  have hcard' : mB + (Lmid.length + 1) + 1 = p + q - 4 := by clear * - hcard; omega
  have hbsum' : mB * W + 2 * W = d := by clear * - hbsum; omega
  have hcsum' : Lmid.sum + y₀ + 1 + V₁ + V₂ = d := by clear * - hcsum; omega
  by_cases hV2_hi : 2 * W + 2 ≤ V₂
  · exact h3_3B_sB0_B1_3 hq4 hqp hp7 hsA2 hW4 hV2_hi hV21 hy0_geW hy₀_le hmB1 hsm hm2 hd_eq hcard' hbsum' hcsum'
  have hV2_le : V₂ ≤ 2 * W + 1 := by clear * - hV2_hi; omega
  by_cases hyW_eq : y₀ = W
  · subst hyW_eq
    exact h3_3B_sB0_B1_4 hq4 hqp hp7 hsA2 hW4 hy₀_le hV2_le hV21 hy₀_lt hmB1 hsm hm2 hd_eq hcard' hbsum' hcsum'
  by_cases hy_mid : y₀ < 2 * W - 1
  · exact h3_3B_sB0_B1_5 hq4 hqp hp7 hsA2 hW4 (by clear * - hy0_geW hyW_eq; omega) hy_mid hy₀_le hV2_le hV21 hy₀_lt hmB1
      hsm hm2 hd_eq hcard' hbsum' hcsum'
  by_cases hV2_2W : V₂ = 2 * W
  · subst hV2_2W
    have hsc : (y₀ :: Lmid).Pairwise (· ≤ ·) := List.pairwise_cons.mpr ⟨fun y hy => (hm2 y hy).1, hsm⟩
    have hbnd : ∀ y ∈ (y₀ :: Lmid), 2 * W - 1 ≤ y ∧ y ≤ 2 * W + 1 ∧ y ≤ V₁ := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hm
      · clear * - hy_mid hy₀_le hV21; omega
      · have := hm2 y hm; clear * - this hy_mid hV21; omega
    exact h3_3B_sB0_B1_6bc hq4 hqp hp7 hsA2 hW4 hV21 hmB1 (by simp) hsc hbnd hd_eq
      (by simp only [List.length_cons]; exact hcard') hbsum' (by simp only [List.sum_cons]; clear * - hcsum'; omega)
  by_cases hy_2Wm1 : y₀ = 2 * W - 1
  · subst hy_2Wm1
    have hcase : V₂ = 2 * W - 1 ∨ V₂ = 2 * W + 1 := by clear * - hy₀_le hV2_le hV2_2W; omega
    exact h3_3B_sB0_B1_6a hq4 hqp hp7 hsA2 hW4 hcase hV21 hmB1 hsm hm2 hd_eq hcard' hbsum' hcsum'
  by_cases hy_2W : y₀ = 2 * W
  · subst hy_2W
    have hV2_2Wp1 : V₂ = 2 * W + 1 := by clear * - hy₀_le hV2_le hV2_2W; omega
    subst hV2_2Wp1
    set Lc := Lmid ++ [2 * W + 1]
    have hsc : Lc.Pairwise (· ≤ ·) := List.pairwise_append.mpr
      ⟨hsm, List.pairwise_singleton _ _, fun a ha b hb => by
        rcases List.mem_singleton.mp hb with rfl; exact (hm2 a ha).2⟩
    have hbnd : ∀ y ∈ Lc, 2 * W - 1 ≤ y ∧ y ≤ 2 * W + 1 ∧ y ≤ V₁ := fun y hy => by
      rcases List.mem_append.mp hy with hm | hs
      · have := hm2 y hm; clear * - this hV21 hW4; omega
      · rcases List.mem_singleton.mp hs with rfl; clear * - hV21 hW4; omega
    rcases h3_3B_sB0_B1_6bc (Lc := Lc) hq4 hqp hp7 hsA2 hW4 (by clear * - hV21; omega) hmB1
      (by simp [Lc]) hsc hbnd hd_eq (by simp [Lc]; exact hcard') hbsum'
      (by simp only [Lc, List.sum_append, List.sum_singleton]; clear * - hcsum'; omega) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, hfy, ?_, hxyz, htr⟩
    rw [hfz]; congr 1
    have hLc_m : (Lc : Multiset ℕ) = (Lmid : Multiset ℕ) + {2 * W + 1} := by
      dsimp only [Lc]; rw [← Multiset.coe_add]; rfl
    rw [hLc_m, multiset_coe_cons_eq, Multiset.replicate_one]
    simp only [← Multiset.singleton_add]; ac_rfl
  · have hy_2Wp1 : y₀ = 2 * W + 1 := by clear * - hy_mid hy_2Wm1 hy_2W hy₀_le hV2_le; omega
    have hV2_2Wp1 : V₂ = 2 * W + 1 := by clear * - hy_2Wp1 hy₀_le hV2_le; omega
    subst hy_2Wp1; subst hV2_2Wp1
    exact h3_3B_sB0_B1_6d hq4 hqp hp7 hsA2 hW4 (by clear * - hy₀_lt; omega) hmB1 hm2 hd_eq hcard' hbsum' hcsum'

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3.h3_3B_H3_main
