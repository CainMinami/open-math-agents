import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Proof of R1.H2.R1.H2 (unique-3 on b, c1 = 1)
-- Credit: @pokemonlover1234
--
-- Proves the unique-3 Stratum 3 case with exactly one 1-cycle on c.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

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

private lemma facesState_add_loop2_many {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (lp : Fin nb → Fin r → ℕ)
    (hlp : ∀ i t, 0 < lp i t → wTouch i t) :
    HasFacesState r (d + 2 * (∑ i, ∑ t, lp i t)) (s + (∑ i, ∑ t, lp i t)) nb nc
      (fun t => F t + ∑ i, lp i t)
      (fun i => bw i + 2 * ∑ t, lp i t) bc
      wTouch cTouch adj b_ext (Multiset.replicate (∑ i, ∑ t, lp i t) 2 + c_ext) := by
  suffices hgen : ∀ (n : ℕ) (lp : Fin nb → Fin r → ℕ),
      (∑ i, ∑ t, lp i t) = n → (∀ i t, 0 < lp i t → wTouch i t) →
      HasFacesState r (d + 2 * n) (s + n) nb nc
        (fun t => F t + ∑ i, lp i t)
        (fun i => bw i + 2 * ∑ t, lp i t) bc
        wTouch cTouch adj b_ext (Multiset.replicate n 2 + c_ext) by
    exact hgen (∑ i, ∑ t, lp i t) lp rfl hlp
  intro n
  induction n with
  | zero =>
    intro lp hsum _
    have h0 : ∀ i t, lp i t = 0 := fun i t => by
      have hi := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff.mp hi) t (Finset.mem_univ t)
    exact facesState_congr (d := d) (F := F) (bw := bw) (bc := bc) (by omega)
      (by funext t; simp [h0]) (by funext i; simp [h0]) rfl
      (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha)
      (by simpa using h)
  | succ n ih =>
    intro lp hsum hlp'
    have hne : ∃ i : Fin nb, 0 < ∑ t, lp i t := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, ∑ t, lp i t = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
      omega
    rcases hne with ⟨i₀, hi₀⟩
    have hne_t : ∃ t : Fin r, 0 < lp i₀ t := by
      by_contra hall; push Not at hall
      have h0 : ∑ t, lp i₀ t = 0 := Finset.sum_eq_zero (fun t _ => Nat.eq_zero_of_le_zero (hall t))
      omega
    rcases hne_t with ⟨t₀, ht₀⟩
    let lp' : Fin nb → Fin r → ℕ := fun i t => if i = i₀ ∧ t = t₀ then lp i t - 1 else lp i t
    have hlp'_le : ∀ i t, lp' i t ≤ lp i t := fun i t => by dsimp only [lp']; split_ifs <;> omega
    have hsum_row : ∀ i, (∑ t, lp' i t) + (if i = i₀ then 1 else 0) = ∑ t, lp i t := fun i => by
      by_cases hi : i = i₀
      · subst hi
        have hsplit := Finset.add_sum_erase Finset.univ (fun t => lp' i t) (Finset.mem_univ t₀)
        have hsplit2 := Finset.add_sum_erase Finset.univ (fun t => lp i t) (Finset.mem_univ t₀)
        have her : ∑ t ∈ Finset.univ.erase t₀, lp' i t = ∑ t ∈ Finset.univ.erase t₀, lp i t :=
          Finset.sum_congr rfl (fun t ht => by simp [lp', (Finset.mem_erase.mp ht).1])
        have hval : lp' i t₀ = lp i t₀ - 1 := by simp [lp']
        simp only [↓reduceIte]; omega
      · simp only [hi, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun t _ => by simp [lp', hi])
    have hsum_col : ∀ t, (∑ i, lp' i t) + (if t = t₀ then 1 else 0) = ∑ i, lp i t := fun t => by
      by_cases ht : t = t₀
      · subst ht
        have hsplit := Finset.add_sum_erase Finset.univ (fun i => lp' i t) (Finset.mem_univ i₀)
        have hsplit2 := Finset.add_sum_erase Finset.univ (fun i => lp i t) (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, lp' i t = ∑ i ∈ Finset.univ.erase i₀, lp i t :=
          Finset.sum_congr rfl (fun i hi => by simp [lp', (Finset.mem_erase.mp hi).1])
        have hval : lp' i₀ t = lp i₀ t - 1 := by simp [lp']
        simp only [↓reduceIte]; omega
      · simp only [ht, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun i _ => by simp [lp', ht])
    have hsum' : ∑ i, ∑ t, lp' i t = n := by
      have htot : (∑ i, ∑ t, lp' i t) + 1 = ∑ i, ∑ t, lp i t := by
        have h1 : ∑ i : Fin nb, ((∑ t, lp' i t) + (if i = i₀ then 1 else 0)) = ∑ i, ∑ t, lp i t :=
          Finset.sum_congr rfl (fun i _ => hsum_row i)
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀ (fun _ => 1), if_pos (Finset.mem_univ i₀)] at h1
        exact h1
      omega
    have hprev := ih lp' hsum' (fun i t hpos => hlp' i t (lt_of_lt_of_le hpos (hlp'_le i t)))
    have hstep := facesState_add_loop2 hprev i₀ t₀ (hlp' i₀ t₀ ht₀)
    have hrep : ({2} : Multiset ℕ) + (Multiset.replicate n 2 + c_ext) =
        Multiset.replicate (n + 1) 2 + c_ext := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [hrep] at hstep
    exact facesState_congr (by omega)
      (by funext t; have hc := hsum_col t; by_cases ht : t = t₀
          · subst ht; simp only [↓reduceIte] at hc; simp only [Function.update_self]; omega
          · simp only [ht, ↓reduceIte, add_zero] at hc; simp only [Function.update_of_ne ht]; omega)
      (by funext i; have hr := hsum_row i; by_cases hi : i = i₀
          · subst hi; simp only [↓reduceIte] at hr; simp only [Function.update_self]; omega
          · simp only [hi, ↓reduceIte, add_zero] at hr; simp only [Function.update_of_ne hi]; omega)
      rfl (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) hstep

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

private lemma list_lift_partition2_map {α β : Type*} (f : α → β) :
    ∀ (L1 : List β) (P : List α) {L2 : List β},
      (L1 : Multiset β) + (L2 : Multiset β) = (P.map f : Multiset β) →
      ∃ P1 P2 : List α,
        P1.map f = L1 ∧ P2.map f = L2 ∧
        (P1 : Multiset α) + (P2 : Multiset α) = (P : Multiset α) := by
  intro L1
  induction L1 with
  | nil =>
    intro P L2 h
    simp only [Multiset.coe_nil, zero_add] at h
    have hperm : L2.Perm (P.map f) := Multiset.coe_eq_coe.mp h
    have hex : ∀ (M : List β) (Q : List α), M.Perm (Q.map f) →
        ∃ Q' : List α, Q'.map f = M ∧ Q'.Perm Q := by
      intro M
      induction M with
      | nil =>
        intro Q hq
        have hnil : Q.map f = [] :=
          List.eq_nil_of_length_eq_zero (by simpa using hq.length_eq.symm)
        have hQ : Q = [] := List.map_eq_nil_iff.mp hnil
        subst hQ; exact ⟨[], rfl, List.Perm.refl _⟩
      | cons b bs ihM =>
        intro Q hq
        have hb : b ∈ Q.map f := hq.subset (by simp)
        rcases List.mem_map.mp hb with ⟨a, haQ, hfa⟩
        rcases List.append_of_mem haQ with ⟨Q1, Q2, rfl⟩
        have hq' : (b :: bs).Perm (b :: (Q1 ++ Q2).map f) := by
          have h1 : ((Q1 ++ a :: Q2).map f).Perm (f a :: (Q1 ++ Q2).map f) := by
            simp only [List.map_append, List.map_cons]
            exact List.perm_middle
          rw [hfa] at h1
          exact hq.trans h1
        have hbs : bs.Perm ((Q1 ++ Q2).map f) := (List.perm_cons b).mp hq'
        rcases ihM (Q1 ++ Q2) hbs with ⟨Q', hQ'm, hQ'p⟩
        refine ⟨a :: Q', by simp [hfa, hQ'm], ?_⟩
        exact (hQ'p.cons a).trans List.perm_middle.symm
    rcases hex L2 P hperm with ⟨P2, hP2m, hP2p⟩
    exact ⟨[], P2, rfl, hP2m, by simpa using Multiset.coe_eq_coe.mpr hP2p⟩
  | cons b bs ih =>
    intro P L2 h
    have hb : b ∈ P.map f := by
      have hmem : b ∈ (P.map f : Multiset β) := by
        rw [← h]; exact Multiset.mem_add.mpr (Or.inl (by simp))
      exact Multiset.mem_coe.mp hmem
    rcases List.mem_map.mp hb with ⟨a, haP, hfa⟩
    rcases List.append_of_mem haP with ⟨Q1, Q2, rfl⟩
    have hrem : (bs : Multiset β) + (L2 : Multiset β) = ((Q1 ++ Q2).map f : Multiset β) := by
      have h1 : ((Q1 ++ a :: Q2).map f : Multiset β) =
          b ::ₘ ((Q1 ++ Q2).map f : Multiset β) := by
        have hp : ((Q1 ++ a :: Q2).map f).Perm (f a :: (Q1 ++ Q2).map f) := by
          simp only [List.map_append, List.map_cons]; exact List.perm_middle
        have hc := Multiset.coe_eq_coe.mpr hp
        simpa [hfa, ← Multiset.cons_coe] using hc
      rw [h1] at h
      have h2 : b ::ₘ ((bs : Multiset β) + (L2 : Multiset β)) =
          b ::ₘ ((Q1 ++ Q2).map f : Multiset β) := by
        simpa [← Multiset.cons_coe, Multiset.cons_add] using h
      simpa using h2
    rcases ih (Q1 ++ Q2) hrem with ⟨P1, P2, hP1m, hP2m, hP12⟩
    refine ⟨a :: P1, P2, by simp [hfa, hP1m], hP2m, ?_⟩
    have hp : (Q1 ++ a :: Q2).Perm (a :: (Q1 ++ Q2)) := List.perm_middle
    have hc : ((Q1 ++ a :: Q2 : List α) : Multiset α) = a ::ₘ ((Q1 ++ Q2 : List α) : Multiset α) := by
      simpa [← Multiset.cons_coe] using Multiset.coe_eq_coe.mpr hp
    rw [hc, ← hP12]
    simp only [← Multiset.cons_coe, Multiset.cons_add]

private lemma list_lift_partition3_map {α β : Type*} (f : α → β)
    (P : List α) {L1 L2 L3 : List β}
    (h : (L1 : Multiset β) + (L2 : Multiset β) + (L3 : Multiset β) = (P.map f : Multiset β)) :
    ∃ P1 P2 P3 : List α,
      P1.map f = L1 ∧ P2.map f = L2 ∧ P3.map f = L3 ∧
      (P1 : Multiset α) + (P2 : Multiset α) + (P3 : Multiset α) = (P : Multiset α) := by
  have h12 : (L1 : Multiset β) + ((L2 ++ L3 : List β) : Multiset β) = (P.map f : Multiset β) := by
    simpa [Multiset.coe_add, add_assoc] using h
  rcases list_lift_partition2_map f L1 P h12 with ⟨P1, P23, hP1m, hP23m, hP1_23⟩
  have h23 : (L2 : Multiset β) + (L3 : Multiset β) = (P23.map f : Multiset β) := by
    rw [hP23m]; simp [Multiset.coe_add]
  rcases list_lift_partition2_map f L2 P23 h23 with ⟨P2, P3, hP2m, hP3m, hP2_3⟩
  refine ⟨P1, P2, P3, hP1m, hP2m, hP3m, ?_⟩
  rw [add_assoc, hP2_3, hP1_23]

private lemma facesState_add_loop2_C_iter (k : ℕ) {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + 2 * k) (s + k) nb nc
      (Function.update F t₀ (F t₀ + k))
      bw (Function.update bc j₀ (bc j₀ + 2 * k))
      wTouch cTouch adj (Multiset.replicate k 2 + b_ext) c_ext := by
  have hs := facesState_add_loop2_iter k (facesState_symm_bc h) j₀ t₀ hjt
  exact facesState_symm_bc hs

private lemma facesState_promote_C_step {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) (lp : ℕ) :
    HasFacesState r (d + 2 + 2 * lp) (s + lp) nb (nc + 1)
      (Function.update F t₀ (F t₀ + (2 + lp)))
      bw (Fin.snoc (Function.update bc j₀ (bc j₀ + 1)) (1 + 2 * lp))
      wTouch (Fin.snoc cTouch (fun t => t = t₀))
      (fun i j => j.lastCases False (fun j0 => adj i j0))
      (Multiset.replicate (lp + 1) 2 + b_ext) c_ext := by
  have h1 := facesState_add_white_leaf h j₀ t₀ hjt
  have h2 := facesState_add_black_leaf h1 (Fin.last nb) t₀ (by simp)
  have h3 := facesState_add_loop2_C_iter lp h2 (Fin.last nc) t₀ (by simp)
  have h4 := facesState_trim (nb₀ := nb) (nc₀ := nc + 1) (Nat.le_succ nb) le_rfl h3
  have hbw_eq : (fun i : Fin nb =>
      Function.update (Fin.snoc (α := fun _ => ℕ) bw 1) (Fin.last nb)
        (Fin.snoc (α := fun _ => ℕ) bw 1 (Fin.last nb) + 1)
        (Fin.castLE (Nat.le_succ nb) i)) = bw := by
    funext i
    have hcast : Fin.castLE (Nat.le_succ nb) i = i.castSucc := rfl
    rw [hcast, Function.update_of_ne (Fin.castSucc_ne_last i)]
    simp [Fin.snoc_castSucc]
  have hbc_eq : (fun j : Fin (nc + 1) =>
      Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) 1)
        (Fin.last nc)
        (Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) 1 (Fin.last nc) + 2 * lp)
        (Fin.castLE le_rfl j)) =
      Fin.snoc (Function.update bc j₀ (bc j₀ + 1)) (1 + 2 * lp) := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro j0
      simp only [Fin.castLE_rfl, id_eq, Function.update_of_ne (Fin.castSucc_ne_last j0), Fin.snoc_castSucc]
  have hF_eq : Function.update
      (Function.update (Function.update F t₀ (F t₀ + 1)) t₀
        (Function.update F t₀ (F t₀ + 1) t₀ + 1)) t₀
      (Function.update (Function.update F t₀ (F t₀ + 1)) t₀
        (Function.update F t₀ (F t₀ + 1) t₀ + 1) t₀ + lp) =
      Function.update F t₀ (F t₀ + (2 + lp)) := by
    funext t
    by_cases ht : t = t₀
    · subst ht; simp; omega
    · simp [Function.update_of_ne ht]
  have htail_b : (List.ofFn (fun i : Fin (nb + 1 - nb) =>
      Function.update (Fin.snoc (α := fun _ => ℕ) bw 1) (Fin.last nb)
        (Fin.snoc (α := fun _ => ℕ) bw 1 (Fin.last nb) + 1)
        ⟨nb + i.val, by omega⟩) : Multiset ℕ) + (Multiset.replicate lp 2 + b_ext) =
      Multiset.replicate (lp + 1) 2 + b_ext := by
    have hlen : (List.ofFn (fun i : Fin (nb + 1 - nb) =>
        Function.update (Fin.snoc (α := fun _ => ℕ) bw 1) (Fin.last nb)
          (Fin.snoc (α := fun _ => ℕ) bw 1 (Fin.last nb) + 1)
          ⟨nb + i.val, by omega⟩) : Multiset ℕ) = {2} := by
      have hfn : List.ofFn (fun i : Fin (nb + 1 - nb) =>
          Function.update (Fin.snoc (α := fun _ => ℕ) bw 1) (Fin.last nb)
            (Fin.snoc (α := fun _ => ℕ) bw 1 (Fin.last nb) + 1)
            ⟨nb + i.val, by omega⟩) = [2] := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          have hk0 : k = 0 := by simp at hk2; omega
          subst hk0; simp
          have hlast : (⟨nb, by omega⟩ : Fin (nb + 1)) = Fin.last nb := by ext; simp
          rw [hlast]; simp
      rw [hfn]; rfl
    rw [hlen]
    have hrep : ({2} : Multiset ℕ) + Multiset.replicate lp 2 = Multiset.replicate (lp + 1) 2 := by
      rw [Multiset.singleton_add, Multiset.replicate_succ]
    calc ({2} : Multiset ℕ) + (Multiset.replicate lp 2 + b_ext)
        = ({2} + Multiset.replicate lp 2) + b_ext := by abel
      _ = Multiset.replicate (lp + 1) 2 + b_ext := by rw [hrep]
  have htail_c : (List.ofFn (fun j : Fin (nc + 1 - (nc + 1)) =>
      Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) 1)
        (Fin.last nc)
        (Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) 1 (Fin.last nc) + 2 * lp)
        ⟨nc + 1 + j.val, by omega⟩) : Multiset ℕ) + c_ext = c_ext := by
    have hnil : List.ofFn (fun j : Fin (nc + 1 - (nc + 1)) =>
        Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) 1)
          (Fin.last nc)
          (Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) 1 (Fin.last nc) + 2 * lp)
          ⟨nc + 1 + j.val, by omega⟩) = [] := by
      apply List.eq_nil_of_length_eq_zero; simp
    rw [hnil]; simp
  rw [htail_b, htail_c] at h4
  refine facesState_congr (by omega : d + 1 + 1 + 2 * lp = d + 2 + 2 * lp) hF_eq hbw_eq hbc_eq
    ?_ ?_ ?_ h4
  · intro i t hit
    have hcast : Fin.castLE (Nat.le_succ nb) i = i.castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]; exact hit
  · intro j t hjt'; simpa using hjt'
  · intro i j hij
    refine Fin.lastCases ?_ ?_ j hij
    · intro hfalse; simp at hfalse
    · intro j0 h0
      have hcast : Fin.castLE (Nat.le_succ nb) i = i.castSucc := rfl
      rw [hcast]; simpa using h0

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

private lemma facesState_add_b2_c1 {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + 2) s nb nc
      (Function.update F t₀ (F t₀ + 2))
      bw (Function.update bc j₀ (bc j₀ + 1))
      wTouch cTouch adj ({2} + b_ext) ({1} + c_ext) := by
  have h1 := facesState_promote_C_step h j₀ t₀ hjt 0
  have h2 := facesState_trim (nb₀ := nb) (nc₀ := nc) le_rfl (Nat.le_succ nc) h1
  have hbc_eq : (fun j : Fin nc =>
      Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) (1 + 2 * 0)
        (Fin.castLE (Nat.le_succ nc) j)) =
      Function.update bc j₀ (bc j₀ + 1) := by
    funext j; exact Fin.snoc_castSucc _ _ j
  have htail_b : (List.ofFn (fun i : Fin (nb - nb) => bw ⟨nb + i.val, by omega⟩) : Multiset ℕ) +
      (Multiset.replicate (0 + 1) 2 + b_ext) = {2} + b_ext := by
    have hnil : List.ofFn (fun i : Fin (nb - nb) => bw ⟨nb + i.val, by omega⟩) = [] := by
      apply List.eq_nil_of_length_eq_zero; simp
    rw [hnil]; simp
  have htail_c : (List.ofFn (fun j : Fin (nc + 1 - nc) =>
      Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) (1 + 2 * 0)
        ⟨nc + j.val, by omega⟩) : Multiset ℕ) +
      c_ext = {1} + c_ext := by
    have hfn : List.ofFn (fun j : Fin (nc + 1 - nc) =>
        Fin.snoc (α := fun _ => ℕ) (Function.update bc j₀ (bc j₀ + 1)) (1 + 2 * 0)
          ⟨nc + j.val, by omega⟩) = [1] := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0; simp
        have hlast : (⟨nc, by omega⟩ : Fin (nc + 1)) = Fin.last nc := by ext; simp
        rw [hlast, Function.update_of_ne (Fin.castSucc_ne_last j₀).symm, Fin.snoc_last]
    rw [hfn]; rfl
  rw [htail_b, htail_c] at h2
  exact facesState_congr (by omega : d + 2 + 2 * 0 = d + 2)
    (by funext t; by_cases ht : t = t₀ <;> simp [ht]) rfl hbc_eq
    (fun _ _ h => h)
    (fun j t hj => by
      have hcast : Fin.castLE (Nat.le_succ nc) j = j.castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]; exact hj)
    (fun i j hij => by
      have hcast : Fin.castLE (Nat.le_succ nc) j = j.castSucc := rfl
      rw [hcast]; simpa using hij) h2

private lemma facesState_add_b1_many {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (b1 : Fin nc → Fin r → ℕ)
    (hb1 : ∀ j t, 0 < b1 j t → cTouch j t) :
    HasFacesState r (d + (∑ j, ∑ t, b1 j t)) s nb nc
      (fun t => F t + ∑ j, b1 j t)
      bw (fun j => bc j + ∑ t, b1 j t)
      wTouch cTouch adj (Multiset.replicate (∑ j, ∑ t, b1 j t) 1 + b_ext) c_ext := by
  suffices hstep : ∀ (N : ℕ) (m : Fin nc → Fin r → ℕ),
      (∑ j, ∑ t, m j t) = N → (∀ j t, 0 < m j t → cTouch j t) →
      HasFacesState r (d + N) s nb nc
        (fun t => F t + ∑ j, m j t) bw (fun j => bc j + ∑ t, m j t)
        wTouch cTouch adj (Multiset.replicate N 1 + b_ext) c_ext by
    exact hstep (∑ j, ∑ t, b1 j t) b1 rfl hb1
  intro N
  induction N with
  | zero =>
    intro m hm _
    have hm0 : ∀ j t, m j t = 0 := fun j t => by
      have h1 : ∑ t', m j t' = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hm.le)
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans h1.le)
    have h' : HasFacesState r d s nb nc F bw bc wTouch cTouch adj
        (Multiset.replicate 0 1 + b_ext) c_ext := by simpa using h
    exact facesState_congr (by omega) (by funext t; simp [hm0]) rfl (by funext j; simp [hm0])
      (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) h'
  | succ N ih =>
    intro m hm hmt
    have hex : ∃ j₀ t₀, 0 < m j₀ t₀ := by
      by_contra hno; push Not at hno
      have h0 : ∑ j, ∑ t, m j t = 0 :=
        Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun t _ => Nat.eq_zero_of_le_zero (hno j t)))
      omega
    rcases hex with ⟨j₀, t₀, hpos⟩
    let m' : Fin nc → Fin r → ℕ := fun j t => if j = j₀ ∧ t = t₀ then m j t - 1 else m j t
    have hm'_s : (∑ j, ∑ t, m' j t) = N := by
      have hrow : ∀ j, ∑ t, m' j t = (∑ t, m j t) - (if j = j₀ then 1 else 0) := fun j => by
        by_cases hj : j = j₀
        · subst j
          have hsum_t := Finset.add_sum_erase Finset.univ (fun t => m j₀ t) (Finset.mem_univ t₀)
          have hsum_t' := Finset.add_sum_erase Finset.univ (fun t => m' j₀ t) (Finset.mem_univ t₀)
          have heq : ∑ t ∈ Finset.univ.erase t₀, m' j₀ t = ∑ t ∈ Finset.univ.erase t₀, m j₀ t :=
            Finset.sum_congr rfl (fun t ht => by simp [m', (Finset.mem_erase.mp ht).1])
          have h0 : m' j₀ t₀ = m j₀ t₀ - 1 := by simp [m']
          simp only [↓reduceIte]; omega
        · simp [m', hj]
      have htot := Finset.add_sum_erase Finset.univ (fun j => ∑ t, m j t) (Finset.mem_univ j₀)
      have htot' := Finset.add_sum_erase Finset.univ (fun j => ∑ t, m' j t) (Finset.mem_univ j₀)
      have heq : ∑ j ∈ Finset.univ.erase j₀, ∑ t, m' j t = ∑ j ∈ Finset.univ.erase j₀, ∑ t, m j t :=
        Finset.sum_congr rfl (fun j hj => by rw [hrow j]; simp [(Finset.mem_erase.mp hj).1])
      have h0 : ∑ t, m' j₀ t = (∑ t, m j₀ t) - 1 := by rw [hrow j₀]; simp
      have hge1 : 1 ≤ ∑ t, m j₀ t :=
        le_trans hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t₀))
      omega
    have hm'_t : ∀ j t, 0 < m' j t → cTouch j t := fun j t hp =>
      hmt j t (by dsimp only [m'] at hp; split_ifs at hp <;> omega)
    have hprev := ih m' hm'_s hm'_t
    have hnext := facesState_add_b1 hprev j₀ t₀ (hmt j₀ t₀ hpos)
    have hF_eq : Function.update (fun t => F t + ∑ j, m' j t) t₀
        (F t₀ + (∑ j, m' j t₀) + 1) = fun t => F t + ∑ j, m j t := by
      funext t
      by_cases ht : t = t₀
      · subst t; simp
        have hs1 := Finset.add_sum_erase Finset.univ (fun j => m j t₀) (Finset.mem_univ j₀)
        have hs2 := Finset.add_sum_erase Finset.univ (fun j => m' j t₀) (Finset.mem_univ j₀)
        have heq : ∑ j ∈ Finset.univ.erase j₀, m' j t₀ = ∑ j ∈ Finset.univ.erase j₀, m j t₀ :=
          Finset.sum_congr rfl (fun j hj => by simp [m', (Finset.mem_erase.mp hj).1])
        have h0 : m' j₀ t₀ = m j₀ t₀ - 1 := by simp [m']
        omega
      · simp [Function.update_of_ne ht]
        exact Finset.sum_congr rfl (fun j _ => by simp [m', ht])
    have hbc_eq : Function.update (fun j => bc j + ∑ t, m' j t) j₀
        (bc j₀ + (∑ t, m' j₀ t) + 1) = fun j => bc j + ∑ t, m j t := by
      funext j
      by_cases hj : j = j₀
      · subst j; simp
        have hs1 := Finset.add_sum_erase Finset.univ (fun t => m j₀ t) (Finset.mem_univ t₀)
        have hs2 := Finset.add_sum_erase Finset.univ (fun t => m' j₀ t) (Finset.mem_univ t₀)
        have heq : ∑ t ∈ Finset.univ.erase t₀, m' j₀ t = ∑ t ∈ Finset.univ.erase t₀, m j₀ t :=
          Finset.sum_congr rfl (fun t ht => by simp [m', (Finset.mem_erase.mp ht).1])
        have h0 : m' j₀ t₀ = m j₀ t₀ - 1 := by simp [m']
        omega
      · simp [Function.update_of_ne hj]
        exact Finset.sum_congr rfl (fun t _ => by simp [m', hj])
    have hb_eq : ({1} : Multiset ℕ) + (Multiset.replicate N 1 + b_ext) =
        Multiset.replicate (N + 1) 1 + b_ext := by
      rw [← add_assoc, Multiset.singleton_add, Multiset.replicate_succ]
    rw [hb_eq] at hnext
    exact facesState_congr (by omega) hF_eq rfl hbc_eq (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ h => h) hnext

private lemma thetaWB_C_finish_w {d s l₁ l₂ l₃ M F0 F1 F2 U0 U1 U2 : ℕ}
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
    (loops rem : Fin M → ℕ)
    (htot : (∑ j : Fin M, (loops j + rem j)) = U0 + U1 + U2)
    (h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁),
      (loops j + rem j)) ≤ U0 + U1)
    (h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1),
      (loops j + rem j)) ≤ U1 + U2)
    (h3 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val),
      (loops j + rem j)) ≤ U2 + U0) :
    ∃ x y z : Perm (Fin (d + 2 * (∑ j, loops j) + (∑ j, rem j))),
      fullCycleType x =
        (F0 + U0) ::ₘ (F1 + U1) ::ₘ (F2 + U2) ::ₘ Multiset.replicate (s + ∑ j, loops j) 1 ∧
      fullCycleType y =
        (List.ofFn bw : Multiset ℕ) +
        Multiset.replicate (∑ j, loops j) 2 + Multiset.replicate (∑ j, rem j) 1 + b_ext ∧
      fullCycleType z =
        (List.ofFn (fun j => bc j + 2 * loops j + rem j) : Multiset ℕ) + c_ext ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases thetaWB_split_vec hl₁ hl₂ hl₃ hM (fun j => loops j + rem j) htot
    (by simpa [add_comm] using h3) h1 h2 with
    ⟨w0, w1, w2, hw_sum, hsw0, hsw1, hsw2, ht0, ht1, ht2⟩
  let lp0 : Fin M → ℕ := fun j => min (loops j) (w0 j)
  let lp1 : Fin M → ℕ := fun j => min (loops j - lp0 j) (w1 j)
  let lp2 : Fin M → ℕ := fun j => loops j - lp0 j - lp1 j
  let lp : Fin M → Fin 3 → ℕ := fun j t =>
    if t = 0 then lp0 j else if t = 1 then lp1 j else lp2 j
  let b1 : Fin M → Fin 3 → ℕ := fun j t =>
    (if t = 0 then w0 j else if t = 1 then w1 j else w2 j) - lp j t
  have hle_w : ∀ j t, lp j t ≤ (if t = 0 then w0 j else if t = 1 then w1 j else w2 j) := fun j t => by
    have hws := hw_sum j
    fin_cases t <;> simp [lp, lp0, lp1, lp2]; omega
  have hlp_row : ∀ j, ∑ t : Fin 3, lp j t = loops j := fun j => by
    rw [Fin.sum_univ_three]; simp [lp, lp0, lp1, lp2]
  have hb1_row : ∀ j, ∑ t : Fin 3, b1 j t = rem j := fun j => by
    have hws := hw_sum j; have h0 := hle_w j 0; have h1' := hle_w j 1; have h2' := hle_w j 2
    have hlr := hlp_row j
    rw [Fin.sum_univ_three] at hlr ⊢
    simp only [b1] at *; simp at h0 h1' h2' hlr ⊢; omega
  have hlp_tot : (∑ j, ∑ t, lp j t) = ∑ j, loops j := Finset.sum_congr rfl (fun j _ => hlp_row j)
  have hb1_tot : (∑ j, ∑ t, b1 j t) = ∑ j, rem j := Finset.sum_congr rfl (fun j _ => hb1_row j)
  have hcol : ∀ t : Fin 3, (∑ j, lp j t) + (∑ j, b1 j t) =
      if t = 0 then U0 else if t = 1 then U1 else U2 := fun t => by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ j, lp j t + b1 j t = if t = 0 then w0 j else if t = 1 then w1 j else w2 j := fun j => by
      have := hle_w j t; dsimp only [b1]; omega
    simp_rw [hpt]
    fin_cases t <;> simp [hsw0, hsw1, hsw2]
  have htouch : ∀ (f : Fin M → Fin 3 → ℕ),
      (∀ j t, f j t ≤ (if t = 0 then w0 j else if t = 1 then w1 j else w2 j)) →
      ∀ j (t : Fin 3), 0 < f j t →
        j.val = 0 ∨ (j.val < l₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j.val ∧ (t.val = 2 ∨ t.val = 0)) := fun f hf j t hp => by
    have hle := hf j t
    fin_cases t
    · simp at hle hp
      rcases ht0 j (by omega) with h0 | h1' | h3'
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h1', Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h3', Or.inr rfl⟩))
    · simp at hle hp
      rcases ht1 j (by omega) with h0 | h1' | h2'
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h1', Or.inr rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2'.1, h2'.2, Or.inl rfl⟩))
    · simp at hle hp
      rcases ht2 j (by omega) with h0 | h2' | h3'
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inl ⟨h2'.1, h2'.2, Or.inr rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h3', Or.inl rfl⟩))
  have h1s := facesState_symm_bc (facesState_add_loop2_many (facesState_symm_bc h) lp
    (htouch lp hle_w))
  have h2s := facesState_add_b1_many h1s b1
    (htouch b1 (fun j t => by dsimp only [b1]; exact Nat.sub_le _ _))
  rcases facesState_to_realizable h2s with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (by rw [hlp_tot, hb1_tot]) ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hlp_tot, ofFn_three_add _ (F0 + U0) (F1 + U1) (F2 + U2) _
      (by have := hcol 0; simp at this ⊢; omega)
      (by have := hcol 1; simp at this ⊢; omega)
      (by have := hcol 2; simp at this ⊢; omega)]
  · rw [hfy, hlp_tot, hb1_tot]; abel
  · rw [hfz]; congr 2; apply congrArg List.ofFn; funext j; rw [hlp_row j, hb1_row j]

private lemma p2b_3A_promote_loop :
    ∀ (extr : List ℕ) {d s nb nc : ℕ} {F : Fin 3 → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin 3 → Prop} {cTouch : Fin nc → Fin 3 → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (avail : Fin nc → ℕ),
      HasFacesState 3 d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ j, cTouch j (0 : Fin 3)) →
      1 ≤ (∑ j : Fin nc, avail j) →
      (∀ i j (hi : i < extr.length) (hj : j < extr.length),
        i < j → extr[i] % 2 = 0 → extr[j] % 2 = 0) →
      ∃ (nc' : ℕ) (hnc : nc' = nc + extr.length)
        (bc' : Fin nc' → ℕ) (cTouch' : Fin nc' → Fin 3 → Prop)
        (adj' : Fin nb → Fin nc' → Prop) (avail' : Fin nc' → ℕ),
        (∀ j, cTouch' j (0 : Fin 3)) ∧
        (List.ofFn (fun j => bc' j + avail' j) : Multiset ℕ) =
          (List.ofFn (fun j => bc j + avail j) : Multiset ℕ) + (extr.map (· + 2) : Multiset ℕ) ∧
        (∑ j : Fin nc', avail' j) = (∑ j : Fin nc, avail j) + extr.sum ∧
        (Finset.univ.filter (fun j : Fin nc' => avail' j % 2 = 1)).card ≤
          max ((Finset.univ.filter (fun j : Fin nc => avail j % 2 = 1)).card +
            (extr.filter (fun u => u % 2 == 1)).length) 2 ∧
        HasFacesState 3 (d + 2 * extr.length) s nb nc'
          (Function.update F (0 : Fin 3) (F 0 + 2 * extr.length))
          bw bc' wTouch cTouch' adj'
          (Multiset.replicate extr.length 2 + b_ext) c_ext := by
  intro extr
  induction extr with
  | nil =>
    intro d s nb nc F bw bc wTouch cTouch adj b_ext c_ext avail h hct _ _
    refine ⟨nc, rfl, bc, cTouch, adj, avail, hct, by simp, by simp, ?_, ?_⟩
    · simp
    · have hb0 : Multiset.replicate ([] : List ℕ).length 2 + b_ext = b_ext := by simp
      rw [hb0]
      exact facesState_congr (by simp)
        (by funext t; by_cases ht : t = 0 <;> simp [ht]) rfl rfl
        (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) h
  | cons u rest ih =>
    intro d s nb nc F bw bc wTouch cTouch adj b_ext c_ext avail h hct hsum1 hord
    have hord_r : ∀ i j (hi : i < rest.length) (hj : j < rest.length),
        i < j → rest[i] % 2 = 0 → rest[j] % 2 = 0 := fun i j hi hj hij h0 => by
      have := hord (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      simpa using this h0
    have hex_pos : ∃ j₀ : Fin nc, 1 ≤ avail j₀ := by
      by_contra hno; push Not at hno
      have h0 : ∑ j : Fin nc, avail j = 0 :=
        Finset.sum_eq_zero (fun j _ => by have := hno j; omega)
      omega
    have hex_host : ∃ j₀ : Fin nc, 1 ≤ avail j₀ ∧
        ((∃ j : Fin nc, avail j % 2 = 1) → avail j₀ % 2 = 1) := by
      by_cases hodd : ∃ j : Fin nc, avail j % 2 = 1
      · rcases hodd with ⟨j₀, hj₀⟩
        exact ⟨j₀, by omega, fun _ => hj₀⟩
      · rcases hex_pos with ⟨j₀, hj₀⟩
        exact ⟨j₀, hj₀, fun h => False.elim (hodd h)⟩
    rcases hex_host with ⟨j₀, hj₀_pos, hj₀_odd⟩
    have hstep := facesState_promote_C_step h j₀ (0 : Fin 3) (hct j₀) 0
    let bc1 : Fin (nc + 1) → ℕ := Fin.snoc (Function.update bc j₀ (bc j₀ + 1)) 1
    let avail1 : Fin (nc + 1) → ℕ := Fin.snoc (Function.update avail j₀ (avail j₀ - 1)) (u + 1)
    let cTouch1 : Fin (nc + 1) → Fin 3 → Prop := Fin.snoc cTouch (fun t => t = 0)
    have hct1 : ∀ j, cTouch1 j (0 : Fin 3) := fun j =>
      Fin.lastCases (by simp [cTouch1]) (fun j0 => by simpa [cTouch1] using hct j0) j
    have hsum1_eq : (∑ j : Fin (nc + 1), avail1 j) = (∑ j : Fin nc, avail j) + u := by
      rw [Fin.sum_univ_castSucc]
      have hlast : avail1 (Fin.last nc) = u + 1 := by simp only [avail1, Fin.snoc_last]
      have hinit : ∑ j : Fin nc, avail1 j.castSucc = (∑ j : Fin nc, avail j) - 1 := by
        have hpt : ∀ j : Fin nc, avail1 j.castSucc = Function.update avail j₀ (avail j₀ - 1) j :=
          fun j => by simp only [avail1, Fin.snoc_castSucc]
        simp_rw [hpt]
        have hs1 := Finset.add_sum_erase Finset.univ avail (Finset.mem_univ j₀)
        have hs2 := Finset.add_sum_erase Finset.univ
          (Function.update avail j₀ (avail j₀ - 1)) (Finset.mem_univ j₀)
        have heq : ∑ j ∈ Finset.univ.erase j₀, Function.update avail j₀ (avail j₀ - 1) j =
            ∑ j ∈ Finset.univ.erase j₀, avail j :=
          Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
        simp only [Function.update_self] at hs2
        omega
      rw [hlast, hinit]; omega
    have hodd1 : (Finset.univ.filter (fun j : Fin (nc + 1) => avail1 j % 2 = 1)).card +
        (rest.filter (fun v => v % 2 == 1)).length ≤
        max ((Finset.univ.filter (fun j : Fin nc => avail j % 2 = 1)).card +
          ((u :: rest).filter (fun v => v % 2 == 1)).length) 2 := by
      have hcard_snoc : (Finset.univ.filter (fun j : Fin (nc + 1) => avail1 j % 2 = 1)).card =
          (Finset.univ.filter (fun j : Fin nc =>
            Function.update avail j₀ (avail j₀ - 1) j % 2 = 1)).card +
          (if (u + 1) % 2 = 1 then 1 else 0) := by
        have hsum_ind : ∀ (n : ℕ) (P : Fin n → Prop) [DecidablePred P],
            (Finset.univ.filter P).card = ∑ j : Fin n, if P j then 1 else 0 := fun n P _ => by
          rw [Finset.card_filter]
        rw [hsum_ind, hsum_ind, Fin.sum_univ_castSucc]
        simp only [avail1, Fin.snoc_castSucc, Fin.snoc_last]
      have hcard_upd : (Finset.univ.filter (fun j : Fin nc =>
            Function.update avail j₀ (avail j₀ - 1) j % 2 = 1)).card =
          if avail j₀ % 2 = 1 then
            (Finset.univ.filter (fun j : Fin nc => avail j % 2 = 1)).card - 1
          else
            (Finset.univ.filter (fun j : Fin nc => avail j % 2 = 1)).card + 1 := by
        have hsum_ind : ∀ (f : Fin nc → ℕ),
            (Finset.univ.filter (fun j : Fin nc => f j % 2 = 1)).card =
            ∑ j : Fin nc, if f j % 2 = 1 then 1 else 0 := fun f => Finset.card_filter _ _
        rw [hsum_ind, hsum_ind]
        have hs1 := Finset.add_sum_erase Finset.univ
          (fun j : Fin nc => if avail j % 2 = 1 then 1 else 0) (Finset.mem_univ j₀)
        have hs2 := Finset.add_sum_erase Finset.univ
          (fun j : Fin nc => if Function.update avail j₀ (avail j₀ - 1) j % 2 = 1 then 1 else 0)
          (Finset.mem_univ j₀)
        have heq : ∑ j ∈ Finset.univ.erase j₀,
              (if Function.update avail j₀ (avail j₀ - 1) j % 2 = 1 then 1 else 0) =
            ∑ j ∈ Finset.univ.erase j₀, (if avail j % 2 = 1 then 1 else 0) :=
          Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
        simp only [Function.update_self] at hs2
        by_cases hpar : avail j₀ % 2 = 1
        · have hne : ¬ (avail j₀ - 1) % 2 = 1 := by omega
          simp only [hpar, hne, ↓reduceIte] at hs1 hs2 ⊢; omega
        · have hye : (avail j₀ - 1) % 2 = 1 := by omega
          simp only [hpar, hye, ↓reduceIte] at hs1 hs2 ⊢; omega
      rw [hcard_snoc, hcard_upd]
      by_cases hu : u % 2 = 1
      · have hflt : ((u :: rest).filter (fun v => v % 2 == 1)).length =
            (rest.filter (fun v => v % 2 == 1)).length + 1 := by
          simp [hu]
        have hu1 : ¬ (u + 1) % 2 = 1 := by omega
        rw [hflt]; simp only [hu1, ↓reduceIte, add_zero]
        by_cases hpar : avail j₀ % 2 = 1
        · simp only [hpar, ↓reduceIte]; omega
        · simp only [hpar, ↓reduceIte]; omega
      · have hrest0 : (rest.filter (fun v => v % 2 == 1)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro v hv
          rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
          have h0 := hord 0 (idx + 1) (by simp) (by simp; omega) (by omega) (by simp; omega)
          simp at h0 ⊢; omega
        have hflt : ((u :: rest).filter (fun v => v % 2 == 1)).length = 0 := by
          have hu0 : (u % 2 == 1) = false := by simp; omega
          simp [hu0, hrest0]
        have hu1 : (u + 1) % 2 = 1 := by omega
        rw [hrest0, hflt]; simp only [hu1, ↓reduceIte, add_zero]
        by_cases hpar : avail j₀ % 2 = 1
        · have hc1 : 1 ≤ (Finset.univ.filter (fun j : Fin nc => avail j % 2 = 1)).card :=
            Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩⟩
          simp only [hpar, ↓reduceIte]; omega
        · have hc0 : (Finset.univ.filter (fun j : Fin nc => avail j % 2 = 1)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _ h1; exact hpar (hj₀_odd ⟨j, h1⟩)
          simp only [hpar, hc0, ↓reduceIte]; omega
    have hstep' : HasFacesState 3 (d + 2) s nb (nc + 1)
        (Function.update F (0 : Fin 3) (F 0 + 2)) bw bc1 wTouch cTouch1
        (fun i j => j.lastCases False (fun j0 => adj i j0))
        ({2} + b_ext) c_ext := by
      have hstep0 : HasFacesState 3 (d + 2 + 2 * 0) s nb (nc + 1)
          (Function.update F (0 : Fin 3) (F 0 + (2 + 0)))
          bw (Fin.snoc (Function.update bc j₀ (bc j₀ + 1)) (1 + 2 * 0))
          wTouch cTouch1 (fun i j => j.lastCases False (fun j0 => adj i j0))
          ({2} + b_ext) c_ext := by
        simpa [cTouch1, Multiset.replicate_one] using hstep
      exact facesState_congr (by omega)
        (by funext t; by_cases ht : t = 0 <;> simp [ht]) rfl
        (by funext j; simp [bc1]) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) hstep0
    rcases ih avail1 hstep' hct1 (by omega) hord_r with
      ⟨nc', hnc', bc', cTouch', adj', avail', hct', hof', hsum', hodd', hst'⟩
    have hof1 : (List.ofFn (fun j : Fin (nc + 1) => bc1 j + avail1 j) : Multiset ℕ) =
        (List.ofFn (fun j : Fin nc => bc j + avail j) : Multiset ℕ) + {u + 2} := by
      rw [List.ofFn_succ_last]
      have hlast : bc1 (Fin.last nc) + avail1 (Fin.last nc) = u + 2 := by
        simp only [bc1, avail1, Fin.snoc_last]; omega
      have hinit : (fun j : Fin nc => bc1 j.castSucc + avail1 j.castSucc) =
          fun j : Fin nc => bc j + avail j := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp only [bc1, avail1, Fin.snoc_castSucc, Function.update_self]; omega
        · simp only [bc1, avail1, Fin.snoc_castSucc, Function.update_of_ne hj]
      rw [hlast, hinit, ← Multiset.coe_add]; simp
    refine ⟨nc', by simp; omega, bc', cTouch', adj', avail', hct', ?_, ?_, ?_, ?_⟩
    · rw [hof', hof1]; simp only [List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    · rw [hsum', hsum1_eq]; simp; omega
    · exact le_trans hodd' (max_le (le_trans hodd1 le_rfl) (le_max_right _ _))
    · have hF_eq : Function.update (Function.update F (0 : Fin 3) (F 0 + 2)) (0 : Fin 3)
          (Function.update F (0 : Fin 3) (F 0 + 2) 0 + 2 * rest.length) =
          Function.update F (0 : Fin 3) (F 0 + 2 * (u :: rest).length) := by
        funext t; by_cases ht : t = 0 <;> simp [ht]; omega
      have hb_eq : Multiset.replicate rest.length 2 + ({2} + b_ext) =
          Multiset.replicate (u :: rest).length 2 + b_ext := by
        simp only [List.length_cons, Multiset.replicate_succ, ← Multiset.singleton_add]; abel
      rw [hF_eq, hb_eq] at hst'
      exact facesState_cast (by simp; omega) hst'

private lemma p2b_3A_carve_odd : ∀ (L : List ℕ) (m : ℕ),
    m ≤ (L.filter (fun x => x % 2 == 1)).length →
    ∃ P : List (ℕ × ℕ), P.length = L.length ∧ P.map (fun p => p.1 + p.2) = L ∧
      (P.map Prod.snd).sum = m ∧
      ((P.map Prod.fst).filter (fun x => x % 2 == 1)).length + m =
        (L.filter (fun x => x % 2 == 1)).length := by
  intro L
  induction L with
  | nil =>
    intro m hm; simp at hm; subst hm; exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons v vs ih =>
    intro m hm
    by_cases hv : v % 2 = 1
    · have hflt : ((v :: vs).filter (fun x => x % 2 == 1)).length =
          (vs.filter (fun x => x % 2 == 1)).length + 1 := by simp [hv]
      by_cases hm0 : m = 0
      · subst hm0
        rcases ih 0 (Nat.zero_le _) with ⟨P, hl, hadd, hs2, hodd⟩
        refine ⟨(v, 0) :: P, by simp [hl], by simp [hadd], by simp [hs2], ?_⟩
        simp only [List.map_cons, List.filter_cons, hv, beq_self_eq_true, ↓reduceIte,
          List.length_cons]; omega
      · rcases ih (m - 1) (by omega) with ⟨P, hl, hadd, hs2, hodd⟩
        refine ⟨(v - 1, 1) :: P, by simp [hl], by simp [hadd]; omega, by simp [hs2]; omega, ?_⟩
        have hv0 : ((v - 1) % 2 == 1) = false := by simp; omega
        simp only [List.map_cons, List.filter_cons, hv0, hv, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, List.length_cons]; omega
    · have hv0 : (v % 2 == 1) = false := by simp; omega
      have hflt : ((v :: vs).filter (fun x => x % 2 == 1)).length =
          (vs.filter (fun x => x % 2 == 1)).length := by simp [hv0]
      rcases ih m (by omega) with ⟨P, hl, hadd, hs2, hodd⟩
      refine ⟨(v, 0) :: P, by simp [hl], by simp [hadd], by simp [hs2], ?_⟩
      simp only [List.map_cons, List.filter_cons, hv0, Bool.false_eq_true, ↓reduceIte]; exact hodd

private lemma list_lift_perm_map {α β : Type} (f : α → β) :
    ∀ (L : List β) (S : List α), L.Perm (S.map f) → ∃ Q : List α, Q.map f = L ∧ Q.Perm S := by
  intro L
  induction L with
  | nil =>
    intro S h; exact ⟨[], rfl, by
      have := List.map_eq_nil_iff.mp (List.Perm.nil_eq h).symm; subst this; exact List.Perm.refl _⟩
  | cons y ys ihL =>
    intro S h
    have hy : y ∈ S.map f := h.subset (by simp)
    rcases List.mem_map.mp hy with ⟨a, haS, rfl⟩
    rcases List.append_of_mem haS with ⟨S1, S2, rfl⟩
    have h1 : ((S1 ++ a :: S2).map f).Perm (f a :: (S1 ++ S2).map f) := by
      simp only [List.map_append, List.map_cons]; exact List.perm_middle
    have hys : ys.Perm ((S1 ++ S2).map f) := (List.perm_cons (f a)).mp (h.trans h1)
    rcases ihL (S1 ++ S2) hys with ⟨Q', hQm, hQp⟩
    exact ⟨a :: Q', by simp [hQm], (hQp.cons a).trans List.perm_middle.symm⟩

private lemma list_mergeSort_ge_pairwise (L : List ℕ) :
    List.Pairwise (· ≥ ·) (L.mergeSort (· ≥ ·)) :=
  (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
    (fun _ _ _ h1 h2 => by simp at h1 h2 ⊢; omega)
    (fun _ _ => by simp; omega) L).imp (fun h => by simpa using h)

private lemma list_mergeSort_le_pairwise (L : List ℕ) :
    List.Pairwise (· ≤ ·) (L.mergeSort (· ≤ ·)) :=
  (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (fun _ _ _ h1 h2 => by simp at h1 h2 ⊢; omega)
    (fun _ _ => by simp; omega) L).imp (fun h => by simpa using h)

private lemma h2r1_h1_s3_uniq3_c1_eq1_3A {d p q t s rb b₁ M sr : ℕ}
    {a b c : Multiset ℕ} {chains rem_int : List ℕ} {c0 : ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (_hMt : p + q - 1 ≤ t) (hMth : p + q - 1 ≤ M)
    (hb1 : 1 ≤ b₁) (hc0 : 3 ≤ c0)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + chains.length + s + 1)
    (hs_eq : s = sr + chains.sum)
    (hrem_len : rem_int.length = M - 1)
    (_hrem_pw : List.Pairwise (· ≥ ·) rem_int)
    (_hrem_le : ∀ x ∈ rem_int, x ≤ (c0 - 3) + 1)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = b₁ + 2 * sr + 1 + chains.length)
    (hodd_le : (c0 - 3) % 2 + (rem_int.filter (fun x => x % 2 == 1)).length ≤
      b₁ + 1 + chains.length)
    (hodd_ge : chains.length = 0 ∨
      b₁ + 1 + chains.length ≤ (c0 - 3) % 2 + (rem_int.filter (fun x => x % 2 == 1)).length)
    (hd_eq : 2 * rb + 1 + b₁ = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let k := chains.length
  let M_th := p + 1 + q - 2
  have hMth3 : 3 ≤ M_th := by dsimp only [M_th]; omega
  -- Deduct `k` odd host-1s from `c0 - 3 :: rem_int` to form `av_all` (length M, sum = b₁ + 2*sr + 1,
  -- n_odd ≤ b₁ + 1) plus host vector `h_all` (length M, sum = k).
  let all0 : List ℕ := (c0 - 3) :: rem_int
  have hall_len : all0.length = M := by simp [all0, hrem_len]; omega
  have hall_sum : all0.sum = b₁ + 2 * sr + 1 + k := by simp [all0, hsum_ec, k]
  have hall_odd_le : (all0.filter (fun x => x % 2 == 1)).length ≤ b₁ + 1 + k := by
    simp only [all0, List.filter_cons]; split_ifs with h0
    · have : (c0 - 3) % 2 = 1 := by simpa using h0
      simp only [List.length_cons]; omega
    · have : (c0 - 3) % 2 = 0 := by simp at h0; omega
      omega
  have hk_le_odd : k ≤ (all0.filter (fun x => x % 2 == 1)).length := by
    rcases hodd_ge with hk0 | hge
    · dsimp only [k]; omega
    · simp only [all0, List.filter_cons]; split_ifs with h0
      · have : (c0 - 3) % 2 = 1 := by simpa using h0
        simp only [List.length_cons]; omega
      · have : (c0 - 3) % 2 = 0 := by simp at h0; omega
        omega
  rcases p2b_3A_carve_odd all0 k hk_le_odd with ⟨P, hPlen, hPadd, hPhsum, hPodd⟩
  -- `P` has head `(av0, h0)` (for `C_0`) and tail `P_int` (length `M - 1`).
  cases P with
  | nil => simp [hall_len] at hPlen; omega
  | cons p0 P_int =>
    have hP0_add : p0.1 + p0.2 = c0 - 3 := by
      have := congrArg List.head? hPadd; simpa [all0] using this
    have hPint_add : P_int.map (fun q => q.1 + q.2) = rem_int := by
      have := congrArg List.tail hPadd; simpa [all0] using this
    have hPint_len : P_int.length = M - 1 := by simp [hall_len] at hPlen; omega
    -- Sort `P_int` by `q.1` descending so the top `M_th - 1` entries maximize `base` sum!
    -- Split `P_int` into `base_int` (length `M_th - 1`, containing a max `q.1`) and `extr_P`.
    -- Even simpler: pick `base_int = (P_int.mergeSort (fun a b => b.1 ≤ a.1)).take (M_th - 1)`
    -- and `extr_raw = (P_int.mergeSort (fun a b => b.1 ≤ a.1)).drop (M_th - 1)`,
    -- then order `extr_P = extr_raw.filter (fun q => q.1 % 2 == 1) ++ extr_raw.filter (fun q => q.1 % 2 == 0)`!
    let P_sorted := P_int.mergeSort (fun a b => b.1 ≤ a.1)
    have hPs_perm : P_sorted.Perm P_int := List.mergeSort_perm P_int _
    have hPs_len : P_sorted.length = M - 1 := hPs_perm.length_eq.trans hPint_len
    let base_P := P_sorted.take (M_th - 1)
    let extr_raw := P_sorted.drop (M_th - 1)
    let extr_P := extr_raw.filter (fun q => q.1 % 2 == 1) ++ extr_raw.filter (fun q => q.1 % 2 == 0)
    have hbase_len : base_P.length = M_th - 1 := by simp [base_P, hPs_len]; omega
    have hextr_perm : extr_P.Perm extr_raw := by
      have hperm_part : ∀ (L : List (ℕ × ℕ)) (pr : ℕ × ℕ → Bool),
          (L.filter pr ++ L.filter (fun x => !pr x)).Perm L := fun L pr => by
        induction L with
        | nil => simp
        | cons u us ih =>
          cases hpu : pr u <;> simp only [List.filter_cons, hpu, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, List.cons_append]
          · exact List.perm_middle.trans (ih.cons u)
          · exact ih.cons u
      have h1 := hperm_part extr_raw (fun q => q.1 % 2 == 1)
      have h2 : extr_raw.filter (fun q => !(q.1 % 2 == 1)) =
          extr_raw.filter (fun q => q.1 % 2 == 0) := by
        apply List.filter_congr; intro q _
        by_cases h : q.1 % 2 = 1
        · simp [h]
        · have h0 : q.1 % 2 = 0 := by omega
          simp [h0]
      rwa [h2] at h1
    have hfull_perm : (base_P ++ extr_P).Perm P_int :=
      ((List.Perm.refl base_P).append hextr_perm).trans
        (by rw [List.take_append_drop]; exact hPs_perm)
    -- `base_all = p0 :: base_P` has `sum(Prod.fst) ≥ 1`: if `p0.1 = 0` and `base_P` all `0`, then
    -- since `P_sorted` is sorted descending, `extr_raw` is also all `0`, contradicting `av_sum ≥ 2`!
    have hbase_sum1 : 1 ≤ p0.1 + (base_P.map Prod.fst).sum := by
      have htot_av : p0.1 + (P_int.map Prod.fst).sum = b₁ + 2 * sr + 1 := by
        have h1 : (p0.1 + p0.2) + (P_int.map (fun q => q.1 + q.2)).sum = all0.sum := by
          rw [hP0_add, hPint_add]; simp [all0]
        have h2 : (P_int.map (fun q => q.1 + q.2)).sum =
            (P_int.map Prod.fst).sum + (P_int.map Prod.snd).sum := by
          induction P_int with
          | nil => simp
          | cons u us _ => simp; omega
        simp only [List.map_cons, List.sum_cons] at hPhsum
        omega
      by_contra h0; push Not at h0
      have hp0z : p0.1 = 0 := by omega
      have hbz : (base_P.map Prod.fst).sum = 0 := by omega
      have hPs_sorted : P_sorted.Pairwise (fun a b => b.1 ≤ a.1) := by
        have h := List.pairwise_mergeSort (le := fun a b : ℕ × ℕ => decide (b.1 ≤ a.1))
          (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
          (fun a b => by simp; omega) P_int
        exact h.imp (fun h => by simpa using h)
      have hP_all0 : ∀ q ∈ P_sorted, q.1 = 0 := by
        cases hPs_eq : P_sorted with
        | nil => rw [hPs_eq] at hPs_len; simp at hPs_len; omega
        | cons x xs =>
          have hx0 : x.1 = 0 := by
            have hx_mem : x ∈ base_P := by
              dsimp only [base_P]; rw [hPs_eq]
              cases h : M_th - 1 with
              | zero => omega
              | succ m => simp
            have hmem : x.1 ∈ base_P.map Prod.fst := List.mem_map.mpr ⟨x, hx_mem, rfl⟩
            exact Nat.eq_zero_of_le_zero ((List.le_sum_of_mem hmem).trans (by omega))
          rw [hPs_eq] at hPs_sorted
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hx0
          · have := (List.pairwise_cons.mp hPs_sorted).1 q hq'; omega
      have hsum_z : (P_int.map Prod.fst).sum = 0 := by
        rw [← (hPs_perm.map Prod.fst).sum_eq]
        exact List.sum_eq_zero (fun y hy => by
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩; exact hP_all0 q hq)
      omega
    -- Build `Theta_WB(p, 1, q)` (all `M_th` vertices touching Face `0`)!
    rcases thetaWB_facesState (l₁ := p) (l₂ := 1) (l₃ := q) (by omega) le_rfl (by omega) with
      ⟨adj0, _, _, _, _, _, _, _, _, hth⟩
    have hth0 : HasFacesState 3 (2 * M_th + 1) 0 M_th M_th ![M_th, p, q]
        (fun i => if i.val = 0 then 3 else 2) (fun j => if j.val = 0 then 3 else 2)
        (fun _ t => t = 0) (fun _ t => t = 0) adj0 0 0 :=
      facesState_congr rfl (by funext t; fin_cases t; { simp [M_th]; omega }; { simp }; { simp }) rfl rfl
        (fun i t ht => by
          subst ht
          by_cases h0 : i.val = 0
          · exact Or.inl h0
          · by_cases hp : i.val < p
            · exact Or.inr (Or.inl ⟨hp, Or.inl rfl⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr rfl⟩)))
        (fun j t ht => by
          subst ht
          by_cases h0 : j.val = 0
          · exact Or.inl h0
          · by_cases hp : j.val < p
            · exact Or.inr (Or.inl ⟨hp, Or.inl rfl⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr rfl⟩)))
        (fun _ _ h => h) hth
    -- Define `avail_base : Fin M_th → ℕ` and promote `extr_P.map Prod.fst` first so
    -- `facesState_add_looped_12_list` adds the `k` host-1s afterward onto Face `0`.
    let avail_base : Fin M_th → ℕ := fun j =>
      if hj : j.val = 0 then p0.1 else (base_P[j.val - 1]'(by omega)).1
    let extr_av : List ℕ := extr_P.map Prod.fst
    have hbase_av_sum : (∑ j : Fin M_th, avail_base j) = p0.1 + (base_P.map Prod.fst).sum := by
      have hfn : List.ofFn avail_base = p0.1 :: base_P.map Prod.fst := by
        apply List.ext_getElem
        · simp [hbase_len]; omega
        · intro idx hi1 hi2
          cases idx with
          | zero => simp [avail_base]
          | succ n => simp [avail_base]
      rw [← List.sum_ofFn, hfn]; simp
    have hextr_ord : ∀ i j (hi : i < extr_av.length) (hj : j < extr_av.length),
        i < j → extr_av[i] % 2 = 0 → extr_av[j] % 2 = 0 := fun i j hi hj hij h0 => by
      dsimp only [extr_av, extr_P] at hi hj h0 ⊢
      simp only [List.length_map, List.length_append] at hi hj
      simp only [List.getElem_map] at h0 ⊢
      let A := extr_raw.filter (fun q => q.1 % 2 == 1)
      let B := extr_raw.filter (fun q => q.1 % 2 == 0)
      have hiA : ¬ i < A.length := by
        intro hlt
        have hmem : (A ++ B)[i]'(by simp [A, B]; omega) ∈ A := by
          rw [List.getElem_append_left hlt]; exact List.getElem_mem _
        have h1 := (List.mem_filter.mp hmem).2; simp only [beq_iff_eq] at h1
        dsimp only [A, B] at h1; omega
      have hjB : A.length ≤ j := by omega
      have hmem : (A ++ B)[j]'(by simp [A, B]; omega) ∈ B := by
        rw [List.getElem_append_right hjB]; exact List.getElem_mem _
      have h2 := (List.mem_filter.mp hmem).2; simpa using h2
    -- Apply `p2b_3A_promote_loop`!
    rcases p2b_3A_promote_loop extr_av avail_base hth0 (fun _ => rfl)
      (by rw [hbase_av_sum]; exact hbase_sum1) hextr_ord with
      ⟨nc', hnc', bc', cTouch', adj', avail', hct', hof', hsum', hodd', hst'⟩
    have hnc'_eq : nc' = M := by
      have : extr_av.length = M - M_th := by
        simp [extr_av, hextr_perm.length_eq, extr_raw, hPs_len]; omega
      omega
    -- Check `avail'` sum and odd bound!
    have htot_av_eq : (∑ j : Fin nc', avail' j) = b₁ + 2 * sr + 1 := by
      rw [hsum', hbase_av_sum]
      have hp1 : (base_P.map Prod.fst).sum + extr_av.sum = (P_int.map Prod.fst).sum := by
        have h1 : ((base_P ++ extr_P).map Prod.fst).sum = (P_int.map Prod.fst).sum :=
          (hfull_perm.map Prod.fst).sum_eq
        simpa [extr_av] using h1
      have htot_av : p0.1 + (P_int.map Prod.fst).sum = b₁ + 2 * sr + 1 := by
        have h1 : (p0.1 + p0.2) + (P_int.map (fun q => q.1 + q.2)).sum = all0.sum := by
          rw [hP0_add, hPint_add]; simp [all0]
        have h2 : (P_int.map (fun q => q.1 + q.2)).sum =
            (P_int.map Prod.fst).sum + (P_int.map Prod.snd).sum := by
          induction P_int with
          | nil => simp
          | cons u us _ => simp; omega
        simp only [List.map_cons, List.sum_cons] at hPhsum
        omega
      omega
    have hodd_fin : (Finset.univ.filter (fun j : Fin nc' => avail' j % 2 = 1)).card ≤ b₁ + 1 := by
      have hbase_odd : (Finset.univ.filter (fun j : Fin M_th => avail_base j % 2 = 1)).card =
          ((p0.1 :: base_P.map Prod.fst).filter (fun x => x % 2 == 1)).length := by
        have hfn : List.ofFn avail_base = p0.1 :: base_P.map Prod.fst := by
          apply List.ext_getElem
          · simp [hbase_len]; omega
          · intro idx hi1 hi2
            cases idx with
            | zero => simp [avail_base]
            | succ n => simp [avail_base]
        have hc : (Finset.univ.filter (fun j : Fin M_th => avail_base j % 2 = 1)).card =
            ((List.ofFn avail_base).filter (fun x => x % 2 == 1)).length := by
          rw [Finset.card_filter, ← List.sum_ofFn]
          have haux : ∀ L : List ℕ, (L.map (fun x => if x % 2 = 1 then 1 else 0)).sum =
              (L.filter (fun x => x % 2 == 1)).length := fun L => by
            induction L with
            | nil => simp
            | cons v vs ihv =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              by_cases h1 : v % 2 = 1
              · simp [h1, ihv]; omega
              · have h0 : (v % 2 == 1) = false := by simp; omega
                simp [h1, h0, ihv]
          rw [← haux (List.ofFn avail_base), List.map_ofFn]; rfl
        rw [hc, hfn]
      have htot_odd : ((p0.1 :: base_P.map Prod.fst).filter (fun x => x % 2 == 1)).length +
          (extr_av.filter (fun x => x % 2 == 1)).length =
          (((p0 :: P_int).map Prod.fst).filter (fun x => x % 2 == 1)).length := by
        have hp : (p0.1 :: (base_P ++ extr_P).map Prod.fst).Perm ((p0 :: P_int).map Prod.fst) :=
          (hfull_perm.map Prod.fst).cons p0.1
        have hf := (hp.filter (fun x => x % 2 == 1)).length_eq
        rw [List.map_append, ← List.cons_append, List.filter_append, List.length_append] at hf
        simpa [extr_av] using hf
      have hle_b1 : (((p0 :: P_int).map Prod.fst).filter (fun x => x % 2 == 1)).length ≤ b₁ + 1 := by
        omega
      rw [hbase_odd, htot_odd] at hodd'
      exact le_trans hodd' (max_le hle_b1 (by omega))
    -- Apply `chains` via `facesState_add_looped_12_list` on Face `0` (`C` side) using a
    -- permutation lift from `hof'` to pull `host_vec : Fin nc' → ℕ`.
    have hof_base : (List.ofFn (fun j : Fin M_th =>
        (if j.val = 0 then 3 else 2) + avail_base j) : Multiset ℕ) +
        (extr_av.map (· + 2) : Multiset ℕ) =
        ((p0.1 + 3) :: (base_P ++ extr_P).map (fun q => q.1 + 2) : List ℕ) := by
      have h1 : List.ofFn (fun j : Fin M_th => (if j.val = 0 then 3 else 2) + avail_base j) =
          (p0.1 + 3) :: base_P.map (fun q => q.1 + 2) := by
        apply List.ext_getElem
        · simp [hbase_len]; omega
        · intro idx hi1 hi2
          cases idx with
          | zero => simp [avail_base]; omega
          | succ n => simp [avail_base]; omega
      rw [h1]
      simp only [List.map_append, ← Multiset.cons_coe, ← Multiset.coe_add, extr_av, List.map_map]
      have hm : List.map ((· + 2) ∘ Prod.fst) extr_P = extr_P.map (fun q => q.1 + 2) := rfl
      rw [hm]; simp
    have hof_perm : (List.ofFn (fun j : Fin nc' => bc' j + avail' j)).Perm
        (((p0, 3) :: (base_P ++ extr_P).map (fun q => (q, 2))).map (fun t => t.1.1 + t.2)) := by
      have hms : (List.ofFn (fun j : Fin nc' => bc' j + avail' j) : Multiset ℕ) =
          ((((p0, 3) :: (base_P ++ extr_P).map (fun q => (q, 2))).map (fun t => t.1.1 + t.2) :
            List ℕ) : Multiset ℕ) := by
        rw [hof', hof_base]; simp [List.map_map]; rfl
      exact Multiset.coe_eq_coe.mp hms
    -- Lift `hof_perm` to `Q : List ((ℕ × ℕ) × ℕ)` of length `nc'` with `Q.map (t.1.1 + t.2) = ofFn (bc'+avail')`!
    rcases list_lift_perm_map (fun t : (ℕ × ℕ) × ℕ => t.1.1 + t.2)
      (List.ofFn (fun j : Fin nc' => bc' j + avail' j))
      ((p0, 3) :: (base_P ++ extr_P).map (fun q => (q, 2))) hof_perm with ⟨Q, hQmap, hQperm⟩
    have hQlen : Q.length = nc' := by
      have := congrArg List.length hQmap; simpa using this
    let host_v : Fin nc' → ℕ := fun j => (Q[j.val]'(by omega)).1.2
    have hhost_sum : (∑ j : Fin nc', host_v j) = k := by
      have h1 : List.ofFn host_v = Q.map (fun t => t.1.2) := by
        apply List.ext_getElem <;> simp [hQlen, host_v]
      rw [← List.sum_ofFn, h1, (hQperm.map (fun t => t.1.2)).sum_eq]
      have h2 : (((p0, 3) :: (base_P ++ extr_P).map (fun q => (q, 2))).map (fun t => t.1.2)).sum =
          ((p0 :: P_int).map Prod.snd).sum := by
        simp only [List.map_cons, List.map_map, List.sum_cons]
        have h3 : List.map ((fun t : (ℕ × ℕ) × ℕ => t.1.2) ∘ fun q => (q, 2)) (base_P ++ extr_P) =
            (base_P ++ extr_P).map Prod.snd := rfl
        rw [h3, (hfull_perm.map Prod.snd).sum_eq]
      rw [h2]; exact hPhsum
    -- Apply `chains` via `facesState_add_looped_12_list` on Face `0` (`C` side)!
    have hch := facesState_symm_bc (facesState_add_looped_12_list chains (0 : Fin 3) host_v
      (facesState_symm_bc hst') (fun j _ => hct' j) hhost_sum)
    -- Now carve `lp_v : Fin nc' → ℕ` with `2 * lp_v j ≤ avail' j` and `∑ j, lp_v j = sr`!
    have hdiv_ge : sr ≤ ∑ j : Fin nc', avail' j / 2 := by
      have h2 : 2 * (∑ j : Fin nc', avail' j / 2) +
          (Finset.univ.filter (fun j : Fin nc' => avail' j % 2 = 1)).card =
          ∑ j : Fin nc', avail' j := by
        rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> omega)
      omega
    rcases finset_subvec_sum Finset.univ (fun j : Fin nc' => avail' j / 2) hdiv_ge with
      ⟨lp_v, hlp_le, _, hlp_sum⟩
    let lp_mat : Fin nc' → Fin 3 → ℕ := fun j t => if t = 0 then lp_v j else 0
    have hlp_tot : (∑ j : Fin nc', ∑ t : Fin 3, lp_mat j t) = sr := by
      have hrow : ∀ j, ∑ t : Fin 3, lp_mat j t = lp_v j := fun j => by
        rw [Fin.sum_univ_three]; simp [lp_mat]
      simp_rw [hrow]; exact hlp_sum
    have hlp_st := facesState_symm_bc (facesState_add_loop2_many (facesState_symm_bc hch) lp_mat
      (fun j t ht => by
        have ht0 : t = 0 := by by_contra hne; simp [lp_mat, hne] at ht
        subst ht0; exact hct' j))
    -- Finally call `facesState_grow_forest_face` on Face `0` with `m = b₁ + 2`, `eb = 0`,
    -- `ec j = avail' j - 2 * lp_v j` (sum = b₁ + 1), `B_in = {2} + replicate b₁ 1`, `C_in = {1}`!
    let ec_rem : Fin nc' → ℕ := fun j => avail' j - 2 * lp_v j
    have hec_rem_sum : (∑ j : Fin nc', ec_rem j) = b₁ + 1 := by
      have hle2 : ∀ j : Fin nc', 2 * lp_v j ≤ avail' j := fun j => by
        have := hlp_le j; omega
      have hadd : (∑ j : Fin nc', ec_rem j) + 2 * (∑ j : Fin nc', lp_v j) =
          ∑ j : Fin nc', avail' j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by have := hle2 j; dsimp only [ec_rem]; omega)
      omega
    rcases facesState_grow_forest_face (b₁ + 2) (0 : Fin 3) (fun _ => 0) ec_rem
      ({2} + Multiset.replicate b₁ 1) {1} hlp_st
      (fun _ h => by omega) (fun j _ => hct' j) (by simp)
      (fun u hu => by
        rcases Multiset.mem_add.mp hu with h2 | h1
        · rw [Multiset.mem_singleton.mp h2]; omega
        · rw [(Multiset.mem_replicate.mp h1).2]; omega)
      (fun y hy => by rw [Multiset.mem_singleton.mp hy]; omega)
      (by simp; omega) (by simp [hec_rem_sum])
      (fun _ => by simp [hec_rem_sum]) with
      ⟨_, _, _, _, _, _, _, _, _, _, _, hbw_ms, hbc_ms, _, _, _, _, _, hfin⟩
    rcases facesState_to_realizable hfin with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    have hd_tot : 2 * M_th + 1 + 2 * extr_av.length + 2 * k + 2 * chains.sum +
        2 * (∑ j, ∑ t, lp_mat j t) + (b₁ + 2) = d := by
      have hex_len : extr_av.length = M - M_th := by
        simp [extr_av, hextr_perm.length_eq, extr_raw, hPs_len]; omega
      rw [hlp_tot]; dsimp only [k, M_th] at *; omega
    refine realizable_cast hd_tot ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · have hex_len : extr_av.length = M - M_th := by
        simp [extr_av, hextr_perm.length_eq, extr_raw, hPs_len]; omega
      rw [hfx, hlp_tot, ofFn_three_add _ t p q _
        (by
          have hcol0 : ∑ j : Fin nc', lp_mat j 0 = sr := by simpa [lp_mat] using hlp_sum
          simp only [Function.update_self, hcol0, Matrix.cons_val_zero]
          dsimp only [M_th, k] at *; clear * - hdA hd_eq hrb hs_eq hMth hex_len hp2 hq3; omega)
        (by
          have hcol1 : ∑ j : Fin nc', lp_mat j 1 = 0 :=
            Finset.sum_eq_zero (fun j _ => by simp [lp_mat])
          simp [hcol1])
        (by
          have hcol2 : ∑ j : Fin nc', lp_mat j 2 = 0 :=
            Finset.sum_eq_zero (fun j _ => by simp [lp_mat])
          simp [hcol2]), ha_eq]
      have hs_f : 0 + chains.sum + sr = s := by clear * - hs_eq; omega
      rw [hs_f]; simp only [← Multiset.singleton_add]; abel
    · have hex_len : extr_av.length = M - M_th := by
        simp [extr_av, hextr_perm.length_eq, extr_raw, hPs_len]; omega
      rw [hfy, hbw_ms, hlp_tot, add_zero, hb_eq]
      have hbw0 : (List.ofFn (fun i : Fin M_th => (if i.val = 0 then 3 else 2) + 0) : Multiset ℕ) =
          3 ::ₘ Multiset.replicate (M_th - 1) 2 := by
        have hfn : List.ofFn (fun i : Fin M_th => (if i.val = 0 then 3 else 2) + 0) =
            3 :: List.replicate (M_th - 1) 2 := by
          apply List.ext_getElem
          · simp; clear * - hMth3; omega
          · intro idx hi1 hi2
            cases idx with | zero => simp | succ n => simp
        rw [hfn]; rfl
      rw [hbw0]
      have h2tot : Multiset.replicate (M_th - 1) 2 + {2} + Multiset.replicate sr 2 +
          Multiset.replicate (k + chains.sum) 2 + Multiset.replicate extr_av.length 2 =
          Multiset.replicate (rb - 1) 2 := by
        have h1 : ({2} : Multiset ℕ) = Multiset.replicate 1 2 := (Multiset.replicate_one 2).symm
        rw [h1, ← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add,
          ← Multiset.replicate_add]
        congr 1; dsimp only [k, M_th] at *; clear * - hrb hs_eq hMth hex_len hp2 hq3; omega
      simp only [← Multiset.singleton_add] at h2tot ⊢
      calc ({3} : Multiset ℕ) + Multiset.replicate (M_th - 1) 2 +
              ({2} + Multiset.replicate b₁ 1) +
            (Multiset.replicate sr 2 +
              (Multiset.replicate (k + chains.sum) 2 +
                Multiset.replicate extr_av.length 2))
          = {3} + (Multiset.replicate (M_th - 1) 2 + {2} + Multiset.replicate sr 2 +
              Multiset.replicate (k + chains.sum) 2 + Multiset.replicate extr_av.length 2) +
              Multiset.replicate b₁ 1 := by abel
        _ = {3} + Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1 := by rw [h2tot]
    · rw [hfz, hbc_ms, hc_eq]
      have hbc_fin : (List.ofFn (fun j : Fin nc' =>
          bc' j + host_v j + 2 * (∑ t : Fin 3, lp_mat j t) + ec_rem j) : Multiset ℕ) =
          c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) := by
        have hfn : List.ofFn (fun j : Fin nc' =>
            bc' j + host_v j + 2 * (∑ t : Fin 3, lp_mat j t) + ec_rem j) =
            Q.map (fun t => t.1.1 + t.1.2 + t.2) := by
          apply List.ext_getElem
          · simp [hQlen]
          · intro idx hi1 hi2
            have hj : idx < nc' := by simpa using hi1
            have hrow : ∑ t : Fin 3, lp_mat ⟨idx, hj⟩ t = lp_v ⟨idx, hj⟩ := by
              rw [Fin.sum_univ_three]; simp [lp_mat]
            have hle2 : 2 * lp_v ⟨idx, hj⟩ ≤ avail' ⟨idx, hj⟩ := by
              have := hlp_le ⟨idx, hj⟩; clear * - this; omega
            have hq_idx : (Q[idx]'(by clear * - hj hQlen; omega)).1.1 +
                (Q[idx]'(by clear * - hj hQlen; omega)).2 =
                bc' ⟨idx, hj⟩ + avail' ⟨idx, hj⟩ := by
              have := congrArg (fun L => L[idx]?) hQmap
              simp only [List.getElem?_map, List.getElem?_ofFn, hj, ↓reduceDIte,
                List.getElem?_eq_getElem (by clear * - hj hQlen; omega : idx < Q.length),
                Option.map_some, Option.some.injEq] at this
              exact this
            simp only [List.getElem_ofFn, List.getElem_map, hrow, host_v, ec_rem]
            clear * - hle2 hq_idx; omega
        rw [hfn]
        have hp : (Q.map (fun t => t.1.1 + t.1.2 + t.2)).Perm
            ((((p0, 3) :: (base_P ++ extr_P).map (fun q => (q, 2))).map
              (fun t => t.1.1 + t.1.2 + t.2))) := hQperm.map _
        have hms1 := Multiset.coe_eq_coe.mpr hp
        rw [hms1]
        have hlist : (((p0, 3) :: (base_P ++ extr_P).map (fun q => (q, 2))).map
              (fun t => t.1.1 + t.1.2 + t.2)) =
            c0 :: (base_P ++ extr_P).map (fun q => (q.1 + q.2) + 2) := by
          simp only [List.map_cons, List.map_map]; congr 1
          clear * - hP0_add hc0; omega
        rw [hlist]
        have hp2 : ((base_P ++ extr_P).map (fun q => (q.1 + q.2) + 2)).Perm
            (rem_int.map (· + 2)) := by
          have h1 := hfull_perm.map (fun q : ℕ × ℕ => (q.1 + q.2) + 2)
          have h2 : P_int.map (fun q : ℕ × ℕ => (q.1 + q.2) + 2) = rem_int.map (· + 2) := by
            rw [← hPint_add, List.map_map]; rfl
          rwa [h2] at h1
        have hms2 := Multiset.coe_eq_coe.mpr hp2
        simp only [← Multiset.cons_coe, hms2]
      rw [hbc_fin]; simp only [← Multiset.singleton_add, add_zero]; abel

private lemma p2b_3B_from_split {d p q t s rb b₁ l₁ l₂ l₃ M sr : ℕ}
    {a b c : Multiset ℕ} {ch0 ch1 ch2 : List ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + (ch0.length + ch1.length + ch2.length) + s + 1)
    (hs_eq : s = sr + (ch0.sum + ch1.sum + ch2.sum))
    (r0 : Fin 3) (j_b2 : Fin M)
    (hjb2_t : j_b2.val = 0 ∨
      (j_b2.val < l₁ ∧ (r0.val = 0 ∨ r0.val = 1)) ∨
      (l₁ ≤ j_b2.val ∧ j_b2.val < l₁ + l₂ - 1 ∧ (r0.val = 1 ∨ r0.val = 2)) ∨
      (l₁ + l₂ - 1 ≤ j_b2.val ∧ (r0.val = 2 ∨ r0.val = 0)))
    (hch0 hch1 hch2 loops rem : Fin M → ℕ)
    (hh0_t : ∀ j, 0 < hch0 j → j.val = 0 ∨ j.val < l₁ ∨ l₁ + l₂ - 1 ≤ j.val)
    (hh1_t : ∀ j, 0 < hch1 j → j.val = 0 ∨ j.val < l₁ ∨ (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1))
    (hh2_t : ∀ j, 0 < hch2 j → j.val = 0 ∨ (l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1) ∨ l₁ + l₂ - 1 ≤ j.val)
    (hh0_s : ∑ j, hch0 j = ch0.length) (hh1_s : ∑ j, hch1 j = ch1.length)
    (hh2_s : ∑ j, hch2 j = ch2.length)
    (U0 U1 U2 : ℕ) (hUsum : U0 + U1 + U2 = sr + b₁)
    (hF0 : l₁ + l₃ - 1 + (2 * ch0.length + ch0.sum) + (if r0 = 0 then 2 else 0) + U0 = t)
    (hF1 : l₁ + l₂ - 1 + (2 * ch1.length + ch1.sum) + (if r0 = 1 then 2 else 0) + U1 = p)
    (hF2 : l₂ + l₃ - 1 + (2 * ch2.length + ch2.sum) + (if r0 = 2 then 2 else 0) + U2 = q)
    (hlp_s : ∑ j, loops j = sr) (hrem_s : ∑ j, rem j = b₁)
    (hW1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁),
      (loops j + rem j)) ≤ U0 + U1)
    (hW2 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1),
      (loops j + rem j)) ≤ U1 + U2)
    (hW3 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val),
      (loops j + rem j)) ≤ U2 + U0)
    (hc_eq : c = (List.ofFn (fun j : Fin M =>
        (if j.val = 0 then 3 else 2) + hch0 j + hch1 j + hch2 j +
          (if j = j_b2 then 1 else 0) + 2 * loops j + rem j) : Multiset ℕ) +
      ((ch0.map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
       (ch1.map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
       (ch2.map (fun lp => 1 + 2 * lp) : Multiset ℕ)) + {1})
    (hd : d = t + p + q + s) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases thetaWB_facesState hl₁ hl₂ hl₃ with ⟨adj, _, _, _, _, _, _, _, _, hth⟩
  have hM' : l₁ + l₂ + l₃ - 2 = M := hM.symm
  subst hM'
  have hc0 := facesState_symm_bc (facesState_add_looped_12_list ch0 (0 : Fin 3) hch0
    (facesState_symm_bc hth)
    (fun j hj => by
      rcases hh0_t j hj with h0 | h1 | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inr rfl⟩))) hh0_s)
  have hc1 := facesState_symm_bc (facesState_add_looped_12_list ch1 (1 : Fin 3) hch1
    (facesState_symm_bc hc0)
    (fun j hj => by
      rcases hh1_t j hj with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h1, Or.inr rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inl rfl⟩))) hh1_s)
  have hc2 := facesState_symm_bc (facesState_add_looped_12_list ch2 (2 : Fin 3) hch2
    (facesState_symm_bc hc1)
    (fun j hj => by
      rcases hh2_t j hj with h0 | h2 | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2, Or.inr rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl rfl⟩))) hh2_s)
  have hb2 := facesState_add_b2_c1 hc2 j_b2 r0 hjb2_t
  let F0' := l₁ + l₃ - 1 + (2 * ch0.length + ch0.sum) + (if r0 = 0 then 2 else 0)
  let F1' := l₁ + l₂ - 1 + (2 * ch1.length + ch1.sum) + (if r0 = 1 then 2 else 0)
  let F2' := l₂ + l₃ - 1 + (2 * ch2.length + ch2.sum) + (if r0 = 2 then 2 else 0)
  have hF_eq : Function.update (Function.update (Function.update (Function.update
      ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] (0 : Fin 3)
        (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0 + (2 * ch0.length + ch0.sum))) (1 : Fin 3)
      (Function.update ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0
        (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0 + (2 * ch0.length + ch0.sum)) 1 +
        (2 * ch1.length + ch1.sum))) (2 : Fin 3)
      (Function.update (Function.update ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0
        (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0 + (2 * ch0.length + ch0.sum))) 1
        (Function.update ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0
          (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0 + (2 * ch0.length + ch0.sum)) 1 +
          (2 * ch1.length + ch1.sum)) 2 + (2 * ch2.length + ch2.sum))) r0
      (Function.update (Function.update (Function.update
        ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0
          (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0 + (2 * ch0.length + ch0.sum))) 1
        (Function.update ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0
          (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0 + (2 * ch0.length + ch0.sum)) 1 +
          (2 * ch1.length + ch1.sum))) 2
        (Function.update (Function.update ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0
          (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0 + (2 * ch0.length + ch0.sum))) 1
          (Function.update ![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0
            (![l₁ + l₃ - 1, l₁ + l₂ - 1, l₂ + l₃ - 1] 0 + (2 * ch0.length + ch0.sum)) 1 +
            (2 * ch1.length + ch1.sum)) 2 + (2 * ch2.length + ch2.sum)) r0 + 2) =
      ![F0', F1', F2'] := by
    funext r; fin_cases r <;> fin_cases r0 <;> simp [F0', F1', F2']
  have hbc_eq : Function.update (fun j : Fin (l₁ + l₂ + l₃ - 2) =>
      (if j.val = 0 then 3 else 2) + hch0 j + hch1 j + hch2 j) j_b2
      ((if j_b2.val = 0 then 3 else 2) + hch0 j_b2 + hch1 j_b2 + hch2 j_b2 + 1) =
      fun j => (if j.val = 0 then 3 else 2) + hch0 j + hch1 j + hch2 j +
        (if j = j_b2 then 1 else 0) := by
    funext j; by_cases hj : j = j_b2 <;> simp [hj]
  have hb2' := facesState_congr rfl hF_eq rfl hbc_eq (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) hb2
  have hwtot : (∑ j : Fin (l₁ + l₂ + l₃ - 2), (loops j + rem j)) = U0 + U1 + U2 := by
    rw [Finset.sum_add_distrib, hlp_s, hrem_s]; omega
  rcases thetaWB_C_finish_w hl₁ hl₂ hl₃ rfl hb2' loops rem hwtot hW1 hW2 hW3 with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdtot : 2 * (l₁ + l₂ + l₃ - 2) + 1 + 2 * ch0.length + 2 * ch0.sum +
      2 * ch1.length + 2 * ch1.sum + 2 * ch2.length + 2 * ch2.sum + 2 +
      2 * (∑ j, loops j) + (∑ j, rem j) = d := by
    rw [hlp_s, hrem_s]
    have hMsum : (l₁ + l₃ - 1) + (l₁ + l₂ - 1) + (l₂ + l₃ - 1) = 2 * (l₁ + l₂ + l₃ - 2) + 1 := by
      clear * - hl₁ hl₂ hl₃; omega
    fin_cases r0 <;> (simp at hF0 hF1 hF2; clear * - hF0 hF1 hF2 hMsum hUsum hs_eq hd; omega)
  refine realizable_cast hdtot ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hlp_s, ha_eq]
    have h0 : F0' + U0 = t := hF0
    have h1 : F1' + U1 = p := hF1
    have h2 : F2' + U2 = q := hF2
    have hs' : 0 + ch0.sum + ch1.sum + ch2.sum + sr = s := by omega
    rw [h0, h1, h2, hs']; simp only [← Multiset.singleton_add]; abel
  · rw [hfy, hlp_s, hrem_s, hb_eq]
    have hbw0 : (List.ofFn (fun i : Fin (l₁ + l₂ + l₃ - 2) => if i.val = 0 then 3 else 2) :
        Multiset ℕ) = 3 ::ₘ Multiset.replicate (l₁ + l₂ + l₃ - 2 - 1) 2 := by
      have hfn : List.ofFn (fun i : Fin (l₁ + l₂ + l₃ - 2) => if i.val = 0 then 3 else 2) =
          3 :: List.replicate (l₁ + l₂ + l₃ - 2 - 1) 2 := by
        apply List.ext_getElem
        · simp; omega
        · intro idx hi1 hi2; cases idx with | zero => simp | succ n => simp
      rw [hfn]; rfl
    rw [hbw0]
    have h2tot : Multiset.replicate (l₁ + l₂ + l₃ - 2 - 1) 2 + Multiset.replicate sr 2 + {2} +
        Multiset.replicate (ch2.length + ch2.sum) 2 +
        Multiset.replicate (ch1.length + ch1.sum) 2 +
        Multiset.replicate (ch0.length + ch0.sum) 2 = Multiset.replicate (rb - 1) 2 := by
      have h1 : ({2} : Multiset ℕ) = Multiset.replicate 1 2 := (Multiset.replicate_one 2).symm
      rw [h1, ← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add,
        ← Multiset.replicate_add, ← Multiset.replicate_add]
      congr 1; clear * - hl₁ hl₂ hl₃ hrb hs_eq; omega
    simp only [← Multiset.singleton_add] at h2tot ⊢
    calc ({3} : Multiset ℕ) + Multiset.replicate (l₁ + l₂ + l₃ - 2 - 1) 2 +
            Multiset.replicate sr 2 + Multiset.replicate b₁ 1 +
          ({2} + (Multiset.replicate (ch2.length + ch2.sum) 2 +
            (Multiset.replicate (ch1.length + ch1.sum) 2 +
              (Multiset.replicate (ch0.length + ch0.sum) 2 + 0))))
        = {3} + (Multiset.replicate (l₁ + l₂ + l₃ - 2 - 1) 2 + Multiset.replicate sr 2 + {2} +
            Multiset.replicate (ch2.length + ch2.sum) 2 +
            Multiset.replicate (ch1.length + ch1.sum) 2 +
            Multiset.replicate (ch0.length + ch0.sum) 2) + Multiset.replicate b₁ 1 := by abel
      _ = {3} + Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1 := by rw [h2tot]
  · rw [hfz, hc_eq]; simp only [add_zero]; abel

private lemma p2b_3B_k0_rem_assign {ec0 b₁ s : ℕ} (ec_int : List ℕ)
    (hle : ∀ x ∈ ec_int, x ≤ ec0 + 1)
    (hsum : ec0 + ec_int.sum = b₁ + 2 * s)
    (hodd : ec0 % 2 + (ec_int.filter (fun x => x % 2 == 1)).length ≤ b₁) :
    ∃ (lp0 r0 : ℕ) (P : List (ℕ × ℕ)),
      2 * lp0 + r0 = ec0 ∧
      P.map (fun q => 2 * q.1 + q.2) = ec_int ∧
      r0 + (P.map Prod.snd).sum = b₁ ∧
      lp0 + (P.map Prod.fst).sum = s ∧
      (∀ q ∈ P, q.1 + q.2 ≤ lp0 + r0 + 1) ∧
      (∀ q ∈ P, 2 * q.1 + q.2 ≤ ec0 → q.1 + q.2 ≤ lp0 + r0) := by
  have hpar_list : ∀ L : List ℕ, L.sum =
      2 * (L.map (· / 2)).sum + (L.filter (fun x => x % 2 == 1)).length := fun L => by
    induction L with
    | nil => simp
    | cons v vs ih =>
      simp only [List.sum_cons, List.map_cons, List.filter_cons]
      by_cases hv : v % 2 = 1
      · simp [hv]; omega
      · have hv0 : (v % 2 == 1) = false := by simp; omega
        simp [hv0]; omega
  have hev_extra : (b₁ - (ec0 % 2 + (ec_int.filter (fun x => x % 2 == 1)).length)) % 2 = 0 := by
    have := hpar_list ec_int; omega
  let extra := b₁ - (ec0 % 2 + (ec_int.filter (fun x => x % 2 == 1)).length)
  let add0 := min extra (ec0 - ec0 % 2)
  let r0 := ec0 % 2 + add0
  let lp0 := (ec0 - r0) / 2
  have hr0_par : (ec0 - r0) % 2 = 0 := by dsimp only [r0, add0, extra]; omega
  have hr0_eq : 2 * lp0 + r0 = ec0 := by dsimp only [lp0, r0, add0, extra]; omega
  -- Carve remaining `extra - add0` (even, `≤ ∑ (x - x % 2)`) across `ec_int`!
  have hcarve_ev : ∀ (L : List ℕ) (e : ℕ), e % 2 = 0 →
      e ≤ 2 * (L.map (· / 2)).sum →
      ∃ P : List (ℕ × ℕ), P.map (fun q => 2 * q.1 + q.2) = L ∧
        (P.map Prod.snd).sum = (L.filter (fun x => x % 2 == 1)).length + e ∧
        (∀ q ∈ P, q.2 = (2 * q.1 + q.2) % 2 ∨ e > 0) := by
    intro L
    induction L with
    | nil =>
      intro e _ he; simp at he; subst he; exact ⟨[], rfl, rfl, by simp⟩
    | cons v vs ih =>
      intro e hev hle_s
      let tk := min e (v - v % 2)
      have htk_ev : tk % 2 = 0 := by dsimp only [tk]; omega
      have hrem_le : e - tk ≤ 2 * (vs.map (· / 2)).sum := by
        simp only [List.map_cons, List.sum_cons] at hle_s
        dsimp only [tk]; omega
      rcases ih (e - tk) (by omega) hrem_le with ⟨P, hPm, hPs, hP0⟩
      let rv := v % 2 + tk
      let lpv := (v - rv) / 2
      have hveq : 2 * lpv + rv = v := by dsimp only [lpv, rv, tk]; omega
      refine ⟨(lpv, rv) :: P, by simp [hveq, hPm], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, hPs]
        by_cases hv : v % 2 = 1
        · simp [hv, rv, tk]; omega
        · have hv0 : (v % 2 == 1) = false := by simp; omega
          simp [hv0, rv, tk]; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · by_cases he0 : e = 0
          · left; simp [rv, tk, he0]
          · right; omega
        · rcases hP0 q hq' with hl | hr
          · exact Or.inl hl
          · exact Or.inr (by omega)
  have hrem_ev : (extra - add0) % 2 = 0 := by dsimp only [add0, extra]; omega
  have hrem_le : extra - add0 ≤ 2 * (ec_int.map (· / 2)).sum := by
    have := hpar_list ec_int; dsimp only [add0, extra]; omega
  rcases hcarve_ev ec_int (extra - add0) hrem_ev hrem_le with ⟨P, hPm, hPs, hP0⟩
  have hr_tot : r0 + (P.map Prod.snd).sum = b₁ := by
    rw [hPs]; dsimp only [r0, add0, extra]; omega
  have hlp_tot : lp0 + (P.map Prod.fst).sum = s := by
    have h1 : (2 * lp0 + r0) + (P.map (fun q => 2 * q.1 + q.2)).sum = ec0 + ec_int.sum := by
      rw [hr0_eq, hPm]
    have h2 : ∀ L : List (ℕ × ℕ), (L.map (fun q => 2 * q.1 + q.2)).sum =
        2 * (L.map Prod.fst).sum + (L.map Prod.snd).sum := fun L => by
      induction L with
      | nil => simp
      | cons u us ihu => simp only [List.map_cons, List.sum_cons]; omega
    have := h2 P; omega
  refine ⟨lp0, r0, P, hr0_eq, hPm, hr_tot, hlp_tot, ?_, ?_⟩
  · intro q hq
    have hmem : 2 * q.1 + q.2 ∈ ec_int := by rw [← hPm]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
    have hqle : 2 * q.1 + q.2 ≤ ec0 + 1 := hle _ hmem
    by_cases hfull : extra ≤ ec0 - ec0 % 2
    · have hrem0 : extra - add0 = 0 := by dsimp only [add0]; omega
      rcases hP0 q hq with hmod | hgt
      · have : q.2 ≤ 1 := by omega
        have : ec0 ≤ 2 * (lp0 + r0) := by omega
        omega
      · omega
    · have hr0_full : r0 = ec0 := by dsimp only [r0, add0]; omega
      have hlp0_z : lp0 = 0 := by omega
      omega
  · intro q hq hq0
    by_cases hfull : extra ≤ ec0 - ec0 % 2
    · have hrem0 : extra - add0 = 0 := by dsimp only [add0]; omega
      rcases hP0 q hq with hmod | hgt
      · have : q.2 ≤ 1 := by omega
        omega
      · omega
    · have hr0_full : r0 = ec0 := by dsimp only [r0, add0]; omega
      have hlp0_z : lp0 = 0 := by omega
      omega

private lemma list_desc_drop_le_take (S : List ℕ) (n : ℕ)
    (hS : List.Pairwise (· ≥ ·) S) (hn : n ≤ S.length) :
    (S.drop (S.length - n)).sum ≤ (S.take n).sum := by
  have hsum_le : ∀ (A B : List ℕ) (hAB : A.length = B.length),
      (∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(by omega)) → A.sum ≤ B.sum := by
    intro A
    induction A with
    | nil => intro B hB _; cases B <;> simp at hB ⊢
    | cons u us ihA =>
      intro B hB hle'
      cases B with
      | nil => simp at hB
      | cons v vs =>
        have h0 := hle' 0 (by simp)
        have hr := ihA vs (by simp at hB; omega)
          (fun i hi => by have := hle' (i + 1) (by simp; omega); simpa using this)
        simp at h0 ⊢; omega
  apply hsum_le _ _ (by simp; omega)
  intro i hi
  have hi' : i < n := by simp at hi; omega
  simp only [List.getElem_drop, List.getElem_take]
  by_cases hlt : i < S.length - n + i
  · exact (List.pairwise_iff_getElem.mp hS) i (S.length - n + i) (by omega) (by omega) hlt
  · have heq' : S.length - n + i = i := by omega
    simp [heq']

private lemma list_drop_sum_pred (L : List ℕ) {i j : ℕ} (hi : i < L.length) (hj : j = i + 1) :
    (L.drop i).sum = (L.drop j).sum + L[i]'hi := by
  subst hj; rw [List.drop_eq_getElem_cons hi, List.sum_cons]; omega

private lemma p2b_3B_k0_C_lb {m0 m1 m2 S : ℕ} (hm1 : 1 ≤ m1) (hS : 1 ≤ S)
    (hsum : m0 + m1 + m2 = S + 2) :
    let r0 : Fin 3 := if max m1 m2 < m0 then 0 else if m2 ≤ m1 then 1 else 2
    let r1 : Fin 3 := if max (m1 - 1) (m2 + 1) < m0 then 0 else if m2 + 1 ≤ m1 - 1 then 1 else 2
    ((m0 - (if r1 = 0 then 2 else 0)) + ((m1 - 1) - (if r1 = 1 then 2 else 0))) +
      ((m0 - (if r0 = 0 then 2 else 0)) + (m2 - (if r0 = 2 then 2 else 0))) ≥
      (m0 - (if max m1 m2 < m0 then 2 else 0)) + S - 1 := by
  intro r0 r1
  dsimp only [r0, r1]
  by_cases h0 : max m1 m2 < m0
  · by_cases h1 : max (m1 - 1) (m2 + 1) < m0
    · simp only [h0, h1, ↓reduceIte, Fin.reduceEq]; omega
    · by_cases h1b : m2 + 1 ≤ m1 - 1
      · simp only [h0, h1, h1b, ↓reduceIte, Fin.reduceEq]; omega
      · simp only [h0, h1, h1b, ↓reduceIte, Fin.reduceEq]; omega
  · by_cases h0b : m2 ≤ m1
    · by_cases h1 : max (m1 - 1) (m2 + 1) < m0
      · simp only [h0, h0b, h1, ↓reduceIte, Fin.reduceEq]; omega
      · by_cases h1b : m2 + 1 ≤ m1 - 1
        · simp only [h0, h0b, h1, h1b, ↓reduceIte, Fin.reduceEq]; omega
        · simp only [h0, h0b, h1, h1b, ↓reduceIte, Fin.reduceEq]; omega
    · by_cases h1 : max (m1 - 1) (m2 + 1) < m0
      · simp only [h0, h0b, h1, ↓reduceIte, Fin.reduceEq]; omega
      · by_cases h1b : m2 + 1 ≤ m1 - 1
        · simp only [h0, h0b, h1, h1b, ↓reduceIte, Fin.reduceEq]; omega
        · simp only [h0, h0b, h1, h1b, ↓reduceIte, Fin.reduceEq]; omega

private lemma list_desc_periodic_all_ge (S : List ℕ) (k c : ℕ)
    (hS : List.Pairwise (· ≥ ·) S) (hk1 : 1 ≤ k) (hk : k ≤ S.length)
    (heq : (S.drop k).sum = (S.take (S.length - k)).sum)
    (hge : c ≤ S[k - 1]'(by omega)) :
    S.length * c ≤ S.sum := by
  have hper : ∀ j (hj : j < S.length - k), S[k + j]'(by omega) = S[j]'(by omega) := by
    have hpt : ∀ j (hj : j < S.length - k), S[k + j]'(by omega) ≤ S[j]'(by omega) := fun j hj =>
      (List.pairwise_iff_getElem.mp hS) j (k + j) (by omega) (by omega) (by omega)
    have heq_s : (List.ofFn (fun j : Fin (S.length - k) => S[k + j.val]'(by omega))).sum =
        (List.ofFn (fun j : Fin (S.length - k) => S[j.val]'(by omega))).sum := by
      have ha_fn : List.ofFn (fun j : Fin (S.length - k) => S[k + j.val]'(by omega)) = S.drop k := by
        apply List.ext_getElem <;> simp
      have hb_fn : List.ofFn (fun j : Fin (S.length - k) => S[j.val]'(by omega)) =
          S.take (S.length - k) := by
        apply List.ext_getElem <;> simp
      rw [ha_fn, hb_fn]; exact heq
    rw [List.sum_ofFn, List.sum_ofFn] at heq_s
    intro j hj; by_contra hne
    have hlt : S[k + j]'(by omega) < S[j]'(by omega) := by have := hpt j hj; omega
    have hsum_lt := Finset.sum_lt_sum (fun x : Fin (S.length - k) => fun _ => hpt x.val x.isLt)
      ⟨⟨j, hj⟩, Finset.mem_univ _, hlt⟩
    omega
  have hall : ∀ m (hm : m < S.length), c ≤ S[m]'hm := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro hm
      by_cases hlt : m < k
      · by_cases heqm : m = k - 1
        · subst heqm; exact hge
        · have := (List.pairwise_iff_getElem.mp hS) m (k - 1) (by omega) (by omega) (by omega)
          omega
      · have hstep := hper (m - k) (by omega)
        have hidx : k + (m - k) = m := by omega
        simp only [hidx] at hstep; rw [hstep]
        exact ihm (m - k) (by omega) (by omega)
  have h1 : S = List.ofFn (fun i : Fin S.length => S[i.val]'i.isLt) := by
    apply List.ext_getElem <;> simp
  have h2 : S.length * c ≤ ∑ i : Fin S.length, S[i.val]'i.isLt := by
    calc S.length * c = ∑ _i : Fin S.length, c := by simp
      _ ≤ ∑ i : Fin S.length, S[i.val]'i.isLt := Finset.sum_le_sum (fun i _ => hall i.val i.isLt)
  rw [← List.sum_ofFn, ← h1] at h2; exact h2

private lemma p2b_3B_k0_ivt_l1 {M p q t v0 lo hi : ℕ} {L : List ℕ}
    (hM3 : 3 ≤ M) (hpq : p ≤ q) (hqt : q ≤ t) (htM : M ≤ t)
    (hlo1 : 1 ≤ lo) (hlo_q : M + 1 - q ≤ lo) (hlohi : lo ≤ hi) (hhi_p : hi ≤ p) (hhi_M : hi ≤ M)
    (hpw : List.Pairwise (· ≥ ·) L) (hlen : L.length = M - 1)
    (hle : ∀ x ∈ L, x ≤ v0 + 1)
    (hsum : L.sum + v0 + 2 = (t - M) + p + q - (M + 1))
    (hlo_ok : (L.drop (M - lo)).sum ≤
      (t - M) + (p - lo) - (if max (p - lo) (q - (M + 1 - lo)) < t - M then 2
        else if p - lo ≥ q - (M + 1 - lo) then 2 else 0))
    (hhi_ok : (L.drop (hi - 1)).sum ≤
      (t - M) + (q - (M + 1 - hi)) - (if max (p - hi) (q - (M + 1 - hi)) < t - M then 2
        else if p - hi ≥ q - (M + 1 - hi) then 0 else 2)) :
    ∃ l1 : ℕ, lo ≤ l1 ∧ l1 ≤ hi ∧
      let m0 := t - M; let m1 := p - l1; let m2 := q - (M + 1 - l1)
      let r0 : Fin 3 := if max m1 m2 < m0 then 0 else if m2 ≤ m1 then 1 else 2
      let U0 := m0 - (if r0 = 0 then 2 else 0)
      let U1 := m1 - (if r0 = 1 then 2 else 0)
      let U2 := m2 - (if r0 = 2 then 2 else 0)
      (L.drop (M - l1)).sum ≤ U0 + U1 ∧ (L.drop (l1 - 1)).sum ≤ U0 + U2 := by
  let C1 : ℕ → ℕ := fun l1 =>
    let m0 := t - M; let m1 := p - l1; let m2 := q - (M + 1 - l1)
    let r0 : Fin 3 := if max m1 m2 < m0 then 0 else if m2 ≤ m1 then 1 else 2
    (m0 - (if r0 = 0 then 2 else 0)) + (m1 - (if r0 = 1 then 2 else 0))
  let C3 : ℕ → ℕ := fun l1 =>
    let m0 := t - M; let m1 := p - l1; let m2 := q - (M + 1 - l1)
    let r0 : Fin 3 := if max m1 m2 < m0 then 0 else if m2 ≤ m1 then 1 else 2
    (m0 - (if r0 = 0 then 2 else 0)) + (m2 - (if r0 = 2 then 2 else 0))
  have hok_lo : (L.drop (M - lo)).sum ≤ C1 lo := by
    dsimp only [C1]; split_ifs at hlo_ok ⊢ <;> omega
  have hok_hi : (L.drop (hi - 1)).sum ≤ C3 hi := by
    dsimp only [C3]; split_ifs at hhi_ok ⊢ <;> omega
  clear hlo_ok hhi_ok
  -- Induct on `hi - lo`: walk `l1` up from `lo` until the last `l1` with `(L.drop (M - l1)).sum ≤ C1 l1`!
  suffices hwalk : ∀ (k a : ℕ), lo ≤ a → a + k = hi → (L.drop (M - a)).sum ≤ C1 a →
      ∃ l1, lo ≤ l1 ∧ l1 ≤ hi ∧ (L.drop (M - l1)).sum ≤ C1 l1 ∧ (L.drop (l1 - 1)).sum ≤ C3 l1 by
    rcases hwalk (hi - lo) lo le_rfl (by omega) hok_lo with ⟨l1, h1, h2, h3, h4⟩
    exact ⟨l1, h1, h2, h3, h4⟩
  intro k
  induction k with
  | zero =>
    intro a ha heq hC1
    have hahi : a = hi := by omega
    subst hahi; exact ⟨a, ha, le_rfl, hC1, hok_hi⟩
  | succ k ih =>
    intro a ha heq hC1
    by_cases hnext : (L.drop (M - (a + 1))).sum ≤ C1 (a + 1)
    · exact ih (a + 1) (by omega) (by omega) hnext
    · refine ⟨a, ha, by omega, hC1, ?_⟩
      by_contra hbad; push Not at hbad hnext
      -- `C1 (a + 1) < (L.drop (M - a - 1)).sum` AND `C3 a < (L.drop (a - 1)).sum`!
      have h1_drop : (L.drop (M - (a + 1))).sum =
          (L.drop (M - a)).sum + L[M - (a + 1)]'(by omega) :=
        list_drop_sum_pred L (by omega) (by omega)
      have h2_drop : (L.drop (M - a)).sum ≤ (L.take (a - 1)).sum := by
        have hlen_eq : M - a = L.length - (a - 1) := by omega
        rw [hlen_eq]; exact list_desc_drop_le_take L (a - 1) hpw (by omega)
      have h3_drop : (L.take (a - 1)).sum + (L.drop (a - 1)).sum = L.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have h4_drop : L[M - (a + 1)]'(by omega) ≤ v0 + 1 := hle _ (List.getElem_mem _)
      have hdrop_add : (L.drop (M - (a + 1))).sum + (L.drop (a - 1)).sum ≤ L.sum + (v0 + 1) := by
        omega
      -- Compare `C1 (a + 1) + C3 a` with `U0 a + L.sum + v0 - 1`!
      have hm_sum : (t - M) + (p - a) + (q - (M + 1 - a)) = L.sum + v0 + 2 := by
        clear * - hM3 hpq hqt htM hlo1 hlo_q hlohi hhi_p hhi_M ha heq hsum; omega
      have hL_pos : 1 ≤ L.sum + v0 := by
        clear * - hbad h3_drop; omega
      have hC_lb : C1 (a + 1) + C3 a ≥
          ((t - M) - (if max (p - a) (q - (M + 1 - a)) < t - M then 2 else 0)) +
          L.sum + v0 - 1 := by
        dsimp only [C1, C3]
        have hm1_step : p - (a + 1) = (p - a) - 1 := by omega
        have hm2_step : q - (M + 1 - (a + 1)) = (q - (M + 1 - a)) + 1 := by omega
        have haux := p2b_3B_k0_C_lb (m0 := t - M) (m1 := p - a) (m2 := q - (M + 1 - a))
          (S := L.sum + v0) (by omega) hL_pos hm_sum
        simpa only [hm1_step, hm2_step, ← add_assoc] using haux
      -- `C1 (a + 1) + C3 a + 2 ≤ L.sum + v0 + 1` forces `U0 a = 0` (`t - M = 0` or `t - M = 2`),
      -- and all elements of `L` equal `v0 + 1`.
      have hU0_0 : (t - M) - (if max (p - a) (q - (M + 1 - a)) < t - M then 2 else 0) = 0 := by
        clear * - hC_lb hbad hnext hdrop_add; omega
      -- Distinguish `t - M = 2` (with `max m1 m2 < 2`) vs `t - M = 0` below.
      have hL_eq_all : (L.drop (M - a)).sum = (L.take (a - 1)).sum ∧
          L[M - a - 1]'(by omega) = v0 + 1 := by
        have hidx : M - (a + 1) = M - a - 1 := by omega
        simp only [hidx] at h1_drop h4_drop hnext
        clear * - h1_drop h2_drop h3_drop h4_drop hC_lb hU0_0 hbad hnext; omega
      -- Every prefix `L[0..M-a-1]` is `≥ L[M-a-1] = v0 + 1`, so `L.sum ≥ (M - a) * (v0 + 1)`;
      -- split on whether `max m1 m2 < t - M` (`t - M = 2`) or not (`t - M = 0`).
      by_cases ht2 : max (p - a) (q - (M + 1 - a)) < t - M
      · have hm0_2 : t - M = 2 := by simp only [ht2, ↓reduceIte] at hU0_0; omega
        have hm1_1 : p - a = 1 := by clear * - ht2 hm0_2 ha heq hhi_p hlo1 hlohi; omega
        have hm2_le1 : q - (M + 1 - a) ≤ 1 := by clear * - ht2 hm0_2; omega
        rcases (by clear * - hm2_le1; omega : q - (M + 1 - a) = 0 ∨ q - (M + 1 - a) = 1) with hm2_0 | hm2_1
        · have hLv1 : L.sum + v0 = 1 := by clear * - hm_sum hm0_2 hm1_1 hm2_0; omega
          have hL_ge_v0 : v0 + 1 ≤ L.sum := by
            have hmem := List.getElem_mem (l := L) (n := M - a - 1) (by omega)
            have := List.le_sum_of_mem hmem
            omega
          have hv0z : v0 = 0 := by omega
          have hL1 : L.sum = 1 := by omega
          have hpos_i : L[M - a - 1]'(by omega) = 1 := by omega
          have hMa1 : M - a - 1 = 0 := by
            by_contra hnz
            have h0 : L[0]'(by omega) ≥ L[M - a - 1]'(by omega) :=
              (List.pairwise_iff_getElem.mp hpw) 0 (M - a - 1) (by omega) (by omega) (by omega)
            have hsum2 : L[0]'(by omega) + L[M - a - 1]'(by omega) ≤ L.sum := by
              have hsum_sp : L.sum = (L.take (M - a - 1)).sum + (L.drop (M - a - 1)).sum := by
                rw [← List.sum_append, List.take_append_drop]
              have h1 : L[0]'(by omega) ≤ (L.take (M - a - 1)).sum :=
                List.le_sum_of_mem (by
                  have : (L.take (M - a - 1))[0]'(by simp; omega) = L[0]'(by omega) := by simp
                  rw [← this]; exact List.getElem_mem _)
              have h2 : L[M - a - 1]'(by omega) ≤ (L.drop (M - a - 1)).sum :=
                List.le_sum_of_mem (by
                  have : (L.drop (M - a - 1))[0]'(by simp; omega) = L[M - a - 1]'(by omega) := by simp
                  rw [← this]; exact List.getElem_mem _)
              omega
            omega
          have ha_eq : a = M - 1 := by omega
          have hd_zero : (L.drop (a - 1)).sum = 0 := by
            have hsp : L = L.take 1 ++ L.drop 1 := (List.take_append_drop 1 L).symm
            have ht1 : (L.take 1).sum = 1 := by
              cases L with | nil => simp at hlen; omega | cons u us => simp at hpos_i hMa1 ⊢; omega
            have hd1 : (L.drop 1).sum = 0 := by rw [hsp, List.sum_append] at hL1; omega
            have hle_d : (L.drop (a - 1)).sum ≤ (L.drop 1).sum := by
              have hsp2 : L.drop 1 = (L.drop 1).take (a - 2) ++ L.drop (a - 1) := by
                have := (List.take_append_drop (a - 2) (L.drop 1)).symm
                simpa [List.drop_drop, (by omega : a - 2 + 1 = a - 1)] using this
              rw [hsp2, List.sum_append]; omega
            omega
          omega
        · -- `m2 = 1`, so `C1 (a+1) = 2` and `C3 a = 1`, `L.sum + v0 = 2`, impossible!
          dsimp only [C1, C3] at hnext hbad
          have hm1' : p - (a + 1) = 0 := by omega
          have hm2' : q - (M + 1 - (a + 1)) = 2 := by omega
          rw [hm0_2, hm1', hm2'] at hnext
          rw [hm0_2, hm1_1, hm2_1] at hbad
          simp at hnext hbad; omega
      · -- Here `t - M = 0`!
        have hm0_0 : t - M = 0 := by simp only [ht2, ↓reduceIte] at hU0_0; omega
        have hM_ge : L.sum + v0 + 2 ≤ M - 1 := by
          clear * - hM3 hpq hqt htM ha heq hhi_p hhi_M hlo_q hm0_0 hm_sum; omega
        have hL_lb : (M - 1) * (v0 + 1) ≤ L.sum := by
          have hper := list_desc_periodic_all_ge L (M - a) (v0 + 1) hpw (by omega) (by omega)
            (by rw [show L.length - (M - a) = a - 1 by omega]; exact hL_eq_all.1)
            (by omega)
          rwa [hlen] at hper
        have hM_mul : M - 1 ≤ (M - 1) * (v0 + 1) := Nat.le_mul_of_pos_right (M - 1) (by omega)
        omega

private lemma p2b_3B_k0_ivt_int_ends {M p q t v0 vh : ℕ} {L_rest : List ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (htM : M ≤ t)
    (hnot3A : M + 2 ≤ p + q)
    (hlen : L_rest.length = M - 2)
    (hvh : vh ≤ v0) (hle : ∀ x ∈ L_rest, x ≤ v0 + 1)
    (hsum : L_rest.sum + vh + v0 + 2 = (t - M) + p + q - (M + 1)) :
    let lo := max 2 (M + 1 - q)
    let hi := min (M - 1) p
    let r0f : ℕ → Fin 3 := fun l1 =>
      let m0 := t - M; let m1 := p - l1; let m2 := q - (M + 1 - l1)
      if max m1 m2 < m0 then 0 else if m2 ≤ m1 then 1 else 2
    let C1 : ℕ → ℕ := fun l1 =>
      let m0 := t - M; let m1 := p - l1; let r0 := r0f l1
      (m0 - (if r0 = 0 then 2 else 0)) + (m1 - (if r0 = 1 then 2 else 0))
    let C3 : ℕ → ℕ := fun l1 =>
      let m0 := t - M; let m2 := q - (M + 1 - l1); let r0 := r0f l1
      (m0 - (if r0 = 0 then 2 else 0)) + (m2 - (if r0 = 2 then 2 else 0))
    let F : ℕ → ℕ := fun l1 =>
      if r0f l1 = 2 then (L_rest.drop (M - 1 - l1)).sum else (L_rest.drop (M - l1)).sum + vh
    let G : ℕ → ℕ := fun l1 =>
      if r0f l1 = 2 then (L_rest.drop (l1 - 1)).sum + vh else (L_rest.drop (l1 - 2)).sum
    F lo ≤ C1 lo ∧ G hi ≤ C3 hi := by
  intro lo hi r0f C1 C3 F G
  have hlohi : lo ≤ hi := by dsimp only [lo, hi]; clear * - hM3 hp2 hpq hnot3A; omega
  constructor
  · by_cases hq_lo : lo = M + 1 - q
    · have hm2z : q - (M + 1 - lo) = 0 := by omega
      have hC1_full : L_rest.sum + vh + v0 ≤ C1 lo := by
        dsimp only [C1, r0f]; rw [hm2z]
        have hm01 : (t - M) + (p - lo) = L_rest.sum + vh + v0 + 2 := by
          dsimp only [lo, hi] at hlohi hq_lo ⊢
          clear * - hM3 hp2 hpq hqt htM hnot3A hsum hq_lo hlohi; omega
        split_ifs <;> omega
      dsimp only [F]; split_ifs
      · have : (L_rest.drop (M - 1 - lo)).sum ≤ L_rest.sum := by
          have := (List.take_append_drop (M - 1 - lo) L_rest).symm
          have hs := congrArg List.sum this; rw [List.sum_append] at hs; omega
        omega
      · have : (L_rest.drop (M - lo)).sum ≤ L_rest.sum := by
          have := (List.take_append_drop (M - lo) L_rest).symm
          have hs := congrArg List.sum this; rw [List.sum_append] at hs; omega
        omega
    · have hlo2 : lo = 2 := by dsimp only [lo] at hq_lo ⊢; omega
      have hdrop0 : (L_rest.drop (M - lo)).sum = 0 := by
        rw [List.drop_eq_nil_of_le (by omega)]; simp
      have hm_sum : (t - M) + (p - 2) + (q - (M - 1)) = L_rest.sum + vh + v0 + 2 := by
        dsimp only [lo, hi] at hlohi hlo2
        clear * - hM3 hp2 hpq hqt htM hnot3A hsum hlo2 hlohi; omega
      have hm2_le : q - (M - 1) ≤ (t - M) + 1 := by omega
      by_cases hr2 : r0f lo = 2
      · have hC1_lb : L_rest.sum + vh + v0 + 1 ≤ 2 * C1 lo := by
          dsimp only [C1, r0f] at hr2 ⊢; rw [hlo2] at hr2 ⊢
          have hsub : M + 1 - 2 = M - 1 := by omega
          rw [hsub] at hr2 ⊢; split_ifs at hr2 ⊢ <;> omega
        have hd1 : (L_rest.drop (M - 1 - lo)).sum ≤ v0 + 1 := by
          have hlen1 : (L_rest.drop (M - 1 - lo)).length = 1 := by simp [hlen]; omega
          cases hd_eq : L_rest.drop (M - 1 - lo) with
          | nil => rw [hd_eq] at hlen1; simp at hlen1
          | cons u us =>
            have hus : us = [] := by
              rw [hd_eq] at hlen1; simp at hlen1; exact hlen1
            subst hus
            have hu : u ∈ L_rest := by
              have : u ∈ L_rest.drop (M - 1 - lo) := by rw [hd_eq]; simp
              exact List.mem_of_mem_drop this
            have := hle u hu; simp; omega
        have hd1_le : (L_rest.drop (M - 1 - lo)).sum ≤ L_rest.sum := by
          have := congrArg List.sum (List.take_append_drop (M - 1 - lo) L_rest)
          rw [List.sum_append] at this; omega
        dsimp only [F]; rw [hr2]; simp only [↓reduceIte]; omega
      · have hC1_lb : L_rest.sum + vh + v0 ≤ 2 * C1 lo + 1 := by
          dsimp only [C1, r0f] at hr2 ⊢; rw [hlo2] at hr2 ⊢
          have hsub : M + 1 - 2 = M - 1 := by omega
          rw [hsub] at hr2 ⊢; split_ifs at hr2 ⊢ <;> omega
        dsimp only [F]; simp only [hr2, ↓reduceIte, hdrop0, zero_add]; omega
  · by_cases hp_hi : hi = p
    · have hm1z : p - hi = 0 := by omega
      have hC3_full : L_rest.sum + vh + v0 ≤ C3 hi := by
        dsimp only [C3, r0f]; rw [hm1z]
        have hm02 : (t - M) + (q - (M + 1 - hi)) = L_rest.sum + vh + v0 + 2 := by
          dsimp only [lo, hi] at hlohi hp_hi ⊢
          clear * - hM3 hp2 hpq hqt htM hnot3A hsum hp_hi hlohi; omega
        split_ifs <;> omega
      dsimp only [G]; split_ifs
      · have : (L_rest.drop (hi - 1)).sum ≤ L_rest.sum := by
          have := congrArg List.sum (List.take_append_drop (hi - 1) L_rest)
          rw [List.sum_append] at this; omega
        omega
      · have : (L_rest.drop (hi - 2)).sum ≤ L_rest.sum := by
          have := congrArg List.sum (List.take_append_drop (hi - 2) L_rest)
          rw [List.sum_append] at this; omega
        omega
    · have hhiM : hi = M - 1 := by dsimp only [hi] at hp_hi ⊢; omega
      have hdrop0 : (L_rest.drop (hi - 1)).sum = 0 := by
        rw [List.drop_eq_nil_of_le (by omega)]; simp
      have hm_sum : (t - M) + (p - (M - 1)) + (q - 2) = L_rest.sum + vh + v0 + 2 := by
        dsimp only [lo, hi] at hlohi hhiM
        clear * - hM3 hp2 hpq hqt htM hnot3A hsum hhiM hlohi; omega
      have hm1_le : p - (M - 1) ≤ (t - M) + 1 := by omega
      have hm2_ge1 : 1 ≤ q - 2 := by clear * - hM3 hpq hnot3A; omega
      by_cases hr2 : r0f hi = 2
      · have hC3_lb : L_rest.sum + vh + v0 ≤ 2 * C3 hi + 1 := by
          dsimp only [C3, r0f] at hr2 ⊢; rw [hhiM] at hr2 ⊢
          have hsub : M + 1 - (M - 1) = 2 := by omega
          rw [hsub] at hr2 ⊢; split_ifs at hr2 ⊢ <;> omega
        dsimp only [G]; simp only [hr2, ↓reduceIte, hdrop0, zero_add]; omega
      · have hC3_lb : L_rest.sum + vh + v0 ≤ 2 * C3 hi := by
          dsimp only [C3, r0f] at hr2 ⊢; rw [hhiM] at hr2 ⊢
          have hsub : M + 1 - (M - 1) = 2 := by omega
          rw [hsub] at hr2 ⊢; split_ifs at hr2 ⊢ <;> omega
        have hd1 : (L_rest.drop (hi - 2)).sum ≤ v0 + 1 := by
          have hlen1 : (L_rest.drop (hi - 2)).length = 1 := by simp [hlen]; omega
          cases hd_eq : L_rest.drop (hi - 2) with
          | nil => rw [hd_eq] at hlen1; simp at hlen1
          | cons u us =>
            have hus : us = [] := by
              rw [hd_eq] at hlen1; simp at hlen1; exact hlen1
            subst hus
            have hu : u ∈ L_rest := by
              have : u ∈ L_rest.drop (hi - 2) := by rw [hd_eq]; simp
              exact List.mem_of_mem_drop this
            have := hle u hu; simp; omega
        have hd1_le : (L_rest.drop (hi - 2)).sum ≤ L_rest.sum := by
          have := congrArg List.sum (List.take_append_drop (hi - 2) L_rest)
          rw [List.sum_append] at this; omega
        dsimp only [G]; simp only [hr2, ↓reduceIte]; omega

private lemma p2b_3B_k0_ivt_int_step_jmp {M p q t v0 vh a : ℕ} {L_rest : List ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (htM : M ≤ t)
    (hpw : List.Pairwise (· ≥ ·) L_rest) (hlen : L_rest.length = M - 2)
    (_hvh : vh ≤ v0 + 1) (hle : ∀ x ∈ L_rest, x ≤ v0 + 1)
    (ha_lo : 2 ≤ a) (ha_q : M + 1 - q ≤ a) (ha_hi : a + 1 ≤ M - 1) (ha_p : a + 1 ≤ p)
    (hm_sum : (t - M) + (p - a) + (q - (M + 1 - a)) = L_rest.sum + vh + v0 + 2)
    (hr_ne : (if max (p - a) (q - (M + 1 - a)) < t - M then (0 : Fin 3)
      else if q - (M + 1 - a) ≤ p - a then 1 else 2) ≠ 2)
    (hr_eq : (if max (p - (a + 1)) (q - (M + 1 - (a + 1))) < t - M then (0 : Fin 3)
      else if q - (M + 1 - (a + 1)) ≤ p - (a + 1) then 1 else 2) = 2)
    (hF_gt : (t - M) + (p - (a + 1)) < (L_rest.drop (M - 2 - a)).sum)
    (hG_gt : ((t - M) - (if max (p - a) (q - (M + 1 - a)) < t - M then 2 else 0)) +
      (q - (M + 1 - a)) < (L_rest.drop (a - 2)).sum) : False := by
  let u := L_rest[M - 2 - a]'(by omega)
  let w := L_rest[a - 2]'(by omega)
  have hu_le : u ≤ v0 + 1 := hle _ (List.getElem_mem _)
  have hw_le : w ≤ v0 + 1 := hle _ (List.getElem_mem _)
  have hF_split : (L_rest.drop (M - 2 - a)).sum = u + (L_rest.drop (M - 1 - a)).sum := by
    have hd : L_rest.drop (M - 2 - a) = u :: L_rest.drop (M - 1 - a) := by
      have hsucc : M - 1 - a = (M - 2 - a) + 1 := by omega
      rw [hsucc, List.drop_eq_getElem_cons]
    rw [hd, List.sum_cons]
  have hG_split : (L_rest.drop (a - 2)).sum = w + (L_rest.drop (a - 1)).sum := by
    have hd : L_rest.drop (a - 2) = w :: L_rest.drop (a - 1) := by
      have hsucc : a - 1 = (a - 2) + 1 := by omega
      rw [hsucc, List.drop_eq_getElem_cons]
    rw [hd, List.sum_cons]
  have hFG_uw : (L_rest.drop (M - 2 - a)).sum + (L_rest.drop (a - 2)).sum ≤ L_rest.sum + u + w := by
    have h1 := list_desc_drop_le_take L_rest (a - 1) hpw (by omega)
    have h2 : (L_rest.take (a - 1)).sum + (L_rest.drop (a - 1)).sum = L_rest.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have h3 : L_rest.length - (a - 1) = M - 1 - a := by omega
    rw [h3] at h1; omega
  have htake_u : (M - 2 - a) * u + (L_rest.drop (M - 2 - a)).sum ≤ L_rest.sum := by
    have hsp : (L_rest.take (M - 2 - a)).sum + (L_rest.drop (M - 2 - a)).sum = L_rest.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hlb : (M - 2 - a) * u ≤ (L_rest.take (M - 2 - a)).sum := by
      have hfn : L_rest.take (M - 2 - a) =
          List.ofFn (fun i : Fin (M - 2 - a) => L_rest[i.val]'(by omega)) := by
        apply List.ext_getElem <;> simp; omega
      rw [hfn, List.sum_ofFn]
      have hle' : ∑ _i : Fin (M - 2 - a), u ≤
          ∑ i : Fin (M - 2 - a), L_rest[i.val]'(by omega) :=
        Finset.sum_le_sum (fun i _ =>
          (List.pairwise_iff_getElem.mp hpw) i.val (M - 2 - a) (by omega) (by omega) i.isLt)
      simpa using hle'
    omega
  have htake_w : (a - 2) * w + (L_rest.drop (a - 2)).sum ≤ L_rest.sum := by
    have hsp : (L_rest.take (a - 2)).sum + (L_rest.drop (a - 2)).sum = L_rest.sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hlb : (a - 2) * w ≤ (L_rest.take (a - 2)).sum := by
      have hfn : L_rest.take (a - 2) =
          List.ofFn (fun i : Fin (a - 2) => L_rest[i.val]'(by omega)) := by
        apply List.ext_getElem <;> simp; omega
      rw [hfn, List.sum_ofFn]
      have hle' : ∑ _i : Fin (a - 2), w ≤
          ∑ i : Fin (a - 2), L_rest[i.val]'(by omega) :=
        Finset.sum_le_sum (fun i _ =>
          (List.pairwise_iff_getElem.mp hpw) i.val (a - 2) (by omega) (by omega) i.isLt)
      simpa using hle'
    omega
  have hm1_s : p - (a + 1) = (p - a) - 1 := by omega
  have hm2_s : q - (M + 1 - (a + 1)) = (q - (M + 1 - a)) + 1 := by omega
  rw [hm1_s, hm2_s] at hr_eq
  rw [hm1_s] at hF_gt
  by_cases hr0 : max (p - a) (q - (M + 1 - a)) < t - M
  · have hF_le : (L_rest.drop (M - 2 - a)).sum ≤ L_rest.sum := by omega
    simp only [hr0, ↓reduceIte] at hG_gt
    clear * - hM3 hp2 hpq hqt htM ha_lo ha_q ha_hi ha_p hm_sum hr0 hr_eq hF_gt hG_gt hF_le hFG_uw hu_le hw_le
    split_ifs at hr_eq <;> omega
  · simp only [hr0, ↓reduceIte] at hr_ne hG_gt
    have hrel : t - M ≤ p - a ∧ q - (M + 1 - a) ≤ p - a ∧ p - a ≤ (q - (M + 1 - a)) + 1 := by
      clear * - hr_ne hr_eq hr0 ha_p ha_q hM3 hpq hqt htM
      split_ifs at hr_ne hr_eq <;> omega
    have hu1 : 1 ≤ u := by
      clear * - hF_gt hG_gt hm_sum hFG_uw hw_le; omega
    have hw1 : 1 ≤ w := by
      clear * - hF_gt hG_gt hm_sum hFG_uw hu_le; omega
    have hM2a_le : M - 2 - a ≤ (M - 2 - a) * u := Nat.le_mul_of_pos_right _ hu1
    have ha2_le : a - 2 ≤ (a - 2) * w := Nat.le_mul_of_pos_right _ hw1
    clear * - hM3 hp2 hpq hqt htM ha_lo ha_q ha_hi ha_p hm_sum hF_gt hG_gt hFG_uw hu_le hw_le
      htake_u htake_w hM2a_le ha2_le
    omega

private lemma p2b_3B_k0_ivt_int_step_nojmp {M p q t v0 vh a : ℕ} {L_rest : List ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (htM : M ≤ t)
    (hpw : List.Pairwise (· ≥ ·) L_rest) (hlen : L_rest.length = M - 2)
    (_hvh : vh ≤ v0 + 1) (hle : ∀ x ∈ L_rest, x ≤ v0 + 1)
    (ha_lo : 2 ≤ a) (ha_q : M + 1 - q ≤ a) (ha_hi : a + 1 ≤ M - 1) (ha_p : a + 1 ≤ p)
    (hm_sum : (t - M) + (p - a) + (q - (M + 1 - a)) = L_rest.sum + vh + v0 + 2)
    (hs_ge1 : 2 ≤ L_rest.sum + vh + v0)
    (hno_jmp : ¬ ((if max (p - a) (q - (M + 1 - a)) < t - M then (0 : Fin 3)
        else if q - (M + 1 - a) ≤ p - a then 1 else 2) ≠ 2 ∧
      (if max (p - (a + 1)) (q - (M + 1 - (a + 1))) < t - M then (0 : Fin 3)
        else if q - (M + 1 - (a + 1)) ≤ p - (a + 1) then 1 else 2) = 2))
    (hnext : (let r1 := if max (p - (a + 1)) (q - (M + 1 - (a + 1))) < t - M then (0 : Fin 3)
        else if q - (M + 1 - (a + 1)) ≤ p - (a + 1) then 1 else 2
      ((t - M) - (if r1 = 0 then 2 else 0)) + ((p - (a + 1)) - (if r1 = 1 then 2 else 0)) <
      if r1 = 2 then (L_rest.drop (M - 1 - (a + 1))).sum
      else (L_rest.drop (M - (a + 1))).sum + vh))
    (hbad : (let r0 := if max (p - a) (q - (M + 1 - a)) < t - M then (0 : Fin 3)
        else if q - (M + 1 - a) ≤ p - a then 1 else 2
      ((t - M) - (if r0 = 0 then 2 else 0)) + ((q - (M + 1 - a)) - (if r0 = 2 then 2 else 0)) <
      if r0 = 2 then (L_rest.drop (a - 1)).sum + vh else (L_rest.drop (a - 2)).sum)) : False := by
  let r0 : Fin 3 := if max (p - a) (q - (M + 1 - a)) < t - M then 0
    else if q - (M + 1 - a) ≤ p - a then 1 else 2
  let r1 : Fin 3 := if max (p - (a + 1)) (q - (M + 1 - (a + 1))) < t - M then 0
    else if q - (M + 1 - (a + 1)) ≤ p - (a + 1) then 1 else 2
  have hm1_s : p - (a + 1) = (p - a) - 1 := by omega
  have hm2_s : q - (M + 1 - (a + 1)) = (q - (M + 1 - a)) + 1 := by omega
  have hmono_r2 : r0 = 2 → r1 = 2 := fun h2 => by
    dsimp only [r0, r1] at h2 ⊢; rw [hm1_s, hm2_s]; split_ifs at h2 ⊢ <;> omega
  have hC_lb : (((t - M) - (if r1 = 0 then 2 else 0)) + ((p - (a + 1)) - (if r1 = 1 then 2 else 0))) +
      (((t - M) - (if r0 = 0 then 2 else 0)) + ((q - (M + 1 - a)) - (if r0 = 2 then 2 else 0))) ≥
      ((t - M) - (if max (p - a) (q - (M + 1 - a)) < t - M then 2 else 0)) +
      L_rest.sum + vh + v0 - 1 := by
    dsimp only [r0, r1]
    have haux := p2b_3B_k0_C_lb (m0 := t - M) (m1 := p - a) (m2 := q - (M + 1 - a))
      (S := L_rest.sum + vh + v0) (by omega) (by omega) hm_sum
    simpa only [hm1_s, hm2_s, ← add_assoc] using haux
  have hdrop_le : ∀ n, n ≤ M - 2 → (L_rest.drop (M - 2 - n)).sum + (L_rest.drop n).sum ≤ L_rest.sum :=
    fun n hn => by
      have h1 := list_desc_drop_le_take L_rest n hpw (by omega)
      have h2 : (L_rest.take n).sum + (L_rest.drop n).sum = L_rest.sum := by
        rw [← List.sum_append, List.take_append_drop]
      rw [hlen] at h1; omega
  have hFG_ub : (if r1 = 2 then (L_rest.drop (M - 1 - (a + 1))).sum
      else (L_rest.drop (M - (a + 1))).sum + vh) +
      (if r0 = 2 then (L_rest.drop (a - 1)).sum + vh else (L_rest.drop (a - 2)).sum) ≤
      L_rest.sum + vh + (v0 + 1) := by
    by_cases ha2 : r0 = 2
    · have ha2' := hmono_r2 ha2
      simp only [ha2, ha2', ↓reduceIte]
      have h1 : (L_rest.drop (M - 1 - (a + 1))).sum =
          (L_rest.drop (M - 1 - a)).sum + L_rest[M - 1 - (a + 1)]'(by clear * - hlen ha_hi ha_lo hM3; omega) :=
        list_drop_sum_pred L_rest (by clear * - hlen ha_hi ha_lo hM3; omega) (by clear * - ha_hi ha_lo hM3; omega)
      have h2 := hdrop_le (a - 1) (by clear * - ha_hi ha_lo hM3; omega)
      have h3 : M - 2 - (a - 1) = M - 1 - a := by clear * - ha_hi ha_lo hM3; omega
      rw [h3] at h2
      have h4 : L_rest[M - 1 - (a + 1)]'(by clear * - hlen ha_hi ha_lo hM3; omega) ≤ v0 + 1 :=
        hle _ (List.getElem_mem _)
      clear * - h1 h2 h4; omega
    · have ha2' : r1 ≠ 2 := fun h => hno_jmp ⟨ha2, h⟩
      simp only [ha2, ha2', ↓reduceIte]
      have h1 : (L_rest.drop (M - (a + 1))).sum =
          (L_rest.drop (M - a)).sum + L_rest[M - (a + 1)]'(by clear * - hlen ha_hi ha_lo hM3; omega) :=
        list_drop_sum_pred L_rest (by clear * - hlen ha_hi ha_lo hM3; omega) (by clear * - ha_hi ha_lo hM3; omega)
      have h2 := hdrop_le (a - 2) (by clear * - ha_hi ha_lo hM3; omega)
      have h3 : M - 2 - (a - 2) = M - a := by clear * - ha_hi ha_lo hM3; omega
      rw [h3] at h2
      have h4 : L_rest[M - (a + 1)]'(by clear * - hlen ha_hi ha_lo hM3; omega) ≤ v0 + 1 :=
        hle _ (List.getElem_mem _)
      clear * - h1 h2 h4; omega
  have hU0_0 : (t - M) - (if max (p - a) (q - (M + 1 - a)) < t - M then 2 else 0) = 0 := by
    change (((t - M) - (if r1 = 0 then 2 else 0)) + ((p - (a + 1)) - (if r1 = 1 then 2 else 0))) <
      (if r1 = 2 then (L_rest.drop (M - 1 - (a + 1))).sum else (L_rest.drop (M - (a + 1))).sum + vh) at hnext
    change (((t - M) - (if r0 = 0 then 2 else 0)) + ((q - (M + 1 - a)) - (if r0 = 2 then 2 else 0))) <
      (if r0 = 2 then (L_rest.drop (a - 1)).sum + vh else (L_rest.drop (a - 2)).sum) at hbad
    clear * - hC_lb hFG_ub hnext hbad; omega
  by_cases ht2 : max (p - a) (q - (M + 1 - a)) < t - M
  · have hm0_2 : t - M = 2 := by simp only [ht2, ↓reduceIte] at hU0_0; clear * - hU0_0 ht2 ha_p; omega
    have hm1_1 : p - a = 1 := by clear * - ht2 hm0_2 ha_p; omega
    have hm2_1 : q - (M + 1 - a) = 1 := by clear * - ht2 hm0_2 hm1_1 hm_sum hs_ge1; omega
    have hr2' : r1 = 2 := by dsimp only [r1]; rw [hm1_s, hm2_s, hm0_2, hm1_1, hm2_1]; simp
    have hr0' : r0 = 0 := by dsimp only [r0]; rw [hm0_2, hm1_1, hm2_1]; simp
    exact hno_jmp ⟨by change r0 ≠ 2; rw [hr0']; decide, hr2'⟩
  · have hm0_0 : t - M = 0 := by simp only [ht2, ↓reduceIte] at hU0_0; clear * - hU0_0; omega
    have hM_ge : L_rest.sum + vh + v0 + 2 ≤ M - 1 := by
      clear * - hM3 hp2 hpq hqt htM ha_lo ha_q ha_hi ha_p hm_sum hm0_0; omega
    have hL_lb : (M - 2) * (v0 + 1) ≤ L_rest.sum := by
      change (((t - M) - (if r1 = 0 then 2 else 0)) + ((p - (a + 1)) - (if r1 = 1 then 2 else 0))) <
        (if r1 = 2 then (L_rest.drop (M - 1 - (a + 1))).sum else (L_rest.drop (M - (a + 1))).sum + vh) at hnext
      change (((t - M) - (if r0 = 0 then 2 else 0)) + ((q - (M + 1 - a)) - (if r0 = 2 then 2 else 0))) <
        (if r0 = 2 then (L_rest.drop (a - 1)).sum + vh else (L_rest.drop (a - 2)).sum) at hbad
      by_cases ha2 : r0 = 2
      · have ha2' := hmono_r2 ha2
        simp only [ha2, ha2', Fin.reduceEq, ↓reduceIte] at hbad hnext hC_lb
        have h1 : (L_rest.drop (M - 1 - (a + 1))).sum =
            (L_rest.drop (M - 1 - a)).sum + L_rest[M - 1 - (a + 1)]'(by clear * - hlen ha_hi ha_lo hM3; omega) :=
          list_drop_sum_pred L_rest (by clear * - hlen ha_hi ha_lo hM3; omega) (by clear * - ha_hi ha_lo hM3; omega)
        have h2 := list_desc_drop_le_take L_rest (a - 1) hpw (by clear * - hlen ha_hi ha_lo hM3; omega)
        have h3 : (L_rest.take (a - 1)).sum + (L_rest.drop (a - 1)).sum = L_rest.sum := by
          rw [← List.sum_append, List.take_append_drop]
        have hlen_eq : L_rest.length - (a - 1) = M - 1 - a := by clear * - hlen ha_hi ha_lo hM3; omega
        rw [hlen_eq] at h2
        have h4 : L_rest[M - 1 - (a + 1)]'(by clear * - hlen ha_hi ha_lo hM3; omega) ≤ v0 + 1 :=
          hle _ (List.getElem_mem _)
        have hper := list_desc_periodic_all_ge L_rest (M - 1 - a) (v0 + 1) hpw
          (by clear * - ha_hi ha_lo hM3; omega) (by clear * - hlen ha_hi ha_lo hM3; omega)
          (by have : L_rest.length - (M - 1 - a) = a - 1 := by clear * - hlen ha_hi ha_lo hM3; omega
              rw [this]; clear * - h1 h2 h3 h4 hC_lb hU0_0 hbad hnext; omega)
          (by have hidx : M - 1 - (a + 1) = M - 1 - a - 1 := by clear * - ha_hi ha_lo hM3; omega
              simp only [hidx] at h1 h4 hnext; clear * - h1 h2 h3 h4 hC_lb hU0_0 hbad hnext; omega)
        rwa [hlen] at hper
      · have ha2' : r1 ≠ 2 := fun h => hno_jmp ⟨ha2, h⟩
        simp only [ha2, ha2', ↓reduceIte] at hbad hnext hC_lb
        have h1 : (L_rest.drop (M - (a + 1))).sum =
            (L_rest.drop (M - a)).sum + L_rest[M - (a + 1)]'(by clear * - hlen ha_hi ha_lo hM3; omega) :=
          list_drop_sum_pred L_rest (by clear * - hlen ha_hi ha_lo hM3; omega) (by clear * - ha_hi ha_lo hM3; omega)
        have h2 := list_desc_drop_le_take L_rest (a - 2) hpw (by clear * - hlen ha_hi ha_lo hM3; omega)
        have h3 : (L_rest.take (a - 2)).sum + (L_rest.drop (a - 2)).sum = L_rest.sum := by
          rw [← List.sum_append, List.take_append_drop]
        have hlen_eq : L_rest.length - (a - 2) = M - a := by clear * - hlen ha_hi ha_lo hM3; omega
        rw [hlen_eq] at h2
        have h4 : L_rest[M - (a + 1)]'(by clear * - hlen ha_hi ha_lo hM3; omega) ≤ v0 + 1 :=
          hle _ (List.getElem_mem _)
        have hper := list_desc_periodic_all_ge L_rest (M - a) (v0 + 1) hpw
          (by clear * - ha_hi ha_lo hM3; omega) (by clear * - hlen ha_hi ha_lo hM3; omega)
          (by have : L_rest.length - (M - a) = a - 2 := by clear * - hlen ha_hi ha_lo hM3; omega
              rw [this]; clear * - h1 h2 h3 h4 hC_lb hU0_0 hbad hnext; omega)
          (by have hidx : M - (a + 1) = M - a - 1 := by clear * - ha_hi ha_lo hM3; omega
              simp only [hidx] at h1 h4 hnext; clear * - h1 h2 h3 h4 hC_lb hU0_0 hbad hnext; omega)
        rwa [hlen] at hper
    have hM_mul : M - 2 ≤ (M - 2) * (v0 + 1) := Nat.le_mul_of_pos_right (M - 2) (by omega)
    clear * - hM3 hM_ge hL_lb hM_mul; omega

private lemma p2b_3B_k0_ivt_int {M p q t v0 vh : ℕ} {L_rest : List ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (htM : M ≤ t)
    (hnot3A : M + 2 ≤ p + q)
    (hpw : List.Pairwise (· ≥ ·) L_rest) (hlen : L_rest.length = M - 2)
    (hvh : vh ≤ v0) (hle : ∀ x ∈ L_rest, x ≤ v0 + 1)
    (hsum : L_rest.sum + vh + v0 + 2 = (t - M) + p + q - (M + 1))
    (hs_ge1 : 2 ≤ L_rest.sum + vh + v0) :
    ∃ l1 : ℕ, 2 ≤ l1 ∧ l1 ≤ M - 1 ∧ M + 1 - q ≤ l1 ∧ l1 ≤ p ∧
      let m0 := t - M; let m1 := p - l1; let m2 := q - (M + 1 - l1)
      let r0 : Fin 3 := if max m1 m2 < m0 then 0 else if m2 ≤ m1 then 1 else 2
      let U0 := m0 - (if r0 = 0 then 2 else 0)
      let U1 := m1 - (if r0 = 1 then 2 else 0)
      let U2 := m2 - (if r0 = 2 then 2 else 0)
      (r0 = 0 ∧
        (((L_rest.drop (M - l1)).sum + vh ≤ U0 + U1 ∧ (L_rest.drop (l1 - 2)).sum ≤ U0 + U2) ∨
        ((L_rest.drop (M - 1 - l1)).sum ≤ U0 + U1 ∧ (L_rest.drop (l1 - 1)).sum + vh ≤ U0 + U2))) ∨
      (r0 = 1 ∧ (L_rest.drop (M - l1)).sum + vh ≤ U0 + U1 ∧ (L_rest.drop (l1 - 2)).sum ≤ U0 + U2) ∨
      (r0 = 2 ∧ (L_rest.drop (M - 1 - l1)).sum ≤ U0 + U1 ∧
        (L_rest.drop (l1 - 1)).sum + vh ≤ U0 + U2) := by
  let lo := max 2 (M + 1 - q)
  let hi := min (M - 1) p
  have hlohi : lo ≤ hi := by dsimp only [lo, hi]; clear * - hM3 hp2 hpq hnot3A; omega
  let r0f : ℕ → Fin 3 := fun l1 =>
    let m0 := t - M; let m1 := p - l1; let m2 := q - (M + 1 - l1)
    if max m1 m2 < m0 then 0 else if m2 ≤ m1 then 1 else 2
  let C1 : ℕ → ℕ := fun l1 =>
    let m0 := t - M; let m1 := p - l1; let r0 := r0f l1
    (m0 - (if r0 = 0 then 2 else 0)) + (m1 - (if r0 = 1 then 2 else 0))
  let C3 : ℕ → ℕ := fun l1 =>
    let m0 := t - M; let m2 := q - (M + 1 - l1); let r0 := r0f l1
    (m0 - (if r0 = 0 then 2 else 0)) + (m2 - (if r0 = 2 then 2 else 0))
  let F : ℕ → ℕ := fun l1 =>
    if r0f l1 = 2 then (L_rest.drop (M - 1 - l1)).sum else (L_rest.drop (M - l1)).sum + vh
  let G : ℕ → ℕ := fun l1 =>
    if r0f l1 = 2 then (L_rest.drop (l1 - 1)).sum + vh else (L_rest.drop (l1 - 2)).sum
  have hends := p2b_3B_k0_ivt_int_ends hM3 hp2 hpq hqt htM hnot3A hlen hvh hle hsum
  suffices hwalk : ∀ (k a : ℕ), lo ≤ a → a + k = hi → F a ≤ C1 a →
      ∃ l1, lo ≤ l1 ∧ l1 ≤ hi ∧ F l1 ≤ C1 l1 ∧ G l1 ≤ C3 l1 by
    rcases hwalk (hi - lo) lo le_rfl (by omega) hends.1 with ⟨l1, h1, h2, h3, h4⟩
    refine ⟨l1, by dsimp only [lo] at h1; omega, by dsimp only [hi] at h2; omega,
      by dsimp only [lo] at h1; omega, by dsimp only [hi] at h2; omega, ?_⟩
    by_cases h0 : max (p - l1) (q - (M + 1 - l1)) < t - M
    · have hr0 : r0f l1 = 0 := by dsimp only [r0f]; rw [if_pos h0]
      dsimp only [F, G, C1, C3] at h3 h4; rw [hr0] at h3 h4
      simp only [Fin.reduceEq, ↓reduceIte] at h3 h4
      refine Or.inl ⟨by rw [if_pos h0], Or.inl ⟨?_, ?_⟩⟩
      · rw [if_pos h0]; simp only [Fin.reduceEq, ↓reduceIte]; exact h3
      · rw [if_pos h0]; simp only [Fin.reduceEq, ↓reduceIte]; exact h4
    · by_cases h1' : q - (M + 1 - l1) ≤ p - l1
      · have hr1 : r0f l1 = 1 := by dsimp only [r0f]; rw [if_neg h0, if_pos h1']
        dsimp only [F, G, C1, C3] at h3 h4; rw [hr1] at h3 h4
        simp only [Fin.reduceEq, ↓reduceIte] at h3 h4
        refine Or.inr (Or.inl ⟨by rw [if_neg h0, if_pos h1'], ?_, ?_⟩)
        · rw [if_neg h0, if_pos h1']; simp only [Fin.reduceEq, ↓reduceIte]; exact h3
        · rw [if_neg h0, if_pos h1']; simp only [Fin.reduceEq, ↓reduceIte]; exact h4
      · have hr2 : r0f l1 = 2 := by dsimp only [r0f]; rw [if_neg h0, if_neg h1']
        dsimp only [F, G, C1, C3] at h3 h4; rw [hr2] at h3 h4
        simp only [Fin.reduceEq, ↓reduceIte] at h3 h4
        refine Or.inr (Or.inr ⟨by rw [if_neg h0, if_neg h1'], ?_, ?_⟩)
        · rw [if_neg h0, if_neg h1']; simp only [Fin.reduceEq, ↓reduceIte]; exact h3
        · rw [if_neg h0, if_neg h1']; simp only [Fin.reduceEq, ↓reduceIte]; exact h4
  intro k
  induction k with
  | zero =>
    intro a ha heq hFa
    have hahi : a = hi := by omega
    subst hahi; exact ⟨hi, ha, le_rfl, hFa, hends.2⟩
  | succ k ih =>
    intro a ha heq hFa
    by_cases hnext : F (a + 1) ≤ C1 (a + 1)
    · exact ih (a + 1) (by omega) (by omega) hnext
    · refine ⟨a, ha, by omega, hFa, ?_⟩
      by_contra hbad; push Not at hbad hnext
      have ha_lo : 2 ≤ a := by dsimp only [lo] at ha; omega
      have ha_q : M + 1 - q ≤ a := by dsimp only [lo] at ha; omega
      have ha_hi : a + 1 ≤ M - 1 := by dsimp only [hi] at heq; omega
      have ha_p : a + 1 ≤ p := by dsimp only [hi] at heq; omega
      have hm_sum : (t - M) + (p - a) + (q - (M + 1 - a)) = L_rest.sum + vh + v0 + 2 := by
        clear * - hM3 hp2 hpq hqt htM hnot3A hsum ha_lo ha_q ha_hi ha_p; omega
      by_cases hjmp : r0f a ≠ 2 ∧ r0f (a + 1) = 2
      · have hF_gt : (t - M) + (p - (a + 1)) < (L_rest.drop (M - 2 - a)).sum := by
          dsimp only [F, C1] at hnext; rw [hjmp.2] at hnext
          have h1 : M - 1 - (a + 1) = M - 2 - a := by omega
          simpa [h1] using hnext
        have hG_gt : ((t - M) - (if max (p - a) (q - (M + 1 - a)) < t - M then 2 else 0)) +
            (q - (M + 1 - a)) < (L_rest.drop (a - 2)).sum := by
          dsimp only [G, C3] at hbad; simp only [hjmp.1, ↓reduceIte] at hbad
          have h0 : (r0f a = 0) ↔ max (p - a) (q - (M + 1 - a)) < t - M := by
            dsimp only [r0f]
            by_cases h : max (p - a) (q - (M + 1 - a)) < t - M
            · rw [if_pos h]; simp [h]
            · rw [if_neg h]; split_ifs <;> simp [h]
          simp only [h0] at hbad; exact hbad
        exact p2b_3B_k0_ivt_int_step_jmp hM3 hp2 hpq hqt htM hpw hlen (by omega) hle ha_lo ha_q ha_hi ha_p
          hm_sum hjmp.1 hjmp.2 hF_gt hG_gt
      · exact p2b_3B_k0_ivt_int_step_nojmp hM3 hp2 hpq hqt htM hpw hlen (by omega) hle ha_lo ha_q ha_hi ha_p
          hm_sum hs_ge1 hjmp hnext hbad

private lemma fin_of_three_list_map {α : Type*} {l₁ l₂ l₃ M : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (a0 : α) (P1 P2 P3 : List α)
    (h1 : P1.length = l₁ - 1) (h2 : P2.length = l₂ - 1) (h3 : P3.length = l₃ - 1) :
    let v : Fin M → α := fun j =>
      if hj : j.val = 0 then a0
      else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
      else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
      else P3[j.val - (l₁ + l₂ - 1)]'(by omega)
    (∀ f : α → ℕ,
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), f (v j)) = (P1.map f).sum ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), f (v j)) = (P2.map f).sum ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), f (v j)) = (P3.map f).sum ∧
      (∑ j : Fin M, f (v j)) = f a0 + (P1.map f).sum + (P2.map f).sum + (P3.map f).sum) ∧
    (∀ (g0 g1 : α → ℕ),
      (List.ofFn (fun j : Fin M => if j.val = 0 then g0 (v j) else g1 (v j)) : Multiset ℕ) =
        g0 a0 ::ₘ ((P1.map g1 : Multiset ℕ) + (P2.map g1 : Multiset ℕ) + (P3.map g1 : Multiset ℕ))) := by
  intro v
  have hMpos : 0 < M := by omega
  constructor
  · intro f
    have hP1 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁), f (v j)) =
        (P1.map f).sum := by
      have hfn : List.ofFn (fun i : Fin (l₁ - 1) => f (P1[i.val]'(by omega))) = P1.map f := by
        apply List.ext_getElem <;> simp [h1]
      rw [← hfn, List.sum_ofFn]
      refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by simp at hj; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j1 hj1 j2 hj2 heq => Fin.ext (by
          simp at hj1 hj2; have := congrArg Fin.val heq; simp at this; omega))
        (fun i _ => ⟨⟨i.val + 1, by omega⟩, by simp; omega, Fin.ext (by simp)⟩)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h0 : j.val ≠ 0 := by omega
          simp [v, h0, hj.2])
    have hP2 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1), f (v j)) =
        (P2.map f).sum := by
      have hfn : List.ofFn (fun i : Fin (l₂ - 1) => f (P2[i.val]'(by omega))) = P2.map f := by
        apply List.ext_getElem <;> simp [h2]
      rw [← hfn, List.sum_ofFn]
      refine Finset.sum_bij (fun j hj => ⟨j.val - l₁, by simp at hj; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j1 hj1 j2 hj2 heq => Fin.ext (by
          simp at hj1 hj2; have := congrArg Fin.val heq; simp at this; omega))
        (fun i _ => ⟨⟨l₁ + i.val, by omega⟩, by simp; omega, Fin.ext (by simp)⟩)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h0 : j.val ≠ 0 := by omega
          have hn1 : ¬ j.val < l₁ := by omega
          simp [v, h0, hn1, hj.2])
    have hP3 : (∑ j ∈ Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val), f (v j)) =
        (P3.map f).sum := by
      have hfn : List.ofFn (fun i : Fin (l₃ - 1) => f (P3[i.val]'(by omega))) = P3.map f := by
        apply List.ext_getElem <;> simp [h3]
      rw [← hfn, List.sum_ofFn]
      refine Finset.sum_bij (fun j hj => ⟨j.val - (l₁ + l₂ - 1), by simp at hj; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j1 hj1 j2 hj2 heq => Fin.ext (by
          simp at hj1 hj2; have := congrArg Fin.val heq; simp at this; omega))
        (fun i _ => ⟨⟨l₁ + l₂ - 1 + i.val, by omega⟩, by simp; omega, Fin.ext (by simp)⟩)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h0 : j.val ≠ 0 := by omega
          have hn1 : ¬ j.val < l₁ := by omega
          have hn2 : ¬ j.val < l₁ + l₂ - 1 := by omega
          simp [v, h0, hn1, hn2])
    have htot : (∑ j : Fin M, f (v j)) =
        f a0 + (P1.map f).sum + (P2.map f).sum + (P3.map f).sum := by
      let S1 := Finset.univ.filter (fun j : Fin M => 1 ≤ j.val ∧ j.val < l₁)
      let S2 := Finset.univ.filter (fun j : Fin M => l₁ ≤ j.val ∧ j.val < l₁ + l₂ - 1)
      let S3 := Finset.univ.filter (fun j : Fin M => l₁ + l₂ - 1 ≤ j.val)
      have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ ha hb => by omega)
      have hd13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr (fun _ _ ha hc => by omega)
      have hd23 : Disjoint S2 S3 := Finset.disjoint_filter.mpr (fun _ _ hb hc => by omega)
      have h0n : (⟨0, hMpos⟩ : Fin M) ∉ S1 ∪ S2 ∪ S3 := by simp [S1, S2, S3]; omega
      have huniv : insert (⟨0, hMpos⟩ : Fin M) (S1 ∪ S2 ∪ S3) = Finset.univ := by
        apply Finset.ext; intro j; simp [S1, S2, S3, Fin.ext_iff]; omega
      rw [← huniv, Finset.sum_insert h0n, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.sum_union hd12, hP1, hP2, hP3]
      simp [v]; omega
    exact ⟨hP1, hP2, hP3, htot⟩
  · intro g0 g1
    have hfn : List.ofFn (fun j : Fin M => if j.val = 0 then g0 (v j) else g1 (v j)) =
        g0 a0 :: (P1.map g1 ++ P2.map g1 ++ P3.map g1) := by
      apply List.ext_getElem
      · simp [h1, h2, h3]; omega
      · intro idx hi1 hi2
        have hidx : idx < M := by simpa using hi1
        cases idx with
        | zero => simp [v]
        | succ n =>
          simp only [List.getElem_ofFn, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
          by_cases hn1 : n + 1 < l₁
          · have hlt : n < (P1.map g1).length := by simp [h1]; omega
            rw [List.getElem_append_left (by simp [h1]; omega), List.getElem_append_left hlt]
            simp [v, hn1]
          · by_cases hn2 : n + 1 < l₁ + l₂ - 1
            · have hlt : n < (P1.map g1 ++ P2.map g1).length := by simp [h1, h2]; omega
              have hge : (P1.map g1).length ≤ n := by simp [h1]; omega
              rw [List.getElem_append_left hlt, List.getElem_append_right hge]
              simp only [v, Nat.succ_ne_zero, hn1, hn2, ↓reduceDIte, List.getElem_map]
              congr 2; simp [h1]; omega
            · have hge : (P1.map g1 ++ P2.map g1).length ≤ n := by simp [h1, h2]; omega
              rw [List.getElem_append_right hge]
              simp only [v, Nat.succ_ne_zero, hn1, hn2, ↓reduceDIte, List.getElem_map]
              congr 2; simp [h1, h2]; omega
    rw [hfn]; simp only [← Multiset.cons_coe, Multiset.coe_add]

private lemma fin_of_three_list_ofFn {α : Type*} {l₁ l₂ l₃ M : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hM : M = l₁ + l₂ + l₃ - 2)
    (a0 : α) (P1 P2 P3 : List α)
    (h1 : P1.length = l₁ - 1) (h2 : P2.length = l₂ - 1) (h3 : P3.length = l₃ - 1) :
    List.ofFn (fun j : Fin M =>
      if hj : j.val = 0 then a0
      else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
      else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
      else P3[j.val - (l₁ + l₂ - 1)]'(by omega)) = a0 :: (P1 ++ P2 ++ P3) := by
  apply List.ext_getElem
  · simp [h1, h2, h3]; omega
  · intro idx hi1 hi2
    have hidx : idx < M := by simpa using hi1
    cases idx with
    | zero => simp
    | succ n =>
      simp only [List.getElem_ofFn, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte]
      by_cases hn1 : n + 1 < l₁
      · rw [List.getElem_append_left (by simp [h1, h2]; omega),
          List.getElem_append_left (by simp [h1]; omega)]
        simp [hn1]
      · by_cases hn2 : n + 1 < l₁ + l₂ - 1
        · rw [List.getElem_append_left (by simp [h1, h2]; omega),
            List.getElem_append_right (by simp [h1]; omega)]
          simp only [hn1, hn2, ↓reduceDIte]; congr 1; simp [h1]; omega
        · rw [List.getElem_append_right (by simp [h1, h2]; omega)]
          simp only [hn1, hn2, ↓reduceDIte]; congr 1; simp [h1, h2]; omega

private lemma p2b_3B_k0_build {d p q t s rb b₁ l₁ l₂ l₃ M : ℕ} {a b c : Multiset ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hMeq : M = l₁ + l₂ + l₃ - 2)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + s + 1) (hm_tot : t + p + q = 2 * M + 1 + s + b₁ + 2)
    (r0 : Fin 3) (j_b2 : Fin M)
    (hjb2 : j_b2.val = 0 ∨ (j_b2.val < l₁ ∧ (r0.val = 0 ∨ r0.val = 1)) ∨
      (l₁ ≤ j_b2.val ∧ j_b2.val < l₁ + l₂ - 1 ∧ (r0.val = 1 ∨ r0.val = 2)) ∨
      (l₁ + l₂ - 1 ≤ j_b2.val ∧ (r0.val = 2 ∨ r0.val = 0)))
    (a0 : ℕ × ℕ) (P1 P2 P3 : List (ℕ × ℕ))
    (hl1P : P1.length = l₁ - 1) (hl2P : P2.length = l₂ - 1) (hl3P : P3.length = l₃ - 1)
    (hF0 : l₁ + l₃ - 1 ≤ t) (hF1 : l₁ + l₂ - 1 ≤ p) (hF2 : l₂ + l₃ - 1 ≤ q)
    (hr0_2 : 2 ≤ (if r0 = 0 then t - (l₁ + l₃ - 1) else if r0 = 1 then p - (l₁ + l₂ - 1) else q - (l₂ + l₃ - 1)))
    (hlp_s : a0.1 + (P1.map Prod.fst).sum + (P2.map Prod.fst).sum + (P3.map Prod.fst).sum = s)
    (hrem_s : a0.2 + (P1.map Prod.snd).sum + (P2.map Prod.snd).sum + (P3.map Prod.snd).sum = b₁)
    (hW1 : (P1.map (fun q => q.1 + q.2)).sum ≤
      (t - (l₁ + l₃ - 1) - (if r0 = 0 then 2 else 0)) + (p - (l₁ + l₂ - 1) - (if r0 = 1 then 2 else 0)))
    (hW2 : (P2.map (fun q => q.1 + q.2)).sum ≤
      (p - (l₁ + l₂ - 1) - (if r0 = 1 then 2 else 0)) + (q - (l₂ + l₃ - 1) - (if r0 = 2 then 2 else 0)))
    (hW3 : (P3.map (fun q => q.1 + q.2)).sum ≤
      (q - (l₂ + l₃ - 1) - (if r0 = 2 then 2 else 0)) + (t - (l₁ + l₃ - 1) - (if r0 = 0 then 2 else 0)))
    (hc_fn : c = (List.ofFn (fun j : Fin M =>
        let q := if hj : j.val = 0 then a0
          else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
          else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
          else P3[j.val - (l₁ + l₂ - 1)]'(by omega)
        (if j.val = 0 then 3 else 2) + (if j = j_b2 then 1 else 0) + 2 * q.1 + q.2) : Multiset ℕ) + {1}) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let m0 := t - (l₁ + l₃ - 1); let m1 := p - (l₁ + l₂ - 1); let m2 := q - (l₂ + l₃ - 1)
  let U0 := m0 - (if r0 = 0 then 2 else 0)
  let U1 := m1 - (if r0 = 1 then 2 else 0)
  let U2 := m2 - (if r0 = 2 then 2 else 0)
  have hmap := fin_of_three_list_map hl₁ hl₂ hl₃ hMeq a0 P1 P2 P3 hl1P hl2P hl3P
  let v : Fin M → ℕ × ℕ := fun j =>
    if hj : j.val = 0 then a0
    else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
    else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
    else P3[j.val - (l₁ + l₂ - 1)]'(by omega)
  have hm_sum : m0 + m1 + m2 = s + b₁ + 2 := by
    dsimp only [m0, m1, m2]; clear * - hl₁ hl₂ hl₃ hMeq hF0 hF1 hF2 hm_tot; omega
  have hU_ok : U0 + U1 + U2 = s + b₁ ∧
      l₁ + l₃ - 1 + (2 * ([] : List ℕ).length + ([] : List ℕ).sum) + (if r0 = 0 then 2 else 0) + U0 = t ∧
      l₁ + l₂ - 1 + (2 * ([] : List ℕ).length + ([] : List ℕ).sum) + (if r0 = 1 then 2 else 0) + U1 = p ∧
      l₂ + l₃ - 1 + (2 * ([] : List ℕ).length + ([] : List ℕ).sum) + (if r0 = 2 then 2 else 0) + U2 = q := by
    fin_cases r0 <;> (
      dsimp only [U0, U1, U2, m0, m1, m2] at hr0_2 ⊢
      simp at hr0_2 ⊢
      clear * - hF0 hF1 hF2 hm_sum hr0_2; omega)
  exact p2b_3B_from_split (ch0 := []) (ch1 := []) (ch2 := []) (sr := s) hl₁ hl₂ hl₃ hMeq ha_eq hb_eq
    (by simp [hrb]) (by simp) r0 j_b2 hjb2 (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun j => (v j).1) (fun j => (v j).2)
    (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega)
    (by simp) (by simp) (by simp) U0 U1 U2 hU_ok.1 hU_ok.2.1 hU_ok.2.2.1 hU_ok.2.2.2
    (by rw [(hmap.1 Prod.fst).2.2.2]; exact hlp_s)
    (by rw [(hmap.1 Prod.snd).2.2.2]; exact hrem_s)
    (by rw [(hmap.1 (fun q => q.1 + q.2)).1]; exact hW1)
    (by rw [(hmap.1 (fun q => q.1 + q.2)).2.1]; exact hW2)
    (by rw [(hmap.1 (fun q => q.1 + q.2)).2.2.1]; exact hW3)
    (by simpa [v] using hc_fn) (by omega)

private lemma p2b_3B_k0_l2_ge2_triple {M p q t s b₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (htM : ¬ M ≤ t)
    (hsb : 1 ≤ s + b₁) (hm_tot : t + p + q = 2 * M + 1 + s + b₁ + 2) :
    ∃ (l1 l2 l3 : ℕ) (r0 : Fin 3),
      1 ≤ l1 ∧ 2 ≤ l2 ∧ 1 ≤ l3 ∧ M = l1 + l2 + l3 - 2 ∧
      l1 + l3 - 1 = t ∧ l1 + l2 - 1 ≤ p ∧ l2 + l3 - 1 ≤ q ∧
      r0 = (if q - (l2 + l3 - 1) ≤ p - (l1 + l2 - 1) then 1 else 2) ∧
      (p - (l1 + l2 - 1) - (if r0 = 1 then 2 else 0)) +
        (q - (l2 + l3 - 1) - (if r0 = 2 then 2 else 0)) = s + b₁ ∧
      2 ≤ (if r0 = 0 then t - (l1 + l3 - 1) else if r0 = 1 then p - (l1 + l2 - 1)
        else q - (l2 + l3 - 1)) ∧
      q - (l2 + l3 - 1) ≤ (l2 - 2) + (l3 - 1) ∧
      p - (l1 + l2 - 1) ≤ (l1 - 1) + (l2 - 2) := by
  obtain ⟨l2, hl2_eq⟩ : ∃ x, x = M + 1 - t := ⟨_, rfl⟩
  obtain ⟨l1_lo, hl1_lo⟩ : ∃ x, x = max 1 (M + 1 - q) := ⟨_, rfl⟩
  obtain ⟨l3_lo, hl3_lo⟩ : ∃ x, x = max 1 (M + 1 - p) := ⟨_, rfl⟩
  obtain ⟨tot13, htot13⟩ : ∃ x, x = M + 2 - l2 := ⟨_, rfl⟩
  have hlo_sum : l1_lo + l3_lo ≤ tot13 := by
    clear * - hM3 hp2 hpq hqt htM hm_tot hl2_eq hl1_lo hl3_lo htot13; omega
  obtain ⟨l1, hl1_eq⟩ : ∃ x, x = max l1_lo (min (tot13 - l3_lo) (tot13 / 2)) := ⟨_, rfl⟩
  obtain ⟨l3, hl3_eq⟩ : ∃ x, x = tot13 - l1 := ⟨_, rfl⟩
  have hl1 : 1 ≤ l1 := by clear * - hl1_lo hl1_eq; omega
  have hl2 : 2 ≤ l2 := by clear * - htM hl2_eq; omega
  have hl3 : 1 ≤ l3 := by clear * - hlo_sum hl1_lo hl3_lo hl1_eq hl3_eq; omega
  have hMeq : M = l1 + l2 + l3 - 2 := by clear * - hM3 htM hl2_eq htot13 hl1_eq hl3_eq hlo_sum hl1_lo hl3_lo; omega
  have hF0 : l1 + l3 - 1 = t := by clear * - hM3 htM hl2_eq htot13 hl1_eq hl3_eq hlo_sum hl1_lo hl3_lo; omega
  have hF1 : l1 + l2 - 1 ≤ p := by clear * - hM3 hp2 hpq hqt htM hlo_sum hl2_eq hl1_lo hl3_lo htot13 hl1_eq; omega
  have hF2 : l2 + l3 - 1 ≤ q := by clear * - hM3 hp2 hpq hqt htM hlo_sum hl2_eq hl1_lo hl3_lo htot13 hl1_eq hl3_eq; omega
  have hms : (p - (l1 + l2 - 1)) + (q - (l2 + l3 - 1)) = s + b₁ + 2 := by
    clear * - hl1 hl2 hl3 hMeq hF0 hF1 hF2 hm_tot; omega
  have hm2_le : q - (l2 + l3 - 1) ≤ (l2 - 2) + (l3 - 1) := by
    clear * - hM3 hp2 hpq hqt htM hm_tot hlo_sum hl2_eq hl1_lo hl3_lo htot13 hl1_eq hl3_eq; omega
  have hm1_le : p - (l1 + l2 - 1) ≤ (l1 - 1) + (l2 - 2) := by
    clear * - hM3 hp2 hpq hqt htM hm_tot hlo_sum hl2_eq hl1_lo hl3_lo htot13 hl1_eq hl3_eq; omega
  refine ⟨l1, l2, l3, if q - (l2 + l3 - 1) ≤ p - (l1 + l2 - 1) then 1 else 2,
    hl1, hl2, hl3, hMeq, hF0, hF1, hF2, rfl, ?_, ?_, hm2_le, hm1_le⟩
  · by_cases h : q - (l2 + l3 - 1) ≤ p - (l1 + l2 - 1) <;>
      (simp only [h, Fin.reduceEq, ↓reduceIte]; clear * - hms hsb h; omega)
  · by_cases h : q - (l2 + l3 - 1) ≤ p - (l1 + l2 - 1) <;>
      (simp only [h, Fin.reduceEq, ↓reduceIte]; clear * - hms hsb h; omega)

private lemma p2b_3B_k0_finish_c0 {d p q t s rb b₁ M c0 lp0 r0_v l₁ l₂ l₃ : ℕ}
    {a b c : Multiset ℕ} {ec_int W : List ℕ} {P : List (ℕ × ℕ)}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hMeq : M = l₁ + l₂ + l₃ - 2)
    (hc0 : 3 ≤ c0) (hc0_4 : 1 ≤ c0 - 3)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + s + 1) (hm_tot : t + p + q = 2 * M + 1 + s + b₁ + 2)
    (hc_eq : c = c0 ::ₘ (ec_int.map (· + 2) : Multiset ℕ) + {1})
    (hP0 : 2 * lp0 + r0_v = c0 - 4)
    (hPm : P.map (fun q => 2 * q.1 + q.2) = ec_int)
    (hr_tot : r0_v + (P.map Prod.snd).sum = b₁)
    (hlp_tot : lp0 + (P.map Prod.fst).sum = s)
    (hWperm : W.Perm (P.map (fun q => q.1 + q.2)))
    (r0 : Fin 3) (L1 L2 L3 : List ℕ)
    (hl1L : L1.length = l₁ - 1) (hl2L : L2.length = l₂ - 1) (hl3L : L3.length = l₃ - 1)
    (hmsW : (L1 : Multiset ℕ) + (L2 : Multiset ℕ) + (L3 : Multiset ℕ) = (W : Multiset ℕ))
    (hF0 : l₁ + l₃ - 1 ≤ t) (hF1 : l₁ + l₂ - 1 ≤ p) (hF2 : l₂ + l₃ - 1 ≤ q)
    (hr0_2 : 2 ≤ (if r0 = 0 then t - (l₁ + l₃ - 1)
      else if r0 = 1 then p - (l₁ + l₂ - 1) else q - (l₂ + l₃ - 1)))
    (hL1 : L1.sum ≤ (t - (l₁ + l₃ - 1) - (if r0 = 0 then 2 else 0)) +
      (p - (l₁ + l₂ - 1) - (if r0 = 1 then 2 else 0)))
    (hL2 : L2.sum ≤ (p - (l₁ + l₂ - 1) - (if r0 = 1 then 2 else 0)) +
      (q - (l₂ + l₃ - 1) - (if r0 = 2 then 2 else 0)))
    (hL3 : L3.sum ≤ (q - (l₂ + l₃ - 1) - (if r0 = 2 then 2 else 0)) +
      (t - (l₁ + l₃ - 1) - (if r0 = 0 then 2 else 0))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hms_raw : (L1 : Multiset ℕ) + (L2 : Multiset ℕ) + (L3 : Multiset ℕ) =
      (P.map (fun q => q.1 + q.2) : Multiset ℕ) :=
    hmsW.trans (Multiset.coe_eq_coe.mpr hWperm)
  rcases list_lift_partition3_map (fun q : ℕ × ℕ => q.1 + q.2) P hms_raw with
    ⟨P1, P2, P3, hP1m, hP2m, hP3m, hPms⟩
  have hl1P : P1.length = l₁ - 1 := by have := congrArg List.length hP1m; simpa [hl1L] using this
  have hl2P : P2.length = l₂ - 1 := by have := congrArg List.length hP2m; simpa [hl2L] using this
  have hl3P : P3.length = l₃ - 1 := by have := congrArg List.length hP3m; simpa [hl3L] using this
  have hmap := fin_of_three_list_map hl₁ hl₂ hl₃ hMeq (lp0, r0_v) P1 P2 P3 hl1P hl2P hl3P
  have hP123_sum : ∀ f : ℕ × ℕ → ℕ,
      (P1.map f).sum + (P2.map f).sum + (P3.map f).sum = (P.map f).sum := fun f => by
    have hm := congrArg (Multiset.map f) hPms
    have hs := congrArg Multiset.sum hm
    simpa [Multiset.map_add, Multiset.sum_add, add_assoc] using hs
  refine p2b_3B_k0_build hl₁ hl₂ hl₃ hMeq ha_eq hdA hb_eq hrb hm_tot r0 ⟨0, by omega⟩ (Or.inl rfl)
    (lp0, r0_v) P1 P2 P3 hl1P hl2P hl3P hF0 hF1 hF2 hr0_2
    (by rw [add_assoc, add_assoc, ← add_assoc (P1.map Prod.fst).sum, hP123_sum Prod.fst]; exact hlp_tot)
    (by rw [add_assoc, add_assoc, ← add_assoc (P1.map Prod.snd).sum, hP123_sum Prod.snd]; exact hr_tot)
    (by rw [hP1m]; exact hL1) (by rw [hP2m]; exact hL2) (by rw [hP3m]; exact hL3) ?_
  have hof := hmap.2 (fun q => 3 + 1 + 2 * q.1 + q.2) (fun q => 2 + 0 + 2 * q.1 + q.2)
  have hof_eq : (List.ofFn (fun j : Fin M =>
      let q := if hj : j.val = 0 then (lp0, r0_v)
        else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
        else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
        else P3[j.val - (l₁ + l₂ - 1)]'(by omega)
      (if j.val = 0 then 3 else 2) + (if j = ⟨0, by omega⟩ then 1 else 0) + 2 * q.1 + q.2) :
      Multiset ℕ) =
      (List.ofFn (fun j : Fin M =>
        let q := if hj : j.val = 0 then (lp0, r0_v)
          else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
          else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
          else P3[j.val - (l₁ + l₂ - 1)]'(by omega)
        if j.val = 0 then 3 + 1 + 2 * q.1 + q.2 else 2 + 0 + 2 * q.1 + q.2) : Multiset ℕ) := by
    congr 1; apply congrArg List.ofFn; funext j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj; simp [hj0]
    · have hj0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h); simp [hj, hj0]
  rw [hof_eq, hof, hc_eq]
  have hms_ec : ((P1.map (fun q => 2 + 0 + 2 * q.1 + q.2) : Multiset ℕ) +
      (P2.map (fun q => 2 + 0 + 2 * q.1 + q.2) : Multiset ℕ) +
      (P3.map (fun q => 2 + 0 + 2 * q.1 + q.2) : Multiset ℕ)) =
      (ec_int.map (· + 2) : Multiset ℕ) := by
    have hm := congrArg (Multiset.map (fun q : ℕ × ℕ => 2 + 0 + 2 * q.1 + q.2)) hPms
    simp only [Multiset.map_add, Multiset.map_coe] at hm
    rw [hm, ← hPm, List.map_map]; congr 1; apply List.map_congr_left
    intro q _; dsimp only [Function.comp_apply]; omega
  rw [hms_ec]; have hc0_eq : 3 + 1 + 2 * lp0 + r0_v = c0 := by omega
  rw [hc0_eq]

private lemma p2b_3B_k0_use_c0 {d p q t s rb b₁ M c0 : ℕ}
    {a b c : Multiset ℕ} {ec_int : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hc0 : 3 ≤ c0)
    (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + s + 1) (hm_tot : t + p + q = 2 * M + 1 + s + b₁ + 2)
    (heclen : ec_int.length = M - 1)
    (hc_eq : c = c0 ::ₘ (ec_int.map (· + 2) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + ec_int.sum = b₁ + 2 * s + 1)
    (hodd_le : (c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length ≤ b₁ + 1)
    (hpar_sum : ((c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length) % 2 = (b₁ + 1) % 2)
    (hc0_4 : 1 ≤ c0 - 3) (hdom : ∀ x ∈ ec_int, x ≤ c0 - 3)
    (hok_odd : (c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length < b₁ + 1 ∨ (c0 - 3) % 2 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hodd_b : (c0 - 4) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length ≤ b₁ := by
    rcases hok_odd with hlt | h1 <;> omega
  rcases p2b_3B_k0_rem_assign (ec0 := c0 - 4) (b₁ := b₁) (s := s) ec_int
    (fun x hx => by have := hdom x hx; omega) (by omega) hodd_b with
    ⟨lp0, r0_v, P, hP0, hPm, hr_tot, hlp_tot, hPle, _⟩
  have hPlen : P.length = M - 1 := by have := congrArg List.length hPm; simpa [heclen] using this
  let v0 := lp0 + r0_v
  let W_raw := P.map (fun q => q.1 + q.2)
  let W := W_raw.mergeSort (· ≥ ·)
  have hWperm : W.Perm W_raw := List.mergeSort_perm W_raw _
  have hWpw : List.Pairwise (· ≥ ·) W := list_mergeSort_ge_pairwise W_raw
  have hWlen : W.length = M - 1 := by rw [hWperm.length_eq]; simp [W_raw, hPlen]
  have hWle : ∀ x ∈ W, x ≤ v0 + 1 := fun x hx => by
    rcases List.mem_map.mp (hWperm.subset hx) with ⟨q, hq, rfl⟩
    exact hPle q hq
  have hWsum : W.sum + v0 = s + b₁ := by
    rw [hWperm.sum_eq]
    have hadd : ∀ L : List (ℕ × ℕ), (L.map (fun q => q.1 + q.2)).sum =
        (L.map Prod.fst).sum + (L.map Prod.snd).sum := fun L => by
      induction L with | nil => simp | cons u us _ => simp; omega
    have := hadd P; dsimp only [W_raw, v0]; omega
  by_cases htM : M ≤ t
  · obtain ⟨lo, hlo⟩ : ∃ x, x = max 1 (M + 1 - q) := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ x, x = min M p := ⟨_, rfl⟩
    have hlohi : lo ≤ hi := by clear * - hM3 hp2 hpq hqt htM hnot3A hlo hhi; omega
    have hlo_ok : (W.drop (M - lo)).sum ≤
        (t - M) + (p - lo) - (if max (p - lo) (q - (M + 1 - lo)) < t - M then 2
          else if p - lo ≥ q - (M + 1 - lo) then 2 else 0) := by
      by_cases h1 : lo = 1
      · rw [h1, List.drop_eq_nil_of_le (by omega)]; simp
      · have hq_lo : lo = M + 1 - q := by clear * - hlo h1; omega
        have hm2z : q - (M + 1 - lo) = 0 := by omega
        have hsum01 : (t - M) + (p - lo) = W.sum + v0 + 2 := by
          clear * - hM3 hp2 hpq hqt htM hnot3A hm_tot hWsum hq_lo hlohi hlo hhi; omega
        have hle_tot : (W.drop (M - lo)).sum ≤ W.sum := by
          have := congrArg List.sum (List.take_append_drop (M - lo) W)
          rw [List.sum_append] at this; omega
        rw [hm2z]; clear * - hsum01 hle_tot; split_ifs <;> omega
    have hhi_ok : (W.drop (hi - 1)).sum ≤
        (t - M) + (q - (M + 1 - hi)) - (if max (p - hi) (q - (M + 1 - hi)) < t - M then 2
          else if p - hi ≥ q - (M + 1 - hi) then 0 else 2) := by
      by_cases hM_hi : hi = M
      · rw [hM_hi, List.drop_eq_nil_of_le (by omega)]; simp
      · have hp_hi : hi = p := by clear * - hhi hM_hi; omega
        have hm1z : p - hi = 0 := by omega
        have hsum02 : (t - M) + (q - (M + 1 - hi)) = W.sum + v0 + 2 := by
          clear * - hM3 hp2 hpq hqt htM hnot3A hm_tot hWsum hp_hi hlohi hlo hhi; omega
        have hle_tot : (W.drop (hi - 1)).sum ≤ W.sum := by
          have := congrArg List.sum (List.take_append_drop (hi - 1) W)
          rw [List.sum_append] at this; omega
        rw [hm1z]; clear * - hsum02 hle_tot; split_ifs <;> omega
    rcases p2b_3B_k0_ivt_l1 hM3 hpq hqt htM (by clear * - hlo; omega) (by clear * - hlo; omega)
      hlohi (by clear * - hhi; omega) (by clear * - hhi; omega) hWpw hWlen hWle
      (by clear * - hm_tot hWsum hM3 htM; omega) hlo_ok hhi_ok with
      ⟨l1, hlo1, hhi1, hmin1, hmin3⟩
    obtain ⟨l3, hl3⟩ : ∃ x, x = M + 1 - l1 := ⟨_, rfl⟩
    let m0 := t - M; let m1 := p - l1; let m2 := q - l3
    let r0 : Fin 3 := if max m1 m2 < m0 then 0 else if m2 ≤ m1 then 1 else 2
    let U0 := m0 - (if r0 = 0 then 2 else 0)
    let U1 := m1 - (if r0 = 1 then 2 else 0)
    let U2 := m2 - (if r0 = 2 then 2 else 0)
    have hms : (t - M) + (p - l1) + (q - l3) = s + b₁ + 2 := by
      clear * - hM3 hp2 hpq hqt htM hlo hhi hlo1 hhi1 hl3 hm_tot; omega
    have hUsum : U0 + U1 + U2 = s + b₁ := by
      dsimp only [U0, U1, U2, r0, m0, m1, m2]; clear * - hms hs1 hb1; split_ifs <;> omega
    rcases list_2bin_pack_ivt W (s1 := l1 - 1) (s3 := l3 - 1) (C1 := U0 + U1) (C3 := U0 + U2)
      (X := v0 + 1) (by clear * - hWlen hlo hhi hlo1 hhi1 hl3; omega) hWle
      (by subst hl3
          have hsub : M + 1 - l1 - 1 = M - l1 := by clear * - hlo hhi hlo1 hhi1; omega
          rw [hsub]; exact hmin1)
      (by subst hl3; exact hmin3)
      (by clear * - hUsum hWsum; omega) with ⟨L1, L3, hl1L, hl3L, hms13, hL1, hL3⟩
    exact p2b_3B_k0_finish_c0 (by clear * - hlo hlo1; omega) le_rfl
      (by clear * - hhi hhi1 hl3; omega) (by clear * - hlo hhi hlo1 hhi1 hl3; omega)
      hc0 hc0_4 ha_eq hdA hb_eq hrb hm_tot hc_eq hP0 hPm hr_tot hlp_tot hWperm
      r0 L1 [] L3 hl1L rfl hl3L (by simpa using hms13)
      (by clear * - hM3 htM hlo hhi hlo1 hhi1 hl3; omega)
      (by clear * - hhi hhi1; omega) (by clear * - hlo hlo1 hl3; omega)
      (by dsimp only [r0, m0, m1, m2]
          have hF0e : l1 + l3 - 1 = M := by clear * - hl3 hlo hhi hlo1 hhi1; omega
          have hF1e : l1 + 1 - 1 = l1 := by omega
          have hF2e : 1 + l3 - 1 = l3 := by clear * - hl3 hhi hhi1; omega
          rw [hF0e, hF1e, hF2e]; clear * - hms hs1 hb1; split_ifs <;> omega)
      (by have hF0e : l1 + l3 - 1 = M := by clear * - hl3 hlo hhi hlo1 hhi1; omega
          simpa [U0, U1, m0, m1, hF0e] using hL1)
      (by simp)
      (by have hF0e : l1 + l3 - 1 = M := by clear * - hl3 hlo hhi hlo1 hhi1; omega
          simpa [U0, U2, m0, m2, hF0e, add_comm] using hL3)
  · rcases p2b_3B_k0_l2_ge2_triple hM3 hp2 hpq hqt htM (by omega) hm_tot with
      ⟨l1, l2, l3, r0, hl1, hl2, hl3, hMeq, hF0, hF1, hF2, hr0_def, hUsum, hr0_2, hm2_le, hm1_le⟩
    let U1 := p - (l1 + l2 - 1) - (if r0 = 1 then 2 else 0)
    let U2 := q - (l2 + l3 - 1) - (if r0 = 2 then 2 else 0)
    rcases s3_pack3_greedy W (s1 := l1 - 1) (s2 := l2 - 1) (s3 := l3 - 1)
      (C1 := U1) (C2 := U1 + U2) (C3 := U2) (X := v0 + 1)
      hWpw (by clear * - hWlen hl1 hl2 hl3 hMeq; omega) hWle
      (by clear * - hWsum hUsum; omega) (by clear * - hWsum hUsum; omega) (by clear * - hWsum hUsum; omega)
      (Or.inr (by dsimp only [U1, U2] at hUsum ⊢; clear * - hWsum hUsum hm2_le; omega))
      (Or.inr (by clear * - hWsum hUsum; omega))
      (Or.inr (by dsimp only [U1, U2] at hUsum ⊢; clear * - hWsum hUsum hm1_le; omega)) with
      ⟨L1, L2, L3, hl1L, hl2L, hl3L, hmsW, hL1, hL2, hL3⟩
    exact p2b_3B_k0_finish_c0 hl1 (by omega) hl3 hMeq hc0 hc0_4 ha_eq hdA hb_eq hrb hm_tot hc_eq
      hP0 hPm hr_tot hlp_tot hWperm r0 L1 L2 L3 hl1L hl2L hl3L hmsW
      (by omega) hF1 hF2 hr0_2
      (by simpa [U1, hF0] using hL1)
      (by simpa [U1, U2] using hL2)
      (by simpa [U2, hF0] using hL3)

private lemma p2b_3B_k0_finish_int_c {l₁ l₂ l₃ M c0 lp0 r0_v h_idx : ℕ}
    {ec_int : List ℕ} {P P_rest Q1 Q2 Q3 : List (ℕ × ℕ)} {ph : ℕ × ℕ} {b_host : Fin 3}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hMeq : M = l₁ + l₂ + l₃ - 2)
    (hc0 : 3 ≤ c0) (hh : h_idx < ec_int.length) (hpos_h : 1 ≤ ec_int[h_idx]'hh)
    (hP0 : 2 * lp0 + r0_v = c0 - 3)
    (hPm : P.map (fun q => 2 * q.1 + q.2) = ec_int.set h_idx (ec_int[h_idx]'hh - 1))
    (hidx_P : h_idx < P.length) (hph_eq_get : ph = P[h_idx]'hidx_P)
    (hPr_eq : P_rest = P.eraseIdx h_idx)
    (hQms : (Q1 : Multiset (ℕ × ℕ)) + (Q2 : Multiset (ℕ × ℕ)) + (Q3 : Multiset (ℕ × ℕ)) =
      (P_rest : Multiset (ℕ × ℕ)))
    (hb : (b_host = 0 ∧ 2 ≤ l₁) ∨ (b_host = 1 ∧ 2 ≤ l₂) ∨ (b_host = 2 ∧ 2 ≤ l₃))
    (hQ1 : Q1.length = l₁ - 1 - (if b_host = 0 then 1 else 0))
    (hQ2 : Q2.length = l₂ - 1 - (if b_host = 1 then 1 else 0))
    (_hQ3 : Q3.length = l₃ - 1 - (if b_host = 2 then 1 else 0))
    (P1 P2 P3 : List (ℕ × ℕ))
    (hP1 : P1 = if b_host = 0 then ph :: Q1 else Q1)
    (hP2 : P2 = if b_host = 1 then ph :: Q2 else Q2)
    (hP3 : P3 = if b_host = 2 then ph :: Q3 else Q3)
    (hl1P : P1.length = l₁ - 1) (hl2P : P2.length = l₂ - 1) (hl3P : P3.length = l₃ - 1)
    (j_b2 : Fin M)
    (hj_b2 : j_b2.val = if b_host = 0 then 1 else if b_host = 1 then l₁ else l₁ + l₂ - 1) :
    (List.ofFn (fun j : Fin M =>
      let q := if hj : j.val = 0 then (lp0, r0_v)
        else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
        else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
        else P3[j.val - (l₁ + l₂ - 1)]'(by omega)
      (if j.val = 0 then 3 else 2) + (if j = j_b2 then 1 else 0) + 2 * q.1 + q.2) : Multiset ℕ) =
    c0 ::ₘ (ec_int.map (· + 2) : Multiset ℕ) := by
  let f : ℕ × ℕ → ℕ := fun q => 2 + 2 * q.1 + q.2
  let v : Fin M → ℕ × ℕ := fun j =>
    if hj : j.val = 0 then (lp0, r0_v)
    else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
    else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
    else P3[j.val - (l₁ + l₂ - 1)]'(by omega)
  have hv_ofFn : List.ofFn v = (lp0, r0_v) :: (P1 ++ P2 ++ P3) :=
    fin_of_three_list_ofFn hl₁ hl₂ hl₃ hMeq (lp0, r0_v) P1 P2 P3 hl1P hl2P hl3P
  let g : Fin M → ℕ := fun j => (if j.val = 0 then 3 else 2) + 2 * (v j).1 + (v j).2
  have hg_ofFn : List.ofFn g = (3 + 2 * lp0 + r0_v) :: (P1 ++ P2 ++ P3).map f := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_cons, List.length_map, List.length_append, hl1P, hl2P, hl3P]
      clear * - hl₁ hl₂ hl₃ hMeq; omega
    · intro idx hi1 hi2
      have hidx : idx < M := by simpa only [List.length_ofFn] using hi1
      cases idx with
      | zero => simp [g, v]
      | succ n =>
        have hn' : n < (P1 ++ P2 ++ P3).length := by
          simp only [List.length_append, hl1P, hl2P, hl3P]; clear * - hl₁ hl₂ hl₃ hMeq hidx; omega
        have hget := congrArg (fun L => L[n + 1]?) hv_ofFn
        simp only [List.getElem?_ofFn, hidx, ↓reduceDIte, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hn'] at hget
        have hveq : v ⟨n + 1, hidx⟩ = (P1 ++ P2 ++ P3)[n]'hn' := Option.some.inj hget
        simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_map, g, f,
          Nat.succ_ne_zero, ↓reduceIte, hveq]
  have hjb2_pos : 1 ≤ j_b2.val := by
    rcases hb with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · simp only [hj_b2, he, ↓reduceIte]; exact le_rfl
    · simp only [hj_b2, he, Fin.reduceEq, ↓reduceIte]; exact hl₁
    · simp only [hj_b2, he, Fin.reduceEq, ↓reduceIte]; clear * - hl₁ hl₂; omega
  have hfn_set : List.ofFn (fun j : Fin M =>
      (if j.val = 0 then 3 else 2) + (if j = j_b2 then 1 else 0) + 2 * (v j).1 + (v j).2) =
      (List.ofFn g).set j_b2.val (g j_b2 + 1) := by
    apply List.ext_getElem
    · simp
    · intro idx hi1 hi2
      have hidx : idx < M := by simpa only [List.length_ofFn] using hi1
      by_cases he : idx = j_b2.val
      · have hje : (⟨idx, hidx⟩ : Fin M) = j_b2 := Fin.ext he
        subst he
        simp only [List.getElem_ofFn, List.getElem_set_self, hje, ↓reduceIte, g]
        omega
      · have hjne : (⟨idx, hidx⟩ : Fin M) ≠ j_b2 := fun h => he (congrArg Fin.val h)
        simp only [List.getElem_ofFn, List.getElem_set_ne (Ne.symm he), hjne, ↓reduceIte, add_zero, g]
  have hv_jb2 : v j_b2 = ph := by
    have hidx : j_b2.val - 1 < (P1 ++ P2 ++ P3).length := by
      simp only [List.length_append, hl1P, hl2P, hl3P]; clear * - hl₁ hl₂ hl₃ hMeq hjb2_pos j_b2; omega
    have hget := congrArg (fun L => L[j_b2.val]?) hv_ofFn
    simp only [List.getElem?_ofFn, j_b2.isLt, ↓reduceDIte] at hget
    have hrhs : ((lp0, r0_v) :: (P1 ++ P2 ++ P3))[j_b2.val]? = some ((P1 ++ P2 ++ P3)[j_b2.val - 1]'hidx) := by
      conv_lhs => rw [show j_b2.val = (j_b2.val - 1) + 1 from by omega]
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hidx]
    rw [hrhs] at hget
    have hveq : v j_b2 = (P1 ++ P2 ++ P3)[j_b2.val - 1]'hidx := Option.some.inj hget
    rw [hveq]
    rcases hb with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · simp only [hj_b2, hP1, he, ↓reduceIte, Nat.sub_self, List.cons_append, List.getElem_cons_zero]
    · have hlen1 : Q1.length = l₁ - 1 := by simp only [hQ1, he, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      have hval : j_b2.val - 1 = Q1.length := by simp only [hj_b2, he, Fin.reduceEq, ↓reduceIte, hlen1]
      simp only [hP1, hP2, he, Fin.reduceEq, ↓reduceIte, List.append_assoc, List.cons_append, hval]
      rw [List.getElem_append_right le_rfl]; simp
    · have hlen1 : Q1.length = l₁ - 1 := by simp only [hQ1, he, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      have hlen2 : Q2.length = l₂ - 1 := by simp only [hQ2, he, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      have hval : j_b2.val - 1 = (Q1 ++ Q2).length := by
        simp only [hj_b2, he, Fin.reduceEq, ↓reduceIte, List.length_append, hlen1, hlen2]; clear * - hl₁ hl₂; omega
      simp only [hP1, hP2, hP3, he, Fin.reduceEq, ↓reduceIte, hval]
      rw [List.getElem_append_right le_rfl]; simp
  have hg_jb2 : g j_b2 + 1 = 3 + 2 * ph.1 + ph.2 := by
    have hne : j_b2.val ≠ 0 := by omega
    simp only [g, hne, ↓reduceIte, hv_jb2]; omega
  have hset_app : ∀ (A B : List ℕ) (x y : ℕ), (A ++ x :: B).set A.length y = A ++ y :: B := by
    intro A; induction A with | nil => intros; rfl | cons a as ih => intros; simp [ih]
  have htail_perm : (((P1 ++ P2 ++ P3).map f).set (j_b2.val - 1) (3 + 2 * ph.1 + ph.2)).Perm
      ((3 + 2 * ph.1 + ph.2) :: (Q1 ++ Q2 ++ Q3).map f) := by
    rcases hb with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · simp only [hj_b2, hP1, hP2, hP3, he, Fin.reduceEq, ↓reduceIte, Nat.sub_self,
        List.cons_append, List.map_cons, List.set_cons_zero]
      exact List.Perm.refl _
    · have hlen1 : (Q1.map f).length = l₁ - 1 := by
        simp only [List.length_map, hQ1, he, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      have hval : j_b2.val - 1 = (Q1.map f).length := by
        simp only [hj_b2, he, Fin.reduceEq, ↓reduceIte, hlen1]
      simp only [hP1, hP2, hP3, he, Fin.reduceEq, ↓reduceIte, hval]
      rw [List.append_assoc, List.cons_append, List.map_append, List.map_cons, hset_app]
      simpa only [← List.map_append, List.append_assoc] using
        (List.perm_middle (l₁ := Q1.map f) (l₂ := (Q2 ++ Q3).map f) (a := 3 + 2 * ph.1 + ph.2))
    · have hlen1 : Q1.length = l₁ - 1 := by simp only [hQ1, he, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      have hlen2 : Q2.length = l₂ - 1 := by simp only [hQ2, he, Fin.reduceEq, ↓reduceIte, Nat.sub_zero]
      have hval : j_b2.val - 1 = ((Q1 ++ Q2).map f).length := by
        simp only [hj_b2, he, Fin.reduceEq, ↓reduceIte, List.length_map, List.length_append, hlen1, hlen2]
        clear * - hl₁ hl₂; omega
      simp only [hP1, hP2, hP3, he, Fin.reduceEq, ↓reduceIte, hval]
      rw [List.map_append (l₁ := Q1 ++ Q2), List.map_cons, hset_app]
      simpa only [← List.map_append] using
        (List.perm_middle (l₁ := (Q1 ++ Q2).map f) (l₂ := Q3.map f) (a := 3 + 2 * ph.1 + ph.2))
  have hQ_ec : ((Q1 ++ Q2 ++ Q3).map f : Multiset ℕ) = (P_rest.map f : Multiset ℕ) := by
    have hm := congrArg (Multiset.map f) hQms
    simp only [Multiset.coe_add, Multiset.map_coe] at hm
    exact hm
  have hph_eq : 3 + 2 * ph.1 + ph.2 = ec_int[h_idx]'hh + 2 := by
    have h1 := congrArg (fun L => L[h_idx]?) hPm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx_P, List.getElem?_set_self hh,
      Option.map_some, Option.some.injEq] at h1
    rw [← hph_eq_get] at h1
    clear * - h1 hpos_h; omega
  have hec_perm : ((ec_int[h_idx]'hh + 2) :: P_rest.map f).Perm (ec_int.map (· + 2)) := by
    have h1 : P_rest.map f = (ec_int.eraseIdx h_idx).map (· + 2) := by
      have hset_er : (ec_int.set h_idx (ec_int[h_idx]'hh - 1)).eraseIdx h_idx =
          ec_int.eraseIdx h_idx := by
        rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ]
        have ht : (ec_int.set h_idx (ec_int[h_idx]'hh - 1)).take h_idx = ec_int.take h_idx := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_take]
            rw [List.getElem_set_ne (by simp at h2; omega)]
        have hd : (ec_int.set h_idx (ec_int[h_idx]'hh - 1)).drop (h_idx + 1) =
            ec_int.drop (h_idx + 1) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_drop]
            rw [List.getElem_set_ne (by omega)]
        rw [ht, hd]
      have hPm_er : (P.eraseIdx h_idx).map (fun q => 2 * q.1 + q.2) =
          (ec_int.set h_idx (ec_int[h_idx]'hh - 1)).eraseIdx h_idx := by
        have hme : ∀ (L : List (ℕ × ℕ)) (i : ℕ),
            (L.eraseIdx i).map (fun q => 2 * q.1 + q.2) =
            (L.map (fun q => 2 * q.1 + q.2)).eraseIdx i := fun L => by
          induction L with
          | nil => intro _; rfl
          | cons u us ih => intro i; cases i <;> simp [ih]
        rw [hme, hPm]
      rw [hPr_eq, ← hset_er, ← hPm_er, List.map_map]
      apply List.map_congr_left; intro q _; dsimp only [f, Function.comp_apply]; omega
    rw [h1]
    have h2 : ec_int.map (· + 2) = (ec_int.take h_idx).map (· + 2) ++
        (ec_int[h_idx]'hh + 2) :: (ec_int.drop (h_idx + 1)).map (· + 2) := by
      have htd : ec_int.take h_idx ++ ec_int[h_idx]'hh :: ec_int.drop (h_idx + 1) = ec_int := by
        rw [← List.drop_eq_getElem_cons hh, List.take_append_drop]
      have := congrArg (List.map (· + 2)) htd
      simpa only [List.map_append, List.map_cons] using this.symm
    rw [h2, List.eraseIdx_eq_take_drop_succ, List.map_append]
    exact List.perm_middle.symm
  change ((List.ofFn (fun j : Fin M =>
      (if j.val = 0 then 3 else 2) + (if j = j_b2 then 1 else 0) + 2 * (v j).1 + (v j).2) : List ℕ) : Multiset ℕ) = _
  rw [hfn_set, hg_ofFn, hg_jb2]
  have hset_succ : ((3 + 2 * lp0 + r0_v) :: (P1 ++ P2 ++ P3).map f).set j_b2.val (3 + 2 * ph.1 + ph.2) =
      (3 + 2 * lp0 + r0_v) :: ((P1 ++ P2 ++ P3).map f).set (j_b2.val - 1) (3 + 2 * ph.1 + ph.2) := by
    conv_lhs => rw [show j_b2.val = (j_b2.val - 1) + 1 from by omega]
    rfl
  have hc0_eq : 3 + 2 * lp0 + r0_v = c0 := by clear * - hc0 hP0; omega
  rw [hset_succ, hc0_eq, ← Multiset.cons_coe, Multiset.coe_eq_coe.mpr htail_perm,
    ← Multiset.cons_coe, hQ_ec, hph_eq, Multiset.cons_coe, Multiset.coe_eq_coe.mpr hec_perm]

private lemma p2b_3B_k0_finish_int {d p q t s rb b₁ M c0 lp0 r0_v l₁ l₂ l₃ : ℕ}
    {a b c : Multiset ℕ} {ec_int W : List ℕ} {P P_rest : List (ℕ × ℕ)} {ph : ℕ × ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hMeq : M = l₁ + l₂ + l₃ - 2)
    (hc0 : 3 ≤ c0)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + s + 1) (hm_tot : t + p + q = 2 * M + 1 + s + b₁ + 2)
    (hc_eq : c = c0 ::ₘ (ec_int.map (· + 2) : Multiset ℕ) + {1})
    (h_idx : ℕ) (hh : h_idx < ec_int.length) (hpos_h : 1 ≤ ec_int[h_idx]'hh)
    (hP0 : 2 * lp0 + r0_v = c0 - 3)
    (hPm : P.map (fun q => 2 * q.1 + q.2) = ec_int.set h_idx (ec_int[h_idx]'hh - 1))
    (hr_tot : r0_v + (P.map Prod.snd).sum = b₁)
    (hlp_tot : lp0 + (P.map Prod.fst).sum = s)
    (_hPlen : P.length = M - 1) (hidx_P : h_idx < P.length)
    (hph_eq_get : ph = P[h_idx]'hidx_P) (hPr_eq : P_rest = P.eraseIdx h_idx)
    (hP_perm : (ph :: P_rest).Perm P)
    (hWperm : W.Perm (P_rest.map (fun q => q.1 + q.2)))
    (r0 b_host : Fin 3)
    (hb_touch : (b_host = 0 ∧ 2 ≤ l₁ ∧ (r0.val = 0 ∨ r0.val = 1)) ∨
      (b_host = 1 ∧ 2 ≤ l₂ ∧ (r0.val = 1 ∨ r0.val = 2)) ∨
      (b_host = 2 ∧ 2 ≤ l₃ ∧ (r0.val = 2 ∨ r0.val = 0)))
    (R1 R2 R3 : List ℕ)
    (hl1R : R1.length = l₁ - 1 - (if b_host = 0 then 1 else 0))
    (hl2R : R2.length = l₂ - 1 - (if b_host = 1 then 1 else 0))
    (hl3R : R3.length = l₃ - 1 - (if b_host = 2 then 1 else 0))
    (hmsW : (R1 : Multiset ℕ) + (R2 : Multiset ℕ) + (R3 : Multiset ℕ) = (W : Multiset ℕ))
    (hF0 : l₁ + l₃ - 1 ≤ t) (hF1 : l₁ + l₂ - 1 ≤ p) (hF2 : l₂ + l₃ - 1 ≤ q)
    (hr0_2 : 2 ≤ (if r0 = 0 then t - (l₁ + l₃ - 1)
      else if r0 = 1 then p - (l₁ + l₂ - 1) else q - (l₂ + l₃ - 1)))
    (hR1 : R1.sum + (if b_host = 0 then ph.1 + ph.2 else 0) ≤
      (t - (l₁ + l₃ - 1) - (if r0 = 0 then 2 else 0)) +
      (p - (l₁ + l₂ - 1) - (if r0 = 1 then 2 else 0)))
    (hR2 : R2.sum + (if b_host = 1 then ph.1 + ph.2 else 0) ≤
      (p - (l₁ + l₂ - 1) - (if r0 = 1 then 2 else 0)) +
      (q - (l₂ + l₃ - 1) - (if r0 = 2 then 2 else 0)))
    (hR3 : R3.sum + (if b_host = 2 then ph.1 + ph.2 else 0) ≤
      (q - (l₂ + l₃ - 1) - (if r0 = 2 then 2 else 0)) +
      (t - (l₁ + l₃ - 1) - (if r0 = 0 then 2 else 0))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hms_raw : (R1 : Multiset ℕ) + (R2 : Multiset ℕ) + (R3 : Multiset ℕ) =
      (P_rest.map (fun q => q.1 + q.2) : Multiset ℕ) :=
    hmsW.trans (Multiset.coe_eq_coe.mpr hWperm)
  rcases list_lift_partition3_map (fun q : ℕ × ℕ => q.1 + q.2) P_rest hms_raw with
    ⟨Q1, Q2, Q3, hQ1m, hQ2m, hQ3m, hQms⟩
  let P1 : List (ℕ × ℕ) := if b_host = 0 then ph :: Q1 else Q1
  let P2 : List (ℕ × ℕ) := if b_host = 1 then ph :: Q2 else Q2
  let P3 : List (ℕ × ℕ) := if b_host = 2 then ph :: Q3 else Q3
  have hjb2_0 : b_host = 0 → 1 < M := fun h => by
    rcases hb_touch with ⟨_, h2, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
    · clear * - hl₁ hl₂ hl₃ hMeq h2; omega
    · exact absurd (h.symm.trans he) (by decide)
    · exact absurd (h.symm.trans he) (by decide)
  have hjb2_1 : b_host = 1 → l₁ < M := fun h => by
    rcases hb_touch with ⟨he, _, _⟩ | ⟨_, h2, _⟩ | ⟨he, _, _⟩
    · exact absurd (h.symm.trans he) (by decide)
    · clear * - hl₁ hl₂ hl₃ hMeq h2; omega
    · exact absurd (h.symm.trans he) (by decide)
  have hjb2_2 : b_host ≠ 0 → b_host ≠ 1 → l₁ + l₂ - 1 < M := fun h0 h1 => by
    rcases hb_touch with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨_, h2, _⟩
    · exact absurd he h0
    · exact absurd he h1
    · clear * - hl₁ hl₂ hl₃ hMeq h2; omega
  let j_b2 : Fin M :=
    if h0 : b_host = 0 then ⟨1, hjb2_0 h0⟩
    else if h1 : b_host = 1 then ⟨l₁, hjb2_1 h1⟩
    else ⟨l₁ + l₂ - 1, hjb2_2 h0 h1⟩
  have hq1 : Q1.length = R1.length := by have := congrArg List.length hQ1m; simpa using this
  have hq2 : Q2.length = R2.length := by have := congrArg List.length hQ2m; simpa using this
  have hq3 : Q3.length = R3.length := by have := congrArg List.length hQ3m; simpa using this
  have hl1P : P1.length = l₁ - 1 := by
    dsimp only [P1]
    rcases hb_touch with ⟨he, h2, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
    · simp only [he, ↓reduceIte, List.length_cons, hq1, hl1R]; clear * - hl₁ h2; omega
    · simp only [he, Fin.reduceEq, ↓reduceIte, hq1, hl1R, Nat.sub_zero]
    · simp only [he, Fin.reduceEq, ↓reduceIte, hq1, hl1R, Nat.sub_zero]
  have hl2P : P2.length = l₂ - 1 := by
    dsimp only [P2]
    rcases hb_touch with ⟨he, _, _⟩ | ⟨he, h2, _⟩ | ⟨he, _, _⟩
    · simp only [he, Fin.reduceEq, ↓reduceIte, hq2, hl2R, Nat.sub_zero]
    · simp only [he, ↓reduceIte, List.length_cons, hq2, hl2R]; clear * - hl₂ h2; omega
    · simp only [he, Fin.reduceEq, ↓reduceIte, hq2, hl2R, Nat.sub_zero]
  have hl3P : P3.length = l₃ - 1 := by
    dsimp only [P3]
    rcases hb_touch with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, h2, _⟩
    · simp only [he, Fin.reduceEq, ↓reduceIte, hq3, hl3R, Nat.sub_zero]
    · simp only [he, Fin.reduceEq, ↓reduceIte, hq3, hl3R, Nat.sub_zero]
    · simp only [he, ↓reduceIte, List.length_cons, hq3, hl3R]; clear * - hl₃ h2; omega
  have hjb2_t : j_b2.val = 0 ∨ (j_b2.val < l₁ ∧ (r0.val = 0 ∨ r0.val = 1)) ∨
      (l₁ ≤ j_b2.val ∧ j_b2.val < l₁ + l₂ - 1 ∧ (r0.val = 1 ∨ r0.val = 2)) ∨
      (l₁ + l₂ - 1 ≤ j_b2.val ∧ (r0.val = 2 ∨ r0.val = 0)) := by
    rcases hb_touch with ⟨h, h2, ht⟩ | ⟨h, h2, ht⟩ | ⟨h, h2, ht⟩
    · exact Or.inr (Or.inl ⟨by simp [j_b2, h]; omega, ht⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp [j_b2, h], by simp [j_b2, h]; omega, ht⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp [j_b2, h], ht⟩))
  have hP123_ms : (P1 : Multiset (ℕ × ℕ)) + (P2 : Multiset (ℕ × ℕ)) + (P3 : Multiset (ℕ × ℕ)) =
      (P : Multiset (ℕ × ℕ)) := by
    have h1 : (ph ::ₘ (P_rest : Multiset (ℕ × ℕ))) = (P : Multiset (ℕ × ℕ)) :=
      Multiset.coe_eq_coe.mpr hP_perm
    rw [← h1, ← hQms]
    rcases hb_touch with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
    · simp only [P1, P2, P3, he, Fin.reduceEq, ↓reduceIte, ← Multiset.cons_coe, Multiset.cons_add]
    · simp only [P1, P2, P3, he, Fin.reduceEq, ↓reduceIte, ← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    · simp only [P1, P2, P3, he, Fin.reduceEq, ↓reduceIte, ← Multiset.cons_coe, Multiset.add_cons]
  have hP123_sum : ∀ f : ℕ × ℕ → ℕ,
      (P1.map f).sum + (P2.map f).sum + (P3.map f).sum = (P.map f).sum := fun f => by
    have hm := congrArg (Multiset.map f) hP123_ms
    have hs := congrArg Multiset.sum hm
    simpa [Multiset.map_add, Multiset.sum_add, add_assoc] using hs
  refine p2b_3B_k0_build hl₁ hl₂ hl₃ hMeq ha_eq hdA hb_eq hrb hm_tot r0 j_b2 hjb2_t (lp0, r0_v) P1 P2 P3
    hl1P hl2P hl3P hF0 hF1 hF2 hr0_2
    (by rw [add_assoc, add_assoc, ← add_assoc (P1.map Prod.fst).sum, hP123_sum Prod.fst]; exact hlp_tot)
    (by rw [add_assoc, add_assoc, ← add_assoc (P1.map Prod.snd).sum, hP123_sum Prod.snd]; exact hr_tot)
    (by rcases hb_touch with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
        · simp only [P1, he, ↓reduceIte, List.map_cons, List.sum_cons, hQ1m] at hR1 ⊢; clear * - hR1; omega
        · simp only [P1, he, Fin.reduceEq, ↓reduceIte, hQ1m, add_zero] at hR1 ⊢; exact hR1
        · simp only [P1, he, Fin.reduceEq, ↓reduceIte, hQ1m, add_zero] at hR1 ⊢; exact hR1)
    (by rcases hb_touch with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
        · simp only [P2, he, Fin.reduceEq, ↓reduceIte, hQ2m, add_zero] at hR2 ⊢; exact hR2
        · simp only [P2, he, ↓reduceIte, List.map_cons, List.sum_cons, hQ2m] at hR2 ⊢; clear * - hR2; omega
        · simp only [P2, he, Fin.reduceEq, ↓reduceIte, hQ2m, add_zero] at hR2 ⊢; exact hR2)
    (by rcases hb_touch with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
        · simp only [P3, he, Fin.reduceEq, ↓reduceIte, hQ3m, add_zero] at hR3 ⊢; exact hR3
        · simp only [P3, he, Fin.reduceEq, ↓reduceIte, hQ3m, add_zero] at hR3 ⊢; exact hR3
        · simp only [P3, he, ↓reduceIte, List.map_cons, List.sum_cons, hQ3m] at hR3 ⊢; clear * - hR3; omega) ?_
  have hc_lhs := p2b_3B_k0_finish_int_c hl₁ hl₂ hl₃ hMeq hc0 hh hpos_h hP0 hPm hidx_P hph_eq_get hPr_eq hQms
    (by rcases hb_touch with ⟨he, h2, _⟩ | ⟨he, h2, _⟩ | ⟨he, h2, _⟩
        · exact Or.inl ⟨he, h2⟩
        · exact Or.inr (Or.inl ⟨he, h2⟩)
        · exact Or.inr (Or.inr ⟨he, h2⟩))
    (hq1.trans hl1R) (hq2.trans hl2R) (hq3.trans hl3R) P1 P2 P3 rfl rfl rfl hl1P hl2P hl3P j_b2
    (by rcases hb_touch with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
        · simp only [j_b2, he, ↓reduceDIte, ↓reduceIte]
        · simp only [j_b2, he, Fin.reduceEq, ↓reduceDIte, ↓reduceIte]
        · simp only [j_b2, he, Fin.reduceEq, ↓reduceDIte, ↓reduceIte])
  rw [hc_lhs, hc_eq]

private lemma p2b_3B_k0_use_int {d p q t s rb b₁ M c0 : ℕ}
    {a b c : Multiset ℕ} {ec_int : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hc0 : 3 ≤ c0)
    (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + s + 1) (hm_tot : t + p + q = 2 * M + 1 + s + b₁ + 2)
    (heclen : ec_int.length = M - 1) (hecle : ∀ x ∈ ec_int, x ≤ (c0 - 3) + 1)
    (hc_eq : c = c0 ::ₘ (ec_int.map (· + 2) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + ec_int.sum = b₁ + 2 * s + 1)
    (h_idx : ℕ) (hh : h_idx < ec_int.length) (hpos_h : 1 ≤ ec_int[h_idx]'hh)
    (hodd_b : (c0 - 3) % 2 + ((ec_int.set h_idx (ec_int[h_idx]'hh - 1)).filter
      (fun x => x % 2 == 1)).length ≤ b₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let rint_b := ec_int.set h_idx (ec_int[h_idx]'hh - 1)
  have hrlen : rint_b.length = M - 1 := by simp [rint_b, heclen]
  have hrle : ∀ x ∈ rint_b, x ≤ (c0 - 3) + 1 := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    by_cases hie : i = h_idx
    · subst hie; simp only [rint_b, List.getElem_set_self]
      have := hecle (ec_int[i]'hh) (List.getElem_mem hh); omega
    · simp only [rint_b, List.getElem_set_ne (Ne.symm hie)]
      exact hecle _ (List.getElem_mem _)
  have hrsum : (c0 - 3) + rint_b.sum = b₁ + 2 * s := by
    have hset_sum : ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length), 1 ≤ L[i]'hi →
        (L.set i (L[i]'hi - 1)).sum + 1 = L.sum := fun L => by
      induction L with
      | nil => intro i hi; simp at hi
      | cons u us ihL =>
        intro i hi h1
        cases i with
        | zero => simp at h1 ⊢; omega
        | succ n => simp at h1 ⊢; have := ihL n (by simp at hi; omega) h1; omega
    have := hset_sum ec_int h_idx hh hpos_h; dsimp only [rint_b]; omega
  rcases p2b_3B_k0_rem_assign (ec0 := c0 - 3) (b₁ := b₁) (s := s) rint_b hrle hrsum hodd_b with
    ⟨lp0, r0_v, P, hP0, hPm, hr_tot, hlp_tot, hPle, hPle0⟩
  have hPlen : P.length = M - 1 := by have := congrArg List.length hPm; simpa [hrlen] using this
  have hidx_P : h_idx < P.length := by omega
  let ph := P[h_idx]'hidx_P
  let P_rest := P.eraseIdx h_idx
  have hP_perm : (ph :: P_rest).Perm P := by
    have h1 : P = P.take h_idx ++ ph :: P.drop (h_idx + 1) := by
      dsimp only [ph]; rw [← List.drop_eq_getElem_cons hidx_P, List.take_append_drop]
    have h2 : P_rest = P.take h_idx ++ P.drop (h_idx + 1) := List.eraseIdx_eq_take_drop_succ _ _
    conv_rhs => rw [h1]
    rw [h2]; exact List.perm_middle.symm
  have hPr_len : P_rest.length = M - 2 := by
    have := hP_perm.length_eq; simp [hPlen] at this; omega
  let v0 := lp0 + r0_v
  let vh := ph.1 + ph.2
  have hvh_le : vh ≤ v0 := by
    have hph_ec : 2 * ph.1 + ph.2 ≤ c0 - 3 := by
      have hget := congrArg (fun L => L[h_idx]?) hPm
      simp only [List.getElem?_map, List.getElem?_eq_getElem hidx_P, Option.map_some,
        rint_b, List.getElem?_set_self hh, Option.some.injEq] at hget
      have := hecle (ec_int[h_idx]'hh) (List.getElem_mem hh)
      dsimp only [ph]; omega
    exact hPle0 ph (List.getElem_mem _) hph_ec
  let W_raw := P_rest.map (fun q => q.1 + q.2)
  let W := W_raw.mergeSort (· ≥ ·)
  have hWperm : W.Perm W_raw := List.mergeSort_perm W_raw _
  have hWpw : List.Pairwise (· ≥ ·) W := list_mergeSort_ge_pairwise W_raw
  have hWlen : W.length = M - 2 := by rw [hWperm.length_eq]; simp [W_raw, hPr_len]
  have hWle : ∀ x ∈ W, x ≤ v0 + 1 := fun x hx => by
    rcases List.mem_map.mp (hWperm.subset hx) with ⟨q, hq, rfl⟩
    exact hPle q (hP_perm.subset (List.mem_cons_of_mem _ hq))
  have hWsum : W.sum + vh + v0 = s + b₁ := by
    rw [hWperm.sum_eq]
    have hp_s : vh + W_raw.sum = (P.map (fun q => q.1 + q.2)).sum := by
      have := (hP_perm.map (fun q : ℕ × ℕ => q.1 + q.2)).sum_eq; simpa [vh, W_raw] using this
    have hadd : ∀ L : List (ℕ × ℕ), (L.map (fun q => q.1 + q.2)).sum =
        (L.map Prod.fst).sum + (L.map Prod.snd).sum := fun L => by
      induction L with | nil => simp | cons u us _ => simp; omega
    have := hadd P; dsimp only [v0]; omega
  by_cases htM : M ≤ t
  · have hnot3A' : M + 2 ≤ p + q := by clear * - hnot3A htM; omega
    rcases p2b_3B_k0_ivt_int hM3 hp2 hpq hqt htM hnot3A' hWpw hWlen hvh_le hWle
      (by clear * - hm_tot hWsum hM3 htM; omega) (by clear * - hWsum hs1 hb1; omega) with
      ⟨l1, hl1_2, hl1_M1, hlo_q, hhi_p, hcases⟩
    obtain ⟨l3, hl3⟩ : ∃ x, x = M + 1 - l1 := ⟨_, rfl⟩
    have hl3_2 : 2 ≤ l3 := by clear * - hM3 hl3 hl1_M1; omega
    have hMeq : M = l1 + 1 + l3 - 2 := by clear * - hl3 hl1_2 hl1_M1; omega
    have hF0e : l1 + l3 - 1 = M := by clear * - hl3 hl1_2 hl1_M1; omega
    have hF1e : l1 + 1 - 1 = l1 := by omega
    have hF2e : 1 + l3 - 1 = l3 := by clear * - hl3_2; omega
    have hms : (t - M) + (p - l1) + (q - l3) = s + b₁ + 2 := by
      clear * - hM3 hp2 hpq hqt htM hl1_2 hl1_M1 hlo_q hhi_p hl3 hm_tot; omega
    let r0 : Fin 3 := if max (p - l1) (q - l3) < t - M then 0 else if q - l3 ≤ p - l1 then 1 else 2
    let U0 := (t - M) - (if r0 = 0 then 2 else 0)
    let U1 := (p - l1) - (if r0 = 1 then 2 else 0)
    let U2 := (q - l3) - (if r0 = 2 then 2 else 0)
    have hUsum : U0 + U1 + U2 = s + b₁ := by
      dsimp only [U0, U1, U2, r0]; clear * - hms hs1 hb1; split_ifs <;> omega
    have hr0_2 : 2 ≤ (if r0 = 0 then t - (l1 + l3 - 1)
        else if r0 = 1 then p - (l1 + 1 - 1) else q - (1 + l3 - 1)) := by
      rw [hF0e, hF1e, hF2e]; dsimp only [r0]; clear * - hms hs1 hb1; split_ifs <;> omega
    have hfin1 : (r0 = 0 ∨ r0 = 1) →
        (W.drop (M - l1)).sum + vh ≤ U0 + U1 → (W.drop (l1 - 2)).sum ≤ U0 + U2 →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
          x * y * z = 1 ∧ Transitive x y z := by
      intro hr01 h1a h1b
      rcases list_2bin_pack_ivt W (s1 := l1 - 2) (s3 := l3 - 1) (C1 := U0 + U1 - vh) (C3 := U0 + U2)
        (X := v0 + 1) (by clear * - hWlen hl3 hl1_2 hl1_M1; omega) hWle
        (by rw [show l3 - 1 = M - l1 by clear * - hl3 hl1_2 hl1_M1; omega]; clear * - h1a; omega)
        h1b (by clear * - hUsum hWsum h1a; omega) with ⟨R1, R3, hl1R, hl3R, hms13, hR1, hR3⟩
      exact p2b_3B_k0_finish_int (by clear * - hl1_2; omega) le_rfl (by clear * - hl3_2; omega) hMeq
        hc0 ha_eq hdA hb_eq hrb hm_tot hc_eq h_idx hh hpos_h hP0 hPm hr_tot hlp_tot hPlen hidx_P rfl rfl
        hP_perm hWperm r0 0
        (Or.inl ⟨rfl, hl1_2, by rcases hr01 with h | h <;> [exact Or.inl (by simp [h]); exact Or.inr (by simp [h])]⟩)
        R1 [] R3 (by simp; clear * - hl1R; omega) rfl (by simp; clear * - hl3R; omega) (by simpa using hms13)
        (by clear * - hF0e htM; omega) (by clear * - hF1e hhi_p; omega) (by clear * - hF2e hlo_q hl3; omega)
        hr0_2 (by simp only [hF0e, hF1e, ↓reduceIte]; dsimp only [U0, U1, vh, ph] at hR1 h1a; clear * - hR1 h1a; omega)
        (by simp) (by simp [hF0e, hF2e]; dsimp only [U0, U2] at hR3; clear * - hR3; omega)
    have hfin3 : (r0 = 0 ∨ r0 = 2) →
        (W.drop (M - 1 - l1)).sum ≤ U0 + U1 → (W.drop (l1 - 1)).sum + vh ≤ U0 + U2 →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
          x * y * z = 1 ∧ Transitive x y z := by
      intro hr02 h2a h2b
      rcases list_2bin_pack_ivt W (s1 := l1 - 1) (s3 := l3 - 2) (C1 := U0 + U1) (C3 := U0 + U2 - vh)
        (X := v0 + 1) (by clear * - hWlen hl3 hl1_2 hl1_M1; omega) hWle
        (by rw [show l3 - 2 = M - 1 - l1 by clear * - hl3 hl1_2 hl1_M1; omega]; exact h2a)
        (by clear * - h2b; omega) (by clear * - hUsum hWsum h2b; omega) with ⟨R1, R3, hl1R, hl3R, hms13, hR1, hR3⟩
      exact p2b_3B_k0_finish_int (by clear * - hl1_2; omega) le_rfl (by clear * - hl3_2; omega) hMeq
        hc0 ha_eq hdA hb_eq hrb hm_tot hc_eq h_idx hh hpos_h hP0 hPm hr_tot hlp_tot hPlen hidx_P rfl rfl
        hP_perm hWperm r0 2
        (Or.inr (Or.inr ⟨rfl, hl3_2, by rcases hr02 with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]⟩))
        R1 [] R3 (by simp; clear * - hl1R; omega) rfl (by simp; clear * - hl3R; omega) (by simpa using hms13)
        (by clear * - hF0e htM; omega) (by clear * - hF1e hhi_p; omega) (by clear * - hF2e hlo_q hl3; omega)
        hr0_2 (by simp [hF0e, hF1e]; dsimp only [U0, U1] at hR1; clear * - hR1; omega)
        (by simp) (by simp only [hF0e, hF2e, ↓reduceIte]; dsimp only [U0, U2, vh, ph] at hR3 h2b; clear * - hR3 h2b; omega)
    rcases hcases with ⟨hr0_0, hopt1 | hopt2⟩ | ⟨hr0_1, h1a, h1b⟩ | ⟨hr0_2', h2a, h2b⟩
    · exact hfin1 (Or.inl (by dsimp only [r0]; simpa [hl3] using hr0_0))
        (by dsimp only [U0, U1, r0]; simpa [hl3] using hopt1.1)
        (by dsimp only [U0, U2, r0]; simpa [hl3] using hopt1.2)
    · exact hfin3 (Or.inl (by dsimp only [r0]; simpa [hl3] using hr0_0))
        (by dsimp only [U0, U1, r0]; simpa [hl3] using hopt2.1)
        (by dsimp only [U0, U2, r0]; simpa [hl3] using hopt2.2)
    · exact hfin1 (Or.inr (by dsimp only [r0]; simpa [hl3] using hr0_1))
        (by dsimp only [U0, U1, r0]; simpa [hl3] using h1a)
        (by dsimp only [U0, U2, r0]; simpa [hl3] using h1b)
    · exact hfin3 (Or.inr (by dsimp only [r0]; simpa [hl3] using hr0_2'))
        (by dsimp only [U0, U1, r0]; simpa [hl3] using h2a)
        (by dsimp only [U0, U2, r0]; simpa [hl3] using h2b)
  · rcases p2b_3B_k0_l2_ge2_triple hM3 hp2 hpq hqt htM (by omega) hm_tot with
      ⟨l1, l2, l3, r0, hl1, hl2, hl3, hMeq, hF0, hF1, hF2, hr0_def, hUsum, hr0_2, hm2_le, hm1_le⟩
    let U1 := p - (l1 + l2 - 1) - (if r0 = 1 then 2 else 0)
    let U2 := q - (l2 + l3 - 1) - (if r0 = 2 then 2 else 0)
    rcases s3_pack3_greedy W (s1 := l1 - 1) (s2 := l2 - 2) (s3 := l3 - 1)
      (C1 := U1) (C2 := U1 + U2 - vh) (C3 := U2) (X := v0 + 1)
      hWpw (by clear * - hWlen hl1 hl2 hl3 hMeq; omega) hWle
      (by clear * - hWsum hUsum; omega) (by clear * - hWsum hUsum; omega) (by clear * - hWsum hUsum; omega)
      (Or.inr (by dsimp only [U1, U2] at hUsum ⊢; clear * - hWsum hUsum hm2_le hl2; omega))
      (Or.inr (by clear * - hWsum hUsum; omega))
      (Or.inr (by dsimp only [U1, U2] at hUsum ⊢; clear * - hWsum hUsum hm1_le hl2; omega)) with
      ⟨R1, R2, R3, hl1R, hl2R, hl3R, hmsW, hR1, hR2, hR3⟩
    exact p2b_3B_k0_finish_int hl1 (by omega) hl3 hMeq hc0 ha_eq hdA hb_eq hrb hm_tot hc_eq
      h_idx hh hpos_h hP0 hPm hr_tot hlp_tot hPlen hidx_P rfl rfl hP_perm hWperm r0 1
      (Or.inr (Or.inl ⟨rfl, hl2, by rw [hr0_def]; split_ifs <;> simp⟩)) R1 R2 R3
      (by simp; omega) (by simp; omega) (by simp; omega) hmsW (by omega) hF1 hF2 hr0_2
      (by simp [hF0]; dsimp only [U1] at hR1; omega)
      (by simp only [↓reduceIte]; dsimp only [U1, U2, vh, ph] at hR2 hWsum; clear * - hR2 hWsum hUsum; omega)
      (by simp [hF0]; dsimp only [U2] at hR3; omega)

private lemma h2r1_h1_s3_uniq3_c1_eq1_3B_k0 {d p q t s rb b₁ M c0 : ℕ}
    {a b c : Multiset ℕ} {ec_int : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (_hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hc0 : 3 ≤ c0)
    (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + s + 1) (hd_eq : 2 * rb + 1 + b₁ = d)
    (heclen : ec_int.length = M - 1) (hecpw : List.Pairwise (· ≥ ·) ec_int)
    (hecle : ∀ x ∈ ec_int, x ≤ (c0 - 3) + 1)
    (hc_eq : c = c0 ::ₘ (ec_int.map (· + 2) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + ec_int.sum = b₁ + 2 * s + 1)
    (hodd_le : (c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length ≤ b₁ + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hm_tot : t + p + q = 2 * M + 1 + s + b₁ + 2 := by omega
  have hpar_sum : ((c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length) % 2 = (b₁ + 1) % 2 := by
    have hpar_list : ∀ L : List ℕ, L.sum % 2 = (L.filter (fun x => x % 2 == 1)).length % 2 := fun L => by
      induction L with
      | nil => simp
      | cons v vs ih =>
        simp only [List.sum_cons, List.filter_cons]
        by_cases hv : v % 2 = 1
        · simp [hv]; omega
        · have hv0 : (v % 2 == 1) = false := by simp; omega
          simp [hv0]; omega
    have := hpar_list ec_int; omega
  by_cases hc0_dom : (∀ x ∈ ec_int, x ≤ c0 - 3) ∧
      ((c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length < b₁ + 1 ∨ (c0 - 3) % 2 = 1)
  · have hc0_pos : 1 ≤ c0 - 3 := by
      by_contra h0; have hz : c0 - 3 = 0 := by omega
      have hall0 : ec_int.sum = 0 := List.sum_eq_zero (fun x hx => by have := hc0_dom.1 x hx; omega)
      omega
    exact p2b_3B_k0_use_c0 hp2 hpq hqt hs1 hM3 hb1 hc0 hnot3A ha_eq hdA hb_eq hrb hm_tot
      heclen hc_eq hsum_ec hodd_le hpar_sum hc0_pos hc0_dom.1 hc0_dom.2
  · by_cases hlt_odd : (c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length < b₁ + 1
    · have h0_pos : 1 ≤ ec_int[0]'(by omega) := by
        by_contra h0; push Not at h0
        have hall0 : ∀ x ∈ ec_int, x = 0 := fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          by_cases hi0 : i = 0
          · subst hi0; omega
          · have := (List.pairwise_iff_getElem.mp hecpw) 0 i (by omega) hi (by omega); omega
        exact hc0_dom ⟨fun x hx => by rw [hall0 x hx]; exact Nat.zero_le _, Or.inl hlt_odd⟩
      have hodd_b : (c0 - 3) % 2 + ((ec_int.set 0 (ec_int[0]'(by omega) - 1)).filter
          (fun x => x % 2 == 1)).length ≤ b₁ := by
        cases ec_int with
        | nil => simp at heclen; omega
        | cons u us =>
          simp only [List.set_cons_zero, List.filter_cons, List.getElem_cons_zero] at h0_pos hpar_sum hlt_odd ⊢
          by_cases hu : u % 2 = 1
          · have hu0 : ((u - 1) % 2 == 1) = false := by simp; omega
            simp [hu, hu0] at hpar_sum hlt_odd ⊢; omega
          · have hu0 : (u % 2 == 1) = false := by simp; omega
            have hu1 : (u - 1) % 2 = 1 := by omega
            simp [hu0, hu1] at hpar_sum hlt_odd ⊢; omega
      exact p2b_3B_k0_use_int hp2 hpq hqt hs1 hM3 hb1 hc0 hnot3A ha_eq hdA hb_eq hrb hm_tot
        heclen hecle hc_eq hsum_ec 0 (by omega) h0_pos hodd_b
    · have hodd_pos : 0 < (ec_int.filter (fun x => x % 2 == 1)).length := by omega
      have hex_odd : ∃ (i : ℕ) (hi : i < ec_int.length), (ec_int[i]'hi) % 2 = 1 := by
        have hne : ec_int.filter (fun x => x % 2 == 1) ≠ [] := by
          intro h; rw [h] at hodd_pos; simp at hodd_pos
        rcases List.exists_mem_of_ne_nil _ hne with ⟨v, hv⟩
        rcases List.mem_filter.mp hv with ⟨hvm, hvp⟩
        rcases List.mem_iff_getElem.mp hvm with ⟨i, hi, rfl⟩
        exact ⟨i, hi, by simpa using hvp⟩
      rcases hex_odd with ⟨i, hi, hi_odd⟩
      have hodd_b : (c0 - 3) % 2 + ((ec_int.set i (ec_int[i]'hi - 1)).filter
          (fun x => x % 2 == 1)).length ≤ b₁ := by
        have hdrop : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length), (L[idx]'hidx) % 2 = 1 →
            ((L.set idx (L[idx]'hidx - 1)).filter (fun x => x % 2 == 1)).length + 1 =
              (L.filter (fun x => x % 2 == 1)).length := fun L => by
          induction L with
          | nil => intro idx hidx; simp at hidx
          | cons u us ihL =>
            intro idx hidx hodd'
            cases idx with
            | zero =>
              simp only [List.getElem_cons_zero] at hodd'
              have hu0 : ((u - 1) % 2 == 1) = false := by simp; omega
              simp [List.set_cons_zero, hodd', hu0]
            | succ n =>
              have hr := ihL n (by simp at hidx; omega) (by simpa using hodd')
              simp only [List.set_cons_succ, List.filter_cons]
              split_ifs <;> simp <;> omega
        have := hdrop ec_int i hi hi_odd; omega
      exact p2b_3B_k0_use_int hp2 hpq hqt hs1 hM3 hb1 hc0 hnot3A ha_eq hdA hb_eq hrb hm_tot
        heclen hecle hc_eq hsum_ec i hi (by omega) hodd_b

private lemma fin_sum_filter_ofFn {α : Type*} {M : ℕ} (v : Fin M → α) (a0 : α) (L : List α)
    (hM : 1 ≤ M) (hv : List.ofFn v = a0 :: L) (pr : α → Bool) :
    (∑ j : Fin M, if j.val ≠ 0 ∧ pr (v j) = true then 1 else 0) = (L.filter pr).length := by
  have hlen : ∀ (K : List α),
      (K.map (fun x => if pr x = true then 1 else 0)).sum = (K.filter pr).length := fun K => by
    induction K with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases h : pr u
      · simp [ih]
      · simp [ih]; omega
  rw [← hlen, ← List.sum_ofFn]
  have hLlen : L.length = M - 1 := by
    have := congrArg List.length hv; simp at this; omega
  have hof : List.ofFn (fun j : Fin M => if j.val ≠ 0 ∧ pr (v j) = true then 1 else 0) =
      0 :: L.map (fun x => if pr x = true then 1 else 0) := by
    apply List.ext_getElem
    · simp [hLlen]; omega
    · intro idx hi1 hi2
      cases idx with
      | zero => simp
      | succ n =>
        have hn : n + 1 < M := by simpa using hi1
        have hn' : n < L.length := by omega
        have hget := congrArg (fun K => K[n + 1]?) hv
        simp only [List.getElem?_ofFn, hn, ↓reduceDIte, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hn'] at hget
        have hv_eq : v ⟨n + 1, hn⟩ = L[n]'hn' := Option.some.inj hget
        simp only [List.getElem_ofFn, Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and,
          hv_eq, List.getElem_cons_succ, List.getElem_map]
  rw [hof, List.sum_cons, zero_add]

private lemma p2b_3B_kpos_build {d p q t s rb b₁ l₁ l₂ l₃ M sr c0 : ℕ}
    {a b c : Multiset ℕ} {ch0 ch1 ch2 rem_int : List ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hl₃ : 1 ≤ l₃) (hMeq : M = l₁ + l₂ + l₃ - 2)
    (hc0 : 3 ≤ c0)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + (ch0.length + ch1.length + ch2.length) + s + 1)
    (hs_eq : s = sr + (ch0.sum + ch1.sum + ch2.sum))
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      ((ch0.map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
       (ch1.map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
       (ch2.map (fun lp => 1 + 2 * lp) : Multiset ℕ)) + {1})
    (r0 : Fin 3) (U0 U1 U2 : ℕ) (hUsum : U0 + U1 + U2 = sr + b₁)
    (hF0 : l₁ + l₃ - 1 + (2 * ch0.length + ch0.sum) + (if r0 = 0 then 2 else 0) + U0 = t)
    (hF1 : l₁ + l₂ - 1 + (2 * ch1.length + ch1.sum) + (if r0 = 1 then 2 else 0) + U1 = p)
    (hF2 : l₂ + l₃ - 1 + (2 * ch2.length + ch2.sum) + (if r0 = 2 then 2 else 0) + U2 = q)
    (P1 P2 P3 : List (ℕ × Fin 5))
    (hl1P : P1.length = l₁ - 1) (hl2P : P2.length = l₂ - 1) (hl3P : P3.length = l₃ - 1)
    (hP1_t : ∀ q ∈ P1, q.2 ≠ 2 ∧ (q.2 = 3 → r0 ≠ 2))
    (hP2_t : ∀ q ∈ P2, q.2 ≠ 0 ∧ (q.2 = 3 → r0 ≠ 0))
    (hP3_t : ∀ q ∈ P3, q.2 ≠ 1 ∧ (q.2 = 3 → r0 ≠ 1))
    (hP_odd : ∀ q ∈ P1 ++ P2 ++ P3, q.2 ≠ 4 → q.1 % 2 = 1)
    (hP_ms : ((P1 ++ P2 ++ P3).map Prod.fst : Multiset ℕ) = (rem_int : Multiset ℕ))
    (hcnt0 : ((P1 ++ P2 ++ P3).filter (fun q => q.2 == 0)).length = ch0.length)
    (hcnt1 : ((P1 ++ P2 ++ P3).filter (fun q => q.2 == 1)).length = ch1.length)
    (hcnt2 : ((P1 ++ P2 ++ P3).filter (fun q => q.2 == 2)).length = ch2.length)
    (hcnt3 : ((P1 ++ P2 ++ P3).filter (fun q => q.2 == 3)).length = 1 - (c0 - 3) % 2)
    (hcnt_b1 : ((P1 ++ P2 ++ P3).filter (fun q => q.2 == 4 && q.1 % 2 == 1)).length = b₁)
    (hsum_ec : (c0 - 3) + rem_int.sum =
      b₁ + 2 * sr + 1 + (ch0.length + ch1.length + ch2.length))
    (hW1 : (P1.map (fun q => if q.2 = 4 then (q.1 + 1) / 2 else (q.1 - 1) / 2)).sum ≤ U0 + U1)
    (hW2 : (P2.map (fun q => if q.2 = 4 then (q.1 + 1) / 2 else (q.1 - 1) / 2)).sum ≤ U1 + U2)
    (hW3 : (P3.map (fun q => if q.2 = 4 then (q.1 + 1) / 2 else (q.1 - 1) / 2)).sum ≤ U2 + U0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hM1 : 1 ≤ M := by omega
  let a0 : ℕ × Fin 5 := (c0 - 3, if (c0 - 3) % 2 = 1 then 3 else 4)
  have hv := fin_of_three_list_map hl₁ hl₂ hl₃ hMeq a0 P1 P2 P3 hl1P hl2P hl3P
  let v : Fin M → ℕ × Fin 5 := fun j =>
    if hj : j.val = 0 then a0
    else if h1' : j.val < l₁ then P1[j.val - 1]'(by omega)
    else if h2' : j.val < l₁ + l₂ - 1 then P2[j.val - l₁]'(by omega)
    else P3[j.val - (l₁ + l₂ - 1)]'(by omega)
  have hv_ofFn : List.ofFn v = a0 :: (P1 ++ P2 ++ P3) :=
    fin_of_three_list_ofFn hl₁ hl₂ hl₃ hMeq a0 P1 P2 P3 hl1P hl2P hl3P
  let hch0 : Fin M → ℕ := fun j => if j.val ≠ 0 ∧ (v j).2 = 0 then 1 else 0
  let hch1 : Fin M → ℕ := fun j => if j.val ≠ 0 ∧ (v j).2 = 1 then 1 else 0
  let hch2 : Fin M → ℕ := fun j => if j.val ≠ 0 ∧ (v j).2 = 2 then 1 else 0
  let loops : Fin M → ℕ := fun j =>
    if j.val = 0 then (c0 - 3 - (c0 - 3) % 2) / 2
    else if (v j).2 = 4 then (v j).1 / 2 else ((v j).1 - 1) / 2
  let rem : Fin M → ℕ := fun j =>
    if j.val = 0 then 0 else if (v j).2 = 4 then (v j).1 % 2 else 0
  -- Find unique `j_b2 : Fin M` (`0` when `(c0 - 3) % 2 = 1`, else the unique interior `tag = 3`)!
  have hjb2_ex : ∃ j_b2 : Fin M,
      (j_b2.val = 0 ∨ (j_b2.val < l₁ ∧ (r0.val = 0 ∨ r0.val = 1)) ∨
        (l₁ ≤ j_b2.val ∧ j_b2.val < l₁ + l₂ - 1 ∧ (r0.val = 1 ∨ r0.val = 2)) ∨
        (l₁ + l₂ - 1 ≤ j_b2.val ∧ (r0.val = 2 ∨ r0.val = 0))) ∧
      (∀ j : Fin M, j = j_b2 ↔
        (if (c0 - 3) % 2 = 1 then j.val = 0 else j.val ≠ 0 ∧ (v j).2 = 3)) := by
    by_cases ho : (c0 - 3) % 2 = 1
    · refine ⟨⟨0, by omega⟩, Or.inl rfl, fun j => ?_⟩
      simp [ho, Fin.ext_iff]
    · have hc3_1 : ((P1 ++ P2 ++ P3).filter (fun q => q.2 == 3)).length = 1 := by omega
      have hne : (P1 ++ P2 ++ P3).filter (fun q => q.2 == 3) ≠ [] := by
        intro h; rw [h] at hc3_1; simp at hc3_1
      rcases List.exists_mem_of_ne_nil _ hne with ⟨q0, hq0⟩
      rcases List.mem_filter.mp hq0 with ⟨hq0m, hq0t⟩
      rcases List.mem_iff_getElem.mp hq0m with ⟨idx, hidx, hget⟩
      have hidx_M : idx + 1 < M := by simp [hl1P, hl2P, hl3P] at hidx; omega
      let jb : Fin M := ⟨idx + 1, hidx_M⟩
      have hjb_v : v jb = (P1 ++ P2 ++ P3)[idx]'hidx := by
        have h1 := congrArg (fun L => L[idx + 1]?) hv_ofFn
        simp only [List.getElem?_ofFn, hidx_M, ↓reduceDIte, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hidx] at h1
        exact Option.some.inj h1
      have hjb_3 : (v jb).2 = 3 := by rw [hjb_v, hget]; simpa using hq0t
      have huniq : ∀ j : Fin M, j.val ≠ 0 → (v j).2 = 3 → j = jb := fun j hj0 hj3 => by
        by_contra hne_j
        have hidx2 : j.val - 1 < (P1 ++ P2 ++ P3).length := by
          simp [hl1P, hl2P, hl3P]; omega
        have hj_v : v j = (P1 ++ P2 ++ P3)[j.val - 1]'hidx2 := by
          have h1 := congrArg (fun L => L[j.val]?) hv_ofFn
          simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte] at h1
          have hrhs : (a0 :: (P1 ++ P2 ++ P3))[j.val]? = some ((P1 ++ P2 ++ P3)[j.val - 1]'hidx2) := by
            conv_lhs => rw [show j.val = (j.val - 1) + 1 from by omega]
            rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hidx2]
          rw [hrhs] at h1
          exact Option.some.inj h1
        have hne_i : idx ≠ j.val - 1 := by intro h; apply hne_j; ext; simp [jb]; omega
        have hge2 : ∀ (L : List (ℕ × Fin 5)) (i₁ i₂ : ℕ) (h1 : i₁ < L.length) (h2 : i₂ < L.length),
            i₁ ≠ i₂ → (L[i₁]'h1).2 = 3 → (L[i₂]'h2).2 = 3 →
            2 ≤ (L.filter (fun q => q.2 == 3)).length := fun L => by
          induction L with
          | nil => intro _ _ h1; simp at h1
          | cons u us ihL =>
            intro i₁ i₂ h1 h2 hne' hu1 hu2
            cases i₁ with
            | zero =>
              cases i₂ with
              | zero => exact absurd rfl hne'
              | succ m₂ =>
                have hmem : us[m₂]'(by simp at h2; omega) ∈ us.filter (fun q => q.2 == 3) :=
                  List.mem_filter.mpr ⟨List.getElem_mem _, by simpa using hu2⟩
                have hpos : 1 ≤ (us.filter (fun q => q.2 == 3)).length :=
                  List.length_pos_of_mem hmem
                simp [show u.2 = 3 by simpa using hu1]; omega
            | succ m₁ =>
              cases i₂ with
              | zero =>
                have hmem : us[m₁]'(by simp at h1; omega) ∈ us.filter (fun q => q.2 == 3) :=
                  List.mem_filter.mpr ⟨List.getElem_mem _, by simpa using hu1⟩
                have hpos : 1 ≤ (us.filter (fun q => q.2 == 3)).length :=
                  List.length_pos_of_mem hmem
                simp [show u.2 = 3 by simpa using hu2]; omega
              | succ m₂ =>
                have hr := ihL m₁ m₂ (by simp at h1; omega) (by simp at h2; omega)
                  (by omega) (by simpa using hu1) (by simpa using hu2)
                simp only [List.filter_cons]; split_ifs <;> simp <;> omega
        have := hge2 (P1 ++ P2 ++ P3) idx (j.val - 1) hidx hidx2 hne_i
          (by rw [← hjb_v]; exact hjb_3) (by rw [← hj_v]; exact hj3)
        omega
      refine ⟨jb, ?_, fun j => ?_⟩
      · by_cases hj1 : jb.val < l₁
        · have hmem : v jb ∈ P1 := by
            simp only [v, show jb.val ≠ 0 by simp [jb], hj1, ↓reduceDIte]; exact List.getElem_mem _
          have hr := (hP1_t _ hmem).2 hjb_3
          exact Or.inr (Or.inl ⟨hj1, by fin_cases r0 <;> simp at hr ⊢⟩)
        · by_cases hj2 : jb.val < l₁ + l₂ - 1
          · have hmem : v jb ∈ P2 := by
              simp only [v, show jb.val ≠ 0 by simp [jb], hj1, hj2, ↓reduceDIte]; exact List.getElem_mem _
            have hr := (hP2_t _ hmem).2 hjb_3
            exact Or.inr (Or.inr (Or.inl ⟨by omega, hj2, by fin_cases r0 <;> simp at hr ⊢⟩))
          · have hmem : v jb ∈ P3 := by
              simp only [v, show jb.val ≠ 0 by simp [jb], hj1, hj2, ↓reduceDIte]; exact List.getElem_mem _
            have hr := (hP3_t _ hmem).2 hjb_3
            exact Or.inr (Or.inr (Or.inr ⟨by omega, by fin_cases r0 <;> simp at hr ⊢⟩))
      · simp only [ho, ↓reduceIte]
        exact ⟨fun h => by subst h; exact ⟨by simp [jb], hjb_3⟩, fun h => huniq j h.1 h.2⟩
  rcases hjb2_ex with ⟨j_b2, hjb2_t, hjb2_iff⟩
  -- Compute sums of `hch0, hch1, hch2, rem, loops` via `hv_ofFn`!
  have hsum_flt : ∀ (p : ℕ × Fin 5 → Bool),
      (∑ j : Fin M, if j.val ≠ 0 ∧ p (v j) = true then 1 else 0) =
      ((P1 ++ P2 ++ P3).filter p).length :=
    fin_sum_filter_ofFn v a0 (P1 ++ P2 ++ P3) hM1 hv_ofFn
  have hh0_s : ∑ j : Fin M, hch0 j = ch0.length := by
    have := hsum_flt (fun q => q.2 == 0); rw [hcnt0] at this; simpa [hch0] using this
  have hh1_s : ∑ j : Fin M, hch1 j = ch1.length := by
    have := hsum_flt (fun q => q.2 == 1); rw [hcnt1] at this; simpa [hch1] using this
  have hh2_s : ∑ j : Fin M, hch2 j = ch2.length := by
    have := hsum_flt (fun q => q.2 == 2); rw [hcnt2] at this; simpa [hch2] using this
  have hrem_s : ∑ j : Fin M, rem j = b₁ := by
    have hpt : ∀ j : Fin M, rem j = if j.val ≠ 0 ∧ (v j).2 == 4 && (v j).1 % 2 == 1 then 1 else 0 := by
      intro j; dsimp only [rem]
      by_cases hj : j.val = 0
      · simp [hj]
      · by_cases h4 : (v j).2 = 4
        · by_cases h1 : (v j).1 % 2 = 1
          · simp [hj, h4, h1]
          · simp [hj, h4, h1]; omega
        · simp [hj, h4]
    simp_rw [hpt]
    have := hsum_flt (fun q => q.2 == 4 && q.1 % 2 == 1)
    rw [hcnt_b1] at this; simpa using this
  have hdeg_pt : ∀ j : Fin M,
      (if j.val = 0 then 3 else 2) + hch0 j + hch1 j + hch2 j +
        (if j = j_b2 then 1 else 0) + 2 * loops j + rem j =
      if j.val = 0 then c0 else (v j).1 + 2 := fun j => by
    by_cases hj : j.val = 0
    · have hjb := hjb2_iff j
      by_cases ho : (c0 - 3) % 2 = 1
      · have heq : j = j_b2 := hjb.mpr (by simp [ho, hj])
        dsimp only [hch0, hch1, hch2, loops, rem]
        rw [if_pos heq]; simp [hj, ho]; clear * - hc0 ho; omega
      · have hne : j ≠ j_b2 := fun h => by have := hjb.mp h; simp [ho, hj] at this
        dsimp only [hch0, hch1, hch2, loops, rem]
        rw [if_neg hne]; simp [hj]; clear * - hc0 ho; omega
    · have hmem : v j ∈ P1 ++ P2 ++ P3 := by
        have hget := congrArg (fun L => L[j.val]?) hv_ofFn
        have hj' : j.val - 1 < (P1 ++ P2 ++ P3).length := by simp [hl1P, hl2P, hl3P]; omega
        simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte] at hget
        have hrhs : (a0 :: (P1 ++ P2 ++ P3))[j.val]? = some ((P1 ++ P2 ++ P3)[j.val - 1]'hj') := by
          conv_lhs => rw [show j.val = (j.val - 1) + 1 from by omega]
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj']
        rw [hrhs] at hget
        rw [Option.some.inj hget]; exact List.getElem_mem hj'
      have hjb := hjb2_iff j
      generalize ht : (v j).2 = tg
      fin_cases tg
      · have hodd := hP_odd _ hmem (by rw [ht]; decide)
        have hne : j ≠ j_b2 := fun h => by
          have := hjb.mp h; split_ifs at this
          · exact hj this
          · exact absurd this.2 (by rw [ht]; decide)
        dsimp only [hch0, hch1, hch2, loops, rem]
        rw [if_neg hne]; simp [hj, ht]; clear * - hodd; omega
      · have hodd := hP_odd _ hmem (by rw [ht]; decide)
        have hne : j ≠ j_b2 := fun h => by
          have := hjb.mp h; split_ifs at this
          · exact hj this
          · exact absurd this.2 (by rw [ht]; decide)
        dsimp only [hch0, hch1, hch2, loops, rem]
        rw [if_neg hne]; simp [hj, ht]; clear * - hodd; omega
      · have hodd := hP_odd _ hmem (by rw [ht]; decide)
        have hne : j ≠ j_b2 := fun h => by
          have := hjb.mp h; split_ifs at this
          · exact hj this
          · exact absurd this.2 (by rw [ht]; decide)
        dsimp only [hch0, hch1, hch2, loops, rem]
        rw [if_neg hne]; simp [hj, ht]; clear * - hodd; omega
      · have hodd := hP_odd _ hmem (by rw [ht]; decide)
        have ho0 : (c0 - 3) % 2 ≠ 1 := by
          intro ho1
          have h0 : ((P1 ++ P2 ++ P3).filter (fun q => q.2 == 3)).length = 0 := by omega
          have hmem' : v j ∈ (P1 ++ P2 ++ P3).filter (fun q => q.2 == 3) :=
            List.mem_filter.mpr ⟨hmem, by simp [ht]⟩
          have := List.length_pos_of_mem hmem'; omega
        have heq : j = j_b2 := hjb.mpr (by simp [ho0, hj, ht])
        dsimp only [hch0, hch1, hch2, loops, rem]
        rw [if_pos heq]; simp [hj, ht]; clear * - hodd; omega
      · have hne : j ≠ j_b2 := fun h => by
          have := hjb.mp h; split_ifs at this
          · exact hj this
          · exact absurd this.2 (by rw [ht]; decide)
        dsimp only [hch0, hch1, hch2, loops, rem]
        rw [if_neg hne]; simp [hj, ht]; omega
  have hlp_s : ∑ j : Fin M, loops j = sr := by
    have hsum_deg := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hdeg_pt j)
    have h1 : (∑ j : Fin M, (if j.val = 0 then 3 else 2)) = 2 * M + 1 := by
      have : List.ofFn (fun j : Fin M => if j.val = 0 then 3 else 2) =
          3 :: List.replicate (M - 1) 2 := by
        apply List.ext_getElem
        · simp; clear * - hM1; omega
        · intro i hi1 hi2; cases i <;> simp
      rw [← List.sum_ofFn, this]; simp; clear * - hM1; omega
    have h2 : (∑ j : Fin M, if j = j_b2 then 1 else 0) = 1 := by simp
    have h3 : (∑ j : Fin M, if j.val = 0 then c0 else (v j).1 + 2) =
        c0 + rem_int.sum + 2 * (M - 1) := by
      have hfn : List.ofFn (fun j : Fin M => if j.val = 0 then c0 else (v j).1 + 2) =
          c0 :: (P1 ++ P2 ++ P3).map (fun q => q.1 + 2) := by
        apply List.ext_getElem
        · simp only [List.length_ofFn, List.length_cons, List.length_map, List.length_append,
            hl1P, hl2P, hl3P]
          clear * - hl₁ hl₂ hl₃ hMeq; omega
        · intro idx hi1 hi2
          cases idx with
          | zero => simp
          | succ n =>
            have hn : n + 1 < M := by simpa using hi1
            have hn' : n < (P1 ++ P2 ++ P3).length := by
              simp only [List.length_append, hl1P, hl2P, hl3P]
              clear * - hl₁ hl₂ hl₃ hMeq hn; omega
            have hget := congrArg (fun L => L[n + 1]?) hv_ofFn
            simp only [List.getElem?_ofFn, hn, ↓reduceDIte, List.getElem?_cons_succ,
              List.getElem?_eq_getElem hn'] at hget
            have hveq : v ⟨n + 1, hn⟩ = (P1 ++ P2 ++ P3)[n]'hn' := Option.some.inj hget
            simp only [List.getElem_ofFn, Nat.succ_ne_zero, ↓reduceIte,
              List.getElem_cons_succ, List.getElem_map, hveq]
      rw [← List.sum_ofFn, hfn, List.sum_cons]
      have hms_s := congrArg Multiset.sum hP_ms
      simp only [Multiset.sum_coe] at hms_s
      have hadd2 : ∀ L : List (ℕ × Fin 5), (L.map (fun q => q.1 + 2)).sum =
          (L.map Prod.fst).sum + 2 * L.length := fun L => by
        induction L with | nil => simp | cons u us ih => simp [ih]; omega
      rw [hadd2, hms_s]
      simp only [List.length_append, hl1P, hl2P, hl3P]
      clear * - hl₁ hl₂ hl₃ hMeq; omega
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, hh0_s, hh1_s, hh2_s, h2, hrem_s,
      h3] at hsum_deg
    clear * - hsum_deg hc0 hsum_ec hM1; omega
  -- Block sums of `loops + rem` match `hW1, hW2, hW3` via `hv.2`!
  let wf : ℕ × Fin 5 → ℕ := fun q => if q.2 = 4 then (q.1 + 1) / 2 else (q.1 - 1) / 2
  have hwf_pt : ∀ j : Fin M, j.val ≠ 0 → loops j + rem j = wf (v j) := fun j hj => by
    dsimp only [loops, rem, wf]; simp only [hj, ↓reduceIte]
    by_cases h4 : (v j).2 = 4
    · simp only [h4, ↓reduceIte]; omega
    · simp only [h4, ↓reduceIte]; omega
  refine p2b_3B_from_split hl₁ hl₂ hl₃ hMeq ha_eq hb_eq hrb hs_eq r0 j_b2 hjb2_t
    hch0 hch1 hch2 loops rem ?_ ?_ ?_ hh0_s hh1_s hh2_s U0 U1 U2 hUsum hF0 hF1 hF2 hlp_s hrem_s
    ?_ ?_ ?_ ?_ (by omega)
  · intro j hj
    have hj0 : j.val ≠ 0 ∧ (v j).2 = 0 := by dsimp only [hch0] at hj; split_ifs at hj <;> omega
    by_cases h1 : j.val < l₁
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : j.val < l₁ + l₂ - 1
      · exfalso
        have hmem : v j ∈ P2 := by simp only [v, hj0.1, h1, h2, ↓reduceDIte]; exact List.getElem_mem _
        exact (hP2_t _ hmem).1 hj0.2
      · exact Or.inr (Or.inr (by omega))
  · intro j hj
    have hj0 : j.val ≠ 0 ∧ (v j).2 = 1 := by dsimp only [hch1] at hj; split_ifs at hj <;> omega
    by_cases h1 : j.val < l₁
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : j.val < l₁ + l₂ - 1
      · exact Or.inr (Or.inr ⟨by omega, h2⟩)
      · exfalso
        have hmem : v j ∈ P3 := by simp only [v, hj0.1, h1, h2, ↓reduceDIte]; exact List.getElem_mem _
        exact (hP3_t _ hmem).1 hj0.2
  · intro j hj
    have hj0 : j.val ≠ 0 ∧ (v j).2 = 2 := by dsimp only [hch2] at hj; split_ifs at hj <;> omega
    by_cases h1 : j.val < l₁
    · exfalso
      have hmem : v j ∈ P1 := by simp only [v, hj0.1, h1, ↓reduceDIte]; exact List.getElem_mem _
      exact (hP1_t _ hmem).1 hj0.2
    · by_cases h2 : j.val < l₁ + l₂ - 1
      · exact Or.inr (Or.inl ⟨by omega, h2⟩)
      · exact Or.inr (Or.inr (by omega))
  · rw [Finset.sum_congr rfl (fun j hj => hwf_pt j (by have := (Finset.mem_filter.mp hj).2; omega))]
    exact (hv.1 wf).1.le.trans hW1
  · rw [Finset.sum_congr rfl (fun j hj => hwf_pt j (by have := (Finset.mem_filter.mp hj).2; omega))]
    exact (hv.1 wf).2.1.le.trans hW2
  · rw [Finset.sum_congr rfl (fun j hj => hwf_pt j (by have := (Finset.mem_filter.mp hj).2; omega))]
    exact (hv.1 wf).2.2.1.le.trans hW3
  · rw [hc_eq]; congr 2
    have hfn : List.ofFn (fun j : Fin M =>
        (if j.val = 0 then 3 else 2) + hch0 j + hch1 j + hch2 j +
          (if j = j_b2 then 1 else 0) + 2 * loops j + rem j) =
        c0 :: (P1 ++ P2 ++ P3).map (fun q => q.1 + 2) := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_cons, List.length_map, List.length_append,
          hl1P, hl2P, hl3P]
        clear * - hl₁ hl₂ hl₃ hMeq; omega
      · intro idx hi1 hi2
        have hidx : idx < M := by simpa only [List.length_ofFn] using hi1
        rw [List.getElem_ofFn, hdeg_pt ⟨idx, hidx⟩]
        cases idx with
        | zero => simp only [↓reduceIte, List.getElem_cons_zero]
        | succ n =>
          have hn' : n < (P1 ++ P2 ++ P3).length := by
            simp only [List.length_append, hl1P, hl2P, hl3P]
            clear * - hl₁ hl₂ hl₃ hMeq hidx; omega
          have hget := congrArg (fun L => L[n + 1]?) hv_ofFn
          simp only [List.getElem?_ofFn, hidx, ↓reduceDIte, List.getElem?_cons_succ,
            List.getElem?_eq_getElem hn'] at hget
          have hveq : v ⟨n + 1, hidx⟩ = (P1 ++ P2 ++ P3)[n]'hn' := Option.some.inj hget
          simp only [Nat.succ_ne_zero, ↓reduceIte, List.getElem_cons_succ, List.getElem_map, hveq]
    rw [hfn]; simp only [← Multiset.cons_coe]; congr 1
    have hms := congrArg (Multiset.map (· + 2)) hP_ms
    simp only [Multiset.map_coe, List.map_map] at hms
    exact hms.symm

private lemma p2b_3B_kpos_sr0_slots {s1 s2 s3 a0 a1 a2 : ℕ}
    (htot : a0 + a1 + a2 ≤ s1 + s2 + s3)
    (h0 : a0 ≤ s1 + s3) (h1 : a1 ≤ s1 + s2) (h2 : a2 ≤ s2 + s3) :
    ∃ x10 x11 x21 x22 x32 x30 : ℕ,
      x10 + x30 = a0 ∧ x11 + x21 = a1 ∧ x22 + x32 = a2 ∧
      x10 + x11 ≤ s1 ∧ x21 + x22 ≤ s2 ∧ x32 + x30 ≤ s3 := by
  let x10 := min (min a0 s1) (s1 + s2 - a1)
  let x30 := a0 - x10
  let s1' := s1 - x10
  let s3' := s3 - x30
  let x11 := min a1 s1'
  let x21 := a1 - x11
  let x22 := min a2 (s2 - x21)
  let x32 := a2 - x22
  refine ⟨x10, x11, x21, x22, x32, x30, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [x10, x30, s1', s3', x11, x21, x22, x32]; omega)

private lemma p2b_3B_kpos_sr0_build_triple {d p q t s rb M c0 k l1 l2 l3 : ℕ}
    {a b c : Multiset ℕ} {chains rem_int : List ℕ}
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3) (hMeq : M = l1 + l2 + l3 - 2)
    (hc0 : 3 ≤ c0)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate 1 1)
    (hrb : rb = M + k + s + 1) (hm_tot : t + p + q = 2 * M + 3 * k + 4)
    (hch_eq : chains = List.replicate k 1) (hs_eq : s = k)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = k + 2)
    (hnh_le : k + 2 - (c0 - 3) % 2 ≤ M - 1)
    (hrem_perm : (rem_int : Multiset ℕ) =
      Multiset.replicate (k + 2 - (c0 - 3) % 2) 1 +
      Multiset.replicate (M - 1 - (k + 2 - (c0 - 3) % 2)) 0)
    (r0 r1 : Fin 3) (H0 H1 H2 : ℕ)
    (hF0 : l1 + l3 - 1 + 3 * H0 + (if r0 = 0 then 2 else 0) + (if r1 = 0 then 1 else 0) = t)
    (hF1 : l1 + l2 - 1 + 3 * H1 + (if r0 = 1 then 2 else 0) + (if r1 = 1 then 1 else 0) = p)
    (hF2 : l2 + l3 - 1 + 3 * H2 + (if r0 = 2 then 2 else 0) + (if r1 = 2 then 1 else 0) = q)
    (ha0 : H0 + (if (c0 - 3) % 2 = 0 ∧ r0 = 0 then 1 else 0) + (if r1 = 0 then 1 else 0) ≤
      (l1 - 1) + (l3 - 1))
    (ha1 : H1 + (if (c0 - 3) % 2 = 0 ∧ r0 = 1 then 1 else 0) + (if r1 = 1 then 1 else 0) ≤
      (l1 - 1) + (l2 - 1))
    (ha2 : H2 + (if (c0 - 3) % 2 = 0 ∧ r0 = 2 then 1 else 0) + (if r1 = 2 then 1 else 0) ≤
      (l2 - 1) + (l3 - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let o0 := (c0 - 3) % 2
  have ho0_le : o0 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hHk : H0 + H1 + H2 = k := by
    fin_cases r0 <;> fin_cases r1 <;> (simp at hF0 hF1 hF2; clear * - hl1 hl2 hl3 hMeq hm_tot hF0 hF1 hF2; omega)
  let b0 := if o0 = 0 ∧ r0 = 0 then 1 else 0
  let b1' := if o0 = 0 ∧ r0 = 1 then 1 else 0
  let b2 := if o0 = 0 ∧ r0 = 2 then 1 else 0
  let e0 := if r1 = 0 then 1 else 0
  let e1 := if r1 = 1 then 1 else 0
  let e2 := if r1 = 2 then 1 else 0
  have ho0 : o0 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hb_s : b0 + b1' + b2 = 1 - o0 := by
    dsimp only [b0, b1', b2]
    by_cases ho : o0 = 0
    · fin_cases r0 <;> simp [ho]
    · have ho1 : o0 = 1 := by clear * - ho ho0; omega
      fin_cases r0 <;> simp [ho1]
  have he_s : e0 + e1 + e2 = 1 := by dsimp only [e0, e1, e2]; fin_cases r1 <;> simp
  have ha_sum : (H0 + b0 + e0) + (H1 + b1' + e1) + (H2 + b2 + e2) ≤
      (l1 - 1) + (l2 - 1) + (l3 - 1) := by omega
  rcases p2b_3B_kpos_sr0_slots ha_sum ha0 ha1 ha2 with
    ⟨x10, x11, x21, x22, x32, x30, hx0, hx1, hx2, hs1, hs2, hs3⟩
  let pool0 : List (ℕ × Fin 5) :=
    List.replicate H0 (1, 0) ++ List.replicate b0 (1, 3) ++ List.replicate e0 (1, 4)
  let pool1 : List (ℕ × Fin 5) :=
    List.replicate H1 (1, 1) ++ List.replicate b1' (1, 3) ++ List.replicate e1 (1, 4)
  let pool2 : List (ℕ × Fin 5) :=
    List.replicate H2 (1, 2) ++ List.replicate b2 (1, 3) ++ List.replicate e2 (1, 4)
  let P1 : List (ℕ × Fin 5) :=
    pool0.take x10 ++ pool1.take x11 ++ List.replicate ((l1 - 1) - (x10 + x11)) (0, 4)
  let P2 : List (ℕ × Fin 5) :=
    pool1.drop x11 ++ pool2.take x22 ++ List.replicate ((l2 - 1) - (x21 + x22)) (0, 4)
  let P3 : List (ℕ × Fin 5) :=
    pool2.drop x22 ++ pool0.drop x10 ++ List.replicate ((l3 - 1) - (x32 + x30)) (0, 4)
  have hp0l : pool0.length = H0 + b0 + e0 := by simp [pool0]; omega
  have hp1l : pool1.length = H1 + b1' + e1 := by simp [pool1]; omega
  have hp2l : pool2.length = H2 + b2 + e2 := by simp [pool2]; omega
  have hP_perm : ((P1 ++ P2 ++ P3 : List (ℕ × Fin 5)) : Multiset (ℕ × Fin 5)) =
      (pool0 : Multiset (ℕ × Fin 5)) + (pool1 : Multiset (ℕ × Fin 5)) +
      (pool2 : Multiset (ℕ × Fin 5)) +
      Multiset.replicate (M - 1 - (k + 2 - o0)) (0, 4) := by
    have h0s : (pool0.take x10 : Multiset (ℕ × Fin 5)) + (pool0.drop x10 : Multiset (ℕ × Fin 5)) =
        (pool0 : Multiset (ℕ × Fin 5)) :=
      (Multiset.coe_add _ _).trans (congrArg Multiset.ofList (List.take_append_drop _ _))
    have h1s : (pool1.take x11 : Multiset (ℕ × Fin 5)) + (pool1.drop x11 : Multiset (ℕ × Fin 5)) =
        (pool1 : Multiset (ℕ × Fin 5)) :=
      (Multiset.coe_add _ _).trans (congrArg Multiset.ofList (List.take_append_drop _ _))
    have h2s : (pool2.take x22 : Multiset (ℕ × Fin 5)) + (pool2.drop x22 : Multiset (ℕ × Fin 5)) =
        (pool2 : Multiset (ℕ × Fin 5)) :=
      (Multiset.coe_add _ _).trans (congrArg Multiset.ofList (List.take_append_drop _ _))
    have hz_s : ((l1 - 1) - (x10 + x11)) + ((l2 - 1) - (x21 + x22)) + ((l3 - 1) - (x32 + x30)) =
        M - 1 - (k + 2 - o0) := by
      clear * - hl1 hl2 hl3 hMeq hnh_le hHk hb_s he_s hx0 hx1 hx2 hs1 hs2 hs3; omega
    have hP1 : (P1 : Multiset (ℕ × Fin 5)) =
        (pool0.take x10 : Multiset _) + (pool1.take x11 : Multiset _) +
        Multiset.replicate ((l1 - 1) - (x10 + x11)) (0, 4) := by
      dsimp only [P1]; rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate]
    have hP2 : (P2 : Multiset (ℕ × Fin 5)) =
        (pool1.drop x11 : Multiset _) + (pool2.take x22 : Multiset _) +
        Multiset.replicate ((l2 - 1) - (x21 + x22)) (0, 4) := by
      dsimp only [P2]; rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate]
    have hP3 : (P3 : Multiset (ℕ × Fin 5)) =
        (pool2.drop x22 : Multiset _) + (pool0.drop x10 : Multiset _) +
        Multiset.replicate ((l3 - 1) - (x32 + x30)) (0, 4) := by
      dsimp only [P3]; rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate]
    rw [← Multiset.coe_add, ← Multiset.coe_add, hP1, hP2, hP3,
      ← h0s, ← h1s, ← h2s, ← hz_s, Multiset.replicate_add, Multiset.replicate_add]; abel
  have hflt_cnt : ∀ (pr : ℕ × Fin 5 → Bool),
      ((P1 ++ P2 ++ P3).filter pr).length =
      (pool0.filter pr).length + (pool1.filter pr).length + (pool2.filter pr).length +
      (if pr (0, 4) then M - 1 - (k + 2 - o0) else 0) := fun pr => by
    have h1 := congrArg (fun m : Multiset (ℕ × Fin 5) => (m.filter (fun x => pr x = true)).card) hP_perm
    have hcoe : ∀ L : List (ℕ × Fin 5), ((L : Multiset (ℕ × Fin 5)).filter (fun x => pr x = true)).card =
        (L.filter pr).length := fun L => by
      simp [Multiset.filter_coe]
    have hfr : ((Multiset.replicate (M - 1 - (k + 2 - o0)) (0, 4)).filter (fun x => pr x = true)).card =
        if pr (0, 4) then M - 1 - (k + 2 - o0) else 0 := by
      rw [← Multiset.coe_replicate, hcoe, List.filter_replicate]; split_ifs <;> simp
    simp only [Multiset.filter_add, Multiset.card_add, hcoe, hfr] at h1
    exact h1
  have hch_ms : ((List.replicate H0 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
      ((List.replicate H1 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
      ((List.replicate H2 1).map (fun lp => 1 + 2 * lp) : Multiset ℕ) =
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) := by
    simp [hch_eq, List.map_replicate, hHk]
  have hsum_wf_le : ∀ (L : List (ℕ × Fin 5)),
      (∀ q ∈ L, q.1 = 0 ∨ q.1 = 1) →
      (L.map (fun q => if q.2 = 4 then (q.1 + 1) / 2 else (q.1 - 1) / 2)).sum =
      (L.filter (fun q => q.2 == 4 && q.1 == 1)).length := fun L => by
    induction L with
    | nil => intro _; simp
    | cons u us ih =>
      intro h01
      have hu : (if u.2 = 4 then (u.1 + 1) / 2 else (u.1 - 1) / 2) =
          if u.2 = 4 ∧ u.1 = 1 then 1 else 0 := by
        rcases h01 u (by simp) with h0 | h1
        · by_cases h4 : u.2 = 4 <;> simp [h0, h4]
        · by_cases h4 : u.2 = 4 <;> simp [h1, h4]
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hu,
        ih (fun x hx => h01 x (by simp [hx]))]
      by_cases h41 : u.2 = 4 ∧ u.1 = 1
      · simp [h41]; omega
      · have hf : (u.2 == 4 && u.1 == 1) = false := by
          by_cases h4 : u.2 = 4
          · have h1 : u.1 ≠ 1 := fun h => h41 ⟨h4, h⟩
            simp [h4, h1]
          · simp [h4]
        simp [h41, hf]
  have hP01 : ∀ L ∈ [P1, P2, P3], ∀ q ∈ L, q.1 = 0 ∨ q.1 = 1 := by
    have hp01 : ∀ q ∈ pool0, q.1 = 1 := fun q hq => by
      simp [pool0] at hq; rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have hp11 : ∀ q ∈ pool1, q.1 = 1 := fun q hq => by
      simp [pool1] at hq; rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have hp21 : ∀ q ∈ pool2, q.1 = 1 := fun q hq => by
      simp [pool2] at hq; rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    intro L hL q hq
    simp at hL; rcases hL with rfl | rfl | rfl
    · simp [P1] at hq; rcases hq with h | h | ⟨_, rfl⟩
      · exact Or.inr (hp01 _ (List.mem_of_mem_take h))
      · exact Or.inr (hp11 _ (List.mem_of_mem_take h))
      · exact Or.inl rfl
    · simp [P2] at hq; rcases hq with h | h | ⟨_, rfl⟩
      · exact Or.inr (hp11 _ (List.mem_of_mem_drop h))
      · exact Or.inr (hp21 _ (List.mem_of_mem_take h))
      · exact Or.inl rfl
    · simp [P3] at hq; rcases hq with h | h | ⟨_, rfl⟩
      · exact Or.inr (hp21 _ (List.mem_of_mem_drop h))
      · exact Or.inr (hp01 _ (List.mem_of_mem_drop h))
      · exact Or.inl rfl
  refine p2b_3B_kpos_build (ch0 := List.replicate H0 1) (ch1 := List.replicate H1 1)
    (ch2 := List.replicate H2 1) (sr := 0) hl1 hl2 hl3 hMeq hc0 ha_eq hdA hb_eq
    (by simp [hHk, hrb]) (by simp [hHk, hs_eq]) (by rw [hch_ms]; exact hc_eq)
    r0 (if r1 = 0 then 1 else 0) (if r1 = 1 then 1 else 0) (if r1 = 2 then 1 else 0)
    (by fin_cases r1 <;> simp)
    (by simp only [List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one]; clear * - hF0; omega)
    (by simp only [List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one]; clear * - hF1; omega)
    (by simp only [List.length_replicate, List.sum_replicate, smul_eq_mul, mul_one]; clear * - hF2; omega)
    P1 P2 P3
    (by simp only [P1, List.length_append, List.length_take, List.length_replicate, hp0l, hp1l]; clear * - hx0 hx1 hs1; omega)
    (by simp only [P2, List.length_append, List.length_drop, List.length_take, List.length_replicate, hp1l, hp2l]; clear * - hx1 hx2 hs2; omega)
    (by simp only [P3, List.length_append, List.length_drop, List.length_replicate, hp2l, hp0l]; clear * - hx2 hx0 hs3; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [hHk, hsum_ec]; omega)
    ?_ ?_ ?_
  · intro q hq; simp [P1] at hq; rcases hq with h | h | ⟨_, rfl⟩
    · have hm := List.mem_of_mem_take h; simp [pool0] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨hb, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
      · exact ⟨by decide, fun _ hr2 => by
          dsimp only [b0] at hb; split_ifs at hb with hc
          · rw [hr2] at hc; exact absurd hc.2 (by decide)
          · exact hb rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · have hm := List.mem_of_mem_take h; simp [pool1] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨hb, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
      · exact ⟨by decide, fun _ hr2 => by
          dsimp only [b1'] at hb; split_ifs at hb with hc
          · rw [hr2] at hc; exact absurd hc.2 (by decide)
          · exact hb rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
  · intro q hq; simp [P2] at hq; rcases hq with h | h | ⟨_, rfl⟩
    · have hm := List.mem_of_mem_drop h; simp [pool1] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨hb, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
      · exact ⟨by decide, fun _ hr0' => by
          dsimp only [b1'] at hb; split_ifs at hb with hc
          · rw [hr0'] at hc; exact absurd hc.2 (by decide)
          · exact hb rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · have hm := List.mem_of_mem_take h; simp [pool2] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨hb, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
      · exact ⟨by decide, fun _ hr0' => by
          dsimp only [b2] at hb; split_ifs at hb with hc
          · rw [hr0'] at hc; exact absurd hc.2 (by decide)
          · exact hb rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
  · intro q hq; simp [P3] at hq; rcases hq with h | h | ⟨_, rfl⟩
    · have hm := List.mem_of_mem_drop h; simp [pool2] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨hb, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
      · exact ⟨by decide, fun _ hr1' => by
          dsimp only [b2] at hb; split_ifs at hb with hc
          · rw [hr1'] at hc; exact absurd hc.2 (by decide)
          · exact hb rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · have hm := List.mem_of_mem_drop h; simp [pool0] at hm
      rcases hm with ⟨_, rfl⟩ | ⟨hb, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
      · exact ⟨by decide, fun _ hr1' => by
          dsimp only [b0] at hb; split_ifs at hb with hc
          · rw [hr1'] at hc; exact absurd hc.2 (by decide)
          · exact hb rfl⟩
      · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
  · intro q hq hne4
    have hqm : q ∈ (P1 ++ P2 ++ P3 : Multiset (ℕ × Fin 5)) := by simpa using hq
    rw [hP_perm] at hqm
    simp only [Multiset.mem_add, Multiset.mem_coe, Multiset.mem_replicate, pool0, pool1, pool2,
      List.mem_append, List.mem_replicate] at hqm
    rcases hqm with ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩)) |
      ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩)) | ⟨_, rfl⟩
    · rfl
    · rfl
    · exact absurd rfl hne4
    · rfl
    · rfl
    · exact absurd rfl hne4
    · rfl
    · rfl
    · exact absurd rfl hne4
    · exact absurd rfl hne4
  · have hm := congrArg (Multiset.map Prod.fst) hP_perm
    rw [hrem_perm, ← Multiset.map_coe, hm]
    have hmp0 : ((pool0 : Multiset (ℕ × Fin 5)).map Prod.fst) = Multiset.replicate (H0 + b0 + e0) 1 := by
      simp [pool0, Multiset.coe_replicate, add_assoc]
    have hmp1 : ((pool1 : Multiset (ℕ × Fin 5)).map Prod.fst) = Multiset.replicate (H1 + b1' + e1) 1 := by
      simp [pool1, Multiset.coe_replicate, add_assoc]
    have hmp2 : ((pool2 : Multiset (ℕ × Fin 5)).map Prod.fst) = Multiset.replicate (H2 + b2 + e2) 1 := by
      simp [pool2, Multiset.coe_replicate, add_assoc]
    simp only [Multiset.map_add, hmp0, hmp1, hmp2, Multiset.map_replicate, ← Multiset.replicate_add]
    congr 2; clear * - hHk hb_s he_s ho0_le; omega
  · rw [hflt_cnt]; simp [pool0, pool1, pool2]
  · rw [hflt_cnt]; simp [pool0, pool1, pool2]
  · rw [hflt_cnt]; simp [pool0, pool1, pool2]
  · rw [hflt_cnt]
    have h3 : (pool0.filter (fun q => q.2 == 3)).length = b0 ∧
        (pool1.filter (fun q => q.2 == 3)).length = b1' ∧
        (pool2.filter (fun q => q.2 == 3)).length = b2 := by
      simp [pool0, pool1, pool2]
    have h04_3 : ((0, (4 : Fin 5)).2 == 3) = false := by decide
    rw [h3.1, h3.2.1, h3.2.2, h04_3]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact hb_s
  · rw [hflt_cnt]
    have h4 : (pool0.filter (fun q => q.2 == 4 && q.1 % 2 == 1)).length = e0 ∧
        (pool1.filter (fun q => q.2 == 4 && q.1 % 2 == 1)).length = e1 ∧
        (pool2.filter (fun q => q.2 == 4 && q.1 % 2 == 1)).length = e2 := by
      simp [pool0, pool1, pool2]
    have h04_4 : ((0, (4 : Fin 5)).2 == 4 && (0, (4 : Fin 5)).1 % 2 == 1) = false := by decide
    rw [h4.1, h4.2.1, h4.2.2, h04_4]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact he_s
  · rw [hsum_wf_le P1 (hP01 P1 (by simp))]
    have h04_flt : ((0, (4 : Fin 5)).2 == 4 && (0, (4 : Fin 5)).1 == 1) = false := by decide
    have hle : (P1.filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
        (pool0.filter (fun q => q.2 == 4 && q.1 == 1)).length +
        (pool1.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
      simp only [P1, List.filter_append, List.length_append, List.filter_replicate, h04_flt,
        Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      have h0' : ((pool0.take x10).filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
          (pool0.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
        have := congrArg (fun L => (L.filter (fun q : ℕ × Fin 5 => q.2 == 4 && q.1 == 1)).length)
          (List.take_append_drop x10 pool0)
        simp only [List.filter_append, List.length_append] at this; omega
      have h1' : ((pool1.take x11).filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
          (pool1.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
        have := congrArg (fun L => (L.filter (fun q : ℕ × Fin 5 => q.2 == 4 && q.1 == 1)).length)
          (List.take_append_drop x11 pool1)
        simp only [List.filter_append, List.length_append] at this; omega
      clear * - h0' h1'; omega
    have hp01 : (pool0.filter (fun q => q.2 == 4 && q.1 == 1)).length +
        (pool1.filter (fun q => q.2 == 4 && q.1 == 1)).length = e0 + e1 := by
      simp [pool0, pool1]
    dsimp only [e0, e1] at hp01; clear * - hle hp01; omega
  · rw [hsum_wf_le P2 (hP01 P2 (by simp))]
    have h04_flt : ((0, (4 : Fin 5)).2 == 4 && (0, (4 : Fin 5)).1 == 1) = false := by decide
    have hle : (P2.filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
        (pool1.filter (fun q => q.2 == 4 && q.1 == 1)).length +
        (pool2.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
      simp only [P2, List.filter_append, List.length_append, List.filter_replicate, h04_flt,
        Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      have h1' : ((pool1.drop x11).filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
          (pool1.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
        have := congrArg (fun L => (L.filter (fun q : ℕ × Fin 5 => q.2 == 4 && q.1 == 1)).length)
          (List.take_append_drop x11 pool1)
        simp only [List.filter_append, List.length_append] at this; omega
      have h2' : ((pool2.take x22).filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
          (pool2.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
        have := congrArg (fun L => (L.filter (fun q : ℕ × Fin 5 => q.2 == 4 && q.1 == 1)).length)
          (List.take_append_drop x22 pool2)
        simp only [List.filter_append, List.length_append] at this; omega
      clear * - h1' h2'; omega
    have hp12 : (pool1.filter (fun q => q.2 == 4 && q.1 == 1)).length +
        (pool2.filter (fun q => q.2 == 4 && q.1 == 1)).length = e1 + e2 := by
      simp [pool1, pool2]
    dsimp only [e1, e2] at hp12; clear * - hle hp12; omega
  · rw [hsum_wf_le P3 (hP01 P3 (by simp))]
    have h04_flt : ((0, (4 : Fin 5)).2 == 4 && (0, (4 : Fin 5)).1 == 1) = false := by decide
    have hle : (P3.filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
        (pool2.filter (fun q => q.2 == 4 && q.1 == 1)).length +
        (pool0.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
      simp only [P3, List.filter_append, List.length_append, List.filter_replicate, h04_flt,
        Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      have h2' : ((pool2.drop x22).filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
          (pool2.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
        have := congrArg (fun L => (L.filter (fun q : ℕ × Fin 5 => q.2 == 4 && q.1 == 1)).length)
          (List.take_append_drop x22 pool2)
        simp only [List.filter_append, List.length_append] at this; omega
      have h0' : ((pool0.drop x10).filter (fun q => q.2 == 4 && q.1 == 1)).length ≤
          (pool0.filter (fun q => q.2 == 4 && q.1 == 1)).length := by
        have := congrArg (fun L => (L.filter (fun q : ℕ × Fin 5 => q.2 == 4 && q.1 == 1)).length)
          (List.take_append_drop x10 pool0)
        simp only [List.filter_append, List.length_append] at this; omega
      clear * - h2' h0'; omega
    have hp20 : (pool2.filter (fun q => q.2 == 4 && q.1 == 1)).length +
        (pool0.filter (fun q => q.2 == 4 && q.1 == 1)).length = e2 + e0 := by
      simp [pool2, pool0]
    dsimp only [e2, e0] at hp20; clear * - hle hp20; omega

private lemma p2b_sr0_slot_bound {m S o0 : ℕ} {r0 r1 i : Fin 3}
    (hl : (if r0 = i then 2 else 0) + (if r1 = i then 1 else 0) ≤ m)
    (hm : (m - (if r0 = i then 2 else 0) - (if r1 = i then 1 else 0)) % 3 = 0)
    (hbd : m = 0 ∨ m + 2 ≤ 3 * S) :
    (m - (if r0 = i then 2 else 0) - (if r1 = i then 1 else 0)) / 3 +
      (if o0 = 0 ∧ r0 = i then 1 else 0) + (if r1 = i then 1 else 0) ≤ S := by
  by_cases h0 : r0 = i <;> by_cases h1 : r1 = i
  · simp only [h0, h1, ↓reduceIte, and_true] at hl hm ⊢
    rcases hbd with rfl | hbd <;> split_ifs <;> omega
  · simp only [h0, h1, ↓reduceIte, and_true, add_zero] at hl hm ⊢
    rcases hbd with rfl | hbd <;> split_ifs <;> omega
  · simp only [h0, h1, ↓reduceIte, and_false, zero_add] at hl hm ⊢
    rcases hbd with rfl | hbd <;> omega
  · simp only [h0, h1, ↓reduceIte, and_false, add_zero] at hl hm ⊢
    rcases hbd with rfl | hbd <;> omega

private lemma p2b_3B_kpos_sr0_mod3_pick {M p q t k o0 l1 l2 l3 : ℕ}
    (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3) (hMeq : M = l1 + l2 + l3 - 2)
    (hm_tot : t + p + q = 2 * M + 3 * k + 4) (hnh_le : k + 2 - o0 ≤ M - 1) (ho0 : o0 ≤ 1)
    (hF0 : l1 + l3 - 1 ≤ t) (hF1 : l1 + l2 - 1 ≤ p) (hF2 : l2 + l3 - 1 ≤ q)
    (hne1 : ¬ ((t - (l1 + l3 - 1)) % 3 = 1 ∧ (p - (l1 + l2 - 1)) % 3 = 1 ∧ (q - (l2 + l3 - 1)) % 3 = 1))
    (hne2 : ¬ ((t - (l1 + l3 - 1)) % 3 = 2 ∧ (p - (l1 + l2 - 1)) % 3 = 2 ∧ (q - (l2 + l3 - 1)) % 3 = 2))
    (hs0 : l2 = 1 ∨ t - (l1 + l3 - 1) = 0 ∨ t - (l1 + l3 - 1) + 2 ≤ 3 * (l1 + l3 - 2))
    (hs1 : l3 = 1 ∨ p - (l1 + l2 - 1) = 0 ∨ p - (l1 + l2 - 1) + 2 ≤ 3 * (l1 + l2 - 2))
    (hs2 : l1 = 1 ∨ q - (l2 + l3 - 1) = 0 ∨ q - (l2 + l3 - 1) + 2 ≤ 3 * (l2 + l3 - 2)) :
    ∃ (r0 r1 : Fin 3) (H0 H1 H2 : ℕ),
      l1 + l3 - 1 + 3 * H0 + (if r0 = 0 then 2 else 0) + (if r1 = 0 then 1 else 0) = t ∧
      l1 + l2 - 1 + 3 * H1 + (if r0 = 1 then 2 else 0) + (if r1 = 1 then 1 else 0) = p ∧
      l2 + l3 - 1 + 3 * H2 + (if r0 = 2 then 2 else 0) + (if r1 = 2 then 1 else 0) = q ∧
      H0 + (if o0 = 0 ∧ r0 = 0 then 1 else 0) + (if r1 = 0 then 1 else 0) ≤ (l1 - 1) + (l3 - 1) ∧
      H1 + (if o0 = 0 ∧ r0 = 1 then 1 else 0) + (if r1 = 1 then 1 else 0) ≤ (l1 - 1) + (l2 - 1) ∧
      H2 + (if o0 = 0 ∧ r0 = 2 then 1 else 0) + (if r1 = 2 then 1 else 0) ≤ (l2 - 1) + (l3 - 1) := by
  let m0 := t - (l1 + l3 - 1); let m1 := p - (l1 + l2 - 1); let m2 := q - (l2 + l3 - 1)
  have hmsum : m0 + m1 + m2 = 3 * k + 3 := by
    dsimp only [m0, m1, m2]; clear * - hl1 hl2 hl3 hMeq hm_tot hF0 hF1 hF2; omega
  have hmk : ∀ (r0 r1 : Fin 3),
      (if r0 = 0 then 2 else 0) + (if r1 = 0 then 1 else 0) ≤ m0 →
      (if r0 = 1 then 2 else 0) + (if r1 = 1 then 1 else 0) ≤ m1 →
      (if r0 = 2 then 2 else 0) + (if r1 = 2 then 1 else 0) ≤ m2 →
      (m0 - (if r0 = 0 then 2 else 0) - (if r1 = 0 then 1 else 0)) % 3 = 0 →
      (m1 - (if r0 = 1 then 2 else 0) - (if r1 = 1 then 1 else 0)) % 3 = 0 →
      (m2 - (if r0 = 2 then 2 else 0) - (if r1 = 2 then 1 else 0)) % 3 = 0 →
      ∃ (r0' r1' : Fin 3) (H0 H1 H2 : ℕ),
        l1 + l3 - 1 + 3 * H0 + (if r0' = 0 then 2 else 0) + (if r1' = 0 then 1 else 0) = t ∧
        l1 + l2 - 1 + 3 * H1 + (if r0' = 1 then 2 else 0) + (if r1' = 1 then 1 else 0) = p ∧
        l2 + l3 - 1 + 3 * H2 + (if r0' = 2 then 2 else 0) + (if r1' = 2 then 1 else 0) = q ∧
        H0 + (if o0 = 0 ∧ r0' = 0 then 1 else 0) + (if r1' = 0 then 1 else 0) ≤ (l1 - 1) + (l3 - 1) ∧
        H1 + (if o0 = 0 ∧ r0' = 1 then 1 else 0) + (if r1' = 1 then 1 else 0) ≤ (l1 - 1) + (l2 - 1) ∧
        H2 + (if o0 = 0 ∧ r0' = 2 then 1 else 0) + (if r1' = 2 then 1 else 0) ≤ (l2 - 1) + (l3 - 1) := by
    intro r0 r1 h0l h1l h2l hm0 hm1 hm2
    obtain ⟨H0, hH0⟩ : ∃ x, x = (m0 - (if r0 = 0 then 2 else 0) - (if r1 = 0 then 1 else 0)) / 3 := ⟨_, rfl⟩
    obtain ⟨H1, hH1⟩ : ∃ x, x = (m1 - (if r0 = 1 then 2 else 0) - (if r1 = 1 then 1 else 0)) / 3 := ⟨_, rfl⟩
    obtain ⟨H2, hH2⟩ : ∃ x, x = (m2 - (if r0 = 2 then 2 else 0) - (if r1 = 2 then 1 else 0)) / 3 := ⟨_, rfl⟩
    have hHsum : H0 + H1 + H2 = k := by
      rw [hH0, hH1, hH2]
      clear * - hmsum h0l h1l h2l hm0 hm1 hm2
      fin_cases r0 <;> fin_cases r1 <;> (simp at h0l h1l h2l hm0 hm1 hm2 ⊢; omega)
    refine ⟨r0, r1, H0, H1, H2,
      by rw [hH0]; dsimp only [m0] at h0l hm0 ⊢; clear * - hF0 h0l hm0; omega,
      by rw [hH1]; dsimp only [m1] at h1l hm1 ⊢; clear * - hF1 h1l hm1; omega,
      by rw [hH2]; dsimp only [m2] at h2l hm2 ⊢; clear * - hF2 h2l hm2; omega, ?_, ?_, ?_⟩
    · rcases hs0 with rfl | h0' | h0'
      · have hle_if0 : (if o0 = 0 ∧ r0 = 0 then 1 else 0) ≤ 1 - o0 := by
          by_cases h : o0 = 0 ∧ r0 = 0
          · rw [if_pos h]; have := h.1; clear * - this; omega
          · rw [if_neg h]; exact Nat.zero_le _
        have hle_if1 : (if r1 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        clear * - hl1 hl3 hMeq hnh_le ho0 hHsum hle_if0 hle_if1; omega
      · rw [hH0]; exact p2b_sr0_slot_bound h0l hm0 (Or.inl h0')
      · rw [hH0]; exact p2b_sr0_slot_bound h0l hm0 (Or.inr (by clear * - hl1 hl3 h0'; omega))
    · rcases hs1 with rfl | h1' | h1'
      · have hle_if0 : (if o0 = 0 ∧ r0 = 1 then 1 else 0) ≤ 1 - o0 := by
          by_cases h : o0 = 0 ∧ r0 = 1
          · rw [if_pos h]; have := h.1; clear * - this; omega
          · rw [if_neg h]; exact Nat.zero_le _
        have hle_if1 : (if r1 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        clear * - hl1 hl2 hMeq hnh_le ho0 hHsum hle_if0 hle_if1; omega
      · rw [hH1]; exact p2b_sr0_slot_bound h1l hm1 (Or.inl h1')
      · rw [hH1]; exact p2b_sr0_slot_bound h1l hm1 (Or.inr (by clear * - hl1 hl2 h1'; omega))
    · rcases hs2 with rfl | h2' | h2'
      · have hle_if0 : (if o0 = 0 ∧ r0 = 2 then 1 else 0) ≤ 1 - o0 := by
          by_cases h : o0 = 0 ∧ r0 = 2
          · rw [if_pos h]; have := h.1; clear * - this; omega
          · rw [if_neg h]; exact Nat.zero_le _
        have hle_if1 : (if r1 = 2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        clear * - hl2 hl3 hMeq hnh_le ho0 hHsum hle_if0 hle_if1; omega
      · rw [hH2]; exact p2b_sr0_slot_bound h2l hm2 (Or.inl h2')
      · rw [hH2]; exact p2b_sr0_slot_bound h2l hm2 (Or.inr (by clear * - hl2 hl3 h2'; omega))
  by_cases h000 : m0 % 3 = 0 ∧ m1 % 3 = 0 ∧ m2 % 3 = 0
  · by_cases hm0_mx : m1 ≤ m0 ∧ m2 ≤ m0
    · exact hmk 0 0 (by simp; clear * - hmsum h000 hm0_mx; omega) (by simp) (by simp)
        (by simp; clear * - hmsum h000 hm0_mx; omega) (by simp; clear * - h000; omega) (by simp; clear * - h000; omega)
    · by_cases hm1_mx : m2 ≤ m1
      · exact hmk 1 1 (by simp) (by simp; clear * - hmsum h000 hm0_mx hm1_mx; omega) (by simp)
          (by simp; clear * - h000; omega) (by simp; clear * - hmsum h000 hm0_mx hm1_mx; omega) (by simp; clear * - h000; omega)
      · exact hmk 2 2 (by simp) (by simp) (by simp; clear * - hmsum h000 hm0_mx hm1_mx; omega)
          (by simp; clear * - h000; omega) (by simp; clear * - h000; omega) (by simp; clear * - hmsum h000 hm0_mx hm1_mx; omega)
  · by_cases h02 : m0 % 3 = 2
    · by_cases h11 : m1 % 3 = 1
      · exact hmk 0 1 (by simp; clear * - h02; omega) (by simp; clear * - h11; omega) (by simp)
          (by simp; clear * - h02; omega) (by simp; clear * - h11; omega) (by simp; clear * - hmsum h02 h11; omega)
      · exact hmk 0 2 (by simp; clear * - h02; omega) (by simp) (by simp; clear * - hmsum hne2 h02 h11; omega)
          (by simp; clear * - h02; omega) (by simp; clear * - hmsum hne2 h02 h11; omega) (by simp; clear * - hmsum hne2 h02 h11; omega)
    · by_cases h12 : m1 % 3 = 2
      · by_cases h01 : m0 % 3 = 1
        · exact hmk 1 0 (by simp; clear * - h01; omega) (by simp; clear * - h12; omega) (by simp)
            (by simp; clear * - h01; omega) (by simp; clear * - h12; omega) (by simp; clear * - hmsum h01 h12; omega)
        · exact hmk 1 2 (by simp) (by simp; clear * - h12; omega) (by simp; clear * - hmsum h02 h12 h01; omega)
            (by simp; clear * - h02 h01; omega) (by simp; clear * - h12; omega) (by simp; clear * - hmsum h02 h12 h01; omega)
      · by_cases h01 : m0 % 3 = 1
        · exact hmk 2 0 (by simp; clear * - h01; omega) (by simp) (by simp; clear * - hmsum hne1 h12 h01; omega)
            (by simp; clear * - h01; omega) (by simp; clear * - hmsum hne1 h12 h01; omega) (by simp; clear * - hmsum hne1 h12 h01; omega)
        · exact hmk 2 1 (by simp) (by simp; clear * - hmsum h000 h02 h12 h01; omega) (by simp; clear * - hmsum h000 h02 h12 h01; omega)
            (by simp; clear * - h02 h01; omega) (by simp; clear * - hmsum h000 h02 h12 h01; omega) (by simp; clear * - hmsum h000 h02 h12 h01; omega)

private def p2b_sr0_triple_ok (M p q t o0 l1 l2 r0 r1 : ℕ) : Bool :=
  let l3 := M + 2 - l1 - l2
  let f0 := l1 + l3 - 1
  let f1 := l1 + l2 - 1
  let f2 := l2 + l3 - 1
  let d0 := (if r0 = 0 then 2 else 0) + (if r1 = 0 then 1 else 0)
  let d1 := (if r0 = 1 then 2 else 0) + (if r1 = 1 then 1 else 0)
  let d2 := (if r0 = 2 then 2 else 0) + (if r1 = 2 then 1 else 0)
  let b0 := if o0 = 0 ∧ r0 = 0 then 1 else 0
  let b1 := if o0 = 0 ∧ r0 = 1 then 1 else 0
  let b2 := if o0 = 0 ∧ r0 = 2 then 1 else 0
  let e0 := if r1 = 0 then 1 else 0
  let e1 := if r1 = 1 then 1 else 0
  let e2 := if r1 = 2 then 1 else 0
  decide (1 ≤ l1 ∧ 1 ≤ l2 ∧ 1 ≤ l3 ∧ l1 + l2 + l3 = M + 2 ∧
    f0 + d0 ≤ t ∧ f1 + d1 ≤ p ∧ f2 + d2 ≤ q ∧
    (t - f0 - d0) % 3 = 0 ∧ (p - f1 - d1) % 3 = 0 ∧ (q - f2 - d2) % 3 = 0 ∧
    (t - f0 - d0) / 3 + b0 + e0 ≤ (l1 - 1) + (l3 - 1) ∧
    (p - f1 - d1) / 3 + b1 + e1 ≤ (l1 - 1) + (l2 - 1) ∧
    (q - f2 - d2) / 3 + b2 + e2 ≤ (l2 - 1) + (l3 - 1))

private def p2b_sr0_has_triple (M p q t o0 : ℕ) : Bool :=
  (List.range M).any fun a =>
    let l1 := a + 1
    (List.range (M + 1 - l1)).any fun b =>
      let l2 := b + 1
      (List.range 3).any fun r0 =>
        (List.range 3).any fun r1 =>
          p2b_sr0_triple_ok M p q t o0 l1 l2 r0 r1

private lemma p2b_sr0_small_check :
    (List.range 4).all (fun iM =>
      let M := iM + 3
      (List.range 2).all (fun o0 =>
        (List.range (M - 2)).all (fun ik =>
          let k := ik + 1
          let tot := 2 * M + 3 * k + 4
          if k + 2 - o0 ≤ M - 1 then
            (List.range 8).all (fun ip =>
              let p := ip + 2
              (List.range 12).all (fun iq =>
                let q := iq + 3
                if p ≤ q ∧ p + q ≤ tot then
                  let t := tot - p - q
                  if q ≤ t ∧ ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t) then
                    p2b_sr0_has_triple M p q t o0
                  else true
                else true))
          else true))) = true := by
  decide

private lemma p2b_3B_kpos_sr0_b1_1_large {d p q t s rb M c0 k : ℕ}
    {a b c : Multiset ℕ} {chains rem_int : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (_hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hM7 : 7 ≤ M) (hk1 : 1 ≤ k) (hc0 : 3 ≤ c0)
    (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate 1 1)
    (hrb : rb = M + k + s + 1) (hm_tot : t + p + q = 2 * M + 3 * k + 4)
    (hch_eq : chains = List.replicate k 1) (hs_eq : s = k)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = k + 2)
    (hnh_le : k + 2 - (c0 - 3) % 2 ≤ M - 1)
    (hrem_perm : (rem_int : Multiset ℕ) =
      Multiset.replicate (k + 2 - (c0 - 3) % 2) 1 +
      Multiset.replicate (M - 1 - (k + 2 - (c0 - 3) % 2)) 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let o0 := (c0 - 3) % 2
  have ho0_le : o0 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  obtain ⟨hi0, hhi0⟩ : ∃ x, x = min M t := ⟨_, rfl⟩
  obtain ⟨hi1, hhi1⟩ : ∃ x, x = min M p := ⟨_, rfl⟩
  obtain ⟨hi2, hhi2⟩ : ∃ x, x = min M q := ⟨_, rfl⟩
  obtain ⟨lo0, hlo0⟩ : ∃ x, x = min hi0 ((t + 8) / 4) := ⟨_, rfl⟩
  obtain ⟨lo1, hlo1⟩ : ∃ x, x = min hi1 ((p + 8) / 4) := ⟨_, rfl⟩
  obtain ⟨lo2, hlo2⟩ : ∃ x, x = min hi2 ((q + 8) / 4) := ⟨_, rfl⟩
  have hlo0_ub : 4 * lo0 ≤ t + 8 := by clear * - hlo0; omega
  have hlo1_ub : 4 * lo1 ≤ p + 8 := by clear * - hlo1; omega
  have hlo2_ub : 4 * lo2 ≤ q + 8 := by clear * - hlo2; omega
  have hlo_sum : lo0 + lo1 + lo2 ≤ 2 * M := by
    clear * - hM7 hm_tot hnh_le ho0_le hlo0_ub hlo1_ub hlo2_ub; omega
  have hhi_sum : 2 * M + 2 ≤ hi0 + hi1 + hi2 := by
    clear * - hM7 hp2 hpq hqt hnot3A hm_tot hk1 hhi0 hhi1 hhi2; omega
  have hgoF : ∀ (F0 F1 F2 : ℕ),
      lo0 ≤ F0 → F0 ≤ hi0 → lo1 ≤ F1 → F1 ≤ hi1 → lo2 ≤ F2 → F2 ≤ hi2 →
      F0 + F1 + F2 = 2 * M + 1 →
      ¬ ((t - F0) % 3 = 1 ∧ (p - F1) % 3 = 1 ∧ (q - F2) % 3 = 1) →
      ¬ ((t - F0) % 3 = 2 ∧ (p - F1) % 3 = 2 ∧ (q - F2) % 3 = 2) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro F0 F1 F2 h0a h0b h1a h1b h2a h2b hFsum hne1 hne2
    let l1 := M + 1 - F2; let l2 := M + 1 - F0; let l3 := M + 1 - F1
    have hfl : l1 + l3 - 1 = F0 ∧ l1 + l2 - 1 = F1 ∧ l2 + l3 - 1 = F2 := by
      dsimp only [l1, l2, l3]; clear * - h0b h1b h2b hFsum hhi0 hhi1 hhi2; omega
    rcases p2b_3B_kpos_sr0_mod3_pick (l1 := l1) (l2 := l2) (l3 := l3)
      (by dsimp only [l1]; clear * - h2b hhi2; omega)
      (by dsimp only [l2]; clear * - h0b hhi0; omega)
      (by dsimp only [l3]; clear * - h1b hhi1; omega)
      (by dsimp only [l1, l2, l3]; clear * - h0b h1b h2b hFsum hhi0 hhi1 hhi2; omega)
      hm_tot hnh_le ho0_le
      (by rw [hfl.1]; clear * - h0b hhi0; omega)
      (by rw [hfl.2.1]; clear * - h1b hhi1; omega)
      (by rw [hfl.2.2]; clear * - h2b hhi2; omega)
      (by rw [hfl.1, hfl.2.1, hfl.2.2]; exact hne1)
      (by rw [hfl.1, hfl.2.1, hfl.2.2]; exact hne2)
      (by rw [hfl.1]; dsimp only [l1, l2, l3]; clear * - h0a h0b h1b h2b hFsum hhi0 hhi1 hhi2 hlo0; omega)
      (by rw [hfl.2.1]; dsimp only [l1, l2, l3]; clear * - h1a h0b h1b h2b hFsum hhi0 hhi1 hhi2 hlo1; omega)
      (by rw [hfl.2.2]; dsimp only [l1, l2, l3]; clear * - h2a h0b h1b h2b hFsum hhi0 hhi1 hhi2 hlo2; omega)
      with ⟨r0, r1, H0, H1, H2, h0, h1, h2, ha0, ha1, ha2⟩
    exact p2b_3B_kpos_sr0_build_triple
      (by dsimp only [l1]; clear * - h2b hhi2; omega)
      (by dsimp only [l2]; clear * - h0b hhi0; omega)
      (by dsimp only [l3]; clear * - h1b hhi1; omega)
      (by dsimp only [l1, l2, l3]; clear * - h0b h1b h2b hFsum hhi0 hhi1 hhi2; omega)
      hc0 ha_eq hdA hb_eq hrb hm_tot hch_eq hs_eq hc_eq hsum_ec hnh_le hrem_perm
      r0 r1 H0 H1 H2 h0 h1 h2 ha0 ha1 ha2
  obtain ⟨rem0, hrem0⟩ : ∃ x, x = 2 * M + 1 - (lo0 + lo1 + lo2) := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ x, x = lo0 + min rem0 (hi0 - lo0) := ⟨_, rfl⟩
  obtain ⟨rem1, hrem1⟩ : ∃ x, x = rem0 - (F0 - lo0) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ x, x = lo1 + min rem1 (hi1 - lo1) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ x, x = lo2 + (rem1 - (F1 - lo1)) := ⟨_, rfl⟩
  have hlh0 : lo0 ≤ hi0 := by clear * - hlo0; omega
  have hlh1 : lo1 ≤ hi1 := by clear * - hlo1; omega
  have hlh2 : lo2 ≤ hi2 := by clear * - hlo2; omega
  have hbox : lo0 ≤ F0 ∧ F0 ≤ hi0 ∧ lo1 ≤ F1 ∧ F1 ≤ hi1 ∧ lo2 ≤ F2 ∧ F2 ≤ hi2 ∧
      F0 + F1 + F2 = 2 * M + 1 := by
    clear * - hlo_sum hhi_sum hlh0 hlh1 hlh2 hrem0 hF0 hrem1 hF1 hF2; omega
  by_cases hmod : ¬ ((t - F0) % 3 = 1 ∧ (p - F1) % 3 = 1 ∧ (q - F2) % 3 = 1) ∧
      ¬ ((t - F0) % 3 = 2 ∧ (p - F1) % 3 = 2 ∧ (q - F2) % 3 = 2)
  · exact hgoF F0 F1 F2 hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2.1 hbox.2.2.2.2.1 hbox.2.2.2.2.2.1
      hbox.2.2.2.2.2.2 hmod.1 hmod.2
  · have hm_pos : 1 ≤ t - F0 ∧ 1 ≤ p - F1 ∧ 1 ≤ q - F2 := by clear * - hmod; omega
    by_cases h01 : lo0 < F0 ∧ F1 < hi1
    · exact hgoF (F0 - 1) (F1 + 1) F2 (by clear * - h01; omega) (by clear * - hbox; omega)
        (by clear * - hbox; omega) (by clear * - h01; omega) hbox.2.2.2.2.1
        hbox.2.2.2.2.2.1 (by clear * - hbox h01; omega)
        (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h01; omega)
        (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h01; omega)
    · by_cases h02 : lo0 < F0 ∧ F2 < hi2
      · exact hgoF (F0 - 1) F1 (F2 + 1) (by clear * - h02; omega) (by clear * - hbox; omega)
          hbox.2.2.1 hbox.2.2.2.1 (by clear * - hbox; omega)
          (by clear * - h02; omega) (by clear * - hbox h02; omega)
          (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h02; omega)
          (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h02; omega)
      · by_cases h10 : lo1 < F1 ∧ F0 < hi0
        · exact hgoF (F0 + 1) (F1 - 1) F2 (by clear * - hbox; omega) (by clear * - h10; omega)
            (by clear * - h10; omega) (by clear * - hbox; omega) hbox.2.2.2.2.1
            hbox.2.2.2.2.2.1 (by clear * - hbox h10; omega)
            (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h10; omega)
            (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h10; omega)
        · by_cases h12 : lo1 < F1 ∧ F2 < hi2
          · exact hgoF F0 (F1 - 1) (F2 + 1) hbox.1 hbox.2.1 (by clear * - h12; omega)
              (by clear * - hbox; omega) (by clear * - hbox; omega)
              (by clear * - h12; omega) (by clear * - hbox h12; omega)
              (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h12; omega)
              (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h12; omega)
          · by_cases h20 : lo2 < F2 ∧ F0 < hi0
            · exact hgoF (F0 + 1) F1 (F2 - 1) (by clear * - hbox; omega) (by clear * - h20; omega)
                hbox.2.2.1 hbox.2.2.2.1 (by clear * - h20; omega)
                (by clear * - hbox; omega) (by clear * - hbox h20; omega)
                (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h20; omega)
                (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h20; omega)
            · by_cases h21 : lo2 < F2 ∧ F1 < hi1
              · exact hgoF F0 (F1 + 1) (F2 - 1) hbox.1 hbox.2.1 (by clear * - hbox; omega)
                  (by clear * - h21; omega) (by clear * - h21; omega)
                  (by clear * - hbox; omega) (by clear * - hbox h21; omega)
                  (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h21; omega)
                  (by clear * - hmod hm_pos hbox hhi0 hhi1 hhi2 h21; omega)
              · exfalso
                have hA : lo0 < F0 ∨ lo1 < F1 ∨ lo2 < F2 := by clear * - hlo_sum hbox; omega
                have hB : F0 < hi0 ∨ F1 < hi1 ∨ F2 < hi2 := by clear * - hhi_sum hbox; omega
                have htw : (lo1 = hi1 ∧ lo2 = hi2) ∨ (lo0 = hi0 ∧ lo2 = hi2) ∨ (lo0 = hi0 ∧ lo1 = hi1) := by
                  clear * - hA hB hbox h01 h02 h10 h12 h20 h21; omega
                have hbig0 : lo0 = hi0 → 4 * M ≤ t + 8 := fun h => by
                  clear * - h hbox hm_pos hhi0 hlo0; omega
                have hbig1 : lo1 = hi1 → 4 * M ≤ p + 8 := fun h => by
                  clear * - h hbox hm_pos hhi1 hlo1; omega
                have hbig2 : lo2 = hi2 → 4 * M ≤ q + 8 := fun h => by
                  clear * - h hbox hm_pos hhi2 hlo2; omega
                rcases htw with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
                · have hb1' := hbig1 h1; have hb2' := hbig2 h2
                  clear * - hM7 hp2 hpq hqt hm_tot hnh_le ho0_le hb1' hb2'; omega
                · have hb0' := hbig0 h0; have hb2' := hbig2 h2
                  clear * - hM7 hp2 hpq hqt hm_tot hnh_le ho0_le hb0' hb2'; omega
                · have hb0' := hbig0 h0; have hb1' := hbig1 h1
                  clear * - hM7 hp2 hpq hqt hm_tot hnh_le ho0_le hb0' hb1'; omega

private lemma p2b_3B_kpos_sr0_b1_1 {d p q t s rb M c0 k : ℕ}
    {a b c : Multiset ℕ} {chains rem_int : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hM3 : 3 ≤ M) (hk1 : 1 ≤ k) (hc0 : 3 ≤ c0)
    (hnot3A : ¬ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t))
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate 1 1)
    (hrb : rb = M + k + s + 1) (hd_eq : 2 * rb + 2 = d)
    (hch_eq : chains = List.replicate k 1) (hs_eq : s = k)
    (hrem_len : rem_int.length = M - 1)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = k + 2)
    (hodd_eq : (c0 - 3) % 2 + (rem_int.filter (fun x => x % 2 == 1)).length = k + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let o0 := (c0 - 3) % 2
  have ho0_le : o0 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hge_odd : ∀ L : List ℕ, (L.filter (fun x => x % 2 == 1)).length ≤ L.sum ∧
      ((L.filter (fun x => x % 2 == 1)).length = L.sum → ∀ x ∈ L, x = 0 ∨ x = 1) := fun L => by
    induction L with
    | nil => simp
    | cons u us ih =>
      constructor
      · simp only [List.filter_cons, List.sum_cons]; split_ifs with hu
        · have : u % 2 = 1 := by simpa using hu
          simp only [List.length_cons]; omega
        · omega
      · intro heq x hx
        simp only [List.filter_cons, List.sum_cons] at heq
        rcases List.mem_cons.mp hx with rfl | hx'
        · split_ifs at heq with hu
          · have : x % 2 = 1 := by simpa using hu
            simp only [List.length_cons] at heq; omega
          · omega
        · split_ifs at heq with hu
          · have : u % 2 = 1 := by simpa using hu
            simp only [List.length_cons] at heq
            exact ih.2 (by omega) x hx'
          · exact ih.2 (by omega) x hx'
  have hrem_01 : ∀ x ∈ rem_int, x = 0 ∨ x = 1 :=
    (hge_odd rem_int).2 (by have := (hge_odd rem_int).1; dsimp only [o0] at *; omega)
  have hrem_cnt1 : (rem_int.filter (fun x => x % 2 == 1)).length = k + 2 - o0 := by
    dsimp only [o0]; omega
  have hnh_le : k + 2 - o0 ≤ M - 1 := by
    have := List.length_filter_le (fun x : ℕ => x % 2 == 1) rem_int; omega
  have hrem_perm : (rem_int : Multiset ℕ) =
      Multiset.replicate (k + 2 - o0) 1 + Multiset.replicate (M - 1 - (k + 2 - o0)) 0 := by
    have hc1 : rem_int.count 1 = k + 2 - o0 := by
      have : ∀ L : List ℕ, (∀ x ∈ L, x = 0 ∨ x = 1) →
          L.count 1 = (L.filter (fun x => x % 2 == 1)).length := fun L => by
        induction L with
        | nil => intro _; simp
        | cons u us ih =>
          intro h01
          rcases h01 u (by simp) with rfl | rfl
          · simp [ih (fun x hx => h01 x (by simp [hx]))]
          · simp [ih (fun x hx => h01 x (by simp [hx]))]
      rw [this rem_int hrem_01, hrem_cnt1]
    have hc0' : rem_int.count 0 = M - 1 - (k + 2 - o0) := by
      have : ∀ L : List ℕ, (∀ x ∈ L, x = 0 ∨ x = 1) → L.count 0 + L.count 1 = L.length := fun L => by
        induction L with
        | nil => intro _; simp
        | cons u us ih =>
          intro h01
          rcases h01 u (by simp) with rfl | rfl
          · simp; have := ih (fun x hx => h01 x (by simp [hx])); omega
          · simp; have := ih (fun x hx => h01 x (by simp [hx])); omega
      have := this rem_int hrem_01; omega
    apply Multiset.ext.mpr; intro m
    rw [Multiset.coe_count, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    rcases m with _ | _ | m'
    · simp [hc0']
    · simp [hc1]
    · simp; exact List.count_eq_zero.mpr (fun hm => by rcases hrem_01 _ hm with h | h <;> omega)
  have hm_tot : t + p + q = 2 * M + 3 * k + 4 := by omega
  by_cases hM_sm : M ≤ 6
  · have hhas : p2b_sr0_has_triple M p q t o0 = true := by
      have h1 := List.all_eq_true.mp p2b_sr0_small_check (M - 3) (List.mem_range.mpr (by omega))
      have hMe : M - 3 + 3 = M := by omega
      dsimp only at h1; rw [hMe] at h1
      have h2 := List.all_eq_true.mp h1 o0 (List.mem_range.mpr (by omega))
      have h3 := List.all_eq_true.mp h2 (k - 1) (List.mem_range.mpr (by omega))
      have hke : k - 1 + 1 = k := by omega
      rw [hke, if_pos hnh_le] at h3
      have h4 := List.all_eq_true.mp h3 (p - 2) (List.mem_range.mpr (by omega))
      have hpe : p - 2 + 2 = p := by omega
      rw [hpe] at h4
      have h5 := List.all_eq_true.mp h4 (q - 3) (List.mem_range.mpr (by omega))
      have hqe : q - 3 + 3 = q := by omega
      have hte : 2 * M + 3 * k + 4 - p - q = t := by omega
      rw [hqe, if_pos ⟨hpq, by omega⟩] at h5
      rw [hte, if_pos ⟨hqt, hnot3A⟩] at h5
      exact h5
    rcases List.any_eq_true.mp hhas with ⟨a', _, ha'⟩
    rcases List.any_eq_true.mp ha' with ⟨b', _, hb'⟩
    rcases List.any_eq_true.mp hb' with ⟨r0n, hr0m, hr0'⟩
    rcases List.any_eq_true.mp hr0' with ⟨r1n, hr1m, hok⟩
    have hr0_lt : r0n < 3 := List.mem_range.mp hr0m
    have hr1_lt : r1n < 3 := List.mem_range.mp hr1m
    dsimp only [p2b_sr0_triple_ok] at hok
    have hp := of_decide_eq_true hok
    rcases hp with ⟨hl1, hl2, hl3, hsum_l, hf0, hf1, hf2, hm0, hm1, hm2, ha0, ha1, ha2⟩
    let l1 := a' + 1; let l2 := b' + 1; let l3 := M + 2 - l1 - l2
    let r0 : Fin 3 := ⟨r0n, hr0_lt⟩; let r1 : Fin 3 := ⟨r1n, hr1_lt⟩
    let d0 := (if r0n = 0 then 2 else 0) + (if r1n = 0 then 1 else 0)
    let d1 := (if r0n = 1 then 2 else 0) + (if r1n = 1 then 1 else 0)
    let d2 := (if r0n = 2 then 2 else 0) + (if r1n = 2 then 1 else 0)
    have hv0 : (0 : Fin 3).val = 0 := rfl
    have hv1 : (1 : Fin 3).val = 1 := rfl
    have hv2 : (2 : Fin 3).val = 2 := rfl
    refine p2b_3B_kpos_sr0_build_triple hl1 hl2 hl3 (by clear * - hsum_l hl1 hl2 hl3; omega) hc0 ha_eq hdA
      hb_eq hrb hm_tot hch_eq hs_eq hc_eq hsum_ec hnh_le hrem_perm r0 r1
      ((t - (l1 + l3 - 1) - d0) / 3) ((p - (l1 + l2 - 1) - d1) / 3) ((q - (l2 + l3 - 1) - d2) / 3)
      ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [r0, r1, d0, l1, l2, l3] at *
      simp only [Fin.ext_iff, hv0] at hf0 hm0 ⊢; clear * - hf0 hm0; split_ifs at hf0 hm0 ⊢ <;> omega
    · dsimp only [r0, r1, d1, l1, l2, l3] at *
      simp only [Fin.ext_iff, hv1] at hf1 hm1 ⊢; clear * - hf1 hm1; split_ifs at hf1 hm1 ⊢ <;> omega
    · dsimp only [r0, r1, d2, l1, l2, l3] at *
      simp only [Fin.ext_iff, hv2] at hf2 hm2 ⊢; clear * - hf2 hm2; split_ifs at hf2 hm2 ⊢ <;> omega
    · simpa only [r0, r1, d0, l1, l2, l3, o0, Fin.ext_iff, hv0] using ha0
    · simpa only [r0, r1, d1, l1, l2, l3, o0, Fin.ext_iff, hv1] using ha1
    · simpa only [r0, r1, d2, l1, l2, l3, o0, Fin.ext_iff, hv2] using ha2
  · exact p2b_3B_kpos_sr0_b1_1_large hp2 hpq hq3 hqt (by omega) hk1 hc0 hnot3A ha_eq hdA hb_eq
      hrb hm_tot hch_eq hs_eq hc_eq hsum_ec hnh_le hrem_perm

private lemma p2b_kpos_drain_rule1_phase1 {M p q t sr b₁ o0 lp_max : ℕ}
    (hb1 : 1 ≤ b₁) (hsrb1 : 2 ≤ sr + b₁) (hsr_lb : 3 * (lp_max - 1) ≤ sr)
    (rem : List ℕ) (B0 B1 B2 R12 : ℕ) (ch0 ch1 ch2 : List ℕ) (c1 c2 : ℕ)
    (hpw : List.Pairwise (· ≥ ·) rem) (hbd : ∀ x ∈ rem, 1 ≤ x ∧ x ≤ lp_max)
    (hinv : let S0 := 2 * ch0.length + ch0.sum; let S1 := 2 * ch1.length + ch1.sum
       let S2 := 2 * ch2.length + ch2.sum
       B0 + S0 = t - M ∧ B1 + S1 + ch1.length = p - 1 ∧ B2 + S2 + ch2.length = q - 1 ∧
       R12 + S1 + S2 = p + q - (M + 1) ∧
       B0 + R12 = (2 * rem.length + rem.sum + 2) + (sr + b₁) ∧
       B0 + B1 + B2 ≥ (3 * rem.length + rem.sum + 2 + (1 - o0)) + sr + 2 * b₁ ∧
       (0 < ch1.length + ch2.length → B0 ≤ lp_max + 3) ∧
       (0 < ch1.length → 3 ≤ c1 ∧ c1 ≤ lp_max + 2 ∧ B2 ≤ B1 + c1 + 1 ∧ 3 * (ch1.length - 1) + c1 ≤ S1) ∧
       (0 < ch2.length → 3 ≤ c2 ∧ c2 ≤ lp_max + 2 ∧ B1 ≤ B2 + c2 + 1 ∧ 3 * (ch2.length - 1) + c2 ≤ S2) ∧
       S0 ≤ ch0.length * (lp_max + 2)) :
    ∃ (ch0' ch1' ch2' : List ℕ) (B0' B1' B2' R12' c1' c2' : ℕ),
      (ch0' : Multiset ℕ) + (ch1' : Multiset ℕ) + (ch2' : Multiset ℕ) =
        (ch0 : Multiset ℕ) + (ch1 : Multiset ℕ) + (ch2 : Multiset ℕ) + (rem : Multiset ℕ) ∧
      (let S0 := 2 * ch0'.length + ch0'.sum; let S1 := 2 * ch1'.length + ch1'.sum
       let S2 := 2 * ch2'.length + ch2'.sum
       B0' + S0 = t - M ∧ B1' + S1 + ch1'.length = p - 1 ∧ B2' + S2 + ch2'.length = q - 1 ∧
       R12' + S1 + S2 = p + q - (M + 1) ∧
       B0' + R12' = 2 + (sr + b₁) ∧
       B0' + B1' + B2' ≥ (2 + (1 - o0)) + sr + 2 * b₁ ∧
       (0 < ch1'.length + ch2'.length → B0' ≤ lp_max + 3) ∧
       (0 < ch1'.length → 3 ≤ c1' ∧ c1' ≤ lp_max + 2 ∧ B2' ≤ B1' + c1' + 1 ∧ 3 * (ch1'.length - 1) + c1' ≤ S1) ∧
       (0 < ch2'.length → 3 ≤ c2' ∧ c2' ≤ lp_max + 2 ∧ B1' ≤ B2' + c2' + 1 ∧ 3 * (ch2'.length - 1) + c2' ≤ S2) ∧
       S0 ≤ ch0'.length * (lp_max + 2)) := by
  induction rem generalizing B0 B1 B2 R12 ch0 ch1 ch2 c1 c2 with
  | nil => exact ⟨ch0, ch1, ch2, B0, B1, B2, R12, c1, c2, by simp, hinv⟩
  | cons lp rest ih =>
    rcases hinv with ⟨hB0, hB1, hB2, hR12, hBR, hBsum, hB0le, hc1, hc2, hS0le⟩
    have hlp_bd := hbd lp (by simp)
    have hpw_r := (List.pairwise_cons.mp hpw).2
    have hbd_r : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ lp_max := fun x hx => hbd x (by simp [hx])
    let cost := 2 + lp
    have hcost_ge3 : 3 ≤ cost := by dsimp only [cost]; omega
    have hcost_le : cost ≤ lp_max + 2 := by dsimp only [cost]; omega
    by_cases huse0 : R12 < cost ∨ cost + 2 ≤ B0
    · have hB0_ge : cost ≤ B0 := by
        rcases huse0 with hR | h4
        · simp only [List.length_cons, List.sum_cons] at hBR; dsimp only [cost] at *; omega
        · omega
      rcases ih (B0 - cost) B1 B2 R12 (lp :: ch0) ch1 ch2 c1 c2 hpw_r hbd_r
        ⟨by simp [cost]; omega, hB1, hB2, hR12,
         by simp only [List.length_cons, List.sum_cons] at hBR; dsimp only [cost]; omega,
         by simp only [List.length_cons, List.sum_cons] at hBsum; dsimp only [cost]; omega,
         by intro hp; have := hB0le hp; omega, hc1, hc2,
         by simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul]; omega⟩ with
        ⟨ch0', ch1', ch2', B0', B1', B2', R12', c1', c2', hms', hinv'⟩
      refine ⟨ch0', ch1', ch2', B0', B1', B2', R12', c1', c2', ?_, hinv'⟩
      rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    · have hsr_lp : 3 * (lp - 1) ≤ sr := le_trans (Nat.mul_le_mul_left 3 (by omega)) hsr_lb
      have hBsum_step : cost + 1 + 2 + sr + 2 * b₁ ≤ B0 + B1 + B2 := by
        simp only [List.length_cons, List.sum_cons] at hBsum; dsimp only [cost]; omega
      by_cases h2_win : B0 ≤ B2 - 1 ∧ B1 ≤ B2
      · have hB2_ge : cost + 1 ≤ B2 := by
          have : 3 * cost ≤ B0 + B1 + B2 := by clear * - hsr_lp hsrb1 hb1 hBsum_step hlp_bd; dsimp only [cost]; omega
          omega
        rcases ih B0 B1 (B2 - cost - 1) (R12 - cost) ch0 ch1 (lp :: ch2) c1 cost hpw_r hbd_r
          ⟨hB0, hB1, by simp [cost]; omega, by simp [cost]; omega,
           by simp only [List.length_cons, List.sum_cons] at hBR; dsimp only [cost]; omega,
           by simp only [List.length_cons, List.sum_cons] at hBsum; dsimp only [cost]; omega,
           by intro _; omega,
           by intro hp; rcases hc1 hp with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by omega, h4⟩,
           by intro _; refine ⟨hcost_ge3, hcost_le, by omega, ?_⟩
              by_cases h0 : ch2.length = 0
              · simp [h0, cost]
              · rcases hc2 (by omega) with ⟨h1, _, _, h4⟩; simp [cost]; omega,
           hS0le⟩ with
          ⟨ch0', ch1', ch2', B0', B1', B2', R12', c1', c2', hms', hinv'⟩
        refine ⟨ch0', ch1', ch2', B0', B1', B2', R12', c1', c2', ?_, hinv'⟩
        rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
      · by_cases h1_win : B0 ≤ B1 - 1 ∧ B2 < B1
        · have hB1_ge : cost + 1 ≤ B1 := by
            have : 3 * cost ≤ B0 + B1 + B2 := by clear * - hsr_lp hsrb1 hb1 hBsum_step hlp_bd; dsimp only [cost]; omega
            omega
          rcases ih B0 (B1 - cost - 1) B2 (R12 - cost) ch0 (lp :: ch1) ch2 cost c2 hpw_r hbd_r
            ⟨hB0, by simp [cost]; omega, hB2, by simp [cost]; omega,
             by simp only [List.length_cons, List.sum_cons] at hBR; dsimp only [cost]; omega,
             by simp only [List.length_cons, List.sum_cons] at hBsum; dsimp only [cost]; omega,
             by intro _; omega,
             by intro _; refine ⟨hcost_ge3, hcost_le, by omega, ?_⟩
                by_cases h0 : ch1.length = 0
                · simp [h0, cost]
                · rcases hc1 (by omega) with ⟨h1, _, _, h4⟩; simp [cost]; omega,
             by intro hp; rcases hc2 hp with ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by omega, h4⟩,
             hS0le⟩ with
            ⟨ch0', ch1', ch2', B0', B1', B2', R12', c1', c2', hms', hinv'⟩
          refine ⟨ch0', ch1', ch2', B0', B1', B2', R12', c1', c2', ?_, hinv'⟩
          rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
        · have hB0_ge : cost ≤ B0 := by
            have : 3 * cost ≤ B0 + B1 + B2 := by clear * - hsr_lp hsrb1 hb1 hBsum_step hlp_bd; dsimp only [cost]; omega
            omega
          rcases ih (B0 - cost) B1 B2 R12 (lp :: ch0) ch1 ch2 c1 c2 hpw_r hbd_r
            ⟨by simp [cost]; omega, hB1, hB2, hR12,
             by simp only [List.length_cons, List.sum_cons] at hBR; dsimp only [cost]; omega,
             by simp only [List.length_cons, List.sum_cons] at hBsum; dsimp only [cost]; omega,
             by intro hp; have := hB0le hp; omega, hc1, hc2,
             by simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul]; omega⟩ with
            ⟨ch0', ch1', ch2', B0', B1', B2', R12', c1', c2', hms', hinv'⟩
          refine ⟨ch0', ch1', ch2', B0', B1', B2', R12', c1', c2', ?_, hinv'⟩
          rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]

private lemma p2b_kpos_drain_rule1 {M p q t sr b₁ o0 lp_max : ℕ}
    (chains : List ℕ) (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (_hpq : p ≤ q) (hq3 : 3 ≤ q) (_hqt : q ≤ t)
    (htM : M ≤ t) (hnot3A : M + 2 ≤ p + q) (hb1 : 1 ≤ b₁) (hsrb1 : 2 ≤ sr + b₁)
    (ho0 : o0 ≤ 1) (hch_ne : chains ≠ [])
    (hch_pw : List.Pairwise (· ≥ ·) chains)
    (hch_pos : ∀ x ∈ chains, 1 ≤ x)
    (hch_le : ∀ x ∈ chains, x ≤ lp_max)
    (hnh_le : chains.length + (1 - o0) + b₁ ≤ M - 1)
    (hsr_lb : 3 * (lp_max - 1) ≤ sr)
    (hm_tot : t + p + q = 2 * M + 1 + (2 * chains.length + chains.sum + 2) + (sr + b₁)) :
    ∃ (ch0 ch1 ch2 : List ℕ) (r0 : Fin 3) (B0 B1 B2 H0 H1 H2 S0 S1 S2 c1 c2 : ℕ),
      (ch0 : Multiset ℕ) + (ch1 : Multiset ℕ) + (ch2 : Multiset ℕ) = (chains : Multiset ℕ) ∧
      H0 = ch0.length + (if o0 = 0 ∧ r0 = 0 then 1 else 0) ∧
      H1 = ch1.length + (if o0 = 0 ∧ r0 = 1 then 1 else 0) ∧
      H2 = ch2.length + (if o0 = 0 ∧ r0 = 2 then 1 else 0) ∧
      S0 = 2 * ch0.length + ch0.sum + (if r0 = 0 then 2 else 0) ∧
      S1 = 2 * ch1.length + ch1.sum + (if r0 = 1 then 2 else 0) ∧
      S2 = 2 * ch2.length + ch2.sum + (if r0 = 2 then 2 else 0) ∧
      B0 + S0 = t - M ∧
      B1 + S1 + H1 = p - 1 ∧
      B2 + S2 + H2 = q - 1 ∧
      S1 + S2 ≤ p + q - (M + 1) ∧
      (0 < H1 + H2 → B0 ≤ lp_max + 3) ∧
      (0 < H1 → 2 ≤ c1 ∧ c1 ≤ lp_max + 2 ∧ B2 ≤ B1 + (if B0 = 0 then max 3 (c1 - 1) else c1 + 1) ∧
        3 * (H1 - 1) + c1 ≤ S1 ∧ (c1 = 2 → S0 ≤ H0 * (lp_max + 2))) ∧
      (0 < H2 → 2 ≤ c2 ∧ c2 ≤ lp_max + 2 ∧ B1 ≤ B2 + (if B0 = 0 then max 3 (c2 - 1) else c2 + 1) ∧
        3 * (H2 - 1) + c2 ≤ S2 ∧ (c2 = 2 → S0 ≤ H0 * (lp_max + 2))) ∧
      S0 ≤ H0 * (lp_max + 2) + (if o0 = 1 ∧ r0 = 0 then 2 else 0) ∧
      (H0 = 0 → B0 = 0 → o0 = 1 → r0 = 0 → B1 ≤ 2 ∧ B2 ≤ 2) := by
  have hlp1 : 1 ≤ lp_max := by
    rcases List.exists_mem_of_ne_nil _ hch_ne with ⟨x, hx⟩
    exact le_trans (hch_pos x hx) (hch_le x hx)
  have hinit_sum : (t - M) + (p - 1) + (q - 1) ≥
      (3 * chains.length + chains.sum + 2 + (1 - o0)) + sr + 2 * b₁ := by
    clear * - hM3 hp2 hq3 htM hnot3A hb1 ho0 hnh_le hm_tot; omega
  rcases p2b_kpos_drain_rule1_phase1 (M := M) (p := p) (q := q) (t := t) (o0 := o0)
    hb1 hsrb1 hsr_lb chains (t - M) (p - 1) (q - 1) (p + q - (M + 1)) [] [] [] 0 0
    hch_pw (fun x hx => ⟨hch_pos x hx, hch_le x hx⟩)
    ⟨by simp, by simp, by simp, by simp, by clear * - hM3 htM hnot3A hm_tot; omega,
     hinit_sum, by simp, by simp, by simp, by simp⟩ with
    ⟨ch0, ch1, ch2, B0, B1, B2, R12, c1, c2, hms, hB0, hB1, hB2, hR12, hBR, hBsum, hB0le,
     hc1, hc2, hS0le⟩
  let ns := 1 - o0
  by_cases hR : R12 < 2
  · refine ⟨ch0, ch1, ch2, 0, B0 - 2, B1, B2, ch0.length + (if o0 = 0 then 1 else 0),
      ch1.length, ch2.length, 2 * ch0.length + ch0.sum + 2, 2 * ch1.length + ch1.sum,
      2 * ch2.length + ch2.sum, c1, c2, by simpa using hms, by simp, by simp, by simp,
      by simp, by simp, by simp, by clear * - hB0 hBR hR hsrb1; omega, hB1, hB2,
      by clear * - hR12; omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro hp; have := hB0le hp; clear * - this; omega
    · intro hp; rcases hc1 hp with ⟨h1, h2, h3, h4⟩
      have hne0 : B0 - 2 ≠ 0 := by clear * - hBR hR hsrb1; omega
      exact ⟨by clear * - h1; omega, h2, by simp only [hne0, ↓reduceIte]; exact h3, h4, by clear * - h1; omega⟩
    · intro hp; rcases hc2 hp with ⟨h1, h2, h3, h4⟩
      have hne0 : B0 - 2 ≠ 0 := by clear * - hBR hR hsrb1; omega
      exact ⟨by clear * - h1; omega, h2, by simp only [hne0, ↓reduceIte]; exact h3, h4, by clear * - h1; omega⟩
    · by_cases ho : o0 = 0
      · simp [ho, Nat.add_mul]; clear * - hS0le hlp1; omega
      · have ho1 : o0 = 1 := by clear * - ho ho0; omega
        simp [ho1]; clear * - hS0le; omega
    · intro _ hB0' _ _; clear * - hBR hR hsrb1 hB0'; omega
  · by_cases hB0_4 : 4 ≤ B0
    · refine ⟨ch0, ch1, ch2, 0, B0 - 2, B1, B2, ch0.length + (if o0 = 0 then 1 else 0),
        ch1.length, ch2.length, 2 * ch0.length + ch0.sum + 2, 2 * ch1.length + ch1.sum,
        2 * ch2.length + ch2.sum, c1, c2, by simpa using hms, by simp, by simp, by simp,
        by simp, by simp, by simp, by clear * - hB0 hB0_4; omega, hB1, hB2,
        by clear * - hR12; omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro hp; have := hB0le hp; clear * - this; omega
      · intro hp; rcases hc1 hp with ⟨h1, h2, h3, h4⟩
        have hne0 : B0 - 2 ≠ 0 := by clear * - hB0_4; omega
        exact ⟨by clear * - h1; omega, h2, by simp only [hne0, ↓reduceIte]; exact h3, h4, by clear * - h1; omega⟩
      · intro hp; rcases hc2 hp with ⟨h1, h2, h3, h4⟩
        have hne0 : B0 - 2 ≠ 0 := by clear * - hB0_4; omega
        exact ⟨by clear * - h1; omega, h2, by simp only [hne0, ↓reduceIte]; exact h3, h4, by clear * - h1; omega⟩
      · by_cases ho : o0 = 0
        · simp [ho, Nat.add_mul]; clear * - hS0le hlp1; omega
        · have ho1 : o0 = 1 := by clear * - ho ho0; omega
          simp [ho1]; clear * - hS0le; omega
      · intro _ hB0' _ _; clear * - hB0_4 hB0'; omega
    · by_cases h2_win : B0 ≤ B2 - ns ∧ B1 ≤ B2
      · have hB2_ge : 2 + ns ≤ B2 := by dsimp only [ns] at *; clear * - hBsum h2_win hb1 hsrb1 ho0; omega
        refine ⟨ch0, ch1, ch2, 2, B0, B1, B2 - 2 - ns, ch0.length, ch1.length, ch2.length + ns,
          2 * ch0.length + ch0.sum, 2 * ch1.length + ch1.sum, 2 * ch2.length + ch2.sum + 2,
          c1, if o0 = 0 then 2 else c2, by simpa using hms, by simp, by simp,
          by dsimp only [ns]; by_cases ho : o0 = 0; { simp [ho] }; { have ho1 : o0 = 1 := by { clear * - ho ho0; omega }; simp [ho1] },
          by simp, by simp, by simp, hB0, hB1, by clear * - hB2 hB2_ge; omega, by clear * - hR12 hR; omega,
          by intro _; clear * - hB0_4 hlp1; omega, ?_, ?_, by simp; exact hS0le, by intro _ _ _ h; simp at h⟩
        · intro hp; rcases hc1 hp with ⟨h1, h2, h3, h4⟩
          refine ⟨by clear * - h1; omega, h2, ?_, h4, by clear * - h1; omega⟩
          split_ifs <;> (clear * - h1 h3; omega)
        · intro hp
          by_cases ho : o0 = 0
          · simp only [ho, ↓reduceIte]
            refine ⟨le_rfl, by clear * - hlp1; omega, ?_, ?_, fun _ => hS0le⟩
            · split_ifs <;> (dsimp only [ns] at *; clear * - h2_win hB2_ge ho; omega)
            · by_cases hch2_0 : ch2.length = 0
              · simp [hch2_0, ns, ho]
              · rcases hc2 (by clear * - hch2_0; omega) with ⟨h1, _, _, h4⟩
                dsimp only [ns]; clear * - h1 h4 ho hch2_0; omega
          · have hns0 : ns = 0 := by dsimp only [ns]; clear * - ho ho0; omega
            simp only [ho, ↓reduceIte, hns0, add_zero] at hp ⊢
            rcases hc2 hp with ⟨h1, h2, _, h4⟩
            refine ⟨by clear * - h1; omega, h2, ?_, by clear * - h4; omega, by clear * - h1; omega⟩
            split_ifs <;> (clear * - h1 h2_win hB2_ge hns0; omega)
      · by_cases h1_win : B0 ≤ B1 - ns ∧ B2 < B1
        · have hB1_ge : 2 + ns ≤ B1 := by dsimp only [ns] at *; clear * - hBsum h1_win hb1 hsrb1 ho0; omega
          refine ⟨ch0, ch1, ch2, 1, B0, B1 - 2 - ns, B2, ch0.length, ch1.length + ns, ch2.length,
            2 * ch0.length + ch0.sum, 2 * ch1.length + ch1.sum + 2, 2 * ch2.length + ch2.sum,
            if o0 = 0 then 2 else c1, c2, by simpa using hms, by simp,
            by dsimp only [ns]; by_cases ho : o0 = 0; { simp [ho] }; { have ho1 : o0 = 1 := by { clear * - ho ho0; omega }; simp [ho1] },
            by simp, by simp, by simp, by simp, hB0, by clear * - hB1 hB1_ge; omega, hB2,
            by clear * - hR12 hR; omega,
            by intro _; clear * - hB0_4 hlp1; omega, ?_, ?_, by simp; exact hS0le, by intro _ _ _ h; simp at h⟩
          · intro hp
            by_cases ho : o0 = 0
            · simp only [ho, ↓reduceIte]
              refine ⟨le_rfl, by clear * - hlp1; omega, ?_, ?_, fun _ => hS0le⟩
              · split_ifs <;> (dsimp only [ns] at *; clear * - h1_win hB1_ge ho; omega)
              · by_cases hch1_0 : ch1.length = 0
                · simp [hch1_0, ns, ho]
                · rcases hc1 (by clear * - hch1_0; omega) with ⟨h1, _, _, h4⟩
                  dsimp only [ns]; clear * - h1 h4 ho hch1_0; omega
            · have hns0 : ns = 0 := by dsimp only [ns]; clear * - ho ho0; omega
              simp only [ho, ↓reduceIte, hns0, add_zero] at hp ⊢
              rcases hc1 hp with ⟨h1, h2, _, h4⟩
              refine ⟨by clear * - h1; omega, h2, ?_, by clear * - h4; omega, by clear * - h1; omega⟩
              split_ifs <;> (clear * - h1 h1_win hB1_ge hns0; omega)
          · intro hp; rcases hc2 hp with ⟨h1, h2, h3, h4⟩
            refine ⟨by clear * - h1; omega, h2, ?_, h4, by clear * - h1; omega⟩
            split_ifs <;> (clear * - h1 h3; omega)
        · have hB0_ge : 2 ≤ B0 := by dsimp only [ns] at *; clear * - hBsum h2_win h1_win hb1 hsrb1 ho0; omega
          refine ⟨ch0, ch1, ch2, 0, B0 - 2, B1, B2, ch0.length + ns, ch1.length, ch2.length,
            2 * ch0.length + ch0.sum + 2, 2 * ch1.length + ch1.sum, 2 * ch2.length + ch2.sum,
            c1, c2, by simpa using hms,
            by dsimp only [ns]; by_cases ho : o0 = 0; { simp [ho] }; { have ho1 : o0 = 1 := by { clear * - ho ho0; omega }; simp [ho1] },
            by simp, by simp, by simp, by simp, by simp, by clear * - hB0 hB0_ge; omega, hB1, hB2,
            by clear * - hR12; omega,
            by intro hp; have := hB0le hp; clear * - this; omega, ?_, ?_, ?_, ?_⟩
          · intro hp; rcases hc1 hp with ⟨h1, h2, h3, h4⟩
            refine ⟨by clear * - h1; omega, h2, ?_, h4, by clear * - h1; omega⟩
            by_cases hB0_2 : B0 - 2 = 0 <;>
              (simp only [hB0_2, ↓reduceIte]; dsimp only [ns] at *; clear * - h1 h3 h2_win h1_win hB0_ge ho0 hB0_2; omega)
          · intro hp; rcases hc2 hp with ⟨h1, h2, h3, h4⟩
            refine ⟨by clear * - h1; omega, h2, ?_, h4, by clear * - h1; omega⟩
            by_cases hB0_2 : B0 - 2 = 0 <;>
              (simp only [hB0_2, ↓reduceIte]; dsimp only [ns] at *; clear * - h1 h3 h2_win h1_win hB0_ge ho0 hB0_2; omega)
          · by_cases ho : o0 = 1
            · simp only [ho, ns, Nat.sub_self, add_zero, and_self, ↓reduceIte]; clear * - hS0le; omega
            · have hns1 : ns = 1 := by dsimp only [ns]; clear * - ho ho0; omega
              simp only [ho, hns1, false_and, ↓reduceIte, add_zero, Nat.add_mul, one_mul]; clear * - hS0le hlp1; omega
          · intro _ hB0' ho1 _
            have hns0 : ns = 0 := by dsimp only [ns]; clear * - ho1; omega
            dsimp only [ns] at h2_win h1_win; clear * - hB0' hns0 h2_win h1_win; omega

private lemma p2b_kpos_l2_eq1_end_bound {lp v b₁ H0 Hb Ha ca B0 diff_ba : ℕ}
    (hlp : 1 ≤ lp) (hv : 1 ≤ v) (hvlp : lp - 1 ≤ v) (hb1 : 1 ≤ b₁) (hHa : 1 ≤ Ha)
    (hca2 : 2 ≤ ca) (hca_le : ca ≤ lp + 2) (hB0 : B0 ≤ lp + 3)
    (hdiff : diff_ba ≤ if B0 = 0 then max 3 (ca - 1) else ca + 1) :
    Ha * v + diff_ba ≤ B0 + v + H0 * v + Hb * v + b₁ * (v + 1) + H0 + b₁ + 1 ∨
    H0 * (lp + 2) + (if ca = 2 then 0 else 2) + B0 + Hb + 1 ≤
      v + H0 * v + Hb * v + b₁ * (v + 1) + 3 * (Ha - 1) ∨
    Ha * v ≤ B0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  have hdiff_le : diff_ba ≤ v + 4 := by split_ifs at hdiff <;> omega
  have hdiff0 : B0 = 0 → diff_ba ≤ v + 2 := fun h0 => by
    rw [if_pos h0] at hdiff; omega
  have hH0_mul : H0 * (lp + 2) ≤ H0 * v + 3 * H0 := by
    have : lp + 2 ≤ v + 3 := by omega
    nlinarith only [this]
  have h2' : 3 * (Ha - 1) + v + b₁ * (v + 1) + Hb * v < 3 * H0 + 2 + B0 + Hb + 1 := by
    split_ifs at h2 <;> nlinarith only [h2, hH0_mul]
  by_cases hle : Ha ≤ H0 + Hb
  · have hmul : Ha * v ≤ H0 * v + Hb * v := by nlinarith only [hle]
    have hb1v : v + 1 ≤ b₁ * (v + 1) := Nat.le_mul_of_pos_left _ hb1
    by_cases hB0_0 : B0 = 0
    · have hd0 := hdiff0 hB0_0; omega
    · omega
  · have hgt : H0 + Hb + 1 ≤ Ha := by omega
    have hb1v : v + 1 ≤ b₁ * (v + 1) := Nat.le_mul_of_pos_left _ hb1
    have hHbv : Hb ≤ Hb * v := Nat.le_mul_of_pos_right _ hv
    have hB0_ub : B0 ≤ v + 4 := by omega
    have hgap : v + 3 * (Ha - H0 - 1) + Hb * (v - 1) ≤ 5 := by
      have hHbm : Hb * (v - 1) + Hb = Hb * v := by
        have : (v - 1) + 1 = v := by omega
        nlinarith only [this]
      omega
    by_cases hHa1 : Ha = H0 + 1
    · have hHb0 : Hb = 0 := by omega
      have hmul : Ha * v = H0 * v + v := by rw [hHa1]; ring
      rw [hmul, hHb0] at h1; simp only [zero_mul, add_zero] at h1
      by_cases hB0_0 : B0 = 0
      · have hd0 := hdiff0 hB0_0; omega
      · omega
    · have hHa_ge2 : H0 + 2 ≤ Ha := by omega
      have hv_le2 : v ≤ 2 := by omega
      have hHa_eq2 : Ha = H0 + 2 := by omega
      have hmul : Ha * v = H0 * v + 2 * v := by rw [hHa_eq2]; ring
      rw [hmul] at h1 h3
      by_cases hv1 : v = 1
      · subst hv1
        by_cases hH0_0 : H0 = 0
        · subst hH0_0; omega
        · omega
      · have hv2 : v = 2 := by omega
        subst hv2
        have hHb0 : Hb = 0 := by omega
        subst hHb0; omega

private lemma p2b_kpos_l2_eq1_ivt {M p q t sr b₁ o0 w0 B0 B1 B2 H0 H1 H2 S0 S1 S2 f1s f3s k : ℕ}
    {W_free : List ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (htM : M ≤ t)
    (hnot3A : M + 2 ≤ p + q)
    (_hb1 : 1 ≤ b₁) (hsrb1 : 2 ≤ sr + b₁) (ho0 : o0 ≤ 1) (hk1 : 1 ≤ k)
    (hHsum : H0 + H1 + H2 = k + (1 - o0))
    (hB0 : B0 + S0 = t - M) (hB1 : B1 + S1 + H1 = p - 1) (hB2 : B2 + S2 + H2 = q - 1)
    (hR12 : S1 + S2 ≤ p + q - (M + 1))
    (hS_tot : S0 + S1 + S2 ≥ 3 * k + 2)
    (hm_tot : t + p + q = 2 * M + 1 + (S0 + S1 + S2) + (sr + b₁))
    (hWpw : List.Pairwise (· ≥ ·) W_free)
    (hH12_le : H1 + H2 ≤ M - 1)
    (hWlen : W_free.length = M - 1 - H1 - H2)
    (hWle : ∀ x ∈ W_free, x ≤ w0 + 1)
    (hH0_le : (∀ x ∈ W_free, x = w0 + 1) → H0 = 0)
    (hWsum : w0 + f1s + f3s + W_free.sum = sr + b₁)
    (hf1 : f1s ≤ B0 + B1) (hf3 : f3s ≤ B0 + B2)
    (hS0_ub : H0 = 0 → S0 = 0 ∨ (o0 = 1 ∧ S0 = 2 ∧ 3 * H1 ≤ S1 ∧ 3 * H2 ≤ S2 ∧ (B0 = 0 → B1 ≤ 2 ∧ B2 ≤ 2))) :
    ∃ l1 : ℕ, 1 ≤ l1 ∧ H1 + 1 ≤ l1 ∧ M + 1 - (q - S2) ≤ l1 ∧ l1 ≤ M - H2 ∧ l1 ≤ p - S1 ∧
      f1s + (W_free.drop (M - l1 - H2)).sum ≤ B0 + (p - S1 - l1) ∧
      f3s + (W_free.drop (l1 - 1 - H1)).sum ≤ B0 + (q - S2 - (M + 1 - l1)) := by
  have hS1_lt : S1 + H1 + 1 ≤ p := by clear * - hp2 hB1; omega
  have hS2_lt : S2 + H2 + 1 ≤ q := by clear * - hp2 hpq hB2; omega
  have hMpq : B0 + p + q = M + 1 + S1 + S2 + (sr + b₁) := by
    clear * - hM3 htM hB0 hm_tot; omega
  obtain ⟨lo, hlo⟩ : ∃ x, x = max (H1 + 1) (M + 1 - (q - S2)) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ x, x = min (M - H2) (p - S1) := ⟨_, rfl⟩
  have hlohi : lo ≤ hi := by clear * - hM3 hS1_lt hS2_lt hnot3A hR12 hH12_le hlo hhi; omega
  let C1 : ℕ → ℕ := fun l1 => B0 + (p - S1 - l1)
  let C3 : ℕ → ℕ := fun l1 => B0 + (q - S2 - (M + 1 - l1))
  let F : ℕ → ℕ := fun l1 => f1s + (W_free.drop (M - l1 - H2)).sum
  let G : ℕ → ℕ := fun l1 => f3s + (W_free.drop (l1 - 1 - H1)).sum
  have hUsum : ∀ l1, lo ≤ l1 → l1 ≤ hi → B0 + (p - S1 - l1) + (q - S2 - (M + 1 - l1)) = sr + b₁ := by
    intro l1 h1 h2; clear * - hM3 hS1_lt hS2_lt hMpq hlo hhi h1 h2; omega
  have hok_lo : F lo ≤ C1 lo := by
    dsimp only [F, C1]
    by_cases h1 : M + 1 - (q - S2) ≤ H1 + 1
    · have hlo_e : lo = H1 + 1 := by clear * - hlo h1; omega
      have hdrop : W_free.drop (M - lo - H2) = [] :=
        List.drop_eq_nil_iff.mpr (by clear * - hWlen hlo_e hH12_le hM3; omega)
      rw [hdrop]; simp only [List.sum_nil, add_zero]
      clear * - hf1 hB1 hlo_e hS1_lt; omega
    · have hlo_e : lo = M + 1 - (q - S2) := by clear * - hlo h1; omega
      have hU2_0 : q - S2 - (M + 1 - lo) = 0 := by clear * - hlo_e h1 hS2_lt hM3; omega
      have hUs := hUsum lo le_rfl hlohi
      have hdrop_le : (W_free.drop (M - lo - H2)).sum ≤ W_free.sum := by
        have := congrArg List.sum (List.take_append_drop (M - lo - H2) W_free)
        rw [List.sum_append] at this; omega
      clear * - hU2_0 hUs hdrop_le hWsum; omega
  have hok_hi : G hi ≤ C3 hi := by
    dsimp only [G, C3]
    by_cases h1 : M - H2 ≤ p - S1
    · have hhi_e : hi = M - H2 := by clear * - hhi h1; omega
      have hdrop : W_free.drop (hi - 1 - H1) = [] :=
        List.drop_eq_nil_iff.mpr (by clear * - hWlen hhi_e hH12_le hM3; omega)
      rw [hdrop]; simp only [List.sum_nil, add_zero]
      clear * - hf3 hB2 hhi_e hS2_lt hM3 hH12_le; omega
    · have hhi_e : hi = p - S1 := by clear * - hhi h1; omega
      have hU1_0 : p - S1 - hi = 0 := by clear * - hhi_e; omega
      have hUs := hUsum hi hlohi le_rfl
      have hdrop_le : (W_free.drop (hi - 1 - H1)).sum ≤ W_free.sum := by
        have := congrArg List.sum (List.take_append_drop (hi - 1 - H1) W_free)
        rw [List.sum_append] at this; omega
      clear * - hU1_0 hUs hdrop_le hWsum; omega
  suffices hwalk : ∀ (n a : ℕ), lo ≤ a → a + n = hi → F a ≤ C1 a →
      ∃ l1, lo ≤ l1 ∧ l1 ≤ hi ∧ F l1 ≤ C1 l1 ∧ G l1 ≤ C3 l1 by
    rcases hwalk (hi - lo) lo le_rfl (by clear * - hlohi; omega) hok_lo with ⟨l1, h1, h2, h3, h4⟩
    exact ⟨l1, by clear * - hlo h1; omega, by clear * - hlo h1; omega, by clear * - hlo h1; omega,
      by clear * - hhi h2; omega, by clear * - hhi h2; omega, h3, h4⟩
  intro n
  induction n with
  | zero =>
    intro a ha heq hFa
    have hahi : a = hi := by clear * - heq; omega
    exact ⟨a, ha, by clear * - hahi; omega, hFa, by rwa [hahi]⟩
  | succ n ih =>
    intro a ha heq hFa
    by_cases hnext : F (a + 1) ≤ C1 (a + 1)
    · exact ih (a + 1) (by clear * - ha; omega) (by clear * - heq; omega) hnext
    · refine ⟨a, ha, by clear * - heq; omega, hFa, ?_⟩
      by_contra hbad; push Not at hbad hnext
      have hUs := hUsum a ha (by clear * - heq; omega)
      have hCsum : C1 (a + 1) + C3 a = B0 + (sr + b₁) - 1 := by
        dsimp only [C1, C3]; clear * - hUs hhi heq; omega
      have hidx_lt : M - 1 - a - H2 < W_free.length := by clear * - hM3 hH12_le hWlen hlo ha hhi heq; omega
      have hdrop_step : (W_free.drop (M - (a + 1) - H2)).sum =
          W_free[M - 1 - a - H2]'hidx_lt + (W_free.drop (M - a - H2)).sum := by
        have h1 : M - (a + 1) - H2 = M - 1 - a - H2 := by clear * - hM3 hhi heq; omega
        have h2 : M - a - H2 = (M - 1 - a - H2) + 1 := by clear * - hM3 hhi heq; omega
        rw [h1, h2, List.drop_eq_getElem_cons hidx_lt, List.sum_cons]
      have hdl := list_desc_drop_le_take W_free (a - 1 - H1) hWpw (by clear * - hWlen hlo ha hhi heq; omega)
      have htd : (W_free.take (a - 1 - H1)).sum + (W_free.drop (a - 1 - H1)).sum = W_free.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hlen_sub : W_free.length - (a - 1 - H1) = M - a - H2 := by clear * - hWlen hlo ha hhi heq; omega
      rw [hlen_sub] at hdl
      have hel_le : W_free[M - 1 - a - H2]'hidx_lt ≤ w0 + 1 := hWle _ (List.getElem_mem _)
      have hFG_ub : F (a + 1) + G a ≤ (sr + b₁) + 1 := by
        dsimp only [F, G]; clear * - hdrop_step hdl htd hel_le hWsum; omega
      -- If `B0 ≥ 1`, instant 1-line contradiction!
      have hB0_0 : B0 = 0 := by clear * - hnext hbad hCsum hFG_ub hsrb1; omega
      -- Now `B0 = 0`: equality holds everywhere, so every element of `W_free` equals `w0 + 1`!
      have hper := list_desc_periodic_all_ge W_free (M - a - H2) (w0 + 1) hWpw
        (by clear * - hM3 hhi heq; omega) (by clear * - hWlen hlo ha hhi heq; omega)
        (by have : W_free.length - (M - a - H2) = a - 1 - H1 := by clear * - hWlen hlo ha hhi heq; omega
            rw [this]; dsimp only [F, G] at hbad hnext; clear * - hbad hnext hCsum hB0_0 hdrop_step hdl htd hel_le hWsum hsrb1; omega)
        (by have hidx_eq : M - a - H2 - 1 = M - 1 - a - H2 := by clear * - hM3 hhi heq; omega
            simp only [hidx_eq]
            dsimp only [F, G] at hbad hnext; clear * - hbad hnext hCsum hB0_0 hdrop_step hdl htd hel_le hWsum hsrb1; omega)
      have hWall : ∀ x ∈ W_free, x = w0 + 1 := fun x hx => by
        have hle' := hWle x hx
        by_contra hlt
        have hx_lt : x ≤ w0 := by clear * - hle' hlt; omega
        rcases List.append_of_mem hx with ⟨L1, L2, hL⟩
        have hsum_le : W_free.sum ≤ (W_free.length - 1) * (w0 + 1) + x := by
          have hle_sum : ∀ L : List ℕ, (∀ y ∈ L, y ≤ w0 + 1) → L.sum ≤ L.length * (w0 + 1) := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons u us ihL =>
              intro hu; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
              have h1' := hu u (by simp)
              have h2' := ihL (fun y hy => hu y (by simp [hy]))
              clear * - h1' h2'; omega
          have h1 := hle_sum L1 (fun y hy => hWle y (by rw [hL]; simp [hy]))
          have h2 := hle_sum L2 (fun y hy => hWle y (by rw [hL]; simp [hy]))
          have hlen_e : L1.length + L2.length = W_free.length - 1 := by
            have := congrArg List.length hL; simp at this; clear * - this; omega
          have hsum_e : W_free.sum = L1.sum + x + L2.sum := by rw [hL]; simp; omega
          rw [← hlen_e, Nat.add_mul]; clear * - h1 h2 hsum_e; omega
        have hmul : (W_free.length - 1) * (w0 + 1) + (w0 + 1) = W_free.length * (w0 + 1) := by
          calc (W_free.length - 1) * (w0 + 1) + (w0 + 1)
              = (W_free.length - 1 + 1) * (w0 + 1) := by ring
            _ = W_free.length * (w0 + 1) := by rw [Nat.sub_add_cancel (by clear * - hidx_lt; omega)]
        clear * - hper hsum_le hmul hx_lt; omega
      have hH0_0 : H0 = 0 := hH0_le hWall
      have hWsum_all : W_free.sum = W_free.length * (w0 + 1) := by
        have : ∀ L : List ℕ, (∀ x ∈ L, x = w0 + 1) → L.sum = L.length * (w0 + 1) := fun L => by
          induction L with
          | nil => intro _; simp
          | cons u us ihL =>
            intro hu; simp [hu u (by simp), ihL (fun y hy => hu y (by simp [hy])), Nat.add_mul]
            omega
        exact this W_free hWall
      have hmf_ge : W_free.length ≤ sr + b₁ := by
        have : W_free.length ≤ W_free.length * (w0 + 1) := Nat.le_mul_of_pos_right _ (by omega)
        clear * - hWsum hWsum_all this; omega
      rcases hS0_ub hH0_0 with hS0_0 | ⟨ho1, hS0_2, hS1_3, hS2_3, hB12⟩
      · -- `S0 = 0, B0 = 0` ⇒ `t = M`, `S1 + S2 + (sr + b₁) ≤ M - 1 = W_free.length + H1 + H2`,
        -- while `S1 + S2 ≥ 3*k + 2 ≥ 2*(H1 + H2) + 1`, giving `W_free.length > sr + b₁`!
        have ht_M : t = M := by clear * - htM hB0 hB0_0 hS0_0; omega
        have h3t : t + p + q ≤ 3 * t := by clear * - hpq hqt; omega
        clear * - ht_M h3t hm_tot hS0_0 hS_tot hHsum hH0_0 hWlen hH12_le hmf_ge ho0 hk1; omega
      · -- `o0 = 1, S0 = 2, B0 = 0` ⇒ `B1 ≤ 2, B2 ≤ 2`, `B1 + B2 = sr + b₁ + W_free.length ≤ 4`!
        rcases hB12 hB0_0 with ⟨hB1_2, hB2_2⟩
        have hB12_sum : B1 + B2 = (sr + b₁) + W_free.length := by
          clear * - hM3 hp2 hpq hH12_le hB0 hB1 hB2 hB0_0 hS0_2 hm_tot hWlen; omega
        have hmf_pos : 1 ≤ W_free.length := by clear * - hidx_lt; omega
        have hmf_le2 : W_free.length ≤ 2 := by clear * - hB1_2 hB2_2 hB12_sum hsrb1; omega
        by_cases hmf1 : W_free.length = 1
        · have ht_e : t = M + 2 := by clear * - htM hB0 hB0_0 hS0_2; omega
          have h3t : t + p + q ≤ 3 * t := by clear * - hpq hqt; omega
          have hk_1 : k = 1 := by
            clear * - ht_e h3t hm_tot hS_tot hHsum hH0_0 ho1 hWlen hH12_le hmf1 hsrb1 hk1 hM3; omega
          have hH12 : H1 + H2 = 1 := by clear * - hHsum hH0_0 ho1 hk_1; omega
          have hM_e : M = 3 := by clear * - hWlen hmf1 hH12 hH12_le hM3; omega
          -- Since `H1 + H2 = 1` and `3 * H_i ≤ S_i`, the face with `H_i = 1` has `B_i ≤ t - 5 = 0`,
          -- giving `B1 + B2 ≤ 2`, contradicting `B1 + B2 = (sr + b₁) + 1 ≥ 3`!
          have hB_zero : B1 = 0 ∨ B2 = 0 := by
            clear * - ht_e hM_e hp2 hpq hqt hB1 hB2 hS1_3 hS2_3 hH12; omega
          clear * - hB_zero hB1_2 hB2_2 hB12_sum hmf1 hsrb1; omega
        · have hmf2 : W_free.length = 2 := by clear * - hmf_pos hmf_le2 hmf1; omega
          have hsrb2 : sr + b₁ = 2 := by clear * - hB1_2 hB2_2 hB12_sum hsrb1 hmf2; omega
          have hB1_e : B1 = 2 := by clear * - hB1_2 hB2_2 hB12_sum hsrb2 hmf2; omega
          have hB2_e : B2 = 2 := by clear * - hB1_2 hB2_2 hB12_sum hsrb2 hmf2; omega
          rw [hmf2] at hWsum_all
          have hw0_0 : w0 = 0 := by clear * - hWsum hWsum_all hsrb2; omega
          have hf1_0 : f1s = 0 := by clear * - hWsum hWsum_all hsrb2 hw0_0; omega
          have hf3_0 : f3s = 0 := by clear * - hWsum hWsum_all hsrb2 hw0_0; omega
          -- Now `W_free = [1, 1]`, `F (a+1) = a - H1`, `G a = M - a - H2`, `C1 (a+1) = H1 + 2 - a`,
          -- `C3 a = a - H1 - 1`, so `F (a+1) > C1 (a+1)` AND `G a > C3 a` forces `2*a = 2*H1 + 3`!
          have hF_e : (W_free.drop (M - (a + 1) - H2)).sum = a - H1 := by
            have : ∀ L : List ℕ, (∀ x ∈ L, x = 1) → L.sum = L.length := fun L => by
              induction L with
              | nil => intro _; simp
              | cons u us ihL =>
                intro hu; simp [hu u (by simp), ihL (fun y hy => hu y (by simp [hy]))]; omega
            rw [this _ (fun x hx => by have := hWall x (List.mem_of_mem_drop hx); clear * - this hw0_0; omega)]
            simp only [List.length_drop, hWlen]; clear * - hM3 hlo ha hhi heq; omega
          have hG_e : (W_free.drop (a - 1 - H1)).sum = M - a - H2 := by
            have : ∀ L : List ℕ, (∀ x ∈ L, x = 1) → L.sum = L.length := fun L => by
              induction L with
              | nil => intro _; simp
              | cons u us ihL =>
                intro hu; simp [hu u (by simp), ihL (fun y hy => hu y (by simp [hy]))]; omega
            rw [this _ (fun x hx => by have := hWall x (List.mem_of_mem_drop hx); clear * - this hw0_0; omega)]
            simp only [List.length_drop, hWlen]; clear * - hM3 hlo ha hhi heq; omega
          dsimp only [F, G, C1, C3] at hbad hnext
          clear * - hbad hnext hF_e hG_e hf1_0 hf3_0 hB0_0 hB1 hB2 hB1_e hB2_e hM3 hWlen hmf2 hlo ha hhi heq hp2 hpq
          omega

private lemma p2b_kpos_split_hosts {M sr b₁ c0 k lp_max : ℕ} {rem_int : List ℕ}
    (hc0 : 3 ≤ c0) (hb1 : 1 ≤ b₁)
    (_hrem_len : rem_int.length = M - 1)
    (hrem_le : ∀ x ∈ rem_int, x ≤ (c0 - 3) + 1)
    (hrem_odd_ge : ∀ x ∈ rem_int, x % 2 = 1 → 2 * lp_max - 1 ≤ x)
    (hsum_ec : (c0 - 3) + rem_int.sum = b₁ + 2 * sr + 1 + k)
    (hodd_eq : (c0 - 3) % 2 + (rem_int.filter (fun x => x % 2 == 1)).length = b₁ + 1 + k) :
    let o0 := (c0 - 3) % 2
    let n_h := k + (1 - o0)
    let w0 := (c0 - 3 - o0) / 2
    ∃ (hosts_raw nonh_odd evens : List ℕ),
      hosts_raw.length = n_h ∧ nonh_odd.length = b₁ ∧
      List.Pairwise (· ≥ ·) hosts_raw ∧
      (hosts_raw : Multiset ℕ) + ((nonh_odd ++ evens : List ℕ) : Multiset ℕ) = (rem_int : Multiset ℕ) ∧
      (∀ u ∈ hosts_raw, u % 2 = 1 ∧ 2 * lp_max - 1 ≤ u ∧ u ≤ (c0 - 3) + 1) ∧
      (∀ u ∈ nonh_odd, u % 2 = 1) ∧ (∀ u ∈ evens, u % 2 = 0) ∧
      (∀ u ∈ hosts_raw, ∀ y ∈ nonh_odd, u ≤ y) ∧
      (∀ u ∈ nonh_odd ++ evens, (u + 1) / 2 ≤ w0 + 1) ∧
      w0 + (hosts_raw.map (fun u => (u - 1) / 2)).sum +
        ((nonh_odd ++ evens).map (fun u => (u + 1) / 2)).sum = sr + b₁ := by
  intro o0 n_h w0
  have ho0 : o0 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hodd_rem_len : (rem_int.filter (fun x => x % 2 == 1)).length = n_h + b₁ := by
    dsimp only [o0, n_h]; omega
  let odds_asc := (rem_int.filter (fun x => x % 2 == 1)).mergeSort (· ≤ ·)
  let evens := rem_int.filter (fun x => !(x % 2 == 1))
  have hodds_perm : odds_asc.Perm (rem_int.filter (fun x => x % 2 == 1)) := List.mergeSort_perm _ _
  have hodds_pw : List.Pairwise (· ≤ ·) odds_asc := list_mergeSort_le_pairwise _
  have hodds_len : odds_asc.length = n_h + b₁ := by rw [hodds_perm.length_eq, hodd_rem_len]
  let hosts_raw := (odds_asc.take n_h).reverse
  let nonh_odd := odds_asc.drop n_h
  have hhosts_len : hosts_raw.length = n_h := by simp [hosts_raw, hodds_len]
  have hnonh_odd_len : nonh_odd.length = b₁ := by simp [nonh_odd, hodds_len]
  have hhosts_pw : List.Pairwise (· ≥ ·) hosts_raw := List.pairwise_reverse.mpr hodds_pw.take
  have hrem_split_ms : (hosts_raw : Multiset ℕ) + ((nonh_odd ++ evens : List ℕ) : Multiset ℕ) =
      (rem_int : Multiset ℕ) := by
    have h1 : ((hosts_raw ++ nonh_odd : List ℕ) : Multiset ℕ) = (odds_asc : Multiset ℕ) :=
      Multiset.coe_eq_coe.mpr
        (((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop]))
    have h2 : (rem_int.filter (fun x => x % 2 == 1) : Multiset ℕ) +
        (rem_int.filter (fun x => !(x % 2 == 1)) : Multiset ℕ) = (rem_int : Multiset ℕ) := by
      have hp_gen : ∀ L : List ℕ, (L.filter (fun x => x % 2 == 1) ++
          L.filter (fun x => !(x % 2 == 1))).Perm L := fun L => by
        induction L with
        | nil => simp
        | cons u us ih =>
          simp only [List.filter_cons]
          cases hu : (u % 2 == 1)
          · simp; exact List.perm_middle.trans (ih.cons u)
          · simp; exact ih
      exact Multiset.coe_eq_coe.mpr (hp_gen rem_int)
    rw [← Multiset.coe_add] at h1 ⊢
    rw [← add_assoc, h1, Multiset.coe_eq_coe.mpr hodds_perm]; exact h2
  have hhosts_odd : ∀ u ∈ hosts_raw, u % 2 = 1 ∧ 2 * lp_max - 1 ≤ u ∧ u ≤ (c0 - 3) + 1 := by
    intro u hu
    rcases List.mem_filter.mp (hodds_perm.subset (List.mem_of_mem_take (List.mem_reverse.mp hu))) with
      ⟨hmr, hmo⟩
    have ho' : u % 2 = 1 := by simpa using hmo
    exact ⟨ho', hrem_odd_ge u hmr ho', hrem_le u hmr⟩
  have hno_odd : ∀ u ∈ nonh_odd, u % 2 = 1 := fun u hu => by
    simpa using (List.mem_filter.mp (hodds_perm.subset (List.mem_of_mem_drop hu))).2
  have hev_ev : ∀ u ∈ evens, u % 2 = 0 := fun u hu => by
    have := (List.mem_filter.mp hu).2; simp at this; omega
  refine ⟨hosts_raw, nonh_odd, evens, hhosts_len, hnonh_odd_len, hhosts_pw, hrem_split_ms,
    hhosts_odd, hno_odd, hev_ev, ?_, ?_, ?_⟩
  · intro u hu y hy
    rcases List.mem_iff_getElem.mp (List.mem_reverse.mp hu) with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
    dsimp only [nonh_odd] at hj ⊢
    simp only [List.getElem_take, List.getElem_drop]
    have hi' : i < n_h := by simp [hodds_len] at hi; omega
    exact (List.pairwise_iff_getElem.mp hodds_pw) i (n_h + j) (by omega)
      (by simp only [List.length_drop, hodds_len] at hj; omega) (by omega)
  · intro u hu
    have hmr : u ∈ rem_int := by
      have : u ∈ (rem_int : Multiset ℕ) := by
        rw [← hrem_split_ms]; exact Multiset.mem_add.mpr (Or.inr (by simpa using hu))
      simpa using this
    have := hrem_le u hmr; dsimp only [w0, o0]; omega
  · have hsum_h : 2 * (hosts_raw.map (fun u => (u - 1) / 2)).sum + n_h = hosts_raw.sum := by
      have : ∀ L : List ℕ, (∀ u ∈ L, u % 2 = 1) →
          2 * (L.map (fun u => (u - 1) / 2)).sum + L.length = L.sum := fun L => by
        induction L with
        | nil => intro _; simp
        | cons u us ihL =>
          intro ho'; have hu := ho' u (by simp); have hr := ihL (fun z hz => ho' z (by simp [hz]))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      have := this hosts_raw (fun u hu => (hhosts_odd u hu).1); rwa [hhosts_len] at this
    have hsum_n : 2 * ((nonh_odd ++ evens).map (fun u => (u + 1) / 2)).sum =
        (nonh_odd ++ evens).sum + b₁ := by
      have h1 : 2 * (nonh_odd.map (fun u => (u + 1) / 2)).sum = nonh_odd.sum + b₁ := by
        have : ∀ L : List ℕ, (∀ u ∈ L, u % 2 = 1) →
            2 * (L.map (fun u => (u + 1) / 2)).sum = L.sum + L.length := fun L => by
          induction L with
          | nil => intro _; simp
          | cons u us ihL =>
            intro ho'; have hu := ho' u (by simp); have hr := ihL (fun z hz => ho' z (by simp [hz]))
            simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        have := this nonh_odd hno_odd; rwa [hnonh_odd_len] at this
      have h2 : 2 * (evens.map (fun u => (u + 1) / 2)).sum = evens.sum := by
        have : ∀ L : List ℕ, (∀ u ∈ L, u % 2 = 0) →
            2 * (L.map (fun u => (u + 1) / 2)).sum = L.sum := fun L => by
          induction L with
          | nil => intro _; simp
          | cons u us ihL =>
            intro he; have hu := he u (by simp); have hr := ihL (fun z hz => he z (by simp [hz]))
            simp only [List.map_cons, List.sum_cons]; omega
        exact this evens hev_ev
      simp only [List.map_append, List.sum_append]; omega
    have hrem_s : hosts_raw.sum + (nonh_odd ++ evens).sum = rem_int.sum := by
      have := congrArg Multiset.sum hrem_split_ms; simpa using this
    dsimp only [w0, o0, n_h] at *; omega

private lemma p2b_kpos_l2_eq1_lift {d p q t s rb b₁ M sr c0 k l1 B0 U1 U2 H0 H1 H2 S0 S1 S2 : ℕ}
    {a b c : Multiset ℕ} {chains rem_int ch0 ch1 ch2 hosts_raw nonh_odd evens fh1 fh3 R1 R3 W_free : List ℕ}
    (r0 : Fin 3) (hc0 : 3 ≤ c0) (htM : M ≤ t)
    (hl1_1 : 1 ≤ l1) (hl1_H1 : H1 + 1 ≤ l1) (hl1_H2 : l1 ≤ M - H2)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + k + s + 1) (hs_eq : s = sr + chains.sum)
    (hch_len : chains.length = k)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = b₁ + 2 * sr + 1 + k)
    (hch_ms : (ch0 : Multiset ℕ) + (ch1 : Multiset ℕ) + (ch2 : Multiset ℕ) = (chains : Multiset ℕ))
    (hH0 : H0 = ch0.length + (if (c0 - 3) % 2 = 0 ∧ r0 = 0 then 1 else 0))
    (hH1 : H1 = ch1.length + (if (c0 - 3) % 2 = 0 ∧ r0 = 1 then 1 else 0))
    (hH2 : H2 = ch2.length + (if (c0 - 3) % 2 = 0 ∧ r0 = 2 then 1 else 0))
    (hHsum : H0 + H1 + H2 = hosts_raw.length)
    (hS0 : S0 = 2 * ch0.length + ch0.sum + (if r0 = 0 then 2 else 0))
    (hS1 : S1 = 2 * ch1.length + ch1.sum + (if r0 = 1 then 2 else 0))
    (hS2 : S2 = 2 * ch2.length + ch2.sum + (if r0 = 2 then 2 else 0))
    (hB0 : B0 + S0 = t - M) (hU1 : U1 = p - S1 - l1) (hU2 : U2 = q - S2 - (M + 1 - l1))
    (hS1_p : S1 + l1 ≤ p) (hS2_q : S2 + (M + 1 - l1) ≤ q) (hUsum : B0 + U1 + U2 = sr + b₁)
    (hno_len : nonh_odd.length = b₁) (hno_odd : ∀ u ∈ nonh_odd, u % 2 = 1)
    (hev_ev : ∀ u ∈ evens, u % 2 = 0)
    (hhosts_odd : ∀ u ∈ hosts_raw, u % 2 = 1)
    (hrem_split : (hosts_raw : Multiset ℕ) + ((nonh_odd ++ evens : List ℕ) : Multiset ℕ) =
      (rem_int : Multiset ℕ))
    (hfh1_l : fh1.length = H1) (hfh3_l : fh3.length = H2)
    (hfh_ms : (fh1 : Multiset ℕ) + (fh3 : Multiset ℕ) =
      ((hosts_raw.drop H0).map (fun u => (u - 1) / 2) : Multiset ℕ))
    (hWf_perm : W_free.Perm ((hosts_raw.take H0).map (fun u => (u - 1) / 2) ++
      (nonh_odd ++ evens).map (fun u => (u + 1) / 2)))
    (hR1_l : R1.length = l1 - 1 - H1) (hR3_l : R3.length = M - l1 - H2)
    (hR_ms : (R1 : Multiset ℕ) + (R3 : Multiset ℕ) = (W_free : Multiset ℕ))
    (hR1_s : fh1.sum + R1.sum ≤ B0 + U1) (hR3_s : fh3.sum + R3.sum ≤ B0 + U2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let nonh_raw := nonh_odd ++ evens
  let l3 := M + 1 - l1
  let tag_hosts : List ℕ → ℕ → Fin 5 → List (ℕ × Fin 5) := fun L m t =>
    (L.take m).map (·, t) ++ (L.drop m).map (·, 3)
  let fixed_raw := hosts_raw.drop H0
  rcases list_lift_partition2_map (fun u => (u - 1) / 2) fh1 fixed_raw hfh_ms with
    ⟨Fh1_raw, Fh3_raw, hFh1_m, hFh3_m, hFh_ms⟩
  have hFh1_len : Fh1_raw.length = H1 := by have := congrArg List.length hFh1_m; simpa [hfh1_l] using this
  have hFh3_len : Fh3_raw.length = H2 := by have := congrArg List.length hFh3_m; simpa [hfh3_l] using this
  let Fh1_t := tag_hosts Fh1_raw ch1.length 1
  let Fh3_t := tag_hosts Fh3_raw ch2.length 2
  let H0_t := tag_hosts (hosts_raw.take H0) ch0.length 0
  let Free_t := H0_t ++ nonh_raw.map (·, 4)
  let wf : ℕ × Fin 5 → ℕ := fun q => if q.2 = 4 then (q.1 + 1) / 2 else (q.1 - 1) / 2
  have hFree_wf : Free_t.map wf = (hosts_raw.take H0).map (fun u => (u - 1) / 2) ++
      nonh_raw.map (fun u => (u + 1) / 2) := by
    have h1 : H0_t.map wf = (hosts_raw.take H0).map (fun u => (u - 1) / 2) := by
      simp only [H0_t, tag_hosts, List.map_append, List.map_map]
      have ha : List.map (wf ∘ fun x => (x, (0 : Fin 5))) ((hosts_raw.take H0).take ch0.length) =
          ((hosts_raw.take H0).take ch0.length).map (fun u => (u - 1) / 2) := by
        apply List.map_congr_left; intro x _; simp [wf]
      have hb : List.map (wf ∘ fun x => (x, (3 : Fin 5))) ((hosts_raw.take H0).drop ch0.length) =
          ((hosts_raw.take H0).drop ch0.length).map (fun u => (u - 1) / 2) := by
        apply List.map_congr_left; intro x _; simp [wf]
      rw [ha, hb, ← List.map_append, List.take_append_drop]
    have h2 : (nonh_raw.map (·, (4 : Fin 5))).map wf = nonh_raw.map (fun u => (u + 1) / 2) := by
      rw [List.map_map]; apply List.map_congr_left; intro x _; simp [wf]
    simp [Free_t, h1, h2]
  have hR_lift_ms : (R1 : Multiset ℕ) + (R3 : Multiset ℕ) = (Free_t.map wf : Multiset ℕ) := by
    rw [hFree_wf]; exact hR_ms.trans (Multiset.coe_eq_coe.mpr hWf_perm)
  rcases list_lift_partition2_map wf R1 Free_t hR_lift_ms with ⟨Fr1_t, Fr3_t, hFr1_m, hFr3_m, hFr_ms⟩
  let P1 := Fh1_t ++ Fr1_t; let P3 := Fh3_t ++ Fr3_t
  have hP_tot_ms : ((P1 ++ [] ++ P3 : List (ℕ × Fin 5)) : Multiset (ℕ × Fin 5)) =
      (Fh1_t : Multiset (ℕ × Fin 5)) + (Fh3_t : Multiset (ℕ × Fin 5)) + (Free_t : Multiset (ℕ × Fin 5)) := by
    simp only [P1, P3, List.append_nil, ← Multiset.coe_add]
    calc ((Fh1_t : Multiset (ℕ × Fin 5)) + (Fr1_t : Multiset (ℕ × Fin 5))) +
            ((Fh3_t : Multiset (ℕ × Fin 5)) + (Fr3_t : Multiset (ℕ × Fin 5)))
        = (Fh1_t : Multiset (ℕ × Fin 5)) + (Fh3_t : Multiset (ℕ × Fin 5)) +
            ((Fr1_t : Multiset (ℕ × Fin 5)) + (Fr3_t : Multiset (ℕ × Fin 5))) := by abel
      _ = (Fh1_t : Multiset (ℕ × Fin 5)) + (Fh3_t : Multiset (ℕ × Fin 5)) +
            (Free_t : Multiset (ℕ × Fin 5)) := by rw [hFr_ms]
  have htag_flt : ∀ (L : List ℕ) (m : ℕ) (t k' : Fin 5), m ≤ L.length → t ≠ 3 →
      ((tag_hosts L m t).filter (fun q => q.2 == k')).length =
      (if t = k' then m else 0) + (if (3 : Fin 5) = k' then L.length - m else 0) := fun L m t k' hm _ => by
    simp only [tag_hosts, List.filter_append, List.length_append, List.filter_map, List.length_map,
      Function.comp_def]
    by_cases h1 : t = k' <;> by_cases h2 : (3 : Fin 5) = k' <;>
      simp [h1, h2, hm]
  have hnonh_ne4 : ∀ (k' : Fin 5), k' ≠ 4 →
      ((nonh_raw.map (·, (4 : Fin 5))).filter (fun q => q.2 == k')).length = 0 := fun k' hk' => by
    simp [List.filter_map, Function.comp_def, beq_eq_false_iff_ne.mpr hk'.symm]
  have hP_flt : ∀ (pr : ℕ × Fin 5 → Bool),
      ((P1 ++ [] ++ P3).filter pr).length =
      (Fh1_t.filter pr).length + (Fh3_t.filter pr).length +
      (H0_t.filter pr).length + ((nonh_raw.map (·, (4 : Fin 5))).filter pr).length := fun pr => by
    have h1 := congrArg (fun m : Multiset (ℕ × Fin 5) => (m.filter (fun x => pr x = true)).card) hP_tot_ms
    simpa only [Multiset.filter_add, Multiset.card_add, Multiset.filter_coe, Multiset.coe_card,
      Bool.decide_eq_true, Free_t, List.filter_append, List.length_append, add_assoc] using h1
  have hFh_wf_sum : ∀ (L : List ℕ) (m : ℕ) (t : Fin 5), t ≠ 4 →
      ((tag_hosts L m t).map wf).sum = (L.map (fun u => (u - 1) / 2)).sum := fun L m t ht4 => by
    simp only [tag_hosts, List.map_append, List.map_map, List.sum_append]
    have ha : List.map (wf ∘ fun x => (x, t)) (L.take m) = (L.take m).map (fun u => (u - 1) / 2) := by
      apply List.map_congr_left; intro x _; simp [wf, ht4]
    have hb : List.map (wf ∘ fun x => (x, (3 : Fin 5))) (L.drop m) =
        (L.drop m).map (fun u => (u - 1) / 2) := by
      apply List.map_congr_left; intro x _; simp [wf]
    rw [ha, hb, ← List.sum_append, ← List.map_append, List.take_append_drop]
  have htag_prod1 : ∀ (L : List ℕ) (m : ℕ) (t : Fin 5), (tag_hosts L m t).map Prod.fst = L := fun L m t => by
    simp only [tag_hosts, List.map_append, List.map_map]
    have h1 : (L.take m).map (Prod.fst ∘ fun x => (x, t)) = L.take m := by
      rw [show (Prod.fst ∘ fun x : ℕ => (x, t)) = id from rfl, List.map_id]
    have h2 : (L.drop m).map (Prod.fst ∘ fun x => (x, (3 : Fin 5))) = L.drop m := by
      rw [show (Prod.fst ∘ fun x : ℕ => (x, (3 : Fin 5))) = id from rfl, List.map_id]
    rw [h1, h2, List.take_append_drop]
  have hFr_mem : ∀ q ∈ Fr1_t ++ Fr3_t, q ∈ Free_t := fun q hq => by
    have : q ∈ (Free_t : Multiset (ℕ × Fin 5)) := by rw [← hFr_ms]; simpa using hq
    simpa using this
  refine p2b_3B_kpos_build (l₁ := l1) (l₂ := 1) (l₃ := l3) (M := M) (ch0 := ch0) (ch1 := ch1) (ch2 := ch2)
    (rem_int := rem_int) (sr := sr)
    hl1_1 le_rfl (by dsimp only [l3]; clear * - hl1_H2; omega)
    (by dsimp only [l3]; clear * - hl1_1 hl1_H2; omega) hc0 ha_eq hdA hb_eq
    (by have := congrArg Multiset.card hch_ms; simp [hch_len] at this; clear * - hrb this; omega)
    (by have := congrArg Multiset.sum hch_ms; simp at this; clear * - hs_eq this; omega)
    (by have := congrArg (Multiset.map (fun lp => 1 + 2 * lp)) hch_ms
        simp only [Multiset.map_add, Multiset.map_coe] at this; rw [this]; exact hc_eq)
    r0 B0 U1 U2 hUsum
    (by dsimp only [l3]; clear * - hl1_1 hl1_H2 htM hB0 hS0; omega)
    (by clear * - hU1 hS1 hS1_p; omega)
    (by dsimp only [l3]; clear * - hU2 hS2 hS2_q; omega)
    P1 [] P3
    (by have h1 : Fr1_t.length = R1.length := by have := congrArg List.length hFr1_m; simpa using this
        simp [P1, Fh1_t, tag_hosts, hFh1_len, h1, hR1_l]; clear * - hl1_H1 hH1; omega)
    rfl
    (by have h3 : Fr3_t.length = R3.length := by have := congrArg List.length hFr3_m; simpa using this
        simp [P3, Fh3_t, tag_hosts, hFh3_len, h3, hR3_l]; dsimp only [l3]; clear * - hl1_1 hl1_H2 hH2; omega)
    ?_ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by have := congrArg Multiset.card hch_ms; simp [hch_len] at this; clear * - hsum_ec this; omega)
    ?_ (by simp) ?_
  · intro q hq
    rcases List.mem_append.mp hq with hf | hfr
    · simp only [Fh1_t, tag_hosts, List.mem_append, List.mem_map] at hf
      rcases hf with ⟨_, _, rfl⟩ | ⟨_, hdm, rfl⟩
      · exact ⟨by simp, fun h => absurd h (by simp)⟩
      · refine ⟨by simp, fun _ => ?_⟩
        have hlen_d : 0 < (Fh1_raw.drop ch1.length).length := List.length_pos_of_mem hdm
        simp [hFh1_len] at hlen_d; intro hr2; subst hr2; simp at hH1; omega
    · have hm := hFr_mem q (List.mem_append_left _ hfr)
      simp only [Free_t, H0_t, tag_hosts, List.mem_append, List.mem_map] at hm
      rcases hm with (⟨_, _, rfl⟩ | ⟨_, hdm, rfl⟩) | ⟨_, _, rfl⟩
      · exact ⟨by simp, fun h => absurd h (by simp)⟩
      · refine ⟨by simp, fun _ => ?_⟩
        have hlen_d : 0 < ((hosts_raw.take H0).drop ch0.length).length := List.length_pos_of_mem hdm
        simp at hlen_d; intro hr2; subst hr2; simp at hH0; omega
      · exact ⟨by simp, fun h => absurd h (by simp)⟩
  · intro q hq
    rcases List.mem_append.mp hq with hf | hfr
    · simp only [Fh3_t, tag_hosts, List.mem_append, List.mem_map] at hf
      rcases hf with ⟨_, _, rfl⟩ | ⟨_, hdm, rfl⟩
      · exact ⟨by simp, fun h => absurd h (by simp)⟩
      · refine ⟨by simp, fun _ => ?_⟩
        have hlen_d : 0 < (Fh3_raw.drop ch2.length).length := List.length_pos_of_mem hdm
        simp [hFh3_len] at hlen_d; intro hr1; subst hr1; simp at hH2; omega
    · have hm := hFr_mem q (List.mem_append_right _ hfr)
      simp only [Free_t, H0_t, tag_hosts, List.mem_append, List.mem_map] at hm
      rcases hm with (⟨_, _, rfl⟩ | ⟨_, hdm, rfl⟩) | ⟨_, _, rfl⟩
      · exact ⟨by simp, fun h => absurd h (by simp)⟩
      · refine ⟨by simp, fun _ => ?_⟩
        have hlen_d : 0 < ((hosts_raw.take H0).drop ch0.length).length := List.length_pos_of_mem hdm
        simp at hlen_d; intro hr1; subst hr1; simp at hH0; omega
      · exact ⟨by simp, fun h => absurd h (by simp)⟩
  · intro q hq hne4
    have hqm : q ∈ (Fh1_t : Multiset _) + (Fh3_t : Multiset _) + (Free_t : Multiset _) := by
      rw [← hP_tot_ms]; simpa using hq
    have hq_hosts : q.1 ∈ hosts_raw := by
      simp only [Free_t, Fh1_t, Fh3_t, H0_t, tag_hosts, Multiset.mem_add, Multiset.mem_coe,
        List.mem_append, List.mem_map] at hqm
      rcases hqm with ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)) |
          ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, _, rfl⟩)
      · exact List.mem_of_mem_drop (by
          have : u ∈ (fixed_raw : Multiset ℕ) := by rw [← hFh_ms]; exact Multiset.mem_add.mpr (Or.inl (by simpa using List.mem_of_mem_take hu))
          simpa using this)
      · exact List.mem_of_mem_drop (by
          have : u ∈ (fixed_raw : Multiset ℕ) := by rw [← hFh_ms]; exact Multiset.mem_add.mpr (Or.inl (by simpa using List.mem_of_mem_drop hu))
          simpa using this)
      · exact List.mem_of_mem_drop (by
          have : u ∈ (fixed_raw : Multiset ℕ) := by rw [← hFh_ms]; exact Multiset.mem_add.mpr (Or.inr (by simpa using List.mem_of_mem_take hu))
          simpa using this)
      · exact List.mem_of_mem_drop (by
          have : u ∈ (fixed_raw : Multiset ℕ) := by rw [← hFh_ms]; exact Multiset.mem_add.mpr (Or.inr (by simpa using List.mem_of_mem_drop hu))
          simpa using this)
      · exact List.mem_of_mem_take (List.mem_of_mem_take hu)
      · exact List.mem_of_mem_take (List.mem_of_mem_drop hu)
      · exact absurd rfl hne4
    exact hhosts_odd q.1 hq_hosts
  · have hm := congrArg (Multiset.map Prod.fst) hP_tot_ms
    rw [← Multiset.map_coe, hm]
    simp only [Multiset.map_add, Multiset.map_coe, Free_t, Fh1_t, Fh3_t, H0_t,
      htag_prod1, List.map_map, ← Multiset.coe_add]
    have hn4 : List.map (Prod.fst ∘ fun x => (x, (4 : Fin 5))) nonh_raw = nonh_raw := by
      rw [show (Prod.fst ∘ fun x : ℕ => (x, (4 : Fin 5))) = id from rfl, List.map_id]
    rw [hn4, ← hrem_split]
    have hh_eq : (Fh1_raw : Multiset ℕ) + (Fh3_raw : Multiset ℕ) + (hosts_raw.take H0 : Multiset ℕ) =
        (hosts_raw : Multiset ℕ) := by
      rw [hFh_ms, add_comm]; dsimp only [fixed_raw]; rw [Multiset.coe_add, List.take_append_drop]
    rw [← add_assoc, hh_eq]
  · have hH0_len : (hosts_raw.take H0).length = H0 := by simp [List.length_take]; clear * - hHsum; omega
    rw [hP_flt, htag_flt Fh1_raw ch1.length 1 0 (by clear * - hFh1_len hH1; omega) (by decide),
      htag_flt Fh3_raw ch2.length 2 0 (by clear * - hFh3_len hH2; omega) (by decide),
      htag_flt (hosts_raw.take H0) ch0.length 0 0 (by rw [hH0_len]; clear * - hH0; omega) (by decide),
      hnonh_ne4 0 (by decide)]
    simp
  · have hH0_len : (hosts_raw.take H0).length = H0 := by simp [List.length_take]; clear * - hHsum; omega
    rw [hP_flt, htag_flt Fh1_raw ch1.length 1 1 (by clear * - hFh1_len hH1; omega) (by decide),
      htag_flt Fh3_raw ch2.length 2 1 (by clear * - hFh3_len hH2; omega) (by decide),
      htag_flt (hosts_raw.take H0) ch0.length 0 1 (by rw [hH0_len]; clear * - hH0; omega) (by decide),
      hnonh_ne4 1 (by decide)]
    simp
  · have hH0_len : (hosts_raw.take H0).length = H0 := by simp [List.length_take]; clear * - hHsum; omega
    rw [hP_flt, htag_flt Fh1_raw ch1.length 1 2 (by clear * - hFh1_len hH1; omega) (by decide),
      htag_flt Fh3_raw ch2.length 2 2 (by clear * - hFh3_len hH2; omega) (by decide),
      htag_flt (hosts_raw.take H0) ch0.length 0 2 (by rw [hH0_len]; clear * - hH0; omega) (by decide),
      hnonh_ne4 2 (by decide)]
    simp
  · have hH0_len : (hosts_raw.take H0).length = H0 := by simp [List.length_take]; clear * - hHsum; omega
    rw [hP_flt, htag_flt Fh1_raw ch1.length 1 3 (by clear * - hFh1_len hH1; omega) (by decide),
      htag_flt Fh3_raw ch2.length 2 3 (by clear * - hFh3_len hH2; omega) (by decide),
      htag_flt (hosts_raw.take H0) ch0.length 0 3 (by rw [hH0_len]; clear * - hH0; omega) (by decide),
      hnonh_ne4 3 (by decide), hFh1_len, hFh3_len, hH0_len]
    simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    clear * - hH0 hH1 hH2
    fin_cases r0 <;> (by_cases ho : (c0 - 3) % 2 = 0 <;> simp [ho] at hH0 hH1 hH2 ⊢ <;> omega)
  · have htag_ne4 : ∀ (L : List ℕ) (m : ℕ) (t : Fin 5), t ≠ 4 →
        ((tag_hosts L m t).filter (fun q => q.2 == 4 && q.1 % 2 == 1)).length = 0 := fun L m t ht4 => by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      simp only [tag_hosts, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp [ht4]
      · simp
    rw [hP_flt, htag_ne4 Fh1_raw ch1.length 1 (by decide),
      htag_ne4 Fh3_raw ch2.length 2 (by decide),
      htag_ne4 (hosts_raw.take H0) ch0.length 0 (by decide)]
    simp only [zero_add, List.filter_map, List.length_map]
    have h1 : nonh_raw.filter ((fun q : ℕ × Fin 5 => q.2 == 4 && q.1 % 2 == 1) ∘ fun x => (x, 4)) =
        nonh_odd.filter (fun u => u % 2 == 1) ++ evens.filter (fun u => u % 2 == 1) := by
      simp [nonh_raw, List.filter_append, Function.comp_def]
    have ho' : nonh_odd.filter (fun u => u % 2 == 1) = nonh_odd :=
      List.filter_eq_self.mpr (fun u hu => by simp [hno_odd u hu])
    have he' : evens.filter (fun u => u % 2 == 1) = [] :=
      List.filter_eq_nil_iff.mpr (fun u hu => by have := hev_ev u hu; simp; omega)
    rw [h1, ho', he', List.append_nil, hno_len]
  · change (P1.map wf).sum ≤ B0 + U1
    rw [show P1 = Fh1_t ++ Fr1_t from rfl, List.map_append, List.sum_append,
      hFh_wf_sum Fh1_raw ch1.length 1 (by decide), hFh1_m, hFr1_m]; exact hR1_s
  · change (P3.map wf).sum ≤ U2 + B0
    rw [show P3 = Fh3_t ++ Fr3_t from rfl, List.map_append, List.sum_append,
      hFh_wf_sum Fh3_raw ch2.length 2 (by decide), hFh3_m, hFr3_m]; omega

private lemma p2b_kpos_l2_eq1_hend_drop {M sr b₁ o0 w0 B0 H0 H1 H2 S0 lp_max Ha Hb Ba Bb Sa ca : ℕ}
    {r0 : Fin 3} {hosts_raw nonh_odd evens : List ℕ}
    (hlp1 : 1 ≤ lp_max) (hb1 : 1 ≤ b₁)
    (hnh_le : H0 + H1 + H2 + b₁ ≤ M - 1)
    (hBsum_eq : B0 + Ba + Bb = (sr + b₁) + (M - 1 - H1 - H2))
    (hHab : Ha + Hb = H1 + H2) (hle_t : Ba + Sa + Ha + 1 ≤ M + S0 + B0)
    (hhosts_len : hosts_raw.length = H0 + H1 + H2)
    (hhosts_odd : ∀ u ∈ hosts_raw, u % 2 = 1)
    (hnonh_odd_len : nonh_odd.length = b₁)
    (hnonh_ge_host : ∀ u ∈ hosts_raw, ∀ y ∈ nonh_odd, u ≤ y)
    (hhw_pw : List.Pairwise (· ≥ ·) (hosts_raw.map (fun u => (u - 1) / 2)))
    (hhw_le : ∀ w ∈ hosts_raw.map (fun u => (u - 1) / 2), lp_max - 1 ≤ w ∧ w ≤ w0)
    (htot_w_sum : w0 + (hosts_raw.map (fun u => (u - 1) / 2)).sum +
      ((nonh_odd ++ evens).map (fun u => (u + 1) / 2)).sum = sr + b₁)
    (hB0le : 0 < H1 + H2 → B0 ≤ lp_max + 3)
    (hS0le : S0 ≤ H0 * (lp_max + 2) + (if o0 = 1 ∧ r0 = 0 then 2 else 0))
    (hca_info : 0 < Ha → 2 ≤ ca ∧ ca ≤ lp_max + 2 ∧
      Bb ≤ Ba + (if B0 = 0 then max 3 (ca - 1) else ca + 1) ∧
      3 * (Ha - 1) + ca ≤ Sa ∧ (ca = 2 → S0 ≤ H0 * (lp_max + 2))) :
    (((hosts_raw.map (fun u => (u - 1) / 2)).drop H0).drop Hb).sum ≤ B0 + Ba := by
  let hosts_w := hosts_raw.map (fun u => (u - 1) / 2)
  let nonh_w_raw := (nonh_odd ++ evens).map (fun u => (u + 1) / 2)
  let fixed_h := hosts_w.drop H0
  change (fixed_h.drop Hb).sum ≤ B0 + Ba
  change List.Pairwise (· ≥ ·) hosts_w at hhw_pw
  change w0 + hosts_w.sum + nonh_w_raw.sum = sr + b₁ at htot_w_sum
  have hfh_len : fixed_h.length = H1 + H2 := by
    simp only [fixed_h, hosts_w, List.length_drop, List.length_map, hhosts_len]; clear * -; omega
  have hfh_pw : List.Pairwise (· ≥ ·) fixed_h := hhw_pw.drop
  have hhw_split : (hosts_w.take H0).sum + fixed_h.sum = hosts_w.sum := by
    rw [← List.sum_append, List.take_append_drop]
  by_cases hHa0 : Ha = 0
  · rw [List.drop_eq_nil_iff.mpr (by clear * - hfh_len hHab hHa0; omega)]; simp
  · by_cases hsum0 : (fixed_h.drop Hb).sum = 0
    · omega
    · have hHb_lt : Hb < fixed_h.length := by
        by_contra hge; rw [List.drop_eq_nil_iff.mpr (by clear * - hge; omega)] at hsum0; simp at hsum0
      let v := fixed_h[Hb]'hHb_lt
      have hv_pos : 1 ≤ v := by
        by_contra h0; push Not at h0
        have hall0 : ∀ x ∈ fixed_h.drop Hb, x = 0 := fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
          simp only [List.getElem_drop]
          by_cases hi0 : idx = 0
          · subst hi0; simp only [add_zero]; clear * - h0; omega
          · have hlt2 : Hb + idx < fixed_h.length := by simp only [List.length_drop] at hidx; clear * - hidx; omega
            have hpw := (List.pairwise_iff_getElem.mp hfh_pw) Hb (Hb + idx) hHb_lt hlt2 (by clear * - hi0; omega)
            clear * - h0 hpw; omega
        have hzs := List.sum_eq_zero hall0; clear * - hsum0 hzs; omega
      have hv_bd := hhw_le v (List.mem_of_mem_drop (List.getElem_mem hHb_lt))
      have hf_ub : (fixed_h.drop Hb).sum ≤ Ha * v := by
        have hsum_le : ∀ L : List ℕ, (∀ x ∈ L, x ≤ v) → L.sum ≤ L.length * v := fun L => by
          induction L with
          | nil => intro _; simp
          | cons u us ihL =>
            intro hu; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have h1 := hu u (by simp); have h2 := ihL (fun z hz => hu z (by simp [hz])); clear * - h1 h2; omega
        have h1 := hsum_le (fixed_h.drop Hb) (fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
          simp only [List.getElem_drop]
          by_cases hi0 : idx = 0
          · subst hi0; exact le_rfl
          · have hlt2 : Hb + idx < fixed_h.length := by simp only [List.length_drop] at hidx; clear * - hidx; omega
            exact (List.pairwise_iff_getElem.mp hfh_pw) Hb (Hb + idx) hHb_lt hlt2 (by clear * - hi0; omega))
        have hlen_d : (fixed_h.drop Hb).length = Ha := by
          simp only [List.length_drop, hfh_len]; clear * - hHab; omega
        rwa [hlen_d] at h1
      have hprefix_lb : H0 * v + Hb * v ≤ (hosts_w.take H0).sum + (fixed_h.take Hb).sum := by
        rw [← Nat.add_mul]
        have hcat : hosts_w.take (H0 + Hb) = hosts_w.take H0 ++ fixed_h.take Hb := by
          simp [fixed_h, List.take_add]
        rw [← List.sum_append, ← hcat]
        have h1 : ∀ L : List ℕ, (∀ x ∈ L, v ≤ x) → L.length * v ≤ L.sum := fun L => by
          induction L with
          | nil => intro _; simp
          | cons u us ihL =>
            intro hu; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
            have h1' := hu u (by simp); have h2' := ihL (fun z hz => hu z (by simp [hz])); clear * - h1' h2'; omega
        have hHb_hw : H0 + Hb < hosts_w.length := by
          simp only [hosts_w, List.length_map, hhosts_len]; clear * - hHb_lt hfh_len; omega
        have h2 := h1 (hosts_w.take (H0 + Hb)) (fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
          simp only [List.getElem_take]
          have hidx_lt : idx < H0 + Hb := by
            simp only [List.length_take] at hidx; clear * - hidx; omega
          have hget : hosts_w[H0 + Hb]'hHb_hw = v := by simp [v, fixed_h]
          rw [← hget]
          exact (List.pairwise_iff_getElem.mp hhw_pw) idx (H0 + Hb) (by clear * - hidx_lt hHb_hw; omega) hHb_hw hidx_lt)
        have hlen_t : (hosts_w.take (H0 + Hb)).length = H0 + Hb := by
          simp only [List.length_take]; clear * - hHb_hw; omega
        rwa [hlen_t] at h2
      have hnonh_lb : b₁ * (v + 1) ≤ nonh_w_raw.sum := by
        have h1 : (nonh_odd.map (fun u => (u + 1) / 2)).sum ≤ nonh_w_raw.sum := by
          simp [nonh_w_raw]
        have h2 : ∀ L : List ℕ, (∀ y ∈ L, 2 * v + 1 ≤ y) →
            L.length * (v + 1) ≤ (L.map (fun u => (u + 1) / 2)).sum := fun L => by
          induction L with
          | nil => intro _; simp
          | cons y ys ihL =>
            intro hy; simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
            have h1' := hy y (by simp); have h2' := ihL (fun z hz => hy z (by simp [hz])); clear * - h1' h2'; omega
        have hhr_lt : H0 + Hb < hosts_raw.length := by
          rw [hhosts_len]; clear * - hHb_lt hfh_len; omega
        have hu_mem : hosts_raw[H0 + Hb]'hhr_lt ∈ hosts_raw := List.getElem_mem _
        have hu_odd := hhosts_odd _ hu_mem
        have hv_eq : (hosts_raw[H0 + Hb]'hhr_lt - 1) / 2 = v := by simp [v, fixed_h, hosts_w]
        have hall : ∀ y ∈ nonh_odd, 2 * v + 1 ≤ y := fun y hy => by
          have hge := hnonh_ge_host _ hu_mem y hy; clear * - hge hu_odd hv_eq; omega
        have h3 := h2 nonh_odd hall; rw [hnonh_odd_len] at h3; clear * - h1 h3; omega
      rcases hca_info (by clear * - hHa0; omega) with ⟨hca2, hca_le, hBb_le, hSa_lb, hca2_S0⟩
      have hB0_le' : B0 ≤ lp_max + 3 := hB0le (by clear * - hHab hHa0; omega)
      have htd_f : (fixed_h.take Hb).sum + (fixed_h.drop Hb).sum = fixed_h.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hM_lb : H0 + b₁ ≤ M - 1 - H1 - H2 := by clear * - hnh_le; omega
      obtain ⟨diff, hdiff⟩ : ∃ x, x = (if B0 = 0 then max 3 (ca - 1) else ca + 1) := ⟨_, rfl⟩
      rw [← hdiff] at hBb_le
      rcases p2b_kpos_l2_eq1_end_bound (H0 := H0) (Hb := Hb) (Ha := Ha)
        hlp1 hv_pos hv_bd.1 hb1 (by clear * - hHa0; omega) hca2 hca_le hB0_le'
        (le_of_eq hdiff) with hI | hII | hIII
      · clear * - hI hBsum_eq hBb_le htot_w_sum hhw_split htd_f hf_ub hprefix_lb hnonh_lb hM_lb hv_bd; omega
      · have hM_t : Ba + Sa ≤ (M - 1 - H1 - H2) + S0 + B0 + Hb := by
          clear * - hle_t hHab hnh_le; omega
        have hS0_ca : S0 ≤ H0 * (lp_max + 2) + (if ca = 2 then 0 else 2) := by
          by_cases h2 : ca = 2
          · simp [h2, hca2_S0 h2]
          · simp only [h2, ↓reduceIte]; split_ifs at hS0le <;> (clear * - hS0le; omega)
        have hBb_le' : Bb ≤ Ba + ca + 1 := by
          rw [hdiff] at hBb_le; split_ifs at hBb_le <;> (clear * - hBb_le hca2; omega)
        clear * - hII hBsum_eq hBb_le' hSa_lb hS0_ca hM_t htot_w_sum hhw_split htd_f hprefix_lb hnonh_lb hv_bd hca2
        omega
      · clear * - hIII hf_ub; omega

private lemma p2b_kpos_l2_eq1 {d p q t s rb b₁ M sr c0 k lp_max : ℕ}
    {a b c : Multiset ℕ} {chains rem_int : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (htM : M ≤ t)
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hsrb1 : 2 ≤ sr + b₁) (hk1 : 1 ≤ k) (hc0 : 3 ≤ c0)
    (hnot3A : M + 2 ≤ p + q)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + k + s + 1) (hd_eq : 2 * rb + 1 + b₁ = d)
    (hch_len : chains.length = k) (hch_pw : List.Pairwise (· ≥ ·) chains)
    (hch_pos : ∀ x ∈ chains, 1 ≤ x) (hch_le : ∀ x ∈ chains, x ≤ lp_max)
    (hs_eq : s = sr + chains.sum)
    (hrem_len : rem_int.length = M - 1)
    (hrem_le : ∀ x ∈ rem_int, x ≤ (c0 - 3) + 1)
    (hrem_odd_ge : ∀ x ∈ rem_int, x % 2 = 1 → 2 * lp_max - 1 ≤ x)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = b₁ + 2 * sr + 1 + k)
    (hodd_eq : (c0 - 3) % 2 + (rem_int.filter (fun x => x % 2 == 1)).length = b₁ + 1 + k)
    (hsr_lb : 3 * (lp_max - 1) ≤ sr) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let o0 := (c0 - 3) % 2
  have ho0 : o0 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  let n_h := k + (1 - o0)
  let w0 := (c0 - 3 - o0) / 2
  have hnh_le : chains.length + (1 - o0) + b₁ ≤ M - 1 := by
    have := List.length_filter_le (fun x : ℕ => x % 2 == 1) rem_int
    dsimp only [o0]; clear * - this hrem_len hodd_eq hch_len ho0; omega
  have hm_tot : t + p + q = 2 * M + 1 + (2 * chains.length + chains.sum + 2) + (sr + b₁) := by
    clear * - hdA hd_eq hrb hs_eq hch_len; omega
  have hch_ne : chains ≠ [] := by intro h; rw [h] at hch_len; simp at hch_len; clear * - hch_len hk1; omega
  have hlp1 : 1 ≤ lp_max := by
    rcases List.exists_mem_of_ne_nil _ hch_ne with ⟨x, hx⟩
    exact le_trans (hch_pos x hx) (hch_le x hx)
  rcases p2b_kpos_split_hosts hc0 hb1 hrem_len hrem_le hrem_odd_ge hsum_ec hodd_eq with
    ⟨hosts_raw, nonh_odd, evens, hhosts_len, hnonh_odd_len, hhosts_pw, hrem_split_ms,
     hhosts_odd, hno_odd, hev_ev, hnonh_ge_host, hnw_le_u, htot_w_sum⟩
  let nonh_raw := nonh_odd ++ evens
  let hosts_w := hosts_raw.map (fun u => (u - 1) / 2)
  let nonh_w_raw := nonh_raw.map (fun u => (u + 1) / 2)
  change w0 + hosts_w.sum + nonh_w_raw.sum = sr + b₁ at htot_w_sum
  have hhw_pw : List.Pairwise (· ≥ ·) hosts_w :=
    hhosts_pw.map (fun u => (u - 1) / 2) (fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right h 1))
  have hhw_le : ∀ w ∈ hosts_w, lp_max - 1 ≤ w ∧ w ≤ w0 := fun w hw => by
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hhosts_odd u hu with ⟨ho', hge, hle⟩; dsimp only [w0, o0]; clear * - ho' hge hle; omega
  have hnw_le : ∀ w ∈ nonh_w_raw, w ≤ w0 + 1 := fun w hw => by
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩; exact hnw_le_u u hu
  rcases p2b_kpos_drain_rule1 chains hM3 hp2 hpq hq3 hqt htM hnot3A hb1 hsrb1 ho0 hch_ne
    hch_pw hch_pos hch_le hnh_le hsr_lb hm_tot with
    ⟨ch0, ch1, ch2, r0, B0, B1, B2, H0, H1, H2, S0, S1, S2, c1, c2, hch_ms, hH0, hH1, hH2,
     hS0, hS1, hS2, hB0, hB1, hB2, hR12, hB0le, hc1, hc2, hS0le, hB0_0_b12⟩
  have hHsum : H0 + H1 + H2 = n_h := by
    have hlen_ch : ch0.length + ch1.length + ch2.length = k := by
      have := congrArg Multiset.card hch_ms; simpa [hch_len, add_assoc] using this
    dsimp only [n_h]; clear * - hlen_ch hH0 hH1 hH2 ho0
    fin_cases r0 <;> (by_cases ho : o0 = 0 <;> simp [ho] at hH0 hH1 hH2 ⊢ <;> omega)
  have hS_tot_eq : S0 + S1 + S2 = 2 * k + chains.sum + 2 := by
    have hlen_ch : ch0.length + ch1.length + ch2.length = k := by
      have := congrArg Multiset.card hch_ms; simpa [hch_len, add_assoc] using this
    have hsum_ch : ch0.sum + ch1.sum + ch2.sum = chains.sum := by
      have := congrArg Multiset.sum hch_ms; simpa [add_assoc] using this
    clear * - hlen_ch hsum_ch hS0 hS1 hS2
    fin_cases r0 <;> (simp at hS0 hS1 hS2; omega)
  have hS_tot_lb : 3 * k + 2 ≤ S0 + S1 + S2 := by
    have hge : k ≤ chains.sum := by
      have : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := fun L => by
        induction L with
        | nil => intro _; simp
        | cons u us ih =>
          intro h; simp only [List.length_cons, List.sum_cons]
          have h1 := h u (by simp); have h2 := ih (fun z hz => h z (by simp [hz])); clear * - h1 h2; omega
      have h1 := this chains hch_pos; clear * - h1 hch_len; omega
    clear * - hge hS_tot_eq; omega
  let fixed_h := hosts_w.drop H0
  have hfh_len : fixed_h.length = H1 + H2 := by
    simp only [fixed_h, hosts_w, List.length_drop, List.length_map, hhosts_len]; clear * - hHsum; omega
  have hfh_le : ∀ w ∈ fixed_h, w ≤ w0 := fun w hw => (hhw_le w (List.mem_of_mem_drop hw)).2
  have hhw_split : (hosts_w.take H0).sum + fixed_h.sum = hosts_w.sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hBsum_eq : B0 + B1 + B2 = (sr + b₁) + (M - 1 - H1 - H2) := by
    clear * - hM3 hp2 hpq htM hB0 hB1 hB2 hm_tot hnh_le hHsum hS_tot_eq hch_len; omega
  have hnh_le' : H0 + H1 + H2 + b₁ ≤ M - 1 := by
    dsimp only [n_h] at hHsum; clear * - hHsum hnh_le hch_len; omega
  have hf1_min : (fixed_h.drop H2).sum ≤ B0 + B1 :=
    p2b_kpos_l2_eq1_hend_drop hlp1 hb1 hnh_le' hBsum_eq rfl
      (by clear * - hp2 hpq hqt htM hB0 hB1; omega)
      (by rw [hhosts_len]; exact hHsum.symm) (fun u hu => (hhosts_odd u hu).1)
      hnonh_odd_len hnonh_ge_host hhw_pw hhw_le htot_w_sum hB0le hS0le hc1
  have hf3_min : (fixed_h.drop H1).sum ≤ B0 + B2 :=
    p2b_kpos_l2_eq1_hend_drop hlp1 hb1 hnh_le' (by clear * - hBsum_eq; omega) (add_comm _ _)
      (by clear * - hp2 hpq hqt htM hB0 hB2; omega)
      (by rw [hhosts_len]; exact hHsum.symm) (fun u hu => (hhosts_odd u hu).1)
      hnonh_odd_len hnonh_ge_host hhw_pw hhw_le htot_w_sum hB0le hS0le hc2
  rcases list_2bin_pack_ivt fixed_h (s1 := H1) (s3 := H2) (C1 := B0 + B1) (C3 := B0 + B2)
    (X := w0) hfh_len hfh_le hf1_min hf3_min
    (by clear * - hBsum_eq htot_w_sum hhw_split; omega) with ⟨fh1, fh3, hfh1_l, hfh3_l, hfh_ms, hfh1_s, hfh3_s⟩
  let W_free_raw := hosts_w.take H0 ++ nonh_w_raw
  let W_free := W_free_raw.mergeSort (· ≥ ·)
  have hWf_perm : W_free.Perm W_free_raw := List.mergeSort_perm _ _
  have hWf_pw : List.Pairwise (· ≥ ·) W_free := list_mergeSort_ge_pairwise W_free_raw
  have hWf_len : W_free.length = M - 1 - H1 - H2 := by
    rw [hWf_perm.length_eq]
    have hrem_l : hosts_raw.length + nonh_raw.length = M - 1 := by
      have := congrArg Multiset.card hrem_split_ms; simpa [nonh_raw, hrem_len] using this
    simp only [W_free_raw, hosts_w, nonh_w_raw, List.length_append, List.length_take, List.length_map, hhosts_len]
    clear * - hrem_l hhosts_len hHsum; omega
  have hWf_le : ∀ x ∈ W_free, x ≤ w0 + 1 := fun x hx => by
    rcases List.mem_append.mp (hWf_perm.subset hx) with hh | hn
    · have := (hhw_le x (List.mem_of_mem_take hh)).2; clear * - this; omega
    · exact hnw_le x hn
  have hWf_sum : w0 + fh1.sum + fh3.sum + W_free.sum = sr + b₁ := by
    rw [hWf_perm.sum_eq]
    have hfh_s : fh1.sum + fh3.sum = fixed_h.sum := by
      have := congrArg Multiset.sum hfh_ms; simpa using this
    simp only [W_free_raw, List.sum_append]; clear * - hfh_s hhw_split htot_w_sum; omega
  rcases p2b_kpos_l2_eq1_ivt hM3 hp2 hpq hqt htM hnot3A hb1 hsrb1 ho0 hk1 hHsum hB0 hB1 hB2 hR12
    hS_tot_lb (by clear * - hm_tot hS_tot_eq hch_len; omega) hWf_pw
    (by clear * - hnh_le'; omega) hWf_len hWf_le
    (fun hWall => by
      by_contra hH0_pos
      have hlt : 0 < (hosts_w.take H0).length := by
        simp only [hosts_w, List.length_take, List.length_map, hhosts_len]; clear * - hH0_pos hHsum; omega
      let x := (hosts_w.take H0)[0]'hlt
      have hx_mem : x ∈ W_free :=
        hWf_perm.symm.subset (List.mem_append_left _ (List.getElem_mem hlt))
      have hx_le : x ≤ w0 := (hhw_le x (List.mem_of_mem_take (List.getElem_mem hlt))).2
      have hx_eq : x = w0 + 1 := hWall x hx_mem
      clear * - hx_le hx_eq; omega)
    hWf_sum hfh1_s hfh3_s
    (fun hH0_0 => by
      by_cases hr00 : r0 = 0
      · have hch0_nil : ch0 = [] := List.eq_nil_of_length_eq_zero (by clear * - hH0 hH0_0; omega)
        have ho1 : o0 = 1 := by
          by_contra h; have : o0 = 0 := by clear * - h ho0; omega
          simp [hr00, this] at hH0; clear * - hH0 hH0_0; omega
        have hlen_le_sum : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := fun L => by
          induction L with
          | nil => intro _; simp
          | cons u us ihL =>
            intro h; simp only [List.length_cons, List.sum_cons]
            have h1 := h u (by simp); have h2 := ihL (fun z hz => h z (by simp [hz])); clear * - h1 h2; omega
        have hch1_ge : ch1.length ≤ ch1.sum := hlen_le_sum ch1 (fun x hx => hch_pos x (by
          have : x ∈ (chains : Multiset ℕ) := by
            rw [← hch_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (by simpa using hx))))
          simpa using this))
        have hch2_ge : ch2.length ≤ ch2.sum := hlen_le_sum ch2 (fun x hx => hch_pos x (by
          have : x ∈ (chains : Multiset ℕ) := by
            rw [← hch_ms]; exact Multiset.mem_add.mpr (Or.inr (by simpa using hx))
          simpa using this))
        have hS1_3 : 3 * H1 ≤ S1 := by simp [ho1] at hH1; clear * - hH1 hS1 hch1_ge; omega
        have hS2_3 : 3 * H2 ≤ S2 := by simp [ho1] at hH2; clear * - hH2 hS2 hch2_ge; omega
        refine Or.inr ⟨ho1, by simp [hch0_nil, hr00] at hS0; exact hS0, hS1_3, hS2_3,
          fun hB00 => hB0_0_b12 hH0_0 hB00 ho1 hr00⟩
      · have hch0_nil : ch0 = [] := List.eq_nil_of_length_eq_zero (by clear * - hH0 hH0_0; omega)
        exact Or.inl (by simp [hch0_nil, hr00] at hS0; exact hS0)) with
    ⟨l1, hl1_1, hl1_H1, hlo_q, hl1_H2, hl1_p, hF_ok, hG_ok⟩
  let U1 := p - S1 - l1; let U2 := q - S2 - (M + 1 - l1)
  have hUsum : B0 + U1 + U2 = sr + b₁ := by
    dsimp only [U1, U2]
    clear * - hM3 hp2 hpq htM hB0 hB1 hB2 hm_tot hS_tot_eq hch_len hl1_1 hlo_q hl1_H2 hl1_p; omega
  rcases list_2bin_pack_ivt W_free (s1 := l1 - 1 - H1) (s3 := M - l1 - H2)
    (C1 := B0 + U1 - fh1.sum) (C3 := B0 + U2 - fh3.sum) (X := w0 + 1)
    (by clear * - hWf_len hl1_H1 hl1_H2; omega) hWf_le
    (by dsimp only [U1]; clear * - hF_ok; omega) (by dsimp only [U2]; clear * - hG_ok; omega)
    (by clear * - hWf_sum hUsum hF_ok hG_ok; dsimp only [U1, U2]; omega) with ⟨R1, R3, hR1_l, hR3_l, hR_ms, hR1_s, hR3_s⟩
  exact p2b_kpos_l2_eq1_lift r0 hc0 htM hl1_1 hl1_H1 hl1_H2 ha_eq hdA hb_eq hrb hs_eq hch_len
    hc_eq hsum_ec hch_ms hH0 hH1 hH2 (by rw [hhosts_len]; exact hHsum) hS0 hS1 hS2 hB0
    rfl rfl (by clear * - hl1_p hB1 hp2; omega) (by clear * - hlo_q hB2 hp2 hpq hM3 hl1_1; omega) hUsum
    hnonh_odd_len hno_odd hev_ev
    (fun u hu => (hhosts_odd u hu).1) hrem_split_ms hfh1_l hfh3_l
    (by simpa [fixed_h, hosts_w, List.map_drop] using hfh_ms)
    (by simpa [W_free_raw, hosts_w, nonh_w_raw, nonh_raw, List.map_take] using hWf_perm)
    hR1_l hR3_l hR_ms (by dsimp only [U1] at hR1_s ⊢; clear * - hF_ok hR1_s; omega)
    (by dsimp only [U2] at hR3_s ⊢; clear * - hG_ok hR3_s; omega)

private lemma p2b_kpos_l2_ge2_drain {m1 m2 sr b₁ o0 lp_max : ℕ}
    (chains : List ℕ) (hm12 : m1 ≤ m2) (hm21 : m2 ≤ m1 + 1)
    (hb1 : 1 ≤ b₁) (hsrb1 : 2 ≤ sr + b₁) (_ho0 : o0 ≤ 1) (hch_ne : chains ≠ [])
    (hch_pw : List.Pairwise (· ≥ ·) chains)
    (hch_pos : ∀ x ∈ chains, 1 ≤ x) (hch_le : ∀ x ∈ chains, x ≤ lp_max)
    (hsr_lb : 3 * (lp_max - 1) ≤ sr)
    (hm_sum : m1 + m2 = (2 * chains.length + chains.sum + 2) + (sr + b₁)) :
    ∃ (ch1 ch2 : List ℕ) (r0 : Fin 3) (U1 U2 H1 H2 S1 S2 : ℕ),
      r0 ≠ 0 ∧
      (ch1 : Multiset ℕ) + (ch2 : Multiset ℕ) = (chains : Multiset ℕ) ∧
      H1 = ch1.length + (if o0 = 0 ∧ r0 = 1 then 1 else 0) ∧
      H2 = ch2.length + (if o0 = 0 ∧ r0 = 2 then 1 else 0) ∧
      S1 = 2 * ch1.length + ch1.sum + (if r0 = 1 then 2 else 0) ∧
      S2 = 2 * ch2.length + ch2.sum + (if r0 = 2 then 2 else 0) ∧
      U1 + S1 = m1 ∧ U2 + S2 = m2 ∧
      (2 * lp_max < sr + b₁ →
        H1 ≤ H2 + 1 ∧ H2 ≤ H1 + 1 ∧ U1 ≤ U2 + (lp_max + 2) ∧ U2 ≤ U1 + (lp_max + 2)) := by
  have hlp1 : 1 ≤ lp_max := by
    rcases List.exists_mem_of_ne_nil _ hch_ne with ⟨x, hx⟩
    exact le_trans (hch_pos x hx) (hch_le x hx)
  -- Phase 1: inductively drain `rem` alternating `Face 2, Face 1, ...` while both fit!
  suffices hloop : ∀ (rem : List ℕ) (u1 u2 prev : ℕ) (ch1 ch2 : List ℕ) (dry : Bool),
      List.Pairwise (· ≥ ·) rem → (∀ x ∈ rem, 1 ≤ x ∧ x ≤ lp_max) →
      3 ≤ prev → (∀ x ∈ rem, 2 + x ≤ prev) →
      (let S1 := 2 * ch1.length + ch1.sum; let S2 := 2 * ch2.length + ch2.sum
       u1 + S1 = m1 ∧ u2 + S2 = m2 ∧
       u1 + u2 = (2 * rem.length + rem.sum + 2) + (sr + b₁) ∧
       (dry = false →
         (ch1.length = ch2.length ∧ u2 ≤ u1 + 1 ∧ u1 + prev ≤ u2 + (lp_max + 2)) ∨
         (ch2.length = ch1.length + 1 ∧ u2 + prev ≤ u1 + 1 ∧ u1 ≤ u2 + (lp_max + 2))) ∧
       (dry = true → sr + b₁ ≤ 2 * lp_max)) →
      ∃ (ch1' ch2' : List ℕ) (u1' u2' prev' : ℕ) (dry' : Bool),
        (ch1' : Multiset ℕ) + (ch2' : Multiset ℕ) =
          (ch1 : Multiset ℕ) + (ch2 : Multiset ℕ) + (rem : Multiset ℕ) ∧
        3 ≤ prev' ∧
        (let S1 := 2 * ch1'.length + ch1'.sum; let S2 := 2 * ch2'.length + ch2'.sum
         u1' + S1 = m1 ∧ u2' + S2 = m2 ∧ u1' + u2' = 2 + (sr + b₁) ∧
         (dry' = false →
           (ch1'.length = ch2'.length ∧ u2' ≤ u1' + 1 ∧ u1' + prev' ≤ u2' + (lp_max + 2)) ∨
           (ch2'.length = ch1'.length + 1 ∧ u2' + prev' ≤ u1' + 1 ∧ u1' ≤ u2' + (lp_max + 2))) ∧
         (dry' = true → sr + b₁ ≤ 2 * lp_max)) by
    rcases hloop chains m1 m2 (lp_max + 2) [] [] false hch_pw
      (fun x hx => ⟨hch_pos x hx, hch_le x hx⟩) (by omega) (fun x hx => by have := hch_le x hx; omega)
      ⟨by simp, by simp, hm_sum, fun _ => Or.inl ⟨rfl, by omega, by omega⟩, by simp⟩ with
      ⟨ch1, ch2, u1, u2, prev, dry, hms, hprev3, hu1, hu2, husum, hnd, hd⟩
    -- Phase 2: final `b2_c1` (cost `2`)!
    by_cases hdry : dry = false
    · rcases hnd hdry with ⟨heq, h21, h12⟩ | ⟨heq, h21, h12⟩
      · -- `ch1.length = ch2.length`: prefer Face `2` if `2 ≤ u2`, else Face `1`!
        by_cases h2 : 2 ≤ u2
        · refine ⟨ch1, ch2, 2, u1, u2 - 2, ch1.length, ch2.length + (if o0 = 0 then 1 else 0),
            2 * ch1.length + ch1.sum, 2 * ch2.length + ch2.sum + 2, by decide,
            by simpa using hms, by simp, by simp, by simp, by simp, hu1, by omega,
            fun _ => by split_ifs <;> omega⟩
        · refine ⟨ch1, ch2, 1, u1 - 2, u2, ch1.length + (if o0 = 0 then 1 else 0), ch2.length,
            2 * ch1.length + ch1.sum + 2, 2 * ch2.length + ch2.sum, by decide,
            by simpa using hms, by simp, by simp, by simp, by simp, by omega, hu2,
            fun _ => by split_ifs <;> omega⟩
      · -- `ch2.length = ch1.length + 1`: `u2 + 3 ≤ u1 + 1`, so `2 ≤ u1` unconditionally!
        refine ⟨ch1, ch2, 1, u1 - 2, u2, ch1.length + (if o0 = 0 then 1 else 0), ch2.length,
          2 * ch1.length + ch1.sum + 2, 2 * ch2.length + ch2.sum, by decide,
          by simpa using hms, by simp, by simp, by simp, by simp, by omega, hu2,
          fun _ => by split_ifs <;> omega⟩
    · have hsr_le := hd (by cases dry; { exact absurd rfl hdry }; { rfl })
      by_cases h2 : 2 ≤ u2
      · refine ⟨ch1, ch2, 2, u1, u2 - 2, ch1.length, ch2.length + (if o0 = 0 then 1 else 0),
          2 * ch1.length + ch1.sum, 2 * ch2.length + ch2.sum + 2, by decide,
          by simpa using hms, by simp, by simp, by simp, by simp, hu1, by omega, fun h => by omega⟩
      · refine ⟨ch1, ch2, 1, u1 - 2, u2, ch1.length + (if o0 = 0 then 1 else 0), ch2.length,
          2 * ch1.length + ch1.sum + 2, 2 * ch2.length + ch2.sum, by decide,
          by simpa using hms, by simp, by simp, by simp, by simp, by omega, hu2, fun h => by omega⟩
  intro rem
  induction rem with
  | nil =>
    intro u1 u2 prev ch1 ch2 dry _ _ hprev3 _ hinv
    exact ⟨ch1, ch2, u1, u2, prev, dry, by simp, hprev3, hinv⟩
  | cons lp rest ih =>
    intro u1 u2 prev ch1 ch2 dry hpw hbd hprev3 hrem_le ⟨hu1, hu2, husum, hnd, hd⟩
    have hlp_bd := hbd lp (by simp)
    have hpw_r := (List.pairwise_cons.mp hpw).2
    have hbd_r : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ lp_max := fun x hx => hbd x (by simp [hx])
    let cost := 2 + lp
    have hcost_ge3 : 3 ≤ cost := by dsimp only [cost]; omega
    have hcost_le_prev : cost ≤ prev := hrem_le lp (by simp)
    have hrest_le_cost : ∀ x ∈ rest, 2 + x ≤ cost := fun x hx => by
      have := (List.pairwise_cons.mp hpw).1 x hx; dsimp only [cost]; omega
    have hsr_lp : 3 * (lp - 1) ≤ sr := le_trans (Nat.mul_le_mul_left 3 (by omega)) hsr_lb
    have hmax_ok : cost ≤ u1 ∨ cost ≤ u2 := by
      simp only [List.length_cons, List.sum_cons] at husum
      clear * - husum hsr_lp hsrb1 hb1 hlp_bd; dsimp only [cost]; omega
    by_cases hdry : dry = false
    · rcases hnd hdry with ⟨heq, h21, h12⟩ | ⟨heq, h21, h12⟩
      · by_cases h2 : cost ≤ u2
        · rcases ih u1 (u2 - cost) cost ch1 (lp :: ch2) false hpw_r hbd_r hcost_ge3 hrest_le_cost
            ⟨hu1, by simp [cost]; omega,
             by simp only [List.length_cons, List.sum_cons] at husum; dsimp only [cost]; omega,
             fun _ => Or.inr ⟨by simp [heq], by clear * - h21 h2; omega, by clear * - h12 hcost_le_prev h2; omega⟩,
             by simp⟩ with ⟨ch1', ch2', u1', u2', p', d', hms', hp', hinv'⟩
          refine ⟨ch1', ch2', u1', u2', p', d', ?_, hp', hinv'⟩
          rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
        · have h1 : cost ≤ u1 := by rcases hmax_ok with h | h <;> omega
          have hsr_le : sr + b₁ ≤ 2 * lp_max := by
            simp only [List.length_cons, List.sum_cons] at husum
            clear * - husum h12 hcost_le_prev h2 hlp_bd; dsimp only [cost] at *; omega
          rcases ih (u1 - cost) u2 cost (lp :: ch1) ch2 true hpw_r hbd_r hcost_ge3 hrest_le_cost
            ⟨by simp [cost]; omega, hu2,
             by simp only [List.length_cons, List.sum_cons] at husum; dsimp only [cost]; omega,
             by simp, fun _ => hsr_le⟩ with ⟨ch1', ch2', u1', u2', p', d', hms', hp', hinv'⟩
          refine ⟨ch1', ch2', u1', u2', p', d', ?_, hp', hinv'⟩
          rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
      · by_cases h1 : cost ≤ u1
        · rcases ih (u1 - cost) u2 cost (lp :: ch1) ch2 false hpw_r hbd_r hcost_ge3 hrest_le_cost
            ⟨by simp [cost]; omega, hu2,
             by simp only [List.length_cons, List.sum_cons] at husum; dsimp only [cost]; omega,
             fun _ => Or.inl ⟨by simp [heq], by clear * - h21 hcost_le_prev h1; omega, by clear * - h12 h1; omega⟩,
             by simp⟩ with ⟨ch1', ch2', u1', u2', p', d', hms', hp', hinv'⟩
          refine ⟨ch1', ch2', u1', u2', p', d', ?_, hp', hinv'⟩
          rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
        · have h2 : cost ≤ u2 := by rcases hmax_ok with h | h <;> omega
          have hsr_le : sr + b₁ ≤ 2 * lp_max := by
            simp only [List.length_cons, List.sum_cons] at husum
            clear * - husum h21 hcost_le_prev h1; dsimp only [cost] at *; omega
          rcases ih u1 (u2 - cost) cost ch1 (lp :: ch2) true hpw_r hbd_r hcost_ge3 hrest_le_cost
            ⟨hu1, by simp [cost]; omega,
             by simp only [List.length_cons, List.sum_cons] at husum; dsimp only [cost]; omega,
             by simp, fun _ => hsr_le⟩ with ⟨ch1', ch2', u1', u2', p', d', hms', hp', hinv'⟩
          refine ⟨ch1', ch2', u1', u2', p', d', ?_, hp', hinv'⟩
          rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    · have hsr_le := hd (by cases dry; { exact absurd rfl hdry }; { rfl })
      by_cases h2 : cost ≤ u2
      · rcases ih u1 (u2 - cost) cost ch1 (lp :: ch2) true hpw_r hbd_r hcost_ge3 hrest_le_cost
          ⟨hu1, by simp [cost]; omega,
           by simp only [List.length_cons, List.sum_cons] at husum; dsimp only [cost]; omega,
           by simp, fun _ => hsr_le⟩ with ⟨ch1', ch2', u1', u2', p', d', hms', hp', hinv'⟩
        refine ⟨ch1', ch2', u1', u2', p', d', ?_, hp', hinv'⟩
        rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
      · have h1 : cost ≤ u1 := by rcases hmax_ok with h | h <;> omega
        rcases ih (u1 - cost) u2 cost (lp :: ch1) ch2 true hpw_r hbd_r hcost_ge3 hrest_le_cost
          ⟨by simp [cost]; omega, hu2,
           by simp only [List.length_cons, List.sum_cons] at husum; dsimp only [cost]; omega,
           by simp, fun _ => hsr_le⟩ with ⟨ch1', ch2', u1', u2', p', d', hms', hp', hinv'⟩
        refine ⟨ch1', ch2', u1', u2', p', d', ?_, hp', hinv'⟩
        rw [hms']; simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]

private lemma p2b_kpos_l2_ge2_le_s2 {d p q t s rb b₁ M sr c0 k l1 l2 l3 U1 U2 H1 H2 S1 S2 : ℕ}
    {a b c : Multiset ℕ} {chains rem_int ch1 ch2 hosts_raw nonh_odd evens : List ℕ}
    (r0 : Fin 3) (hr0_ne0 : r0 ≠ 0) (hc0 : 3 ≤ c0)
    (hl1 : 1 ≤ l1) (hl2 : 2 ≤ l2) (hl3 : 1 ≤ l3) (hMeq : M = l1 + l2 + l3 - 2)
    (hF0 : l1 + l3 - 1 = t) (hF1 : l1 + l2 - 1 + S1 + U1 = p) (hF2 : l2 + l3 - 1 + S2 + U2 = q)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + k + s + 1) (hs_eq : s = sr + chains.sum) (hch_len : chains.length = k)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = b₁ + 2 * sr + 1 + k)
    (hch_ms : (ch1 : Multiset ℕ) + (ch2 : Multiset ℕ) = (chains : Multiset ℕ))
    (hH1 : H1 = ch1.length + (if (c0 - 3) % 2 = 0 ∧ r0 = 1 then 1 else 0))
    (hH2 : H2 = ch2.length + (if (c0 - 3) % 2 = 0 ∧ r0 = 2 then 1 else 0))
    (hS1 : S1 = 2 * ch1.length + ch1.sum + (if r0 = 1 then 2 else 0))
    (hS2 : S2 = 2 * ch2.length + ch2.sum + (if r0 = 2 then 2 else 0))
    (hUsum : U1 + U2 = sr + b₁)
    (hU1_s1 : U1 + (l2 - 1) ≤ (l1 - 1) + 1) (_hU1_s3 : U1 + (l2 - 1) ≤ l3 - 1)
    (_hU2_s1 : U2 + (l2 - 1) ≤ l1 - 1) (hU2_s3 : U2 + (l2 - 1) ≤ (l3 - 1) + 1)
    (hhosts_len : hosts_raw.length = H1 + H2) (hnh_s2 : H1 + H2 ≤ l2 - 1)
    (hno_len : nonh_odd.length = b₁) (hno_odd : ∀ u ∈ nonh_odd, u % 2 = 1)
    (hev_ev : ∀ u ∈ evens, u % 2 = 0) (hhosts_odd : ∀ u ∈ hosts_raw, u % 2 = 1)
    (hrem_len : rem_int.length = M - 1)
    (hrem_split : (hosts_raw : Multiset ℕ) + ((nonh_odd ++ evens : List ℕ) : Multiset ℕ) =
      (rem_int : Multiset ℕ))
    (hnw_le : ∀ u ∈ nonh_odd ++ evens, (u + 1) / 2 ≤ (c0 - 3 - (c0 - 3) % 2) / 2 + 1)
    (htot_w : (c0 - 3 - (c0 - 3) % 2) / 2 + (hosts_raw.map (fun u => (u - 1) / 2)).sum +
      ((nonh_odd ++ evens).map (fun u => (u + 1) / 2)).sum = sr + b₁) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let w0 := (c0 - 3 - (c0 - 3) % 2) / 2
  let nonh_raw := nonh_odd ++ evens
  let nonh_w_raw := nonh_raw.map (fun u => (u + 1) / 2)
  let nonh_w := nonh_w_raw.mergeSort (· ≥ ·)
  let wf : ℕ × Fin 5 → ℕ := fun q => if q.2 = 4 then (q.1 + 1) / 2 else (q.1 - 1) / 2
  let tag_hosts : List ℕ → ℕ → Fin 5 → List (ℕ × Fin 5) := fun L m t =>
    (L.take m).map (·, t) ++ (L.drop m).map (·, 3)
  let H_all_t : List (ℕ × Fin 5) :=
    tag_hosts (hosts_raw.take H1) ch1.length 1 ++ tag_hosts (hosts_raw.drop H1) ch2.length 2
  have hnw_perm : nonh_w.Perm nonh_w_raw := List.mergeSort_perm _ _
  have hnw_pw : List.Pairwise (· ≥ ·) nonh_w := list_mergeSort_ge_pairwise nonh_w_raw
  have hrem_l : hosts_raw.length + nonh_raw.length = M - 1 := by
    have := congrArg Multiset.card hrem_split; simpa [nonh_raw, hrem_len] using this
  have hnw_len : nonh_w.length = (l1 - 1) + ((l2 - 1) - (H1 + H2)) + (l3 - 1) := by
    rw [hnw_perm.length_eq]; simp [nonh_w_raw]; clear * - hl1 hl2 hl3 hMeq hhosts_len hnh_s2 hrem_l; omega
  have hnw_sum_eq : nonh_w.sum = nonh_w_raw.sum := hnw_perm.sum_eq
  have hsum_eq : w0 + (hosts_raw.map (fun u => (u - 1) / 2)).sum + nonh_w.sum = U1 + U2 := by
    rw [hnw_sum_eq]; dsimp only [w0, nonh_w_raw, nonh_raw]; clear * - htot_w hUsum; omega
  rcases s3_pack3_greedy nonh_w (s1 := l1 - 1) (s2 := (l2 - 1) - (H1 + H2)) (s3 := l3 - 1)
    (C1 := U1) (C2 := U1 + U2 - (hosts_raw.map (fun u => (u - 1) / 2)).sum) (C3 := U2) (X := w0 + 1)
    hnw_pw hnw_len (fun x hx => by
      rcases List.mem_map.mp (hnw_perm.subset hx) with ⟨u, hu, rfl⟩; exact hnw_le u hu)
    (by clear * - hsum_eq; omega) (by clear * - hsum_eq; omega) (by clear * - hsum_eq; omega)
    (Or.inr (by clear * - hsum_eq hU2_s3 hl2; omega))
    (Or.inr (by clear * - hsum_eq; omega))
    (Or.inr (by clear * - hsum_eq hU1_s1 hl2; omega)) with
    ⟨N1, N2, N3, hN1_l, hN2_l, hN3_l, hN_ms, hN1_s, hN2_s, hN3_s⟩
  have hN_lift_ms : (N1 : Multiset ℕ) + (N2 : Multiset ℕ) + (N3 : Multiset ℕ) =
      ((nonh_raw.map (·, (4 : Fin 5))).map wf : Multiset ℕ) := by
    have hm : (nonh_raw.map (·, (4 : Fin 5))).map wf = nonh_w_raw := by
      rw [List.map_map]; apply List.map_congr_left; intro x _; simp [wf]
    rw [hm]; exact hN_ms.trans (Multiset.coe_eq_coe.mpr hnw_perm)
  rcases list_lift_partition3_map wf (nonh_raw.map (·, (4 : Fin 5))) hN_lift_ms with
    ⟨Q1, Q2, Q3, hQ1_m, hQ2_m, hQ3_m, hQ_ms⟩
  have hHt_wf : (H_all_t.map wf).sum = (hosts_raw.map (fun u => (u - 1) / 2)).sum := by
    have h1 : ∀ (L : List ℕ) (m : ℕ) (t : Fin 5), t ≠ 4 →
        (tag_hosts L m t).map wf = L.map (fun u => (u - 1) / 2) := fun L m t ht4 => by
      simp only [tag_hosts, List.map_append, List.map_map]
      have ha : List.map (wf ∘ fun x => (x, t)) (L.take m) = (L.take m).map (fun u => (u - 1) / 2) := by
        apply List.map_congr_left; intro x _; simp [wf, ht4]
      have hb : List.map (wf ∘ fun x => (x, (3 : Fin 5))) (L.drop m) = (L.drop m).map (fun u => (u - 1) / 2) := by
        apply List.map_congr_left; intro x _; simp [wf]
      rw [ha, hb, ← List.map_append, List.take_append_drop]
    dsimp only [H_all_t]
    rw [List.map_append, h1 _ _ 1 (by decide), h1 _ _ 2 (by decide),
      ← List.map_append, List.take_append_drop]
  have hQ_mem4 : ∀ q ∈ Q1 ++ Q2 ++ Q3, q.2 = 4 := fun q hq => by
    have : q ∈ (nonh_raw.map (·, (4 : Fin 5)) : Multiset (ℕ × Fin 5)) := by
      rw [← hQ_ms]; simpa [add_assoc] using hq
    rcases List.mem_map.mp (Multiset.mem_coe.mp this) with ⟨_, _, rfl⟩; rfl
  have hP_tot : ((Q1 ++ (H_all_t ++ Q2) ++ Q3 : List (ℕ × Fin 5)) : Multiset (ℕ × Fin 5)) =
      (H_all_t : Multiset (ℕ × Fin 5)) + (nonh_raw.map (·, (4 : Fin 5)) : Multiset (ℕ × Fin 5)) := by
    simp only [← Multiset.coe_add]
    calc (Q1 : Multiset (ℕ × Fin 5)) + ((H_all_t : Multiset (ℕ × Fin 5)) + (Q2 : Multiset (ℕ × Fin 5))) +
            (Q3 : Multiset (ℕ × Fin 5))
        = (H_all_t : Multiset (ℕ × Fin 5)) +
            ((Q1 : Multiset (ℕ × Fin 5)) + (Q2 : Multiset (ℕ × Fin 5)) + (Q3 : Multiset (ℕ × Fin 5))) := by abel
      _ = (H_all_t : Multiset (ℕ × Fin 5)) +
            (nonh_raw.map (·, (4 : Fin 5)) : Multiset (ℕ × Fin 5)) := by rw [hQ_ms]
  have hP_flt : ∀ (pr : ℕ × Fin 5 → Bool),
      ((Q1 ++ (H_all_t ++ Q2) ++ Q3).filter pr).length =
      (H_all_t.filter pr).length + ((nonh_raw.map (·, (4 : Fin 5))).filter pr).length := fun pr => by
    have h1 := congrArg (fun m : Multiset (ℕ × Fin 5) => (m.filter (fun x => pr x = true)).card) hP_tot
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_coe, Multiset.coe_card,
      Bool.decide_eq_true] at h1
    exact h1
  have htag_flt : ∀ (L : List ℕ) (m : ℕ) (t k' : Fin 5), m ≤ L.length → t ≠ 3 →
      ((tag_hosts L m t).filter (fun q => q.2 == k')).length =
      (if t = k' then m else 0) + (if (3 : Fin 5) = k' then L.length - m else 0) := fun L m t k' hm _ => by
    simp only [tag_hosts, List.filter_append, List.length_append, List.filter_map, List.length_map,
      Function.comp_def]
    by_cases h1 : t = k' <;> by_cases h2 : (3 : Fin 5) = k' <;>
      simp [h1, h2, hm]
  have hnonh_ne4 : ∀ (k' : Fin 5), k' ≠ 4 →
      ((nonh_raw.map (·, (4 : Fin 5))).filter (fun q => q.2 == k')).length = 0 := fun k' hk' => by
    simp [List.filter_map, Function.comp_def, beq_eq_false_iff_ne.mpr hk'.symm]
  have hnonh_cnt_b1 : ((nonh_raw.map (·, (4 : Fin 5))).filter
      (fun q => q.2 == 4 && q.1 % 2 == 1)).length = b₁ := by
    simp only [List.filter_map, List.length_map]
    have h1 : nonh_raw.filter ((fun q : ℕ × Fin 5 => q.2 == 4 && q.1 % 2 == 1) ∘ fun x => (x, 4)) =
        nonh_odd.filter (fun u => u % 2 == 1) ++ evens.filter (fun u => u % 2 == 1) := by
      simp [nonh_raw, List.filter_append, Function.comp_def]
    have ho' : nonh_odd.filter (fun u => u % 2 == 1) = nonh_odd :=
      List.filter_eq_self.mpr (fun u hu => by simp [hno_odd u hu])
    have he' : evens.filter (fun u => u % 2 == 1) = [] :=
      List.filter_eq_nil_iff.mpr (fun u hu => by have := hev_ev u hu; simp; omega)
    rw [h1, ho', he', List.append_nil, hno_len]
  refine p2b_3B_kpos_build (ch0 := []) (ch1 := ch1) (ch2 := ch2) (rem_int := rem_int) (sr := sr)
    hl1 (by clear * - hl2; omega) hl3 hMeq hc0 ha_eq hdA hb_eq
    (by have := congrArg Multiset.card hch_ms; simp [hch_len] at this; simp only [List.length_nil, zero_add]; clear * - hrb this; omega)
    (by have := congrArg Multiset.sum hch_ms; simp at this; simp only [List.sum_nil, zero_add]; clear * - hs_eq this; omega)
    (by have hm := congrArg (Multiset.map (fun lp => 1 + 2 * lp)) hch_ms
        simp only [Multiset.map_add, Multiset.map_coe] at hm
        simp only [List.map_nil, Multiset.coe_nil, zero_add, hm]
        exact hc_eq)
    r0 0 U1 U2 (by clear * - hUsum; omega) (by simp [hr0_ne0, hF0])
    (by clear * - hF1 hS1; omega) (by clear * - hF2 hS2; omega)
    Q1 (H_all_t ++ Q2) Q3
    (by have := congrArg List.length hQ1_m; simpa [hN1_l] using this)
    (by have := congrArg List.length hQ2_m; simp [H_all_t, tag_hosts, hhosts_len] at this ⊢; clear * - this hH1 hH2 hN2_l hnh_s2; omega)
    (by have := congrArg List.length hQ3_m; simpa [hN3_l] using this)
    (fun q hq => by have := hQ_mem4 q (by simp [hq]); simp [this])
    (fun q hq => by
      rcases List.mem_append.mp hq with hh | hq2
      · simp only [H_all_t, tag_hosts, List.mem_append, List.mem_map] at hh
        rcases hh with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;>
          exact ⟨by simp, fun _ => hr0_ne0⟩
      · have := hQ_mem4 q (by simp [hq2]); simp [this])
    (fun q hq => by have := hQ_mem4 q (by simp [hq]); simp [this])
    (fun q hq hne4 => by
      have hqm : q ∈ (H_all_t : Multiset (ℕ × Fin 5)) + (nonh_raw.map (·, (4 : Fin 5)) : Multiset (ℕ × Fin 5)) := by
        rw [← hP_tot]; simpa using hq
      rcases Multiset.mem_add.mp hqm with hh | hn
      · simp only [H_all_t, tag_hosts, Multiset.mem_coe, List.mem_append, List.mem_map] at hh
        rcases hh with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact hhosts_odd u (List.mem_of_mem_take (List.mem_of_mem_take hu))
        · exact hhosts_odd u (List.mem_of_mem_take (List.mem_of_mem_drop hu))
        · exact hhosts_odd u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
        · exact hhosts_odd u (List.mem_of_mem_drop (List.mem_of_mem_drop hu))
      · rcases List.mem_map.mp (Multiset.mem_coe.mp hn) with ⟨_, _, rfl⟩; exact absurd rfl hne4)
    ?_ ?_ ?_ ?_ ?_ ?_
    (by have := congrArg Multiset.card hch_ms; simp [hch_len] at this; simp only [List.length_nil, zero_add]; clear * - hsum_ec this; omega)
    (by change (Q1.map wf).sum ≤ 0 + U1; rw [hQ1_m]; clear * - hN1_s; omega)
    (by change ((H_all_t ++ Q2).map wf).sum ≤ U1 + U2; rw [List.map_append, List.sum_append, hHt_wf, hQ2_m]; clear * - hN2_s hsum_eq; omega)
    (by change (Q3.map wf).sum ≤ U2 + 0; rw [hQ3_m]; clear * - hN3_s; omega)
  · have hm := congrArg (Multiset.map Prod.fst) hP_tot
    rw [← Multiset.map_coe, hm, ← hrem_split]
    simp only [Multiset.map_add, Multiset.map_coe, H_all_t, tag_hosts, List.map_append, List.map_map]
    have h1 : (List.map (Prod.fst ∘ fun x => (x, (1 : Fin 5))) ((hosts_raw.take H1).take ch1.length) ++
        List.map (Prod.fst ∘ fun x => (x, (3 : Fin 5))) ((hosts_raw.take H1).drop ch1.length)) ++
        (List.map (Prod.fst ∘ fun x => (x, (2 : Fin 5))) ((hosts_raw.drop H1).take ch2.length) ++
        List.map (Prod.fst ∘ fun x => (x, (3 : Fin 5))) ((hosts_raw.drop H1).drop ch2.length)) =
        hosts_raw := by
      have hid : ∀ (t : Fin 5), (Prod.fst ∘ fun x : ℕ => (x, t)) = id := fun _ => rfl
      rw [hid 1, hid 2, hid 3, List.map_id, List.map_id, List.map_id, List.map_id,
        List.take_append_drop, List.take_append_drop, List.take_append_drop]
    have h2 : List.map (Prod.fst ∘ fun x => (x, (4 : Fin 5))) nonh_raw = nonh_raw := by
      rw [show (Prod.fst ∘ fun x : ℕ => (x, (4 : Fin 5))) = id from rfl, List.map_id]
    rw [h1, h2]
  · have ht1 : (hosts_raw.take H1).length = H1 := by simp [hhosts_len]
    have ht2 : (hosts_raw.drop H1).length = H2 := by simp [hhosts_len]
    rw [hP_flt, show H_all_t = _ from rfl, List.filter_append, List.length_append,
      htag_flt _ ch1.length 1 0 (by rw [ht1]; clear * - hH1; omega) (by decide),
      htag_flt _ ch2.length 2 0 (by rw [ht2]; clear * - hH2; omega) (by decide),
      hnonh_ne4 0 (by decide)]
    simp
  · have ht1 : (hosts_raw.take H1).length = H1 := by simp [hhosts_len]
    have ht2 : (hosts_raw.drop H1).length = H2 := by simp [hhosts_len]
    rw [hP_flt, show H_all_t = _ from rfl, List.filter_append, List.length_append,
      htag_flt _ ch1.length 1 1 (by rw [ht1]; clear * - hH1; omega) (by decide),
      htag_flt _ ch2.length 2 1 (by rw [ht2]; clear * - hH2; omega) (by decide),
      hnonh_ne4 1 (by decide)]
    simp
  · have ht1 : (hosts_raw.take H1).length = H1 := by simp [hhosts_len]
    have ht2 : (hosts_raw.drop H1).length = H2 := by simp [hhosts_len]
    rw [hP_flt, show H_all_t = _ from rfl, List.filter_append, List.length_append,
      htag_flt _ ch1.length 1 2 (by rw [ht1]; clear * - hH1; omega) (by decide),
      htag_flt _ ch2.length 2 2 (by rw [ht2]; clear * - hH2; omega) (by decide),
      hnonh_ne4 2 (by decide)]
    simp
  · have ht1 : (hosts_raw.take H1).length = H1 := by simp [hhosts_len]
    have ht2 : (hosts_raw.drop H1).length = H2 := by simp [hhosts_len]
    rw [hP_flt, show H_all_t = _ from rfl, List.filter_append, List.length_append,
      htag_flt _ ch1.length 1 3 (by rw [ht1]; clear * - hH1; omega) (by decide),
      htag_flt _ ch2.length 2 3 (by rw [ht2]; clear * - hH2; omega) (by decide),
      hnonh_ne4 3 (by decide), ht1, ht2]
    simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    clear * - hr0_ne0 hH1 hH2
    fin_cases r0
    · exact absurd rfl hr0_ne0
    · by_cases ho : (c0 - 3) % 2 = 0 <;> simp [ho] at hH1 hH2 ⊢ <;> omega
    · by_cases ho : (c0 - 3) % 2 = 0 <;> simp [ho] at hH1 hH2 ⊢ <;> omega
  · have htag_ne4 : ∀ (L : List ℕ) (m : ℕ) (t : Fin 5), t ≠ 4 →
        ((tag_hosts L m t).filter (fun q => q.2 == 4 && q.1 % 2 == 1)).length = 0 := fun L m t ht4 => by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      simp only [tag_hosts, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp [ht4]
      · simp
    rw [hP_flt, hnonh_cnt_b1, show H_all_t = _ from rfl, List.filter_append, List.length_append,
      htag_ne4 _ ch1.length 1 (by decide), htag_ne4 _ ch2.length 2 (by decide)]
    simp

private lemma p2b_kpos_l2_ge2_gt_s2_lift {d p q t s rb b₁ M sr c0 k l1 l2 l3 U1 U2 H1 H2 S1 S2 : ℕ}
    {a b c : Multiset ℕ}
    {chains rem_int ch1 ch2 hosts_raw nonh_odd evens fh1 fh3 R1 R3 W_rem : List ℕ}
    (r0 : Fin 3) (hr0_ne0 : r0 ≠ 0) (hc0 : 3 ≤ c0)
    (hl1 : 1 ≤ l1) (hl2 : 2 ≤ l2) (hl3 : 1 ≤ l3) (hMeq : M = l1 + l2 + l3 - 2)
    (hF0 : l1 + l3 - 1 = t) (hF1 : l1 + l2 - 1 + S1 + U1 = p) (hF2 : l2 + l3 - 1 + S2 + U2 = q)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + k + s + 1) (hs_eq : s = sr + chains.sum) (hch_len : chains.length = k)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = b₁ + 2 * sr + 1 + k)
    (hch_ms : (ch1 : Multiset ℕ) + (ch2 : Multiset ℕ) = (chains : Multiset ℕ))
    (hH1 : H1 = ch1.length + (if (c0 - 3) % 2 = 0 ∧ r0 = 1 then 1 else 0))
    (hH2 : H2 = ch2.length + (if (c0 - 3) % 2 = 0 ∧ r0 = 2 then 1 else 0))
    (hS1 : S1 = 2 * ch1.length + ch1.sum + (if r0 = 1 then 2 else 0))
    (hS2 : S2 = 2 * ch2.length + ch2.sum + (if r0 = 2 then 2 else 0))
    (hUsum : U1 + U2 = sr + b₁)
    (hhosts_len : hosts_raw.length = H1 + H2) (hnh_gt : l2 - 1 < H1 + H2)
    (hno_len : nonh_odd.length = b₁) (hno_odd : ∀ u ∈ nonh_odd, u % 2 = 1)
    (hev_ev : ∀ u ∈ evens, u % 2 = 0) (hhosts_odd : ∀ u ∈ hosts_raw, u % 2 = 1)
    (hrem_split : (hosts_raw : Multiset ℕ) + ((nonh_odd ++ evens : List ℕ) : Multiset ℕ) =
      (rem_int : Multiset ℕ))
    (hhosts_w_le : (hosts_raw.map (fun u => (u - 1) / 2)).sum ≤ U1 + U2)
    (hfh1_l : fh1.length = H1 - (l2 - 1)) (hfh3_l : fh3.length = H2 - (l2 - 1))
    (hfh_ms : (fh1 : Multiset ℕ) + (fh3 : Multiset ℕ) =
      (((hosts_raw.drop (l2 - 1)).drop
        (H1 + H2 - (l2 - 1) - ((H1 - (l2 - 1)) + (H2 - (l2 - 1))))).map
        (fun u => (u - 1) / 2) : Multiset ℕ))
    (hWr_perm : W_rem.Perm
      (((hosts_raw.drop (l2 - 1)).take
        (H1 + H2 - (l2 - 1) - ((H1 - (l2 - 1)) + (H2 - (l2 - 1))))).map (fun u => (u - 1) / 2) ++
       (nonh_odd ++ evens).map (fun u => (u + 1) / 2)))
    (hR1_l : R1.length = (l1 - 1) - (H1 - (l2 - 1)))
    (hR3_l : R3.length = (l3 - 1) - (H2 - (l2 - 1)))
    (hp1_le : H1 - (l2 - 1) ≤ l1 - 1) (hp3_le : H2 - (l2 - 1) ≤ l3 - 1)
    (hR_ms : (R1 : Multiset ℕ) + (R3 : Multiset ℕ) = (W_rem : Multiset ℕ))
    (hR1_s : fh1.sum + R1.sum ≤ U1) (hR3_s : fh3.sum + R3.sum ≤ U2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let s1 := l1 - 1; let s2 := l2 - 1; let s3 := l3 - 1
  let p1_min := H1 - s2; let p3_min := H2 - s2
  let n_free_h := H1 + H2 - s2 - (p1_min + p3_min)
  let nonh_raw := nonh_odd ++ evens
  let wf : ℕ × Fin 5 → ℕ := fun q => if q.2 = 4 then (q.1 + 1) / 2 else (q.1 - 1) / 2
  let tag_hosts : List ℕ → ℕ → Fin 5 → List (ℕ × Fin 5) := fun L m t =>
    (L.take m).map (·, t) ++ (L.drop m).map (·, 3)
  let fixed_raw := (hosts_raw.drop s2).drop n_free_h
  rcases list_lift_partition2_map (fun u => (u - 1) / 2) fh1 fixed_raw hfh_ms with
    ⟨Fh1_raw, Fh3_raw, hFh1_m, hFh3_m, hFh_ms⟩
  have hFh1_len : Fh1_raw.length = p1_min := by have := congrArg List.length hFh1_m; simpa [hfh1_l] using this
  have hFh3_len : Fh3_raw.length = p3_min := by have := congrArg List.length hFh3_m; simpa [hfh3_l] using this
  let free_raw : List (ℕ × Bool) :=
    ((hosts_raw.drop s2).take n_free_h).map (·, true) ++ nonh_raw.map (·, false)
  let wfb : ℕ × Bool → ℕ := fun q => if q.2 then (q.1 - 1) / 2 else (q.1 + 1) / 2
  have hfr_wfb : free_raw.map wfb =
      ((hosts_raw.drop s2).take n_free_h).map (fun u => (u - 1) / 2) ++
      nonh_raw.map (fun u => (u + 1) / 2) := by
    simp only [free_raw, List.map_append, List.map_map]; rfl
  rcases list_lift_partition2_map wfb R1 free_raw (by rw [hfr_wfb]; exact hR_ms.trans (Multiset.coe_eq_coe.mpr hWr_perm)) with
    ⟨Fr1_b, Fr3_b, hFr1_m, hFr3_m, hFr_ms⟩
  let Fr1_h := (Fr1_b.filter (·.2)).map Prod.fst
  let Fr1_n := (Fr1_b.filter (fun q => !q.2)).map Prod.fst
  let Fr3_h := (Fr3_b.filter (·.2)).map Prod.fst
  let Fr3_n := (Fr3_b.filter (fun q => !q.2)).map Prod.fst
  have hFr_h_ms : (Fr1_h : Multiset ℕ) + (Fr3_h : Multiset ℕ) =
      ((hosts_raw.drop s2).take n_free_h : Multiset ℕ) := by
    have hm := congrArg (fun m : Multiset (ℕ × Bool) => (m.filter (fun q => q.2 = true)).map Prod.fst) hFr_ms
    simp only [Multiset.filter_add, Multiset.map_add, Multiset.filter_coe, Multiset.map_coe,
      Bool.decide_eq_true] at hm
    have h1 : (free_raw.filter (·.2)).map Prod.fst = (hosts_raw.drop s2).take n_free_h := by
      dsimp only [free_raw]
      rw [List.filter_append, List.filter_map, List.filter_map]
      have ha : ((hosts_raw.drop s2).take n_free_h).filter ((·.2) ∘ fun x => (x, true)) =
          (hosts_raw.drop s2).take n_free_h := List.filter_eq_self.mpr (fun _ _ => rfl)
      have hb : nonh_raw.filter ((·.2) ∘ fun x => (x, false)) = [] :=
        List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
      rw [ha, hb, List.map_nil, List.append_nil, List.map_map]; exact List.map_id _
    simpa [Fr1_h, Fr3_h, h1] using hm
  have hFr_n_ms : (Fr1_n : Multiset ℕ) + (Fr3_n : Multiset ℕ) = (nonh_raw : Multiset ℕ) := by
    have hm := congrArg (fun m : Multiset (ℕ × Bool) => (m.filter (fun q => (!q.2) = true)).map Prod.fst) hFr_ms
    simp only [Multiset.filter_add, Multiset.map_add, Multiset.filter_coe, Multiset.map_coe,
      Bool.decide_eq_true] at hm
    have h1 : (free_raw.filter (fun q => !q.2)).map Prod.fst = nonh_raw := by
      dsimp only [free_raw]
      rw [List.filter_append, List.filter_map, List.filter_map]
      have ha : ((hosts_raw.drop s2).take n_free_h).filter ((fun q : ℕ × Bool => !q.2) ∘ fun x => (x, true)) = [] :=
        List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
      have hb : nonh_raw.filter ((fun q : ℕ × Bool => !q.2) ∘ fun x => (x, false)) = nonh_raw :=
        List.filter_eq_self.mpr (fun _ _ => rfl)
      rw [ha, hb, List.map_nil, List.nil_append, List.map_map]; exact List.map_id _
    simpa [Fr1_n, Fr3_n, h1] using hm
  let H1_p1 := Fh1_raw ++ Fr1_h
  let H2_p3 := Fh3_raw ++ Fr3_h
  have hFr_h_len : Fr1_h.length + Fr3_h.length = n_free_h := by
    have := congrArg Multiset.card hFr_h_ms
    simp only [Multiset.card_add, Multiset.coe_card, List.length_take, List.length_drop, hhosts_len] at this
    dsimp only [p1_min, p3_min, n_free_h] at this ⊢; clear * - this hnh_gt; omega
  have hH1_p1_le : H1_p1.length ≤ H1 := by
    simp only [H1_p1, List.length_append, hFh1_len]; dsimp only [p1_min, p3_min, n_free_h] at hFr_h_len ⊢
    clear * - hFr_h_len hnh_gt; omega
  have hH2_p3_le : H2_p3.length ≤ H2 := by
    simp only [H2_p3, List.length_append, hFh3_len]; dsimp only [p1_min, p3_min, n_free_h] at hFr_h_len ⊢
    clear * - hFr_h_len hnh_gt; omega
  let h1_p2 := H1 - H1_p1.length
  have hh12_p2 : h1_p2 + (H2 - H2_p3.length) = s2 := by
    dsimp only [h1_p2]; simp only [H1_p1, H2_p3, List.length_append, hFh1_len, hFh3_len]
    dsimp only [p1_min, p3_min, n_free_h] at hFr_h_len ⊢; clear * - hFr_h_len hnh_gt; omega
  let H1_p2 := (hosts_raw.take s2).take h1_p2
  let H2_p2 := (hosts_raw.take s2).drop h1_p2
  let c1_p1 := min H1_p1.length ch1.length
  let c2_p3 := min H2_p3.length ch2.length
  let P1 := tag_hosts H1_p1 c1_p1 1 ++ Fr1_n.map (·, 4)
  let P2 := tag_hosts H1_p2 (ch1.length - c1_p1) 1 ++ tag_hosts H2_p2 (ch2.length - c2_p3) 2
  let P3 := tag_hosts H2_p3 c2_p3 2 ++ Fr3_n.map (·, 4)
  have hP_tot_ms : ((P1 ++ P2 ++ P3 : List (ℕ × Fin 5)) : Multiset (ℕ × Fin 5)) =
      (tag_hosts H1_p1 c1_p1 1 : Multiset (ℕ × Fin 5)) +
      (tag_hosts H1_p2 (ch1.length - c1_p1) 1 : Multiset (ℕ × Fin 5)) +
      (tag_hosts H2_p3 c2_p3 2 : Multiset (ℕ × Fin 5)) +
      (tag_hosts H2_p2 (ch2.length - c2_p3) 2 : Multiset (ℕ × Fin 5)) +
      (nonh_raw.map (·, (4 : Fin 5)) : Multiset (ℕ × Fin 5)) := by
    have hn4 : (Fr1_n.map (·, (4 : Fin 5)) : Multiset (ℕ × Fin 5)) +
        (Fr3_n.map (·, (4 : Fin 5)) : Multiset (ℕ × Fin 5)) =
        (nonh_raw.map (·, (4 : Fin 5)) : Multiset (ℕ × Fin 5)) := by
      have := congrArg (Multiset.map (fun u : ℕ => (u, (4 : Fin 5)))) hFr_n_ms
      simpa [Multiset.map_add] using this
    simp only [P1, P2, P3, ← Multiset.coe_add]; rw [← hn4]; abel
  have hH1_p2_len : H1_p2.length = h1_p2 := by
    simp only [H1_p2, List.length_take, hhosts_len]; clear * - hh12_p2 hnh_gt; omega
  have hH2_p2_len : H2_p2.length = H2 - H2_p3.length := by
    simp only [H2_p2, List.length_drop, List.length_take, hhosts_len]; clear * - hh12_p2 hnh_gt; omega
  have hP_flt : ∀ (pr : ℕ × Fin 5 → Bool),
      ((P1 ++ P2 ++ P3).filter pr).length =
      ((tag_hosts H1_p1 c1_p1 1).filter pr).length +
      ((tag_hosts H1_p2 (ch1.length - c1_p1) 1).filter pr).length +
      ((tag_hosts H2_p3 c2_p3 2).filter pr).length +
      ((tag_hosts H2_p2 (ch2.length - c2_p3) 2).filter pr).length +
      ((nonh_raw.map (·, (4 : Fin 5))).filter pr).length := fun pr => by
    have h1 := congrArg (fun m : Multiset (ℕ × Fin 5) => (m.filter (fun x => pr x = true)).card) hP_tot_ms
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_coe, Multiset.coe_card,
      Bool.decide_eq_true] at h1
    exact h1
  have hhosts_all_ms : (H1_p1 : Multiset ℕ) + (H1_p2 : Multiset ℕ) +
      (H2_p3 : Multiset ℕ) + (H2_p2 : Multiset ℕ) = (hosts_raw : Multiset ℕ) := by
    have hs2_ms : (H1_p2 : Multiset ℕ) + (H2_p2 : Multiset ℕ) = (hosts_raw.take s2 : Multiset ℕ) := by
      dsimp only [H1_p2, H2_p2]; rw [Multiset.coe_add, List.take_append_drop]
    have hrem_ms : (Fr1_h : Multiset ℕ) + (Fr3_h : Multiset ℕ) + (Fh1_raw : Multiset ℕ) +
        (Fh3_raw : Multiset ℕ) = (hosts_raw.drop s2 : Multiset ℕ) := by
      rw [hFr_h_ms, add_assoc, hFh_ms]; dsimp only [fixed_raw]; rw [Multiset.coe_add, List.take_append_drop]
    simp only [H1_p1, H2_p3, ← Multiset.coe_add]
    calc ((Fh1_raw : Multiset ℕ) + (Fr1_h : Multiset ℕ)) + (H1_p2 : Multiset ℕ) +
            ((Fh3_raw : Multiset ℕ) + (Fr3_h : Multiset ℕ)) + (H2_p2 : Multiset ℕ)
        = ((H1_p2 : Multiset ℕ) + (H2_p2 : Multiset ℕ)) +
            ((Fr1_h : Multiset ℕ) + (Fr3_h : Multiset ℕ) + (Fh1_raw : Multiset ℕ) + (Fh3_raw : Multiset ℕ)) := by abel
      _ = (hosts_raw.take s2 : Multiset ℕ) + (hosts_raw.drop s2 : Multiset ℕ) := by rw [hs2_ms, hrem_ms]
      _ = (hosts_raw : Multiset ℕ) := by rw [Multiset.coe_add, List.take_append_drop]
  have hFr_split_sum : ∀ (L : List (ℕ × Bool)),
      (((L.filter (·.2)).map Prod.fst).map (fun u => (u - 1) / 2)).sum +
      (((L.filter (fun q => !q.2)).map Prod.fst).map (fun u => (u + 1) / 2)).sum =
      (L.map wfb).sum := fun L => by
    have hwfb : ∀ (x : ℕ) (b : Bool), wfb (x, b) = if b then (x - 1) / 2 else (x + 1) / 2 := fun _ _ => rfl
    induction L with
    | nil => simp
    | cons u us ihL =>
      rcases u with ⟨x, b⟩
      cases b <;>
        (simp only [List.filter_cons, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons, hwfb]; clear * - ihL; omega)
  have hFr_split_len : ∀ (L : List (ℕ × Bool)),
      (L.filter (·.2)).length + (L.filter (fun q => !q.2)).length = L.length := fun L => by
    induction L with
    | nil => simp
    | cons u us ihL => rcases u with ⟨x, b⟩; cases b <;> (simp; clear * - ihL; omega)
  have htag_wf_s : ∀ (L : List ℕ) (m : ℕ) (t : Fin 5), t ≠ 4 →
      ((tag_hosts L m t).map wf).sum = (L.map (fun u => (u - 1) / 2)).sum := fun L m t ht4 => by
    simp only [tag_hosts, List.map_append, List.map_map, List.sum_append]
    have ha : List.map (wf ∘ fun x => (x, t)) (L.take m) = (L.take m).map (fun u => (u - 1) / 2) := by
      apply List.map_congr_left; intro x _; simp [wf, ht4]
    have hb : List.map (wf ∘ fun x => (x, (3 : Fin 5))) (L.drop m) = (L.drop m).map (fun u => (u - 1) / 2) := by
      apply List.map_congr_left; intro x _; simp [wf]
    rw [ha, hb, ← List.sum_append, ← List.map_append, List.take_append_drop]
  have htag_flt : ∀ (L : List ℕ) (m : ℕ) (t k' : Fin 5), m ≤ L.length → t ≠ 3 →
      ((tag_hosts L m t).filter (fun q => q.2 == k')).length =
      (if t = k' then m else 0) + (if (3 : Fin 5) = k' then L.length - m else 0) := fun L m t k' hm _ => by
    simp only [tag_hosts, List.filter_append, List.length_append, List.filter_map, List.length_map,
      Function.comp_def]
    by_cases h1 : t = k' <;> by_cases h2 : (3 : Fin 5) = k' <;>
      simp [h1, h2, hm]
  have hnonh_ne4 : ∀ (k' : Fin 5), k' ≠ 4 →
      ((nonh_raw.map (·, (4 : Fin 5))).filter (fun q => q.2 == k')).length = 0 := fun k' hk' => by
    simp [List.filter_map, Function.comp_def, beq_eq_false_iff_ne.mpr hk'.symm]
  have hnonh_cnt_b1 : ((nonh_raw.map (·, (4 : Fin 5))).filter
      (fun q => q.2 == 4 && q.1 % 2 == 1)).length = b₁ := by
    simp only [List.filter_map, List.length_map]
    have h1 : nonh_raw.filter ((fun q : ℕ × Fin 5 => q.2 == 4 && q.1 % 2 == 1) ∘ fun x => (x, 4)) =
        nonh_odd.filter (fun u => u % 2 == 1) ++ evens.filter (fun u => u % 2 == 1) := by
      simp [nonh_raw, List.filter_append, Function.comp_def]
    have ho' : nonh_odd.filter (fun u => u % 2 == 1) = nonh_odd :=
      List.filter_eq_self.mpr (fun u hu => by simp [hno_odd u hu])
    have he' : evens.filter (fun u => u % 2 == 1) = [] :=
      List.filter_eq_nil_iff.mpr (fun u hu => by have := hev_ev u hu; simp; omega)
    rw [h1, ho', he', List.append_nil, hno_len]
  refine p2b_3B_kpos_build (ch0 := []) (ch1 := ch1) (ch2 := ch2) (rem_int := rem_int) (sr := sr)
    hl1 (by clear * - hl2; omega) hl3 hMeq hc0 ha_eq hdA hb_eq
    (by have := congrArg Multiset.card hch_ms; simp [hch_len] at this; simp only [List.length_nil, zero_add]; clear * - hrb this; omega)
    (by have := congrArg Multiset.sum hch_ms; simp at this; simp only [List.sum_nil, zero_add]; clear * - hs_eq this; omega)
    (by have hm := congrArg (Multiset.map (fun lp => 1 + 2 * lp)) hch_ms
        simp only [Multiset.map_add, Multiset.map_coe] at hm
        simp only [List.map_nil, Multiset.coe_nil, zero_add, hm]
        exact hc_eq)
    r0 0 U1 U2 (by clear * - hUsum; omega) (by simp [hr0_ne0, hF0])
    (by clear * - hF1 hS1; omega) (by clear * - hF2 hS2; omega) P1 P2 P3
    (by have h1 := congrArg List.length hFr1_m; have h2 := hFr_split_len Fr1_b
        simp only [P1, tag_hosts, H1_p1, Fr1_h, Fr1_n, List.length_append, List.length_map,
          List.length_take, List.length_drop, hFh1_len, hR1_l] at h1 h2 ⊢
        dsimp only [c1_p1, H1_p1, p1_min, s2] at h1 h2 ⊢
        simp only [List.length_append, hFh1_len]; dsimp only [p1_min, s2]
        clear * - h1 h2 hp1_le; omega)
    (by simp only [P2, tag_hosts, List.length_append, List.length_map, List.length_take,
          List.length_drop, hH1_p2_len, hH2_p2_len]
        dsimp only [c1_p1, c2_p3, h1_p2, s2] at hh12_p2 ⊢
        clear * - hh12_p2 hH1_p1_le hH2_p3_le hH1 hH2; omega)
    (by have h1 := congrArg List.length hFr3_m; have h2 := hFr_split_len Fr3_b
        simp only [P3, tag_hosts, H2_p3, Fr3_h, Fr3_n, List.length_append, List.length_map,
          List.length_take, List.length_drop, hFh3_len, hR3_l] at h1 h2 ⊢
        dsimp only [c2_p3, H2_p3, p3_min, s2] at h1 h2 ⊢
        simp only [List.length_append, hFh3_len]; dsimp only [p3_min, s2]
        clear * - h1 h2 hp3_le; omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by have := congrArg Multiset.card hch_ms; simp [hch_len] at this; simp only [List.length_nil, zero_add]; clear * - hsum_ec this; omega)
    ?_ ?_ ?_
  · intro q hq; simp only [P1, tag_hosts, List.mem_append, List.mem_map] at hq
    rcases hq with (⟨_, _, rfl⟩ | ⟨_, hdm, rfl⟩) | ⟨_, _, rfl⟩
    · exact ⟨by simp, fun h => absurd h (by simp)⟩
    · refine ⟨by simp, fun _ => ?_⟩
      have hlen_d : 0 < (H1_p1.drop c1_p1).length := List.length_pos_of_mem hdm
      simp [c1_p1] at hlen_d; intro hr2; subst hr2; simp at hH1; omega
    · exact ⟨by simp, fun h => absurd h (by simp)⟩
  · intro q hq; simp only [P2, tag_hosts, List.mem_append, List.mem_map] at hq
    rcases hq with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;>
      exact ⟨by simp, fun _ => hr0_ne0⟩
  · intro q hq; simp only [P3, tag_hosts, List.mem_append, List.mem_map] at hq
    rcases hq with (⟨_, _, rfl⟩ | ⟨_, hdm, rfl⟩) | ⟨_, _, rfl⟩
    · exact ⟨by simp, fun h => absurd h (by simp)⟩
    · refine ⟨by simp, fun _ => ?_⟩
      have hlen_d : 0 < (H2_p3.drop c2_p3).length := List.length_pos_of_mem hdm
      simp [c2_p3] at hlen_d; intro hr1; subst hr1; simp at hH2; omega
    · exact ⟨by simp, fun h => absurd h (by simp)⟩
  · intro q hq hne4
    have hqm : q ∈ (P1 ++ P2 ++ P3 : Multiset (ℕ × Fin 5)) := by simpa using hq
    rw [hP_tot_ms] at hqm
    have hu : q.1 ∈ (hosts_raw : Multiset ℕ) := by
      rw [← hhosts_all_ms]
      simp only [tag_hosts, Multiset.mem_add, Multiset.mem_coe, List.mem_append, List.mem_map] at hqm
      rcases hqm with ((((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)) |
          (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)) | (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)) | ⟨_, _, rfl⟩
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (by simpa using List.mem_of_mem_take hu))))))
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (by simpa using List.mem_of_mem_drop hu))))))
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (by simpa using List.mem_of_mem_take hu))))))
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (by simpa using List.mem_of_mem_drop hu))))))
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (by simpa using List.mem_of_mem_take hu))))
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (by simpa using List.mem_of_mem_drop hu))))
      · exact Multiset.mem_add.mpr (Or.inr (by simpa using List.mem_of_mem_take hu))
      · exact Multiset.mem_add.mpr (Or.inr (by simpa using List.mem_of_mem_drop hu))
      · exact absurd rfl hne4
    exact hhosts_odd q.1 (Multiset.mem_coe.mp hu)
  · have hm := congrArg (Multiset.map Prod.fst) hP_tot_ms
    rw [← Multiset.map_coe, hm, ← hrem_split]
    simp only [Multiset.map_add, Multiset.map_coe, tag_hosts, List.map_append, List.map_map]
    have h1 : ∀ (L : List ℕ) (m : ℕ) (t : Fin 5),
        List.map (Prod.fst ∘ fun x => (x, t)) (L.take m) ++
        List.map (Prod.fst ∘ fun x => (x, (3 : Fin 5))) (L.drop m) = L := fun L m t => by
      have ha : (L.take m).map (Prod.fst ∘ fun x => (x, t)) = L.take m := by
        rw [show (Prod.fst ∘ fun x : ℕ => (x, t)) = id from rfl, List.map_id]
      have hb : (L.drop m).map (Prod.fst ∘ fun x => (x, (3 : Fin 5))) = L.drop m := by
        rw [show (Prod.fst ∘ fun x : ℕ => (x, (3 : Fin 5))) = id from rfl, List.map_id]
      rw [ha, hb, List.take_append_drop]
    have h2 : List.map (Prod.fst ∘ fun x => (x, (4 : Fin 5))) nonh_raw = nonh_raw := by
      rw [show (Prod.fst ∘ fun x : ℕ => (x, (4 : Fin 5))) = id from rfl, List.map_id]
    simp only [h1, h2, hhosts_all_ms]; rfl
  · have hm1 : c1_p1 ≤ H1_p1.length := Nat.min_le_left _ _
    have hm2 : ch1.length - c1_p1 ≤ H1_p2.length := by
      rw [hH1_p2_len]; dsimp only [c1_p1, h1_p2]; clear * - hH1_p1_le hH1; omega
    have hm3 : c2_p3 ≤ H2_p3.length := Nat.min_le_left _ _
    have hm4 : ch2.length - c2_p3 ≤ H2_p2.length := by
      rw [hH2_p2_len]; dsimp only [c2_p3]; clear * - hH2_p3_le hH2; omega
    rw [hP_flt, htag_flt _ _ 1 0 hm1 (by decide), htag_flt _ _ 1 0 hm2 (by decide),
      htag_flt _ _ 2 0 hm3 (by decide), htag_flt _ _ 2 0 hm4 (by decide), hnonh_ne4 0 (by decide)]
    simp
  · have hm1 : c1_p1 ≤ H1_p1.length := Nat.min_le_left _ _
    have hm2 : ch1.length - c1_p1 ≤ H1_p2.length := by
      rw [hH1_p2_len]; dsimp only [c1_p1, h1_p2]; clear * - hH1_p1_le hH1; omega
    have hm3 : c2_p3 ≤ H2_p3.length := Nat.min_le_left _ _
    have hm4 : ch2.length - c2_p3 ≤ H2_p2.length := by
      rw [hH2_p2_len]; dsimp only [c2_p3]; clear * - hH2_p3_le hH2; omega
    rw [hP_flt, htag_flt _ _ 1 1 hm1 (by decide), htag_flt _ _ 1 1 hm2 (by decide),
      htag_flt _ _ 2 1 hm3 (by decide), htag_flt _ _ 2 1 hm4 (by decide), hnonh_ne4 1 (by decide)]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero]
    dsimp only [c1_p1]; clear * - hH1_p1_le hH1; omega
  · have hm1 : c1_p1 ≤ H1_p1.length := Nat.min_le_left _ _
    have hm2 : ch1.length - c1_p1 ≤ H1_p2.length := by
      rw [hH1_p2_len]; dsimp only [c1_p1, h1_p2]; clear * - hH1_p1_le hH1; omega
    have hm3 : c2_p3 ≤ H2_p3.length := Nat.min_le_left _ _
    have hm4 : ch2.length - c2_p3 ≤ H2_p2.length := by
      rw [hH2_p2_len]; dsimp only [c2_p3]; clear * - hH2_p3_le hH2; omega
    rw [hP_flt, htag_flt _ _ 1 2 hm1 (by decide), htag_flt _ _ 1 2 hm2 (by decide),
      htag_flt _ _ 2 2 hm3 (by decide), htag_flt _ _ 2 2 hm4 (by decide), hnonh_ne4 2 (by decide)]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    dsimp only [c2_p3]; clear * - hH2_p3_le hH2; omega
  · have hm1 : c1_p1 ≤ H1_p1.length := Nat.min_le_left _ _
    have hm2 : ch1.length - c1_p1 ≤ H1_p2.length := by
      rw [hH1_p2_len]; dsimp only [c1_p1, h1_p2]; clear * - hH1_p1_le hH1; omega
    have hm3 : c2_p3 ≤ H2_p3.length := Nat.min_le_left _ _
    have hm4 : ch2.length - c2_p3 ≤ H2_p2.length := by
      rw [hH2_p2_len]; dsimp only [c2_p3]; clear * - hH2_p3_le hH2; omega
    rw [hP_flt, htag_flt _ _ 1 3 hm1 (by decide), htag_flt _ _ 1 3 hm2 (by decide),
      htag_flt _ _ 2 3 hm3 (by decide), htag_flt _ _ 2 3 hm4 (by decide), hnonh_ne4 3 (by decide),
      hH1_p2_len, hH2_p2_len]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    dsimp only [c1_p1, c2_p3, h1_p2]; clear * - hr0_ne0 hH1 hH2 hH1_p1_le hH2_p3_le
    fin_cases r0
    · exact absurd rfl hr0_ne0
    · by_cases ho : (c0 - 3) % 2 = 0 <;> simp [ho] at hH1 hH2 ⊢ <;> omega
    · by_cases ho : (c0 - 3) % 2 = 0 <;> simp [ho] at hH1 hH2 ⊢ <;> omega
  · have htag_ne4 : ∀ (L : List ℕ) (m : ℕ) (t : Fin 5), t ≠ 4 →
        ((tag_hosts L m t).filter (fun q => q.2 == 4 && q.1 % 2 == 1)).length = 0 := fun L m t ht4 => by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      simp only [tag_hosts, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp [ht4]
      · simp
    rw [hP_flt, hnonh_cnt_b1, htag_ne4 _ _ 1 (by decide), htag_ne4 _ _ 1 (by decide),
      htag_ne4 _ _ 2 (by decide), htag_ne4 _ _ 2 (by decide)]
    simp
  · change (P1.map wf).sum ≤ 0 + U1
    rw [show P1 = tag_hosts H1_p1 c1_p1 1 ++ Fr1_n.map (·, 4) from rfl, List.map_append,
      List.sum_append, htag_wf_s _ _ 1 (by decide)]
    have hn_s : ((Fr1_n.map (·, (4 : Fin 5))).map wf).sum = (Fr1_n.map (fun u => (u + 1) / 2)).sum := by
      rw [List.map_map]; rfl
    rw [hn_s]; simp only [H1_p1, List.map_append, List.sum_append, hFh1_m]
    have hfr := hFr_split_sum Fr1_b; rw [hFr1_m] at hfr; dsimp only [Fr1_h, Fr1_n] at *; clear * - hfr hR1_s; omega
  · change (P2.map wf).sum ≤ U1 + U2
    rw [show P2 = tag_hosts H1_p2 (ch1.length - c1_p1) 1 ++ tag_hosts H2_p2 (ch2.length - c2_p3) 2 from rfl,
      List.map_append, List.sum_append, htag_wf_s _ _ 1 (by decide), htag_wf_s _ _ 2 (by decide),
      ← List.sum_append, ← List.map_append, List.take_append_drop]
    have hle : ((hosts_raw.take s2).map (fun u => (u - 1) / 2)).sum ≤
        (hosts_raw.map (fun u => (u - 1) / 2)).sum := by
      have := congrArg List.sum (List.take_append_drop s2 (hosts_raw.map (fun u => (u - 1) / 2)))
      simp only [List.map_take, List.sum_append] at this ⊢; omega
    clear * - hle hhosts_w_le; omega
  · change (P3.map wf).sum ≤ U2 + 0
    rw [show P3 = tag_hosts H2_p3 c2_p3 2 ++ Fr3_n.map (·, 4) from rfl, List.map_append,
      List.sum_append, htag_wf_s _ _ 2 (by decide)]
    have hn_s : ((Fr3_n.map (·, (4 : Fin 5))).map wf).sum = (Fr3_n.map (fun u => (u + 1) / 2)).sum := by
      rw [List.map_map]; rfl
    rw [hn_s]; simp only [H2_p3, List.map_append, List.sum_append, hFh3_m]
    have hfr := hFr_split_sum Fr3_b; rw [hFr3_m] at hfr; dsimp only [Fr3_h, Fr3_n] at *; clear * - hfr hR3_s; omega

private lemma p2b_kpos_l2_ge2 {d p q t s rb b₁ M sr c0 k lp_max : ℕ}
    {a b c : Multiset ℕ} {chains rem_int : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (htM : t < M)
    (_hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hsrb1 : 2 ≤ sr + b₁) (hk1 : 1 ≤ k) (hc0 : 3 ≤ c0)
    (_hnot3A : t + 2 ≤ p + q)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hrb : rb = M + k + s + 1) (hd_eq : 2 * rb + 1 + b₁ = d)
    (hch_len : chains.length = k) (hch_pw : List.Pairwise (· ≥ ·) chains)
    (hch_pos : ∀ x ∈ chains, 1 ≤ x) (hch_le : ∀ x ∈ chains, x ≤ lp_max)
    (hs_eq : s = sr + chains.sum)
    (hrem_len : rem_int.length = M - 1)
    (hrem_le : ∀ x ∈ rem_int, x ≤ (c0 - 3) + 1)
    (hrem_odd_ge : ∀ x ∈ rem_int, x % 2 = 1 → 2 * lp_max - 1 ≤ x)
    (hc_eq : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + rem_int.sum = b₁ + 2 * sr + 1 + k)
    (hodd_eq : (c0 - 3) % 2 + (rem_int.filter (fun x => x % 2 == 1)).length = b₁ + 1 + k)
    (hsr_lb : 3 * (lp_max - 1) ≤ sr) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let o0 := (c0 - 3) % 2
  have ho0 : o0 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  let n_h := k + (1 - o0)
  let w0 := (c0 - 3 - o0) / 2
  have hm_tot : t + p + q = 2 * M + 1 + (2 * chains.length + chains.sum + 2) + (sr + b₁) := by
    clear * - hdA hd_eq hrb hs_eq hch_len; omega
  have hch_ne : chains ≠ [] := by intro h; rw [h] at hch_len; simp at hch_len; omega
  have hlp1 : 1 ≤ lp_max := by
    rcases List.exists_mem_of_ne_nil _ hch_ne with ⟨x, hx⟩
    exact le_trans (hch_pos x hx) (hch_le x hx)
  rcases p2b_kpos_split_hosts hc0 hb1 hrem_len hrem_le hrem_odd_ge hsum_ec hodd_eq with
    ⟨hosts_raw, nonh_odd, evens, hhosts_len, hnonh_odd_len, hhosts_pw, hrem_split_ms,
     hhosts_odd, hno_odd, hev_ev, hnonh_ge_host, hnw_le_u, htot_w_sum⟩
  let nonh_raw := nonh_odd ++ evens
  let hosts_w := hosts_raw.map (fun u => (u - 1) / 2)
  let nonh_w_raw := nonh_raw.map (fun u => (u + 1) / 2)
  change w0 + hosts_w.sum + nonh_w_raw.sum = sr + b₁ at htot_w_sum
  have hhw_pw : List.Pairwise (· ≥ ·) hosts_w :=
    hhosts_pw.map (fun u => (u - 1) / 2) (fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right h 1))
  have hhw_le : ∀ w ∈ hosts_w, lp_max - 1 ≤ w ∧ w ≤ w0 := fun w hw => by
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hhosts_odd u hu with ⟨ho', hge, hle⟩; dsimp only [w0, o0]; omega
  obtain ⟨l2, hl2_def⟩ : ∃ x, x = M + 1 - t := ⟨_, rfl⟩
  obtain ⟨l1, hl1_def⟩ : ∃ x, x = (t + 2 + p - q) / 2 := ⟨_, rfl⟩
  obtain ⟨l3, hl3_def⟩ : ∃ x, x = t + 1 - l1 := ⟨_, rfl⟩
  have h2l1 : 2 * l1 ≤ t + 2 + p - q ∧ t + 1 + p - q ≤ 2 * l1 := by clear * - hl1_def; omega
  have hl2 : 2 ≤ l2 := by clear * - hl2_def htM; omega
  have hl1 : 1 ≤ l1 := by clear * - h2l1 hp2 hpq hqt; omega
  have hl3 : 1 ≤ l3 := by clear * - hl3_def h2l1 hp2 hpq hq3 hqt; omega
  have hMeq : M = l1 + l2 + l3 - 2 := by clear * - hl2_def hl3_def hl1 hl3 htM; omega
  have hF0 : l1 + l3 - 1 = t := by clear * - hl3_def hl1 hl3; omega
  have hF1 : l1 + l2 - 1 ≤ p := by clear * - hl2_def h2l1 hp2 hpq hqt htM hm_tot hsrb1; omega
  have hF2 : l2 + l3 - 1 ≤ q := by clear * - hl2_def hl3_def h2l1 hp2 hpq hq3 hqt htM hm_tot; omega
  obtain ⟨m1, hm1_def⟩ : ∃ x, x = p - (l1 + l2 - 1) := ⟨_, rfl⟩
  obtain ⟨m2, hm2_def⟩ : ∃ x, x = q - (l2 + l3 - 1) := ⟨_, rfl⟩
  have hm12 : m1 ≤ m2 ∧ m2 ≤ m1 + 1 := by
    clear * - hm1_def hm2_def hl2_def hl3_def h2l1 hp2 hpq hq3 hqt htM hF1 hF2; omega
  have hm_sum : m1 + m2 = (2 * chains.length + chains.sum + 2) + (sr + b₁) := by
    clear * - hm1_def hm2_def hl1 hl2 hl3 hMeq hF0 hF1 hF2 hm_tot; omega
  rcases p2b_kpos_l2_ge2_drain chains hm12.1 hm12.2 hb1 hsrb1 ho0 hch_ne hch_pw hch_pos hch_le
    hsr_lb hm_sum with ⟨ch1, ch2, r0, U1, U2, H1, H2, S1, S2, hr0_ne0, hch_ms, hH1, hH2,
    hS1, hS2, hU1, hU2, hbal⟩
  have hHsum : H1 + H2 = n_h := by
    have hlen_ch : ch1.length + ch2.length = k := by
      have := congrArg Multiset.card hch_ms; simpa [hch_len] using this
    dsimp only [n_h]; clear * - hlen_ch hr0_ne0 hH1 hH2 ho0
    fin_cases r0
    · exact absurd rfl hr0_ne0
    · by_cases ho : o0 = 0 <;> simp [ho] at hH1 hH2 ⊢ <;> omega
    · by_cases ho : o0 = 0 <;> simp [ho] at hH1 hH2 ⊢ <;> omega
  have hUsum : U1 + U2 = sr + b₁ := by
    have hlen_ch : ch1.length + ch2.length = k := by
      have := congrArg Multiset.card hch_ms; simpa [hch_len] using this
    have hsum_ch : ch1.sum + ch2.sum = chains.sum := by
      have := congrArg Multiset.sum hch_ms; simpa using this
    clear * - hlen_ch hsum_ch hch_len hm_sum hr0_ne0 hS1 hS2 hU1 hU2
    fin_cases r0
    · exact absurd rfl hr0_ne0
    · simp at hS1 hS2; omega
    · simp at hS1 hS2; omega
  have hm1_ub : m1 + (l2 - 1) ≤ l3 - 1 := by
    clear * - hm1_def hl2_def hl3_def h2l1 hp2 hpq hq3 hqt htM hF1; omega
  have hm2_ub : m2 + (l2 - 1) ≤ l1 - 1 := by
    clear * - hm2_def hl2_def hl3_def h2l1 hp2 hpq hq3 hqt htM hF2; omega
  have hS1_lb : 3 * H1 ≤ S1 + 1 := by
    have hge : ch1.length ≤ ch1.sum := by
      have : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := fun L => by
        induction L with
        | nil => intro _; simp
        | cons u us ih =>
          intro h; simp only [List.length_cons, List.sum_cons]
          have h1 := h u (by simp); have h2 := ih (fun z hz => h z (by simp [hz])); clear * - h1 h2; omega
      exact this ch1 (fun x hx => hch_pos x (by
        have : x ∈ (chains : Multiset ℕ) := by rw [← hch_ms]; exact Multiset.mem_add.mpr (Or.inl (by simpa using hx))
        simpa using this))
    clear * - hge hr0_ne0 hH1 hS1
    fin_cases r0
    · exact absurd rfl hr0_ne0
    · by_cases ho : o0 = 0 <;> simp [ho] at hH1 hS1 ⊢ <;> omega
    · by_cases ho : o0 = 0 <;> simp [ho] at hH1 hS1 ⊢ <;> omega
  have hS2_lb : 3 * H2 ≤ S2 + 1 := by
    have hge : ch2.length ≤ ch2.sum := by
      have : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := fun L => by
        induction L with
        | nil => intro _; simp
        | cons u us ih =>
          intro h; simp only [List.length_cons, List.sum_cons]
          have h1 := h u (by simp); have h2 := ih (fun z hz => h z (by simp [hz])); clear * - h1 h2; omega
      exact this ch2 (fun x hx => hch_pos x (by
        have : x ∈ (chains : Multiset ℕ) := by rw [← hch_ms]; exact Multiset.mem_add.mpr (Or.inr (by simpa using hx))
        simpa using this))
    clear * - hge hr0_ne0 hH2 hS2
    fin_cases r0
    · exact absurd rfl hr0_ne0
    · by_cases ho : o0 = 0 <;> simp [ho] at hH2 hS2 ⊢ <;> omega
    · by_cases ho : o0 = 0 <;> simp [ho] at hH2 hS2 ⊢ <;> omega
  have hhosts_H12 : hosts_raw.length = H1 + H2 := by rw [hhosts_len]; exact hHsum.symm
  by_cases hnh_s2 : H1 + H2 ≤ l2 - 1
  · exact p2b_kpos_l2_ge2_le_s2 r0 hr0_ne0 hc0 hl1 hl2 hl3 hMeq hF0
      (by clear * - hF1 hU1 hm1_def; omega)
      (by clear * - hF2 hU2 hm2_def; omega)
      ha_eq hdA hb_eq hrb hs_eq hch_len hc_eq hsum_ec hch_ms hH1 hH2 hS1 hS2 hUsum
      (by clear * - hU1 hm12 hm2_ub; omega) (by clear * - hU1 hm1_ub; omega)
      (by clear * - hU2 hm2_ub; omega) (by clear * - hU2 hm12 hm1_ub; omega)
      hhosts_H12 hnh_s2
      hnonh_odd_len hno_odd hev_ev (fun u hu => (hhosts_odd u hu).1) hrem_len hrem_split_ms
      hnw_le_u htot_w_sum
  · obtain ⟨s2, hs2_def⟩ : ∃ x, x = l2 - 1 := ⟨_, rfl⟩
    obtain ⟨p1_min, hp1_def⟩ : ∃ x, x = H1 - s2 := ⟨_, rfl⟩
    obtain ⟨p3_min, hp3_def⟩ : ∃ x, x = H2 - s2 := ⟨_, rfl⟩
    obtain ⟨n_free_h, hnf_def⟩ : ∃ x, x = H1 + H2 - s2 - (p1_min + p3_min) := ⟨_, rfl⟩
    have hp13_le : p1_min + p3_min ≤ H1 + H2 - s2 := by
      clear * - hp1_def hp3_def hs2_def hnh_s2; omega
    let rem_h := hosts_w.drop s2; let fixed_h := rem_h.drop n_free_h
    have hfh_len : fixed_h.length = p1_min + p3_min := by
      simp only [fixed_h, rem_h, hosts_w, List.length_drop, List.length_map, hhosts_H12]
      clear * - hnf_def hp13_le; omega
    have hfh_pw : List.Pairwise (· ≥ ·) fixed_h := hhw_pw.drop.drop
    have hfh_le : ∀ w ∈ fixed_h, w ≤ w0 := fun w hw =>
      (hhw_le w (List.mem_of_mem_drop (List.mem_of_mem_drop hw))).2
    have hfix_bd : ∀ (pa pb Ua Ub Ha Hb : ℕ),
        pa + pb = p1_min + p3_min → Ua + Ub = sr + b₁ → Ha + Hb = H1 + H2 →
        pa = Ha - s2 → pb = Hb - s2 →
        (2 * lp_max < sr + b₁ → Ha ≤ Hb + 1 ∧ Ub ≤ Ua + (lp_max + 2)) →
        (fixed_h.drop pb).sum ≤ Ua := by
      intro pa pb Ua Ub Ha Hb hpab hUab hHab hpa hpb hbal'
      by_cases hpa0 : pa = 0
      · rw [List.drop_eq_nil_iff.mpr (by clear * - hfh_len hpab hpa0; omega)]; simp
      · by_cases hsum0 : (fixed_h.drop pb).sum = 0
        · omega
        · have hpb_lt : pb < fixed_h.length := by
            by_contra hge; rw [List.drop_eq_nil_iff.mpr (by clear * - hge; omega)] at hsum0; simp at hsum0
          let v := fixed_h[pb]'hpb_lt
          have hv_pos : 1 ≤ v := by
            by_contra h0; push Not at h0
            have hall0 : ∀ x ∈ fixed_h.drop pb, x = 0 := fun x hx => by
              rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
              simp only [List.getElem_drop]
              by_cases hi0 : idx = 0
              · subst hi0; simp only [add_zero]; clear * - h0; omega
              · have hlt2 : pb + idx < fixed_h.length := by simp only [List.length_drop] at hidx; clear * - hidx; omega
                have hpw := (List.pairwise_iff_getElem.mp hfh_pw) pb (pb + idx) hpb_lt hlt2 (by clear * - hi0; omega)
                clear * - h0 hpw; omega
            have hzs := List.sum_eq_zero hall0; clear * - hsum0 hzs; omega
          have hv_bd := hhw_le v (List.mem_of_mem_drop (List.mem_of_mem_drop (List.getElem_mem hpb_lt)))
          have hpre_len : s2 + n_free_h + pb = H1 + H2 - pa := by
            clear * - hpab hHab hpa hpb hs2_def hnh_s2 hnf_def hp13_le hpa0; omega
          have hpre_ge2 : 2 ≤ H1 + H2 - pa + 1 := by
            clear * - hHab hpa hs2_def hl2 hpa0; omega
          have hnonh_lb : b₁ * (v + 1) ≤ nonh_w_raw.sum := by
            have hu_lt : s2 + n_free_h + pb < hosts_raw.length := by
              rw [hhosts_H12, hpre_len]; clear * - hHab hpa hpa0; omega
            have hu_mem : hosts_raw[s2 + n_free_h + pb]'hu_lt ∈ hosts_raw := List.getElem_mem _
            have hu_odd := (hhosts_odd _ hu_mem).1
            have hv_eq : (hosts_raw[s2 + n_free_h + pb]'hu_lt - 1) / 2 = v := by
              simp [v, fixed_h, rem_h, hosts_w, add_assoc]
            have h1 : (nonh_odd.map (fun u => (u + 1) / 2)).sum ≤ nonh_w_raw.sum := by
              simp [nonh_w_raw, nonh_raw]
            have h2 : ∀ L : List ℕ, (∀ y ∈ L, 2 * v + 1 ≤ y) →
                L.length * (v + 1) ≤ (L.map (fun u => (u + 1) / 2)).sum := fun L => by
              induction L with
              | nil => intro _; simp
              | cons y ys ihL =>
                intro hy; simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
                have h1' := hy y (by simp); have h2' := ihL (fun z hz => hy z (by simp [hz])); clear * - h1' h2'; omega
            have := h2 nonh_odd (fun y hy => by have := hnonh_ge_host _ hu_mem y hy; clear * - this hu_odd hv_eq; omega)
            rw [hnonh_odd_len] at this; clear * - h1 this; omega
          have hpre_sum_lb : (H1 + H2 - pa + 1) * v ≤ hosts_w.sum := by
            have h1 : ∀ L : List ℕ, (∀ x ∈ L, v ≤ x) → L.length * v ≤ L.sum := fun L => by
              induction L with
              | nil => intro _; simp
              | cons u us ihL =>
                intro hu; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
                have h1' := hu u (by simp); have h2' := ihL (fun z hz => hu z (by simp [hz])); clear * - h1' h2'; omega
            have h2 := h1 (hosts_w.take (H1 + H2 - pa + 1)) (fun x hx => by
              rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
              simp only [List.getElem_take]
              have hidx_le : idx ≤ s2 + n_free_h + pb := by
                simp only [hosts_w, List.length_take, List.length_map, hhosts_H12] at hidx
                clear * - hidx hpre_len; omega
              have hget : hosts_w[s2 + n_free_h + pb]'(by simp only [hosts_w, List.length_map, hhosts_H12]; clear * - hpre_len hHab hpa hpa0; omega) = v := by
                simp [v, fixed_h, rem_h, add_assoc]
              rw [← hget]
              by_cases he : idx = s2 + n_free_h + pb
              · subst he; exact le_rfl
              · exact (List.pairwise_iff_getElem.mp hhw_pw) idx (s2 + n_free_h + pb)
                  (by simp only [hosts_w, List.length_map, hhosts_H12]; clear * - hidx_le hpre_len hHab hpa hpa0; omega)
                  (by simp only [hosts_w, List.length_map, hhosts_H12]; clear * - hpre_len hHab hpa hpa0; omega)
                  (by clear * - hidx_le he; omega))
            have htd : (hosts_w.take (H1 + H2 - pa + 1)).sum + (hosts_w.drop (H1 + H2 - pa + 1)).sum = hosts_w.sum := by
              rw [← List.sum_append, List.take_append_drop]
            have hlen_t : (hosts_w.take (H1 + H2 - pa + 1)).length = H1 + H2 - pa + 1 := by
              simp only [hosts_w, List.length_take, List.length_map, hhosts_H12]; clear * - hHab hpa hpa0; omega
            rw [hlen_t] at h2; clear * - h2 htd; omega
          have h2v_lp : lp_max ≤ 2 * v := by clear * - hv_pos hv_bd hlp1; omega
          have hpre_2v : 2 * v ≤ hosts_w.sum :=
            le_trans (Nat.mul_le_mul_right v hpre_ge2) hpre_sum_lb
          have hnonh_1 : v + 1 ≤ nonh_w_raw.sum :=
            le_trans (by simpa using Nat.mul_le_mul_right (v + 1) hb1) hnonh_lb
          have hsr_gt : 2 * lp_max < sr + b₁ := by
            clear * - htot_w_sum hpre_2v hnonh_1 hv_bd h2v_lp; omega
          rcases hbal' hsr_gt with ⟨hHa_le, hUb_le⟩
          have h2f_le : 2 * (fixed_h.drop pb).sum ≤ hosts_w.sum := by
            have hdrop_eq : hosts_w.drop (H1 + H2 - pa) = fixed_h.drop pb := by
              simp only [fixed_h, rem_h, List.drop_drop]; congr 1; clear * - hpre_len; omega
            have h2 : (hosts_w.drop (H1 + H2 - pa)).sum ≤ (hosts_w.take pa).sum := by
              have := list_desc_drop_le_take hosts_w pa hhw_pw
                (by simp only [hosts_w, List.length_map, hhosts_H12]; clear * - hHab hpa; omega)
              have hlen2 : hosts_w.length - pa = H1 + H2 - pa := by simp [hosts_w, hhosts_H12]
              rwa [hlen2] at this
            have h3 : (hosts_w.take pa).sum ≤ (hosts_w.take (H1 + H2 - pa)).sum := by
              have hsp : hosts_w.take (H1 + H2 - pa) = hosts_w.take pa ++ (hosts_w.drop pa).take (H1 + H2 - pa - pa) := by
                have hadd : H1 + H2 - pa = pa + (H1 + H2 - pa - pa) := by
                  clear * - hHa_le hHab hpa hs2_def hl2; omega
                conv_lhs => rw [hadd, List.take_add]
              rw [hsp, List.sum_append]; omega
            have htd : (hosts_w.take (H1 + H2 - pa)).sum + (hosts_w.drop (H1 + H2 - pa)).sum = hosts_w.sum := by
              rw [← List.sum_append, List.take_append_drop]
            rw [hdrop_eq] at htd h2; clear * - h2 h3 htd; omega
          clear * - hUab hUb_le htot_w_sum h2f_le hnonh_1 hv_pos hv_bd hlp1; omega
    have hf1_min : (fixed_h.drop p3_min).sum ≤ U1 :=
      hfix_bd p1_min p3_min U1 U2 H1 H2 rfl hUsum rfl hp1_def hp3_def (fun h => by have := hbal h; exact ⟨this.1, this.2.2.2⟩)
    have hf3_min : (fixed_h.drop p1_min).sum ≤ U2 :=
      hfix_bd p3_min p1_min U2 U1 H2 H1 (add_comm p3_min p1_min) (add_comm U1 U2 ▸ hUsum) (add_comm H2 H1)
        hp3_def hp1_def (fun h => by have := hbal h; exact ⟨this.2.1, this.2.2.1⟩)
    rcases list_2bin_pack_ivt fixed_h (s1 := p1_min) (s3 := p3_min) (C1 := U1) (C3 := U2)
      (X := w0) hfh_len hfh_le hf1_min hf3_min (by
        have h1 : (hosts_w.take (s2 + n_free_h)).sum + fixed_h.sum = hosts_w.sum := by
          have : fixed_h = hosts_w.drop (s2 + n_free_h) := by simp [fixed_h, rem_h, List.drop_drop]
          rw [this, ← List.sum_append, List.take_append_drop]
        clear * - h1 htot_w_sum hUsum; omega) with ⟨fh1, fh3, hfh1_l, hfh3_l, hfh_ms, hfh1_s, hfh3_s⟩
    let W_rem_raw := rem_h.take n_free_h ++ nonh_w_raw
    let W_rem := W_rem_raw.mergeSort (· ≥ ·)
    have hWr_perm : W_rem.Perm W_rem_raw := List.mergeSort_perm _ _
    have hWr_pw : List.Pairwise (· ≥ ·) W_rem := list_mergeSort_ge_pairwise W_rem_raw
    have hrem_l : hosts_raw.length + nonh_raw.length = M - 1 := by
      have := congrArg Multiset.card hrem_split_ms; simpa [nonh_raw, hrem_len] using this
    obtain ⟨s1f, hs1f_def⟩ : ∃ x, x = (l1 - 1) - p1_min := ⟨_, rfl⟩
    obtain ⟨s3f, hs3f_def⟩ : ∃ x, x = (l3 - 1) - p3_min := ⟨_, rfl⟩
    have hp1_le : p1_min ≤ l1 - 1 := by clear * - hp1_def hs2_def hl2 hU1 hS1_lb hm12 hm2_ub; omega
    have hp3_le : p3_min ≤ l3 - 1 := by clear * - hp3_def hs2_def hl2 hU2 hS2_lb hm12 hm1_ub; omega
    have hnf_le_rem : n_free_h ≤ H1 + H2 - s2 := by clear * - hnf_def; omega
    have hWr_len : W_rem.length = s1f + s3f := by
      rw [hWr_perm.length_eq]
      simp only [W_rem_raw, rem_h, hosts_w, nonh_w_raw, List.length_append, List.length_take,
        List.length_drop, List.length_map, hhosts_H12, Nat.min_eq_left hnf_le_rem]
      clear * - hrem_l hhosts_H12 hnh_s2 hs2_def hnf_def hp13_le hs1f_def hs3f_def hl1 hl2 hl3 hMeq hp1_le hp3_le; omega
    have hWr_le : ∀ x ∈ W_rem, x ≤ w0 + 1 := fun x hx => by
      rcases List.mem_append.mp (hWr_perm.subset hx) with hh | hn
      · have := (hhw_le x (List.mem_of_mem_drop (List.mem_of_mem_take hh))).2; clear * - this; omega
      · rcases List.mem_map.mp hn with ⟨u, hu, rfl⟩; exact hnw_le_u u hu
    have hWr_sum_le : W_rem.sum + fh1.sum + fh3.sum + w0 ≤ U1 + U2 := by
      rw [hWr_perm.sum_eq]
      have hfh_s : fh1.sum + fh3.sum = fixed_h.sum := by have := congrArg Multiset.sum hfh_ms; simpa using this
      have h1 : (rem_h.take n_free_h).sum + fixed_h.sum = rem_h.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have h2 : (hosts_w.take s2).sum + rem_h.sum = hosts_w.sum := by
        rw [← List.sum_append, List.take_append_drop]
      simp only [W_rem_raw, List.sum_append]; clear * - hfh_s h1 h2 htot_w_sum hUsum; omega
    have hdesc_drop_sub : ∀ (b : ℕ), b ≤ W_rem.length →
        (W_rem.drop b).sum = 0 ∨ (W_rem.drop b).sum + b ≤ W_rem.sum := fun b hb => by
      by_cases h0 : (W_rem.drop b).sum = 0
      · exact Or.inl h0
      · right
        have hlt : b < W_rem.length := by
          by_contra hge; rw [List.drop_eq_nil_iff.mpr (by clear * - hge; omega)] at h0; simp at h0
        have hb1' : 1 ≤ W_rem[b]'hlt := by
          by_contra hz; push Not at hz
          have hall0 : ∀ x ∈ W_rem.drop b, x = 0 := fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
            simp only [List.getElem_drop]
            by_cases hi0 : idx = 0
            · subst hi0; simp only [add_zero]; clear * - hz; omega
            · have hlt2 : b + idx < W_rem.length := by simp only [List.length_drop] at hidx; clear * - hidx; omega
              have hpw := (List.pairwise_iff_getElem.mp hWr_pw) b (b + idx) hlt hlt2 (by clear * - hi0; omega)
              clear * - hz hpw; omega
          have hzs := List.sum_eq_zero hall0; clear * - h0 hzs; omega
        have htake_ge : b ≤ (W_rem.take b).sum := by
          have h1 : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.sum := fun L => by
            induction L with
            | nil => intro _; simp
            | cons u us ihL =>
              intro hu; simp only [List.length_cons, List.sum_cons]
              have h1' := hu u (by simp); have h2' := ihL (fun z hz => hu z (by simp [hz])); clear * - h1' h2'; omega
          have h2 := h1 (W_rem.take b) (fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
            simp only [List.getElem_take]
            have hidx_b : idx < b := by simp only [List.length_take] at hidx; clear * - hidx; omega
            have hpw := (List.pairwise_iff_getElem.mp hWr_pw) idx b (by clear * - hidx_b hlt; omega) hlt hidx_b
            clear * - hb1' hpw; omega)
          have hlt_t : (W_rem.take b).length = b := by simp only [List.length_take]; clear * - hb; omega
          rwa [hlt_t] at h2
        have htd : (W_rem.take b).sum + (W_rem.drop b).sum = W_rem.sum := by
          rw [← List.sum_append, List.take_append_drop]
        clear * - htake_ge htd; omega
    have hU2_le_s3f : U2 ≤ s3f := by clear * - hs3f_def hp3_def hs2_def hl2 hU2 hS2_lb hm12 hm1_ub; omega
    have hU1_le_s1f : U1 ≤ s1f := by clear * - hs1f_def hp1_def hs2_def hl2 hU1 hS1_lb hm12 hm2_ub; omega
    rcases list_2bin_pack_ivt W_rem (s1 := s1f) (s3 := s3f) (C1 := U1 - fh1.sum) (C3 := U2 - fh3.sum)
      (X := w0 + 1) hWr_len hWr_le
      (by rcases hdesc_drop_sub s3f (by clear * - hWr_len; omega) with h | h <;>
            (clear * - h hWr_sum_le hU2_le_s3f hfh1_s; omega))
      (by rcases hdesc_drop_sub s1f (by clear * - hWr_len; omega) with h | h <;>
            (clear * - h hWr_sum_le hU1_le_s1f hfh3_s; omega))
      (by clear * - hWr_sum_le hfh1_s hfh3_s; omega) with ⟨R1, R3, hR1_l, hR3_l, hR_ms, hR1_s, hR3_s⟩
    exact p2b_kpos_l2_ge2_gt_s2_lift r0 hr0_ne0 hc0 hl1 hl2 hl3 hMeq hF0
      (by clear * - hF1 hU1 hm1_def; omega)
      (by clear * - hF2 hU2 hm2_def; omega)
      ha_eq hdA hb_eq hrb hs_eq hch_len hc_eq hsum_ec hch_ms hH1 hH2 hS1 hS2 hUsum
      hhosts_H12 (by clear * - hnh_s2; omega)
      hnonh_odd_len hno_odd hev_ev
      (fun u hu => (hhosts_odd u hu).1) hrem_split_ms
      (by change hosts_w.sum ≤ U1 + U2; clear * - htot_w_sum hUsum; omega)
      (by rw [hfh1_l, hp1_def, hs2_def]) (by rw [hfh3_l, hp3_def, hs2_def])
      (by simpa only [fixed_h, rem_h, hosts_w, hnf_def, hp1_def, hp3_def, hs2_def, List.map_drop] using hfh_ms)
      (by simpa only [W_rem_raw, rem_h, hosts_w, nonh_w_raw, nonh_raw, hnf_def, hp1_def, hp3_def, hs2_def,
            List.map_take, List.map_drop] using hWr_perm)
      (by rw [hR1_l, hs1f_def, hp1_def, hs2_def]) (by rw [hR3_l, hs3f_def, hp3_def, hs2_def])
      (by rwa [← hs2_def, ← hp1_def]) (by rwa [← hs2_def, ← hp3_def])
      hR_ms (by clear * - hfh1_s hR1_s; omega) (by clear * - hfh3_s hR3_s; omega)

private lemma h2r1_h1_s3_uniq3_c1_eq1_kpos {d p q t s rb b₁ rc c0 : ℕ}
    {a b c : Multiset ℕ} {ec_int : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hb1 : 1 ≤ b₁)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hd_eq : 2 * rb + 1 + b₁ = d) (hrc_eq : rb = rc + s + 1)
    (hc0_ge3 : 3 ≤ c0) (hec_len : ec_int.length = rc - 1)
    (hec_le : ∀ x ∈ ec_int, x ≤ (c0 - 3) + 1)
    (hc_eq_ec : c = c0 ::ₘ (ec_int.map (· + 2) : Multiset ℕ) + {1})
    (hsum_ec : (c0 - 3) + ec_int.sum = b₁ + 2 * s + 1)
    (hpar_nodd : ((c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length) % 2 = (b₁ + 1) % 2)
    (hodd_gt : ¬ (c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length ≤ b₁ + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let n_odd := (c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length
  let k := (n_odd - (b₁ + 1)) / 2
  have hk1 : 1 ≤ k := by dsimp only [k, n_odd]; clear * - hpar_nodd hodd_gt; omega
  have hnodd_eq : n_odd = b₁ + 1 + 2 * k := by dsimp only [k, n_odd]; clear * - hpar_nodd hodd_gt; omega
  let odds_asc := (ec_int.filter (fun x => x % 2 == 1)).mergeSort (· ≤ ·)
  let evens := ec_int.filter (fun x => !(x % 2 == 1))
  have hodds_perm : odds_asc.Perm (ec_int.filter (fun x => x % 2 == 1)) := List.mergeSort_perm _ _
  have hodds_pw : List.Pairwise (· ≤ ·) odds_asc := list_mergeSort_le_pairwise _
  have hodds_len : odds_asc.length = (ec_int.filter (fun x => x % 2 == 1)).length :=
    hodds_perm.length_eq
  have hk_le_odds : k ≤ odds_asc.length := by dsimp only [n_odd] at hnodd_eq; clear * - hnodd_eq hodds_len hb1; omega
  let pop_odd := (odds_asc.take k).reverse
  let keep_odd := odds_asc.drop k
  let rem_int := (keep_odd ++ evens).mergeSort (· ≥ ·)
  let chains := pop_odd.map (fun u => (u + 1) / 2)
  let M := rc - k
  have hpop_len : pop_odd.length = k := by simp [pop_odd, hk_le_odds]
  have hpop_pw : List.Pairwise (· ≥ ·) pop_odd := List.pairwise_reverse.mpr hodds_pw.take
  have hch_len : chains.length = k := by simp [chains, hpop_len]
  have hch_pw : List.Pairwise (· ≥ ·) chains :=
    hpop_pw.map (fun u => (u + 1) / 2) (fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right h 1))
  have hpop_odd : ∀ u ∈ pop_odd, u % 2 = 1 := fun u hu => by
    simpa using (List.mem_filter.mp (hodds_perm.subset (List.mem_of_mem_take (List.mem_reverse.mp hu)))).2
  have hch_pos : ∀ x ∈ chains, 1 ≤ x := fun x hx => by
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hpop_odd u hu; omega
  have hch_ne : chains ≠ [] := by intro h; rw [h] at hch_len; simp at hch_len; clear * - hk1 hch_len; omega
  let lp_max := chains[0]'(by clear * - hch_len hk1; omega)
  have hch_le : ∀ x ∈ chains, x ≤ lp_max := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hch_pw) 0 i (by clear * - hch_len hk1; omega) hi (by omega)
  have hrem_perm : rem_int.Perm (keep_odd ++ evens) := List.mergeSort_perm _ _
  have hrem_pw : List.Pairwise (· ≥ ·) rem_int := list_mergeSort_ge_pairwise _
  have hec_split_ms : (pop_odd : Multiset ℕ) + (rem_int : Multiset ℕ) = (ec_int : Multiset ℕ) := by
    have h1 : (pop_odd : Multiset ℕ) + (keep_odd : Multiset ℕ) = (odds_asc : Multiset ℕ) :=
      Multiset.coe_eq_coe.mpr (((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop]))
    have h2 : (ec_int.filter (fun x => x % 2 == 1) : Multiset ℕ) +
        (ec_int.filter (fun x => !(x % 2 == 1)) : Multiset ℕ) = (ec_int : Multiset ℕ) := by
      have hp_gen : ∀ L : List ℕ, (L.filter (fun x => x % 2 == 1) ++
          L.filter (fun x => !(x % 2 == 1))).Perm L := fun L => by
        induction L with
        | nil => simp
        | cons u us ih =>
          simp only [List.filter_cons]
          cases hu : (u % 2 == 1)
          · simp; exact List.perm_middle.trans (ih.cons u)
          · simp; exact ih
      exact Multiset.coe_eq_coe.mpr (hp_gen ec_int)
    rw [Multiset.coe_eq_coe.mpr hrem_perm, ← Multiset.coe_add, ← add_assoc, h1,
      Multiset.coe_eq_coe.mpr hodds_perm]
    exact h2
  have hM3 : 3 ≤ M := by
    have hle_rc : (ec_int.filter (fun x => x % 2 == 1)).length ≤ rc - 1 := by
      have := List.length_filter_le (fun x : ℕ => x % 2 == 1) ec_int; clear * - this hec_len; omega
    dsimp only [M, n_odd] at hnodd_eq ⊢; clear * - hle_rc hnodd_eq hb1 hk1; omega
  have hrem_len : rem_int.length = M - 1 := by
    have := congrArg Multiset.card hec_split_ms
    simp only [Multiset.card_add, Multiset.coe_card, hpop_len, hec_len] at this
    dsimp only [M] at hM3 ⊢; clear * - this hM3; omega
  have hrem_le : ∀ x ∈ rem_int, x ≤ (c0 - 3) + 1 := fun x hx =>
    hec_le x (by
      have hm : x ∈ (ec_int : Multiset ℕ) := by
        rw [← hec_split_ms]; exact Multiset.mem_add.mpr (Or.inr (by simpa using hx))
      simpa using hm)
  have hrem_odd_eq : (c0 - 3) % 2 + (rem_int.filter (fun x => x % 2 == 1)).length = b₁ + 1 + k := by
    rw [(hrem_perm.filter _).length_eq, List.filter_append, List.length_append]
    have ho' : keep_odd.filter (fun x => x % 2 == 1) = keep_odd :=
      List.filter_eq_self.mpr (fun u hu => (List.mem_filter.mp (hodds_perm.subset (List.mem_of_mem_drop hu))).2)
    have he' : evens.filter (fun x => x % 2 == 1) = [] :=
      List.filter_eq_nil_iff.mpr (fun u hu => by have := (List.mem_filter.mp hu).2; simp at this ⊢; exact this)
    rw [ho', he']; simp only [keep_odd, List.length_drop, hodds_len, List.length_nil, add_zero]
    dsimp only [n_odd] at hnodd_eq; clear * - hnodd_eq hk1 hb1; omega
  have hrem_odd_ge : ∀ x ∈ rem_int, x % 2 = 1 → 2 * lp_max - 1 ≤ x := by
    intro x hx hxo
    have hx_ko : x ∈ keep_odd := by
      rcases List.mem_append.mp (hrem_perm.subset hx) with hk' | he'
      · exact hk'
      · have := (List.mem_filter.mp he').2; simp [hxo] at this
    have hpop0_eq : pop_odd[0]'(by clear * - hpop_len hk1; omega) = odds_asc[k - 1]'(by clear * - hk_le_odds hk1; omega) := by
      simp [pop_odd, List.getElem_reverse, List.getElem_take, Nat.min_eq_left hk_le_odds]
    have hlp_eq : lp_max = (odds_asc[k - 1]'(by clear * - hk_le_odds hk1; omega) + 1) / 2 := by
      simp [lp_max, chains, hpop0_eq]
    have hu_odd : (odds_asc[k - 1]'(by clear * - hk_le_odds hk1; omega)) % 2 = 1 := by
      have := hpop_odd (pop_odd[0]'(by clear * - hpop_len hk1; omega)) (List.getElem_mem _); rwa [hpop0_eq] at this
    rcases List.mem_iff_getElem.mp hx_ko with ⟨j, hj, rfl⟩
    simp only [keep_odd, List.getElem_drop]
    have hle' := (List.pairwise_iff_getElem.mp hodds_pw) (k - 1) (k + j) (by clear * - hk_le_odds hk1; omega)
      (by simp [keep_odd] at hj; clear * - hj; omega) (by clear * - hk1; omega)
    clear * - hlp_eq hu_odd hle'; omega
  have hpop_sum_eq : pop_odd.sum + k = 2 * chains.sum := by
    have : ∀ L : List ℕ, (∀ u ∈ L, u % 2 = 1) →
        L.sum + L.length = 2 * (L.map (fun u => (u + 1) / 2)).sum := fun L => by
      induction L with
      | nil => intro _; simp
      | cons u us ihL =>
        intro ho'; have hu := ho' u (by simp); have hr := ihL (fun z hz => ho' z (by simp [hz]))
        simp only [List.sum_cons, List.length_cons, List.map_cons]; omega
    have := this pop_odd hpop_odd; rwa [hpop_len] at this
  have hrem_odd_sum_lb : (c0 - 3) + rem_int.sum ≥ (b₁ + 1 + k) * (2 * lp_max - 1) := by
    have h1 : (rem_int.filter (fun x => x % 2 == 1)).length * (2 * lp_max - 1) ≤ rem_int.sum := by
      have : ∀ L : List ℕ, (∀ x ∈ L, x % 2 = 1 → 2 * lp_max - 1 ≤ x) →
          (L.filter (fun x => x % 2 == 1)).length * (2 * lp_max - 1) ≤ L.sum := fun L => by
        induction L with
        | nil => intro _; simp
        | cons u us ihL =>
          intro hge; simp only [List.filter_cons, List.sum_cons]
          by_cases hu : u % 2 = 1
          · simp only [hu, beq_self_eq_true, ↓reduceIte, List.length_cons, Nat.add_mul, one_mul]
            have := hge u (by simp) hu; have := ihL (fun z hz => hge z (by simp [hz])); omega
          · have hf : (u % 2 == 1) = false := by simp; omega
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have := ihL (fun z hz => hge z (by simp [hz])); omega
      exact this rem_int hrem_odd_ge
    have hc0_lb : (c0 - 3) % 2 * (2 * lp_max - 1) ≤ c0 - 3 := by
      have hne_ko : keep_odd ≠ [] := by
        intro h; have := congrArg List.length h; simp [keep_odd, hodds_len] at this
        dsimp only [n_odd] at hnodd_eq; clear * - this hnodd_eq hb1 hk1; omega
      rcases List.exists_mem_of_ne_nil _ hne_ko with ⟨u, hu⟩
      have hu_r : u ∈ rem_int := hrem_perm.symm.subset (List.mem_append_left _ hu)
      have hu_o : u % 2 = 1 := by simpa using (List.mem_filter.mp (hodds_perm.subset (List.mem_of_mem_drop hu))).2
      have hu_ge := hrem_odd_ge u hu_r hu_o
      have hu_le := hrem_le u hu_r
      by_cases ho : (c0 - 3) % 2 = 1
      · rw [ho]; clear * - hu_o hu_ge hu_le ho; omega
      · have ho0 : (c0 - 3) % 2 = 0 := by clear * - ho; omega
        rw [ho0]; simp
    rw [← hrem_odd_eq, Nat.add_mul]; clear * - h1 hc0_lb; omega
  have hpop_rem_sum : pop_odd.sum + rem_int.sum = ec_int.sum := by
    have := congrArg Multiset.sum hec_split_ms; simpa using this
  have hlp1 : 1 ≤ lp_max := hch_pos lp_max (List.getElem_mem _)
  have h2lp : 2 * lp_max - 1 = 2 * (lp_max - 1) + 1 := by clear * - hlp1; omega
  have hlb2 : (b₁ + 1 + k) * (2 * (lp_max - 1) + 1) ≤ (c0 - 3) + rem_int.sum := by
    rwa [h2lp] at hrem_odd_sum_lb
  have hlb_lin : b₁ + 1 + k ≤ (c0 - 3) + rem_int.sum :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) hlb2
  have hch_sum_le : chains.sum ≤ s := by
    clear * - hlb_lin hpop_sum_eq hpop_rem_sum hsum_ec; omega
  let sr := s - chains.sum
  have hsum_ec_rem : (c0 - 3) + rem_int.sum = b₁ + 2 * sr + 1 + k := by
    dsimp only [sr]; clear * - hsum_ec hpop_rem_sum hpop_sum_eq hch_sum_le; omega
  have hsr_lb : 3 * (lp_max - 1) ≤ sr := by
    have h3 : 3 * (2 * (lp_max - 1)) ≤ (b₁ + 1 + k) * (2 * (lp_max - 1)) :=
      Nat.mul_le_mul_right _ (by clear * - hb1 hk1; omega)
    rw [Nat.mul_add, Nat.mul_one] at hlb2
    clear * - h3 hlb2 hsum_ec_rem; omega
  have hc_eq_pop : c = c0 ::ₘ (rem_int.map (· + 2) : Multiset ℕ) +
      (chains.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + {1} := by
    have hpm : pop_odd.map (· + 2) = chains.map (fun lp => 1 + 2 * lp) := by
      simp only [chains, List.map_map]
      apply List.map_congr_left; intro u hu; have := hpop_odd u hu; simp; omega
    have hm := congrArg (Multiset.map (· + 2)) hec_split_ms
    simp only [Multiset.map_add, Multiset.map_coe, hpm] at hm
    rw [hc_eq_ec, ← hm]; simp only [← Multiset.singleton_add]; abel
  -- Dispatch: `3A` vs `sr = 0 ∧ b₁ = 1` vs `t ≥ M ∧ sr + b₁ ≥ 2` vs `t < M ∧ sr + b₁ ≥ 2`!
  by_cases h3A : p + q - 1 ≤ M ∧ p + q - 1 ≤ t
  · exact h2r1_h1_s3_uniq3_c1_eq1_3A (sr := sr) hp2 hq3 h3A.2 h3A.1 hb1 hc0_ge3 ha_eq hdA hb_eq
      (by dsimp only [M] at hM3 ⊢; clear * - hrc_eq hch_len hM3; omega)
      (by dsimp only [sr]; clear * - hch_sum_le; omega) hrem_len hrem_pw hrem_le hc_eq_pop
      (by rw [hch_len]; exact hsum_ec_rem)
      (by rw [hch_len, hrem_odd_eq]) (Or.inr (by rw [hch_len, hrem_odd_eq])) hd_eq
  · by_cases hsr0_b1 : sr = 0 ∧ b₁ = 1
    · rcases hsr0_b1 with ⟨hsr0, hb1_1⟩
      have hlp_eq1 : lp_max = 1 := by clear * - hsr_lb hsr0 hlp1; omega
      have hch_rep : chains = List.replicate k 1 := by
        apply List.ext_getElem
        · simp [hch_len]
        · intro i hi1 hi2
          have h1 := hch_pos (chains[i]'hi1) (List.getElem_mem hi1)
          have h2 := hch_le (chains[i]'hi1) (List.getElem_mem hi1)
          simp only [List.getElem_replicate]; clear * - h1 h2 hlp_eq1; omega
      have hs_eq_k : s = k := by
        have hcs : chains.sum = k := by rw [hch_rep]; simp
        dsimp only [sr] at hsr0; clear * - hcs hsr0 hch_sum_le; omega
      subst hb1_1
      exact p2b_3B_kpos_sr0_b1_1 hp2 hpq hq3 hqt hM3 hk1 hc0_ge3 h3A ha_eq hdA hb_eq
        (by dsimp only [M] at hM3 ⊢; clear * - hrc_eq hM3; omega) (by clear * - hd_eq; omega)
        hch_rep hs_eq_k hrem_len hc_eq_pop
        (by clear * - hsum_ec_rem hsr0; omega) (by clear * - hrem_odd_eq; omega)
    · have hsrb1 : 2 ≤ sr + b₁ := by clear * - hb1 hsr0_b1; omega
      by_cases htM : M ≤ t
      · exact p2b_kpos_l2_eq1 hp2 hpq hq3 hqt htM hM3 hb1 hsrb1 hk1 hc0_ge3
          (by clear * - h3A htM; omega) ha_eq hdA hb_eq
          (by dsimp only [M] at hM3 ⊢; clear * - hrc_eq hM3; omega) hd_eq
          hch_len hch_pw hch_pos hch_le (by dsimp only [sr]; clear * - hch_sum_le; omega)
          hrem_len hrem_le hrem_odd_ge hc_eq_pop hsum_ec_rem hrem_odd_eq hsr_lb
      · exact p2b_kpos_l2_ge2 hp2 hpq hq3 hqt (by clear * - htM; omega) hM3 hb1 hsrb1 hk1 hc0_ge3
          (by clear * - h3A htM; omega) ha_eq hdA hb_eq
          (by dsimp only [M] at hM3 ⊢; clear * - hrc_eq hM3; omega) hd_eq
          hch_len hch_pw hch_pos hch_le (by dsimp only [sr]; clear * - hch_sum_le; omega)
          hrem_len hrem_le hrem_odd_ge hc_eq_pop hsum_ec_rem hrem_odd_eq hsr_lb

private lemma h2r1_h1_s3_uniq3_c1_eq1 {d p q t s rb b₁ : ℕ} {a b c : Multiset ℕ}
    (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (heuler : a.card + b.card + c.card = d + 2)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1)
    (hdA : p + q + t + s = d)
    (hrb3 : 3 ≤ rb) (hb1 : 1 ≤ b₁)
    (hb_eq : b = 3 ::ₘ Multiset.replicate (rb - 1) 2 + Multiset.replicate b₁ 1)
    (hcr3 : 3 ≤ (c.filter (2 ≤ ·)).card) (hc1_eq1 : c.count 1 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have _ := ha
  have hd_eq : 2 * rb + 1 + b₁ = d := by
    have hs := hb.2.1; rw [hb_eq] at hs
    simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    clear * - hs hrb3; omega
  have hb_card : b.card = rb + b₁ := by rw [hb_eq]; simp; clear * - hrb3; omega
  have ha_card : a.card = s + 3 := by rw [ha_eq]; simp
  let c_ge2 := c.filter (2 ≤ ·)
  let rc := c_ge2.card
  have hrc3 : 3 ≤ rc := hcr3
  have hc_split : c = c_ge2 + {1} := by
    have hsp := (Multiset.filter_add_not (2 ≤ ·) c).symm
    have hnot : c.filter (fun y => ¬ 2 ≤ y) = {1} := by
      apply Multiset.ext.mpr; intro m
      rw [Multiset.count_filter, Multiset.count_singleton]
      by_cases hm : m = 1
      · subst hm; simp [hc1_eq1]
      · simp only [hm, ↓reduceIte, ite_eq_right_iff]
        intro hle; exact Multiset.count_eq_zero.mpr (fun hmc => by have := hc.1 m hmc; omega)
    rw [hsp, hnot]
  have hc_card : c.card = rc + 1 := by rw [hc_split]; simp [rc]
  have hrc_eq : rb = rc + s + 1 := by clear * - heuler ha_card hb_card hc_card hd_eq; omega
  have hc_ge2_sum : c_ge2.sum = d - 1 := by
    have := congrArg Multiset.sum hc_split; rw [hc.2.1] at this; simp at this; clear * - this hd_eq; omega
  -- Sort `c_ge2` descending: `c_list = c0 :: c_tail`!
  rcases Quotient.exists_rep c_ge2 with ⟨c_raw, hc_raw⟩
  let c_list := c_raw.mergeSort (· ≥ ·)
  have hcl_ms : (c_list : Multiset ℕ) = c_ge2 := by
    rw [← hc_raw]; exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)
  have hcl_pw : List.Pairwise (· ≥ ·) c_list := list_mergeSort_ge_pairwise c_raw
  have hcl_len : c_list.length = rc := by have := congrArg Multiset.card hcl_ms; simpa using this
  have hcl_ge2 : ∀ y ∈ c_list, 2 ≤ y := fun y hy => by
    have : y ∈ c_ge2 := by rw [← hcl_ms]; simpa using hy
    exact (Multiset.mem_filter.mp this).2
  cases hcl_eq : c_list with
  | nil => rw [hcl_eq] at hcl_len; simp at hcl_len; clear * - hcl_len hrc3; omega
  | cons c0 c_tail =>
    have hct_len : c_tail.length = rc - 1 := by rw [hcl_eq] at hcl_len; simp at hcl_len; clear * - hcl_len hrc3; omega
    have hct_pw : List.Pairwise (· ≥ ·) c_tail := by rw [hcl_eq] at hcl_pw; exact (List.pairwise_cons.mp hcl_pw).2
    have hct_le_c0 : ∀ y ∈ c_tail, y ≤ c0 := by rw [hcl_eq] at hcl_pw; exact (List.pairwise_cons.mp hcl_pw).1
    have hct_ge2 : ∀ y ∈ c_tail, 2 ≤ y := fun y hy => hcl_ge2 y (by rw [hcl_eq]; simp [hy])
    have hc0_ge3 : 3 ≤ c0 := by
      by_contra hlt
      have hall2 : ∀ y ∈ c_list, y = 2 := fun y hy => by
        have h2 := hcl_ge2 y hy
        rw [hcl_eq] at hy
        rcases List.mem_cons.mp hy with rfl | hyt
        · omega
        · have := hct_le_c0 y hyt; omega
      have hsum2 : c_list.sum = 2 * rc := by
        have : ∀ L : List ℕ, (∀ y ∈ L, y = 2) → L.sum = 2 * L.length := fun L => by
          induction L with
          | nil => intro _; simp
          | cons u us ihL => intro h; simp [h u (by simp), ihL (fun z hz => h z (by simp [hz]))]; omega
        rw [this c_list hall2, hcl_len]
      have hcs := congrArg Multiset.sum hcl_ms
      rw [hc_ge2_sum, Multiset.sum_coe, hsum2] at hcs
      clear * - hcs hd_eq hrc_eq hrc3 hs1 hb1; omega
    let ec_int := c_tail.map (· - 2)
    have hec_len : ec_int.length = rc - 1 := by simp [ec_int, hct_len]
    have hec_pw : List.Pairwise (· ≥ ·) ec_int :=
      hct_pw.map (· - 2) (fun _ _ h => Nat.sub_le_sub_right h 2)
    have hec_le : ∀ x ∈ ec_int, x ≤ (c0 - 3) + 1 := fun x hx => by
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have := hct_le_c0 y hy; omega
    have hc_eq_ec : c = c0 ::ₘ (ec_int.map (· + 2) : Multiset ℕ) + {1} := by
      have hmap : ec_int.map (· + 2) = c_tail := by
        simp only [ec_int, List.map_map]
        have : List.map ((· + 2) ∘ (· - 2)) c_tail = c_tail.map id :=
          List.map_congr_left (fun y hy => by have := hct_ge2 y hy; simp; omega)
        simpa using this
      rw [hc_split, ← hcl_ms, hcl_eq, hmap]; rfl
    have hsum_ec : (c0 - 3) + ec_int.sum = b₁ + 2 * s + 1 := by
      have h1 : c0 + (ec_int.map (· + 2)).sum = d - 1 := by
        have hcs := congrArg Multiset.sum hc_eq_ec
        rw [hc.2.1] at hcs
        simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_coe, Multiset.sum_singleton] at hcs
        clear * - hcs hd_eq; omega
      have h2 : (ec_int.map (· + 2)).sum = ec_int.sum + 2 * (rc - 1) := by
        have : ∀ L : List ℕ, (L.map (· + 2)).sum = L.sum + 2 * L.length := fun L => by
          induction L with | nil => simp | cons u us ih => simp [ih]; omega
        rw [this ec_int, hec_len]
      clear * - h1 h2 hd_eq hrc_eq hrc3 hc0_ge3; omega
    -- Parity count & dispatch `k = 0` vs `k ≥ 1`!
    let n_odd := (c0 - 3) % 2 + (ec_int.filter (fun x => x % 2 == 1)).length
    have hpar_nodd : n_odd % 2 = (b₁ + 1) % 2 := by
      have hp : ∀ L : List ℕ, L.sum % 2 = (L.filter (fun x => x % 2 == 1)).length % 2 := fun L => by
        induction L with
        | nil => simp
        | cons u us ih =>
          simp only [List.sum_cons, List.filter_cons]
          by_cases hu : u % 2 = 1
          · simp [hu]; omega
          · have hf : (u % 2 == 1) = false := by simp; omega
            simp [hf]; omega
      have := hp ec_int; dsimp only [n_odd]; clear * - this hsum_ec; omega
    by_cases hodd_le : n_odd ≤ b₁ + 1
    · -- `k = 0`: dispatch to `3A` or `3B_k0`!
      by_cases h3A : p + q - 1 ≤ rc ∧ p + q - 1 ≤ t
      · exact h2r1_h1_s3_uniq3_c1_eq1_3A (chains := []) (rem_int := ec_int) (sr := s)
          hp2 hq3 h3A.2 h3A.1 hb1 hc0_ge3 ha_eq hdA hb_eq (by simp [hrc_eq]) (by simp)
          hec_len hec_pw hec_le (by simpa using hc_eq_ec) (by simpa using hsum_ec)
          (by simpa [n_odd] using hodd_le) (Or.inl rfl) hd_eq
      · exact h2r1_h1_s3_uniq3_c1_eq1_3B_k0 hp2 hpq hq3 hqt hs1 hcr3 hb1 hc0_ge3 h3A
          ha_eq hdA hb_eq hrc_eq hd_eq hec_len hec_pw hec_le hc_eq_ec hsum_ec hodd_le
    · exact h2r1_h1_s3_uniq3_c1_eq1_kpos hp2 hpq hq3 hqt ha_eq hdA hb1 hb_eq hd_eq hrc_eq
        hc0_ge3 hec_len hec_le hc_eq_ec hsum_ec hpar_nodd hodd_le

private def h22_insertNatDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | hd :: tl => if x ≥ hd then x :: hd :: tl else hd :: h22_insertNatDesc x tl

private def h22_sortNatDesc : List ℕ → List ℕ
  | [] => []
  | x :: tl => h22_insertNatDesc x (h22_sortNatDesc tl)

private lemma h22_insertNatDesc_props (x : ℕ) (L : List ℕ) (hpw : List.Pairwise (· ≥ ·) L) :
    (h22_insertNatDesc x L).length = L.length + 1 ∧
    ((h22_insertNatDesc x L : Multiset ℕ) = x ::ₘ (L : Multiset ℕ)) ∧
    List.Pairwise (· ≥ ·) (h22_insertNatDesc x L) := by
  induction L with
  | nil => simp [h22_insertNatDesc]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    rcases ih htl with ⟨hlen, hms, hpw'⟩
    simp only [h22_insertNatDesc]
    split_ifs with h
    · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · exact le_trans (hhd z hzt) h
    · refine ⟨by simp [hlen], by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap], List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (h22_insertNatDesc x tl : Multiset ℕ) := Multiset.mem_coe.mpr hz
      rw [hms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma h22_sortNatDesc_props (L : List ℕ) :
    (h22_sortNatDesc L).length = L.length ∧
    ((h22_sortNatDesc L : Multiset ℕ) = (L : Multiset ℕ)) ∧
    List.Pairwise (· ≥ ·) (h22_sortNatDesc L) := by
  induction L with
  | nil => simp [h22_sortNatDesc]
  | cons x tl ih =>
    rcases ih with ⟨hlen, hms, hpw⟩
    rcases h22_insertNatDesc_props x (h22_sortNatDesc tl) hpw with ⟨h1, h2, h3⟩
    exact ⟨by simp [h22_sortNatDesc, h1, hlen], by simp [h22_sortNatDesc, h2, hms], h3⟩

private lemma h22_branch_to_desc {d : ℕ} {m : Multiset ℕ} (hm : Branch d m) :
    ∃ (L : List ℕ),
      L.length = (m.filter (2 ≤ ·)).card ∧ List.Pairwise (· ≥ ·) L ∧ (∀ x ∈ L, 2 ≤ x) ∧
      (L : Multiset ℕ) = m.filter (2 ≤ ·) ∧
      m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 ∧
      L.sum + m.count 1 = d ∧ m.card = L.length + m.count 1 := by
  rcases Quotient.exists_rep (m.filter (2 ≤ ·)) with ⟨raw, hraw⟩
  let L := h22_sortNatDesc raw
  rcases h22_sortNatDesc_props raw with ⟨hlen, hms, hpw⟩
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

private lemma h2_r1_h2_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro d _ a b c ha hb hc ha4 heuler har3 hbr3 hcr3 ha2le1 ⟨h1b, _⟩ hble3 hbc3 hc1_1
  rcases h22_branch_to_desc ha with ⟨aL, haL_len, haL_pw, haL_ge2, _, ha_split, haL_sum, ha_card⟩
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
  have hb_eq : b = 3 ::ₘ Multiset.replicate ((b.filter (2 ≤ ·)).card - 1) 2 + Multiset.replicate (b.count 1) 1 := by
    have hm2_eq : b.count 2 = (b.filter (2 ≤ ·)).card - 1 := by
      have h1 : b.filter (2 ≤ ·) = 3 ::ₘ Multiset.replicate (b.count 2) 2 := by
        apply Multiset.ext.mpr; intro k
        rw [Multiset.count_filter, Multiset.count_cons, Multiset.count_replicate]
        by_cases hk3 : k = 3
        · subst hk3; simp [hbc3]
        · by_cases hk2 : k = 2
          · subst hk2; simp
          · simp [hk3, Ne.symm hk2]; intro h2 hkm; have := hble3 k hkm; omega
      have := congrArg Multiset.card h1; simp at this; omega
    rw [← hm2_eq]; apply Multiset.ext.mpr; intro k
    rw [Multiset.count_add, Multiset.count_cons, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hk3 : k = 3
    · subst hk3; simp [hbc3]
    · by_cases hk2 : k = 2
      · subst hk2; simp
      · by_cases hk1 : k = 1
        · subst hk1; simp
        · simp [hk3, Ne.symm hk2, Ne.symm hk1]; intro hkm; have h1 := hb.1 k hkm; have h3 := hble3 k hkm; omega
  exact h2r1_h1_s3_uniq3_c1_eq1 ha hb hc heuler hp2 hpq hq3 hqt hs1 ha_eq hdA hbr3
    (Multiset.count_pos.mpr h1b) hb_eq hcr3 hc1_1

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2.h2_r1_h2_main
