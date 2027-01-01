import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Higher-genus h = 1 Zieve conjecture (r(a) = 3, count 3 = 1, both const+1, 1 notin b or 1 notin c)
-- Credit: @pokemonlover1234
--
-- Proves H3.R1.H1: h = 1, d >= 12, r(a) = 3 with a = {p, q, 3, 1^{sA}} (4 <= q <= p, 7 <= p),
-- and both b and c const+1 multisets (b = {W^{mB}, 1^{sB}}, c = {V^{mC}, 1^{sC}}, W + V >= 7).
-- Architecture:
-- 1. Shared f2 = 3 Chain2Hub, M1_f3, 2Cycle+Tail (2CT_W3), and Triangle3Tree (Tri3) gluing engines
-- plus universal sA = 0 Bowtie (OrthoBTPred) eliminators.
-- 2. Positive-ones regimes (sB >= 1, sC >= 1, WLOG W <= V):
-- - sA >= 1, sB >= 2, sC >= 2: 1D discrete IVT on c1MinK/c1MaxK via C2H_2121 (q-then-p fallback).
-- - sB = sC = 1: closed-form W = V / M1_f3 / C2H_W1 / Tri3_35 solver.
-- - sB = 2, sC = 1 and sB = 1, sC = 2 (all sA >= 0): exact divmod C2H_2121 solver.
-- - sA >= 1, (sB >= 3, sC = 1) and (sB = 1, sC >= 3): unified delta = 3 IVT on star3C / 2121.
-- - sA = 0 (both >= 2, sB >= 3 with sC = 1, W = 3 with sB <= 3): direct C2H/M1/2CT_W3 + BT killers.
-- 3. One-zero regime (sB = 0 or sC = 0): h3_c1_ivt_oneZero, star3C/star3B/starB/W1 Chain2Hub,
-- Tri3, M1_f3, and BT eliminators.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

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

/-! ## Section 1: Shared `f₂ = 3` Engines, `M₂` Atoms, and `H3` Structural Helpers -/

private lemma h3_cons2_eq_rep2 (x : ℕ) (M : Multiset ℕ) :
    x ::ₘ x ::ₘ M = Multiset.replicate 2 x + M := by
  simp [Multiset.replicate_succ]

private lemma h3_cons3_eq_rep3 (x : ℕ) (M : Multiset ℕ) :
    x ::ₘ x ::ₘ x ::ₘ M = Multiset.replicate 3 x + M := by
  simp [Multiset.replicate_succ]

private lemma h3_singleton_eq_rep1 (x : ℕ) :
    ({x} : Multiset ℕ) = Multiset.replicate 1 x := rfl

private lemma h3_pair_eq_rep2 (x : ℕ) :
    ({x, x} : Multiset ℕ) = Multiset.replicate 2 x := rfl

private lemma h3_mul_sub1_add (a b : ℕ) (hb : 1 ≤ b) : a * (b - 1) + a = a * b := by
  rw [← mul_add_one, Nat.sub_add_cancel hb]

private lemma h3_sub1_mul_add (a b : ℕ) (ha : 1 ≤ a) : (a - 1) * b + b = a * b := by
  rw [← add_one_mul, Nat.sub_add_cancel ha]

private lemma h3_sub2_mul_add2 (a b : ℕ) (ha : 2 ≤ a) : (a - 2) * b + 2 * b = a * b := by
  rw [← add_mul, Nat.sub_add_cancel ha]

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

/-- Swap `b` and `c` inside the `OrthoBTPred` hypothesis of `H3`. -/
private lemma h3_bt_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (hbt : ¬(∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, b, c} ∧
      B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
      ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
      f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
      ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
      let sub (X : Multiset ℕ) f x y e r :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
       if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
       else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
      sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧
      ok (B - B1) g2 b1 b2 e2 (A.count 1 - s))) :
    ¬(∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, c, b} ∧
      B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
      ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
      f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
      ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
      let sub (X : Multiset ℕ) f x y e r :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
       if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
       else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
      sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧
      ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) := by
  intro ⟨A, B, C, B1, hT, hrest⟩
  apply hbt
  refine ⟨A, B, C, B1, ?_, hrest⟩
  rw [hT]
  change a ::ₘ c ::ₘ b ::ₘ 0 = a ::ₘ b ::ₘ c ::ₘ 0
  congr 1; exact Multiset.cons_swap c b 0

/-- Universal `Chain2Hub` driver for `f₂ = 3` (`A = {f₀, f₁, 3, 1^{sA}}`) with arbitrary
    `M₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂` (`B₂'.card + C₂'.card = 2`)
    and `const+1` on both `B` and `C`. -/
private lemma h3_c2h_f3_const1_both
    {d f₀ f₁ sA W V w₂ v₂ d₂ mB sB_av mC sC_av rB rC d₀ a₀ b₀ w₀ c₀ e₀ v₀ : ℕ}
    {B₂' C₂' : Multiset ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V)
    (hd₂_ge3 : 3 ≤ d₂) (hd₂_le : d₂ ≤ 3 + sA)
    (hw₂_lt : w₂ < W) (hv₂_lt : v₂ < V)
    (hwv₁' : 3 ≤ (W - w₂) + (V - v₂))
    (hM₂_card : B₂'.card + C₂'.card = 2)
    (hM₂_bs : w₂ + B₂'.sum = d₂) (hM₂_cs : v₂ + C₂'.sum = d₂)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ B₂') (v₂ ::ₘ C₂') w₂ v₂)
    (hcard : mB + sB_av + mC + sC_av + rB + rC = f₀ + f₁ - 6)
    (hbsum : mB * W + sB_av + rB + W + W + B₂'.sum = d)
    (hcsum : mC * V + sC_av + rC + V + V + C₂'.sum = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ d - d₂ - f₁)
    (ha₀_le : a₀ ≤ mB) (hb₀_le : b₀ ≤ sB_av)
    (hc₀_le : c₀ ≤ mC) (he₀_le : e₀ ≤ sC_av)
    (hk0 : a₀ + b₀ + c₀ + e₀ = f₀ - 3)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W) (hd₀_B : a₀ * W + b₀ + w₀ = d₀)
    (hv₀1 : 1 ≤ v₀) (hv₀_lt : v₀ < V) (hd₀_C : c₀ * V + e₀ + v₀ = d₀)
    (hwv₀ : 3 ≤ w₀ + v₀) (hwv₁ : 3 ≤ (W - w₀) + (V - v₀))
    (hm1_ok :
      1 ≤ (sB_av - b₀) + (sC_av - e₀) + rB + rC ∨
      ((W - w₀) + 1 = V - v₀ ∧ (W - w₀) - 1 ≤ (d - d₀ - d₂) - f₁) ∨
      ((V - v₀) + 1 = W - w₀ ∧ (V - v₀) - 1 ≤ (d - d₀ - d₂) - f₁) ∨
      ((W - w₂) + 1 = V - v₂ ∧ (W - w₂) - 1 ≤ (d - d₀ - d₂) - f₁) ∨
      ((V - v₂) + 1 = W - w₂ ∧ (V - v₂) - 1 ≤ (d - d₀ - d₂) - f₁) ∨
      (W - w₀ ≠ V - v₀ ∧ W - w₂ ≠ V - v₂ ∧
        (min (W - w₀) (V - v₀) - 1) + (min (W - w₂) (V - v₂) - 1) ≤ (d - d₀ - d₂) - f₁ ∧
        (W - w₀ < V - v₀ → W - w₂ < V - v₂ → a₀ < mB ∨ c₀ = mC) ∧
        (V - v₀ < W - w₀ → V - v₂ < W - w₂ → c₀ < mC ∨ a₀ = mB) ∧
        (Multiset.replicate (mB - a₀) W + Multiset.replicate (mC - c₀) V +
          {if W - w₀ < V - v₀ then (V - v₀) - (W - w₀) else (W - w₀) - (V - v₀),
            if W - w₂ < V - v₂ then (V - v₂) - (W - w₂) else (W - w₂) - (V - v₂)}).gcd * (f₁ - 2) ≤
          (d - d₀ - d₂) - min (W - w₀) (V - v₀) - min (W - w₂) (V - v₂))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = W ::ₘ W ::ₘ (Multiset.replicate mB W + Multiset.replicate (sB_av + rB) 1 + B₂') ∧
      fullCycleType z = V ::ₘ V ::ₘ (Multiset.replicate mC V + Multiset.replicate (sC_av + rC) 1 + C₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁ := d - d₀ - d₂
  have hd_sum : d₀ + d₁ + d₂ = d := by clear * - hd₀_lo hd₀_hi hf₀3 hf₁3; omega
  set B₀' := Multiset.replicate a₀ W + Multiset.replicate b₀ 1
  set C₀' := Multiset.replicate c₀ V + Multiset.replicate e₀ 1
  set B₁' := Multiset.replicate (mB - a₀) W + Multiset.replicate (sB_av - b₀ + rB) 1
  set C₁' := Multiset.replicate (mC - c₀) V + Multiset.replicate (sC_av - e₀ + rC) 1
  have hB₀'_pos : ∀ x ∈ B₀', 1 ≤ x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h
    · rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega
    · rw [Multiset.eq_of_mem_replicate h]
  have hC₀'_pos : ∀ y ∈ C₀', 1 ≤ y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h
    · rw [Multiset.eq_of_mem_replicate h]; clear * - hV3; omega
    · rw [Multiset.eq_of_mem_replicate h]
  have hB₁'_pos : ∀ x ∈ B₁', 0 < x := fun x hx => by
    rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega)
  have hC₁'_pos : ∀ y ∈ C₁', 0 < y := fun y hy => by
    rcases Multiset.mem_add.mp hy with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hV3; omega)
  have ht₀ : HasR1Edge d₀ f₀ (w₀ ::ₘ B₀') (v₀ ::ₘ C₀') w₀ v₀ :=
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hf₀3; omega) hd₀_lo hw₀1 hv₀1 hwv₀
      hB₀'_pos hC₀'_pos
      (by simp only [B₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hd₀_B; omega)
      (by simp only [C₀', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]; clear * - hd₀_C; omega)
      (by simp only [B₀', C₀', Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
          clear * - hk0 hf₀3; omega)
  have hcard₁ : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]
    clear * - hcard ha₀_le hb₀_le hc₀_le he₀_le hk0 hf₀3 hf₁3; omega
  have ht₁ : HasMultiTreeTwoEdges d₁ ((W - w₀) ::ₘ (W - w₂) ::ₘ B₁')
      ((V - v₀) ::ₘ (V - v₂) ::ₘ C₁') (W - w₀) (V - v₀) (W - w₂) (V - v₂) :=
    h1_build_M1_twoEdges_full (by clear * - hw₀_lt; omega) (by clear * - hv₀_lt; omega)
      (by clear * - hw₂_lt; omega) (by clear * - hv₂_lt; omega) hwv₁ hwv₁'
      hB₁'_pos hC₁'_pos
      (by simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hmul : a₀ * W + (mB - a₀) * W = mB * W := by
            rw [← add_mul, show a₀ + (mB - a₀) = mB by clear * - ha₀_le; omega]
          clear * - hmul hbsum hd_sum hd₀_B hM₂_bs hb₀_le hw₀_lt hw₂_lt; omega)
      (by simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hmul : c₀ * V + (mC - c₀) * V = mC * V := by
            rw [← add_mul, show c₀ + (mC - c₀) = mC by clear * - hc₀_le; omega]
          clear * - hmul hcsum hd_sum hd₀_C hM₂_cs he₀_le hv₀_lt hv₂_lt; omega)
      (by clear * - hcard₁ hd₀_lo hd₀_hi hf₀3 hd_sum; omega)
      (by rw [hcard₁]
          rcases hm1_ok with hr1 | h1 | h2 | h3 | h4 | ⟨hne1, hne2, hsl, hneB, hneC, hgcd⟩
          · left
            by_cases h1 : 1 ≤ sB_av - b₀ + rB
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 h1; omega, rfl⟩))
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          · by_cases hr1 : 1 ≤ (sB_av - b₀) + (sC_av - e₀) + rB + rC
            · left
              by_cases h1 : 1 ≤ sB_av - b₀ + rB
              · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h1; omega, rfl⟩))
              · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hr1 h1; omega, rfl⟩))
            · have hsB0 : sB_av - b₀ + rB = 0 := by clear * - hr1; omega
              have hsC0 : sC_av - e₀ + rC = 0 := by clear * - hr1; omega
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hsl, ?_, ?_, ?_⟩))))
              · intro hlt1 hlt2
                rcases hneB hlt1 hlt2 with hlt | heq
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [B₁', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this hlt; omega
                · right; rw [← Multiset.card_eq_zero]
                  simp only [C₁', Multiset.card_add, Multiset.card_replicate]
                  clear * - heq hsC0; omega
              · intro hgt1 hgt2
                rcases hneC hgt1 hgt2 with hlt | heq
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [C₁', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this hlt; omega
                · right; rw [← Multiset.card_eq_zero]
                  simp only [B₁', Multiset.card_add, Multiset.card_replicate]
                  clear * - heq hsB0; omega
              · have hB1_eq : B₁' = Multiset.replicate (mB - a₀) W := by simp [B₁', hsB0]
                have hC1_eq : C₁' = Multiset.replicate (mC - c₀) V := by simp [C₁', hsC0]
                rw [hB1_eq, hC1_eq, show (Multiset.replicate (mB - a₀) W).card +
                  (Multiset.replicate (mC - c₀) V).card + 1 = f₁ - 2 by
                  rw [hB1_eq, hC1_eq] at hcard₁; clear * - hcard₁ hf₁3; omega]
                exact hgcd)
  have hgl := chain2hub_glue (f₀ := f₀) (f₁ := f₁) (f₂ := 3) (s := sA)
    hcard₁ (by clear * - hM₂_card; omega)
    (by clear * - hd_eq hd_sum hd₂_ge3 hd₂_le hd₀_lo hd₀_hi hf₁3; omega)
    ht₀ ht₁ ht₂
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₀ + (W - w₀) = W by clear * - hw₀_lt; omega,
      show W - w₂ + w₂ = W by clear * - hw₂_lt; omega]
    congr 1; congr 1
    have hrW : Multiset.replicate a₀ W + Multiset.replicate (mB - a₀) W = Multiset.replicate mB W := by
      rw [← Multiset.replicate_add, show a₀ + (mB - a₀) = mB by clear * - ha₀_le; omega]
    have hr1 : Multiset.replicate b₀ 1 + Multiset.replicate (sB_av - b₀ + rB) 1 =
        Multiset.replicate (sB_av + rB) 1 := by
      rw [← Multiset.replicate_add, show b₀ + (sB_av - b₀ + rB) = sB_av + rB by clear * - hb₀_le; omega]
    simp only [B₀', B₁']; rw [← hrW, ← hr1]; ac_rfl
  · rw [hfz, show v₀ + (V - v₀) = V by clear * - hv₀_lt; omega,
      show V - v₂ + v₂ = V by clear * - hv₂_lt; omega]
    congr 1; congr 1
    have hrV : Multiset.replicate c₀ V + Multiset.replicate (mC - c₀) V = Multiset.replicate mC V := by
      rw [← Multiset.replicate_add, show c₀ + (mC - c₀) = mC by clear * - hc₀_le; omega]
    have hr1 : Multiset.replicate e₀ 1 + Multiset.replicate (sC_av - e₀ + rC) 1 =
        Multiset.replicate (sC_av + rC) 1 := by
      rw [← Multiset.replicate_add, show e₀ + (sC_av - e₀ + rC) = sC_av + rC by clear * - he₀_le; omega]
    simp only [C₀', C₁']; rw [← hrV, ← hr1]; ac_rfl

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
    hasR1Edge_universal (h := 1) le_rfl (by clear * - hf₀3; omega) hd₀_lo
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

private def c1MinK (W mB t : ℕ) : ℕ :=
  if t ≤ mB * W + (W - 1) then t / W else t - (W - 1) * (mB + 1)

private def c1MaxK (W mB sB t : ℕ) : ℕ :=
  if t ≤ sB + 1 then t - 1 else min (mB + sB) (sB + (t - sB - 1) / W)

private lemma c1MinK_le_total {W mB sB t : ℕ} (hW3 : 3 ≤ W) (ht : t ≤ mB * W + sB + (W - 1)) :
    c1MinK W mB t ≤ mB + sB := by
  unfold c1MinK
  split_ifs with h
  · have : t / W ≤ mB := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm W]; clear * - h hW3; omega
    clear * - this; omega
  · have hmul : (W - 1) * (mB + 1) = mB * W + W - mB - 1 := by
      have h1 : (W - 1) * (mB + 1) + (mB + 1) = W * (mB + 1) := by
        rw [← add_one_mul, show W - 1 + 1 = W by omega]
      have h2 : W * (mB + 1) = mB * W + W := by ring
      clear * - h1 h2; omega
    clear * - ht hmul hW3; omega

private lemma c1MinK_spec {W mB sB k t : ℕ} (hW3 : 3 ≤ W)
    (hk_lo : c1MinK W mB t ≤ k) (hk_hi : k ≤ mB + sB) :
    t ≤ const1BHi W mB sB k + (W - 1) := by
  let _ := hk_hi
  unfold const1BHi c1MinK at *
  split_ifs at hk_lo with h
  · by_cases hkm : k ≤ mB
    · rw [min_eq_left hkm]
      have hdiv : W * (t / W) + t % W = t := Nat.div_add_mod t W
      have hmod : t % W ≤ W - 1 := by have := Nat.mod_lt t (show 0 < W by omega); omega
      have hmul : W * (t / W) ≤ W * k := Nat.mul_le_mul_left W hk_lo
      clear * - hdiv hmod hmul; omega
    · rw [min_eq_right (by omega)]
      have : W * mB = mB * W := mul_comm W mB
      clear * - h this; omega
  · have hkm : mB ≤ k := by
      have hmul : (W - 1) * (mB + 1) + (mB + 1) = mB * W + W := by
        rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
      clear * - h hk_lo hmul hW3; omega
    rw [min_eq_right hkm]
    have hmul : (W - 1) * (mB + 1) + (mB + 1) = W * mB + W := by
      rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
    clear * - hk_lo hkm hmul hW3; omega

private lemma c1MaxK_le_total (W mB sB t : ℕ) : c1MaxK W mB sB t ≤ mB + sB := by
  unfold c1MaxK; split_ifs with h
  · omega
  · exact Nat.min_le_left _ _

private lemma c1MaxK_spec {W mB sB k t : ℕ} (hW3 : 3 ≤ W) (ht1 : 1 ≤ t)
    (hk : k ≤ c1MaxK W mB sB t) :
    const1BLo W mB sB k + 1 ≤ t := by
  let _ := hW3
  unfold const1BLo c1MaxK at *
  split_ifs at hk with h
  · have hks : k ≤ sB := by omega
    rw [min_eq_left hks, Nat.sub_self, mul_zero]; omega
  · have hk2 : k ≤ sB + (t - sB - 1) / W := le_trans hk (Nat.min_le_right _ _)
    by_cases hks : k ≤ sB
    · rw [min_eq_left hks, Nat.sub_self, mul_zero]; clear * - h hks; omega
    · rw [min_eq_right (by omega)]
      have hmul : W * (k - sB) ≤ W * ((t - sB - 1) / W) :=
        Nat.mul_le_mul_left W (by clear * - hk2 hks; omega)
      have hdm : W * ((t - sB - 1) / W) ≤ t - sB - 1 := Nat.mul_div_le _ _
      clear * - h hks hmul hdm; omega

/-- Complementary duality for `c1MaxK`: `mB + sB - c1MinK W mB t' ≤ c1MaxK W mB sB t`
    whenever `mB * W + sB + W ≤ t + t'`. -/
private lemma c1MaxK_ge_dual {W mB sB t t' : ℕ} (hW3 : 3 ≤ W)
    (hsum : mB * W + sB + W ≤ t + t') (ht1 : 1 ≤ t) (ht'_le : t' ≤ mB * W + sB + (W - 1)) :
    mB + sB - c1MinK W mB t' ≤ c1MaxK W mB sB t := by
  let _ := ht1
  have hmk_le : c1MinK W mB t' ≤ mB + sB := c1MinK_le_total hW3 ht'_le
  set k := mB + sB - c1MinK W mB t'
  have hlo : const1BLo W mB sB k + 1 ≤ t := by
    have hhi_sp := c1MinK_spec (W := W) (mB := mB) (sB := sB) (k := c1MinK W mB t') (t := t')
      hW3 le_rfl hmk_le
    have hcompl : const1BLo W mB sB k + const1BHi W mB sB (c1MinK W mB t') = mB * W + sB := by
      unfold const1BLo const1BHi
      have hk_add : k + c1MinK W mB t' = mB + sB := by clear * - hmk_le; omega
      by_cases h1 : k ≤ sB
      · have h2 : mB ≤ c1MinK W mB t' := by clear * - hk_add h1; omega
        rw [min_eq_left h1, min_eq_right h2, Nat.sub_self, mul_zero]
        have : W * mB = mB * W := mul_comm W mB
        clear * - hk_add h1 h2 this; omega
      · have h2 : c1MinK W mB t' ≤ mB := by clear * - hk_add h1; omega
        rw [min_eq_right (by omega), min_eq_left h2]
        have hmul : W * (k - sB) + W * c1MinK W mB t' = W * mB := by
          rw [← mul_add, show k - sB + c1MinK W mB t' = mB by clear * - hk_add h1; omega]
        have : W * mB = mB * W := mul_comm W mB
        clear * - hk_add h1 h2 hmul this; omega
    clear * - hhi_sp hcompl hsum hW3; omega
  unfold c1MaxK
  split_ifs with h1
  · unfold const1BLo at hlo
    by_cases hks : k ≤ sB
    · rw [min_eq_left hks] at hlo; clear * - hlo; omega
    · rw [min_eq_right (by omega)] at hlo
      have : W * (k - sB) ≥ 1 * (k - sB) := Nat.mul_le_mul_right _ (by omega)
      clear * - hlo this hks h1; omega
  · refine le_min (by clear * - hmk_le; omega) ?_
    by_cases hks : k ≤ sB
    · exact le_trans hks (Nat.le_add_right _ _)
    · unfold const1BLo at hlo
      rw [min_eq_right (by omega)] at hlo
      have hdiv : k - sB ≤ (t - sB - 1) / W := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have : (k - sB) * W = W * (k - sB) := mul_comm _ _
        clear * - hlo this h1; omega
      clear * - hdiv hks; omega

/-- Golden identities for Case `3A` (`b = {W^mB, 1^sB}`, `c = {V^mC, 1^sC}`). -/
private lemma h3_3A_golden {d p q sA W V mB sB mC sC : ℕ}
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + sB + mC + sC = p + q)
    (hBsum : mB * W + sB = d) (hCsum : mC * V + sC = d) :
    mC + sC + 3 + sA = (W - 1) * mB ∧
    mB + sB + 3 + sA = (V - 1) * mC ∧
    (W - 1) * mB + (V - 1) * mC = d + 3 + sA := by
  have h1 : (W - 1) * mB + mB = mB * W := by
    rw [← add_one_mul, show W - 1 + 1 = W by omega, mul_comm]
  have h2 : (V - 1) * mC + mC = mC * V := by
    rw [← add_one_mul, show V - 1 + 1 = V by omega, mul_comm]
  refine ⟨?_, ?_, ?_⟩ <;> (clear * - hd_eq hcard hBsum hCsum h1 h2; omega)

/-- Wrapper for `C2H_star3C` (`M₂ = (1 ::ₘ {1, 1}, 3 ::ₘ 0)`) in Case `3A`. -/
private lemma h3_3A_c2h_star3C {d f₀ f₁ sA W V mB sB mC sC rB rC d₀ a₀ b₀ w₀ c₀ e₀ v₀ : ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hW3 : 3 ≤ W) (hV4 : 4 ≤ V) (hmB2 : 2 ≤ mB) (hmC2 : 2 ≤ mC)
    (hsB2 : 2 + rB ≤ sB) (hsC : rC ≤ sC) (hr1 : 1 ≤ rB + rC)
    (hcard : mB + sB + mC + sC = f₀ + f₁)
    (hBsum : mB * W + sB = d) (hCsum : mC * V + sC = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ d - 3 - f₁)
    (ha₀ : a₀ ≤ mB - 2) (hb₀ : b₀ ≤ sB - 2 - rB)
    (hc₀ : c₀ ≤ mC - 2) (he₀ : e₀ ≤ sC - rC)
    (hk0 : a₀ + b₀ + c₀ + e₀ = f₀ - 3)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W) (hd₀_B : a₀ * W + b₀ + w₀ = d₀)
    (hv₀1 : 1 ≤ v₀) (hv₀_lt : v₀ < V) (hd₀_C : c₀ * V + e₀ + v₀ = d₀)
    (hwv₀ : 3 ≤ w₀ + v₀) (hwv₁ : 3 ≤ (W - w₀) + (V - v₀)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hres := h3_c2h_f3_const1_both (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
    (W := W) (V := V) (w₂ := 1) (v₂ := 3) (d₂ := 3)
    (mB := mB - 2) (sB_av := sB - 2 - rB) (mC := mC - 2) (sC_av := sC - rC)
    (rB := rB) (rC := rC) (d₀ := d₀) (a₀ := a₀) (b₀ := b₀) (w₀ := w₀) (c₀ := c₀) (e₀ := e₀) (v₀ := v₀)
    (B₂' := {1, 1}) (C₂' := 0)
    hf₀3 hf₁3 hd_eq hW3 (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)
    (by simp) (by simp) (by simp) h3_m2_star3C
    (by clear * - hcard hmB2 hmC2 hsB2 hsC hf₀3 hf₁3; omega)
    (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
        have : (mB - 2) * W + 2 * W = mB * W := h3_sub2_mul_add2 mB W hmB2
        clear * - this hBsum hsB2; omega)
    (by simp only [Multiset.sum_zero]
        have : (mC - 2) * V + 2 * V = mC * V := by
          rw [← add_mul, show mC - 2 + 2 = mC by omega]
        clear * - this hCsum hsC; omega)
    hd₀_lo hd₀_hi ha₀ hb₀ hc₀ he₀ hk0 hw₀1 hw₀_lt hd₀_B hv₀1 hv₀_lt hd₀_C hwv₀ hwv₁
    (Or.inl (by omega))
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy]
    have hrW : Multiset.replicate 2 W + Multiset.replicate (mB - 2) W = Multiset.replicate mB W := by
      rw [← Multiset.replicate_add, show 2 + (mB - 2) = mB by omega]
    have hr1 : Multiset.replicate (sB - 2 - rB + rB) 1 + Multiset.replicate 2 1 = Multiset.replicate sB 1 := by
      rw [← Multiset.replicate_add, show sB - 2 - rB + rB + 2 = sB by clear * - hsB2; omega]
    rw [h3_cons2_eq_rep2, h3_pair_eq_rep2, ← hrW, ← hr1]; ac_rfl
  · rw [hfz]
    have hrV : Multiset.replicate 2 V + Multiset.replicate (mC - 2) V = Multiset.replicate mC V := by
      rw [← Multiset.replicate_add, show 2 + (mC - 2) = mC by omega]
    have hr1 : sC - rC + rC = sC := by clear * - hsC; omega
    rw [h3_cons2_eq_rep2, ← hrV, hr1, add_zero]; ac_rfl

/-- Universal `Tri3 (d₃ = 3)` driver for `3A` (`b = {W^mB, 1^sB}`, `c = {V^mC, 1^sC}`),
    gluing `Tree 1` (`f₁`), `Tree 2` (`f₂`), and `Tree 3` (`f₃ = 3, d₃ = 3`) along 3 bridges
    `(w₁₂, v₁₂), (w₁₃, v₁₃), (w₂₃, v₂₃)` via `triangle3tree_glue` and `h1_build_M1_twoEdges_full`. -/
private lemma h3_3A_tri3_d3 {d f₁ f₂ sA W V mB sB mC sC u₁ z₁ w₁₂ v₁₂ a₁ b₁ c₁ e₁ : ℕ}
    (hf₁3 : 3 ≤ f₁) (hf₂3 : 3 ≤ f₂)
    (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hcard : mB + sB + mC + sC = f₁ + f₂)
    (hBsum : mB * W + sB = d) (hCsum : mC * V + sC = d)
    (huz : (u₁ = 1 ∧ z₁ = 2) ∨ (u₁ = 2 ∧ z₁ = 1))
    (hw₁₂ : 1 ≤ w₁₂) (hw₁₂_lt : w₁₂ < W) (hv₁₂ : 1 ≤ v₁₂) (hv₁₂_lt : v₁₂ < V)
    (hwv₁₂ : 3 ≤ w₁₂ + v₁₂) (hwv₂₁ : 3 ≤ (W - w₁₂) + (V - v₁₂))
    (hwv₁₃ : 3 ≤ (W - u₁) + (V - z₁)) (hwv₂₃ : 3 ≤ (W - (3 - u₁)) + (V - (3 - z₁)))
    (ha₁ : a₁ ≤ mB - 3) (hb₁ : b₁ ≤ sB) (hc₁ : c₁ ≤ mC - 3) (he₁ : e₁ ≤ sC)
    (hk1 : a₁ + b₁ + c₁ + e₁ = f₁ - 3)
    (hB1_eq : a₁ * W + b₁ + w₁₂ + (W - u₁) = c₁ * V + e₁ + v₁₂ + (V - z₁))
    (hd₁_lo : f₁ ≤ a₁ * W + b₁ + w₁₂ + (W - u₁))
    (hd₁_hi : a₁ * W + b₁ + w₁₂ + (W - u₁) + f₂ + 3 ≤ d)
    (ht1_ok : 1 ≤ b₁ + e₁ ∨
      (w₁₂ + 1 = v₁₂ ∧ w₁₂ - 1 ≤ (a₁ * W + b₁ + w₁₂ + (W - u₁)) - f₁) ∨
      (v₁₂ + 1 = w₁₂ ∧ v₁₂ - 1 ≤ (a₁ * W + b₁ + w₁₂ + (W - u₁)) - f₁) ∨
      ((W - u₁) + 1 = V - z₁ ∧ (W - u₁) - 1 ≤ (a₁ * W + b₁ + w₁₂ + (W - u₁)) - f₁) ∨
      ((V - z₁) + 1 = W - u₁ ∧ (V - z₁) - 1 ≤ (a₁ * W + b₁ + w₁₂ + (W - u₁)) - f₁) ∨
      (w₁₂ ≠ v₁₂ ∧ W - u₁ ≠ V - z₁ ∧
        (min w₁₂ v₁₂ - 1) + (min (W - u₁) (V - z₁) - 1) ≤ (a₁ * W + b₁ + w₁₂ + (W - u₁)) - f₁ ∧
        (w₁₂ < v₁₂ → W - u₁ < V - z₁ → 1 ≤ a₁ ∨ c₁ = 0) ∧
        (v₁₂ < w₁₂ → V - z₁ < W - u₁ → 1 ≤ c₁ ∨ a₁ = 0) ∧
        (Multiset.replicate a₁ W + Multiset.replicate c₁ V +
          {if w₁₂ < v₁₂ then v₁₂ - w₁₂ else w₁₂ - v₁₂,
            if W - u₁ < V - z₁ then (V - z₁) - (W - u₁) else (W - u₁) - (V - z₁)}).gcd * (f₁ - 2) ≤
          (a₁ * W + b₁ + w₁₂ + (W - u₁)) - min w₁₂ v₁₂ - min (W - u₁) (V - z₁)))
    (ht2_ok : 1 ≤ (sB - b₁) + (sC - e₁) ∨
      ((W - w₁₂) + 1 = V - v₁₂ ∧ (W - w₁₂) - 1 ≤ (d - 3 - (a₁ * W + b₁ + w₁₂ + (W - u₁))) - f₂) ∨
      ((V - v₁₂) + 1 = W - w₁₂ ∧ (V - v₁₂) - 1 ≤ (d - 3 - (a₁ * W + b₁ + w₁₂ + (W - u₁))) - f₂) ∨
      ((W - (3 - u₁)) + 1 = V - (3 - z₁) ∧ (W - (3 - u₁)) - 1 ≤ (d - 3 - (a₁ * W + b₁ + w₁₂ + (W - u₁))) - f₂) ∨
      ((V - (3 - z₁)) + 1 = W - (3 - u₁) ∧ (V - (3 - z₁)) - 1 ≤ (d - 3 - (a₁ * W + b₁ + w₁₂ + (W - u₁))) - f₂) ∨
      (W - w₁₂ ≠ V - v₁₂ ∧ W - (3 - u₁) ≠ V - (3 - z₁) ∧
        (min (W - w₁₂) (V - v₁₂) - 1) + (min (W - (3 - u₁)) (V - (3 - z₁)) - 1) ≤
          (d - 3 - (a₁ * W + b₁ + w₁₂ + (W - u₁))) - f₂ ∧
        (W - w₁₂ < V - v₁₂ → W - (3 - u₁) < V - (3 - z₁) → a₁ < mB - 3 ∨ c₁ = mC - 3) ∧
        (V - v₁₂ < W - w₁₂ → V - (3 - z₁) < W - (3 - u₁) → c₁ < mC - 3 ∨ a₁ = mB - 3) ∧
        (Multiset.replicate (mB - 3 - a₁) W + Multiset.replicate (mC - 3 - c₁) V +
          {if W - w₁₂ < V - v₁₂ then (V - v₁₂) - (W - w₁₂) else (W - w₁₂) - (V - v₁₂),
            if W - (3 - u₁) < V - (3 - z₁) then (V - (3 - z₁)) - (W - (3 - u₁))
            else (W - (3 - u₁)) - (V - (3 - z₁))}).gcd * (f₂ - 2) ≤
          (d - 3 - (a₁ * W + b₁ + w₁₂ + (W - u₁))) - min (W - w₁₂) (V - v₁₂) -
            min (W - (3 - u₁)) (V - (3 - z₁)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set d₁ := a₁ * W + b₁ + w₁₂ + (W - u₁)
  set d₂ := d - 3 - d₁
  have hd_sum : d₁ + d₂ + 3 = d := by clear * - hd₁_hi hf₂3; omega
  have hu_lt : u₁ < W ∧ 3 - u₁ < W ∧ z₁ < V ∧ 3 - z₁ < V := by
    rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hW3 hV3; omega)
  set B₁' := Multiset.replicate a₁ W + Multiset.replicate b₁ 1
  set C₁' := Multiset.replicate c₁ V + Multiset.replicate e₁ 1
  set B₂' := Multiset.replicate (mB - 3 - a₁) W + Multiset.replicate (sB - b₁) 1
  set C₂' := Multiset.replicate (mC - 3 - c₁) V + Multiset.replicate (sC - e₁) 1
  have hcard1 : B₁'.card + C₁'.card + 3 = f₁ := by
    simp only [B₁', C₁', Multiset.card_add, Multiset.card_replicate]; clear * - hk1 hf₁3; omega
  have hcard2 : B₂'.card + C₂'.card + 3 = f₂ := by
    simp only [B₂', C₂', Multiset.card_add, Multiset.card_replicate]
    clear * - hcard ha₁ hb₁ hc₁ he₁ hmB3 hmC3 hk1 hf₁3 hf₂3; omega
  have ht₁ : HasMultiTreeTwoEdges d₁ (w₁₂ ::ₘ (W - u₁) ::ₘ B₁') (v₁₂ ::ₘ (V - z₁) ::ₘ C₁')
      w₁₂ v₁₂ (W - u₁) (V - z₁) :=
    h1_build_M1_twoEdges_full hw₁₂ hv₁₂ (by clear * - hu_lt; omega) (by clear * - hu_lt; omega) hwv₁₂ hwv₁₃
      (fun x hx => by
        rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega))
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hV3; omega))
      (by simp only [B₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * -; omega)
      (by simp only [C₁', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          clear * - hB1_eq; omega)
      (by rw [hcard1]; exact hd₁_lo)
      (by clear ht2_ok; rw [hcard1]
          by_cases h11 : 1 ≤ b₁ + e₁
          · left
            by_cases hb : 1 ≤ b₁
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hb; omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h11 hb; omega, rfl⟩))
          · rcases ht1_ok with h1 | h | h | h | h | ⟨hne1, hne2, hsl, hneB, hneC, hgcd⟩
            · exact absurd h1 h11
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · have hb0e0 : b₁ = 0 ∧ e₁ = 0 := by clear * - h11; omega
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hsl, ?_, ?_, ?_⟩))))
              · intro hlt1 hlt2
                rcases hneB hlt1 hlt2 with ha | hc
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [B₁', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this ha; omega
                · right; simp only [C₁', hc, hb0e0.2, Multiset.replicate_zero, add_zero]
              · intro hlt1 hlt2
                rcases hneC hlt1 hlt2 with hc | ha
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [C₁', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this hc; omega
                · right; simp only [B₁', ha, hb0e0.1, Multiset.replicate_zero, add_zero]
              · simp only [B₁', C₁', hb0e0.1, hb0e0.2, Multiset.replicate_zero, add_zero,
                  Multiset.card_replicate]
                have hcard' : a₁ + c₁ + 1 = f₁ - 2 := by clear * - hk1 hb0e0 hf₁3; omega
                rw [hcard']; exact hgcd)
  have ht₂ : HasMultiTreeTwoEdges d₂ ((W - w₁₂) ::ₘ (W - (3 - u₁)) ::ₘ B₂')
      ((V - v₁₂) ::ₘ (V - (3 - z₁)) ::ₘ C₂') (W - w₁₂) (V - v₁₂) (W - (3 - u₁)) (V - (3 - z₁)) :=
    h1_build_M1_twoEdges_full (by clear * - hw₁₂_lt; omega) (by clear * - hv₁₂_lt; omega)
      (by clear * - hu_lt; omega) (by clear * - hu_lt; omega) hwv₂₁ hwv₂₃
      (fun x hx => by
        rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hW3; omega))
      (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; clear * - hV3; omega))
      (by simp only [B₂', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hmul : a₁ * W + (mB - 3 - a₁) * W + 3 * W = mB * W := by
            rw [← add_mul, ← add_mul, show a₁ + (mB - 3 - a₁) + 3 = mB by clear * - ha₁ hmB3; omega]
          clear * - hmul hBsum hd_sum hb₁ hw₁₂_lt hu_lt huz; omega)
      (by simp only [C₂', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hmul : c₁ * V + (mC - 3 - c₁) * V + 3 * V = mC * V := by
            rw [← add_mul, ← add_mul, show c₁ + (mC - 3 - c₁) + 3 = mC by clear * - hc₁ hmC3; omega]
          clear * - hmul hCsum hB1_eq hd_sum he₁ hv₁₂_lt hu_lt huz; omega)
      (by rw [hcard2]; clear * - hd₁_hi hd_sum; omega)
      (by clear ht1_ok; rw [hcard2]
          by_cases h12 : 1 ≤ (sB - b₁) + (sC - e₁)
          · left
            by_cases hb : 1 ≤ sB - b₁
            · left; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hb; omega, rfl⟩))
            · right; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - h12 hb; omega, rfl⟩))
          · rcases ht2_ok with h1 | h | h | h | h | ⟨hne1, hne2, hsl, hneB, hneC, hgcd⟩
            · exact absurd h1 h12
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · have hb0e0 : sB - b₁ = 0 ∧ sC - e₁ = 0 := by clear * - h12; omega
              refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hsl, ?_, ?_, ?_⟩))))
              · intro hlt1 hlt2
                rcases hneB hlt1 hlt2 with ha | hc
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [B₂', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this ha; omega
                · right; simp only [C₂', show mC - 3 - c₁ = 0 by clear * - hc; omega, hb0e0.2,
                    Multiset.replicate_zero, add_zero]
              · intro hlt1 hlt2
                rcases hneC hlt1 hlt2 with hc | ha
                · left; intro h0; have := congrArg Multiset.card h0
                  simp only [C₂', Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at this
                  clear * - this hc; omega
                · right; simp only [B₂', show mB - 3 - a₁ = 0 by clear * - ha; omega, hb0e0.1,
                    Multiset.replicate_zero, add_zero]
              · simp only [B₂', C₂', hb0e0.1, hb0e0.2, Multiset.replicate_zero, add_zero,
                  Multiset.card_replicate]
                have hcard' : (mB - 3 - a₁) + (mC - 3 - c₁) + 1 = f₂ - 2 := by
                  clear * - hcard ha₁ hb₁ hc₁ he₁ hmB3 hmC3 hk1 hf₁3 hf₂3 hb0e0; omega
                rw [hcard']; exact hgcd)
  clear ht1_ok ht2_ok
  have ht₃ : HasMultiTreeTwoEdges 3 ((3 - u₁) ::ₘ u₁ ::ₘ 0) ((3 - z₁) ::ₘ z₁ ::ₘ 0)
      (3 - u₁) (3 - z₁) u₁ z₁ := by
    rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact twoEdges_f3 3 (w₁ := 2) (v₁ := 1) (w₂ := 1) (v₂ := 2)
        (by decide) le_rfl le_rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    · exact twoEdges_f3 3 (w₁ := 1) (v₁ := 2) (w₂ := 2) (v₂ := 1)
        le_rfl (by decide) (by decide) le_rfl (by decide) (by decide) rfl rfl (by decide)
  have hgl := triangle3tree_glue (d₁ := d₁) (d₂ := d₂) (d₃ := 3) (f₁ := f₁) (f₂ := f₂) (f₃ := 3)
    (s := sA) (w₁₂ := w₁₂) (v₁₂ := v₁₂) (w₁₃ := W - u₁) (v₁₃ := V - z₁)
    (w₂₁ := W - w₁₂) (v₂₁ := V - v₁₂) (w₂₃ := W - (3 - u₁)) (v₂₃ := V - (3 - z₁))
    (w₃₂ := 3 - u₁) (v₃₂ := 3 - z₁) (w₃₁ := u₁) (v₃₁ := z₁)
    (B₁' := B₁') (B₂' := B₂') (B₃' := 0) (C₁' := C₁') (C₂' := C₂') (C₃' := 0)
    hcard1 hcard2 (by simp)
    (by clear * - hd_eq hd_sum hd₁_lo hd₁_hi; omega) ht₁ ht₂ ht₃
  rcases realizable_cast hd_sum hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show w₁₂ + (W - w₁₂) = W by clear * - hw₁₂_lt; omega,
      show W - (3 - u₁) + (3 - u₁) = W by clear * - hu_lt; omega,
      show u₁ + (W - u₁) = W by clear * - hu_lt; omega]
    have hrW : Multiset.replicate 3 W + Multiset.replicate a₁ W + Multiset.replicate (mB - 3 - a₁) W =
        Multiset.replicate mB W := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add,
        show 3 + a₁ + (mB - 3 - a₁) = mB by clear * - ha₁ hmB3; omega]
    have hr1 : Multiset.replicate b₁ 1 + Multiset.replicate (sB - b₁) 1 = Multiset.replicate sB 1 := by
      rw [← Multiset.replicate_add, show b₁ + (sB - b₁) = sB by clear * - hb₁; omega]
    simp only [B₁', B₂', add_zero]; rw [h3_cons3_eq_rep3, ← hrW, ← hr1]; ac_rfl
  · rw [hfz, show v₁₂ + (V - v₁₂) = V by clear * - hv₁₂_lt; omega,
      show V - (3 - z₁) + (3 - z₁) = V by clear * - hu_lt; omega,
      show z₁ + (V - z₁) = V by clear * - hu_lt; omega]
    have hrV : Multiset.replicate 3 V + Multiset.replicate c₁ V + Multiset.replicate (mC - 3 - c₁) V =
        Multiset.replicate mC V := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add,
        show 3 + c₁ + (mC - 3 - c₁) = mC by clear * - hc₁ hmC3; omega]
    have hr1 : Multiset.replicate e₁ 1 + Multiset.replicate (sC - e₁) 1 = Multiset.replicate sC 1 := by
      rw [← Multiset.replicate_add, show e₁ + (sC - e₁) = sC by clear * - he₁; omega]
    simp only [C₁', C₂', add_zero]; rw [h3_cons3_eq_rep3, ← hrV, ← hr1]; ac_rfl

/-- Universal identity: for `3 ≤ W` and `1 ≤ sB`, `c1MinK W mB (t + 1) ≤ c1MaxK W mB sB t`. -/
private lemma h3_c1_minK_succ_le_maxK {W mB sB t : ℕ}
    (hW3 : 3 ≤ W) (hsB1 : 1 ≤ sB) (ht1 : 1 ≤ t) (ht_hi : t + 1 ≤ mB * W + sB + (W - 1)) :
    c1MinK W mB (t + 1) ≤ c1MaxK W mB sB t := by
  unfold c1MinK c1MaxK
  split_ifs with h1 h2 h2
  · by_cases ht1e : t = 1
    · rw [ht1e, Nat.div_eq_of_lt (by omega)]
    · have : (t + 1) / W ≤ (t + 1) / 3 := Nat.div_le_div_left hW3 (by omega)
      omega
  · refine le_min ?_ ?_
    · have hdiv : (t + 1) / W ≤ mB := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm W mB]; clear * - h1 hW3; omega
      omega
    · have hle : t + 1 ≤ sB * W + (t - sB - 1) := by
        have : sB * 3 ≤ sB * W := Nat.mul_le_mul_left sB hW3
        clear * - this hsB1 h2; omega
      have hdiv : (t + 1) / W ≤ (sB * W + (t - sB - 1)) / W := Nat.div_le_div_right hle
      have : (sB * W + (t - sB - 1)) / W = sB + (t - sB - 1) / W := by
        rw [mul_comm, Nat.mul_add_div (by omega)]
      clear * - hdiv this; omega
  · have hmul : (W - 1) * (mB + 1) ≥ 2 := by
      have := Nat.mul_le_mul (show 2 ≤ W - 1 by omega) (show 1 ≤ mB + 1 by omega); omega
    clear * - hmul ht1; omega
  · refine le_min ?_ ?_
    · have hmul : (W - 1) * (mB + 1) + (mB + 1) = mB * W + W := by
        rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
      clear * - hmul ht_hi hW3; omega
    · have hmul : (W - 1) * (mB + 1) + (mB + 1) = mB * W + W := by
        rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
      set r := mB * W + sB + (W - 1) - (t + 1)
      have hLHS : t + 1 - (W - 1) * (mB + 1) = mB + sB - r := by
        clear * - hmul ht_hi hW3; omega
      have hsub : t - sB - 1 = mB * W + (W - 3) - r := by
        clear * - ht_hi h2 hW3; omega
      rw [hLHS, hsub]
      by_cases hr : mB ≤ r
      · exact le_trans (by clear * - hr; omega) (Nat.le_add_right sB _)
      · have hdiv : mB - r ≤ (mB * W + (W - 3) - r) / W := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          have h1' : (mB - r) * W + r * W = mB * W := by
            rw [← add_mul, show mB - r + r = mB by omega]
          have h2' : r * 3 ≤ r * W := Nat.mul_le_mul_left r hW3
          clear * - h1' h2' hW3 hr; omega
        clear * - hdiv hr; omega

/-- Universal identity: for `3 ≤ W`, `1 ≤ sB`, `4 ≤ W ∨ 2 ≤ sB`, and `4 ≤ W ∨ 1 ≤ mB`,
    `c1MinK W mB (t + 2) ≤ c1MaxK W mB sB t`. -/
private lemma h3_c1_minK_add2_le_maxK {W mB sB t : ℕ}
    (hW3 : 3 ≤ W) (hsB1 : 1 ≤ sB) (hWsB : 4 ≤ W ∨ 2 ≤ sB) (hWmB : 4 ≤ W ∨ 1 ≤ mB)
    (ht2 : 2 ≤ t) (ht_hi : t + 2 ≤ mB * W + sB + (W - 1))
    (ht_hi3 : W = 3 → t + 2 ≤ mB * W + sB + 1) :
    c1MinK W mB (t + 2) ≤ c1MaxK W mB sB t := by
  have hprod : 3 ≤ sB * (W - 1) := by
    rcases hWsB with h4 | h2
    · have := Nat.mul_le_mul hsB1 (show 3 ≤ W - 1 by omega); omega
    · have := Nat.mul_le_mul h2 (show 2 ≤ W - 1 by omega); omega
  unfold c1MinK c1MaxK
  split_ifs with h1 h2 h2
  · have : (t + 2) / W ≤ (t + 2) / 3 := Nat.div_le_div_left hW3 (by omega)
    omega
  · refine le_min ?_ ?_
    · have hdiv : (t + 2) / W ≤ mB := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm W mB]; clear * - h1 hW3; omega
      omega
    · have hle : t + 2 ≤ sB * W + (t - sB - 1) := by
        have : sB * (W - 1) + sB = sB * W := h3_mul_sub1_add sB W (by omega)
        clear * - this hprod h2; omega
      have hdiv : (t + 2) / W ≤ (sB * W + (t - sB - 1)) / W := Nat.div_le_div_right hle
      have hmul : (sB * W + (t - sB - 1)) / W = sB + (t - sB - 1) / W := by
        rw [mul_comm, Nat.mul_add_div (by omega)]
      clear * - hdiv hmul; omega
  · have hmul3 : 3 ≤ (W - 1) * (mB + 1) := by
      rcases hWmB with h4 | h1m
      · have := Nat.mul_le_mul (show 3 ≤ W - 1 by omega) (show 1 ≤ mB + 1 by omega); omega
      · have := Nat.mul_le_mul (show 2 ≤ W - 1 by omega) (show 2 ≤ mB + 1 by omega); omega
    clear * - hmul3 ht2; omega
  · refine le_min ?_ ?_
    · have hmul : (W - 1) * (mB + 1) + (mB + 1) = mB * W + W := by
        rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
      clear * - hmul ht_hi hW3; omega
    · have hmul : (W - 1) * (mB + 1) + (mB + 1) = mB * W + W := by
        rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
      set r := mB * W + sB + (W - 1) - (t + 2)
      have hLHS : t + 2 - (W - 1) * (mB + 1) = mB + sB - r := by
        clear * - hmul ht_hi hW3; omega
      by_cases hW4 : 4 ≤ W
      · have hsub : t - sB - 1 = mB * W + (W - 4) - r := by clear * - ht_hi h2 hW4; omega
        rw [hLHS, hsub]
        by_cases hr : mB ≤ r
        · exact le_trans (by clear * - hr; omega) (Nat.le_add_right sB _)
        · have hdiv : mB - r ≤ (mB * W + (W - 4) - r) / W := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have h1' : (mB - r) * W + r * W = mB * W := by
              rw [← add_mul, show mB - r + r = mB by omega]
            have h2' : r * 4 ≤ r * W := Nat.mul_le_mul_left r hW4
            clear * - h1' h2' hW4 hr; omega
          clear * - hdiv hr; omega
      · have hW3e : W = 3 := by omega
        have h3b := ht_hi3 hW3e
        subst hW3e
        rw [hLHS]
        by_cases hr : mB ≤ r
        · exact le_trans (by clear * - hr; omega) (Nat.le_add_right sB _)
        · have hr_pos : 1 ≤ r := by clear * - h3b; omega
          have hsub3 : t - sB - 1 = mB * 3 - (r + 1) := by clear * - ht_hi h2 hr_pos; omega
          have hdiv : mB - r ≤ (mB * 3 - (r + 1)) / 3 := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            clear * - hr hr_pos; omega
          rw [hsub3]; clear * - hdiv hr; omega

/-- Universal 1D IVT engine when side 1 is `const+1` (`1 ≤ sB`, `4 ≤ W ∨ 2 ≤ sB`, `4 ≤ W ∨ 1 ≤ mB`) and side 2 is pure (`sC = 0`).
    Returns either a non-corner solution `(d₀, a₀, b₀, w₀, c₀, v₀)` in `[L, R]` (including the
    built-in `R_HI` escape at `R - 2` / `R - 3`), or one of 4 endpoint traps:
    `L_DIV`, `R_DIV`, `L_LO`, or `R_HI` (only when `R - 2` / `R - 3` escape is unavailable). -/
private lemma h3_c1_ivt_oneZero {W mB sB V mC L R K : ℕ}
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V) (hsB1 : 1 ≤ sB)
    (hWsB : 4 ≤ W ∨ 2 ≤ sB) (hWmB : 4 ≤ W ∨ 1 ≤ mB)
    (hL1 : 1 ≤ L) (hLR : L ≤ R)
    (hR_B : R ≤ mB * W + sB + (W - 1)) (hR_B3 : W = 3 → R ≤ mB * W + sB + 1)
    (hR_C : R ≤ mC * V + (V - 1))
    (hlo : c1MinK W mB L + L / V ≤ K)
    (hhi : K ≤ c1MaxK W mB sB R + R / V) :
    (∃ d₀ a₀ b₀ w₀ c₀ v₀ : ℕ, L ≤ d₀ ∧ d₀ ≤ R ∧
      a₀ ≤ mB ∧ b₀ ≤ sB ∧ c₀ ≤ mC ∧ a₀ + b₀ + c₀ = K ∧
      1 ≤ w₀ ∧ w₀ < W ∧ a₀ * W + b₀ + w₀ = d₀ ∧
      1 ≤ v₀ ∧ v₀ < V ∧ c₀ * V + v₀ = d₀ ∧
      3 ≤ w₀ + v₀ ∧ 3 ≤ (W - w₀) + (V - v₀)) ∨
    (L % V = 0 ∧ (L = R ∨ K < c1MinK W mB (L + 1) + (L + 1) / V)) ∨
    (R % V = 0 ∧ (L = R ∨ c1MaxK W mB sB (R - 1) + (R - 1) / V < K)) ∨
    (L % V = V - 1 ∧ ∃ a₀ b₀ c₀ : ℕ, a₀ ≤ mB ∧ b₀ ≤ sB ∧ c₀ ≤ mC ∧ a₀ + b₀ + c₀ = K ∧
      a₀ * W + b₀ + (W - 1) = L ∧ c₀ * V + (V - 1) = L) ∨
    (R % V = 1 ∧ ∃ a₀ b₀ c₀ : ℕ, a₀ ≤ mB ∧ b₀ ≤ sB ∧ c₀ ≤ mC ∧ a₀ + b₀ + c₀ = K ∧
      a₀ * W + b₀ + 1 = R ∧ c₀ * V + 1 = R ∧
      ¬(4 ≤ W ∧ L + 2 ≤ R ∧ 1 ≤ a₀ ∧ b₀ + 2 ≤ sB ∧ 1 ≤ c₀) ∧
      ¬(W = 3 ∧ L + 3 ≤ R ∧ 2 ≤ a₀ ∧ b₀ + 3 ≤ sB ∧ 1 ≤ c₀)) := by
  have hstep : ∀ t, L ≤ t → t < R →
      c1MinK W mB (t + 1) + (t + 1) / V ≤ c1MaxK W mB sB t + t / V + 1 := by
    intro t htL htR
    have h1 := h3_c1_minK_succ_le_maxK (W := W) (mB := mB) (sB := sB) (t := t)
      hW3 hsB1 (by omega) (by omega)
    have h2 : (t + 1) / V ≤ t / V + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have := Nat.div_add_mod t V; have := Nat.mod_lt t (show 0 < V by omega)
      have : V * (t / V + 1) = V * (t / V) + V := by ring
      omega
    omega
  -- Helper: evaluate a non-multiple point `d₀ ∈ [L, R]` with `lo(d₀) ≤ K ≤ hi(d₀)`.
  have heval : ∀ d₀ : ℕ, L ≤ d₀ → d₀ ≤ R → d₀ % V ≠ 0 →
      c1MinK W mB d₀ + d₀ / V ≤ K → K ≤ c1MaxK W mB sB d₀ + d₀ / V →
      (∃ d₀' a₀ b₀ w₀ c₀ v₀ : ℕ, L ≤ d₀' ∧ d₀' ≤ R ∧
        a₀ ≤ mB ∧ b₀ ≤ sB ∧ c₀ ≤ mC ∧ a₀ + b₀ + c₀ = K ∧
        1 ≤ w₀ ∧ w₀ < W ∧ a₀ * W + b₀ + w₀ = d₀' ∧
        1 ≤ v₀ ∧ v₀ < V ∧ c₀ * V + v₀ = d₀' ∧
        3 ≤ w₀ + v₀ ∧ 3 ≤ (W - w₀) + (V - v₀)) ∨
      (L % V = V - 1 ∧ ∃ a₀ b₀ c₀ : ℕ, a₀ ≤ mB ∧ b₀ ≤ sB ∧ c₀ ≤ mC ∧ a₀ + b₀ + c₀ = K ∧
        a₀ * W + b₀ + (W - 1) = L ∧ c₀ * V + (V - 1) = L) ∨
      (R % V = 1 ∧ ∃ a₀ b₀ c₀ : ℕ, a₀ ≤ mB ∧ b₀ ≤ sB ∧ c₀ ≤ mC ∧ a₀ + b₀ + c₀ = K ∧
        a₀ * W + b₀ + 1 = R ∧ c₀ * V + 1 = R ∧
        ¬(4 ≤ W ∧ L + 2 ≤ R ∧ 1 ≤ a₀ ∧ b₀ + 2 ≤ sB ∧ 1 ≤ c₀) ∧
        ¬(W = 3 ∧ L + 3 ≤ R ∧ 2 ≤ a₀ ∧ b₀ + 3 ≤ sB ∧ 1 ≤ c₀)) := by
    intro d₀ hdL hdR hnd hlo0 hhi0
    set c₀ := d₀ / V
    set v₀ := d₀ % V
    have hc₀_le : c₀ ≤ mC := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm V mC]; clear * - hdR hR_C hV3; omega
    have hv₀_1 : 1 ≤ v₀ := by have := Nat.mod_lt d₀ (show 0 < V by omega); omega
    have hv₀_lt : v₀ < V := Nat.mod_lt d₀ (show 0 < V by omega)
    have hC_sum : c₀ * V + v₀ = d₀ := by have := Nat.div_add_mod d₀ V; rw [mul_comm]; omega
    set kb := K - c₀
    have hkb_lo : c1MinK W mB d₀ ≤ kb := by clear * - hlo0; omega
    have hkb_hi : kb ≤ c1MaxK W mB sB d₀ := by clear * - hhi0 hlo0; omega
    have hkb_tot : kb ≤ mB + sB := le_trans hkb_hi (c1MaxK_le_total W mB sB d₀)
    have hB_lo : const1BLo W mB sB kb + 1 ≤ d₀ := c1MaxK_spec hW3 (by omega) hkb_hi
    have hB_hi : d₀ ≤ const1BHi W mB sB kb + (W - 1) := by
      unfold const1BHi; unfold c1MinK at hkb_lo; split_ifs at hkb_lo with h
      · by_cases hkm : kb ≤ mB
        · rw [min_eq_left hkm]
          have h1 : d₀ / W ≤ kb := hkb_lo
          have h2 : W * (d₀ / W) ≤ W * kb := Nat.mul_le_mul_left W h1
          have h3 := Nat.div_add_mod d₀ W; have h4 := Nat.mod_lt d₀ (show 0 < W by omega)
          clear * - h2 h3 h4 hW3; omega
        · rw [min_eq_right (by omega), mul_comm W mB]; clear * - h hkm; omega
      · by_cases hkm : kb ≤ mB
        · rw [min_eq_left hkm]
          have h1 : (W - 1) * (mB + 1) + (mB + 1) = mB * W + W := by
            rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
          clear * - h h1 hkb_lo hkm hW3; omega
        · rw [min_eq_right (by omega), mul_comm W mB]
          have h1 : (W - 1) * (mB + 1) + (mB + 1) = mB * W + W := by
            rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
          clear * - h1 hkb_lo hkm hW3; omega
    rcases const1_pick_a0_b0_w0 (by omega) hkb_tot hB_lo (by clear * - hB_hi hW3; omega) with
      ⟨a₀, b₀, w₀, ha₀, hb₀, hab, hw₀1, hw₀_lt, hB_sum⟩
    have hcnt : a₀ + b₀ + c₀ = K := by clear * - hab hlo0; omega
    by_cases hgood : 3 ≤ w₀ + v₀ ∧ 3 ≤ (W - w₀) + (V - v₀)
    · exact Or.inl ⟨d₀, a₀, b₀, w₀, c₀, v₀, hdL, hdR, ha₀, hb₀, hc₀_le, hcnt,
        hw₀1, hw₀_lt, hB_sum, hv₀_1, hv₀_lt, hC_sum, hgood.1, hgood.2⟩
    · by_cases hhi_c : w₀ = 1 ∧ v₀ = 1
      · by_cases hltR : d₀ < R
        · exact Or.inl ⟨d₀ + 1, a₀, b₀, 2, c₀, 2, by omega, by omega, ha₀, hb₀, hc₀_le, hcnt,
            by omega, by omega, by clear * - hB_sum hhi_c; omega,
            by omega, by omega, by clear * - hC_sum hhi_c; omega,
            by omega, by clear * - hWV7 hW3 hV3; omega⟩
        · have hdR_eq : d₀ = R := by omega
          by_cases hesc4 : 4 ≤ W ∧ L + 2 ≤ R ∧ 1 ≤ a₀ ∧ b₀ + 2 ≤ sB ∧ 1 ≤ c₀
          · refine Or.inl ⟨R - 2, a₀ - 1, b₀ + 2, W - 3, c₀ - 1, V - 1,
              by omega, by omega, by omega, hesc4.2.2.2.1, by omega,
              by clear * - hcnt hesc4; omega, by omega, by omega, ?_, by omega, by omega, ?_,
              by clear * - hWV7 hesc4 hV3; omega, by clear * - hesc4 hV3; omega⟩
            · have : (a₀ - 1) * W + W = a₀ * W := h3_sub1_mul_add a₀ W hesc4.2.2.1
              clear * - this hB_sum hhi_c hdR_eq hesc4; omega
            · have : (c₀ - 1) * V + V = c₀ * V := h3_sub1_mul_add c₀ V hesc4.2.2.2.2
              clear * - this hC_sum hhi_c hdR_eq hesc4 hV3; omega
          · by_cases hesc3 : W = 3 ∧ L + 3 ≤ R ∧ 2 ≤ a₀ ∧ b₀ + 3 ≤ sB ∧ 1 ≤ c₀
            · refine Or.inl ⟨R - 3, a₀ - 2, b₀ + 3, 1, c₀ - 1, V - 2,
                by omega, by omega, by omega, hesc3.2.2.2.1, by omega,
                by clear * - hcnt hesc3; omega, le_rfl, by omega, ?_, by omega, by omega, ?_,
                by clear * - hWV7 hesc3; omega, by clear * - hesc3 hV3; omega⟩
              · have : (a₀ - 2) * 3 + 6 = a₀ * 3 := by clear * - hesc3; omega
                rw [hesc3.1] at hB_sum ⊢; clear * - this hB_sum hhi_c hdR_eq hesc3; omega
              · have : (c₀ - 1) * V + V = c₀ * V := h3_sub1_mul_add c₀ V hesc3.2.2.2.2
                clear * - this hC_sum hhi_c hdR_eq hesc3 hV3; omega
            · exact Or.inr (Or.inr ⟨by rw [← hdR_eq]; exact hhi_c.2, a₀, b₀, c₀, ha₀, hb₀, hc₀_le, hcnt,
                by rw [← hdR_eq, ← hhi_c.1]; exact hB_sum,
                by rw [← hdR_eq, ← hhi_c.2]; exact hC_sum, hesc4, hesc3⟩)
      · have hlo_c : w₀ = W - 1 ∧ v₀ = V - 1 := by clear * - hgood hhi_c hw₀1 hw₀_lt hv₀_1 hv₀_lt; omega
        by_cases hgtL : L < d₀
        · exact Or.inl ⟨d₀ - 1, a₀, b₀, W - 2, c₀, V - 2, by omega, by omega, ha₀, hb₀, hc₀_le, hcnt,
            by omega, by omega, by clear * - hB_sum hlo_c hW3; omega,
            by omega, by omega, by clear * - hC_sum hlo_c hV3; omega,
            by clear * - hWV7 hW3 hV3; omega, by clear * - hW3 hV3; omega⟩
        · have hdL_eq : d₀ = L := by omega
          exact Or.inr (Or.inl ⟨by rw [← hdL_eq]; exact hlo_c.2, a₀, b₀, c₀, ha₀, hb₀, hc₀_le, hcnt,
            by rw [← hdL_eq, ← hlo_c.1]; exact hB_sum,
            by rw [← hdL_eq, ← hlo_c.2]; exact hC_sum⟩)
  -- Find maximum `d* ∈ [L, R]` with `lo(d*) ≤ K` via `exists_max_below`!
  rcases exists_max_below (P := fun t => c1MinK W mB t + t / V ≤ K) hLR hlo with
    ⟨d_star, hdL, hdR, hlo_s, hmax_s⟩
  have hhi_s : K ≤ c1MaxK W mB sB d_star + d_star / V := by
    by_cases hR : d_star = R
    · rw [hR]; exact hhi
    · have hgt : K < c1MinK W mB (d_star + 1) + (d_star + 1) / V :=
        lt_of_not_ge (hmax_s (by omega))
      have hst := hstep d_star hdL (by omega)
      omega
  by_cases hdvd : d_star % V = 0
  · by_cases hback : L < d_star ∧ K ≤ c1MaxK W mB sB (d_star - 1) + (d_star - 1) / V
    · have hnd : (d_star - 1) % V ≠ 0 := by
        have hdm : V * (d_star / V) = d_star := by have := Nat.div_add_mod d_star V; omega
        have hpos : 1 ≤ d_star / V := by
          by_contra h0; push Not at h0; have h0' : d_star / V = 0 := Nat.lt_one_iff.mp h0
          rw [h0', mul_zero] at hdm; omega
        have h1 : V * (d_star / V - 1) + (V - 1) = d_star - 1 := by
          have : V * (d_star / V - 1) + V = V * (d_star / V) := by
            rw [← mul_add_one, show d_star / V - 1 + 1 = d_star / V by omega]
          omega
        have h2 := congrArg (· % V) h1
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hlo_prev : c1MinK W mB (d_star - 1) + (d_star - 1) / V ≤ K := by
        have h1 : c1MinK W mB (d_star - 1) ≤ c1MinK W mB d_star := by
          unfold c1MinK; split_ifs with h1 h2 h2
          · exact Nat.div_le_div_right (by omega)
          · have hmul : (W - 1) * (mB + 1) + (mB + 1) = mB * W + W := by
              rw [← add_one_mul, show W - 1 + 1 = W by omega]; ring
            have : (d_star - 1) / W ≤ mB := by
              rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm W mB]; clear * - h1 hW3; omega
            clear * - h2 hmul this hW3; omega
          · omega
          · omega
        have h2 : (d_star - 1) / V ≤ d_star / V := Nat.div_le_div_right (by omega)
        clear * - h1 h2 hlo_s; omega
      rcases heval (d_star - 1) (by omega) (by omega) hnd hlo_prev hback.2 with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    · by_cases hEqL : d_star = L
      · rw [hEqL] at hdvd hmax_s
        refine Or.inr (Or.inl ⟨hdvd, ?_⟩)
        by_cases hLR' : L = R
        · exact Or.inl hLR'
        · exact Or.inr (lt_of_not_ge (hmax_s (by omega)))
      · by_cases hEqR : d_star = R
        · rw [hEqR] at hdvd hback
          refine Or.inr (Or.inr (Or.inl ⟨hdvd, ?_⟩))
          by_cases hLR' : L = R
          · exact Or.inl hLR'
          · exact Or.inr (by push Not at hback; exact hback (by omega))
        · -- Interior `L < d_star < R` with `V ∣ d_star`: impossible since `c1MinK(d* + 1) ≤ c1MaxK(d* - 1)`!
          exfalso
          have hlt_lo : c1MaxK W mB sB (d_star - 1) + (d_star - 1) / V < K := by
            push Not at hback; exact hback (by omega)
          have hgt_hi : K < c1MinK W mB (d_star + 1) + (d_star + 1) / V :=
            lt_of_not_ge (hmax_s (by omega))
          have hdiv_m : (d_star - 1) / V + 1 = d_star / V := by
            have hdm : V * (d_star / V) = d_star := by have := Nat.div_add_mod d_star V; omega
            have hpos : 1 ≤ d_star / V := by
              by_contra h0; push Not at h0; have h0' : d_star / V = 0 := Nat.lt_one_iff.mp h0
              rw [h0', mul_zero] at hdm; omega
            have h1 : V * (d_star / V - 1) + (V - 1) = d_star - 1 := by
              have : V * (d_star / V - 1) + V = V * (d_star / V) := by
                rw [← mul_add_one, show d_star / V - 1 + 1 = d_star / V by omega]
              omega
            have h2 := congrArg (· / V) h1
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show V - 1 < V by omega), add_zero] at h2; omega
          have hdiv_p : (d_star + 1) / V = d_star / V := by
            have hdm : V * (d_star / V) = d_star := by have := Nat.div_add_mod d_star V; omega
            have h1 : V * (d_star / V) + 1 = d_star + 1 := by omega
            have h2 := congrArg (· / V) h1
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show 1 < V by omega), add_zero] at h2; exact h2.symm
          have hdstar_ge3 : 3 ≤ d_star := by
            have hdm : V * (d_star / V) = d_star := by have := Nat.div_add_mod d_star V; omega
            have hpos : 1 ≤ d_star / V := by
              by_contra h0; push Not at h0; have h0' : d_star / V = 0 := Nat.lt_one_iff.mp h0
              rw [h0', mul_zero] at hdm; omega
            have := Nat.mul_le_mul hV3 hpos; clear * - this hdm; omega
          have hmk2 := h3_c1_minK_add2_le_maxK (W := W) (mB := mB) (sB := sB) (t := d_star - 1)
            hW3 hsB1 hWsB hWmB (by omega) (by omega) (fun h3 => by have := hR_B3 h3; omega)
          rw [show d_star - 1 + 2 = d_star + 1 by omega] at hmk2
          clear * - hlt_lo hgt_hi hdiv_m hdiv_p hmk2; omega
  · rcases heval d_star hdL hdR hdvd hlo_s hhi_s with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

/-- Wrapper of `h3_c2h_f3_const1_both` for `C2H_W1 (0, rC)` when `sB = 0` (`3 ≤ W < V, 1 + rC ≤ sC`). -/
private lemma h3_3A_c2h_W1_sB0 {d f₀ f₁ sA W V mB mC sC rC d₀ a₀ w₀ c₀ e₀ v₀ : ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hW3 : 3 ≤ W) (hWV : W < V) (hWsA : W + 1 ≤ 3 + sA)
    (hmB3 : 3 ≤ mB) (hmC2 : 2 ≤ mC) (hsC : 1 + rC ≤ sC)
    (hcard : mB + mC + sC = f₀ + f₁)
    (hBsum : mB * W = d) (hCsum : mC * V + sC = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ d - (W + 1) - f₁)
    (ha₀ : a₀ ≤ mB - 3) (hc₀ : c₀ ≤ mC - 2) (he₀ : e₀ ≤ sC - 1 - rC)
    (hk0 : a₀ + c₀ + e₀ = f₀ - 3)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W) (hd₀_B : a₀ * W + w₀ = d₀)
    (hv₀1 : 1 ≤ v₀) (hv₀_lt : v₀ < V) (hd₀_C : c₀ * V + e₀ + v₀ = d₀)
    (hwv₀ : 3 ≤ w₀ + v₀) (hwv₁ : 3 ≤ (W - w₀) + (V - v₀))
    (hm1_ok :
      1 ≤ (sC - 1 - rC - e₀) + rC ∨
      ((W - w₀) + 1 = V - v₀ ∧ (W - w₀) - 1 ≤ (d - d₀ - (W + 1)) - f₁) ∨
      ((V - v₀) + 1 = W - w₀ ∧ (V - v₀) - 1 ≤ (d - d₀ - (W + 1)) - f₁) ∨
      ((W - 1) + 1 = V - W ∧ (W - 1) - 1 ≤ (d - d₀ - (W + 1)) - f₁) ∨
      ((V - W) + 1 = W - 1 ∧ (V - W) - 1 ≤ (d - d₀ - (W + 1)) - f₁) ∨
      (W - w₀ ≠ V - v₀ ∧ W - 1 ≠ V - W ∧
        (min (W - w₀) (V - v₀) - 1) + (min (W - 1) (V - W) - 1) ≤ (d - d₀ - (W + 1)) - f₁ ∧
        (W - w₀ < V - v₀ → W - 1 < V - W → a₀ < mB - 3 ∨ c₀ = mC - 2) ∧
        (V - v₀ < W - w₀ → V - W < W - 1 → c₀ < mC - 2 ∨ a₀ = mB - 3) ∧
        (Multiset.replicate (mB - 3 - a₀) W + Multiset.replicate (mC - 2 - c₀) V +
          {if W - w₀ < V - v₀ then (V - v₀) - (W - w₀) else (W - w₀) - (V - v₀),
            if W - 1 < V - W then (V - W) - (W - 1) else (W - 1) - (V - W)}).gcd * (f₁ - 2) ≤
          (d - d₀ - (W + 1)) - min (W - w₀) (V - v₀) - min (W - 1) (V - W))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 0 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hres := h3_c2h_f3_const1_both (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
    (W := W) (V := V) (w₂ := 1) (v₂ := W) (d₂ := W + 1)
    (mB := mB - 3) (sB_av := 0) (mC := mC - 2) (sC_av := sC - 1 - rC)
    (rB := 0) (rC := rC) (d₀ := d₀) (a₀ := a₀) (b₀ := 0) (w₀ := w₀) (c₀ := c₀) (e₀ := e₀) (v₀ := v₀)
    (B₂' := {W}) (C₂' := {1})
    hf₀3 hf₁3 hd_eq hW3 (by clear * - hW3 hWV; omega) (by clear * - hW3; omega) hWsA
    (by clear * - hW3; omega) hWV (by clear * - hW3 hWV; omega)
    (by simp) (by simp only [Multiset.sum_singleton]; clear * -; omega) (by simp)
    (by have h := h3_m2_x1 (x := W) (w₂ := 1) (by clear * - hW3; omega) le_rfl (by clear * - hW3; omega)
        rw [show W + 1 - 1 = W by clear * -; omega] at h; exact h)
    (by clear * - hcard hmB3 hmC2 hsC hf₀3 hf₁3; omega)
    (by simp only [Multiset.sum_singleton]
        have : (mB - 3) * W + 3 * W = mB * W := by rw [← add_mul, show mB - 3 + 3 = mB by clear * - hmB3; omega]
        clear * - this hBsum; omega)
    (by simp only [Multiset.sum_singleton]
        have : (mC - 2) * V + 2 * V = mC * V := h3_sub2_mul_add2 mC V hmC2
        clear * - this hCsum hsC; omega)
    hd₀_lo hd₀_hi ha₀ le_rfl hc₀ he₀ (by clear * - hk0; omega) hw₀1 hw₀_lt (by clear * - hd₀_B; omega)
    hv₀1 hv₀_lt hd₀_C hwv₀ hwv₁ (by simpa only [Nat.sub_zero, zero_add, add_zero] using hm1_ok)
  clear hm1_ok
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, Multiset.replicate_zero, add_zero, h3_cons2_eq_rep2, h3_singleton_eq_rep1]
    have h1 : Multiset.replicate 2 W + Multiset.replicate (mB - 3) W + Multiset.replicate 1 W =
        Multiset.replicate mB W := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, show 2 + (mB - 3) + 1 = mB by clear * - hmB3; omega]
    rw [← h1]; simp only [add_zero]; ac_rfl
  · rw [hfz, h3_cons2_eq_rep2, h3_singleton_eq_rep1]
    have h1 : Multiset.replicate 2 V + Multiset.replicate (mC - 2) V = Multiset.replicate mC V := by
      rw [← Multiset.replicate_add, show 2 + (mC - 2) = mC by clear * - hmC2; omega]
    have h2 : Multiset.replicate (sC - 1 - rC + rC) 1 + Multiset.replicate 1 1 =
        Multiset.replicate sC 1 := by
      rw [← Multiset.replicate_add, show sC - 1 - rC + rC + 1 = sC by clear * - hsC; omega]
    rw [← h1, ← h2]; ac_rfl

/-- Wrapper of `h3_c2h_f3_const1_both` for `B₂' = {W, 1}, C₂' = ∅` (`d₂ = W + 2 < V`) when
    `sB = 1, sC = 0`. -/
private lemma h3_3A_c2h_starB_sC0 {d f₀ f₁ sA W V mB mC d₀ a₀ w₀ c₀ v₀ : ℕ}
    (hf₀3 : 3 ≤ f₀) (hf₁3 : 3 ≤ f₁)
    (hd_eq : f₀ + f₁ + 3 + sA = d)
    (hW3 : 3 ≤ W) (hW2V : W + 2 < V) (hWsA : W + 2 ≤ 3 + sA)
    (hmB3 : 3 ≤ mB) (hmC2 : 2 ≤ mC)
    (hcard : mB + 1 + mC = f₀ + f₁)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hd₀_lo : f₀ ≤ d₀) (hd₀_hi : d₀ ≤ d - (W + 2) - f₁)
    (ha₀ : a₀ ≤ mB - 3) (hc₀ : c₀ ≤ mC - 2) (hk0 : a₀ + c₀ = f₀ - 3)
    (hw₀1 : 1 ≤ w₀) (hw₀_lt : w₀ < W) (hd₀_B : a₀ * W + w₀ = d₀)
    (hv₀1 : 1 ≤ v₀) (hv₀_lt : v₀ < V) (hd₀_C : c₀ * V + v₀ = d₀)
    (hwv₀ : 3 ≤ w₀ + v₀) (hwv₁ : 3 ≤ (W - w₀) + (V - v₀))
    (hm1_ok :
      ((W - w₀) + 1 = V - v₀ ∧ (W - w₀) - 1 ≤ (d - d₀ - (W + 2)) - f₁) ∨
      ((V - v₀) + 1 = W - w₀ ∧ (V - v₀) - 1 ≤ (d - d₀ - (W + 2)) - f₁) ∨
      ((W - 1) + 1 = V - (W + 2) ∧ (W - 1) - 1 ≤ (d - d₀ - (W + 2)) - f₁) ∨
      ((V - (W + 2)) + 1 = W - 1 ∧ (V - (W + 2)) - 1 ≤ (d - d₀ - (W + 2)) - f₁) ∨
      (W - w₀ ≠ V - v₀ ∧ W - 1 ≠ V - (W + 2) ∧
        (min (W - w₀) (V - v₀) - 1) + (min (W - 1) (V - (W + 2)) - 1) ≤ (d - d₀ - (W + 2)) - f₁ ∧
        (W - w₀ < V - v₀ → W - 1 < V - (W + 2) → a₀ < mB - 3 ∨ c₀ = mC - 2) ∧
        (V - v₀ < W - w₀ → V - (W + 2) < W - 1 → c₀ < mC - 2 ∨ a₀ = mB - 3) ∧
        (Multiset.replicate (mB - 3 - a₀) W + Multiset.replicate (mC - 2 - c₀) V +
          {if W - w₀ < V - v₀ then (V - v₀) - (W - w₀) else (W - w₀) - (V - v₀),
            if W - 1 < V - (W + 2) then (V - (W + 2)) - (W - 1) else (W - 1) - (V - (W + 2))}).gcd *
          (f₁ - 2) ≤ (d - d₀ - (W + 2)) - min (W - w₀) (V - v₀) - min (W - 1) (V - (W + 2)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₁ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hres := h3_c2h_f3_const1_both (d := d) (f₀ := f₀) (f₁ := f₁) (sA := sA)
    (W := W) (V := V) (w₂ := 1) (v₂ := W + 2) (d₂ := W + 2)
    (mB := mB - 3) (sB_av := 0) (mC := mC - 2) (sC_av := 0)
    (rB := 0) (rC := 0) (d₀ := d₀) (a₀ := a₀) (b₀ := 0) (w₀ := w₀) (c₀ := c₀) (e₀ := 0) (v₀ := v₀)
    (B₂' := {W, 1}) (C₂' := 0)
    hf₀3 hf₁3 hd_eq hW3 (by clear * - hW3 hW2V; omega) (by clear * - hW3; omega) hWsA
    (by clear * - hW3; omega) hW2V (by clear * - hW3 hW2V; omega)
    (by simp) (by simp only [Multiset.sum_pair]; clear * -; omega) (by simp)
    (by have h := h3_m2_starB (x₁ := W) (x₂ := 1) (by clear * - hW3; omega) le_rfl
        rw [show 1 + W + 1 = W + 2 by clear * -; omega] at h; exact h)
    (by clear * - hcard hmB3 hmC2 hf₀3 hf₁3; omega)
    (by simp only [Multiset.sum_pair]
        have : (mB - 3) * W + 3 * W = mB * W := by rw [← add_mul, show mB - 3 + 3 = mB by clear * - hmB3; omega]
        clear * - this hBsum; omega)
    (by simp only [Multiset.sum_zero]
        have : (mC - 2) * V + 2 * V = mC * V := h3_sub2_mul_add2 mC V hmC2
        clear * - this hCsum; omega)
    hd₀_lo hd₀_hi ha₀ le_rfl hc₀ le_rfl (by clear * - hk0; omega) hw₀1 hw₀_lt (by clear * - hd₀_B; omega)
    hv₀1 hv₀_lt (by clear * - hd₀_C; omega) hwv₀ hwv₁ (Or.inr hm1_ok)
  clear hm1_ok
  rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, add_zero, Multiset.replicate_zero, add_zero, h3_cons2_eq_rep2]
    have hpair : ({W, 1} : Multiset ℕ) = Multiset.replicate 1 W + Multiset.replicate 1 1 := by
      rw [Multiset.replicate_one, Multiset.replicate_one]; rfl
    rw [hpair]
    have h1 : Multiset.replicate 2 W + Multiset.replicate (mB - 3) W + Multiset.replicate 1 W =
        Multiset.replicate mB W := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add, show 2 + (mB - 3) + 1 = mB by clear * - hmB3; omega]
    rw [← h1]; ac_rfl
  · rw [hfz, add_zero, add_zero, h3_cons2_eq_rep2]
    have h1 : Multiset.replicate 2 V + Multiset.replicate (mC - 2) V = Multiset.replicate mC V := by
      rw [← Multiset.replicate_add, show 2 + (mC - 2) = mC by clear * - hmC2; omega]
    rw [← h1]; simp

/-- Exact `BT` killer for `W = 3, sB = 0, sA = 1, 6 ≤ V, q + 14 ≤ 3 * V` (`3 ≤ mC`):
    uses `B₁ = {3^(mB + 3 - V)}`, `e₁ = 0, e₂ = 1, s = 0, t = 2 * V - 11, g₂ = V`. -/
private lemma h3_3A_bt_sB0_W3_sA1 {d p q V mB mC sC : ℕ}
    {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate 1 1)
    (hb_eq : b = Multiset.replicate mB 3 + Multiset.replicate 0 1)
    (hc_eq : c = Multiset.replicate mC V + Multiset.replicate sC 1)
    (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp7 : 7 ≤ p) (hV6 : 6 ≤ V)
    (_hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + 1 = d)
    (hcard : mB + mC + sC = p + q)
    (hBsum : mB * 3 = d) (hCsum : mC * V + sC = d)
    (hq_ub : q + 14 ≤ 3 * V)
    (hbt : ¬(∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, b, c} ∧
      B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
      ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
      f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
      ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
      let sub (X : Multiset ℕ) f x y e r :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
       if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
       else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
      sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧
      ok (B - B1) g2 b1 b2 e2 (A.count 1 - s))) :
    False := by
  have hmB_eq : mB + 4 = (V - 1) * mC := by
    have : (V - 1) * mC + mC = mC * V := by rw [← add_one_mul, show V - 1 + 1 = V by omega, mul_comm]
    clear * - this hBsum hCsum hcard hd_eq; omega
  have hmB_ge : 3 * V - 7 ≤ mB := by
    have : (V - 1) * 3 ≤ (V - 1) * mC := Nat.mul_le_mul_left _ hmC3
    clear * - this hmB_eq hV6; omega
  have hsC_gt : 2 * V - 11 < sC := by
    have h1 : 3 * (V - 1) ≤ (V - 1) * mC := by
      have := Nat.mul_le_mul_left (V - 1) hmC3; clear * - this; omega
    have h2 : (2 * V - 3) * 3 ≤ (2 * V - 3) * mC := Nat.mul_le_mul_left _ hmC3
    have h3 : (2 * V - 3) * mC = sC + 12 := by
      have h3a : (V - 1) * mC + (V - 1) * mC = (2 * V - 2) * mC := by
        rw [← add_mul, show (V - 1) + (V - 1) = 2 * V - 2 by omega]
      have h3b : (2 * V - 3) * mC + mC = (2 * V - 2) * mC := by
        rw [← add_one_mul, show 2 * V - 3 + 1 = 2 * V - 2 by omega]
      clear * - h3a h3b hmB_eq hBsum hcard hd_eq; omega
    clear * - h2 h3 hV6; omega
  set k := mB + 3 - V
  set B1 := Multiset.replicate k 3
  set B2 := Multiset.replicate (V - 3) 3
  have hb_sp : b = B1 + B2 := by
    rw [hb_eq, Multiset.replicate_zero, add_zero]
    simp only [B1, B2]; rw [← Multiset.replicate_add, show k + (V - 3) = mB by clear * - hmB_ge hV6; omega]
  have hB1_le : B1 ≤ b := by rw [hb_sp]; exact Multiset.le_add_right _ _
  have hBsub : b - B1 = B2 := by rw [hb_sp, add_comm, Multiset.add_sub_cancel_right]
  have ha1 : a.count 1 = 1 := by
    rw [ha_eq, Multiset.replicate_one]
    simp only [Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> omega
  have hc1 : c.count 1 = sC := by
    rw [hc_eq, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate_self]
    rw [if_neg (by omega), zero_add]
  have hCcard : c.card = mC + sC := by rw [hc_eq, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
  apply hbt
  refine ⟨a, b, c, B1, rfl, hB1_le, ?_, ?_, 0, by omega, 1, le_rfl, 0, by omega,
    2 * V - 11, by rw [hc1]; omega, 3 * k - 1, by clear * - hmB_ge hV6; omega, V, by omega,
    ?_, ?_, ?_, p - (3 * k - 1), q - 1, V - 1, V - 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [B1]; clear * - hmB_ge hV6; omega
  · rw [hb_sp]; simp [B1, B2]; omega
  · simp [B1]; clear * - hmB_ge hV6; omega
  · simp [B1]; clear * - hBsum hmB_ge hV6; omega
  · simp [B1, hCcard]; clear * - hBsum hcard hd_eq hmB_ge hV6; omega
  · clear * - hq_ub hBsum hd_eq hmB_ge hV6 hq4 hp7; omega
  · omega
  · omega
  · omega
  · -- sub a (3*k - 1) (p - (3*k - 1)) (q - 1) 0 0
    simp only [ite_true, Multiset.replicate_zero, add_zero]
    rw [show 3 * k - 1 + (p - (3 * k - 1)) = p by clear * - hq_ub hBsum hd_eq hmB_ge hV6; omega,
      show q - 1 + 1 = q by omega, ha_eq]
    exact Multiset.cons_le_cons p (Multiset.cons_le_cons q (Multiset.zero_le _))
  · -- sub c V (V - 1) (V - 1) 1 (2*V - 11)
    simp only [one_ne_zero, ite_false, show V - 1 + 1 = V by omega]
    rw [hc_eq]
    have hV3 : ({V, V, V} : Multiset ℕ) ≤ Multiset.replicate mC V := by
      have : ({V, V, V} : Multiset ℕ) = Multiset.replicate 3 V := by
        simp [Multiset.replicate_succ]
      rw [this]; exact (Multiset.replicate_le_replicate V).mpr hmC3
    exact add_le_add hV3 ((Multiset.replicate_le_replicate 1).mpr (by omega))
  · -- ok B1 (3*k - 1) (V - 1) (V - 1) 0 (c.count 1 - (2*V - 11))
    right; refine ⟨Or.inr (Or.inl (by rw [hc1]; omega)), ?_⟩
    simp only [ite_true]
    exact ⟨by clear * - hmB_ge hV6; omega, 3,
      Multiset.mem_replicate.mpr ⟨by clear * - hmB_ge hV6; omega, rfl⟩, by omega, by omega⟩
  · -- ok (b - B1) V (p - (3*k - 1)) (q - 1) 1 (a.count 1 - 0)
    rw [hBsub]; right; refine ⟨Or.inr (Or.inl (by rw [ha1]; omega)), ?_⟩
    simp only [one_ne_zero, ite_false]
    refine ⟨Or.inl ⟨3, Multiset.mem_replicate.mpr ⟨by omega, rfl⟩, le_rfl⟩, ?_⟩
    intro ⟨_, hq2⟩; omega

/-- Exact `Tri3 (d₃ = 3)` solver for `Z1a` exception 1:
    `sC = 0, 3 ≤ sB, sA = 1, V ∣ q, W ≤ q / V + 4` (`3 ≤ W, 4 ≤ V`). -/
private lemma h3_3A_sC0_sBge3_tri3_qV {d p q W V mB sB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC) (hsB3 : 3 ≤ sB)
    (hd_eq : p + q + 3 + 1 = d)
    (hcard : mB + sB + mC = p + q)
    (hBsum : mB * W + sB = d) (hCsum : mC * V = d)
    (hVq : q % V = 0) (hW_le : W ≤ q / V + 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases h443 : q = 4 ∧ V = 4 ∧ W = 3
  · rcases h443 with ⟨rfl, rfl, rfl⟩
    rcases h3_3A_tri3_d3 (f₁ := 4) (f₂ := p) (sA := 1) (W := 3) (V := 4)
      (mB := mB) (sB := sB) (mC := mC) (sC := 0) (u₁ := 1) (z₁ := 2)
      (w₁₂ := 1) (v₁₂ := 2) (a₁ := 0) (b₁ := 1) (c₁ := 0) (e₁ := 0)
      (by omega) (by omega) (by clear * - hd_eq; omega) le_rfl (by omega) hmB3 hmC3
      (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega) (Or.inl ⟨rfl, rfl⟩)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Nat.zero_le _) (by clear * - hsB3; omega) (Nat.zero_le _) le_rfl rfl rfl (by omega)
      (by clear * - hd_eq; omega) (Or.inl (by omega)) (Or.inl (by clear * - hsB3; omega)) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  set c₀ := q / V - 1
  have hq_eq : (c₀ + 1) * V = q := by
    have hdm : V * (q / V) = q := by have := Nat.div_add_mod q V; omega
    have hpos : 1 ≤ q / V := by
      by_contra h0; push Not at h0; have h0' : q / V = 0 := Nat.lt_one_iff.mp h0
      rw [h0', mul_zero] at hdm; omega
    rw [show c₀ + 1 = q / V by omega, mul_comm]; exact hdm
  have hc₀_le : c₀ ≤ mC - 3 := by
    have h1 : 2 * ((c₀ + 1) * V) + 4 ≤ mC * V := by clear * - hq_eq hd_eq hqp hCsum; omega
    by_contra hgt; push Not at hgt
    have h2 : mC * V ≤ (2 * (c₀ + 1)) * V := Nat.mul_le_mul_right V (by clear * - hgt hmC3; omega)
    have h3 : (2 * (c₀ + 1)) * V = 2 * ((c₀ + 1) * V) := by ring
    clear * - h1 h2 h3; omega
  have hwrap : ∀ d₀ u₁ z₁ v01 : ℕ,
      (u₁ = 1 ∧ z₁ = 2) ∨ (u₁ = 2 ∧ z₁ = 1) →
      (d₀ = q ∨ d₀ = q + 1) →
      1 ≤ v01 → v01 < V → c₀ * V + v01 + (V - z₁) = d₀ →
      W ≤ c₀ + 2 + (d₀ - q) + u₁ →
      let rem := c₀ + 3 + (d₀ - q) + u₁ - W
      let a₀ := (rem - 1) / (W - 1)
      let w01 := (rem - 1) % (W - 1) + 1
      let b₀ := q - 3 - c₀ - a₀
      a₀ ≤ mB - 3 → 1 ≤ b₀ → b₀ ≤ sB - 1 →
      3 ≤ w01 + v01 → 3 ≤ (W - w01) + (V - v01) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate 1 1 ∧
        fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
        fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro d₀ u₁ z₁ v01 huz hd0 hv1 hvlt hCeq hrem_pos rem a₀ w01 b₀ ha₀ hb1 hbsB hwv1 hwv2
    have hrem1 : 1 ≤ rem := by clear * - hrem_pos; omega
    have hw01_lt : w01 < W := by have := Nat.mod_lt (rem - 1) (show 0 < W - 1 by omega); omega
    have ha_rem : a₀ * (W - 1) + w01 = rem := by
      have hdiv := Nat.div_add_mod (rem - 1) (W - 1)
      rw [mul_comm] at hdiv
      change a₀ * (W - 1) + (rem - 1) % (W - 1) = rem - 1 at hdiv
      change a₀ * (W - 1) + ((rem - 1) % (W - 1) + 1) = rem
      clear * - hdiv hrem1; omega
    have hq_c0 : (c₀ + 1) * 4 ≤ q := by rw [← hq_eq]; exact Nat.mul_le_mul_left _ hV4
    have ha_le_q : a₀ ≤ q - 3 - c₀ := by
      have : a₀ * 2 ≤ a₀ * (W - 1) := Nat.mul_le_mul_left a₀ (by omega)
      clear * - this ha_rem hq_c0 hd0 huz hW3; omega
    have hB_eq : a₀ * W + b₀ + w01 + (W - u₁) = d₀ := by
      have hmulW : a₀ * (W - 1) + a₀ = a₀ * W := h3_mul_sub1_add a₀ W (by omega)
      have hb_add : b₀ + a₀ + c₀ + 3 = q := by
        have h1 : b₀ + a₀ = q - 3 - c₀ := Nat.sub_add_cancel ha_le_q
        clear * - h1 hq_c0; omega
      have hrem_eq : rem + W = c₀ + 3 + (d₀ - q) + u₁ := by clear * - hrem_pos; omega
      clear * - hmulW ha_rem hb_add hrem_eq hd0 huz hW3; omega
    rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := 1) (W := W) (V := V)
      (mB := mB) (sB := sB) (mC := mC) (sC := 0) (u₁ := u₁) (z₁ := z₁)
      (w₁₂ := w01) (v₁₂ := v01) (a₁ := a₀) (b₁ := b₀) (c₁ := c₀) (e₁ := 0)
      (by omega) (by omega) (by clear * - hd_eq; omega) hW3 (by omega) hmB3 hmC3
      (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega) huz
      (by omega) hw01_lt hv1 hvlt hwv1 hwv2
      (by rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      ha₀ (by omega) hc₀_le le_rfl (by
        have h1 : b₀ + a₀ = q - 3 - c₀ := Nat.sub_add_cancel ha_le_q
        clear * - h1 hq_c0; omega)
      (by rw [hB_eq, add_zero]; exact hCeq.symm)
      (by rw [hB_eq]; clear * - hd0; omega)
      (by rw [hB_eq]; clear * - hd0 hd_eq; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  -- Shared bounds: mC, sB, and mB - 3!
  have hmC_ge : 2 * c₀ + 3 ≤ mC := by
    have h1 : (2 * c₀ + 2) * V < mC * V := by
      have : (2 * c₀ + 2) * V = 2 * ((c₀ + 1) * V) := by ring
      clear * - this hq_eq hd_eq hqp hCsum; omega
    have := Nat.lt_of_mul_lt_mul_right h1; omega
  have hsB_ge_q : q - 2 ≤ sB := by
    by_cases h04 : c₀ = 0 ∧ V = 4
    · have hq4e : q = 4 := by rw [← hq_eq, h04.1, h04.2]
      clear * - hq4e hsB3; omega
    have ⟨hgB, hgC, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := sB) (mC := mC) (sC := 0)
      hW3 (by omega) hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
    have h1 : (V - 1) * mC = mB + sB + 4 := by clear * - hgC; omega
    have h2 : 2 * sB + 12 ≥ (2 * V - 3) * mC := by
      have h2a : 2 * ((V - 1) * mC) = (2 * V - 2) * mC := by rw [← mul_assoc, show 2 * (V - 1) = 2 * V - 2 by omega]
      have h2b : (2 * V - 3) * mC + mC = (2 * V - 2) * mC := by rw [← add_one_mul, show 2 * V - 3 + 1 = 2 * V - 2 by omega]
      have h2c : 2 * mB ≤ mC + 4 := by
        have := Nat.mul_le_mul_right mB (show 2 ≤ W - 1 by omega); clear * - this hgB; omega
      clear * - h2a h2b h2c h1; omega
    have h3 : (2 * V - 3) * (2 * c₀ + 3) ≤ (2 * V - 3) * mC := Nat.mul_le_mul_left _ hmC_ge
    have h4 : 2 * ((c₀ + 1) * V) + 8 ≤ (2 * V - 3) * (2 * c₀ + 3) := by
      have h4a : (2 * V - 3) * (2 * c₀ + 3) + 3 * (2 * c₀ + 3) = (2 * V) * (2 * c₀ + 3) := by
        rw [← add_mul, show 2 * V - 3 + 3 = 2 * V by omega]
      have h4b : (2 * V) * (2 * c₀ + 3) = 2 * ((c₀ + 1) * V) + 2 * (c₀ * V) + 4 * V := by ring
      have h4c : c₀ * 4 ≤ c₀ * V := Nat.mul_le_mul_left c₀ hV4
      clear * - h4a h4b h4c hV4 h04; omega
    clear * - h2 h3 h4 hq_eq; omega
  have ha_ub_aux : ∀ rem : ℕ, rem ≤ c₀ + 6 - W → (rem - 1) / (W - 1) ≤ mB - 3 := by
    intro rem hrem
    by_cases hrem_le : rem ≤ W - 1
    · rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
    · have ⟨hgB, _, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := sB) (mC := mC) (sC := 0)
        hW3 (by omega) hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
      by_contra hgt; push Not at hgt
      have h2 : (mB - 2) * (W - 1) ≤ ((rem - 1) / (W - 1)) * (W - 1) :=
        Nat.mul_le_mul_right _ (by clear * - hgt hmB3; omega)
      have h3 : ((rem - 1) / (W - 1)) * (W - 1) ≤ rem - 1 := Nat.div_mul_le_self _ _
      have h4 : (mB - 2) * (W - 1) + 2 * (W - 1) = (W - 1) * mB := by
        rw [mul_comm (W - 1) mB, ← add_mul, show mB - 2 + 2 = mB by omega]
      clear * - h2 h3 h4 hgB hrem hmC_ge hrem_le hW3; omega
  -- Try Option B: d₀ = q + 1, u₁ = 2, z₁ = 1, v01 = 2 (works whenever W ≥ 4 or w01 + 2 ≥ 3 and (W-w01)+(V-2) ≥ 3!)
  -- Only blocked if W = 3 ∧ V = 4 ∧ w01 = 2 (i.e. rem is even)! In that case Option A (d₀ = q + 1, u₁ = 1, z₁ = 2, v01 = 3) has rem' = rem - 1 (odd -> w01 = 1)!
  set remB := c₀ + 6 - W
  set wB := (remB - 1) % (W - 1) + 1
  by_cases hB_ok : 3 ≤ (W - wB) + (V - 2)
  · have hremB_eq : c₀ + 3 + (q + 1 - q) + 2 - W = remB := by clear * -; omega
    exact hwrap (q + 1) 2 1 2 (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) (by omega) (by omega)
      (by have hm : (c₀ + 1) * V = c₀ * V + V := by ring
          clear * - hm hq_eq hV4; omega)
      (by clear * - hW_le; omega)
      (ha_ub_aux _ (by clear * - hW3; omega))
      (by rw [hremB_eq]
          have h1 : (c₀ + 1) * 4 ≤ q := by rw [← hq_eq]; exact Nat.mul_le_mul_left _ hV4
          have h2 : (remB - 1) / (W - 1) ≤ (remB - 1) / 2 := Nat.div_le_div_left (by omega) (by omega)
          by_cases hV5 : 5 ≤ V
          · have h1' : (c₀ + 1) * 5 ≤ q := by rw [← hq_eq]; exact Nat.mul_le_mul_left _ hV5
            clear * - h1' h2 hW3; omega
          · by_cases hc1 : 1 ≤ c₀
            · clear * - h1 h2 hc1 hW3; omega
            · have hc0 : c₀ = 0 := by omega
              have hV4e : V = 4 := by omega
              have hq4e : q = 4 := by rw [← hq_eq, hc0, hV4e]
              have hW4 : 4 ≤ W := by
                by_contra hlt; exact h443 ⟨hq4e, hV4e, by omega⟩
              have hdiv0 : (remB - 1) / (W - 1) = 0 :=
                Nat.div_eq_of_lt (by simp only [remB, hc0]; clear * - hW4; omega)
              rw [hdiv0]; clear * - hq4e hc0; omega)
      (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (by clear * - hsB_ge_q hq4; omega)))
      (by omega) (by rw [hremB_eq]; exact hB_ok)
  · -- Forces V = 4 and wB = W - 1 (so (W - 1) | remB); switch to Option A (d₀ = q + 1, u₁ = 1, z₁ = 2, v01 = 3)!
    have hV4e : V = 4 := by clear * - hB_ok hV4; omega
    have hwB_eq : wB = W - 1 := by
      have : wB < W := by have := Nat.mod_lt (remB - 1) (show 0 < W - 1 by omega); omega
      clear * - hB_ok this hV4; omega
    have hremA_pos : W ≤ c₀ + 4 := by
      by_contra hgt
      have hremB1 : remB = 1 := by clear * - hgt hW_le; omega
      have : wB = 1 := by simp only [wB, hremB1]; simp
      clear * - this hwB_eq hW3; omega
    have hwA_eq : (c₀ + 5 - W - 1) % (W - 1) + 1 = W - 2 := by
      have hmodB : (remB - 1) % (W - 1) = W - 2 := by clear * - hwB_eq hW3; omega
      have h1 : remB - 1 = (c₀ + 5 - W - 1) + 1 := by clear * - hremA_pos hW3; omega
      have hlt : (c₀ + 5 - W - 1) % (W - 1) < W - 1 := Nat.mod_lt _ (by omega)
      have h2 := congrArg (· % (W - 1)) h1
      rw [hmodB, Nat.add_mod] at h2
      by_cases h0 : (c₀ + 5 - W - 1) % (W - 1) = W - 2
      · rw [h0, show W - 2 + 1 % (W - 1) = W - 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega, Nat.mod_self] at h2
        clear * - h2 hW3; omega
      · have hmod1 : 1 % (W - 1) = 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1, Nat.mod_eq_of_lt (by omega)] at h2; omega
    have hremA_eq : c₀ + 3 + (q + 1 - q) + 1 - W = c₀ + 5 - W := by clear * -; omega
    exact hwrap (q + 1) 1 2 3 (Or.inl ⟨rfl, rfl⟩) (Or.inr rfl) (by omega) (by omega)
      (by have hm : (c₀ + 1) * V = c₀ * V + V := by ring
          clear * - hm hq_eq hV4; omega)
      (by clear * - hremA_pos; omega)
      (ha_ub_aux _ (by clear * - hW3; omega))
      (by rw [hremA_eq]
          have h1 : (c₀ + 1) * 4 ≤ q := by rw [← hq_eq]; exact Nat.mul_le_mul_left _ hV4
          have h2 : (c₀ + 5 - W - 1) / (W - 1) ≤ (c₀ + 5 - W - 1) / 2 := Nat.div_le_div_left (by omega) (by omega)
          clear * - h1 h2 hW3; omega)
      (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (by clear * - hsB_ge_q hq4; omega)))
      (by omega) (by rw [hremA_eq, hwA_eq]; clear * - hW3 hV4; omega)

/-- Monotonicity of `c1MaxK` in `t`. -/
private lemma h3_c1MaxK_mono {W mB sB t₁ t₂ : ℕ} (_hW3 : 3 ≤ W) (h : t₁ ≤ t₂) :
    c1MaxK W mB sB t₁ ≤ c1MaxK W mB sB t₂ := by
  unfold c1MaxK
  split_ifs with h1 h2 h2
  · omega
  · exact le_min (by omega) (le_trans (show t₁ - 1 ≤ sB by omega) (Nat.le_add_right sB _))
  · omega
  · exact min_le_min le_rfl (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) sB)

/-- Modular shift helper: `(A + d_pos - d_neg) % M = 0` iff `(A % M + d_pos) % M = d_neg % M`. -/
private lemma h3_mod_shift_zero {A d_pos d_neg M : ℕ} (hM : 0 < M)
    (hle : d_neg ≤ A + d_pos) :
    (A + d_pos - d_neg) % M = 0 ↔ (A % M + d_pos) % M = d_neg % M := by
  have hsub : A + d_pos - d_neg + d_neg = A + d_pos := by omega
  have hmodA : (A + d_pos) % M = (A % M + d_pos) % M := by
    rw [Nat.add_mod, Nat.add_mod (A % M) d_pos, Nat.mod_mod A M]
  constructor
  · intro h0
    have h1 := congrArg (· % M) hsub
    rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, hmodA] at h1
    exact h1.symm
  · intro heq
    set x := A + d_pos - d_neg
    have h1 := congrArg (· % M) hsub
    rw [hmodA, heq] at h1
    have h2 : (x % M + d_neg % M) % M = d_neg % M := by rw [← Nat.add_mod]; exact h1
    have hxlt := Nat.mod_lt x hM
    have hdlt := Nat.mod_lt d_neg hM
    by_cases hlt : x % M + d_neg % M < M
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have : (x % M + d_neg % M) % M = x % M + d_neg % M - M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at h2; omega

/-- Explicit `Tri3 (d₃ = 3)` witness for `sC = 0, 2 ≤ sB, 1 ≤ sA` at `(q, V) = (4, 4)` with
    `W ∈ {3, 4, 5}`, and at `(q, W, V) = (5, 3, 5)` with `3 ≤ sB`. -/
private lemma h3_3A_sC0_small_q_tri3 {d p q sA W V mB sB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA1 : 1 ≤ sA)
    (hW3 : 3 ≤ W) (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + sB + mC = p + q)
    (hBsum : mB * W + sB = d) (hCsum : mC * V = d)
    (hcase : (q = 4 ∧ V = 4 ∧ (W = 3 ∨ W = 4 ∨ W = 5) ∧ 2 ≤ sB) ∨
      (q = 5 ∧ W = 3 ∧ V = 5 ∧ 3 ≤ sB)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgo : ∀ u₁ z₁ w₁₂ v₁₂ b₁ : ℕ,
      (u₁ = 1 ∧ z₁ = 2) ∨ (u₁ = 2 ∧ z₁ = 1) →
      1 ≤ w₁₂ → w₁₂ < W → 1 ≤ v₁₂ → v₁₂ < V →
      3 ≤ w₁₂ + v₁₂ → 3 ≤ (W - w₁₂) + (V - v₁₂) →
      3 ≤ (W - u₁) + (V - z₁) → 3 ≤ (W - (3 - u₁)) + (V - (3 - z₁)) →
      1 ≤ b₁ → b₁ + 1 ≤ sB → b₁ = q - 3 →
      b₁ + w₁₂ + (W - u₁) = v₁₂ + (V - z₁) →
      q ≤ b₁ + w₁₂ + (W - u₁) → b₁ + w₁₂ + (W - u₁) + p + 3 ≤ d →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
        fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro u₁ z₁ w₁₂ v₁₂ b₁ huz hw1 hwlt hv1 hvlt hwv1 hwv2 hwv3 hwv4 hb1 hbsB hbq hB1 hdlo hdhi
    rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := sA) (W := W) (V := V)
      (mB := mB) (sB := sB) (mC := mC) (sC := 0) (u₁ := u₁) (z₁ := z₁)
      (w₁₂ := w₁₂) (v₁₂ := v₁₂) (a₁ := 0) (b₁ := b₁) (c₁ := 0) (e₁ := 0)
      (by omega) (by omega) (by clear * - hd_eq; omega) hW3 (by omega) hmB3 hmC3
      (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega) huz
      hw1 hwlt hv1 hvlt hwv1 hwv2 hwv3 hwv4 (Nat.zero_le _) (by omega) (Nat.zero_le _) le_rfl
      (by omega) (by simpa only [zero_mul, zero_add] using hB1)
      (by simpa only [zero_mul, zero_add] using hdlo)
      (by simpa only [zero_mul, zero_add] using hdhi)
      (Or.inl (by omega)) (Or.inl (by omega)) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  rcases hcase with ⟨rfl, rfl, hW345, hsB2⟩ | ⟨rfl, rfl, rfl, hsB3⟩
  · rcases hW345 with rfl | rfl | rfl
    · exact hgo 2 1 2 1 1 (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) le_rfl (by omega)
        (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) rfl rfl (by omega) (by omega)
    · exact hgo 1 2 1 3 1 (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) rfl rfl (by omega) (by omega)
    · exact hgo 2 1 1 2 1 (Or.inr ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) le_rfl (by omega) rfl rfl (by omega) (by omega)
  · exact hgo 1 2 1 2 2 (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl (by omega) (by omega)

/-- Upper bound `q - 3 ≤ c1MaxK W (mB - 2) (sB - 3) (R - 1) + (R - 1) / V` for `Z1a` (`4 ≤ sB`).
    Simultaneously discharges `hhi` and eliminates `R_DIV` in `h3_c1_ivt_oneZero`. -/
private lemma h3_3A_Z1a_hi_Rm1 {d p q sA W V mB sB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA1 : 1 ≤ sA)
    (hW3 : 3 ≤ W) (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC) (hsB4 : 4 ≤ sB)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + sB + mC = p + q)
    (hBsum : mB * W + sB = d) (hCsum : mC * V = d) :
    let R := min (q + sA) (min ((mB - 2) * W + (sB - 3) + (W - 1)) ((mC - 2) * V + (V - 1)))
    q + 1 ≤ R ∧ q - 3 ≤ c1MaxK W (mB - 2) (sB - 3) (R - 1) + (R - 1) / V := by
  intro R
  have hB_end : (mB - 2) * W + (sB - 3) + (W - 1) = d - W - 4 := by
    have : (mB - 2) * W + 2 * W = mB * W := h3_sub2_mul_add2 mB W (by omega)
    clear * - this hBsum hW3 hsB4; omega
  have hC_end : (mC - 2) * V + (V - 1) = d - V - 1 := by
    have : (mC - 2) * V + 2 * V = mC * V := h3_sub2_mul_add2 mC V (by omega)
    clear * - this hCsum hV4; omega
  have h3W : 3 * W + 4 ≤ d := by
    have := Nat.mul_le_mul_right W hmB3; clear * - this hBsum hsB4; omega
  have hq1_le_R : q + 1 ≤ R := by
    refine le_min (by omega) (le_min ?_ ?_)
    · rw [hB_end]; clear * - h3W hd_eq hqp hp7 hq4 hsA1; omega
    · rw [hC_end]
      have h3V : 3 * V ≤ d := by
        have := Nat.mul_le_mul_right V hmC3; clear * - this hCsum; omega
      clear * - h3V hd_eq hqp hp7 hq4 hsA1 hV4; omega
  refine ⟨hq1_le_R, ?_⟩
  have hR_le1 : R ≤ q + sA := min_le_left _ _
  have hR_le2 : R ≤ d - W - 4 := by rw [← hB_end]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hR_le3 : R ≤ d - V - 1 := by rw [← hC_end]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  by_cases hR1 : R = q + sA
  · have hRm1 : R - 1 = d - p - 4 := by clear * - hR1 hd_eq; omega
    have hp_ge_W : W + 1 ≤ p := by clear * - hR1 hR_le2 hd_eq h3W; omega
    set t' := p - W + 1
    have htsum : (mB - 2) * W + (sB - 3) + W ≤ (R - 1) + t' := by
      have : (mB - 2) * W + 2 * W = mB * W := h3_sub2_mul_add2 mB W (by omega)
      clear * - this hBsum hRm1 hp_ge_W hsB4 hW3; omega
    have ht'_le : t' ≤ (mB - 2) * W + (sB - 3) + (W - 1) := by
      rw [hB_end]; clear * - hp_ge_W hd_eq hq4 hsA1 h3W; omega
    have hdual := c1MaxK_ge_dual (W := W) (mB := mB - 2) (sB := sB - 3) (t := R - 1) (t' := t')
      hW3 htsum (by clear * - hq1_le_R hq4; omega) ht'_le
    have hdivC : mC ≤ (R - 1) / V + (p + 3) / V + 1 := by
      have h1 := Nat.div_add_mod (R - 1) V
      have h2 := Nat.div_add_mod (p + 3) V
      have h3 := Nat.mod_lt (R - 1) (show 0 < V by omega)
      have h4 := Nat.mod_lt (p + 3) (show 0 < V by omega)
      have hsum_R : (R - 1) + (p + 3) + 1 = mC * V := by clear * - hRm1 hCsum hd_eq hq1_le_R hq4; omega
      have hlt : mC * V < V * ((R - 1) / V + (p + 3) / V + 2) := by
        have : V * ((R - 1) / V + (p + 3) / V + 2) =
            V * ((R - 1) / V) + V * ((p + 3) / V) + 2 * V := by ring
        clear * - this h1 h2 h3 h4 hsum_R hV4; omega
      rw [mul_comm V] at hlt
      have := Nat.lt_of_mul_lt_mul_right hlt; omega
    have hmin_t' : c1MinK W (mB - 2) t' + (p + 3) / V ≤ p - 3 := by
      have hdivV : (p + 3) / V ≤ (p + 3) / 4 := Nat.div_le_div_left hV4 (by omega)
      unfold c1MinK; split_ifs with h1
      · have hdivW : t' / W ≤ (p - 2) / 3 := by
          have h1' : t' ≤ p - 2 := by clear * - hp_ge_W hW3; omega
          exact le_trans (Nat.div_le_div_right h1') (Nat.div_le_div_left hW3 (by omega))
        clear * - hdivW hdivV hp7; omega
      · have ⟨hgB, _, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := sB) (mC := mC) (sC := 0)
          hW3 (by omega) hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
        have hmul_sub : (W - 1) * (mB - 1) + (W - 1) = mC + 3 + sA := by
          have : (W - 1) * (mB - 1) + (W - 1) = (W - 1) * mB := by
            rw [← mul_add_one, show mB - 1 + 1 = mB by omega]
          clear * - this hgB; omega
        have hdiv_mC : (p + 3) / V ≤ mC - 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm V]
          have : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
          clear * - this hCsum hd_eq hq4 hsA1 hV4; omega
        have h1' : (W - 1) * (mB - 1) < t' := by
          have ha : (mB - 1) * (W - 1) + (mB - 1) = (mB - 1) * W := h3_mul_sub1_add (mB - 1) W (by omega)
          have hb : (mB - 2) * W + W = (mB - 1) * W := by rw [← add_one_mul, show mB - 2 + 1 = mB - 1 by omega]
          rw [mul_comm] at ha; clear * - ha hb h1 hmB3 hW3; omega
        rw [show mB - 2 + 1 = mB - 1 by omega]
        clear * - h1' hmul_sub hdiv_mC hmC3 hW3 hp_ge_W hsA1 hp7; omega
    clear * - hdual hdivC hmin_t' hcard hmB3 hsB4 hmC3 hp7 hq4; omega
  · by_cases hR2 : R = d - W - 4
    · have hRm1 : R - 1 = (mB - 2) * W + (sB - 3) + (W - 2) := by clear * - hR2 hB_end hW3; omega
      have hfull : c1MaxK W (mB - 2) (sB - 3) (R - 1) = mB + sB - 5 := by
        unfold c1MaxK; split_ifs with h1
        · have hmW : 3 ≤ (mB - 2) * W := by
            have := Nat.mul_le_mul (show 1 ≤ mB - 2 by omega) hW3; omega
          clear * - h1 hRm1 hmW hW3; omega
        · rw [min_eq_left ?_]
          · clear * - hmB3 hsB4; omega
          · have : (R - 1 - (sB - 3) - 1) = (mB - 2) * W + (W - 3) := by clear * - hRm1 hW3; omega
            rw [this, mul_comm (mB - 2) W, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (show W - 3 < W by omega), add_zero]
            clear * - hmB3 hsB4; omega
      rw [hfull]
      have h2p : mC + 7 ≤ 2 * p := by clear * - hcard hqp hmB3 hsB4; omega
      have hW_ub : 3 * (W + 5) ≤ mC * V + 11 := by clear * - h3W hCsum; omega
      have hdivC : mC ≤ (R - 1) / V + (W + 5) / V + 1 := by
        have h1 := Nat.div_add_mod (R - 1) V
        have h2 := Nat.div_add_mod (W + 5) V
        have h3 := Nat.mod_lt (R - 1) (show 0 < V by omega)
        have h4 := Nat.mod_lt (W + 5) (show 0 < V by omega)
        have hsum : (R - 1) + (W + 5) = mC * V := by clear * - hR2 hCsum h3W hW3; omega
        have hlt : mC * V < V * ((R - 1) / V + (W + 5) / V + 2) := by
          have : V * ((R - 1) / V + (W + 5) / V + 2) =
              V * ((R - 1) / V) + V * ((W + 5) / V) + 2 * V := by ring
          clear * - this h1 h2 h3 h4 hsum hV4; omega
        rw [mul_comm V] at hlt
        have := Nat.lt_of_mul_lt_mul_right hlt; omega
      have hW_div : 3 * ((W + 5) / V) ≤ mC + 2 := by
        have h1 : ((W + 5) / V) * V ≤ W + 5 := Nat.div_mul_le_self _ _
        have h2 : (3 * ((W + 5) / V)) * V ≤ 3 * (W + 5) := by
          have : (3 * ((W + 5) / V)) * V = 3 * (((W + 5) / V) * V) := by ring
          rw [this]; exact Nat.mul_le_mul_left 3 h1
        have h3 : (3 * ((W + 5) / V)) * V < (mC + 3) * V := by
          have : (mC + 3) * V = mC * V + 3 * V := by ring
          clear * - this h2 hW_ub hV4; omega
        have := Nat.lt_of_mul_lt_mul_right h3; omega
      clear * - h2p hdivC hW_div hcard hmB3 hsB4 hmC3; omega
    · have hR3 : R = d - V - 1 := by clear * - hR1 hR2 hR_le1 hR_le2 hR_le3 hB_end hC_end; omega
      have h3V : 3 * V ≤ d := by
        have := Nat.mul_le_mul_right V hmC3; clear * - this hCsum; omega
      have hW2V : W + 3 ≤ V := by clear * - hR3 hR_le2 h3V hV4; omega
      have hdivC : (R - 1) / V = mC - 2 := by
        have h1 : R - 1 = (mC - 2) * V + (V - 2) := by clear * - hR3 hC_end hV4; omega
        rw [h1, mul_comm (mC - 2) V, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show V - 2 < V by omega), add_zero]
      rw [hdivC]
      set t' := V - W - 1
      have htsum : (mB - 2) * W + (sB - 3) + W ≤ (R - 1) + t' := by
        have : (mB - 2) * W + 2 * W = mB * W := h3_sub2_mul_add2 mB W (by omega)
        clear * - this hBsum hR3 hW2V hsB4 hW3; omega
      have ht'_le : t' ≤ (mB - 2) * W + (sB - 3) + (W - 1) := by
        rw [hB_end]
        clear * - h3V hW2V hW3 hV4; omega
      have hdual := c1MaxK_ge_dual (W := W) (mB := mB - 2) (sB := sB - 3) (t := R - 1) (t' := t')
        hW3 htsum (by clear * - hq1_le_R hq4; omega) ht'_le
      have hmin_t' : c1MinK W (mB - 2) t' ≤ p - 4 := by
        unfold c1MinK; split_ifs with h1
        · have h3V' : 3 * V ≤ mB * W + sB := by
            have := Nat.mul_le_mul_right V hmC3; clear * - this hCsum hBsum; omega
          have hdiv3 : 3 * (t' / W) ≤ mB + sB - 1 := by
            have h1' : (t' / W) * W ≤ t' := Nat.div_mul_le_self _ _
            have h2' : (3 * (t' / W)) * W ≤ 3 * t' := by
              have : (3 * (t' / W)) * W = 3 * ((t' / W) * W) := by ring
              rw [this]; exact Nat.mul_le_mul_left 3 h1'
            have h3' : 3 * (t' / W) * W + 3 * W + 3 ≤ mB * W + sB := by clear * - h2' h3V' hW2V; omega
            have h4' : sB ≤ sB * W := Nat.le_mul_of_pos_right sB (by omega)
            have h5' : (3 * (t' / W) + 1) * W < (mB + sB) * W := by
              have ha : (3 * (t' / W) + 1) * W = 3 * (t' / W) * W + W := by ring
              have hb : (mB + sB) * W = mB * W + sB * W := by ring
              clear * - ha hb h3' h4' hW3; omega
            have := Nat.lt_of_mul_lt_mul_right h5'; omega
          have h2p : mB + sB + 3 ≤ 2 * p := by clear * - hcard hqp hmC3; omega
          clear * - hdiv3 h2p hp7; omega
        · have ⟨hgB, _, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := sB) (mC := mC) (sC := 0)
            hW3 (by omega) hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
          have h1' : (W - 1) * (mB - 2 + 1) + (W - 1) = (W - 1) * mB := by
            rw [← mul_add_one, show mB - 2 + 1 + 1 = mB by omega]
          have hV_le : 3 * V ≤ p + q + 3 + sA := by
            have := Nat.mul_le_mul_right V hmC3; clear * - this hCsum hd_eq; omega
          have h23 : 2 * ((W - 1) * mB) ≤ 3 * ((W - 1) * (mB - 2 + 1)) := by
            have : 2 * (W - 1) ≤ (W - 1) * (mB - 2 + 1) := by
              rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
            clear * - h1' this; omega
          clear * - hV_le h23 hgB hqp hmC3 hW3 hp7 hW2V; omega
      clear * - hdual hmin_t' hcard hmB3 hsB4 hmC3 hq4 hp7; omega

/-- Complete `Z1a` solver for `sC = 0, 4 ≤ sB, 4 ≤ W ∨ 5 ≤ sB, 3 ≤ W, 4 ≤ V, 1 ≤ sA`. -/
private lemma h3_3A_sC0_sB_ge4_main {d p q sA W V mB sB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA1 : 1 ≤ sA)
    (hW3 : 3 ≤ W) (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hsB4 : 4 ≤ sB) (hWsB : 4 ≤ W ∨ 5 ≤ sB)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + sB + mC = p + q)
    (hBsum : mB * W + sB = d) (hCsum : mC * V = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hq4e : q = 4 ∧ V = 4 ∧ (W = 3 ∨ W = 4 ∨ W = 5)
  · exact h3_3A_sC0_small_q_tri3 hq4 hqp hp7 hsA1 hW3 hV4 hmB3 hmC3 hd_eq hcard hBsum hCsum
      (Or.inl ⟨hq4e.1, hq4e.2.1, hq4e.2.2, by omega⟩)
  by_cases hq5e : q = 5 ∧ W = 3 ∧ V = 5
  · exact h3_3A_sC0_small_q_tri3 hq4 hqp hp7 hsA1 hW3 hV4 hmB3 hmC3 hd_eq hcard hBsum hCsum
      (Or.inr ⟨hq5e.1, hq5e.2.1, hq5e.2.2, by omega⟩)
  by_cases hqV : sA = 1 ∧ q % V = 0 ∧ W ≤ q / V + 4
  · rw [hqV.1] at hd_eq ⊢
    exact h3_3A_sC0_sBge3_tri3_qV hq4 hqp hp7 hW3 hV4 hmB3 hmC3 (by omega) hd_eq hcard hBsum hCsum
      hqV.2.1 hqV.2.2
  have ⟨hgB, _, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := sB) (mC := mC) (sC := 0)
    hW3 (by omega) hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
  have h23 : 2 * ((W - 1) * mB) ≤ 3 * ((W - 1) * (mB - 1)) := by
    have h23a : (W - 1) * (mB - 1) + (W - 1) = (W - 1) * mB := by
      rw [← mul_add_one, show mB - 1 + 1 = mB by omega]
    have h23b : 2 * (W - 1) ≤ (W - 1) * (mB - 1) := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    clear * - h23a h23b; omega
  have h2qV : 2 * (q / V) ≤ mC - 1 := by
    have h1 : (q / V) * V ≤ q := Nat.div_mul_le_self q V
    have h2 : (2 * (q / V)) * V < mC * V := by
      have : (2 * (q / V)) * V = 2 * ((q / V) * V) := by ring
      clear * - this h1 hCsum hd_eq hqp hsA1; omega
    have := Nat.lt_of_mul_lt_mul_right h2; omega
  have hbr2_ok : q / V + 4 ≤ (W - 1) * (mB - 1) := by
    have : 3 * ((W - 1) * (mB - 1)) ≥ 2 * (mC + 3 + sA) := by clear * - h23 hgB; omega
    clear * - this h2qV hmC3 hsA1; omega
  set R := min (q + sA) (min ((mB - 2) * W + (sB - 3) + (W - 1)) ((mC - 2) * V + (V - 1)))
  have ⟨hq1_le_R, hhi_Rm1⟩ := h3_3A_Z1a_hi_Rm1 hq4 hqp hp7 hsA1 hW3 hV4 hmB3 hmC3 hsB4
    hd_eq hcard hBsum hCsum
  change q + 1 ≤ R at hq1_le_R
  change q - 3 ≤ c1MaxK W (mB - 2) (sB - 3) (R - 1) + (R - 1) / V at hhi_Rm1
  have hlo_q : c1MinK W (mB - 2) q + q / V ≤ q - 3 := by
    unfold c1MinK; split_ifs with h1
    · have hW : q / W ≤ q / 3 := Nat.div_le_div_left hW3 (by omega)
      have hV : q / V ≤ q / 4 := Nat.div_le_div_left hV4 (by omega)
      by_cases hq5 : 5 ≤ q
      · clear * - hW hV hq5; omega
      · have hq4e' : q = 4 := by omega
        subst hq4e'
        by_cases hV5 : 5 ≤ V
        · rw [Nat.div_eq_of_lt (show 4 < V by omega)]; clear * - hW; omega
        · have hV4e : V = 4 := by omega
          have hW6 : 6 ≤ W := by clear * - hq4e hV4e hW3; omega
          rw [Nat.div_eq_of_lt (show 4 < W by omega), hV4e]
    · have h1' : (W - 1) * (mB - 1) < q := by
        have ha : (mB - 1) * (W - 1) + (mB - 1) = (mB - 1) * W := h3_mul_sub1_add (mB - 1) W (by omega)
        have hb : (mB - 2) * W + W = (mB - 1) * W := by rw [← add_one_mul, show mB - 2 + 1 = mB - 1 by omega]
        rw [mul_comm] at ha; clear * - ha hb h1 hmB3 hW3; omega
      rw [show mB - 2 + 1 = mB - 1 by omega]; clear * - h1' hbr2_ok; omega
  have hhi_R : q - 3 ≤ c1MaxK W (mB - 2) (sB - 3) R + R / V := by
    have h1 := h3_c1MaxK_mono (W := W) (mB := mB - 2) (sB := sB - 3) hW3 (show R - 1 ≤ R by omega)
    have h2 : (R - 1) / V ≤ R / V := Nat.div_le_div_right (by omega)
    clear * - hhi_Rm1 h1 h2; omega
  have hR_B : R ≤ (mB - 2) * W + (sB - 3) + (W - 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hR_B3 : W = 3 → R ≤ (mB - 2) * W + (sB - 3) + 1 := by
    intro h3; rw [h3]; rw [h3] at hBsum
    have h1 : R ≤ q + sA := min_le_left _ _
    have h2 : (mB - 2) * 3 + (sB - 3) + 1 = d - 8 := by clear * - hBsum hmB3 hsB4; omega
    clear * - h1 h2 hd_eq hp7; omega
  have hR_C : R ≤ (mC - 2) * V + (V - 1) := le_trans (min_le_right _ _) (min_le_right _ _)
  rcases h3_c1_ivt_oneZero (W := W) (mB := mB - 2) (sB := sB - 3) (V := V) (mC := mC - 2)
    (L := q) (R := R) (K := q - 3) hW3 (by omega) (by omega) (by omega)
    (by rcases hWsB with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    (Or.inr (by omega))
    (by omega) (by omega) hR_B hR_B3 hR_C hlo_q hhi_R with
    hsol | hldiv | hrdiv | hllo | hrhi
  · rcases hsol with ⟨d₀, a₀, b₀, w₀, c₀, v₀, hdL, hdR, ha₀, hb₀, hc₀, hcnt,
      hw₀1, hw₀lt, hB0, hv₀1, hv₀lt, hC0, hwv₀, hwv₁⟩
    have hdR' : d₀ ≤ d - 3 - p := by
      have : R ≤ q + sA := min_le_left _ _
      clear * - hdR this hd_eq; omega
    rcases h3_3A_c2h_star3C (f₀ := q) (f₁ := p) (sA := sA) (W := W) (V := V)
      (mB := mB) (sB := sB) (mC := mC) (sC := 0) (rB := 1) (rC := 0)
      (d₀ := d₀) (a₀ := a₀) (b₀ := b₀) (w₀ := w₀) (c₀ := c₀) (e₀ := 0) (v₀ := v₀)
      (by omega) (by omega) (by clear * - hd_eq; omega) hW3 hV4 (by omega) (by omega)
      (by omega) le_rfl le_rfl (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
      hdL hdR' ha₀ (by omega) hc₀ le_rfl (by omega) hw₀1 hw₀lt hB0 hv₀1 hv₀lt (by omega)
      hwv₀ hwv₁ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  · exfalso
    rcases hldiv with ⟨hVq, hEq | hgt⟩
    · omega
    · have hdiv_p : (q + 1) / V = q / V := by
        have hdm : V * (q / V) = q := by have := Nat.div_add_mod q V; omega
        have h1 : V * (q / V) + 1 = q + 1 := by omega
        have h2 := congrArg (· / V) h1
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show 1 < V by omega), add_zero] at h2; exact h2.symm
      rw [hdiv_p] at hgt
      unfold c1MinK at hgt; split_ifs at hgt with h1
      · have hW : (q + 1) / W ≤ (q + 1) / 3 := Nat.div_le_div_left hW3 (by omega)
        have hV : q / V ≤ q / 4 := Nat.div_le_div_left hV4 (by omega)
        by_cases hq6 : 6 ≤ q
        · clear * - hgt hW hV hq6; omega
        · by_cases hq4' : q = 4
          · subst hq4'
            have hV4e : V = 4 := by
              have hdm : V * (4 / V) = 4 := by have := Nat.div_add_mod 4 V; omega
              have hpos : 1 ≤ 4 / V := by
                by_contra h0; push Not at h0; have h0' : 4 / V = 0 := Nat.lt_one_iff.mp h0
                rw [h0', mul_zero] at hdm; omega
              have := Nat.mul_le_mul_left V hpos; clear * - this hdm hV4; omega
            have hW6 : 6 ≤ W := by clear * - hq4e hV4e hW3; omega
            rw [Nat.div_eq_of_lt (show 5 < W by omega), hV4e] at hgt; omega
          · have hq5' : q = 5 := by omega
            subst hq5'
            have hV5e : V = 5 := by
              have hdm : V * (5 / V) = 5 := by have := Nat.div_add_mod 5 V; omega
              have hpos : 1 ≤ 5 / V := by
                by_contra h0; push Not at h0; have h0' : 5 / V = 0 := Nat.lt_one_iff.mp h0
                rw [h0', mul_zero] at hdm; omega
              have := Nat.mul_le_mul_left V hpos
              by_cases hV4e : V = 4
              · rw [hV4e] at hVq; omega
              · clear * - this hdm hV4 hV4e; omega
            have hW4 : 4 ≤ W := by by_contra hlt; exact hq5e ⟨rfl, by omega, hV5e⟩
            have : (5 + 1) / W ≤ 6 / 4 := Nat.div_le_div_left hW4 (by omega)
            rw [hV5e] at hgt; clear * - hgt this; omega
      · have h1' : (W - 1) * (mB - 1) < q + 1 := by
          have ha : (mB - 1) * (W - 1) + (mB - 1) = (mB - 1) * W := h3_mul_sub1_add (mB - 1) W (by omega)
          have hb : (mB - 2) * W + W = (mB - 1) * W := by rw [← add_one_mul, show mB - 2 + 1 = mB - 1 by omega]
          rw [mul_comm] at ha; clear * - ha hb h1 hmB3 hW3; omega
        rw [show mB - 2 + 1 = mB - 1 by omega] at hgt; clear * - h1' hgt hbr2_ok; omega
  · exfalso; rcases hrdiv with ⟨_, hEq | hlt⟩ <;> omega
  · rcases hllo with ⟨_, a₀, b₀, c₀, ha₀, hb₀, hc₀, hcnt, hB0, hC0⟩
    have hb₀1 : 1 ≤ b₀ := by
      by_contra h0; push Not at h0; have hb0 : b₀ = 0 := by omega
      have h1 : a₀ * 3 ≤ a₀ * W := Nat.mul_le_mul_left a₀ hW3
      have h2 : c₀ * 4 ≤ c₀ * V := Nat.mul_le_mul_left c₀ hV4
      have h3 : q + W + V ≤ 11 := by clear * - h1 h2 hB0 hC0 hcnt hb0 hW3 hV4; omega
      have : q = 4 ∧ W = 3 ∧ V = 4 := by clear * - h3 hq4 hW3 hV4; omega
      exact hq4e ⟨this.1, this.2.2, Or.inl this.2.1⟩
    have hc₀_le : c₀ ≤ mC - 3 := by
      have h1 : (2 * (c₀ + 1)) * V ≤ mC * V := by
        have : (2 * (c₀ + 1)) * V = 2 * (c₀ * V + V) := by ring
        clear * - this hC0 hCsum hd_eq hqp hsA1 hV4; omega
      have := Nat.le_of_mul_le_mul_right h1 (by omega); omega
    have ha₀_le : a₀ ≤ mB - 3 := by
      by_contra hgt; push Not at hgt
      have hae : a₀ = mB - 2 := by omega
      have hsub : (W - 1) * (a₀ + 1) = c₀ + 3 := by
        have hs1 : a₀ * (W - 1) + a₀ = a₀ * W := h3_mul_sub1_add a₀ W (by omega)
        have hs2 : (W - 1) * (a₀ + 1) = a₀ * (W - 1) + (W - 1) := by ring
        clear * - hs1 hs2 hB0 hcnt hW3 hq4; omega
      rw [hae, show mB - 2 + 1 = mB - 1 by omega] at hsub
      have h2c : 2 * (c₀ + 1) ≤ mC := by
        have h1 : (2 * (c₀ + 1)) * V ≤ mC * V := by
          have : (2 * (c₀ + 1)) * V = 2 * (c₀ * V + V) := by ring
          clear * - this hC0 hCsum hd_eq hqp hsA1 hV4; omega
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      have : 3 * (c₀ + 3) ≥ 2 * (mC + 3 + sA) := by clear * - h23 hgB hsub; omega
      clear * - this h2c hsA1; omega
    rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := sA) (W := W) (V := V)
      (mB := mB) (sB := sB) (mC := mC) (sC := 0) (u₁ := 1) (z₁ := 2)
      (w₁₂ := 1) (v₁₂ := 2) (a₁ := a₀) (b₁ := b₀) (c₁ := c₀) (e₁ := 0)
      (by omega) (by omega) (by clear * - hd_eq; omega) hW3 (by omega) hmB3 hmC3
      (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega) (Or.inl ⟨rfl, rfl⟩)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by clear * - hW3 hV4; omega)
      (by clear * - hW3 hV4; omega) (by clear * - hW3 hV4; omega)
      ha₀_le (by omega) hc₀_le le_rfl (by omega)
      (by clear * - hB0 hC0 hW3 hV4; omega)
      (by clear * - hB0 hW3; omega)
      (by clear * - hB0 hd_eq hsA1 hW3; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  · rcases hrhi with ⟨_, a₀, b₀, c₀, ha₀, hb₀, hc₀, hcnt, hB0, hC0, _, _⟩
    have hc₀1 : 1 ≤ c₀ := by
      by_contra h0; push Not at h0; have hc0 : c₀ = 0 := by omega
      rw [hc0, zero_mul] at hC0; clear * - hC0 hq1_le_R hq4; omega
    have ha₀1 : 1 ≤ a₀ := by
      by_contra h0; push Not at h0; have ha0 : a₀ = 0 := by omega
      rw [ha0, zero_mul, zero_add] at hB0; clear * - hB0 hcnt ha0 hq1_le_R hq4; omega
    have hR_le1 : R ≤ q + sA := min_le_left _ _
    rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := sA) (W := W) (V := V)
      (mB := mB) (sB := sB) (mC := mC) (sC := 0) (u₁ := 2) (z₁ := 1)
      (w₁₂ := 1) (v₁₂ := 2) (a₁ := a₀ - 1) (b₁ := b₀ + 2) (c₁ := c₀ - 1) (e₁ := 0)
      (by omega) (by omega) (by clear * - hd_eq; omega) hW3 (by omega) hmB3 hmC3
      (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega) (Or.inr ⟨rfl, rfl⟩)
      le_rfl (by omega) (by omega) (by omega) (by omega) (by clear * - hW3 hV4; omega)
      (by clear * - hW3 hV4; omega) (by clear * - hW3 hV4; omega)
      (by omega) (by omega) (by omega) le_rfl (by clear * - hcnt ha₀1 hc₀1; omega)
      (by have h1 : (a₀ - 1) * W + W = a₀ * W := h3_sub1_mul_add a₀ W ha₀1
          have h2 : (c₀ - 1) * V + V = c₀ * V := h3_sub1_mul_add c₀ V hc₀1
          clear * - h1 h2 hB0 hC0 hW3 hV4; omega)
      (by have h1 : (a₀ - 1) * W + W = a₀ * W := h3_sub1_mul_add a₀ W ha₀1
          clear * - h1 hB0 hq1_le_R hW3; omega)
      (by have h1 : (a₀ - 1) * W + W = a₀ * W := h3_sub1_mul_add a₀ W ha₀1
          clear * - h1 hB0 hR_le1 hd_eq hW3; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩

/-- `Tri3 (d₃ = 3)` branch (`r ≠ V`) for `h3_3A_sC0_sB_small`. -/
private lemma h3_3A_sC0_sB_small_tri {d p q sA W V mB sB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (_hsA1 : 1 ≤ sA)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hsB2 : 2 ≤ sB) (hsB4 : sB ≤ 4) (hsB4W : sB = 4 → W = 3)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + sB + mC = p + q)
    (hBsum : mB * W + sB = d) (hCsum : mC * V = d)
    (hC1 : V ≤ (q - 2) * W) (hC2 : W + 1 ≤ (q - 2) * V)
    (hrV : ((q - 2) * W + 1) % (W + V) ≠ V) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set r := ((q - 2) * W + 1) % (W + V)
  have hr_lt : r < W + V := Nat.mod_lt _ (by omega)
  have hqW1 : (q - 4) * W + W = (q - 3) * W := by rw [← add_one_mul, show q - 4 + 1 = q - 3 by omega]
  have hqW2 : (q - 3) * W + W = (q - 2) * W := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
  have hstep_tri : ∀ u₁ z₁ w₁₂ v₁₂ : ℕ,
      (u₁ = 1 ∧ z₁ = 2) ∨ (u₁ = 2 ∧ z₁ = 1) →
      1 ≤ w₁₂ → w₁₂ < W → 1 ≤ v₁₂ → v₁₂ < V →
      3 ≤ w₁₂ + v₁₂ → 3 ≤ (W - w₁₂) + (V - v₁₂) →
      v₁₂ + (V - z₁) ≤ (q - 4) * W + 1 + w₁₂ + (W - u₁) →
      ((q - 4) * W + 1 + w₁₂ + (W - u₁) - v₁₂ - (V - z₁)) % (W + V) = 0 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
        fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
        fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro u₁ z₁ w₁₂ v₁₂ huz hw1 hwlt hv1 hvlt hwv1 hwv2 hge hmod
    set num := (q - 4) * W + 1 + w₁₂ + (W - u₁) - v₁₂ - (V - z₁)
    set c₁ := num / (W + V)
    have hmul : c₁ * (W + V) = num := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have hc₁_le_q : c₁ ≤ q - 4 := by
      by_contra hgt; push Not at hgt
      have h1 : (q - 3) * (W + V) ≤ c₁ * (W + V) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (q - 3) * (W + V) = (q - 3) * W + (q - 3) * V := by ring
      have h3 : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
      rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (clear * - h1 h2 h3 hmul hge hqW1 hqW2 hC2 hwlt hv1 hW3 hV3; omega)
    set a₁ := q - 4 - c₁
    have hB1_eq : a₁ * W + 1 + w₁₂ + (W - u₁) = c₁ * V + 0 + v₁₂ + (V - z₁) := by
      have h1 : a₁ * W + c₁ * W = (q - 4) * W := by
        rw [← add_mul, show a₁ + c₁ = q - 4 by clear * - hc₁_le_q hq4; omega]
      have h2 : c₁ * (W + V) = c₁ * W + c₁ * V := by ring
      clear * - h1 h2 hmul hge hW3 hV3; omega
    set d₁ := a₁ * W + 1 + w₁₂ + (W - u₁)
    have hd₁_lo : q ≤ d₁ := by
      have h1 : a₁ * 3 ≤ a₁ * W := Nat.mul_le_mul_left a₁ hW3
      have h2 : c₁ * 3 ≤ c₁ * V := Nat.mul_le_mul_left c₁ hV3
      rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (clear * - h1 h2 hB1_eq hc₁_le_q hwv1 hWV7 hW3 hV3 hq4; omega)
    have ha₁_le : a₁ ≤ mB - 3 := by
      by_contra hgt; push Not at hgt
      have h1 : (mB - 2) * W ≤ a₁ * W := Nat.mul_le_mul_right W (by omega)
      have h2c : 2 * c₁ + mB + 4 ≤ mC + sB := by clear * - hgt hcard hqp hc₁_le_q hq4; omega
      have h2d1_hi : 2 * d₁ + 4 ≤ (2 * c₁ + 4) * V := by
        have : (2 * c₁ + 4) * V = 2 * (c₁ * V + 2 * V) := by ring
        rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this hB1_eq hvlt hV3; omega)
      have h2d1_lo : 2 * ((mB - 1) * W) ≤ 2 * d₁ := by
        have : (mB - 1) * W = (mB - 2) * W + W := by rw [← add_one_mul, show mB - 2 + 1 = mB - 1 by omega]
        rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this h1 hw1 hW3; omega)
      by_cases hmB4 : 4 ≤ mB
      · have h2c4 : 2 * c₁ + 4 ≤ mC := by clear * - h2c hmB4 hsB4; omega
        have hle1 : (2 * c₁ + 4) * V ≤ mC * V := Nat.mul_le_mul_right V h2c4
        have h4W : 4 * W ≤ mB * W := Nat.mul_le_mul_right W hmB4
        have hsub : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
        clear * - h2d1_hi h2d1_lo hle1 h4W hsub hBsum hCsum hW3 hsB4; omega
      · have hmB3e : mB = 3 := by omega
        have hmC4 : 4 ≤ mC := by clear * - hcard hmB3e hsB4 hp7 hq4; omega
        have hsub : (mB - 1) * W = 2 * W := by rw [hmB3e]
        have h3W : 3 * W + sB = mC * V := by rw [← hmB3e, hBsum, hCsum]
        have h4V : 4 * V ≤ mC * V := Nat.mul_le_mul_right V hmC4
        by_cases hsB4e : sB = 4
        · have hW3e := hsB4W hsB4e
          rw [hW3e, hsB4e] at h3W; clear * - h3W h4V hW3e hWV7; omega
        · have h2c0 : 2 * c₁ + 4 ≤ mC := by clear * - h2c hmB3e hsB4e hsB4; omega
          have hle0 : (2 * c₁ + 4) * V ≤ mC * V := Nat.mul_le_mul_right V h2c0
          clear * - h2d1_hi h2d1_lo hle0 hsub h3W hW3 hsB4e hsB4; omega
    have hc₁_le : c₁ ≤ mC - 3 := by
      by_contra hgt; push Not at hgt
      have h1 : (mC - 2) * V ≤ c₁ * V := Nat.mul_le_mul_right V (by omega)
      have h2a : 2 * a₁ + mC + 4 ≤ mB + sB := by clear * - hgt hcard hqp hc₁_le_q hq4; omega
      have h2d1_hi : 2 * d₁ + 2 ≤ (2 * a₁ + 4) * W := by
        have : (2 * a₁ + 4) * W = 2 * (a₁ * W + 2 * W) := by ring
        rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this hwlt hW3; omega)
      have h2d1_lo : 2 * ((mC - 1) * V) ≤ 2 * d₁ + 2 := by
        have : (mC - 1) * V = (mC - 2) * V + V := by rw [← add_one_mul, show mC - 2 + 1 = mC - 1 by omega]
        rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this h1 hB1_eq hv1 hV3; omega)
      by_cases hmC4 : 4 ≤ mC
      · have h2a4 : 2 * a₁ + 4 ≤ mB := by clear * - h2a hmC4 hsB4; omega
        have hle1 : (2 * a₁ + 4) * W ≤ mB * W := Nat.mul_le_mul_right W h2a4
        have h4V : 4 * V ≤ mC * V := Nat.mul_le_mul_right V hmC4
        have hsub : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
        clear * - h2d1_hi h2d1_lo hle1 h4V hsub hBsum hCsum hV3 hsB4; omega
      · have hmC3e : mC = 3 := by omega
        have hmB4 : 4 ≤ mB := by clear * - hcard hmC3e hsB4 hp7 hq4; omega
        have hsub : (mC - 1) * V = 2 * V := by rw [hmC3e]
        have h3V : 3 * V = mB * W + sB := by rw [← hmC3e, hCsum, hBsum]
        have h4W : 4 * W ≤ mB * W := Nat.mul_le_mul_right W hmB4
        by_cases hsB4e : sB = 4
        · have hW3e := hsB4W hsB4e
          have h2a1 : 2 * a₁ + 4 ≤ mB + 1 := by clear * - h2a hmC3e hsB4; omega
          have hle1 : (2 * a₁ + 4) * 3 ≤ (mB + 1) * 3 := Nat.mul_le_mul_right 3 h2a1
          rw [hW3e] at h2d1_hi h3V h4W
          clear * - h2d1_hi h2d1_lo hle1 hsub h3V h4W hsB4e; omega
        · have h2a0 : 2 * a₁ + 4 ≤ mB := by clear * - h2a hmC3e hsB4e hsB4; omega
          have hle0 : (2 * a₁ + 4) * W ≤ mB * W := Nat.mul_le_mul_right W h2a0
          clear * - h2d1_hi h2d1_lo hle0 hsub h3V h4W hW3 hsB4e hsB4; omega
    have hd₁_hi : d₁ + p + 3 ≤ d := by
      have hB2 : (mB - 3 - a₁) * W + (sB - 1) + (W - w₁₂) + (W - (3 - u₁)) = d - 3 - d₁ := by
        have : (mB - 3 - a₁) * W + a₁ * W + 3 * W = mB * W := by
          rw [← add_mul, ← add_mul, show mB - 3 - a₁ + a₁ + 3 = mB by clear * - ha₁_le hmB3; omega]
        rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this hBsum hwlt hsB2 hW3; omega)
      have hC2 : (mC - 3 - c₁) * V + (V - v₁₂) + (V - (3 - z₁)) = d - 3 - d₁ := by
        have : (mC - 3 - c₁) * V + c₁ * V + 3 * V = mC * V := by
          rw [← add_mul, ← add_mul, show mC - 3 - c₁ + c₁ + 3 = mC by clear * - hc₁_le hmC3; omega]
        rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this hCsum hB1_eq hvlt hV3; omega)
      have h1 : (mB - 3 - a₁) * 3 ≤ (mB - 3 - a₁) * W := Nat.mul_le_mul_left _ hW3
      have h2 : (mC - 3 - c₁) * 3 ≤ (mC - 3 - c₁) * V := Nat.mul_le_mul_left _ hV3
      have hcnt2 : (mB - 3 - a₁) + (mC - 3 - c₁) + (sB - 1) = p - 3 := by
        clear * - hcard ha₁_le hc₁_le hmB3 hmC3 hc₁_le_q hq4 hsB2; omega
      have h2d2 : 2 * (d - 3 - d₁) ≥ 3 * (p - 3) - 2 * (sB - 1) + 3 + (W + V - 3) := by
        rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hB2 hC2 h1 h2 hcnt2 hwv2 hW3 hV3; omega)
      clear * - h2d2 hWV7 hsB4 hp7; omega
    rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := sA) (W := W) (V := V)
      (mB := mB) (sB := sB) (mC := mC) (sC := 0) (u₁ := u₁) (z₁ := z₁)
      (w₁₂ := w₁₂) (v₁₂ := v₁₂) (a₁ := a₁) (b₁ := 1) (c₁ := c₁) (e₁ := 0)
      (by omega) (by omega) (by clear * - hd_eq; omega) hW3 hV3 hmB3 hmC3
      (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega) huz
      hw1 hwlt hv1 hvlt hwv1 hwv2
      (by rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      ha₁_le (by omega) hc₁_le le_rfl (by clear * - hc₁_le_q hq4; omega) hB1_eq hd₁_lo hd₁_hi
      (Or.inl (by omega)) (Or.inl (by omega)) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  have hge_of_r : r ≤ V - 1 → W + V + r ≤ (q - 2) * W + 1 := by
    intro hrle
    have hdiv := Nat.div_add_mod ((q - 2) * W + 1) (W + V)
    have hq1 : 1 ≤ ((q - 2) * W + 1) / (W + V) := by
      by_contra h0; push Not at h0; have h0' : ((q - 2) * W + 1) / (W + V) = 0 := Nat.lt_one_iff.mp h0
      rw [h0', mul_zero, zero_add] at hdiv
      have hlt : (q - 2) * W + 1 ≤ V - 1 := by clear * - hdiv hrle; omega
      clear * - hlt hC1 hV3; omega
    have := Nat.mul_le_mul_left (W + V) hq1; clear * - this hdiv; omega
  by_cases hr0 : r = 0
  · exact hstep_tri 1 2 1 2 (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by clear * - hWV7 hW3 hV3; omega)
      (by have := hge_of_r (by omega); clear * - this hqW1 hqW2 hW3 hV3; omega)
      (by have h1 : (q - 4) * W + 1 + 1 + (W - 1) - 2 - (V - 2) = (q - 2) * W + 1 + 0 - (W + V) := by
            have := hge_of_r (by omega); clear * - this hqW1 hqW2 hW3 hV3; omega
          rw [h1, h3_mod_shift_zero (by omega) (by have := hge_of_r (by omega); omega),
            show ((q - 2) * W + 1) % (W + V) = r by rfl, hr0, Nat.mod_self]; simp)
  · by_cases hr1 : r = 1
    · by_cases hV4 : 4 ≤ V
      · exact hstep_tri 1 2 1 3 (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega)
          (by omega) (by clear * - hWV7 hW3 hV4; omega)
          (by have := hge_of_r (by omega); clear * - this hqW1 hqW2 hW3 hV4 hr1; omega)
          (by have h1 : (q - 4) * W + 1 + 1 + (W - 1) - 3 - (V - 2) = (q - 2) * W + 1 + 0 - (W + V + 1) := by
                have := hge_of_r (by omega); clear * - this hqW1 hqW2 hW3 hV4 hr1; omega
              rw [h1, h3_mod_shift_zero (by omega) (by have := hge_of_r (by omega); omega),
                show ((q - 2) * W + 1) % (W + V) = r by rfl, hr1, add_zero,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
      · have hV3e : V = 3 := by omega
        have hW4 : 4 ≤ W := by clear * - hWV7 hV3e; omega
        exact hstep_tri 2 1 2 2 (Or.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by clear * - hWV7 hW4 hV3e; omega)
          (by have := hge_of_r (by omega); clear * - this hqW1 hqW2 hW4 hV3e hr1; omega)
          (by have h1 : (q - 4) * W + 1 + 2 + (W - 2) - 2 - (V - 1) = (q - 2) * W + 1 + 0 - (W + V + 1) := by
                have := hge_of_r (by omega); clear * - this hqW1 hqW2 hW4 hV3e hr1; omega
              rw [h1, h3_mod_shift_zero (by omega) (by have := hge_of_r (by omega); omega),
                show ((q - 2) * W + 1) % (W + V) = r by rfl, hr1, add_zero,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
    · by_cases hrV_lt : r ≤ V - 1
      · exact hstep_tri 2 1 1 r (Or.inr ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega)
          (by omega) (by clear * - hW3 hV3 hrV_lt; omega)
          (by have := hge_of_r hrV_lt; clear * - this hqW1 hqW2 hW3 hV3 hr1 hrV_lt; omega)
          (by have h1 : (q - 4) * W + 1 + 1 + (W - 2) - r - (V - 1) = (q - 2) * W + 1 + 0 - (W + V + r) := by
                have := hge_of_r hrV_lt; clear * - this hqW1 hqW2 hW3 hV3 hr1 hrV_lt; omega
              rw [h1, h3_mod_shift_zero (by omega) (by have := hge_of_r hrV_lt; omega),
                show ((q - 2) * W + 1) % (W + V) = r by rfl, add_zero,
                Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt])
      · by_cases hr_top : r = W + V - 1
        · exact hstep_tri 1 2 2 2 (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by clear * - hWV7 hW3 hV3; omega)
            (by have hdiv := Nat.div_add_mod ((q - 2) * W + 1) (W + V)
                clear * - hdiv hr_top hqW1 hqW2 hW3 hV3; omega)
            (by have h1 : (q - 4) * W + 1 + 2 + (W - 1) - 2 - (V - 2) = (q - 2) * W + 1 + 1 - (W + V) := by
                  have hdiv := Nat.div_add_mod ((q - 2) * W + 1) (W + V)
                  clear * - hdiv hr_top hqW1 hqW2 hW3 hV3; omega
                have hle : W + V ≤ (q - 2) * W + 1 + 1 := by
                  have hdiv := Nat.div_add_mod ((q - 2) * W + 1) (W + V)
                  have : W + V - 1 ≤ (q - 2) * W + 1 := by clear * - hdiv hr_top; omega
                  omega
                rw [h1, h3_mod_shift_zero (by omega) hle,
                  show ((q - 2) * W + 1) % (W + V) = r by rfl, hr_top,
                  show W + V - 1 + 1 = W + V by omega, Nat.mod_self])
        · set t := W + V - r
          have ht_ge2 : 2 ≤ t := by clear * - hr_lt hr_top; omega
          have ht_ltW : t < W := by clear * - hrV hrV_lt hW3 hV3; omega
          exact hstep_tri 1 2 t 1 (Or.inl ⟨rfl, rfl⟩) (by omega) ht_ltW le_rfl (by omega)
            (by omega) (by clear * - ht_ltW hV3; omega)
            (by have hdiv := Nat.div_add_mod ((q - 2) * W + 1) (W + V)
                clear * - hdiv hqW1 hqW2 hW3 hV3 ht_ge2 ht_ltW; omega)
            (by have h1 : (q - 4) * W + 1 + t + (W - 1) - 1 - (V - 2) = (q - 2) * W + 1 + 0 - r := by
                  have hdiv := Nat.div_add_mod ((q - 2) * W + 1) (W + V)
                  clear * - hdiv hqW1 hqW2 hW3 hV3 ht_ge2 ht_ltW hr_lt; omega
                have hle : r ≤ (q - 2) * W + 1 + 0 := by
                  have := Nat.div_add_mod ((q - 2) * W + 1) (W + V); omega
                rw [h1, h3_mod_shift_zero (by omega) hle,
                  show ((q - 2) * W + 1) % (W + V) = r by rfl, add_zero, Nat.mod_eq_of_lt hr_lt])

/-- Universal 4-case closed-form solver for `sC = 0` with small `sB ∈ {2, 3, 4}`:
    covers ALL `sB = 2` (`V ≥ 4`), ALL `sB = 3` (`V ≥ 4`), ALL `(W = 3, sB = 4)` (`V ≥ 4`),
    and ALL `(V = 3, sB = 2, sA ≥ 2)` (swapped `Z2b`) with zero IVT and zero `gcd`. -/
private lemma h3_3A_sC0_sB_small {d p q sA W V mB sB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA1 : 1 ≤ sA)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hsB2 : 2 ≤ sB) (hsB4 : sB ≤ 4) (hsB4W : sB = 4 → W = 3)
    (hV3s : V = 3 → 2 ≤ sA ∧ sB = 2)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + sB + mC = p + q)
    (hBsum : mB * W + sB = d) (hCsum : mC * V = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hC1 : (q - 2) * W < V
  · have h2W : 2 * W < V := by
      have : 2 * W ≤ (q - 2) * W := Nat.mul_le_mul_right W (by omega)
      omega
    have hW2V : W + 2 < V := by clear * - h2W hW3; omega
    have ⟨_, hgC, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := sB) (mC := mC) (sC := 0)
      hW3 hV3 hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
    have hsA_big : 3 * sA + 2 * sB + 9 ≥ (2 * V - 3) * 3 := by
      have h5 : mB * 3 + sB ≤ mC * V := by
        have := Nat.mul_le_mul_left mB hW3; clear * - this hBsum hCsum; omega
      have h6 : (V - 1) * mC + mC = mC * V := by rw [← add_one_mul, show V - 1 + 1 = V by omega, mul_comm]
      have h7 : 3 * mB + 3 * sB + 9 + 3 * sA = 3 * ((V - 1) * mC) := by clear * - hgC; omega
      have h8 : (2 * V - 3) * mC + 3 * mC = 2 * (mC * V) := by
        have ha : (2 * V - 3) * mC + 3 * mC = (2 * V) * mC := by
          rw [← add_mul, show 2 * V - 3 + 3 = 2 * V by omega]
        have hb : (2 * V) * mC = 2 * (mC * V) := by ring
        clear * - ha hb; omega
      have h10 : (2 * V - 3) * 3 ≤ (2 * V - 3) * mC := Nat.mul_le_mul_left _ hmC3
      clear * - h5 h6 h7 h8 h10; omega
    have hWsA : W + 2 ≤ 3 + sA := by clear * - hsA_big h2W hW3 hsB4; omega
    have ha₀_le : q - 3 ≤ mB - 3 := by
      have h2 : 3 * V ≤ mB * W + sB := by
        have := Nat.mul_le_mul_right V hmC3; clear * - this hCsum hBsum; omega
      have h3 : (3 * (q - 2)) * W < mB * W + sB := by
        have : (3 * (q - 2)) * W = 3 * ((q - 2) * W) := by ring
        clear * - this hC1 h2; omega
      have h4 : (q - 1) * W + 2 * W < mB * W + sB := by
        have hqle : q + 1 ≤ 3 * (q - 2) := by clear * - hq4; omega
        have hmul := Nat.mul_le_mul_right W hqle
        have hq' : (q - 1) * W + 2 * W = (q + 1) * W := by
          rw [← add_mul, show q - 1 + 2 = q + 1 by omega]
        clear * - hmul hq' h3; omega
      by_contra hgt; push Not at hgt
      have h5 : mB * W ≤ (q - 1) * W := Nat.mul_le_mul_right W (by omega)
      clear * - h4 h5 hsB4 hW3; omega
    set d₀ := (q - 3) * W + 1
    have hstep : (q - 3) * W + W = (q - 2) * W := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
    have hd₀_lo : q ≤ d₀ := by have := Nat.mul_le_mul_left (q - 3) hW3; clear * - this hq4; omega
    have hd₀_hi : d₀ ≤ d - (W + 2) - p := by clear * - hsA_big hC1 h2W hW3 hsB4 hd_eq hq4 hstep; omega
    have hres := h3_c2h_f3_const1_both (d := d) (f₀ := q) (f₁ := p) (sA := sA)
      (W := W) (V := V) (w₂ := 1) (v₂ := W + 2) (d₂ := W + 2)
      (mB := mB - 3) (sB_av := 0) (mC := mC - 2) (sC_av := 0)
      (rB := sB - 1) (rC := 0) (d₀ := d₀) (a₀ := q - 3) (b₀ := 0) (w₀ := 1)
      (c₀ := 0) (e₀ := 0) (v₀ := d₀) (B₂' := {W, 1}) (C₂' := 0)
      (by omega) (by omega) (by clear * - hd_eq; omega) hW3 hV3 (by omega) hWsA
      (by omega) hW2V (by clear * - hW2V hW3; omega) (by simp) (by simp; omega) (by simp)
      (by have h := h3_m2_starB (x₁ := W) (x₂ := 1) (by omega) le_rfl
          rw [show 1 + W + 1 = W + 2 by omega] at h; exact h)
      (by clear * - hcard hmB3 hmC3 hsB2 hq4 hp7; omega)
      (by simp only [Multiset.sum_pair]
          have : (mB - 3) * W + 3 * W = mB * W := by rw [← add_mul, show mB - 3 + 3 = mB by omega]
          clear * - this hBsum hsB2; omega)
      (by simp only [Multiset.sum_zero]
          have : (mC - 2) * V + 2 * V = mC * V := h3_sub2_mul_add2 mC V (by omega)
          clear * - this hCsum; omega)
      hd₀_lo hd₀_hi ha₀_le le_rfl (Nat.zero_le _) le_rfl (by omega) le_rfl (by omega) (by omega)
      (by omega) (by clear * - hstep hC1 hW3; omega)
      (by omega) (by clear * - hd₀_lo hq4; omega) (by clear * - hstep hC1 hW3; omega)
      (Or.inl (by omega))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), ?_, ?_, hxyz, htr⟩
    · rw [hfy, zero_add, h3_cons2_eq_rep2]
      have hpair : ({W, 1} : Multiset ℕ) = Multiset.replicate 1 W + Multiset.replicate 1 1 := by
        rw [Multiset.replicate_one, Multiset.replicate_one]; rfl
      rw [hpair]
      have h1 : Multiset.replicate 2 W + Multiset.replicate (mB - 3) W + Multiset.replicate 1 W =
          Multiset.replicate mB W := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_add, show 2 + (mB - 3) + 1 = mB by omega]
      have h2 : Multiset.replicate (sB - 1) 1 + Multiset.replicate 1 1 = Multiset.replicate sB 1 := by
        rw [← Multiset.replicate_add, show sB - 1 + 1 = sB by omega]
      rw [← h1, ← h2]; ac_rfl
    · rw [hfz, add_zero, add_zero, h3_cons2_eq_rep2]
      have h1 : Multiset.replicate 2 V + Multiset.replicate (mC - 2) V = Multiset.replicate mC V := by
        rw [← Multiset.replicate_add, show 2 + (mC - 2) = mC by omega]
      rw [← h1]; simp
  by_cases hC2 : (q - 2) * V < W
  · have h2V : 2 * V < W := by
      have : 2 * V ≤ (q - 2) * V := Nat.mul_le_mul_right V (by omega)
      omega
    have hVW : V < W := by omega
    have ⟨hgB, _, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := sB) (mC := mC) (sC := 0)
      hW3 hV3 hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
    have hsA_big : 3 * sA + 9 + sB ≥ (2 * W - 3) * 3 := by
      have h2 : 3 * mC ≤ mB * W + sB := by
        have := Nat.mul_le_mul_left mC hV3; clear * - this hBsum hCsum; omega
      have h3 : (W - 1) * mB + mB = mB * W := by rw [← add_one_mul, show W - 1 + 1 = W by omega, mul_comm]
      have h4 : (2 * W - 3) * mB + 3 * mB = 2 * (mB * W) := by
        have ha : (2 * W - 3) * mB + 3 * mB = (2 * W) * mB := by
          rw [← add_mul, show 2 * W - 3 + 3 = 2 * W by omega]
        have hb : (2 * W) * mB = 2 * (mB * W) := by ring
        clear * - ha hb; omega
      have := Nat.mul_le_mul_left (2 * W - 3) hmB3
      clear * - this hgB h2 h3 h4; omega
    have hVsA : V + 1 ≤ 3 + sA := by clear * - hsA_big h2V hV3 hsB4; omega
    have ha₀_le : q - 3 ≤ mC - 3 := by
      have h1 : 3 * W + sB ≤ mC * V := by
        have := Nat.mul_le_mul_right W hmB3; clear * - this hBsum hCsum; omega
      have h2 : (3 * (q - 2)) * V < mC * V := by
        have : (3 * (q - 2)) * V = 3 * ((q - 2) * V) := by ring
        clear * - this hC2 h1; omega
      have := Nat.lt_of_mul_lt_mul_right h2; clear * - this hq4; omega
    set d₀ := (q - 3) * V + 1
    have hstep : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
    have hd₀_lo : q ≤ d₀ := by have := Nat.mul_le_mul_left (q - 3) hV3; clear * - this hq4; omega
    have hd₀_hi : d₀ ≤ d - (V + 1) - p := by clear * - hsA_big hC2 h2V hV3 hsB4 hd_eq hq4 hstep; omega
    rcases realizable_swap_bc (h3_3A_c2h_W1_sB0 (f₀ := q) (f₁ := p) (sA := sA) (W := V) (V := W)
      (mB := mC) (mC := mB) (sC := sB) (rC := sB - 1) (d₀ := d₀)
      (a₀ := q - 3) (w₀ := 1) (c₀ := 0) (e₀ := 0) (v₀ := d₀)
      (by omega) (by omega) (by clear * - hd_eq; omega) hV3 hVW hVsA hmC3 (by omega) (by omega)
      (by clear * - hcard; omega) hCsum hBsum hd₀_lo hd₀_hi ha₀_le (Nat.zero_le _) (Nat.zero_le _) (by omega)
      le_rfl (by omega) (by omega) (by omega) (by clear * - hstep hC2 hV3; omega)
      (by omega) (by clear * - hd₀_lo hq4; omega) (by clear * - hstep hC2 hV3; omega)
      (Or.inl (by omega))) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  push Not at hC1 hC2
  set r := ((q - 2) * W + 1) % (W + V)
  have hr_lt : r < W + V := Nat.mod_lt _ (by omega)
  by_cases hrV : r = V
  · set num := (q - 2) * W + 1 - V
    have hnum_ge : V ≤ (q - 2) * W + 1 := by omega
    have hnum_mod : num % (W + V) = 0 := by
      have := (h3_mod_shift_zero (A := (q - 2) * W + 1) (d_pos := 0) (d_neg := V) (M := W + V)
        (by omega) (by omega)).mpr (by rw [show ((q - 2) * W + 1) % (W + V) = r by rfl, hrV, add_zero,
          Nat.mod_eq_of_lt (show V < W + V by omega)])
      simpa only [add_zero] using this
    set c₀ := num / (W + V)
    have hmul_c : c₀ * (W + V) = num := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hnum_mod)
    have hc₀_le_q : c₀ ≤ q - 3 := by
      by_contra hgt; push Not at hgt
      have h1 : (q - 2) * (W + V) ≤ c₀ * (W + V) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (q - 2) * (W + V) = (q - 2) * W + (q - 2) * V := by ring
      have h2V : 2 * V ≤ (q - 2) * V := Nat.mul_le_mul_right V (by omega)
      clear * - h1 h2 h2V hmul_c hnum_ge hV3; omega
    set a₀ := q - 3 - c₀
    have hd₀_eq : a₀ * W + (W - 1) = c₀ * V + (V - 2) := by
      have h1 : a₀ * W + c₀ * W + W = (q - 2) * W := by
        rw [← add_mul, ← add_one_mul, show a₀ + c₀ + 1 = q - 2 by clear * - hc₀_le_q hq4; omega]
      have h2 : c₀ * (W + V) = c₀ * W + c₀ * V := by ring
      clear * - h1 h2 hmul_c hnum_ge hW3 hV3; omega
    set d₀ := a₀ * W + (W - 1)
    have hd₀_lo : q ≤ d₀ := by
      have h1 : a₀ * 3 ≤ a₀ * W := Nat.mul_le_mul_left a₀ hW3
      have h2 : c₀ * 3 ≤ c₀ * V := Nat.mul_le_mul_left c₀ hV3
      by_cases hq5 : 5 ≤ q
      · clear * - h1 h2 hd₀_eq hc₀_le_q hWV7 hW3 hV3 hq5; omega
      · have hq4e : q = 4 := by omega
        by_cases ha1 : 1 ≤ a₀
        · clear * - h1 ha1 hW3 hq4e; omega
        · have hc1 : 1 ≤ c₀ := by clear * - ha1 hc₀_le_q hq4e; omega
          clear * - h2 hc1 hd₀_eq hV3 hq4e; omega
    have ha₀_le : a₀ ≤ mB - 2 := by
      by_contra hgt; push Not at hgt
      have h1 : (mB - 1) * W ≤ a₀ * W := Nat.mul_le_mul_right W (by omega)
      have h2 : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
      have h3 : d - sB - 1 ≤ d₀ := by clear * - h1 h2 hBsum hW3; omega
      have h9 : (c₀ + 1) * V ≥ mC * V - sB + 1 := by
        have : (c₀ + 1) * V = c₀ * V + V := by ring
        clear * - this h3 hd₀_eq hCsum hV3; omega
      have hc₀_ge : mC - 1 ≤ c₀ := by
        by_contra hc_lt; push Not at hc_lt
        have h11 : (c₀ + 1) * V ≤ (mC - 1) * V := Nat.mul_le_mul_right V (by omega)
        have h12 : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
        have hV_le : V ≤ sB - 1 := by clear * - h9 h11 h12 hV3 hsB2; omega
        have hV3e : V = 3 := by clear * - hV_le hV3 hsB4; omega
        have := (hV3s hV3e).2; clear * - hV_le hV3e this; omega
      clear * - hgt hc₀_ge hcard hqp hc₀_le_q hmB3 hmC3 hsB4; omega
    have hc₀_le : c₀ ≤ mC - 2 := by
      by_contra hgt; push Not at hgt
      have h1 : (mC - 1) * V ≤ c₀ * V := Nat.mul_le_mul_right V (by omega)
      have h2 : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
      have h3 : mC * V - 2 ≤ d₀ := by clear * - h1 h2 hd₀_eq hV3; omega
      have h4 : (a₀ + 1) * W ≥ mB * W + sB - 1 := by
        have : (a₀ + 1) * W = a₀ * W + W := by ring
        clear * - this h3 hBsum hCsum hW3; omega
      have ha₀_ge : mB - 1 ≤ a₀ := by
        by_contra ha_lt; push Not at ha_lt
        have h5 : (a₀ + 1) * W ≤ (mB - 1) * W := Nat.mul_le_mul_right W (by omega)
        have h6 : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
        clear * - h4 h5 h6 hW3 hsB2; omega
      clear * - hgt ha₀_ge hcard hqp hc₀_le_q hmB3 hmC3 hsB4; omega
    have hd₀_hi : d₀ + 3 + p ≤ d := by
      have hB2 : (mB - 2 - a₀) * W + sB + (W - 2) = d - d₀ - 3 := by
        have : (mB - 2 - a₀) * W + a₀ * W + 2 * W = mB * W := by
          rw [← add_mul, ← add_mul, show mB - 2 - a₀ + a₀ + 2 = mB by clear * - ha₀_le hmB3; omega]
        clear * - this hBsum hW3; omega
      have hC2 : (mC - 2 - c₀) * V + (V - 1) = d - d₀ - 3 := by
        have : (mC - 2 - c₀) * V + c₀ * V + 2 * V = mC * V := by
          rw [← add_mul, ← add_mul, show mC - 2 - c₀ + c₀ + 2 = mC by clear * - hc₀_le hmC3; omega]
        clear * - this hCsum hd₀_eq hV3; omega
      have h1 : (mB - 2 - a₀) * 3 ≤ (mB - 2 - a₀) * W := Nat.mul_le_mul_left _ hW3
      have h2 : (mC - 2 - c₀) * 3 ≤ (mC - 2 - c₀) * V := Nat.mul_le_mul_left _ hV3
      have hcnt2 : (mB - 2 - a₀) + (mC - 2 - c₀) + sB = p - 1 := by
        clear * - hcard ha₀_le hc₀_le hmB3 hmC3 hc₀_le_q hq4; omega
      have h2d2 : 2 * (d - d₀ - 3) ≥ 3 * p - 3 - 2 * sB + (W + V - 3) := by
        clear * - hB2 hC2 h1 h2 hcnt2 hW3 hV3; omega
      by_cases hs4 : sB = 4
      · have hW3e := hsB4W hs4
        have hV4 : 4 ≤ V := by clear * - hWV7 hW3e; omega
        have h2' : (mC - 2 - c₀) * 4 ≤ (mC - 2 - c₀) * V := Nat.mul_le_mul_left _ hV4
        by_cases hp8 : 8 ≤ p
        · clear * - h2d2 hWV7 hs4 hp8; omega
        · have hp7e : p = 7 := by omega
          clear * - hB2 hC2 h1 h2' hcnt2 hs4 hW3e hV4 hp7e; omega
      · clear * - h2d2 hWV7 hsB4 hs4 hp7; omega
    set B₀' := Multiset.replicate a₀ W
    set C₀' := Multiset.replicate c₀ V
    set B₂' := Multiset.replicate (mB - 2 - a₀) W + Multiset.replicate sB 1
    set C₂' := Multiset.replicate (mC - 2 - c₀) V
    rcases h3_M1_f3_driver (d := d) (f₀ := q) (f₂ := p) (sA := sA)
      (W₁ := W) (W₂ := W) (V₁ := V) (V₂ := V)
      (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (d₀ := d₀) (d₁ := 3)
      (B₀' := B₀') (B₂' := B₂') (C₀' := C₀') (C₂' := C₂')
      (by omega) (by omega) (by clear * - hd_eq; omega)
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) rfl rfl (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by clear * - hWV7 hW3 hV3; omega) (by clear * - hWV7 hW3 hV3; omega)
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega)
      (fun y hy => by rw [Multiset.eq_of_mem_replicate hy]; omega)
      (fun x hx => by rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; omega))
      (fun y hy => by rw [Multiset.eq_of_mem_replicate hy]; omega)
      hd₀_lo hd₀_hi
      (by simp only [B₀', C₀', Multiset.card_replicate]; clear * - hc₀_le_q hq4; omega)
      (by simp only [B₂', C₂', Multiset.card_add, Multiset.card_replicate]
          clear * - hcard ha₀_le hc₀_le hmB3 hmC3 hc₀_le_q hq4; omega)
      (by simp only [B₀', Multiset.sum_replicate, smul_eq_mul]; omega)
      (by simp only [C₀', Multiset.sum_replicate, smul_eq_mul]; clear * - hd₀_eq; omega)
      (by simp only [B₂', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have : (mB - 2 - a₀) * W + a₀ * W + 2 * W = mB * W := by
            rw [← add_mul, ← add_mul, show mB - 2 - a₀ + a₀ + 2 = mB by clear * - ha₀_le hmB3; omega]
          clear * - this hBsum hW3 hd₀_hi; omega)
      (by simp only [C₂', Multiset.sum_replicate, smul_eq_mul]
          have : (mC - 2 - c₀) * V + c₀ * V + 2 * V = mC * V := by
            rw [← add_mul, ← add_mul, show mC - 2 - c₀ + c₀ + 2 = mC by clear * - hc₀_le hmC3; omega]
          clear * - this hCsum hd₀_eq hV3 hd₀_hi; omega)
      (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), ?_, ?_, hxyz, htr⟩
    · rw [hfy, h3_cons2_eq_rep2]
      have h1 : Multiset.replicate 2 W + Multiset.replicate a₀ W + Multiset.replicate (mB - 2 - a₀) W =
          Multiset.replicate mB W := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_add,
          show 2 + a₀ + (mB - 2 - a₀) = mB by clear * - ha₀_le hmB3; omega]
      simp only [B₀', B₂']; rw [← h1]; ac_rfl
    · rw [hfz, h3_cons2_eq_rep2]
      have h1 : Multiset.replicate 2 V + Multiset.replicate c₀ V + Multiset.replicate (mC - 2 - c₀) V =
          Multiset.replicate mC V := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_add,
          show 2 + c₀ + (mC - 2 - c₀) = mC by clear * - hc₀_le hmC3; omega]
      simp only [C₀', C₂', Multiset.replicate_zero, add_zero]; rw [← h1]; ac_rfl
  · have hC2_strict : W + 1 ≤ (q - 2) * V := by
      by_contra hle; push Not at hle
      have hW_eq : W = (q - 2) * V := by clear * - hC2 hle; omega
      have hVdvd : V ∣ sB := by
        have h1 : mB * ((q - 2) * V) + sB = mC * V := by rw [← hW_eq, hBsum, hCsum]
        have hd1 : V ∣ mB * ((q - 2) * V) := dvd_mul_of_dvd_right (dvd_mul_left V (q - 2)) mB
        have hd2 : V ∣ mC * V := dvd_mul_left V mC
        rw [← h1] at hd2; exact (Nat.dvd_add_right hd1).mp hd2
      have hsB_ge_V : V ≤ sB := Nat.le_of_dvd (by omega) hVdvd
      by_cases hs4 : sB = 4
      · have hW3e := hsB4W hs4
        have : 2 * 3 ≤ (q - 2) * V := Nat.mul_le_mul (by omega) hV3
        clear * - hW_eq hW3e this; omega
      · have hV3e : V = 3 := by clear * - hsB_ge_V hV3 hsB4 hs4; omega
        have := (hV3s hV3e).2; clear * - hsB_ge_V hV3e this; omega
    exact h3_3A_sC0_sB_small_tri hq4 hqp hp7 hsA1 hW3 hV3 hWV7 hmB3 hmC3 hsB2 hsB4 hsB4W
      hd_eq hcard hBsum hCsum hC1 hC2_strict hrV

/-- Coprimality helper for `sB = 1, sC = 0`: `mB * W + 1 = mC * V` implies `Nat.Coprime W V`. -/
private lemma h3_coprime_of_sB1_sC0 {W V mB mC : ℕ} (h : mB * W + 1 = mC * V) :
    Nat.Coprime W V := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd W V ∣ mB * W := dvd_mul_of_dvd_right (Nat.gcd_dvd_left W V) mB
  have hd2 : Nat.gcd W V ∣ mC * V := dvd_mul_of_dvd_right (Nat.gcd_dvd_right W V) mC
  rw [← h] at hd2
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd1).mp hd2)

/-- Multiset gcd = 1 whenever `W ∈ M`, `V ∈ M`, and `Nat.Coprime W V`. -/
private lemma h3_mset_gcd_one_of_coprime {M : Multiset ℕ} {W V : ℕ}
    (hcop : Nat.Coprime W V) (hW : W ∈ M) (hV : V ∈ M) : M.gcd = 1 := by
  have hd3 : M.gcd ∣ Nat.gcd W V := Nat.dvd_gcd (Multiset.gcd_dvd hW) (Multiset.gcd_dvd hV)
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hd3
  exact Nat.eq_one_of_dvd_one hd3

/-- Multiset gcd ≤ X / 2 whenever `0 < X`, `X ∈ M`, `u ∈ M`, and `¬ (X ∣ u)`. -/
private lemma h3_mset_gcd_half_le {M : Multiset ℕ} {X u : ℕ}
    (hXpos : 0 < X) (hX : X ∈ M) (hu : u ∈ M) (hnd : u % X ≠ 0) : 2 * M.gcd ≤ X := by
  have hdX : M.gcd ∣ X := Multiset.gcd_dvd hX
  have hdu : M.gcd ∣ u := Multiset.gcd_dvd hu
  rcases hdX with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt; push Not at hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp at hk; omega
    · rw [mul_one] at hk; rw [← hk] at hdu; exact hnd (Nat.mod_eq_zero_of_dvd hdu)
  have := Nat.mul_le_mul_left M.gcd hk2; rw [mul_comm]; omega

/-- Reusable `M1_f3` executor for `sB = 1, sC = 0` (`b₀ = 0, 1 ∈ B₂'`, `w₁ < V`, `v₁ < W`). -/
private lemma h3_3A_sB1_m1_exec {d f₀ f₂ sA W V mB mC w₁ v₁ w₁' v₁' d₁ : ℕ}
    (hf₀4 : 4 ≤ f₀) (hf₂4 : 4 ≤ f₂)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : f₀ + f₂ + 3 + sA = d)
    (hcard : mB + 1 + mC = f₀ + f₂)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hw₁ : 1 ≤ w₁) (hw₁lt : w₁ < W) (hv₁ : 1 ≤ v₁) (hv₁lt : v₁ < V)
    (hw₁ltV : w₁ < V) (hv₁ltW : v₁ < W)
    (hw₁' : 1 ≤ w₁') (hw₁'lt : w₁' < W) (hv₁' : 1 ≤ v₁') (hv₁'lt : v₁' < V)
    (hwv₁ : 3 ≤ w₁ + v₁) (hwv₁' : 3 ≤ w₁' + v₁')
    (hwv₀ : 3 ≤ (W - w₁) + (V - v₁)) (hwv₂ : 3 ≤ (W - w₁') + (V - v₁'))
    (hs1 : w₁ + w₁' = d₁) (hs2 : v₁ + v₁' = d₁) (hne : w₁ ≠ v₁)
    (hge : V - v₁ ≤ (f₀ - 3) * W + (W - w₁))
    (hmod : ((f₀ - 3) * W + (W - w₁) - (V - v₁)) % (W + V) = 0)
    (hca : ((f₀ - 3) * W + (W - w₁) - (V - v₁)) / (W + V) ≤ f₀ - 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₀ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set num := (f₀ - 3) * W + (W - w₁) - (V - v₁)
  set c₀ := num / (W + V)
  set a₀ := f₀ - 3 - c₀
  have hmul : c₀ * (W + V) = num := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hd₀_eq : a₀ * W + (W - w₁) = c₀ * V + (V - v₁) := by
    have h1 : a₀ * W + c₀ * W = (f₀ - 3) * W := by rw [← add_mul, show a₀ + c₀ = f₀ - 3 by omega]
    have h2 : c₀ * (W + V) = c₀ * W + c₀ * V := by ring
    clear * - h1 h2 hmul hge; omega
  have ha_le : a₀ ≤ mB - 2 := by
    by_contra hgt; push Not at hgt
    have h1 : mB * W ≤ (a₀ + 1) * W := Nat.mul_le_mul_right W (by omega)
    have h2 : (a₀ + 1) * W = a₀ * W + W := by ring
    have hc_ge : mC - 1 ≤ c₀ := by
      by_contra hlt; push Not at hlt
      have h3 : (c₀ + 1) * V ≤ (mC - 1) * V := Nat.mul_le_mul_right V (by omega)
      have h4 : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
      have h5 : (c₀ + 1) * V = c₀ * V + V := by ring
      clear * - h1 h2 h3 h4 h5 hd₀_eq hBsum hCsum hw₁lt hv₁lt hv₁ hw₁ltV; omega
    clear * - hgt hc_ge hcard hca hf₀4 hf₂4 hmB3 hmC3; omega
  have hc_le : c₀ ≤ mC - 2 := by
    by_contra hgt; push Not at hgt
    have h1 : mC * V ≤ (c₀ + 1) * V := Nat.mul_le_mul_right V (by omega)
    have h2 : (c₀ + 1) * V = c₀ * V + V := by ring
    have ha_ge : mB - 1 ≤ a₀ := by
      by_contra hlt; push Not at hlt
      have h3 : (a₀ + 1) * W ≤ (mB - 1) * W := Nat.mul_le_mul_right W (by omega)
      have h4 : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
      have h5 : (a₀ + 1) * W = a₀ * W + W := by ring
      clear * - h1 h2 h3 h4 h5 hd₀_eq hBsum hCsum hw₁lt hv₁lt hw₁ hv₁ltW; omega
    clear * - hgt ha_ge hcard hca hf₀4 hf₂4 hmB3 hmC3; omega
  set d₀ := a₀ * W + (W - w₁)
  have hd₀_lo : f₀ ≤ d₀ := by
    have h1 : a₀ * 3 ≤ a₀ * W := Nat.mul_le_mul_left a₀ hW3
    have h2 : c₀ * 3 ≤ c₀ * V := Nat.mul_le_mul_left c₀ hV3
    have hac : a₀ + c₀ = f₀ - 3 := Nat.sub_add_cancel hca
    by_cases hf6 : 6 ≤ f₀
    · clear * - h1 h2 hd₀_eq hac hwv₀ hf6; omega
    · by_cases hf4e : f₀ = 4
      · by_cases ha1 : 1 ≤ a₀
        · clear * - h1 ha1 hw₁lt hf4e; omega
        · have hc1 : 1 ≤ c₀ := by clear * - ha1 hac hf4e; omega
          clear * - h2 hc1 hd₀_eq hv₁lt hf4e; omega
      · have hf5e : f₀ = 5 := by omega
        by_cases ha2 : 2 ≤ a₀
        · clear * - h1 ha2 hw₁lt hf5e; omega
        · by_cases hc2 : 2 ≤ c₀
          · clear * - h2 hc2 hd₀_eq hv₁lt hf5e; omega
          · have ha1 : a₀ = 1 := by clear * - ha2 hc2 hac hf5e; omega
            have hc1 : c₀ = 1 := by clear * - ha2 hc2 hac hf5e; omega
            have hd0' : d₀ = W + (W - w₁) := by simp only [d₀, ha1, one_mul]
            have hd0V : d₀ = V + (V - v₁) := by rw [hd₀_eq, hc1, one_mul]
            clear * - hd0' hd0V hwv₀ hWV7 hf5e; omega
  have hd_hi : d₀ + d₁ + f₂ ≤ d := by
    have hB2 : (mB - 2 - a₀) * W + 1 + (W - w₁') = d - d₀ - d₁ := by
      have : (mB - 2 - a₀) * W + a₀ * W + 2 * W = mB * W := by
        rw [← add_mul, ← add_mul, show mB - 2 - a₀ + a₀ + 2 = mB by clear * - ha_le hmB3; omega]
      clear * - this hBsum hs1 hw₁lt hw₁'lt; omega
    have hC2 : (mC - 2 - c₀) * V + (V - v₁') = d - d₀ - d₁ := by
      have : (mC - 2 - c₀) * V + c₀ * V + 2 * V = mC * V := by
        rw [← add_mul, ← add_mul, show mC - 2 - c₀ + c₀ + 2 = mC by clear * - hc_le hmC3; omega]
      clear * - this hCsum hd₀_eq hs2 hv₁lt hv₁'lt; omega
    have h1 : (mB - 2 - a₀) * 3 ≤ (mB - 2 - a₀) * W := Nat.mul_le_mul_left _ hW3
    have h2 : (mC - 2 - c₀) * 3 ≤ (mC - 2 - c₀) * V := Nat.mul_le_mul_left _ hV3
    have hcnt2 : (mB - 2 - a₀) + (mC - 2 - c₀) = f₂ - 2 := by
      clear * - hcard ha_le hc_le hmB3 hmC3 hca hf₀4; omega
    clear * - hB2 hC2 h1 h2 hcnt2 hwv₂ hf₂4; omega
  set B₀' := Multiset.replicate a₀ W
  set C₀' := Multiset.replicate c₀ V
  set B₂' := Multiset.replicate (mB - 2 - a₀) W + Multiset.replicate 1 1
  set C₂' := Multiset.replicate (mC - 2 - c₀) V
  rcases h3_M1_f3_driver (d := d) (f₀ := f₀) (f₂ := f₂) (sA := sA)
    (W₁ := W) (W₂ := W) (V₁ := V) (V₂ := V)
    (w₁ := w₁) (v₁ := v₁) (w₁' := w₁') (v₁' := v₁') (d₀ := d₀) (d₁ := d₁)
    (B₀' := B₀') (B₂' := B₂') (C₀' := C₀') (C₂' := C₂')
    (by omega) (by omega) hd_eq hw₁ hv₁ hw₁' hv₁' hwv₁ hwv₁' hs1 hs2 hne
    hw₁lt hv₁lt hw₁'lt hv₁'lt hwv₀ hwv₂
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega)
    (fun y hy => by rw [Multiset.eq_of_mem_replicate hy]; omega)
    (fun x hx => by rcases Multiset.mem_add.mp hx with h | h <;> (rw [Multiset.eq_of_mem_replicate h]; omega))
    (fun y hy => by rw [Multiset.eq_of_mem_replicate hy]; omega)
    hd₀_lo hd_hi
    (by simp only [B₀', C₀', Multiset.card_replicate]; clear * - hca hf₀4; omega)
    (by simp only [B₂', C₂', Multiset.card_add, Multiset.card_replicate]
        clear * - hcard ha_le hc_le hmB3 hmC3 hca hf₀4; omega)
    (by simp only [B₀', Multiset.sum_replicate, smul_eq_mul]; omega)
    (by simp only [C₀', Multiset.sum_replicate, smul_eq_mul]; clear * - hd₀_eq; omega)
    (by simp only [B₂', Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have : (mB - 2 - a₀) * W + a₀ * W + 2 * W = mB * W := by
          rw [← add_mul, ← add_mul, show mB - 2 - a₀ + a₀ + 2 = mB by clear * - ha_le hmB3; omega]
        clear * - this hBsum hs1 hw₁lt hw₁'lt hd_hi; omega)
    (by simp only [C₂', Multiset.sum_replicate, smul_eq_mul]
        have : (mC - 2 - c₀) * V + c₀ * V + 2 * V = mC * V := by
          rw [← add_mul, ← add_mul, show mC - 2 - c₀ + c₀ + 2 = mC by clear * - hc_le hmC3; omega]
        clear * - this hCsum hd₀_eq hs2 hv₁lt hv₁'lt hd_hi; omega)
    (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, h3_cons2_eq_rep2]
    have h1 : Multiset.replicate 2 W + Multiset.replicate a₀ W + Multiset.replicate (mB - 2 - a₀) W =
        Multiset.replicate mB W := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add,
        show 2 + a₀ + (mB - 2 - a₀) = mB by clear * - ha_le hmB3; omega]
    simp only [B₀', B₂']; rw [← h1]; ac_rfl
  · rw [hfz, h3_cons2_eq_rep2]
    have h1 : Multiset.replicate 2 V + Multiset.replicate c₀ V + Multiset.replicate (mC - 2 - c₀) V =
        Multiset.replicate mC V := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add,
        show 2 + c₀ + (mC - 2 - c₀) = mC by clear * - hc_le hmC3; omega]
    simp only [C₀', C₂', Multiset.replicate_zero, add_zero]; rw [← h1]; ac_rfl

/-- Reusable `Tri3 (d₃ = 3)` executor for `sB = 1, sC = 0` (`b₁ = 0`, `1 ∈ B₂'`), discharging
    `ht1_ok` via diff-1, `Nat.Coprime W V`, or half-gcd (`a₁ = 0` / `c₁ = 0`). -/
private lemma h3_3A_sB1_tri3_exec {d f₁ f₂ sA W V mB mC u₁ z₁ w₁₂ v₁₂ : ℕ}
    (hf₁4 : 4 ≤ f₁) (hf₂4 : 4 ≤ f₂)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : f₁ + f₂ + 3 + sA = d)
    (hcard : mB + 1 + mC = f₁ + f₂)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (huz : (u₁ = 1 ∧ z₁ = 2) ∨ (u₁ = 2 ∧ z₁ = 1))
    (hw1 : 1 ≤ w₁₂) (hwlt : w₁₂ < W) (hv1 : 1 ≤ v₁₂) (hvlt : v₁₂ < V)
    (hwv1 : 3 ≤ w₁₂ + v₁₂) (hwv2 : 3 ≤ (W - w₁₂) + (V - v₁₂))
    (hge : v₁₂ + (V - z₁) ≤ (f₁ - 3) * W + w₁₂ + (W - u₁))
    (hmod : ((f₁ - 3) * W + w₁₂ + (W - u₁) - v₁₂ - (V - z₁)) % (W + V) = 0)
    (hca : ((f₁ - 3) * W + w₁₂ + (W - u₁) - v₁₂ - (V - z₁)) / (W + V) ≤ f₁ - 3)
    (ha_le : f₁ - 3 - ((f₁ - 3) * W + w₁₂ + (W - u₁) - v₁₂ - (V - z₁)) / (W + V) ≤ mB - 3)
    (hc_le : ((f₁ - 3) * W + w₁₂ + (W - u₁) - v₁₂ - (V - z₁)) / (W + V) ≤ mC - 3)
    (hpair_ok :
      w₁₂ + 1 = v₁₂ ∨ v₁₂ + 1 = w₁₂ ∨ (W - u₁) + 1 = V - z₁ ∨ (V - z₁) + 1 = W - u₁ ∨
      (w₁₂ ≠ v₁₂ ∧ W - u₁ ≠ V - z₁ ∧
        let c₁ := ((f₁ - 3) * W + w₁₂ + (W - u₁) - v₁₂ - (V - z₁)) / (W + V)
        let a₁ := f₁ - 3 - c₁
        (1 ≤ a₁ ∧ 1 ≤ c₁) ∨
        (a₁ = 0 ∧ 1 ≤ c₁ ∧ v₁₂ < w₁₂ ∧ V - z₁ < W - u₁ ∧
          ((w₁₂ - v₁₂) % V ≠ 0 ∨ ((W - u₁) - (V - z₁)) % V ≠ 0)) ∨
        (c₁ = 0 ∧ 1 ≤ a₁ ∧ w₁₂ < v₁₂ ∧ W - u₁ < V - z₁ ∧
          ((v₁₂ - w₁₂) % W ≠ 0 ∨ ((V - z₁) - (W - u₁)) % W ≠ 0)))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = f₁ ::ₘ f₂ ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set num := (f₁ - 3) * W + w₁₂ + (W - u₁) - v₁₂ - (V - z₁)
  set c₁ := num / (W + V)
  set a₁ := f₁ - 3 - c₁
  have hmul : c₁ * (W + V) = num := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hB1_eq : a₁ * W + 0 + w₁₂ + (W - u₁) = c₁ * V + 0 + v₁₂ + (V - z₁) := by
    have h1 : a₁ * W + c₁ * W = (f₁ - 3) * W := by rw [← add_mul, show a₁ + c₁ = f₁ - 3 by exact Nat.sub_add_cancel hca]
    have h2 : c₁ * (W + V) = c₁ * W + c₁ * V := by ring
    clear * - h1 h2 hmul hge; omega
  set d₁ := a₁ * W + 0 + w₁₂ + (W - u₁)
  have hac : a₁ + c₁ = f₁ - 3 := Nat.sub_add_cancel hca
  have hslack_full : (min w₁₂ v₁₂ - 1) + (min (W - u₁) (V - z₁) - 1) ≤ d₁ - f₁ := by
    have h1 : a₁ * 3 ≤ a₁ * W := Nat.mul_le_mul_left a₁ hW3
    have h2 : c₁ * 3 ≤ c₁ * V := Nat.mul_le_mul_left c₁ hV3
    have h2d1 : 2 * d₁ = a₁ * W + c₁ * V + w₁₂ + v₁₂ + (W - u₁) + (V - z₁) := by
      clear * - hB1_eq; omega
    have hsum1 : 2 * min w₁₂ v₁₂ ≤ w₁₂ + v₁₂ := by clear * -; omega
    have hsum2 : 2 * min (W - u₁) (V - z₁) ≤ (W - u₁) + (V - z₁) := by clear * -; omega
    by_cases hf5 : 5 ≤ f₁
    · clear * - h1 h2 h2d1 hsum1 hsum2 hac hf5 hw1 hv1 huz hW3 hV3; omega
    · have hf4e : f₁ = 4 := by clear * - hf₁4 hf5; omega
      have hmin_le : min w₁₂ v₁₂ ≤ w₁₂ ∧ min w₁₂ v₁₂ ≤ v₁₂ ∧
          min (W - u₁) (V - z₁) ≤ W - u₁ ∧ min (W - u₁) (V - z₁) ≤ V - z₁ := by clear * -; omega
      by_cases hneq : w₁₂ ≠ v₁₂ ∨ W - u₁ ≠ V - z₁
      · clear * - h1 h2 h2d1 hmin_le hneq hac hf4e hw1 hv1 huz hW3 hV3; omega
      · push Not at hneq
        have h1' : a₁ * W = c₁ * V := by clear * - hB1_eq hneq; omega
        have hcases : a₁ = 0 ∧ c₁ = 1 ∨ a₁ = 1 ∧ c₁ = 0 := by
          rcases Nat.eq_zero_or_pos c₁ with hc0 | hcpos
          · exact Or.inr ⟨by clear * - hac hf4e hc0; omega, hc0⟩
          · exact Or.inl ⟨by clear * - hac hf4e hcpos; omega, by clear * - hac hf4e hcpos; omega⟩
        rcases hcases with ⟨ha0, hc1⟩ | ⟨ha1, hc0⟩
        · rw [ha0, hc1, zero_mul, one_mul] at h1'; clear * - h1' hV3; omega
        · rw [ha1, hc0, one_mul, zero_mul] at h1'; clear * - h1' hW3; omega
  have hd₁_lo : f₁ ≤ d₁ := by
    have h1 : a₁ * 3 ≤ a₁ * W := Nat.mul_le_mul_left a₁ hW3
    have h2 : c₁ * 3 ≤ c₁ * V := Nat.mul_le_mul_left c₁ hV3
    have h2d1 : 2 * d₁ = a₁ * W + c₁ * V + w₁₂ + v₁₂ + (W - u₁) + (V - z₁) := by
      clear * - hB1_eq; omega
    have h3 : (a₁ + c₁) * 3 ≤ a₁ * W + c₁ * V := by
      have : (a₁ + c₁) * 3 = a₁ * 3 + c₁ * 3 := by ring
      clear * - this h1 h2; omega
    rw [hac] at h3
    rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (clear * - h3 h2d1 hwv1 hWV7 hW3 hV3 hf₁4; omega)
  have hd₁_hi : d₁ + f₂ + 3 ≤ d := by
    have hB2 : (mB - 3 - a₁) * W + 1 + (W - w₁₂) + (W - (3 - u₁)) = d - 3 - d₁ := by
      have : (mB - 3 - a₁) * W + a₁ * W + 3 * W = mB * W := by
        rw [← add_mul, ← add_mul, show mB - 3 - a₁ + a₁ + 3 = mB by clear * - ha_le hmB3; omega]
      rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this hBsum hwlt hW3; omega)
    have hC2 : (mC - 3 - c₁) * V + (V - v₁₂) + (V - (3 - z₁)) = d - 3 - d₁ := by
      have : (mC - 3 - c₁) * V + c₁ * V + 3 * V = mC * V := by
        rw [← add_mul, ← add_mul, show mC - 3 - c₁ + c₁ + 3 = mC by clear * - hc_le hmC3; omega]
      rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this hCsum hB1_eq hvlt hV3; omega)
    have h1 : (mB - 3 - a₁) * 3 ≤ (mB - 3 - a₁) * W := Nat.mul_le_mul_left _ hW3
    have h2 : (mC - 3 - c₁) * 3 ≤ (mC - 3 - c₁) * V := Nat.mul_le_mul_left _ hV3
    have hcnt2 : (mB - 3 - a₁) + (mC - 3 - c₁) + 1 = f₂ - 3 := by
      clear * - hcard ha_le hc_le hmB3 hmC3 hac hf₁4; omega
    rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (clear * - hB2 hC2 h1 h2 hcnt2 hwv2 hWV7 hW3 hV3 hf₂4; omega)
  have hcop : Nat.Coprime W V := h3_coprime_of_sB1_sC0 (by rw [hBsum, hCsum])
  have ht1_ok :
      1 ≤ 0 + 0 ∨
      (w₁₂ + 1 = v₁₂ ∧ w₁₂ - 1 ≤ d₁ - f₁) ∨
      (v₁₂ + 1 = w₁₂ ∧ v₁₂ - 1 ≤ d₁ - f₁) ∨
      ((W - u₁) + 1 = V - z₁ ∧ (W - u₁) - 1 ≤ d₁ - f₁) ∨
      ((V - z₁) + 1 = W - u₁ ∧ (V - z₁) - 1 ≤ d₁ - f₁) ∨
      (w₁₂ ≠ v₁₂ ∧ W - u₁ ≠ V - z₁ ∧
        (min w₁₂ v₁₂ - 1) + (min (W - u₁) (V - z₁) - 1) ≤ d₁ - f₁ ∧
        (w₁₂ < v₁₂ → W - u₁ < V - z₁ → 1 ≤ a₁ ∨ c₁ = 0) ∧
        (v₁₂ < w₁₂ → V - z₁ < W - u₁ → 1 ≤ c₁ ∨ a₁ = 0) ∧
        (Multiset.replicate a₁ W + Multiset.replicate c₁ V +
          {if w₁₂ < v₁₂ then v₁₂ - w₁₂ else w₁₂ - v₁₂,
            if W - u₁ < V - z₁ then (V - z₁) - (W - u₁) else (W - u₁) - (V - z₁)}).gcd * (f₁ - 2) ≤
          d₁ - min w₁₂ v₁₂ - min (W - u₁) (V - z₁)) := by
    rcases hpair_ok with h1 | h2 | h3 | h4 | ⟨hne1, hne2, hcas⟩
    · exact Or.inr (Or.inl ⟨h1, by clear * - h1 hslack_full hw1 hv1 huz hW3 hV3; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, by clear * - h2 hslack_full hw1 hv1 huz hW3 hV3; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by clear * - h3 hslack_full hw1 hv1 huz hW3 hV3; omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by clear * - h4 hslack_full hw1 hv1 huz hW3 hV3; omega⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne1, hne2, hslack_full, ?_, ?_, ?_⟩))))
      · rcases hcas with ⟨ha1, _⟩ | ⟨_, _, hvw, _, _⟩ | ⟨hc0, _, _, _, _⟩
        · intro _ _; exact Or.inl ha1
        · intro hlt _; clear * - hlt hvw; omega
        · intro _ _; exact Or.inr hc0
      · rcases hcas with ⟨_, hc1⟩ | ⟨_, hc1, _, _, _⟩ | ⟨_, _, hwv, _, _⟩
        · intro _ _; exact Or.inl hc1
        · intro _ _; exact Or.inl hc1
        · intro hlt _; clear * - hlt hwv; omega
      · set M := Multiset.replicate a₁ W + Multiset.replicate c₁ V +
          {if w₁₂ < v₁₂ then v₁₂ - w₁₂ else w₁₂ - v₁₂,
            if W - u₁ < V - z₁ then (V - z₁) - (W - u₁) else (W - u₁) - (V - z₁)}
        rcases hcas with ⟨ha1, hc1⟩ | ⟨ha0, hc1, hvw, hWV_u, hnd⟩ | ⟨hc0, ha1, hwv, hWV_u, hnd⟩
        · have hg1 : M.gcd = 1 := h3_mset_gcd_one_of_coprime hcop
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - ha1; omega, rfl⟩)))))
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hc1; omega, rfl⟩)))))
          rw [hg1, one_mul]; clear * - hslack_full hd₁_lo hw1 hv1 huz hW3 hV3 hf₁4; omega
        · have hVm : V ∈ M :=
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hc1; omega, rfl⟩))))
          have h2g : 2 * M.gcd ≤ V := by
            rcases hnd with hnd1 | hnd2
            · have hm1 : w₁₂ - v₁₂ ∈ M := by
                apply Multiset.mem_add.mpr; right; rw [if_neg (show ¬ w₁₂ < v₁₂ by clear * - hvw; omega)]; simp
              exact h3_mset_gcd_half_le (by clear * - hV3; omega) hVm hm1 hnd1
            · have hm2 : (W - u₁) - (V - z₁) ∈ M := by
                apply Multiset.mem_add.mpr; right; rw [if_neg (show ¬ W - u₁ < V - z₁ by clear * - hWV_u; omega)]; simp
              exact h3_mset_gcd_half_le (by clear * - hV3; omega) hVm hm2 hnd2
          have hRHS : d₁ - min w₁₂ v₁₂ - min (W - u₁) (V - z₁) = (f₁ - 3) * V := by
            have hmin1 : min w₁₂ v₁₂ = v₁₂ := min_eq_right (by clear * - hvw; omega)
            have hmin2 : min (W - u₁) (V - z₁) = V - z₁ := min_eq_right (by clear * - hWV_u; omega)
            have hc1_eq : c₁ = f₁ - 3 := by clear * - ha0 hac; omega
            rw [hmin1, hmin2, show d₁ = c₁ * V + 0 + v₁₂ + (V - z₁) from hB1_eq, hc1_eq]
            clear * -; omega
          rw [hRHS]
          have h1 : (2 * M.gcd) * (f₁ - 2) ≤ V * (f₁ - 2) := Nat.mul_le_mul_right _ h2g
          have h2 : V * (f₁ - 2) ≤ V * (2 * (f₁ - 3)) := Nat.mul_le_mul_left V (by clear * - hf₁4; omega)
          have h3 : (2 * M.gcd) * (f₁ - 2) = 2 * (M.gcd * (f₁ - 2)) := by ring
          have h4 : V * (2 * (f₁ - 3)) = 2 * ((f₁ - 3) * V) := by ring
          clear * - h1 h2 h3 h4; omega
        · have hWm : W ∈ M :=
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - ha1; omega, rfl⟩))))
          have h2g : 2 * M.gcd ≤ W := by
            rcases hnd with hnd1 | hnd2
            · have hm1 : v₁₂ - w₁₂ ∈ M := by
                apply Multiset.mem_add.mpr; right; rw [if_pos hwv]; simp
              exact h3_mset_gcd_half_le (by clear * - hW3; omega) hWm hm1 hnd1
            · have hm2 : (V - z₁) - (W - u₁) ∈ M := by
                apply Multiset.mem_add.mpr; right; rw [if_pos hWV_u]; simp
              exact h3_mset_gcd_half_le (by clear * - hW3; omega) hWm hm2 hnd2
          have hRHS : d₁ - min w₁₂ v₁₂ - min (W - u₁) (V - z₁) = (f₁ - 3) * W := by
            have hmin1 : min w₁₂ v₁₂ = w₁₂ := min_eq_left (by clear * - hwv; omega)
            have hmin2 : min (W - u₁) (V - z₁) = W - u₁ := min_eq_left (by clear * - hWV_u; omega)
            have ha1_eq : a₁ = f₁ - 3 := by clear * - hc0 hac; omega
            rw [hmin1, hmin2, show d₁ = a₁ * W + 0 + w₁₂ + (W - u₁) from rfl, ha1_eq]
            clear * -; omega
          rw [hRHS]
          have h1 : (2 * M.gcd) * (f₁ - 2) ≤ W * (f₁ - 2) := Nat.mul_le_mul_right _ h2g
          have h2 : W * (f₁ - 2) ≤ W * (2 * (f₁ - 3)) := Nat.mul_le_mul_left W (by clear * - hf₁4; omega)
          have h3 : (2 * M.gcd) * (f₁ - 2) = 2 * (M.gcd * (f₁ - 2)) := by ring
          have h4 : W * (2 * (f₁ - 3)) = 2 * ((f₁ - 3) * W) := by ring
          clear * - h1 h2 h3 h4; omega
  exact h3_3A_tri3_d3 (f₁ := f₁) (f₂ := f₂) (sA := sA) (W := W) (V := V)
    (mB := mB) (sB := 1) (mC := mC) (sC := 0) (u₁ := u₁) (z₁ := z₁)
    (w₁₂ := w₁₂) (v₁₂ := v₁₂) (a₁ := a₁) (b₁ := 0) (c₁ := c₁) (e₁ := 0)
    (by clear * - hf₁4; omega) (by clear * - hf₂4; omega) hd_eq hW3 hV3 hmB3 hmC3
    (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega) huz
    hw1 hwlt hv1 hvlt hwv1 hwv2
    (by rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hWV7 hW3 hV3; omega))
    (by rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - hWV7 hW3 hV3; omega))
    ha_le (Nat.zero_le _) hc_le le_rfl (by clear * - hac; omega) hB1_eq hd₁_lo hd₁_hi
    ht1_ok (Or.inl (by decide))

/-- Bound `a₁ ≤ mB - 3` and `c₁ ≤ mC - 3` for `sB = 1, sC = 0` at `f₁ = q` or at `f₁ = p` when
    `w₁₂ < V` and `v₁₂ < W` (or at `f₁ = q` unconditionally). -/
private lemma h3_3A_sB1_tri3_ac_le_q {d p q W V mB mC u₁ z₁ w₁₂ v₁₂ a₁ c₁ : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (_hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (huz : (u₁ = 1 ∧ z₁ = 2) ∨ (u₁ = 2 ∧ z₁ = 1))
    (hw1 : 1 ≤ w₁₂) (hwlt : w₁₂ < W) (hv1 : 1 ≤ v₁₂) (hvlt : v₁₂ < V)
    (hsum : a₁ + c₁ = q - 3)
    (heq : a₁ * W + w₁₂ + (W - u₁) = c₁ * V + v₁₂ + (V - z₁)) :
    a₁ ≤ mB - 3 ∧ c₁ ≤ mC - 3 := by
  set d₁ := a₁ * W + w₁₂ + (W - u₁)
  constructor
  · by_contra hgt; push Not at hgt
    have h1 : (mB - 2) * W ≤ a₁ * W := Nat.mul_le_mul_right W (by omega)
    have h2c : 2 * c₁ + mB + 2 ≤ mC + 1 := by clear * - hgt hcard hqp hsum hq4; omega
    have h2c4 : 2 * c₁ + 4 ≤ mC := by clear * - h2c hmB3; omega
    have hle1 : (2 * c₁ + 4) * V ≤ mC * V := Nat.mul_le_mul_right V h2c4
    have h2d1_hi : 2 * d₁ + 4 ≤ (2 * c₁ + 4) * V := by
      have : (2 * c₁ + 4) * V = 2 * (c₁ * V + 2 * V) := by ring
      rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this heq hvlt hV3; omega)
    have h2d1_lo : 2 * ((mB - 1) * W) ≤ 2 * d₁ + 2 := by
      have : (mB - 1) * W = (mB - 2) * W + W := by rw [← add_one_mul, show mB - 2 + 1 = mB - 1 by omega]
      rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this h1 hw1 hW3; omega)
    have hsub : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
    have h3W : 3 * W ≤ mB * W := Nat.mul_le_mul_right W hmB3
    clear * - h2d1_hi h2d1_lo hle1 hsub h3W hBsum hCsum hW3; omega
  · by_contra hgt; push Not at hgt
    have h1 : (mC - 2) * V ≤ c₁ * V := Nat.mul_le_mul_right V (by omega)
    have h2a : 2 * a₁ + mC + 2 ≤ mB + 1 := by clear * - hgt hcard hqp hsum hq4; omega
    have h2a4 : 2 * a₁ + 4 ≤ mB := by clear * - h2a hmC3; omega
    have hle1 : (2 * a₁ + 4) * W ≤ mB * W := Nat.mul_le_mul_right W h2a4
    have h2d1_hi : 2 * d₁ + 4 ≤ (2 * a₁ + 4) * W := by
      have : (2 * a₁ + 4) * W = 2 * (a₁ * W + 2 * W) := by ring
      rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this hwlt hW3; omega)
    have h2d1_lo : 2 * ((mC - 1) * V) ≤ 2 * d₁ + 2 := by
      have : (mC - 1) * V = (mC - 2) * V + V := by rw [← add_one_mul, show mC - 2 + 1 = mC - 1 by omega]
      rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (clear * - this h1 heq hv1 hV3; omega)
    have hsub : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
    have h3V : 3 * V ≤ mC * V := Nat.mul_le_mul_right V hmC3
    clear * - h2d1_hi h2d1_lo hle1 hsub h3V hBsum hCsum hV3; omega

/-- Cases 1 & 2 (`(q - 2) * W < V` or `(q - 2) * V < W`) for `h3_3A_sC0_sB1`. -/
private lemma h3_3A_sC0_sB1_C12 {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (_hqp : q ≤ p) (hp7 : 7 ≤ p) (_hsA2 : 2 ≤ sA)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (_hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d) (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hC12 : (q - 2) * W < V ∨ (q - 2) * V < W) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcop : Nat.Coprime W V := h3_coprime_of_sB1_sC0 (by rw [hBsum, hCsum])
  by_cases hC1 : (q - 2) * W < V
  · have h2W : 2 * W < V := by have := Nat.mul_le_mul_right W (show 2 ≤ q - 2 by omega); omega
    have hW2V : W + 2 < V := by clear * - h2W hW3; omega
    have ⟨_, hgC, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := 1) (mC := mC) (sC := 0)
      hW3 hV3 hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
    have hsA_big : 3 * sA + 11 ≥ (2 * V - 3) * 3 := by
      have h5 : mB * 3 + 1 ≤ mC * V := by
        have := Nat.mul_le_mul_left mB hW3; clear * - this hBsum hCsum; omega
      have h6 : (V - 1) * mC + mC = mC * V := by rw [← add_one_mul, show V - 1 + 1 = V by omega, mul_comm]
      have h7 : 3 * mB + 12 + 3 * sA = 3 * ((V - 1) * mC) := by clear * - hgC; omega
      have h8 : (2 * V - 3) * mC + 3 * mC = 2 * (mC * V) := by
        have ha : (2 * V - 3) * mC + 3 * mC = (2 * V) * mC := by
          rw [← add_mul, show 2 * V - 3 + 3 = 2 * V by omega]
        have hb : (2 * V) * mC = 2 * (mC * V) := by ring
        clear * - ha hb; omega
      have h10 : (2 * V - 3) * 3 ≤ (2 * V - 3) * mC := Nat.mul_le_mul_left _ hmC3
      clear * - h5 h6 h7 h8 h10; omega
    have ha₀_lt : q - 3 < mB - 3 := by
      have h2 : 3 * V ≤ mB * W + 1 := by
        have := Nat.mul_le_mul_right V hmC3; clear * - this hCsum hBsum; omega
      have h3 : (3 * (q - 2)) * W < mB * W + 1 := by
        have : (3 * (q - 2)) * W = 3 * ((q - 2) * W) := by ring
        clear * - this hC1 h2; omega
      have h4 : (q + 1) * W < mB * W + 1 := by
        have : q + 1 ≤ 3 * (q - 2) := by clear * - hq4; omega
        have := Nat.mul_le_mul_right W this; clear * - this h3; omega
      by_contra hge; push Not at hge
      have h5 : mB * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
      have h6 : (q + 1) * W = q * W + W := by ring
      clear * - h4 h5 h6 hW3; omega
    set d₀ := (q - 3) * W + 1
    have hstep : (q - 3) * W + W = (q - 2) * W := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
    have hd₀_lo : q ≤ d₀ := by have := Nat.mul_le_mul_left (q - 3) hW3; clear * - this hq4; omega
    have hd₀_hi : d₀ ≤ d - (W + 2) - p := by clear * - hsA_big hC1 h2W hW3 hd_eq hq4 hstep; omega
    have hslack : (min (W - 1) (V - d₀) - 1) + (min (W - 1) (V - (W + 2)) - 1) ≤ (d - d₀ - (W + 2)) - p := by
      have : d - d₀ - (W + 2) - p = q + 3 + sA - d₀ - (W + 2) := by clear * - hd_eq hd₀_hi; omega
      have h1 : min (W - 1) (V - d₀) ≤ W - 1 := min_le_left _ _
      have h2 : min (W - 1) (V - (W + 2)) ≤ W - 1 := min_le_left _ _
      clear * - this h1 h2 hsA_big hC1 h2W hW3 hq4 hstep; omega
    have hm1_ok :
        ((W - 1) + 1 = V - d₀ ∧ (W - 1) - 1 ≤ (d - d₀ - (W + 2)) - p) ∨
        ((V - d₀) + 1 = W - 1 ∧ (V - d₀) - 1 ≤ (d - d₀ - (W + 2)) - p) ∨
        ((W - 1) + 1 = V - (W + 2) ∧ (W - 1) - 1 ≤ (d - d₀ - (W + 2)) - p) ∨
        ((V - (W + 2)) + 1 = W - 1 ∧ (V - (W + 2)) - 1 ≤ (d - d₀ - (W + 2)) - p) ∨
        (W - 1 ≠ V - d₀ ∧ W - 1 ≠ V - (W + 2) ∧
          (min (W - 1) (V - d₀) - 1) + (min (W - 1) (V - (W + 2)) - 1) ≤ (d - d₀ - (W + 2)) - p ∧
          (W - 1 < V - d₀ → W - 1 < V - (W + 2) → q - 3 < mB - 3 ∨ 0 = mC - 2) ∧
          (V - d₀ < W - 1 → V - (W + 2) < W - 1 → 0 < mC - 2 ∨ q - 3 = mB - 3) ∧
          (Multiset.replicate (mB - 3 - (q - 3)) W + Multiset.replicate (mC - 2 - 0) V +
            {if W - 1 < V - d₀ then (V - d₀) - (W - 1) else (W - 1) - (V - d₀),
              if W - 1 < V - (W + 2) then (V - (W + 2)) - (W - 1) else (W - 1) - (V - (W + 2))}).gcd *
            (p - 2) ≤ (d - d₀ - (W + 2)) - min (W - 1) (V - d₀) - min (W - 1) (V - (W + 2))) := by
      by_cases hV2W : V = 2 * W + 1
      · have hq4e : q = 4 := by
          by_contra h5; have h3W : 3 * W ≤ (q - 2) * W := Nat.mul_le_mul_right W (by omega)
          clear * - h3W hC1 hV2W hW3; omega
        have hd0' : d₀ = W + 1 := by simp only [d₀, hq4e]; clear * -; omega
        exact Or.inl ⟨by clear * - hd0' hV2W hW3; omega, by clear * - hslack hd0' hV2W hW3; omega⟩
      · have hV_gt : 2 * W + 2 ≤ V := by clear * - h2W hV2W; omega
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - hC1 hstep hW3; omega,
          by clear * - hV_gt hW3; omega, hslack, fun _ _ => Or.inl ha₀_lt,
          fun _ _ => Or.inl (by clear * - hmC3; omega), ?_⟩)))
        set M := Multiset.replicate (mB - 3 - (q - 3)) W + Multiset.replicate (mC - 2 - 0) V +
          {if W - 1 < V - d₀ then (V - d₀) - (W - 1) else (W - 1) - (V - d₀),
            if W - 1 < V - (W + 2) then (V - (W + 2)) - (W - 1) else (W - 1) - (V - (W + 2))}
        have hg1 : M.gcd = 1 := h3_mset_gcd_one_of_coprime hcop
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - ha₀_lt; omega, rfl⟩)))))
          (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hmC3; omega, rfl⟩)))))
        rw [hg1, one_mul]; clear * - hslack hd₀_hi hp7 hW3 hC1 hstep hV_gt; omega
    rcases h3_3A_c2h_starB_sC0 (f₀ := q) (f₁ := p) (sA := sA) (W := W) (V := V)
      (mB := mB) (mC := mC) (d₀ := d₀) (a₀ := q - 3) (w₀ := 1) (c₀ := 0) (v₀ := d₀)
      (by clear * - hq4; omega) (by clear * - hp7; omega) (by clear * - hd_eq; omega) hW3 hW2V
      (by clear * - hsA_big h2W hW3; omega) hmB3 (by clear * - hmC3; omega)
      (by clear * - hcard; omega) hBsum hCsum hd₀_lo hd₀_hi (by clear * - ha₀_lt; omega) (Nat.zero_le _)
      (by clear * -; omega) le_rfl (by clear * - hW3; omega) (by clear * -; omega)
      (by clear * - hd₀_lo hq4; omega) (by clear * - hC1 hstep hW3; omega)
      (by clear * -; omega) (by clear * - hd₀_lo hq4; omega) (by clear * - hC1 hstep hW3; omega) hm1_ok with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  -- Case 2: `(q - 2) * V < W` -> `h3_3A_c2h_W1_sB0` swapped `(b, c)` at `f₀ = q`!
  by_cases hC2 : (q - 2) * V < W
  · have h2V : 2 * V < W := by have := Nat.mul_le_mul_right V (show 2 ≤ q - 2 by omega); omega
    have hVW : V < W := by omega
    have ⟨hgB, _, _⟩ := h3_3A_golden (W := W) (V := V) (mB := mB) (sB := 1) (mC := mC) (sC := 0)
      hW3 hV3 hd_eq (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega)
    have hsA_big : 3 * sA + 10 ≥ (2 * W - 3) * 3 := by
      have h2 : 3 * mC ≤ mB * W + 1 := by
        have := Nat.mul_le_mul_left mC hV3; clear * - this hBsum hCsum; omega
      have h3 : (W - 1) * mB + mB = mB * W := by rw [← add_one_mul, show W - 1 + 1 = W by omega, mul_comm]
      have h4 : (2 * W - 3) * mB + 3 * mB = 2 * (mB * W) := by
        have ha : (2 * W - 3) * mB + 3 * mB = (2 * W) * mB := by
          rw [← add_mul, show 2 * W - 3 + 3 = 2 * W by omega]
        have hb : (2 * W) * mB = 2 * (mB * W) := by ring
        clear * - ha hb; omega
      have := Nat.mul_le_mul_left (2 * W - 3) hmB3
      clear * - this hgB h2 h3 h4; omega
    have ha₀_lt : q - 3 < mC - 3 := by
      have h1 : 3 * W + 1 ≤ mC * V := by
        have := Nat.mul_le_mul_right W hmB3; clear * - this hBsum hCsum; omega
      have h2 : (3 * (q - 2)) * V < mC * V := by
        have : (3 * (q - 2)) * V = 3 * ((q - 2) * V) := by ring
        clear * - this hC2 h1; omega
      have := Nat.lt_of_mul_lt_mul_right h2; clear * - this hq4; omega
    set d₀ := (q - 3) * V + 1
    have hstep : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
    have hd₀_lo : q ≤ d₀ := by have := Nat.mul_le_mul_left (q - 3) hV3; clear * - this hq4; omega
    have hd₀_hi : d₀ ≤ d - (V + 1) - p := by clear * - hsA_big hC2 h2V hV3 hd_eq hq4 hstep; omega
    have hslack : (min (V - 1) (W - d₀) - 1) + (min (V - 1) (W - V) - 1) ≤ (d - d₀ - (V + 1)) - p := by
      have : d - d₀ - (V + 1) - p = q + 3 + sA - d₀ - (V + 1) := by clear * - hd_eq hd₀_hi; omega
      have h1 : min (V - 1) (W - d₀) ≤ V - 1 := min_le_left _ _
      have h2 : min (V - 1) (W - V) ≤ V - 1 := min_le_left _ _
      clear * - this h1 h2 hsA_big hC2 h2V hV3 hq4 hstep; omega
    have hm1_ok :
        1 ≤ (1 - 1 - 0 - 0) + 0 ∨
        ((V - 1) + 1 = W - d₀ ∧ (V - 1) - 1 ≤ (d - d₀ - (V + 1)) - p) ∨
        ((W - d₀) + 1 = V - 1 ∧ (W - d₀) - 1 ≤ (d - d₀ - (V + 1)) - p) ∨
        ((V - 1) + 1 = W - V ∧ (V - 1) - 1 ≤ (d - d₀ - (V + 1)) - p) ∨
        ((W - V) + 1 = V - 1 ∧ (W - V) - 1 ≤ (d - d₀ - (V + 1)) - p) ∨
        (V - 1 ≠ W - d₀ ∧ V - 1 ≠ W - V ∧
          (min (V - 1) (W - d₀) - 1) + (min (V - 1) (W - V) - 1) ≤ (d - d₀ - (V + 1)) - p ∧
          (V - 1 < W - d₀ → V - 1 < W - V → q - 3 < mC - 3 ∨ 0 = mB - 2) ∧
          (W - d₀ < V - 1 → W - V < V - 1 → 0 < mB - 2 ∨ q - 3 = mC - 3) ∧
          (Multiset.replicate (mC - 3 - (q - 3)) V + Multiset.replicate (mB - 2 - 0) W +
            {if V - 1 < W - d₀ then (W - d₀) - (V - 1) else (V - 1) - (W - d₀),
              if V - 1 < W - V then (W - V) - (V - 1) else (V - 1) - (W - V)}).gcd *
            (p - 2) ≤ (d - d₀ - (V + 1)) - min (V - 1) (W - d₀) - min (V - 1) (W - V)) := by
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - hC2 hstep hV3; omega,
        by clear * - h2V hV3; omega, hslack, fun _ _ => Or.inl ha₀_lt,
        fun _ _ => Or.inl (by omega), ?_⟩))))
      set M := Multiset.replicate (mC - 3 - (q - 3)) V + Multiset.replicate (mB - 2 - 0) W +
        {if V - 1 < W - d₀ then (W - d₀) - (V - 1) else (V - 1) - (W - d₀),
          if V - 1 < W - V then (W - V) - (V - 1) else (V - 1) - (W - V)}
      have hg1 : M.gcd = 1 := h3_mset_gcd_one_of_coprime hcop.symm
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by clear * - ha₀_lt; omega, rfl⟩)))))
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hmB3; omega, rfl⟩)))))
      rw [hg1, one_mul]; clear * - hslack hd₀_hi hp7 hV3 hC2 hstep h2V; omega
    rcases realizable_swap_bc (h3_3A_c2h_W1_sB0 (f₀ := q) (f₁ := p) (sA := sA) (W := V) (V := W)
      (mB := mC) (mC := mB) (sC := 1) (rC := 0) (d₀ := d₀)
      (a₀ := q - 3) (w₀ := 1) (c₀ := 0) (e₀ := 0) (v₀ := d₀)
      (by clear * - hq4; omega) (by clear * - hp7; omega) (by clear * - hd_eq; omega) hV3 hVW
      (by clear * - hsA_big h2V hV3; omega) hmC3 (by clear * - hmB3; omega) le_rfl
      (by clear * - hcard; omega) hCsum hBsum hd₀_lo hd₀_hi (by clear * - ha₀_lt; omega)
      (Nat.zero_le _) le_rfl (by clear * -; omega) le_rfl (by clear * - hV3; omega) (by clear * -; omega)
      (by clear * - hd₀_lo hq4; omega) (by clear * - hC2 hstep hV3; omega) (by clear * -; omega)
      (by clear * - hd₀_lo hq4; omega) (by clear * - hC2 hstep hV3; omega) hm1_ok) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  rcases hC12 with h | h <;> omega

/-- `Tri3(p, 1, 2, 1, 2)` helper for `h3_3A_sC0_sB1` when `r = V - 1`. -/
private lemma h3_3A_sC0_sB1_tri3_p0 {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d) (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hC1 : V ≤ (q - 2) * W) (hC2 : W ≤ (q - 2) * V)
    (hrV1 : ((q - 1) * W) % (W + V) = V - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcop : Nat.Coprime W V := h3_coprime_of_sB1_sC0 (by rw [hBsum, hCsum])
  have hpW1 : (p - 3) * W + W = (p - 2) * W := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
  have hpW2 : (p - 2) * W + W = (p - 1) * W := by rw [← add_one_mul, show p - 2 + 1 = p - 1 by omega]
  have hp_C2 : W ≤ (p - 2) * V := le_trans hC2 (Nat.mul_le_mul_right V (by omega))
  have hsum_qp : (q - 1) * W + (p - 1) * W + (W + 1) = mC * (W + V) := by
    have h1 : (q - 1) * W + (p - 1) * W + W = (mB + mC) * W := by
      rw [← add_mul, ← add_one_mul, show q - 1 + (p - 1) + 1 = mB + mC by clear * - hcard hq4 hp7; omega]
    have h2 : (mB + mC) * W + 1 = mC * (W + V) := by
      have : (mB + mC) * W + 1 = (mB * W + 1) + mC * W := by ring
      rw [this, hBsum, ← hCsum]; ring
    clear * - h1 h2; omega
  set r := ((q - 1) * W) % (W + V)
  have hrp_sum : (r + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) = 0 := by
    have h1 := congrArg (· % (W + V)) hsum_qp
    rw [Nat.mul_mod_left] at h1
    rw [Nat.add_mod ((q - 1) * W + (p - 1) * W), Nat.add_mod ((q - 1) * W)] at h1
    have h2 : (((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) =
        ((((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V)) % (W + V) + (W + 1) % (W + V)) % (W + V) := by
      rw [Nat.add_mod (_ + _)]
    rw [show ((q - 1) * W) % (W + V) = r by rfl] at h1 h2; exact h2.trans h1
  have hrp0 : ((p - 1) * W) % (W + V) = 0 := by
    set rp := ((p - 1) * W) % (W + V)
    have hrp_lt : rp < W + V := Nat.mod_lt _ (by omega)
    rw [hrV1] at hrp_sum
    have h1 : V - 1 + rp + (W + 1) = (W + V) + rp := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hrp_lt] at hrp_sum; exact hrp_sum
  have hge_p : W + V ≤ (p - 1) * W := by
    have hdiv := Nat.div_add_mod ((p - 1) * W) (W + V)
    have h1 : 1 ≤ ((p - 1) * W) / (W + V) := by
      by_contra h0; push Not at h0; have h0' : ((p - 1) * W) / (W + V) = 0 := Nat.lt_one_iff.mp h0
      rw [h0', mul_zero, hrp0] at hdiv
      have hge18 : 6 * 3 ≤ (p - 1) * W := Nat.mul_le_mul (by omega) hW3
      clear * - hge18 hdiv; omega
    have := Nat.mul_le_mul_left (W + V) h1; clear * - this hdiv; omega
  have hge : 2 + (V - 2) ≤ (p - 3) * W + 1 + (W - 1) := by clear * - hge_p hpW1 hpW2 hW3 hV3; omega
  have hmod : ((p - 3) * W + 1 + (W - 1) - 2 - (V - 2)) % (W + V) = 0 := by
    have h1 : (p - 3) * W + 1 + (W - 1) - 2 - (V - 2) = (p - 1) * W + 0 - (W + V) := by
      clear * - hge_p hpW1 hpW2 hW3 hV3; omega
    rw [h1, h3_mod_shift_zero (by omega) (by omega), hrp0, Nat.mod_self]; simp
  have hca : ((p - 3) * W + 1 + (W - 1) - 2 - (V - 2)) / (W + V) ≤ p - 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
    have hca1 : (p - 3) * (W + V) = (p - 3) * W + (p - 3) * V := by ring
    have hca2 : (p - 3) * V + V = (p - 2) * V := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
    clear * - hca1 hca2 hp_C2 hW3 hV3; omega
  set c₁ := ((p - 3) * W + 1 + (W - 1) - 2 - (V - 2)) / (W + V)
  set a₁ := p - 3 - c₁
  have hmul : c₁ * (W + V) = (p - 3) * W + 1 + (W - 1) - 2 - (V - 2) :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have heq : a₁ * W + 1 + (W - 1) = c₁ * V + 2 + (V - 2) := by
    have h1 : a₁ * W + c₁ * W = (p - 3) * W := by rw [← add_mul, show a₁ + c₁ = p - 3 by omega]
    have h2 : c₁ * (W + V) = c₁ * W + c₁ * V := by ring
    clear * - h1 h2 hmul hge; omega
  -- Prove `a₁ ≤ mB - 3` and `c₁ ≤ mC - 3` directly from `(a₁ + 1) * W = (c₁ + 1) * V`!
  have ha_eq_c : (a₁ + 1) * W = (c₁ + 1) * V := by
    have ha : (a₁ + 1) * W = a₁ * W + W := by ring
    have hc : (c₁ + 1) * V = c₁ * V + V := by ring
    clear * - ha hc heq hW3 hV3; omega
  have ha_le : a₁ ≤ mB - 3 := by
    by_contra hgt; push Not at hgt
    by_cases ha_hi : mB - 1 ≤ a₁
    · have h1 : mB * W ≤ (a₁ + 1) * W := Nat.mul_le_mul_right W (by omega)
      have hc_ge : mC ≤ c₁ + 1 := by
        by_contra hlt; push Not at hlt
        have h2 : (c₁ + 1) * V ≤ (mC - 1) * V := Nat.mul_le_mul_right V (by omega)
        have h3 : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
        clear * - h1 h2 h3 ha_eq_c hBsum hCsum hV3; omega
      clear * - ha_hi hc_ge hcard hca hp7 hq4 hmB3 hmC3; omega
    · have hae : a₁ = mB - 2 := by omega
      have h1 : (mB - 1) * W = (c₁ + 1) * V := by rw [← ha_eq_c, hae, show mB - 2 + 1 = mB - 1 by omega]
      have hsub : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
      have hc_lt : c₁ + 1 < mC := by
        by_contra hge'; push Not at hge'
        have := Nat.mul_le_mul_right V hge'; clear * - this h1 hsub hBsum hCsum hW3; omega
      have hdiff : (mC - 1 - c₁) * V = W + 1 := by
        have : (mC - 1 - c₁) * V + (c₁ + 1) * V = mC * V := by
          rw [← add_mul, show mC - 1 - c₁ + (c₁ + 1) = mC by omega]
        clear * - this h1 hsub hBsum hCsum; omega
      have hq_eq : mC - 1 - c₁ = q - 1 := by clear * - hcard hae hca hp7 hq4 hmB3 hc_lt; omega
      rw [hq_eq] at hdiff
      have : (q - 2) * V + V = (q - 1) * V := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
      clear * - hdiff this hC2 hV3; omega
  have hc_le : c₁ ≤ mC - 3 := by
    by_contra hgt; push Not at hgt
    by_cases hc_hi : mC - 1 ≤ c₁
    · have h1 : mC * V ≤ (c₁ + 1) * V := Nat.mul_le_mul_right V (by omega)
      have ha_ge : mB ≤ a₁ + 1 := by
        by_contra hlt; push Not at hlt
        have h2 : (a₁ + 1) * W ≤ (mB - 1) * W := Nat.mul_le_mul_right W (by omega)
        have h3 : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
        clear * - h1 h2 h3 ha_eq_c hBsum hCsum hW3; omega
      clear * - hc_hi ha_ge hcard hca hp7 hq4 hmB3 hmC3; omega
    · have hce : c₁ = mC - 2 := by omega
      have h1 : (a₁ + 1) * W = (mC - 1) * V := by rw [ha_eq_c, hce, show mC - 2 + 1 = mC - 1 by omega]
      have hsub : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
      have ha_lt : a₁ + 1 < mB := by
        by_contra hge'; push Not at hge'
        have := Nat.mul_le_mul_right W hge'; clear * - this h1 hsub hBsum hCsum hV3; omega
      have hdiff : (mB - 1 - a₁) * W + 1 = V := by
        have : (mB - 1 - a₁) * W + (a₁ + 1) * W = mB * W := by
          rw [← add_mul, show mB - 1 - a₁ + (a₁ + 1) = mB by omega]
        clear * - this h1 hsub hBsum hCsum; omega
      have hq_eq : mB - 1 - a₁ = q - 1 := by clear * - hcard hce hca hp7 hq4 hmC3 ha_lt; omega
      rw [hq_eq] at hdiff
      have : (q - 2) * W + W = (q - 1) * W := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
      clear * - hdiff this hC1 hW3; omega
  exact h3_3A_sB1_tri3_exec (by omega) hq4 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum
    (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega)
    (by omega) (by clear * - hWV7 hW3 hV3; omega) hge hmod hca ha_le hc_le (Or.inl rfl)

/-- `r = V - 2 ∧ W = 4` (`M1_f3(p)`) sub-helper for `h3_3A_sC0_sB1_neg`. -/
private lemma h3_3A_sC0_sB1_neg_m1p {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d) (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hrp_sum : (((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) = 0)
    (h5_m1p : ((q - 1) * W) % (W + V) = V - 2 ∧ W = 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpW1 : (p - 3) * W + W = (p - 2) * W := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
  have hpW2 : (p - 2) * W + W = (p - 1) * W := by rw [← add_one_mul, show p - 2 + 1 = p - 1 by omega]
  have hrp1 : ((p - 1) * W) % (W + V) = 1 := by
    set rp := ((p - 1) * W) % (W + V)
    have hrp_lt : rp < W + V := Nat.mod_lt _ (by omega)
    rw [h5_m1p.1] at hrp_sum
    have h2 : (V - 2 + rp + (W + 1)) % (W + V) = 0 := hrp_sum
    by_cases hrp0 : rp = 0
    · rw [hrp0] at h2
      have : V - 2 + 0 + (W + 1) = W + V - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · have h3 : V - 2 + rp + (W + 1) = (W + V) + (rp - 1) := by omega
      rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hge_p : W + V + 1 ≤ (p - 1) * W := by
    have hdiv := Nat.div_add_mod ((p - 1) * W) (W + V)
    have h1 : 1 ≤ ((p - 1) * W) / (W + V) := by
      by_contra h0; push Not at h0; have h0' : ((p - 1) * W) / (W + V) = 0 := Nat.lt_one_iff.mp h0
      rw [h0', mul_zero, hrp1] at hdiv
      have hge18 : 6 * 3 ≤ (p - 1) * W := Nat.mul_le_mul (by omega) hW3
      clear * - hge18 hdiv; omega
    have := Nat.mul_le_mul_left (W + V) h1; clear * - this hdiv hrp1; omega
  have hge : V - 1 ≤ (p - 3) * W + (W - 2) := by clear * - hge_p hpW1 hpW2 hW3 hV3; omega
  have hmod : ((p - 3) * W + (W - 2) - (V - 1)) % (W + V) = 0 := by
    have h1 : (p - 3) * W + (W - 2) - (V - 1) = (p - 1) * W + 0 - (W + V + 1) := by
      clear * - hge_p hpW1 hpW2 hW3 hV3; omega
    rw [h1, h3_mod_shift_zero (by omega) (by omega), hrp1, add_zero,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hca : ((p - 3) * W + (W - 2) - (V - 1)) / (W + V) ≤ p - 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
    have hca1 : (p - 3) * (W + V) = (p - 3) * W + (p - 3) * V := by ring
    clear * - hca1 hW3 hV3; omega
  exact h3_3A_sB1_m1_exec (f₀ := p) (f₂ := q) (w₁ := 2) (v₁ := 1) (w₁' := 1) (v₁' := 2) (d₁ := 3)
    (by omega) hq4 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum
    (by omega) (by clear * - h5_m1p; omega) le_rfl (by omega) (by omega) (by omega) le_rfl (by omega)
    (by omega) (by omega) (by omega) (by omega) (by clear * - hWV7 hW3 hV3; omega)
    (by clear * - hWV7 hW3 hV3; omega) rfl rfl (by omega) hge hmod hca

/-- `Tri3(q)` sub-helper for `h3_3A_sC0_sB1_neg`. -/
private lemma h3_3A_sC0_sB1_neg_tri3 {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d) (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hC1 : V ≤ (q - 2) * W) (hC2 : W ≤ (q - 2) * V)
    (hr_neg : ((q - 1) * W) % (W + V) ≤ V - 1)
    (hr_m1 : ¬ (((q - 1) * W) % (W + V) + 2 ≤ W ∧ ((q - 1) * W) % (W + V) + 2 ≤ V))
    (h5_p0 : ¬ (((q - 1) * W) % (W + V) = V - 1 ∧ (W = V + 1 ∨ W = 3)))
    (h5_m1p : ¬ (((q - 1) * W) % (W + V) = V - 2 ∧ W = 4)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcop : Nat.Coprime W V := h3_coprime_of_sB1_sC0 (by rw [hBsum, hCsum])
  have hWneV : W ≠ V := by intro heq; rw [heq, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop; omega
  have hqW1 : (q - 3) * W + W = (q - 2) * W := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
  have hqW2 : (q - 2) * W + W = (q - 1) * W := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
  set r := ((q - 1) * W) % (W + V)
  have hr_lt : r < W + V := Nat.mod_lt _ (by omega)
  have hge_rq : W + V + r ≤ (q - 1) * W := by
    have hdiv := Nat.div_add_mod ((q - 1) * W) (W + V)
    have hq1 : 1 ≤ ((q - 1) * W) / (W + V) := by
      by_contra h0; push Not at h0; have h0' : ((q - 1) * W) / (W + V) = 0 := Nat.lt_one_iff.mp h0
      rw [h0', mul_zero, zero_add] at hdiv; have : (q - 1) * W ≤ V - 1 := by clear * - hdiv hr_neg; omega
      clear * - this hqW2 hC1 hW3 hV3; omega
    have := Nat.mul_le_mul_left (W + V) hq1; clear * - this hdiv; omega
  have hr2 : 2 ≤ r := by clear * - hr_m1 hW3 hV3; omega
  have hge_main : r + (V - 1) ≤ (q - 3) * W + 1 + (W - 2) := by
    clear * - hge_rq hqW1 hqW2 hW3 hV3 hr2; omega
  have hmod_main : ((q - 3) * W + 1 + (W - 2) - r - (V - 1)) % (W + V) = 0 := by
    have h1 : (q - 3) * W + 1 + (W - 2) - r - (V - 1) = (q - 1) * W + 0 - (W + V + r) := by
      clear * - hge_rq hqW1 hqW2 hW3 hV3 hr2; omega
    rw [h1, h3_mod_shift_zero (by clear * - hW3 hV3; omega) (by clear * - hge_rq; omega),
      show ((q - 1) * W) % (W + V) = r by rfl, add_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt]
  have hca_main : ((q - 3) * W + 1 + (W - 2) - r - (V - 1)) / (W + V) ≤ q - 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by clear * - hW3 hV3; omega), mul_comm (W + V)]
    have hca1 : (q - 3) * (W + V) = (q - 3) * W + (q - 3) * V := by ring
    have hca2 : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
    clear * - hca1 hca2 hC2 hW3 hV3 hr2; omega
  set c₁ := ((q - 3) * W + 1 + (W - 2) - r - (V - 1)) / (W + V)
  set a₁ := q - 3 - c₁
  have hmul_m : c₁ * (W + V) = (q - 3) * W + 1 + (W - 2) - r - (V - 1) :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod_main)
  have heq_m : a₁ * W + 1 + (W - 2) = c₁ * V + r + (V - 1) := by
    have h1 : a₁ * W + c₁ * W = (q - 3) * W := by rw [← add_mul, Nat.sub_add_cancel hca_main]
    have h2 : c₁ * (W + V) = c₁ * W + c₁ * V := by ring
    clear * - h1 h2 hmul_m hge_main; omega
  have ⟨ha_le, hc_le⟩ := h3_3A_sB1_tri3_ac_le_q hq4 hqp hp7 hW3 hV3 hmB3 hmC3 hcard hBsum hCsum
    (Or.inr ⟨rfl, rfl⟩) le_rfl (by clear * - hW3; omega) (by clear * - hr2; omega)
    (by clear * - hr_neg hV3; omega) (Nat.sub_add_cancel hca_main) heq_m
  have ha1_pos : 1 ≤ a₁ := by
    by_contra h0; push Not at h0; have ha0 : a₁ = 0 := by omega
    rw [ha0, zero_mul, zero_add] at heq_m
    have hc_eq : c₁ = q - 3 := Nat.le_antisymm hca_main (Nat.le_of_sub_eq_zero ha0)
    have hstep : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
    rw [hc_eq] at heq_m; clear * - heq_m hstep hC2 hr2 hW3 hV3; omega
  by_cases hopt1 : r = 2 ∨ (W - 2) + 1 = V - 1 ∨ (V - 1) + 1 = W - 2 ∨
      (W - 2 ≠ V - 1 ∧ (1 ≤ c₁ ∨ (W < V ∧ ((r - 1) % W ≠ 0 ∨ ((V - 1) - (W - 2)) % W ≠ 0))))
  · rcases h3_3A_sB1_tri3_exec (f₁ := q) (f₂ := p) (sA := sA) (u₁ := 2) (z₁ := 1) (w₁₂ := 1) (v₁₂ := r)
      hq4 (by clear * - hp7; omega) hW3 hV3 hWV7 hmB3 hmC3 (by clear * - hd_eq; omega)
      (by clear * - hcard; omega) hBsum hCsum (Or.inr ⟨rfl, rfl⟩) le_rfl
      (by clear * - hW3; omega) (by clear * - hr2; omega) (by clear * - hr_neg hV3; omega)
      (by clear * - hr2; omega) (by clear * - hW3 hV3 hr_neg; omega) hge_main hmod_main hca_main ha_le hc_le
      (by rcases hopt1 with hr2e | h | h | ⟨hne2, hc | ⟨hWV, hnd⟩⟩
          · exact Or.inl (by clear * - hr2e; omega)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - hr2; omega, hne2, Or.inl ⟨ha1_pos, hc⟩⟩)))
          · by_cases hc1 : 1 ≤ c₁
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - hr2; omega, hne2, Or.inl ⟨ha1_pos, hc1⟩⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - hr2; omega, hne2,
                Or.inr (Or.inr ⟨Nat.lt_one_iff.mp (not_le.mp hc1), ha1_pos,
                  by clear * - hr2; omega, by clear * - hWV hW3 hV3; omega, hnd⟩)⟩)))) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  · push Not at hopt1
    have hr3 : 3 ≤ r := by clear * - hopt1 hr2; omega
    have hne_WV : W - 2 ≠ V - 1 := by
      intro heq
      have hWV1 : W = V + 1 := by clear * - heq hW3 hV3; omega
      have hrV1 : r = V - 1 := by clear * - hr_m1 hr_neg hWV1; omega
      exact h5_p0 ⟨hrV1, Or.inl hWV1⟩
    have hc0 : c₁ = 0 := Nat.lt_one_iff.mp (hopt1.2.2.2 hne_WV).1
    have hW_lt_V : W < V := by
      by_contra hgeW; push Not at hgeW
      have hWV_gt : V + 2 ≤ W := by clear * - hgeW hWneV hne_WV hW3 hV3; omega
      have ha_eq : a₁ = q - 3 := by clear * - hc0 hca_main; omega
      rw [hc0, zero_mul, zero_add, ha_eq] at heq_m
      have : 2 * W ≤ (q - 3) * W + W := by
        have := Nat.mul_le_mul_right W (show 2 ≤ q - 2 by clear * - hq4; omega); clear * - this hqW1; omega
      clear * - this heq_m hr_neg hWV_gt hW3 hV3; omega
    have hdiv1 : (r - 1) % W = 0 := ((hopt1.2.2.2 hne_WV).2 hW_lt_V).1
    have hdiv2 : ((V - 1) - (W - 2)) % W = 0 := ((hopt1.2.2.2 hne_WV).2 hW_lt_V).2
    have hr2_lt_V : r + 2 < V := by
      by_contra hgeV; push Not at hgeV
      have hr_cases : r = V - 1 ∨ r = V - 2 := by clear * - hgeV hr_neg; omega
      rcases hr_cases with hrV1 | hrV2
      · have hW3e : W = 3 := by
          have h2 : (r - 1) + 3 = ((V - 1) - (W - 2)) + W := by clear * - hrV1 hW_lt_V hW3; omega
          have h3 := congrArg (· % W) h2
          rw [Nat.add_mod, hdiv1, zero_add, Nat.mod_mod, Nat.add_mod_right, hdiv2] at h3
          by_cases hW4 : 4 ≤ W
          · rw [Nat.mod_eq_of_lt (show 3 < W by omega)] at h3; clear * - h3; omega
          · clear * - hW3 hW4; omega
        exact h5_p0 ⟨hrV1, Or.inr hW3e⟩
      · have hW4e : W = 4 := by
          have h2 : (r - 1) + 4 = ((V - 1) - (W - 2)) + W := by clear * - hrV2 hW_lt_V hW3; omega
          have h3 := congrArg (· % W) h2
          rw [Nat.add_mod, hdiv1, zero_add, Nat.mod_mod, Nat.add_mod_right, hdiv2] at h3
          by_cases hW5 : 5 ≤ W
          · rw [Nat.mod_eq_of_lt (show 4 < W by omega)] at h3; clear * - h3; omega
          · by_cases hW3e : W = 3
            · rw [hW3e] at h3; simp at h3
            · clear * - hW3 hW5 hW3e; omega
        exact h5_m1p ⟨hrV2, hW4e⟩
    have hnum_eq : (q - 3) * W + 1 + (W - 1) - (r + 2) - (V - 2) =
        (q - 3) * W + 1 + (W - 2) - r - (V - 1) := by
      clear * - hge_main hr2_lt_V hW3 hV3 hr3; omega
    have hnd_new : ((r + 2) - 1) % W ≠ 0 := by
      have h1 : r + 2 - 1 = (r - 1) + 2 := by clear * - hr3; omega
      rw [h1, Nat.add_mod, hdiv1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (show 2 < W by clear * - hW3; omega)]
      clear * -; omega
    rcases h3_3A_sB1_tri3_exec (f₁ := q) (f₂ := p) (sA := sA) (u₁ := 1) (z₁ := 2) (w₁₂ := 1) (v₁₂ := r + 2)
      hq4 (by clear * - hp7; omega) hW3 hV3 hWV7 hmB3 hmC3 (by clear * - hd_eq; omega)
      (by clear * - hcard; omega) hBsum hCsum (Or.inl ⟨rfl, rfl⟩) le_rfl
      (by clear * - hW3; omega) (by clear * - hr3; omega) hr2_lt_V
      (by clear * - hr3; omega) (by clear * - hW3 hr2_lt_V; omega)
      (by clear * - hge_main hr2_lt_V hW3 hV3 hr3; omega)
      (by rw [hnum_eq]; exact hmod_main)
      (by rw [hnum_eq]; exact hca_main)
      (by rw [hnum_eq]; exact ha_le)
      (by rw [hnum_eq]; exact hc_le)
      (by by_cases heq2 : W - 1 = V - 2
          · clear * - heq2 hr_m1 hr2_lt_V hW3; omega
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - hr3; omega, heq2,
              Or.inr (Or.inr ⟨?_, ?_, by clear * - hr3; omega, by clear * - hW_lt_V heq2 hW3 hV3; omega, Or.inl hnd_new⟩)⟩)))
            · rw [hnum_eq]; exact hc0
            · rw [hnum_eq]; exact ha1_pos) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩

/-- Case 5 (`1 ≤ r ≤ V - 1`) for `h3_3A_sC0_sB1`. -/
private lemma h3_3A_sC0_sB1_neg {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d) (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hC1 : V ≤ (q - 2) * W) (hC2 : W ≤ (q - 2) * V)
    (hr0 : ((q - 1) * W) % (W + V) ≠ 0) (hr_neg : ((q - 1) * W) % (W + V) ≤ V - 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hqW1 : (q - 3) * W + W = (q - 2) * W := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
  have hqW2 : (q - 2) * W + W = (q - 1) * W := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
  have hsum_qp : (q - 1) * W + (p - 1) * W + (W + 1) = mC * (W + V) := by
    have h1 : (q - 1) * W + (p - 1) * W + W = (mB + mC) * W := by
      rw [← add_mul, ← add_one_mul, show q - 1 + (p - 1) + 1 = mB + mC by clear * - hcard hq4 hp7; omega]
    have h2 : (mB + mC) * W + 1 = mC * (W + V) := by
      have : (mB + mC) * W + 1 = (mB * W + 1) + mC * W := by ring
      rw [this, hBsum, ← hCsum]; ring
    clear * - h1 h2; omega
  set r := ((q - 1) * W) % (W + V)
  have hr_lt : r < W + V := Nat.mod_lt _ (by omega)
  have hge_of_rq : r ≤ V - 1 → W + V + r ≤ (q - 1) * W := by
    intro hrle; have hdiv := Nat.div_add_mod ((q - 1) * W) (W + V)
    have hq1 : 1 ≤ ((q - 1) * W) / (W + V) := by
      by_contra h0; push Not at h0; have h0' : ((q - 1) * W) / (W + V) = 0 := Nat.lt_one_iff.mp h0
      rw [h0', mul_zero, zero_add] at hdiv; have : (q - 1) * W ≤ V - 1 := by clear * - hdiv hrle; omega
      clear * - this hqW2 hC1 hW3 hV3; omega
    have := Nat.mul_le_mul_left (W + V) hq1; clear * - this hdiv; omega
  have hrp_sum : (r + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) = 0 := by
    have h1 := congrArg (· % (W + V)) hsum_qp
    rw [Nat.mul_mod_left] at h1
    rw [Nat.add_mod ((q - 1) * W + (p - 1) * W), Nat.add_mod ((q - 1) * W)] at h1
    have h2 : (((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) =
        ((((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V)) % (W + V) + (W + 1) % (W + V)) % (W + V) := by
      rw [Nat.add_mod (_ + _)]
    rw [show ((q - 1) * W) % (W + V) = r by rfl] at h1 h2; exact h2.trans h1
  -- Subcase 5a: `r ≤ min W V - 2` -> `M1_f3(q, w₁ = 1 + r, v₁ = 1, w₁' = 1, v₁' = 1 + r, d₁ = 2 + r)`!
  by_cases hr_m1 : r + 2 ≤ W ∧ r + 2 ≤ V
  · have hge : V - 1 ≤ (q - 3) * W + (W - (1 + r)) := by
      have := hge_of_rq hr_neg; clear * - this hqW1 hqW2 hW3 hV3 hr_m1; omega
    have hmod : ((q - 3) * W + (W - (1 + r)) - (V - 1)) % (W + V) = 0 := by
      have h1 : (q - 3) * W + (W - (1 + r)) - (V - 1) = (q - 1) * W + 0 - (W + V + r) := by
        have := hge_of_rq hr_neg; clear * - this hqW1 hqW2 hW3 hV3 hr_m1; omega
      rw [h1, h3_mod_shift_zero (by omega) (by have := hge_of_rq hr_neg; omega),
        show ((q - 1) * W) % (W + V) = r by rfl, add_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt]
    have hca : ((q - 3) * W + (W - (1 + r)) - (V - 1)) / (W + V) ≤ q - 3 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
      have hca1 : (q - 3) * (W + V) = (q - 3) * W + (q - 3) * V := by ring
      have hca2 : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
      clear * - hca1 hca2 hC2 hW3 hV3 hr_m1; omega
    rcases h3_3A_sB1_m1_exec (f₀ := q) (f₂ := p) (sA := sA) (w₁ := 1 + r) (v₁ := 1) (w₁' := 1) (v₁' := 1 + r) (d₁ := 2 + r)
      hq4 (by omega) hW3 hV3 hWV7 hmB3 hmC3 (by clear * - hd_eq; omega)
      (by clear * - hcard; omega) hBsum hCsum (by omega) (by omega) le_rfl (by omega)
      (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by clear * - hW3 hV3 hr_m1; omega) (by clear * - hW3 hV3 hr_m1; omega)
      (by omega) (by omega) (by omega) hge hmod hca with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  · by_cases h5_p0 : r = V - 1 ∧ (W = V + 1 ∨ W = 3)
    · exact h3_3A_sC0_sB1_tri3_p0 hq4 hqp hp7 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum hC1 hC2 h5_p0.1
    by_cases h5_m1p : r = V - 2 ∧ W = 4
    · exact h3_3A_sC0_sB1_neg_m1p hq4 hp7 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum hrp_sum h5_m1p
    · exact h3_3A_sC0_sB1_neg_tri3 hq4 hqp hp7 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum hC1 hC2
        hr_neg hr_m1 h5_p0 h5_m1p

/-- `Tri3(p, 1, 2, 2, 1)` helper for `h3_3A_sC0_sB1` when `t = W - 1` (`r = V + 1`). -/
private lemma h3_3A_sC0_sB1_tri3_p2 {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d) (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hC1 : V ≤ (q - 2) * W) (hC2 : W ≤ (q - 2) * V)
    (h6_p2 : W + V - ((q - 1) * W) % (W + V) = W - 1 ∧ (V = W + 1 ∨ V = 3))
    (hr_neg : ¬ ((q - 1) * W) % (W + V) ≤ V - 1) (hrV : ((q - 1) * W) % (W + V) ≠ V) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hpW1 : (p - 3) * W + W = (p - 2) * W := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
  have hpW2 : (p - 2) * W + W = (p - 1) * W := by rw [← add_one_mul, show p - 2 + 1 = p - 1 by omega]
  have hp_C1 : V ≤ (p - 2) * W := le_trans hC1 (Nat.mul_le_mul_right W (by omega))
  have hp_C2 : W ≤ (p - 2) * V := le_trans hC2 (Nat.mul_le_mul_right V (by omega))
  have hsum_qp : (q - 1) * W + (p - 1) * W + (W + 1) = mC * (W + V) := by
    have h1 : (q - 1) * W + (p - 1) * W + W = (mB + mC) * W := by
      rw [← add_mul, ← add_one_mul, show q - 1 + (p - 1) + 1 = mB + mC by clear * - hcard hq4 hp7; omega]
    have h2 : (mB + mC) * W + 1 = mC * (W + V) := by
      have : (mB + mC) * W + 1 = (mB * W + 1) + mC * W := by ring
      rw [this, hBsum, ← hCsum]; ring
    clear * - h1 h2; omega
  set r := ((q - 1) * W) % (W + V)
  have hr_lt : r < W + V := Nat.mod_lt _ (by omega)
  have hrp_sum : (r + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) = 0 := by
    have h1 := congrArg (· % (W + V)) hsum_qp
    rw [Nat.mul_mod_left] at h1
    rw [Nat.add_mod ((q - 1) * W + (p - 1) * W), Nat.add_mod ((q - 1) * W)] at h1
    have h2 : (((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) =
        ((((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V)) % (W + V) + (W + 1) % (W + V)) % (W + V) := by
      rw [Nat.add_mod (_ + _)]
    rw [show ((q - 1) * W) % (W + V) = r by rfl] at h1 h2; exact h2.trans h1
  have hr_eq : r = V + 1 := by clear * - h6_p2 hr_lt hr_neg hrV; omega
  have hrp_val : ((p - 1) * W) % (W + V) = W + V - 2 := by
    set rp := ((p - 1) * W) % (W + V)
    have hrp_lt : rp < W + V := Nat.mod_lt _ (by omega)
    rw [hr_eq] at hrp_sum
    have h1 : V + 1 + rp + (W + 1) = (W + V) + (rp + 2) := by omega
    rw [h1, Nat.add_mod_left] at hrp_sum
    by_cases hlt : rp + 2 < W + V
    · rw [Nat.mod_eq_of_lt hlt] at hrp_sum; omega
    · have : (rp + 2) % (W + V) = rp + 2 - (W + V) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hrp_sum; omega
  have hge : 1 + (V - 2) ≤ (p - 3) * W + 2 + (W - 1) := by clear * - hpW1 hp_C1 hW3 hV3; omega
  have hmod : ((p - 3) * W + 2 + (W - 1) - 1 - (V - 2)) % (W + V) = 0 := by
    have h1 : (p - 3) * W + 2 + (W - 1) - 1 - (V - 2) = (p - 1) * W + 2 - (W + V) := by
      clear * - hpW1 hpW2 hp_C1 hW3 hV3; omega
    have hle : W + V ≤ (p - 1) * W + 2 := by
      have := Nat.div_add_mod ((p - 1) * W) (W + V); clear * - this hrp_val; omega
    rw [h1, h3_mod_shift_zero (by omega) hle, hrp_val, show W + V - 2 + 2 = W + V by omega, Nat.mod_self]
  have hca : ((p - 3) * W + 2 + (W - 1) - 1 - (V - 2)) / (W + V) ≤ p - 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
    have hca1 : (p - 3) * (W + V) = (p - 3) * W + (p - 3) * V := by ring
    have hca2 : (p - 3) * V + V = (p - 2) * V := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
    clear * - hca1 hca2 hp_C2 hW3 hV3; omega
  set c₁ := ((p - 3) * W + 2 + (W - 1) - 1 - (V - 2)) / (W + V)
  set a₁ := p - 3 - c₁
  have hmul : c₁ * (W + V) = (p - 3) * W + 2 + (W - 1) - 1 - (V - 2) :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have heq : a₁ * W + 2 + (W - 1) = c₁ * V + 1 + (V - 2) := by
    have h1 : a₁ * W + c₁ * W = (p - 3) * W := by rw [← add_mul, show a₁ + c₁ = p - 3 by omega]
    have h2 : c₁ * (W + V) = c₁ * W + c₁ * V := by ring
    clear * - h1 h2 hmul hge; omega
  have ha_eq_c : (a₁ + 1) * W + 2 = (c₁ + 1) * V := by
    have ha : (a₁ + 1) * W = a₁ * W + W := by ring
    have hc : (c₁ + 1) * V = c₁ * V + V := by ring
    clear * - ha hc heq hW3 hV3; omega
  have ha_le : a₁ ≤ mB - 3 := by
    by_contra hgt; push Not at hgt
    by_cases ha_hi : mB - 1 ≤ a₁
    · have h1 : mB * W ≤ (a₁ + 1) * W := Nat.mul_le_mul_right W (by omega)
      have hc_ge : mC ≤ c₁ + 1 := by
        by_contra hlt; push Not at hlt
        have h2 : (c₁ + 1) * V ≤ (mC - 1) * V := Nat.mul_le_mul_right V (by omega)
        have h3 : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
        clear * - h1 h2 h3 ha_eq_c hBsum hCsum hV3; omega
      clear * - ha_hi hc_ge hcard hca hp7 hq4 hmB3 hmC3; omega
    · have hae : a₁ = mB - 2 := by omega
      have h1 : (mB - 1) * W + 2 = (c₁ + 1) * V := by rw [← ha_eq_c, hae, show mB - 2 + 1 = mB - 1 by omega]
      have hsub : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
      have hc_lt : c₁ + 1 < mC := by
        by_contra hge'; push Not at hge'
        have := Nat.mul_le_mul_right V hge'; clear * - this h1 hsub hBsum hCsum hW3; omega
      have hdiff : (mC - 1 - c₁) * V + 1 = W := by
        have : (mC - 1 - c₁) * V + (c₁ + 1) * V = mC * V := by
          rw [← add_mul, show mC - 1 - c₁ + (c₁ + 1) = mC by omega]
        clear * - this h1 hsub hBsum hCsum; omega
      have hq_eq : mC - 1 - c₁ = q - 1 := by clear * - hcard hae hca hp7 hq4 hmB3 hc_lt; omega
      rw [hq_eq] at hdiff
      have : (q - 2) * V + V = (q - 1) * V := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
      clear * - hdiff this hC2 hV3; omega
  have hc_le : c₁ ≤ mC - 3 := by
    by_contra hgt; push Not at hgt
    by_cases hc_hi : mC - 1 ≤ c₁
    · have h1 : mC * V ≤ (c₁ + 1) * V := Nat.mul_le_mul_right V (by omega)
      have ha_ge : mB ≤ a₁ + 1 := by
        by_contra hlt; push Not at hlt
        have h2 : (a₁ + 1) * W ≤ (mB - 1) * W := Nat.mul_le_mul_right W (by omega)
        have h3 : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
        clear * - h1 h2 h3 ha_eq_c hBsum hCsum hW3; omega
      clear * - hc_hi ha_ge hcard hca hp7 hq4 hmB3 hmC3; omega
    · have hce : c₁ = mC - 2 := by omega
      have h1 : (a₁ + 1) * W + 2 = (mC - 1) * V := by rw [ha_eq_c, hce, show mC - 2 + 1 = mC - 1 by omega]
      have hsub : (mC - 1) * V + V = mC * V := h3_sub1_mul_add mC V (by omega)
      have ha_lt : a₁ + 1 < mB := by
        by_contra hge'; push Not at hge'
        have := Nat.mul_le_mul_right W hge'; clear * - this h1 hsub hBsum hCsum hV3; omega
      have hdiff : (mB - 1 - a₁) * W = V + 1 := by
        have : (mB - 1 - a₁) * W + (a₁ + 1) * W = mB * W := by
          rw [← add_mul, show mB - 1 - a₁ + (a₁ + 1) = mB by omega]
        clear * - this h1 hsub hBsum hCsum; omega
      have hq_eq : mB - 1 - a₁ = q - 1 := by clear * - hcard hce hca hp7 hq4 hmC3 ha_lt; omega
      rw [hq_eq] at hdiff
      have : (q - 2) * W + W = (q - 1) * W := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
      clear * - hdiff this hC1 hW3; omega
  exact h3_3A_sB1_tri3_exec (by omega) hq4 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum
    (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) le_rfl (by omega)
    (by omega) (by clear * - hWV7 hW3 hV3; omega) hge hmod hca ha_le hc_le (Or.inr (Or.inl rfl))

/-- `Tri3(p, 1, 2, 3, 1)` helper for `h3_3A_sC0_sB1` when `t = W - 2, V = 4`. -/
private lemma h3_3A_sC0_sB1_tri3_p3 {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d) (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hC1 : V ≤ (q - 2) * W) (hC2 : W ≤ (q - 2) * V)
    (h6_p3 : W + V - ((q - 1) * W) % (W + V) = W - 2 ∧ V = 4)
    (ht_m1 : ¬ (W + V - ((q - 1) * W) % (W + V) + 2 ≤ W ∧ W + V - ((q - 1) * W) % (W + V) + 2 ≤ V))
    (hr_neg : ¬ ((q - 1) * W) % (W + V) ≤ V - 1) (hrV : ((q - 1) * W) % (W + V) ≠ V) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcop : Nat.Coprime W V := h3_coprime_of_sB1_sC0 (by rw [hBsum, hCsum])
  have hWneV : W ≠ V := by intro heq; rw [heq, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop; omega
  have hpW1 : (p - 3) * W + W = (p - 2) * W := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
  have hpW2 : (p - 2) * W + W = (p - 1) * W := by rw [← add_one_mul, show p - 2 + 1 = p - 1 by omega]
  have hp_C1 : V ≤ (p - 2) * W := le_trans hC1 (Nat.mul_le_mul_right W (by omega))
  have hp_C2 : W ≤ (p - 2) * V := le_trans hC2 (Nat.mul_le_mul_right V (by omega))
  have hsum_qp : (q - 1) * W + (p - 1) * W + (W + 1) = mC * (W + V) := by
    have h1 : (q - 1) * W + (p - 1) * W + W = (mB + mC) * W := by
      rw [← add_mul, ← add_one_mul, show q - 1 + (p - 1) + 1 = mB + mC by clear * - hcard hq4 hp7; omega]
    have h2 : (mB + mC) * W + 1 = mC * (W + V) := by
      have : (mB + mC) * W + 1 = (mB * W + 1) + mC * W := by ring
      rw [this, hBsum, ← hCsum]; ring
    clear * - h1 h2; omega
  set r := ((q - 1) * W) % (W + V)
  have hr_lt : r < W + V := Nat.mod_lt _ (by omega)
  have hrp_sum : (r + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) = 0 := by
    have h1 := congrArg (· % (W + V)) hsum_qp
    rw [Nat.mul_mod_left] at h1
    rw [Nat.add_mod ((q - 1) * W + (p - 1) * W), Nat.add_mod ((q - 1) * W)] at h1
    have h2 : (((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) =
        ((((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V)) % (W + V) + (W + 1) % (W + V)) % (W + V) := by
      rw [Nat.add_mod (_ + _)]
    rw [show ((q - 1) * W) % (W + V) = r by rfl] at h1 h2; exact h2.trans h1
  -- `r = V + 2 = 6`, `rp = W + V - 3 = W + 1`, `tp = 3`, `Tri3(p, 1, 2, 3, 1)` (`w₁₂ - v₁₂ = 2`, `2 % 4 ≠ 0`)!
  have hW5 : 5 ≤ W := by
    have : 3 ≤ W := hW3
    by_cases h4 : W = 4
    · exfalso; exact hWneV (by omega)
    by_cases h3 : W = 3
    · exfalso; clear * - h6_p3 h3 ht_m1; omega
    omega
  have hr_eq : r = 6 := by clear * - h6_p3 hr_lt hr_neg hrV; omega
  have hrp_val : ((p - 1) * W) % (W + V) = W + 1 := by
    set rp := ((p - 1) * W) % (W + V)
    have hrp_lt : rp < W + V := Nat.mod_lt _ (by omega)
    rw [hr_eq, h6_p3.2] at hrp_sum
    have h1 : 6 + rp + (W + 1) = (W + 4) + (rp + 3) := by omega
    rw [h1, Nat.add_mod_left] at hrp_sum
    by_cases hlt : rp + 3 < W + 4
    · rw [Nat.mod_eq_of_lt hlt] at hrp_sum; omega
    · have : (rp + 3) % (W + 4) = rp + 3 - (W + 4) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hrp_sum; omega
  have hge : 1 + (V - 2) ≤ (p - 3) * W + 3 + (W - 1) := by clear * - hpW1 hp_C1 hW5 h6_p3; omega
  have hmod : ((p - 3) * W + 3 + (W - 1) - 1 - (V - 2)) % (W + V) = 0 := by
    have h1 : (p - 3) * W + 3 + (W - 1) - 1 - (V - 2) = (p - 1) * W + 3 - (W + V) := by
      clear * - hpW1 hpW2 hp_C1 hW5 h6_p3; omega
    have hle : W + V ≤ (p - 1) * W + 3 := by
      have := Nat.div_add_mod ((p - 1) * W) (W + V); clear * - this hrp_val h6_p3; omega
    rw [h1, h3_mod_shift_zero (by omega) hle, hrp_val, h6_p3.2,
      show W + 1 + 3 = W + 4 by omega, Nat.mod_self]
  have hca : ((p - 3) * W + 3 + (W - 1) - 1 - (V - 2)) / (W + V) ≤ p - 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
    have hca1 : (p - 3) * (W + V) = (p - 3) * W + (p - 3) * V := by ring
    have hca2 : (p - 3) * V + V = (p - 2) * V := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
    clear * - hca1 hca2 hp_C2 hW5 h6_p3; omega
  set c₁ := ((p - 3) * W + 3 + (W - 1) - 1 - (V - 2)) / (W + V)
  set a₁ := p - 3 - c₁
  have hmul : c₁ * (W + V) = (p - 3) * W + 3 + (W - 1) - 1 - (V - 2) :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have heq : a₁ * W + 3 + (W - 1) = c₁ * V + 1 + (V - 2) := by
    have h1 : a₁ * W + c₁ * W = (p - 3) * W := by rw [← add_mul, show a₁ + c₁ = p - 3 by omega]
    have h2 : c₁ * (W + V) = c₁ * W + c₁ * V := by ring
    clear * - h1 h2 hmul hge; omega
  have ha_eq_c : (a₁ + 1) * W + 3 = (c₁ + 1) * 4 := by
    have ha : (a₁ + 1) * W = a₁ * W + W := by ring
    have hc : (c₁ + 1) * 4 = c₁ * 4 + 4 := by ring
    rw [h6_p3.2] at heq; clear * - ha hc heq hW5; omega
  have hc1_pos : 1 ≤ c₁ := by
    by_contra h0; push Not at h0; have hc0 : c₁ = 0 := by omega
    rw [hc0] at ha_eq_c
    have hge5 : 1 * 5 ≤ (a₁ + 1) * W := Nat.mul_le_mul (by omega) hW5
    clear * - hge5 ha_eq_c; omega
  have ha_le : a₁ ≤ mB - 3 := by
    by_contra hgt; push Not at hgt
    by_cases ha_hi : mB - 1 ≤ a₁
    · have h1 : mB * W ≤ (a₁ + 1) * W := Nat.mul_le_mul_right W (by omega)
      have hc_ge : mC ≤ c₁ + 1 := by
        by_contra hlt; push Not at hlt
        have h2 : (c₁ + 1) * 4 ≤ (mC - 1) * 4 := Nat.mul_le_mul_right 4 (by omega)
        have h3 : (mC - 1) * 4 + 4 = mC * 4 := h3_sub1_mul_add mC 4 (by omega)
        rw [h6_p3.2] at hCsum; clear * - h1 h2 h3 ha_eq_c hBsum hCsum; omega
      clear * - ha_hi hc_ge hcard hca hp7 hq4 hmB3 hmC3; omega
    · have hae : a₁ = mB - 2 := by omega
      have h1 : (mB - 1) * W + 3 = (c₁ + 1) * 4 := by rw [← ha_eq_c, hae, show mB - 2 + 1 = mB - 1 by omega]
      have hsub : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
      rw [h6_p3.2] at hCsum
      have hc_lt : c₁ + 1 < mC := by
        by_contra hge'; push Not at hge'
        have := Nat.mul_le_mul_right 4 hge'; clear * - this h1 hsub hBsum hCsum hW5; omega
      have hdiff : (mC - 1 - c₁) * 4 + 2 = W := by
        have : (mC - 1 - c₁) * 4 + (c₁ + 1) * 4 = mC * 4 := by
          rw [← add_mul, show mC - 1 - c₁ + (c₁ + 1) = mC by omega]
        clear * - this h1 hsub hBsum hCsum; omega
      have hq_eq : mC - 1 - c₁ = q - 1 := by clear * - hcard hae hca hp7 hq4 hmB3 hc_lt; omega
      rw [hq_eq] at hdiff; rw [h6_p3.2] at hC2
      have : (q - 2) * 4 + 4 = (q - 1) * 4 := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
      clear * - hdiff this hC2; omega
  have hc_le : c₁ ≤ mC - 3 := by
    by_contra hgt; push Not at hgt
    rw [h6_p3.2] at hCsum
    by_cases hc_hi : mC - 1 ≤ c₁
    · have h1 : mC * 4 ≤ (c₁ + 1) * 4 := Nat.mul_le_mul_right 4 (by omega)
      have ha_ge : mB ≤ a₁ + 1 := by
        by_contra hlt; push Not at hlt
        have h2 : (a₁ + 1) * W ≤ (mB - 1) * W := Nat.mul_le_mul_right W (by omega)
        have h3 : (mB - 1) * W + W = mB * W := h3_sub1_mul_add mB W (by omega)
        clear * - h1 h2 h3 ha_eq_c hBsum hCsum hW5; omega
      clear * - hc_hi ha_ge hcard hca hp7 hq4 hmB3 hmC3; omega
    · have hce : c₁ = mC - 2 := by omega
      have h1 : (a₁ + 1) * W + 3 = (mC - 1) * 4 := by rw [ha_eq_c, hce, show mC - 2 + 1 = mC - 1 by omega]
      have hsub : (mC - 1) * 4 + 4 = mC * 4 := h3_sub1_mul_add mC 4 (by omega)
      have ha_lt : a₁ + 1 < mB := by
        by_contra hge'; push Not at hge'
        have := Nat.mul_le_mul_right W hge'; clear * - this h1 hsub hBsum hCsum; omega
      have hdiff : (mB - 1 - a₁) * W = 6 := by
        have : (mB - 1 - a₁) * W + (a₁ + 1) * W = mB * W := by
          rw [← add_mul, show mB - 1 - a₁ + (a₁ + 1) = mB by omega]
        clear * - this h1 hsub hBsum hCsum; omega
      have hge3 : 3 ≤ mB - 1 - a₁ := by clear * - hcard hce hca hp7 hq4 hmC3 ha_lt; omega
      have hge15 : 3 * 5 ≤ (mB - 1 - a₁) * W := Nat.mul_le_mul hge3 hW5
      clear * - hge15 hdiff; omega
  exact h3_3A_sB1_tri3_exec (by omega) hq4 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum
    (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) le_rfl (by omega)
    (by omega) (by clear * - hW5 h6_p3; omega) hge hmod hca ha_le hc_le
    (by by_cases ha0 : a₁ = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by clear * - hW5 h6_p3; omega,
            Or.inr (Or.inl ⟨ha0, hc1_pos, by omega, by clear * - hW5 h6_p3; omega,
              Or.inl (by rw [h6_p3.2]; omega)⟩)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by clear * - hW5 h6_p3; omega,
            Or.inl ⟨by omega, hc1_pos⟩⟩))))

/-- Case 6 (`V + 1 ≤ r`) for `h3_3A_sC0_sB1`. -/
private lemma h3_3A_sC0_sB1_pos {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d) (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d)
    (hC1 : V ≤ (q - 2) * W) (hC2 : W ≤ (q - 2) * V)
    (hr_neg : ¬ ((q - 1) * W) % (W + V) ≤ V - 1) (hrV : ((q - 1) * W) % (W + V) ≠ V) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcop : Nat.Coprime W V := h3_coprime_of_sB1_sC0 (by rw [hBsum, hCsum])
  have hWneV : W ≠ V := by intro heq; rw [heq, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop; omega
  have hqW1 : (q - 3) * W + W = (q - 2) * W := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
  have hqW2 : (q - 2) * W + W = (q - 1) * W := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
  set r := ((q - 1) * W) % (W + V)
  have hr_lt : r < W + V := Nat.mod_lt _ (by omega)
  set t := W + V - r
  have ht1 : 1 ≤ t := by clear * - hr_lt; omega
  have ht_ltW : t < W := by clear * - hr_neg hrV hW3 hV3; omega
  -- Subcase 6a: `t + 2 ≤ W ∧ t + 2 ≤ V` -> `M1_f3(q, w₁ = 1, v₁ = 1 + t, w₁' = 1 + t, v₁' = 1, d₁ = 2 + t)`!
  by_cases ht_m1 : t + 2 ≤ W ∧ t + 2 ≤ V
  · have hge : V - (1 + t) ≤ (q - 3) * W + (W - 1) := by clear * - hqW1 hC1 hW3 hV3 ht_m1; omega
    have hmod : ((q - 3) * W + (W - 1) - (V - (1 + t))) % (W + V) = 0 := by
      have h1 : (q - 3) * W + (W - 1) - (V - (1 + t)) = (q - 1) * W + 0 - r := by
        have hdiv := Nat.div_add_mod ((q - 1) * W) (W + V)
        clear * - hdiv hqW1 hqW2 hW3 hV3 ht1 ht_ltW ht_m1 hr_lt; omega
      have hle : r ≤ (q - 1) * W + 0 := by have := Nat.div_add_mod ((q - 1) * W) (W + V); omega
      rw [h1, h3_mod_shift_zero (by omega) hle,
        show ((q - 1) * W) % (W + V) = r by rfl, add_zero, Nat.mod_eq_of_lt hr_lt]
    have hca : ((q - 3) * W + (W - 1) - (V - (1 + t))) / (W + V) ≤ q - 3 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
      have hca1 : (q - 3) * (W + V) = (q - 3) * W + (q - 3) * V := by ring
      have hca2 : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
      clear * - hca1 hca2 hC2 hW3 hV3 ht_m1; omega
    rcases h3_3A_sB1_m1_exec (f₀ := q) (f₂ := p) (sA := sA) (w₁ := 1) (v₁ := 1 + t) (w₁' := 1 + t) (v₁' := 1) (d₁ := 2 + t)
      hq4 (by omega) hW3 hV3 hWV7 hmB3 hmC3 (by clear * - hd_eq; omega)
      (by clear * - hcard; omega) hBsum hCsum le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
      (by omega) (by omega) (by clear * - hW3 hV3 ht_m1; omega) (by clear * - hW3 hV3 ht_m1; omega)
      (by omega) (by omega) (by omega) hge hmod hca with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  · -- Helper: `Tri3(p, 1, 2, 2, 1)` when `t = W - 1` (`r = V + 1`, so `rp = W + V - 2`, `tp = 2`)!
    by_cases h6_p2 : t = W - 1 ∧ (V = W + 1 ∨ V = 3)
    · exact h3_3A_sC0_sB1_tri3_p2 hq4 hqp hp7 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum hC1 hC2 h6_p2 hr_neg hrV
    by_cases h6_p3 : t = W - 2 ∧ V = 4
    · exact h3_3A_sC0_sB1_tri3_p3 hq4 hqp hp7 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum hC1 hC2 h6_p3 ht_m1 hr_neg hrV
    · -- Now `Tri3(q)` with either `(1, 2, t, 1)` or `(2, 1, t + 2, 1)`!
      have ht2 : 2 ≤ t := by clear * - ht1 ht_m1 hW3 hV3; omega
      have hge_main : 1 + (V - 2) ≤ (q - 3) * W + t + (W - 1) := by
        clear * - hqW1 hC1 hW3 hV3 ht2; omega
      have hmod_main : ((q - 3) * W + t + (W - 1) - 1 - (V - 2)) % (W + V) = 0 := by
        have h1 : (q - 3) * W + t + (W - 1) - 1 - (V - 2) = (q - 1) * W + 0 - r := by
          have hdiv := Nat.div_add_mod ((q - 1) * W) (W + V)
          clear * - hdiv hqW1 hqW2 hW3 hV3 ht2 ht_ltW hr_lt; omega
        have hle : r ≤ (q - 1) * W + 0 := by have := Nat.div_add_mod ((q - 1) * W) (W + V); omega
        rw [h1, h3_mod_shift_zero (by omega) hle,
          show ((q - 1) * W) % (W + V) = r by rfl, add_zero, Nat.mod_eq_of_lt hr_lt]
      have hca_main : ((q - 3) * W + t + (W - 1) - 1 - (V - 2)) / (W + V) ≤ q - 3 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
        have hca1 : (q - 3) * (W + V) = (q - 3) * W + (q - 3) * V := by ring
        have hca2 : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
        clear * - hca1 hca2 hC2 hW3 hV3 ht_ltW; omega
      set c₁ := ((q - 3) * W + t + (W - 1) - 1 - (V - 2)) / (W + V)
      set a₁ := q - 3 - c₁
      have hmul_m : c₁ * (W + V) = (q - 3) * W + t + (W - 1) - 1 - (V - 2) :=
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod_main)
      have heq_m : a₁ * W + t + (W - 1) = c₁ * V + 1 + (V - 2) := by
        have h1 : a₁ * W + c₁ * W = (q - 3) * W := by rw [← add_mul, show a₁ + c₁ = q - 3 by omega]
        have h2 : c₁ * (W + V) = c₁ * W + c₁ * V := by ring
        clear * - h1 h2 hmul_m hge_main; omega
      have ⟨ha_le, hc_le⟩ := h3_3A_sB1_tri3_ac_le_q hq4 hqp hp7 hW3 hV3 hmB3 hmC3 hcard hBsum hCsum
        (Or.inl ⟨rfl, rfl⟩) (by omega) ht_ltW le_rfl (by omega) (by omega) heq_m
      have hc1_pos : 1 ≤ c₁ := by
        by_contra h0; push Not at h0; have hc0 : c₁ = 0 := Nat.lt_one_iff.mp h0
        have ha_eq : a₁ = q - 3 := by clear * - hc0 hca_main; omega
        rw [hc0, zero_mul, zero_add, ha_eq] at heq_m
        clear * - heq_m hqW1 hC1 ht2 hW3 hV3; omega
      by_cases hopt1 : t = 2 ∨ (W - 1) + 1 = V - 2 ∨ (V - 2) + 1 = W - 1 ∨
          (W - 1 ≠ V - 2 ∧ (1 ≤ a₁ ∨ (V < W ∧ ((t - 1) % V ≠ 0 ∨ ((W - 1) - (V - 2)) % V ≠ 0))))
      · rcases h3_3A_sB1_tri3_exec (f₁ := q) (f₂ := p) (sA := sA) (u₁ := 1) (z₁ := 2) (w₁₂ := t) (v₁₂ := 1)
          hq4 (by omega) hW3 hV3 hWV7 hmB3 hmC3 (by clear * - hd_eq; omega)
          (by clear * - hcard; omega) hBsum hCsum (Or.inl ⟨rfl, rfl⟩) (by omega) ht_ltW le_rfl (by omega)
          (by omega) (by clear * - ht_ltW hV3; omega) hge_main hmod_main hca_main ha_le hc_le
          (by rcases hopt1 with ht2e | h | h | ⟨hne2, ha | ⟨hVW, hnd⟩⟩
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hne2, Or.inl ⟨ha, hc1_pos⟩⟩)))
              · by_cases ha1 : 1 ≤ a₁
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hne2, Or.inl ⟨ha1, hc1_pos⟩⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hne2,
                    Or.inr (Or.inl ⟨Nat.lt_one_iff.mp (not_le.mp ha1), hc1_pos, by omega, by omega, hnd⟩)⟩)))) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
      · push Not at hopt1
        have ht3 : 3 ≤ t := by clear * - hopt1 ht2; omega
        have hne_WV : W - 1 ≠ V - 2 := by
          intro heq
          have hVW1 : V = W + 1 := by clear * - heq hW3 hV3; omega
          have htW1 : t = W - 1 := by clear * - ht_m1 ht_ltW hVW1; omega
          exact h6_p2 ⟨htW1, Or.inl hVW1⟩
        have ha0 : a₁ = 0 := Nat.lt_one_iff.mp (hopt1.2.2.2 hne_WV).1
        have hV_lt_W : V < W := by
          by_contra hgeV; push Not at hgeV
          have hVW_gt : W + 2 ≤ V := by clear * - hgeV hWneV hne_WV hW3 hV3; omega
          have hc_eq : c₁ = q - 3 := Nat.le_antisymm hca_main (Nat.le_of_sub_eq_zero ha0)
          rw [ha0, zero_mul, zero_add, hc_eq] at heq_m
          have hstep : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
          have : 2 * V ≤ (q - 2) * V := Nat.mul_le_mul_right V (by omega)
          clear * - this hstep heq_m ht_ltW hVW_gt hW3 hV3; omega
        have hdiv1 : (t - 1) % V = 0 := ((hopt1.2.2.2 hne_WV).2 hV_lt_W).1
        have hdiv2 : ((W - 1) - (V - 2)) % V = 0 := ((hopt1.2.2.2 hne_WV).2 hV_lt_W).2
        have ht2_lt_W : t + 2 < W := by
          by_contra hgeW; push Not at hgeW
          have ht_cases : t = W - 1 ∨ t = W - 2 := by clear * - hgeW ht_ltW; omega
          rcases ht_cases with htW1 | htW2
          · have hV3e : V = 3 := by
              have h2 : (t - 1) + 3 = ((W - 1) - (V - 2)) + V := by clear * - htW1 hV_lt_W hV3; omega
              have h3 := congrArg (· % V) h2
              rw [Nat.add_mod, hdiv1, zero_add, Nat.mod_mod, Nat.add_mod_right, hdiv2] at h3
              by_cases hV4 : 4 ≤ V
              · rw [Nat.mod_eq_of_lt (show 3 < V by omega)] at h3; omega
              · omega
            exact h6_p2 ⟨htW1, Or.inr hV3e⟩
          · have hV4e : V = 4 := by
              have h2 : (t - 1) + 4 = ((W - 1) - (V - 2)) + V := by clear * - htW2 hV_lt_W hV3; omega
              have h3 := congrArg (· % V) h2
              rw [Nat.add_mod, hdiv1, zero_add, Nat.mod_mod, Nat.add_mod_right, hdiv2] at h3
              by_cases hV5 : 5 ≤ V
              · rw [Nat.mod_eq_of_lt (show 4 < V by omega)] at h3; omega
              · by_cases hV3e : V = 3
                · rw [hV3e] at h3; simp at h3
                · omega
            exact h6_p3 ⟨htW2, hV4e⟩
        have hnum_eq : (q - 3) * W + (t + 2) + (W - 2) - 1 - (V - 1) =
            (q - 3) * W + t + (W - 1) - 1 - (V - 2) := by
          clear * - hge_main ht2_lt_W hW3 hV3 ht3; omega
        have hnd_new : ((t + 2) - 1) % V ≠ 0 := by
          have h1 : t + 2 - 1 = (t - 1) + 2 := by omega
          rw [h1, Nat.add_mod, hdiv1, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (show 2 < V by omega)]
          omega
        rcases h3_3A_sB1_tri3_exec (f₁ := q) (f₂ := p) (sA := sA) (u₁ := 2) (z₁ := 1) (w₁₂ := t + 2) (v₁₂ := 1)
          hq4 (by omega) hW3 hV3 hWV7 hmB3 hmC3 (by clear * - hd_eq; omega)
          (by clear * - hcard; omega) hBsum hCsum (Or.inr ⟨rfl, rfl⟩) (by omega) ht2_lt_W le_rfl (by omega)
          (by omega) (by clear * - ht2_lt_W hV3; omega)
          (by clear * - hge_main ht2_lt_W hW3 hV3 ht3; omega)
          (by rw [hnum_eq]; exact hmod_main)
          (by rw [hnum_eq]; exact hca_main)
          (by rw [hnum_eq]; exact ha_le)
          (by rw [hnum_eq]; exact hc_le)
          (by by_cases heq2 : W - 2 = V - 1
              · clear * - heq2 ht_m1 ht2_lt_W hV3; omega
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, heq2, Or.inr (Or.inl ⟨?_, ?_, by omega, by omega, Or.inl hnd_new⟩)⟩)))
                · rw [hnum_eq]; exact ha0
                · rw [hnum_eq]; exact hc1_pos) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩

/-- Complete closed-form solver for `sB = 1, sC = 0` (ALL `3 ≤ W, 3 ≤ V, 7 ≤ W + V, 2 ≤ sA`). -/
private lemma h3_3A_sC0_sB1 {d p q sA W V mB mC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA2 : 2 ≤ sA)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + 1 + mC = p + q)
    (hBsum : mB * W + 1 = d) (hCsum : mC * V = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB W + Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate 0 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcop : Nat.Coprime W V := h3_coprime_of_sB1_sC0 (by rw [hBsum, hCsum])
  have hWneV : W ≠ V := by
    intro heq; rw [heq, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop; omega
  -- Case 1: `(q - 2) * W < V` -> `h3_3A_c2h_starB_sC0` at `f₀ = q`!
  by_cases hC12 : (q - 2) * W < V ∨ (q - 2) * V < W
  · exact h3_3A_sC0_sB1_C12 hq4 hqp hp7 hsA2 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum hC12
  have hC1 : V ≤ (q - 2) * W := by push Not at hC12; exact hC12.1
  have hC2 : W ≤ (q - 2) * V := by push Not at hC12; exact hC12.2
  have hqW1 : (q - 3) * W + W = (q - 2) * W := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
  have hqW2 : (q - 2) * W + W = (q - 1) * W := by rw [← add_one_mul, show q - 2 + 1 = q - 1 by omega]
  have hpW1 : (p - 3) * W + W = (p - 2) * W := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
  have hpW2 : (p - 2) * W + W = (p - 1) * W := by rw [← add_one_mul, show p - 2 + 1 = p - 1 by omega]
  have hsum_qp : (q - 1) * W + (p - 1) * W + (W + 1) = mC * (W + V) := by
    have h1 : (q - 1) * W + (p - 1) * W + W = (mB + mC) * W := by
      rw [← add_mul, ← add_one_mul, show q - 1 + (p - 1) + 1 = mB + mC by clear * - hcard hq4 hp7; omega]
    have h2 : (mB + mC) * W + 1 = mC * (W + V) := by
      have : (mB + mC) * W + 1 = (mB * W + 1) + mC * W := by ring
      rw [this, hBsum, ← hCsum]; ring
    clear * - h1 h2; omega
  have hp_C1 : V ≤ (p - 2) * W := le_trans hC1 (Nat.mul_le_mul_right W (by omega))
  have hp_C2 : W ≤ (p - 2) * V := le_trans hC2 (Nat.mul_le_mul_right V (by omega))
  set r := ((q - 1) * W) % (W + V)
  have hr_lt : r < W + V := Nat.mod_lt _ (by omega)
  have hge_of_rq : r ≤ V - 1 → W + V + r ≤ (q - 1) * W := by
    intro hrle
    have hdiv := Nat.div_add_mod ((q - 1) * W) (W + V)
    have hq1 : 1 ≤ ((q - 1) * W) / (W + V) := by
      by_contra h0; push Not at h0; have h0' : ((q - 1) * W) / (W + V) = 0 := Nat.lt_one_iff.mp h0
      rw [h0', mul_zero, zero_add] at hdiv
      have : (q - 1) * W ≤ V - 1 := by clear * - hdiv hrle; omega
      clear * - this hqW2 hC1 hW3 hV3; omega
    have := Nat.mul_le_mul_left (W + V) hq1; clear * - this hdiv; omega
  -- Helper: compute `((p - 1) * W) % (W + V)` from `r` via `hsum_qp`!
  have hrp_sum : (r + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) = 0 := by
    have h1 := congrArg (· % (W + V)) hsum_qp
    rw [Nat.mul_mod_left] at h1
    rw [Nat.add_mod ((q - 1) * W + (p - 1) * W), Nat.add_mod ((q - 1) * W)] at h1
    have h2 : (((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V) + (W + 1)) % (W + V) =
        ((((q - 1) * W) % (W + V) + ((p - 1) * W) % (W + V)) % (W + V) + (W + 1) % (W + V)) % (W + V) := by
      rw [Nat.add_mod (_ + _)]
    rw [show ((q - 1) * W) % (W + V) = r by rfl] at h1 h2
    exact h2.trans h1
  -- Case 3: `r = V` -> `M1_f3(p, w₁ = 1, v₁ = 2, w₁' = 2, v₁' = 1, d₁ = 3)`!
  by_cases hrV : r = V
  · have hrp_val : ((p - 1) * W) % (W + V) = W + V - 1 := by
      set rp := ((p - 1) * W) % (W + V)
      have hrp_lt : rp < W + V := Nat.mod_lt _ (by omega)
      rw [hrV] at hrp_sum
      have h1 : V + rp + (W + 1) = (W + V) + (rp + 1) := by omega
      rw [h1, Nat.add_mod_left] at hrp_sum
      by_cases hlt : rp + 1 < W + V
      · rw [Nat.mod_eq_of_lt hlt] at hrp_sum; omega
      · omega
    have hge_p : V - 2 ≤ (p - 3) * W + (W - 1) := by clear * - hpW1 hp_C1 hW3 hV3; omega
    have hmod_p : ((p - 3) * W + (W - 1) - (V - 2)) % (W + V) = 0 := by
      have h1 : (p - 3) * W + (W - 1) - (V - 2) = (p - 1) * W + 1 - (W + V) := by
        clear * - hpW1 hpW2 hp_C1 hW3 hV3; omega
      rw [h1, h3_mod_shift_zero (by omega) (by clear * - hpW2 hp_C1 hW3; omega), hrp_val,
        show W + V - 1 + 1 = W + V by omega, Nat.mod_self]
    have hca_p : ((p - 3) * W + (W - 1) - (V - 2)) / (W + V) ≤ p - 3 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
      have hca1 : (p - 3) * (W + V) = (p - 3) * W + (p - 3) * V := by ring
      have hca2 : (p - 3) * V + V = (p - 2) * V := by rw [← add_one_mul, show p - 3 + 1 = p - 2 by omega]
      clear * - hca1 hca2 hp_C2 hW3 hV3; omega
    exact h3_3A_sB1_m1_exec (f₀ := p) (f₂ := q) (w₁ := 1) (v₁ := 2) (w₁' := 2) (v₁' := 1) (d₁ := 3)
      (by omega) hq4 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum
      le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)
      (by omega) (by omega) (by clear * - hWV7 hW3 hV3; omega) (by clear * - hWV7 hW3 hV3; omega)
      rfl rfl (by omega) hge_p hmod_p hca_p
  -- Case 4: `r = 0` -> `Tri3(q, 1, 2, 1, 2)` (diff-1)!
  by_cases hr0 : r = 0
  · have hge : 2 + (V - 2) ≤ (q - 3) * W + 1 + (W - 1) := by clear * - hqW1 hC1 hW3 hV3; omega
    have hmod : ((q - 3) * W + 1 + (W - 1) - 2 - (V - 2)) % (W + V) = 0 := by
      have h1 : (q - 3) * W + 1 + (W - 1) - 2 - (V - 2) = (q - 1) * W + 0 - (W + V) := by
        have := hge_of_rq (by omega); clear * - this hqW1 hqW2 hW3 hV3; omega
      rw [h1, h3_mod_shift_zero (by omega) (by have := hge_of_rq (by omega); omega),
        show ((q - 1) * W) % (W + V) = r by rfl, hr0, Nat.mod_self]; simp
    have hca : ((q - 3) * W + 1 + (W - 1) - 2 - (V - 2)) / (W + V) ≤ q - 3 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (W + V)]
      have hca1 : (q - 3) * (W + V) = (q - 3) * W + (q - 3) * V := by ring
      have hca2 : (q - 3) * V + V = (q - 2) * V := by rw [← add_one_mul, show q - 3 + 1 = q - 2 by omega]
      clear * - hca1 hca2 hC2 hW3 hV3; omega
    set c₁ := ((q - 3) * W + 1 + (W - 1) - 2 - (V - 2)) / (W + V)
    set a₁ := q - 3 - c₁
    have hmul : c₁ * (W + V) = (q - 3) * W + 1 + (W - 1) - 2 - (V - 2) :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
    have heq : a₁ * W + 1 + (W - 1) = c₁ * V + 2 + (V - 2) := by
      have h1 : a₁ * W + c₁ * W = (q - 3) * W := by rw [← add_mul, show a₁ + c₁ = q - 3 by omega]
      have h2 : c₁ * (W + V) = c₁ * W + c₁ * V := by ring
      clear * - h1 h2 hmul hge; omega
    have ⟨ha_le, hc_le⟩ := h3_3A_sB1_tri3_ac_le_q hq4 hqp hp7 hW3 hV3 hmB3 hmC3 hcard hBsum hCsum
      (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega) (by omega) heq
    rcases h3_3A_sB1_tri3_exec (f₁ := q) (f₂ := p) (sA := sA) (u₁ := 1) (z₁ := 2) (w₁₂ := 1) (v₁₂ := 2)
      hq4 (by omega) hW3 hV3 hWV7 hmB3 hmC3 (by clear * - hd_eq; omega)
      (by clear * - hcard; omega) hBsum hCsum (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by clear * - hWV7 hW3 hV3; omega) hge hmod hca ha_le hc_le (Or.inl rfl) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  -- Case 5: `r ≤ V - 1` (`t = -r`, `1 ≤ r ≤ V - 1`)!
  by_cases hr_neg : r ≤ V - 1
  · exact h3_3A_sC0_sB1_neg hq4 hqp hp7 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum hC1 hC2 hr0 hr_neg
  · exact h3_3A_sC0_sB1_pos hq4 hqp hp7 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum hC1 hC2 hr_neg hrV

/-- Parameter bounds for `C2H_W1 (0, 1)` in `Z2c` (`sB = 0, W = 3, sA = 1`). -/
private lemma h3_3A_sB0_W3_sA1_c2h_bounds {d p q V mB mC sC f₀ : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC) (hsC3 : 3 ≤ sC)
    (hd_eq : p + q + 3 + 1 = d) (hcard : mB + mC + sC = p + q)
    (hBsum : mB * 3 = d) (hCsum : mC * V + sC = d)
    (hnot_bt : ¬ (6 ≤ V ∧ q + 14 ≤ 3 * V))
    (hfp : f₀ = q ∨ f₀ = p) (hnd : f₀ % 3 ≠ 0) (h44 : ¬ (f₀ = 4 ∧ V = 4)) :
    f₀ / 3 ≤ mB - 3 ∧ (f₀ / 3 + 2) / (V - 1) ≤ mC - 2 ∧
    (f₀ / 3 + 2) / (V - 1) ≤ f₀ - 3 - f₀ / 3 ∧
    f₀ - 3 - f₀ / 3 - (f₀ / 3 + 2) / (V - 1) ≤ sC - 2 := by
  have ⟨hgB, hgC, _⟩ := h3_3A_golden (W := 3) (V := V) (mB := mB) (sB := 0) (mC := mC) (sC := sC)
    le_rfl (by omega) hd_eq (by clear * - hcard; omega)
    (by clear * - hBsum; omega) hCsum
  have hmB_eq : mB + 4 = (V - 1) * mC := by clear * - hgC; omega
  have hsC_eq : (2 * V - 3) * mC = sC + 12 := by
    have h1 : 2 * ((V - 1) * mC) = (2 * V - 2) * mC := by rw [← mul_assoc, show 2 * (V - 1) = 2 * V - 2 by omega]
    have h2 : (2 * V - 3) * mC + mC = (2 * V - 2) * mC := by rw [← add_one_mul, show 2 * V - 3 + 1 = 2 * V - 2 by omega]
    clear * - h1 h2 hgB hgC; omega
  have hf₀4 : 4 ≤ f₀ := by rcases hfp with rfl | rfl <;> omega
  have hf₀_ub : f₀ ≤ d - 8 := by rcases hfp with rfl | rfl <;> (clear * - hd_eq hq4 hp7; omega)
  have ha_le : f₀ / 3 ≤ mB - 3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; clear * - hf₀_ub hBsum hmB3; omega
  have hc_le : (f₀ / 3 + 2) / (V - 1) ≤ mC - 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (V - 1)]
    have h1 : (mC - 2) * (V - 1) + 2 * (V - 1) = (V - 1) * mC := by
      rw [mul_comm (V - 1) mC, ← add_mul, show mC - 2 + 2 = mC by omega]
    -- Need `f₀ / 3 + 2 ≤ mB + 4 - (V - 1) - 1 = mB + 4 - V`!
    -- Remember `¬(6 ≤ V ∧ q + 14 ≤ 3 * V)`:
    --   if `V ≤ 5`: `f₀ / 3 + 2 ≤ mB - 1 ≤ mB + 4 - V` ALWAYS!!
    --   if `V ≥ 6`: `3 * V ≤ q + 13`, so `f₀ ≤ d - 4 - q ≤ 3*mB + 9 - 3*V`, so `f₀ / 3 ≤ mB + 3 - V`,
    --     `3 * V ≤ q + 13` AND `f₀ + q = 3*mB - 4` ⇒ `f₀ ≤ 3*mB + 9 - 3*V`!
    --     so `f₀ ≤ 3*(mB - V + 3) - 1`, so `f₀ / 3 ≤ mB - V + 2`, so `f₀ / 3 + 2 ≤ mB + 4 - V`!!
    by_cases hV5 : V ≤ 5
    · clear * - ha_le h1 hmB_eq hV4 hV5; omega
    · have h3V : 3 * V ≤ q + 13 := by clear * - hnot_bt hV5; omega
      have hf_lt : f₀ < 3 * (mB + 3 - V) := by
        have hmBV : V ≤ mB := by
          have : (V - 1) * 3 ≤ (V - 1) * mC := Nat.mul_le_mul_left _ hmC3
          clear * - this hmB_eq hV4; omega
        have hle' : f₀ ≤ 3 * (mB + 3 - V) := by
          rcases hfp with rfl | rfl <;> (clear * - h3V hd_eq hBsum hqp hmBV; omega)
        by_contra hge'; push Not at hge'
        have heq : f₀ = 3 * (mB + 3 - V) := by omega
        rw [heq, Nat.mul_mod_right] at hnd; exact hnd rfl
      have hdiv_lt : f₀ / 3 ≤ mB + 2 - V := by
        have : f₀ / 3 < mB + 3 - V := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hf_lt)
        omega
      clear * - hdiv_lt h1 hmB_eq hV4; omega
  have hck : (f₀ / 3 + 2) / (V - 1) ≤ f₀ - 3 - f₀ / 3 := by
    by_cases hf5 : 5 ≤ f₀
    · have : (f₀ / 3 + 2) / (V - 1) ≤ (f₀ / 3 + 2) / 3 := Nat.div_le_div_left (by omega) (by omega)
      clear * - this hf5; omega
    · have hf4e : f₀ = 4 := by omega
      have hV5 : 5 ≤ V := by clear * - h44 hf4e hV4; omega
      rw [hf4e, Nat.div_eq_of_lt (show 4 / 3 + 2 < V - 1 by omega)]
  have he_le : f₀ - 3 - f₀ / 3 - (f₀ / 3 + 2) / (V - 1) ≤ sC - 2 := by
    -- Multiply by `V - 1` and bound via `(2 * V - 3) * mC = sC + 12`, splitting on `f₀ % 3`.
    set k := f₀ / 3
    have hk_le3 : k ≤ mB - 3 := ha_le
    have hmB5 : 5 ≤ mB := by
      have := Nat.mul_le_mul (show 3 ≤ V - 1 by omega) hmC3
      clear * - this hmB_eq; omega
    have hdiv_mod := Nat.div_add_mod (k + 2) (V - 1)
    have hmod_lt := Nat.mod_lt (k + 2) (show 0 < V - 1 by omega)
    have hmul1 : (V - 1) * (f₀ - 3 - k - (k + 2) / (V - 1)) + (V - 1) * ((k + 2) / (V - 1)) =
        (V - 1) * (f₀ - 3 - k) := by rw [← mul_add, Nat.sub_add_cancel hck]
    have hprod_eq : (2 * V - 3) * ((V - 1) * mC) = (V - 1) * (sC + 12) := by
      calc (2 * V - 3) * ((V - 1) * mC) = (V - 1) * ((2 * V - 3) * mC) := by ring
        _ = (V - 1) * (sC + 12) := by rw [hsC_eq]
    have hlin : (2 * V - 3) * k + (k + 2) = (V - 1) * (2 * k) + 2 := by
      have h1 : (2 * V - 3) * k + k = (2 * V - 2) * k := by rw [← add_one_mul, show 2 * V - 3 + 1 = 2 * V - 2 by omega]
      have h2 : (V - 1) * (2 * k) = (2 * V - 2) * k := by
        have : (V - 1) * 2 = 2 * V - 2 := by omega
        rw [← mul_assoc, this]
      clear * - h1 h2; omega
    by_cases hmod2 : f₀ % 3 = 2
    · have hk_le : k ≤ mB - 4 := by
        have : f₀ = 3 * k + 2 := by have := Nat.div_add_mod f₀ 3; omega
        clear * - this hf₀_ub hBsum hmB5; omega
      have hk_mC : k + 8 ≤ (V - 1) * mC := by clear * - hk_le hmB_eq hmB5; omega
      have hmul_k : (2 * V - 3) * (k + 8) ≤ (2 * V - 3) * ((V - 1) * mC) := Nat.mul_le_mul_left _ hk_mC
      have hmul_exp : (2 * V - 3) * (k + 8) = (2 * V - 3) * k + 8 * (2 * V - 3) := by ring
      have hf_sub : f₀ - 3 - k = 2 * k - 1 := by have := Nat.div_add_mod f₀ 3; clear * - this hmod2 hf₀4; omega
      have hmul1' : (V - 1) * (f₀ - 3 - k - (k + 2) / (V - 1)) + (V - 1) * ((k + 2) / (V - 1)) =
          (V - 1) * (2 * k - 1) := by rw [hmul1, hf_sub]
      have hLHS_le : (V - 1) * (f₀ - 3 - k - (k + 2) / (V - 1)) ≤ (V - 1) * (sC - 2) := by
        have h1 : (V - 1) * (2 * k - 1) + (V - 1) = (V - 1) * (2 * k) := by
          rw [← mul_add_one, show 2 * k - 1 + 1 = 2 * k by clear * - hf₀4 hmod2; omega]
        have h2 : (V - 1) * (sC - 2) + 2 * (V - 1) = (V - 1) * sC := by
          rw [mul_comm 2 (V - 1), ← mul_add, show sC - 2 + 2 = sC by omega]
        have h3 : (V - 1) * (sC + 12) = (V - 1) * sC + 12 * (V - 1) := by ring
        clear * - hmul1' hdiv_mod hmod_lt hlin hprod_eq hmul_k hmul_exp h1 h2 h3 hV4; omega
      exact Nat.le_of_mul_le_mul_left hLHS_le (by omega)
    · have hmod1 : f₀ % 3 = 1 := by have := Nat.mod_lt f₀ (show 0 < 3 by omega); omega
      have hf_sub : f₀ - 3 - k = 2 * k - 2 := by have := Nat.div_add_mod f₀ 3; clear * - this hmod1 hf₀4; omega
      have hmul1' : (V - 1) * (f₀ - 3 - k - (k + 2) / (V - 1)) + (V - 1) * ((k + 2) / (V - 1)) =
          (V - 1) * (2 * k - 2) := by rw [hmul1, hf_sub]
      have hk_mC : k + 7 ≤ (V - 1) * mC := by clear * - hk_le3 hmB_eq hmB5; omega
      have hmul_k : (2 * V - 3) * (k + 7) ≤ (2 * V - 3) * ((V - 1) * mC) := Nat.mul_le_mul_left _ hk_mC
      have hmul_exp : (2 * V - 3) * (k + 7) = (2 * V - 3) * k + 7 * (2 * V - 3) := by ring
      have h1 : (V - 1) * (2 * k - 2) + 2 * (V - 1) = (V - 1) * (2 * k) := by
        rw [mul_comm 2 (V - 1), ← mul_add, show 2 * k - 2 + 2 = 2 * k by clear * - hf₀4 hmod1; omega]
      have h2 : (V - 1) * (sC - 2) + 2 * (V - 1) = (V - 1) * sC := by
        rw [mul_comm 2 (V - 1), ← mul_add, show sC - 2 + 2 = sC by omega]
      have h3 : (V - 1) * (sC + 12) = (V - 1) * sC + 12 * (V - 1) := by ring
      by_cases hV5 : 5 ≤ V
      · have hLHS_le : (V - 1) * (f₀ - 3 - k - (k + 2) / (V - 1)) ≤ (V - 1) * (sC - 2) := by
          clear * - hmul1' hdiv_mod hmod_lt hlin hprod_eq hmul_k hmul_exp h1 h2 h3 hV5; omega
        exact Nat.le_of_mul_le_mul_left hLHS_le (by omega)
      · have hV4e : V = 4 := by omega
        by_cases hk_eq : k = mB - 3
        · subst hV4e
          have hmod_k2 : (k + 2) % (4 - 1) = 1 := by
            have : k + 2 = 3 * mC - 5 := by clear * - hk_eq hmB_eq hmB5; omega
            rw [this]; clear * - hmC3; omega
          have hLHS_le : (4 - 1) * (f₀ - 3 - k - (k + 2) / (4 - 1)) ≤ (4 - 1) * (sC - 2) := by
            clear * - hmul1' hdiv_mod hmod_k2 hlin hprod_eq hmul_k hmul_exp h1 h2 h3; omega
          exact Nat.le_of_mul_le_mul_left hLHS_le (by omega)
        · have hk_mC8 : k + 8 ≤ (V - 1) * mC := by clear * - hk_le3 hk_eq hmB_eq hmB5; omega
          have hmul_k8 : (2 * V - 3) * (k + 8) ≤ (2 * V - 3) * ((V - 1) * mC) := Nat.mul_le_mul_left _ hk_mC8
          have hmul_exp8 : (2 * V - 3) * (k + 8) = (2 * V - 3) * k + 8 * (2 * V - 3) := by ring
          have hLHS_le : (V - 1) * (f₀ - 3 - k - (k + 2) / (V - 1)) ≤ (V - 1) * (sC - 2) := by
            clear * - hmul1' hdiv_mod hmod_lt hlin hprod_eq hmul_k8 hmul_exp8 h1 h2 h3 hV4; omega
          exact Nat.le_of_mul_le_mul_left hLHS_le (by omega)
  exact ⟨ha_le, hc_le, hck, he_le⟩

/-- `q % 3 = 0` branch (`Tri3` at `f₁ = q`) for `Z2c` (`sB = 0, W = 3, sA = 1`). -/
private lemma h3_3A_sB0_W3_sA1_q0 {d p q V mB mC sC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC) (hsC3 : 3 ≤ sC)
    (hd_eq : p + q + 3 + 1 = d) (hcard : mB + mC + sC = p + q)
    (hBsum : mB * 3 = d) (hCsum : mC * V + sC = d)
    (hnot_bt : ¬ (6 ≤ V ∧ q + 14 ≤ 3 * V))
    (hq1 : q % 3 ≠ 1) (hq2 : q % 3 ≠ 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate mB 3 + Multiset.replicate 0 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ⟨hgB, hgC, _⟩ := h3_3A_golden (W := 3) (V := V) (mB := mB) (sB := 0) (mC := mC) (sC := sC)
    le_rfl (by omega) hd_eq (by clear * - hcard; omega)
    (by clear * - hBsum; omega) hCsum
  have hmB_eq : mB + 4 = (V - 1) * mC := by clear * - hgC; omega
  have hsC_eq : (2 * V - 3) * mC = sC + 12 := by
    have h1 : 2 * ((V - 1) * mC) = (2 * V - 2) * mC := by rw [← mul_assoc, show 2 * (V - 1) = 2 * V - 2 by omega]
    have h2 : (2 * V - 3) * mC + mC = (2 * V - 2) * mC := by rw [← add_one_mul, show 2 * V - 3 + 1 = 2 * V - 2 by omega]
    clear * - h1 h2 hgB hgC; omega
  have hq0 : q % 3 = 0 := by have := Nat.mod_lt q (show 0 < 3 by omega); omega
  have hq6 : 6 ≤ q := by clear * - hq4 hq0; omega
  set a₁ := q / 3 - 1
  have ha1_eq : (a₁ + 1) * 3 = q := by
    have := Nat.div_add_mod q 3; clear * - this hq0 hq6; omega
  have ha1_le : a₁ ≤ mB - 3 := by clear * - ha1_eq hd_eq hBsum hqp hp7; omega
  set kc := q - 3 - a₁
  have hkc_eq : kc = 2 * a₁ := by clear * - ha1_eq; omega
  have htri_q : ∀ d₁ u₁ z₁ w₁₂ : ℕ, (d₁ = q ∨ d₁ = q + 1) →
      (u₁ = 1 ∧ z₁ = 2) ∨ (u₁ = 2 ∧ z₁ = 1) → 1 ≤ w₁₂ → w₁₂ < 3 →
      a₁ * 3 + w₁₂ + (3 - u₁) = d₁ →
      let rhs := d₁ - kc - (V - z₁)
      1 ≤ rhs → kc + (V - z₁) < d₁ →
      let c₁ := (rhs - 1) / (V - 1)
      let v₁₂ := (rhs - 1) % (V - 1) + 1
      let e₁ := kc - c₁
      c₁ ≤ mC - 3 → 1 ≤ e₁ → e₁ ≤ sC - 1 →
      3 ≤ w₁₂ + v₁₂ → 3 ≤ (3 - w₁₂) + (V - v₁₂) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate 1 1 ∧
        fullCycleType y = Multiset.replicate mB 3 + Multiset.replicate 0 1 ∧
        fullCycleType z = Multiset.replicate mC V + Multiset.replicate sC 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro d₁ u₁ z₁ w₁₂ hd1 huz hw1 hwlt hB1_d rhs hrhs1 hlt_d c₁ v₁₂ e₁ hc_le he1 hesC hwv1 hwv2
    have hvlt : v₁₂ < V := by have := Nat.mod_lt (rhs - 1) (show 0 < V - 1 by omega); omega
    have hB1 : a₁ * 3 + 0 + w₁₂ + (3 - u₁) = c₁ * V + e₁ + v₁₂ + (V - z₁) := by
      have h1 := Nat.div_add_mod (rhs - 1) (V - 1)
      have h2 : c₁ * (V - 1) + c₁ = c₁ * V := h3_mul_sub1_add c₁ V (by omega)
      have he_add : e₁ + c₁ = kc := Nat.sub_add_cancel (le_of_lt (Nat.lt_of_sub_pos he1))
      have hv_eq : v₁₂ = (rhs - 1) % (V - 1) + 1 := rfl
      have hrhs_eq : rhs + kc + (V - z₁) = d₁ := by dsimp only [rhs]; clear * - hlt_d; omega
      rw [mul_comm] at h1
      change c₁ * (V - 1) + (rhs - 1) % (V - 1) = rhs - 1 at h1
      clear * - h1 h2 he_add hv_eq hrhs_eq hB1_d hrhs1; omega
    rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := 1) (W := 3) (V := V)
      (mB := mB) (sB := 0) (mC := mC) (sC := sC) (u₁ := u₁) (z₁ := z₁)
      (w₁₂ := w₁₂) (v₁₂ := v₁₂) (a₁ := a₁) (b₁ := 0) (c₁ := c₁) (e₁ := e₁)
      (by omega) (by omega) (by clear * - hd_eq; omega) le_rfl (by omega) hmB3 hmC3
      (by clear * - hcard; omega) (by clear * - hBsum; omega) hCsum huz hw1 hwlt (by omega) hvlt
      hwv1 hwv2 (by rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by rcases huz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      ha1_le le_rfl hc_le (by omega) (by clear * - he1 hkc_eq ha1_eq; omega)
      hB1 (by clear * - hB1_d hd1; omega) (by clear * - hB1_d hd1 hd_eq; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  -- Compute `rhs1 := a₁ + 6 - V` (for `d₁ = q + 1, u₁ = 1, z₁ = 2, w₁₂ = 2`)!
  have hrhs1_pos : 1 ≤ a₁ + 6 - V := by
    by_cases hV5 : V ≤ 5
    · clear * - ha1_eq hq6 hV5; omega
    · have h3V : 3 * V ≤ q + 13 := by clear * - hnot_bt hV5; omega
      clear * - h3V ha1_eq; omega
  have hkc_lt_q1 : kc + (V - 2) < q + 1 := by clear * - hrhs1_pos hkc_eq ha1_eq hV4; omega
  have hc1_le_aux : ∀ rhs : ℕ, 1 ≤ rhs → rhs ≤ a₁ + 6 - V →
      (rhs - 1) / (V - 1) ≤ mC - 3 ∧ 1 ≤ kc - (rhs - 1) / (V - 1) ∧
      kc - (rhs - 1) / (V - 1) ≤ sC - 1 := by
    intro rhs hr1 hrle
    have hc_le : (rhs - 1) / (V - 1) ≤ mC - 3 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm (V - 1)]
      have h1 : (mC - 3) * (V - 1) + 3 * (V - 1) = (V - 1) * mC := by
        rw [mul_comm (V - 1) mC, ← add_mul, show mC - 3 + 3 = mC by omega]
      have h2a : 2 * (a₁ + 1) < mB := by clear * - ha1_eq hd_eq hBsum hqp; omega
      -- AND `2*a₁ + 2 < mB` => `2*(a₁ + V) ≤ mB - 3 + 2*V ≤ 2*mB` iff `2*V ≤ mB + 3` iff `2*V ≤ (V - 1)*mC - 1` (TRUE for ALL `mC ≥ 3, V ≥ 4` since `3*V - 4 ≥ 2*V`!!)!
      have h3V : 3 * (V - 1) ≤ (V - 1) * mC := by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ hmC3
      clear * - hrle h1 hmB_eq h2a h3V hV4; omega
    have he1 : 1 ≤ kc - (rhs - 1) / (V - 1) := by
      have : (rhs - 1) / (V - 1) ≤ (rhs - 1) / 3 := Nat.div_le_div_left (by omega) (by omega)
      clear * - this hrle hkc_eq ha1_eq hq6 hV4; omega
    have hesC : kc - (rhs - 1) / (V - 1) ≤ sC - 1 := by
      -- `kc = 2*a₁ ≤ mB - 3`, while `sC = (2*V - 3)*mC - 12`, `mB = (V - 1)*mC - 4`:
      -- `(2*V - 3)*mC - 13 ≥ (V - 1)*mC - 7` iff `(V - 2)*mC ≥ 6` — TRUE FOR ALL `V ≥ 4, mC ≥ 3` (`2 * 3 = 6`)!!
      have h2a : 2 * (a₁ + 1) < mB := by clear * - ha1_eq hd_eq hBsum hqp; omega
      have h1 : (V - 2) * mC + (V - 1) * mC = (2 * V - 3) * mC := by
        rw [← add_mul, show (V - 2) + (V - 1) = 2 * V - 3 by omega]
      have h2 : 6 ≤ (V - 2) * mC := by
        have := Nat.mul_le_mul (show 2 ≤ V - 2 by omega) hmC3; omega
      have hkc_le : kc ≤ sC - 1 := by clear * - h2a hkc_eq h1 h2 hsC_eq hmB_eq hsC3; omega
      exact le_trans (Nat.sub_le _ _) hkc_le
    exact ⟨hc_le, he1, hesC⟩
  set rhs1 := q + 1 - kc - (V - 2)
  have hrhs1_eq : rhs1 = a₁ + 6 - V := by clear * - hkc_eq ha1_eq hV4; omega
  by_cases hv_ok1 : (rhs1 - 1) % (V - 1) ≠ V - 2
  · have ⟨hc_le, he1, hesC⟩ := hc1_le_aux rhs1 (by omega) (by omega)
    have hvlt : (rhs1 - 1) % (V - 1) + 1 < V := by have := Nat.mod_lt (rhs1 - 1) (show 0 < V - 1 by omega); omega
    dsimp only [rhs1] at hv_ok1 hvlt
    exact htri_q (q + 1) 1 2 2 (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
      (by clear * - ha1_eq; omega) (by omega) hkc_lt_q1 hc_le he1 hesC (by omega) (by omega)
  · -- `(rhs1 - 1) % (V - 1) = V - 2` (so `rhs1 ≥ V - 1 ≥ 3`, hence `rhs2 = rhs1 - 1 ≥ 2` and `(rhs2 - 1) % (V - 1) = V - 3`!)
    -- Switch to `d₁ = q, u₁ = 1, z₁ = 2, w₁₂ = 1`! Since `v₁₂ = V - 2 ≥ 2`, `1 + v₁₂ ≥ 3` AND `(3 - 1) + 2 = 4 ≥ 3`!!
    push Not at hv_ok1
    have hrhs1_ge3 : 3 ≤ rhs1 := by
      have := Nat.div_add_mod (rhs1 - 1) (V - 1); clear * - this hv_ok1 hV4; omega
    set rhs2 := q - kc - (V - 2)
    have hrhs2_eq : rhs2 = rhs1 - 1 := by clear * - hkc_lt_q1 hrhs1_ge3; omega
    have hmod2 : (rhs2 - 1) % (V - 1) = V - 3 := by
      have h1 : rhs1 - 1 = (rhs2 - 1) + 1 := by omega
      have hlt2 : (rhs2 - 1) % (V - 1) < V - 1 := Nat.mod_lt _ (by omega)
      have h2 := congrArg (· % (V - 1)) h1
      rw [hv_ok1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < V - 1 by omega)] at h2
      by_cases htop : (rhs2 - 1) % (V - 1) = V - 2
      · rw [htop, show V - 2 + 1 = V - 1 by omega, Nat.mod_self] at h2; clear * - h2 hV4; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    have ⟨hc_le, he1, hesC⟩ := hc1_le_aux rhs2 (by omega) (by omega)
    dsimp only [rhs2] at hmod2
    exact htri_q q 1 2 1 (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) le_rfl (by omega)
      (by clear * - ha1_eq; omega) (by omega) (by clear * - hkc_lt_q1 hrhs1_ge3; omega)
      hc_le he1 hesC (by rw [hmod2]; clear * - hV4; omega) (by rw [hmod2]; clear * - hV4; omega)

/-- `Z2c` (`sB = 0, W = 3, 4 ≤ V, 3 ≤ sC, sA = 1`) solver after `h3_3A_bt_sB0_W3_sA1`:
    exact 3-branch dispatch on `q % 3`. -/
private lemma h3_3A_sB0_W3_sA1_solve {d p q V mB mC sC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC) (hsC3 : 3 ≤ sC)
    (hd_eq : p + q + 3 + 1 = d)
    (hcard : mB + mC + sC = p + q)
    (hBsum : mB * 3 = d) (hCsum : mC * V + sC = d)
    (hnot_bt : ¬ (6 ≤ V ∧ q + 14 ≤ 3 * V)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType y = Multiset.replicate mB 3 + Multiset.replicate 0 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ⟨hgB, hgC, _⟩ := h3_3A_golden (W := 3) (V := V) (mB := mB) (sB := 0) (mC := mC) (sC := sC)
    le_rfl (by omega) hd_eq (by clear * - hcard; omega)
    (by clear * - hBsum; omega) hCsum
  have hmB_eq : mB + 4 = (V - 1) * mC := by clear * - hgC; omega
  have hsC_eq : (2 * V - 3) * mC = sC + 12 := by
    have h1 : 2 * ((V - 1) * mC) = (2 * V - 2) * mC := by rw [← mul_assoc, show 2 * (V - 1) = 2 * V - 2 by omega]
    have h2 : (2 * V - 3) * mC + mC = (2 * V - 2) * mC := by rw [← add_one_mul, show 2 * V - 3 + 1 = 2 * V - 2 by omega]
    clear * - h1 h2 hgB hgC; omega
  -- Helper: `C2H_W1 (0, 1)` at `d₀ = f₀` when `f₀ % 3 ≠ 0` and `(a₀ + 2) % (V - 1)` avoids corners!
  have hc2h_at : ∀ f₀ f₁ : ℕ, (f₀ = q ∧ f₁ = p ∨ f₀ = p ∧ f₁ = q) →
      f₀ % 3 ≠ 0 →
      let a₀ := f₀ / 3
      let w₀ := f₀ % 3
      let c₀ := (a₀ + 2) / (V - 1)
      let v₀ := (a₀ + 2) % (V - 1) + 1
      let e₀ := f₀ - 3 - a₀ - c₀
      a₀ ≤ mB - 3 → c₀ ≤ mC - 2 → c₀ ≤ f₀ - 3 - a₀ → e₀ ≤ sC - 2 →
      3 ≤ w₀ + v₀ → 3 ≤ (3 - w₀) + (V - v₀) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate 1 1 ∧
        fullCycleType y = Multiset.replicate mB 3 + Multiset.replicate 0 1 ∧
        fullCycleType z = Multiset.replicate mC V + Multiset.replicate sC 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro f₀ f₁ hfp hnd a₀ w₀ c₀ v₀ e₀ ha_le hc_le hck he_le hwv1 hwv2
    have hf₀4 : 4 ≤ f₀ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hf₁4 : 4 ≤ f₁ := by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hB0 : a₀ * 3 + w₀ = f₀ := by have := Nat.div_add_mod f₀ 3; omega
    have hC0 : c₀ * V + e₀ + v₀ = f₀ := by
      have h1 := Nat.div_add_mod (a₀ + 2) (V - 1)
      have h2 : c₀ * (V - 1) + c₀ = c₀ * V := h3_mul_sub1_add c₀ V (by omega)
      have he_add : e₀ + c₀ = f₀ - 3 - a₀ := Nat.sub_add_cancel hck
      have hv_eq : v₀ = (a₀ + 2) % (V - 1) + 1 := rfl
      have ha_le_f : a₀ + 3 ≤ f₀ := by have := Nat.div_add_mod f₀ 3; clear * - this hf₀4; omega
      rw [mul_comm] at h1
      change c₀ * (V - 1) + (a₀ + 2) % (V - 1) = a₀ + 2 at h1
      clear * - h1 h2 he_add hv_eq ha_le_f; omega
    have hvlt : v₀ < V := by have := Nat.mod_lt (a₀ + 2) (show 0 < V - 1 by omega); omega
    have hres := h3_3A_c2h_W1_sB0 (f₀ := f₀) (f₁ := f₁) (sA := 1) (W := 3) (V := V)
      (mB := mB) (mC := mC) (sC := sC) (rC := 1) (d₀ := f₀) (a₀ := a₀) (w₀ := w₀)
      (c₀ := c₀) (e₀ := e₀) (v₀ := v₀)
      (by omega) (by omega) (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      le_rfl (by omega) le_rfl hmB3 (by omega) (by omega)
      (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      hBsum hCsum le_rfl (by rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      ha_le hc_le (by omega) (by clear * - hck hf₀4; omega)
      (by have := Nat.mod_lt f₀ (show 0 < 3 by omega); omega) (Nat.mod_lt f₀ (by omega)) hB0
      (by omega) hvlt hC0 hwv1 hwv2 (Or.inl (by omega))
    rcases hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    rcases hfp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
    · exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  -- Shared bounds on `a₀, c₀, e₀` for `f₀ = q` or `f₀ = p` (`f₀ % 3 ≠ 0`):
  -- Dispatch on `q % 3` (`p + q = 3 * mB - 4 ≡ 2 (mod 3)`)!
  have hmod_sum : (q + p) % 3 = 2 := by
    have : q + p + 4 = mB * 3 := by clear * - hd_eq hBsum; omega
    omega
  by_cases hq1 : q % 3 = 1
  · have hp1 : p % 3 = 1 := by clear * - hmod_sum hq1; omega
    by_cases hdv_q : (q / 3 + 2) % (V - 1) ≠ 0
    · have ⟨ha, hc, hck, he⟩ := h3_3A_sB0_W3_sA1_c2h_bounds (f₀ := q) hq4 hqp hp7 hV4 hmB3 hmC3 hsC3 hd_eq hcard hBsum hCsum hnot_bt (Or.inl rfl) (by omega) (fun ⟨h4, hV⟩ => by subst h4 hV; exact hdv_q rfl)
      have hvlt : (q / 3 + 2) % (V - 1) + 1 < V := by have := Nat.mod_lt (q / 3 + 2) (show 0 < V - 1 by omega); omega
      exact hc2h_at q p (Or.inl ⟨rfl, rfl⟩) (by omega) ha hc hck he (by omega) (by omega)
    · push Not at hdv_q
      have hdv_p : (p / 3 + 2) % (V - 1) ≠ 0 := by
        intro hdv_p
        have hsum_ap : (q / 3 + 2) + (p / 3 + 2) + 2 = (V - 1) * mC := by
          have h1 := Nat.div_add_mod q 3; have h2 := Nat.div_add_mod p 3
          clear * - h1 h2 hq1 hp1 hd_eq hBsum hmB_eq; omega
        have hmod_s := congrArg (· % (V - 1)) hsum_ap
        rw [Nat.mul_mod_right, Nat.add_mod (_ + _), Nat.add_mod (q / 3 + 2), hdv_q, hdv_p, zero_add,
          Nat.zero_mod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (show 2 < V - 1 by omega)] at hmod_s
        omega
      have ⟨ha, hc, hck, he⟩ := h3_3A_sB0_W3_sA1_c2h_bounds (f₀ := p) hq4 hqp hp7 hV4 hmB3 hmC3 hsC3 hd_eq hcard hBsum hCsum hnot_bt (Or.inr rfl) (by omega) (by omega)
      have hvlt : (p / 3 + 2) % (V - 1) + 1 < V := by have := Nat.mod_lt (p / 3 + 2) (show 0 < V - 1 by omega); omega
      exact hc2h_at p q (Or.inr ⟨rfl, rfl⟩) (by omega) ha hc hck he (by omega) (by omega)
  · by_cases hq2 : q % 3 = 2
    · by_cases hdv_q : (q / 3 + 2) % (V - 1) ≠ V - 2
      · have ⟨ha, hc, hck, he⟩ := h3_3A_sB0_W3_sA1_c2h_bounds (f₀ := q) hq4 hqp hp7 hV4 hmB3 hmC3 hsC3 hd_eq hcard hBsum hCsum hnot_bt (Or.inl rfl) (by omega) (by omega)
        have hvlt : (q / 3 + 2) % (V - 1) + 1 < V := by have := Nat.mod_lt (q / 3 + 2) (show 0 < V - 1 by omega); omega
        exact hc2h_at q p (Or.inl ⟨rfl, rfl⟩) (by omega) ha hc hck he (by omega) (by omega)
      · push Not at hdv_q
        -- Corner `w₀ = 2, v₀ = V - 1` at `q`: solve directly by `Tri3` (`d₁ = q + 1, u₁ = 2, z₁ = 1, w₁₂ = 2, v₁₂ = 1`)!
        have ⟨ha, hc, hck, he⟩ := h3_3A_sB0_W3_sA1_c2h_bounds (f₀ := q) hq4 hqp hp7 hV4 hmB3 hmC3 hsC3 hd_eq hcard hBsum hCsum hnot_bt (Or.inl rfl) (by omega) (by omega)
        set a₀ := q / 3
        set c₀ := (a₀ + 2) / (V - 1)
        set e₀ := q - 3 - a₀ - c₀
        have hc₀_le : c₀ ≤ mC - 3 := by
          have h1 : (c₀ + 1) * (V - 1) = a₀ + 3 := by
            have hdm := Nat.div_add_mod (a₀ + 2) (V - 1)
            change (V - 1) * c₀ + (a₀ + 2) % (V - 1) = a₀ + 2 at hdm
            have hmul' : (c₀ + 1) * (V - 1) = (V - 1) * c₀ + (V - 1) := by ring
            clear * - hdm hmul' hdv_q hV4; omega
          have h2a : 2 * (a₀ + 3) < (V - 1) * mC := by
            have := Nat.div_add_mod q 3
            clear * - this hq2 hd_eq hBsum hqp hmB_eq; omega
          have h2c : (2 * (c₀ + 1)) * (V - 1) < mC * (V - 1) := by
            have ha' : (2 * (c₀ + 1)) * (V - 1) = 2 * ((c₀ + 1) * (V - 1)) := by ring
            rw [ha', h1, mul_comm mC]; exact h2a
          have := Nat.lt_of_mul_lt_mul_right h2c; omega
        have he₀_pos : 1 ≤ e₀ := by
          have h1 : (c₀ + 1) * (V - 1) = a₀ + 3 := by
            have hdm := Nat.div_add_mod (a₀ + 2) (V - 1)
            change (V - 1) * c₀ + (a₀ + 2) % (V - 1) = a₀ + 2 at hdm
            have hmul' : (c₀ + 1) * (V - 1) = (V - 1) * c₀ + (V - 1) := by ring
            clear * - hdm hmul' hdv_q hV4; omega
          have h2 : 3 * (c₀ + 1) ≤ a₀ + 3 := by
            have := Nat.mul_le_mul_left (c₀ + 1) (show 3 ≤ V - 1 by omega); rw [mul_comm] at this; omega
          have hq_ge5 : 5 ≤ q := by clear * - hq4 hq2; omega
          have h3 := Nat.div_add_mod q 3
          change 3 * a₀ + q % 3 = q at h3
          clear * - h3 h2 hq2 hq_ge5; omega
        have hB1 : a₀ * 3 + 0 + 2 + (3 - 2) = c₀ * V + e₀ + 1 + (V - 1) := by
          have h1 := Nat.div_add_mod (a₀ + 2) (V - 1)
          have h2 : c₀ * (V - 1) + c₀ = c₀ * V := h3_mul_sub1_add c₀ V (by omega)
          have h3 := Nat.div_add_mod q 3
          have he_add : e₀ + c₀ = q - 3 - a₀ := Nat.sub_add_cancel hck
          rw [mul_comm] at h1
          change c₀ * (V - 1) + (a₀ + 2) % (V - 1) = a₀ + 2 at h1
          change 3 * a₀ + q % 3 = q at h3
          clear * - h1 h2 h3 he_add hdv_q hq2 hck hq4 hV4; omega
        rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := 1) (W := 3) (V := V)
          (mB := mB) (sB := 0) (mC := mC) (sC := sC) (u₁ := 2) (z₁ := 1)
          (w₁₂ := 2) (v₁₂ := 1) (a₁ := a₀) (b₁ := 0) (c₁ := c₀) (e₁ := e₀)
          (by omega) (by omega) (by clear * - hd_eq; omega) le_rfl (by omega) hmB3 hmC3
          (by clear * - hcard; omega) (by clear * - hBsum; omega) hCsum (Or.inr ⟨rfl, rfl⟩)
          (by omega) (by omega) le_rfl (by omega) (by omega) (by clear * - hV4; omega)
          (by clear * - hV4; omega) (by clear * - hV4; omega) ha le_rfl hc₀_le (by omega)
          (by clear * - hck hq4; omega) hB1
          (by have h3 := Nat.div_add_mod q 3; change 3 * a₀ + q % 3 = q at h3; clear * - h3 hq2; omega)
          (by have h3 := Nat.div_add_mod q 3; change 3 * a₀ + q % 3 = q at h3; clear * - h3 hq2 hd_eq; omega)
          (Or.inl (by omega)) (Or.inl (by omega)) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
    · exact h3_3A_sB0_W3_sA1_q0 hq4 hqp hp7 hV4 hmB3 hmC3 hsC3 hd_eq hcard hBsum hCsum hnot_bt hq1 hq2

/-- `Z2a` (`sB = 0, W = 3, 4 ≤ V, 3 ≤ sC, 2 ≤ sA`) solver:
    1-call `h3_c1_ivt_oneZero` at `f₀ = q` + 5-line `Tri3` kills for `(q, V) = (4, 4)`, `L_LO`, `R_HI`. -/
private lemma h3_3A_sB0_W3_sAge2_solve {d p q sA V mB mC sC : ℕ}
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA2 : 2 ≤ sA)
    (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC) (hsC3 : 3 ≤ sC)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + mC + sC = p + q)
    (hBsum : mB * 3 = d) (hCsum : mC * V + sC = d) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1 ∧
      fullCycleType y = Multiset.replicate mB 3 + Multiset.replicate 0 1 ∧
      fullCycleType z = Multiset.replicate mC V + Multiset.replicate sC 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hq44 : q = 4 ∧ V = 4
  · rcases hq44 with ⟨rfl, rfl⟩
    rcases h3_3A_tri3_d3 (f₁ := 4) (f₂ := p) (sA := sA) (W := 3) (V := 4)
      (mB := mB) (sB := 0) (mC := mC) (sC := sC) (u₁ := 1) (z₁ := 2)
      (w₁₂ := 2) (v₁₂ := 1) (a₁ := 0) (b₁ := 0) (c₁ := 0) (e₁ := 1)
      (by omega) (by omega) (by clear * - hd_eq; omega) le_rfl (by omega) hmB3 hmC3
      (by clear * - hcard; omega) (by clear * - hBsum; omega) hCsum (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (Nat.zero_le _) le_rfl (Nat.zero_le _) (by omega) rfl rfl (by omega) (by clear * - hd_eq hsA2; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  have ⟨hgB, hgC, _⟩ := h3_3A_golden (W := 3) (V := V) (mB := mB) (sB := 0) (mC := mC) (sC := sC)
    le_rfl (by omega) hd_eq (by clear * - hcard; omega)
    (by clear * - hBsum; omega) hCsum
  have h23 : 2 * ((V - 1) * mC) ≤ 3 * ((V - 1) * (mC - 1)) := by
    have h23a : (V - 1) * (mC - 1) + (V - 1) = (V - 1) * mC := by
      rw [← mul_add_one, show mC - 1 + 1 = mC by omega]
    have h23b : 2 * (V - 1) ≤ (V - 1) * (mC - 1) := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    clear * - h23a h23b; omega
  have h2q3 : 2 * (q / 3) ≤ mB - 1 := by
    have h1 : (q / 3) * 3 ≤ q := Nat.div_mul_le_self q 3
    clear * - h1 hBsum hd_eq hqp hsA2; omega
  have hbr2_ok : q / 3 + 4 ≤ (V - 1) * (mC - 1) := by
    have : 3 * ((V - 1) * (mC - 1)) ≥ 2 * (mB + 3 + sA) := by clear * - h23 hgC; omega
    clear * - this h2q3 hmB3 hsA2; omega
  have hC_end : (mC - 2) * V + (sC - 2) + (V - 1) = d - V - 3 := by
    have : (mC - 2) * V + 2 * V = mC * V := h3_sub2_mul_add2 mC V (by omega)
    clear * - this hCsum hV4 hsC3; omega
  have h3V : 3 * V + 3 ≤ d := by
    have := Nat.mul_le_mul_right V hmC3; clear * - this hCsum hsC3; omega
  set R := min (q + sA - 1) ((mC - 2) * V + (sC - 2) + (V - 1))
  have hq1_le_R : q + 1 ≤ R := by
    refine le_min (by omega) ?_
    rw [hC_end]; clear * - h3V hd_eq hqp hp7 hq4 hsA2; omega
  have hR_le1 : R ≤ q + sA - 1 := min_le_left _ _
  have hR_B : R ≤ (mC - 2) * V + (sC - 2) + (V - 1) := min_le_right _ _
  have hR_C : R ≤ (mB - 3) * 3 + 2 := by
    have : (mB - 3) * 3 + 2 = d - 7 := by clear * - hBsum hmB3; omega
    clear * - this hR_le1 hd_eq hp7; omega
  have hlo_q : c1MinK V (mC - 2) q + q / 3 ≤ q - 3 := by
    unfold c1MinK; split_ifs with h1
    · have hV : q / V ≤ q / 4 := Nat.div_le_div_left hV4 (by omega)
      by_cases hq5 : 5 ≤ q
      · clear * - hV hq5; omega
      · have hq4e : q = 4 := by omega
        have hV5 : 5 ≤ V := by clear * - hq44 hq4e hV4; omega
        rw [hq4e, Nat.div_eq_of_lt (show 4 < V by omega)]
    · have h1' : (V - 1) * (mC - 1) < q := by
        have ha : (mC - 1) * (V - 1) + (mC - 1) = (mC - 1) * V := h3_mul_sub1_add (mC - 1) V (by omega)
        have hb : (mC - 2) * V + V = (mC - 1) * V := by rw [← add_one_mul, show mC - 2 + 1 = mC - 1 by omega]
        rw [mul_comm] at ha; clear * - ha hb h1 hmC3 hV4; omega
      rw [show mC - 2 + 1 = mC - 1 by omega]; clear * - h1' hbr2_ok; omega
  have hhi_Rm1 : q - 3 ≤ c1MaxK V (mC - 2) (sC - 2) (R - 1) + (R - 1) / 3 := by
    by_cases hR1 : R = q + sA - 1
    · have hRm1 : R - 1 = d - p - 5 := by clear * - hR1 hd_eq hsA2; omega
      have hp_ge_V : V ≤ p + 2 := by clear * - hR1 hR_B hC_end hd_eq hsA2 h3V; omega
      set t' := p + 3 - V
      have htsum : (mC - 2) * V + (sC - 2) + V ≤ (R - 1) + t' := by
        have : (mC - 2) * V + 2 * V = mC * V := h3_sub2_mul_add2 mC V (by omega)
        clear * - this hCsum hRm1 hp_ge_V hsC3 hV4; omega
      have ht'_le : t' ≤ (mC - 2) * V + (sC - 2) + (V - 1) := by
        rw [hC_end]; clear * - hp_ge_V hd_eq hq4 hsA2 h3V; omega
      have hdual := c1MaxK_ge_dual (W := V) (mB := mC - 2) (sB := sC - 2) (t := R - 1) (t' := t')
        (by omega) htsum (by clear * - hq1_le_R hq4; omega) ht'_le
      have hdiv3 : mB ≤ (R - 1) / 3 + (p + 4) / 3 + 1 := by
        have h1 := Nat.div_add_mod (R - 1) 3; have h2 := Nat.div_add_mod (p + 4) 3
        clear * - h1 h2 hRm1 hBsum hd_eq hq1_le_R hq4; omega
      have hmin_t' : c1MinK V (mC - 2) t' + (p + 4) / 3 ≤ p - 2 := by
        unfold c1MinK; split_ifs with h1
        · have hdivV : t' / V ≤ (p - 1) / 4 := by
            have h1' : t' ≤ p - 1 := by clear * - hp_ge_V hV4; omega
            exact le_trans (Nat.div_le_div_right h1') (Nat.div_le_div_left hV4 (by omega))
          clear * - hdivV hp7; omega
        · have hdiv_mB : (p + 4) / 3 ≤ mB - 1 := by clear * - hBsum hd_eq hq4 hsA2; omega
          have hmul_sub : (V - 1) * (mC - 1) + (V - 1) = mB + 3 + sA := by
            have : (V - 1) * (mC - 1) + (V - 1) = (V - 1) * mC := by
              rw [← mul_add_one, show mC - 1 + 1 = mC by omega]
            clear * - this hgC; omega
          have h1' : (V - 1) * (mC - 1) < t' := by
            have ha : (mC - 1) * (V - 1) + (mC - 1) = (mC - 1) * V := h3_mul_sub1_add (mC - 1) V (by omega)
            have hb : (mC - 2) * V + V = (mC - 1) * V := by rw [← add_one_mul, show mC - 2 + 1 = mC - 1 by omega]
            rw [mul_comm] at ha; clear * - ha hb h1 hmC3 hV4; omega
          rw [show mC - 2 + 1 = mC - 1 by omega]
          clear * - h1' hmul_sub hdiv_mB hmB3 hV4 hp_ge_V hsA2 hp7; omega
      clear * - hdual hdiv3 hmin_t' hcard hmB3 hmC3 hsC3 hp7 hq4; omega
    · have hR2 : R = d - V - 3 := by clear * - hR1 hR_le1 hR_B hC_end; omega
      have hRm1 : R - 1 = (mC - 2) * V + (sC - 2) + (V - 2) := by clear * - hR2 hC_end hV4; omega
      have hfull : c1MaxK V (mC - 2) (sC - 2) (R - 1) = mC + sC - 4 := by
        unfold c1MaxK; split_ifs with h1
        · have hmV : 4 ≤ (mC - 2) * V := by
            have := Nat.mul_le_mul (show 1 ≤ mC - 2 by omega) hV4; omega
          clear * - h1 hRm1 hV4 hmC3 hmV; omega
        · rw [min_eq_left ?_]
          · clear * - hmC3 hsC3; omega
          · have : (R - 1 - (sC - 2) - 1) = (mC - 2) * V + (V - 3) := by clear * - hRm1 hV4; omega
            rw [this, mul_comm (mC - 2) V, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (show V - 3 < V by omega), add_zero]
            clear * - hmC3 hsC3; omega
      rw [hfull]
      have h2p : mB + 6 ≤ 2 * p := by clear * - hcard hqp hmC3 hsC3; omega
      have hdiv3 : mB ≤ (R - 1) / 3 + (V + 4) / 3 + 1 := by
        have h1 := Nat.div_add_mod (R - 1) 3; have h2 := Nat.div_add_mod (V + 4) 3
        clear * - h1 h2 hR2 hBsum h3V hV4; omega
      have hV_div : 3 * ((V + 4) / 3) ≤ mB + 3 := by clear * - h3V hBsum; omega
      clear * - h2p hdiv3 hV_div hcard hmB3 hmC3 hsC3; omega
  have hhi_R : q - 3 ≤ c1MaxK V (mC - 2) (sC - 2) R + R / 3 := by
    have h1 := h3_c1MaxK_mono (W := V) (mB := mC - 2) (sB := sC - 2) (by omega) (show R - 1 ≤ R by omega)
    have h2 : (R - 1) / 3 ≤ R / 3 := Nat.div_le_div_right (by omega)
    clear * - hhi_Rm1 h1 h2; omega
  rcases h3_c1_ivt_oneZero (W := V) (mB := mC - 2) (sB := sC - 2) (V := 3) (mC := mB - 3)
    (L := q) (R := R) (K := q - 3) (by omega) le_rfl (by omega) (by omega) (Or.inl hV4) (Or.inl hV4)
    (by omega) (by omega) hR_B (by intro h3; omega) hR_C hlo_q hhi_R with
    hsol | hldiv | hrdiv | hllo | hrhi
  · rcases hsol with ⟨d₀, c₀, e₀, v₀, a₀, w₀, hdL, hdR, hc₀, he₀, ha₀, hcnt,
      hv₀1, hv₀lt, hC0, hw₀1, hw₀lt, hB0, hwv₀, hwv₁⟩
    rcases h3_3A_c2h_W1_sB0 (f₀ := q) (f₁ := p) (sA := sA) (W := 3) (V := V)
      (mB := mB) (mC := mC) (sC := sC) (rC := 1) (d₀ := d₀)
      (a₀ := a₀) (w₀ := w₀) (c₀ := c₀) (e₀ := e₀) (v₀ := v₀)
      (by omega) (by omega) (by clear * - hd_eq; omega) le_rfl (by omega) (by omega)
      hmB3 (by omega) (by omega) (by clear * - hcard; omega) hBsum hCsum
      hdL (by clear * - hdR hR_le1 hd_eq; omega) ha₀ hc₀ (by omega) (by omega)
      hw₀1 hw₀lt hB0 hv₀1 hv₀lt hC0 (by omega) (by omega) (Or.inl (by omega)) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  · exfalso
    rcases hldiv with ⟨h3q, hEq | hgt⟩
    · omega
    · have hq6 : 6 ≤ q := by clear * - hq4 h3q; omega
      have hdiv_p : (q + 1) / 3 = q / 3 := by clear * - h3q; omega
      rw [hdiv_p] at hgt
      unfold c1MinK at hgt; split_ifs at hgt with h1
      · have hV : (q + 1) / V ≤ (q + 1) / 4 := Nat.div_le_div_left hV4 (by omega)
        clear * - hgt hV hq6; omega
      · have h1' : (V - 1) * (mC - 1) < q + 1 := by
          have ha : (mC - 1) * (V - 1) + (mC - 1) = (mC - 1) * V := h3_mul_sub1_add (mC - 1) V (by omega)
          have hb : (mC - 2) * V + V = (mC - 1) * V := by rw [← add_one_mul, show mC - 2 + 1 = mC - 1 by omega]
          rw [mul_comm] at ha; clear * - ha hb h1 hmC3 hV4; omega
        rw [show mC - 2 + 1 = mC - 1 by omega] at hgt; clear * - h1' hgt hbr2_ok; omega
  · exfalso; rcases hrdiv with ⟨_, hEq | hlt⟩ <;> omega
  · -- L_LO: `Tri3` at exact `(a₀, c₀, e₀)` with `u₁ = 2, z₁ = 1, w₁₂ = 2, v₁₂ = 1`!
    rcases hllo with ⟨_, c₀, e₀, a₀, hc₀, he₀, ha₀, hcnt, hC0, hB0⟩
    have he₀1 : 1 ≤ e₀ := by
      by_contra h0; push Not at h0; have he0 : e₀ = 0 := by omega
      have h1 : c₀ * 4 ≤ c₀ * V := Nat.mul_le_mul_left c₀ hV4
      have h2 : q + V ≤ 8 := by clear * - h1 hB0 hC0 hcnt he0 hV4; omega
      exact hq44 ⟨by clear * - h2 hq4 hV4; omega, by clear * - h2 hq4 hV4; omega⟩
    have hc₀_le : c₀ ≤ mC - 3 := by
      by_contra hgt; push Not at hgt
      have hce : c₀ = mC - 2 := by omega
      have hsub : (V - 1) * (c₀ + 1) = a₀ + 3 := by
        have hs1 : c₀ * (V - 1) + c₀ = c₀ * V := h3_mul_sub1_add c₀ V (by omega)
        have hs2 : (V - 1) * (c₀ + 1) = c₀ * (V - 1) + (V - 1) := by ring
        clear * - hs1 hs2 hC0 hcnt hV4; omega
      rw [hce, show mC - 2 + 1 = mC - 1 by omega] at hsub
      have h2a : 2 * (a₀ + 1) ≤ mB := by clear * - hB0 hBsum hd_eq hqp hsA2; omega
      have : 3 * (a₀ + 3) ≥ 2 * (mB + 3 + sA) := by clear * - h23 hgC hsub; omega
      clear * - this h2a hsA2; omega
    rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := sA) (W := 3) (V := V)
      (mB := mB) (sB := 0) (mC := mC) (sC := sC) (u₁ := 2) (z₁ := 1)
      (w₁₂ := 2) (v₁₂ := 1) (a₁ := a₀) (b₁ := 0) (c₁ := c₀) (e₁ := e₀)
      (by omega) (by omega) (by clear * - hd_eq; omega) le_rfl (by omega) hmB3 hmC3
      (by clear * - hcard; omega) (by clear * - hBsum; omega) hCsum (Or.inr ⟨rfl, rfl⟩)
      (by omega) (by omega) le_rfl (by omega) (by omega) (by clear * - hV4; omega)
      (by clear * - hV4; omega) (by clear * - hV4; omega) ha₀ le_rfl hc₀_le (by omega)
      (by omega) (by clear * - hB0 hC0 hV4; omega) (by clear * - hB0; omega)
      (by clear * - hB0 hd_eq hsA2; omega) (Or.inl (by omega)) (Or.inl (by omega)) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩
  · -- R_HI: `Tri3` at `(a₀ - 1, c₀ - 1, e₀ + 2)` with `u₁ = 1, z₁ = 2, w₁₂ = 2, v₁₂ = 1`!
    rcases hrhi with ⟨_, c₀, e₀, a₀, hc₀, he₀, ha₀, hcnt, hC0, hB0, _, _⟩
    have ha₀1 : 1 ≤ a₀ := by
      by_contra h0; push Not at h0; have ha0 : a₀ = 0 := by omega
      rw [ha0, zero_mul] at hB0; clear * - hB0 hq1_le_R hq4; omega
    have hc₀1 : 1 ≤ c₀ := by
      by_contra h0; push Not at h0; have hc0 : c₀ = 0 := by omega
      rw [hc0, zero_mul, zero_add] at hC0; clear * - hC0 hcnt hc0 hq1_le_R hq4; omega
    have he₀_le : e₀ + 2 ≤ sC - 1 := by
      by_contra hgt; push Not at hgt
      have hee : e₀ = sC - 2 := by clear * - hgt he₀ hsC3; omega
      have hR_eq : R = q + sA - 1 := by
        rcases (min_choice (q + sA - 1) ((mC - 2) * V + (sC - 2) + (V - 1)) : R = _ ∨ R = _) with hR1 | hR2
        · exact hR1
        · exfalso
          have h1 : (mC - 1 - c₀) * V = 2 := by
            have : (mC - 1 - c₀) * V + c₀ * V = (mC - 2) * V + V := by
              rw [← add_mul, show mC - 1 - c₀ + c₀ = mC - 1 by clear * - hc₀ hmC3; omega,
                ← add_one_mul, show mC - 2 + 1 = mC - 1 by omega]
            clear * - this hR2 hC0 hee hV4; omega
          have h2 : 1 ≤ mC - 1 - c₀ := by clear * - hc₀ hmC3; omega
          have := Nat.mul_le_mul h2 hV4; clear * - this h1; omega
      -- Now `R = q + sA - 1 = c₀ * V + sC - 1`, giving `(2 * V - 3) * (mC - c₀) = 8` vs `≥ 5 * 2 = 10`!
      have hp3 : p + 3 = (mC - c₀) * V := by
        have : (mC - c₀) * V + c₀ * V = mC * V := by rw [← add_mul, show mC - c₀ + c₀ = mC by omega]
        clear * - this hR_eq hC0 hee hCsum hd_eq hsC3; omega
      have hmB_rel : mB + 2 + (mC - c₀) = (mC - c₀) * V + a₀ := by
        clear * - hcard hp3 hcnt hee hsC3 hmC3 hc₀; omega
      have h8 : (2 * V - 3) * (mC - c₀) = 8 := by
        have h1 : 3 * mB + 6 + 3 * (mC - c₀) = 3 * ((mC - c₀) * V) + 3 * a₀ := by clear * - hmB_rel; omega
        have h2 : 3 * a₀ = c₀ * V + sC - 2 := by clear * - hB0 hC0 hee hsC3; omega
        have h3 : (mC - c₀) * V + c₀ * V = mC * V := by rw [← add_mul, show mC - c₀ + c₀ = mC by omega]
        have h4 : (2 * V - 3) * (mC - c₀) + 3 * (mC - c₀) = 2 * ((mC - c₀) * V) := by
          have ha : (2 * V - 3) * (mC - c₀) + 3 * (mC - c₀) = (2 * V) * (mC - c₀) := by
            rw [← add_mul, show 2 * V - 3 + 3 = 2 * V by omega]
          have hb : (2 * V) * (mC - c₀) = 2 * ((mC - c₀) * V) := by ring
          clear * - ha hb; omega
        clear * - h1 h2 h3 h4 hBsum hCsum hsC3; omega
      have h10 : 5 * 2 ≤ (2 * V - 3) * (mC - c₀) := Nat.mul_le_mul (by omega) (by omega)
      clear * - h8 h10; omega
    rcases h3_3A_tri3_d3 (f₁ := q) (f₂ := p) (sA := sA) (W := 3) (V := V)
      (mB := mB) (sB := 0) (mC := mC) (sC := sC) (u₁ := 1) (z₁ := 2)
      (w₁₂ := 2) (v₁₂ := 1) (a₁ := a₀ - 1) (b₁ := 0) (c₁ := c₀ - 1) (e₁ := e₀ + 2)
      (by omega) (by omega) (by clear * - hd_eq; omega) le_rfl (by omega) hmB3 hmC3
      (by clear * - hcard; omega) (by clear * - hBsum; omega) hCsum (Or.inl ⟨rfl, rfl⟩)
      (by omega) (by omega) le_rfl (by omega) (by omega) (by clear * - hV4; omega)
      (by clear * - hV4; omega) (by clear * - hV4; omega) (by omega) le_rfl (by omega) (by omega)
      (by clear * - hcnt ha₀1 hc₀1; omega)
      (by have : (c₀ - 1) * V + V = c₀ * V := h3_sub1_mul_add c₀ V hc₀1
          clear * - this hB0 hC0 ha₀1 hV4; omega)
      (by clear * - hB0 hq1_le_R ha₀1; omega)
      (by clear * - hB0 hR_le1 hd_eq ha₀1; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hfx]; exact Multiset.ext.mpr (fun u => by simp only [Multiset.count_cons]; ring), hfy, hfz, hxyz, htr⟩

/-- Combined `Z2` (`sB = 0, W = 3, 4 ≤ V, 3 ≤ sC, 1 ≤ sA`) solver. -/
private lemma h3_3A_sB0_W3_sCge3 {d p q sA V mB mC sC : ℕ}
    {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = Multiset.replicate mB 3 + Multiset.replicate 0 1)
    (hc_eq : c = Multiset.replicate mC V + Multiset.replicate sC 1)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p) (hsA1 : 1 ≤ sA)
    (hV4 : 4 ≤ V) (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC) (hsC3 : 3 ≤ sC)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + mC + sC = p + q)
    (hBsum : mB * 3 = d) (hCsum : mC * V + sC = d)
    (hbt : ¬(∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, b, c} ∧
      B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
      ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
      f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
      ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
      let sub (X : Multiset ℕ) f x y e r :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
       if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
       else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
      sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧
      ok (B - B1) g2 b1 b2 e2 (A.count 1 - s))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rw [ha_eq, hb_eq, hc_eq]
  by_cases hsA1e : sA = 1
  · subst hsA1e
    by_cases hbt_cond : 6 ≤ V ∧ q + 14 ≤ 3 * V
    · exact absurd hbt_cond (fun ⟨hV6, hqub⟩ =>
        h3_3A_bt_sB0_W3_sA1 ha_eq hb_eq hc_eq hq4 hqp hp7 hV6 hmB3 hmC3 hd_eq hcard hBsum hCsum hqub hbt)
    · exact h3_3A_sB0_W3_sA1_solve hq4 hqp hp7 hV4 hmB3 hmC3 hsC3 hd_eq hcard hBsum hCsum hbt_cond
  · exact h3_3A_sB0_W3_sAge2_solve hq4 hqp hp7 (by omega) hV4 hmB3 hmC3 hsC3 hd_eq hcard hBsum hCsum

/-- Master dispatcher for ALL `sB = 0 ∨ sC = 0` cases in `3A` (`H3.R1.H1`). -/
private lemma h3_3A_oneZero {d p q sA W V mB sB mC sC : ℕ}
    {a b c : Multiset ℕ}
    (ha_eq : a = p ::ₘ q ::ₘ 3 ::ₘ Multiset.replicate sA 1)
    (hb_eq : b = Multiset.replicate mB W + Multiset.replicate sB 1)
    (hc_eq : c = Multiset.replicate mC V + Multiset.replicate sC 1)
    (hq4 : 4 ≤ q) (hqp : q ≤ p) (hp7 : 7 ≤ p)
    (hW3 : 3 ≤ W) (hV3 : 3 ≤ V) (hWV7 : 7 ≤ W + V)
    (hmB3 : 3 ≤ mB) (hmC3 : 3 ≤ mC)
    (hd_eq : p + q + 3 + sA = d)
    (hcard : mB + sB + mC + sC = p + q)
    (hBsum : mB * W + sB = d) (hCsum : mC * V + sC = d)
    (h1s : (1 ≤ sA ∧ 1 ≤ sB) ∨ (1 ≤ sA ∧ 1 ≤ sC) ∨ (1 ≤ sB ∧ 1 ≤ sC))
    (h2s : 2 ≤ sA ∨ 2 ≤ sB ∨ 2 ≤ sC)
    (hzero : sB = 0 ∨ sC = 0)
    (hbt : ¬(∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, b, c} ∧
      B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
      ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
      f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
      ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
      let sub (X : Multiset ℕ) f x y e r :=
        (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
      let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
       if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
       else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
      sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧
      ok (B - B1) g2 b1 b2 e2 (A.count 1 - s))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcore : ∀ (W' V' mB' sB' mC' : ℕ) (b' c' : Multiset ℕ),
      b' = Multiset.replicate mB' W' + Multiset.replicate sB' 1 →
      c' = Multiset.replicate mC' V' + Multiset.replicate 0 1 →
      3 ≤ W' → 3 ≤ V' → 7 ≤ W' + V' → 3 ≤ mB' → 3 ≤ mC' → 1 ≤ sB' → 1 ≤ sA →
      (2 ≤ sA ∨ 2 ≤ sB') →
      mB' + sB' + mC' = p + q → mB' * W' + sB' = d → mC' * V' = d →
      ¬(∃ A B C B1 : Multiset ℕ, ({A, B, C} : Multiset (Multiset ℕ)) = {a, b', c'} ∧
        B1 ≤ B ∧ 1 ≤ B1.card ∧ B1.card < B.card ∧
        ∃ e1 ≤ 1, ∃ e2 ≤ 1, ∃ s ≤ A.count 1, ∃ t ≤ C.count 1, ∃ f1 ≥ 2, ∃ g2 ≥ 2,
        f1 + 1 + e1 + s = B1.sum ∧ g2 + 1 + e2 + t = d - B1.sum ∧ B1.card + C.card = f1 + 1 + e2 + t ∧
        ∃ b1 b2 k1 k2, 1 + e2 ≤ b1 ∧ 2 ≤ b2 ∧ 1 + e1 ≤ k1 ∧ 2 ≤ k2 ∧
        let sub (X : Multiset ℕ) f x y e r :=
          (if e = 0 then ({f + x, y + 1} : Multiset ℕ) else {f, x + 1, y + 1}) + Multiset.replicate r 1 ≤ X;
        let ok (M : Multiset ℕ) f x y e r := M.card = 1 ∨ (1 ∈ M ∨ 0 < r ∨ e = 0 ∧ x = 1) ∧
         if e = 0 then 3 ≤ f ∧ ∃ w ∈ M, 2 ≤ w ∧ 5 ≤ w + y
         else ((∃ w ∈ M, 3 ≤ w) ∨ 3 ≤ x ∧ 3 ≤ y) ∧ (x = 2 ∧ y = 2 → 2 ≤ (M.filter (3 ≤ ·)).card ∨ ∃ w ∈ M, 5 ≤ w);
        sub A f1 b1 b2 e1 s ∧ sub C g2 k1 k2 e2 t ∧ ok B1 f1 k1 k2 e1 (C.count 1 - t) ∧
        ok (B - B1) g2 b1 b2 e2 (A.count 1 - s)) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b' ∧ fullCycleType z = c' ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro W' V' mB' sB' mC' b' c' hb' hc' hW' hV' hWV' hmB' hmC' hsB1' hsA1' h2s' hcard' hBs' hCs' hbt'
    by_cases hsB1e : sB' = 1
    · subst hsB1e
      have hsA2 : 2 ≤ sA := by rcases h2s' with h | h <;> omega
      rw [ha_eq, hb', hc']
      exact h3_3A_sC0_sB1 hq4 hqp hp7 hsA2 hW' hV' hWV' hmB' hmC' hd_eq hcard' hBs' hCs'
    · by_cases hV3e : V' = 3
      · subst hV3e
        have hW4' : 4 ≤ W' := by omega
        by_cases hsB2e : sB' = 2
        · subst hsB2e
          have hsA2 : 2 ≤ sA := by
            by_contra hsA1; push Not at hsA1
            have hsA_eq : sA = 1 := by omega
            have ⟨hgB, hgC, _⟩ := h3_3A_golden (sA := 1) (W := W') (V := 3) (mB := mB') (sB := 2) (mC := mC') (sC := 0)
              hW' le_rfl (by rw [hsA_eq] at hd_eq; exact hd_eq)
              (by clear * - hcard'; omega) hBs' (by clear * - hCs'; omega)
            have h1 : 2 * ((W' - 1) * mB') = (2 * W' - 2) * mB' := by
              rw [← mul_assoc, show 2 * (W' - 1) = 2 * W' - 2 by omega]
            have h2 : (2 * W' - 3) * mB' + mB' = (2 * W' - 2) * mB' := by
              rw [← add_one_mul, show 2 * W' - 3 + 1 = 2 * W' - 2 by omega]
            have h3 : (2 * W' - 3) * mB' = 14 := by clear * - h1 h2 hgB hgC; omega
            have := Nat.mul_le_mul (show 5 ≤ 2 * W' - 3 by omega) hmB'; clear * - this h3; omega
          rw [ha_eq, hb', hc']
          exact h3_3A_sC0_sB_small hq4 hqp hp7 (by omega) hW' le_rfl hWV' hmB' hmC'
            le_rfl (by omega) (by omega) (fun _ => ⟨hsA2, rfl⟩) hd_eq hcard' hBs' hCs'
        · exact realizable_swap_bc (h3_3A_sB0_W3_sCge3 ha_eq hc' hb' hq4 hqp hp7 hsA1' hW4'
            hmC' hmB' (by omega) hd_eq (by clear * - hcard'; omega) hCs' hBs' (h3_bt_swap_bc hbt'))
      · have hV4' : 4 ≤ V' := by omega
        by_cases hsmall : sB' ≤ 3 ∨ (W' = 3 ∧ sB' = 4)
        · rw [ha_eq, hb', hc']
          exact h3_3A_sC0_sB_small hq4 hqp hp7 hsA1' hW' hV' hWV' hmB' hmC'
            (by omega) (by rcases hsmall with h | ⟨_, h⟩ <;> omega)
            (fun h4 => hsmall.elim (fun h => by omega) (fun h => h.1))
            (fun h3 => by omega) hd_eq hcard' hBs' hCs'
        · rw [ha_eq, hb', hc']
          exact h3_3A_sC0_sB_ge4_main hq4 hqp hp7 hsA1' hW' hV4' hmB' hmC' (by omega)
            (by
              push Not at hsmall
              by_cases hW4 : 4 ≤ W'
              · exact Or.inl hW4
              · exact Or.inr (by omega))
            hd_eq hcard' hBs' hCs'
  rcases hzero with hsB0 | hsC0
  · subst hsB0
    have hsA1 : 1 ≤ sA := by rcases h1s with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hsC1 : 1 ≤ sC := by rcases h1s with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have h2s' : 2 ≤ sA ∨ 2 ≤ sC := by
      rcases h2s with h | h | h
      · exact Or.inl h
      · omega
      · exact Or.inr h
    exact realizable_swap_bc (hcore V W mC sC mB c b hc_eq hb_eq hV3 hW3 (by omega) hmC3 hmB3
      hsC1 hsA1 h2s' (by clear * - hcard; omega) hCsum (by clear * - hBsum; omega) (h3_bt_swap_bc hbt))
  · subst hsC0
    have hsA1 : 1 ≤ sA := by rcases h1s with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    have hsB1 : 1 ≤ sB := by rcases h1s with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have h2s' : 2 ≤ sA ∨ 2 ≤ sB := by
      rcases h2s with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · omega
    exact hcore W V mB sB mC b c hb_eq hc_eq hW3 hV3 hWV7 hmB3 hmC3
      hsB1 hsA1 h2s' (by clear * - hcard; omega) hBsum (by clear * - hCsum; omega) hbt


/-! ## Final Dispatcher for `H3.R1.H1` (`3A`, both `const+1`) -/

private lemma h3_decomp_const1 {d : ℕ} {b : Multiset ℕ}
    (hb : Branch d b)
    (hr2 : 3 ≤ (b.filter (2 ≤ ·)).card)
    (hr3 : 2 ≤ (b.filter (3 ≤ ·)).card)
    (hc1 : ∃ W, ∀ x ∈ b, x = 1 ∨ x = W) :
    ∃ W mB sB : ℕ, 3 ≤ W ∧ 3 ≤ mB ∧
      b = Multiset.replicate mB W + Multiset.replicate sB 1 ∧
      mB * W + sB = d ∧ b.count 1 = sB ∧ b.card = mB + sB := by
  rcases hc1 with ⟨W, hW⟩
  have hW3 : 3 ≤ W := by
    have hne : b.filter (3 ≤ ·) ≠ 0 := fun h => by rw [h] at hr3; simp at hr3
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    rcases Multiset.mem_filter.mp hx with ⟨hxb, hx3⟩
    rcases hW x hxb with rfl | rfl <;> omega
  set mB := b.count W
  set sB := b.count 1
  have hbeq : b = Multiset.replicate mB W + Multiset.replicate sB 1 := by
    apply Multiset.ext.mpr; intro x
    simp only [mB, sB, Multiset.count_add, Multiset.count_replicate]
    by_cases h1 : x = 1
    · subst h1; simp [show W ≠ 1 by omega]
    · by_cases hWx : x = W
      · subst hWx; simp [Ne.symm h1]
      · have hxnot : x ∉ b := fun h => by rcases hW x h with rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hxnot, Ne.symm h1, Ne.symm hWx]
  have hfil2 : b.filter (2 ≤ ·) = Multiset.replicate mB W := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.count_filter]
    conv_lhs => rw [hbeq]
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  have hmB3 : 3 ≤ mB := by
    have := congrArg Multiset.card hfil2
    simp only [Multiset.card_replicate] at this
    omega
  have hsum : mB * W + sB = d := by
    have := congrArg Multiset.sum hbeq
    rw [hb.2.1] at this
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    exact this.symm
  have hcard : b.card = mB + sB := by
    have := congrArg Multiset.card hbeq
    simp only [Multiset.card_add, Multiset.card_replicate] at this
    exact this
  exact ⟨W, mB, sB, hW3, hmB3, hbeq, hsum, rfl, hcard⟩

private lemma solution_impl :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro d _hd a b c
  dsimp only
  intro hall hr2 hcards h1s h2s _ho2 hbt h2not h3in hc3 hnot3 hnot6 hbc1 hcc1 hsplit
  have ha_br : Branch d a := (hall a (by simp)).1
  have hb_all := hall b (by simp)
  have hc_all := hall c (by simp)
  rcases h3_decomp_a ha_br hr2 h2not h3in hc3 hnot6 with ⟨p, q, sA, hq4, hqp, hp7, ha_eq, hd_eq, ha1⟩
  rcases h3_decomp_const1 hb_all.1 hb_all.2.1 hb_all.2.2 hbc1 with ⟨W, mB, sB, hW3, hmB3, hb_eq, hBsum, hb1, hbcard⟩
  rcases h3_decomp_const1 hc_all.1 hc_all.2.1 hc_all.2.2 hcc1 with ⟨V, mC, sC, hV3, hmC3, hc_eq, hCsum, hc1, hccard⟩
  have ha_card : a.card = 3 + sA := by
    rw [ha_eq]; simp only [Multiset.card_cons, Multiset.card_replicate]; omega
  have hcard : mB + sB + mC + sC = p + q := by clear * - hcards ha_card hbcard hccard hd_eq; omega
  have hWV7 : 7 ≤ W + V := by
    by_contra hlt
    have hW3e : W = 3 := by omega
    have hV3e : V = 3 := by omega
    apply hnot3
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rw [hb_eq, hW3e] at hx
      rcases Multiset.mem_add.mp hx with h | h
      · rw [Multiset.eq_of_mem_replicate h]
      · rw [Multiset.eq_of_mem_replicate h]; omega
    · rw [hc_eq, hV3e] at hy
      rcases Multiset.mem_add.mp hy with h | h
      · rw [Multiset.eq_of_mem_replicate h]
      · rw [Multiset.eq_of_mem_replicate h]; omega
  have h1s' : (1 ≤ sA ∧ 1 ≤ sB) ∨ (1 ≤ sA ∧ 1 ≤ sC) ∨ (1 ≤ sB ∧ 1 ≤ sC) := by
    rcases h1s with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨ha1 ▸ Multiset.count_pos.mpr h1, hb1 ▸ Multiset.count_pos.mpr h2⟩
    · right; left; exact ⟨ha1 ▸ Multiset.count_pos.mpr h1, hc1 ▸ Multiset.count_pos.mpr h2⟩
    · right; right; exact ⟨hb1 ▸ Multiset.count_pos.mpr h1, hc1 ▸ Multiset.count_pos.mpr h2⟩
  have h2s' : 2 ≤ sA ∨ 2 ≤ sB ∨ 2 ≤ sC := by
    rcases h2s with h | h | h
    · left; exact ha1 ▸ h
    · right; left; exact hb1 ▸ h
    · right; right; exact hc1 ▸ h
  have hzero : sB = 0 ∨ sC = 0 := by
    rcases hsplit with hnb | hnc
    · left; rw [← hb1]; exact Multiset.count_eq_zero.mpr hnb
    · right; rw [← hc1]; exact Multiset.count_eq_zero.mpr hnc
  exact h3_3A_oneZero ha_eq hb_eq hc_eq hq4 hqp hp7 hW3 hV3 hWV7 hmB3 hmC3 hd_eq hcard hBsum hCsum
    h1s' h2s' hzero hbt

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2.solution_impl
