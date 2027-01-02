import OMAStatements.S_mo_212761_c2

namespace OMA.P_mo_212761_c2

open Finset OMA.S_mo_212761_c2

/-- Transitivity of `Equiv.Perm α` on ordered pairs of distinct elements. -/
private lemma exists_perm_pair {α : Type*} [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ : Equiv.Perm α, τ a = c ∧ τ b = d := by
  let τ₁ : Equiv.Perm α := Equiv.swap a c
  have h1 : τ₁ a = c := Equiv.swap_apply_left a c
  have hne : τ₁ b ≠ c := by
    intro heq
    exact hab (τ₁.injective (h1.trans heq.symm))
  let τ₂ : Equiv.Perm α := Equiv.swap (τ₁ b) d
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · change τ₂ (τ₁ a) = c
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hcd
  · change τ₂ (τ₁ b) = d
    exact Equiv.swap_apply_left (τ₁ b) d

/-- For any two distinct elements `a ≠ b` and any two distinct targets `c ≠ d`, the number of
permutations sending `(a, b) ↦ (c, d)` is independent of `(c, d)`. -/
private lemma card_fiber_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a b c₁ d₁ c₂ d₂ : α} (hab : a ≠ b) (h1 : c₁ ≠ d₁) (h2 : c₂ ≠ d₂) :
    (Finset.univ.filter (fun σ : Equiv.Perm α => σ a = c₁ ∧ σ b = d₁)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm α => σ a = c₂ ∧ σ b = d₂)).card := by
  obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_pair h1 h2
  refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact ⟨by simp [hσ.1, hτ1], by simp [hσ.2, hτ2]⟩
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    refine ⟨τ⁻¹ * σ, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by simp [hσ.1, ← hτ1], by simp [hσ.2, ← hτ2]⟩

/-- Every fiber of `σ ↦ (σ a, σ b)` over a pair `c ≠ d` has size
`|Perm α| / (|α| * (|α| - 1))` (expressed multiplicatively). -/
private lemma card_fiber_mul {α : Type*} [Fintype α] [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    (Fintype.card α * (Fintype.card α - 1)) *
      (Finset.univ.filter (fun σ : Equiv.Perm α => σ a = c ∧ σ b = d)).card =
      Fintype.card (Equiv.Perm α) := by
  let D : Finset (α × α) := Finset.univ.filter (fun p : α × α => p.1 ≠ p.2)
  have hDcard : D.card = Fintype.card α * (Fintype.card α - 1) := by
    rw [card_filter]
    have hsum : ∑ p : α × α, (if p.1 ≠ p.2 then 1 else 0) =
        ∑ x : α, (Finset.univ.filter (fun y : α => x ≠ y)).card := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [card_filter]
    rw [hsum]
    have hrow : ∀ x : α, (Finset.univ.filter (fun y : α => x ≠ y)).card = Fintype.card α - 1 := by
      intro x
      have : Finset.univ.filter (fun y : α => x ≠ y) = Finset.univ.erase x := by
        ext y; simp [ne_comm]
      rw [this, card_erase_of_mem (mem_univ x), card_univ]
    simp [hrow]
  rw [← hDcard]
  have hpart : Fintype.card (Equiv.Perm α) =
      ∑ p ∈ D, (Finset.univ.filter (fun σ : Equiv.Perm α => σ a = p.1 ∧ σ b = p.2)).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, D]
      exact ⟨fun _ => ⟨(σ a, σ b), σ.injective.ne hab, rfl, rfl⟩, fun _ => trivial⟩
    · intro p _ q _ hpq
      simp only [Function.onFun, Finset.disjoint_left]
      intro σ hp hq
      simp only [mem_filter, mem_univ, true_and] at hp hq
      exact hpq (Prod.ext (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2))
  rw [hpart]
  have hconst : ∀ p ∈ D,
      (Finset.univ.filter (fun σ : Equiv.Perm α => σ a = p.1 ∧ σ b = p.2)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm α => σ a = c ∧ σ b = d)).card := by
    intro p hp
    simp only [D, mem_filter, mem_univ, true_and] at hp
    exact card_fiber_eq hab hp hcd
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]

/-- The number of ordered pairs of distinct half-edges `(s, t)` with `c (ends e s) = c (ends e t)`
equals `∑ u, ∑ v, if c u = c v then d(u) * (if u = v then d(v) - 1 else d(v)) else 0`. -/
private lemma count_same_comm_pairs {n m k : ℕ}
    (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k) :
    ((Finset.univ.filter fun p : (Fin m × Bool) × (Fin m × Bool) =>
      p.1 ≠ p.2 ∧ c (ends e p.1) = c (ends e p.2)).card : ℚ) =
      ∑ u : Fin n, ∑ v : Fin n,
        if c u = c v then
          (degree e u : ℚ) * (if u = v then (degree e v : ℚ) - 1 else (degree e v : ℚ))
        else 0 := by
  let S : Finset ((Fin m × Bool) × (Fin m × Bool)) :=
    Finset.univ.filter fun p => p.1 ≠ p.2 ∧ c (ends e p.1) = c (ends e p.2)
  have hpart : (S.card : ℚ) =
      ∑ u : Fin n, ∑ v : Fin n,
        ((S.filter fun p => ends e p.1 = u ∧ ends e p.2 = v).card : ℚ) := by
    norm_cast
    have h1 : S.card = ∑ uv : Fin n × Fin n,
        (S.filter fun p => (ends e p.1, ends e p.2) = uv).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hp => ⟨(ends e p.1, ends e p.2), hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
      · intro x _ y _ hxy
        simp only [Function.onFun, Finset.disjoint_left]
        intro p hx hy
        simp only [mem_filter] at hx hy
        exact hxy (hx.2.symm.trans hy.2)
    rw [h1, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    congr 1
    ext p
    simp [Prod.ext_iff]
  rw [hpart]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases hc : c u = c v
  · rw [if_pos hc]
    have hflt : S.filter (fun p => ends e p.1 = u ∧ ends e p.2 = v) =
        ((Finset.univ.filter fun s => ends e s = u) ×ˢ
          (Finset.univ.filter fun t => ends e t = v)).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨s, t⟩
      simp only [S, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨⟨hne, _⟩, hu, hv⟩; exact ⟨⟨hu, hv⟩, hne⟩
      · rintro ⟨⟨hu, hv⟩, hne⟩; exact ⟨⟨hne, hu ▸ hv ▸ hc⟩, hu, hv⟩
    rw [hflt]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl]
      set A := Finset.univ.filter (fun s : Fin m × Bool => ends e s = u)
      have hcard : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card = A.card * (A.card - 1) := by
        rw [card_filter, sum_product]
        have hrow : ∀ s ∈ A, (∑ t ∈ A, if s ≠ t then 1 else 0) = A.card - 1 := fun s hs => by
          rw [← card_filter]
          have : A.filter (fun t => s ≠ t) = A.erase s := by ext t; simp [ne_comm, and_comm]
          rw [this, card_erase_of_mem hs]
        rw [sum_congr rfl hrow, sum_const, smul_eq_mul]
      rw [hcard]
      change ((A.card * (A.card - 1) : ℕ) : ℚ) = (A.card : ℚ) * ((A.card : ℚ) - 1)
      rcases Nat.eq_zero_or_pos A.card with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
    · rw [if_neg huv]
      have hsub : ((Finset.univ.filter fun s => ends e s = u) ×ˢ
          (Finset.univ.filter fun t => ends e t = v)).filter (fun p => p.1 ≠ p.2) =
          (Finset.univ.filter fun s => ends e s = u) ×ˢ
            (Finset.univ.filter fun t => ends e t = v) := by
        rw [filter_eq_self]
        rintro ⟨s, t⟩ hst heq
        simp only [mem_product, mem_filter, mem_univ, true_and] at hst
        exact huv (hst.1.symm.trans (congrArg (ends e) heq ▸ hst.2))
      rw [hsub, card_product, Nat.cast_mul]
      rfl
  · rw [if_neg hc]
    have hemp : S.filter (fun p => ends e p.1 = u ∧ ends e p.2 = v) = ∅ := by
      ext ⟨s, t⟩
      simp only [S, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨⟨_, hce⟩, hu, hv⟩
      exact hc (hu ▸ hv ▸ hce)
    simp [hemp]

/-- Main identity: `expected e c = expectedFormula e c` for `0 < m`. -/
private lemma expected_eq {n m k : ℕ} (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k)
    (hm : 0 < m) : expected e c = expectedFormula e c := by
  unfold expected expectedFormula fraction
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2m1Q : (2 * (m : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hPcard : (Fintype.card (Equiv.Perm (Fin m × Bool)) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- Rewrite sum of fractions
  have hsum_frac :
      ∑ σ : Equiv.Perm (Fin m × Bool),
        ((Finset.univ.filter fun i : Fin m =>
          c (ends e (σ (i, false))) = c (ends e (σ (i, true)))).card : ℚ) / (m : ℚ) =
      (∑ i : Fin m, ∑ σ : Equiv.Perm (Fin m × Bool),
        if c (ends e (σ (i, false))) = c (ends e (σ (i, true))) then (1 : ℚ) else 0) / (m : ℚ) := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    simp [Finset.sum_boole]
  rw [hsum_frac]
  -- Evaluate inner sum for each i : Fin m
  have hinner : ∀ i : Fin m,
      (∑ σ : Equiv.Perm (Fin m × Bool),
        if c (ends e (σ (i, false))) = c (ends e (σ (i, true))) then (1 : ℚ) else 0) =
      (Fintype.card (Equiv.Perm (Fin m × Bool)) : ℚ) / (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) *
        ((Finset.univ.filter fun p : (Fin m × Bool) × (Fin m × Bool) =>
          p.1 ≠ p.2 ∧ c (ends e p.1) = c (ends e p.2)).card : ℚ) := fun i => by
    have hab : (i, false) ≠ (i, true) := by simp
    let S := Finset.univ.filter fun p : (Fin m × Bool) × (Fin m × Bool) =>
      p.1 ≠ p.2 ∧ c (ends e p.1) = c (ends e p.2)
    have hcount : (∑ σ : Equiv.Perm (Fin m × Bool),
        if c (ends e (σ (i, false))) = c (ends e (σ (i, true))) then (1 : ℚ) else 0) =
        ∑ p ∈ S, ((Finset.univ.filter fun σ : Equiv.Perm (Fin m × Bool) =>
          σ (i, false) = p.1 ∧ σ (i, true) = p.2).card : ℚ) := by
      rw [← Nat.cast_sum]
      have hL : (∑ σ : Equiv.Perm (Fin m × Bool),
          if c (ends e (σ (i, false))) = c (ends e (σ (i, true))) then (1 : ℚ) else 0) =
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin m × Bool) =>
            c (ends e (σ (i, false))) = c (ends e (σ (i, true)))).card : ℚ) := by
        simp [Finset.sum_boole]
      rw [hL]
      congr 1
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, S]
        constructor
        · intro h
          exact ⟨(σ (i, false), σ (i, true)), ⟨σ.injective.ne hab, h⟩, rfl, rfl⟩
        · rintro ⟨p, ⟨_, hce⟩, h1, h2⟩
          rwa [h1, h2]
      · intro p _ q _ hpq
        simp only [Function.onFun, Finset.disjoint_left]
        intro σ hp hq
        simp only [mem_filter, mem_univ, true_and] at hp hq
        exact hpq (Prod.ext (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2))
    rw [hcount]
    have hfib : ∀ p ∈ S,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin m × Bool) =>
          σ (i, false) = p.1 ∧ σ (i, true) = p.2).card : ℚ) =
        (Fintype.card (Equiv.Perm (Fin m × Bool)) : ℚ) / (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) := by
      intro p hp
      simp only [S, mem_filter, mem_univ, true_and] at hp
      have hmul := card_fiber_mul (α := Fin m × Bool) hab hp.1
      have hcard : Fintype.card (Fin m × Bool) = 2 * m := by
        simp [Fintype.card_prod, mul_comm]
      rw [hcard] at hmul
      have hmulQ : (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) *
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin m × Bool) =>
            σ (i, false) = p.1 ∧ σ (i, true) = p.2).card : ℚ) =
          (Fintype.card (Equiv.Perm (Fin m × Bool)) : ℚ) := by
        have h1 : 1 ≤ 2 * m := by omega
        have hcast : (((2 * m * (2 * m - 1)) : ℕ) : ℚ) = 2 * (m : ℚ) * (2 * (m : ℚ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub h1]
          push_cast
          rfl
        rw [← hcast, ← Nat.cast_mul]
        exact_mod_cast hmul
      rw [eq_div_iff (by positivity : (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) ≠ 0)]
      linarith
    rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_congr rfl (fun i _ => hinner i), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [count_same_comm_pairs e c]
  have hdiv :
      (∑ u : Fin n, ∑ v : Fin n,
        if c u = c v then
          (degree e u : ℚ) * (if u = v then (degree e v : ℚ) - 1 else (degree e v : ℚ)) /
            (2 * (m : ℚ) - 1)
        else 0) =
      (∑ u : Fin n, ∑ v : Fin n,
        if c u = c v then
          (degree e u : ℚ) * (if u = v then (degree e v : ℚ) - 1 else (degree e v : ℚ))
        else 0) / (2 * (m : ℚ) - 1) := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hdiv]
  field_simp

end OMA.P_mo_212761_c2

theorem OMA.solution : type_of% @OMA.S_mo_212761_c2.main := by
  intro n m k e c hm
  rw [OMA.P_mo_212761_c2.expected_eq e c hm]
