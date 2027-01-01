import OMAStatements.S_arxiv_2407_10190_c2

namespace OMA.P_arxiv_2407_10190_c2

open OMA.S_arxiv_2407_10190_c2 Ordinal
open scoped Classical

universe u

/-! ### Part 1: Ordinal arithmetic, `IsMultiple`, `lastExp`, and `omegaTower` -/

lemma opow_omega_pos (δ : Ordinal.{u}) : (0 : Ordinal.{u}) < ω ^ δ :=
  opow_pos δ omega0_pos

lemma opow_omega_ne_zero (δ : Ordinal.{u}) : (ω ^ δ : Ordinal.{u}) ≠ 0 :=
  (opow_omega_pos δ).ne'

lemma exists_sub_of_le {a b : Ordinal.{u}} (h : a ≤ b) : ∃ c : Ordinal.{u}, b = a + c :=
  ⟨b - a, (Ordinal.add_sub_cancel_of_le h).symm⟩

lemma exists_pos_sub_of_lt {a b : Ordinal.{u}} (h : a < b) :
    ∃ c : Ordinal.{u}, 0 < c ∧ b = a + c := by
  refine ⟨b - a, ?_, (Ordinal.add_sub_cancel_of_le h.le).symm⟩
  by_contra hle; push Not at hle
  have hz : b - a = 0 := nonpos_iff_eq_zero.mp hle
  have hb : b = a := by simpa [hz] using (Ordinal.add_sub_cancel_of_le h.le).symm
  exact h.ne hb.symm

lemma ord_natCast_mul (m n : ℕ) : ((m * n : ℕ) : Ordinal.{u}) = (m : Ordinal.{u}) * (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

lemma ord_le_add_left (a b : Ordinal.{u}) : b ≤ a + b := by
  have h := add_le_add_left (bot_le : (⊥ : Ordinal.{u}) ≤ a) b; rw [Ordinal.bot_eq_zero, zero_add] at h; exact h

lemma ord_le_add_right (a b : Ordinal.{u}) : a ≤ a + b := by
  have h := add_le_add_right (bot_le : (⊥ : Ordinal.{u}) ≤ b) a; rw [Ordinal.bot_eq_zero, add_zero] at h; exact h

lemma ord_mul_left_cancel {a b c : Ordinal.{u}} (ha : 0 < a) (h : a * b = a * c) : b = c := by
  rcases lt_trichotomy b c with hlt | rfl | hgt
  · exact absurd h (mul_lt_mul_of_pos_left hlt ha).ne
  · rfl
  · exact absurd h.symm (mul_lt_mul_of_pos_left hgt ha).ne

lemma ord_mul_lt_mul_iff_left {a b c : Ordinal.{u}} (ha : 0 < a) : a * b < a * c ↔ b < c := by
  constructor
  · intro h; by_contra hge; push Not at hge
    exact h.not_ge (mul_le_mul_right hge a)
  · intro h; exact mul_lt_mul_of_pos_left h ha

lemma ord_mul_le_mul_iff_left {a b c : Ordinal.{u}} (ha : 0 < a) : a * b ≤ a * c ↔ b ≤ c := by
  constructor
  · intro h; by_contra hgt; push Not at hgt
    exact h.not_gt (mul_lt_mul_of_pos_left hgt ha)
  · intro h; exact mul_le_mul_right h a

lemma ord_isSuccLimit_sub {a b : Ordinal.{u}} (hlim : Order.IsSuccLimit b) (hlt : a < b) :
    ∃ c : Ordinal.{u}, b = a + c ∧ Order.IsSuccLimit c := by
  obtain ⟨c, hc⟩ := exists_sub_of_le hlt.le
  refine ⟨c, hc, ?_⟩
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨fun h0 => hlt.ne (by simpa [h0] using hc.symm), ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro x hx
  have h1 : a + x < b := by rw [hc]; exact (add_lt_add_iff_left a).mpr hx
  have h2 := hlim.succ_lt h1
  rw [Order.succ_eq_add_one, add_assoc, hc] at h2
  have h3 := (add_lt_add_iff_left a).mp h2
  rwa [← Order.succ_eq_add_one] at h3

lemma ord_eq_succ_of_not_isSuccLimit {a : Ordinal.{u}} (ha : 0 < a) (h : ¬ Order.IsSuccLimit a) :
    ∃ b : Ordinal.{u}, a = b + 1 := by
  rw [Ordinal.isSuccLimit_iff] at h
  have hnp : ¬ Order.IsSuccPrelimit a := fun hp => h ⟨ha.ne', hp⟩
  rw [Order.isSuccPrelimit_iff_succ_lt] at hnp
  push Not at hnp
  obtain ⟨b, hb_lt, hb_ge⟩ := hnp
  refine ⟨b, le_antisymm ?_ ?_⟩
  · rwa [← Order.succ_eq_add_one]
  · rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hb_lt

lemma add_opow_absorb {a b : Ordinal.{u}} (h : a < ω ^ b) : a + ω ^ b = ω ^ b :=
  (isPrincipal_add_omega0_opow b).add_eq_right h

lemma add_opow_mul_absorb {a b c : Ordinal.{u}} (hc : 0 < c) (h : a < ω ^ b) :
    a + ω ^ b * c = ω ^ b * c := by
  obtain ⟨c', hc'⟩ := exists_sub_of_le (Order.one_le_iff_pos.mpr hc)
  rw [hc', mul_add, mul_one, ← add_assoc, add_opow_absorb h]

lemma natCast_mul_omega0_eq {n : ℕ} (hn : 0 < n) : (n : Ordinal.{u}) * ω = ω := by
  refine le_antisymm ?_ ?_
  · rw [mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
    intro x hx
    obtain ⟨k, hk⟩ := lt_omega0.mp hx
    rw [hk, ← ord_natCast_mul]
    exact (natCast_lt_omega0 (n * k)).le
  · have hn1 : (1 : Ordinal.{u}) ≤ (n : Ordinal.{u}) := by exact_mod_cast hn
    simpa [one_mul] using mul_le_mul_left hn1 ω

lemma omega_opow_mul_nat_mul_omega {b : Ordinal.{u}} {n : ℕ} (hn : 0 < n) :
    (ω ^ b * n) * ω = ω ^ (b + 1) := by
  rw [opow_add_one, mul_assoc, natCast_mul_omega0_eq hn]

lemma omega_opow_mul_nat_mul_opow {b δ : Ordinal.{u}} {n : ℕ} (hn : 0 < n) (hδ : 0 < δ) :
    (ω ^ b * n) * ω ^ δ = ω ^ (b + δ) := by
  obtain ⟨δ', hδ'⟩ := exists_sub_of_le (Order.one_le_iff_pos.mpr hδ)
  calc (ω ^ b * n) * ω ^ δ
      = ((ω ^ b * n) * ω) * ω ^ δ' := by rw [hδ', opow_add, opow_one]; simp only [mul_assoc]
    _ = ω ^ (b + 1) * ω ^ δ' := by rw [omega_opow_mul_nat_mul_omega hn]
    _ = ω ^ (b + (1 + δ')) := by rw [← opow_add, add_assoc]
    _ = ω ^ (b + δ) := by rw [← hδ']

lemma mul_omega0_eq_opow_log_succ {p : Ordinal.{u}} (hp : 0 < p) :
    p * ω = ω ^ (log ω p + 1) := by
  have h1 : ω ^ log ω p ≤ p := opow_log_le_self ω hp.ne'
  have h2 : p < ω ^ log ω p * ω := by
    rw [← opow_add_one]
    simpa [Order.succ_eq_add_one] using lt_opow_succ_log_self one_lt_omega0 p
  have hdiv : p / ω ^ log ω p < ω := (lt_mul_iff_div_lt (opow_omega_ne_zero _)).mp h2
  obtain ⟨k, hk⟩ := lt_omega0.mp hdiv
  have hle : p ≤ ω ^ log ω p * (k + 1 : ℕ) := by
    have hd := div_add_mod p (ω ^ log ω p)
    have hrm : p % ω ^ log ω p < ω ^ log ω p := mod_lt p (opow_omega_ne_zero _)
    rw [hk] at hd
    calc p = ω ^ log ω p * k + p % ω ^ log ω p := hd.symm
      _ ≤ ω ^ log ω p * k + ω ^ log ω p := by gcongr
      _ = ω ^ log ω p * (k + 1 : ℕ) := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  refine le_antisymm ?_ ?_
  · calc p * ω ≤ (ω ^ log ω p * (k + 1 : ℕ)) * ω := by gcongr
      _ = ω ^ (log ω p + 1) := omega_opow_mul_nat_mul_omega (Nat.succ_pos k)
  · calc ω ^ (log ω p + 1) = ω ^ log ω p * ω := opow_add_one _ _
      _ ≤ p * ω := by gcongr

lemma exists_nat_mul_add_of_pos {p : Ordinal.{u}} (hp : 0 < p) :
    ∃ (n : ℕ) (r : Ordinal.{u}), 0 < n ∧ r < ω ^ log ω p ∧ p = ω ^ log ω p * n + r := by
  have h1 : ω ^ log ω p ≤ p := opow_log_le_self ω hp.ne'
  have h2 : p < ω ^ log ω p * ω := by
    rw [← opow_add_one]
    simpa [Order.succ_eq_add_one] using lt_opow_succ_log_self one_lt_omega0 p
  have hdiv : p / ω ^ log ω p < ω := (lt_mul_iff_div_lt (opow_omega_ne_zero _)).mp h2
  obtain ⟨n, hn⟩ := lt_omega0.mp hdiv
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
    subst hn0
    have hd := div_add_mod p (ω ^ log ω p)
    rw [hn] at hd
    simp only [Nat.cast_zero, mul_zero, zero_add] at hd
    have hrm := mod_lt p (opow_omega_ne_zero (log ω p))
    rw [hd] at hrm
    exact hrm.not_ge h1
  refine ⟨n, p % ω ^ log ω p, hn_pos, mod_lt p (opow_omega_ne_zero _), ?_⟩
  have hd := div_add_mod p (ω ^ log ω p)
  rw [hn] at hd
  exact hd.symm

lemma exists_add_omega_opow_of_pos' {α : Ordinal.{u}} (hα : 0 < α) :
    ∃ γ δ : Ordinal.{u}, α = γ + ω ^ δ := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let d := log ω α
    obtain ⟨n, r, hn, hr, hαeq⟩ := exists_nat_mul_add_of_pos hα
    by_cases hr0 : r = 0
    · refine ⟨ω ^ d * (n - 1 : ℕ), d, ?_⟩
      rw [hαeq, hr0, add_zero]
      have : (n : Ordinal.{u}) = ((n - 1 : ℕ) : Ordinal.{u}) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hn).symm
      rw [this, mul_add, mul_one]
    · have hr_lt : r < α := by
        have hpos : 0 < ω ^ d * n := mul_pos (opow_omega_pos d) (by exact_mod_cast hn)
        calc r < ω ^ d := hr
          _ ≤ ω ^ d * n := by
              have hn1 : (1 : Ordinal.{u}) ≤ n := by exact_mod_cast hn
              simpa [mul_one] using mul_le_mul_right hn1 (ω ^ d)
          _ ≤ ω ^ d * n + r := le_self_add
          _ = α := hαeq.symm
      obtain ⟨γ, δ, hγδ⟩ := ih r hr_lt (pos_iff_ne_zero.mpr hr0)
      exact ⟨ω ^ d * n + γ, δ, by rw [hαeq, hγδ, add_assoc]⟩

lemma add_opow_isMultiple_iff {α β : Ordinal.{u}} (h : ∃ γ : Ordinal.{u}, α = γ + ω ^ β)
    (η : Ordinal.{u}) : IsMultiple α (ω ^ η) ↔ η ≤ β := by
  obtain ⟨γ, rfl⟩ := h
  constructor
  · rintro ⟨ξ, hξ, heq⟩
    by_contra hlt; push Not at hlt
    have hβ1 : β + 1 ≤ η := Order.add_one_le_of_lt hlt
    obtain ⟨t, ht⟩ := exists_sub_of_le hβ1
    let ζ := ω ^ t * ξ
    have hζ_pos : 0 < ζ := mul_pos (opow_omega_pos t) hξ
    have hζ_eq : γ + ω ^ β = ω ^ (β + 1) * ζ := by
      calc γ + ω ^ β = ω ^ η * ξ := heq
        _ = ω ^ (β + 1 + t) * ξ := by rw [← ht]
        _ = ω ^ (β + 1) * ζ := by rw [opow_add, mul_assoc]
    have hd := div_add_mod γ (ω ^ β)
    have hrm : γ % ω ^ β < ω ^ β := mod_lt γ (opow_omega_ne_zero β)
    have hlhs : γ + ω ^ β = ω ^ β * (γ / ω ^ β + 1) := by
      calc γ + ω ^ β = ω ^ β * (γ / ω ^ β) + (γ % ω ^ β + ω ^ β) := by rw [← add_assoc, hd]
        _ = ω ^ β * (γ / ω ^ β) + ω ^ β := by rw [add_opow_absorb hrm]
        _ = ω ^ β * (γ / ω ^ β + 1) := by rw [mul_add, mul_one]
    have hrhs : ω ^ (β + 1) * ζ = ω ^ β * (ω * ζ) := by rw [opow_add_one, mul_assoc]
    have hcancel : γ / ω ^ β + 1 = ω * ζ :=
      ord_mul_left_cancel (opow_omega_pos β) (hlhs.symm.trans (hζ_eq.trans hrhs))
    have hlim : Order.IsSuccLimit (ω * ζ) := isSuccLimit_mul_left isSuccLimit_omega0 hζ_pos
    rw [← hcancel] at hlim
    exact Order.not_isSuccLimit_succ _ hlim
  · intro hηβ
    obtain ⟨δ, hδ⟩ := exists_sub_of_le hηβ
    have hd := div_add_mod γ (ω ^ η)
    have hrm : γ % ω ^ η < ω ^ η := mod_lt γ (opow_omega_ne_zero η)
    refine ⟨γ / ω ^ η + ω ^ δ, lt_of_lt_of_le (opow_omega_pos δ) (ord_le_add_left _ _), ?_⟩
    calc γ + ω ^ β
        = ω ^ η * (γ / ω ^ η) + (γ % ω ^ η + ω ^ η * ω ^ δ) := by
          rw [← add_assoc, hd, hδ, opow_add]
      _ = ω ^ η * (γ / ω ^ η) + ω ^ η * ω ^ δ := by
          rw [add_opow_mul_absorb (opow_omega_pos δ) hrm]
      _ = ω ^ η * (γ / ω ^ η + ω ^ δ) := by rw [mul_add]

lemma isMultiple_opow_iff_parent (α β : Ordinal.{u}) :
    IsMultiple α (ω ^ β) ↔ ∃ γ δ : Ordinal.{u}, α = γ + ω ^ δ ∧ β ≤ δ := by
  constructor
  · intro h
    have hα : 0 < α := by
      obtain ⟨ξ, hξ, rfl⟩ := h
      exact mul_pos (opow_omega_pos β) hξ
    obtain ⟨γ, δ, hγδ⟩ := exists_add_omega_opow_of_pos' hα
    exact ⟨γ, δ, hγδ, (add_opow_isMultiple_iff ⟨γ, hγδ⟩ β).mp h⟩
  · rintro ⟨γ, δ, rfl, hβδ⟩
    exact (add_opow_isMultiple_iff ⟨γ, rfl⟩ β).mpr hβδ

lemma isMultiple_add_iff_parent (α₁ α₂ β : Ordinal.{u}) (hα₂ : 0 < α₂) :
    IsMultiple (α₁ + α₂) (ω ^ β) ↔ IsMultiple α₂ (ω ^ β) := by
  obtain ⟨γ, δ, hγδ⟩ := exists_add_omega_opow_of_pos' hα₂
  rw [isMultiple_opow_iff_parent α₂ β, isMultiple_opow_iff_parent (α₁ + α₂) β]
  constructor
  · rintro ⟨γ', δ', h1, hβδ'⟩
    have h2 : γ' + ω ^ δ' = (α₁ + γ) + ω ^ δ := by rw [← h1, hγδ, add_assoc]
    have hδeq : δ' = δ := by
      have hm1 : IsMultiple ((α₁ + γ) + ω ^ δ) (ω ^ δ') := by
        rw [← h2]; exact (add_opow_isMultiple_iff ⟨γ', rfl⟩ δ').mpr le_rfl
      have hm2 : IsMultiple (γ' + ω ^ δ') (ω ^ δ) := by
        rw [h2]; exact (add_opow_isMultiple_iff ⟨α₁ + γ, rfl⟩ δ).mpr le_rfl
      exact le_antisymm
        ((add_opow_isMultiple_iff ⟨α₁ + γ, rfl⟩ δ').mp hm1)
        ((add_opow_isMultiple_iff ⟨γ', rfl⟩ δ).mp hm2)
    exact ⟨γ, δ, hγδ, hδeq ▸ hβδ'⟩
  · rintro ⟨γ', δ', h1, hβδ'⟩
    exact ⟨α₁ + γ', δ', by rw [h1, add_assoc], hβδ'⟩

/-! ### `lastExp` API -/

lemma lastExp_eq_of_eq_add_opow {α γ δ : Ordinal.{u}} (h : α = γ + ω ^ δ) :
    lastExp α = δ := by
  unfold lastExp
  have hex : ∃ δ' : Ordinal.{u}, ∃ γ' : Ordinal.{u}, α = γ' + ω ^ δ' := ⟨δ, γ, h⟩
  rw [dif_pos hex]
  set δ' := hex.choose
  obtain ⟨γ', h'⟩ := hex.choose_spec
  have hm1 : IsMultiple (γ + ω ^ δ) (ω ^ δ') := by
    rw [← h]
    exact (add_opow_isMultiple_iff ⟨γ', h'⟩ δ').mpr le_rfl
  have hm2 : IsMultiple (γ' + ω ^ δ') (ω ^ δ) := by
    rw [← h']
    exact (add_opow_isMultiple_iff ⟨γ, h⟩ δ).mpr le_rfl
  exact le_antisymm
    ((add_opow_isMultiple_iff ⟨γ, rfl⟩ δ').mp hm1)
    ((add_opow_isMultiple_iff ⟨γ', rfl⟩ δ).mp hm2)

lemma lastExp_zero : lastExp (0 : Ordinal.{u}) = 0 := by
  unfold lastExp
  have hne : ¬ ∃ δ : Ordinal.{u}, ∃ γ : Ordinal.{u}, (0 : Ordinal.{u}) = γ + ω ^ δ := by
    rintro ⟨δ, γ, h⟩
    have : 0 < γ + ω ^ δ := lt_of_lt_of_le (opow_omega_pos δ) (ord_le_add_left _ _)
    rw [← h] at this; exact lt_irrefl 0 this
  rw [dif_neg hne]

lemma exists_eq_add_opow_lastExp {α : Ordinal.{u}} (hα : 0 < α) :
    ∃ γ : Ordinal.{u}, α = γ + ω ^ lastExp α := by
  obtain ⟨γ, δ, hγδ⟩ := exists_add_omega_opow_of_pos' hα
  rw [lastExp_eq_of_eq_add_opow hγδ]
  exact ⟨γ, hγδ⟩

lemma isMultiple_opow_iff_le_lastExp {α β : Ordinal.{u}} (hα : 0 < α) :
    IsMultiple α (ω ^ β) ↔ β ≤ lastExp α := by
  obtain ⟨γ, hγ⟩ := exists_eq_add_opow_lastExp hα
  exact add_opow_isMultiple_iff ⟨γ, hγ⟩ β

lemma lastExp_add_of_pos (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : 0 < β) :
    lastExp (α + β) = lastExp β := by
  obtain ⟨γ, hγ⟩ := exists_eq_add_opow_lastExp hβ
  exact lastExp_eq_of_eq_add_opow (γ := α + γ) (by rw [add_assoc, ← hγ])

lemma lastExp_opow (δ : Ordinal.{u}) : lastExp (ω ^ δ) = δ :=
  lastExp_eq_of_eq_add_opow (zero_add _).symm

lemma lastExp_succ (α : Ordinal.{u}) : lastExp (α + 1) = 0 :=
  lastExp_eq_of_eq_add_opow (by rw [opow_zero])

lemma lastExp_nat_succ (n : ℕ) : lastExp ((n + 1 : ℕ) : Ordinal.{u}) = 0 := by
  rw [Nat.cast_add, Nat.cast_one]; exact lastExp_succ _

lemma lastExp_opow_mul_of_pos (a : Ordinal.{u}) {β : Ordinal.{u}} (hβ : 0 < β) :
    lastExp (ω ^ a * β) = a + lastExp β := by
  obtain ⟨δ, hδ⟩ := exists_eq_add_opow_lastExp hβ
  exact lastExp_eq_of_eq_add_opow (γ := ω ^ a * δ) (by rw [opow_add, ← mul_add, ← hδ])

lemma lastExp_mul_omega_opow_of_pos {α β : Ordinal.{u}} (hα : 0 < α) (hβ : 0 < β) :
    lastExp (α * ω ^ β) = log ω α + β := by
  obtain ⟨t, ht⟩ := exists_sub_of_le (Order.one_le_iff_pos.mpr hβ)
  have h1 : α * ω ^ β = ω ^ (log ω α + β) := by
    calc α * ω ^ β = α * ω ^ (1 + t) := by rw [← ht]
      _ = (α * ω) * ω ^ t := by rw [opow_add, opow_one, mul_assoc]
      _ = ω ^ (log ω α + 1) * ω ^ t := by rw [mul_omega0_eq_opow_log_succ hα]
      _ = ω ^ (log ω α + 1 + t) := by rw [← opow_add]
      _ = ω ^ (log ω α + β) := by rw [add_assoc, ← ht]
  rw [h1, lastExp_opow]

lemma lastExp_mul_of_pos_eq (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : 0 < β) :
    lastExp (α * β) =
      if α = 0 then 0
      else if lastExp β = 0 then lastExp α
      else log ω α + lastExp β := by
  by_cases hα : α = 0
  · simp [hα, lastExp_zero]
  · rw [if_neg hα]
    have hα_pos : 0 < α := pos_iff_ne_zero.mpr hα
    obtain ⟨δ, hδ⟩ := exists_eq_add_opow_lastExp hβ
    by_cases hlβ : lastExp β = 0
    · rw [if_pos hlβ]
      have hβ1 : β = δ + 1 := by simpa [hlβ] using hδ
      rw [hβ1, mul_add, mul_one, lastExp_add_of_pos _ hα_pos]
    · rw [if_neg hlβ]
      have hlβ_pos : 0 < lastExp β := pos_iff_ne_zero.mpr hlβ
      obtain ⟨t, ht⟩ := exists_sub_of_le (Order.one_le_iff_pos.mpr hlβ_pos)
      have hpow : α * ω ^ lastExp β = ω ^ (log ω α + lastExp β) := by
        calc α * ω ^ lastExp β = (α * ω) * ω ^ t := by rw [ht, opow_add, opow_one, mul_assoc]
          _ = ω ^ (log ω α + 1) * ω ^ t := by rw [mul_omega0_eq_opow_log_succ hα_pos]
          _ = ω ^ (log ω α + lastExp β) := by rw [← opow_add, add_assoc, ← ht]
      exact lastExp_eq_of_eq_add_opow (γ := α * δ) (by rw [← hpow, ← mul_add, ← hδ])

lemma lastExp_pos_iff_isSuccLimit {α : Ordinal.{u}} :
    0 < lastExp α ↔ Order.IsSuccLimit α := by
  constructor
  · intro h
    have hα_pos : 0 < α := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, lastExp_zero] at h; exact lt_irrefl 0 h
    obtain ⟨γ, hγ⟩ := exists_eq_add_opow_lastExp hα_pos
    obtain ⟨δ, hδ⟩ := exists_sub_of_le (Order.one_le_iff_pos.mpr h)
    rw [hγ, hδ, opow_add, opow_one]
    exact isSuccLimit_add γ (isSuccLimit_mul_left isSuccLimit_omega0 (opow_omega_pos δ))
  · intro hlim
    have hα_pos : 0 < α := hlim.bot_lt
    have hdvd : ω ∣ α := isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
    obtain ⟨ξ, hξ⟩ := hdvd
    have hξ_pos : 0 < ξ := by
      by_contra h0; push Not at h0; rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hξ
      exact hα_pos.ne' hξ
    have hm : IsMultiple α (ω ^ (1 : Ordinal.{u})) := ⟨ξ, hξ_pos, by simpa [opow_one] using hξ⟩
    exact Order.one_le_iff_pos.mp ((isMultiple_opow_iff_le_lastExp hα_pos).mp hm)

lemma lastExp_le_self (α : Ordinal.{u}) : lastExp α ≤ α := by
  by_cases hα : α = 0
  · simp [hα, lastExp_zero]
  · obtain ⟨γ, hγ⟩ := exists_eq_add_opow_lastExp (pos_iff_ne_zero.mpr hα)
    calc lastExp α ≤ ω ^ lastExp α := Ordinal.right_le_opow _ one_lt_omega0
      _ ≤ γ + ω ^ lastExp α := ord_le_add_left γ _
      _ = α := hγ.symm

lemma lastExp_lt_self {α : Ordinal.{u}} (hα : 0 < α) (hlt : α < ω ^ α) :
    lastExp α < α := by
  obtain ⟨γ, hγ⟩ := exists_eq_add_opow_lastExp hα
  have h1 : ω ^ lastExp α ≤ α := by
    conv_rhs => rw [hγ]
    exact ord_le_add_left γ _
  by_contra hge; push Not at hge
  have h2 : ω ^ α ≤ ω ^ lastExp α := opow_le_opow_right omega0_pos hge
  exact hlt.not_ge (h2.trans h1)

lemma lastExp_lt_of_lt_opow {α β : Ordinal.{u}} (hα : 0 < α) (h : α < ω ^ β) :
    lastExp α < β := by
  obtain ⟨γ, hγ⟩ := exists_eq_add_opow_lastExp hα
  have hle : ω ^ lastExp α < ω ^ β := lt_of_le_of_lt (by conv_rhs => rw [hγ]
                                                         exact ord_le_add_left γ _) h
  exact (opow_lt_opow_iff_right one_lt_omega0).mp hle

lemma opow_lastExp_le {α : Ordinal.{u}} (hα : 0 < α) : ω ^ lastExp α ≤ α := by
  obtain ⟨γ, hγ⟩ := exists_eq_add_opow_lastExp hα
  conv_rhs => rw [hγ]
  exact ord_le_add_left γ _

lemma lastExp_iter_le (m : ℕ) (α : Ordinal.{u}) : lastExp^[m] α ≤ α := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact (lastExp_le_self _).trans ih

lemma lastExp_iter_zero (m : ℕ) : lastExp^[m] (0 : Ordinal.{u}) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, lastExp_zero]

lemma lastExp_iter_add_of_pos (m : ℕ) (α : Ordinal.{u}) {β : Ordinal.{u}} (hβ : 0 < β) :
    lastExp^[m + 1] (α + β) = lastExp^[m + 1] β := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, lastExp_add_of_pos α hβ]

lemma lastExp_iter_opow_succ (m : ℕ) (a : Ordinal.{u}) {β : Ordinal.{u}} (hβ : 0 < β) :
    lastExp^[m + 1] (ω ^ a * β) = lastExp^[m] (a + lastExp β) := by
  rw [Function.iterate_succ_apply, lastExp_opow_mul_of_pos a hβ]

lemma lastExp_iter_opow (m : ℕ) (δ : Ordinal.{u}) :
    lastExp^[m + 1] (ω ^ δ) = lastExp^[m] δ := by
  rw [Function.iterate_succ_apply, lastExp_opow]

lemma lastExp_iter_lt_of_lt_omegaTower {α : Ordinal.{u}} :
    ∀ m : ℕ, α < omegaTower.{u} (m + 1) → lastExp^[m] α < omegaTower.{u} 1 := by
  intro m h
  induction m generalizing α with
  | zero => exact h
  | succ m ih =>
    by_cases hα : α = 0
    · subst hα; rw [lastExp_iter_zero, omegaTower, omegaTower, opow_one]; exact omega0_pos
    · rw [Function.iterate_succ_apply]
      apply ih
      exact lastExp_lt_of_lt_opow (pos_iff_ne_zero.mpr hα) h

/-! ### `omegaTower` and `eps0` API -/

lemma omegaTower_zero : omegaTower.{u} 0 = 1 := rfl
lemma omegaTower_one : omegaTower.{u} 1 = ω := by simp [omegaTower, opow_one]
lemma omegaTower_two : omegaTower.{u} 2 = ω ^ ω := by simp [omegaTower]

lemma omegaTower_pos (k : ℕ) : (0 : Ordinal.{u}) < omegaTower.{u} k := by
  cases k with
  | zero => exact zero_lt_one
  | succ k => exact opow_omega_pos _

lemma omegaTower_strictMono : StrictMono (omegaTower.{u}) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  induction k with
  | zero => rw [omegaTower_zero, omegaTower_one]; exact one_lt_omega0
  | succ k ih =>
    change ω ^ omegaTower.{u} k < ω ^ omegaTower.{u} (k + 1)
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr ih

lemma omegaTower_isSuccLimit (k : ℕ) (hk : 1 ≤ k) :
    Order.IsSuccLimit (omegaTower.{u} k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change Order.IsSuccLimit (ω ^ omegaTower.{u} m)
  rw [← lastExp_pos_iff_isSuccLimit, lastExp_opow]
  exact omegaTower_pos m

lemma add_lt_omegaTower {k : ℕ} (hk : 1 ≤ k) {a b : Ordinal.{u}}
    (ha : a < omegaTower.{u} k) (hb : b < omegaTower.{u} k) :
    a + b < omegaTower.{u} k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact isPrincipal_add_omega0_opow (omegaTower.{u} m) ha hb

lemma mul_lt_omegaTower {k : ℕ} (hk : 2 ≤ k) {a b : Ordinal.{u}}
    (ha : a < omegaTower.{u} k) (hb : b < omegaTower.{u} k) :
    a * b < omegaTower.{u} k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  -- omegaTower (m+2) = ω ^ omegaTower (m+1) = ω ^ (ω ^ omegaTower m)
  have h1 : a < ω ^ (ω ^ omegaTower.{u} m) := ha
  have h2 : b < ω ^ (ω ^ omegaTower.{u} m) := hb
  by_cases ha0 : a = 0
  · simp [ha0, omegaTower_pos]
  by_cases hb0 : b = 0
  · simp [hb0, omegaTower_pos]
  have hlog_a : log ω a < ω ^ omegaTower.{u} m := by
    rw [← opow_lt_opow_iff_right one_lt_omega0]
    exact (opow_log_le_self ω ha0).trans_lt h1
  have hlog_b : log ω b < ω ^ omegaTower.{u} m := by
    rw [← opow_lt_opow_iff_right one_lt_omega0]
    exact (opow_log_le_self ω hb0).trans_lt h2
  have ha_lt : a < ω ^ (log ω a + 1) := by
    simpa [Order.succ_eq_add_one] using lt_opow_succ_log_self one_lt_omega0 a
  have hb_lt : b < ω ^ (log ω b + 1) := by
    simpa [Order.succ_eq_add_one] using lt_opow_succ_log_self one_lt_omega0 b
  have hsum_lt : (log ω a + 1) + (log ω b + 1) < ω ^ omegaTower.{u} m := by
    have hlim : Order.IsSuccLimit (ω ^ omegaTower.{u} m) :=
      omegaTower_isSuccLimit (m + 1) (by omega)
    exact isPrincipal_add_omega0_opow (omegaTower.{u} m)
      (hlim.succ_lt hlog_a) (hlim.succ_lt hlog_b)
  calc a * b ≤ ω ^ (log ω a + 1) * ω ^ (log ω b + 1) := mul_le_mul' ha_lt.le hb_lt.le
    _ = ω ^ ((log ω a + 1) + (log ω b + 1)) := by rw [← opow_add]
    _ < ω ^ (ω ^ omegaTower.{u} m) := (opow_lt_opow_iff_right one_lt_omega0).mpr hsum_lt

lemma omegaTower_le_eps0 (k : ℕ) : omegaTower.{u} k ≤ eps0.{u} :=
  le_ciSup Ordinal.bddAbove_of_small k

lemma lt_eps0_iff {α : Ordinal.{u}} : α < eps0.{u} ↔ ∃ k : ℕ, α < omegaTower.{u} k := by
  unfold eps0
  exact lt_ciSup_iff Ordinal.bddAbove_of_small

lemma eps0_isSuccLimit : Order.IsSuccLimit (eps0.{u}) := by
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨(lt_of_lt_of_le (omegaTower_pos 0) (omegaTower_le_eps0 0)).ne', ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro x hx
  obtain ⟨k, hk⟩ := lt_eps0_iff.mp hx
  have hlim := omegaTower_isSuccLimit (max k 1) (le_max_right _ _)
  have hlt : x < omegaTower.{u} (max k 1) :=
    hk.trans_le (omegaTower_strictMono.monotone (le_max_left _ _))
  exact (hlim.succ_lt hlt).trans_le (omegaTower_le_eps0 _)


/-! ### Part 1b: Periodic sets, `IsUPOn`, Synchronization (Lemma 3.5), `H0` closure (Lemma 3.7) -/

/-- Shifted suffix of a set `A` starting at `c`. -/
def shiftSet (c : Ordinal.{u}) (A : Set (Ordinal.{u})) : Set (Ordinal.{u}) :=
  {β | c + β ∈ A}

lemma isPeriodicOn_of_spec {B : Set (Ordinal.{u})} {p γ : Ordinal.{u}}
    (hp : 0 < p) (hγ : Order.IsSuccLimit γ)
    (hper : ∀ ξ β : Ordinal.{u}, ξ < γ → β < p → (p * ξ + β ∈ B ↔ β ∈ B)) :
    IsPeriodicOn B (p * γ) :=
  ⟨p, γ, hp, hγ, rfl, hper⟩

lemma isUPOn_of_spec {A : Set (Ordinal.{u})} {c p γ α : Ordinal.{u}}
    (hp : 0 < p) (hγ : Order.IsSuccLimit γ) (hα : α = c + p * γ)
    (hper : ∀ ξ β : Ordinal.{u}, ξ < γ → β < p → (c + (p * ξ + β) ∈ A ↔ c + β ∈ A)) :
    IsUPOn A α := by
  refine ⟨c, shiftSet c A, p, γ, hp, hγ, hα, ?_, fun _ _ => Iff.rfl⟩
  exact ⟨p, γ, hp, hγ, rfl, fun ξ β hξ hβ => hper ξ β hξ hβ⟩

lemma isUPOn_iff_spec {A : Set (Ordinal.{u})} {α : Ordinal.{u}} :
    IsUPOn A α ↔ ∃ c p γ : Ordinal.{u}, 0 < p ∧ Order.IsSuccLimit γ ∧ α = c + p * γ ∧
      ∀ ξ β : Ordinal.{u}, ξ < γ → β < p → (c + (p * ξ + β) ∈ A ↔ c + β ∈ A) := by
  constructor
  · rintro ⟨c, B, p, γ, hp, hγ, hα, ⟨p', γ', hp', hγ', heq, hper⟩, hmatch⟩
    -- Notice we can just match using B's representation? Wait: IsUPOn gives p', γ' possibly different from p, γ!
    refine ⟨c, p', γ', hp', hγ', by rw [hα, heq], fun ξ β hξ hβ => ?_⟩
    have hlt1 : p' * ξ + β < p' * γ' := by
      calc p' * ξ + β < p' * ξ + p' := (add_lt_add_iff_left _).mpr hβ
        _ = p' * (ξ + 1) := by rw [mul_add, mul_one]
        _ ≤ p' * γ' := mul_le_mul_right (hγ'.succ_lt hξ).le p'
    have hlt2 : β < p' * γ' := by
      calc β < p' := hβ
        _ = p' * 1 := (mul_one _).symm
        _ ≤ p' * γ' := mul_le_mul_right (Order.one_le_iff_pos.mpr hγ'.bot_lt) p'
    rw [hmatch _ (heq ▸ hlt1), hmatch _ (heq ▸ hlt2), hper ξ β hξ hβ]
  · rintro ⟨c, p, γ, hp, hγ, hα, hper⟩
    exact isUPOn_of_spec hp hγ hα hper

lemma isPeriodic_add_right_mul {A : Set (Ordinal.{u})} {c p γ : Ordinal.{u}}
    (hp : 0 < p) (hper : ∀ ξ β : Ordinal.{u}, ξ < γ → β < p → (c + (p * ξ + β) ∈ A ↔ c + β ∈ A))
    {x : Ordinal.{u}} (hx : x < p * γ) :
    c + x ∈ A ↔ c + x % p ∈ A := by
  have hd := div_add_mod x p
  have hrm : x % p < p := mod_lt x hp.ne'
  have hq : x / p < γ := (lt_mul_iff_div_lt hp.ne').mp hx
  conv_lhs => rw [← hd]
  exact hper (x / p) (x % p) hq hrm

lemma isUPOn_shift_period {A : Set (Ordinal.{u})} {c p γ α : Ordinal.{u}}
    (_ : 0 < p) (hγ : Order.IsSuccLimit γ) (hα : α = c + p * γ)
    (hper : ∀ ξ β : Ordinal.{u}, ξ < γ → β < p → (c + (p * ξ + β) ∈ A ↔ c + β ∈ A))
    {δ : Ordinal.{u}} (hδ : δ < γ) :
    ∃ γ' : Ordinal.{u}, Order.IsSuccLimit γ' ∧ α = (c + p * δ) + p * γ' ∧
      ∀ ξ β : Ordinal.{u}, ξ < γ' → β < p → ((c + p * δ) + (p * ξ + β) ∈ A ↔ (c + p * δ) + β ∈ A) := by
  obtain ⟨γ', hγ'_eq, hγ'_lim⟩ := ord_isSuccLimit_sub hγ hδ
  refine ⟨γ', hγ'_lim, by rw [hα, hγ'_eq, mul_add, ← add_assoc], fun ξ β hξ hβ => ?_⟩
  have h1 : δ + ξ < γ := by rw [hγ'_eq]; exact (add_lt_add_iff_left δ).mpr hξ
  rw [add_assoc, ← add_assoc (p * δ), ← mul_add, hper (δ + ξ) β h1 hβ,
    add_assoc, hper δ β hδ hβ]

lemma isUPOn_mul_period {A : Set (Ordinal.{u})} {c p γ α : Ordinal.{u}}
    (hp : 0 < p) (_ : Order.IsSuccLimit γ) (_ : α = c + p * γ)
    (hper : ∀ ξ β : Ordinal.{u}, ξ < γ → β < p → (c + (p * ξ + β) ∈ A ↔ c + β ∈ A))
    {q η : Ordinal.{u}} (_ : 0 < q) (hη : Order.IsSuccLimit η) (hγeq : γ = q * η) :
    ∀ ξ β : Ordinal.{u}, ξ < η → β < p * q → (c + ((p * q) * ξ + β) ∈ A ↔ c + β ∈ A) := by
  intro ξ β hξ hβ
  have hlt1 : (p * q) * ξ + β < p * γ := by
    calc (p * q) * ξ + β < (p * q) * ξ + p * q := (add_lt_add_iff_left _).mpr hβ
      _ = (p * q) * (ξ + 1) := by rw [mul_add, mul_one]
      _ ≤ (p * q) * η := mul_le_mul_right (hη.succ_lt hξ).le _
      _ = p * γ := by rw [mul_assoc, ← hγeq]
  have hlt2 : β < p * γ := by
    calc β < p * q := hβ
      _ = (p * q) * 1 := (mul_one _).symm
      _ ≤ (p * q) * η := mul_le_mul_right (Order.one_le_iff_pos.mpr hη.bot_lt) _
      _ = p * γ := by rw [mul_assoc, ← hγeq]
  rw [isPeriodic_add_right_mul hp hper hlt1, isPeriodic_add_right_mul hp hper hlt2]
  have hmod : ((p * q) * ξ + β) % p = β % p := by
    rw [mul_assoc, mul_add_mod_self]
  rw [hmod]

/-- Lemma 3.2 (`nfperiod`): every u.p. set in `α` has offset `c`, period `ω^β * n` (`n > 0`),
and exponent `ω^η` (`η > 0`). -/
lemma isUPOn_nf_period {A : Set (Ordinal.{u})} {α : Ordinal.{u}} (h : IsUPOn A α) :
    ∃ (c β η : Ordinal.{u}) (n : ℕ), 0 < n ∧ 0 < η ∧
      α = c + (ω ^ β * n) * ω ^ η ∧
      ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < ω ^ β * n →
        (c + ((ω ^ β * n) * ξ + x) ∈ A ↔ c + x ∈ A) := by
  obtain ⟨c, p, γ, hp, hγ, hα, hper⟩ := isUPOn_iff_spec.mp h
  -- Step 1: reduce γ to ω^η with η ≥ 1
  have hγ_pos : 0 < γ := hγ.bot_lt
  obtain ⟨γ₀, hγ₀⟩ := exists_eq_add_opow_lastExp hγ_pos
  have hη_pos : 0 < lastExp γ := lastExp_pos_iff_isSuccLimit.mpr hγ
  set η := lastExp γ
  have hγ_lim : Order.IsSuccLimit (ω ^ η) := by
    rw [← lastExp_pos_iff_isSuccLimit, lastExp_opow]; exact hη_pos
  let c1 := c + p * γ₀
  have hα1 : α = c1 + p * ω ^ η := by rw [hα, hγ₀, mul_add, add_assoc]
  have hper1 : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < p → (c1 + (p * ξ + x) ∈ A ↔ c1 + x ∈ A) := by
    intro ξ x hξ hx
    have hlt0 : γ₀ < γ := by rw [hγ₀]; exact lt_add_of_pos_right _ (opow_omega_pos η)
    have hlt1 : γ₀ + ξ < γ := by rw [hγ₀]; exact (add_lt_add_iff_left γ₀).mpr hξ
    change (c + p * γ₀) + (p * ξ + x) ∈ A ↔ (c + p * γ₀) + x ∈ A
    rw [add_assoc, ← add_assoc (p * γ₀), ← mul_add, hper (γ₀ + ξ) x hlt1 hx,
      add_assoc, hper γ₀ x hlt0 hx]
  -- Step 2: case split η = 1 vs η > 1
  by_cases hη1 : η = 1
  · -- γ = ω; write p = ω^β * n + r with r < ω^β, n ≥ 1
    rw [hη1, opow_one] at hα1 hper1
    obtain ⟨n, r, hn, hr, hpeq⟩ := exists_nat_mul_add_of_pos hp
    set β := log ω p
    set p₁ := ω ^ β * n
    have hp₁_pos : 0 < p₁ := mul_pos (opow_omega_pos β) (by exact_mod_cast hn)
    by_cases hr0 : r = 0
    · refine ⟨c1, β, 1, n, hn, zero_lt_one, by simpa [hpeq, hr0, p₁] using hα1, ?_⟩
      simpa [hpeq, hr0, p₁] using hper1
    · -- Shift offset by p₁; r + p₁ = p₁!
      have hrp₁ : r + p₁ = p₁ := add_opow_mul_absorb (by exact_mod_cast hn) hr
      have hshift : ∀ k : ℕ, p₁ + p₁ * (k : Ordinal.{u}) = p * (k : Ordinal.{u}) + p₁ := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          calc p₁ + p₁ * (k + 1 : ℕ)
              = (p₁ + p₁ * k) + p₁ := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
            _ = (p * k + p₁) + p₁ := by rw [ihk]
            _ = p * k + (p₁ + (r + p₁)) := by rw [add_assoc, hrp₁]
            _ = p * k + (p₁ + r) + p₁ := by simp only [add_assoc]
            _ = p * (k + 1 : ℕ) + p₁ := by rw [← hpeq, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have hp_ω : p * ω = p₁ + p₁ * ω := by
        have h1 : p * ω = ω ^ (β + 1) := mul_omega0_eq_opow_log_succ hp
        have h2 : p₁ * ω = ω ^ (β + 1) := omega_opow_mul_nat_mul_omega hn
        have hp₁_lt : p₁ < ω ^ (β + 1) := by
          rw [opow_add_one]; exact mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (opow_omega_pos β)
        rw [h1, h2, add_opow_absorb hp₁_lt]
      refine ⟨c1 + p₁, β, 1, n, hn, zero_lt_one, by rw [opow_one, add_assoc, ← hp_ω, ← hα1], ?_⟩
      intro ξ x hξ hx
      rw [opow_one] at hξ
      obtain ⟨k, hk⟩ := lt_omega0.mp hξ
      rw [hk, add_assoc, ← add_assoc p₁, hshift k, add_assoc]
      by_cases hxr : x < r
      · have hlt : p₁ + x < p := by rw [hpeq]; exact (add_lt_add_iff_left p₁).mpr hxr
        have hlt_k : (k : Ordinal.{u}) < ω := natCast_lt_omega0 k
        have := hper1 k (p₁ + x) hlt_k hlt
        simpa only [c1, add_assoc] using this
      · push Not at hxr
        obtain ⟨x', hx'⟩ := exists_sub_of_le hxr
        have hx'_lt : x' < p₁ := lt_of_le_of_lt ((ord_le_add_left r x').trans_eq hx'.symm) hx
        have hpx : p₁ + x = p + x' := by rw [hx', ← add_assoc, ← hpeq]
        have hx'_p : x' < p := lt_of_lt_of_le hx'_lt (by rw [hpeq]; exact ord_le_add_right _ _)
        calc c + (p * γ₀ + (p * (k : Ordinal.{u}) + p₁ + x)) ∈ A
            ↔ c1 + (p * (k : Ordinal.{u}) + (p₁ + x)) ∈ A := by simp only [c1, add_assoc]
          _ ↔ c1 + (p * ((k + 1 : ℕ) : Ordinal.{u}) + x') ∈ A := by
                rw [hpx, ← add_assoc (p * (k : Ordinal.{u})),
                  show p * (k : Ordinal.{u}) + p = p * ((k + 1 : ℕ) : Ordinal.{u}) by
                    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]]
          _ ↔ c1 + x' ∈ A := hper1 (k + 1 : ℕ) x' (natCast_lt_omega0 _) hx'_p
          _ ↔ c1 + (p * (1 : Ordinal.{u}) + x') ∈ A := (hper1 1 x' one_lt_omega0 hx'_p).symm
          _ ↔ c1 + p₁ + x ∈ A := by rw [mul_one, ← hpx]; simp only [add_assoc]
  · -- η > 1: write η = 1 + η', replace period by p * ω = ω^(log ω p + 1) * 1
    have hη_ge : 1 < η := lt_of_le_of_ne (Order.one_le_iff_pos.mpr hη_pos) (Ne.symm hη1)
    obtain ⟨η', hη'_pos, hηeq⟩ := exists_pos_sub_of_lt hη_ge
    have hη'_lim : Order.IsSuccLimit (ω ^ η') := by
      rw [← lastExp_pos_iff_isSuccLimit, lastExp_opow]; exact hη'_pos
    have hmul : (ω ^ (log ω p + 1) * (1 : ℕ)) * ω ^ η' = p * ω ^ η := by
      rw [Nat.cast_one, mul_one, ← mul_omega0_eq_opow_log_succ hp, mul_assoc]
      congr 1
      have h1 : ω ^ (1 : Ordinal.{u}) * ω ^ η' = ω ^ (1 + η') := (opow_add ω 1 η').symm
      rw [opow_one] at h1
      rw [h1, ← hηeq]
    refine ⟨c1, log ω p + 1, η', 1, zero_lt_one, hη'_pos, by rw [hα1, hmul], ?_⟩
    intro ξ x hξ hx
    have hq_eq : ω ^ η = ω * ω ^ η' := by rw [hηeq, opow_add, opow_one]
    have hx' : x < p * ω := by
      rw [mul_omega0_eq_opow_log_succ hp]
      simpa only [Nat.cast_one, mul_one] using hx
    have := isUPOn_mul_period hp (by rw [← lastExp_pos_iff_isSuccLimit, lastExp_opow]; exact hη_pos)
      hα1 hper1 omega0_pos hη'_lim hq_eq ξ x hξ hx'
    simpa [mul_omega0_eq_opow_log_succ hp] using this

/-- Helper: extend a normal-form period `(ω^β * n, ω^η)` to any multiple `(ω^β * m)` (`n ∣ m`). -/
lemma nf_period_mul_nat {A : Set (Ordinal.{u})} {c β η α : Ordinal.{u}} {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hη : 0 < η) (hα : α = c + (ω ^ β * n) * ω ^ η)
    (hper : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < ω ^ β * n →
      (c + ((ω ^ β * n) * ξ + x) ∈ A ↔ c + x ∈ A)) :
    α = c + (ω ^ β * (n * k)) * ω ^ η ∧
    ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < ω ^ β * (n * k) →
      (c + ((ω ^ β * (n * k)) * ξ + x) ∈ A ↔ c + x ∈ A) := by
  have h1 : (ω ^ β * ((n : Ordinal.{u}) * (k : Ordinal.{u}))) * ω ^ η = (ω ^ β * n) * ω ^ η := by
    rw [← ord_natCast_mul,
      omega_opow_mul_nat_mul_opow (Nat.mul_pos hn hk) hη,
      omega_opow_mul_nat_mul_opow hn hη]
  refine ⟨by rw [hα, h1], fun ξ x hξ hx => ?_⟩
  have hη_lim : Order.IsSuccLimit (ω ^ η) := by
    rw [← lastExp_pos_iff_isSuccLimit, lastExp_opow]; exact hη
  have hq : ω ^ η = (k : Ordinal.{u}) * ω ^ η := by
    obtain ⟨t, ht⟩ := exists_sub_of_le (Order.one_le_iff_pos.mpr hη)
    rw [ht, opow_add, opow_one, ← mul_assoc, natCast_mul_omega0_eq hk]
  have hmul := isUPOn_mul_period (mul_pos (opow_omega_pos β) (by exact_mod_cast hn))
    hη_lim hα hper (by exact_mod_cast hk) hη_lim hq ξ x hξ
    (by simpa [mul_assoc, ord_natCast_mul] using hx)
  simpa [mul_assoc, ord_natCast_mul] using hmul

/-- Helper: if `α = c + (ω^β * n) * ω^η` and `c' ≥ c` satisfies `c' = c + d` where
`ω^β * n` divides `d` and `c' < α`, then `A` shifted to `c'` has period `ω^β * n` and
same exponent `ω^η`! -/
lemma nf_period_shift_by_mul {A : Set (Ordinal.{u})} {c β η α d : Ordinal.{u}} {n : ℕ}
    (hn : 0 < n) (_ : 0 < η) (hα : α = c + (ω ^ β * n) * ω ^ η)
    (hper : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < ω ^ β * n →
      (c + ((ω ^ β * n) * ξ + x) ∈ A ↔ c + x ∈ A))
    (hd_lt : c + d < α) (hd_mul : ∃ q : Ordinal.{u}, d = (ω ^ β * n) * q) :
    α = (c + d) + (ω ^ β * n) * ω ^ η ∧
    ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < ω ^ β * n →
      ((c + d) + ((ω ^ β * n) * ξ + x) ∈ A ↔ (c + d) + x ∈ A) := by
  obtain ⟨q, rfl⟩ := hd_mul
  have hp_pos : 0 < ω ^ β * n := mul_pos (opow_omega_pos β) (by exact_mod_cast hn)
  have hq_lt : q < ω ^ η := by
    rw [hα] at hd_lt
    have hd1 : (ω ^ β * n) * q < (ω ^ β * n) * ω ^ η := (add_lt_add_iff_left c).mp hd_lt
    exact (ord_mul_lt_mul_iff_left hp_pos).mp hd1
  have hsum_eq : q + ω ^ η = ω ^ η := by
    exact add_opow_absorb hq_lt
  refine ⟨by rw [hα, add_assoc, ← mul_add, hsum_eq], fun ξ x hξ hx => ?_⟩
  have hqξ : q + ξ < ω ^ η := isPrincipal_add_omega0_opow η hq_lt hξ
  rw [add_assoc, ← add_assoc ((ω ^ β * n) * q), ← mul_add, hper (q + ξ) x hqξ hx,
    add_assoc, hper q x hq_lt hx]

/-- Helper: if `ω^β * n` has `β < δ`, then `ω^δ` is a right multiple of `ω^β * n`. -/
lemma omega_opow_mul_nat_dvd_opow {β δ : Ordinal.{u}} {n : ℕ} (hn : 0 < n) (hlt : β < δ) :
    ∃ q : Ordinal.{u}, 0 < q ∧ ω ^ δ = (ω ^ β * n) * q := by
  obtain ⟨t, ht_pos, ht⟩ := exists_pos_sub_of_lt hlt
  exact ⟨ω ^ t, opow_omega_pos t, by rw [ht, omega_opow_mul_nat_mul_opow hn ht_pos]⟩

/-- Helper: if `p₁ = ω^β * n` divides `p₂` (`p₂ = p₁ * q`, `q > 0`), and `α = c + p₂ * γ`
with `p₁` periodic on `[c, α)`, then `p₂` is also periodic on `[c, α)`. -/
lemma period_of_dvd {A : Set (Ordinal.{u})} {c p₁ p₂ q γ : Ordinal.{u}}
    (hp₁ : 0 < p₁) (_ : 0 < q) (hp₂ : p₂ = p₁ * q)
    (hper : ∀ ξ x : Ordinal.{u}, ξ < q * γ → x < p₁ → (c + (p₁ * ξ + x) ∈ A ↔ c + x ∈ A)) :
    ∀ ξ x : Ordinal.{u}, ξ < γ → x < p₂ → (c + (p₂ * ξ + x) ∈ A ↔ c + x ∈ A) := by
  intro ξ x hξ hx
  have h1 : ∀ y : Ordinal.{u}, y < p₁ * (q * γ) → (c + y ∈ A ↔ c + y % p₁ ∈ A) := by
    intro y hy
    have hd := div_add_mod y p₁
    have hrm := mod_lt y hp₁.ne'
    have hdiv := (lt_mul_iff_div_lt hp₁.ne').mp hy
    conv_lhs => rw [← hd]
    exact hper (y / p₁) (y % p₁) hdiv hrm
  have hy1 : p₂ * ξ + x < p₁ * (q * γ) := by
    rw [hp₂] at hx ⊢
    calc (p₁ * q) * ξ + x < (p₁ * q) * ξ + p₁ * q := (add_lt_add_iff_left _).mpr hx
      _ = (p₁ * q) * (ξ + 1) := by rw [mul_add, mul_one]
      _ ≤ (p₁ * q) * γ := mul_le_mul_right (by
          by_cases hlim : Order.IsSuccLimit γ
          · exact (hlim.succ_lt hξ).le
          · exact Order.add_one_le_of_lt hξ) _
      _ = p₁ * (q * γ) := mul_assoc _ _ _
  have hy2 : x < p₁ * (q * γ) := by
    have hx' : x < p₁ * q := hp₂ ▸ hx
    have hγ_pos : 0 < γ := lt_of_le_of_lt ((bot_le : (0 : Ordinal.{u}) ≤ ξ)) hξ
    exact lt_of_lt_of_le hx' (by
      rw [← mul_assoc]; exact le_mul_of_one_le_right ((bot_le : (0 : Ordinal.{u}) ≤ _)) (Order.one_le_iff_pos.mpr hγ_pos))
  rw [h1 _ hy1, h1 _ hy2, hp₂, mul_assoc, mul_add_mod_self]

/-- Helper for asymmetric case of Synchronization Lemma: `β₁ < β₂`. -/
lemma sync_lt_case {A B : Set (Ordinal.{u})} {α c₁ c₂ β₁ β₂ η₁ η₂ : Ordinal.{u}} {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hα₁ : α = c₁ + (ω ^ β₁ * n₁) * ω ^ η₁) (hα₂ : α = c₂ + (ω ^ β₂ * n₂) * ω ^ η₂)
    (hp₁ : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η₁ → x < ω ^ β₁ * n₁ →
      (c₁ + ((ω ^ β₁ * n₁) * ξ + x) ∈ A ↔ c₁ + x ∈ A))
    (hp₂ : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η₂ → x < ω ^ β₂ * n₂ →
      (c₂ + ((ω ^ β₂ * n₂) * ξ + x) ∈ B ↔ c₂ + x ∈ B))
    (hβ : β₁ < β₂) :
    ∃ (c p γ : Ordinal.{u}) (A' B' : Set (Ordinal.{u})),
      0 < p ∧ Order.IsSuccLimit γ ∧ α = c + p * γ ∧
      IsPeriodicOn A' (p * γ) ∧ IsPeriodicOn B' (p * γ) ∧
      (∀ ξ x : Ordinal.{u}, ξ < γ → x < p → (p * ξ + x ∈ A' ↔ x ∈ A')) ∧
      (∀ ξ x : Ordinal.{u}, ξ < γ → x < p → (p * ξ + x ∈ B' ↔ x ∈ B')) ∧
      (∀ x : Ordinal.{u}, x < p * γ → (c + x ∈ A ↔ x ∈ A')) ∧
      (∀ x : Ordinal.{u}, x < p * γ → (c + x ∈ B ↔ x ∈ B')) := by
  set p1 := ω ^ β₁ * n₁
  set p2 := ω ^ β₂ * n₂
  have hp1_pos : 0 < p1 := mul_pos (opow_omega_pos β₁) (by exact_mod_cast hn₁)
  have hp2_pos : 0 < p2 := mul_pos (opow_omega_pos β₂) (by exact_mod_cast hn₂)
  have hη2_lim : Order.IsSuccLimit (ω ^ η₂) := by
    rw [← lastExp_pos_iff_isSuccLimit, lastExp_opow]; exact hη₂
  -- Pick ξ₀ such that c₁ ≤ c₂ + p2 * ξ₀ < α
  have hex_c2 : ∃ ξ₀ : Ordinal.{u}, ξ₀ < ω ^ η₂ ∧ c₁ ≤ c₂ + p2 * ξ₀ := by
    by_cases hle : c₁ ≤ c₂
    · exact ⟨0, opow_omega_pos η₂, by simpa using hle⟩
    · push Not at hle
      obtain ⟨d, _, hd⟩ := exists_pos_sub_of_lt hle
      have hd_lt : d < p2 * ω ^ η₂ := by
        refine (add_lt_add_iff_left c₂).mp ?_
        rw [← hd, ← hα₂, hα₁]
        exact lt_add_of_pos_right c₁ (mul_pos hp1_pos (opow_omega_pos η₁))
      let ξ₀ := d / p2 + 1
      have hξ₀_lt : ξ₀ < ω ^ η₂ := hη2_lim.succ_lt ((lt_mul_iff_div_lt hp2_pos.ne').mp hd_lt)
      have hle' : c₁ ≤ c₂ + p2 * ξ₀ := by
        rw [hd]; apply add_le_add_right
        have hdiv := div_add_mod d p2
        have hrm := mod_lt d hp2_pos.ne'
        calc d = p2 * (d / p2) + d % p2 := hdiv.symm
          _ ≤ p2 * (d / p2) + p2 := add_le_add_right hrm.le _
          _ = p2 * ξ₀ := by rw [mul_add, mul_one]
      exact ⟨ξ₀, hξ₀_lt, hle'⟩
  obtain ⟨ξ₀, hξ₀_lt, hξ₀_ge⟩ := hex_c2
  let c' := c₂ + p2 * (ξ₀ + 1)
  have hξ1_lt : ξ₀ + 1 < ω ^ η₂ := hη2_lim.succ_lt hξ₀_lt
  have hB_shift := nf_period_shift_by_mul hn₂ hη₂ hα₂ hp₂
    (by
      rw [hα₂]; apply (add_lt_add_iff_left c₂).mpr
      exact mul_lt_mul_of_pos_left hξ1_lt hp2_pos)
    ⟨ξ₀ + 1, rfl⟩
  have hB_α : α = c' + p2 * ω ^ η₂ := by simpa [c', p2] using hB_shift.1
  have hB_per : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η₂ → x < p2 →
      (c' + (p2 * ξ + x) ∈ B ↔ c' + x ∈ B) := by simpa [c', p2] using hB_shift.2
  -- Show c' = c₁ + μ where μ is a right multiple of ω^β₂, hence of p1!
  obtain ⟨d₀, hd₀⟩ := exists_sub_of_le hξ₀_ge
  let μ := d₀ + p2
  have hc'_eq : c' = c₁ + μ := by
    simp only [c', μ, mul_add, mul_one, ← add_assoc, ← hd₀]
  have hμ_mult : IsMultiple μ (ω ^ β₂) := by
    rw [isMultiple_opow_iff_parent]
    refine ⟨d₀ + ω ^ β₂ * (n₂ - 1 : ℕ), β₂, ?_, le_rfl⟩
    simp only [μ, p2, add_assoc]
    congr 1
    have : (n₂ : Ordinal.{u}) = ((n₂ - 1 : ℕ) : Ordinal.{u}) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hn₂).symm
    rw [this, mul_add, mul_one]
  obtain ⟨t, ht_pos, ht⟩ := exists_pos_sub_of_lt hβ
  have hμ_p1 : ∃ q₁ : Ordinal.{u}, μ = p1 * q₁ := by
    obtain ⟨s, _, hs⟩ := hμ_mult
    exact ⟨ω ^ t * s, by rw [hs, ht, ← omega_opow_mul_nat_mul_opow hn₁ ht_pos, mul_assoc]⟩
  have hc'_lt : c' < α := by
    rw [hB_α]; exact lt_add_of_pos_right _ (mul_pos hp2_pos (opow_omega_pos η₂))
  have hA_shift := nf_period_shift_by_mul hn₁ hη₁ hα₁ hp₁ (hc'_eq ▸ hc'_lt) hμ_p1
  have hA_α : α = c' + p1 * ω ^ η₁ := by simpa [← hc'_eq, p1] using hA_shift.1
  have hA_per1 : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η₁ → x < p1 →
      (c' + (p1 * ξ + x) ∈ A ↔ c' + x ∈ A) := by simpa [← hc'_eq, p1] using hA_shift.2
  -- Show p1 * ω^η₁ = p2 * ω^η₂, hence ω^η₁ = (ω^t * n₂) * ω^η₂!
  obtain ⟨q₂, hq₂_pos, hq₂⟩ := omega_opow_mul_nat_dvd_opow hn₁ hβ
  have hq_eq : p2 = p1 * (q₂ * n₂) := by simp only [p1, p2, hq₂, mul_assoc]
  have hη_eq : ω ^ η₁ = (q₂ * n₂) * ω ^ η₂ := by
    have hmul_eq : p1 * ω ^ η₁ = p2 * ω ^ η₂ := add_left_cancel (hA_α.symm.trans hB_α)
    have hmul_eq' : p1 * ω ^ η₁ = p1 * ((q₂ * n₂) * ω ^ η₂) := by rw [hmul_eq, hq_eq, mul_assoc]
    exact ord_mul_left_cancel hp1_pos hmul_eq'
  have hA_per := period_of_dvd hp1_pos (mul_pos hq₂_pos (by exact_mod_cast hn₂)) hq_eq
    (fun ξ x hξ hx => hA_per1 ξ x (hη_eq.symm ▸ hξ) hx)
  refine ⟨c', p2, ω ^ η₂, shiftSet c' A, shiftSet c' B, hp2_pos, hη2_lim, hB_α,
    ⟨p2, ω ^ η₂, hp2_pos, hη2_lim, rfl, fun ξ x hξ hx => hA_per ξ x hξ hx⟩,
    ⟨p2, ω ^ η₂, hp2_pos, hη2_lim, rfl, fun ξ x hξ hx => hB_per ξ x hξ hx⟩,
    fun ξ x hξ hx => hA_per ξ x hξ hx,
    fun ξ x hξ hx => hB_per ξ x hξ hx,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Lemma 3.5 (`synchronization`): any two u.p. sets of equal limit length synchronize. -/
theorem isUPOn_sync (α : Ordinal.{u}) (A B : Set (Ordinal.{u}))
    (_ : Order.IsSuccLimit α) (hA : IsUPOn A α) (hB : IsUPOn B α) :
    ∃ (c p γ : Ordinal.{u}) (A' B' : Set (Ordinal.{u})),
      0 < p ∧ Order.IsSuccLimit γ ∧ α = c + p * γ ∧
      IsPeriodicOn A' (p * γ) ∧ IsPeriodicOn B' (p * γ) ∧
      (∀ ξ β : Ordinal.{u}, ξ < γ → β < p → (p * ξ + β ∈ A' ↔ β ∈ A')) ∧
      (∀ ξ β : Ordinal.{u}, ξ < γ → β < p → (p * ξ + β ∈ B' ↔ β ∈ B')) ∧
      (∀ β : Ordinal.{u}, β < p * γ → (c + β ∈ A ↔ β ∈ A')) ∧
      (∀ β : Ordinal.{u}, β < p * γ → (c + β ∈ B ↔ β ∈ B')) := by
  obtain ⟨c₁, β₁, η₁, n₁, hn₁, hη₁, hα₁, hp₁⟩ := isUPOn_nf_period hA
  obtain ⟨c₂, β₂, η₂, n₂, hn₂, hη₂, hα₂, hp₂⟩ := isUPOn_nf_period hB
  rcases lt_trichotomy β₁ β₂ with hlt | heq | hgt
  · exact sync_lt_case hn₁ hn₂ hη₁ hη₂ hα₁ hα₂ hp₁ hp₂ hlt
  · subst heq
    set β := β₁
    have hη_sum : β + η₁ = β + η₂ := by
      have h1 : lastExp α = β + η₁ := by
        rw [hα₁, omega_opow_mul_nat_mul_opow hn₁ hη₁]
        exact lastExp_eq_of_eq_add_opow rfl
      have h2 : lastExp α = β + η₂ := by
        rw [hα₂, omega_opow_mul_nat_mul_opow hn₂ hη₂]
        exact lastExp_eq_of_eq_add_opow rfl
      exact h1.symm.trans h2
    have hη_eq : η₁ = η₂ := add_left_cancel hη_sum
    subst hη_eq
    set η := η₁
    have hη_lim : Order.IsSuccLimit (ω ^ η) := by
      rw [← lastExp_pos_iff_isSuccLimit, lastExp_opow]; exact hη₁
    set p := ω ^ β * (n₁ * n₂)
    have hp_pos : 0 < p := mul_pos (opow_omega_pos β) (by exact_mod_cast Nat.mul_pos hn₁ hn₂)
    by_cases hη_one : η = 1
    · -- Case 2.2: η = 1 (γ = ω)
      subst hη_one
      rw [opow_one] at hα₁ hα₂ hp₁ hp₂
      set p1 := ω ^ β * n₁
      set p2 := ω ^ β * n₂
      have hp1_pos : 0 < p1 := mul_pos (opow_omega_pos β) (by exact_mod_cast hn₁)
      have hp2_pos : 0 < p2 := mul_pos (opow_omega_pos β) (by exact_mod_cast hn₂)
      -- Shift both offsets by one period so both are right multiples of ω^β
      let c1' := c₁ + p1
      let c2' := c₂ + p2
      have hc1'_α : α = c1' + p1 * ω := by
        have := (nf_period_shift_by_mul hn₁ zero_lt_one (by simpa [opow_one] using hα₁)
          (by simpa [opow_one] using hp₁)
          (by rw [hα₁]; exact (add_lt_add_iff_left c₁).mpr (by
            simpa [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hp1_pos))
          ⟨1, (mul_one p1).symm⟩).1
        simpa [c1', p1, opow_one] using this
      have hc1'_per : ∀ ξ x : Ordinal.{u}, ξ < ω → x < p1 → (c1' + (p1 * ξ + x) ∈ A ↔ c1' + x ∈ A) := by
        have := (nf_period_shift_by_mul hn₁ zero_lt_one (by simpa [opow_one] using hα₁)
          (by simpa [opow_one] using hp₁)
          (by rw [hα₁]; exact (add_lt_add_iff_left c₁).mpr (by
            simpa [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hp1_pos))
          ⟨1, (mul_one p1).symm⟩).2
        simpa [c1', p1, opow_one] using this
      have hc2'_α : α = c2' + p2 * ω := by
        have := (nf_period_shift_by_mul hn₂ zero_lt_one (by simpa [opow_one] using hα₂)
          (by simpa [opow_one] using hp₂)
          (by rw [hα₂]; exact (add_lt_add_iff_left c₂).mpr (by
            simpa [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hp2_pos))
          ⟨1, (mul_one p2).symm⟩).1
        simpa [c2', p2, opow_one] using this
      have hc2'_per : ∀ ξ x : Ordinal.{u}, ξ < ω → x < p2 → (c2' + (p2 * ξ + x) ∈ B ↔ c2' + x ∈ B) := by
        have := (nf_period_shift_by_mul hn₂ zero_lt_one (by simpa [opow_one] using hα₂)
          (by simpa [opow_one] using hp₂)
          (by rw [hα₂]; exact (add_lt_add_iff_left c₂).mpr (by
            simpa [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 hp2_pos))
          ⟨1, (mul_one p2).symm⟩).2
        simpa [c2', p2, opow_one] using this
      -- Helper: if c_a ≤ c_b, both multiples of ω^β, c_b < α = c_a + (ω^β * n_a) * ω,
      -- then shifting A from c_a to c_b preserves period ω^β * n_a!
      have shift_same_omega : ∀ (X : Set (Ordinal.{u})) (ca cb : Ordinal.{u}) (na nb : ℕ),
          0 < na → 0 < nb →
          α = ca + (ω ^ β * na) * ω → α = cb + (ω ^ β * nb) * ω →
          IsMultiple ca (ω ^ β) → IsMultiple cb (ω ^ β) → ca ≤ cb →
          (∀ ξ x : Ordinal.{u}, ξ < ω → x < ω ^ β * na →
            (ca + ((ω ^ β * na) * ξ + x) ∈ X ↔ ca + x ∈ X)) →
          α = cb + (ω ^ β * na) * ω ∧
          ∀ ξ x : Ordinal.{u}, ξ < ω → x < ω ^ β * na →
            (cb + ((ω ^ β * na) * ξ + x) ∈ X ↔ cb + x ∈ X) := by
        intro X ca cb na nb hna hnb hca hcb hma hmb hle hpx
        obtain ⟨qa, _, hqa⟩ := hma
        obtain ⟨qb, _, hqb⟩ := hmb
        have hqle : qa ≤ qb := (ord_mul_le_mul_iff_left (opow_omega_pos β)).mp (by rwa [← hqa, ← hqb])
        obtain ⟨qd, hqd⟩ := exists_sub_of_le hqle
        have hd_eq : cb = ca + ω ^ β * qd := by rw [hqb, hqa, hqd, mul_add]
        have hcb_lt : cb < α := by
          rw [hcb]; exact lt_add_of_pos_right _ (mul_pos (mul_pos (opow_omega_pos β) (by exact_mod_cast hnb)) omega0_pos)
        have hqd_lt : qd < ω := by
          have h1 : ω ^ β * qd < (ω ^ β * na) * ω := (add_lt_add_iff_left ca).mp (by rwa [← hd_eq, ← hca])
          rw [omega_opow_mul_nat_mul_omega hna, opow_add_one] at h1
          exact (ord_mul_lt_mul_iff_left (opow_omega_pos β)).mp h1
        obtain ⟨k, hk⟩ := lt_omega0.mp hqd_lt
        let s : ℕ := k % na
        let t : ℕ := k / na
        have hkt : ω ^ β * qd = (ω ^ β * na) * t + ω ^ β * s := by
          rw [hk, mul_assoc, ← mul_add]
          congr 1; exact_mod_cast (Nat.div_add_mod k na).symm
        have hα_cb : α = cb + (ω ^ β * na) * ω := by
          rw [hcb, omega_opow_mul_nat_mul_omega hnb, omega_opow_mul_nat_mul_omega hna]
        refine ⟨hα_cb, fun ξ x hξ hx => ?_⟩
        rw [hd_eq, hkt, add_assoc]
        obtain ⟨m, hm⟩ := lt_omega0.mp hξ
        rw [hm]
        -- Write ω^β * s + x in terms of period ω^β * na:
        have hs_lt : ω ^ β * s < ω ^ β * na :=
          mul_lt_mul_of_pos_left (by exact_mod_cast Nat.mod_lt k hna) (opow_omega_pos β)
        have hx_sum_lt : ∀ m₀ : ℕ, (ω ^ β * na) * t + (ω ^ β * s + ((ω ^ β * na) * m₀ + x)) =
            (ω ^ β * na) * (t + m₀) + (ω ^ β * s + x) := by
          intro m₀
          have hcomm_s : ω ^ β * s + (ω ^ β * na) * m₀ = (ω ^ β * na) * m₀ + ω ^ β * s := by
            by_cases hm0 : m₀ = 0
            · simp [hm0]
            · -- ω^β * s < ω^β * na ≤ (ω^β * na) * m₀, WAIT: it's NOT absorbed when m₀ ≥ 1 and s > 0!
              -- Because ω^β * (s + na * m₀) = ω^β * (na * m₀ + s) in ℕ!
              rw [mul_assoc, ← mul_add, ← mul_add]
              congr 1; exact_mod_cast Nat.add_comm s (na * m₀)
          calc (ω ^ β * na) * t + (ω ^ β * s + ((ω ^ β * na) * m₀ + x))
              = (ω ^ β * na) * t + ((ω ^ β * s + (ω ^ β * na) * m₀) + x) := by rw [add_assoc]
            _ = (ω ^ β * na) * t + (((ω ^ β * na) * m₀ + ω ^ β * s) + x) := by rw [hcomm_s]
            _ = ((ω ^ β * na) * t + (ω ^ β * na) * m₀) + (ω ^ β * s + x) := by simp only [add_assoc]
            _ = (ω ^ β * na) * (t + m₀) + (ω ^ β * s + x) := by rw [← mul_add]
        have hstep : ∀ y : Ordinal.{u}, y < ω ^ β * na →
            (∀ j : ℕ, ca + ((ω ^ β * na) * (j : Ordinal.{u}) + (ω ^ β * s + y)) ∈ X ↔
              ca + (ω ^ β * s + y) ∈ X) := by
          intro y hy j
          by_cases hsy : ω ^ β * s + y < ω ^ β * na
          · rw [hpx j (ω ^ β * s + y) (natCast_lt_omega0 j) hsy]
          · push Not at hsy
            obtain ⟨z, hz⟩ := exists_sub_of_le hsy
            have hz_lt : z < ω ^ β * na := by
              have h1 : ω ^ β * na + z < ω ^ β * na + ω ^ β * na := by
                rw [← hz]; exact lt_of_lt_of_le ((add_lt_add_iff_left _).mpr hy) (add_le_add_left hs_lt.le _)
              exact (add_lt_add_iff_left _).mp h1
            rw [hz, ← add_assoc ((ω ^ β * na) * j),
              show (ω ^ β * na) * (j : Ordinal.{u}) + ω ^ β * na = (ω ^ β * na) * ((j + 1 : ℕ) : Ordinal.{u}) by
                rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one],
              hpx (j + 1 : ℕ) z (natCast_lt_omega0 _) hz_lt,
              show ca + (ω ^ β * na + z) = ca + ((ω ^ β * na) * (1 : Ordinal.{u}) + z) by rw [mul_one],
              hpx 1 z one_lt_omega0 hz_lt]
        have hL := hx_sum_lt m
        have hR := hx_sum_lt 0
        rw [Nat.cast_zero, mul_zero, zero_add] at hR
        rw [show ca + ((ω ^ β * na) * t + ω ^ β * s + ((ω ^ β * na) * m + x)) = ca + ((ω ^ β * na) * t + (ω ^ β * s + ((ω ^ β * na) * m + x))) by simp only [add_assoc], hL]
        rw [show ca + ((ω ^ β * na) * t + ω ^ β * s) + x = ca + ((ω ^ β * na) * t + (ω ^ β * s + x)) by simp only [add_assoc], hR]
        rw [show (t : Ordinal.{u}) + (m : Ordinal.{u}) = ((t + m : ℕ) : Ordinal.{u}) from (Nat.cast_add t m).symm]
        rw [show (t : Ordinal.{u}) + (0 : Ordinal.{u}) = ((t : ℕ) : Ordinal.{u}) by simp]
        rw [hstep x hx (t + m), hstep x hx t]
      have hma : IsMultiple c1' (ω ^ β) :=
        (isMultiple_add_iff_parent c₁ p1 β hp1_pos).mpr ⟨n₁, by exact_mod_cast hn₁, rfl⟩
      have hmb : IsMultiple c2' (ω ^ β) :=
        (isMultiple_add_iff_parent c₂ p2 β hp2_pos).mpr ⟨n₂, by exact_mod_cast hn₂, rfl⟩
      rcases le_total c1' c2' with hle | hle
      · obtain ⟨hA_c, hA_p⟩ := shift_same_omega A c1' c2' n₁ n₂ hn₁ hn₂ hc1'_α hc2'_α hma hmb hle hc1'_per
        have hA_ext := nf_period_mul_nat hn₁ hn₂ zero_lt_one (by simpa [opow_one] using hA_c) (by simpa [opow_one] using hA_p)
        have hB_ext := nf_period_mul_nat hn₂ hn₁ zero_lt_one (by simpa [opow_one] using hc2'_α) (by simpa [opow_one] using hc2'_per)
        have hcomm : ω ^ β * ((n₂ : Ordinal.{u}) * (n₁ : Ordinal.{u})) = p := by
          show ω ^ β * ((n₂ : Ordinal.{u}) * (n₁ : Ordinal.{u})) = ω ^ β * ((n₁ : Ordinal.{u}) * (n₂ : Ordinal.{u}))
          rw [← ord_natCast_mul, ← ord_natCast_mul, Nat.mul_comm]
        have hAp : ∀ ξ x : Ordinal.{u}, ξ < ω → x < p → (c2' + (p * ξ + x) ∈ A ↔ c2' + x ∈ A) :=
          fun ξ x hξ hx => hA_ext.2 ξ x (by simpa [opow_one] using hξ) hx
        have hBp : ∀ ξ x : Ordinal.{u}, ξ < ω → x < p → (c2' + (p * ξ + x) ∈ B ↔ c2' + x ∈ B) := by
          intro ξ x hξ hx
          have := hB_ext.2 ξ x (by simpa [opow_one] using hξ) (by rwa [hcomm])
          rwa [hcomm] at this
        refine ⟨c2', p, ω, shiftSet c2' A, shiftSet c2' B, hp_pos, isSuccLimit_omega0,
          by simpa [opow_one, p] using hA_ext.1,
          ⟨p, ω, hp_pos, isSuccLimit_omega0, rfl, hAp⟩,
          ⟨p, ω, hp_pos, isSuccLimit_omega0, rfl, hBp⟩,
          hAp, hBp, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
      · obtain ⟨hB_c, hB_p⟩ := shift_same_omega B c2' c1' n₂ n₁ hn₂ hn₁ hc2'_α hc1'_α hmb hma hle hc2'_per
        have hA_ext := nf_period_mul_nat hn₁ hn₂ zero_lt_one (by simpa [opow_one] using hc1'_α) (by simpa [opow_one] using hc1'_per)
        have hB_ext := nf_period_mul_nat hn₂ hn₁ zero_lt_one (by simpa [opow_one] using hB_c) (by simpa [opow_one] using hB_p)
        have hcomm : ω ^ β * ((n₂ : Ordinal.{u}) * (n₁ : Ordinal.{u})) = p := by
          show ω ^ β * ((n₂ : Ordinal.{u}) * (n₁ : Ordinal.{u})) = ω ^ β * ((n₁ : Ordinal.{u}) * (n₂ : Ordinal.{u}))
          rw [← ord_natCast_mul, ← ord_natCast_mul, Nat.mul_comm]
        have hAp : ∀ ξ x : Ordinal.{u}, ξ < ω → x < p → (c1' + (p * ξ + x) ∈ A ↔ c1' + x ∈ A) :=
          fun ξ x hξ hx => hA_ext.2 ξ x (by simpa [opow_one] using hξ) hx
        have hBp : ∀ ξ x : Ordinal.{u}, ξ < ω → x < p → (c1' + (p * ξ + x) ∈ B ↔ c1' + x ∈ B) := by
          intro ξ x hξ hx
          have := hB_ext.2 ξ x (by simpa [opow_one] using hξ) (by rwa [hcomm])
          rwa [hcomm] at this
        refine ⟨c1', p, ω, shiftSet c1' A, shiftSet c1' B, hp_pos, isSuccLimit_omega0,
          by simpa [opow_one, p] using hA_ext.1,
          ⟨p, ω, hp_pos, isSuccLimit_omega0, rfl, hAp⟩,
          ⟨p, ω, hp_pos, isSuccLimit_omega0, rfl, hBp⟩,
          hAp, hBp, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    · -- Case 2.1: η > 1; set c' = max c₁ c₂ + ω^(β+1)
      have hη_gt : 1 < η := lt_of_le_of_ne (Order.one_le_iff_pos.mpr hη₁) (Ne.symm hη_one)
      let c' := max c₁ c₂ + ω ^ (β + 1)
      have hc'_lt : c' < α := by
        have hω1_lt : ω ^ (β + 1) < ω ^ (β + η) :=
          (opow_lt_opow_iff_right one_lt_omega0).mpr ((add_lt_add_iff_left β).mpr hη_gt)
        have h1 : c₁ < α := by rw [hα₁]; exact lt_add_of_pos_right _ (mul_pos (mul_pos (opow_omega_pos β) (by exact_mod_cast hn₁)) (opow_omega_pos η))
        have h2 : c₂ < α := by rw [hα₂]; exact lt_add_of_pos_right _ (mul_pos (mul_pos (opow_omega_pos β) (by exact_mod_cast hn₂)) (opow_omega_pos η))
        have hm_lt : max c₁ c₂ < α := max_lt h1 h2
        rcases le_total c₁ c₂ with hle | hle
        · show max c₁ c₂ + ω ^ (β + 1) < α; rw [max_eq_right hle]
          obtain ⟨d, hd⟩ := exists_sub_of_le hle
          rw [show c₂ + ω ^ (β + 1) = c₁ + (d + ω ^ (β + 1)) by rw [hd, add_assoc], hα₁,
            omega_opow_mul_nat_mul_opow hn₁ hη₁, opow_add]
          apply (add_lt_add_iff_left c₁).mpr
          have hd_lt : d < ω ^ (β + η) := by
            rw [hα₁, omega_opow_mul_nat_mul_opow hn₁ hη₁, hd] at h2
            exact (add_lt_add_iff_left c₁).mp h2
          rw [← opow_add]
          exact isPrincipal_add_omega0_opow (β + η) hd_lt hω1_lt
        · show max c₁ c₂ + ω ^ (β + 1) < α; rw [max_eq_left hle, hα₁, omega_opow_mul_nat_mul_opow hn₁ hη₁]
          exact (add_lt_add_iff_left c₁).mpr hω1_lt
      have shift_ge : ∀ (X : Set (Ordinal.{u})) (ci : Ordinal.{u}) (ni : ℕ),
          0 < ni → ci ≤ max c₁ c₂ → α = ci + (ω ^ β * ni) * ω ^ η →
          (∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < ω ^ β * ni →
            (ci + ((ω ^ β * ni) * ξ + x) ∈ X ↔ ci + x ∈ X)) →
          α = c' + (ω ^ β * ni) * ω ^ η ∧
          ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < ω ^ β * ni →
            (c' + ((ω ^ β * ni) * ξ + x) ∈ X ↔ c' + x ∈ X) := by
        intro X ci ni hni hle hαi hpi
        obtain ⟨di, hdi⟩ := exists_sub_of_le hle
        have hc'_eq : c' = ci + (di + ω ^ (β + 1)) := by simp only [c', hdi, add_assoc]
        have hmult : IsMultiple (di + ω ^ (β + 1)) (ω ^ (β + 1)) :=
          (isMultiple_opow_iff_parent _ _).mpr ⟨di, β + 1, rfl, le_rfl⟩
        obtain ⟨s, _, hs⟩ := hmult
        have hmul_p : ∃ q : Ordinal.{u}, di + ω ^ (β + 1) = (ω ^ β * ni) * q :=
          ⟨ω * s, by rw [hs, ← omega_opow_mul_nat_mul_omega hni, mul_assoc]⟩
        have hsh := nf_period_shift_by_mul hni hη₁ hαi hpi (hc'_eq ▸ hc'_lt) hmul_p
        exact hc'_eq ▸ hsh
      obtain ⟨hA_c, hA_p⟩ := shift_ge A c₁ n₁ hn₁ (le_max_left _ _) hα₁ hp₁
      obtain ⟨hB_c, hB_p⟩ := shift_ge B c₂ n₂ hn₂ (le_max_right _ _) hα₂ hp₂
      have hA_ext := nf_period_mul_nat hn₁ hn₂ hη₁ hA_c hA_p
      have hB_ext := nf_period_mul_nat hn₂ hn₁ hη₁ hB_c hB_p
      have hcomm : ω ^ β * ((n₂ : Ordinal.{u}) * (n₁ : Ordinal.{u})) = p := by
          show ω ^ β * ((n₂ : Ordinal.{u}) * (n₁ : Ordinal.{u})) = ω ^ β * ((n₁ : Ordinal.{u}) * (n₂ : Ordinal.{u}))
          rw [← ord_natCast_mul, ← ord_natCast_mul, Nat.mul_comm]
      have hAp : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < p → (c' + (p * ξ + x) ∈ A ↔ c' + x ∈ A) :=
        fun ξ x hξ hx => hA_ext.2 ξ x hξ hx
      have hBp : ∀ ξ x : Ordinal.{u}, ξ < ω ^ η → x < p → (c' + (p * ξ + x) ∈ B ↔ c' + x ∈ B) := by
        intro ξ x hξ hx
        have := hB_ext.2 ξ x hξ (by rwa [hcomm])
        rwa [hcomm] at this
      refine ⟨c', p, ω ^ η, shiftSet c' A, shiftSet c' B, hp_pos, hη_lim,
        by simpa [p] using hA_ext.1,
        ⟨p, ω ^ η, hp_pos, hη_lim, rfl, hAp⟩,
        ⟨p, ω ^ η, hp_pos, hη_lim, rfl, hBp⟩,
        hAp, hBp, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · obtain ⟨c, p, γ, B', A', hp, hγ, hα, hB', hA', hpB, hpA, hmB, hmA⟩ :=
      sync_lt_case hn₂ hn₁ hη₂ hη₁ hα₂ hα₁ hp₂ hp₁ hgt
    exact ⟨c, p, γ, A', B', hp, hγ, hα, hA', hB', hpA, hpB, hmA, hmB⟩

/-! ### Corollary 3.6 and Lemma 3.7: Boolean and `H0` closure -/

lemma isUPOn_empty {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) : IsUPOn ∅ α :=
  isUPOn_of_spec (c := 0) (p := 1) (γ := α) zero_lt_one hα (by simp) (fun _ _ _ _ => by simp)

lemma isUPOn_univ {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) : IsUPOn Set.univ α :=
  isUPOn_of_spec (c := 0) (p := 1) (γ := α) zero_lt_one hα (by simp) (fun _ _ _ _ => by simp)

lemma isUPOn_compl {A : Set (Ordinal.{u})} {α : Ordinal.{u}} (hA : IsUPOn A α) :
    IsUPOn Aᶜ α := by
  obtain ⟨c, p, γ, hp, hγ, hα, hper⟩ := isUPOn_iff_spec.mp hA
  exact isUPOn_of_spec hp hγ hα fun ξ x hξ hx => not_congr (hper ξ x hξ hx)

lemma isUPOn_union {A B : Set (Ordinal.{u})} {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    (hA : IsUPOn A α) (hB : IsUPOn B α) : IsUPOn (A ∪ B) α := by
  obtain ⟨c, p, γ, A', B', hp, hγ, hα_eq, _, _, hpA, hpB, hmA, hmB⟩ :=
    isUPOn_sync α A B hα hA hB
  refine isUPOn_of_spec hp hγ hα_eq fun ξ x hξ hx => ?_
  have h1 : p * ξ + x < p * γ := by
    calc p * ξ + x < p * ξ + p := (add_lt_add_iff_left _).mpr hx
      _ = p * (ξ + 1) := by rw [mul_add, mul_one]
      _ ≤ p * γ := mul_le_mul_right (hγ.succ_lt hξ).le p
  have h2 : x < p * γ := by
    calc x < p := hx
      _ = p * 1 := (mul_one _).symm
      _ ≤ p * γ := mul_le_mul_right (Order.one_le_iff_pos.mpr hγ.bot_lt) p
  simp only [Set.mem_union, hmA _ h1, hmB _ h1, hmA _ h2, hmB _ h2, hpA ξ x hξ hx, hpB ξ x hξ hx]

lemma isUPOn_inter {A B : Set (Ordinal.{u})} {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    (hA : IsUPOn A α) (hB : IsUPOn B α) : IsUPOn (A ∩ B) α := by
  have := isUPOn_compl (isUPOn_union hα (isUPOn_compl hA) (isUPOn_compl hB))
  simpa [Set.compl_union] using this

lemma isUPOn_of_bounded {A : Set (Ordinal.{u})} {α b : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) (hb : b < α) (hsub : ∀ x < α, x ∈ A → x < b) :
    IsUPOn A α := by
  obtain ⟨d, hd, hd_lim⟩ := ord_isSuccLimit_sub hα hb
  refine isUPOn_of_spec (c := b) (p := 1) (γ := d) zero_lt_one hd_lim (by simpa [one_mul] using hd)
    fun ξ x hξ hx => ?_
  have h1 : b + (1 * ξ + x) < α := by
    rw [hd]; apply (add_lt_add_iff_left b).mpr; rw [one_mul]
    have hx0 : x = 0 := by
      have : x < 1 := hx; exact Order.lt_one_iff.mp this
    simpa [hx0] using hξ
  have h2 : b + x < α := by
    rw [hd]; apply (add_lt_add_iff_left b).mpr
    have hx0 : x = 0 := Order.lt_one_iff.mp hx
    simpa [hx0] using hd_lim.bot_lt
  constructor
  · intro hm; exact absurd (hsub _ h1 hm) (not_lt.mpr (ord_le_add_right _ _))
  · intro hm; exact absurd (hsub _ h2 hm) (not_lt.mpr (ord_le_add_right _ _))

lemma isUPOn_congr {A B : Set (Ordinal.{u})} {α : Ordinal.{u}}
    (h : ∀ x < α, x ∈ A ↔ x ∈ B) (hA : IsUPOn A α) : IsUPOn B α := by
  obtain ⟨c, p, γ, hp, hγ, hα, hper⟩ := isUPOn_iff_spec.mp hA
  refine isUPOn_of_spec hp hγ hα fun ξ x hξ hx => ?_
  have h1 : c + (p * ξ + x) < α := by
    rw [hα]; apply (add_lt_add_iff_left c).mpr
    calc p * ξ + x < p * ξ + p := (add_lt_add_iff_left _).mpr hx
      _ = p * (ξ + 1) := by rw [mul_add, mul_one]
      _ ≤ p * γ := mul_le_mul_right (hγ.succ_lt hξ).le p
  have h2 : c + x < α := by
    rw [hα]; apply (add_lt_add_iff_left c).mpr
    calc x < p := hx
      _ = p * 1 := (mul_one _).symm
      _ ≤ p * γ := mul_le_mul_right (Order.one_le_iff_pos.mpr hγ.bot_lt) p
  rw [← h _ h1, ← h _ h2, hper ξ x hξ hx]

lemma H0_empty (Ω : Ordinal.{u}) : (∅ : Set (Ordinal.{u})) ∈ H0 Ω :=
  fun _ _ hlim => isUPOn_empty hlim

lemma H0_univ (Ω : Ordinal.{u}) : (Set.univ : Set (Ordinal.{u})) ∈ H0 Ω :=
  fun _ _ hlim => isUPOn_univ hlim

lemma H0_compl {Ω : Ordinal.{u}} {A : Set (Ordinal.{u})} (hA : A ∈ H0 Ω) : Aᶜ ∈ H0 Ω :=
  fun β hβ hlim => isUPOn_compl (hA β hβ hlim)

lemma H0_union {Ω : Ordinal.{u}} {A B : Set (Ordinal.{u})} (hA : A ∈ H0 Ω) (hB : B ∈ H0 Ω) :
    A ∪ B ∈ H0 Ω :=
  fun β hβ hlim => isUPOn_union hlim (hA β hβ hlim) (hB β hβ hlim)

lemma H0_inter {Ω : Ordinal.{u}} {A B : Set (Ordinal.{u})} (hA : A ∈ H0 Ω) (hB : B ∈ H0 Ω) :
    A ∩ B ∈ H0 Ω :=
  fun β hβ hlim => isUPOn_inter hlim (hA β hβ hlim) (hB β hβ hlim)

lemma H0_of_le {Ω₁ Ω₂ : Ordinal.{u}} (hle : Ω₁ ≤ Ω₂) {A : Set (Ordinal.{u})} (hA : A ∈ H0 Ω₂) :
    A ∈ H0 Ω₁ :=
  fun β hβ hlim => hA β (hβ.trans hle) hlim

lemma H0_congr {Ω : Ordinal.{u}} {A B : Set (Ordinal.{u})}
    (h : ∀ x < Ω, x ∈ A ↔ x ∈ B) (hA : A ∈ H0 Ω) : B ∈ H0 Ω :=
  fun β hβ hlim => isUPOn_congr (fun x hx => h x (hx.trans_le hβ)) (hA β hβ hlim)

lemma H0_Iio (Ω a : Ordinal.{u}) : Set.Iio a ∈ H0 Ω := by
  intro β _ hlim
  by_cases ha : a < β
  · exact isUPOn_of_bounded hlim ha fun _ _ hx => hx
  · push Not at ha
    exact isUPOn_congr (fun x hx => by simp [hx.trans_le ha]) (isUPOn_univ hlim)

lemma H0_Iic (Ω a : Ordinal.{u}) : Set.Iic a ∈ H0 Ω := by
  intro β _ hlim
  by_cases ha : a < β
  · exact isUPOn_of_bounded hlim (hlim.succ_lt ha) fun _ _ hx => lt_of_le_of_lt hx (lt_add_one a)
  · push Not at ha
    exact isUPOn_congr (fun x hx => by simp [(hx.trans_le ha).le]) (isUPOn_univ hlim)

lemma H0_Ici (Ω a : Ordinal.{u}) : Set.Ici a ∈ H0 Ω := by
  simpa using H0_compl (H0_Iio Ω a)

lemma H0_Ioi (Ω a : Ordinal.{u}) : Set.Ioi a ∈ H0 Ω := by
  simpa using H0_compl (H0_Iic Ω a)

lemma H0_Ico (Ω a b : Ordinal.{u}) : Set.Ico a b ∈ H0 Ω :=
  H0_inter (H0_Ici Ω a) (H0_Iio Ω b)

lemma H0_Ioc (Ω a b : Ordinal.{u}) : Set.Ioc a b ∈ H0 Ω :=
  H0_inter (H0_Ioi Ω a) (H0_Iic Ω b)

lemma H0_singleton (Ω a : Ordinal.{u}) : ({a} : Set (Ordinal.{u})) ∈ H0 Ω := by
  have heq : ({a} : Set (Ordinal.{u})) = Set.Iic a ∩ Set.Ici a := by
    ext x; simp [le_antisymm_iff]
  rw [heq]; exact H0_inter (H0_Iic Ω a) (H0_Ici Ω a)

lemma H0_add_left_shift {a b : Ordinal.{u}} {A : Set (Ordinal.{u})} (hA : A ∈ H0 b) :
    {x | a ≤ x ∧ x - a ∈ A} ∈ H0 (a + b) := by
  intro β hβ hlim
  by_cases hle : β ≤ a
  · exact isUPOn_congr (fun x hx => by simp [not_le.mpr (hx.trans_le hle)]) (isUPOn_empty hlim)
  · push Not at hle
    obtain ⟨β', hβeq, hβ'_lim⟩ := ord_isSuccLimit_sub hlim hle
    have hβ'_le : β' ≤ b := (add_le_add_iff_left a).mp (hβeq ▸ hβ)
    obtain ⟨c, p, γ, hp, hγ, hβ'_eq, hper⟩ := isUPOn_iff_spec.mp (hA β' hβ'_le hβ'_lim)
    refine isUPOn_of_spec (c := a + c) hp hγ (by rw [hβeq, hβ'_eq, add_assoc]) fun ξ x hξ hx => ?_
    have h1 : a ≤ a + c + (p * ξ + x) := by rw [add_assoc]; exact ord_le_add_right _ _
    have h2 : a ≤ a + c + x := by rw [add_assoc]; exact ord_le_add_right _ _
    have hs1 : (a + c + (p * ξ + x)) - a = c + (p * ξ + x) := by
      rw [add_assoc, Ordinal.add_sub_cancel]
    have hs2 : (a + c + x) - a = c + x := by
      rw [add_assoc, Ordinal.add_sub_cancel]
    change (a ≤ _ ∧ _) ↔ (a ≤ _ ∧ _)
    simp only [h1, h2, true_and, hs1, hs2]
    exact hper ξ x hξ hx

lemma H0_concat {a b : Ordinal.{u}} {A B : Set (Ordinal.{u})}
    (hA : A ∈ H0 a) (hB : B ∈ H0 b) :
    (A ∩ Set.Iio a) ∪ {x | a ≤ x ∧ x - a ∈ B} ∈ H0 (a + b) := by
  have h1 : A ∩ Set.Iio a ∈ H0 (a + b) := by
    intro β hβ hlim
    by_cases hle : β ≤ a
    · exact isUPOn_inter hlim (hA β hle hlim) (H0_Iio _ a β hβ hlim)
    · push Not at hle
      exact isUPOn_of_bounded hlim hle fun _ _ hx => hx.2
  exact H0_union h1 (H0_add_left_shift hB)

/-- Repeating a pattern `A` of length `p` for `α` copies: `{x | x / p < α ∧ x % p ∈ A}`. -/
def iterSet (p : Ordinal.{u}) (A : Set (Ordinal.{u})) : Set (Ordinal.{u}) :=
  {x | x % p ∈ A}

lemma H0_iterSet {p α : Ordinal.{u}} (hp : 0 < p) {A : Set (Ordinal.{u})} (hA : A ∈ H0 p) :
    iterSet p A ∈ H0 (p * α) := by
  intro β hβ hlim
  have hdiv_eq : β = p * (β / p) + β % p := (div_add_mod β p).symm
  by_cases hmod : β % p = 0
  · rw [hmod, add_zero] at hdiv_eq
    set q := β / p
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hdiv_eq
      exact hlim.bot_lt.ne' hdiv_eq
    by_cases hql : Order.IsSuccLimit q
    · refine isUPOn_of_spec (c := 0) hp hql (by simpa [zero_add] using hdiv_eq) fun ξ x hξ hx => ?_
      simp only [zero_add, iterSet, Set.mem_ofPred_eq, mul_add_mod_self, mod_eq_of_lt hx]
    · -- q is a successor ordinal q₀ + 1; then p is a limit ordinal!
      obtain ⟨q₀, hq₀⟩ := ord_eq_succ_of_not_isSuccLimit hq_pos hql
      have hp_lim : Order.IsSuccLimit p := by
        rw [Ordinal.isSuccLimit_iff]
        refine ⟨hp.ne', ?_⟩
        rw [Order.isSuccPrelimit_iff_succ_lt]
        intro x hx
        have h1 := hlim.succ_lt (show p * q₀ + x < β by
          rw [hdiv_eq, hq₀, mul_add, mul_one]; exact (add_lt_add_iff_left _).mpr hx)
        rw [hdiv_eq, hq₀, mul_add, mul_one, Order.succ_eq_add_one, add_assoc] at h1
        have h2 := (add_lt_add_iff_left _).mp h1
        rwa [← Order.succ_eq_add_one] at h2
      obtain ⟨c, p', γ, hp', hγ, hpeq, hper⟩ := isUPOn_iff_spec.mp (hA p le_rfl hp_lim)
      refine isUPOn_of_spec (c := p * q₀ + c) hp' hγ (by rw [hdiv_eq, hq₀, mul_add, mul_one, hpeq, add_assoc])
        fun ξ x hξ hx => ?_
      have hx1 : c + (p' * ξ + x) < p := by
        rw [hpeq]; apply (add_lt_add_iff_left c).mpr
        calc p' * ξ + x < p' * ξ + p' := (add_lt_add_iff_left _).mpr hx
          _ = p' * (ξ + 1) := by rw [mul_add, mul_one]
          _ ≤ p' * γ := mul_le_mul_right (hγ.succ_lt hξ).le p'
      have hx2 : c + x < p := by
        rw [hpeq]; apply (add_lt_add_iff_left c).mpr
        calc x < p' := hx
          _ = p' * 1 := (mul_one _).symm
          _ ≤ p' * γ := mul_le_mul_right (Order.one_le_iff_pos.mpr hγ.bot_lt) p'
      simp only [iterSet, Set.mem_ofPred_eq, add_assoc, mul_add_mod_self,
        mod_eq_of_lt hx1, mod_eq_of_lt hx2]
      exact hper ξ x hξ hx
  · -- β % p > 0, hence β % p is a limit ordinal < p!
    set r := β % p
    have hr_pos : 0 < r := pos_iff_ne_zero.mpr hmod
    have hr_lt : r < p := mod_lt β hp.ne'
    have hq_div_lt : p * (β / p) < β := by
      conv_rhs => rw [hdiv_eq]
      exact lt_add_of_pos_right _ hr_pos
    obtain ⟨r', hr'_eq, hr'_lim⟩ := ord_isSuccLimit_sub hlim hq_div_lt
    have hr_eq' : r' = r := add_left_cancel (hr'_eq.symm.trans hdiv_eq)
    have hr_lim : Order.IsSuccLimit r := hr_eq' ▸ hr'_lim
    obtain ⟨c, p', γ, hp', hγ, hreq, hper⟩ := isUPOn_iff_spec.mp (hA r hr_lt.le hr_lim)
    refine isUPOn_of_spec (c := p * (β / p) + c) hp' hγ (by calc β = p * (β / p) + r := hdiv_eq
      _ = p * (β / p) + (c + p' * γ) := by rw [hreq]
      _ = p * (β / p) + c + p' * γ := (add_assoc _ _ _).symm)
      fun ξ x hξ hx => ?_
    have hx1 : c + (p' * ξ + x) < p := by
      refine lt_trans ?_ hr_lt
      rw [hreq]; apply (add_lt_add_iff_left c).mpr
      calc p' * ξ + x < p' * ξ + p' := (add_lt_add_iff_left _).mpr hx
        _ = p' * (ξ + 1) := by rw [mul_add, mul_one]
        _ ≤ p' * γ := mul_le_mul_right (hγ.succ_lt hξ).le p'
    have hx2 : c + x < p := by
      refine lt_trans ?_ hr_lt
      rw [hreq]; apply (add_lt_add_iff_left c).mpr
      calc x < p' := hx
        _ = p' * 1 := (mul_one _).symm
        _ ≤ p' * γ := mul_le_mul_right (Order.one_le_iff_pos.mpr hγ.bot_lt) p'
    simp only [iterSet, Set.mem_ofPred_eq, add_assoc, mul_add_mod_self,
      mod_eq_of_lt hx1, mod_eq_of_lt hx2]
    exact hper ξ x hξ hx

/-- `U^1_β = {α | β < lastExp α}` (Lemma 4.4 and Corollary 4.5). -/
lemma mem_U1_iff_isMultiple {α β : Ordinal.{u}} :
    β < lastExp α ↔ 0 < α ∧ IsMultiple α (ω ^ (β + 1)) := by
  constructor
  · intro h
    have hα : 0 < α := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, lastExp_zero] at h; exact not_lt_bot h
    exact ⟨hα, (isMultiple_opow_iff_le_lastExp hα).mpr (Order.add_one_le_of_lt h)⟩
  · rintro ⟨hα, hm⟩
    have h1 := (isMultiple_opow_iff_le_lastExp hα).mp hm
    exact lt_of_lt_of_le (lt_add_one β) h1

lemma mem_U1_iff_mod_zero {α β : Ordinal.{u}} :
    β < lastExp α ↔ 0 < α ∧ α % ω ^ (β + 1) = 0 := by
  rw [mem_U1_iff_isMultiple]
  refine and_congr_right fun hα => ?_
  constructor
  · rintro ⟨ξ, _, rfl⟩; simp
  · intro hm
    have hd := div_add_mod α (ω ^ (β + 1))
    rw [hm, add_zero] at hd
    have hq_pos : 0 < α / ω ^ (β + 1) := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hd; exact hα.ne' hd.symm
    exact ⟨α / ω ^ (β + 1), hq_pos, hd.symm⟩

lemma U1_mem_H0 (Ω β : Ordinal.{u}) : {α : Ordinal.{u} | β < lastExp α} ∈ H0 Ω := by
  have h0 : ({0} : Set (Ordinal.{u})) ∈ H0 (ω ^ (β + 1)) := H0_singleton _ 0
  have hit : iterSet (ω ^ (β + 1)) {0} ∈ H0 (ω ^ (β + 1) * Ω) := H0_iterSet (opow_omega_pos _) h0
  have hle : Ω ≤ ω ^ (β + 1) * Ω := by
    simpa [one_mul] using mul_le_mul_left (Order.one_le_iff_pos.mpr (opow_omega_pos (β + 1))) Ω
  have hres := H0_of_le hle hit
  have hdiff : iterSet (ω ^ (β + 1)) {0} ∩ Set.Ioi 0 ∈ H0 Ω := H0_inter hres (H0_Ioi Ω 0)
  refine H0_congr (fun x _ => ?_) hdiff
  simp only [Set.mem_inter_iff, iterSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioi,
    mem_U1_iff_mod_zero, and_comm]

lemma Lim_mem_H0 (Ω : Ordinal.{u}) : {α : Ordinal.{u} | Order.IsSuccLimit α} ∈ H0 Ω := by
  have heq : {α : Ordinal.{u} | Order.IsSuccLimit α} = {α : Ordinal.{u} | 0 < lastExp α} := by
    ext α; exact lastExp_pos_iff_isSuccLimit.symm
  rw [heq]; exact U1_mem_H0 Ω 0

/-! ### Part 2a: Icard topologies `ϑ_n`, neighborhood basis, `derivOp`, and `d_n(Ω) = U^{n+1}_0` -/

lemma icardTop_mono {m k : ℕ} (h : m ≤ k) (Ω : Ordinal.{u}) :
    icardTop k Ω ≤ icardTop m Ω := by
  intro U hU
  induction hU with
  | basic U hmem =>
    apply TopologicalSpace.GenerateOpen.basic
    rcases hmem with (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨j, hj, β, rfl⟩
    · exact Or.inl (Or.inl ⟨a, rfl⟩)
    · exact Or.inl (Or.inr ⟨b, rfl⟩)
    · exact Or.inr ⟨j, hj.trans h, β, rfl⟩
  | univ => exact TopologicalSpace.GenerateOpen.univ
  | inter _ _ _ _ ih1 ih2 => exact TopologicalSpace.GenerateOpen.inter _ _ ih1 ih2
  | sUnion _ _ ih => exact TopologicalSpace.GenerateOpen.sUnion _ ih

lemma isOpen_Ioi_icardTop (n : ℕ) (Ω a : Ordinal.{u}) :
    (icardTop n Ω).IsOpen {x | a < x.1} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl (Or.inl ⟨a, rfl⟩))

lemma isOpen_Iio_icardTop (n : ℕ) (Ω b : Ordinal.{u}) :
    (icardTop n Ω).IsOpen {x | x.1 < b} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl (Or.inr ⟨b, rfl⟩))

lemma isOpen_Iic_icardTop (n : ℕ) (Ω b : Ordinal.{u}) :
    (icardTop n Ω).IsOpen {x | x.1 ≤ b} := by
  have heq : {x : OrdSeg Ω | x.1 ≤ b} = {x | x.1 < b + 1} := by
    ext x; simp
  rw [heq]; exact isOpen_Iio_icardTop n Ω (b + 1)

lemma isOpen_inter_icardTop {n : ℕ} {Ω : Ordinal.{u}} {U V : Set (OrdSeg Ω)}
    (hU : (icardTop n Ω).IsOpen U) (hV : (icardTop n Ω).IsOpen V) :
    (icardTop n Ω).IsOpen (U ∩ V) :=
  (icardTop n Ω).isOpen_inter U V hU hV

lemma isOpen_sUnion_icardTop {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Set (OrdSeg Ω))}
    (hS : ∀ U ∈ S, (icardTop n Ω).IsOpen U) :
    (icardTop n Ω).IsOpen (⋃₀ S) :=
  (icardTop n Ω).isOpen_sUnion S hS

lemma isOpen_union_icardTop {n : ℕ} {Ω : Ordinal.{u}} {U V : Set (OrdSeg Ω)}
    (hU : (icardTop n Ω).IsOpen U) (hV : (icardTop n Ω).IsOpen V) :
    (icardTop n Ω).IsOpen (U ∪ V) := by
  rw [show U ∪ V = ⋃₀ ({U, V} : Set (Set (OrdSeg Ω))) by ext x; simp]
  exact isOpen_sUnion_icardTop fun W hW => by
    rcases hW with rfl | rfl; exact hU; exact hV

lemma isOpen_iUnion_icardTop {n : ℕ} {Ω : Ordinal.{u}} {ι : Type*} {F : ι → Set (OrdSeg Ω)}
    (hF : ∀ i, (icardTop n Ω).IsOpen (F i)) :
    (icardTop n Ω).IsOpen (⋃ i, F i) := by
  rw [show (⋃ i, F i) = ⋃₀ Set.range F by ext x; simp]
  exact isOpen_sUnion_icardTop fun _ ⟨i, hi⟩ => hi ▸ hF i

lemma isOpen_univ_icardTop (n : ℕ) (Ω : Ordinal.{u}) :
    (icardTop n Ω).IsOpen Set.univ :=
  (icardTop n Ω).isOpen_univ

lemma isOpen_empty_icardTop (n : ℕ) (Ω : Ordinal.{u}) :
    (icardTop n Ω).IsOpen ∅ := by
  have heq : (∅ : Set (OrdSeg Ω)) = ⋃₀ (∅ : Set (Set (OrdSeg Ω))) := by ext x; simp
  rw [heq]; exact isOpen_sUnion_icardTop fun _ h => nomatch h

lemma isOpen_Ioc_icardTop (n : ℕ) (Ω a b : Ordinal.{u}) :
    (icardTop n Ω).IsOpen {x | a < x.1 ∧ x.1 ≤ b} :=
  isOpen_inter_icardTop (isOpen_Ioi_icardTop n Ω a) (isOpen_Iic_icardTop n Ω b)

lemma isOpen_singleton_zero_icardTop (n : ℕ) (Ω : Ordinal.{u}) :
    (icardTop n Ω).IsOpen {x | x.1 = 0} := by
  have heq : {x : OrdSeg Ω | x.1 = 0} = {x | x.1 ≤ 0} := by
    ext x; exact ⟨fun h => Eq.le h, fun h => nonpos_iff_eq_zero.mp h⟩
  rw [heq]; exact isOpen_Iic_icardTop n Ω 0

lemma isOpen_singleton_succ_icardTop (n : ℕ) (Ω a : Ordinal.{u}) :
    (icardTop n Ω).IsOpen {x | x.1 = a + 1} := by
  have heq : {x : OrdSeg Ω | x.1 = a + 1} = {x | a < x.1 ∧ x.1 ≤ a + 1} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor
    · intro h; rw [h]; exact ⟨lt_add_one a, le_rfl⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h2 (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h1)
  rw [heq]; exact isOpen_Ioc_icardTop n Ω a (a + 1)

lemma isOpen_U_icardTop {m n : ℕ} (h : m ≤ n) (Ω β : Ordinal.{u}) :
    (icardTop n Ω).IsOpen {x | β < lastExp^[m] x.1} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨m, h, β, rfl⟩)



lemma isOpen_biInter_fin_icardTop {n k : ℕ} {Ω : Ordinal.{u}} {F : Fin k → Set (OrdSeg Ω)}
    (hF : ∀ i, (icardTop n Ω).IsOpen (F i)) :
    (icardTop n Ω).IsOpen (⋂ i : Fin k, F i) := by
  let := icardTop n Ω
  exact isOpen_iInter_of_finite hF

/-- Basic neighborhood of `x` in `ϑ_n` on `[0, Ω)`. -/
def basicNbhd (n : ℕ) (Ω : Ordinal.{u}) (x : OrdSeg Ω) (b : Ordinal.{u})
    (β : Fin n → Ordinal.{u}) : Set (OrdSeg Ω) :=
  {y | b < y.1 ∧ y.1 ≤ x.1 ∧
    ∀ m : Fin n, lastExp^[m.1 + 1] x.1 = 0 ∨ β m < lastExp^[m.1 + 1] y.1}

lemma isOpen_basicNbhd (n : ℕ) (Ω : Ordinal.{u}) (x : OrdSeg Ω) (b : Ordinal.{u})
    (β : Fin n → Ordinal.{u}) :
    (icardTop n Ω).IsOpen (basicNbhd n Ω x b β) := by
  have heq : basicNbhd n Ω x b β =
      {y : OrdSeg Ω | b < y.1 ∧ y.1 ≤ x.1} ∩
        ⋂ m : Fin n, (if lastExp^[m.1 + 1] x.1 = 0 then Set.univ
          else {y : OrdSeg Ω | β m < lastExp^[m.1 + 1] y.1}) := by
    ext y
    simp only [basicNbhd, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun m => ?_
    by_cases h0 : lastExp^[m.1 + 1] x.1 = 0
    · simp only [h0, ite_true, Set.mem_univ, true_or]
    · simp only [h0, ite_false, false_or, Set.mem_ofPred_eq]
  rw [heq]
  refine isOpen_inter_icardTop (isOpen_Ioc_icardTop n Ω b x.1) (isOpen_biInter_fin_icardTop fun m => ?_)
  by_cases h0 : lastExp^[m.1 + 1] x.1 = 0
  · rw [if_pos h0]; exact isOpen_univ_icardTop n Ω
  · rw [if_neg h0]; exact isOpen_U_icardTop (Nat.succ_le_of_lt m.2) Ω (β m)

lemma mem_basicNbhd {n : ℕ} {Ω : Ordinal.{u}} {x : OrdSeg Ω} {b : Ordinal.{u}}
    {β : Fin n → Ordinal.{u}} (hb : b < x.1)
    (hβ : ∀ m : Fin n, lastExp^[m.1 + 1] x.1 = 0 ∨ β m < lastExp^[m.1 + 1] x.1) :
    x ∈ basicNbhd n Ω x b β :=
  ⟨hb, le_rfl, hβ⟩

/-- Characterization of open sets in Icard's topology `ϑ_n` via `basicNbhd`. -/
lemma isOpen_icardTop_iff {n : ℕ} {Ω : Ordinal.{u}} {U : Set (OrdSeg Ω)} :
    (icardTop n Ω).IsOpen U ↔
      ∀ x ∈ U, x.1 = 0 ∨
        ∃ (b : Ordinal.{u}) (β : Fin n → Ordinal.{u}),
          b < x.1 ∧
          (∀ m : Fin n, lastExp^[m.1 + 1] x.1 = 0 ∨ β m < lastExp^[m.1 + 1] x.1) ∧
          basicNbhd n Ω x b β ⊆ U := by
  constructor
  · intro hU
    let τ : TopologicalSpace (OrdSeg Ω) :=
      { IsOpen := fun V => ∀ x ∈ V, x.1 = 0 ∨
          ∃ (b : Ordinal.{u}) (β : Fin n → Ordinal.{u}),
            b < x.1 ∧
            (∀ m : Fin n, lastExp^[m.1 + 1] x.1 = 0 ∨ β m < lastExp^[m.1 + 1] x.1) ∧
            basicNbhd n Ω x b β ⊆ V
        isOpen_univ := fun x _ => by
          by_cases hx : x.1 = 0
          · exact Or.inl hx
          · refine Or.inr ⟨0, fun _ => 0, pos_iff_ne_zero.mpr hx, fun m => ?_, fun _ _ => trivial⟩
            by_cases hm : lastExp^[m.1 + 1] x.1 = 0
            · exact Or.inl hm
            · exact Or.inr (pos_iff_ne_zero.mpr hm)
        isOpen_inter := fun V W hV hW x ⟨hxV, hxW⟩ => by
          by_cases hx : x.1 = 0
          · exact Or.inl hx
          · obtain ⟨b₁, β₁, hb₁, hβ₁, hsub₁⟩ := (hV x hxV).resolve_left hx
            obtain ⟨b₂, β₂, hb₂, hβ₂, hsub₂⟩ := (hW x hxW).resolve_left hx
            refine Or.inr ⟨max b₁ b₂, fun m => max (β₁ m) (β₂ m), max_lt hb₁ hb₂, ?_, ?_⟩
            · intro m
              rcases hβ₁ m with h0 | h1
              · exact Or.inl h0
              · rcases hβ₂ m with h0 | h2
                · exact Or.inl h0
                · exact Or.inr (max_lt h1 h2)
            · intro y ⟨hyb, hyx, hyβ⟩
              refine ⟨hsub₁ ⟨(le_max_left b₁ b₂).trans_lt hyb, hyx, fun m => ?_⟩,
                      hsub₂ ⟨(le_max_right b₁ b₂).trans_lt hyb, hyx, fun m => ?_⟩⟩
              · rcases hyβ m with h0 | h
                · exact Or.inl h0
                · exact Or.inr ((le_max_left _ _).trans_lt h)
              · rcases hyβ m with h0 | h
                · exact Or.inl h0
                · exact Or.inr ((le_max_right _ _).trans_lt h)
        isOpen_sUnion := fun S hS x ⟨V, hVS, hxV⟩ => by
          rcases hS V hVS x hxV with h0 | ⟨b, β, hb, hβ, hsub⟩
          · exact Or.inl h0
          · exact Or.inr ⟨b, β, hb, hβ, hsub.trans (Set.subset_sUnion_of_mem hVS)⟩ }
    have hle : τ ≤ icardTop n Ω := fun V hV => by
      induction hV with
      | univ => exact τ.isOpen_univ
      | inter _ _ _ _ ih1 ih2 => exact τ.isOpen_inter _ _ ih1 ih2
      | sUnion _ _ ih => exact τ.isOpen_sUnion _ ih
      | basic V hmem =>
      rcases hmem with (⟨a, rfl⟩ | ⟨c, rfl⟩) | ⟨m, hm, γ, rfl⟩
      · intro x hx
        refine Or.inr ⟨a, fun _ => 0, hx, fun j => ?_, fun y ⟨hyb, _, _⟩ => hyb⟩
        by_cases hj : lastExp^[j.1 + 1] x.1 = 0
        · exact Or.inl hj
        · exact Or.inr (pos_iff_ne_zero.mpr hj)
      · intro x hx
        by_cases hx0 : x.1 = 0
        · exact Or.inl hx0
        · refine Or.inr ⟨0, fun _ => 0, pos_iff_ne_zero.mpr hx0, fun j => ?_,
            fun y ⟨_, hyx, _⟩ => hyx.trans_lt hx⟩
          by_cases hj : lastExp^[j.1 + 1] x.1 = 0
          · exact Or.inl hj
          · exact Or.inr (pos_iff_ne_zero.mpr hj)
      · intro x hx
        cases m with
        | zero =>
          refine Or.inr ⟨γ, fun _ => 0, hx, fun j => ?_, fun y ⟨hyb, _, _⟩ => hyb⟩
          by_cases hj : lastExp^[j.1 + 1] x.1 = 0
          · exact Or.inl hj
          · exact Or.inr (pos_iff_ne_zero.mpr hj)
        | succ k =>
          have hkn : k < n := Nat.lt_of_succ_le hm
          have hpos : 0 < lastExp^[k + 1] x.1 := lt_of_le_of_lt bot_le hx
          have hx0 : x.1 ≠ 0 := by
            intro h0; rw [h0, lastExp_iter_zero] at hpos; exact lt_irrefl 0 hpos
          refine Or.inr ⟨0, fun j => if j.1 = k then γ else 0, pos_iff_ne_zero.mpr hx0,
            fun j => ?_, fun y ⟨_, _, hyβ⟩ => ?_⟩
          · by_cases hj : lastExp^[j.1 + 1] x.1 = 0
            · exact Or.inl hj
            · by_cases hjk : j.1 = k
              · subst hjk; exact Or.inr (by simpa using hx)
              · exact Or.inr (by dsimp only; rw [if_neg hjk]; exact pos_iff_ne_zero.mpr hj)
          · rcases hyβ ⟨k, hkn⟩ with h0 | h1
            · exact absurd (by simpa using h0) hpos.ne'
            · simpa using h1
    exact hle U hU
  · intro h
    have heq : U = ⋃₀ {W | (icardTop n Ω).IsOpen W ∧ W ⊆ U} := by
      ext x; constructor
      · intro hx
        rcases h x hx with h0 | ⟨b, β, hb, hβ, hsub⟩
        · refine ⟨{y | y.1 = 0}, ⟨isOpen_singleton_zero_icardTop n Ω, ?_⟩, h0⟩
          intro y hy; have : y = x := Subtype.ext (hy.trans h0.symm); rwa [this]
        · exact ⟨basicNbhd n Ω x b β, ⟨isOpen_basicNbhd n Ω x b β, hsub⟩, mem_basicNbhd hb hβ⟩
      · rintro ⟨W, ⟨_, hsub⟩, hxW⟩; exact hsub hxW
    rw [heq]; exact isOpen_sUnion_icardTop fun _ hW => hW.1

lemma mem_derivOp_iff {X : Type*} {τ : TopologicalSpace X} {A : Set X} {x : X} :
    x ∈ derivOp τ A ↔ ∀ U : Set X, τ.IsOpen U → x ∈ U → ∃ y ∈ U, y ≠ x ∧ y ∈ A := Iff.rfl

lemma mem_boxOp_iff {X : Type*} {τ : TopologicalSpace X} {A : Set X} {x : X} :
    x ∈ boxOp τ A ↔ ∃ U : Set X, τ.IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ≠ x → y ∈ A := by
  unfold boxOp derivOp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_not]
  exact exists_congr fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

lemma mem_derivOp_icardTop_iff {n : ℕ} {Ω : Ordinal.{u}} {A : Set (OrdSeg Ω)} {x : OrdSeg Ω} :
    x ∈ derivOp (icardTop n Ω) A ↔
      x.1 ≠ 0 ∧ ∀ (b : Ordinal.{u}) (β : Fin n → Ordinal.{u}),
        b < x.1 →
        (∀ m : Fin n, lastExp^[m.1 + 1] x.1 = 0 ∨ β m < lastExp^[m.1 + 1] x.1) →
        ∃ y ∈ basicNbhd n Ω x b β, y ≠ x ∧ y ∈ A := by
  constructor
  · intro h
    refine ⟨?_, fun b β hb hβ => h (basicNbhd n Ω x b β) (isOpen_basicNbhd n Ω x b β) (mem_basicNbhd hb hβ)⟩
    intro h0
    obtain ⟨y, hy, hne, _⟩ := h {z | z.1 = 0} (isOpen_singleton_zero_icardTop n Ω) h0
    exact hne (Subtype.ext (hy.trans h0.symm))
  · rintro ⟨hx0, h⟩ U hU hxU
    obtain ⟨b, β, hb, hβ, hsub⟩ := (isOpen_icardTop_iff.mp hU x hxU).resolve_left hx0
    obtain ⟨y, hy, hne, hyA⟩ := h b β hb hβ
    exact ⟨y, hsub hy, hne, hyA⟩

lemma derivOp_mono {X : Type*} {τ : TopologicalSpace X} {A B : Set X} (h : A ⊆ B) :
    derivOp τ A ⊆ derivOp τ B :=
  fun _ hx U hU hxU => let ⟨y, hyU, hne, hyA⟩ := hx U hU hxU; ⟨y, hyU, hne, h hyA⟩

lemma derivOp_empty {X : Type*} (τ : TopologicalSpace X) : derivOp τ ∅ = ∅ := by
  ext x; simp only [mem_derivOp_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_exists, not_and]
  exact ⟨Set.univ, @isOpen_univ _ τ, trivial, fun _ _ _ h => h⟩

lemma derivOp_union {X : Type*} (τ : TopologicalSpace X) (A B : Set X) :
    derivOp τ (A ∪ B) = derivOp τ A ∪ derivOp τ B := by
  ext x; constructor
  · intro h; by_contra hnot
    simp only [Set.mem_union, not_or, mem_derivOp_iff, not_forall, not_exists, not_and] at hnot
    obtain ⟨⟨U, hU, hxU, hUA⟩, ⟨V, hV, hxV, hVB⟩⟩ := hnot
    obtain ⟨y, ⟨hyU, hyV⟩, hne, hyAB⟩ := h (U ∩ V) (@IsOpen.inter _ τ U V hU hV) ⟨hxU, hxV⟩
    rcases hyAB with hyA | hyB
    · exact hUA y hyU hne hyA
    · exact hVB y hyV hne hyB
  · rintro (hA | hB)
    · exact derivOp_mono Set.subset_union_left hA
    · exact derivOp_mono Set.subset_union_right hB

lemma derivOp_iUnion_fin {X : Type*} (τ : TopologicalSpace X) :
    ∀ {k : ℕ} (F : Fin k → Set X), derivOp τ (⋃ i, F i) = ⋃ i, derivOp τ (F i)
  | 0, _ => by simp [derivOp_empty]
  | k + 1, F => by
    have heq : (⋃ i : Fin (k + 1), F i) = F 0 ∪ ⋃ i : Fin k, F i.succ := by
      ext x; simp [Fin.exists_fin_succ]
    rw [heq, derivOp_union, derivOp_iUnion_fin τ (fun i => F i.succ)]
    ext x; simp [Fin.exists_fin_succ]

lemma derivOp_antitone_top {X : Type*} {τ₁ τ₂ : TopologicalSpace X} (h : τ₁ ≤ τ₂) (A : Set X) :
    derivOp τ₁ A ⊆ derivOp τ₂ A :=
  fun _ hx U hU hxU => hx U (h U hU) hxU

/-- Global ordinal derivative operator `derivOrd n A = {x | x ∈ d_n(A)}` in `ϑ_n`. -/
def derivOrd (n : ℕ) (A : Set (Ordinal.{u})) : Set (Ordinal.{u}) :=
  {x | x ≠ 0 ∧ ∀ (b : Ordinal.{u}) (β : Fin n → Ordinal.{u}),
    b < x →
    (∀ m : Fin n, lastExp^[m.1 + 1] x = 0 ∨ β m < lastExp^[m.1 + 1] x) →
    ∃ y : Ordinal.{u}, b < y ∧ y < x ∧
      (∀ m : Fin n, lastExp^[m.1 + 1] x = 0 ∨ β m < lastExp^[m.1 + 1] y) ∧ y ∈ A}

lemma mem_derivOp_icardTop_iff_derivOrd {n : ℕ} {Ω : Ordinal.{u}} {A : Set (Ordinal.{u})}
    {x : OrdSeg Ω} :
    x ∈ derivOp (icardTop n Ω) {y | y.1 ∈ A} ↔ x.1 ∈ derivOrd n A := by
  rw [mem_derivOp_icardTop_iff]; unfold derivOrd; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun b => forall_congr' fun β =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨y, ⟨hyb, hyx, hyβ⟩, hne, hyA⟩
    exact ⟨y.1, hyb, lt_of_le_of_ne hyx (fun h => hne (Subtype.ext h)), hyβ, hyA⟩
  · rintro ⟨y, hyb, hyx, hyβ, hyA⟩
    exact ⟨⟨y, hyx.trans x.2⟩, ⟨hyb, hyx.le, hyβ⟩, fun h => hyx.ne (congrArg Subtype.val h), hyA⟩

lemma derivOrd_mono {n : ℕ} {A B : Set (Ordinal.{u})} (h : A ⊆ B) :
    derivOrd n A ⊆ derivOrd n B :=
  fun _ ⟨hx0, hx⟩ => ⟨hx0, fun b β hb hβ =>
    let ⟨y, h1, h2, h3, h4⟩ := hx b β hb hβ; ⟨y, h1, h2, h3, h h4⟩⟩

lemma derivOrd_empty (n : ℕ) : derivOrd n (∅ : Set (Ordinal.{u})) = ∅ := by
  ext x; simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx0, hx⟩
  obtain ⟨_, _, _, _, hy⟩ := hx 0 (fun _ => 0) (pos_iff_ne_zero.mpr hx0) (fun m => by
    by_cases h0 : lastExp^[m.1 + 1] x = 0; exact Or.inl h0; exact Or.inr (pos_iff_ne_zero.mpr h0))
  exact hy

lemma derivOrd_union (n : ℕ) (A B : Set (Ordinal.{u})) :
    derivOrd n (A ∪ B) = derivOrd n A ∪ derivOrd n B := by
  ext x
  have h1 := Set.ext_iff.mp (derivOp_union (icardTop n (x + 1)) {y | y.1 ∈ A} {y | y.1 ∈ B})
    ⟨x, lt_add_one x⟩
  rw [show {y : OrdSeg (x + 1) | y.1 ∈ A} ∪ {y | y.1 ∈ B} = {y | y.1 ∈ A ∪ B} from rfl,
    Set.mem_union, mem_derivOp_icardTop_iff_derivOrd, mem_derivOp_icardTop_iff_derivOrd,
    mem_derivOp_icardTop_iff_derivOrd] at h1
  exact h1

lemma derivOrd_iUnion_fin (n : ℕ) {k : ℕ} (F : Fin k → Set (Ordinal.{u})) :
    derivOrd n (⋃ i, F i) = ⋃ i, derivOrd n (F i) := by
  ext x
  have h1 := Set.ext_iff.mp (derivOp_iUnion_fin (icardTop n (x + 1)) (fun i => {y | y.1 ∈ F i}))
    ⟨x, lt_add_one x⟩
  have heq : (⋃ i, {y : OrdSeg (x + 1) | y.1 ∈ F i}) = {y | y.1 ∈ ⋃ i, F i} := by ext y; simp
  rw [heq, mem_derivOp_icardTop_iff_derivOrd] at h1
  rw [Set.mem_iUnion]
  exact h1.trans (Set.mem_iUnion.trans (exists_congr fun i => mem_derivOp_icardTop_iff_derivOrd))

lemma derivOrd_0_iff {A : Set (Ordinal.{u})} {x : Ordinal.{u}} :
    x ∈ derivOrd 0 A ↔ x ≠ 0 ∧ ∀ b < x, ∃ y : Ordinal.{u}, b < y ∧ y < x ∧ y ∈ A := by
  unfold derivOrd; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h b hb
    obtain ⟨y, h1, h2, _, h4⟩ := h b Fin.elim0 hb (fun m => Fin.elim0 m)
    exact ⟨y, h1, h2, h4⟩
  · intro h b _ hb _
    obtain ⟨y, h1, h2, h4⟩ := h b hb
    exact ⟨y, h1, h2, fun m => Fin.elim0 m, h4⟩

lemma not_mem_derivOrd_of_eq_succ {n : ℕ} {A : Set (Ordinal.{u})} {a : Ordinal.{u}} :
    a + 1 ∉ derivOrd n A := by
  rintro ⟨_, h⟩
  obtain ⟨y, h1, h2, _, _⟩ := h a (fun _ => 0) (lt_add_one a) (fun m => by
    by_cases hm : lastExp^[m.1 + 1] (a + 1) = 0
    · exact Or.inl hm
    · exact Or.inr (pos_iff_ne_zero.mpr hm))
  have h3 : a + 1 ≤ y := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt h1
  exact h2.not_ge h3

lemma isSuccLimit_of_mem_derivOrd {n : ℕ} {A : Set (Ordinal.{u})} {x : Ordinal.{u}}
    (h : x ∈ derivOrd n A) : Order.IsSuccLimit x := by
  by_contra hnl
  obtain ⟨b, rfl⟩ := ord_eq_succ_of_not_isSuccLimit (pos_iff_ne_zero.mpr h.1) hnl
  exact not_mem_derivOrd_of_eq_succ h

lemma exists_iso_below_of_iter_eq_succ :
    ∀ (k : ℕ) (x γ : Ordinal.{u}), lastExp^[k + 1] x = γ + 1 →
      ∃ (b : Ordinal.{u}) (β : Fin (k + 1) → Ordinal.{u}),
        b < x ∧
        (∀ m : Fin (k + 1), β m < lastExp^[m.1 + 1] x) ∧
        ∀ y : Ordinal.{u}, b < y → y < x →
          (∀ m : Fin (k + 1), β m < lastExp^[m.1 + 1] y) → False
  | 0, x, γ, hx => by
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, lastExp_iter_zero] at hx; exact absurd hx.symm (by simp)
    obtain ⟨b, hb⟩ := exists_eq_add_opow_lastExp hx_pos
    have hlx : lastExp x = γ + 1 := by simpa using hx
    refine ⟨b, fun _ => γ, by rw [hb]; exact lt_add_of_pos_right _ (opow_omega_pos _),
      fun m => by have hm0 : m.1 = 0 := Nat.lt_one_iff.mp m.2; simp [hlx], ?_⟩
    intro y hby hyx hyβ
    obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hby
    have hd_lt : d < ω ^ (γ + 1) := by
      rw [hd, hb, hlx] at hyx; exact (add_lt_add_iff_left b).mp hyx
    have hld : lastExp d < γ + 1 := lastExp_lt_of_lt_opow hd_pos hd_lt
    have hly : lastExp y = lastExp d := by rw [hd, lastExp_add_of_pos b hd_pos]
    have hgt := hyβ ⟨0, Nat.zero_lt_one⟩
    change γ < lastExp y at hgt; rw [hly] at hgt
    exact hld.not_ge (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hgt)
  | k + 1, x, γ, hx => by
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, lastExp_iter_zero] at hx; exact absurd hx.symm (by simp)
    have hiter : lastExp^[k + 1] (lastExp x) = γ + 1 := by rwa [Function.iterate_succ_apply] at hx
    obtain ⟨β₀, β', hβ₀, hβ', hno⟩ := exists_iso_below_of_iter_eq_succ k (lastExp x) γ hiter
    obtain ⟨b, hb⟩ := exists_eq_add_opow_lastExp hx_pos
    let β : Fin (k + 2) → Ordinal.{u} := Fin.cons β₀ β'
    refine ⟨b, β, by rw [hb]; exact lt_add_of_pos_right _ (opow_omega_pos _), ?_, ?_⟩
    · intro m; refine Fin.cases ?_ ?_ m
      · simpa [β] using hβ₀
      · intro j; simpa [β, Function.iterate_succ_apply] using hβ' j
    · intro y hby hyx hyβ
      obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hby
      have hd_lt : d < ω ^ lastExp x := by rw [hd, hb] at hyx; exact (add_lt_add_iff_left b).mp hyx
      have hld : lastExp d < lastExp x := lastExp_lt_of_lt_opow hd_pos hd_lt
      have hly : lastExp y = lastExp d := by rw [hd, lastExp_add_of_pos b hd_pos]
      apply hno (lastExp y)
      · simpa [β] using hyβ 0
      · rwa [hly]
      · intro j; simpa [β, Function.iterate_succ_apply] using hyβ j.succ

lemma exists_in_basicNbhd_iter :
    ∀ (n : ℕ) (x b : Ordinal.{u}) (β : Fin n → Ordinal.{u}),
      0 < lastExp^[n + 1] x → b < x →
      (∀ m : Fin n, β m < lastExp^[m.1 + 1] x) →
      ∃ y : Ordinal.{u}, b < y ∧ y < x ∧ ∀ m : Fin n, β m < lastExp^[m.1 + 1] y
  | 0, x, b, _, hx, hb, _ => by
    have hlim : Order.IsSuccLimit x := lastExp_pos_iff_isSuccLimit.mp (by simpa using hx)
    exact ⟨b + 1, lt_add_one b, by rw [← Order.succ_eq_add_one]; exact hlim.succ_lt hb,
      fun m => Fin.elim0 m⟩
  | k + 1, x, b, β, hx, hb, hβ => by
    have hδ_iter : 0 < lastExp^[k + 1] (lastExp x) := by rwa [Function.iterate_succ_apply] at hx
    have hδ_pos : 0 < lastExp x := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, lastExp_iter_zero] at hδ_iter; exact lt_irrefl 0 hδ_iter
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, lastExp_zero] at hδ_pos; exact lt_irrefl 0 hδ_pos
    obtain ⟨δ', hδ'_gt, hδ'_lt, hδ'_β⟩ := exists_in_basicNbhd_iter k (lastExp x) (β 0)
      (fun j => β j.succ) hδ_iter (by simpa using hβ 0)
      (fun j => by simpa [Function.iterate_succ_apply] using hβ j.succ)
    obtain ⟨c, hc⟩ := exists_eq_add_opow_lastExp hx_pos
    set c' := max b c
    have hc'_lt : c' < x := max_lt hb (by rw [hc]; exact lt_add_of_pos_right _ (opow_omega_pos _))
    obtain ⟨d, hd⟩ := exists_sub_of_le (le_max_right b c)
    have hd_lt : d < ω ^ lastExp x := (add_lt_add_iff_left c).mp (by rw [← hd, ← hc]; exact hc'_lt)
    let y := c + (d + ω ^ δ')
    refine ⟨y, ?_, ?_, ?_⟩
    · calc b ≤ c' := le_max_left b c
        _ = c + d := hd
        _ < c + (d + ω ^ δ') := (add_lt_add_iff_left c).mpr (lt_add_of_pos_right d (opow_omega_pos δ'))
    · calc y = c + (d + ω ^ δ') := rfl
        _ < c + ω ^ lastExp x := (add_lt_add_iff_left c).mpr
            (isPrincipal_add_omega0_opow (lastExp x) hd_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr hδ'_lt))
        _ = x := hc.symm
    · intro m
      have hly : lastExp y = δ' := by
        show lastExp (c + (d + ω ^ δ')) = δ'
        rw [lastExp_add_of_pos c (lt_of_lt_of_le (opow_omega_pos δ') (ord_le_add_left d _)),
          lastExp_eq_of_eq_add_opow rfl]
      refine Fin.cases ?_ ?_ m
      · simpa [hly] using hδ'_gt
      · intro j; simpa [Function.iterate_succ_apply, hly] using hδ'_β j

/-- Proposition 2(iii): `d_n(Ω) = U^{n+1}_0(Ω)`. -/
lemma derivOrd_univ (n : ℕ) : derivOrd n (Set.univ : Set (Ordinal.{u})) = {x | 0 < lastExp^[n + 1] x} := by
  ext x; constructor
  · intro ⟨hx0, hx⟩
    by_contra hnot; simp only [Set.mem_ofPred_eq, not_lt] at hnot
    have hex_k : ∃ k ≤ n, lastExp^[k + 1] x = 0 := ⟨n, le_rfl, nonpos_iff_eq_zero.mp hnot⟩
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_le : k ≤ n := hk_spec.1
    have hk_eq : lastExp^[k + 1] x = 0 := hk_spec.2
    cases hk : k with
    | zero =>
      rw [hk] at hk_eq
      have hnl : ¬ Order.IsSuccLimit x := fun hl => (lastExp_pos_iff_isSuccLimit.mpr hl).ne' (by simpa using hk_eq)
      exact hnl (isSuccLimit_of_mem_derivOrd ⟨hx0, hx⟩)
    | succ j =>
      have hj_ne : lastExp^[j + 1] x ≠ 0 := fun h0 =>
        Nat.find_min hex_k (by omega : j < k) ⟨by omega, h0⟩
      have hstep : lastExp (lastExp^[j + 1] x) = 0 := by
        rw [show lastExp (lastExp^[j + 1] x) = lastExp^[j + 2] x from (Function.iterate_succ_apply' lastExp (j + 1) x).symm]
        simpa [hk] using hk_eq
      have hnl : ¬ Order.IsSuccLimit (lastExp^[j + 1] x) :=
        fun hl => (lastExp_pos_iff_isSuccLimit.mpr hl).ne' hstep
      obtain ⟨γ, hγ⟩ := ord_eq_succ_of_not_isSuccLimit (pos_iff_ne_zero.mpr hj_ne) hnl
      obtain ⟨b, β₀, hb, hβ₀, hno⟩ := exists_iso_below_of_iter_eq_succ j x γ hγ
      let β : Fin n → Ordinal.{u} := fun m => if hm : m.1 < j + 1 then β₀ ⟨m.1, hm⟩ else 0
      obtain ⟨y, hby, hyx, hyβ, _⟩ := hx b β hb (fun m => by
        by_cases hm : m.1 < j + 1
        · exact Or.inr (by dsimp only [β]; rw [dif_pos hm]; exact hβ₀ ⟨m.1, hm⟩)
        · by_cases hm0 : lastExp^[m.1 + 1] x = 0
          · exact Or.inl hm0
          · exact Or.inr (by dsimp only [β]; rw [dif_neg hm]; exact pos_iff_ne_zero.mpr hm0))
      apply hno y hby hyx; intro m
      have hm_pos : 0 < lastExp^[m.1 + 1] x := lt_of_le_of_lt bot_le (hβ₀ m)
      rcases hyβ ⟨m.1, lt_of_lt_of_le m.2 (by omega)⟩ with h0 | hgt
      · exact absurd h0 hm_pos.ne'
      · dsimp only [β] at hgt; rw [dif_pos m.2] at hgt; exact hgt
  · intro hx
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0
      change 0 < lastExp^[n + 1] x at hx; rw [nonpos_iff_eq_zero.mp h0, lastExp_iter_zero] at hx; exact lt_irrefl 0 hx
    refine ⟨hx_pos.ne', fun b β hb hβ => ?_⟩
    have hβ_strict : ∀ m : Fin n, β m < lastExp^[m.1 + 1] x := by
      intro m; rcases hβ m with h0 | hlt
      · exfalso
        have : n + 1 = (n - m.1) + (m.1 + 1) := by omega
        change 0 < lastExp^[n + 1] x at hx; rw [this, Function.iterate_add_apply, h0, lastExp_iter_zero] at hx
        exact lt_irrefl 0 hx
      · exact hlt
    obtain ⟨y, h1, h2, h3⟩ := exists_in_basicNbhd_iter n x b β hx hb hβ_strict
    exact ⟨y, h1, h2, fun m => Or.inr (h3 m), trivial⟩

lemma derivOp_univ_icardTop (n : ℕ) (Ω : Ordinal.{u}) :
    derivOp (icardTop n Ω) Set.univ = {x | 0 < lastExp^[n + 1] x.1} := by
  ext x; simpa [derivOrd_univ] using
    (mem_derivOp_icardTop_iff_derivOrd (n := n) (Ω := Ω) (A := Set.univ) (x := x))

/-! ### Part 2b: Shift invariance, `d_0(ℓ⁻¹ A)` (Lemma 4.3), `d_0(B ∩ ℓ⁻¹ A) ∈ H_0` (Lemma 4.7) -/

lemma mem_derivOrd_add_iff {n : ℕ} {A : Set (Ordinal.{u})} (a : Ordinal.{u}) {d : Ordinal.{u}}
    (hd : 0 < d) :
    a + d ∈ derivOrd n A ↔ d ∈ derivOrd n (shiftSet a A) := by
  constructor
  · rintro ⟨_, hx⟩
    refine ⟨hd.ne', fun b β hb hβ => ?_⟩
    have hβ' : ∀ m : Fin n, lastExp^[m.1 + 1] (a + d) = 0 ∨ β m < lastExp^[m.1 + 1] (a + d) := by
      intro m; rw [lastExp_iter_add_of_pos m.1 a hd]; exact hβ m
    obtain ⟨y, hy1, hy2, hyβ, hyA⟩ := hx (a + b) β ((add_lt_add_iff_left a).mpr hb) hβ'
    have hle : a ≤ y := (ord_le_add_right a b).trans hy1.le
    obtain ⟨d', hd'⟩ := exists_sub_of_le hle
    have hd'_pos : 0 < d' := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, add_zero] at hd'
      exact hy1.not_ge (hd' ▸ ord_le_add_right a b)
    refine ⟨d', (add_lt_add_iff_left a).mp (by rwa [← hd']), (add_lt_add_iff_left a).mp (by rwa [← hd']),
      fun m => ?_, by simpa [shiftSet, ← hd'] using hyA⟩
    have := hyβ m
    rwa [lastExp_iter_add_of_pos m.1 a hd, hd', lastExp_iter_add_of_pos m.1 a hd'_pos] at this
  · rintro ⟨_, hx⟩
    refine ⟨(lt_of_lt_of_le hd (ord_le_add_left a d)).ne', fun b β hb hβ => ?_⟩
    have hβ' : ∀ m : Fin n, lastExp^[m.1 + 1] d = 0 ∨ β m < lastExp^[m.1 + 1] d := by
      intro m; have := hβ m; rwa [lastExp_iter_add_of_pos m.1 a hd] at this
    by_cases hba : b < a
    · obtain ⟨d', hd'_pos, hd'_lt, hd'_β, hd'A⟩ := hx 0 β hd hβ'
      refine ⟨a + d', lt_of_lt_of_le hba (ord_le_add_right a d'),
        (add_lt_add_iff_left a).mpr hd'_lt, fun m => ?_, hd'A⟩
      rw [lastExp_iter_add_of_pos m.1 a hd, lastExp_iter_add_of_pos m.1 a hd'_pos]
      exact hd'_β m
    · push Not at hba
      obtain ⟨b₀, hb₀⟩ := exists_sub_of_le hba
      have hb₀_lt : b₀ < d := (add_lt_add_iff_left a).mp (by rwa [← hb₀])
      obtain ⟨d', hd'_gt, hd'_lt, hd'_β, hd'A⟩ := hx b₀ β hb₀_lt hβ'
      have hd'_pos : 0 < d' := lt_of_le_of_lt bot_le hd'_gt
      refine ⟨a + d', by rw [hb₀]; exact (add_lt_add_iff_left a).mpr hd'_gt,
        (add_lt_add_iff_left a).mpr hd'_lt, fun m => ?_, hd'A⟩
      rw [lastExp_iter_add_of_pos m.1 a hd, lastExp_iter_add_of_pos m.1 a hd'_pos]
      exact hd'_β m

lemma mem_derivOrd_congr_below {n : ℕ} {A B : Set (Ordinal.{u})} {x : Ordinal.{u}}
    (h : ∀ y < x, y ∈ A ↔ y ∈ B) :
    x ∈ derivOrd n A ↔ x ∈ derivOrd n B := by
  unfold derivOrd; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ => forall_congr' fun b => forall_congr' fun β =>
    imp_congr_right fun _ => imp_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun _ => and_congr_right fun hyx => and_congr_right fun _ => h y hyx

lemma mem_derivOrd_0_preimage_lastExp {A : Set (Ordinal.{u})} {x : Ordinal.{u}} :
    x ∈ derivOrd 0 (lastExp ⁻¹' A) ↔ ∃ a ∈ A, a < lastExp x := by
  rw [derivOrd_0_iff]; constructor
  · rintro ⟨hx0, hx⟩
    obtain ⟨c, hc⟩ := exists_eq_add_opow_lastExp (pos_iff_ne_zero.mpr hx0)
    have hcx : c < x := by rw [hc]; exact lt_add_of_pos_right _ (opow_omega_pos _)
    obtain ⟨y, hcy, hyx, hyA⟩ := hx c hcx
    obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hcy
    have hd_lt : d < ω ^ lastExp x := by rw [hd, hc] at hyx; exact (add_lt_add_iff_left c).mp hyx
    have hly : lastExp y = lastExp d := by rw [hd, lastExp_add_of_pos c hd_pos]
    exact ⟨lastExp y, hyA, hly ▸ lastExp_lt_of_lt_opow hd_pos hd_lt⟩
  · rintro ⟨a, haA, hax⟩
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, lastExp_zero] at hax; exact not_lt_bot hax
    obtain ⟨c, hc⟩ := exists_eq_add_opow_lastExp hx_pos
    refine ⟨hx_pos.ne', fun b hb => ?_⟩
    set c' := max b c
    have hc'_lt : c' < x := max_lt hb (by rw [hc]; exact lt_add_of_pos_right _ (opow_omega_pos _))
    obtain ⟨d, hd⟩ := exists_sub_of_le (le_max_right b c)
    have hd_lt : d < ω ^ lastExp x := (add_lt_add_iff_left c).mp (by rw [← hd, ← hc]; exact hc'_lt)
    let y := c + (d + ω ^ a)
    refine ⟨y,
      lt_of_le_of_lt (le_max_left b c) (by rw [hd]; exact (add_lt_add_iff_left c).mpr (lt_add_of_pos_right d (opow_omega_pos a))),
      by conv_rhs => rw [hc]
         exact (add_lt_add_iff_left c).mpr (isPrincipal_add_omega0_opow (lastExp x) hd_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr hax)),
      ?_⟩
    change lastExp (c + (d + ω ^ a)) ∈ A
    rw [lastExp_add_of_pos c (lt_of_lt_of_le (opow_omega_pos a) (ord_le_add_left d _)),
      lastExp_eq_of_eq_add_opow rfl]
    exact haA

lemma derivOrd_0_preimage_lastExp_mem_H0 (Ω : Ordinal.{u}) (A : Set (Ordinal.{u})) :
    derivOrd 0 (lastExp ⁻¹' A) ∈ H0 Ω := by
  by_cases hne : A.Nonempty
  · let μ := sInf A
    have hμA : μ ∈ A := csInf_mem hne
    have hμ_le : ∀ a ∈ A, μ ≤ a := fun a ha => csInf_le (OrderBot.bddBelow A) ha
    refine H0_congr (fun x _ => ?_) (U1_mem_H0 Ω μ)
    rw [mem_derivOrd_0_preimage_lastExp]
    exact ⟨fun hx => ⟨μ, hμA, hx⟩, fun ⟨a, haA, hax⟩ => lt_of_le_of_lt (hμ_le a haA) hax⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact H0_congr (fun _ _ => by simp [derivOrd_empty]) (H0_empty Ω)

lemma mem_derivOrd_0_iterSet {p η : Ordinal.{u}} (hp : 0 < p) (_ : 0 < η) {C : Set (Ordinal.{u})}
    {d : Ordinal.{u}} (hd_pos : 0 < d) (_ : d < p * ω ^ η) :
    d ∈ derivOrd 0 (iterSet p C) ↔
      (d % p ≠ 0 ∧ d % p ∈ derivOrd 0 C) ∨
      (d % p = 0 ∧ p ∈ derivOrd 0 C) ∨
      (d % p = 0 ∧ p ∉ derivOrd 0 C ∧ (∃ y < p, y ∈ C) ∧ Order.IsSuccLimit (d / p)) := by
  have hd_eq := (div_add_mod d p).symm
  set q := d / p
  set r := d % p
  have hr_lt : r < p := mod_lt d hp.ne'
  by_cases hr0 : r = 0
  · simp only [hr0, ne_eq, not_true_eq_false, false_and, true_and, false_or]
    rw [hr0, add_zero] at hd_eq
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0
      rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hd_eq; exact hd_pos.ne' hd_eq
    by_cases hpD : p ∈ derivOrd 0 C
    · simp only [hpD, not_true_eq_false, false_and, or_false, iff_true]
      rw [derivOrd_0_iff]; refine ⟨hd_pos.ne', fun b hb => ?_⟩
      by_cases hql : Order.IsSuccLimit q
      · obtain ⟨y, _, hyp, hyC⟩ := (derivOrd_0_iff.mp hpD).2 0 hp
        have hq0_lt : b / p < q := by rw [hd_eq] at hb; exact (lt_mul_iff_div_lt hp.ne').mp hb
        let q₀ := b / p + 1
        refine ⟨p * q₀ + y, ?_, ?_, by simp [iterSet, mul_add_mod_self, mod_eq_of_lt hyp, hyC]⟩
        · calc b = p * (b / p) + b % p := (div_add_mod b p).symm
            _ < p * (b / p) + p := (add_lt_add_iff_left _).mpr (mod_lt b hp.ne')
            _ = p * q₀ := by rw [mul_add, mul_one]
            _ ≤ p * q₀ + y := ord_le_add_right _ _
        · calc p * q₀ + y < p * q₀ + p := (add_lt_add_iff_left _).mpr hyp
            _ = p * (q₀ + 1) := (mul_add_one p q₀).symm
            _ ≤ p * q := mul_le_mul_right (hql.succ_lt (hql.succ_lt hq0_lt)).le p
            _ = d := hd_eq.symm
      · obtain ⟨q₀, hq₀⟩ := ord_eq_succ_of_not_isSuccLimit hq_pos hql
        have hd_eq' : d = p * q₀ + p := by rw [hd_eq, hq₀, mul_add, mul_one]
        have hdd : p * q₀ + p ∈ derivOrd 0 (iterSet p C) := by
          rw [mem_derivOrd_add_iff (p * q₀) hp]
          exact (mem_derivOrd_congr_below fun y hy => by
            simp [shiftSet, iterSet, mul_add_mod_self, mod_eq_of_lt hy]).mpr hpD
        exact (derivOrd_0_iff.mp (hd_eq' ▸ hdd)).2 b hb
    · simp only [hpD, false_or, not_false_eq_true, true_and]
      constructor
      · intro hderiv
        have hnonempty : ∃ y < p, y ∈ C := by
          obtain ⟨y, _, _, hyC⟩ := (derivOrd_0_iff.mp hderiv).2 0 hd_pos
          exact ⟨y % p, mod_lt y hp.ne', hyC⟩
        refine ⟨hnonempty, ?_⟩
        by_contra hql
        obtain ⟨q₀, hq₀⟩ := ord_eq_succ_of_not_isSuccLimit hq_pos hql
        have hd_eq' : d = p * q₀ + p := by rw [hd_eq, hq₀, mul_add, mul_one]
        rw [hd_eq', mem_derivOrd_add_iff (p * q₀) hp] at hderiv
        exact hpD ((mem_derivOrd_congr_below fun y hy => by
          simp [shiftSet, iterSet, mul_add_mod_self, mod_eq_of_lt hy]).mp hderiv)
      · rintro ⟨⟨y₀, hy₀p, hy₀C⟩, hql⟩
        rw [derivOrd_0_iff]; refine ⟨hd_pos.ne', fun b hb => ?_⟩
        have hbdiv : b / p < q := by rw [hd_eq] at hb; exact (lt_mul_iff_div_lt hp.ne').mp hb
        let q₀ := b / p + 1
        refine ⟨p * q₀ + y₀, ?_, ?_, by simp [iterSet, mul_add_mod_self, mod_eq_of_lt hy₀p, hy₀C]⟩
        · calc b = p * (b / p) + b % p := (div_add_mod b p).symm
            _ < p * (b / p) + p := (add_lt_add_iff_left _).mpr (mod_lt b hp.ne')
            _ = p * q₀ := by rw [mul_add, mul_one]
            _ ≤ p * q₀ + y₀ := ord_le_add_right _ _
        · calc p * q₀ + y₀ < p * q₀ + p := (add_lt_add_iff_left _).mpr hy₀p
            _ = p * (q₀ + 1) := (mul_add_one p q₀).symm
            _ ≤ p * q := mul_le_mul_right (hql.succ_lt (hql.succ_lt hbdiv)).le p
            _ = d := hd_eq.symm
  · have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr0
    simp only [hr0, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    rw [hd_eq, mem_derivOrd_add_iff (p * q) hr_pos]
    exact mem_derivOrd_congr_below fun y hy => by
      simp [shiftSet, iterSet, mul_add_mod_self, mod_eq_of_lt (hy.trans hr_lt)]

lemma derivOrd_0_iterSet_mem_H0 {p η : Ordinal.{u}} (hp : 0 < p) (hη : 0 < η)
    {C : Set (Ordinal.{u})} (hD : derivOrd 0 C ∈ H0 p) :
    derivOrd 0 (iterSet p C) ∈ H0 (p * ω ^ η) := by
  have hpart1 : iterSet p (derivOrd 0 C) ∩ (iterSet p {0})ᶜ ∈ H0 (p * ω ^ η) :=
    H0_inter (H0_iterSet hp hD) (H0_compl (H0_iterSet hp (H0_singleton p 0)))
  have hmult : iterSet p {0} ∩ Set.Ioi 0 ∈ H0 (p * ω ^ η) :=
    H0_inter (H0_iterSet hp (H0_singleton p 0)) (H0_Ioi _ 0)
  have hlim_part : {d | 0 < d ∧ d % p = 0 ∧ Order.IsSuccLimit (d / p)} ∈ H0 (p * ω ^ η) := by
    refine H0_congr (fun d _ => ?_) (U1_mem_H0 (p * ω ^ η) (log ω p))
    simp only [Set.mem_ofPred_eq]; constructor
    · intro hlt
      have hd_pos : 0 < d := by
        by_contra h0; push Not at h0
        rw [nonpos_iff_eq_zero.mp h0, lastExp_zero] at hlt; exact not_lt_bot hlt
      obtain ⟨ζ, hζ_pos, hζ⟩ := (isMultiple_opow_iff_le_lastExp hd_pos).mpr (Order.add_one_le_of_lt hlt)
      have hd_eq : d = p * (ω * ζ) := by rw [hζ, ← mul_omega0_eq_opow_log_succ hp, mul_assoc]
      refine ⟨hd_pos, by rw [hd_eq]; simp, ?_⟩
      rw [hd_eq, Ordinal.mul_div_cancel (ω * ζ) hp.ne']
      exact isSuccLimit_mul_left isSuccLimit_omega0 hζ_pos
    · rintro ⟨hd_pos, hmod, hql⟩
      have hd_eq : d = p * (d / p) := by have := (div_add_mod d p).symm; rwa [hmod, add_zero] at this
      obtain ⟨ζ, hζ⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hql.isSuccPrelimit
      have hd_eq' : d = ω ^ (log ω p + 1) * ζ := by
        rw [hd_eq, hζ, ← mul_assoc, mul_omega0_eq_opow_log_succ hp]
      have hζ_pos : 0 < ζ := by
        by_contra h0; push Not at h0
        rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hd_eq'; exact hd_pos.ne' hd_eq'
      exact mem_U1_iff_isMultiple.mpr ⟨hd_pos, ⟨ζ, hζ_pos, hd_eq'⟩⟩
  let hpart2 : Set (Ordinal.{u}) :=
    if p ∈ derivOrd 0 C then iterSet p {0} ∩ Set.Ioi 0
    else if ∃ y < p, y ∈ C then {d | 0 < d ∧ d % p = 0 ∧ Order.IsSuccLimit (d / p)}
    else ∅
  have hpart2_mem : hpart2 ∈ H0 (p * ω ^ η) := by
    by_cases h1 : p ∈ derivOrd 0 C
    · simpa [hpart2, h1] using hmult
    · by_cases h2 : ∃ y < p, y ∈ C
      · simpa [hpart2, h1, h2] using hlim_part
      · simpa [hpart2, h1, h2] using H0_empty (p * ω ^ η)
  refine H0_congr (fun d hd => ?_) (H0_union hpart1 hpart2_mem)
  by_cases hd0 : d = 0
  · subst hd0
    have h0_not : (0 : Ordinal.{u}) ∉ derivOrd 0 (iterSet p C) := fun h => h.1 rfl
    have hp2 : (0 : Ordinal.{u}) ∉ hpart2 := by
      by_cases h1 : p ∈ derivOrd 0 C
      · simp [hpart2, h1]
      · by_cases h2 : ∃ y < p, y ∈ C <;> simp [hpart2, h1, h2]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, iterSet, zero_mod,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, not_true_eq_false, and_false, false_or]
    exact ⟨fun h => absurd h hp2, fun h => absurd h h0_not⟩
  · have hd_pos : 0 < d := pos_iff_ne_zero.mpr hd0
    rw [mem_derivOrd_0_iterSet hp hη hd_pos hd]
    by_cases h1 : p ∈ derivOrd 0 C
    · simp [hpart2, h1, hd_pos, iterSet]; tauto
    · by_cases h2 : ∃ y < p, y ∈ C
      · simp [hpart2, h1, h2, hd_pos, iterSet]; tauto
      · simp [hpart2, h1, h2, hd_pos, iterSet]; tauto


/-- Helper: `lastExp ((ω ^ β * n) * q) = β + lastExp q` for `n > 0, q > 0`. -/
lemma lastExp_opow_mul_nat_mul {β q : Ordinal.{u}} {n : ℕ} (hn : 0 < n) (hq : 0 < q) :
    lastExp ((ω ^ β * n) * q) = β + lastExp q := by
  by_cases hql : Order.IsSuccLimit q
  · obtain ⟨q₀, hq₀⟩ := exists_eq_add_opow_lastExp hq
    have hδ_pos : 0 < lastExp q := lastExp_pos_iff_isSuccLimit.mpr hql
    have heq : (ω ^ β * n) * q = (ω ^ β * n) * q₀ + ω ^ (β + lastExp q) := by
      conv_lhs => rw [hq₀]
      rw [mul_add, omega_opow_mul_nat_mul_opow hn hδ_pos]
    exact lastExp_eq_of_eq_add_opow heq
  · obtain ⟨q₀, rfl⟩ := ord_eq_succ_of_not_isSuccLimit hq hql
    have hl1 : lastExp (q₀ + 1) = 0 := by
      by_contra h0
      have hlim := lastExp_pos_iff_isSuccLimit.mp (pos_iff_ne_zero.mpr h0)
      rw [← Order.succ_eq_add_one] at hlim
      exact Order.not_isSuccLimit_succ q₀ hlim
    rw [hl1, add_zero, mul_add, mul_one]
    have hn_eq : (n : Ordinal.{u}) = ((n - 1 : ℕ) : Ordinal.{u}) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hn).symm
    have heq : (ω ^ β * n) * q₀ + ω ^ β * n =
        ((ω ^ β * n) * q₀ + ω ^ β * (n - 1 : ℕ)) + ω ^ β := by
      rw [add_assoc]; congr 1
      calc ω ^ β * (n : Ordinal.{u}) = ω ^ β * (((n - 1 : ℕ) : Ordinal.{u}) + 1) := by rw [hn_eq]
        _ = ω ^ β * (n - 1 : ℕ) + ω ^ β := by rw [mul_add, mul_one]
    exact lastExp_eq_of_eq_add_opow heq

lemma lastExp_opow_mul_nat_succ {β q : Ordinal.{u}} {n : ℕ} (hn : 0 < n) :
    lastExp ((ω ^ β * n) * (q + 1)) = β := by
  rw [lastExp_opow_mul_nat_mul hn (lt_of_le_of_lt bot_le (lt_add_one q))]
  have hl : lastExp (q + 1) = 0 := by
    by_contra h0
    exact Order.not_isSuccLimit_succ q (by rw [Order.succ_eq_add_one]; exact lastExp_pos_iff_isSuccLimit.mp (pos_iff_ne_zero.mpr h0))
  rw [hl, add_zero]

/-- Helper: `p = ω ^ β * n` (`n > 0`) satisfies `p * ω = ω ^ (β + 1)` and `d % p = 0 → β ≤ lastExp d` (`d > 0`). -/
lemma le_lastExp_of_mod_opow_mul_nat_zero {β d : Ordinal.{u}} {n : ℕ} (hn : 0 < n)
    (hd_pos : 0 < d) (hmod : d % (ω ^ β * n) = 0) : β ≤ lastExp d := by
  set p := ω ^ β * n
  have hd_eq : d = p * (d / p) := by
    have := (div_add_mod d p).symm; rwa [hmod, add_zero] at this
  have hq_pos : 0 < d / p := by
    by_contra h0; push Not at h0
    rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hd_eq; exact hd_pos.ne' hd_eq
  rw [hd_eq, lastExp_opow_mul_nat_mul hn hq_pos]
  exact ord_le_add_right β _

/-- Helper: if `a ∈ A`, `β ≤ a < lastExp d`, and `p = ω ^ β * n`, then `d ∈ d_0(E ∩ ℓ⁻¹ A)`. -/
lemma mem_derivOrd_0_E_of_lt {β d a : Ordinal.{u}} {n : ℕ} (hn : 0 < n)
    {A : Set (Ordinal.{u})} (haA : a ∈ A) (hβa : β ≤ a) (hald : a < lastExp d) :
    d ∈ derivOrd 0 ({y | 0 < y ∧ y % (ω ^ β * n) = 0} ∩ lastExp ⁻¹' A) := by
  set p := ω ^ β * n
  have hp_pos : 0 < p := mul_pos (opow_omega_pos β) (by exact_mod_cast hn)
  have hd_pos : 0 < d := by
    by_contra h0; push Not at h0
    rw [nonpos_iff_eq_zero.mp h0, lastExp_zero] at hald; exact not_lt_bot hald
  rw [derivOrd_0_iff]; refine ⟨hd_pos.ne', fun b hb => ?_⟩
  by_cases hgt : β < a
  · obtain ⟨c, hc⟩ := exists_eq_add_opow_lastExp hd_pos
    set c' := max b c
    have hc'_lt : c' < d := max_lt hb (by rw [hc]; exact lt_add_of_pos_right _ (opow_omega_pos _))
    obtain ⟨d₀, hd₀⟩ := exists_sub_of_le (le_max_right b c)
    have hd₀_lt : d₀ < ω ^ lastExp d := (add_lt_add_iff_left c).mp (by rw [← hd₀, ← hc]; exact hc'_lt)
    have hωa_lt : ω ^ a < ω ^ lastExp d := (opow_lt_opow_iff_right one_lt_omega0).mpr hald
    let y := c + (d₀ + ω ^ a)
    have hy_gt : b < y := lt_of_le_of_lt (le_max_left b c)
      (by rw [hd₀]; exact (add_lt_add_iff_left c).mpr (lt_add_of_pos_right d₀ (opow_omega_pos a)))
    have hy_lt : y < d := by
      rw [hc]; exact (add_lt_add_iff_left c).mpr
        (isPrincipal_add_omega0_opow (lastExp d) hd₀_lt hωa_lt)
    have hly : lastExp y = a := by
      show lastExp (c + (d₀ + ω ^ a)) = a
      rw [lastExp_add_of_pos c (lt_of_lt_of_le (opow_omega_pos a) (ord_le_add_left d₀ _)),
        lastExp_eq_of_eq_add_opow rfl]
    have hy_pos : 0 < y := lt_of_le_of_lt bot_le hy_gt
    have hy_mult : IsMultiple y (ω ^ (β + 1)) :=
      (isMultiple_opow_iff_le_lastExp hy_pos).mpr (by rw [hly]; exact Order.add_one_le_of_lt hgt)
    obtain ⟨ζ, _, hζ⟩ := hy_mult
    have hy_mod : y % p = 0 := by
      rw [hζ, ← omega_opow_mul_nat_mul_omega hn, mul_assoc]
      show ((ω ^ β * n) * (ω * ζ)) % (ω ^ β * n) = 0; simp
    exact ⟨y, hy_gt, hy_lt, ⟨hy_pos, hy_mod⟩, by simpa [hly] using haA⟩
  · have ha_eq : a = β := le_antisymm (not_lt.mp hgt) hβa
    subst ha_eq
    have hd_mult : IsMultiple d (ω ^ (a + 1)) :=
      (isMultiple_opow_iff_le_lastExp hd_pos).mpr (Order.add_one_le_of_lt hald)
    obtain ⟨ζ, hζ_pos, hζ⟩ := hd_mult
    have hd_eq : d = p * (ω * ζ) := by rw [hζ, ← omega_opow_mul_nat_mul_omega hn, mul_assoc]
    have hq_lim : Order.IsSuccLimit (ω * ζ) := isSuccLimit_mul_left isSuccLimit_omega0 hζ_pos
    have hb_div : b / p < ω * ζ := by rw [hd_eq] at hb; exact (lt_mul_iff_div_lt hp_pos.ne').mp hb
    let q₀ := b / p + 1
    have hq₀_lt : q₀ < ω * ζ := hq_lim.succ_lt hb_div
    let y := p * q₀
    have hy_gt : b < y := by
      calc b = p * (b / p) + b % p := (div_add_mod b p).symm
        _ < p * (b / p) + p := (add_lt_add_iff_left _).mpr (mod_lt b hp_pos.ne')
        _ = p * q₀ := by rw [mul_add, mul_one]
    have hy_lt : y < d := by rw [hd_eq]; exact mul_lt_mul_of_pos_left hq₀_lt hp_pos
    have hy_pos : 0 < y := lt_of_le_of_lt bot_le hy_gt
    have hly : lastExp y = a := lastExp_opow_mul_nat_succ hn
    exact ⟨y, hy_gt, hy_lt, ⟨hy_pos, by simp [y]⟩, by simpa [hly] using haA⟩

/-- Derivative of `E = {(ω^β * n) * ξ | 0 < ξ < ω^η}` intersected with `ℓ⁻¹ A` lies in `H0`. -/
lemma derivOrd_0_E_inter_preimage_mem_H0 {β η : Ordinal.{u}} {n : ℕ} (hn : 0 < n)
    (A : Set (Ordinal.{u})) :
    derivOrd 0 ({d | 0 < d ∧ d % (ω ^ β * n) = 0} ∩ lastExp ⁻¹' A) ∈ H0 ((ω ^ β * n) * ω ^ η) := by
  set p := ω ^ β * n
  set S : Set (Ordinal.{u}) := {a ∈ A | β ≤ a}
  have hchar : ∀ d : Ordinal.{u},
      d ∈ derivOrd 0 ({y | 0 < y ∧ y % p = 0} ∩ lastExp ⁻¹' A) ↔ ∃ a ∈ S, a < lastExp d := by
    intro d
    constructor
    · intro hd
      have hd_pos : 0 < d := pos_iff_ne_zero.mpr hd.1
      obtain ⟨c, hc⟩ := exists_eq_add_opow_lastExp hd_pos
      have hcd : c < d := by rw [hc]; exact lt_add_of_pos_right _ (opow_omega_pos _)
      obtain ⟨y, hcy, hyd, ⟨hy_pos, hy_mod⟩, hyA⟩ := (derivOrd_0_iff.mp hd).2 c hcd
      have hβ_le_ly : β ≤ lastExp y := le_lastExp_of_mod_opow_mul_nat_zero hn hy_pos hy_mod
      obtain ⟨e, he_pos, he⟩ := exists_pos_sub_of_lt hcy
      have he_lt : e < ω ^ lastExp d := by rw [he, hc] at hyd; exact (add_lt_add_iff_left c).mp hyd
      have hly : lastExp y = lastExp e := by rw [he, lastExp_add_of_pos c he_pos]
      exact ⟨lastExp y, ⟨hyA, hβ_le_ly⟩, hly ▸ lastExp_lt_of_lt_opow he_pos he_lt⟩
    · rintro ⟨a, ⟨haA, hβa⟩, hald⟩
      exact mem_derivOrd_0_E_of_lt hn haA hβa hald
  exact H0_congr (fun d _ => by rw [hchar d, ← mem_derivOrd_0_preimage_lastExp])
    (derivOrd_0_preimage_lastExp_mem_H0 (p * ω ^ η) S)

/-- Helper: if `B ∈ H0 Ω` and `c + γ ≤ Ω`, then `shiftSet c B ∈ H0 γ`. -/
lemma H0_shiftSet {Ω c γ : Ordinal.{u}} {B : Set (Ordinal.{u})}
    (hB : B ∈ H0 Ω) (hle : c + γ ≤ Ω) : shiftSet c B ∈ H0 γ := by
  intro δ hδ hδlim
  have hcd : c + δ ≤ Ω := (add_le_add_right hδ c).trans hle
  have hup := hB (c + δ) hcd (isSuccLimit_add c hδlim)
  obtain ⟨c₀, p₀, γ₀, hp₀, hγ₀, hcg_eq, hper₀⟩ := isUPOn_iff_spec.mp hup
  by_cases hc_le : c ≤ c₀
  · obtain ⟨c₀', hc₀'⟩ := exists_sub_of_le hc_le
    have hδ_eq : δ = c₀' + p₀ * γ₀ := add_left_cancel (by rw [hcg_eq, hc₀', add_assoc])
    exact isUPOn_of_spec hp₀ hγ₀ hδ_eq fun ξ x hξ hx => by
      simpa [shiftSet, ← add_assoc, ← hc₀'] using hper₀ ξ x hξ hx
  · push Not at hc_le
    obtain ⟨d, hd⟩ := exists_sub_of_le hc_le.le
    have hd_lt : d < p₀ * γ₀ := (add_lt_add_iff_left c₀).mp (by
      rw [← hd, ← hcg_eq]; exact lt_add_of_pos_right c hδlim.bot_lt)
    let ξ₀ := d / p₀ + 1
    have hξ₀_lt : ξ₀ < γ₀ := hγ₀.succ_lt ((lt_mul_iff_div_lt hp₀.ne').mp hd_lt)
    obtain ⟨γ', hγ'_lim, hcg_eq', hper'⟩ := isUPOn_shift_period hp₀ hγ₀ hcg_eq hper₀ hξ₀_lt
    have hc_le' : c ≤ c₀ + p₀ * ξ₀ := by
      rw [hd]; apply add_le_add_right
      calc d = p₀ * (d / p₀) + d % p₀ := (div_add_mod d p₀).symm
        _ ≤ p₀ * (d / p₀) + p₀ := add_le_add_right (mod_lt d hp₀.ne').le _
        _ = p₀ * ξ₀ := by rw [mul_add, mul_one]
    obtain ⟨c₀', hc₀'⟩ := exists_sub_of_le hc_le'
    have hδ_eq : δ = c₀' + p₀ * γ' := add_left_cancel (by rw [hcg_eq', hc₀', add_assoc])
    exact isUPOn_of_spec hp₀ hγ'_lim hδ_eq fun ξ x hξ hx => by
      simpa [shiftSet, ← add_assoc, ← hc₀'] using hper' ξ x hξ hx

/-- Lemma 4.7 and Corollary 4.8: if `B ∈ H0 Ω`, then `d_0(B ∩ ℓ⁻¹ A) ∈ H0 Ω`. -/
private lemma isUPOn_derivOrd_0_inter_preimage (A : Set (Ordinal.{u})) :
    ∀ (lam : Ordinal.{u}) (B : Set (Ordinal.{u})), B ∈ H0 lam → Order.IsSuccLimit lam →
      IsUPOn (derivOrd 0 (B ∩ lastExp ⁻¹' A)) lam := by
  intro lam
  induction lam using WellFoundedLT.induction with
  | ind lam ih =>
    intro B hB hlamlim
    obtain ⟨c, β, η, n, hn, hη, hlameq, hper⟩ := isUPOn_nf_period (hB lam le_rfl hlamlim)
    set p := ω ^ β * n
    have hp_pos : 0 < p := mul_pos (opow_omega_pos β) (by exact_mod_cast hn)
    have hpow_pos : 0 < p * ω ^ η := mul_pos hp_pos (opow_omega_pos η)
    have hc_lt : c < lam := by rw [hlameq]; exact lt_add_of_pos_right c hpow_pos
    let S := B ∩ lastExp ⁻¹' A
    let S1 := S ∩ Set.Iio c
    let S2 := S ∩ {c}
    let S3 := S ∩ Set.Ioi c
    have hS_eq : S = S1 ∪ S2 ∪ S3 := by
      ext x; rcases lt_trichotomy x c with h | rfl | h
      · simp [S1, S2, S3, h, h.ne, h.not_gt]
      · simp [S1, S2, S3]
      · simp [S1, S2, S3, h, h.ne', h.not_gt]
    rw [show derivOrd 0 S = derivOrd 0 S1 ∪ derivOrd 0 S2 ∪ derivOrd 0 S3 by
      rw [hS_eq, derivOrd_union, derivOrd_union]]
    refine isUPOn_union hlamlim (isUPOn_union hlamlim ?_ ?_) ?_
    · refine isUPOn_of_bounded hlamlim (hlamlim.succ_lt hc_lt) fun x _ hxd => ?_
      by_contra hge; push Not at hge
      rw [Order.succ_eq_add_one] at hge
      have hcx : c < x := lt_of_lt_of_le (lt_add_one c) hge
      obtain ⟨y, hy1, _, _, hyc⟩ := (derivOrd_0_iff.mp hxd).2 c hcx
      exact hy1.not_ge hyc.le
    · refine isUPOn_congr (fun x _ => ?_) (isUPOn_empty hlamlim)
      simp only [Set.mem_empty_iff_false, false_iff]
      intro hxd
      have : x ∈ derivOrd 0 {c} := derivOrd_mono Set.inter_subset_right hxd
      by_cases hxc : x = c
      · subst hxc
        obtain ⟨y, _, hy2, hyc⟩ := (derivOrd_0_iff.mp this).2 0 (pos_iff_ne_zero.mpr this.1)
        exact hy2.ne (Set.mem_singleton_iff.mp hyc)
      · rcases lt_or_gt_of_ne hxc with hlt | hgt
        · obtain ⟨y, _, hy2, hyc⟩ := (derivOrd_0_iff.mp this).2 0 (pos_iff_ne_zero.mpr this.1)
          rw [Set.mem_singleton_iff.mp hyc] at hy2; exact hy2.not_ge hlt.le
        · obtain ⟨y, hy1, _, hyc⟩ := (derivOrd_0_iff.mp this).2 c hgt
          rw [Set.mem_singleton_iff.mp hyc] at hy1; exact lt_irrefl c hy1
    · have hp_lt_lam : p < lam := by
        have hω_le : ω ≤ ω ^ η := by
          conv_lhs => rw [← opow_one ω]
          exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr hη)
        have h1 : p < p * ω ^ η := calc p = p * 1 := (mul_one p).symm
          _ < p * ω := mul_lt_mul_of_pos_left one_lt_omega0 hp_pos
          _ ≤ p * ω ^ η := mul_le_mul_right hω_le p
        exact lt_of_lt_of_le h1 (by rw [hlameq]; exact ord_le_add_left c _)
      let C := shiftSet c B ∩ Set.Ioi 0 ∩ lastExp ⁻¹' A
      let E := {d : Ordinal.{u} | 0 < d ∧ d % p = 0} ∩ lastExp ⁻¹' A
      have hcp_le : c + p ≤ lam := by
        rw [hlameq]; exact add_le_add_right (by
          conv_lhs => rw [← mul_one p]
          exact mul_le_mul_right (Order.one_le_iff_pos.mpr (opow_omega_pos η)) p) c
      have hBshift_H0 : shiftSet c B ∩ Set.Ioi 0 ∈ H0 p :=
        H0_inter (H0_shiftSet hB hcp_le) (H0_Ioi p 0)
      have hD_H0 : derivOrd 0 C ∈ H0 p := fun γ γle γlim =>
        ih γ (γle.trans_lt hp_lt_lam) (shiftSet c B ∩ Set.Ioi 0) (H0_of_le γle hBshift_H0) γlim
      have hiter_H0 : derivOrd 0 (iterSet p C) ∈ H0 (p * ω ^ η) :=
        derivOrd_0_iterSet_mem_H0 hp_pos hη hD_H0
      have hE_H0 : derivOrd 0 E ∈ H0 (p * ω ^ η) :=
        derivOrd_0_E_inter_preimage_mem_H0 hn A
      have hcomb : derivOrd 0 (iterSet p C) ∪ (if c ∈ B then derivOrd 0 E else ∅) ∈ H0 (p * ω ^ η) := by
        by_cases hcB : c ∈ B
        · simpa [hcB] using H0_union hiter_H0 hE_H0
        · simpa [hcB] using H0_union hiter_H0 (H0_empty _)
      have hshift_H0 : {x | c ≤ x ∧ x - c ∈ derivOrd 0 (iterSet p C) ∪
          (if c ∈ B then derivOrd 0 E else ∅)} ∈ H0 lam := by
        rw [hlameq]; exact H0_add_left_shift hcomb
      refine isUPOn_congr (fun x hx => ?_) (hshift_H0 lam le_rfl hlamlim)
      by_cases hcx : c < x
      · obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hcx
        have hd_lt : d < p * ω ^ η := by rw [hd, hlameq] at hx; exact (add_lt_add_iff_left c).mp hx
        have hsub_eq : x - c = d := by rw [hd, Ordinal.add_sub_cancel]
        simp only [Set.mem_ofPred_eq, hcx.le, true_and, hsub_eq, Set.mem_union]
        rw [hd, mem_derivOrd_add_iff c hd_pos]
        have heq_d : d ∈ derivOrd 0 (shiftSet c S3) ↔
            d ∈ derivOrd 0 (iterSet p C ∪ (if c ∈ B then E else ∅)) := by
          refine mem_derivOrd_congr_below fun y hy => ?_
          have hy_lt : y < p * ω ^ η := hy.trans hd_lt
          by_cases hy0 : y = 0
          · subst hy0
            by_cases hcB : c ∈ B <;> simp [shiftSet, S3, S, iterSet, C, E, hcB]
          · have hy_pos : 0 < y := pos_iff_ne_zero.mpr hy0
            have hper_y : c + y ∈ B ↔ c + y % p ∈ B := isPeriodic_add_right_mul hp_pos hper hy_lt
            have hc_lt_cy : c < c + y := lt_add_of_pos_right c hy_pos
            by_cases hmod0 : y % p = 0
            · have hly : lastExp (c + y) = lastExp y := lastExp_add_of_pos c hy_pos
              by_cases hcB : c ∈ B <;> simp [shiftSet, S3, S, iterSet, C, E, hcB, hy_pos, hmod0, hly, hper_y]
            · have hm_pos : 0 < y % p := pos_iff_ne_zero.mpr hmod0
              have hy_eq := (div_add_mod y p).symm
              have hly : lastExp (c + y) = lastExp (y % p) := by
                have h1 := lastExp_add_of_pos (p * (y / p)) hm_pos
                rw [← hy_eq] at h1
                rw [lastExp_add_of_pos c hy_pos, h1]
              by_cases hcB : c ∈ B <;> simp [shiftSet, S3, S, iterSet, C, E, hcB, hy_pos, hm_pos, hmod0, hly, hper_y]
        rw [heq_d, derivOrd_union]
        by_cases hcB : c ∈ B <;> simp [hcB, derivOrd_empty]
      · push Not at hcx
        have hnot1 : x ∉ derivOrd 0 S3 := by
          intro hd
          obtain ⟨y, _, hy2, _, hyc⟩ := (derivOrd_0_iff.mp hd).2 0 (pos_iff_ne_zero.mpr hd.1)
          exact hy2.not_ge (hcx.trans hyc.le)
        by_cases hxc : x = c
        · subst hxc
          have hnot0 : (0 : Ordinal.{u}) ∉ derivOrd 0 (iterSet p C) := fun h => h.1 rfl
          have hnotE : (0 : Ordinal.{u}) ∉ derivOrd 0 E := fun h => h.1 rfl
          by_cases hcB : x ∈ B <;> simp [hnot1, hnot0, hnotE, hcB]
        · have hnot_le : ¬ c ≤ x := fun h => hxc (le_antisymm hcx h)
          simp [hnot1, hnot_le]

/-- Lemma 4.7 and Corollary 4.8: if `B ∈ H0 Ω`, then `d_0(B ∩ ℓ⁻¹ A) ∈ H0 Ω`. -/
theorem derivOrd_0_inter_preimage_mem_H0 {Ω : Ordinal.{u}} {B : Set (Ordinal.{u})}
    (hB : B ∈ H0 Ω) (A : Set (Ordinal.{u})) :
    derivOrd 0 (B ∩ lastExp ⁻¹' A) ∈ H0 Ω :=
  fun lam hlamΩ hlamlim => isUPOn_derivOrd_0_inter_preimage A lam B (H0_of_le hlamΩ hB) hlamlim

/-- Proposition 3.8: `H0 Ω` is closed under `d_0`. -/
theorem derivOrd_0_mem_H0 {Ω : Ordinal.{u}} {B : Set (Ordinal.{u})} (hB : B ∈ H0 Ω) :
    derivOrd 0 B ∈ H0 Ω := by
  simpa using derivOrd_0_inter_preimage_mem_H0 hB Set.univ

/-! ### Part 2c: Closure of `VSet n Ω` and `HSet n Ω` (Lemmas 4.2, 4.9, 4.10, 4.11, 4.12) -/

lemma VSet_inter : ∀ {n : ℕ} {Ω : Ordinal.{u}} {A B : Set (Ordinal.{u})},
    A ∈ VSet n Ω → B ∈ VSet n Ω → A ∩ B ∈ VSet n Ω
  | 0, _, _, _, hA, hB => H0_inter hA hB
  | n + 1, _, _, _, ⟨B₁, hB₁, A₁, hA₁, rfl⟩, ⟨B₂, hB₂, A₂, hA₂, rfl⟩ =>
    ⟨B₁ ∩ B₂, H0_inter hB₁ hB₂, A₁ ∩ A₂, VSet_inter hA₁ hA₂, by ext x; simp; tauto⟩

lemma VSet_univ : ∀ (n : ℕ) (Ω : Ordinal.{u}), Set.univ ∈ VSet n Ω
  | 0, Ω => H0_univ Ω
  | n + 1, Ω => ⟨Set.univ, H0_univ Ω, Set.univ, VSet_univ n Ω, by simp⟩

lemma VSet_empty : ∀ (n : ℕ) (Ω : Ordinal.{u}), ∅ ∈ VSet n Ω
  | 0, Ω => H0_empty Ω
  | n + 1, Ω => ⟨∅, H0_empty Ω, Set.univ, VSet_univ n Ω, by simp⟩

lemma VSet_mono : ∀ {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})},
    S ∈ VSet n Ω → S ∈ VSet (n + 1) Ω
  | 0, Ω, S, hS => ⟨S, hS, Set.univ, VSet_univ 0 Ω, by simp⟩
  | n + 1, Ω, _, ⟨B, hB, A, hA, rfl⟩ => ⟨B, hB, A, VSet_mono hA, rfl⟩

lemma H0_subset_VSet : ∀ {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})},
    S ∈ H0 Ω → S ∈ VSet n Ω
  | 0, _, _, hS => hS
  | n + 1, Ω, S, hS => ⟨S, hS, Set.univ, VSet_univ n Ω, by simp⟩

lemma VSet_of_le : ∀ {n : ℕ} {Ω₁ Ω₂ : Ordinal.{u}} (hle : Ω₁ ≤ Ω₂) {S : Set (Ordinal.{u})},
    S ∈ VSet n Ω₂ → S ∈ VSet n Ω₁
  | 0, _, _, hle, _, hS => H0_of_le hle hS
  | n + 1, _, _, hle, _, ⟨B, hB, A, hA, rfl⟩ => ⟨B, H0_of_le hle hB, A, VSet_of_le hle hA, rfl⟩

lemma VSet_preimage_lastExp {n : ℕ} {Ω : Ordinal.{u}} {A : Set (Ordinal.{u})}
    (hA : A ∈ VSet n Ω) : lastExp ⁻¹' A ∈ VSet (n + 1) Ω :=
  ⟨Set.univ, H0_univ Ω, A, hA, by simp⟩

lemma VSet_mem_HSet {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})} (hS : S ∈ VSet n Ω) :
    S ∈ HSet n Ω :=
  ⟨1, fun _ => S, fun _ => hS, by ext x; simp⟩

lemma HSet_empty (n : ℕ) (Ω : Ordinal.{u}) : ∅ ∈ HSet n Ω :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i, by ext x; simp⟩

lemma HSet_univ (n : ℕ) (Ω : Ordinal.{u}) : Set.univ ∈ HSet n Ω :=
  VSet_mem_HSet (VSet_univ n Ω)

lemma HSet_union {n : ℕ} {Ω : Ordinal.{u}} {S T : Set (Ordinal.{u})}
    (hS : S ∈ HSet n Ω) (hT : T ∈ HSet n Ω) : S ∪ T ∈ HSet n Ω := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  obtain ⟨m, G, hG, rfl⟩ := hT
  refine ⟨k + m, Fin.append F G, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [Fin.append_left] using hF a
    · simpa [Fin.append_right] using hG b
  · ext x; simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.castAdd m a, by simpa [Fin.append_left] using ha⟩
      · exact ⟨Fin.natAdd k b, by simpa [Fin.append_right] using hb⟩
    · rintro ⟨i, hi⟩
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i hi
      · intro h; exact Or.inl ⟨a, by simpa [Fin.append_left] using h⟩
      · intro h; exact Or.inr ⟨b, by simpa [Fin.append_right] using h⟩

lemma HSet_iUnion_fin {n : ℕ} {Ω : Ordinal.{u}} :
    ∀ {k : ℕ} {F : Fin k → Set (Ordinal.{u})}, (∀ i, F i ∈ HSet n Ω) → (⋃ i, F i) ∈ HSet n Ω
  | 0, _, _ => by simpa using HSet_empty n Ω
  | k + 1, F, hF => by
    have heq : (⋃ i : Fin (k + 1), F i) = F 0 ∪ ⋃ i : Fin k, F i.succ := by
      ext x; simp [Fin.exists_fin_succ]
    rw [heq]; exact HSet_union (hF 0) (HSet_iUnion_fin fun i => hF i.succ)

lemma HSet_inter {n : ℕ} {Ω : Ordinal.{u}} {S T : Set (Ordinal.{u})}
    (hS : S ∈ HSet n Ω) (hT : T ∈ HSet n Ω) : S ∩ T ∈ HSet n Ω := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  obtain ⟨m, G, hG, rfl⟩ := hT
  have heq : (⋃ i, F i) ∩ (⋃ j, G j) = ⋃ i : Fin k, ⋃ j : Fin m, F i ∩ G j := by
    ext x; simp [Set.mem_inter_iff, Set.mem_iUnion]
  rw [heq]
  exact HSet_iUnion_fin fun i => HSet_iUnion_fin fun j => VSet_mem_HSet (VSet_inter (hF i) (hG j))

lemma VSet_compl_mem_HSet : ∀ {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})},
    S ∈ VSet n Ω → Sᶜ ∈ HSet n Ω
  | 0, _, _, hS => VSet_mem_HSet (H0_compl hS)
  | n + 1, Ω, _, ⟨B, hB, A, hA, rfl⟩ => by
    have heq : (B ∩ lastExp ⁻¹' A)ᶜ = Bᶜ ∪ lastExp ⁻¹' Aᶜ := by ext x; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage, not_and_or]
    rw [heq]
    refine HSet_union (VSet_mem_HSet (H0_subset_VSet (H0_compl hB))) ?_
    obtain ⟨k, F, hF, hAc⟩ := VSet_compl_mem_HSet hA
    refine ⟨k, fun i => lastExp ⁻¹' F i, fun i => VSet_preimage_lastExp (hF i), ?_⟩
    rw [hAc]; ext x; simp only [Set.mem_preimage, Set.mem_iUnion]

lemma HSet_compl {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})} (hS : S ∈ HSet n Ω) :
    Sᶜ ∈ HSet n Ω := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  induction k with
  | zero => simpa using HSet_univ n Ω
  | succ k ih =>
    have heq : (⋃ i : Fin (k + 1), F i)ᶜ = (F 0)ᶜ ∩ (⋃ i : Fin k, F i.succ)ᶜ := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, not_exists]; exact Fin.forall_fin_succ
    rw [heq]; exact HSet_inter (VSet_compl_mem_HSet (hF 0)) (ih (fun i => F i.succ) (fun i => hF i.succ))

lemma HSet_preimage_lastExp {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})}
    (hS : S ∈ HSet n Ω) : lastExp ⁻¹' S ∈ HSet (n + 1) Ω := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  exact ⟨k, fun i => lastExp ⁻¹' F i, fun i => VSet_preimage_lastExp (hF i), by ext x; simp⟩

lemma HSet_mono {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})} (hS : S ∈ HSet n Ω) :
    S ∈ HSet (n + 1) Ω := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  exact ⟨k, F, fun i => VSet_mono (hF i), rfl⟩

lemma HSet_mono_le {m n : ℕ} (h : m ≤ n) {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})}
    (hS : S ∈ HSet m Ω) : S ∈ HSet n Ω := by
  induction h with
  | refl => exact hS
  | step _ ih => exact HSet_mono ih

lemma HSet_of_le {n : ℕ} {Ω₁ Ω₂ : Ordinal.{u}} (hle : Ω₁ ≤ Ω₂) {S : Set (Ordinal.{u})}
    (hS : S ∈ HSet n Ω₂) : S ∈ HSet n Ω₁ := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  exact ⟨k, F, fun i => VSet_of_le hle (hF i), rfl⟩

lemma H0_subset_HSet {n : ℕ} {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})} (hS : S ∈ H0 Ω) :
    S ∈ HSet n Ω :=
  VSet_mem_HSet (H0_subset_VSet hS)

lemma HSub_empty (n : ℕ) (Ω : Ordinal.{u}) : ∅ ∈ HSub n Ω := ⟨∅, HSet_empty n Ω, by ext x; simp⟩
lemma HSub_univ (n : ℕ) (Ω : Ordinal.{u}) : Set.univ ∈ HSub n Ω := ⟨Set.univ, HSet_univ n Ω, by ext x; simp⟩
lemma HSub_compl {n : ℕ} {Ω : Ordinal.{u}} {U : Set (OrdSeg Ω)} (hU : U ∈ HSub n Ω) :
    Uᶜ ∈ HSub n Ω := by
  obtain ⟨S, hS, rfl⟩ := hU; exact ⟨Sᶜ, HSet_compl hS, by ext x; simp⟩
lemma HSub_union {n : ℕ} {Ω : Ordinal.{u}} {U V : Set (OrdSeg Ω)}
    (hU : U ∈ HSub n Ω) (hV : V ∈ HSub n Ω) : U ∪ V ∈ HSub n Ω := by
  obtain ⟨S, hS, rfl⟩ := hU; obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨S ∪ T, HSet_union hS hT, by ext x; simp⟩
lemma HSub_inter {n : ℕ} {Ω : Ordinal.{u}} {U V : Set (OrdSeg Ω)}
    (hU : U ∈ HSub n Ω) (hV : V ∈ HSub n Ω) : U ∩ V ∈ HSub n Ω := by
  obtain ⟨S, hS, rfl⟩ := hU; obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨S ∩ T, HSet_inter hS hT, by ext x; simp⟩
lemma HSub_mono_le {m n : ℕ} (h : m ≤ n) {Ω : Ordinal.{u}} {U : Set (OrdSeg Ω)}
    (hU : U ∈ HSub m Ω) : U ∈ HSub n Ω := by
  obtain ⟨S, hS, rfl⟩ := hU; exact ⟨S, HSet_mono_le h hS, rfl⟩

lemma H0_succ_iff {β : Ordinal.{u}} {S : Set (Ordinal.{u})} : S ∈ H0 (β + 1) ↔ S ∈ H0 β := by
  constructor
  · exact H0_of_le (lt_add_one β).le
  · intro h γ hγ hlim
    have hlt : γ < β + 1 := lt_of_le_of_ne hγ (fun heq => by
      rw [heq] at hlim; exact Order.not_isSuccLimit_succ β (by rwa [← Order.succ_eq_add_one] at hlim))
    exact h γ (Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one])) hlim

lemma VSet_succ_iff : ∀ {n : ℕ} {β : Ordinal.{u}} {S : Set (Ordinal.{u})},
    S ∈ VSet n (β + 1) ↔ S ∈ VSet n β
  | 0, _, _ => H0_succ_iff
  | n + 1, _, _ => by
    constructor
    · rintro ⟨B, hB, A, hA, rfl⟩; exact ⟨B, H0_succ_iff.mp hB, A, VSet_succ_iff.mp hA, rfl⟩
    · rintro ⟨B, hB, A, hA, rfl⟩; exact ⟨B, H0_succ_iff.mpr hB, A, VSet_succ_iff.mpr hA, rfl⟩

lemma HSet_succ_iff {n : ℕ} {β : Ordinal.{u}} {S : Set (Ordinal.{u})} :
    S ∈ HSet n (β + 1) ↔ S ∈ HSet n β := by
  constructor
  · rintro ⟨k, F, hF, rfl⟩; exact ⟨k, F, fun i => VSet_succ_iff.mp (hF i), rfl⟩
  · rintro ⟨k, F, hF, rfl⟩; exact ⟨k, F, fun i => VSet_succ_iff.mpr (hF i), rfl⟩

lemma VSet_inter_Iio_mem : ∀ {n : ℕ} {Ω₁ Ω₂ : Ordinal.{u}} {S : Set (Ordinal.{u})},
    S ∈ VSet n Ω₁ → S ∩ Set.Iio Ω₁ ∈ VSet n Ω₂
  | 0, Ω₁, Ω₂, S, hS => by
    intro β _ hlim
    by_cases hle : β ≤ Ω₁
    · exact isUPOn_inter hlim (hS β hle hlim) (H0_Iio β Ω₁ β le_rfl hlim)
    · push Not at hle
      exact isUPOn_of_bounded hlim hle fun _ _ hx => hx.2
  | n + 1, Ω₁, Ω₂, _, ⟨B, hB, A, hA, rfl⟩ => by
    refine ⟨B ∩ Set.Iio Ω₁, VSet_inter_Iio_mem (n := 0) hB, A ∩ Set.Iio Ω₁, VSet_inter_Iio_mem hA, ?_⟩
    ext x; constructor
    · rintro ⟨⟨hxB, hxA⟩, hxΩ⟩; exact ⟨⟨hxB, hxΩ⟩, hxA, (lastExp_le_self x).trans_lt hxΩ⟩
    · rintro ⟨⟨hxB, hxΩ⟩, hxA, _⟩; exact ⟨⟨hxB, hxA⟩, hxΩ⟩

lemma HSet_inter_Iio_mem {n : ℕ} {Ω₁ Ω₂ : Ordinal.{u}} {S : Set (Ordinal.{u})}
    (hS : S ∈ HSet n Ω₁) : S ∩ Set.Iio Ω₁ ∈ HSet n Ω₂ := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  refine ⟨k, fun i => F i ∩ Set.Iio Ω₁, fun i => VSet_inter_Iio_mem (hF i), ?_⟩
  ext x; simp

/-- `U^{i+1}_0 = {x | 0 < lastExp^[i+1] x} ∈ VSet i Ω`. -/
lemma iter_lastExp_pos_mem_VSet : ∀ (i : ℕ) (Ω : Ordinal.{u}),
    {x : Ordinal.{u} | 0 < lastExp^[i + 1] x} ∈ VSet i Ω
  | 0, Ω => by
    change {x : Ordinal.{u} | 0 < lastExp^[1] x} ∈ H0 Ω
    simpa [Function.iterate_one] using U1_mem_H0 Ω 0
  | i + 1, Ω => by
    have hpre : lastExp ⁻¹' {y : Ordinal.{u} | 0 < lastExp^[i + 1] y} ∈ VSet (i + 1) Ω :=
      VSet_preimage_lastExp (iter_lastExp_pos_mem_VSet i Ω)
    have heq : {x : Ordinal.{u} | 0 < lastExp^[i + 2] x} =
        lastExp ⁻¹' {y : Ordinal.{u} | 0 < lastExp^[i + 1] y} := by
      ext x; simp [Function.iterate_succ_apply]
    rwa [heq]

/-- Helper for `dnH0`: shifting an `S ∈ HSet n p` (`n ≥ 1`) periodically onto `(c, c + p * ω^η) \ E`. -/
lemma HSet_shift_iter_mem {n : ℕ} (hn1 : 1 ≤ n) {c p η : Ordinal.{u}} (hp : 0 < p)
    {S : Set (Ordinal.{u})} (hS : S ∈ HSet n p) :
    ∃ T ∈ HSet n (c + p * ω ^ η),
      ∀ x : Ordinal.{u}, c < x → x < c + p * ω ^ η → (x - c) % p ≠ 0 →
        (x ∈ T ↔ (x - c) % p ∈ S) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨k, F, hF, rfl⟩ := hS
    have each : ∀ i : Fin k, ∃ T ∈ VSet (m + 1) (c + p * ω ^ η),
        ∀ x : Ordinal.{u}, c < x → x < c + p * ω ^ η → (x - c) % p ≠ 0 →
          (x ∈ T ↔ (x - c) % p ∈ F i) := by
      intro i
      obtain ⟨B, hB, A, hA, hFi⟩ := hF i
      let B' := {x : Ordinal.{u} | c ≤ x ∧ x - c ∈ iterSet p B}
      let A' := A ∩ Set.Iio p
      refine ⟨B' ∩ lastExp ⁻¹' A',
        ⟨B', H0_add_left_shift (H0_iterSet hp hB), A', VSet_inter_Iio_mem hA, rfl⟩,
        fun x hcx _ hmod => ?_⟩
      obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hcx
      have hsub : x - c = d := by rw [hd, Ordinal.add_sub_cancel]
      have hrm_pos : 0 < d % p := pos_iff_ne_zero.mpr (hsub ▸ hmod)
      have hrm_lt : d % p < p := mod_lt d hp.ne'
      have hly : lastExp x = lastExp (d % p) := by
        rw [hd, lastExp_add_of_pos c hd_pos]; conv_lhs => rw [← div_add_mod d p]
        rw [lastExp_add_of_pos (p * (d / p)) hrm_pos]
      simp only [B', A', Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, hcx.le, true_and, hsub, iterSet, hly, hFi]; exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, (lastExp_le_self _).trans_lt hrm_lt⟩⟩
    choose T hT_mem hT_iff using each
    refine ⟨⋃ i, T i, ⟨k, T, hT_mem, rfl⟩, fun x hcx hxlt hmod => ?_⟩
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => hT_iff i x hcx hxlt hmod

/-- Lemma 4.9 (`H0n`): `V ∈ HSet n Ω → derivOrd 0 V ∈ H0 Ω`. -/
theorem derivOrd_0_HSet_mem_H0 {n : ℕ} {Ω : Ordinal.{u}} {V : Set (Ordinal.{u})}
    (hV : V ∈ HSet n Ω) : derivOrd 0 V ∈ H0 Ω := by
  obtain ⟨k, F, hF, rfl⟩ := hV
  rw [derivOrd_iUnion_fin]
  have aux : ∀ {m : ℕ} (G : Fin m → Set (Ordinal.{u})),
      (∀ i, G i ∈ VSet n Ω) → (⋃ i, derivOrd 0 (G i)) ∈ H0 Ω := by
    intro m G hG
    induction m with
    | zero => simpa using H0_empty Ω
    | succ m ih =>
      have heq : (⋃ i : Fin (m + 1), derivOrd 0 (G i)) =
          derivOrd 0 (G 0) ∪ ⋃ i : Fin m, derivOrd 0 (G i.succ) := by
        ext x; simp [Fin.exists_fin_succ]
      rw [heq]
      refine H0_union ?_ (ih (fun i => G i.succ) (fun i => hG i.succ))
      cases n with
      | zero => exact derivOrd_0_mem_H0 (hG 0)
      | succ n' =>
        obtain ⟨B, hB, A, _, hG0⟩ := hG 0
        rw [hG0]; exact derivOrd_0_inter_preimage_mem_H0 hB A
  exact aux F hF

/-- Lemma 4.10 (`ldist`): for `i ≥ 1` and `B ∈ H0 Ω`, `d_i(B ∩ ℓ⁻¹ A) = d_i(B) ∩ ℓ⁻¹(d_{i-1} A)`
on `[0, Ω)`. -/
theorem derivOrd_ldist {i : ℕ} (hi : 1 ≤ i) {Ω : Ordinal.{u}} {B : Set (Ordinal.{u})}
    (hB : B ∈ H0 Ω) (A : Set (Ordinal.{u})) {x : Ordinal.{u}} (hxΩ : x < Ω) :
    x ∈ derivOrd i (B ∩ lastExp ⁻¹' A) ↔
      x ∈ derivOrd i B ∧ lastExp x ∈ derivOrd (i - 1) A := by
  constructor
  · intro h
    refine ⟨derivOrd_mono Set.inter_subset_left h, ?_⟩
    have hA : x ∈ derivOrd i (lastExp ⁻¹' A) := derivOrd_mono Set.inter_subset_right h
    have ⟨hx0, hx⟩ := hA
    have hpos : 0 < lastExp^[i + 1] x := by
      have := derivOrd_mono (Set.subset_univ _) hA
      rwa [derivOrd_univ] at this
    have hlx_pos : 0 < lastExp x := by
      by_contra h0; push Not at h0
      rw [Function.iterate_succ_apply, nonpos_iff_eq_zero.mp h0, lastExp_iter_zero] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨hlx_pos.ne', fun b β hb hβ => ?_⟩
    obtain ⟨c, hc⟩ := exists_eq_add_opow_lastExp (pos_iff_ne_zero.mpr hx0)
    have hcx : c < x := by rw [hc]; exact lt_add_of_pos_right _ (opow_omega_pos _)
    let β' : Fin i → Ordinal.{u} := fun m =>
      if hm : m.1 = 0 then b else β ⟨m.1 - 1, by omega⟩
    obtain ⟨y, hy1, hy2, hyβ, hyA⟩ := hx c β' hcx (fun m => by
      by_cases hm : m.1 = 0
      · exact Or.inr (by simpa [β', hm] using hb)
      · have hm' : m.1 - 1 < i - 1 := by omega
        have heq : m.1 + 1 = (m.1 - 1 + 1) + 1 := by omega
        rcases hβ ⟨m.1 - 1, hm'⟩ with h0 | hlt
        · exact Or.inl (by rwa [heq, Function.iterate_succ_apply])
        · exact Or.inr (by simpa [β', hm, heq, Function.iterate_succ_apply] using hlt))
    obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hy1
    have hd_lt : d < ω ^ lastExp x := by rw [hd, hc] at hy2; exact (add_lt_add_iff_left c).mp hy2
    have hly : lastExp y = lastExp d := by rw [hd, lastExp_add_of_pos c hd_pos]
    refine ⟨lastExp y, ?_, hly ▸ lastExp_lt_of_lt_opow hd_pos hd_lt, ?_, hyA⟩
    · have h0 := hyβ ⟨0, by omega⟩
      rcases h0 with h0 | hlt
      · exact absurd (by simpa using h0) hlx_pos.ne'
      · simpa [β'] using hlt
    · intro m
      have hm1 : m.1 + 1 < i := by omega
      have h := hyβ ⟨m.1 + 1, hm1⟩
      simpa [β', Function.iterate_succ_apply] using h
  · rintro ⟨hxB, hxA⟩
    have hx_univ : 0 < lastExp^[i + 1] x := by
      have := derivOrd_mono (Set.subset_univ _) hxB
      rwa [derivOrd_univ] at this
    have hlim : Order.IsSuccLimit x := isSuccLimit_of_mem_derivOrd hxB
    obtain ⟨c, β, η, n, hn, hη, hxeq, hper⟩ := isUPOn_nf_period (hB x hxΩ.le hlim)
    set p := ω ^ β * n
    have hp_pos : 0 < p := mul_pos (opow_omega_pos β) (by exact_mod_cast hn)
    have hlx : lastExp x = β + η := by
      rw [hxeq, omega_opow_mul_nat_mul_opow hn hη]; exact lastExp_eq_of_eq_add_opow rfl
    have hcx : c < x := by rw [hxeq]; exact lt_add_of_pos_right c (mul_pos hp_pos (opow_omega_pos η))
    have hβ_lt_lx : β < lastExp x := hlx ▸ lt_add_of_pos_right β hη
    have hmem_E : ∀ y : Ordinal.{u}, c < y → y < x → β < lastExp y →
        ∃ ξ : Ordinal.{u}, 0 < ξ ∧ ξ < ω ^ η ∧ y = c + p * ξ := by
      intro y hcy hyx hly
      obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hcy
      have hld : β < lastExp d := by rwa [hd, lastExp_add_of_pos c hd_pos] at hly
      obtain ⟨q, hq_pos, hq⟩ := (isMultiple_opow_iff_le_lastExp hd_pos).mpr (Order.add_one_le_of_lt hld)
      have hd_eq : d = p * (ω * q) := by rw [hq, ← omega_opow_mul_nat_mul_omega hn, mul_assoc]
      have hξ_lt : ω * q < ω ^ η :=
        (ord_mul_lt_mul_iff_left hp_pos).mp (by
          rw [← hd_eq]; rw [hd, hxeq] at hyx; exact (add_lt_add_iff_left c).mp hyx)
      exact ⟨ω * q, mul_pos omega0_pos hq_pos, hξ_lt, by rw [hd, hd_eq]⟩
    have hcB : c ∈ B := by
      let βz : Fin i → Ordinal.{u} := fun m => if m.1 = 0 then β else 0
      obtain ⟨z, hz1, hz2, hzβ, hzB⟩ := hxB.2 c βz hcx (fun m => by
        by_cases hm : m.1 = 0
        · exact Or.inr (by simpa [βz, hm] using hβ_lt_lx)
        · by_cases hm0 : lastExp^[m.1 + 1] x = 0
          · exact Or.inl hm0
          · exact Or.inr (by dsimp only [βz]; rw [if_neg hm]; exact pos_iff_ne_zero.mpr hm0))
      have hlz : β < lastExp z := by
        rcases hzβ ⟨0, by omega⟩ with h0 | hlt
        · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hβ_lt_lx).ne'
        · simpa [βz] using hlt
      obtain ⟨ξ, _, hξ_lt, hz_eq⟩ := hmem_E z hz1 hz2 hlz
      have h := hper ξ 0 hξ_lt hp_pos
      simp only [add_zero, ← hz_eq] at h; exact h.mp hzB
    refine ⟨hxB.1, fun b β₀ hb hβ₀ => ?_⟩
    set b' := max b c
    set β' := max (β₀ ⟨0, by omega⟩) β
    have hβ'_lt : β' < lastExp x := max_lt
      (by rcases hβ₀ ⟨0, by omega⟩ with h0 | hlt
          · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hβ_lt_lx).ne'
          · exact hlt)
      hβ_lt_lx
    obtain ⟨δ', hδ'_gt, hδ'_lt, hδ'_β, hδ'A⟩ := hxA.2 β' (fun j => β₀ ⟨j.1 + 1, by omega⟩) hβ'_lt
      (fun j => by
        rcases hβ₀ ⟨j.1 + 1, by omega⟩ with h0 | hlt
        · exact Or.inl (by simpa [Function.iterate_succ_apply] using h0)
        · exact Or.inr (by simpa [Function.iterate_succ_apply] using hlt))
    obtain ⟨c₀, hc₀⟩ := exists_eq_add_opow_lastExp (pos_iff_ne_zero.mpr hxB.1)
    set c' := max b' c₀
    have hc'_lt : c' < x := max_lt (max_lt hb hcx) (by rw [hc₀]; exact lt_add_of_pos_right _ (opow_omega_pos _))
    obtain ⟨d₀, hd₀⟩ := exists_sub_of_le (le_max_right b' c₀)
    have hd₀_lt : d₀ < ω ^ lastExp x := (add_lt_add_iff_left c₀).mp (by rw [← hd₀, ← hc₀]; exact hc'_lt)
    let y := c₀ + (d₀ + ω ^ δ')
    have hy_gt : b' < y := lt_of_le_of_lt (le_max_left b' c₀)
      (by rw [hd₀]; exact (add_lt_add_iff_left c₀).mpr (lt_add_of_pos_right d₀ (opow_omega_pos δ')))
    have hy_lt : y < x := by
      rw [hc₀]; exact (add_lt_add_iff_left c₀).mpr
        (isPrincipal_add_omega0_opow (lastExp x) hd₀_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr hδ'_lt))
    have hly : lastExp y = δ' := by
      show lastExp (c₀ + (d₀ + ω ^ δ')) = δ'
      rw [lastExp_add_of_pos c₀ (lt_of_lt_of_le (opow_omega_pos δ') (ord_le_add_left d₀ _)),
        lastExp_eq_of_eq_add_opow rfl]
    have hβ_lt_ly : β < lastExp y := hly.symm ▸ lt_of_le_of_lt (le_max_right _ _) hδ'_gt
    obtain ⟨ξ, _, hξ_lt, hy_eq⟩ := hmem_E y ((le_max_right b c).trans_lt hy_gt) hy_lt hβ_lt_ly
    have hyB : y ∈ B := by
      have h := hper ξ 0 hξ_lt hp_pos; simp only [add_zero, ← hy_eq] at h; exact h.mpr hcB
    refine ⟨y, (le_max_left b c).trans_lt hy_gt, hy_lt, fun m => ?_, hyB, by simpa [hly] using hδ'A⟩
    by_cases hm : m.1 = 0
    · have : m = ⟨0, by omega⟩ := Fin.ext hm; rw [this]
      exact Or.inr (by simpa [hly] using lt_of_le_of_lt (le_max_left _ _) hδ'_gt)
    · have heq : m.1 + 1 = (m.1 - 1 + 1) + 1 := by omega
      have hidx : (⟨m.1 - 1 + 1, by omega⟩ : Fin i) = m := Fin.ext (by dsimp; omega)
      rcases hδ'_β ⟨m.1 - 1, by omega⟩ with h0 | hlt
      · exact Or.inl (by rwa [heq, Function.iterate_succ_apply])
      · exact Or.inr (by
          rw [heq, Function.iterate_succ_apply, hly]
          rw [hidx] at hlt; exact hlt)

/-- Lemma 4.11 (`dnH0`): for `i ≥ 1` and `B ∈ H0 Ω`, `d_i(B)` agrees with a set in `HSet i Ω` on `[0, Ω)`. -/
theorem derivOrd_mem_HSet_of_H0 {i : ℕ} (hi : 1 ≤ i) :
    ∀ (Ω : Ordinal.{u}) (B : Set (Ordinal.{u})), B ∈ H0 Ω →
      ∃ S ∈ HSet i Ω, ∀ x < Ω, x ∈ derivOrd i B ↔ x ∈ S := by
  intro Ω
  induction Ω using WellFoundedLT.induction with
  | ind Ω ih =>
    intro B hB
    by_cases hΩ0 : Ω = 0
    · subst hΩ0; exact ⟨∅, HSet_empty i 0, fun _ hx => absurd hx not_lt_bot⟩
    · by_cases hlim : Order.IsSuccLimit Ω
      · obtain ⟨c, β, η, n, hn, hη, hΩeq, hper⟩ := isUPOn_nf_period (hB Ω le_rfl hlim)
        set p := ω ^ β * n
        have hp_pos : 0 < p := mul_pos (opow_omega_pos β) (by exact_mod_cast hn)
        have hc_lt : c < Ω := by rw [hΩeq]; exact lt_add_of_pos_right c (mul_pos hp_pos (opow_omega_pos η))
        have hp_lt : p < Ω := by
          have hω_le : ω ≤ ω ^ η := by
            conv_lhs => rw [← opow_one ω]
            exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr hη)
          have h1 : p < p * ω ^ η := calc p = p * 1 := (mul_one p).symm
            _ < p * ω := mul_lt_mul_of_pos_left one_lt_omega0 hp_pos
            _ ≤ p * ω ^ η := mul_le_mul_right hω_le p
          exact lt_of_lt_of_le h1 (by rw [hΩeq]; exact ord_le_add_left c _)
        -- 1. Below c
        obtain ⟨Sc, hSc_mem, hSc_iff⟩ := ih c hc_lt B (H0_of_le hc_lt.le hB)
        let S1 := Sc ∩ Set.Iio c
        have hS1_mem : S1 ∈ HSet i Ω := HSet_inter_Iio_mem hSc_mem
        -- 2. Singleton {c}
        let S2 : Set (Ordinal.{u}) := if c ∈ derivOrd i B then {c} else ∅
        have hS2_mem : S2 ∈ HSet i Ω := by
          by_cases hcD : c ∈ derivOrd i B
          · simpa [S2, hcD] using H0_subset_HSet (H0_singleton Ω c)
          · simpa [S2, hcD] using HSet_empty i Ω
        -- 3. Non-multiples of p in (c, Ω)
        have hcp_le : c + p ≤ Ω := by
          rw [hΩeq]; exact add_le_add_right (by
            conv_lhs => rw [← mul_one p]
            exact mul_le_mul_right (Order.one_le_iff_pos.mpr (opow_omega_pos η)) p) c
        obtain ⟨Sp, hSp_mem, hSp_iff⟩ := ih p hp_lt (shiftSet c B) (H0_shiftSet hB hcp_le)
        obtain ⟨T3, hT3_mem, hT3_iff⟩ := HSet_shift_iter_mem hi (c := c) (η := η) hp_pos hSp_mem
        rw [← hΩeq] at hT3_mem
        let nonMult := {x : Ordinal.{u} | c ≤ x ∧ x - c ∈ (iterSet p {0})ᶜ} ∩ Set.Ioi c
        have hnm_mem : nonMult ∈ HSet i Ω :=
          H0_subset_HSet (H0_inter (by rw [hΩeq]; exact H0_add_left_shift (H0_compl (H0_iterSet hp_pos (H0_singleton p 0)))) (H0_Ioi Ω c))
        let S3 := T3 ∩ nonMult
        have hS3_mem : S3 ∈ HSet i Ω := HSet_inter hT3_mem hnm_mem
        -- 4. Successor multiples c + p * (q₀ + 1) in (c, Ω)
        let Eopen := {x : Ordinal.{u} | c < x ∧ β < lastExp x}
        have hEopen_H0 : Eopen ∈ H0 Ω := H0_inter (H0_Ioi Ω c) (U1_mem_H0 Ω β)
        let succMult := {x : Ordinal.{u} | c ≤ x ∧ x - c ∈ iterSet p {0}} ∩ Set.Ioi c ∩ Eopenᶜ
        have hsm_mem : succMult ∈ HSet i Ω :=
          H0_subset_HSet (H0_inter (H0_inter (by rw [hΩeq]; exact H0_add_left_shift (H0_iterSet hp_pos (H0_singleton p 0))) (H0_Ioi Ω c)) (H0_compl hEopen_H0))
        let S4 : Set (Ordinal.{u}) := if p ∈ derivOrd i (shiftSet c B) then succMult else ∅
        have hS4_mem : S4 ∈ HSet i Ω := by
          by_cases hpD : p ∈ derivOrd i (shiftSet c B)
          · simpa [S4, hpD] using hsm_mem
          · simpa [S4, hpD] using HSet_empty i Ω
        -- 5. Limit multiples Eopen ∩ (c, Ω)
        let S5 : Set (Ordinal.{u}) := if c ∈ B then Eopen ∩ {x | 0 < lastExp^[i + 1] x} else ∅
        have hS5_mem : S5 ∈ HSet i Ω := by
          by_cases hcB : c ∈ B
          · simpa [S5, hcB] using HSet_inter (H0_subset_HSet hEopen_H0) (VSet_mem_HSet (iter_lastExp_pos_mem_VSet i Ω))
          · simpa [S5, hcB] using HSet_empty i Ω
        -- Helper: for y ∈ (c, Ω), y ∈ Eopen ↔ (y - c) % p = 0 ∧ IsSuccLimit ((y - c) / p)
        have hE_char : ∀ y : Ordinal.{u}, c < y → y < Ω →
            (β < lastExp y ↔ (y - c) % p = 0 ∧ Order.IsSuccLimit ((y - c) / p)) := by
          intro y hcy hyΩ
          obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hcy
          have hsub : y - c = d := by rw [hd, Ordinal.add_sub_cancel]
          rw [hsub, hd, lastExp_add_of_pos c hd_pos]
          constructor
          · intro hlt
            obtain ⟨ζ, hζ_pos, hζ⟩ := (isMultiple_opow_iff_le_lastExp hd_pos).mpr (Order.add_one_le_of_lt hlt)
            have hd_eq : d = p * (ω * ζ) := by rw [hζ, ← omega_opow_mul_nat_mul_omega hn, mul_assoc]
            refine ⟨by rw [hd_eq]; simp, ?_⟩
            rw [hd_eq, Ordinal.mul_div_cancel (ω * ζ) hp_pos.ne']
            exact isSuccLimit_mul_left isSuccLimit_omega0 hζ_pos
          · rintro ⟨hmod, hql⟩
            have hd_eq : d = p * (d / p) := by have := (div_add_mod d p).symm; rwa [hmod, add_zero] at this
            obtain ⟨ζ, hζ⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hql.isSuccPrelimit
            have hd_eq' : d = ω ^ (β + 1) * ζ := by rw [hd_eq, hζ, ← mul_assoc, omega_opow_mul_nat_mul_omega hn]
            have hζ_pos : 0 < ζ := by
              by_contra h0; push Not at h0
              rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hd_eq'; exact hd_pos.ne' hd_eq'
            exact mem_U1_iff_isMultiple.mpr ⟨hd_pos, ⟨ζ, hζ_pos, hd_eq'⟩⟩
        refine ⟨S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5,
          HSet_union (HSet_union (HSet_union (HSet_union hS1_mem hS2_mem) hS3_mem) hS4_mem) hS5_mem, ?_⟩
        intro x hxΩ
        rcases lt_trichotomy x c with hlt | rfl | hgt
        · -- x < c
          have hn2 : x ∉ S2 := by by_cases h : c ∈ derivOrd i B <;> simp [S2, h, hlt.ne]
          have hn3 : x ∉ S3 := fun h => hlt.not_ge h.2.2.le
          have hn4 : x ∉ S4 := by by_cases h : p ∈ derivOrd i (shiftSet c B) <;> simp [S4, h, succMult, hlt.not_ge]
          have hn5 : x ∉ S5 := by by_cases h : c ∈ B <;> simp [S5, h, Eopen, hlt.not_gt]
          simp only [Set.mem_union, hn2, hn3, hn4, hn5, or_false, S1, Set.mem_inter_iff, Set.mem_Iio, hlt, and_true]
          exact hSc_iff x hlt
        · -- x = c
          have hn1 : x ∉ S1 := fun h => lt_irrefl x h.2
          have hn3 : x ∉ S3 := fun h => lt_irrefl x h.2.2
          have hn4 : x ∉ S4 := by by_cases h : p ∈ derivOrd i (shiftSet x B) <;> simp [S4, h, succMult]
          have hn5 : x ∉ S5 := by by_cases h : x ∈ B <;> simp [S5, h, Eopen]
          by_cases hcD : x ∈ derivOrd i B <;> simp [S2, hn1, hn3, hn4, hn5, hcD]
        · -- c < x < Ω
          have hn1 : x ∉ S1 := fun h => hgt.not_ge h.2.le
          have hn2 : x ∉ S2 := by by_cases h : c ∈ derivOrd i B <;> simp [S2, h, hgt.ne']
          obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hgt
          have hsub : x - c = d := by rw [hd, Ordinal.add_sub_cancel]
          have hd_lt : d < p * ω ^ η := by rw [hd, hΩeq] at hxΩ; exact (add_lt_add_iff_left c).mp hxΩ
          by_cases hmod0 : d % p = 0
          · have hn3 : x ∉ S3 := fun h => by
              have := h.2.1.2; simp [hsub, iterSet, hmod0] at this
            by_cases hql : Order.IsSuccLimit (d / p)
            · have hE_x : β < lastExp x := (hE_char x hgt hxΩ).mpr ⟨by rwa [hsub], by rwa [hsub]⟩
              have hn4 : x ∉ S4 := by
                by_cases h : p ∈ derivOrd i (shiftSet c B) <;> simp [S4, h, succMult, Eopen, hE_x]
              simp only [Set.mem_union, hn1, hn2, hn3, hn4, false_or, or_false]
              -- x ∈ d_i(B) ↔ c ∈ B ∧ 0 < lastExp^[i+1] x (since Eopen is ϑ_1-open, hence ϑ_i-open!)
              have hagree : ∀ y : Ordinal.{u}, c < y → y < x → β < lastExp y → (y ∈ B ↔ c ∈ B) := by
                intro y hcy hyx hly
                have ⟨hym, _⟩ := (hE_char y hcy (hyx.trans hxΩ)).mp hly
                obtain ⟨e, he_pos, he⟩ := exists_pos_sub_of_lt hcy
                have he_lt : e < p * ω ^ η := (add_lt_add_iff_left c).mp (by rw [← he, ← hΩeq]; exact hyx.trans hxΩ)
                have hper_e := isPeriodic_add_right_mul hp_pos hper he_lt
                rw [show y - c = e by rw [he, Ordinal.add_sub_cancel]] at hym
                rw [he, hper_e, hym, add_zero]
              have hd_iff : x ∈ derivOrd i B ↔ c ∈ B ∧ 0 < lastExp^[i + 1] x := by
                constructor
                · intro hxD
                  have hpos : 0 < lastExp^[i + 1] x := by
                    have := derivOrd_mono (Set.subset_univ _) hxD; rwa [derivOrd_univ] at this
                  let βz : Fin i → Ordinal.{u} := fun m => if m.1 = 0 then β else 0
                  obtain ⟨y, hy1, hy2, hyβ, hyB⟩ := hxD.2 c βz hgt (fun m => by
                    by_cases hm : m.1 = 0
                    · exact Or.inr (by simpa [βz, hm] using hE_x)
                    · by_cases hm0 : lastExp^[m.1 + 1] x = 0
                      · exact Or.inl hm0
                      · exact Or.inr (by dsimp only [βz]; rw [if_neg hm]; exact pos_iff_ne_zero.mpr hm0))
                  have hly : β < lastExp y := by
                    rcases hyβ ⟨0, by omega⟩ with h0 | hlt
                    · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hE_x).ne'
                    · simpa [βz] using hlt
                  exact ⟨(hagree y hy1 hy2 hly).mp hyB, hpos⟩
                · rintro ⟨hcB, hpos⟩
                  have hxu : x ∈ derivOrd i Set.univ := by rwa [derivOrd_univ]
                  refine ⟨hxu.1, fun b β₀ hb hβ₀ => ?_⟩
                  let β₁ : Fin i → Ordinal.{u} := fun m => if m.1 = 0 then max (β₀ m) β else β₀ m
                  obtain ⟨y, hy1, hy2, hyβ, _⟩ := hxu.2 (max b c) β₁ (max_lt hb hgt) (fun m => by
                    by_cases hm : m.1 = 0
                    · rcases hβ₀ m with h0 | hlt
                      · rw [hm] at h0; exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hE_x).ne'
                      · exact Or.inr (by dsimp only [β₁]; rw [if_pos hm, hm]; exact max_lt (by simpa [hm] using hlt) hE_x)
                    · dsimp only [β₁]; rw [if_neg hm]; exact hβ₀ m)
                  have hly : β < lastExp y := by
                    rcases hyβ ⟨0, by omega⟩ with h0 | hlt
                    · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hE_x).ne'
                    · exact lt_of_le_of_lt (le_max_right _ _) (by simpa [β₁] using hlt)
                  refine ⟨y, (le_max_left b c).trans_lt hy1, hy2, fun m => ?_,
                    (hagree y ((le_max_right b c).trans_lt hy1) hy2 hly).mpr hcB⟩
                  by_cases hm : m.1 = 0
                  · rcases hyβ m with h0 | hlt
                    · exact Or.inl h0
                    · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) (by simpa [β₁, hm] using hlt))
                  · simpa [β₁, hm] using hyβ m
              rw [hd_iff]
              by_cases hcB : c ∈ B <;> simp [S5, hcB, Eopen, hgt, hE_x]
            · have hnotE : ¬ β < lastExp x := fun h => hql (by simpa [hsub] using ((hE_char x hgt hxΩ).mp h).2)
              have hn5 : x ∉ S5 := by by_cases h : c ∈ B <;> simp [S5, h, Eopen, hnotE]
              have hd_eq := (div_add_mod d p).symm; rw [hmod0, add_zero] at hd_eq
              have hq_pos : 0 < d / p := by
                by_contra h0; push Not at h0
                rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hd_eq; exact hd_pos.ne' hd_eq
              obtain ⟨q₀, hq₀⟩ := ord_eq_succ_of_not_isSuccLimit hq_pos hql
              have hd_eq' : d = p * q₀ + p := by rw [hd_eq, hq₀, mul_add, mul_one]
              have hd_iff : x ∈ derivOrd i B ↔ p ∈ derivOrd i (shiftSet c B) := by
                rw [hd, mem_derivOrd_add_iff c hd_pos, hd_eq', mem_derivOrd_add_iff (p * q₀) hp_pos]
                refine mem_derivOrd_congr_below fun y hy => ?_
                have hlt1 : p * q₀ + y < p * ω ^ η := lt_trans ((add_lt_add_iff_left _).mpr hy) (by rwa [← hd_eq'])
                simp [shiftSet, isPeriodic_add_right_mul hp_pos hper hlt1, mul_add_mod_self, mod_eq_of_lt hy]
              simp only [Set.mem_union, hn1, hn2, hn3, hn5, false_or, or_false, hd_iff]
              by_cases hpD : p ∈ derivOrd i (shiftSet c B) <;>
                simp [S4, hpD, succMult, Eopen, hgt.le, hgt, hsub, iterSet, hmod0, hnotE]
          · -- d % p ≠ 0
            have hn4 : x ∉ S4 := by
              by_cases h : p ∈ derivOrd i (shiftSet c B) <;> simp [S4, h, succMult, hsub, iterSet, hmod0]
            have hn5 : x ∉ S5 := by
              have hnotE : ¬ β < lastExp x := fun h => hmod0 (by simpa [hsub] using ((hE_char x hgt hxΩ).mp h).1)
              by_cases h : c ∈ B <;> simp [S5, h, Eopen, hnotE]
            have hr_pos : 0 < d % p := pos_iff_ne_zero.mpr hmod0
            have hr_lt : d % p < p := mod_lt d hp_pos.ne'
            have hd_iff : x ∈ derivOrd i B ↔ d % p ∈ derivOrd i (shiftSet c B) := by
              rw [hd, mem_derivOrd_add_iff c hd_pos]; conv_lhs => rw [← div_add_mod d p]
              rw [
                mem_derivOrd_add_iff (p * (d / p)) hr_pos]
              refine mem_derivOrd_congr_below fun y hy => ?_
              have hlt1 : p * (d / p) + y < p * ω ^ η :=
                lt_trans ((add_lt_add_iff_left _).mpr hy) (by rwa [div_add_mod d p])
              simp [shiftSet, isPeriodic_add_right_mul hp_pos hper hlt1, mul_add_mod_self, mod_eq_of_lt (hy.trans hr_lt)]
            simp only [Set.mem_union, hn1, hn2, hn4, hn5, false_or, or_false, S3, Set.mem_inter_iff,
              nonMult, Set.mem_ofPred_eq, hgt.le, true_and, hsub, iterSet, Set.mem_compl_iff,
              Set.mem_singleton_iff, hmod0, not_false_eq_true, Set.mem_Ioi, hgt, and_true]
            rw [hd_iff, hSp_iff (d % p) hr_lt, ← hsub, hT3_iff x hgt (by rwa [← hΩeq]) (by rwa [hsub])]
      · obtain ⟨β, rfl⟩ := ord_eq_succ_of_not_isSuccLimit (pos_iff_ne_zero.mpr hΩ0) hlim
        obtain ⟨S₀, hS₀_mem, hS₀_iff⟩ := ih β (lt_add_one β) B (H0_succ_iff.mp hB)
        have hS₀' : S₀ ∩ Set.Iio β ∈ HSet i (β + 1) := HSet_inter_Iio_mem hS₀_mem
        let S : Set (Ordinal.{u}) := if β ∈ derivOrd i B then (S₀ ∩ Set.Iio β) ∪ {β} else S₀ ∩ Set.Iio β
        have hS_mem : S ∈ HSet i (β + 1) := by
          by_cases hβD : β ∈ derivOrd i B
          · simpa [S, hβD] using HSet_union hS₀' (H0_subset_HSet (H0_singleton (β + 1) β))
          · simpa [S, hβD] using hS₀'
        refine ⟨S, hS_mem, fun x hx => ?_⟩
        have hle : x ≤ β := Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one])
        rcases eq_or_lt_of_le hle with rfl | hlt
        · by_cases hβD : x ∈ derivOrd i B <;> simp [S, hβD]
        · by_cases hβD : β ∈ derivOrd i B <;> simp [S, hβD, hlt, hlt.ne, hS₀_iff x hlt]

/-- Lemma 4.12: for all `i ≤ n` and `V ∈ VSet n Ω`, `d_i(V)` agrees with a set in `HSet i Ω` on `[0, Ω)`. -/
theorem derivOrd_mem_HSet_of_VSet : ∀ {i n : ℕ} (_ : i ≤ n) (Ω : Ordinal.{u})
    {V : Set (Ordinal.{u})}, V ∈ VSet n Ω →
    ∃ S ∈ HSet i Ω, ∀ x < Ω, x ∈ derivOrd i V ↔ x ∈ S
  | 0, n, _, Ω, V, hV =>
    ⟨derivOrd 0 V, H0_subset_HSet (derivOrd_0_HSet_mem_H0 (VSet_mem_HSet hV)), fun _ _ => Iff.rfl⟩
  | i + 1, 0, h, _, _, _ => by omega
  | i + 1, n + 1, h, Ω, _, ⟨B, hB, A, hA, rfl⟩ => by
    obtain ⟨SB, hSB_mem, hSB_iff⟩ := derivOrd_mem_HSet_of_H0 (Nat.succ_pos i) Ω B hB
    obtain ⟨SA, hSA_mem, hSA_iff⟩ := derivOrd_mem_HSet_of_VSet (Nat.le_of_succ_le_succ h) Ω hA
    refine ⟨SB ∩ lastExp ⁻¹' SA, HSet_inter hSB_mem (HSet_preimage_lastExp hSA_mem), fun x hxΩ => ?_⟩
    rw [derivOrd_ldist (Nat.succ_pos i) hB A hxΩ]
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr (hSB_iff x hxΩ) (hSA_iff (lastExp x) ((lastExp_le_self x).trans_lt hxΩ))

/-- Conjunct 3 (closure of `HSub n Ω` under `d_i` for `i ≤ n`). -/
theorem derivOp_HSub_mem {i n : ℕ} (hi : i ≤ n) (Ω : Ordinal.{u}) {U : Set (OrdSeg Ω)}
    (hU : U ∈ HSub n Ω) : derivOp (icardTop i Ω) U ∈ HSub i Ω := by
  obtain ⟨S, ⟨k, F, hF, rfl⟩, rfl⟩ := hU
  have aux : ∀ {m : ℕ} (G : Fin m → Set (Ordinal.{u})), (∀ j, G j ∈ VSet n Ω) →
      ∃ S ∈ HSet i Ω, ∀ x < Ω, x ∈ derivOrd i (⋃ j, G j) ↔ x ∈ S := by
    intro m G hG
    induction m with
    | zero => exact ⟨∅, HSet_empty i Ω, fun _ _ => by simp [derivOrd_empty]⟩
    | succ m ih =>
      obtain ⟨S0, hS0_mem, hS0_iff⟩ := derivOrd_mem_HSet_of_VSet hi Ω (hG 0)
      obtain ⟨Sr, hSr_mem, hSr_iff⟩ := ih (fun j => G j.succ) (fun j => hG j.succ)
      refine ⟨S0 ∪ Sr, HSet_union hS0_mem hSr_mem, fun x hx => ?_⟩
      have heq : (⋃ j : Fin (m + 1), G j) = G 0 ∪ ⋃ j : Fin m, G j.succ := by
        ext y; simp [Fin.exists_fin_succ]
      rw [heq, derivOrd_union]
      exact or_congr (hS0_iff x hx) (hSr_iff x hx)
  obtain ⟨S, hS_mem, hS_iff⟩ := aux F hF
  refine ⟨S, hS_mem, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq]
  rw [show ({y : OrdSeg Ω | y.1 ∈ ⋃ j, F j} : Set (OrdSeg Ω)) = {y | y.1 ∈ ⋃ j, F j} from rfl,
    mem_derivOp_icardTop_iff_derivOrd]
  exact hS_iff x.1 x.2

/-! ### Part 2d: `d_i(U)` is `ϑ_{i+1}`-open for `U ∈ HSub n Ω` (`i ≤ n`), yielding GLP Axiom (iv) -/

/-- Continuity of `lastExp : (OrdSeg Ω, ϑ_{i+1}) → (OrdSeg Ω, ϑ_i)`. -/
lemma isOpen_preimage_lastExp {i : ℕ} {Ω : Ordinal.{u}} {V : Set (OrdSeg Ω)}
    (hV : (icardTop i Ω).IsOpen V) :
    (icardTop (i + 1) Ω).IsOpen {x : OrdSeg Ω | (⟨lastExp x.1, (lastExp_le_self x.1).trans_lt x.2⟩ : OrdSeg Ω) ∈ V} := by
  let f : OrdSeg Ω → OrdSeg Ω := fun x => ⟨lastExp x.1, (lastExp_le_self x.1).trans_lt x.2⟩
  induction hV with
  | univ => exact isOpen_univ_icardTop (i + 1) Ω
  | inter U W _ _ ih1 ih2 => exact isOpen_inter_icardTop ih1 ih2
  | sUnion S _ ih =>
    have heq : f ⁻¹' (⋃₀ S) = ⋃₀ (Set.preimage f '' S) := by ext x; simp
    change (icardTop (i + 1) Ω).IsOpen (f ⁻¹' ⋃₀ S)
    rw [heq]; exact isOpen_sUnion_icardTop fun _ ⟨U, hU, hUW⟩ => hUW ▸ ih U hU
  | basic W hmem =>
    rcases hmem with (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨m, hm, β, rfl⟩
    · exact isOpen_U_icardTop (by omega : 1 ≤ i + 1) Ω a
    · show (icardTop (i + 1) Ω).IsOpen {x : OrdSeg Ω | lastExp x.1 < b}
      rw [isOpen_icardTop_iff]
      intro x hx
      by_cases hx0 : x.1 = 0
      · exact Or.inl hx0
      · obtain ⟨c, hc⟩ := exists_eq_add_opow_lastExp (pos_iff_ne_zero.mpr hx0)
        refine Or.inr ⟨c, fun _ => 0, by rw [hc]; exact lt_add_of_pos_right _ (opow_omega_pos _),
          fun m => by
            by_cases h0 : lastExp^[m.1 + 1] x.1 = 0
            · exact Or.inl h0
            · exact Or.inr (pos_iff_ne_zero.mpr h0), ?_⟩
        rintro y ⟨hcy, hyx, _⟩
        change lastExp y.1 < b
        rcases eq_or_lt_of_le hyx with heq | hlt
        · rw [heq]; exact hx
        · obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hcy
          have hd_lt : d < ω ^ lastExp x.1 := by rw [hd, hc] at hlt; exact (add_lt_add_iff_left c).mp hlt
          rw [hd, lastExp_add_of_pos c hd_pos]
          exact (lastExp_lt_of_lt_opow hd_pos hd_lt).trans hx
    · have heq : f ⁻¹' {y | β < lastExp^[m] y.1} = {x | β < lastExp^[m + 1] x.1} := by
        ext x; simp [f, Function.iterate_succ_apply]
      change (icardTop (i + 1) Ω).IsOpen (f ⁻¹' {y | β < lastExp^[m] y.1})
      rw [heq]; exact isOpen_U_icardTop (by omega : m + 1 ≤ i + 1) Ω β

/-- Openness of `d_0(B ∩ ℓ⁻¹ A)` in `ϑ_1` for `B ∈ H0 Ω`. -/
lemma isOpen_derivOp_0_inter_preimage {Ω : Ordinal.{u}} {B : Set (Ordinal.{u})} (hB : B ∈ H0 Ω)
    (A : Set (Ordinal.{u})) :
    (icardTop 1 Ω).IsOpen {x : OrdSeg Ω | x.1 ∈ derivOrd 0 (B ∩ lastExp ⁻¹' A)} := by
  rw [isOpen_icardTop_iff]
  intro x hx
  have hlim : Order.IsSuccLimit x.1 := isSuccLimit_of_mem_derivOrd hx
  obtain ⟨c, β, η, n, hn, hη, hxeq, hper⟩ := isUPOn_nf_period (hB x.1 x.2.le hlim)
  set p := ω ^ β * n
  have hp_pos : 0 < p := mul_pos (opow_omega_pos β) (by exact_mod_cast hn)
  have hcx : c < x.1 := by rw [hxeq]; exact lt_add_of_pos_right c (mul_pos hp_pos (opow_omega_pos η))
  have hxeq_pow : x.1 = c + ω ^ (β + η) := by rw [hxeq, omega_opow_mul_nat_mul_opow hn hη]
  have hlx_eq : lastExp x.1 = β + η := lastExp_eq_of_eq_add_opow hxeq_pow
  have hβ_lt_lx : β < lastExp x.1 := hlx_eq ▸ lt_add_of_pos_right β hη
  by_cases hhit : ∃ y₀ : Ordinal.{u}, 0 < y₀ ∧ y₀ < p ∧ c + y₀ ∈ B ∧ lastExp y₀ ∈ A
  · obtain ⟨y₀, hy₀_pos, hy₀_lt, hy₀B, hy₀A⟩ := hhit
    refine Or.inr ⟨c, fun _ => β, hcx, fun m => Or.inr (by have hm0 : m.1 = 0 := Nat.lt_one_iff.mp m.2; dsimp only; rw [hm0]; simpa using hβ_lt_lx), ?_⟩
    rintro y ⟨hcy, hyx, hyβ⟩
    have hly : β < lastExp y.1 := by
      rcases hyβ ⟨0, Nat.zero_lt_one⟩ with h0 | hlt
      · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hβ_lt_lx).ne'
      · exact hlt
    obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hcy
    have hld : β < lastExp d := by rwa [hd, lastExp_add_of_pos c hd_pos] at hly
    obtain ⟨q, hq_pos, hq⟩ := (isMultiple_opow_iff_le_lastExp hd_pos).mpr (Order.add_one_le_of_lt hld)
    have hd_eq : d = p * (ω * q) := by rw [hq, ← omega_opow_mul_nat_mul_omega hn, mul_assoc]
    have hq_lim : Order.IsSuccLimit (ω * q) := isSuccLimit_mul_left isSuccLimit_omega0 hq_pos
    have hq_le : ω * q ≤ ω ^ η :=
      (ord_mul_le_mul_iff_left hp_pos).mp (by rw [← hd_eq]; exact (add_le_add_iff_left c).mp (by rwa [← hd, ← hxeq]))
    change y.1 ∈ derivOrd 0 (B ∩ lastExp ⁻¹' A)
    rw [derivOrd_0_iff]; refine ⟨(lt_of_le_of_lt bot_le hcy).ne', fun b hb => ?_⟩
    by_cases hbc : b < c
    · refine ⟨c + y₀, lt_of_lt_of_le hbc (ord_le_add_right c y₀), ?_,
        hy₀B, by show lastExp (c + y₀) ∈ A; rwa [lastExp_add_of_pos c hy₀_pos]⟩
      rw [hd, hd_eq]; exact (add_lt_add_iff_left c).mpr
        (lt_of_lt_of_le hy₀_lt (by
          conv_lhs => rw [← mul_one p]
          exact mul_le_mul_right (Order.one_le_iff_pos.mpr hq_lim.bot_lt) p))
    · push Not at hbc
      obtain ⟨b₀, hb₀⟩ := exists_sub_of_le hbc
      have hb₀_lt : b₀ < p * (ω * q) := by rw [hb₀, hd, hd_eq] at hb; exact (add_lt_add_iff_left c).mp hb
      let ξ := b₀ / p + 1
      have hξ_lt : ξ < ω * q := hq_lim.succ_lt ((lt_mul_iff_div_lt hp_pos.ne').mp hb₀_lt)
      refine ⟨c + (p * ξ + y₀), ?_, ?_,
        (hper ξ y₀ (hξ_lt.trans_le hq_le) hy₀_lt).mpr hy₀B,
        by show lastExp (c + (p * ξ + y₀)) ∈ A
           rw [lastExp_add_of_pos c (lt_of_lt_of_le hy₀_pos (ord_le_add_left _ _)),
             lastExp_add_of_pos (p * ξ) hy₀_pos]; exact hy₀A⟩
      · rw [hb₀]; apply (add_lt_add_iff_left c).mpr
        calc b₀ = p * (b₀ / p) + b₀ % p := (div_add_mod b₀ p).symm
          _ < p * (b₀ / p) + p := (add_lt_add_iff_left _).mpr (mod_lt b₀ hp_pos.ne')
          _ = p * ξ := by rw [mul_add, mul_one]
          _ ≤ p * ξ + y₀ := ord_le_add_right _ _
      · rw [hd, hd_eq]; apply (add_lt_add_iff_left c).mpr
        calc p * ξ + y₀ < p * ξ + p := (add_lt_add_iff_left _).mpr hy₀_lt
          _ = p * (ξ + 1) := (mul_add_one p ξ).symm
          _ ≤ p * (ω * q) := mul_le_mul_right (hq_lim.succ_lt hξ_lt).le p
  · obtain ⟨z₀, hz₀_gt, hz₀_lt, hz₀B, hz₀A⟩ := (derivOrd_0_iff.mp hx).2 c hcx
    obtain ⟨d₀, hd₀_pos, hd₀⟩ := exists_pos_sub_of_lt hz₀_gt
    have hd₀_lt : d₀ < p * ω ^ η := by rw [hd₀, hxeq] at hz₀_lt; exact (add_lt_add_iff_left c).mp hz₀_lt
    have hd₀_mod : d₀ % p = 0 := by
      by_contra hne
      apply hhit
      have hr_pos : 0 < d₀ % p := pos_iff_ne_zero.mpr hne
      have hr_lt : d₀ % p < p := mod_lt d₀ hp_pos.ne'
      refine ⟨d₀ % p, hr_pos, hr_lt,
        (isPeriodic_add_right_mul hp_pos hper hd₀_lt).mp (hd₀ ▸ hz₀B), ?_⟩
      change lastExp z₀ ∈ A at hz₀A
      rw [hd₀, lastExp_add_of_pos c hd₀_pos, (div_add_mod d₀ p).symm,
        lastExp_add_of_pos (p * (d₀ / p)) hr_pos] at hz₀A
      exact hz₀A
    have hdiv_eq : d₀ = p * (d₀ / p) := by have := (div_add_mod d₀ p).symm; rwa [hd₀_mod, add_zero] at this
    have hcB : c ∈ B := by
      have h := hper (d₀ / p) 0 ((lt_mul_iff_div_lt hp_pos.ne').mp hd₀_lt) hp_pos
      simp only [add_zero, ← hdiv_eq, ← hd₀] at h; exact h.mp hz₀B
    have hβ_le_lz : β ≤ lastExp z₀ := by
      rw [hd₀, lastExp_add_of_pos c hd₀_pos]
      exact le_lastExp_of_mod_opow_mul_nat_zero hn hd₀_pos hd₀_mod
    have hlz_lt : lastExp z₀ < lastExp x.1 := by
      rw [hd₀, lastExp_add_of_pos c hd₀_pos, hlx_eq]
      exact lastExp_lt_of_lt_opow hd₀_pos (by rw [hd₀, hxeq_pow] at hz₀_lt; exact (add_lt_add_iff_left c).mp hz₀_lt)
    refine Or.inr ⟨c, fun _ => lastExp z₀, hcx, fun m => Or.inr (by have hm0 : m.1 = 0 := Nat.lt_one_iff.mp m.2; dsimp only; rw [hm0]; simpa using hlz_lt), ?_⟩
    rintro y ⟨hcy, hyx, hyβ⟩
    have hly : lastExp z₀ < lastExp y.1 := by
      rcases hyβ ⟨0, Nat.zero_lt_one⟩ with h0 | hlt
      · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hlz_lt).ne'
      · exact hlt
    obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hcy
    have hld : lastExp z₀ < lastExp d := by rwa [hd, lastExp_add_of_pos c hd_pos] at hly
    have hd_le : d ≤ p * ω ^ η := (add_le_add_iff_left c).mp (by rwa [← hd, ← hxeq])
    have hd_in := mem_derivOrd_0_E_of_lt (β := β) (a := lastExp z₀) hn hz₀A hβ_le_lz hld
    change y.1 ∈ derivOrd 0 (B ∩ lastExp ⁻¹' A)
    rw [hd, mem_derivOrd_add_iff c hd_pos]
    refine ⟨hd_in.1, fun b _ hb _ => ?_⟩
    obtain ⟨w, hw1, hw2, ⟨hw_pos, hw_mod⟩, hwA⟩ := (derivOrd_0_iff.mp hd_in).2 b hb
    have hw_eq : w = p * (w / p) := by have := (div_add_mod w p).symm; rwa [hw_mod, add_zero] at this
    have hwB : c + w ∈ B := by
      have h := hper (w / p) 0 ((lt_mul_iff_div_lt hp_pos.ne').mp (hw2.trans_le hd_le)) hp_pos
      simp only [add_zero, ← hw_eq] at h; exact h.mpr hcB
    exact ⟨w, hw1, hw2, fun m => Fin.elim0 m, hwB,
      by show lastExp (c + w) ∈ A; rwa [lastExp_add_of_pos c hw_pos]⟩

/-- Openness of `d_i(B)` in `ϑ_{i+1}` for `i ≥ 1` and `B ∈ H0 Ω`. -/
lemma isOpen_derivOp_H0_of_pos {i : ℕ} (hi : 1 ≤ i) {Ω : Ordinal.{u}} {B : Set (Ordinal.{u})}
    (hB : B ∈ H0 Ω) :
    (icardTop (i + 1) Ω).IsOpen {x : OrdSeg Ω | x.1 ∈ derivOrd i B} := by
  rw [isOpen_icardTop_iff]
  intro x hx
  have hpos : 0 < lastExp^[i + 1] x.1 := by
    have := derivOrd_mono (Set.subset_univ _) hx; rwa [derivOrd_univ] at this
  have hlim : Order.IsSuccLimit x.1 := isSuccLimit_of_mem_derivOrd hx
  obtain ⟨c, β, η, n, hn, hη, hxeq, hper⟩ := isUPOn_nf_period (hB x.1 x.2.le hlim)
  set p := ω ^ β * n
  have hp_pos : 0 < p := mul_pos (opow_omega_pos β) (by exact_mod_cast hn)
  have hcx : c < x.1 := by rw [hxeq]; exact lt_add_of_pos_right c (mul_pos hp_pos (opow_omega_pos η))
  have hlx : lastExp x.1 = β + η := by
    rw [hxeq, omega_opow_mul_nat_mul_opow hn hη]; exact lastExp_eq_of_eq_add_opow rfl
  have hβ_lt_lx : β < lastExp x.1 := hlx ▸ lt_add_of_pos_right β hη
  have hcB : c ∈ B := by
    let βz : Fin i → Ordinal.{u} := fun m => if m.1 = 0 then β else 0
    obtain ⟨z, hz1, hz2, hzβ, hzB⟩ := hx.2 c βz hcx (fun m => by
      by_cases hm : m.1 = 0
      · exact Or.inr (by simpa [βz, hm] using hβ_lt_lx)
      · by_cases hm0 : lastExp^[m.1 + 1] x.1 = 0
        · exact Or.inl hm0
        · exact Or.inr (by dsimp only [βz]; rw [if_neg hm]; exact pos_iff_ne_zero.mpr hm0))
    have hlz : β < lastExp z := by
      rcases hzβ ⟨0, by omega⟩ with h0 | hlt
      · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hβ_lt_lx).ne'
      · simpa [βz] using hlt
    obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt hz1
    have hld : β < lastExp d := by rwa [hd, lastExp_add_of_pos c hd_pos] at hlz
    obtain ⟨q, _, hq⟩ := (isMultiple_opow_iff_le_lastExp hd_pos).mpr (Order.add_one_le_of_lt hld)
    have hd_eq : d = p * (ω * q) := by rw [hq, ← omega_opow_mul_nat_mul_omega hn, mul_assoc]
    have hq_lt : ω * q < ω ^ η :=
      (ord_mul_lt_mul_iff_left hp_pos).mp (by rw [← hd_eq]; rw [hd, hxeq] at hz2; exact (add_lt_add_iff_left c).mp hz2)
    have h := hper (ω * q) 0 hq_lt hp_pos
    simp only [add_zero, ← hd_eq, ← hd] at h; exact h.mp hzB
  let βf : Fin (i + 1) → Ordinal.{u} := fun m => if m.1 = 0 then β else 0
  refine Or.inr ⟨c, βf, hcx, fun m => ?_, ?_⟩
  · by_cases hm : m.1 = 0
    · exact Or.inr (by dsimp only [βf]; rw [if_pos hm, hm]; simpa using hβ_lt_lx)
    · by_cases hm0 : lastExp^[m.1 + 1] x.1 = 0
      · exact Or.inl hm0
      · exact Or.inr (by dsimp only [βf]; rw [if_neg hm]; exact pos_iff_ne_zero.mpr hm0)
  · rintro y ⟨hcy, hyx, hyβ⟩
    have hly : β < lastExp y.1 := by
      rcases hyβ ⟨0, by omega⟩ with h0 | hlt
      · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hβ_lt_lx).ne'
      · simpa [βf] using hlt
    have hy_pos_iter : 0 < lastExp^[i + 1] y.1 := by
      rcases hyβ ⟨i, by omega⟩ with h0 | hlt
      · exact absurd (by simpa using h0) hpos.ne'
      · exact lt_of_le_of_lt bot_le hlt
    have hyu : y.1 ∈ derivOrd i Set.univ := by rwa [derivOrd_univ]
    refine ⟨hyu.1, fun b β₀ hb hβ₀ => ?_⟩
    let β₁ : Fin i → Ordinal.{u} := fun m => if m.1 = 0 then max (β₀ m) β else β₀ m
    obtain ⟨w, hw1, hw2, hwβ, _⟩ := hyu.2 (max b c) β₁ (max_lt hb hcy) (fun m => by
      by_cases hm : m.1 = 0
      · rcases hβ₀ m with h0 | hlt
        · rw [hm] at h0; exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hly).ne'
        · exact Or.inr (by dsimp only [β₁]; rw [if_pos hm, hm]; exact max_lt (by simpa [hm] using hlt) hly)
      · dsimp only [β₁]; rw [if_neg hm]; exact hβ₀ m)
    have hlw : β < lastExp w := by
      rcases hwβ ⟨0, by omega⟩ with h0 | hlt
      · exact absurd (by simpa using h0) (lt_of_le_of_lt bot_le hly).ne'
      · exact lt_of_le_of_lt (le_max_right _ _) (by simpa [β₁] using hlt)
    obtain ⟨d, hd_pos, hd⟩ := exists_pos_sub_of_lt ((le_max_right b c).trans_lt hw1)
    have hld : β < lastExp d := by rwa [hd, lastExp_add_of_pos c hd_pos] at hlw
    obtain ⟨q, _, hq⟩ := (isMultiple_opow_iff_le_lastExp hd_pos).mpr (Order.add_one_le_of_lt hld)
    have hd_eq : d = p * (ω * q) := by rw [hq, ← omega_opow_mul_nat_mul_omega hn, mul_assoc]
    have hq_lt : ω * q < ω ^ η :=
      (ord_mul_lt_mul_iff_left hp_pos).mp (by
        rw [← hd_eq]; rw [hd] at hw2
        exact (add_lt_add_iff_left c).mp (lt_of_lt_of_le hw2 (hxeq ▸ hyx)))
    have hwB : w ∈ B := by
      have h := hper (ω * q) 0 hq_lt hp_pos
      simp only [add_zero, ← hd_eq, ← hd] at h; exact h.mpr hcB
    refine ⟨w, (le_max_left b c).trans_lt hw1, hw2, fun m => ?_, hwB⟩
    by_cases hm : m.1 = 0
    · rcases hwβ m with h0 | hlt
      · exact Or.inl h0
      · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) (by simpa [β₁, hm] using hlt))
    · simpa [β₁, hm] using hwβ m

/-- Openness of `d_i(V)` in `ϑ_{i+1}` for `V ∈ VSet n Ω` and `i ≤ n`. -/
lemma isOpen_derivOp_VSet : ∀ {i n : ℕ} (_ : i ≤ n) {Ω : Ordinal.{u}} {V : Set (Ordinal.{u})},
    V ∈ VSet n Ω → (icardTop (i + 1) Ω).IsOpen {x : OrdSeg Ω | x.1 ∈ derivOrd i V}
  | 0, 0, _, _, _, hV => by
    simpa using isOpen_derivOp_0_inter_preimage hV Set.univ
  | 0, _ + 1, _, _, _, ⟨_, hB, A, _, rfl⟩ =>
    isOpen_derivOp_0_inter_preimage hB A
  | i + 1, 0, h, _, _, _ => by omega
  | i + 1, n + 1, h, Ω, _, ⟨B, hB, A, hA, rfl⟩ => by
    have heq : {x : OrdSeg Ω | x.1 ∈ derivOrd (i + 1) (B ∩ lastExp ⁻¹' A)} =
        {x | x.1 ∈ derivOrd (i + 1) B} ∩
        {x | (⟨lastExp x.1, (lastExp_le_self x.1).trans_lt x.2⟩ : OrdSeg Ω).1 ∈ derivOrd i A} := by
      ext x; exact derivOrd_ldist (Nat.succ_pos i) hB A x.2
    rw [heq]
    exact isOpen_inter_icardTop (isOpen_derivOp_H0_of_pos (Nat.succ_pos i) hB)
      (isOpen_preimage_lastExp (isOpen_derivOp_VSet (Nat.le_of_succ_le_succ h) hA))

/-- Openness of `d_i(U)` in `ϑ_{i+1}` for `U ∈ HSub n Ω` and `i ≤ n` (gives GLP Axiom (iv)!). -/
theorem isOpen_derivOp_HSub {i n : ℕ} (hi : i ≤ n) {Ω : Ordinal.{u}} {U : Set (OrdSeg Ω)}
    (hU : U ∈ HSub n Ω) :
    (icardTop (i + 1) Ω).IsOpen (derivOp (icardTop i Ω) U) := by
  obtain ⟨S, ⟨k, F, hF, rfl⟩, rfl⟩ := hU
  have heq : derivOp (icardTop i Ω) {x | x.1 ∈ ⋃ j, F j} =
      ⋃ j : Fin k, {x : OrdSeg Ω | x.1 ∈ derivOrd i (F j)} := by
    ext x
    rw [mem_derivOp_icardTop_iff_derivOrd, derivOrd_iUnion_fin]
    simp
  rw [heq]
  exact isOpen_iUnion_icardTop fun j => isOpen_derivOp_VSet hi (hF j)

/-! ### Part 3a: Soundness of `GLP_n` on `HSub n Ω` and `GLP` on `HAllSub Ω` -/

lemma boxOp_HSub_mem {m n : ℕ} (hm : m ≤ n) (Ω : Ordinal.{u}) {U : Set (OrdSeg Ω)}
    (hU : U ∈ HSub n Ω) : boxOp (icardTop m Ω) U ∈ HSub n Ω :=
  HSub_compl (HSub_mono_le hm (derivOp_HSub_mem hm Ω (HSub_compl hU)))

lemma eval_mem_HSub {n : ℕ} {Ω : Ordinal.{u}} {val : ℕ → Set (OrdSeg Ω)}
    (hval : ∀ k, val k ∈ HSub n Ω) :
    ∀ {φ : ModalForm}, φ.allModLE n → φ.eval (fun m => icardTop m Ω) val ∈ HSub n Ω
  | .var k, _ => hval k
  | .bot, _ => HSub_empty n Ω
  | .imp _ _, ⟨hφ, hψ⟩ => HSub_union (HSub_compl (eval_mem_HSub hval hφ)) (eval_mem_HSub hval hψ)
  | .box _ _, ⟨hm, hφ⟩ => boxOp_HSub_mem hm Ω (eval_mem_HSub hval hφ)

lemma boxOp_loeb_icardTop (m : ℕ) (Ω : Ordinal.{u}) (U : Set (OrdSeg Ω)) :
    boxOp (icardTop m Ω) ((boxOp (icardTop m Ω) U)ᶜ ∪ U) ⊆ boxOp (icardTop m Ω) U := by
  intro x hx
  rw [mem_boxOp_iff] at hx ⊢
  obtain ⟨O, hO, hxO, hsub⟩ := hx
  by_contra hnot
  let O' : Set (OrdSeg Ω) := O ∩ {z | z.1 ≤ x.1}
  have hO' : (icardTop m Ω).IsOpen O' := isOpen_inter_icardTop hO (isOpen_Iic_icardTop m Ω x.1)
  have hxO' : x ∈ O' := ⟨hxO, show x.1 ≤ x.1 from le_rfl⟩
  let S : Set (Ordinal.{u}) := {a | ∃ y : OrdSeg Ω, y.1 = a ∧ y ∈ O' ∧ y ≠ x ∧ y ∉ U}
  have hSne : S.Nonempty := by
    by_contra hemp
    apply hnot
    refine ⟨O', hO', hxO', fun y hyO' hne => ?_⟩
    by_contra hyU
    exact hemp ⟨y.1, y, rfl, hyO', hne, hyU⟩
  let α₀ := sInf S
  obtain ⟨y₀, hy₀_eq, hy₀O', hy₀_ne, hy₀_nU⟩ := csInf_mem hSne
  have hV_open : (icardTop m Ω).IsOpen (O' ∩ {z | z.1 ≤ y₀.1}) :=
    isOpen_inter_icardTop hO' (isOpen_Iic_icardTop m Ω y₀.1)
  have hy₀_box : y₀ ∈ boxOp (icardTop m Ω) U := by
    rw [mem_boxOp_iff]
    refine ⟨O' ∩ {z | z.1 ≤ y₀.1}, hV_open, ⟨hy₀O', show y₀.1 ≤ y₀.1 from le_rfl⟩, fun z ⟨hzO', hzy⟩ hzne => ?_⟩
    by_contra hzU
    have hz_lt : z.1 < α₀ := by
      show z.1 < sInf S; rw [← hy₀_eq]
      exact lt_of_le_of_ne hzy (fun h => hzne (Subtype.ext h))
    have hz_ne_x : z ≠ x := fun hzx =>
      hy₀_ne (Subtype.ext (le_antisymm hy₀O'.2 (hzx ▸ hzy)))
    exact hz_lt.not_ge (csInf_le (OrderBot.bddBelow S) ⟨z, rfl, hzO', hz_ne_x, hzU⟩)
  rcases hsub y₀ hy₀O'.1 hy₀_ne with hnb | hy₀U
  · exact hnb hy₀_box
  · exact hy₀_nU hy₀U

lemma isOpen_subset_boxOp {X : Type*} {τ : TopologicalSpace X} {W : Set X} (hW : τ.IsOpen W) :
    W ⊆ boxOp τ W :=
  fun _ hx => mem_boxOp_iff.mpr ⟨W, hW, hx, fun _ hy _ => hy⟩

lemma boxOp_mono_top {X : Type*} {τ₁ τ₂ : TopologicalSpace X} (h : τ₁ ≤ τ₂) (A : Set X) :
    boxOp τ₂ A ⊆ boxOp τ₁ A :=
  fun _ hx => by
    obtain ⟨U, hU, hxU, hsub⟩ := mem_boxOp_iff.mp hx
    exact mem_boxOp_iff.mpr ⟨U, h U hU, hxU, hsub⟩

lemma boxOp_dist {X : Type*} (τ : TopologicalSpace X) (A B : Set X) :
    boxOp τ (Aᶜ ∪ B) ∩ boxOp τ A ⊆ boxOp τ B := by
  rintro x ⟨h1, h2⟩
  obtain ⟨U, hU, hxU, hsU⟩ := mem_boxOp_iff.mp h1
  obtain ⟨V, hV, hxV, hsV⟩ := mem_boxOp_iff.mp h2
  refine mem_boxOp_iff.mpr ⟨U ∩ V, τ.isOpen_inter U V hU hV, ⟨hxU, hxV⟩, fun y ⟨hyU, hyV⟩ hne => ?_⟩
  rcases hsU y hyU hne with hna | hb
  · exact absurd (hsV y hyV hne) hna
  · exact hb

lemma boxOp_univ {X : Type*} (τ : TopologicalSpace X) : boxOp τ Set.univ = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true, mem_boxOp_iff]
  exact ⟨Set.univ, τ.isOpen_univ, trivial, fun _ _ _ => trivial⟩

lemma eval_neg {X : Type*} (τ : ℕ → TopologicalSpace X) (val : ℕ → Set X) (φ : ModalForm) :
    φ.neg.eval τ val = (φ.eval τ val)ᶜ := by
  simp [ModalForm.neg, ModalForm.eval]

lemma eval_dia {X : Type*} (τ : ℕ → TopologicalSpace X) (val : ℕ → Set X) (m : ℕ) (φ : ModalForm) :
    (φ.dia m).eval τ val = derivOp (τ m) (φ.eval τ val) := by
  simp [ModalForm.dia, eval_neg, ModalForm.eval, boxOp]

theorem GLPProv_sound {n : ℕ} {Ω : Ordinal.{u}} {φ : ModalForm} (h : GLPProv n φ) :
    ValidOnN Ω n φ := by
  intro val hval
  let τ : ℕ → TopologicalSpace (OrdSeg Ω) := fun i => icardTop i Ω
  induction h with
  | axK _ _ _ _ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]; tauto
  | axS _ _ _ _ _ _ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]; tauto
  | axDNE _ _ =>
    ext x; simp only [ModalForm.eval, eval_neg, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]; tauto
  | axDist m φ ψ _ _ _ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    change (x ∉ boxOp (τ m) ((φ.eval τ val)ᶜ ∪ ψ.eval τ val)) ∨ (x ∉ boxOp (τ m) (φ.eval τ val)) ∨
      x ∈ boxOp (τ m) (ψ.eval τ val)
    by_cases h1 : x ∈ boxOp (τ m) ((φ.eval τ val)ᶜ ∪ ψ.eval τ val)
    · by_cases h2 : x ∈ boxOp (τ m) (φ.eval τ val)
      · exact Or.inr (Or.inr (boxOp_dist (τ m) _ _ ⟨h1, h2⟩))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  | axLoeb m φ _ _ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    change (x ∉ boxOp (τ m) ((boxOp (τ m) (φ.eval τ val))ᶜ ∪ φ.eval τ val)) ∨
      x ∈ boxOp (τ m) (φ.eval τ val)
    by_cases h1 : x ∈ boxOp (τ m) ((boxOp (τ m) (φ.eval τ val))ᶜ ∪ φ.eval τ val)
    · exact Or.inr (boxOp_loeb_icardTop m Ω _ h1)
    · exact Or.inl h1
  | axNegInt m k φ hmk hkn hφ =>
    have hmem : φ.eval τ val ∈ HSub n Ω := eval_mem_HSub hval hφ
    have hopen : (τ k).IsOpen (derivOp (τ m) (φ.eval τ val)) :=
      icardTop_mono (Nat.succ_le_of_lt hmk) Ω _ (isOpen_derivOp_HSub (by omega : m ≤ n) hmem)
    ext x; simp only [ModalForm.eval, eval_dia, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    change (x ∉ derivOp (τ m) (φ.eval τ val)) ∨ x ∈ boxOp (τ k) (derivOp (τ m) (φ.eval τ val))
    by_cases h1 : x ∈ derivOp (τ m) (φ.eval τ val)
    · exact Or.inr (isOpen_subset_boxOp hopen h1)
    · exact Or.inl h1
  | axMon m k φ hmk _ _ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    change (x ∉ boxOp (τ m) (φ.eval τ val)) ∨ x ∈ boxOp (τ k) (φ.eval τ val)
    by_cases h1 : x ∈ boxOp (τ m) (φ.eval τ val)
    · exact Or.inr (boxOp_mono_top (icardTop_mono hmk Ω) _ h1)
    · exact Or.inl h1
  | mp _ _ ih1 ih2 =>
    ext x; simp only [Set.mem_univ, iff_true]
    have h1 := Set.ext_iff.mp ih1 x; have h2 := Set.ext_iff.mp ih2 x
    simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff] at h1 h2
    exact h1.resolve_left (not_not.mpr h2)
  | nec m _ _ ih => simp only [ModalForm.eval, ih, boxOp_univ]

def mVars : ModalForm → List ℕ
  | .var k => [k]
  | .bot => []
  | .imp φ ψ => mVars φ ++ mVars ψ
  | .box _ φ => mVars φ

def mMaxMod : ModalForm → ℕ
  | .var _ => 0
  | .bot => 0
  | .imp φ ψ => max (mMaxMod φ) (mMaxMod ψ)
  | .box m φ => max m (mMaxMod φ)

lemma mAllModLE_of_maxMod_le : ∀ {φ : ModalForm} {n : ℕ}, mMaxMod φ ≤ n → φ.allModLE n
  | .var _, _, _ => trivial
  | .bot, _, _ => trivial
  | .imp _ _, _, h => ⟨mAllModLE_of_maxMod_le (le_trans (le_max_left _ _) h),
      mAllModLE_of_maxMod_le (le_trans (le_max_right _ _) h)⟩
  | .box _ _, _, h => ⟨le_trans (le_max_left _ _) h,
      mAllModLE_of_maxMod_le (le_trans (le_max_right _ _) h)⟩

lemma mAllModLE_mono {m n : ℕ} (h : m ≤ n) : ∀ {φ : ModalForm}, φ.allModLE m → φ.allModLE n
  | .var _, _ => trivial
  | .bot, _ => trivial
  | .imp _ _, ⟨h1, h2⟩ => ⟨mAllModLE_mono h h1, mAllModLE_mono h h2⟩
  | .box _ _, ⟨hm, h1⟩ => ⟨hm.trans h, mAllModLE_mono h h1⟩

lemma eval_congr_vars {X : Type*} (τ : ℕ → TopologicalSpace X) {v₁ v₂ : ℕ → Set X} :
    ∀ {φ : ModalForm}, (∀ k ∈ mVars φ, v₁ k = v₂ k) → φ.eval τ v₁ = φ.eval τ v₂
  | .var k, h => h k (by simp [mVars])
  | .bot, _ => rfl
  | .imp φ ψ, h => by
    have e1 := eval_congr_vars τ (φ := φ) (fun k hk => h k (by simp [mVars, hk]))
    have e2 := eval_congr_vars τ (φ := ψ) (fun k hk => h k (by simp [mVars, hk]))
    simp only [ModalForm.eval, e1, e2]
  | .box m φ, h => by
    have e1 := eval_congr_vars τ (φ := φ) (fun k hk => h k (by simp [mVars, hk]))
    simp only [ModalForm.eval, e1]

lemma exists_level_for_vars {Ω : Ordinal.{u}} {val : ℕ → Set (OrdSeg Ω)}
    (hval : ∀ k, val k ∈ HAllSub Ω) :
    ∀ (L : List ℕ), ∃ N : ℕ, ∀ k ∈ L, val k ∈ HSub N Ω
  | [] => ⟨0, fun _ h => nomatch h⟩
  | a :: L => by
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hval a)
    obtain ⟨n₂, hn₂⟩ := exists_level_for_vars hval L
    refine ⟨max n₁ n₂, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact HSub_mono_le (le_max_left n₁ n₂) hn₁
    · exact HSub_mono_le (le_max_right n₁ n₂) (hn₂ k hk')

theorem eval_mem_HAllSub {Ω : Ordinal.{u}} {val : ℕ → Set (OrdSeg Ω)}
    (hval : ∀ k, val k ∈ HAllSub Ω) (φ : ModalForm) :
    ∃ N : ℕ, φ.allModLE N ∧ φ.eval (fun m => icardTop m Ω) val ∈ HSub N Ω := by
  obtain ⟨N₀, hN₀⟩ := exists_level_for_vars hval (mVars φ)
  let N := max N₀ (mMaxMod φ)
  let val' : ℕ → Set (OrdSeg Ω) := fun k => if k ∈ mVars φ then val k else ∅
  have hval' : ∀ k, val' k ∈ HSub N Ω := fun k => by
    by_cases hk : k ∈ mVars φ
    · simp only [val', if_pos hk]; exact HSub_mono_le (le_max_left N₀ (mMaxMod φ)) (hN₀ k hk)
    · simp only [val', if_neg hk]; exact HSub_empty N Ω
  have hmod : φ.allModLE N := mAllModLE_of_maxMod_le (le_max_right N₀ (mMaxMod φ))
  have heq : φ.eval (fun m => icardTop m Ω) val = φ.eval (fun m => icardTop m Ω) val' :=
    eval_congr_vars _ fun k hk => by simp [val', hk]
  exact ⟨N, hmod, heq ▸ eval_mem_HSub hval' hmod⟩

theorem GLPAllProv_sound {Ω : Ordinal.{u}} {φ : ModalForm} (h : GLPAllProv φ) :
    ValidOnAll Ω φ := by
  intro val hval
  let τ : ℕ → TopologicalSpace (OrdSeg Ω) := fun i => icardTop i Ω
  induction h with
  | axK _ _ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]; tauto
  | axS _ _ _ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]; tauto
  | axDNE _ =>
    ext x; simp only [ModalForm.eval, eval_neg, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]; tauto
  | axDist m φ ψ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    change (x ∉ boxOp (τ m) ((φ.eval τ val)ᶜ ∪ ψ.eval τ val)) ∨ (x ∉ boxOp (τ m) (φ.eval τ val)) ∨
      x ∈ boxOp (τ m) (ψ.eval τ val)
    by_cases h1 : x ∈ boxOp (τ m) ((φ.eval τ val)ᶜ ∪ ψ.eval τ val)
    · by_cases h2 : x ∈ boxOp (τ m) (φ.eval τ val)
      · exact Or.inr (Or.inr (boxOp_dist (τ m) _ _ ⟨h1, h2⟩))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  | axLoeb m φ =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    change (x ∉ boxOp (τ m) ((boxOp (τ m) (φ.eval τ val))ᶜ ∪ φ.eval τ val)) ∨
      x ∈ boxOp (τ m) (φ.eval τ val)
    by_cases h1 : x ∈ boxOp (τ m) ((boxOp (τ m) (φ.eval τ val))ᶜ ∪ φ.eval τ val)
    · exact Or.inr (boxOp_loeb_icardTop m Ω _ h1)
    · exact Or.inl h1
  | axNegInt m k φ hmk =>
    obtain ⟨N, _, hmem⟩ := eval_mem_HAllSub hval φ
    let N' := max N m
    have hmem' : φ.eval τ val ∈ HSub N' Ω := HSub_mono_le (le_max_left N m) hmem
    have hopen : (τ k).IsOpen (derivOp (τ m) (φ.eval τ val)) :=
      icardTop_mono (Nat.succ_le_of_lt hmk) Ω _ (isOpen_derivOp_HSub (le_max_right N m) hmem')
    ext x; simp only [ModalForm.eval, eval_dia, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    change (x ∉ derivOp (τ m) (φ.eval τ val)) ∨ x ∈ boxOp (τ k) (derivOp (τ m) (φ.eval τ val))
    by_cases h1 : x ∈ derivOp (τ m) (φ.eval τ val)
    · exact Or.inr (isOpen_subset_boxOp hopen h1)
    · exact Or.inl h1
  | axMon m k φ hmk =>
    ext x; simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    change (x ∉ boxOp (τ m) (φ.eval τ val)) ∨ x ∈ boxOp (τ k) (φ.eval τ val)
    by_cases h1 : x ∈ boxOp (τ m) (φ.eval τ val)
    · exact Or.inr (boxOp_mono_top (icardTop_mono hmk Ω) _ h1)
    · exact Or.inl h1
  | mp _ _ ih1 ih2 =>
    ext x; simp only [Set.mem_univ, iff_true]
    have h1 := Set.ext_iff.mp ih1 x; have h2 := Set.ext_iff.mp ih2 x
    simp only [ModalForm.eval, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff] at h1 h2
    exact h1.resolve_left (not_not.mpr h2)
  | nec m _ ih => simp only [ModalForm.eval, ih, boxOp_univ]

lemma GLPProv_to_GLPAllProv {n : ℕ} {φ : ModalForm} (h : GLPProv n φ) : GLPAllProv φ := by
  induction h with
  | axK _ _ _ _ => exact .axK _ _
  | axS _ _ _ _ _ _ => exact .axS _ _ _
  | axDNE _ _ => exact .axDNE _
  | axDist m _ _ _ _ _ => exact .axDist m _ _
  | axLoeb m _ _ _ => exact .axLoeb m _
  | axNegInt m k _ hmk _ _ => exact .axNegInt m k _ hmk
  | axMon m k _ hmk _ _ => exact .axMon m k _ hmk
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec m _ _ ih => exact .nec m ih

/-! ### Part 3b: Logic `J_n`, Kalmár completeness, and translation `M^+(φ)` -/

def mTop : ModalForm := .neg .bot
def mConj (φ ψ : ModalForm) : ModalForm := .neg (.imp φ (.neg ψ))
def mDisj (φ ψ : ModalForm) : ModalForm := .imp (.neg φ) ψ

def mBigConj : List ModalForm → ModalForm
  | [] => mTop
  | φ :: L => mConj φ (mBigConj L)

lemma mNeg_allModLE {n : ℕ} {φ : ModalForm} (h : φ.allModLE n) : φ.neg.allModLE n :=
  ⟨h, trivial⟩

lemma mConj_allModLE {n : ℕ} {φ ψ : ModalForm} (hφ : φ.allModLE n) (hψ : ψ.allModLE n) :
    (mConj φ ψ).allModLE n :=
  ⟨⟨hφ, ⟨hψ, trivial⟩⟩, trivial⟩

lemma mTop_allModLE (n : ℕ) : mTop.allModLE n := ⟨trivial, trivial⟩

lemma mBigConj_allModLE {n : ℕ} : ∀ {L : List ModalForm},
    (∀ φ ∈ L, φ.allModLE n) → (mBigConj L).allModLE n
  | [], _ => mTop_allModLE n
  | φ :: _, h => mConj_allModLE (h φ (List.mem_cons_self ..))
      (mBigConj_allModLE fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- Hilbert provability in `J_n`. -/
inductive JProv (n : ℕ) : ModalForm → Prop
  | axK (φ ψ : ModalForm) : φ.allModLE n → ψ.allModLE n →
      JProv n (.imp φ (.imp ψ φ))
  | axS (φ ψ χ : ModalForm) : φ.allModLE n → ψ.allModLE n → χ.allModLE n →
      JProv n (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | axDNE (φ : ModalForm) : φ.allModLE n →
      JProv n (.imp (.neg (.neg φ)) φ)
  | axDist (m : ℕ) (φ ψ : ModalForm) : m ≤ n → φ.allModLE n → ψ.allModLE n →
      JProv n (.imp (.box m (.imp φ ψ)) (.imp (.box m φ) (.box m ψ)))
  | axLoeb (m : ℕ) (φ : ModalForm) : m ≤ n → φ.allModLE n →
      JProv n (.imp (.box m (.imp (.box m φ) φ)) (.box m φ))
  | axNegInt (m k : ℕ) (φ : ModalForm) : m < k → k ≤ n → φ.allModLE n →
      JProv n (.imp (.dia m φ) (.box k (.dia m φ)))
  | axJ1 (m k : ℕ) (φ : ModalForm) : m ≤ k → k ≤ n → φ.allModLE n →
      JProv n (.imp (.box m φ) (.box k (.box m φ)))
  | axJ2 (m k : ℕ) (φ : ModalForm) : m ≤ k → k ≤ n → φ.allModLE n →
      JProv n (.imp (.box m φ) (.box m (.box k φ)))
  | mp {φ ψ : ModalForm} : JProv n (.imp φ ψ) → JProv n φ → JProv n ψ
  | nec (m : ℕ) {φ : ModalForm} : m ≤ n → JProv n φ → JProv n (.box m φ)

structure ModalSys (n : ℕ) (P : ModalForm → Prop) : Prop where
  allModLE_of : ∀ {φ}, P φ → φ.allModLE n
  axK : ∀ φ ψ, φ.allModLE n → ψ.allModLE n → P (.imp φ (.imp ψ φ))
  axS : ∀ φ ψ χ, φ.allModLE n → ψ.allModLE n → χ.allModLE n →
    P (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  axDNE : ∀ φ, φ.allModLE n → P (.imp (.neg (.neg φ)) φ)
  axDist : ∀ m φ ψ, m ≤ n → φ.allModLE n → ψ.allModLE n →
    P (.imp (.box m (.imp φ ψ)) (.imp (.box m φ) (.box m ψ)))
  axLoeb : ∀ m φ, m ≤ n → φ.allModLE n →
    P (.imp (.box m (.imp (.box m φ) φ)) (.box m φ))
  mp : ∀ {φ ψ}, P (.imp φ ψ) → P φ → P ψ
  nec : ∀ m {φ}, m ≤ n → P φ → P (.box m φ)

lemma GLPProv_allModLE {n : ℕ} {φ : ModalForm} (h : GLPProv n φ) : φ.allModLE n := by
  induction h with
  | axK _ _ h1 h2 => exact ⟨h1, h2, h1⟩
  | axS _ _ _ h1 h2 h3 => exact ⟨⟨h1, h2, h3⟩, ⟨h1, h2⟩, h1, h3⟩
  | axDNE _ h1 => exact ⟨⟨⟨h1, trivial⟩, trivial⟩, h1⟩
  | axDist _ _ _ hm h1 h2 => exact ⟨⟨hm, h1, h2⟩, ⟨hm, h1⟩, hm, h2⟩
  | axLoeb _ _ hm h1 => exact ⟨⟨hm, ⟨hm, h1⟩, h1⟩, hm, h1⟩
  | axNegInt _ _ _ hmk hkn h1 =>
    exact ⟨⟨⟨by omega, h1, trivial⟩, trivial⟩, hkn, ⟨by omega, h1, trivial⟩, trivial⟩
  | axMon _ _ _ hmk hkn h1 => exact ⟨⟨hmk.trans hkn, h1⟩, hkn, h1⟩
  | mp _ _ ih1 _ => exact ih1.2
  | nec _ hm _ ih => exact ⟨hm, ih⟩

lemma JProv_allModLE {n : ℕ} {φ : ModalForm} (h : JProv n φ) : φ.allModLE n := by
  induction h with
  | axK _ _ h1 h2 => exact ⟨h1, h2, h1⟩
  | axS _ _ _ h1 h2 h3 => exact ⟨⟨h1, h2, h3⟩, ⟨h1, h2⟩, h1, h3⟩
  | axDNE _ h1 => exact ⟨⟨⟨h1, trivial⟩, trivial⟩, h1⟩
  | axDist _ _ _ hm h1 h2 => exact ⟨⟨hm, h1, h2⟩, ⟨hm, h1⟩, hm, h2⟩
  | axLoeb _ _ hm h1 => exact ⟨⟨hm, ⟨hm, h1⟩, h1⟩, hm, h1⟩
  | axNegInt _ _ _ hmk hkn h1 =>
    exact ⟨⟨⟨by omega, h1, trivial⟩, trivial⟩, hkn, ⟨by omega, h1, trivial⟩, trivial⟩
  | axJ1 _ _ _ hmk hkn h1 => exact ⟨⟨hmk.trans hkn, h1⟩, hkn, hmk.trans hkn, h1⟩
  | axJ2 _ _ _ hmk hkn h1 => exact ⟨⟨hmk.trans hkn, h1⟩, hmk.trans hkn, hkn, h1⟩
  | mp _ _ ih1 _ => exact ih1.2
  | nec _ hm _ ih => exact ⟨hm, ih⟩

theorem glpSys (n : ℕ) : ModalSys n (GLPProv n) :=
  ⟨GLPProv_allModLE, .axK, .axS, .axDNE, .axDist, .axLoeb, .mp, .nec⟩

theorem jSys (n : ℕ) : ModalSys n (JProv n) :=
  ⟨JProv_allModLE, .axK, .axS, .axDNE, .axDist, .axLoeb, .mp, .nec⟩

lemma ModalSys.imp_refl {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    (φ : ModalForm) (hφ : φ.allModLE n) : P (.imp φ φ) :=
  S.mp (S.mp (S.axS φ (.imp φ φ) φ hφ ⟨hφ, hφ⟩ hφ)
    (S.axK φ (.imp φ φ) hφ ⟨hφ, hφ⟩))
    (S.axK φ φ hφ hφ)

def evalBool (v : ModalForm → Bool) : ModalForm → Bool
  | .var k => v (.var k)
  | .bot => false
  | .imp φ ψ => (!evalBool v φ) || evalBool v ψ
  | .box m φ => v (.box m φ)

def mAtoms : ModalForm → List ModalForm
  | .var k => [.var k]
  | .bot => []
  | .imp φ ψ => mAtoms φ ++ mAtoms ψ
  | .box m φ => [.box m φ]

lemma mAtoms_allModLE {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) :
    ∀ a ∈ mAtoms φ, a.allModLE n := by
  induction φ with
  | var _ => intro a ha; simp [mAtoms] at ha; subst ha; trivial
  | bot => intro _ ha; simp [mAtoms] at ha
  | imp _ _ ih1 ih2 =>
    intro a ha; simp [mAtoms] at ha
    rcases ha with h1 | h2
    · exact ih1 hφ.1 a h1
    · exact ih2 hφ.2 a h2
  | box _ _ => intro a ha; simp [mAtoms] at ha; subst ha; exact hφ

inductive Deriv (n : ℕ) (P : ModalForm → Prop) : List ModalForm → ModalForm → Prop
  | thm {Γ φ} : (∀ ψ ∈ Γ, ψ.allModLE n) → P φ → Deriv n P Γ φ
  | hyp {Γ φ} : (∀ ψ ∈ Γ, ψ.allModLE n) → φ ∈ Γ → Deriv n P Γ φ
  | mp {Γ φ ψ} : Deriv n P Γ (.imp φ ψ) → Deriv n P Γ φ → Deriv n P Γ ψ

lemma Deriv_allModLE {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {Γ : List ModalForm} {φ : ModalForm} (h : Deriv n P Γ φ) :
    (∀ ψ ∈ Γ, ψ.allModLE n) ∧ φ.allModLE n := by
  induction h with
  | @thm _ hΓ hφ => exact ⟨hΓ, S.allModLE_of hφ⟩
  | @hyp _ hΓ hmem => exact ⟨hΓ, hΓ _ hmem⟩
  | @mp _ _ _ _ ih1 _ => exact ⟨ih1.1, ih1.2.2⟩

lemma Deriv_deduction {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {Γ : List ModalForm} {χ φ : ModalForm} (h : Deriv n P (χ :: Γ) φ) :
    Deriv n P Γ (.imp χ φ) := by
  have aux : ∀ {Δ : List ModalForm} {α : ModalForm}, Deriv n P Δ α →
      Δ = χ :: Γ → Deriv n P Γ (.imp χ α) := by
    intro Δ α hd; induction hd with
    | @thm α' hΔ hα =>
      intro heq; subst heq
      have hΓ' : ∀ ψ ∈ Γ, ψ.allModLE n := fun ψ hψ => hΔ ψ (List.mem_cons_of_mem _ hψ)
      exact .mp (.thm hΓ' (S.axK α' χ (S.allModLE_of hα) (hΔ χ (List.mem_cons_self ..)))) (.thm hΓ' hα)
    | @hyp α' hΔ hmem =>
      intro heq; subst heq
      have hΓ' : ∀ ψ ∈ Γ, ψ.allModLE n := fun ψ hψ => hΔ ψ (List.mem_cons_of_mem _ hψ)
      have hχ := hΔ χ (List.mem_cons_self ..)
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact .thm hΓ' (S.imp_refl α' hχ)
      · exact .mp (.thm hΓ' (S.axK α' χ (hΓ' α' hmem') hχ)) (.hyp hΓ' hmem')
    | @mp α' β' _ _ ih1 ih2 =>
      intro heq
      have r1 := ih1 heq; have r2 := ih2 heq
      have ⟨hΓ', h1⟩ := Deriv_allModLE S r1
      have h2 := (Deriv_allModLE S r2).2
      exact .mp (.mp (.thm hΓ' (S.axS χ α' β' h2.1 h2.2 h1.2.2)) r1) r2
  exact aux h rfl

lemma Deriv_nil_iff {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P) {φ : ModalForm} :
    Deriv n P [] φ ↔ P φ := by
  constructor
  · intro h
    have aux : ∀ {Δ : List ModalForm} {α : ModalForm}, Deriv n P Δ α → Δ = [] → P α := by
      intro Δ α hd; induction hd with
      | @thm _ _ hα => intro _; exact hα
      | @hyp _ _ hm => intro heq; subst heq; cases hm
      | @mp _ _ _ _ ih1 ih2 => intro heq; exact S.mp (ih1 heq) (ih2 heq)
    exact aux h rfl
  · exact .thm (fun _ h => nomatch h)

lemma Deriv_weaken {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {Γ Δ : List ModalForm} {φ : ModalForm} (h : Deriv n P Γ φ)
    (hΔ : ∀ ψ ∈ Δ, ψ.allModLE n) (hsub : ∀ ψ ∈ Γ, ψ ∈ Δ) : Deriv n P Δ φ := by
  induction h with
  | @thm _ _ hφ => exact .thm hΔ hφ
  | @hyp _ _ hmem => exact .hyp hΔ (hsub _ hmem)
  | @mp _ _ _ _ ih1 ih2 => exact .mp ih1 ih2

lemma Deriv_exfalso {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {Γ : List ModalForm} {φ : ModalForm} (hΓ : ∀ ψ ∈ Γ, ψ.allModLE n)
    (hφ : φ.allModLE n) (hbot : Deriv n P Γ .bot) : Deriv n P Γ φ := by
  have hΓ' : ∀ ψ ∈ φ.neg :: Γ, ψ.allModLE n := fun ψ hψ => by
    rcases List.mem_cons.mp hψ with rfl | h
    · exact mNeg_allModLE hφ
    · exact hΓ _ h
  exact .mp (.thm hΓ (S.axDNE φ hφ))
    (Deriv_deduction S (Deriv_weaken S hbot hΓ' fun _ h => List.mem_cons_of_mem _ h))

lemma Deriv_LEM {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {Γ : List ModalForm} {φ χ : ModalForm} (hΓ : ∀ ψ ∈ Γ, ψ.allModLE n)
    (hφ : φ.allModLE n) (hχ : χ.allModLE n)
    (hpos : Deriv n P (φ :: Γ) χ) (hneg : Deriv n P (φ.neg :: Γ) χ) : Deriv n P Γ χ := by
  have hcons : ∀ {a : ModalForm} {Δ : List ModalForm}, a.allModLE n → (∀ ψ ∈ Δ, ψ.allModLE n) →
      ∀ ψ ∈ a :: Δ, ψ.allModLE n := fun ha hΔ ψ hψ => by
    rcases List.mem_cons.mp hψ with rfl | h; exact ha; exact hΔ _ h
  have h1 : Deriv n P (χ.neg :: φ :: Γ) .bot :=
    .mp (.hyp (hcons (mNeg_allModLE hχ) (hcons hφ hΓ)) (List.mem_cons_self ..))
      (Deriv_weaken S hpos (hcons (mNeg_allModLE hχ) (hcons hφ hΓ))
        fun _ h => List.mem_cons_of_mem _ h)
  have h2 : Deriv n P (χ.neg :: Γ) φ.neg :=
    Deriv_deduction S (Deriv_weaken S h1 (hcons hφ (hcons (mNeg_allModLE hχ) hΓ)) fun _ h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h''))
  have h3 : Deriv n P (χ.neg :: Γ) χ :=
    .mp (Deriv_deduction S (Deriv_weaken S hneg
      (hcons (mNeg_allModLE hφ) (hcons (mNeg_allModLE hχ) hΓ))
      fun _ h => by
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))) h2
  have h4 : Deriv n P (χ.neg :: Γ) .bot :=
    .mp (.hyp (hcons (mNeg_allModLE hχ) hΓ) (List.mem_cons_self ..)) h3
  exact .mp (.thm hΓ (S.axDNE χ hχ)) (Deriv_deduction S h4)

lemma Deriv_kalmar_step {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {Γ : List ModalForm} (v : ModalForm → Bool) (hΓ : ∀ ψ ∈ Γ, ψ.allModLE n) :
    ∀ φ : ModalForm, φ.allModLE n →
      (∀ a ∈ mAtoms φ, (if v a then a else a.neg) ∈ Γ) →
      Deriv n P Γ (if evalBool v φ then φ else φ.neg)
  | .var k, _, hctx => by
    have := hctx (.var k) (by simp [mAtoms])
    by_cases h : v (.var k) = true <;> simpa [evalBool, h] using Deriv.hyp hΓ this
  | .bot, _, _ => by
    simpa [evalBool, ModalForm.neg] using Deriv_deduction S (.hyp (fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | h; trivial; exact hΓ _ h) (List.mem_cons_self ..))
  | .box m φ, _, hctx => by
    have := hctx (.box m φ) (by simp [mAtoms])
    by_cases hv : v (.box m φ) = true <;> simpa [evalBool, hv] using Deriv.hyp hΓ this
  | .imp φ ψ, ⟨hφ, hψ⟩, hctx => by
    have ih1 := Deriv_kalmar_step S v hΓ φ hφ (fun a ha => hctx a (by simp [mAtoms, ha]))
    have ih2 := Deriv_kalmar_step S v hΓ ψ hψ (fun a ha => hctx a (by simp [mAtoms, ha]))
    have hcons : ∀ {a : ModalForm}, a.allModLE n → ∀ χ ∈ a :: Γ, χ.allModLE n := fun ha χ hχ => by
      rcases List.mem_cons.mp hχ with rfl | h; exact ha; exact hΓ _ h
    cases h1 : evalBool v φ <;> cases h2 : evalBool v ψ <;> simp only [evalBool, h1, h2] at ih1 ih2 ⊢
    · exact Deriv_deduction S (Deriv_exfalso S (hcons hφ) hψ
        (.mp (Deriv_weaken S ih1 (hcons hφ) fun _ h => List.mem_cons_of_mem _ h)
          (.hyp (hcons hφ) (List.mem_cons_self ..))))
    · exact Deriv_deduction S (Deriv_weaken S ih2 (hcons hφ) fun _ h => List.mem_cons_of_mem _ h)
    · exact Deriv_deduction S
        (.mp (Deriv_weaken S ih2 (hcons ⟨hφ, hψ⟩) fun _ h => List.mem_cons_of_mem _ h)
          (.mp (.hyp (hcons ⟨hφ, hψ⟩) (List.mem_cons_self ..))
            (Deriv_weaken S ih1 (hcons ⟨hφ, hψ⟩) fun _ h => List.mem_cons_of_mem _ h)))
    · exact Deriv_deduction S (Deriv_weaken S ih2 (hcons hφ) fun _ h => List.mem_cons_of_mem _ h)

lemma ModalSys.kalmar {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {φ : ModalForm} (hφ : φ.allModLE n)
    (htaut : ∀ v : ModalForm → Bool, evalBool v φ = true) : P φ := by
  have aux : ∀ (L Γ : List ModalForm) (v : ModalForm → Bool),
      (∀ a ∈ L, a.allModLE n) →
      (∀ ψ ∈ Γ, ψ.allModLE n) →
      (∀ a ∈ mAtoms φ, a ∈ L ∨ (if v a then a else a.neg) ∈ Γ) →
      Deriv n P Γ φ := by
    intro L
    induction L with
    | nil =>
      intro Γ v _ hΓ hcov
      have h := Deriv_kalmar_step S v hΓ φ hφ fun a ha => (hcov a ha).resolve_left (by simp)
      rwa [htaut v] at h
    | cons a L ih =>
      intro Γ v hL hΓ hcov
      have ha : a.allModLE n := hL a (List.mem_cons_self ..)
      have hL' : ∀ b ∈ L, b.allModLE n := fun b hb => hL b (List.mem_cons_of_mem _ hb)
      have hΓp : ∀ ψ ∈ a :: Γ, ψ.allModLE n := fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h; exact ha; exact hΓ _ h
      have hΓn : ∀ ψ ∈ a.neg :: Γ, ψ.allModLE n := fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h; exact mNeg_allModLE ha; exact hΓ _ h
      have hpos : Deriv n P (a :: Γ) φ :=
        ih (a :: Γ) (fun x => if x = a then true else v x) hL' hΓp fun b hb => by
          by_cases hba : b = a
          · subst hba; exact Or.inr (by simp)
          · rcases hcov b hb with hm | hm
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact absurd rfl hba
              · exact Or.inl hm'
            · exact Or.inr (by simp [hba, List.mem_cons_of_mem _ hm])
      have hneg : Deriv n P (a.neg :: Γ) φ :=
        ih (a.neg :: Γ) (fun x => if x = a then false else v x) hL' hΓn fun b hb => by
          by_cases hba : b = a
          · subst hba; exact Or.inr (by simp)
          · rcases hcov b hb with hm | hm
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact absurd rfl hba
              · exact Or.inl hm'
            · exact Or.inr (by simp [hba, List.mem_cons_of_mem _ hm])
      exact Deriv_LEM S hΓ ha hφ hpos hneg
  exact (Deriv_nil_iff S).mp (aux (mAtoms φ) [] (fun _ => true)
    (mAtoms_allModLE hφ) (fun _ h => nomatch h) (fun a ha => Or.inl ha))

lemma ModalSys.imp_trans {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {φ ψ χ : ModalForm} (h1 : P (.imp φ ψ)) (h2 : P (.imp ψ χ)) : P (.imp φ χ) := by
  have hφ := (S.allModLE_of h1).1; have hψ := (S.allModLE_of h1).2; have hχ := (S.allModLE_of h2).2
  exact S.mp (S.mp (S.kalmar (φ := .imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) ⟨⟨hφ, hψ⟩, ⟨hψ, hχ⟩, hφ, hχ⟩ fun v => by
    simp only [evalBool]; cases evalBool v φ <;> cases evalBool v ψ <;> cases evalBool v χ <;> simp) h1) h2

lemma ModalSys.conj_intro {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {φ ψ : ModalForm} (h1 : P φ) (h2 : P ψ) : P (mConj φ ψ) := by
  have hφ := S.allModLE_of h1; have hψ := S.allModLE_of h2
  exact S.mp (S.mp (S.kalmar ⟨hφ, hψ, mConj_allModLE hφ hψ⟩ fun v => by
    simp only [mConj, ModalForm.neg, evalBool]; cases evalBool v φ <;> cases evalBool v ψ <;> simp) h1) h2

lemma ModalSys.conj_elim_l {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {φ ψ : ModalForm} (hφ : φ.allModLE n) (hψ : ψ.allModLE n) : P (.imp (mConj φ ψ) φ) :=
  S.kalmar ⟨mConj_allModLE hφ hψ, hφ⟩ fun v => by
    simp only [mConj, ModalForm.neg, evalBool]; cases evalBool v φ <;> cases evalBool v ψ <;> simp

lemma ModalSys.conj_elim_r {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {φ ψ : ModalForm} (hφ : φ.allModLE n) (hψ : ψ.allModLE n) : P (.imp (mConj φ ψ) ψ) :=
  S.kalmar ⟨mConj_allModLE hφ hψ, hψ⟩ fun v => by
    simp only [mConj, ModalForm.neg, evalBool]; cases evalBool v φ <;> cases evalBool v ψ <;> simp

lemma ModalSys.bigConj_intro {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P) :
    ∀ {L : List ModalForm}, (∀ φ ∈ L, P φ) → P (mBigConj L)
  | [], _ => S.kalmar (mTop_allModLE n) fun _ => by simp [mBigConj, mTop, ModalForm.neg, evalBool]
  | φ :: _, h => S.conj_intro (h φ (List.mem_cons_self ..))
      (S.bigConj_intro fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

lemma ModalSys.bigConj_mem {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P) :
    ∀ {L : List ModalForm} {φ : ModalForm},
      (∀ ψ ∈ L, ψ.allModLE n) → φ ∈ L → P (.imp (mBigConj L) φ)
  | [], _, _, hm => nomatch hm
  | ψ :: L, φ, hL, hm => by
    have hψ := hL ψ (List.mem_cons_self ..)
    have hL' : ∀ χ ∈ L, χ.allModLE n := fun χ hχ => hL χ (List.mem_cons_of_mem _ hχ)
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact S.conj_elim_l hψ (mBigConj_allModLE hL')
    · exact S.imp_trans (S.conj_elim_r hψ (mBigConj_allModLE hL')) (S.bigConj_mem hL' hm')

lemma ModalSys.box_mono {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {m : ℕ} {φ ψ : ModalForm} (hm : m ≤ n) (h : P (.imp φ ψ)) :
    P (.imp (.box m φ) (.box m ψ)) :=
  S.mp (S.axDist m φ ψ hm (S.allModLE_of h).1 (S.allModLE_of h).2) (S.nec m hm h)

lemma ModalSys.box_4 {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {m : ℕ} {φ : ModalForm} (hm : m ≤ n) (hφ : φ.allModLE n) :
    P (.imp (.box m φ) (.box m (.box m φ))) := by
  let ψ : ModalForm := mConj φ (.box m φ)
  have hψ : ψ.allModLE n := mConj_allModLE hφ ⟨hm, hφ⟩
  have h_bψ_bφ : P (.imp (.box m ψ) (.box m φ)) := S.box_mono hm (S.conj_elim_l hφ ⟨hm, hφ⟩)
  have h3 : P (.imp (.box m ψ) (.box m (.box m φ))) := S.box_mono hm (S.conj_elim_r hφ ⟨hm, hφ⟩)
  have h4 : P (.imp (.box m (.imp (.box m ψ) ψ)) (.box m ψ)) := S.axLoeb m ψ hm hψ
  have ha1 : P (.imp (.box m φ) (.box m (.imp (.box m ψ) φ))) :=
    S.box_mono hm (S.axK φ (.box m ψ) hφ ⟨hm, hψ⟩)
  have ha2 : P (.imp (.box m φ) (.box m (.imp (.box m ψ) (.box m φ)))) :=
    S.mp (S.axK (.box m (.imp (.box m ψ) (.box m φ))) (.box m φ)
      ⟨hm, ⟨hm, hψ⟩, hm, hφ⟩ ⟨hm, hφ⟩) (S.nec m hm h_bψ_bφ)
  have ha3 : P (.imp (.imp (.box m ψ) φ) (.imp (.imp (.box m ψ) (.box m φ)) (.imp (.box m ψ) ψ))) :=
    S.kalmar ⟨⟨⟨hm, hψ⟩, hφ⟩, ⟨⟨hm, hψ⟩, hm, hφ⟩, ⟨hm, hψ⟩, hψ⟩ fun v => by
      simp only [ψ, mConj, ModalForm.neg, evalBool]
      cases v (.box m ψ) <;> cases evalBool v φ <;> cases v (.box m φ) <;> simp
  have ha4 : P (.imp (.box m (.imp (.box m ψ) φ))
      (.imp (.box m (.imp (.box m ψ) (.box m φ))) (.box m (.imp (.box m ψ) ψ)))) :=
    S.imp_trans (S.box_mono hm ha3) (S.axDist m _ _ hm ⟨⟨hm, hψ⟩, hm, hφ⟩ ⟨⟨hm, hψ⟩, hψ⟩)
  have hcomb : P (.imp (.imp (.box m φ) (.box m (.imp (.box m ψ) φ)))
      (.imp (.imp (.box m φ) (.box m (.imp (.box m ψ) (.box m φ))))
      (.imp (.imp (.box m (.imp (.box m ψ) φ))
            (.imp (.box m (.imp (.box m ψ) (.box m φ))) (.box m (.imp (.box m ψ) ψ))))
            (.imp (.box m φ) (.box m (.imp (.box m ψ) ψ)))))) :=
    S.kalmar
      ⟨⟨⟨hm, hφ⟩, hm, ⟨hm, hψ⟩, hφ⟩,
       ⟨⟨hm, hφ⟩, hm, ⟨hm, hψ⟩, hm, hφ⟩,
       ⟨⟨hm, ⟨hm, hψ⟩, hφ⟩, ⟨hm, ⟨hm, hψ⟩, hm, hφ⟩, hm, ⟨hm, hψ⟩, hψ⟩,
       ⟨hm, hφ⟩, hm, ⟨hm, hψ⟩, hψ⟩ fun v => by
      simp only [evalBool]
      cases v (.box m φ) <;> cases v (.box m (.imp (.box m ψ) φ)) <;>
        cases v (.box m (.imp (.box m ψ) (.box m φ))) <;> cases v (.box m (.imp (.box m ψ) ψ)) <;> simp
  exact S.imp_trans (S.mp (S.mp (S.mp hcomb ha1) ha2) ha4) (S.imp_trans h4 h3)

/-- Translation `M(φ)` and `M^+(φ)` from `GLP_n` to `J_n` (`periodic1.tex:741-747`). -/
def mBoxSubs : ModalForm → List (ℕ × ModalForm)
  | .var _ => []
  | .bot => []
  | .imp φ ψ => mBoxSubs φ ++ mBoxSubs ψ
  | .box m φ => (m, φ) :: mBoxSubs φ

lemma mBoxSubs_allModLE {n : ℕ} : ∀ {φ : ModalForm}, φ.allModLE n →
    ∀ p ∈ mBoxSubs φ, p.1 ≤ n ∧ p.2.allModLE n
  | .var _, _, _, hm => nomatch hm
  | .bot, _, _, hm => nomatch hm
  | .imp _ _, ⟨h1, h2⟩, p, hm => by
    simp only [mBoxSubs, List.mem_append] at hm
    rcases hm with hm1 | hm2
    · exact mBoxSubs_allModLE h1 p hm1
    · exact mBoxSubs_allModLE h2 p hm2
  | .box m φ, ⟨hm, hφ⟩, p, hmem => by
    simp only [mBoxSubs, List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact ⟨hm, hφ⟩
    · exact mBoxSubs_allModLE hφ p hmem'

def MList (n : ℕ) (φ : ModalForm) : List ModalForm :=
  (mBoxSubs φ).flatMap fun p =>
    (List.range (n + 1)).filterMap fun k =>
      if p.1 < k then some (.imp (.box p.1 p.2) (.box k p.2)) else none

def MForm (n : ℕ) (φ : ModalForm) : ModalForm := mBigConj (MList n φ)

def MPlusForm (n : ℕ) (φ : ModalForm) : ModalForm :=
  mConj (MForm n φ) (mBigConj ((List.range (n + 1)).map fun m => .box m (MForm n φ)))

lemma MList_allModLE {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) :
    ∀ χ ∈ MList n φ, χ.allModLE n := by
  intro χ hχ
  simp only [MList, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hχ
  obtain ⟨⟨m, ψ⟩, hp, k, hk, hif⟩ := hχ
  split_ifs at hif with hmk
  cases hif
  obtain ⟨_, hψ⟩ := mBoxSubs_allModLE hφ (m, ψ) hp
  exact ⟨⟨by omega, hψ⟩, by omega, hψ⟩

lemma MForm_allModLE {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) : (MForm n φ).allModLE n :=
  mBigConj_allModLE (MList_allModLE hφ)

lemma MPlusForm_allModLE {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) : (MPlusForm n φ).allModLE n :=
  mConj_allModLE (MForm_allModLE hφ)
    (mBigConj_allModLE fun χ hχ => by
      simp only [List.mem_map, List.mem_range] at hχ
      obtain ⟨m, hm, rfl⟩ := hχ
      exact ⟨by omega, MForm_allModLE hφ⟩)

lemma GLPProv_MForm {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) : GLPProv n (MForm n φ) :=
  (glpSys n).bigConj_intro fun χ hχ => by
    simp only [MList, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hχ
    obtain ⟨⟨m, ψ⟩, hp, k, hk, hif⟩ := hχ
    split_ifs at hif with hmk
    cases hif
    obtain ⟨_, hψ⟩ := mBoxSubs_allModLE hφ (m, ψ) hp
    exact .axMon m k ψ hmk.le (by omega) hψ

lemma GLPProv_MPlusForm {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) : GLPProv n (MPlusForm n φ) :=
  (glpSys n).conj_intro (GLPProv_MForm hφ)
    ((glpSys n).bigConj_intro fun χ hχ => by
      simp only [List.mem_map, List.mem_range] at hχ
      obtain ⟨m, hm, rfl⟩ := hχ
      exact .nec m (by omega) (GLPProv_MForm hφ))

theorem JProv_to_GLPProv {n : ℕ} {φ : ModalForm} (h : JProv n φ) : GLPProv n φ := by
  induction h with
  | axK φ ψ h1 h2 => exact .axK φ ψ h1 h2
  | axS φ ψ χ h1 h2 h3 => exact .axS φ ψ χ h1 h2 h3
  | axDNE φ h1 => exact .axDNE φ h1
  | axDist m φ ψ hm h1 h2 => exact .axDist m φ ψ hm h1 h2
  | axLoeb m φ hm h1 => exact .axLoeb m φ hm h1
  | axNegInt m k φ hmk hkn h1 => exact .axNegInt m k φ hmk hkn h1
  | axJ1 m k φ hmk hkn h1 =>
    exact (glpSys n).imp_trans ((glpSys n).box_4 (hmk.trans hkn) h1)
      (.axMon m k (.box m φ) hmk hkn ⟨hmk.trans hkn, h1⟩)
  | axJ2 m k φ hmk hkn h1 =>
    exact (glpSys n).imp_trans ((glpSys n).box_4 (hmk.trans hkn) h1)
      ((glpSys n).box_mono (hmk.trans hkn) (.axMon m k φ hmk hkn h1))
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec m hm _ ih => exact .nec m hm ih

theorem GLPProv_of_JProv_MPlus {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n)
    (h : JProv n (.imp (MPlusForm n φ) φ)) : GLPProv n φ :=
  .mp (JProv_to_GLPProv h) (GLPProv_MPlusForm hφ)

/-! ### Part 4a: Inductive `J_n`-trees, relations, hereditary `k`-roots, and `σ_k`-topologies -/

inductive JTree : ℕ → Type
  | node0 (c : ℕ) (kids : Fin c → JTree 0) : JTree 0
  | node {n : ℕ} (top : JTree n) (c : ℕ) (kids : Fin c → JTree (n + 1)) : JTree (n + 1)

abbrev JTree.Node : {n : ℕ} → JTree n → Type
  | 0, .node0 c kids => Option (Σ i : Fin c, (kids i).Node)
  | _ + 1, .node top c kids => top.Node ⊕ (Σ i : Fin c, (kids i).Node)

abbrev JTree.root : {n : ℕ} → (t : JTree n) → t.Node
  | 0, .node0 _ _ => none
  | _ + 1, .node top _ _ => Sum.inl top.root

def JTree.rel : {n : ℕ} → (t : JTree n) → Fin (n + 1) → t.Node → t.Node → Prop
  | 0, .node0 _ kids, _, x, y =>
    match x, y with
    | none, some _ => True
    | some ⟨i, a⟩, some ⟨j, b⟩ => ∃ h : i = j, (kids i).rel 0 a (h ▸ b)
    | _, _ => False
  | _ + 1, .node top _ kids, k, x, y =>
    k.cases
      (match x, y with
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr ⟨i, a⟩, Sum.inr ⟨j, b⟩ => ∃ h : i = j, (kids i).rel 0 a (h ▸ b)
        | _, _ => False)
      (fun j => match x, y with
        | Sum.inl a, Sum.inl b => top.rel j a b
        | Sum.inr ⟨i, a⟩, Sum.inr ⟨j', b⟩ => ∃ h : i = j', (kids i).rel j.succ a (h ▸ b)
        | _, _ => False)

def JTree.relStar {n : ℕ} (t : JTree n) (k : ℕ) (x y : t.Node) : Prop :=
  ∃ j : Fin (n + 1), k ≤ j.1 ∧ t.rel j x y

def JTree.isHRoot {n : ℕ} (t : JTree n) (k : ℕ) (w : t.Node) : Prop :=
  ∀ u : t.Node, ¬ t.relStar k u w

lemma JTree.rel_succ_inl {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    (j : Fin (n + 1)) (a b : top.Node) :
    (JTree.node top c kids).rel j.succ (Sum.inl a) (Sum.inl b) ↔ top.rel j a b := Iff.rfl

lemma JTree.rel_zero_inl_inr {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    (a : top.Node) (p : Σ i : Fin c, (kids i).Node) :
    (JTree.node top c kids).rel 0 (Sum.inl a) (Sum.inr p) := trivial

lemma JTree.rel_zero_inl_inl {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    (a b : top.Node) :
    ¬ (JTree.node top c kids).rel 0 (Sum.inl a) (Sum.inl b) := id

lemma JTree.rel_zero_inr_inl {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    (p : Σ i : Fin c, (kids i).Node) (b : top.Node) :
    ¬ (JTree.node top c kids).rel 0 (Sum.inr p) (Sum.inl b) := id

lemma JTree.rel_succ_inl_inr {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    (j : Fin (n + 1)) (a : top.Node) (p : Σ i : Fin c, (kids i).Node) :
    ¬ (JTree.node top c kids).rel j.succ (Sum.inl a) (Sum.inr p) := id

lemma JTree.rel_succ_inr_inl {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    (j : Fin (n + 1)) (p : Σ i : Fin c, (kids i).Node) (b : top.Node) :
    ¬ (JTree.node top c kids).rel j.succ (Sum.inr p) (Sum.inl b) := id

lemma JTree.rel_inr_inr {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    (k : Fin (n + 2)) (i j : Fin c) (a : (kids i).Node) (b : (kids j).Node) :
    (JTree.node top c kids).rel k (Sum.inr ⟨i, a⟩) (Sum.inr ⟨j, b⟩) ↔
      ∃ h : i = j, (kids i).rel k a (h ▸ b) := by
  cases k using Fin.cases <;> exact Iff.rfl

lemma JTree.rel0_none_some {c : ℕ} (kids : Fin c → JTree 0) (p : Σ i : Fin c, (kids i).Node) :
    (JTree.node0 c kids).rel 0 none (some p) := trivial

lemma JTree.rel0_some_some {c : ℕ} (kids : Fin c → JTree 0)
    (i j : Fin c) (a : (kids i).Node) (b : (kids j).Node) :
    (JTree.node0 c kids).rel 0 (some ⟨i, a⟩) (some ⟨j, b⟩) ↔
      ∃ h : i = j, (kids i).rel 0 a (h ▸ b) := Iff.rfl

lemma JTree.root_not_rel : ∀ {n : ℕ} (t : JTree n) (j : Fin (n + 1)) (u : t.Node),
    ¬ t.rel j u t.root
  | 0, .node0 _ _, _, u, h => by cases u <;> exact h
  | _ + 1, .node top c kids, j, u, h => by
    cases j using Fin.cases with
    | zero => cases u with
      | inl a => exact JTree.rel_zero_inl_inl top kids a top.root h
      | inr p => exact JTree.rel_zero_inr_inl top kids p top.root h
    | succ j' => cases u with
      | inl a => exact top.root_not_rel j' a ((JTree.rel_succ_inl top kids j' a top.root).mp h)
      | inr p => exact JTree.rel_succ_inr_inl top kids j' p top.root h

lemma JTree.root_isHRoot {n : ℕ} (t : JTree n) (k : ℕ) : t.isHRoot k t.root :=
  fun u ⟨j, _, hj⟩ => t.root_not_rel j u hj

lemma JTree.root_reach : ∀ {n : ℕ} (t : JTree n) (u : t.Node),
    u = t.root ∨ t.relStar 0 t.root u
  | 0, .node0 _ kids, u => by
    cases u with
    | none => exact Or.inl rfl
    | some p => exact Or.inr ⟨0, Nat.zero_le _, JTree.rel0_none_some kids p⟩
  | _ + 1, .node top c kids, u => by
    cases u with
    | inl a =>
      rcases top.root_reach a with rfl | ⟨j, _, hj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j.succ, Nat.zero_le _, (JTree.rel_succ_inl top kids j top.root a).mpr hj⟩
    | inr p =>
      exact Or.inr ⟨0, Nat.zero_le _, JTree.rel_zero_inl_inr top kids top.root p⟩

lemma JTree.rel_irrefl : ∀ {n : ℕ} (t : JTree n) (j : Fin (n + 1)) (x : t.Node),
    ¬ t.rel j x x
  | 0, .node0 _ kids, _, x, h => by
    cases x with
    | none => exact h
    | some p => rcases p with ⟨i, a⟩; obtain ⟨_, hr⟩ := h; exact (kids i).rel_irrefl 0 a hr
  | _ + 1, .node top c kids, j, x, h => by
    cases j using Fin.cases with
    | zero => cases x with
      | inl a => exact JTree.rel_zero_inl_inl top kids a a h
      | inr p => rcases p with ⟨i, a⟩; obtain ⟨_, hr⟩ := (JTree.rel_inr_inr top kids 0 i i a a).mp h; exact (kids i).rel_irrefl 0 a hr
    | succ j' => cases x with
      | inl a => exact top.rel_irrefl j' a ((JTree.rel_succ_inl top kids j' a a).mp h)
      | inr p => rcases p with ⟨i, a⟩; obtain ⟨_, hr⟩ := (JTree.rel_inr_inr top kids j'.succ i i a a).mp h; exact (kids i).rel_irrefl j'.succ a hr

lemma JTree.rel_polytrans : ∀ {n : ℕ} (t : JTree n) (j m : Fin (n + 1)) (x y z : t.Node),
    t.rel j x y → t.rel m y z → t.rel ⟨min j.1 m.1, by omega⟩ x z
  | 0, .node0 c kids, j, m, x, y, z, h1, h2 => by
    have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
    have hm0 : m = 0 := Fin.ext (Nat.lt_one_iff.mp m.2)
    subst hj0; subst hm0
    have hmin : (⟨min (0 : Fin 1).1 (0 : Fin 1).1, by omega⟩ : Fin 1) = 0 := Fin.ext rfl
    rw [hmin]
    cases x with
    | none => cases y with
      | none => exact False.elim h1
      | some _ => cases z with | none => exact False.elim h2 | some _ => trivial
    | some p =>
      rcases p with ⟨i, a⟩
      cases y with
      | none => exact False.elim h1
      | some q =>
        rcases q with ⟨l, b⟩
        cases z with
        | none => exact False.elim h2
        | some r =>
          rcases r with ⟨s, d⟩
          obtain ⟨h1i, h1r⟩ := (JTree.rel0_some_some kids i l a b).mp h1
          obtain ⟨h2i, h2r⟩ := (JTree.rel0_some_some kids l s b d).mp h2
          subst h1i; subst h2i
          exact (JTree.rel0_some_some kids i i a d).mpr ⟨rfl, (kids i).rel_polytrans 0 0 a b d h1r h2r⟩
  | n' + 1, .node top c kids, j, m, x, y, z, h1, h2 => by
    cases j using Fin.cases with
    | zero =>
      cases m using Fin.cases with
      | zero =>
        have hmin : (⟨min (0 : Fin (n' + 2)).1 (0 : Fin (n' + 2)).1, by omega⟩ : Fin (n' + 2)) = 0 := Fin.ext rfl
        change (JTree.node top c kids).rel ⟨min (0 : Fin (n' + 2)).1 (0 : Fin (n' + 2)).1, _⟩ x z; rw [hmin]
        cases x with
        | inl a => cases y with
          | inl b => exact False.elim (JTree.rel_zero_inl_inl top kids a b h1)
          | inr q => cases z with
            | inl d => exact False.elim (JTree.rel_zero_inr_inl top kids q d h2)
            | inr r => exact JTree.rel_zero_inl_inr top kids a r
        | inr p =>
          rcases p with ⟨i, a⟩
          cases y with
          | inl b => exact False.elim (JTree.rel_zero_inr_inl top kids ⟨i, a⟩ b h1)
          | inr q =>
            rcases q with ⟨l, b⟩
            cases z with
            | inl d => exact False.elim (JTree.rel_zero_inr_inl top kids ⟨l, b⟩ d h2)
            | inr r =>
              rcases r with ⟨s, d⟩
              obtain ⟨h1i, h1r⟩ := (JTree.rel_inr_inr top kids 0 i l a b).mp h1
              obtain ⟨h2i, h2r⟩ := (JTree.rel_inr_inr top kids 0 l s b d).mp h2
              subst h1i; subst h2i
              exact (JTree.rel_inr_inr top kids 0 i i a d).mpr ⟨rfl, (kids i).rel_polytrans 0 0 a b d h1r h2r⟩
      | succ m' =>
        have hmin : (⟨min (0 : Fin (n' + 2)).1 m'.succ.1, by omega⟩ : Fin (n' + 2)) = 0 := Fin.ext (by simp)
        change (JTree.node top c kids).rel ⟨min (0 : Fin (n' + 2)).1 m'.succ.1, _⟩ x z; rw [hmin]
        cases x with
        | inl a => cases y with
          | inl b => exact False.elim (JTree.rel_zero_inl_inl top kids a b h1)
          | inr q => cases z with
            | inl d => exact False.elim (JTree.rel_succ_inr_inl top kids m' q d h2)
            | inr r => exact JTree.rel_zero_inl_inr top kids a r
        | inr p =>
          rcases p with ⟨i, a⟩
          cases y with
          | inl b => exact False.elim (JTree.rel_zero_inr_inl top kids ⟨i, a⟩ b h1)
          | inr q =>
            rcases q with ⟨l, b⟩
            cases z with
            | inl d => exact False.elim (JTree.rel_succ_inr_inl top kids m' ⟨l, b⟩ d h2)
            | inr r =>
              rcases r with ⟨s, d⟩
              obtain ⟨h1i, h1r⟩ := (JTree.rel_inr_inr top kids 0 i l a b).mp h1
              obtain ⟨h2i, h2r⟩ := (JTree.rel_inr_inr top kids m'.succ l s b d).mp h2
              subst h1i; subst h2i
              have hpt := (kids i).rel_polytrans 0 m'.succ a b d h1r h2r
              exact (JTree.rel_inr_inr top kids 0 i i a d).mpr ⟨rfl, by simpa using hpt⟩
    | succ j' =>
      cases m using Fin.cases with
      | zero =>
        have hmin : (⟨min j'.succ.1 (0 : Fin (n' + 2)).1, by omega⟩ : Fin (n' + 2)) = 0 := Fin.ext (by simp)
        change (JTree.node top c kids).rel ⟨min j'.succ.1 (0 : Fin (n' + 2)).1, _⟩ x z; rw [hmin]
        cases x with
        | inl a => cases y with
          | inr q => exact False.elim (JTree.rel_succ_inl_inr top kids j' a q h1)
          | inl b => cases z with
            | inl d => exact False.elim (JTree.rel_zero_inl_inl top kids b d h2)
            | inr r => exact JTree.rel_zero_inl_inr top kids a r
        | inr p =>
          rcases p with ⟨i, a⟩
          cases y with
          | inl b => exact False.elim (JTree.rel_succ_inr_inl top kids j' ⟨i, a⟩ b h1)
          | inr q =>
            rcases q with ⟨l, b⟩
            cases z with
            | inl d => exact False.elim (JTree.rel_zero_inr_inl top kids ⟨l, b⟩ d h2)
            | inr r =>
              rcases r with ⟨s, d⟩
              obtain ⟨h1i, h1r⟩ := (JTree.rel_inr_inr top kids j'.succ i l a b).mp h1
              obtain ⟨h2i, h2r⟩ := (JTree.rel_inr_inr top kids 0 l s b d).mp h2
              subst h1i; subst h2i
              have hpt := (kids i).rel_polytrans j'.succ 0 a b d h1r h2r
              exact (JTree.rel_inr_inr top kids 0 i i a d).mpr ⟨rfl, by simpa using hpt⟩
      | succ m' =>
        have hmin : (⟨min j'.succ.1 m'.succ.1, by omega⟩ : Fin (n' + 2)) =
            (⟨min j'.1 m'.1, by omega⟩ : Fin (n' + 1)).succ := Fin.ext (Nat.succ_min_succ j'.1 m'.1)
        change (JTree.node top c kids).rel ⟨min j'.succ.1 m'.succ.1, _⟩ x z; rw [hmin]
        cases x with
        | inl a => cases y with
          | inr q => exact False.elim (JTree.rel_succ_inl_inr top kids j' a q h1)
          | inl b => cases z with
            | inr r => exact False.elim (JTree.rel_succ_inl_inr top kids m' b r h2)
            | inl d =>
              exact (JTree.rel_succ_inl top kids ⟨min j'.1 m'.1, by omega⟩ a d).mpr
                (top.rel_polytrans j' m' a b d
                  ((JTree.rel_succ_inl top kids j' a b).mp h1)
                  ((JTree.rel_succ_inl top kids m' b d).mp h2))
        | inr p =>
          rcases p with ⟨i, a⟩
          cases y with
          | inl b => exact False.elim (JTree.rel_succ_inr_inl top kids j' ⟨i, a⟩ b h1)
          | inr q =>
            rcases q with ⟨l, b⟩
            cases z with
            | inl d => exact False.elim (JTree.rel_succ_inr_inl top kids m' ⟨l, b⟩ d h2)
            | inr r =>
              rcases r with ⟨s, d⟩
              obtain ⟨h1i, h1r⟩ := (JTree.rel_inr_inr top kids j'.succ i l a b).mp h1
              obtain ⟨h2i, h2r⟩ := (JTree.rel_inr_inr top kids m'.succ l s b d).mp h2
              subst h1i; subst h2i
              have hpt := (kids i).rel_polytrans j'.succ m'.succ a b d h1r h2r
              exact (JTree.rel_inr_inr top kids _ i i a d).mpr ⟨rfl, by rwa [← hmin]⟩

lemma JTree.relStar_trans {n : ℕ} (t : JTree n) {k : ℕ} {x y z : t.Node}
    (h1 : t.relStar k x y) (h2 : t.relStar k y z) : t.relStar k x z := by
  obtain ⟨j, hj, hxy⟩ := h1; obtain ⟨m, hm, hyz⟩ := h2
  exact ⟨⟨min j.1 m.1, by omega⟩, le_min hj hm, t.rel_polytrans j m x y z hxy hyz⟩

/-- For every `k` (`1 ≤ k ≤ n`) and `w`, there exists a hereditary `k`-root `v` with
`v = w ∨ v R_k^* w` and `∀ j < k, R_j(v) = R_j(w)`. -/
lemma JTree.exists_hRoot : ∀ {n : ℕ} (t : JTree n) {k : ℕ} (_ : 1 ≤ k) (_ : k ≤ n) (w : t.Node),
    ∃ v : t.Node, t.isHRoot k v ∧ (v = w ∨ t.relStar k v w) ∧
      ∀ j : Fin (n + 1), j.1 < k → ∀ u : t.Node, t.rel j v u ↔ t.rel j w u
  | 0, _, _, hk1, hk2, _ => by omega
  | _ + 1, .node top c kids, k, hk1, hk2, w => by
    cases w with
    | inl a =>
      by_cases hk_eq : k = 1
      · subst hk_eq
        refine ⟨Sum.inl top.root, ?_, ?_, ?_⟩
        · intro u ⟨j, hj, hrel⟩; cases j using Fin.cases with
          | zero => simp at hj
          | succ j' => cases u with
            | inl b => exact top.root_not_rel j' b ((JTree.rel_succ_inl top kids j' b top.root).mp hrel)
            | inr p => exact JTree.rel_succ_inr_inl top kids j' p top.root hrel
        · rcases top.root_reach a with rfl | ⟨j, _, hj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨j.succ, Nat.succ_le_succ (Nat.zero_le _), (JTree.rel_succ_inl top kids j top.root a).mpr hj⟩
        · intro j hj u
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); subst hj0
          cases u with
          | inl b => exact ⟨fun h => False.elim (JTree.rel_zero_inl_inl top kids top.root b h),
              fun h => False.elim (JTree.rel_zero_inl_inl top kids a b h)⟩
          | inr p => exact ⟨fun _ => JTree.rel_zero_inl_inr top kids a p,
              fun _ => JTree.rel_zero_inl_inr top kids top.root p⟩
      · obtain ⟨v, hv_root, hv_reach, hv_eq⟩ := top.exists_hRoot (by omega : 1 ≤ k - 1) (by omega) a
        refine ⟨Sum.inl v, ?_, ?_, ?_⟩
        · intro u ⟨j, hj, hrel⟩; cases j using Fin.cases with
          | zero => simp at hj; omega
          | succ j' => cases u with
            | inl b => exact hv_root b ⟨j', by simp at hj; omega, (JTree.rel_succ_inl top kids j' b v).mp hrel⟩
            | inr p => exact JTree.rel_succ_inr_inl top kids j' p v hrel
        · rcases hv_reach with rfl | ⟨j, hj, hrel⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨j.succ, by simp; omega, (JTree.rel_succ_inl top kids j v a).mpr hrel⟩
        · intro j hj u; cases j using Fin.cases with
          | zero => cases u with
            | inl b => exact ⟨fun h => False.elim (JTree.rel_zero_inl_inl top kids v b h),
                fun h => False.elim (JTree.rel_zero_inl_inl top kids a b h)⟩
            | inr p => exact ⟨fun _ => JTree.rel_zero_inl_inr top kids a p,
                fun _ => JTree.rel_zero_inl_inr top kids v p⟩
          | succ j' => cases u with
            | inl b => rw [JTree.rel_succ_inl, JTree.rel_succ_inl]; exact hv_eq j' (by simp at hj; omega) b
            | inr p => exact ⟨fun h => False.elim (JTree.rel_succ_inl_inr top kids j' v p h),
                fun h => False.elim (JTree.rel_succ_inl_inr top kids j' a p h)⟩
    | inr p =>
      rcases p with ⟨i, a⟩
      obtain ⟨v, hv_root, hv_reach, hv_eq⟩ := (kids i).exists_hRoot hk1 hk2 a
      refine ⟨Sum.inr ⟨i, v⟩, ?_, ?_, ?_⟩
      · intro u ⟨j, hj, hrel⟩; cases j using Fin.cases with
        | zero => simp at hj; omega
        | succ j' => cases u with
          | inl b => exact JTree.rel_succ_inl_inr top kids j' b ⟨i, v⟩ hrel
          | inr q =>
            rcases q with ⟨l, b⟩
            obtain ⟨hli, hlr⟩ := (JTree.rel_inr_inr top kids j'.succ l i b v).mp hrel; subst hli
            exact hv_root b ⟨j'.succ, hj, hlr⟩
      · rcases hv_reach with rfl | ⟨j, hj, hrel⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, hj, (JTree.rel_inr_inr top kids j i i v a).mpr ⟨rfl, hrel⟩⟩
      · intro j hj u; cases u with
        | inl b => cases j using Fin.cases with
          | zero => exact ⟨fun h => False.elim (JTree.rel_zero_inr_inl top kids ⟨i, v⟩ b h),
              fun h => False.elim (JTree.rel_zero_inr_inl top kids ⟨i, a⟩ b h)⟩
          | succ j' => exact ⟨fun h => False.elim (JTree.rel_succ_inr_inl top kids j' ⟨i, v⟩ b h),
              fun h => False.elim (JTree.rel_succ_inr_inl top kids j' ⟨i, a⟩ b h)⟩
        | inr q =>
          rcases q with ⟨l, b⟩
          rw [JTree.rel_inr_inr, JTree.rel_inr_inr]
          constructor
          · rintro ⟨h, hpr⟩; subst h; exact ⟨rfl, (hv_eq j hj b).mp hpr⟩
          · rintro ⟨h, hpr⟩; subst h; exact ⟨rfl, (hv_eq j hj b).mpr hpr⟩


/-- Upset topology `σ_k` on a `J_n`-tree. -/
def JTree.upsetTop {n : ℕ} (t : JTree n) (k : Fin (n + 1)) : TopologicalSpace t.Node where
  IsOpen U := ∀ x ∈ U, ∀ y : t.Node, t.rel k x y → y ∈ U
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter _ _ hU hV x hx y hxy := ⟨hU x hx.1 y hxy, hV x hx.2 y hxy⟩
  isOpen_sUnion _ hS x hx y hxy := by obtain ⟨U, hUS, hxU⟩ := hx; exact ⟨U, hUS, hS U hUS x hxU y hxy⟩

lemma JTree.boxOp_upsetTop {n : ℕ} (t : JTree n) (k : Fin (n + 1)) (A : Set t.Node) :
    boxOp (t.upsetTop k) A = {x | ∀ y : t.Node, t.rel k x y → y ∈ A} := by
  ext x; simp only [mem_boxOp_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨U, hU, hxU, hsub⟩ y hxy
    exact hsub y (hU x hxU y hxy) (fun heq => t.rel_irrefl k x (heq ▸ hxy))
  · intro hx
    refine ⟨{y | y = x ∨ t.rel k x y}, ?_, Or.inl rfl, ?_⟩
    · intro a ha b hab
      rcases ha with rfl | hxa
      · exact Or.inr hab
      · exact Or.inr (by simpa using t.rel_polytrans k k x a b hxa hab)
    · rintro y (rfl | hxy) hne
      · exact absurd rfl hne
      · exact hx y hxy

/-- Kripke evaluation of a modal formula on a `J_n`-tree. -/
def JTree.eval {n : ℕ} (t : JTree n) (val : ℕ → Set t.Node) : ModalForm → Set t.Node
  | .var k => val k
  | .bot => ∅
  | .imp φ ψ => (t.eval val φ)ᶜ ∪ t.eval val ψ
  | .box m φ =>
    if hm : m ≤ n then {x | ∀ y : t.Node, t.rel ⟨m, Nat.lt_succ_of_le hm⟩ x y → y ∈ t.eval val φ}
    else Set.univ

def JTree.valid {n : ℕ} (t : JTree n) (φ : ModalForm) : Prop :=
  ∀ val : ℕ → Set t.Node, t.eval val φ = Set.univ

lemma JTree.eval_eq_topEval {n : ℕ} (t : JTree n) (val : ℕ → Set t.Node) :
    ∀ {φ : ModalForm}, φ.allModLE n →
      t.eval val φ = φ.eval (fun m => if hm : m ≤ n then t.upsetTop ⟨m, Nat.lt_succ_of_le hm⟩ else ⊤) val
  | .var _, _ => rfl
  | .bot, _ => rfl
  | .imp _ _, ⟨h1, h2⟩ => by
    simp [JTree.eval, ModalForm.eval, t.eval_eq_topEval val h1, t.eval_eq_topEval val h2]
  | .box m φ, ⟨hm, hφ⟩ => by
    simp only [JTree.eval, ModalForm.eval, dif_pos hm, t.eval_eq_topEval val hφ, t.boxOp_upsetTop]


/-! ### Part 4b: Proposition 5.1 (`jlem`): Completeness of `J_n` w.r.t. finite `J_n`-trees -/

def mSubforms : ModalForm → List ModalForm
  | .var k => [.var k]
  | .bot => [.bot]
  | .imp φ ψ => .imp φ ψ :: (mSubforms φ ++ mSubforms ψ)
  | .box m φ => .box m φ :: mSubforms φ

lemma mSelf_mem_subforms : ∀ φ : ModalForm, φ ∈ mSubforms φ
  | .var _ => by simp [mSubforms]
  | .bot => by simp [mSubforms]
  | .imp _ _ => by simp [mSubforms]
  | .box _ _ => by simp [mSubforms]

lemma mSubforms_allModLE {n : ℕ} : ∀ {φ : ModalForm}, φ.allModLE n →
    ∀ ψ ∈ mSubforms φ, ψ.allModLE n
  | .var _, _, _, h => by simp [mSubforms] at h; subst h; trivial
  | .bot, _, _, h => by simp [mSubforms] at h; subst h; trivial
  | .imp _ _, ⟨h1, h2⟩, ψ, h => by
    simp only [mSubforms, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h' | h'
    · exact ⟨h1, h2⟩
    · exact mSubforms_allModLE h1 ψ h'
    · exact mSubforms_allModLE h2 ψ h'
  | .box _ _, ⟨hm, h1⟩, ψ, h => by
    simp only [mSubforms, List.mem_cons] at h
    rcases h with rfl | h'
    · exact ⟨hm, h1⟩
    · exact mSubforms_allModLE h1 ψ h'

lemma mSubforms_imp_l {φ ψ χ : ModalForm} (h : .imp φ ψ ∈ mSubforms χ) :
    φ ∈ mSubforms χ := by
  induction χ with
  | var _ => simp [mSubforms] at h
  | bot => simp [mSubforms] at h
  | imp a b ih1 ih2 =>
    simp only [mSubforms, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq; exact Or.inr (Or.inl (mSelf_mem_subforms _))
    · exact Or.inr (Or.inl (ih1 h1))
    · exact Or.inr (Or.inr (ih2 h2))
  | box _ _ ih =>
    simp only [mSubforms, List.mem_cons] at h ⊢
    rcases h with heq | h1
    · cases heq
    · exact Or.inr (ih h1)

lemma mSubforms_imp_r {φ ψ χ : ModalForm} (h : .imp φ ψ ∈ mSubforms χ) :
    ψ ∈ mSubforms χ := by
  induction χ with
  | var _ => simp [mSubforms] at h
  | bot => simp [mSubforms] at h
  | imp a b ih1 ih2 =>
    simp only [mSubforms, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq; exact Or.inr (Or.inr (mSelf_mem_subforms _))
    · exact Or.inr (Or.inl (ih1 h1))
    · exact Or.inr (Or.inr (ih2 h2))
  | box _ _ ih =>
    simp only [mSubforms, List.mem_cons] at h ⊢
    rcases h with heq | h1
    · cases heq
    · exact Or.inr (ih h1)

lemma mSubforms_box {m : ℕ} {φ χ : ModalForm} (h : .box m φ ∈ mSubforms χ) :
    φ ∈ mSubforms χ := by
  induction χ with
  | var _ => simp [mSubforms] at h
  | bot => simp [mSubforms] at h
  | imp _ _ ih1 ih2 =>
    simp only [mSubforms, List.mem_cons, List.mem_append] at h ⊢
    rcases h with heq | h1 | h2
    · cases heq
    · exact Or.inr (Or.inl (ih1 h1))
    · exact Or.inr (Or.inr (ih2 h2))
  | box _ a ih =>
    simp only [mSubforms, List.mem_cons] at h ⊢
    rcases h with heq | h1
    · cases heq; exact Or.inr (mSelf_mem_subforms _)
    · exact Or.inr (ih h1)

/-- `J_n`-filtration universe: `subforms φ` closed under `[m]ψ ↦ [k]ψ` for `m ≤ k ≤ n`. -/
noncomputable def filtSub (n : ℕ) (φ : ModalForm) : List ModalForm :=
  ((mSubforms φ).flatMap fun χ =>
    match χ with
    | .box m ψ => (List.range (n + 1)).filterMap fun k => if m ≤ k then some (.box k ψ) else none
    | _ => [χ]).dedup

lemma subforms_subset_filtSub {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n)
    {γ : ModalForm} (hγ : γ ∈ mSubforms φ) : γ ∈ filtSub n φ := by
  have hγn := mSubforms_allModLE hφ γ hγ
  simp only [filtSub, List.mem_dedup, List.mem_flatMap]
  refine ⟨γ, hγ, ?_⟩
  cases γ with
  | var _ => simp
  | bot => simp
  | imp _ _ => simp
  | box m ψ =>
    simp only [List.mem_filterMap, List.mem_range]
    exact ⟨m, Nat.lt_succ_of_le hγn.1, by simp⟩

lemma self_mem_filtSub {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) : φ ∈ filtSub n φ :=
  subforms_subset_filtSub hφ (mSelf_mem_subforms φ)

lemma filtSub_allModLE {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) :
    ∀ χ ∈ filtSub n φ, χ.allModLE n := by
  intro χ hχ
  simp only [filtSub, List.mem_dedup, List.mem_flatMap] at hχ
  obtain ⟨α, hα, hmem⟩ := hχ
  have hαn := mSubforms_allModLE hφ α hα
  cases α with
  | var _ => simp at hmem; subst hmem; trivial
  | bot => simp at hmem; subst hmem; trivial
  | imp _ _ => simp at hmem; subst hmem; exact hαn
  | box m ψ =>
    simp only [List.mem_filterMap, List.mem_range] at hmem
    obtain ⟨k, hk, hif⟩ := hmem
    split_ifs at hif; cases hif; exact ⟨by omega, hαn.2⟩

lemma filtSub_imp_mem {n : ℕ} {φ α β : ModalForm} (hφ : φ.allModLE n)
    (h : .imp α β ∈ filtSub n φ) : α ∈ filtSub n φ ∧ β ∈ filtSub n φ := by
  have hsub : .imp α β ∈ mSubforms φ := by
    simp only [filtSub, List.mem_dedup, List.mem_flatMap] at h
    obtain ⟨χ, hχ, hm⟩ := h
    cases χ with
    | var _ => simp at hm
    | bot => simp at hm
    | imp _ _ => simp at hm; rcases hm with ⟨rfl, rfl⟩; exact hχ
    | box _ _ => simp [List.mem_filterMap] at hm
  exact ⟨subforms_subset_filtSub hφ (mSubforms_imp_l hsub),
    subforms_subset_filtSub hφ (mSubforms_imp_r hsub)⟩

lemma filtSub_box_inner {n m : ℕ} {φ ψ : ModalForm} (hφ : φ.allModLE n)
    (h : .box m ψ ∈ filtSub n φ) : ψ ∈ filtSub n φ := by
  have hsub : ψ ∈ mSubforms φ := by
    simp only [filtSub, List.mem_dedup, List.mem_flatMap] at h
    obtain ⟨χ, hχ, hm⟩ := h
    cases χ with
    | var _ => simp at hm
    | bot => simp at hm
    | imp _ _ => simp at hm
    | box m' ψ' =>
      simp only [List.mem_filterMap, List.mem_range] at hm
      obtain ⟨k, _, hif⟩ := hm
      split_ifs at hif; cases hif
      exact mSubforms_box hχ
  exact subforms_subset_filtSub hφ hsub

lemma filtSub_box_up {n m k : ℕ} {φ ψ : ModalForm}
    (h : .box m ψ ∈ filtSub n φ) (hmk : m ≤ k) (hkn : k ≤ n) : .box k ψ ∈ filtSub n φ := by
  simp only [filtSub, List.mem_dedup, List.mem_flatMap] at h ⊢
  obtain ⟨χ, hχ, hm⟩ := h
  cases χ with
  | var _ => simp at hm
  | bot => simp at hm
  | imp _ _ => simp at hm
  | box m' ψ' =>
    simp only [List.mem_filterMap, List.mem_range] at hm
    obtain ⟨r, _, hif⟩ := hm
    split_ifs at hif with hr; cases hif
    refine ⟨.box m' ψ, hχ, ?_⟩
    simp only [List.mem_filterMap, List.mem_range]
    exact ⟨k, Nat.lt_succ_of_le hkn, by simp [hr.trans hmk]⟩

/-- Provability of `bigConj Γ → bigConj Δ` when `Δ ⊆ Γ`. -/
lemma bigConj_imp_bigConj_of_subset {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {Γ Δ : List ModalForm} (hΓ : ∀ χ ∈ Γ, χ.allModLE n) (hsub : ∀ χ ∈ Δ, χ ∈ Γ) :
    P (.imp (mBigConj Γ) (mBigConj Δ)) := by
  induction Δ with
  | nil =>
    have hbig := mBigConj_allModLE hΓ
    exact S.kalmar (φ := .imp (mBigConj Γ) (mBigConj [])) ⟨hbig, mTop_allModLE n⟩ fun _ => by simp [mBigConj, mTop, ModalForm.neg, evalBool]
  | cons a Δ ih =>
    have h1 := S.bigConj_mem hΓ (hsub a (List.mem_cons_self ..))
    have h2 := ih fun χ hχ => hsub χ (List.mem_cons_of_mem _ hχ)
    have ha := hΓ a (hsub a (List.mem_cons_self ..))
    have hbig := mBigConj_allModLE hΓ
    have hbigΔ := mBigConj_allModLE fun χ hχ => hΓ χ (hsub χ (List.mem_cons_of_mem _ hχ))
    exact S.mp (S.mp (S.kalmar (φ := .imp (.imp (mBigConj Γ) a) (.imp (.imp (mBigConj Γ) (mBigConj Δ)) (.imp (mBigConj Γ) (mConj a (mBigConj Δ))))) ⟨⟨hbig, ha⟩, ⟨hbig, hbigΔ⟩, hbig, mConj_allModLE ha hbigΔ⟩ fun v => by
      simp [mBigConj, mConj, ModalForm.neg, evalBool]
      cases evalBool v (mBigConj Γ) <;> cases evalBool v a <;>
        cases evalBool v (mBigConj Δ) <;> simp) h1) h2

/-- `bigConj` introduction for implications. -/
lemma bigConj_imp_intro {n : ℕ} {P : ModalForm → Prop} (S : ModalSys n P)
    {χ : ModalForm} (hχ : χ.allModLE n) :
    ∀ {Δ : List ModalForm}, (∀ α ∈ Δ, P (.imp χ α)) → P (.imp χ (mBigConj Δ))
  | [], _ => S.kalmar (φ := .imp χ (mBigConj [])) ⟨hχ, mTop_allModLE n⟩ fun _ => by simp [mBigConj, mTop, ModalForm.neg, evalBool]
  | a :: Δ, h => by
    have h1 := h a (List.mem_cons_self ..)
    have h2 := bigConj_imp_intro S hχ fun α hα => h α (List.mem_cons_of_mem _ hα)
    have ha := (S.allModLE_of h1).2
    have hbigΔ := (S.allModLE_of h2).2
    exact S.mp (S.mp (S.kalmar (φ := .imp (.imp χ a) (.imp (.imp χ (mBigConj Δ)) (.imp χ (mConj a (mBigConj Δ))))) ⟨⟨hχ, ha⟩, ⟨hχ, hbigΔ⟩, hχ, mConj_allModLE ha hbigΔ⟩ fun v => by
      simp [mBigConj, mConj, ModalForm.neg, evalBool]
      cases evalBool v χ <;> cases evalBool v a <;> cases evalBool v (mBigConj Δ) <;> simp) h1) h2

/-- `J_n`-consistency of a list of formulas. -/
def JCons (n : ℕ) (Γ : List ModalForm) : Prop :=
  (∀ χ ∈ Γ, χ.allModLE n) ∧ ¬ JProv n (mBigConj Γ).neg

lemma JCons_of_subset {n : ℕ} {Γ Δ : List ModalForm} (hΓ : JCons n Γ)
    (hsub : ∀ χ ∈ Δ, χ ∈ Γ) : JCons n Δ := by
  have hΔ : ∀ χ ∈ Δ, χ.allModLE n := fun χ hχ => hΓ.1 χ (hsub χ hχ)
  refine ⟨hΔ, fun hneg => hΓ.2 ?_⟩
  have himp := bigConj_imp_bigConj_of_subset (jSys n) hΓ.1 hsub
  have h1 := mBigConj_allModLE hΓ.1
  have h2 := mBigConj_allModLE hΔ
  exact (jSys n).mp ((jSys n).mp ((jSys n).kalmar (φ := .imp (.imp (mBigConj Γ) (mBigConj Δ)) (.imp (mBigConj Δ).neg (mBigConj Γ).neg)) ⟨⟨h1, h2⟩, mNeg_allModLE h2, mNeg_allModLE h1⟩
    fun v => by
      simp [ModalForm.neg, evalBool]
      cases evalBool v (mBigConj Γ) <;> cases evalBool v (mBigConj Δ) <;> simp) himp) hneg

lemma JCons_extend_one {n : ℕ} {Γ : List ModalForm} (hc : JCons n Γ)
    {ψ : ModalForm} (hψ : ψ.allModLE n) : JCons n (ψ :: Γ) ∨ JCons n (ψ.neg :: Γ) := by
  by_contra hnot; push Not at hnot
  obtain ⟨h1, h2⟩ := hnot
  have hΓp : ∀ χ ∈ ψ :: Γ, χ.allModLE n := fun χ hχ => by
    rcases List.mem_cons.mp hχ with rfl | h'; exact hψ; exact hc.1 _ h'
  have hΓn : ∀ χ ∈ ψ.neg :: Γ, χ.allModLE n := fun χ hχ => by
    rcases List.mem_cons.mp hχ with rfl | h'; exact mNeg_allModLE hψ; exact hc.1 _ h'
  have hp1 : JProv n (mBigConj (ψ :: Γ)).neg := by by_contra h; exact h1 ⟨hΓp, h⟩
  have hp2 : JProv n (mBigConj (ψ.neg :: Γ)).neg := by by_contra h; exact h2 ⟨hΓn, h⟩
  apply hc.2
  have hbig := mBigConj_allModLE hc.1
  exact (jSys n).mp ((jSys n).mp ((jSys n).kalmar (φ := .imp (mBigConj (ψ :: Γ)).neg (.imp (mBigConj (ψ.neg :: Γ)).neg (mBigConj Γ).neg))
    ⟨mNeg_allModLE (mConj_allModLE hψ hbig),
     mNeg_allModLE (mConj_allModLE (mNeg_allModLE hψ) hbig),
     mNeg_allModLE hbig⟩ fun v => by
      simp [mBigConj, mConj, ModalForm.neg, evalBool]
      cases evalBool v (mBigConj Γ) <;> cases evalBool v ψ <;> simp) hp1) hp2

/-- Lindenbaum lemma: extend any `J_n`-consistent `Γ` to a full literal list deciding every `χ ∈ L`. -/
lemma JCons_extend_list {n : ℕ} :
    ∀ (L : List ModalForm) (Γ : List ModalForm),
      (∀ χ ∈ L, χ.allModLE n) → JCons n Γ →
      ∃ Δ : List ModalForm, JCons n Δ ∧ (∀ χ ∈ Γ, χ ∈ Δ) ∧ (∀ χ ∈ L, χ ∈ Δ ∨ χ.neg ∈ Δ)
  | [], Γ, _, hΓ => ⟨Γ, hΓ, fun _ h => h, fun _ h => nomatch h⟩
  | a :: L, Γ, hL, hΓ => by
    have ha := hL a (List.mem_cons_self ..)
    have hL' : ∀ χ ∈ L, χ.allModLE n := fun χ hχ => hL χ (List.mem_cons_of_mem _ hχ)
    rcases JCons_extend_one hΓ ha with hpos | hneg
    · obtain ⟨Δ, hΔ, hsub, hdec⟩ := JCons_extend_list L (a :: Γ) hL' hpos
      refine ⟨Δ, hΔ, fun χ hχ => hsub χ (List.mem_cons_of_mem _ hχ), fun χ hχ => ?_⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact Or.inl (hsub χ (List.mem_cons_self ..))
      · exact hdec χ hχ'
    · obtain ⟨Δ, hΔ, hsub, hdec⟩ := JCons_extend_list L (a.neg :: Γ) hL' hneg
      refine ⟨Δ, hΔ, fun χ hχ => hsub χ (List.mem_cons_of_mem _ hχ), fun χ hχ => ?_⟩
      rcases List.mem_cons.mp hχ with rfl | hχ'
      · exact Or.inr (hsub χ.neg (List.mem_cons_self ..))
      · exact hdec χ hχ'

/-- Maximal `J_n`-consistent assignment on `Sub`. -/
structure JMCS (n : ℕ) (Sub : List ModalForm) where
  val : ModalForm → Bool
  cons : JCons n (Sub.map fun χ => if val χ then χ else χ.neg)

def JMCS.lits {n : ℕ} {Sub : List ModalForm} (w : JMCS n Sub) : List ModalForm :=
  Sub.map fun χ => if w.val χ then χ else χ.neg

def JMCS.conj {n : ℕ} {Sub : List ModalForm} (w : JMCS n Sub) : ModalForm :=
  mBigConj w.lits

lemma JMCS.lits_mem_true {n : ℕ} {Sub : List ModalForm} (w : JMCS n Sub) {χ : ModalForm}
    (hχ : χ ∈ Sub) (hv : w.val χ = true) : χ ∈ w.lits := by
  simp only [lits, List.mem_map]; exact ⟨χ, hχ, by simp [hv]⟩

lemma JMCS.lits_mem_false {n : ℕ} {Sub : List ModalForm} (w : JMCS n Sub) {χ : ModalForm}
    (hχ : χ ∈ Sub) (hv : w.val χ = false) : χ.neg ∈ w.lits := by
  simp only [lits, List.mem_map]; exact ⟨χ, hχ, by simp [hv]⟩

lemma JMCS.not_both {n : ℕ} {Sub : List ModalForm} (w : JMCS n Sub) {χ : ModalForm}
    (hχ : χ.allModLE n) (h1 : χ ∈ w.lits) (h2 : χ.neg ∈ w.lits) : False := by
  apply w.cons.2
  have hm1 := (jSys n).bigConj_mem w.cons.1 h1
  have hm2 := (jSys n).bigConj_mem w.cons.1 h2
  have hbig := mBigConj_allModLE w.cons.1
  exact (jSys n).mp ((jSys n).mp ((jSys n).kalmar (φ := .imp (.imp (mBigConj w.lits) χ) (.imp (.imp (mBigConj w.lits) χ.neg) (mBigConj w.lits).neg))
    ⟨⟨hbig, hχ⟩, ⟨hbig, mNeg_allModLE hχ⟩, mNeg_allModLE hbig⟩ fun v => by
      simp only [ModalForm.neg, evalBool]; cases evalBool v (mBigConj w.lits) <;> cases evalBool v χ <;> simp) hm1) hm2

lemma JMCS.val_of_imp {n : ℕ} {Sub : List ModalForm} (w : JMCS n Sub)
    {χ : ModalForm} (hχ : χ ∈ Sub) (h : JProv n (.imp w.conj χ)) : w.val χ = true := by
  cases hv : w.val χ with
  | true => rfl
  | false =>
    exfalso; apply w.cons.2
    have hm := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_false hχ hv)
    have hχn := (jSys n).allModLE_of h |>.2
    have hbig := mBigConj_allModLE w.cons.1
    exact (jSys n).mp ((jSys n).mp ((jSys n).kalmar (φ := .imp (.imp w.conj χ) (.imp (.imp w.conj χ.neg) w.conj.neg))
      ⟨⟨hbig, hχn⟩, ⟨hbig, mNeg_allModLE hχn⟩, mNeg_allModLE hbig⟩ fun v => by
        simp only [ModalForm.neg, evalBool]; cases evalBool v w.conj <;> cases evalBool v χ <;> simp) h) hm

lemma JMCS.val_of_neg_imp {n : ℕ} {Sub : List ModalForm} (w : JMCS n Sub)
    {χ : ModalForm} (hχ : χ ∈ Sub) (h : JProv n (.imp w.conj χ.neg)) : w.val χ = false := by
  cases hv : w.val χ with
  | false => rfl
  | true =>
    exfalso; apply w.cons.2
    have hm := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_true hχ hv)
    have hχn := (jSys n).allModLE_of hm |>.2
    have hbig := mBigConj_allModLE w.cons.1
    exact (jSys n).mp ((jSys n).mp ((jSys n).kalmar (φ := .imp (.imp w.conj χ) (.imp (.imp w.conj χ.neg) w.conj.neg))
      ⟨⟨hbig, hχn⟩, ⟨hbig, mNeg_allModLE hχn⟩, mNeg_allModLE hbig⟩ fun v => by
        simp only [ModalForm.neg, evalBool]; cases evalBool v w.conj <;> cases evalBool v χ <;> simp) hm) h

lemma JMCS.val_bot {n : ℕ} {Sub : List ModalForm} (hSub : ∀ χ ∈ Sub, χ.allModLE n)
    (w : JMCS n Sub) {h : .bot ∈ Sub} : w.val .bot = false := by
  apply w.val_of_neg_imp h
  have hbig := mBigConj_allModLE w.cons.1
  exact (jSys n).kalmar (φ := .imp w.conj ModalForm.bot.neg) ⟨hbig, mNeg_allModLE trivial⟩ fun _ => by simp [ModalForm.neg, evalBool]

lemma JMCS.val_imp {n : ℕ} {Sub : List ModalForm} (hSub : ∀ χ ∈ Sub, χ.allModLE n)
    (w : JMCS n Sub) {α β : ModalForm} (hab : .imp α β ∈ Sub) (ha : α ∈ Sub) (hb : β ∈ Sub) :
    w.val (.imp α β) = true ↔ (w.val α = true → w.val β = true) := by
  have hαn := hSub α ha; have hβn := hSub β hb
  have hbig := mBigConj_allModLE w.cons.1
  constructor
  · intro hv ha_t
    apply w.val_of_imp hb
    have m1 := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_true hab hv)
    have m2 := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_true ha ha_t)
    exact (jSys n).mp ((jSys n).mp ((jSys n).kalmar (φ := .imp (.imp w.conj (.imp α β)) (.imp (.imp w.conj α) (.imp w.conj β)))
      ⟨⟨hbig, hαn, hβn⟩, ⟨hbig, hαn⟩, hbig, hβn⟩ fun v => by
        simp only [evalBool]; cases evalBool v w.conj <;> cases evalBool v α <;> cases evalBool v β <;> simp) m1) m2
  · intro h
    cases ha_v : w.val α with
    | false =>
      apply w.val_of_imp hab
      have m1 := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_false ha ha_v)
      exact (jSys n).imp_trans m1 ((jSys n).kalmar ⟨mNeg_allModLE hαn, hαn, hβn⟩ fun v => by
        simp [ModalForm.neg, evalBool]; cases evalBool v α <;> cases evalBool v β <;> simp)
    | true =>
      have hb_t := h ha_v
      apply w.val_of_imp hab
      have m1 := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_true hb hb_t)
      exact (jSys n).imp_trans m1 ((jSys n).kalmar ⟨hβn, hαn, hβn⟩ fun v => by
        simp [evalBool]; cases evalBool v α <;> cases evalBool v β <;> simp)

lemma JCons_extend_to_JMCS {n : ℕ} {Sub : List ModalForm} (hSub : ∀ χ ∈ Sub, χ.allModLE n)
    {Γ : List ModalForm} (hΓ : JCons n Γ) :
    ∃ w : JMCS n Sub, (∀ χ ∈ Γ, χ ∈ Sub → w.val χ = true) ∧
      (∀ χ ∈ Sub, χ.neg ∈ Γ → w.val χ = false) := by
  obtain ⟨Δ, hΔ, hsub, hdec⟩ := JCons_extend_list Sub Γ hSub hΓ
  let v : ModalForm → Bool := fun χ => decide (χ ∈ Δ)
  have hlits_sub : ∀ α ∈ Sub.map (fun χ => if v χ then χ else χ.neg), α ∈ Δ := by
    intro α hα; simp only [List.mem_map] at hα
    obtain ⟨χ, hχ, rfl⟩ := hα
    by_cases hm : χ ∈ Δ
    · simp [v, hm]
    · simp [v, hm]; exact (hdec χ hχ).resolve_left hm
  let w : JMCS n Sub := ⟨v, JCons_of_subset hΔ hlits_sub⟩
  refine ⟨w, fun χ hχ _ => by simp [w, v, hsub χ hχ], fun χ hχ hneg => ?_⟩
  cases hv : v χ with
  | false => exact hv
  | true =>
    exfalso; apply hΔ.2
    have h1 := (jSys n).bigConj_mem hΔ.1 (of_decide_eq_true hv)
    have h2 := (jSys n).bigConj_mem hΔ.1 (hsub χ.neg hneg)
    have hχn := hSub χ hχ; have hbig := mBigConj_allModLE hΔ.1
    exact (jSys n).mp ((jSys n).mp ((jSys n).kalmar (φ := .imp (.imp (mBigConj Δ) χ) (.imp (.imp (mBigConj Δ) χ.neg) (mBigConj Δ).neg))
      ⟨⟨hbig, hχn⟩, ⟨hbig, mNeg_allModLE hχn⟩, mNeg_allModLE hbig⟩ fun val => by
        simp only [ModalForm.neg, evalBool]; cases evalBool val (mBigConj Δ) <;> cases evalBool val χ <;> simp) h1) h2

/-- The `J_n`-filtration relation `w R_k v` on `JMCS n Sub`. -/
def JRel {n : ℕ} {Sub : List ModalForm} (k : ℕ) (w v : JMCS n Sub) : Prop :=
  (∀ m < k, ∀ ψ, .box m ψ ∈ Sub → v.val (.box m ψ) = w.val (.box m ψ)) ∧
  (∀ ψ, .box k ψ ∈ Sub → w.val (.box k ψ) = true →
    v.val (.box k ψ) = true ∧ v.val ψ = true ∧
    ∀ m, k < m → m ≤ n → .box m ψ ∈ Sub → v.val (.box m ψ) = true) ∧
  (∃ ψ, .box k ψ ∈ Sub ∧ w.val (.box k ψ) = false ∧ v.val (.box k ψ) = true)

/-- Missing `[k]`-boxes (strictly decreases along `JRel k`). -/
def missCard {n : ℕ} {Sub : List ModalForm} (k : ℕ) (w : JMCS n Sub) : ℕ :=
  (Sub.filter fun χ => match χ with | .box m _ => decide (m = k && !w.val χ) | _ => false).length

lemma missCard_lt_of_JRel {n : ℕ} {Sub : List ModalForm} {k : ℕ} {w v : JMCS n Sub}
    (h : JRel k w v) : missCard k v < missCard k w := by
  let p : JMCS n Sub → ModalForm → Bool := fun u χ =>
    match χ with | .box m _ => decide (m = k && !u.val χ) | _ => false
  have hsub : ∀ χ ∈ Sub.filter (p v), χ ∈ Sub.filter (p w) := by
    intro χ hχ
    simp only [List.mem_filter] at hχ ⊢
    refine ⟨hχ.1, ?_⟩
    cases χ with
    | var _ => simp [p] at hχ
    | bot => simp [p] at hχ
    | imp _ _ => simp [p] at hχ
    | box m ψ =>
      simp only [p, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true'] at hχ ⊢
      obtain ⟨hmk, hvf⟩ := hχ.2
      subst hmk
      refine ⟨rfl, ?_⟩
      cases hw : w.val (.box m ψ) with
      | false => rfl
      | true =>
        have := (h.2.1 ψ hχ.1 hw).1
        rw [this] at hvf; cases hvf
  obtain ⟨ψ₀, hψ₀, hwf, hvt⟩ := h.2.2
  
  -- Deduplicated cardinality strict inequality via Finset!
  have aux_le : ∀ (L : List ModalForm) (A B : ModalForm → Bool),
      (∀ x ∈ L, B x = true → A x = true) → (L.filter B).length ≤ (L.filter A).length := by
    intro L A B; induction L with
    | nil => intro _; simp
    | cons b L ih =>
      intro hBA; simp only [List.filter_cons]
      have hb := hBA b (List.mem_cons_self ..)
      have hL := ih fun y hy => hBA y (List.mem_cons_of_mem _ hy)
      cases hBb : B b <;> cases hAb : A b
      · simpa [hBb, hAb] using hL
      · simp [hBb, hAb]; omega
      · rw [hb hBb] at hAb; cases hAb
      · simp [hBb, hAb]; omega
  have aux : ∀ (L : List ModalForm) (A B : ModalForm → Bool),
      (∀ x ∈ L, B x = true → A x = true) →
      (∃ x ∈ L, A x = true ∧ B x = false) →
      (L.filter B).length < (L.filter A).length := by
    intro L A B; induction L with
    | nil => intro _ ⟨_, h, _⟩; cases h
    | cons a L ih =>
      intro hBA ⟨x, hx, hAx, hBx⟩
      by_cases hxa : x = a
      · subst hxa; simp only [List.filter_cons, hAx, hBx, ite_true, List.length_cons]
        have hle := aux_le L A B fun y hy => hBA y (List.mem_cons_of_mem _ hy)
        simp; omega
      · have hlt := ih (fun y hy => hBA y (List.mem_cons_of_mem _ hy))
          ⟨x, (List.mem_cons.mp hx).resolve_left hxa, hAx, hBx⟩
        simp only [List.filter_cons]
        have ha := hBA a (List.mem_cons_self ..)
        cases hBa : B a <;> cases hAa : A a
        · simpa [hBa, hAa] using hlt
        · simp [hBa, hAa]; omega
        · rw [ha hBa] at hAa; cases hAa
        · simp [hBa, hAa]; omega
  exact aux _ _ _ (fun x hx hxv => by
      have := hsub x (List.mem_filter.mpr ⟨hx, hxv⟩)
      exact (List.mem_filter.mp this).2)
    ⟨ModalForm.box k ψ₀, hψ₀, by simp [p, hwf], by simp [p, hvt]⟩

/-- Helper: `J_n ⊢ ¬[m]ψ → [k]¬[m]ψ` for `m < k ≤ n` (from Axiom (iv)). -/
lemma JProv_neg_box_to_box {n m k : ℕ} {ψ : ModalForm}
    (hmk : m < k) (hkn : k ≤ n) (hψ : ψ.allModLE n) :
    JProv n (.imp (ModalForm.box m ψ).neg (ModalForm.box k (ModalForm.box m ψ).neg)) := by
  have hm : m ≤ n := by omega
  have hS := jSys n
  have h1 : JProv n (.imp ψ ψ.neg.neg) :=
    hS.kalmar (φ := .imp ψ ψ.neg.neg) ⟨hψ, mNeg_allModLE (mNeg_allModLE hψ)⟩ fun v => by
      simp only [ModalForm.neg, evalBool]; cases evalBool v ψ <;> simp
  have h2 : JProv n (.imp (ModalForm.box m ψ) (ModalForm.box m ψ.neg.neg)) := hS.box_mono hm h1
  have h3' : JProv n (.imp (ModalForm.dia m ψ.neg) (ModalForm.box m ψ).neg) :=
    hS.mp (hS.kalmar (φ := .imp (.imp (ModalForm.box m ψ) (ModalForm.box m ψ.neg.neg))
      (.imp (ModalForm.dia m ψ.neg) (ModalForm.box m ψ).neg))
      ⟨⟨⟨hm, hψ⟩, hm, mNeg_allModLE (mNeg_allModLE hψ)⟩,
       ⟨⟨hm, mNeg_allModLE (mNeg_allModLE hψ)⟩, trivial⟩,
       mNeg_allModLE ⟨hm, hψ⟩⟩ fun v => by
      simp only [ModalForm.dia, ModalForm.neg, evalBool]
      cases v (ModalForm.box m ψ) <;> cases v (ModalForm.box m ψ.neg.neg) <;> simp) h2
  have h2' : JProv n (.imp ψ.neg.neg ψ) := hS.axDNE ψ hψ
  have h3'' : JProv n (.imp (ModalForm.box m ψ).neg (ModalForm.dia m ψ.neg)) :=
    hS.mp (hS.kalmar (φ := .imp (.imp (ModalForm.box m ψ.neg.neg) (ModalForm.box m ψ))
      (.imp (ModalForm.box m ψ).neg (ModalForm.dia m ψ.neg)))
      ⟨⟨⟨hm, mNeg_allModLE (mNeg_allModLE hψ)⟩, hm, hψ⟩,
       mNeg_allModLE ⟨hm, hψ⟩,
       ⟨⟨hm, mNeg_allModLE (mNeg_allModLE hψ)⟩, trivial⟩⟩ fun v => by
      simp only [ModalForm.dia, ModalForm.neg, evalBool]
      cases v (ModalForm.box m ψ) <;> cases v (ModalForm.box m ψ.neg.neg) <;> simp) (hS.box_mono hm h2')
  have h4 : JProv n (.imp (ModalForm.dia m ψ.neg) (.box k (ModalForm.dia m ψ.neg))) :=
    .axNegInt m k ψ.neg hmk hkn (mNeg_allModLE hψ)
  exact hS.imp_trans h3'' (hS.imp_trans h4 (hS.box_mono hkn h3'))

/-- Existence lemma for `JRel k` (Beklemishev [Bek10]): if `w (.box k ψ) = false`,
there exists `v` with `JRel k w v` and `v ψ = false`. -/
lemma JMCS_box_exists {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n)
    {k : ℕ} (hk : k ≤ n) (w : JMCS n (filtSub n φ)) {ψ : ModalForm}
    (hψ : .box k ψ ∈ filtSub n φ) (hwf : w.val (.box k ψ) = false) :
    ∃ v : JMCS n (filtSub n φ), JRel k w v ∧ v.val ψ = false := by
  let Sub := filtSub n φ
  have hSub : ∀ χ ∈ Sub, χ.allModLE n := filtSub_allModLE hφ
  have hψ_in : ψ ∈ Sub := filtSub_box_inner hφ hψ
  have hψn : ψ.allModLE n := hSub ψ hψ_in
  -- Build Δ_box: formulas χ such that w.conj ⊢ [k]χ
  let lowT := Sub.filterMap fun χ =>
    match χ with | .box m _ => if m < k && w.val χ then some χ else none | _ => none
  let lowF := Sub.filterMap fun χ =>
    match χ with | .box m _ => if m < k && !w.val χ then some χ.neg else none | _ => none
  let eqB := Sub.filterMap fun χ =>
    match χ with | .box m θ => if m = k && w.val χ then some χ else none | _ => none
  let eqI := Sub.filterMap fun χ =>
    match χ with | .box m θ => if m = k && w.val χ then some θ else none | _ => none
  let upB := Sub.flatMap fun χ =>
    match χ with
    | .box m θ => if m = k && w.val χ then
        (List.range (n + 1)).filterMap fun m' => if k < m' then some (ModalForm.box m' θ) else none
      else []
    | _ => []
  let Δbox := lowT ++ lowF ++ eqB ++ eqI ++ upB
  have hΔ_box_prov : ∀ α ∈ Δbox, JProv n (.imp w.conj (.box k α)) := by
    intro α hα
    simp only [Δbox, List.mem_append] at hα
    rcases hα with (((h1 | h2) | h3) | h4) | h5
    · simp only [lowT, List.mem_filterMap] at h1
      obtain ⟨χ, hχ, hif⟩ := h1
      cases χ with
      | var _ => simp at hif
      | bot => simp at hif
      | imp _ _ => simp at hif
      | box m θ =>
        simp only at hif; split_ifs at hif with hc; cases hif
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hm := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_true hχ hc.2)
        exact (jSys n).imp_trans hm (.axJ1 m k θ hc.1.le hk (hSub _ hχ).2)
    · simp only [lowF, List.mem_filterMap] at h2
      obtain ⟨χ, hχ, hif⟩ := h2
      cases χ with
      | var _ => simp at hif
      | bot => simp at hif
      | imp _ _ => simp at hif
      | box m θ =>
        simp only at hif; split_ifs at hif with hc; cases hif
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        have hm := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_false hχ hc.2)
        exact (jSys n).imp_trans hm (JProv_neg_box_to_box hc.1 hk (hSub _ hχ).2)
    · simp only [eqB, List.mem_filterMap] at h3
      obtain ⟨χ, hχ, hif⟩ := h3
      cases χ with
      | var _ => simp at hif
      | bot => simp at hif
      | imp _ _ => simp at hif
      | box m θ =>
        simp only at hif; split_ifs at hif with hc; cases hif
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hmk : m = k := hc.1
        subst hmk
        have hm := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_true hχ hc.2)
        exact (jSys n).imp_trans hm ((jSys n).box_4 hk (hSub _ hχ).2)
    · simp only [eqI, List.mem_filterMap] at h4
      obtain ⟨χ, hχ, hif⟩ := h4
      cases χ with
      | var _ => simp at hif
      | bot => simp at hif
      | imp _ _ => simp at hif
      | box m θ =>
        simp only at hif; split_ifs at hif with hc; cases hif
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hmk : m = k := hc.1; subst hmk
        exact (jSys n).bigConj_mem w.cons.1 (w.lits_mem_true hχ hc.2)
    · simp only [upB, List.mem_flatMap] at h5
      obtain ⟨χ, hχ, hm⟩ := h5
      cases χ with
      | var _ => simp at hm
      | bot => simp at hm
      | imp _ _ => simp at hm
      | box m θ =>
        simp only at hm; split_ifs at hm with hc
        · simp only [List.mem_filterMap, List.mem_range] at hm
          obtain ⟨m', hm', hif⟩ := hm
          split_ifs at hif with hkm; cases hif
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hmk : m = k := hc.1; rw [hmk] at hχ hc
          have hm1 := (jSys n).bigConj_mem w.cons.1 (w.lits_mem_true hχ hc.2)
          exact (jSys n).imp_trans hm1 (.axJ2 k m' θ hkm.le (by omega) (hSub _ hχ).2)
        · simp at hm
  have hΔbox_mod : ∀ α ∈ Δbox, α.allModLE n := fun α hα => ((jSys n).allModLE_of (hΔ_box_prov α hα)).2.2
  let Δ := (.box k ψ) :: ψ.neg :: Δbox
  have hΔ_cons : JCons n Δ := by
    refine ⟨fun χ hχ => by
      rcases List.mem_cons.mp hχ with rfl | h1
      · exact ⟨hk, hψn⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact mNeg_allModLE hψn
        · exact hΔbox_mod χ h2, ?_⟩
    intro hneg
    have hbigΔ := mBigConj_allModLE hΔbox_mod
    have himp : JProv n (.imp (mBigConj Δbox) (.imp (.box k ψ) ψ)) :=
      (jSys n).mp ((jSys n).kalmar (φ := .imp (mBigConj Δ).neg (.imp (mBigConj Δbox) (.imp (.box k ψ) ψ)))
        ⟨mNeg_allModLE (mConj_allModLE ⟨hk, hψn⟩
          (mConj_allModLE (mNeg_allModLE hψn) hbigΔ)),
         hbigΔ, ⟨hk, hψn⟩, hψn⟩ fun v => by
          simp only [Δ, mBigConj, mConj, ModalForm.neg, evalBool]
          cases evalBool v (mBigConj Δbox) <;> cases v (.box k ψ) <;> cases evalBool v ψ <;> simp) hneg
    have hbox_imp := (jSys n).box_mono hk himp
    have hloeb := (jSys n).imp_trans hbox_imp (.axLoeb k ψ hk hψn)
    -- Now prove w.conj ⊢ [k](bigConj Δbox)!
    have hbox_Δ : JProv n (.imp w.conj (.box k (mBigConj Δbox))) := by
      have aux : ∀ L : List ModalForm, (∀ α ∈ L, JProv n (.imp w.conj (.box k α))) →
          JProv n (.imp w.conj (.box k (mBigConj L))) := by
        intro L; induction L with
        | nil =>
          intro _
          have htop : JProv n (.box k mTop) := .nec k hk ((jSys n).kalmar (mTop_allModLE n) fun _ => by
            simp [mTop, ModalForm.neg, evalBool])
          exact (jSys n).mp ((jSys n).axK (.box k mTop) w.conj ⟨hk, mTop_allModLE n⟩
            (mBigConj_allModLE w.cons.1)) htop
        | cons a L ih =>
          intro hL
          have h1 := hL a (List.mem_cons_self ..)
          have h2 := ih fun α hα => hL α (List.mem_cons_of_mem _ hα)
          have ha := ((jSys n).allModLE_of h1).2.2
          have hLb := ((jSys n).allModLE_of h2).2.2
          have hc : JProv n (.imp a (.imp (mBigConj L) (mConj a (mBigConj L)))) :=
            (jSys n).kalmar ⟨ha, hLb, mConj_allModLE ha hLb⟩ fun v => by
              simp [mConj, ModalForm.neg, evalBool]
              cases evalBool v a <;> cases evalBool v (mBigConj L) <;> simp
          have hd := (jSys n).imp_trans ((jSys n).box_mono hk hc)
            (.axDist k (mBigConj L) (mConj a (mBigConj L)) hk hLb (mConj_allModLE ha hLb))
          have hw := mBigConj_allModLE w.cons.1
          exact (jSys n).mp ((jSys n).mp ((jSys n).mp ((jSys n).kalmar (φ := .imp (.imp w.conj (.box k a)) (.imp (.imp w.conj (.box k (mBigConj L))) (.imp (.imp (.box k a) (.imp (.box k (mBigConj L)) (.box k (mConj a (mBigConj L))))) (.imp w.conj (.box k (mConj a (mBigConj L)))))))
            ⟨⟨hw, hk, ha⟩, ⟨hw, hk, hLb⟩,
             ⟨⟨hk, ha⟩, ⟨hk, hLb⟩, hk, mConj_allModLE ha hLb⟩,
             hw, hk, mConj_allModLE ha hLb⟩ fun v => by
              simp only [evalBool]
              cases evalBool v w.conj <;> cases v (.box k a) <;>
                cases v (.box k (mBigConj L)) <;> cases v (.box k (mConj a (mBigConj L))) <;> simp)
            h1) h2) hd
      exact aux Δbox hΔ_box_prov
    have hprov_box : JProv n (.imp w.conj (.box k ψ)) := (jSys n).imp_trans hbox_Δ hloeb
    have hres := w.val_of_imp hψ hprov_box
    rw [hwf] at hres; cases hres
  obtain ⟨v, hv, hvn⟩ := JCons_extend_to_JMCS hSub hΔ_cons
  refine ⟨v, ⟨?_, ?_, ψ, hψ, hwf, hv (.box k ψ) (List.mem_cons_self ..) hψ⟩, ?_⟩
  · intro m hmk θ hθ
    cases hw : w.val (.box m θ) with
    | true =>
      refine hv (.box m θ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)) hθ
      simp only [Δbox, List.mem_append]; left; left; left; left
      simp only [lowT, List.mem_filterMap]; exact ⟨ModalForm.box m θ, hθ, by simp [hmk, hw]⟩
    | false =>
      have hin : (ModalForm.box m θ).neg ∈ Δ := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
        simp only [Δbox, List.mem_append]; left; left; left; right
        simp only [lowF, List.mem_filterMap]; exact ⟨ModalForm.box m θ, hθ, by simp [hmk, hw]⟩))
      cases hv_val : v.val (.box m θ) with
      | false => rfl
      | true =>
        have := hvn (.box m θ) hθ hin; rw [this] at hv_val; cases hv_val
  · intro θ hθ hwt
    refine ⟨hv (.box k θ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
        simp only [Δbox, List.mem_append]; left; left; right
        simp only [eqB, List.mem_filterMap]; exact ⟨ModalForm.box k θ, hθ, by simp [hwt]⟩))) hθ,
      hv θ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
        simp only [Δbox, List.mem_append]; left; right
        simp only [eqI, List.mem_filterMap]; exact ⟨ModalForm.box k θ, hθ, by simp [hwt]⟩))) (filtSub_box_inner hφ hθ),
      fun m hkm hmn hmθ => hv (.box m θ) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
        simp only [Δbox, List.mem_append]; right
        simp only [upB, List.mem_flatMap]; exact ⟨.box k θ, hθ, by
          simp only [hwt, Bool.and_true, decide_true, ite_true, List.mem_filterMap, List.mem_range]
          exact ⟨m, Nat.lt_succ_of_le hmn, by simp [hkm]⟩⟩))) hmθ⟩
  · exact hvn ψ hψ_in (List.mem_cons_of_mem _ (List.mem_cons_self ..))


/-- `JRel` polytransitivity: `w R_j v` and `v R_r z` imply `w R_{min j r} z`. -/
lemma JRel_polytrans {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n)
    {j r : ℕ} (hj : j ≤ n) (hr : r ≤ n) {w v z : JMCS n (filtSub n φ)}
    (h1 : JRel j w v) (h2 : JRel r v z) : JRel (min j r) w z := by
  have hSub := filtSub_allModLE hφ
  refine ⟨?_, ?_, ?_⟩
  · intro m hm ψ hψ
    rw [h2.1 m (lt_of_lt_of_le hm (Nat.min_le_right j r)) ψ hψ,
        h1.1 m (lt_of_lt_of_le hm (Nat.min_le_left j r)) ψ hψ]
  · intro ψ hψ hw
    by_cases hjr : j ≤ r
    · have hmin : min j r = j := Nat.min_eq_left hjr
      rw [hmin] at hψ hw ⊢
      have ⟨hvj, hvψ, hvm⟩ := h1.2.1 ψ hψ hw
      rcases lt_or_eq_of_le hjr with hlt | rfl
      · have hzr_in : ModalForm.box r ψ ∈ filtSub n φ := filtSub_box_up hψ hlt.le hr
        have hvr : v.val (.box r ψ) = true := hvm r hlt hr hzr_in
        have ⟨hzr, hzψ, hzm⟩ := h2.2.1 ψ hzr_in hvr
        refine ⟨by rwa [h2.1 j hlt ψ hψ], hzψ, fun m hjm hmn hmψ => ?_⟩
        by_cases hmr : m < r
        · rw [h2.1 m hmr ψ hmψ]; exact hvm m hjm hmn hmψ
        · rcases lt_or_eq_of_le (Nat.le_of_not_lt hmr) with hgt | rfl
          · exact hzm m hgt hmn hmψ
          · exact hzr
      · exact h2.2.1 ψ hψ hvj
    · have hmin : min j r = r := Nat.min_eq_right (Nat.le_of_not_le hjr)
      have hrj : r < j := Nat.lt_of_not_le hjr
      rw [hmin] at hψ hw ⊢
      have hvr : v.val (.box r ψ) = true := by rwa [h1.1 r hrj ψ hψ]
      exact h2.2.1 ψ hψ hvr
  · by_cases hjr : j ≤ r
    · rw [Nat.min_eq_left hjr]
      obtain ⟨ψ, hψ, hwf, hvt⟩ := h1.2.2
      refine ⟨ψ, hψ, hwf, ?_⟩
      rcases lt_or_eq_of_le hjr with hlt | rfl
      · rwa [h2.1 j hlt ψ hψ]
      · exact (h2.2.1 ψ hψ hvt).1
    · rw [Nat.min_eq_right (Nat.le_of_not_le hjr)]
      have hrj : r < j := Nat.lt_of_not_le hjr
      obtain ⟨ψ, hψ, hvf, hzt⟩ := h2.2.2
      refine ⟨ψ, hψ, ?_, hzt⟩
      rw [← h1.1 r hrj ψ hψ]; exact hvf

/-- Left congruence of `JRel b` when two worlds agree on all `[m]θ` with `m ≤ b`. -/
lemma JRel_congr_left {n : ℕ} {Sub : List ModalForm} {b : ℕ}
    {w w' v : JMCS n Sub}
    (heq : ∀ m ≤ b, ∀ ψ, .box m ψ ∈ Sub → w'.val (.box m ψ) = w.val (.box m ψ))
    (h : JRel b w v) : JRel b w' v :=
  ⟨fun m hm ψ hψ => by rw [h.1 m hm ψ hψ, heq m hm.le ψ hψ],
   fun ψ hψ hw' => h.2.1 ψ hψ (by rwa [← heq b le_rfl ψ hψ]),
   let ⟨ψ, hψ, hwf, hvt⟩ := h.2.2
   ⟨ψ, hψ, by rw [heq b le_rfl ψ hψ]; exact hwf, hvt⟩⟩

/-- Kripke evaluation of a formula on a `J_m`-tree representing top modalities `b, b+1, ..., b+m`. -/
def JTree.evalFrom {m : ℕ} (b : ℕ) (t : JTree m) (val : ℕ → Set t.Node) : ModalForm → Set t.Node
  | .var k => val k
  | .bot => ∅
  | .imp φ ψ => (t.evalFrom b val φ)ᶜ ∪ t.evalFrom b val ψ
  | .box k φ =>
    if hk : b ≤ k ∧ k - b ≤ m then
      {x | ∀ y : t.Node, t.rel ⟨k - b, by omega⟩ x y → y ∈ t.evalFrom b val φ}
    else Set.univ

lemma JTree.evalFrom_zero {n : ℕ} (t : JTree n) (val : ℕ → Set t.Node) (φ : ModalForm) :
    t.evalFrom 0 val φ = t.eval val φ := by
  induction φ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih1 ih2 => simp [evalFrom, eval, ih1, ih2]
  | box k _ ih => by_cases hk : k ≤ n <;> simp [evalFrom, eval, hk, ih]

/-- Good `J_m`-labeling of `t` rooted at `w` representing modalities `b .. n` (`b = n - m`). -/
def IsGoodJLbl {n m : ℕ} (Sub : List ModalForm) (b : ℕ) (hm : b + m = n)
    (w : JMCS n Sub) (t : JTree m) (lbl : t.Node → JMCS n Sub) : Prop :=
  lbl t.root = w ∧
  (∀ x y : t.Node, ∀ j : Fin (m + 1), t.rel j x y → JRel (b + j.1) (lbl x) (lbl y)) ∧
  (∀ x : t.Node, ∀ j : Fin (m + 1), ∀ ψ, .box (b + j.1) ψ ∈ Sub →
    (lbl x).val (.box (b + j.1) ψ) = false →
    ∃ y : t.Node, t.rel j x y ∧ (lbl y).val ψ = false)

/-- Along any `JRel`-labeled `J_m`-tree, `x` and `root` agree on all boxes `< b`. -/
lemma IsGoodJLbl.agree_lt {n m : ℕ} {Sub : List ModalForm} {b : ℕ} {hm : b + m = n}
    {w : JMCS n Sub} {t : JTree m} {lbl : t.Node → JMCS n Sub}
    (hg : IsGoodJLbl Sub b hm w t lbl) (x : t.Node) {r : ℕ} (hr : r < b)
    {ψ : ModalForm} (hψ : .box r ψ ∈ Sub) : (lbl x).val (.box r ψ) = w.val (.box r ψ) := by
  rcases t.root_reach x with rfl | ⟨j, _, hj⟩
  · rw [hg.1]
  · have hrel := hg.2.1 t.root x j hj
    rw [hrel.1 r (by omega) ψ hψ, hg.1]

/-- For a child root `v` with `JRel b w v` and good labeling of `t`, every node `z` has `JRel b w (lbl z)`. -/
lemma IsGoodJLbl.jrel_from_parent {n m : ℕ} {φ : ModalForm} (hφ : φ.allModLE n)
    {b : ℕ} {hm : b + m = n} {w v : JMCS n (filtSub n φ)} (hwv : JRel b w v)
    {t : JTree m} {lbl : t.Node → JMCS n (filtSub n φ)}
    (hg : IsGoodJLbl (filtSub n φ) b hm v t lbl) (z : t.Node) : JRel b w (lbl z) := by
  rcases t.root_reach z with rfl | ⟨j, _, hj⟩
  · rwa [hg.1]
  · have hrel := hg.2.1 t.root z j hj
    rw [hg.1] at hrel
    have hpt := JRel_polytrans hφ (by omega : b ≤ n) (by omega : b + j.1 ≤ n) hwv hrel
    rwa [Nat.min_eq_left (Nat.le_add_right b j.1)] at hpt

/-- Missing `[b]`-boxes of `w` in `Sub`. -/
def missBoxList {n : ℕ} (Sub : List ModalForm) (b : ℕ) (w : JMCS n Sub) : List ModalForm :=
  Sub.filterMap fun χ =>
    match χ with | .box r ψ => if r = b && !w.val χ then some ψ else none | _ => none

lemma mem_missBoxList_iff {n : ℕ} {Sub : List ModalForm} {b : ℕ} {w : JMCS n Sub} {ψ : ModalForm} :
    ψ ∈ missBoxList Sub b w ↔ .box b ψ ∈ Sub ∧ w.val (.box b ψ) = false := by
  simp only [missBoxList, List.mem_filterMap]
  constructor
  · rintro ⟨χ, hχ, hif⟩
    cases χ with
    | var _ => simp at hif
    | bot => simp at hif
    | imp _ _ => simp at hif
    | box r θ =>
      simp only at hif; split_ifs at hif with hc; cases hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨hrb, hvf⟩ := hc; subst hrb; exact ⟨hχ, hvf⟩
  · rintro ⟨hχ, hwf⟩
    exact ⟨ModalForm.box b ψ, hχ, by simp [hwf]⟩

/-- Helper: build a list of good child trees covering every `ψ ∈ L`. -/
lemma buildKidsList {n m : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) {b : ℕ} (hm : b + m = n)
    (w : JMCS n (filtSub n φ)) (L : List ModalForm)
    (hL : ∀ ψ ∈ L, .box b ψ ∈ filtSub n φ ∧ w.val (.box b ψ) = false)
    (mkOne : ∀ ψ, .box b ψ ∈ filtSub n φ → w.val (.box b ψ) = false →
      ∃ (v : JMCS n (filtSub n φ)) (t : JTree m) (lbl : t.Node → JMCS n (filtSub n φ)),
        JRel b w v ∧ v.val ψ = false ∧ IsGoodJLbl (filtSub n φ) b hm v t lbl) :
    ∃ (c : ℕ) (kids : Fin c → JTree m) (klbl : ∀ i : Fin c, (kids i).Node → JMCS n (filtSub n φ)),
      (∀ i : Fin c, ∃ v, JRel b w v ∧ IsGoodJLbl (filtSub n φ) b hm v (kids i) (klbl i)) ∧
      (∀ ψ ∈ L, ∃ i : Fin c, (klbl i (kids i).root).val ψ = false) := by
  induction L with
  | nil => exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ h => nomatch h⟩
  | cons ψ L ih =>
    obtain ⟨hψ_in, hwf⟩ := hL ψ (List.mem_cons_self ..)
    obtain ⟨v, t, lbl, hwv, hvf, hg⟩ := mkOne ψ hψ_in hwf
    obtain ⟨c, kids, klbl, hkids, hcov⟩ := ih (fun θ hθ => hL θ (List.mem_cons_of_mem _ hθ))
    let kids' : Fin (c + 1) → JTree m := fun i =>
      match i with | ⟨0, _⟩ => t | ⟨j + 1, hj⟩ => kids ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    let klbl' : ∀ i : Fin (c + 1), (kids' i).Node → JMCS n (filtSub n φ) := fun i =>
      match i with | ⟨0, _⟩ => lbl | ⟨j + 1, hj⟩ => klbl ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    refine ⟨c + 1, kids', klbl', fun i => ?_, fun θ hθ => ?_⟩
    · rcases i with ⟨iv, hiv⟩; cases iv with
      | zero => exact ⟨v, hwv, hg⟩
      | succ j => exact hkids ⟨j, Nat.lt_of_succ_lt_succ hiv⟩
    · rcases List.mem_cons.mp hθ with rfl | hθ'
      · exact ⟨⟨0, Nat.zero_lt_succ c⟩, by change (lbl t.root).val θ = false; rw [hg.1]; exact hvf⟩
      · obtain ⟨j, hj⟩ := hcov θ hθ'
        exact ⟨j.succ, hj⟩

/-- Build a good `J_m`-tree rooted at `w` for modalities `b .. n` (`b + m = n`). -/
lemma buildJTree_aux {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) :
    ∀ (m : ℕ) (b : ℕ) (hm : b + m = n) (k : ℕ) (w : JMCS n (filtSub n φ)),
      missCard b w ≤ k →
      ∃ (t : JTree m) (lbl : t.Node → JMCS n (filtSub n φ)),
        IsGoodJLbl (filtSub n φ) b hm w t lbl := by
  intro m
  induction m with
  | zero =>
    intro b hm k w hmiss
    induction k generalizing w with
    | zero =>
      refine ⟨.node0 0 (fun i => Fin.elim0 i), fun _ => w, rfl, ?_, ?_⟩
      · intro x y _ h
        cases x with
        | none => cases y with | none => exact False.elim h | some p => exact Fin.elim0 p.1
        | some p => exact Fin.elim0 p.1
      · intro _ j ψ hψ hwf
        have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
        rw [hj0, Nat.add_zero] at hψ hwf
        have hmem : ModalForm.box b ψ ∈ (filtSub n φ).filter (fun χ =>
            match χ with | .box r _ => decide (r = b && !w.val χ) | _ => false) :=
          List.mem_filter.mpr ⟨hψ, by simp [hwf]⟩
        have hpos : 0 < missCard b w := List.length_pos_of_mem hmem
        omega
    | succ k ihk =>
      obtain ⟨c, kids, klbl, hkids, hcov⟩ := buildKidsList hφ hm w (missBoxList (filtSub n φ) b w)
        (fun _ h => mem_missBoxList_iff.mp h) (fun ψ hψ hwf => by
          obtain ⟨v, hwv, hvf⟩ := JMCS_box_exists hφ (by omega) w hψ hwf
          have hlt := missCard_lt_of_JRel hwv
          obtain ⟨t, lbl, hg⟩ := ihk v (by omega)
          exact ⟨v, t, lbl, hwv, hvf, hg⟩)
      let lbl : (JTree.node0 c kids).Node → JMCS n (filtSub n φ) :=
        fun x => match x with | none => w | some ⟨i, a⟩ => klbl i a
      refine ⟨.node0 c kids, lbl, rfl, ?_, ?_⟩
      · intro x y j hxy
        have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
        rw [hj0, Nat.add_zero]
        cases x with
        | none =>
          cases y with
          | none => exact absurd hxy id
          | some p =>
            obtain ⟨v, hwv, hg⟩ := hkids p.1
            exact hg.jrel_from_parent hφ hwv p.2
        | some p =>
          rcases p with ⟨pi, pa⟩
          cases y with
          | none => exact absurd hxy id
          | some q =>
            rcases q with ⟨qi, qa⟩
            obtain ⟨hpi, hpr⟩ := hxy; subst hpi
            obtain ⟨_, _, hg⟩ := hkids pi
            have := hg.2.1 pa qa 0 hpr
            simpa using this
      · intro x j ψ hψ hwf
        have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
        have hj0' : j = 0 := Fin.ext hj0; subst hj0'; simp only [Fin.val_zero, Nat.add_zero] at hψ hwf ⊢
        cases x with
        | none =>
          obtain ⟨i, hi⟩ := hcov ψ (mem_missBoxList_iff.mpr ⟨hψ, hwf⟩)
          exact ⟨some ⟨i, (kids i).root⟩, trivial, hi⟩
        | some p =>
          obtain ⟨_, _, hg⟩ := hkids p.1
          obtain ⟨y, hyr, hyf⟩ := hg.2.2 p.2 0 ψ (by simpa using hψ) (by simpa using hwf)
          exact ⟨some ⟨p.1, y⟩, ⟨rfl, hyr⟩, hyf⟩
  | succ m ih =>
    intro b hm k w hmiss
    induction k generalizing w with
    | zero =>
      have hm' : (b + 1) + m = n := by omega
      obtain ⟨top, tlbl, htop⟩ := ih (b + 1) hm' (missCard (b + 1) w) w le_rfl
      let lbl : (JTree.node top 0 (fun i => Fin.elim0 i)).Node → JMCS n (filtSub n φ) :=
        fun x => match x with | Sum.inl a => tlbl a | Sum.inr ⟨i, _⟩ => Fin.elim0 i
      refine ⟨.node top 0 (fun i => Fin.elim0 i), lbl, by change tlbl top.root = w; exact htop.1, ?_, ?_⟩
      · intro x y j hxy
        cases x with
        | inl a =>
          cases y with
          | inl a' =>
            cases j using Fin.cases with
            | zero => exact False.elim (JTree.rel_zero_inl_inl top _ a a' hxy)
            | succ j' =>
              have hrel := (JTree.rel_succ_inl ..).mp hxy
              have := htop.2.1 a a' j' hrel
              have heq : b + 1 + j'.1 = b + (j'.1 + 1) := by omega
              rwa [heq] at this
          | inr p => exact Fin.elim0 p.1
        | inr p => exact Fin.elim0 p.1
      · intro x j ψ hψ hwf
        cases x with
        | inl a =>
          cases j with | mk jv hjv =>
          cases jv with
          | zero =>
            simp only [Fin.val_zero, Nat.add_zero] at hψ hwf
            have hwa : w.val (.box b ψ) = false := by
              rw [← htop.agree_lt a (Nat.lt_succ_self b) hψ]; exact hwf
            have hmem : ModalForm.box b ψ ∈ (filtSub n φ).filter (fun χ =>
                match χ with | .box r _ => decide (r = b && !w.val χ) | _ => false) :=
              List.mem_filter.mpr ⟨hψ, by simp [hwa]⟩
            have hpos : 0 < missCard b w := List.length_pos_of_mem hmem
            omega
          | succ j' =>
            have heq : b + 1 + j' = b + (j' + 1) := by omega
            obtain ⟨y, hyr, hyf⟩ := htop.2.2 a ⟨j', by omega⟩ ψ (by rwa [heq]) (by rwa [heq])
            exact ⟨Sum.inl y, (JTree.rel_succ_inl ..).mpr hyr, hyf⟩
        | inr p => exact Fin.elim0 p.1
    | succ k ihk =>
      have hm' : (b + 1) + m = n := by omega
      obtain ⟨top, tlbl, htop⟩ := ih (b + 1) hm' (missCard (b + 1) w) w le_rfl
      obtain ⟨c, kids, klbl, hkids, hcov⟩ := buildKidsList hφ hm w (missBoxList (filtSub n φ) b w)
        (fun _ h => mem_missBoxList_iff.mp h) (fun ψ hψ hwf => by
          obtain ⟨v, hwv, hvf⟩ := JMCS_box_exists hφ (by omega) w hψ hwf
          have hlt := missCard_lt_of_JRel hwv
          obtain ⟨t, lbl, hg⟩ := ihk v (by omega)
          exact ⟨v, t, lbl, hwv, hvf, hg⟩)
      let lbl : (JTree.node top c kids).Node → JMCS n (filtSub n φ) :=
        fun x => match x with | Sum.inl a => tlbl a | Sum.inr ⟨i, z⟩ => klbl i z
      refine ⟨.node top c kids, lbl, by change tlbl top.root = w; exact htop.1, ?_, ?_⟩
      · intro x y j hxy
        cases x with
        | inl a =>
          cases y with
          | inl a' =>
            cases j using Fin.cases with
            | zero => exact False.elim (JTree.rel_zero_inl_inl top _ a a' hxy)
            | succ j' =>
              have hrel := (JTree.rel_succ_inl ..).mp hxy
              have := htop.2.1 a a' j' hrel
              have heq : b + 1 + j'.1 = b + (j'.1 + 1) := by omega
              rwa [heq] at this
          | inr p =>
            cases j using Fin.cases with
            | zero =>
              simp only [Fin.val_zero, Nat.add_zero]
              obtain ⟨v, hwv, hg⟩ := hkids p.1
              have hrel : JRel b w (klbl p.1 p.2) := hg.jrel_from_parent hφ hwv p.2
              exact JRel_congr_left (fun r hr ψ hψ => htop.agree_lt a (by omega) hψ) hrel
            | succ j' => exact False.elim (JTree.rel_succ_inl_inr top _ j' a p hxy)
        | inr p =>
          cases y with
          | inl _ => cases j using Fin.cases with
            | zero => exact False.elim (JTree.rel_zero_inr_inl top _ p _ hxy)
            | succ _ => exact False.elim (JTree.rel_succ_inr_inl top _ _ p _ hxy)
          | inr q =>
            rcases p with ⟨pi, pa⟩; rcases q with ⟨qi, qa⟩
            obtain ⟨hpi, hpr⟩ := (JTree.rel_inr_inr ..).mp hxy; subst hpi
            obtain ⟨_, _, hg⟩ := hkids pi
            exact hg.2.1 pa qa j hpr
      · intro x j ψ hψ hwf
        cases x with
        | inl a =>
          cases j with | mk jv hjv =>
          cases jv with
          | zero =>
            simp only [Fin.val_zero, Nat.add_zero] at hψ hwf
            have hwa : w.val (.box b ψ) = false := by
              rw [← htop.agree_lt a (Nat.lt_succ_self b) hψ]; exact hwf
            obtain ⟨i, hi⟩ := hcov ψ (mem_missBoxList_iff.mpr ⟨hψ, hwa⟩)
            exact ⟨Sum.inr ⟨i, (kids i).root⟩, trivial, hi⟩
          | succ j' =>
            have heq : b + 1 + j' = b + (j' + 1) := by omega
            obtain ⟨y, hyr, hyf⟩ := htop.2.2 a ⟨j', by omega⟩ ψ (by rwa [heq]) (by rwa [heq])
            exact ⟨Sum.inl y, (JTree.rel_succ_inl ..).mpr hyr, hyf⟩
        | inr p =>
          rcases p with ⟨pi, pa⟩
          obtain ⟨_, _, hg⟩ := hkids pi
          obtain ⟨y, hyr, hyf⟩ := hg.2.2 pa j ψ hψ hwf
          exact ⟨Sum.inr ⟨pi, y⟩, (JTree.rel_inr_inr ..).mpr ⟨rfl, hyr⟩, hyf⟩

/-- Truth lemma on any good `J_n`-tree. -/
lemma IsGoodJLbl.truth {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n)
    {w : JMCS n (filtSub n φ)} {t : JTree n} {lbl : t.Node → JMCS n (filtSub n φ)}
    (hg : IsGoodJLbl (filtSub n φ) 0 (Nat.zero_add n) w t lbl) :
    ∀ {χ : ModalForm}, χ ∈ filtSub n φ → ∀ x : t.Node,
      x ∈ t.eval (fun p => {y | (lbl y).val (.var p) = true}) χ ↔ (lbl x).val χ = true := by
  intro χ
  induction χ with
  | var p => intro _ x; simp [JTree.eval]
  | bot => intro hχ x; simp [JTree.eval, JMCS.val_bot (filtSub_allModLE hφ) (lbl x) (h := hχ)]
  | imp α β ih1 ih2 =>
    intro hχ x
    obtain ⟨ha, hb⟩ := filtSub_imp_mem hφ hχ
    simp only [JTree.eval, Set.mem_union, Set.mem_compl_iff, ih1 ha x, ih2 hb x,
      JMCS.val_imp (filtSub_allModLE hφ) (lbl x) hχ ha hb]
    tauto
  | box j ψ ih =>
    intro hχ x
    have hjn : j ≤ n := (filtSub_allModLE hφ _ hχ).1
    have hψ_in : ψ ∈ filtSub n φ := filtSub_box_inner hφ hχ
    simp only [JTree.eval, dif_pos hjn, Set.mem_ofPred_eq]
    constructor
    · intro h
      cases hv : (lbl x).val (.box j ψ) with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨y, hyr, hyf⟩ := hg.2.2 x ⟨j, Nat.lt_succ_of_le hjn⟩ ψ (by simpa using hχ) (by simpa using hv)
        have hyt := (ih hψ_in y).mp (h y hyr)
        rw [hyf] at hyt; cases hyt
    · intro hv y hyr
      have hrel := hg.2.1 x y ⟨j, Nat.lt_succ_of_le hjn⟩ hyr
      have hψt := (hrel.2.1 ψ (by simpa using hχ) (by simpa using hv)).2.1
      exact (ih hψ_in y).mpr hψt

/-- Proposition 5.1 (`jlem`): `J_n` is complete with respect to finite `J_n`-trees. -/
theorem JProv_complete_root {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) (hnp : ¬ JProv n φ) :
    ∃ (t : JTree n) (val : ℕ → Set t.Node), t.root ∉ t.eval val φ := by
  have hcons : JCons n [φ.neg] := by
    refine ⟨fun χ hχ => by simp at hχ; subst hχ; exact mNeg_allModLE hφ, fun hneg => hnp ?_⟩
    exact (jSys n).mp ((jSys n).kalmar (φ := .imp (mBigConj [φ.neg]).neg φ)
      ⟨mNeg_allModLE (mConj_allModLE (mNeg_allModLE hφ) (mTop_allModLE n)), hφ⟩
      fun v => by simp only [mBigConj, mConj, ModalForm.neg, mTop, evalBool]; cases evalBool v φ <;> simp) hneg
  obtain ⟨w₀, _, hw₀f⟩ := JCons_extend_to_JMCS (filtSub_allModLE hφ) hcons
  have hφ_in : φ ∈ filtSub n φ := self_mem_filtSub hφ
  have hf : w₀.val φ = false := hw₀f φ hφ_in (List.mem_cons_self ..)
  obtain ⟨t, lbl, hg⟩ := buildJTree_aux hφ n 0 (Nat.zero_add n) (missCard 0 w₀) w₀ le_rfl
  refine ⟨t, fun p => {x | (lbl x).val (.var p) = true}, fun hmem => ?_⟩
  have ht := (hg.truth hφ hφ_in t.root).mp hmem
  rw [hg.1, hf] at ht; cases ht

theorem JProv_complete {n : ℕ} {φ : ModalForm} (hφ : φ.allModLE n) (hnp : ¬ JProv n φ) :
    ∃ t : JTree n, ¬ t.valid φ := by
  have hcons : JCons n [φ.neg] := by
    refine ⟨fun χ hχ => by simp at hχ; subst hχ; exact mNeg_allModLE hφ, fun hneg => hnp ?_⟩
    exact (jSys n).mp ((jSys n).kalmar (φ := .imp (mBigConj [φ.neg]).neg φ)
      ⟨mNeg_allModLE (mConj_allModLE (mNeg_allModLE hφ) (mTop_allModLE n)), hφ⟩
      fun v => by simp only [mBigConj, mConj, ModalForm.neg, mTop, evalBool]; cases evalBool v φ <;> simp) hneg
  obtain ⟨w₀, _, hw₀f⟩ := JCons_extend_to_JMCS (filtSub_allModLE hφ) hcons
  have hφ_in : φ ∈ filtSub n φ := self_mem_filtSub hφ
  have hf : w₀.val φ = false := hw₀f φ hφ_in (List.mem_cons_self ..)
  obtain ⟨t, lbl, hg⟩ := buildJTree_aux hφ n 0 (Nat.zero_add n) (missCard 0 w₀) w₀ le_rfl
  refine ⟨t, fun hv => ?_⟩
  have hev := Set.ext_iff.mp (hv (fun p => {x | (lbl x).val (.var p) = true})) t.root
  have ht := (hg.truth hφ hφ_in t.root).mp (hev.mpr trivial)
  rw [hg.1, hf] at ht; cases ht

/-! ### Part 5a: General `J_n`-morphisms, Lemma 8.1 (`l:j34`), and Theorem 1 (`t:main-1`) -/

/-- A `J_n`-morphism from a polytopological space `(X, τ)` to a `J_n`-tree `t`. -/
structure IsJnMorphism {n : ℕ} {X : Type*} (τ : ℕ → TopologicalSpace X) (t : JTree n)
    (f : X → t.Node) : Prop where
  j1 : ∀ A : Set t.Node, boxOp (τ n) (f ⁻¹' A) = f ⁻¹' (boxOp (t.upsetTop ⟨n, Nat.lt_succ_self n⟩) A)
  j2 : ∀ k : Fin (n + 1), ∀ U : Set X, (τ k.1).IsOpen U → (t.upsetTop k).IsOpen (f '' U)
  j3 : ∀ k : ℕ, k < n → ∀ w : t.Node, t.isHRoot (k + 1) w →
    (τ k).IsOpen (f ⁻¹' {u | t.relStar k w u}) ∧
    (τ k).IsOpen (f ⁻¹' {u | u = w ∨ t.relStar k w u})
  j4 : ∀ k : ℕ, k < n → ∀ w : t.Node, t.isHRoot (k + 1) w →
    ∀ x : X, f x = w → ∃ U : Set X, (τ k).IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = w → y = x

/-- Criterion for `j1`: open + continuous + pointwise discrete implies exact `boxOp` commutation. -/
lemma boxOp_preimage_of_dmap {X Y : Type*} {τ : TopologicalSpace X} {σ : TopologicalSpace Y}
    {f : X → Y}
    (hopen : ∀ U : Set X, τ.IsOpen U → σ.IsOpen (f '' U))
    (hcont : ∀ V : Set Y, σ.IsOpen V → τ.IsOpen (f ⁻¹' V))
    (hdisc : ∀ x : X, ∃ V : Set X, τ.IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, f y = f x → y = x)
    (A : Set Y) : boxOp τ (f ⁻¹' A) = f ⁻¹' (boxOp σ A) := by
  ext x; simp only [mem_boxOp_iff, Set.mem_preimage]; constructor
  · rintro ⟨U, hU, hxU, hsub⟩
    refine ⟨f '' U, hopen U hU, ⟨x, hxU, rfl⟩, ?_⟩
    rintro _ ⟨y, hyU, rfl⟩ hne
    exact hsub y hyU (fun heq => hne (congrArg f heq))
  · rintro ⟨W, hW, hxW, hsub⟩
    obtain ⟨V, hV, hxV, hVdisc⟩ := hdisc x
    refine ⟨f ⁻¹' W ∩ V, τ.isOpen_inter _ _ (hcont W hW) hV, ⟨hxW, hxV⟩, ?_⟩
    rintro y ⟨hyW, hyV⟩ hne
    exact hsub (f y) hyW (fun heq => hne (hVdisc y hyV heq))

/-- Lemma 8.1 (`l:j34`): `f⁻¹(R_k^*(w) ∪ {w}) ⊆ d̃_k(f⁻¹(R_k^*(w)))`. -/
lemma j34_lemma {n : ℕ} {X : Type*} {τ : ℕ → TopologicalSpace X} {t : JTree n}
    {f : X → t.Node} (hf : IsJnMorphism τ t f) {k : ℕ} (hk : k < n)
    {w : t.Node} (hw : t.isHRoot (k + 1) w) :
    f ⁻¹' {u | u = w ∨ t.relStar k w u} ⊆ boxOp (τ k) (f ⁻¹' {u | t.relStar k w u}) := by
  intro a ha
  obtain ⟨hO1, hO2⟩ := hf.j3 k hk w hw
  rw [mem_boxOp_iff]
  rcases ha with rfl_eq | hstar
  · obtain ⟨Va, hVa, haVa, hdisc⟩ := hf.j4 k hk w hw a rfl_eq
    refine ⟨Va ∩ f ⁻¹' {u | u = w ∨ t.relStar k w u},
      (τ k).isOpen_inter _ _ hVa hO2, ⟨haVa, Or.inl rfl_eq⟩, ?_⟩
    rintro y ⟨hyV, hyU⟩ hne
    rcases hyU with hyw | hys
    · exact absurd (hdisc y hyV hyw) hne
    · exact hys
  · refine ⟨f ⁻¹' {u | t.relStar k w u}, hO1, hstar, fun _ hy _ => hy⟩

lemma mem_mBoxSubs_of_subforms {m : ℕ} {ψ φ : ModalForm} (h : .box m ψ ∈ mSubforms φ) :
    (m, ψ) ∈ mBoxSubs φ := by
  induction φ with
  | var _ => simp [mSubforms] at h
  | bot => simp [mSubforms] at h
  | imp _ _ ih1 ih2 =>
    simp only [mSubforms, List.mem_cons, List.mem_append] at h
    rcases h with heq | h1 | h2
    · cases heq
    · simp only [mBoxSubs, List.mem_append]; exact Or.inl (ih1 h1)
    · simp only [mBoxSubs, List.mem_append]; exact Or.inr (ih2 h2)
  | box _ _ ih =>
    simp only [mSubforms, List.mem_cons] at h
    rcases h with heq | h1
    · cases heq; simp [mBoxSubs]
    · simp only [mBoxSubs, List.mem_cons]; exact Or.inr (ih h1)

lemma MList_imp_mem {n m k : ℕ} {φ ψ : ModalForm}
    (hsub : .box m ψ ∈ mSubforms φ) (hmk : m < k) (hkn : k ≤ n) :
    .imp (.box m ψ) (.box k ψ) ∈ MList n φ := by
  simp only [MList, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  exact ⟨(m, ψ), mem_mBoxSubs_of_subforms hsub, k, Nat.lt_succ_of_le hkn, by simp [hmk]⟩

/-- Lemma 8.2: On any `J_n`-tree with surjective `J_n`-morphism `f : X → t`,
if `t.root ∈ eval val (M⁺ φ)`, then `f⁻¹(eval val θ) = eval (f⁻¹ ∘ val) θ` for all `θ ∈ mSubforms φ`. -/
lemma jMorph_truth_lemma {n : ℕ} {X : Type*} {τ : ℕ → TopologicalSpace X} {t : JTree n}
    {f : X → t.Node} (hf : IsJnMorphism τ t f) (hsurj : Function.Surjective f)
    {φ : ModalForm} (hφ : φ.allModLE n) (val : ℕ → Set t.Node)
    (hMp : t.root ∈ t.eval val (MPlusForm n φ)) :
    ∀ {θ : ModalForm}, θ ∈ mSubforms φ →
      θ.eval (fun m => if m ≤ n then τ m else ⊤) (fun p => f ⁻¹' val p) = f ⁻¹' t.eval val θ := by
  have hmem_big : ∀ {u : t.Node} (L : List ModalForm), ∀ α ∈ L,
      u ∈ t.eval val (mBigConj L) → u ∈ t.eval val α := by
    intro u L; induction L with
    | nil => intro _ h; cases h
    | cons a L ih =>
      intro α hα hr
      simp only [mBigConj, mConj, ModalForm.neg, JTree.eval, Set.mem_union,
        Set.mem_compl_iff, Set.mem_empty_iff_false, or_false, not_or, not_not] at hr
      rcases List.mem_cons.mp hα with rfl | hα'
      · exact hr.1
      · exact ih α hα' hr.2
  have hM_all : ∀ u : t.Node, u ∈ t.eval val (MForm n φ) := by
    intro u
    simp only [MPlusForm, mConj, ModalForm.neg, JTree.eval, Set.mem_union,
      Set.mem_compl_iff, Set.mem_empty_iff_false, or_false, not_or, not_not] at hMp
    rcases t.root_reach u with rfl | ⟨j, _, hj⟩
    · exact hMp.1
    · have hjm := hmem_big _ (.box j.1 (MForm n φ))
        (List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩) hMp.2
      simp only [JTree.eval, dif_pos (Nat.le_of_lt_succ j.2), Set.mem_ofPred_eq] at hjm
      exact hjm u hj
  have hM_step : ∀ {u : t.Node} {k k' : ℕ} {ψ : ModalForm},
      .box k ψ ∈ mSubforms φ → k < k' → k' ≤ n →
      u ∈ t.eval val (.box k ψ) → u ∈ t.eval val (.box k' ψ) := by
    intro u k k' ψ hsub hkk' hk'n hku
    have himp := hmem_big _ (.imp (.box k ψ) (.box k' ψ)) (MList_imp_mem hsub hkk' hk'n) (hM_all u)
    simp only [JTree.eval, Set.mem_union, Set.mem_compl_iff] at himp
    exact himp.resolve_left (not_not.mpr hku)
  intro θ
  induction θ with
  | var _ => intro _; rfl
  | bot => intro _; rfl
  | imp α β ih1 ih2 =>
    intro hθ
    simp only [ModalForm.eval, JTree.eval, ih1 (mSubforms_imp_l hθ),
      ih2 (mSubforms_imp_r hθ), Set.preimage_union, Set.preimage_compl]
  | box k ψ ih =>
    intro hθ
    have hkn : k ≤ n := (mSubforms_allModLE hφ _ hθ).1
    have hψ_sub : ψ ∈ mSubforms φ := mSubforms_box hθ
    simp only [ModalForm.eval, if_pos hkn, ih hψ_sub]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [hf.j1]
      simp only [JTree.eval, dif_pos le_rfl, t.boxOp_upsetTop]
    · ext x; simp only [Set.mem_preimage, JTree.eval, dif_pos hkn, Set.mem_ofPred_eq]; constructor
      · intro hx u hrel
        rw [mem_boxOp_iff] at hx
        obtain ⟨U, hU, hxU, hsub⟩ := hx
        have hopen := hf.j2 ⟨k, Nat.lt_succ_of_le hkn⟩ U hU
        obtain ⟨y, hyU, hyu⟩ := hopen (f x) ⟨x, hxU, rfl⟩ u hrel
        have hne : y ≠ x := fun heq => t.rel_irrefl ⟨k, Nat.lt_succ_of_le hkn⟩ (f x) (by rw [← hyu, heq] at hrel; exact hrel)
        have hmem := hsub y hyU hne
        rwa [Set.mem_preimage, hyu] at hmem
      · intro hfx
        obtain ⟨v, hv_root, hv_reach, hv_eq⟩ := t.exists_hRoot (Nat.succ_le_succ (Nat.zero_le k)) hlt (f x)
        have hvk : v ∈ t.eval val (.box k ψ) := by
          simp only [JTree.eval, dif_pos hkn, Set.mem_ofPred_eq]
          intro u hrel
          exact hfx u ((hv_eq ⟨k, Nat.lt_succ_of_le hkn⟩ (Nat.lt_succ_self k) u).mp hrel)
        have hstar_sub : {u | t.relStar k v u} ⊆ t.eval val ψ := by
          rintro u ⟨j, hkj, hju⟩
          rcases eq_or_lt_of_le hkj with heqk | hkj_lt
          · have hjk : j = ⟨k, Nat.lt_succ_of_le hkn⟩ := Fin.ext heqk.symm
            rw [hjk] at hju
            exact hfx u ((hv_eq ⟨k, Nat.lt_succ_of_le hkn⟩ (Nat.lt_succ_self k) u).mp hju)
          · have hvk' := hM_step hθ hkj_lt (Nat.le_of_lt_succ j.2) hvk
            simp only [JTree.eval, dif_pos (Nat.le_of_lt_succ j.2), Set.mem_ofPred_eq] at hvk'
            exact hvk' u hju
        have hx_in : x ∈ f ⁻¹' {u | u = v ∨ t.relStar k v u} := by
          rcases hv_reach with heq | ⟨j, hj, hjr⟩
          · exact Or.inl heq.symm
          · exact Or.inr ⟨j, Nat.le_of_succ_le hj, hjr⟩
        have hbox_sub := j34_lemma hf hlt hv_root hx_in
        rw [mem_boxOp_iff] at hbox_sub ⊢
        obtain ⟨U, hU, hxU, hsub⟩ := hbox_sub
        exact ⟨U, hU, hxU, fun y hy hne => hstar_sub (hsub y hy hne)⟩

/-- Theorem 1 (`t:main-1`): if `f : (X, τ) → t` is a surjective `J_n`-morphism, then
`M⁺(φ) → φ` holds at `t.root` whenever `φ` holds under the pulled-back valuation. -/
theorem t_main_1 {n : ℕ} {X : Type*} {τ : ℕ → TopologicalSpace X} {t : JTree n}
    {f : X → t.Node} (hf : IsJnMorphism τ t f) (hsurj : Function.Surjective f)
    {φ : ModalForm} (hφ : φ.allModLE n) (val : ℕ → Set t.Node)
    (hvalid : φ.eval (fun m => if m ≤ n then τ m else ⊤) (fun p => f ⁻¹' val p) = Set.univ)
    (hMp : t.root ∈ t.eval val (MPlusForm n φ)) :
    t.root ∈ t.eval val φ := by
  obtain ⟨x, hx⟩ := hsurj t.root
  have htr := jMorph_truth_lemma hf hsurj hφ val hMp (mSelf_mem_subforms φ)
  have hx_mem : x ∈ f ⁻¹' t.eval val φ := by
    rw [← htr, hvalid]; trivial
  rwa [Set.mem_preimage, hx] at hx_mem

/-! ### Part 5b: Ordinal intervals `[1, lam]`, `HSet` closure helpers, and `lastExp` lemmas -/

/-- Closed ordinal interval `[1, lam]`. -/
abbrev IntSeg (lam : Ordinal.{u}) := {α : Ordinal.{u} // 1 ≤ α ∧ α ≤ lam}

private lemma ord_lt_add_one_of_le {a b : Ordinal.{u}} (h : a ≤ b) : a < b + 1 :=
  lt_of_le_of_lt h (lt_add_one b)

private lemma ord_le_of_lt_add_one {a b : Ordinal.{u}} (h : a < b + 1) : a ≤ b := by
  simpa using h

private lemma HSet_zero_iff {Ω : Ordinal.{u}} {S : Set (Ordinal.{u})} :
    S ∈ HSet 0 Ω ↔ S ∈ H0 Ω := by
  constructor
  · rintro ⟨k, F, hF, rfl⟩
    induction k with
    | zero => simpa using H0_empty Ω
    | succ k ih =>
      have heq : (⋃ i : Fin (k + 1), F i) = F 0 ∪ ⋃ i : Fin k, F i.succ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩; cases i using Fin.cases with
          | zero => exact Or.inl hi
          | succ j => exact Or.inr ⟨j, hi⟩
        · rintro (h0 | ⟨j, hj⟩)
          · exact ⟨0, h0⟩
          · exact ⟨j.succ, hj⟩
      rw [heq]; exact H0_union (hF 0) (ih (fun j => F j.succ) (fun j => hF j.succ))
  · intro hS; exact ⟨1, fun _ => S, fun _ => hS, by ext x; simp⟩

/-- Icard's topology `ϑ_k` restricted to `[1, lam]` (via `[1, lam] ↪ [0, lam + 1)`). -/
def intTop (k : ℕ) (lam : Ordinal.{u}) : TopologicalSpace (IntSeg lam) :=
  TopologicalSpace.induced
    (fun x : IntSeg lam => (⟨x.1, ord_lt_add_one_of_le x.2.2⟩ : OrdSeg (lam + 1)))
    (icardTop k (lam + 1))

lemma intTop_mono {m k : ℕ} (h : m ≤ k) (lam : Ordinal.{u}) :
    intTop k lam ≤ intTop m lam :=
  fun _ ⟨V, hV, hVU⟩ => ⟨V, icardTop_mono h (lam + 1) _ hV, hVU⟩

lemma isOpen_intTop_empty (k : ℕ) (lam : Ordinal.{u}) :
    (intTop k lam).IsOpen ∅ :=
  ⟨∅, isOpen_empty_icardTop k (lam + 1), rfl⟩

lemma isOpen_intTop_union {k : ℕ} {lam : Ordinal.{u}} {U V : Set (IntSeg lam)}
    (hU : (intTop k lam).IsOpen U) (hV : (intTop k lam).IsOpen V) :
    (intTop k lam).IsOpen (U ∪ V) := by
  have heq : U ∪ V = ⋃₀ ({U, V} : Set (Set (IntSeg lam))) := by ext x; simp
  rw [heq]; exact (intTop k lam).isOpen_sUnion _ (by rintro _ (rfl | rfl); exact hU; exact hV)

lemma isOpen_intTop_Ioi (k : ℕ) (lam a : Ordinal.{u}) :
    (intTop k lam).IsOpen {x : IntSeg lam | a < x.1} :=
  ⟨{y | a < y.1}, isOpen_Ioi_icardTop k (lam + 1) a, rfl⟩

lemma isOpen_intTop_Iio (k : ℕ) (lam b : Ordinal.{u}) :
    (intTop k lam).IsOpen {x : IntSeg lam | x.1 < b} :=
  ⟨{y | y.1 < b}, isOpen_Iio_icardTop k (lam + 1) b, rfl⟩

lemma isOpen_intTop_Iic (k : ℕ) (lam b : Ordinal.{u}) :
    (intTop k lam).IsOpen {x : IntSeg lam | x.1 ≤ b} :=
  ⟨{y | y.1 ≤ b}, isOpen_Iic_icardTop k (lam + 1) b, rfl⟩

lemma isOpen_intTop_Ioc (k : ℕ) (lam a b : Ordinal.{u}) :
    (intTop k lam).IsOpen {x : IntSeg lam | a < x.1 ∧ x.1 ≤ b} :=
  (intTop k lam).isOpen_inter _ _ (isOpen_intTop_Ioi k lam a) (isOpen_intTop_Iic k lam b)

lemma isOpen_intTop_singleton_succ (k : ℕ) (lam a : Ordinal.{u}) :
    (intTop k lam).IsOpen {x : IntSeg lam | x.1 = a + 1} :=
  ⟨{y | y.1 = a + 1}, isOpen_singleton_succ_icardTop k (lam + 1) a, rfl⟩

lemma isOpen_intTop_U {m k : ℕ} (h : m ≤ k) (lam β : Ordinal.{u}) :
    (intTop k lam).IsOpen {x : IntSeg lam | β < lastExp^[m] x.1} :=
  ⟨{y | β < lastExp^[m] y.1}, isOpen_U_icardTop h (lam + 1) β, rfl⟩

lemma isOpen_intTop_iff {k : ℕ} {lam : Ordinal.{u}} {U : Set (IntSeg lam)} :
    (intTop k lam).IsOpen U ↔
    ∀ x ∈ U, ∃ (b : Ordinal.{u}) (c : Fin k → Ordinal.{u}),
      b < x.1 ∧ (∀ m : Fin k, lastExp^[m.1 + 1] x.1 = 0 ∨ c m < lastExp^[m.1 + 1] x.1) ∧
      ∀ y : IntSeg lam, b < y.1 → y.1 ≤ x.1 →
        (∀ m : Fin k, lastExp^[m.1 + 1] x.1 = 0 ∨ c m < lastExp^[m.1 + 1] y.1) → y ∈ U := by
  constructor
  · rintro ⟨V, hV, rfl⟩ x hx
    have hne0 : x.1 ≠ 0 := (lt_of_lt_of_le zero_lt_one x.2.1).ne'
    obtain ⟨b, c, hb, hc, hsub⟩ := (isOpen_icardTop_iff.mp hV ⟨x.1, ord_lt_add_one_of_le x.2.2⟩ hx).resolve_left hne0
    exact ⟨b, c, hb, hc, fun y h1 h2 h3 => hsub ⟨h1, h2, h3⟩⟩
  · intro h
    have : U = ⋃ x : {z : IntSeg lam // z ∈ U},
        {y : IntSeg lam | (h x.1 x.2).choose < y.1 ∧ y.1 ≤ x.1.1 ∧
          ∀ m : Fin k, lastExp^[m.1 + 1] x.1.1 = 0 ∨ (h x.1 x.2).choose_spec.choose m < lastExp^[m.1 + 1] y.1} := by
      ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
      · intro hy
        exact ⟨⟨y, hy⟩, (h y hy).choose_spec.choose_spec.1, le_rfl,
          (h y hy).choose_spec.choose_spec.2.1⟩
      · rintro ⟨x, h1, h2, h3⟩
        exact (h x.1 x.2).choose_spec.choose_spec.2.2 y h1 h2 h3
    rw [this]
    refine (intTop k lam).isOpen_sUnion _ ?_
    rintro _ ⟨x, rfl⟩
    set b := (h x.1 x.2).choose
    set c := (h x.1 x.2).choose_spec.choose
    have hIoc := isOpen_intTop_Ioc k lam b x.1.1
    have hfin : ∀ r : ℕ, r ≤ k →
        (intTop k lam).IsOpen {y : IntSeg lam | ∀ m : Fin k, m.1 < r →
          lastExp^[m.1 + 1] x.1.1 = 0 ∨ c m < lastExp^[m.1 + 1] y.1} := by
      intro r; induction r with
      | zero => intro _; convert (intTop k lam).isOpen_univ; ext y; simp
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 : (intTop k lam).IsOpen {y : IntSeg lam |
            lastExp^[r + 1] x.1.1 = 0 ∨ c ⟨r, hr⟩ < lastExp^[r + 1] y.1} := by
          by_cases h0 : lastExp^[r + 1] x.1.1 = 0
          · convert (intTop k lam).isOpen_univ; ext y; simp only [Set.mem_ofPred_eq, h0, true_or, Set.mem_univ]
          · convert isOpen_intTop_U hr lam (c ⟨r, hr⟩) using 1
            ext y; simp only [Set.mem_ofPred_eq, h0, false_or]
        convert (intTop k lam).isOpen_inter _ _ h1 h2 using 1
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; constructor
        · intro hall; exact ⟨fun m hm => hall m (by omega), hall ⟨r, hr⟩ (Nat.lt_succ_self r)⟩
        · rintro ⟨hl, hlast⟩ m hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
          · exact hl m hlt
          · have : m = ⟨r, hr⟩ := Fin.ext heq; subst this; exact hlast
    have heq_set : {y : IntSeg lam | b < y.1 ∧ y.1 ≤ x.1.1 ∧ ∀ m : Fin k, lastExp^[m.1 + 1] x.1.1 = 0 ∨ c m < lastExp^[m.1 + 1] y.1} =
        {y : IntSeg lam | b < y.1 ∧ y.1 ≤ x.1.1} ∩ {y : IntSeg lam | ∀ m : Fin k, m.1 < k → lastExp^[m.1 + 1] x.1.1 = 0 ∨ c m < lastExp^[m.1 + 1] y.1} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun m _ => h3 m⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun m => h3 m m.2⟩⟩
    dsimp only; rw [heq_set]; exact (intTop k lam).isOpen_inter _ _ hIoc (hfin k le_rfl)

lemma isOpen_intTop_iUnion {k : ℕ} {lam : Ordinal.{u}} {ι : Type*} {F : ι → Set (IntSeg lam)}
    (hF : ∀ i, (intTop k lam).IsOpen (F i)) : (intTop k lam).IsOpen (⋃ i, F i) := by
  have : (⋃ i, F i) = ⋃₀ Set.range F := by ext x; simp
  rw [this]; exact (intTop k lam).isOpen_sUnion _ (by rintro _ ⟨i, rfl⟩; exact hF i)

/-- A suitable `J_n`-morphism on `[1, lam]`. -/
def fiberSet {α : Type*} (lam : Ordinal.{u}) (f : IntSeg lam → α) (w : α) : Set (Ordinal.{u}) :=
  {x | ∃ h : 1 ≤ x ∧ x ≤ lam, f ⟨x, h⟩ = w}

structure IsSuitable {n : ℕ} (lam : Ordinal.{u}) (t : JTree n) (f : IntSeg lam → t.Node) : Prop where
  morph : IsJnMorphism (fun k => intTop k lam) t f
  surj : Function.Surjective f
  root_eq : ∀ x : IntSeg lam, f x = t.root ↔ x.1 = lam
  alg : ∀ w : t.Node, fiberSet lam f w ∈ HSet n lam
  cont_top : ∀ V : Set t.Node, (t.upsetTop ⟨n, Nat.lt_succ_self n⟩).IsOpen V →
    (intTop n lam).IsOpen (f ⁻¹' V)
  pwDisc_top : ∀ x : IntSeg lam, ∃ U : Set (IntSeg lam), (intTop n lam).IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, f y = f x → y = x

/-- Add-left shift on `IntSeg lam` preserves `intTop`: `α ↦ a + α` is open and continuous. -/
lemma isOpen_intTop_add_left_image {k : ℕ} {lam p a : Ordinal.{u}} (hle : a + p ≤ lam)
    {U : Set (IntSeg p)} (hU : (intTop k p).IsOpen U) :
    (intTop k lam).IsOpen {x : IntSeg lam | ∃ β : IntSeg p, x.1 = a + β.1 ∧ β ∈ U} := by
  rw [isOpen_intTop_iff]
  rintro x ⟨β, hx_eq, hβU⟩
  obtain ⟨b, c, hb, hc, hsub⟩ := isOpen_intTop_iff.mp hU β hβU
  have hβ_pos : 0 < β.1 := lt_of_lt_of_le zero_lt_one β.2.1
  have hiter_x : ∀ m : ℕ, lastExp^[m + 1] x.1 = lastExp^[m + 1] β.1 := fun m => by
    rw [hx_eq]; exact lastExp_iter_add_of_pos m a hβ_pos
  refine ⟨a + b, c, by rw [hx_eq]; exact (add_lt_add_iff_left a).mpr hb,
    fun m => by rw [hiter_x m.1]; exact hc m, fun y hy1 hy2 hy3 => ?_⟩
  have hya : a < y.1 := lt_of_le_of_lt (ord_le_add_right a b) hy1
  obtain ⟨γ, hγ_pos, hyeq⟩ := exists_pos_sub_of_lt hya
  have hbγ : b < γ := by rw [hyeq] at hy1; exact (add_lt_add_iff_left a).mp hy1
  have hγβ : γ ≤ β.1 := by rw [hyeq, hx_eq] at hy2; exact (add_le_add_iff_left a).mp hy2
  have hγ_seg : 1 ≤ γ ∧ γ ≤ p := ⟨Order.one_le_iff_pos.mpr hγ_pos, hγβ.trans β.2.2⟩
  refine ⟨⟨γ, hγ_seg⟩, hyeq, hsub ⟨γ, hγ_seg⟩ hbγ hγβ fun m => ?_⟩
  have hm := hy3 m
  rw [hiter_x m.1, hyeq, lastExp_iter_add_of_pos m.1 a hγ_pos] at hm
  exact hm

lemma isOpen_intTop_add_left_preimage {k : ℕ} {lam p a : Ordinal.{u}}
    {U : Set (IntSeg lam)} (hU : (intTop k lam).IsOpen U) :
    (intTop k p).IsOpen {β : IntSeg p | ∃ h : 1 ≤ a + β.1 ∧ a + β.1 ≤ lam, ⟨a + β.1, h⟩ ∈ U} := by
  rw [isOpen_intTop_iff]
  rintro β ⟨h, hmem⟩
  obtain ⟨b, c, hb, hc, hsub⟩ := isOpen_intTop_iff.mp hU ⟨a + β.1, h⟩ hmem
  have hβ_pos : 0 < β.1 := lt_of_lt_of_le zero_lt_one β.2.1
  have hiter_β : ∀ m : ℕ, lastExp^[m + 1] (a + β.1) = lastExp^[m + 1] β.1 := fun m =>
    lastExp_iter_add_of_pos m a hβ_pos
  have hb' : b - a < β.1 := by
    by_cases hba : b < a
    · rw [Ordinal.sub_eq_zero_iff_le.mpr hba.le]; exact hβ_pos
    · push Not at hba; obtain ⟨r, hr⟩ := exists_sub_of_le hba
      rw [hr, Ordinal.add_sub_cancel]; rw [hr] at hb; exact (add_lt_add_iff_left a).mp hb
  refine ⟨b - a, c, hb', fun m => by rw [← hiter_β m.1]; exact hc m, fun γ h1 h2 h3 => ?_⟩
  have hγ_pos : 0 < γ.1 := lt_of_lt_of_le zero_lt_one γ.2.1
  have h1' : b < a + γ.1 := by
    by_cases hba : b < a
    · exact lt_of_lt_of_le hba (ord_le_add_right a γ.1)
    · push Not at hba; obtain ⟨r, hr⟩ := exists_sub_of_le hba
      rw [hr, Ordinal.add_sub_cancel] at h1; rw [hr]; exact (add_lt_add_iff_left a).mpr h1
  have h2' : a + γ.1 ≤ a + β.1 := add_le_add_right h2 a
  have hseg : 1 ≤ a + γ.1 ∧ a + γ.1 ≤ lam :=
    ⟨le_trans γ.2.1 (ord_le_add_left a γ.1), h2'.trans h.2⟩
  refine ⟨hseg, hsub ⟨a + γ.1, hseg⟩ h1' h2' fun m => ?_⟩
  have hm := h3 m
  rw [← hiter_β m.1, ← lastExp_iter_add_of_pos m.1 a hγ_pos] at hm
  exact hm

/-- `add_left_shift` of a set in `HSet n p` sits in `HSet n (a + p)`. -/
lemma addLeftSet_mem_VSet : ∀ {n : ℕ} {a Ω : Ordinal.{u}} {S : Set (Ordinal.{u})},
    S ∈ VSet n Ω → {x | a ≤ x ∧ x - a ∈ S} ∩ Set.Iic (a + Ω) ∈ HSet n (a + Ω)
  | 0, a, Ω, S, hS => VSet_mem_HSet (H0_inter (H0_add_left_shift (a := a) hS) (H0_Iic _ (a + Ω)))
  | n + 1, a, Ω, _, ⟨B, hB, A, hA, rfl⟩ => by
    have hB' : {x | a ≤ x ∧ x - a ∈ B} ∩ Set.Ioi a ∩ Set.Iic (a + Ω) ∈ H0 (a + Ω) :=
      H0_inter (H0_inter (H0_add_left_shift hB) (H0_Ioi _ a)) (H0_Iic _ (a + Ω))
    have hA' : A ∩ Set.Iio (Ω + 1) ∈ VSet n (a + Ω) :=
      VSet_inter_Iio_mem (VSet_succ_iff.mpr hA)
    have h1 : ({x | a ≤ x ∧ x - a ∈ B} ∩ Set.Ioi a ∩ Set.Iic (a + Ω)) ∩
        lastExp ⁻¹' (A ∩ Set.Iio (Ω + 1)) ∈ HSet (n + 1) (a + Ω) :=
      VSet_mem_HSet ⟨_, hB', _, hA', rfl⟩
    have h2 : (if 0 ∈ B ∧ 0 ∈ lastExp ⁻¹' A then ({a} : Set (Ordinal.{u})) else ∅) ∈ HSet (n + 1) (a + Ω) := by
      by_cases h0 : 0 ∈ B ∧ 0 ∈ lastExp ⁻¹' A
      · simp only [h0]; exact H0_subset_HSet (H0_singleton _ a)
      · simp only [h0, ite_false]; exact HSet_empty _ _
    have heq : {x | a ≤ x ∧ x - a ∈ B ∩ lastExp ⁻¹' A} ∩ Set.Iic (a + Ω) =
        (({x | a ≤ x ∧ x - a ∈ B} ∩ Set.Ioi a ∩ Set.Iic (a + Ω)) ∩
          lastExp ⁻¹' (A ∩ Set.Iio (Ω + 1))) ∪
          (if 0 ∈ B ∧ 0 ∈ lastExp ⁻¹' A then {a} else ∅) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union,
        Set.mem_Ioi, Set.mem_Iic, Set.mem_Iio]
      by_cases hxa : a < x
      · obtain ⟨d, hd_pos, rfl⟩ := exists_pos_sub_of_lt hxa
        have hsub : a + d - a = d := Ordinal.add_sub_cancel a d
        have hle : a ≤ a + d := ord_le_add_right a d
        have hne : a + d ≠ a := hxa.ne'
        have hld : a + d ≤ a + Ω → lastExp d < Ω + 1 := fun h =>
          ord_lt_add_one_of_le ((lastExp_le_self d).trans ((add_le_add_iff_left a).mp h))
        by_cases hleΩ : a + d ≤ a + Ω
        · by_cases h0 : 0 ∈ B ∧ 0 ∈ lastExp ⁻¹' A <;>
            simp [hle, hxa, hsub, hne, h0, hleΩ, hld hleΩ, lastExp_add_of_pos a hd_pos]
        · by_cases h0 : 0 ∈ B ∧ 0 ∈ lastExp ⁻¹' A <;> simp [hleΩ, hne, h0]
      · push Not at hxa
        by_cases hxe : x = a
        · rw [hxe]
          have haΩ : a ≤ a + Ω := ord_le_add_right a Ω
          by_cases h0 : 0 ∈ B ∧ 0 ∈ lastExp ⁻¹' A <;> simp [h0, haΩ]
        · have hnl : ¬ a ≤ x := fun h => hxe (le_antisymm hxa h)
          by_cases h0 : 0 ∈ B ∧ 0 ∈ lastExp ⁻¹' A <;> simp [hnl, hxe, h0]
    rw [heq]; exact HSet_union h1 h2

lemma addLeftSet_mem_HSet {n : ℕ} {a Ω : Ordinal.{u}} {S : Set (Ordinal.{u})}
    (hS : S ∈ HSet n Ω) : {x | a ≤ x ∧ x - a ∈ S} ∩ Set.Iic (a + Ω) ∈ HSet n (a + Ω) := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  have aux : ∀ r : ℕ, r ≤ k →
      (⋃ (i : Fin k) (_ : i.1 < r), ({x | a ≤ x ∧ x - a ∈ F i} ∩ Set.Iic (a + Ω))) ∈ HSet n (a + Ω) := by
    intro r; induction r with
    | zero => intro _; convert HSet_empty n (a + Ω); ext x; simp
    | succ r ih =>
      intro hr
      convert HSet_union (ih (by omega)) (addLeftSet_mem_VSet (a := a) (hF ⟨r, hr⟩))
      ext x; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
      · rintro ⟨i, hi, hxi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inl ⟨i, hlt, hxi⟩
        · have : i = ⟨r, hr⟩ := Fin.ext heq; subst this; exact Or.inr hxi
      · rintro (⟨i, hi, hxi⟩ | hxr)
        · exact ⟨i, by omega, hxi⟩
        · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, hxr⟩
  convert aux k le_rfl
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨⟨h1, i, h2⟩, h3⟩ => ⟨i, i.2, ⟨h1, h2⟩, h3⟩, fun ⟨i, _, ⟨h1, h2⟩, h3⟩ => ⟨⟨h1, i, h2⟩, h3⟩⟩

/-- Shift down by `1` on `[0, μ₀]`: preserves `H0` and `HSet n`. -/
lemma sub1Set_mem_H0 {μ₀ : Ordinal.{u}} {S : Set (Ordinal.{u})} (hS : S ∈ H0 (1 + μ₀)) :
    {α | 1 + α ∈ S} ∈ H0 μ₀ := by
  by_cases hfin : μ₀ < ω
  · intro β hβ hlim
    obtain ⟨m, hm⟩ := lt_omega0.mp (lt_of_le_of_lt hβ hfin)
    rw [hm] at hlim
    exfalso
    cases m with
    | zero => exact hlim.bot_lt.false
    | succ m' => exact Order.not_isSuccLimit_succ (m' : Ordinal.{u}) (by rwa [Nat.cast_succ, ← Order.succ_eq_add_one] at hlim)
  · push Not at hfin
    have h1ω : (1 : Ordinal.{u}) + ω = ω := by
      have := add_opow_absorb (a := (1 : Ordinal.{u})) (b := (1 : Ordinal.{u})) (by rw [opow_one]; exact one_lt_omega0)
      rwa [opow_one] at this
    have hshift_ω : shiftSet 1 S ∈ H0 ω := H0_shiftSet (H0_of_le (add_le_add_right hfin 1) hS) le_rfl
    have h1' : shiftSet 1 S ∩ Set.Iio ω ∈ H0 μ₀ := by
      intro β hβ hlim
      by_cases hβω : β = ω
      · subst hβω; exact isUPOn_congr (fun x hx => by simp [hx]) (hshift_ω ω le_rfl hlim)
      · have hgt : ω < β := lt_of_le_of_ne (by
          obtain ⟨ξ, hξ⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
          have hξ_pos : 0 < ξ := by
            by_contra h0; push Not at h0; rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hξ; exact hlim.bot_lt.ne' hξ
          rw [hξ]; simpa [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr hξ_pos) ω) (Ne.symm hβω)
        exact isUPOn_of_bounded hlim hgt fun _ _ hmem => hmem.2
    have h2 : S ∩ Set.Ici ω ∈ H0 μ₀ := by
      have h1μ : 1 + μ₀ = μ₀ := by
        obtain ⟨r, hr⟩ := exists_sub_of_le hfin
        rw [hr, ← add_assoc, h1ω]
      rw [h1μ] at hS
      exact H0_inter hS (H0_Ici μ₀ ω)
    have heq : {α : Ordinal.{u} | 1 + α ∈ S} = (shiftSet 1 S ∩ Set.Iio ω) ∪ (S ∩ Set.Ici ω) := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, shiftSet,
        Set.mem_Iio, Set.mem_Ici]
      by_cases hα : α < ω
      · simp [hα, hα.not_ge]
      · push Not at hα
        obtain ⟨r, hr⟩ := exists_sub_of_le hα
        have h1α : 1 + α = α := by rw [hr, ← add_assoc, h1ω]
        simp [hα, hα.not_gt, h1α]
    rw [heq]; exact H0_union h1' h2

lemma sub1Set_mem_HSet {n : ℕ} {μ₀ : Ordinal.{u}} {S : Set (Ordinal.{u})}
    (hS : S ∈ HSet n (1 + μ₀)) : {α | 1 + α ∈ S} ∈ HSet n μ₀ := by
  by_cases hfin : μ₀ < ω
  · have : {α | 1 + α ∈ S} ∈ H0 μ₀ := by
      intro β hβ hlim
      obtain ⟨m, hm⟩ := lt_omega0.mp (lt_of_le_of_lt hβ hfin)
      rw [hm] at hlim
      exfalso
      cases m with
      | zero => exact hlim.bot_lt.false
      | succ m' => exact Order.not_isSuccLimit_succ (m' : Ordinal.{u}) (by rwa [Nat.cast_succ, ← Order.succ_eq_add_one] at hlim)
    exact H0_subset_HSet this
  · push Not at hfin
    have h1ω : (1 : Ordinal.{u}) + ω = ω := by
      have := add_opow_absorb (a := (1 : Ordinal.{u})) (b := (1 : Ordinal.{u})) (by rw [opow_one]; exact one_lt_omega0)
      rwa [opow_one] at this
    have h1μ : 1 + μ₀ = μ₀ := by
      obtain ⟨r, hr⟩ := exists_sub_of_le hfin; rw [hr, ← add_assoc, h1ω]
    rw [h1μ] at hS
    have aux : ∀ {m : ℕ} {V : Set (Ordinal.{u})}, V ∈ VSet m μ₀ → {α | 1 + α ∈ V} ∈ VSet m μ₀ := by
      intro m; induction m with
      | zero => intro V hV; exact sub1Set_mem_H0 (by rwa [h1μ])
      | succ m _ =>
        rintro _ ⟨B, hB, A, hA, rfl⟩
        refine ⟨{α | 1 + α ∈ B}, sub1Set_mem_H0 (by rwa [h1μ]), A, hA, ?_⟩
        ext α; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
        by_cases hα0 : α = 0
        · subst hα0; simp only [add_zero, lastExp_zero]; rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, lastExp_succ]
        · rw [lastExp_add_of_pos 1 (pos_iff_ne_zero.mpr hα0)]
    obtain ⟨k, F, hF, rfl⟩ := hS
    refine ⟨k, fun i => {α | 1 + α ∈ F i}, fun i => aux (hF i), ?_⟩
    ext α; simp

/-- `iterPos p α A` repeats `A ∩ [1, p]` on blocks `[p * γ + 1, p * γ + p]` for `γ < α`. -/
def iterPos (p α : Ordinal.{u}) (A : Set (Ordinal.{u})) : Set (Ordinal.{u}) :=
  {x | ∃ γ < α, ∃ β, 1 ≤ β ∧ β ≤ p ∧ x = p * γ + β ∧ β ∈ A}

lemma isSuccLimit_of_omega0_mul_pos {ξ : Ordinal.{u}} (hξ : 0 < ξ) :
    Order.IsSuccLimit (ω * ξ) :=
  ⟨by rw [isMin_iff_eq_bot]; exact (mul_pos omega0_pos hξ).ne',
   Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr ⟨ξ, rfl⟩⟩

lemma iterPos_eq_inter_nonLimit {p α : Ordinal.{u}} (hp : 0 < p) (A : Set (Ordinal.{u})) :
    iterPos p α A =
      ((iterSet p (A ∩ Set.Ioo 0 p) ∪ (if p ∈ A then iterSet p {0} else ∅)) ∩
        {x | 0 < x ∧ x ≤ p * α ∧ ¬ (x % p = 0 ∧ Order.IsSuccLimit (x / p))}) := by
  ext x; simp only [iterPos, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, iterSet,
    Set.mem_Ioo]; constructor
  · rintro ⟨γ, hγ, β, hβ1, hβp, rfl, hβA⟩
    have hpos : 0 < p * γ + β := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hβ1) (ord_le_add_left _ _)
    have hle : p * γ + β ≤ p * α := calc p * γ + β ≤ p * γ + p := add_le_add_right hβp _
      _ = p * (γ + 1) := (mul_add_one p γ).symm
      _ ≤ p * α := mul_le_mul_right (Order.succ_le_of_lt hγ) p
    rcases lt_or_eq_of_le hβp with hlt | hβeq
    · have hmod : (p * γ + β) % p = β := by rw [Ordinal.mul_add_mod_self, mod_eq_of_lt hlt]
      refine ⟨Or.inl ⟨by rwa [hmod], by rw [hmod]; exact lt_of_lt_of_le zero_lt_one hβ1, by rwa [hmod]⟩,
        hpos, hle, ?_⟩
      rintro ⟨hm, _⟩; rw [hmod] at hm; exact (lt_of_lt_of_le zero_lt_one hβ1).ne' hm
    · rw [hβeq] at hβA hpos hle ⊢
      have heq : p * γ + p = p * (γ + 1) := (mul_add_one p γ).symm
      have hmod : (p * γ + p) % p = 0 := by rw [heq, Ordinal.mul_mod]
      have hdiv : (p * γ + p) / p = γ + 1 := by rw [heq, mul_div_cancel _ hp.ne']
      refine ⟨Or.inr (by simp [hβA]), hpos, hle, ?_⟩
      rintro ⟨_, hlim⟩; rw [hdiv] at hlim; exact Order.not_isSuccLimit_succ γ hlim
  · rintro ⟨hmem, hpos, hle, hnl⟩
    have hdiv_eq : x = p * (x / p) + x % p := (div_add_mod x p).symm
    by_cases hmod0 : x % p = 0
    · have hA_p : p ∈ A := by
        rcases hmem with ⟨_, h0, _⟩ | hif
        · rw [hmod0] at h0; exact absurd rfl h0.ne'
        · by_cases hpA : p ∈ A; exact hpA; simp [hpA] at hif
      rw [hmod0, add_zero] at hdiv_eq
      have hq_pos : 0 < x / p := by
        by_contra h0; push Not at h0
        rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hdiv_eq; exact hpos.ne' hdiv_eq
      obtain ⟨γ, hγeq⟩ := ord_eq_succ_of_not_isSuccLimit hq_pos (fun hl => hnl ⟨hmod0, hl⟩)
      have hq_le : x / p ≤ α := by rw [hdiv_eq] at hle; exact (ord_mul_le_mul_iff_left hp).mp hle
      refine ⟨γ, by rw [hγeq] at hq_le; exact lt_of_lt_of_le (lt_add_one γ) hq_le,
        p, Order.one_le_iff_pos.mpr hp, le_rfl, ?_, hA_p⟩
      rw [hdiv_eq, hγeq, mul_add_one]
    · have hm_pos : 0 < x % p := pos_iff_ne_zero.mpr hmod0
      have hm_lt : x % p < p := mod_lt x hp.ne'
      have hmA : x % p ∈ A := by
        rcases hmem with ⟨hA, _⟩ | hif
        · exact hA
        · by_cases hpA : p ∈ A <;> simp [hpA, hmod0] at hif
      have hq_lt : x / p < α := by
        by_contra hge; push Not at hge
        have : p * α < x := calc p * α ≤ p * (x / p) := mul_le_mul_right hge p
          _ < p * (x / p) + x % p := lt_add_of_pos_right _ hm_pos
          _ = x := hdiv_eq.symm
        exact this.not_ge hle
      exact ⟨x / p, hq_lt, x % p, Order.one_le_iff_pos.mpr hm_pos, hm_lt.le, hdiv_eq, hmA⟩

lemma mul_div_limit_iff_log_lt_lastExp {p : Ordinal.{u}} (hp : 0 < p) (x : Ordinal.{u}) :
    x % p = 0 ∧ Order.IsSuccLimit (x / p) ↔ Ordinal.log ω p < lastExp x := by
  constructor
  · rintro ⟨hmod, hlim⟩
    have hdiv := (div_add_mod x p).symm; rw [hmod, add_zero] at hdiv
    obtain ⟨ξ, hξ⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hlim.isSuccPrelimit
    have hξ_pos : 0 < ξ := by
      by_contra h0; push Not at h0; rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hξ
      exact hlim.bot_lt.ne' hξ
    have hx_eq : x = ω ^ (Ordinal.log ω p + 1) * ξ := by
      rw [hdiv, hξ, ← mul_assoc, mul_omega0_eq_opow_log_succ hp]
    rw [hx_eq, lastExp_opow_mul_of_pos _ hξ_pos]
    exact lt_of_lt_of_le (lt_add_one _) (ord_le_add_right _ _)
  · intro hlt
    have hle : Ordinal.log ω p + 1 ≤ lastExp x := Order.succ_le_of_lt hlt
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0; rw [nonpos_iff_eq_zero.mp h0, lastExp_zero] at hlt
      exact not_lt_bot hlt
    obtain ⟨ξ, hξ_pos, hξ⟩ := (isMultiple_opow_iff_le_lastExp hx_pos).mpr hle
    have hx_eq : x = p * (ω * ξ) := by
      rw [hξ, ← mul_omega0_eq_opow_log_succ hp, mul_assoc]
    refine ⟨by rw [hx_eq, Ordinal.mul_mod], ?_⟩
    rw [hx_eq, mul_div_cancel _ hp.ne']
    exact isSuccLimit_of_omega0_mul_pos hξ_pos

lemma iterPos_mem_H0_any {p α : Ordinal.{u}} (hp : 0 < p) {A : Set (Ordinal.{u})} (hA : A ∈ H0 p) :
    iterPos p α A ∈ H0 (p * α) := by
  rw [iterPos_eq_inter_nonLimit hp]
  have h1 : iterSet p (A ∩ Set.Ioo 0 p) ∈ H0 (p * α) :=
    H0_iterSet hp (H0_inter hA (H0_inter (H0_Ioi p 0) (H0_Iio p p)))
  have h2 : (if p ∈ A then iterSet p {0} else ∅) ∈ H0 (p * α) := by
    by_cases hpA : p ∈ A <;> simp [hpA, H0_iterSet hp (H0_singleton p 0), H0_empty]
  have h3 : {x | 0 < x ∧ x ≤ p * α ∧ ¬ (x % p = 0 ∧ Order.IsSuccLimit (x / p))} ∈ H0 (p * α) := by
    refine H0_congr (fun x hx => ?_) (H0_inter (H0_Ioi _ 0) (H0_compl (U1_mem_H0 _ (Ordinal.log ω p))))
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_compl_iff,
      mul_div_limit_iff_log_lt_lastExp hp]
    exact ⟨fun ⟨a, c⟩ => ⟨a, hx.le, c⟩, fun ⟨a, _, c⟩ => ⟨a, c⟩⟩
  exact H0_inter (H0_union h1 h2) h3

lemma iterPos_mem_VSet_any {n : ℕ} {p α : Ordinal.{u}} (hp : 0 < p) (hα : 1 ≤ α)
    {V : Set (Ordinal.{u})} (hV : V ∈ VSet n p) : iterPos p α V ∈ VSet n (p * α) := by
  cases n with
  | zero => exact iterPos_mem_H0_any hp hV
  | succ n =>
    obtain ⟨B, hB, A, hA, rfl⟩ := hV
    refine ⟨iterPos p α B, iterPos_mem_H0_any hp hB, A ∩ Set.Iio (p + 1),
      VSet_inter_Iio_mem (VSet_succ_iff.mpr hA), ?_⟩
    ext x; simp only [iterPos, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio]; constructor
    · rintro ⟨γ, hγ, β, hβ1, hβp, rfl, hβB, hβA⟩
      have hl : lastExp (p * γ + β) = lastExp β :=
        lastExp_add_of_pos (p * γ) (lt_of_lt_of_le zero_lt_one hβ1)
      exact ⟨⟨γ, hγ, β, hβ1, hβp, rfl, hβB⟩, by rwa [hl],
        by rw [hl]; exact ord_lt_add_one_of_le ((lastExp_le_self β).trans hβp)⟩
    · rintro ⟨⟨γ, hγ, β, hβ1, hβp, rfl, hβB⟩, hxA, _⟩
      have hl : lastExp (p * γ + β) = lastExp β :=
        lastExp_add_of_pos (p * γ) (lt_of_lt_of_le zero_lt_one hβ1)
      rw [hl] at hxA
      exact ⟨γ, hγ, β, hβ1, hβp, rfl, hβB, hxA⟩

lemma iterPos_mem_HSet_any {n : ℕ} {p α : Ordinal.{u}} (hp : 0 < p) (hα : 1 ≤ α)
    {S : Set (Ordinal.{u})} (hS : S ∈ HSet n p) : iterPos p α S ∈ HSet n (p * α) := by
  obtain ⟨k, F, hF, rfl⟩ := hS
  refine ⟨k, fun i => iterPos p α (F i), fun i => iterPos_mem_VSet_any hp hα (hF i), ?_⟩
  ext x; simp only [iterPos, Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
  · rintro ⟨γ, hγ, β, hβ1, hβp, rfl, i, hi⟩; exact ⟨i, γ, hγ, β, hβ1, hβp, rfl, hi⟩
  · rintro ⟨i, γ, hγ, β, hβ1, hβp, rfl, hi⟩; exact ⟨γ, hγ, β, hβ1, hβp, rfl, i, hi⟩

/-- For `x = γ₀ + ω^α` (`α > 0`), `lastExp` maps any basic `ϑ_{k+1}`-nbhd of `x` onto a set
containing a basic `ϑ_k`-nbhd of `α`. -/
lemma lastExp_open_image_pos {k : ℕ} {lam : Ordinal.{u}}
    {x : IntSeg lam} (hlx : 0 < lastExp x.1)
    {b : Ordinal.{u}} {c : Fin (k + 1) → Ordinal.{u}}
    (hb : b < x.1) (hc : ∀ m : Fin (k + 1), lastExp^[m.1 + 1] x.1 = 0 ∨ c m < lastExp^[m.1 + 1] x.1) :
    ∃ (b' : Ordinal.{u}) (c' : Fin k → Ordinal.{u}),
      b' < lastExp x.1 ∧
      (∀ m : Fin k, lastExp^[m.1 + 1] (lastExp x.1) = 0 ∨ c' m < lastExp^[m.1 + 1] (lastExp x.1)) ∧
      ∀ δ : Ordinal.{u}, b' < δ → δ ≤ lastExp x.1 →
        (∀ m : Fin k, lastExp^[m.1 + 1] (lastExp x.1) = 0 ∨ c' m < lastExp^[m.1 + 1] δ) →
        ∃ y : IntSeg lam, b < y.1 ∧ y.1 ≤ x.1 ∧
          (∀ m : Fin (k + 1), lastExp^[m.1 + 1] x.1 = 0 ∨ c m < lastExp^[m.1 + 1] y.1) ∧
          lastExp y.1 = δ := by
  set α := lastExp x.1
  have hx_pos : 0 < x.1 := lt_of_lt_of_le zero_lt_one x.2.1
  obtain ⟨γ₀, hxeq⟩ := exists_eq_add_opow_lastExp hx_pos
  by_cases hlim : Order.IsSuccLimit α
  · have hex : ∃ b₀ < α, b < γ₀ + ω ^ b₀ := by
      by_cases hbγ : b < γ₀
      · exact ⟨0, hlx, lt_of_lt_of_le hbγ (ord_le_add_right _ _)⟩
      · push Not at hbγ
        have hlt : b - γ₀ < ω ^ α := by
          obtain ⟨r, hr⟩ := exists_sub_of_le hbγ
          rw [hr, Ordinal.add_sub_cancel]; rw [hr, hxeq] at hb
          exact (add_lt_add_iff_left γ₀).mp hb
        have hlog : Ordinal.log ω (b - γ₀) < α := by
          by_cases h0 : b - γ₀ = 0
          · rw [h0, Ordinal.log_zero_right]; exact hlx
          · exact (Ordinal.lt_opow_iff_log_lt one_lt_omega0 h0).mp hlt
        refine ⟨Ordinal.log ω (b - γ₀) + 1, hlim.succ_lt hlog, ?_⟩
        obtain ⟨r, hr⟩ := exists_sub_of_le hbγ
        rw [hr, Ordinal.add_sub_cancel]
        exact (add_lt_add_iff_left γ₀).mpr (Ordinal.lt_opow_succ_log_self one_lt_omega0 _)
    obtain ⟨b₀, hb₀_lt, hbb₀⟩ := hex
    have hc0 : c 0 < α := (hc 0).resolve_left hlx.ne'
    let b' := max b₀ (c 0)
    refine ⟨b', fun m => c m.succ, max_lt hb₀_lt hc0, fun m => by
      have := hc m.succ; rwa [Function.iterate_succ_apply] at this, fun δ h1 h2 h3 => ?_⟩
    rcases eq_or_lt_of_le h2 with rfl | hδ_lt
    · exact ⟨x, hb, le_rfl, hc, rfl⟩
    · let yv := γ₀ + ω ^ δ
      have h1y : 1 ≤ yv := le_trans (Order.one_le_iff_pos.mpr (opow_omega_pos δ)) (ord_le_add_left _ _)
      have hyx : yv < x.1 := by rw [hxeq]; exact (add_lt_add_iff_left γ₀).mpr ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr hδ_lt)
      have hly : lastExp yv = δ := by rw [lastExp_add_of_pos γ₀ (opow_omega_pos δ), lastExp_opow]
      refine ⟨⟨yv, h1y, hyx.le.trans x.2.2⟩, ?_, hyx.le, ?_, hly⟩
      · calc b < γ₀ + ω ^ b₀ := hbb₀
          _ ≤ γ₀ + ω ^ b' := add_le_add_right (opow_le_opow_right omega0_pos (le_max_left _ _)) γ₀
          _ < γ₀ + ω ^ δ := (add_lt_add_iff_left γ₀).mpr ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr h1)
      · intro m; cases m using Fin.cases with
        | zero => right; simpa [hly] using lt_of_le_of_lt (le_max_right b₀ (c 0)) h1
        | succ m' =>
          have hm' := h3 m'; rw [Function.iterate_succ_apply] at hm' ⊢
          change lastExp^[m'.1] (lastExp (lastExp x.1)) = 0 ∨ c m'.succ < lastExp^[m'.1 + 1] (lastExp yv)
          rw [hly]; exact hm'
  · obtain ⟨α₀, hαeq⟩ := ord_eq_succ_of_not_isSuccLimit hlx hlim
    refine ⟨α₀, fun m => c m.succ, by rw [hαeq]; exact lt_add_one α₀,
      fun m => by have := hc m.succ; rwa [Function.iterate_succ_apply] at this, fun δ h1 h2 _ => ?_⟩
    have hδα : δ = α := le_antisymm h2 (by rw [hαeq]; exact Order.succ_le_of_lt h1)
    subst hδα; exact ⟨x, hb, le_rfl, hc, rfl⟩

/-- `ℓ⁻¹({α})` is `ϑ_0`-discrete inside `IntSeg lam`. -/
lemma lastExp_fiber_discrete (lam : Ordinal.{u}) (x : IntSeg lam) :
    ∃ U : Set (IntSeg lam), (intTop 0 lam).IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, lastExp y.1 = lastExp x.1 → y = x := by
  by_cases h0 : lastExp x.1 = 0
  · have hnl : ¬ Order.IsSuccLimit x.1 := fun hl => h0.not_gt (lastExp_pos_iff_isSuccLimit.mpr hl)
    obtain ⟨a, ha⟩ := ord_eq_succ_of_not_isSuccLimit (lt_of_lt_of_le zero_lt_one x.2.1) hnl
    exact ⟨{y | y.1 = a + 1}, isOpen_intTop_singleton_succ 0 lam a, ha,
      fun y hy _ => Subtype.ext (hy.trans ha.symm)⟩
  · have hx_pos : 0 < x.1 := lt_of_lt_of_le zero_lt_one x.2.1
    obtain ⟨γ₀, hxeq⟩ := exists_eq_add_opow_lastExp hx_pos
    have hγ₀_lt : γ₀ < x.1 := by rw [hxeq]; exact lt_add_of_pos_right γ₀ (opow_omega_pos _)
    refine ⟨{y | γ₀ < y.1 ∧ y.1 ≤ x.1}, isOpen_intTop_Ioc 0 lam γ₀ x.1, ⟨hγ₀_lt, le_rfl⟩, ?_⟩
    rintro y ⟨h1, h2⟩ hly
    rcases eq_or_lt_of_le h2 with heq | hlt
    · exact Subtype.ext heq
    · exfalso
      obtain ⟨r, hr_pos, hr⟩ := exists_pos_sub_of_lt h1
      have hr_lt : r < ω ^ lastExp x.1 := by rw [hr, hxeq] at hlt; exact (add_lt_add_iff_left γ₀).mp hlt
      have hlr : lastExp y.1 < lastExp x.1 := by
        rw [hr, lastExp_add_of_pos γ₀ hr_pos]; exact lastExp_lt_of_lt_opow hr_pos hr_lt
      exact hlr.ne hly

/-- `lastExp : IntSeg lam → OrdSeg (μ + 1)` is `ϑ_{k+1} → ϑ_k` continuous. -/
lemma isOpen_intTop_preimage_lastExp {k : ℕ} {lam μ : Ordinal.{u}}
    {V : Set (OrdSeg (μ + 1))} (hV : (icardTop k (μ + 1)).IsOpen V) :
    (intTop (k + 1) lam).IsOpen {x : IntSeg lam | ∃ h : lastExp x.1 < μ + 1, ⟨lastExp x.1, h⟩ ∈ V} := by
  have hsub : ∀ {W : Set (OrdSeg (μ + 1))}, (icardTop k (μ + 1)).IsOpen W → (icardTop k (lam + 1)).IsOpen
      {y : OrdSeg (lam + 1) | ∃ h : y.1 < μ + 1, ⟨y.1, h⟩ ∈ W} := by
    intro W hVo
    induction hVo with
    | basic U hU =>
      rcases hU with (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨m, hm, β, rfl⟩
      · convert (icardTop k (lam + 1)).isOpen_inter _ _ (isOpen_Iio_icardTop k _ (μ + 1)) (isOpen_Ioi_icardTop k _ a)
        ext y; simp
      · convert (icardTop k (lam + 1)).isOpen_inter _ _ (isOpen_Iio_icardTop k _ (μ + 1)) (isOpen_Iio_icardTop k _ b)
        ext y; simp
      · convert (icardTop k (lam + 1)).isOpen_inter _ _ (isOpen_Iio_icardTop k _ (μ + 1)) (isOpen_U_icardTop hm _ β)
        ext y; simp
    | univ => convert isOpen_Iio_icardTop k (lam + 1) (μ + 1) using 1; ext y; simp
    | inter _ _ _ _ ih1 ih2 =>
      convert isOpen_inter_icardTop ih1 ih2; ext y; simp; tauto
    | sUnion S _ ih =>
      have : {y : OrdSeg (lam + 1) | ∃ h : y.1 < μ + 1, ⟨y.1, h⟩ ∈ ⋃₀ S} =
          ⋃ U : S, {y : OrdSeg (lam + 1) | ∃ h : y.1 < μ + 1, ⟨y.1, h⟩ ∈ U.1} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_sUnion, Set.mem_iUnion]; constructor
        · rintro ⟨h, U, hUS, hyU⟩; exact ⟨⟨U, hUS⟩, h, hyU⟩
        · rintro ⟨⟨U, hUS⟩, h, hyU⟩; exact ⟨h, U, hUS, hyU⟩
      rw [this]; exact isOpen_iUnion_icardTop fun U => ih U.1 U.2
  exact ⟨_, isOpen_preimage_lastExp (Ω := lam + 1) (hsub hV), rfl⟩

/-- `lastExp : IntSeg lam → IntSeg μ` is `ϑ_{k+1} → ϑ_k` continuous on `L = {x | 0 < lastExp x}`. -/
lemma isOpen_intTop_preimage_lastExp_int {k : ℕ} {lam μ : Ordinal.{u}}
    {V : Set (IntSeg μ)} (hV : (intTop k μ).IsOpen V) :
    (intTop (k + 1) lam).IsOpen {x : IntSeg lam | ∃ h : 1 ≤ lastExp x.1 ∧ lastExp x.1 ≤ μ, ⟨lastExp x.1, h⟩ ∈ V} := by
  obtain ⟨W, hW, rfl⟩ := hV
  have h1 := isOpen_intTop_preimage_lastExp (lam := lam) (μ := μ) hW
  have h2 := isOpen_intTop_U (Nat.succ_le_succ (Nat.zero_le k)) lam 0
  convert (intTop (k + 1) lam).isOpen_inter _ _ h1 h2
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Function.iterate_one]; constructor
  · rintro ⟨⟨h1, h2⟩, hm⟩
    exact ⟨⟨ord_lt_add_one_of_le h2, hm⟩, lt_of_lt_of_le zero_lt_one h1⟩
  · rintro ⟨⟨h1, hm⟩, hpos⟩
    exact ⟨⟨Order.one_le_iff_pos.mpr hpos, ord_le_of_lt_add_one h1⟩, hm⟩

/-- Concatenation of suitable `J_n`-morphisms on a nonempty list of `J_n`-trees. -/
abbrev sumNode {n c : ℕ} (kids : Fin c → JTree n) : Type :=
  Σ i : Fin c, (kids i).Node

private lemma rel_inr_inr {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    (k : Fin (n + 2)) (p q : sumNode kids) :
    (JTree.node top c kids).rel k (Sum.inr p) (Sum.inr q) ↔
      ∃ h : p.1 = q.1, (kids p.1).rel k p.2 (h ▸ q.2) := by
  cases k using Fin.cases with
  | zero => cases p; cases q; rfl
  | succ j => cases p; cases q; rfl

def sumRel {n c : ℕ} (kids : Fin c → JTree n) (k : Fin (n + 1)) (x y : sumNode kids) : Prop :=
  ∃ h : x.1 = y.1, (kids x.1).rel k x.2 (h ▸ y.2)

def sumRelStar {n c : ℕ} (kids : Fin c → JTree n) (k : ℕ) (x y : sumNode kids) : Prop :=
  ∃ j : Fin (n + 1), k ≤ j.1 ∧ sumRel kids j x y

def sumIsHRoot {n c : ℕ} (kids : Fin c → JTree n) (k : ℕ) (w : sumNode kids) : Prop :=
  ∀ u : sumNode kids, ¬ sumRelStar kids k u w

structure IsSumSuitable {n c : ℕ} (lam : Ordinal.{u}) (kids : Fin c → JTree n)
    (g : IntSeg lam → sumNode kids) : Prop where
  surj : Function.Surjective g
  open_k : ∀ k : Fin (n + 1), ∀ U : Set (IntSeg lam), (intTop k.1 lam).IsOpen U →
    ∀ x ∈ U, ∀ w : sumNode kids, sumRel kids k (g x) w → w ∈ g '' U
  cont_top : ∀ V : Set (sumNode kids), (∀ x y, sumRel kids ⟨n, Nat.lt_succ_self n⟩ x y → x ∈ V → y ∈ V) →
    (intTop n lam).IsOpen (g ⁻¹' V)
  j3 : ∀ k : ℕ, k < n → ∀ w : sumNode kids, sumIsHRoot kids (k + 1) w →
    (intTop k lam).IsOpen (g ⁻¹' {u | sumRelStar kids k w u}) ∧
    (intTop k lam).IsOpen (g ⁻¹' {u | u = w ∨ sumRelStar kids k w u})
  j4 : ∀ k : ℕ, k < n → ∀ w : sumNode kids, sumIsHRoot kids (k + 1) w →
    ∀ x : IntSeg lam, g x = w → ∃ U : Set (IntSeg lam), (intTop k lam).IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, g y = w → y = x
  alg : ∀ w : sumNode kids, fiberSet lam g w ∈ HSet n lam
  pwDisc_top : ∀ x : IntSeg lam, ∃ U : Set (IntSeg lam), (intTop n lam).IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, g y = g x → y = x

lemma isSumSuitable_singleton {n : ℕ} (kids : Fin 1 → JTree n) {lam : Ordinal.{u}} {f : IntSeg lam → (kids 0).Node}
    (hf : IsSuitable lam (kids 0) f) :
    IsSumSuitable lam kids (fun x => ⟨0, f x⟩) := by
  have sigma_snd_inj : ∀ {a b : (kids 0).Node}, (⟨0, a⟩ : sumNode kids) = ⟨0, b⟩ → a = b :=
    fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, w⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain ⟨x, hx⟩ := hf.surj w; exact ⟨x, congrArg (Sigma.mk 0) hx⟩
  · intro k U hU x hx ⟨i, w⟩ ⟨_, hr⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain ⟨y, hyU, hy⟩ := hf.morph.j2 k U hU (f x) ⟨x, hx, rfl⟩ w hr
    exact ⟨y, hyU, congrArg (Sigma.mk 0) hy⟩
  · intro V hV
    exact hf.cont_top {w | (⟨0, w⟩ : sumNode kids) ∈ V}
      (fun u hu v huv => hV ⟨0, u⟩ ⟨0, v⟩ ⟨rfl, huv⟩ hu)
  · intro k hk ⟨i, w⟩ hroot
    obtain rfl : i = 0 := Fin.eq_zero i
    have hwt : (kids 0).isHRoot (k + 1) w := fun u ⟨j, hj, hrel⟩ =>
      hroot ⟨0, u⟩ ⟨j, hj, ⟨rfl, hrel⟩⟩
    obtain ⟨hO1, hO2⟩ := hf.morph.j3 k hk w hwt
    refine ⟨?_, ?_⟩
    · convert hO1 using 1; ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, sumRelStar, sumRel, JTree.relStar]
      constructor
      · rintro ⟨j, hj, _, hr⟩; exact ⟨j, hj, hr⟩
      · rintro ⟨j, hj, hr⟩; exact ⟨j, hj, trivial, hr⟩
    · convert hO2 using 1; ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, sumRelStar, sumRel, JTree.relStar]
      constructor
      · rintro (he | ⟨j, hj, _, hr⟩); exact Or.inl (sigma_snd_inj he); exact Or.inr ⟨j, hj, hr⟩
      · rintro (he | ⟨j, hj, hr⟩); exact Or.inl (congrArg (Sigma.mk 0) he); exact Or.inr ⟨j, hj, trivial, hr⟩
  · intro k hk ⟨i, w⟩ hroot x hx
    obtain rfl : i = 0 := Fin.eq_zero i
    have hwt : (kids 0).isHRoot (k + 1) w := fun u ⟨j, hj, hrel⟩ =>
      hroot ⟨0, u⟩ ⟨j, hj, ⟨rfl, hrel⟩⟩
    obtain ⟨U, hU, hxU, hd⟩ := hf.morph.j4 k hk w hwt x (sigma_snd_inj hx)
    exact ⟨U, hU, hxU, fun y hy heq => hd y hy (sigma_snd_inj heq)⟩
  · rintro ⟨i, w⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    convert hf.alg w using 1; ext x; simp only [fiberSet, Set.mem_ofPred_eq]; exact ⟨fun ⟨h, he⟩ => ⟨h, sigma_snd_inj he⟩, fun ⟨h, he⟩ => ⟨h, congrArg (Sigma.mk 0) he⟩⟩
  · intro x; obtain ⟨U, hU, hxU, hd⟩ := hf.pwDisc_top x
    exact ⟨U, hU, hxU, fun y hy heq => hd y hy (sigma_snd_inj heq)⟩

lemma isSumSuitable_cons {n c : ℕ} (kids : Fin (c + 1) → JTree n)
    {la lL : Ordinal.{u}} (hla1 : 1 ≤ la) (hlL1 : 1 ≤ lL)
    {fa : IntSeg la → (kids 0).Node} (hfa : IsSuitable la (kids 0) fa)
    {gL : IntSeg lL → sumNode (fun j : Fin c => kids j.succ)} (hgL : IsSumSuitable lL (fun j : Fin c => kids j.succ) gL) :
    ∃ g : IntSeg (la + lL) → sumNode kids, IsSumSuitable (la + lL) kids g := by
  let g : IntSeg (la + lL) → sumNode kids := fun x =>
    if h : x.1 ≤ la then ⟨0, fa ⟨x.1, x.2.1, h⟩⟩
    else
      have hgt : la < x.1 := lt_of_not_ge h
      have hsub := exists_pos_sub_of_lt hgt
      let β := hsub.choose
      have hβ1 : 1 ≤ β := Order.one_le_iff_pos.mpr hsub.choose_spec.1
      have hβL : β ≤ lL := by
        have := x.2.2; rw [hsub.choose_spec.2] at this; exact (add_le_add_iff_left la).mp this
      let p := gL ⟨β, hβ1, hβL⟩
      ⟨p.1.succ, p.2⟩
  have hg_left : ∀ x : IntSeg (la + lL), ∀ h : x.1 ≤ la,
      g x = ⟨0, fa ⟨x.1, x.2.1, h⟩⟩ := fun x h => by
    change (if _ : x.1 ≤ la then _ else _) = _
    split_ifs; rfl
  have hg_right : ∀ β : IntSeg lL,
      let x : IntSeg (la + lL) := ⟨la + β.1, le_trans β.2.1 (ord_le_add_left _ _), add_le_add_right β.2.2 la⟩
      g x = ⟨(gL β).1.succ, (gL β).2⟩ := by
    intro β
    have hgt : ¬ la + β.1 ≤ la := (lt_add_of_pos_right la (lt_of_lt_of_le zero_lt_one β.2.1)).not_ge
    change (if _ : la + β.1 ≤ la then _ else _) = _
    split_ifs
    have hsub_eq : (⟨(exists_pos_sub_of_lt (lt_of_not_ge hgt)).choose,
        Order.one_le_iff_pos.mpr (exists_pos_sub_of_lt (lt_of_not_ge hgt)).choose_spec.1,
        by have := add_le_add_right β.2.2 la
           rw [(exists_pos_sub_of_lt (lt_of_not_ge hgt)).choose_spec.2] at this
           exact (add_le_add_iff_left la).mp this⟩ : IntSeg lL) = β :=
      Subtype.ext (add_left_cancel (exists_pos_sub_of_lt (lt_of_not_ge hgt)).choose_spec.2.symm)
    dsimp only
    rw [hsub_eq]
  have hg_unpack : ∀ x : IntSeg (la + lL),
      (∃ h : x.1 ≤ la, g x = ⟨0, fa ⟨x.1, x.2.1, h⟩⟩) ∨
      (∃ β : IntSeg lL, x.1 = la + β.1 ∧ g x = ⟨(gL β).1.succ, (gL β).2⟩) := by
    intro x
    by_cases h : x.1 ≤ la
    · exact Or.inl ⟨h, hg_left x h⟩
    · have hsub := exists_pos_sub_of_lt (lt_of_not_ge h)
      have hβ1 : 1 ≤ hsub.choose := Order.one_le_iff_pos.mpr hsub.choose_spec.1
      have hβL : hsub.choose ≤ lL := by
        have := x.2.2; rw [hsub.choose_spec.2] at this; exact (add_le_add_iff_left la).mp this
      let β : IntSeg lL := ⟨hsub.choose, hβ1, hβL⟩
      have hx_eq : x = ⟨la + β.1, le_trans β.2.1 (ord_le_add_left _ _), add_le_add_right β.2.2 la⟩ :=
        Subtype.ext hsub.choose_spec.2
      exact Or.inr ⟨β, hsub.choose_spec.2, by rw [hx_eq]; exact hg_right β⟩
  have hO_left : ∀ {k : ℕ} {U : Set (IntSeg la)}, (intTop k la).IsOpen U →
      (intTop k (la + lL)).IsOpen {x : IntSeg (la + lL) | ∃ h : x.1 ≤ la, ⟨x.1, x.2.1, h⟩ ∈ U} := by
    intro k U hU
    rw [isOpen_intTop_iff] at hU ⊢
    rintro x ⟨h, hmem⟩
    obtain ⟨b, c, hb, hc, hsub⟩ := hU ⟨x.1, x.2.1, h⟩ hmem
    refine ⟨b, c, hb, hc, fun y h1 h2 h3 => ⟨h2.trans h, hsub ⟨y.1, y.2.1, h2.trans h⟩ h1 h2 h3⟩⟩
  have hO_split : ∀ {k : ℕ} {S : Set (IntSeg (la + lL))},
      (intTop k la).IsOpen {x : IntSeg la | ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩ ∈ S} →
      (intTop k lL).IsOpen {β : IntSeg lL | ⟨la + β.1, le_trans β.2.1 (ord_le_add_left _ _), add_le_add_right β.2.2 la⟩ ∈ S} →
      (intTop k (la + lL)).IsOpen S := by
    intro k S h1 h2
    have heq : S = {x | ∃ h : x.1 ≤ la, ⟨x.1, x.2.1, h⟩ ∈ {y : IntSeg la | ⟨y.1, y.2.1, y.2.2.trans (ord_le_add_right la lL)⟩ ∈ S}} ∪
        {x | ∃ β : IntSeg lL, x.1 = la + β.1 ∧ β ∈ {y : IntSeg lL | ⟨la + y.1, le_trans y.2.1 (ord_le_add_left _ _), add_le_add_right y.2.2 la⟩ ∈ S}} := by
      ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]; constructor
      · intro hx
        by_cases h : x.1 ≤ la
        · exact Or.inl ⟨h, hx⟩
        · obtain ⟨β, hβ_pos, hβeq⟩ := exists_pos_sub_of_lt (lt_of_not_ge h)
          have hβL : β ≤ lL := by have := x.2.2; rw [hβeq] at this; exact (add_le_add_iff_left la).mp this
          let βs : IntSeg lL := ⟨β, Order.one_le_iff_pos.mpr hβ_pos, hβL⟩
          exact Or.inr ⟨βs, hβeq, by convert hx using 1; exact Subtype.ext hβeq.symm⟩
      · rintro (⟨_, h⟩ | ⟨β, hxeq, h⟩)
        · exact h
        · convert h using 1; exact Subtype.ext hxeq
    rw [heq]
    exact isOpen_intTop_union (hO_left h1) (isOpen_intTop_add_left_image le_rfl h2)
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- surj
    rintro ⟨i, w⟩; cases i using Fin.cases with
    | zero =>
      obtain ⟨x, hx⟩ := hfa.surj w
      exact ⟨⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩, by rw [hg_left _ x.2.2, hx]⟩
    | succ j =>
      obtain ⟨β, hβ⟩ := hgL.surj ⟨j, w⟩
      exact ⟨⟨la + β.1, le_trans β.2.1 (ord_le_add_left _ _), add_le_add_right β.2.2 la⟩,
        by rw [hg_right β, hβ]⟩
  · -- open_k
    intro k U hU x hx ⟨i', w⟩ hrel
    rcases hg_unpack x with ⟨h, hgx⟩ | ⟨β, hxeq, hgx⟩
    · rw [hgx] at hrel; obtain ⟨hi0, hr⟩ := hrel; dsimp at hi0 hr; subst hi0
      have hUl : (intTop k.1 la).IsOpen {y : IntSeg la | ⟨y.1, y.2.1, y.2.2.trans (ord_le_add_right la lL)⟩ ∈ U} := by
        rw [isOpen_intTop_iff]; intro z hz
        obtain ⟨b, c, hb, hc, hsub⟩ := isOpen_intTop_iff.mp hU ⟨z.1, z.2.1, z.2.2.trans (ord_le_add_right la lL)⟩ hz
        exact ⟨b, c, hb, hc, fun y h1 h2 h3 => hsub ⟨y.1, y.2.1, y.2.2.trans (ord_le_add_right la lL)⟩ h1 h2 h3⟩
      obtain ⟨y, hyU, hy⟩ := hfa.morph.j2 k _ hUl (fa ⟨x.1, x.2.1, h⟩) ⟨⟨x.1, x.2.1, h⟩, hx, rfl⟩ w hr
      exact ⟨⟨y.1, y.2.1, y.2.2.trans (ord_le_add_right la lL)⟩, hyU, by rw [hg_left _ y.2.2, hy]⟩
    · rw [hgx] at hrel; obtain ⟨his, hr⟩ := hrel; dsimp at his hr; subst his
      have hUr := isOpen_intTop_add_left_preimage (p := lL) (a := la) hU
      have hβU : β ∈ {γ : IntSeg lL | ∃ h : 1 ≤ la + γ.1 ∧ la + γ.1 ≤ la + lL, ⟨la + γ.1, h⟩ ∈ U} :=
        ⟨⟨le_trans β.2.1 (ord_le_add_left _ _), add_le_add_right β.2.2 la⟩, by convert hx using 1; exact Subtype.ext hxeq.symm⟩
      obtain ⟨γ, ⟨hγs, hγU⟩, hγ⟩ := hgL.open_k k _ hUr β hβU ⟨(gL β).1, w⟩ ⟨rfl, hr⟩
      exact ⟨⟨la + γ.1, hγs⟩, hγU, by rw [hg_right γ, hγ]⟩
  · -- cont_top
    intro V hV
    refine hO_split ?_ ?_
    · convert hfa.cont_top {w | (⟨0, w⟩ : sumNode kids) ∈ V}
        (fun u hu v huv => hV ⟨0, u⟩ ⟨0, v⟩ ⟨rfl, huv⟩ hu) using 1
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [hg_left ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩ x.2.2]
    · convert hgL.cont_top {p | (⟨p.1.succ, p.2⟩ : sumNode kids) ∈ V}
        (fun ⟨i1, u⟩ ⟨i2, v⟩ ⟨heq, huv⟩ hu => by
          dsimp at heq huv; subst heq; exact hV ⟨i1.succ, u⟩ ⟨i1.succ, v⟩ ⟨rfl, huv⟩ hu) using 1
      ext β; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [hg_right β]
  · -- j3
    intro k hk ⟨i, w⟩ hroot; cases i using Fin.cases with
    | zero =>
      have hw : (kids 0).isHRoot (k + 1) w := fun u ⟨j, hj, hrel⟩ =>
        hroot ⟨0, u⟩ ⟨j, hj, ⟨rfl, hrel⟩⟩
      obtain ⟨hO1, hO2⟩ := hfa.morph.j3 k hk w hw
      refine ⟨hO_split ?_ ?_, hO_split ?_ ?_⟩
      · convert hO1 using 1; ext x
        have hlx := hg_left ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩ x.2.2
        change sumRelStar kids k ⟨0, w⟩ (g ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩) ↔ (kids 0).relStar k w (fa x)
        rw [hlx]; simp only [sumRelStar, sumRel, JTree.relStar]
        constructor
        · rintro ⟨j, hj, _, hr⟩; exact ⟨j, hj, hr⟩
        · rintro ⟨j, hj, hr⟩; exact ⟨j, hj, trivial, hr⟩
      · convert isOpen_intTop_empty k lL using 1; ext β
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, heq, _⟩; rw [hg_right β] at heq; exact (Fin.succ_ne_zero _) heq.symm
      · convert hO2 using 1; ext x
        have hlx := hg_left ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩ x.2.2
        change (g ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩ = ⟨0, w⟩ ∨
            sumRelStar kids k ⟨0, w⟩ (g ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩)) ↔
          (fa x = w ∨ (kids 0).relStar k w (fa x))
        rw [hlx]; simp only [sumRelStar, sumRel, JTree.relStar]
        constructor
        · rintro (heq | ⟨j, hj, _, hr⟩)
          · exact Or.inl (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
          · exact Or.inr ⟨j, hj, hr⟩
        · rintro (heq | ⟨j, hj, hr⟩)
          · exact Or.inl (congrArg (Sigma.mk 0) heq)
          · exact Or.inr ⟨j, hj, trivial, hr⟩
      · convert isOpen_intTop_empty k lL using 1; ext β
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [hg_right β]
        rintro (heq | ⟨_, _, heq, _⟩)
        · exact (Fin.succ_ne_zero _) (congrArg Sigma.fst heq)
        · exact (Fin.succ_ne_zero _) heq.symm
    | succ j =>
      have hw : sumIsHRoot (fun i : Fin c => kids i.succ) (k + 1) ⟨j, w⟩ := fun ⟨i', u⟩ ⟨r, hr, heq, hrel⟩ => by
        dsimp at heq hrel; subst heq
        exact hroot ⟨i'.succ, u⟩ ⟨r, hr, ⟨rfl, hrel⟩⟩
      obtain ⟨hO1, hO2⟩ := hgL.j3 k hk ⟨j, w⟩ hw
      refine ⟨hO_split ?_ ?_, hO_split ?_ ?_⟩
      · convert isOpen_intTop_empty k la using 1; ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [hg_left ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩ x.2.2]
        rintro ⟨_, _, heq, _⟩; exact (Fin.succ_ne_zero _) heq
      · convert hO1 using 1; ext β
        have hrx := hg_right β; dsimp only at hrx
        change sumRelStar kids k ⟨j.succ, w⟩ (g ⟨la + β.1, le_trans β.2.1 (ord_le_add_left _ _), add_le_add_right β.2.2 la⟩) ↔
          sumRelStar (fun i : Fin c => kids i.succ) k ⟨j, w⟩ (gL β)
        rw [hrx]
        cases hgb : gL β with | mk fst snd =>
        simp only [sumRelStar, sumRel]; constructor
        · rintro ⟨r, hr, heq, hrel⟩
          have heq' : j = fst := Fin.succ_injective _ heq
          subst heq'; exact ⟨r, hr, rfl, hrel⟩
        · rintro ⟨r, hr, heq, hrel⟩
          subst heq; exact ⟨r, hr, rfl, hrel⟩
      · convert isOpen_intTop_empty k la using 1; ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [hg_left ⟨x.1, x.2.1, x.2.2.trans (ord_le_add_right la lL)⟩ x.2.2]
        rintro (heq | ⟨_, _, heq, _⟩)
        · exact (Fin.succ_ne_zero _) (congrArg Sigma.fst heq).symm
        · exact (Fin.succ_ne_zero _) heq
      · convert hO2 using 1; ext β
        have hrx := hg_right β; dsimp only at hrx
        change (g ⟨la + β.1, le_trans β.2.1 (ord_le_add_left _ _), add_le_add_right β.2.2 la⟩ = ⟨j.succ, w⟩ ∨
            sumRelStar kids k ⟨j.succ, w⟩ (g ⟨la + β.1, le_trans β.2.1 (ord_le_add_left _ _), add_le_add_right β.2.2 la⟩)) ↔
          (gL β = ⟨j, w⟩ ∨ sumRelStar (fun i : Fin c => kids i.succ) k ⟨j, w⟩ (gL β))
        rw [hrx]
        cases hgb : gL β with | mk fst snd =>
        simp only [sumRelStar, sumRel]; constructor
        · rintro (heq | ⟨r, hr, heq, hrel⟩)
          · left; have h1 : fst = j := Fin.succ_injective _ (congrArg Sigma.fst heq)
            subst h1; exact congrArg (Sigma.mk fst) (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
          · right
            have heq' : j = fst := Fin.succ_injective _ heq
            subst heq'; exact ⟨r, hr, rfl, hrel⟩
        · rintro (heq | ⟨r, hr, heq, hrel⟩)
          · left; have h1 : fst = j := congrArg Sigma.fst heq
            subst h1; exact congrArg (Sigma.mk fst.succ) (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
          · right; subst heq; exact ⟨r, hr, rfl, hrel⟩
  · -- j4
    intro k hk ⟨i, w⟩ hroot x hx; cases i using Fin.cases with
    | zero =>
      have hw : (kids 0).isHRoot (k + 1) w := fun u ⟨j, hj, hrel⟩ =>
        hroot ⟨0, u⟩ ⟨j, hj, ⟨rfl, hrel⟩⟩
      rcases hg_unpack x with ⟨h, hgx⟩ | ⟨β, _, hgx⟩
      · rw [hgx] at hx
        obtain ⟨U, hU, hxU, hd⟩ := hfa.morph.j4 k hk w hw ⟨x.1, x.2.1, h⟩ (eq_of_heq (Sigma.mk.inj_iff.mp hx).2)
        refine ⟨{y | ∃ hy : y.1 ≤ la, ⟨y.1, y.2.1, hy⟩ ∈ U}, hO_left hU, ⟨h, hxU⟩, ?_⟩
        rintro y ⟨hy, hyU⟩ hyg; rw [hg_left y hy] at hyg
        exact Subtype.ext (congrArg (Subtype.val : IntSeg la → Ordinal.{u}) (hd ⟨y.1, y.2.1, hy⟩ hyU (eq_of_heq (Sigma.mk.inj_iff.mp hyg).2)))
      · rw [hgx] at hx; exact absurd (congrArg Sigma.fst hx) (Fin.succ_ne_zero _)
    | succ j =>
      have hw : sumIsHRoot (fun i : Fin c => kids i.succ) (k + 1) ⟨j, w⟩ := fun u ⟨r, hr, heq, hrel⟩ =>
        hroot ⟨u.1.succ, u.2⟩ ⟨r, hr, ⟨by simp [heq], by cases heq; exact hrel⟩⟩
      rcases hg_unpack x with ⟨_, hgx⟩ | ⟨β, hxeq, hgx⟩
      · rw [hgx] at hx; exact absurd (congrArg Sigma.fst hx).symm (Fin.succ_ne_zero _)
      · rw [hgx] at hx
        have hβw : gL β = ⟨j, w⟩ := by
          have h1 : (gL β).1 = j := Fin.succ_injective _ (congrArg Sigma.fst hx)
          cases hgb : gL β with | mk fst snd =>
          rw [hgb] at hx h1; dsimp at h1; subst h1; cases hx; rfl
        obtain ⟨U, hU, hβU, hd⟩ := hgL.j4 k hk ⟨j, w⟩ hw β hβw
        refine ⟨{y | ∃ γ : IntSeg lL, y.1 = la + γ.1 ∧ γ ∈ U},
          isOpen_intTop_add_left_image le_rfl hU, ⟨β, hxeq, hβU⟩, ?_⟩
        rintro y ⟨γ, hyeq, hγU⟩ hyg
        have hy_sub : y = ⟨la + γ.1, le_trans γ.2.1 (ord_le_add_left _ _), add_le_add_right γ.2.2 la⟩ :=
          Subtype.ext hyeq
        rw [hy_sub, hg_right γ] at hyg
        have hγw : gL γ = ⟨j, w⟩ := by
          have h1 : (gL γ).1 = j := Fin.succ_injective _ (congrArg Sigma.fst hyg)
          cases hgg : gL γ with | mk fst snd =>
          rw [hgg] at hyg h1; dsimp at h1; subst h1; cases hyg; rfl
        exact Subtype.ext (by rw [hyeq, hxeq, congrArg Subtype.val (hd γ hγU hγw)])
  · -- alg
    rintro ⟨i, w⟩; cases i using Fin.cases with
    | zero =>
      have hA := hfa.alg w
      have heq : fiberSet (la + lL) g ⟨0, w⟩ = fiberSet la fa w ∩ Set.Iic la := by
        ext α; simp only [fiberSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic]; constructor
        · rintro ⟨⟨h1, h2⟩, hg⟩
          rcases hg_unpack ⟨α, h1, h2⟩ with ⟨hα, hgx⟩ | ⟨β, _, hgx⟩
          · rw [hgx] at hg; exact ⟨⟨⟨h1, hα⟩, by cases hg; rfl⟩, hα⟩
          · rw [hgx] at hg; exact absurd (congrArg Sigma.fst hg) (Fin.succ_ne_zero _)
        · rintro ⟨⟨⟨h1, hα⟩, hfw⟩, _⟩
          exact ⟨⟨h1, hα.trans (ord_le_add_right la lL)⟩, by rw [hg_left _ hα, hfw]⟩
      rw [heq]
      have h1 : fiberSet la fa w ∩ Set.Iio la ∈ HSet n (la + lL) := HSet_inter_Iio_mem hA
      have h2 : (if la ∈ fiberSet la fa w then ({la} : Set (Ordinal.{u})) else ∅) ∈ HSet n (la + lL) := by
        by_cases hmem : la ∈ fiberSet la fa w <;>
          simp [hmem, H0_subset_HSet (H0_singleton _ la), HSet_empty]
      have hsub : fiberSet la fa w ∩ Set.Iic la = (fiberSet la fa w ∩ Set.Iio la) ∪
          (if la ∈ fiberSet la fa w then {la} else ∅) := by
        ext α; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Iio]
        by_cases hlt : α < la
        · by_cases hmem : la ∈ fiberSet la fa w <;> simp [hlt, hlt.le, hlt.ne, hmem]
        · by_cases he : α = la
          · by_cases hmem : la ∈ fiberSet la fa w
            · simp [he, hmem]
            · simp [he, hmem]
          · have : ¬ α ≤ la := fun h => he (le_antisymm h (le_of_not_gt hlt))
            by_cases hmem : la ∈ fiberSet la fa w <;> simp [hlt, he, this, hmem]
      rw [hsub]; exact HSet_union h1 h2
    | succ j =>
      have hB := hgL.alg ⟨j, w⟩
      have heq : fiberSet (la + lL) g ⟨j.succ, w⟩ =
          {α | la ≤ α ∧ α - la ∈ fiberSet lL gL ⟨j, w⟩} ∩ Set.Iic (la + lL) := by
        ext α; simp only [fiberSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic]; constructor
        · rintro ⟨⟨h1, h2⟩, hg⟩
          rcases hg_unpack ⟨α, h1, h2⟩ with ⟨hα, hgx⟩ | ⟨β, hαeq, hgx⟩
          · rw [hgx] at hg; exact absurd (congrArg Sigma.fst hg).symm (Fin.succ_ne_zero _)
          · rw [hgx] at hg
            have hαeq' : α = la + β.1 := hαeq
            have hsub_val : α - la = β.1 := by rw [hαeq', Ordinal.add_sub_cancel]
            refine ⟨⟨by rw [hαeq']; exact ord_le_add_right la β.1,
              ⟨by rw [hsub_val]; exact β.2, ?_⟩⟩, h2⟩
            have hsub : (⟨α - la, by rw [hsub_val]; exact β.2⟩ : IntSeg lL) = β :=
              Subtype.ext hsub_val
            rw [hsub]
            have h1' : (gL β).1 = j := Fin.succ_injective _ (congrArg Sigma.fst hg)
            cases hgb : gL β with | mk fst snd =>
            rw [hgb] at hg h1'; dsimp at h1'; subst h1'; cases hg; rfl
        · rintro ⟨⟨hle, ⟨⟨hβ1, hβL⟩, hgw⟩⟩, _⟩
          have hαeq : α = la + (α - la) := by
            obtain ⟨r, hr⟩ := exists_sub_of_le hle; rw [hr, Ordinal.add_sub_cancel]
          have h2 : α ≤ la + lL := by rw [hαeq]; exact add_le_add_right hβL la
          have h1 : 1 ≤ α := by rw [hαeq]; exact le_trans hβ1 (ord_le_add_left la _)
          refine ⟨⟨h1, h2⟩, ?_⟩
          let βs : IntSeg lL := ⟨α - la, hβ1, hβL⟩
          have hx_eq : (⟨α, h1, h2⟩ : IntSeg (la + lL)) = ⟨la + βs.1, le_trans βs.2.1 (ord_le_add_left _ _), add_le_add_right βs.2.2 la⟩ :=
            Subtype.ext hαeq
          rw [hx_eq, hg_right βs, hgw]
      rw [heq]; exact addLeftSet_mem_HSet hB
  · -- pwDisc_top
    intro x
    rcases hg_unpack x with ⟨h, hgx⟩ | ⟨β, hxeq, hgx⟩
    · obtain ⟨U, hU, hxU, hd⟩ := hfa.pwDisc_top ⟨x.1, x.2.1, h⟩
      refine ⟨{y | ∃ hy : y.1 ≤ la, ⟨y.1, y.2.1, hy⟩ ∈ U}, hO_left hU, ⟨h, hxU⟩, ?_⟩
      rintro y ⟨hy, hyU⟩ hyg; rw [hg_left y hy, hgx] at hyg
      exact Subtype.ext (congrArg (Subtype.val : IntSeg la → Ordinal.{u}) (hd ⟨y.1, y.2.1, hy⟩ hyU (eq_of_heq (Sigma.mk.inj_iff.mp hyg).2)))
    · obtain ⟨U, hU, hβU, hd⟩ := hgL.pwDisc_top β
      refine ⟨{y | ∃ γ : IntSeg lL, y.1 = la + γ.1 ∧ γ ∈ U},
        isOpen_intTop_add_left_image le_rfl hU, ⟨β, hxeq, hβU⟩, ?_⟩
      rintro y ⟨γ, hyeq, hγU⟩ hyg
      have hy_sub : y = ⟨la + γ.1, le_trans γ.2.1 (ord_le_add_left _ _), add_le_add_right γ.2.2 la⟩ :=
        Subtype.ext hyeq
      rw [hy_sub, hg_right γ, hgx] at hyg
      have hγe : gL γ = gL β := by
        have h1 : (gL γ).1 = (gL β).1 := Fin.succ_injective _ (congrArg Sigma.fst hyg)
        cases hgg : gL γ with | mk f1 s1 =>
        cases hgb : gL β with | mk f2 s2 =>
        rw [hgg, hgb] at hyg h1; dsimp at h1; subst h1; cases hyg; rfl
      exact Subtype.ext (by rw [hyeq, hxeq, congrArg Subtype.val (hd γ hγU hγe)])



/-! ### Part 5c: Covering Lemma (`lkey`, Lemma 6.1) via `base` (6.2) and `lifting` (6.3) -/

/-- `ω^μ` is multiplicatively principal when `μ = omegaTower k` (`k ≥ 1`). -/
lemma mul_lt_omegaTower_of_lt {k : ℕ} (hk : 2 ≤ k) {a b : Ordinal.{u}}
    (ha : a < omegaTower.{u} k) (hb : b < omegaTower.{u} k) :
    a * b < omegaTower.{u} k :=
  mul_lt_omegaTower hk ha hb

/-- Concatenate a nonempty list of suitable `J_n`-morphisms keeping `ν < omegaTower (n + 2)`. -/
lemma buildSumSuitable {n : ℕ} : ∀ {c : ℕ} (kids : Fin (c + 1) → JTree n),
    (∀ i : Fin (c + 1), ∃ (lam : Ordinal.{u}) (_ : 1 ≤ lam) (_ : lam < omegaTower.{u} (n + 2))
      (f : IntSeg lam → (kids i).Node), IsSuitable lam (kids i) f) →
    ∃ (ν : Ordinal.{u}) (_ : 1 ≤ ν) (_ : ν < omegaTower.{u} (n + 2))
      (g : IntSeg ν → sumNode kids), IsSumSuitable ν kids g
  | 0, kids, hex => by
    obtain ⟨lam, h1, hlt, f, hf⟩ := hex 0
    exact ⟨lam, h1, hlt, fun x => ⟨0, f x⟩, isSumSuitable_singleton kids hf⟩
  | c + 1, kids, hex => by
    obtain ⟨la, hla1, hlalt, fa, hfa⟩ := hex 0
    obtain ⟨lL, hlL1, hlLlt, gL, hgL⟩ :=
      buildSumSuitable (fun j : Fin (c + 1) => kids j.succ) (fun j => hex j.succ)
    obtain ⟨g, hg⟩ := isSumSuitable_cons kids hla1 hlL1 hfa hgL
    exact ⟨la + lL, le_trans hla1 (ord_le_add_right la lL),
      add_lt_omegaTower (by omega) hlalt hlLlt, g, hg⟩

/-- Helper: unpack a `x ∈ IntSeg (ν * ω)` into `x = ν * ω` or `x = ν * m + β` (`m : ℕ, 1 ≤ β ≤ ν`). -/
lemma unpack_mul_omega {ν : Ordinal.{u}} (hν : 0 < ν) {x : IntSeg (ν * ω)} :
    x.1 = ν * ω ∨ ∃ (m : ℕ) (β : IntSeg ν), x.1 = ν * (m : Ordinal.{u}) + β.1 := by
  rcases eq_or_lt_of_le x.2.2 with heq | hlt
  · exact Or.inl heq
  · right
    have hdiv_eq : x.1 = ν * (x.1 / ν) + x.1 % ν := (div_add_mod x.1 ν).symm
    have hq_lt : x.1 / ν < ω := by
      have hle_div : ν * (x.1 / ν) ≤ x.1 := by
        calc ν * (x.1 / ν) ≤ ν * (x.1 / ν) + x.1 % ν := ord_le_add_right _ _
          _ = x.1 := div_add_mod x.1 ν
      have : ν * (x.1 / ν) < ν * ω := lt_of_le_of_lt hle_div hlt
      exact (ord_mul_lt_mul_iff_left hν).mp this
    obtain ⟨m, hm⟩ := lt_omega0.mp hq_lt
    by_cases hmod0 : x.1 % ν = 0
    · rw [hmod0, add_zero, hm] at hdiv_eq
      cases m with
      | zero => rw [Nat.cast_zero, mul_zero] at hdiv_eq; exact absurd (hdiv_eq ▸ x.2.1) (by simp)
      | succ m' =>
        exact ⟨m', ⟨ν, Order.one_le_iff_pos.mpr hν, le_rfl⟩,
          by rw [hdiv_eq, Nat.cast_succ, mul_add_one]⟩
    · have hm_pos : 0 < x.1 % ν := pos_iff_ne_zero.mpr hmod0
      have hm_lt : x.1 % ν < ν := mod_lt x.1 hν.ne'
      exact ⟨m, ⟨x.1 % ν, Order.one_le_iff_pos.mpr hm_pos, hm_lt.le⟩, by rwa [hm] at hdiv_eq⟩

/-- Lemma 6.2 (`base`): every finite `J_0`-tree has a suitable `J_0`-morphism on `[1, lam]` with `lam < ω^ω`. -/
private lemma lkey_base_leaf (kids : Fin 0 → JTree 0) :
    ∃ (lam : Ordinal.{u}) (_ : 1 ≤ lam) (_ : lam < omegaTower.{u} 2) (f : IntSeg lam → (JTree.node0 0 kids).Node),
      IsSuitable lam (JTree.node0 0 kids) f := by
    let f : IntSeg (1 : Ordinal.{u}) → (JTree.node0 0 kids).Node := fun _ => none
    refine ⟨1, le_rfl, lt_of_lt_of_le one_lt_omega0 (by
      rw [omegaTower_two]; simpa [opow_one] using opow_le_opow_right omega0_pos one_lt_omega0.le), f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      · intro A; exact boxOp_preimage_of_dmap
          (fun U _ w ⟨x, hxU, hxw⟩ u hrel => by cases u with | none => exact ⟨x, hxU, hxw.trans (by cases w with | none => rfl | some p => exact Fin.elim0 p.1)⟩ | some p => exact Fin.elim0 p.1)
          (fun V _ => by by_cases hnone : (none : (JTree.node0 0 kids).Node) ∈ V; convert (intTop 0 1).isOpen_univ; ext x; simp [f, hnone]; convert isOpen_intTop_empty 0 1; ext x; simp [f, hnone])
          (fun x => ⟨Set.univ, (intTop 0 1).isOpen_univ, trivial, fun y _ _ => Subtype.ext (le_antisymm (y.2.2.trans x.2.1) (x.2.2.trans y.2.1))⟩) A
      · intro k U _ w ⟨x, hxU, hxw⟩ u hrel; cases u with | none => exact ⟨x, hxU, hxw.trans (by cases w with | none => rfl | some p => exact Fin.elim0 p.1)⟩ | some p => exact Fin.elim0 p.1
    · intro w; cases w with | none => exact ⟨⟨1, le_rfl, le_rfl⟩, rfl⟩ | some p => exact Fin.elim0 p.1
    · intro x; simp only [f, JTree.root, true_iff]; exact le_antisymm x.2.2 x.2.1
    · intro w; cases w with
      | some p => exact Fin.elim0 p.1
      | none =>
        have : fiberSet 1 f none = {1} := by
          ext α; simp only [fiberSet, f, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => le_antisymm h2 h1, fun h => by rw [h]; exact ⟨⟨le_rfl, le_rfl⟩, trivial⟩⟩
        rw [this]; exact H0_subset_HSet (H0_singleton 1 1)
    · intro V _
      by_cases hnone : (none : (JTree.node0 0 kids).Node) ∈ V
      · convert (intTop 0 1).isOpen_univ; ext x; simp [f, hnone]
      · convert isOpen_intTop_empty 0 1; ext x; simp [f, hnone]
    · intro x; exact ⟨Set.univ, (intTop 0 1).isOpen_univ, trivial, fun y _ _ =>
        Subtype.ext (le_antisymm (y.2.2.trans x.2.1) (x.2.2.trans y.2.1))⟩
private lemma lkey_base_step {c : ℕ} (kids : Fin (c + 1) → JTree 0)
    (hkids : ∀ i : Fin (c + 1), ∃ (lam : Ordinal.{u}) (_ : 1 ≤ lam) (_ : lam < omegaTower.{u} 2)
        (f : IntSeg lam → (kids i).Node), IsSuitable lam (kids i) f) :
    ∃ (lam : Ordinal.{u}) (_ : 1 ≤ lam) (_ : lam < omegaTower.{u} 2) (f : IntSeg lam → (JTree.node0 (c + 1) kids).Node),
      IsSuitable lam (JTree.node0 (c + 1) kids) f := by
    obtain ⟨ν, hν1, hνlt, g, hg⟩ := buildSumSuitable kids hkids
    have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν1
    let lam := ν * ω
    have hlam1 : 1 ≤ lam := by simpa [mul_one] using mul_le_mul' hν1 one_lt_omega0.le
    have hlam_lt : lam < omegaTower.{u} 2 :=
      mul_lt_omegaTower le_rfl hνlt (by
        rw [omegaTower_two]; simpa [opow_one] using (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0)
    let f : IntSeg lam → (JTree.node0 (c + 1) kids).Node := fun x =>
      if h : x.1 = lam then none
      else
        have hlt : x.1 < lam := lt_of_le_of_ne x.2.2 h
        let hup := (unpack_mul_omega hν_pos (x := x)).resolve_left h
        let m := hup.choose
        let β := hup.choose_spec.choose
        some (g β)
    have hf_top : ∀ x : IntSeg lam, x.1 = lam → f x = none := fun x hx => by simp [f, hx]
    have hf_block : ∀ (m : ℕ) (β : IntSeg ν),
        let x : IntSeg lam := ⟨ν * (m : Ordinal.{u}) + β.1,
          le_trans β.2.1 (ord_le_add_left _ _),
          by calc ν * (m : Ordinal.{u}) + β.1 ≤ ν * (m : Ordinal.{u}) + ν := add_le_add_right β.2.2 _
              _ = ν * ((m : Ordinal.{u}) + 1) := (mul_add_one ν _).symm
              _ ≤ ν * ω := mul_le_mul_right (by simpa [Nat.cast_succ] using (natCast_lt_omega0 (m + 1)).le) ν⟩
        f x = some (g β) := by
      intro m β
      have hlt : ν * (m : Ordinal.{u}) + β.1 < lam := by
        calc ν * (m : Ordinal.{u}) + β.1 ≤ ν * ((m : Ordinal.{u}) + 1) := by
              rw [mul_add_one]; exact add_le_add_right β.2.2 _
          _ < ν * ω := (ord_mul_lt_mul_iff_left hν_pos).mpr (by simpa [Nat.cast_succ] using natCast_lt_omega0 (m + 1))
      simp only [f, dif_neg hlt.ne]
      have hup := (unpack_mul_omega hν_pos (x := ⟨ν * (m : Ordinal.{u}) + β.1,
        le_trans β.2.1 (ord_le_add_left _ _), hlt.le⟩)).resolve_left hlt.ne
      have heq_eq : ν * (hup.choose : Ordinal.{u}) + hup.choose_spec.choose.1 = ν * (m : Ordinal.{u}) + β.1 :=
        hup.choose_spec.choose_spec.symm
      have hβ_eq : hup.choose_spec.choose = β := by
        apply Subtype.ext
        by_cases h1 : hup.choose_spec.choose.1 = ν
        · by_cases h2 : β.1 = ν
          · rw [h1, h2]
          · exfalso
            have h2lt : β.1 < ν := lt_of_le_of_ne β.2.2 h2
            have hm1 : (ν * (hup.choose : Ordinal.{u}) + hup.choose_spec.choose.1) % ν = 0 := by
              rw [h1, ← mul_add_one, Ordinal.mul_mod]
            rw [heq_eq, Ordinal.mul_add_mod_self, mod_eq_of_lt h2lt] at hm1
            exact (lt_of_lt_of_le zero_lt_one β.2.1).ne' hm1
        · have h1lt : hup.choose_spec.choose.1 < ν := lt_of_le_of_ne hup.choose_spec.choose.2.2 h1
          by_cases h2 : β.1 = ν
          · exfalso
            have hm1 : (ν * (m : Ordinal.{u}) + β.1) % ν = 0 := by
              rw [h2, ← mul_add_one, Ordinal.mul_mod]
            rw [← heq_eq, Ordinal.mul_add_mod_self, mod_eq_of_lt h1lt] at hm1
            exact (lt_of_lt_of_le zero_lt_one hup.choose_spec.choose.2.1).ne' hm1
          · have h2lt : β.1 < ν := lt_of_le_of_ne β.2.2 h2
            have hm := congrArg (· % ν) heq_eq
            rw [Ordinal.mul_add_mod_self, Ordinal.mul_add_mod_self, mod_eq_of_lt h1lt, mod_eq_of_lt h2lt] at hm
            exact hm
      rw [hβ_eq]
    have hsurj : Function.Surjective f := by
      intro w; cases w with
      | none => exact ⟨⟨lam, hlam1, le_rfl⟩, hf_top _ rfl⟩
      | some p =>
        obtain ⟨β, hβ⟩ := hg.surj p
        exact ⟨⟨ν * (0 : Ordinal.{u}) + β.1, by simp [β.2.1], by
          simp only [mul_zero, zero_add]
          calc β.1 ≤ ν := β.2.2
            _ = ν * 1 := (mul_one ν).symm
            _ ≤ ν * ω := mul_le_mul_right one_lt_omega0.le ν⟩, by
          have hb := hf_block 0 β
          dsimp only at hb
          convert hb.trans (congrArg some hβ) using 2
          simp⟩
    have hopen0 : ∀ U : Set (IntSeg lam), (intTop 0 lam).IsOpen U → ((JTree.node0 (c + 1) kids).upsetTop 0).IsOpen (f '' U) := by
      rintro U hU _ ⟨x, hxU, rfl⟩ w hrel
      rcases unpack_mul_omega hν_pos (x := x) with hxl | ⟨m, β, hxeq⟩
      · rw [hf_top x hxl] at hrel
        cases w with
        | none => exact absurd hrel id
        | some p =>
          obtain ⟨b, _, hb, _, hsub⟩ := isOpen_intTop_iff.mp hU x hxU
          rw [hxl] at hb
          have hq_lt : b / ν < ω := by
            have hle_b : ν * (b / ν) ≤ b := by
              calc ν * (b / ν) ≤ ν * (b / ν) + b % ν := ord_le_add_right _ _
                _ = b := div_add_mod b ν
            have : ν * (b / ν) < ν * ω := lt_of_le_of_lt hle_b hb
            exact (ord_mul_lt_mul_iff_left hν_pos).mp this
          obtain ⟨m₀, hm₀⟩ := lt_omega0.mp hq_lt
          obtain ⟨γ, hγ⟩ := hg.surj p
          have hlt_blk : b < ν * ((m₀ + 1 : ℕ) : Ordinal.{u}) + γ.1 := calc
            b = ν * (b / ν) + b % ν := (div_add_mod b ν).symm
            _ < ν * (b / ν) + ν := (add_lt_add_iff_left _).mpr (mod_lt b hν_pos.ne')
            _ = ν * ((m₀ + 1 : ℕ) : Ordinal.{u}) := by rw [hm₀, Nat.cast_succ, mul_add_one]
            _ ≤ ν * ((m₀ + 1 : ℕ) : Ordinal.{u}) + γ.1 := ord_le_add_right _ _
          have hle_blk : ν * ((m₀ + 1 : ℕ) : Ordinal.{u}) + γ.1 ≤ lam := calc
            ν * ((m₀ + 1 : ℕ) : Ordinal.{u}) + γ.1 ≤ ν * ((m₀ + 2 : ℕ) : Ordinal.{u}) := by
              rw [Nat.cast_succ (m₀ + 1), mul_add_one]; exact add_le_add_right γ.2.2 _
            _ ≤ ν * ω := mul_le_mul_right (natCast_lt_omega0 (m₀ + 2)).le ν
          refine ⟨⟨ν * ((m₀ + 1 : ℕ) : Ordinal.{u}) + γ.1, le_trans γ.2.1 (ord_le_add_left _ _), hle_blk⟩,
            hsub _ hlt_blk (by rw [hxl]; exact hle_blk) (fun m => Fin.elim0 m), by rw [hf_block (m₀ + 1) γ, hγ]⟩
      · have hx_sub : x = ⟨ν * (m : Ordinal.{u}) + β.1,
            le_trans β.2.1 (ord_le_add_left _ _), by
              calc ν * (m : Ordinal.{u}) + β.1 ≤ ν * ((m + 1 : ℕ) : Ordinal.{u}) := by
                    rw [Nat.cast_succ, mul_add_one]; exact add_le_add_right β.2.2 _
                _ ≤ ν * ω := mul_le_mul_right (natCast_lt_omega0 (m + 1)).le ν⟩ := Subtype.ext hxeq
        rw [hx_sub, hf_block m β] at hrel
        cases w with
        | none => exact absurd hrel id
        | some p =>
          have hUr := isOpen_intTop_add_left_preimage (p := ν) (a := ν * (m : Ordinal.{u})) hU
          have hβU : β ∈ {γ : IntSeg ν | ∃ h : 1 ≤ ν * (m : Ordinal.{u}) + γ.1 ∧ ν * (m : Ordinal.{u}) + γ.1 ≤ lam,
              ⟨ν * (m : Ordinal.{u}) + γ.1, h⟩ ∈ U} := ⟨hxeq ▸ x.2, by convert hxU using 1; exact Subtype.ext hxeq.symm⟩
          obtain ⟨γ, ⟨hγs, hγU⟩, hγ⟩ := hg.open_k 0 _ hUr β hβU p hrel
          exact ⟨⟨ν * (m : Ordinal.{u}) + γ.1, hγs⟩, hγU, by rw [hf_block m γ, hγ]⟩
    have hcont0 : ∀ V : Set (JTree.node0 (c + 1) kids).Node, ((JTree.node0 (c + 1) kids).upsetTop 0).IsOpen V →
        (intTop 0 lam).IsOpen (f ⁻¹' V) := by
      intro V hV
      by_cases hnone : none ∈ V
      · convert (intTop 0 lam).isOpen_univ; ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        cases hfx : f x with
        | none => exact hnone
        | some p => exact hV none hnone (some p) trivial
      · have hVp : (intTop 0 ν).IsOpen (g ⁻¹' {p | some p ∈ V}) :=
          hg.cont_top {p | some p ∈ V} (fun p q hpq hp => hV (some p) hp (some q) hpq)
        have heq : f ⁻¹' V = ⋃ m : ℕ, {x : IntSeg lam | ∃ β : IntSeg ν, x.1 = ν * (m : Ordinal.{u}) + β.1 ∧
            β ∈ g ⁻¹' {p | some p ∈ V}} := by
          ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
          · intro hx
            rcases unpack_mul_omega hν_pos (x := x) with hxl | ⟨m, β, hxeq⟩
            · rw [hf_top x hxl] at hx; exact absurd hx hnone
            · have hx_sub : x = ⟨ν * (m : Ordinal.{u}) + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
              refine ⟨m, β, hxeq, ?_⟩
              have := hx; rw [hx_sub, hf_block m β] at this; exact this
          · rintro ⟨m, β, hxeq, hβ⟩
            have hx_sub : x = ⟨ν * (m : Ordinal.{u}) + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
            rw [hx_sub, hf_block m β]; exact hβ
        rw [heq]
        refine isOpen_intTop_iUnion fun m => isOpen_intTop_add_left_image (a := ν * (m : Ordinal.{u})) ?_ hVp
        calc ν * (m : Ordinal.{u}) + ν = ν * ((m + 1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_succ, mul_add_one]
          _ ≤ ν * ω := mul_le_mul_right (natCast_lt_omega0 (m + 1)).le ν
    have hdisc0 : ∀ x : IntSeg lam, ∃ U : Set (IntSeg lam), (intTop 0 lam).IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, f y = f x → y = x := by
      intro x
      rcases unpack_mul_omega hν_pos (x := x) with hxl | ⟨m, β, hxeq⟩
      · refine ⟨Set.univ, (intTop 0 lam).isOpen_univ, trivial, fun y _ hy => ?_⟩
        rw [hf_top x hxl] at hy
        rcases unpack_mul_omega hν_pos (x := y) with hyl | ⟨m', β', hyeq⟩
        · exact Subtype.ext (hyl.trans hxl.symm)
        · have hy_sub : y = ⟨ν * (m' : Ordinal.{u}) + β'.1, hyeq ▸ y.2⟩ := Subtype.ext hyeq
          rw [hy_sub, hf_block m' β'] at hy; cases hy
      · obtain ⟨U, hU, hβU, hd⟩ := hg.pwDisc_top β
        have hle_blk : ν * (m : Ordinal.{u}) + ν ≤ lam := by
          rw [← mul_add_one]; exact mul_le_mul_right (by simpa [Nat.cast_succ] using (natCast_lt_omega0 (m + 1)).le) ν
        refine ⟨{y | ∃ γ : IntSeg ν, y.1 = ν * (m : Ordinal.{u}) + γ.1 ∧ γ ∈ U},
          isOpen_intTop_add_left_image hle_blk hU, ⟨β, hxeq, hβU⟩, ?_⟩
        rintro y ⟨γ, hyeq, hγU⟩ hyf
        have hx_sub : x = ⟨ν * (m : Ordinal.{u}) + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
        have hy_sub : y = ⟨ν * (m : Ordinal.{u}) + γ.1, hyeq ▸ y.2⟩ := Subtype.ext hyeq
        rw [hx_sub, hy_sub, hf_block m γ, hf_block m β] at hyf
        have hγβ := hd γ hγU (Option.some.inj hyf)
        exact Subtype.ext (by rw [hyeq, hxeq, hγβ])
    refine ⟨lam, hlam1, hlam_lt, f,
      ⟨boxOp_preimage_of_dmap hopen0 hcont0 hdisc0,
       fun k U hU => by obtain rfl : k = 0 := Fin.eq_zero k; exact hopen0 U hU,
       (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
      hsurj, ?_, ?_, hcont0, hdisc0⟩
    · intro x; constructor
      · intro hx
        rcases unpack_mul_omega hν_pos (x := x) with hxl | ⟨m, β, hxeq⟩
        · exact hxl
        · have hx_sub : x = ⟨ν * (m : Ordinal.{u}) + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
          rw [hx_sub, hf_block m β] at hx; cases hx
      · exact hf_top x
    · intro w; cases w with
      | none =>
        have : fiberSet lam f none = {lam} := by
          ext α; simp only [fiberSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
          · rintro ⟨h, hf⟩
            rcases unpack_mul_omega hν_pos (x := ⟨α, h⟩) with hxl | ⟨m, β, hxeq⟩
            · exact hxl
            · have hx_sub : (⟨α, h⟩ : IntSeg lam) = ⟨ν * (m : Ordinal.{u}) + β.1, hxeq ▸ h⟩ := Subtype.ext hxeq
              rw [hx_sub, hf_block m β] at hf; cases hf
          · rintro rfl; exact ⟨⟨hlam1, le_rfl⟩, hf_top _ rfl⟩
        change fiberSet lam f none ∈ HSet 0 lam; rw [this]; exact H0_subset_HSet (H0_singleton lam lam)
      | some p =>
        have heq : fiberSet lam f (some p) = iterPos ν ω (fiberSet ν g p) := by
          ext α; simp only [fiberSet, iterPos, Set.mem_ofPred_eq]; constructor
          · rintro ⟨h, hf⟩
            rcases unpack_mul_omega hν_pos (x := ⟨α, h⟩) with hxl | ⟨m, β, hxeq⟩
            · rw [hf_top _ hxl] at hf; cases hf
            · have hx_sub : (⟨α, h⟩ : IntSeg lam) = ⟨ν * (m : Ordinal.{u}) + β.1, hxeq ▸ h⟩ := Subtype.ext hxeq
              rw [hx_sub, hf_block m β] at hf
              exact ⟨(m : Ordinal.{u}), natCast_lt_omega0 m, β.1, β.2.1, β.2.2, hxeq, β.2, Option.some.inj hf⟩
          · rintro ⟨γ, hγ, β, hβ1, hβν, rfl, ⟨_, hgp⟩⟩
            obtain ⟨m, rfl⟩ := lt_omega0.mp hγ
            have hle : ν * (m : Ordinal.{u}) + β ≤ lam := by
              calc ν * (m : Ordinal.{u}) + β ≤ ν * ((m + 1 : ℕ) : Ordinal.{u}) := by
                    rw [Nat.cast_succ, mul_add_one]; exact add_le_add_right hβν _
                _ ≤ ν * ω := mul_le_mul_right (natCast_lt_omega0 (m + 1)).le ν
            exact ⟨⟨le_trans hβ1 (ord_le_add_left _ _), hle⟩, by rw [hf_block m ⟨β, hβ1, hβν⟩, hgp]⟩
        change fiberSet lam f (some p) ∈ HSet 0 lam; rw [heq]
        exact H0_subset_HSet (iterPos_mem_H0_any hν_pos (by exact HSet_zero_iff.mp (hg.alg p)))



/-- `lastExp (ν * γ) = log ω ν + lastExp γ` for every limit ordinal `γ`. -/
lemma lastExp_mul_of_isSuccLimit {ν γ : Ordinal.{u}} (hν : 0 < ν) (hγ : Order.IsSuccLimit γ) :
    lastExp (ν * γ) = Ordinal.log ω ν + lastExp γ := by
  obtain ⟨ξ, hξ⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hγ.isSuccPrelimit
  have hξ_pos : 0 < ξ := by
    by_contra h0; push Not at h0; rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hξ
    exact hγ.bot_lt.ne' hξ
  have h1 : lastExp (ν * γ) = Ordinal.log ω ν + 1 + lastExp ξ := by
    rw [hξ, ← mul_assoc, mul_omega0_eq_opow_log_succ hν, lastExp_opow_mul_of_pos _ hξ_pos]
  have h2 : lastExp γ = 1 + lastExp ξ := by
    have hγ' : γ = ω ^ (1 : Ordinal.{u}) * ξ := by simpa [opow_one] using hξ
    rw [hγ', lastExp_opow_mul_of_pos 1 hξ_pos]
  rw [h1, h2, add_assoc]

/-- Pull back a `ϑ_k`-open set `V ⊆ IntSeg μ` along `x ↦ lastExp x - a` on `{x | a < lastExp x}`. -/
lemma isOpen_intTop_preimage_lastExp_sub {k : ℕ} {lam μ a : Ordinal.{u}}
    {V : Set (IntSeg μ)} (hV : (intTop k μ).IsOpen V) :
    (intTop (k + 1) lam).IsOpen
      {x : IntSeg lam | ∃ (h1 : a < lastExp x.1) (h2 : lastExp x.1 - a ≤ μ),
        ⟨lastExp x.1 - a,
          Order.one_le_iff_pos.mpr (by
            obtain ⟨d, hd, he⟩ := exists_pos_sub_of_lt h1; rwa [he, Ordinal.add_sub_cancel]),
          h2⟩ ∈ V} := by
  have hW : (intTop k (a + μ)).IsOpen
      {d : IntSeg (a + μ) | ∃ β : IntSeg μ, d.1 = a + β.1 ∧ β ∈ V} :=
    isOpen_intTop_add_left_image le_rfl hV
  have h1 := isOpen_intTop_preimage_lastExp_int (k := k) (lam := lam) (μ := a + μ) hW
  convert h1 using 1
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨hlt, hle, hmem⟩
    obtain ⟨d, hd_pos, hd_eq⟩ := exists_pos_sub_of_lt hlt
    have hsub : lastExp x.1 - a = d := by rw [hd_eq, Ordinal.add_sub_cancel]
    have h1l : 1 ≤ lastExp x.1 := by rw [hd_eq]; exact le_trans (Order.one_le_iff_pos.mpr hd_pos) (ord_le_add_left _ _)
    have h2l : lastExp x.1 ≤ a + μ := by rw [hd_eq]; exact add_le_add_right (hsub ▸ hle) a
    refine ⟨⟨h1l, h2l⟩, ⟨d, Order.one_le_iff_pos.mpr hd_pos, hsub ▸ hle⟩, hd_eq, ?_⟩
    convert hmem using 1; exact Subtype.ext hsub.symm
  · rintro ⟨_, β, hxeq, hβV⟩
    have hβ_pos : 0 < β.1 := lt_of_lt_of_le zero_lt_one β.2.1
    have hlt : a < lastExp x.1 := by rw [hxeq]; exact lt_add_of_pos_right a hβ_pos
    have hsub : lastExp x.1 - a = β.1 := by rw [hxeq, Ordinal.add_sub_cancel]
    refine ⟨hlt, hsub ▸ β.2.2, ?_⟩
    convert hβV using 1; exact Subtype.ext hsub

/-- Pull back a basic `ϑ_{k+1}`-nbhd of `x` (`a < lastExp x`) to a `ϑ_k`-nbhd of `lastExp x - a`. -/
lemma lastExp_sub_open_image {k : ℕ} {lam μ a : Ordinal.{u}}
    {x : IntSeg lam} (hlx : a < lastExp x.1) (hαμ : lastExp x.1 - a ≤ μ)
    {b : Ordinal.{u}} {c : Fin (k + 1) → Ordinal.{u}}
    (hb : b < x.1) (hc : ∀ m : Fin (k + 1), lastExp^[m.1 + 1] x.1 = 0 ∨ c m < lastExp^[m.1 + 1] x.1) :
    let α := lastExp x.1 - a
    ∃ (b' : Ordinal.{u}) (c' : Fin k → Ordinal.{u}),
      b' < α ∧
      (∀ m : Fin k, lastExp^[m.1 + 1] α = 0 ∨ c' m < lastExp^[m.1 + 1] α) ∧
      ∀ δ : IntSeg μ, b' < δ.1 → δ.1 ≤ α →
        (∀ m : Fin k, lastExp^[m.1 + 1] α = 0 ∨ c' m < lastExp^[m.1 + 1] δ.1) →
        ∃ y : IntSeg lam, b < y.1 ∧ y.1 ≤ x.1 ∧
          (∀ m : Fin (k + 1), lastExp^[m.1 + 1] x.1 = 0 ∨ c m < lastExp^[m.1 + 1] y.1) ∧
          lastExp y.1 = a + δ.1 := by
  have hpos : 0 < lastExp x.1 := lt_of_le_of_lt bot_le hlx
  obtain ⟨α, hα_pos, hαeq⟩ := exists_pos_sub_of_lt hlx
  have hsub : lastExp x.1 - a = α := by rw [hαeq, Ordinal.add_sub_cancel]
  obtain ⟨b₀, c₀, hb₀, hc₀, hgo⟩ := lastExp_open_image_pos hpos hb hc
  have hiter_α : ∀ m : ℕ, lastExp^[m + 1] (lastExp x.1) = lastExp^[m + 1] α := fun m => by
    rw [hαeq]; exact lastExp_iter_add_of_pos m a hα_pos
  let b' := b₀ - a
  have hb' : b' < α := by
    dsimp only [b']
    by_cases hba : b₀ < a
    · rw [Ordinal.sub_eq_zero_iff_le.mpr hba.le]; exact hα_pos
    · push Not at hba; obtain ⟨r, hr⟩ := exists_sub_of_le hba
      rw [hr, Ordinal.add_sub_cancel]; rw [hr, hαeq] at hb₀; exact (add_lt_add_iff_left a).mp hb₀
  refine ⟨b', c₀, by rw [hsub]; exact hb',
    fun m => by rw [hsub, ← hiter_α m.1]; exact hc₀ m, fun δ h1 h2 h3 => ?_⟩
  have hδ_pos : 0 < δ.1 := lt_of_lt_of_le zero_lt_one δ.2.1
  have h1' : b₀ < a + δ.1 := by
    by_cases hba : b₀ < a
    · exact lt_of_lt_of_le hba (ord_le_add_right a δ.1)
    · push Not at hba; obtain ⟨r, hr⟩ := exists_sub_of_le hba
      change b₀ - a < δ.1 at h1; rw [hr, Ordinal.add_sub_cancel] at h1; rw [hr]; exact (add_lt_add_iff_left a).mpr h1
  rw [hsub] at h2 h3
  have h2' : a + δ.1 ≤ lastExp x.1 := by rw [hαeq]; exact add_le_add_right h2 a
  have h3' : ∀ m : Fin k, lastExp^[m.1 + 1] (lastExp x.1) = 0 ∨ c₀ m < lastExp^[m.1 + 1] (a + δ.1) := fun m => by
    rw [hiter_α m.1, lastExp_iter_add_of_pos m.1 a hδ_pos]; exact h3 m
  exact hgo (a + δ.1) h1' h2' h3'

/-- `f⁻¹(A)` is `ϑ_{k+1}`-discrete in `L` when `A` is `ϑ_k`-discrete in `IntSeg μ`. -/
lemma isDisc_intTop_preimage_lastExp_sub {k : ℕ} {lam μ a : Ordinal.{u}}
    {A : Set (IntSeg μ)} {x : IntSeg lam} (hlx : a < lastExp x.1) (hαμ : lastExp x.1 - a ≤ μ)
    {V : Set (IntSeg μ)} (hV : (intTop k μ).IsOpen V)
    (hαV : (⟨lastExp x.1 - a,
      Order.one_le_iff_pos.mpr (by obtain ⟨d, hd, he⟩ := exists_pos_sub_of_lt hlx; rwa [he, Ordinal.add_sub_cancel]),
      hαμ⟩ : IntSeg μ) ∈ V)
    (hVdisc : ∀ β ∈ V, β ∈ A → β.1 = lastExp x.1 - a) :
    ∃ U : Set (IntSeg lam), (intTop (k + 1) lam).IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, (∃ (h1 : a < lastExp y.1) (h2 : lastExp y.1 - a ≤ μ),
        (⟨lastExp y.1 - a,
          Order.one_le_iff_pos.mpr (by obtain ⟨d, hd, he⟩ := exists_pos_sub_of_lt h1; rwa [he, Ordinal.add_sub_cancel]),
          h2⟩ : IntSeg μ) ∈ A) → y = x := by
  have hO1 := isOpen_intTop_preimage_lastExp_sub (lam := lam) (μ := μ) (a := a) hV
  obtain ⟨O2, hO2, hxO2, hO2d⟩ := lastExp_fiber_discrete lam x
  refine ⟨_, (intTop (k + 1) lam).isOpen_inter _ _ hO1 (intTop_mono (Nat.zero_le _) lam _ hO2),
    ⟨⟨hlx, hαμ, hαV⟩, hxO2⟩, ?_⟩
  rintro y ⟨⟨h1, h2, hyV⟩, hyO2⟩ ⟨_, _, hyA⟩
  have heq_sub : lastExp y.1 - a = lastExp x.1 - a := hVdisc _ hyV hyA
  have hly : lastExp y.1 = lastExp x.1 := by
    obtain ⟨d1, _, hd1⟩ := exists_pos_sub_of_lt h1
    obtain ⟨d2, _, hd2⟩ := exists_pos_sub_of_lt hlx
    rw [hd1, hd2, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel] at heq_sub
    rw [hd1, hd2, heq_sub]
  exact hO2d y hyO2 hly

/-- Case `ht_0 = 0` of Lemma 6.1: `JTree.node top 0 kids0`. -/
lemma lkey_ht0 {n : ℕ} (top : JTree n) (kids0 : Fin 0 → JTree (n + 1))
    {μ : Ordinal.{u}} (hμ1 : 1 ≤ μ) (hμlt : μ < omegaTower.{u} (n + 2))
    {g : IntSeg μ → top.Node} (hg : IsSuitable μ top g) :
    ∃ (lam : Ordinal.{u}) (_ : 1 ≤ lam) (_ : lam < omegaTower.{u} (n + 3))
      (f : IntSeg lam → (JTree.node top 0 kids0).Node), IsSuitable lam (JTree.node top 0 kids0) f := by
  obtain ⟨μ₀, hμeq⟩ := exists_sub_of_le hμ1
  have hμ₀_lt : μ₀ < omegaTower.{u} (n + 2) := lt_of_le_of_lt (ord_le_add_left 1 μ₀) (hμeq ▸ hμlt)
  let lam := ω ^ μ₀
  have hlam1 : 1 ≤ lam := Order.one_le_iff_pos.mpr (opow_omega_pos μ₀)
  have hlam_lt : lam < omegaTower.{u} (n + 3) := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr hμ₀_lt
  have hlast_le : ∀ x : IntSeg lam, lastExp x.1 ≤ μ₀ := fun x => by
    rcases eq_or_lt_of_le x.2.2 with heq | hlt
    · rw [heq, lastExp_opow]
    · exact (lastExp_lt_of_lt_opow (lt_of_lt_of_le zero_lt_one x.2.1) hlt).le
  let g₀ : ∀ α : Ordinal.{u}, α ≤ μ₀ → top.Node := fun α hα =>
    g ⟨1 + α, ord_le_add_right 1 α, by rw [hμeq]; exact add_le_add_right hα 1⟩
  let f : IntSeg lam → (JTree.node top 0 kids0).Node := fun x => Sum.inl (g₀ (lastExp x.1) (hlast_le x))
  have hlast_eq_iff : ∀ x : IntSeg lam, lastExp x.1 = μ₀ ↔ x.1 = lam := fun x => by
    constructor
    · intro h; apply le_antisymm x.2.2
      change ω ^ μ₀ ≤ x.1; rw [← h]; exact opow_lastExp_le (lt_of_lt_of_le zero_lt_one x.2.1)
    · intro hx; rw [hx]; exact lastExp_opow μ₀
  have hg₀_pre : ∀ {k : ℕ} {W : Set top.Node},
      (intTop k μ).IsOpen (g ⁻¹' W) →
      (icardTop k (μ₀ + 1)).IsOpen {α : OrdSeg (μ₀ + 1) | ∃ h : α.1 ≤ μ₀, g₀ α.1 h ∈ W} := by
    intro k W hW
    rw [isOpen_icardTop_iff]
    rintro α ⟨hα, hmem⟩
    obtain ⟨b, c, hb, hc, hsub⟩ := isOpen_intTop_iff.mp hW
      ⟨1 + α.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right hα 1⟩ hmem
    by_cases hα0 : α.1 = 0
    · exact Or.inl hα0
    · right
      have hα_pos : 0 < α.1 := pos_iff_ne_zero.mpr hα0
      have hb' : b - 1 < α.1 := by
        by_cases hb1 : b < 1
        · rw [Ordinal.sub_eq_zero_iff_le.mpr hb1.le]; exact hα_pos
        · push Not at hb1; obtain ⟨r, hr⟩ := exists_sub_of_le hb1
          rw [hr, Ordinal.add_sub_cancel]; rw [hr] at hb; exact (add_lt_add_iff_left 1).mp hb
      have hiter_α : ∀ m : ℕ, lastExp^[m + 1] (1 + α.1) = lastExp^[m + 1] α.1 := fun m =>
        lastExp_iter_add_of_pos m 1 hα_pos
      refine ⟨b - 1, c, hb', fun m => by rw [← hiter_α m.1]; exact hc m, fun β ⟨h1, h2, h3⟩ => ?_⟩
      have hβ_pos : 0 < β.1 := lt_of_le_of_lt bot_le h1
      have h1' : b < 1 + β.1 := by
        by_cases hb1 : b < 1
        · exact lt_of_lt_of_le hb1 (ord_le_add_right 1 β.1)
        · push Not at hb1; obtain ⟨r, hr⟩ := exists_sub_of_le hb1
          rw [hr, Ordinal.add_sub_cancel] at h1; rw [hr]; exact (add_lt_add_iff_left 1).mpr h1
      have h2' : 1 + β.1 ≤ 1 + α.1 := add_le_add_right h2 1
      have h3' : ∀ m : Fin k, lastExp^[m.1 + 1] (1 + α.1) = 0 ∨ c m < lastExp^[m.1 + 1] (1 + β.1) := fun m => by
        rw [hiter_α m.1, lastExp_iter_add_of_pos m.1 1 hβ_pos]; exact h3 m
      exact ⟨h2.trans hα, hsub ⟨1 + β.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (h2.trans hα) 1⟩ h1' h2' h3'⟩
  have hopen : ∀ k : Fin (n + 2), ∀ U : Set (IntSeg lam), (intTop k.1 lam).IsOpen U →
      ((JTree.node top 0 kids0).upsetTop k).IsOpen (f '' U) := by
    rintro k U hU _ ⟨x, hxU, rfl⟩ w hrel
    cases k with | mk kv hkv =>
    cases kv with
    | zero => cases w with | inl _ => exact False.elim hrel | inr p => exact Fin.elim0 p.1
    | succ k' =>
      cases w with
      | inr p => exact Fin.elim0 p.1
      | inl b =>
        change top.rel ⟨k', by omega⟩ (g₀ (lastExp x.1) (hlast_le x)) b at hrel
        obtain ⟨b₀, c₀, hb₀, hc₀, hsub⟩ := isOpen_intTop_iff.mp hU x hxU
        by_cases h0 : lastExp x.1 = 0
        · have hW : (intTop k' μ).IsOpen {z : IntSeg μ | z.1 = 1} := by simpa [zero_add] using isOpen_intTop_singleton_succ k' μ 0
          have hg0 : g ⟨1, le_rfl, hμ1⟩ = g₀ (lastExp x.1) (hlast_le x) := by
            simp only [g₀]; congr 1; exact Subtype.ext (show 1 = 1 + lastExp x.1 by rw [h0, add_zero])
          obtain ⟨y, hy1, hyb⟩ := hg.morph.j2 ⟨k', by omega⟩ _ hW _ ⟨⟨1, le_rfl, hμ1⟩, rfl, rfl⟩ b (by rwa [hg0])
          rw [show y = ⟨1, le_rfl, hμ1⟩ from Subtype.ext hy1, hg0] at hyb
          exact ⟨x, hxU, by change Sum.inl (g₀ (lastExp x.1) (hlast_le x)) = Sum.inl b; exact congrArg Sum.inl hyb⟩
        · have hlx : 0 < lastExp x.1 := pos_iff_ne_zero.mpr h0
          obtain ⟨b', c', hb', hc', hgo⟩ := lastExp_open_image_pos hlx hb₀ hc₀
          let α_pt : IntSeg μ := ⟨1 + lastExp x.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (hlast_le x) 1⟩
          let α_seg : OrdSeg (μ + 1) := ⟨α_pt.1, ord_lt_add_one_of_le α_pt.2.2⟩
          let W : Set (IntSeg μ) := {z | ⟨z.1, ord_lt_add_one_of_le z.2.2⟩ ∈ basicNbhd k' (μ + 1) α_seg (1 + b') c'}
          have hiter_α : ∀ m : ℕ, lastExp^[m + 1] α_seg.1 = lastExp^[m + 1] (lastExp x.1) := fun m =>
            lastExp_iter_add_of_pos m 1 hlx
          have hW_open : (intTop k' μ).IsOpen W :=
            ⟨basicNbhd k' (μ + 1) α_seg (1 + b') c', isOpen_basicNbhd k' (μ + 1) α_seg (1 + b') c', rfl⟩
          have hα_in : α_pt ∈ W :=
            mem_basicNbhd ((add_lt_add_iff_left 1).mpr hb') (fun m => by rw [hiter_α m.1]; exact hc' m)
          obtain ⟨z, hzW, hzb⟩ := hg.morph.j2 ⟨k', by omega⟩ W hW_open _ ⟨α_pt, hα_in, rfl⟩ b hrel
          have hz1 : 1 + b' < z.1 := hzW.1
          have hz2 : z.1 ≤ 1 + lastExp x.1 := hzW.2.1
          have hzgt1 : 1 < z.1 := lt_of_le_of_lt (ord_le_add_right 1 b') hz1
          obtain ⟨δ, hδ_pos, hzeq⟩ := exists_pos_sub_of_lt hzgt1
          have hb'δ : b' < δ := by rw [hzeq] at hz1; exact (add_lt_add_iff_left 1).mp hz1
          have hδα : δ ≤ lastExp x.1 := by rw [hzeq] at hz2; exact (add_le_add_iff_left 1).mp hz2
          have hδc : ∀ m : Fin k', lastExp^[m.1 + 1] (lastExp x.1) = 0 ∨ c' m < lastExp^[m.1 + 1] δ := fun m => by
            have hm := hzW.2.2 m
            rw [hiter_α m.1, hzeq, lastExp_iter_add_of_pos m.1 1 hδ_pos] at hm
            exact hm
          obtain ⟨y, hy1, hy2, hy3, hly⟩ := hgo δ hb'δ hδα hδc
          refine ⟨y, hsub y hy1 hy2 hy3, ?_⟩
          have : (⟨1 + lastExp y.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (hlast_le y) 1⟩ : IntSeg μ) = z :=
            Subtype.ext (show 1 + lastExp y.1 = z.1 by rw [hly, hzeq])
          change Sum.inl (g ⟨1 + lastExp y.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (hlast_le y) 1⟩) = Sum.inl b
          exact congrArg Sum.inl (by rw [this, hzb])
  have hcont : ∀ V : Set (JTree.node top 0 kids0).Node,
      ((JTree.node top 0 kids0).upsetTop ⟨n + 1, Nat.lt_succ_self _⟩).IsOpen V →
      (intTop (n + 1) lam).IsOpen (f ⁻¹' V) := by
    intro V hV
    have hVtop : (top.upsetTop ⟨n, Nat.lt_succ_self n⟩).IsOpen {a | Sum.inl a ∈ V} :=
      fun a ha b hab => hV (Sum.inl a) ha (Sum.inl b) (by change top.rel ⟨n, Nat.lt_succ_self n⟩ a b; exact hab)
    have h1 := isOpen_intTop_preimage_lastExp (lam := lam) (μ := μ₀) (hg₀_pre (hg.cont_top _ hVtop))
    convert h1 using 1; ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, f]
    exact ⟨fun hx => ⟨ord_lt_add_one_of_le (hlast_le x), hlast_le x, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  have hdisc_from_g : ∀ {k : ℕ} {x : IntSeg lam} {V : Set (IntSeg μ)},
      (intTop k μ).IsOpen V →
      (⟨1 + lastExp x.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (hlast_le x) 1⟩ : IntSeg μ) ∈ V →
      (∀ z ∈ V, g z = g₀ (lastExp x.1) (hlast_le x) →
        z.1 = 1 + lastExp x.1) →
      ∃ U : Set (IntSeg lam), (intTop (k + 1) lam).IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, f y = f x → y = x := by
    intro k x V hV hxV hVd
    have hO1 : (intTop (k + 1) lam).IsOpen
        {y : IntSeg lam | ∃ h : lastExp y.1 < μ₀ + 1, ∃ hl : lastExp y.1 ≤ μ₀,
          ⟨1 + lastExp y.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right hl 1⟩ ∈ V} := by
      have hV' : (icardTop k (μ₀ + 1)).IsOpen
          {α : OrdSeg (μ₀ + 1) | ∃ h : α.1 ≤ μ₀,
            ⟨1 + α.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right h 1⟩ ∈ V} := by
        rw [isOpen_icardTop_iff]; rintro α ⟨hα, hmem⟩
        obtain ⟨b, c, hb, hc, hsub⟩ := isOpen_intTop_iff.mp hV _ hmem
        by_cases hα0 : α.1 = 0
        · exact Or.inl hα0
        · right
          have hα_pos : 0 < α.1 := pos_iff_ne_zero.mpr hα0
          have hb' : b - 1 < α.1 := by
            by_cases hb1 : b < 1
            · rw [Ordinal.sub_eq_zero_iff_le.mpr hb1.le]; exact hα_pos
            · push Not at hb1; obtain ⟨r, hr⟩ := exists_sub_of_le hb1
              rw [hr, Ordinal.add_sub_cancel]; rw [hr] at hb; exact (add_lt_add_iff_left 1).mp hb
          have hiter_α : ∀ m : ℕ, lastExp^[m + 1] (1 + α.1) = lastExp^[m + 1] α.1 := fun m =>
            lastExp_iter_add_of_pos m 1 hα_pos
          refine ⟨b - 1, c, hb', fun m => by rw [← hiter_α m.1]; exact hc m, fun β ⟨h1, h2, h3⟩ => ?_⟩
          have hβ_pos : 0 < β.1 := lt_of_le_of_lt bot_le h1
          have h1' : b < 1 + β.1 := by
            by_cases hb1 : b < 1
            · exact lt_of_lt_of_le hb1 (ord_le_add_right 1 β.1)
            · push Not at hb1; obtain ⟨r, hr⟩ := exists_sub_of_le hb1
              rw [hr, Ordinal.add_sub_cancel] at h1; rw [hr]; exact (add_lt_add_iff_left 1).mpr h1
          have h2' : 1 + β.1 ≤ 1 + α.1 := add_le_add_right h2 1
          have h3' : ∀ m : Fin k, lastExp^[m.1 + 1] (1 + α.1) = 0 ∨ c m < lastExp^[m.1 + 1] (1 + β.1) := fun m => by
            rw [hiter_α m.1, lastExp_iter_add_of_pos m.1 1 hβ_pos]; exact h3 m
          exact ⟨h2.trans hα, hsub ⟨1 + β.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (h2.trans hα) 1⟩ h1' h2' h3'⟩
      exact isOpen_intTop_preimage_lastExp (lam := lam) (μ := μ₀) hV'
    obtain ⟨O2, hO2, hxO2, hO2d⟩ := lastExp_fiber_discrete lam x
    refine ⟨_, (intTop (k + 1) lam).isOpen_inter _ _ hO1 (intTop_mono (Nat.zero_le _) lam _ hO2),
      ⟨⟨ord_lt_add_one_of_le (hlast_le x), hlast_le x, hxV⟩, hxO2⟩, ?_⟩
    rintro y ⟨⟨_, hyl, hyV⟩, hyO2⟩ hfy
    have hgy : g ⟨1 + lastExp y.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right hyl 1⟩ =
        g₀ (lastExp x.1) (hlast_le x) := Sum.inl.inj hfy
    have hly : lastExp y.1 = lastExp x.1 := add_left_cancel (hVd _ hyV hgy)
    exact hO2d y hyO2 hly
  have hdisc : ∀ x : IntSeg lam, ∃ U : Set (IntSeg lam), (intTop (n + 1) lam).IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, f y = f x → y = x := fun x => by
    obtain ⟨V, hV, hxV, hVd⟩ := hg.pwDisc_top ⟨1 + lastExp x.1, ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (hlast_le x) 1⟩
    exact hdisc_from_g hV hxV (fun z hz heq => congrArg Subtype.val (hVd z hz heq))
  have hroot_iff : ∀ w : (JTree.node top 0 kids0).Node, (JTree.node top 0 kids0).isHRoot 1 w ↔ w = Sum.inl top.root := by
    intro w; cases w with
    | inr p => exact Fin.elim0 p.1
    | inl a =>
      constructor
      · intro hroot
        rcases top.root_reach a with rfl | ⟨j, _, hj⟩
        · rfl
        · exfalso; exact hroot (Sum.inl top.root) ⟨j.succ, Nat.succ_le_succ (Nat.zero_le _),
            by rw [JTree.rel_succ_inl]; exact hj⟩
      · intro ha; obtain rfl : a = top.root := Sum.inl.inj ha; intro u ⟨j, hj, hrel⟩
        cases j with | mk jv hjv => cases jv with
        | zero => exact absurd hj (by simp)
        | succ j' => cases u with
          | inr p => exact Fin.elim0 p.1
          | inl b =>
            change top.rel ⟨j', by omega⟩ b top.root at hrel
            exact top.root_not_rel ⟨j', by omega⟩ b hrel
  refine ⟨lam, hlam1, hlam_lt, f,
    ⟨boxOp_preimage_of_dmap (hopen ⟨n + 1, Nat.lt_succ_self _⟩) hcont hdisc, hopen, ?_, ?_⟩,
    ?_, ?_, ?_, hcont, hdisc⟩
  · -- j3
    intro k hk w hroot
    cases k with
    | zero =>
      have hw := (hroot_iff w).mp hroot; subst hw
      refine ⟨?_, ?_⟩
      · convert isOpen_intTop_Iio 0 lam lam
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor
        · rintro ⟨j, _, hrel⟩
          by_contra hge; push Not at hge
          have hxl : x.1 = lam := le_antisymm x.2.2 hge
          have hfx : f x = Sum.inl top.root := by
            simp only [f, g₀]
            have : lastExp x.1 = μ₀ := (hlast_eq_iff x).mpr hxl
            congr 1; exact (hg.root_eq _).mpr (show 1 + lastExp x.1 = μ by rw [this, hμeq])
          rw [hfx] at hrel; exact (JTree.node top 0 kids0).rel_irrefl j _ hrel
        · intro hlt
          have hne : g₀ (lastExp x.1) (hlast_le x) ≠ top.root := by
            intro heq
            have h1 : 1 + lastExp x.1 = μ := (hg.root_eq _).mp heq
            have h2 : lastExp x.1 = μ₀ := add_left_cancel (h1.trans hμeq)
            exact hlt.ne ((hlast_eq_iff x).mp h2)
          rcases top.root_reach (g₀ (lastExp x.1) (hlast_le x)) with heq | ⟨j, _, hj⟩
          · exact absurd heq hne
          · exact ⟨j.succ, Nat.zero_le _, by rw [JTree.rel_succ_inl]; exact hj⟩
      · convert (intTop 0 lam).isOpen_univ; ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rcases top.root_reach (g₀ (lastExp x.1) (hlast_le x)) with heq | ⟨j, _, hj⟩
        · left; change Sum.inl (g₀ (lastExp x.1) (hlast_le x)) = Sum.inl top.root; exact congrArg Sum.inl heq
        · right; exact ⟨j.succ, Nat.zero_le _, by rw [JTree.rel_succ_inl]; exact hj⟩
    | succ k' =>
      cases w with
      | inr p => exact Fin.elim0 p.1
      | inl a =>
        have ha : top.isHRoot (k' + 1) a := fun u ⟨j, hj, hrel⟩ =>
          hroot (Sum.inl u) ⟨j.succ, Nat.succ_le_succ hj, by rw [JTree.rel_succ_inl]; exact hrel⟩
        obtain ⟨hO1, hO2⟩ := hg.morph.j3 k' (by omega) a ha
        refine ⟨?_, ?_⟩
        · convert isOpen_intTop_preimage_lastExp (lam := lam) (μ := μ₀) (hg₀_pre hO1)
          ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, f, JTree.relStar]
          constructor
          · rintro ⟨j, hj, hrel⟩; cases j with | mk jv hjv => cases jv with
            | zero => exact absurd hj (by simp)
            | succ j' =>
              dsimp at hj
              simp only [JTree.rel, dif_pos (Nat.lt_of_succ_lt_succ hjv)] at hrel
              exact ⟨ord_lt_add_one_of_le (hlast_le x), hlast_le x, ⟨j', by omega⟩, by dsimp; omega, hrel⟩
          · rintro ⟨_, _, j, hj, hrel⟩
            exact ⟨j.succ, Nat.succ_le_succ hj, by rw [JTree.rel_succ_inl]; exact hrel⟩
        · convert isOpen_intTop_preimage_lastExp (lam := lam) (μ := μ₀) (hg₀_pre hO2)
          ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, f, JTree.relStar]
          constructor
          · rintro (heq | ⟨j, hj, hrel⟩)
            · exact ⟨ord_lt_add_one_of_le (hlast_le x), hlast_le x, Or.inl (Sum.inl.inj heq)⟩
            · cases j with | mk jv hjv => cases jv with
              | zero => exact absurd hj (by simp)
              | succ j' =>
                dsimp at hj
                simp only [JTree.rel, dif_pos (Nat.lt_of_succ_lt_succ hjv)] at hrel
                exact ⟨ord_lt_add_one_of_le (hlast_le x), hlast_le x, Or.inr ⟨⟨j', by omega⟩, by dsimp; omega, hrel⟩⟩
          · rintro ⟨_, _, heq | ⟨j, hj, hrel⟩⟩
            · left; exact congrArg Sum.inl heq
            · right; exact ⟨j.succ, Nat.succ_le_succ hj, by rw [JTree.rel_succ_inl]; exact hrel⟩
  · -- j4
    intro k hk w hroot x hx
    cases k with
    | zero =>
      have hw := (hroot_iff w).mp hroot; subst hw
      have hxl : x.1 = lam := by
        have h1 : 1 + lastExp x.1 = μ := (hg.root_eq _).mp (Sum.inl.inj hx)
        exact (hlast_eq_iff x).mp (add_left_cancel (h1.trans hμeq))
      refine ⟨Set.univ, (intTop 0 lam).isOpen_univ, trivial, fun y _ hy => ?_⟩
      have hyl : y.1 = lam := by
        have h1 : 1 + lastExp y.1 = μ := (hg.root_eq _).mp (Sum.inl.inj hy)
        exact (hlast_eq_iff y).mp (add_left_cancel (h1.trans hμeq))
      exact Subtype.ext (hyl.trans hxl.symm)
    | succ k' =>
      cases w with
      | inr p => exact Fin.elim0 p.1
      | inl a =>
        have ha : top.isHRoot (k' + 1) a := fun u ⟨j, hj, hrel⟩ =>
          hroot (Sum.inl u) ⟨j.succ, Nat.succ_le_succ hj, by rw [JTree.rel_succ_inl]; exact hrel⟩
        have hgxa : g₀ (lastExp x.1) (hlast_le x) = a := Sum.inl.inj hx
        obtain ⟨V, hV, hxV, hVd⟩ := hg.morph.j4 k' (by omega) a ha _ hgxa
        obtain ⟨U, hU, hxU, hUd⟩ := hdisc_from_g hV hxV (fun z hz heq => congrArg Subtype.val (hVd z hz (heq.trans hgxa)))
        exact ⟨U, hU, hxU, fun y hy hfy => hUd y hy (hfy.trans hx.symm)⟩
  · -- surj
    intro w; cases w with
    | inr p => exact Fin.elim0 p.1
    | inl a =>
      obtain ⟨z, hz⟩ := hg.surj a
      have hz_ge : 1 ≤ z.1 := z.2.1
      obtain ⟨α, hα⟩ := exists_sub_of_le hz_ge
      have hαμ₀ : α ≤ μ₀ := by have := z.2.2; rw [hα, hμeq] at this; exact (add_le_add_iff_left 1).mp this
      have hy_seg : 1 ≤ ω ^ α ∧ ω ^ α ≤ lam :=
        ⟨Order.one_le_iff_pos.mpr (opow_omega_pos α), opow_le_opow_right omega0_pos hαμ₀⟩
      refine ⟨⟨ω ^ α, hy_seg⟩, ?_⟩
      simp only [f, g₀]
      have : (⟨1 + lastExp (ω ^ α), ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (hlast_le ⟨ω ^ α, hy_seg⟩) 1⟩ : IntSeg μ) = z :=
        Subtype.ext (show 1 + lastExp (ω ^ α) = z.1 by rw [lastExp_opow, ← hα])
      rw [this, hz]
  · -- root_eq
    intro x; change Sum.inl (g₀ (lastExp x.1) (hlast_le x)) = Sum.inl top.root ↔ x.1 = lam
    simp only [Sum.inl.injEq, g₀, hg.root_eq, hμeq]
    constructor
    · intro h; exact (hlast_eq_iff x).mp (add_left_cancel h)
    · intro h; change 1 + lastExp x.1 = 1 + μ₀; rw [(hlast_eq_iff x).mpr h]
  · -- alg
    intro w; cases w with
    | inr p => exact Fin.elim0 p.1
    | inl a =>
      have hA : {α | 1 + α ∈ fiberSet μ g a} ∈ HSet n μ₀ :=
        sub1Set_mem_HSet (by rw [← hμeq]; exact hg.alg a)
      have hA' : {α | 1 + α ∈ fiberSet μ g a} ∩ Set.Iio (μ₀ + 1) ∈ HSet n lam :=
        HSet_inter_Iio_mem (HSet_succ_iff.mpr hA)
      have hpre : lastExp ⁻¹' ({α | 1 + α ∈ fiberSet μ g a} ∩ Set.Iio (μ₀ + 1)) ∈ HSet (n + 1) lam :=
        HSet_preimage_lastExp hA'
      have hI : Set.Icc (1 : Ordinal.{u}) lam ∈ HSet (n + 1) lam :=
        H0_subset_HSet (H0_inter (H0_Ici lam 1) (H0_Iic lam lam))
      have heq : fiberSet lam f (Sum.inl a) =
          Set.Icc 1 lam ∩ lastExp ⁻¹' ({α | 1 + α ∈ fiberSet μ g a} ∩ Set.Iio (μ₀ + 1)) := by
        ext α; simp only [fiberSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc,
          Set.mem_preimage, Set.mem_Iio, f, g₀]; constructor
        · rintro ⟨⟨h1, h2⟩, hfa⟩
          exact ⟨⟨h1, h2⟩, ⟨⟨ord_le_add_right 1 _, by rw [hμeq]; exact add_le_add_right (hlast_le ⟨α, h1, h2⟩) 1⟩, Sum.inl.inj hfa⟩,
            ord_lt_add_one_of_le (hlast_le ⟨α, h1, h2⟩)⟩
        · rintro ⟨⟨h1, h2⟩, ⟨_, hfa⟩, _⟩
          exact ⟨⟨h1, h2⟩, congrArg Sum.inl hfa⟩
      rw [heq]; exact HSet_inter hI hpre

/-- Helper: unpack `x ∈ IntSeg (ν * ω^μ)` into `L` (`log ω ν < lastExp x`) or `M`. -/
lemma unpack_mul_opow {ν μ : Ordinal.{u}} (hν : 0 < ν) (hμ : 1 ≤ μ) {x : IntSeg (ν * ω ^ μ)} :
    (∃ γ : Ordinal.{u}, Order.IsSuccLimit γ ∧ γ ≤ ω ^ μ ∧ x.1 = ν * γ) ∨
    (∃ γ : Ordinal.{u}, γ < ω ^ μ ∧ ∃ β : IntSeg ν, x.1 = ν * γ + β.1) := by
  have hdiv_eq : x.1 = ν * (x.1 / ν) + x.1 % ν := (div_add_mod x.1 ν).symm
  by_cases hmod0 : x.1 % ν = 0
  · rw [hmod0, add_zero] at hdiv_eq
    have hq_pos : 0 < x.1 / ν := by
      by_contra h0; push Not at h0; rw [nonpos_iff_eq_zero.mp h0, mul_zero] at hdiv_eq
      exact (lt_of_lt_of_le zero_lt_one x.2.1).ne' hdiv_eq
    have hq_le : x.1 / ν ≤ ω ^ μ := by
      have := x.2.2; rw [hdiv_eq] at this; exact (ord_mul_le_mul_iff_left hν).mp this
    by_cases hql : Order.IsSuccLimit (x.1 / ν)
    · exact Or.inl ⟨x.1 / ν, hql, hq_le, hdiv_eq⟩
    · obtain ⟨γ, hγeq⟩ := ord_eq_succ_of_not_isSuccLimit hq_pos hql
      exact Or.inr ⟨γ, by rw [hγeq] at hq_le; exact lt_of_lt_of_le (lt_add_one γ) hq_le,
        ⟨ν, Order.one_le_iff_pos.mpr hν, le_rfl⟩, by rw [hdiv_eq, hγeq, mul_add_one]⟩
  · have hm_pos : 0 < x.1 % ν := pos_iff_ne_zero.mpr hmod0
    have hm_lt : x.1 % ν < ν := mod_lt x.1 hν.ne'
    have hq_lt : x.1 / ν < ω ^ μ := by
      by_contra hge; push Not at hge
      have : ν * ω ^ μ < x.1 := calc ν * ω ^ μ ≤ ν * (x.1 / ν) := mul_le_mul_right hge ν
        _ < ν * (x.1 / ν) + x.1 % ν := lt_add_of_pos_right _ hm_pos
        _ = x.1 := hdiv_eq.symm
      exact this.not_ge x.2.2
    exact Or.inr ⟨x.1 / ν, hq_lt, ⟨x.1 % ν, Order.one_le_iff_pos.mpr hm_pos, hm_lt.le⟩, hdiv_eq⟩

/-- Case `ht_0 > 0` of Lemma 6.1: `JTree.node top (t₀ :: ts)`. -/
lemma lkey_step {n c : ℕ} (top : JTree n) (kids : Fin c → JTree (n + 1))
    {μ : Ordinal.{u}} (hμ1 : 1 ≤ μ) (hμlt : μ < omegaTower.{u} (n + 2))
    {h : IntSeg μ → top.Node} (hh : IsSuitable μ top h)
    {ν : Ordinal.{u}} (hν1 : 1 ≤ ν) (hνlt : ν < omegaTower.{u} (n + 3))
    {g : IntSeg ν → sumNode kids} (hg : IsSumSuitable ν kids g) :
    ∃ (lam : Ordinal.{u}) (_ : 1 ≤ lam) (_ : lam < omegaTower.{u} (n + 3))
      (f : IntSeg lam → (JTree.node top c kids).Node), IsSuitable lam (JTree.node top c kids) f := by
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν1
  set a := Ordinal.log ω ν
  let lam := ν * ω ^ μ
  have hpow_ge : 1 ≤ ω ^ μ := Order.one_le_iff_pos.mpr (opow_omega_pos μ)
  have hlam1 : 1 ≤ lam := by simpa [mul_one] using mul_le_mul' hν1 hpow_ge
  have hlam_lt : lam < omegaTower.{u} (n + 3) :=
    mul_lt_omegaTower (by omega : 2 ≤ n + 3) hνlt ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr hμlt)
  have hL_char : ∀ x : IntSeg lam, a < lastExp x.1 ↔
      ∃ γ : Ordinal.{u}, Order.IsSuccLimit γ ∧ γ ≤ ω ^ μ ∧ x.1 = ν * γ := fun x => by
    rw [← mul_div_limit_iff_log_lt_lastExp hν_pos]; constructor
    · rintro ⟨hmod, hlim⟩
      have hdiv := (div_add_mod x.1 ν).symm; rw [hmod, add_zero] at hdiv
      refine ⟨x.1 / ν, hlim, ?_, hdiv⟩
      have := x.2.2; rw [hdiv] at this; exact (ord_mul_le_mul_iff_left hν_pos).mp this
    · rintro ⟨γ, hγ, _, hxeq⟩
      rw [hxeq, Ordinal.mul_mod, mul_div_cancel _ hν_pos.ne']; exact ⟨rfl, hγ⟩
  have hL_bound : ∀ x : IntSeg lam, a < lastExp x.1 →
      1 ≤ lastExp x.1 - a ∧ lastExp x.1 - a ≤ μ := fun x hlx => by
    obtain ⟨γ, hγlim, hγle, hxeq⟩ := (hL_char x).mp hlx
    have hly : lastExp x.1 = a + lastExp γ := by rw [hxeq]; exact lastExp_mul_of_isSuccLimit hν_pos hγlim
    have hsub : lastExp x.1 - a = lastExp γ := by rw [hly, Ordinal.add_sub_cancel]
    rw [hsub]
    refine ⟨Order.one_le_iff_pos.mpr (lastExp_pos_iff_isSuccLimit.mpr hγlim), ?_⟩
    rcases eq_or_lt_of_le hγle with rfl | hlt
    · rw [lastExp_opow]
    · exact (lastExp_lt_of_lt_opow hγlim.bot_lt hlt).le
  let f : IntSeg lam → (JTree.node top c kids).Node := fun x =>
    if hl : a < lastExp x.1 then
      Sum.inl (h ⟨lastExp x.1 - a, hL_bound x hl⟩)
    else
      have hup := (unpack_mul_opow hν_pos hμ1 (x := x)).resolve_left (fun hex => hl ((hL_char x).mpr hex))
      Sum.inr (g hup.choose_spec.2.choose)
  have hf_L : ∀ x : IntSeg lam, ∀ hl : a < lastExp x.1,
      f x = Sum.inl (h ⟨lastExp x.1 - a, hL_bound x hl⟩) := fun x hl => by
    change dite (a < lastExp x.1) (fun hl' => Sum.inl (h ⟨lastExp x.1 - a, hL_bound x hl'⟩)) _ = _
    exact dif_pos hl
  have hf_L_eq : ∀ (γ : Ordinal.{u}) (hγlim : Order.IsSuccLimit γ) (hγle : γ ≤ ω ^ μ),
      let x : IntSeg lam := ⟨ν * γ,
        by simpa [mul_one] using mul_le_mul' hν1 (Order.one_le_iff_pos.mpr hγlim.bot_lt),
        mul_le_mul_right hγle ν⟩
      f x = Sum.inl (h ⟨lastExp γ, Order.one_le_iff_pos.mpr (lastExp_pos_iff_isSuccLimit.mpr hγlim),
        by rcases eq_or_lt_of_le hγle with rfl | hlt
           · rw [lastExp_opow]
           · exact (lastExp_lt_of_lt_opow hγlim.bot_lt hlt).le⟩) := by
    intro γ hγlim hγle
    have hly : lastExp (ν * γ) = a + lastExp γ := lastExp_mul_of_isSuccLimit hν_pos hγlim
    have hl : a < lastExp (ν * γ) := by rw [hly]; exact lt_add_of_pos_right a (lastExp_pos_iff_isSuccLimit.mpr hγlim)
    dsimp only
    have h1x : 1 ≤ ν * γ := by simpa [mul_one] using mul_le_mul' hν1 (Order.one_le_iff_pos.mpr hγlim.bot_lt)
    have h2x : ν * γ ≤ lam := mul_le_mul_right hγle ν
    rw [hf_L ⟨ν * γ, h1x, h2x⟩ hl]; congr 2; exact Subtype.ext (show lastExp (ν * γ) - a = lastExp γ by rw [hly, Ordinal.add_sub_cancel])
  have hf_M : ∀ (γ : Ordinal.{u}) (hγlt : γ < ω ^ μ) (β : IntSeg ν),
      let x : IntSeg lam := ⟨ν * γ + β.1,
        le_trans β.2.1 (ord_le_add_left _ _),
        by calc ν * γ + β.1 ≤ ν * (γ + 1) := by rw [mul_add_one]; exact add_le_add_right β.2.2 _
            _ ≤ ν * ω ^ μ := mul_le_mul_right (Order.succ_le_of_lt hγlt) ν⟩
      f x = Sum.inr (g β) := by
    intro γ hγlt β
    have hnotL : ¬ a < lastExp (ν * γ + β.1) := by
      intro hl
      obtain ⟨hmod, hlim⟩ := (mul_div_limit_iff_log_lt_lastExp hν_pos _).mpr hl
      rcases lt_or_eq_of_le β.2.2 with hlt | heq
      · have hmod' : β.1 = 0 := by rw [Ordinal.mul_add_mod_self, mod_eq_of_lt hlt] at hmod; exact hmod
        exact (lt_of_lt_of_le zero_lt_one β.2.1).ne' hmod'
      · have hlim' : Order.IsSuccLimit (γ + 1) := by rw [heq, ← mul_add_one, mul_div_cancel _ hν_pos.ne'] at hlim; exact hlim
        exact Order.not_isSuccLimit_succ γ hlim'
    refine (dif_neg hnotL).trans ?_
    have hup := (unpack_mul_opow hν_pos hμ1 (x := ⟨ν * γ + β.1,
      le_trans β.2.1 (ord_le_add_left _ _),
      by calc ν * γ + β.1 ≤ ν * (γ + 1) := by rw [mul_add_one]; exact add_le_add_right β.2.2 _
          _ ≤ ν * ω ^ μ := mul_le_mul_right (Order.succ_le_of_lt hγlt) ν⟩)).resolve_left
      (fun hex => hnotL ((hL_char _).mpr hex))
    have heq_eq : ν * hup.choose + hup.choose_spec.2.choose.1 = ν * γ + β.1 :=
      hup.choose_spec.2.choose_spec.symm
    have hβ_eq : hup.choose_spec.2.choose = β := by
      apply Subtype.ext
      by_cases h1 : hup.choose_spec.2.choose.1 = ν
      · by_cases h2 : β.1 = ν
        · rw [h1, h2]
        · exfalso
          have hm1 : (ν * hup.choose + hup.choose_spec.2.choose.1) % ν = 0 := by
            rw [h1, ← mul_add_one, Ordinal.mul_mod]
          rw [heq_eq, Ordinal.mul_add_mod_self, mod_eq_of_lt (lt_of_le_of_ne β.2.2 h2)] at hm1
          exact (lt_of_lt_of_le zero_lt_one β.2.1).ne' hm1
      · by_cases h2 : β.1 = ν
        · exfalso
          have hm1 : (ν * γ + β.1) % ν = 0 := by rw [h2, ← mul_add_one, Ordinal.mul_mod]
          rw [← heq_eq, Ordinal.mul_add_mod_self, mod_eq_of_lt (lt_of_le_of_ne hup.choose_spec.2.choose.2.2 h1)] at hm1
          exact (lt_of_lt_of_le zero_lt_one hup.choose_spec.2.choose.2.1).ne' hm1
        · have hm := congrArg (· % ν) heq_eq
          rw [Ordinal.mul_add_mod_self, Ordinal.mul_add_mod_self,
            mod_eq_of_lt (lt_of_le_of_ne hup.choose_spec.2.choose.2.2 h1),
            mod_eq_of_lt (lt_of_le_of_ne β.2.2 h2)] at hm
          exact hm
    exact congrArg Sum.inr (congrArg g hβ_eq)
  have hf_M_unpack : ∀ x : IntSeg lam, ¬ a < lastExp x.1 →
      ∃ γ < ω ^ μ, ∃ β : IntSeg ν, x.1 = ν * γ + β.1 ∧ f x = Sum.inr (g β) := by
    intro x hnl
    obtain ⟨γ, hγlt, β, hxeq⟩ := (unpack_mul_opow hν_pos hμ1 (x := x)).resolve_left (fun hex => hnl ((hL_char x).mpr hex))
    have hx_sub : x = ⟨ν * γ + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
    exact ⟨γ, hγlt, β, hxeq, by rw [hx_sub]; exact hf_M γ hγlt β⟩
  have hM_open : ∀ {k : ℕ} {V : Set (IntSeg ν)}, (intTop k ν).IsOpen V →
      (intTop k lam).IsOpen {x : IntSeg lam | ¬ a < lastExp x.1 ∧
        ∃ γ < ω ^ μ, ∃ β : IntSeg ν, x.1 = ν * γ + β.1 ∧ β ∈ V} := by
    intro k V hV
    have heq : {x : IntSeg lam | ¬ a < lastExp x.1 ∧
        ∃ γ < ω ^ μ, ∃ β : IntSeg ν, x.1 = ν * γ + β.1 ∧ β ∈ V} =
        ⋃ γ : {g : Ordinal.{u} // g < ω ^ μ},
          {x : IntSeg lam | ∃ β : IntSeg ν, x.1 = ν * γ.1 + β.1 ∧ β ∈ V} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
      · rintro ⟨_, γ, hγ, β, hx, hβ⟩; exact ⟨⟨γ, hγ⟩, β, hx, hβ⟩
      · rintro ⟨⟨γ, hγ⟩, β, hx, hβ⟩
        refine ⟨?_, γ, hγ, β, hx, hβ⟩
        intro hl; obtain ⟨hmod, hlim⟩ := (mul_div_limit_iff_log_lt_lastExp hν_pos _).mpr hl
        rw [hx] at hmod hlim
        rcases lt_or_eq_of_le β.2.2 with hlt | heq
        · rw [Ordinal.mul_add_mod_self, mod_eq_of_lt hlt] at hmod; exact (lt_of_lt_of_le zero_lt_one β.2.1).ne' hmod
        · rw [heq, ← mul_add_one, mul_div_cancel _ hν_pos.ne'] at hlim
          exact Order.not_isSuccLimit_succ γ hlim
    rw [heq]; refine isOpen_intTop_iUnion fun γ => isOpen_intTop_add_left_image (a := ν * γ.1) ?_ hV
    calc ν * γ.1 + ν = ν * (γ.1 + 1) := (mul_add_one ν γ.1).symm
      _ ≤ ν * ω ^ μ := mul_le_mul_right (Order.succ_le_of_lt γ.2) ν
  have hL_pre : ∀ {k : ℕ} {W : Set top.Node}, (intTop k μ).IsOpen (h ⁻¹' W) →
      (intTop (k + 1) lam).IsOpen {x : IntSeg lam | ∃ hl : a < lastExp x.1,
        h ⟨lastExp x.1 - a, hL_bound x hl⟩ ∈ W} := by
    intro k W hW
    convert isOpen_intTop_preimage_lastExp_sub (lam := lam) (μ := μ) (a := a) hW using 1
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨hl, hm⟩ => ⟨hl, (hL_bound x hl).2, hm⟩, fun ⟨hl, _, hm⟩ => ⟨hl, hm⟩⟩
  have hopen : ∀ k : Fin (n + 2), ∀ U : Set (IntSeg lam), (intTop k.1 lam).IsOpen U →
      ((JTree.node top c kids).upsetTop k).IsOpen (f '' U) := by
    rintro k U hU _ ⟨x, hxU, rfl⟩ w hrel
    by_cases hl : a < lastExp x.1
    · rw [hf_L x hl] at hrel
      cases k with | mk kv hkv => cases kv with
      | zero =>
        cases w with
        | inl _ => exact absurd hrel id
        | inr p =>
          obtain ⟨γ, hγlim, hγle, hxeq⟩ := (hL_char x).mp hl
          obtain ⟨b, _, hb, _, hsub⟩ := isOpen_intTop_iff.mp hU x hxU
          rw [hxeq] at hb
          have hq_lt : b / ν < γ := by
            have hle_b : ν * (b / ν) ≤ b := by
              calc ν * (b / ν) ≤ ν * (b / ν) + b % ν := ord_le_add_right _ _
                _ = b := div_add_mod b ν
            have : ν * (b / ν) < ν * γ := lt_of_le_of_lt hle_b hb
            exact (ord_mul_lt_mul_iff_left hν_pos).mp this
          have hq1_lt : b / ν + 1 < γ := hγlim.succ_lt hq_lt
          obtain ⟨β, hβ⟩ := hg.surj p
          have hb_lt : b < ν * (b / ν + 1) + β.1 := calc
            b = ν * (b / ν) + b % ν := (div_add_mod b ν).symm
            _ < ν * (b / ν) + ν := (add_lt_add_iff_left _).mpr (mod_lt b hν_pos.ne')
            _ = ν * (b / ν + 1) := (mul_add_one ν _).symm
            _ ≤ ν * (b / ν + 1) + β.1 := ord_le_add_right _ _
          have hle_x : ν * (b / ν + 1) + β.1 ≤ x.1 := by
            rw [hxeq]
            calc ν * (b / ν + 1) + β.1 ≤ ν * (b / ν + 1) + ν := add_le_add_right β.2.2 _
              _ = ν * ((b / ν + 1) + 1) := (mul_add_one ν _).symm
              _ ≤ ν * γ := mul_le_mul_right (Order.succ_le_of_lt hq1_lt) ν
          refine ⟨⟨ν * (b / ν + 1) + β.1, le_trans β.2.1 (ord_le_add_left _ _), hle_x.trans x.2.2⟩,
            hsub _ hb_lt hle_x (fun m => Fin.elim0 m), by rw [hf_M (b / ν + 1) (hq1_lt.trans_le hγle) β, hβ]⟩
      | succ k' =>
        cases w with
        | inr _ => exact absurd hrel id
        | inl b =>
          change top.rel ⟨k', by omega⟩ (h ⟨lastExp x.1 - a, hL_bound x hl⟩) b at hrel
          obtain ⟨b₀, c₀, hb₀, hc₀, hsub⟩ := isOpen_intTop_iff.mp hU x hxU
          obtain ⟨b', c', hb', hc', hgo⟩ := lastExp_sub_open_image hl (hL_bound x hl).2 hb₀ hc₀
          let α_pt : IntSeg μ := ⟨lastExp x.1 - a, hL_bound x hl⟩
          let α_seg : OrdSeg (μ + 1) := ⟨α_pt.1, ord_lt_add_one_of_le α_pt.2.2⟩
          let W : Set (IntSeg μ) := {z | ⟨z.1, ord_lt_add_one_of_le z.2.2⟩ ∈ basicNbhd k' (μ + 1) α_seg b' c'}
          have hW : (intTop k' μ).IsOpen W := ⟨_, isOpen_basicNbhd k' (μ + 1) α_seg b' c', rfl⟩
          have hα_in : α_pt ∈ W := mem_basicNbhd hb' hc'
          obtain ⟨δ, hδW, hδb⟩ := hh.morph.j2 ⟨k', by omega⟩ W hW _ ⟨α_pt, hα_in, rfl⟩ b hrel
          obtain ⟨y, hy1, hy2, hy3, hly⟩ := hgo δ hδW.1 hδW.2.1 hδW.2.2
          have hyl : a < lastExp y.1 := by rw [hly]; exact lt_add_of_pos_right a (lt_of_lt_of_le zero_lt_one δ.2.1)
          refine ⟨y, hsub y hy1 hy2 hy3, ?_⟩
          rw [hf_L y hyl]
          have : (⟨lastExp y.1 - a, hL_bound y hyl⟩ : IntSeg μ) = δ :=
            Subtype.ext (show lastExp y.1 - a = δ.1 by rw [hly, Ordinal.add_sub_cancel])
          rw [this, hδb]
    · obtain ⟨γ, hγlt, β, hxeq, hfx⟩ := hf_M_unpack x hl
      rw [hfx] at hrel
      cases w with
      | inl _ => cases k with | mk kv _ => cases kv <;> exact absurd hrel id
      | inr p =>
        have hUr := isOpen_intTop_add_left_preimage (p := ν) (a := ν * γ) hU
        have hβU : β ∈ {δ : IntSeg ν | ∃ hs : 1 ≤ ν * γ + δ.1 ∧ ν * γ + δ.1 ≤ lam,
            ⟨ν * γ + δ.1, hs⟩ ∈ U} := ⟨hxeq ▸ x.2, by convert hxU using 1; exact Subtype.ext hxeq.symm⟩
        obtain ⟨δ, ⟨hδs, hδU⟩, hδp⟩ := hg.open_k k _ hUr β hβU p ((rel_inr_inr top kids k (g β) p).mp hrel)
        exact ⟨⟨ν * γ + δ.1, hδs⟩, hδU, by rw [hf_M γ hγlt δ, hδp]⟩
  have hcont : ∀ V : Set (JTree.node top c kids).Node,
      ((JTree.node top c kids).upsetTop ⟨n + 1, Nat.lt_succ_self _⟩).IsOpen V →
      (intTop (n + 1) lam).IsOpen (f ⁻¹' V) := by
    intro V hV
    have hVtop : (top.upsetTop ⟨n, Nat.lt_succ_self n⟩).IsOpen {u | Sum.inl u ∈ V} :=
      fun u hu v huv => hV (Sum.inl u) hu (Sum.inl v)
        (by change top.rel ⟨n, Nat.lt_succ_self n⟩ u v; exact huv)
    have hVs : (intTop (n + 1) ν).IsOpen (g ⁻¹' {p | Sum.inr p ∈ V}) :=
      hg.cont_top {p | Sum.inr p ∈ V} (fun p q hpq hp => hV (Sum.inr p) hp (Sum.inr q) hpq)
    have heq : f ⁻¹' V =
        {x : IntSeg lam | ∃ hl : a < lastExp x.1, h ⟨lastExp x.1 - a, hL_bound x hl⟩ ∈ {u | Sum.inl u ∈ V}} ∪
        {x : IntSeg lam | ¬ a < lastExp x.1 ∧ ∃ γ < ω ^ μ, ∃ β : IntSeg ν, x.1 = ν * γ + β.1 ∧
          β ∈ g ⁻¹' {p | Sum.inr p ∈ V}} := by
      ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]; constructor
      · intro hx
        by_cases hl : a < lastExp x.1
        · left; rw [hf_L x hl] at hx; exact ⟨hl, hx⟩
        · right; obtain ⟨γ, hγlt, β, hxeq, hfx⟩ := hf_M_unpack x hl
          rw [hfx] at hx; exact ⟨hl, γ, hγlt, β, hxeq, hx⟩
      · rintro (⟨hl, hx⟩ | ⟨_, γ, hγlt, β, hxeq, hx⟩)
        · rw [hf_L x hl]; exact hx
        · have hx_sub : x = ⟨ν * γ + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
          rw [hx_sub, hf_M γ hγlt β]; exact hx
    rw [heq]; exact isOpen_intTop_union (hL_pre (hh.cont_top _ hVtop)) (hM_open hVs)
  have hdisc : ∀ x : IntSeg lam, ∃ U : Set (IntSeg lam), (intTop (n + 1) lam).IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, f y = f x → y = x := fun x => by
    by_cases hl : a < lastExp x.1
    · obtain ⟨V, hV, hxV, hVd⟩ := hh.pwDisc_top ⟨lastExp x.1 - a, hL_bound x hl⟩
      obtain ⟨U, hU, hxU, hUd⟩ := isDisc_intTop_preimage_lastExp_sub (lam := lam) (μ := μ) (a := a)
        (A := {δ | h δ = h ⟨lastExp x.1 - a, hL_bound x hl⟩}) hl (hL_bound x hl).2 hV hxV
        (fun β hβ heq => congrArg Subtype.val (hVd β hβ heq))
      refine ⟨U, hU, hxU, fun y hy hfy => hUd y hy ?_⟩
      rw [hf_L x hl] at hfy
      by_cases hly : a < lastExp y.1
      · rw [hf_L y hly] at hfy; exact ⟨hly, (hL_bound y hly).2, Sum.inl.inj hfy⟩
      · obtain ⟨_, _, _, _, hfy'⟩ := hf_M_unpack y hly; rw [hfy'] at hfy; cases hfy
    · obtain ⟨γ, hγlt, β, hxeq, hfx⟩ := hf_M_unpack x hl
      obtain ⟨V, hV, hβV, hVd⟩ := hg.pwDisc_top β
      have hle_blk : ν * γ + ν ≤ lam := by
        rw [← mul_add_one]; exact mul_le_mul_right (Order.succ_le_of_lt hγlt) ν
      refine ⟨{y | ∃ δ : IntSeg ν, y.1 = ν * γ + δ.1 ∧ δ ∈ V},
        isOpen_intTop_add_left_image hle_blk hV, ⟨β, hxeq, hβV⟩, ?_⟩
      rintro y ⟨δ, hyeq, hδV⟩ hfy
      have hy_sub : y = ⟨ν * γ + δ.1, hyeq ▸ y.2⟩ := Subtype.ext hyeq
      rw [hy_sub, hf_M γ hγlt δ, hfx] at hfy
      exact Subtype.ext (by rw [hyeq, hxeq, congrArg Subtype.val (hVd δ hδV (Sum.inr.inj hfy))])
  have hroot_inl_iff : ∀ u : top.Node, (JTree.node top c kids).isHRoot 1 (Sum.inl u) ↔ u = top.root := by
    intro u; constructor
    · intro hr; rcases top.root_reach u with rfl | ⟨j, _, hj⟩
      · rfl
      · exfalso; exact hr (Sum.inl top.root) ⟨j.succ, Nat.succ_le_succ (Nat.zero_le _),
          by rw [JTree.rel_succ_inl]; exact hj⟩
    · rintro rfl u' ⟨j, hj, hrel⟩; cases j with | mk jv hjv => cases jv with
      | zero => exact absurd hj (by simp)
      | succ j' => cases u' with
        | inr _ => exact hrel
        | inl b =>
          change top.rel ⟨j', by omega⟩ b top.root at hrel
          exact top.root_not_rel ⟨j', by omega⟩ b hrel
  have hf_root : ∀ x : IntSeg lam, f x = Sum.inl top.root ↔ x.1 = lam := fun x => by
    constructor
    · intro hfx
      by_cases hl : a < lastExp x.1
      · rw [hf_L x hl] at hfx
        have hsub : lastExp x.1 - a = μ := (hh.root_eq ⟨lastExp x.1 - a, hL_bound x hl⟩).mp (Sum.inl.inj hfx)
        obtain ⟨γ, hγlim, hγle, hxeq⟩ := (hL_char x).mp hl
        have hly := lastExp_mul_of_isSuccLimit hν_pos hγlim
        have hlg : lastExp γ = μ := by rw [hxeq, hly, Ordinal.add_sub_cancel] at hsub; exact hsub
        have hγeq : γ = ω ^ μ := le_antisymm hγle (by rw [← hlg]; exact opow_lastExp_le hγlim.bot_lt)
        rw [hxeq, hγeq]
      · obtain ⟨_, _, _, _, hfx'⟩ := hf_M_unpack x hl; rw [hfx'] at hfx; cases hfx
    · rintro hxl
      have hγlim : Order.IsSuccLimit (ω ^ μ) := by
        obtain ⟨m, hm⟩ := exists_sub_of_le hμ1
        rw [hm, opow_add, opow_one]; exact isSuccLimit_of_omega0_mul_pos (opow_omega_pos m)
      have hx_sub : x = ⟨ν * ω ^ μ, by simpa [mul_one] using mul_le_mul' hν1 (Order.one_le_iff_pos.mpr hγlim.bot_lt), le_rfl⟩ := Subtype.ext hxl
      rw [hx_sub, hf_L_eq (ω ^ μ) hγlim le_rfl]
      congr 2; exact (hh.root_eq _).mpr (lastExp_opow μ)
  refine ⟨lam, hlam1, hlam_lt, f,
    ⟨boxOp_preimage_of_dmap (hopen ⟨n + 1, Nat.lt_succ_self _⟩) hcont hdisc, hopen, ?_, ?_⟩,
    ?_, hf_root, ?_, hcont, hdisc⟩
  · -- j3
    intro k hk w hroot
    cases w with
    | inr p =>
      have hp : sumIsHRoot kids (k + 1) p := fun q ⟨j, hj, hrel⟩ =>
        hroot (Sum.inr q) ⟨j, hj, (rel_inr_inr top kids j q p).mpr hrel⟩
      obtain ⟨hO1, hO2⟩ := hg.j3 k (by omega) p hp
      refine ⟨?_, ?_⟩
      · convert hM_open hO1; ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, JTree.relStar, sumRelStar]; constructor
        · rintro ⟨j, hj, hrel⟩
          by_cases hl : a < lastExp x.1
          · rw [hf_L x hl] at hrel
            cases j with | mk jv _ => cases jv with | zero => exact False.elim hrel | succ _ => exact False.elim hrel
          · obtain ⟨γ, hγlt, β, hxeq, hfx⟩ := hf_M_unpack x hl; rw [hfx] at hrel
            exact ⟨hl, γ, hγlt, β, hxeq, j, hj, (rel_inr_inr top kids j p (g β)).mp hrel⟩
        · rintro ⟨hl, γ, hγlt, β, hxeq, j, hj, hrel⟩
          have hx_sub : x = ⟨ν * γ + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
          rw [hx_sub, hf_M γ hγlt β]; exact ⟨j, hj, (rel_inr_inr top kids j p (g β)).mpr hrel⟩
      · convert hM_open hO2; ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, JTree.relStar, sumRelStar]; constructor
        · rintro (heq | ⟨j, hj, hrel⟩)
          · by_cases hl : a < lastExp x.1
            · rw [hf_L x hl] at heq; cases heq
            · obtain ⟨γ, hγlt, β, hxeq, hfx⟩ := hf_M_unpack x hl; rw [hfx] at heq
              exact ⟨hl, γ, hγlt, β, hxeq, Or.inl (Sum.inr.inj heq)⟩
          · by_cases hl : a < lastExp x.1
            · rw [hf_L x hl] at hrel
              cases j with | mk jv _ => cases jv with | zero => exact False.elim hrel | succ _ => exact False.elim hrel
            · obtain ⟨γ, hγlt, β, hxeq, hfx⟩ := hf_M_unpack x hl; rw [hfx] at hrel
              exact ⟨hl, γ, hγlt, β, hxeq, Or.inr ⟨j, hj, (rel_inr_inr top kids j p (g β)).mp hrel⟩⟩
        · rintro ⟨hl, γ, hγlt, β, hxeq, heq | ⟨j, hj, hrel⟩⟩
          · left; have hx_sub : x = ⟨ν * γ + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
            rw [hx_sub, hf_M γ hγlt β]; exact congrArg Sum.inr heq
          · right; have hx_sub : x = ⟨ν * γ + β.1, hxeq ▸ x.2⟩ := Subtype.ext hxeq
            rw [hx_sub, hf_M γ hγlt β]; exact ⟨j, hj, (rel_inr_inr top kids j p (g β)).mpr hrel⟩
    | inl u =>
      cases k with
      | zero =>
        obtain rfl : u = top.root := (hroot_inl_iff u).mp hroot
        refine ⟨?_, ?_⟩
        · convert isOpen_intTop_Iio 0 lam lam
          ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor
          · rintro ⟨j, _, hrel⟩; by_contra hge; push Not at hge
            have hfx := (hf_root x).mpr (le_antisymm x.2.2 hge)
            rw [hfx] at hrel; exact (JTree.node top c kids).rel_irrefl j _ hrel
          · intro hlt
            have hne : f x ≠ Sum.inl top.root := fun hfx => hlt.ne ((hf_root x).mp hfx)
            by_cases hl : a < lastExp x.1
            · rw [hf_L x hl] at hne ⊢
              rcases top.root_reach (h ⟨lastExp x.1 - a, hL_bound x hl⟩) with heq | ⟨j, _, hj⟩
              · exact absurd (congrArg Sum.inl heq) hne
              · exact ⟨j.succ, Nat.zero_le _, by rw [JTree.rel_succ_inl]; exact hj⟩
            · obtain ⟨_, _, _, _, hfx⟩ := hf_M_unpack x hl; rw [hfx]; exact ⟨0, Nat.zero_le _, trivial⟩
        · convert (intTop 0 lam).isOpen_univ; ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          by_cases hl : a < lastExp x.1
          · rw [hf_L x hl]
            rcases top.root_reach (h ⟨lastExp x.1 - a, hL_bound x hl⟩) with heq | ⟨j, _, hj⟩
            · left; exact congrArg Sum.inl heq
            · right; exact ⟨j.succ, Nat.zero_le _, by rw [JTree.rel_succ_inl]; exact hj⟩
          · right; obtain ⟨_, _, _, _, hfx⟩ := hf_M_unpack x hl; rw [hfx]; exact ⟨0, Nat.zero_le _, trivial⟩
      | succ k' =>
        have hu : top.isHRoot (k' + 1) u := fun v ⟨j, hj, hrel⟩ =>
          hroot (Sum.inl v) ⟨j.succ, Nat.succ_le_succ hj, by rw [JTree.rel_succ_inl]; exact hrel⟩
        obtain ⟨hO1, hO2⟩ := hh.morph.j3 k' (by omega) u hu
        refine ⟨?_, ?_⟩
        · convert hL_pre hO1; ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, JTree.relStar]; constructor
          · rintro ⟨j, hj, hrel⟩
            by_cases hl : a < lastExp x.1
            · rw [hf_L x hl] at hrel
              cases j with | mk jv hjv => cases jv with
              | zero => exact absurd hj (by simp)
              | succ j' =>
                dsimp at hj
                change top.rel ⟨j', by omega⟩ u (h ⟨lastExp x.1 - a, hL_bound x hl⟩) at hrel
                exact ⟨hl, ⟨j', by omega⟩, by dsimp; omega, hrel⟩
            · obtain ⟨_, _, _, _, hfx⟩ := hf_M_unpack x hl; rw [hfx] at hrel
              cases j with | mk jv _ => cases jv with | zero => exact absurd hj (by simp) | succ _ => exact absurd hrel id
          · rintro ⟨hl, j, hj, hrel⟩; exact ⟨j.succ, Nat.succ_le_succ hj, by rw [hf_L x hl, JTree.rel_succ_inl]; exact hrel⟩
        · convert hL_pre hO2; ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, JTree.relStar]; constructor
          · rintro (heq | ⟨j, hj, hrel⟩)
            · by_cases hl : a < lastExp x.1
              · rw [hf_L x hl] at heq; exact ⟨hl, Or.inl (Sum.inl.inj heq)⟩
              · obtain ⟨_, _, _, _, hfx⟩ := hf_M_unpack x hl; rw [hfx] at heq; cases heq
            · by_cases hl : a < lastExp x.1
              · rw [hf_L x hl] at hrel
                cases j with | mk jv hjv => cases jv with
                | zero => exact absurd hj (by simp)
                | succ j' =>
                  dsimp at hj
                  change top.rel ⟨j', by omega⟩ u (h ⟨lastExp x.1 - a, hL_bound x hl⟩) at hrel
                  exact ⟨hl, Or.inr ⟨⟨j', by omega⟩, by dsimp; omega, hrel⟩⟩
              · obtain ⟨_, _, _, _, hfx⟩ := hf_M_unpack x hl; rw [hfx] at hrel
                cases j with | mk jv _ => cases jv with | zero => exact absurd hj (by simp) | succ _ => exact absurd hrel id
          · rintro ⟨hl, heq | ⟨j, hj, hrel⟩⟩
            · left; rw [hf_L x hl]; exact congrArg Sum.inl heq
            · right; exact ⟨j.succ, Nat.succ_le_succ hj, by rw [hf_L x hl, JTree.rel_succ_inl]; exact hrel⟩
  · -- j4
    intro k hk w hroot x hx
    cases w with
    | inr p =>
      have hp : sumIsHRoot kids (k + 1) p := fun q ⟨j, hj, hrel⟩ =>
        hroot (Sum.inr q) ⟨j, hj, (rel_inr_inr top kids j q p).mpr hrel⟩
      by_cases hl : a < lastExp x.1
      · rw [hf_L x hl] at hx; cases hx
      · obtain ⟨γ, hγlt, β, hxeq, hfx⟩ := hf_M_unpack x hl; rw [hfx] at hx
        obtain ⟨V, hV, hβV, hVd⟩ := hg.j4 k (by omega) p hp β (Sum.inr.inj hx)
        have hle_blk : ν * γ + ν ≤ lam := by
          rw [← mul_add_one]; exact mul_le_mul_right (Order.succ_le_of_lt hγlt) ν
        refine ⟨{y | ∃ δ : IntSeg ν, y.1 = ν * γ + δ.1 ∧ δ ∈ V},
          isOpen_intTop_add_left_image hle_blk hV, ⟨β, hxeq, hβV⟩, ?_⟩
        rintro y ⟨δ, hyeq, hδV⟩ hfy
        have hy_sub : y = ⟨ν * γ + δ.1, hyeq ▸ y.2⟩ := Subtype.ext hyeq
        rw [hy_sub, hf_M γ hγlt δ] at hfy
        exact Subtype.ext (by rw [hyeq, hxeq, congrArg Subtype.val (hVd δ hδV (Sum.inr.inj hfy))])
    | inl u =>
      cases k with
      | zero =>
        obtain rfl : u = top.root := (hroot_inl_iff u).mp hroot
        have hxl := (hf_root x).mp hx
        exact ⟨Set.univ, (intTop 0 lam).isOpen_univ, trivial, fun y _ hy =>
          Subtype.ext (((hf_root y).mp hy).trans hxl.symm)⟩
      | succ k' =>
        have hu : top.isHRoot (k' + 1) u := fun v ⟨j, hj, hrel⟩ =>
          hroot (Sum.inl v) ⟨j.succ, Nat.succ_le_succ hj, by rw [JTree.rel_succ_inl]; exact hrel⟩
        by_cases hl : a < lastExp x.1
        · rw [hf_L x hl] at hx; have hαu := Sum.inl.inj hx
          obtain ⟨V, hV, hxV, hVd⟩ := hh.morph.j4 k' (by omega) u hu _ hαu
          obtain ⟨U, hU, hxU, hUd⟩ := isDisc_intTop_preimage_lastExp_sub (lam := lam) (μ := μ) (a := a)
            (A := {δ | h δ = u}) hl (hL_bound x hl).2 hV hxV
            (fun β hβ heq => congrArg Subtype.val (hVd β hβ heq))
          refine ⟨U, hU, hxU, fun y hy hfy => hUd y hy ?_⟩
          by_cases hly : a < lastExp y.1
          · rw [hf_L y hly] at hfy; exact ⟨hly, (hL_bound y hly).2, Sum.inl.inj hfy⟩
          · obtain ⟨_, _, _, _, hfy'⟩ := hf_M_unpack y hly; rw [hfy'] at hfy; cases hfy
        · obtain ⟨_, _, _, _, hfx'⟩ := hf_M_unpack x hl; rw [hfx'] at hx; cases hx
  · -- surj
    intro w; cases w with
    | inl u =>
      obtain ⟨δ, hδ⟩ := hh.surj u
      have hγlim : Order.IsSuccLimit (ω ^ δ.1) := by
        obtain ⟨m, hm⟩ := exists_sub_of_le δ.2.1
        rw [hm, opow_add, opow_one]; exact isSuccLimit_of_omega0_mul_pos (opow_omega_pos m)
      have hγle : ω ^ δ.1 ≤ ω ^ μ := opow_le_opow_right omega0_pos δ.2.2
      refine ⟨⟨ν * ω ^ δ.1,
        by simpa [mul_one] using mul_le_mul' hν1 (Order.one_le_iff_pos.mpr hγlim.bot_lt),
        mul_le_mul_right hγle ν⟩, ?_⟩
      rw [hf_L_eq (ω ^ δ.1) hγlim hγle]; congr 2
      have : (⟨lastExp (ω ^ δ.1), (lastExp_opow δ.1).symm ▸ δ.2⟩ : IntSeg μ) = δ := Subtype.ext (lastExp_opow δ.1)
      rw [this, hδ]
    | inr p =>
      obtain ⟨β, hβ⟩ := hg.surj p
      refine ⟨⟨ν * 0 + β.1, by simp [β.2.1], by
        simp only [mul_zero, zero_add]
        calc β.1 ≤ ν := β.2.2
          _ = ν * 1 := (mul_one ν).symm
          _ ≤ lam := mul_le_mul_right hpow_ge ν⟩, by rw [hf_M 0 (opow_omega_pos μ) β, hβ]⟩
  · -- alg
    intro w; cases w with
    | inl u =>
      have hA : {δ | a ≤ δ ∧ δ - a ∈ fiberSet μ h u} ∩ Set.Iic (a + μ) ∈ HSet n (a + μ) :=
        addLeftSet_mem_HSet (hh.alg u)
      have hA' : ({δ | a ≤ δ ∧ δ - a ∈ fiberSet μ h u} ∩ Set.Iic (a + μ)) ∩ Set.Iio (a + μ + 1) ∈ HSet n lam :=
        HSet_inter_Iio_mem (HSet_succ_iff.mpr hA)
      have hpre := HSet_preimage_lastExp hA'
      have hL_set : {x : Ordinal.{u} | a < lastExp x} ∩ Set.Icc 1 lam ∈ HSet (n + 1) lam :=
        H0_subset_HSet (H0_inter (U1_mem_H0 lam a) (H0_inter (H0_Ici lam 1) (H0_Iic lam lam)))
      have heq : fiberSet lam f (Sum.inl u) =
          ({x : Ordinal.{u} | a < lastExp x} ∩ Set.Icc 1 lam) ∩
            lastExp ⁻¹' (({δ | a ≤ δ ∧ δ - a ∈ fiberSet μ h u} ∩ Set.Iic (a + μ)) ∩ Set.Iio (a + μ + 1)) := by
        ext α; simp only [fiberSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc,
          Set.mem_Iic, Set.mem_preimage, Set.mem_Iio]; constructor
        · rintro ⟨⟨h1, h2⟩, hfa⟩
          by_cases hl : a < lastExp α
          · rw [hf_L ⟨α, h1, h2⟩ hl] at hfa
            have hbd := hL_bound ⟨α, h1, h2⟩ hl
            have hle_aμ : lastExp α ≤ a + μ := by
              obtain ⟨d, _, hd⟩ := exists_pos_sub_of_lt hl
              have hd_eq : lastExp α - a = d := by rw [hd, Ordinal.add_sub_cancel]
              rw [hd]; exact add_le_add_right (hd_eq ▸ hbd.2) a
            exact ⟨⟨hl, h1, h2⟩, ⟨⟨hl.le, hbd, Sum.inl.inj hfa⟩, hle_aμ⟩, ord_lt_add_one_of_le hle_aμ⟩
          · obtain ⟨_, _, _, _, hfa'⟩ := hf_M_unpack ⟨α, h1, h2⟩ hl; rw [hfa'] at hfa; cases hfa
        · rintro ⟨⟨hl, h1, h2⟩, ⟨⟨_, hmem⟩, _⟩, _⟩
          exact ⟨⟨h1, h2⟩, by rw [hf_L ⟨α, h1, h2⟩ hl]; exact congrArg Sum.inl hmem.2⟩
      rw [heq]; exact HSet_inter hL_set hpre
    | inr p =>
      have heq : fiberSet lam f (Sum.inr p) = iterPos ν (ω ^ μ) (fiberSet ν g p) := by
        ext α; simp only [fiberSet, iterPos, Set.mem_ofPred_eq]; constructor
        · rintro ⟨⟨h1, h2⟩, hfx⟩
          by_cases hl : a < lastExp α
          · rw [hf_L ⟨α, h1, h2⟩ hl] at hfx; cases hfx
          · obtain ⟨γ, hγlt, β, hxeq, hfx'⟩ := hf_M_unpack ⟨α, h1, h2⟩ hl
            rw [hfx'] at hfx
            exact ⟨γ, hγlt, β.1, β.2.1, β.2.2, hxeq, β.2, Sum.inr.inj hfx⟩
        · rintro ⟨γ, hγlt, β, hβ1, hβν, rfl, ⟨_, hgp⟩⟩
          have hle : ν * γ + β ≤ lam := by
            calc ν * γ + β ≤ ν * (γ + 1) := by rw [mul_add_one]; exact add_le_add_right hβν _
              _ ≤ ν * ω ^ μ := mul_le_mul_right (Order.succ_le_of_lt hγlt) ν
          exact ⟨⟨le_trans hβ1 (ord_le_add_left _ _), hle⟩, by rw [hf_M γ hγlt ⟨β, hβ1, hβν⟩, hgp]⟩
      rw [heq]; exact iterPos_mem_HSet_any hν_pos hpow_ge (hg.alg p)

/-- Lemma 6.1 (Covering Lemma, `lkey`): for every finite `J_n`-tree `t`, there exist
`1 ≤ lam < omegaTower (n + 2)` and a suitable `J_n`-morphism `f : [1, lam] → t`. -/
theorem lkey : ∀ {n : ℕ} (t : JTree n),
    ∃ (lam : Ordinal.{u}) (_ : 1 ≤ lam) (_ : lam < omegaTower.{u} (n + 2))
      (f : IntSeg lam → t.Node), IsSuitable lam t f
  | 0, .node0 0 kids => lkey_base_leaf kids
  | 0, .node0 (c + 1) kids => lkey_base_step kids (fun i => lkey (kids i))
  | n + 1, .node top 0 kids => by
    obtain ⟨μ, hμ1, hμlt, h, hh⟩ := lkey top
    exact lkey_ht0 top kids hμ1 hμlt hh
  | n + 1, .node top (c + 1) kids => by
    obtain ⟨μ, hμ1, hμlt, h, hh⟩ := lkey top
    have hkids : ∀ i : Fin (c + 1), ∃ (lam : Ordinal.{u}) (_ : 1 ≤ lam)
        (_ : lam < omegaTower.{u} (n + 3)) (f : IntSeg lam → (kids i).Node), IsSuitable lam (kids i) f :=
      fun i => lkey (kids i)
    obtain ⟨ν, hν1, hνlt, g, hg⟩ := buildSumSuitable kids hkids
    exact lkey_step top kids hμ1 hμlt hh hν1 hνlt hg

/-! ### Part 6: Open admissible subframe embedding `[1, lam] ↪ [0, Ω)` and Theorem 2 -/

/-- For `lam < Ω`, the interval `[1, lam]` is a `ϑ_k`-open subset of `OrdSeg Ω` and the
embedding `IntSeg lam ↪ OrdSeg Ω` preserves evaluation of all modal formulas. -/
lemma eval_embed_intSeg {Ω lam : Ordinal.{u}} (hlam : lam < Ω)
    (val : ℕ → Set (IntSeg lam)) :
    let valΩ : ℕ → Set (OrdSeg Ω) := fun p => {x | ∃ h : 1 ≤ x.1 ∧ x.1 ≤ lam, ⟨x.1, h⟩ ∈ val p}
    ∀ (φ : ModalForm) (x : IntSeg lam),
      ⟨x.1, x.2.2.trans_lt hlam⟩ ∈ φ.eval (fun k => icardTop k Ω) valΩ ↔
      x ∈ φ.eval (fun k => intTop k lam) val := by
  intro valΩ φ
  have hI_open : ∀ k : ℕ, (icardTop k Ω).IsOpen {z : OrdSeg Ω | 1 ≤ z.1 ∧ z.1 ≤ lam} := fun k =>
    isOpen_inter_icardTop (isOpen_Ioi_icardTop k Ω 0) (isOpen_Iic_icardTop k Ω lam)
    |> fun h => by
      convert h using 1; ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Order.one_le_iff_pos]
  have hI_emb_open : ∀ {k : ℕ} {U : Set (IntSeg lam)}, (intTop k lam).IsOpen U →
      (icardTop k Ω).IsOpen {z : OrdSeg Ω | ∃ h : 1 ≤ z.1 ∧ z.1 ≤ lam, ⟨z.1, h⟩ ∈ U} := by
    intro k U hU
    rw [isOpen_icardTop_iff]
    rintro z ⟨hz, hzU⟩
    obtain ⟨b, c, hb, hc, hsub⟩ := isOpen_intTop_iff.mp hU ⟨z.1, hz⟩ hzU
    have hb0 : 0 ≤ b := bot_le
    refine Or.inr ⟨b, c, hb, hc, fun {y} ⟨hy1, hy2, hy3⟩ => ?_⟩
    have hy_pos : 0 < y.1 := lt_of_le_of_lt hb0 hy1
    have hy_seg : 1 ≤ y.1 ∧ y.1 ≤ lam := ⟨Order.one_le_iff_pos.mpr hy_pos, hy2.trans hz.2⟩
    exact ⟨hy_seg, hsub ⟨y.1, hy_seg⟩ hy1 hy2 hy3⟩
  have hI_emb_pre : ∀ {k : ℕ} {W : Set (OrdSeg Ω)}, (icardTop k Ω).IsOpen W →
      (intTop k lam).IsOpen {y : IntSeg lam | ⟨y.1, y.2.2.trans_lt hlam⟩ ∈ W} := by
    intro k W hW
    rw [isOpen_intTop_iff]
    intro y hyW
    have hne0 : y.1 ≠ 0 := (lt_of_lt_of_le zero_lt_one y.2.1).ne'
    obtain ⟨b, c, hb, hc, hsub⟩ := (isOpen_icardTop_iff.mp hW ⟨y.1, y.2.2.trans_lt hlam⟩ hyW).resolve_left hne0
    exact ⟨b, c, hb, hc, fun z hz1 hz2 hz3 => hsub (a := ⟨z.1, z.2.2.trans_lt hlam⟩) ⟨hz1, hz2, hz3⟩⟩
  induction φ with
  | var p => intro x; simp [ModalForm.eval, valΩ, x.2]
  | bot => intro _; simp [ModalForm.eval]
  | imp α β ih1 ih2 =>
    intro x; simp only [ModalForm.eval, Set.mem_union, Set.mem_compl_iff, ih1 x, ih2 x]
  | box k ψ ih =>
    intro x; simp only [ModalForm.eval, mem_boxOp_iff]; constructor
    · rintro ⟨W, hW, hxW, hsub⟩
      refine ⟨{y : IntSeg lam | (⟨y.1, y.2.2.trans_lt hlam⟩ : OrdSeg Ω) ∈ W}, hI_emb_pre hW, hxW, ?_⟩
      intro y hyW hne
      have hne' : (⟨y.1, y.2.2.trans_lt hlam⟩ : OrdSeg Ω) ≠ ⟨x.1, x.2.2.trans_lt hlam⟩ :=
        fun heq => hne (Subtype.ext (congrArg (Subtype.val : OrdSeg Ω → Ordinal.{u}) heq))
      exact (ih y).mp (hsub _ hyW hne')
    · rintro ⟨U, hU, hxU, hsub⟩
      refine ⟨{z : OrdSeg Ω | ∃ h : 1 ≤ z.1 ∧ z.1 ≤ lam, ⟨z.1, h⟩ ∈ U}, hI_emb_open hU, ⟨x.2, hxU⟩, ?_⟩
      rintro z ⟨hz, hzU⟩ hne
      have hne' : (⟨z.1, hz⟩ : IntSeg lam) ≠ x :=
        fun heq => hne (Subtype.ext (congrArg (Subtype.val : IntSeg lam → Ordinal.{u}) heq))
      exact (ih ⟨z.1, hz⟩).mpr (hsub ⟨z.1, hz⟩ hzU hne')

/-- If `S ∈ HSet n lam` and `lam < Ω`, then `S ∩ [1, lam] ∈ HSet n Ω`. -/
lemma inter_Icc_mem_HSet {n : ℕ} {Ω lam : Ordinal.{u}} {S : Set (Ordinal.{u})}
    (hS : S ∈ HSet n lam) : (S ∩ Set.Icc 1 lam) ∈ HSet n Ω := by
  have h1 : S ∩ Set.Iio (lam + 1) ∈ HSet n Ω := HSet_inter_Iio_mem (HSet_succ_iff.mpr hS)
  have h2 : Set.Icc (1 : Ordinal.{u}) lam ∈ HSet n Ω :=
    H0_subset_HSet (H0_inter (H0_Ici Ω 1) (H0_Iic Ω lam))
  have heq : S ∩ Set.Icc 1 lam = (S ∩ Set.Iio (lam + 1)) ∩ Set.Icc 1 lam := by
    ext α; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio]
    exact ⟨fun ⟨hs, h1, h2⟩ => ⟨⟨hs, lt_of_le_of_lt h2 (lt_add_one lam)⟩, h1, h2⟩,
      fun ⟨⟨hs, _⟩, h1, h2⟩ => ⟨hs, h1, h2⟩⟩
  rw [heq]; exact HSet_inter h1 h2

/-- Evaluation of `φ` with `allModLE n` depends only on topologies `≤ n`. -/
lemma eval_congr_top_le {X : Type*} {n : ℕ} {τ₁ τ₂ : ℕ → TopologicalSpace X}
    (ht : ∀ m ≤ n, τ₁ m = τ₂ m) (val : ℕ → Set X) :
    ∀ {φ : ModalForm}, φ.allModLE n → φ.eval τ₁ val = φ.eval τ₂ val
  | .var _, _ => rfl
  | .bot, _ => rfl
  | .imp _ _, ⟨h1, h2⟩ => by simp [ModalForm.eval, eval_congr_top_le ht val h1, eval_congr_top_le ht val h2]
  | .box m _, ⟨hm, h1⟩ => by simp [ModalForm.eval, ht m hm, eval_congr_top_le ht val h1]

/-- Complete enumeration of nodes of a finite `J_n`-tree. -/
def JTree.allNodes : {n : ℕ} → (t : JTree n) → List t.Node
  | 0, .node0 c kids =>
    none :: (List.finRange c).flatMap fun i => (kids i).allNodes.map fun a => some ⟨i, a⟩
  | _ + 1, .node top c kids =>
    top.allNodes.map Sum.inl ++
      (List.finRange c).flatMap fun i => (kids i).allNodes.map fun a => Sum.inr ⟨i, a⟩

lemma JTree.mem_allNodes : ∀ {n : ℕ} (t : JTree n) (w : t.Node), w ∈ t.allNodes
  | 0, .node0 c kids, w => by
    cases w with
    | none => simp [JTree.allNodes]
    | some p =>
      rcases p with ⟨i, a⟩
      simp only [JTree.allNodes, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map]
      exact Or.inr ⟨i, a, (kids i).mem_allNodes a, rfl⟩
  | n + 1, .node top c kids, w => by
    change w ∈ (top.allNodes.map Sum.inl ++
      (List.finRange c).flatMap fun i => (kids i).allNodes.map fun a => Sum.inr ⟨i, a⟩)
    cases w with
    | inl a =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a, top.mem_allNodes a, rfl⟩)
    | inr p =>
      rcases p with ⟨i, a⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨a, (kids i).mem_allNodes a, rfl⟩⟩)

lemma IsSuitable.alg_preimage {n : ℕ} {lam : Ordinal.{u}} {t : JTree n}
    {f : IntSeg lam → t.Node} (hf : IsSuitable lam t f) (S : Set t.Node) :
    {α | ∃ h : 1 ≤ α ∧ α ≤ lam, f ⟨α, h⟩ ∈ S} ∈ HSet n lam := by
  have aux : ∀ L : List t.Node, (⋃ w ∈ L, if w ∈ S then fiberSet lam f w else ∅) ∈ HSet n lam := by
    intro L; induction L with
    | nil => convert HSet_empty n lam; ext α; simp
    | cons w L ih =>
      have hw : (if w ∈ S then fiberSet lam f w else ∅) ∈ HSet n lam := by
        by_cases hS : w ∈ S <;> simp [hS, hf.alg w, HSet_empty]
      convert HSet_union hw ih
      ext α; simp only [Set.mem_iUnion, Set.mem_union, List.mem_cons]
      exact ⟨fun ⟨i, hi, h⟩ => hi.elim (fun he => Or.inl (he ▸ h)) (fun hl => Or.inr ⟨i, hl, h⟩),
             fun h => h.elim (fun h0 => ⟨w, Or.inl rfl, h0⟩) (fun ⟨i, hl, hi⟩ => ⟨i, Or.inr hl, hi⟩)⟩
  have heq : {α | ∃ h : 1 ≤ α ∧ α ≤ lam, f ⟨α, h⟩ ∈ S} =
      ⋃ w ∈ t.allNodes, if w ∈ S then fiberSet lam f w else ∅ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
    · rintro ⟨h, hS⟩; exact ⟨f ⟨α, h⟩, t.mem_allNodes _, by simp [hS, fiberSet, h]⟩
    · rintro ⟨w, _, hmem⟩
      by_cases hS : w ∈ S
      · simp only [hS, ite_true, fiberSet, Set.mem_ofPred_eq] at hmem
        exact ⟨hmem.1, hmem.2.symm ▸ hS⟩
      · simp [hS] at hmem
  rw [heq]; exact aux t.allNodes

/-- Theorem 2(i): for every `n : ℕ`, `Ω ≥ omegaTower (n + 2)`, and `φ.allModLE n`,
`GLPProv n φ ↔ ValidOnN Ω n φ`. -/
theorem topcomp_n (n : ℕ) (Ω : Ordinal.{u}) (hΩ : omegaTower.{u} (n + 2) ≤ Ω)
    (φ : ModalForm) (hφ : φ.allModLE n) : GLPProv n φ ↔ ValidOnN Ω n φ := by
  refine ⟨GLPProv_sound, fun hval => ?_⟩
  by_contra hnp
  have hnpj : ¬ JProv n (.imp (MPlusForm n φ) φ) := fun hj => hnp (GLPProv_of_JProv_MPlus hφ hj)
  have hMn : (ModalForm.imp (MPlusForm n φ) φ).allModLE n := ⟨MPlusForm_allModLE hφ, hφ⟩
  obtain ⟨t, valT, hu₀⟩ := JProv_complete_root hMn hnpj
  simp only [JTree.eval, Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hu₀
  obtain ⟨huMp, hunφ⟩ := hu₀
  obtain ⟨lam, hlam1, hlam_lt, f, hf⟩ := lkey t
  have hlamΩ : lam < Ω := hlam_lt.trans_le hΩ
  let valInt : ℕ → Set (IntSeg lam) := fun p => f ⁻¹' valT p
  let valΩ : ℕ → Set (OrdSeg Ω) := fun p => {x | ∃ h : 1 ≤ x.1 ∧ x.1 ≤ lam, ⟨x.1, h⟩ ∈ valInt p}
  have hvalΩ_mem : ∀ p, valΩ p ∈ HSub n Ω := fun p =>
    ⟨{α | ∃ h : 1 ≤ α ∧ α ≤ lam, f ⟨α, h⟩ ∈ valT p} ∩ Set.Icc 1 lam,
      inter_Icc_mem_HSet (hf.alg_preimage (valT p)),
      by ext x; simp [valΩ, valInt, Set.mem_inter_iff, Set.mem_Icc]⟩
  have hΩ_eval : φ.eval (fun k => icardTop k Ω) valΩ = Set.univ := hval valΩ hvalΩ_mem
  have hInt_eval : φ.eval (fun k => if k ≤ n then intTop k lam else ⊤) valInt = Set.univ := by
    rw [eval_congr_top_le (n := n) (τ₁ := fun k => if k ≤ n then intTop k lam else ⊤)
      (τ₂ := fun k => intTop k lam) (fun m hm => if_pos hm) valInt hφ]
    ext x; simp only [Set.mem_univ, iff_true]
    exact (eval_embed_intSeg hlamΩ valInt φ x).mp (by rw [hΩ_eval]; trivial)
  exact hunφ (t_main_1 hf.morph hf.surj hφ valT hInt_eval huMp)

/-- Theorem 2(ii): for every `Ω ≥ eps0`, `GLPAllProv φ ↔ ValidOnAll Ω φ`. -/
theorem topcomp_all (Ω : Ordinal.{u}) (hΩ : eps0.{u} ≤ Ω) (φ : ModalForm) :
    GLPAllProv φ ↔ ValidOnAll Ω φ := by
  refine ⟨GLPAllProv_sound, fun hval => ?_⟩
  let n := mMaxMod φ
  have hφ : φ.allModLE n := mAllModLE_of_maxMod_le le_rfl
  have hΩn : omegaTower.{u} (n + 2) ≤ Ω := (omegaTower_le_eps0 (n + 2)).trans hΩ
  have hvn : ValidOnN Ω n φ := fun val hval_n =>
    hval val (fun k => Set.mem_iUnion.mpr ⟨n, hval_n k⟩)
  exact GLPProv_to_GLPAllProv ((topcomp_n n Ω hΩn φ hφ).mpr hvn)

end OMA.P_arxiv_2407_10190_c2

/-- Final solution matching `OMA.S_arxiv_2407_10190_c2.main` exactly. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_10190_c2.main :=
  ⟨⟨OMA.P_arxiv_2407_10190_c2.isMultiple_opow_iff_parent,
    OMA.P_arxiv_2407_10190_c2.isMultiple_add_iff_parent⟩,
   OMA.P_arxiv_2407_10190_c2.isUPOn_sync,
   fun n Ω =>
    ⟨OMA.P_arxiv_2407_10190_c2.HSub_empty n Ω,
     OMA.P_arxiv_2407_10190_c2.HSub_univ n Ω,
     fun _ => OMA.P_arxiv_2407_10190_c2.HSub_compl,
     fun _ hU _ hV => OMA.P_arxiv_2407_10190_c2.HSub_union hU hV,
     fun _ hi _ hU => OMA.P_arxiv_2407_10190_c2.derivOp_HSub_mem hi Ω hU⟩,
   OMA.P_arxiv_2407_10190_c2.topcomp_n,
   OMA.P_arxiv_2407_10190_c2.topcomp_all⟩
