import OMAStatements.S_mo_498818_c2

open OMA.S_mo_498818_c2 Subgroup
open scoped commutatorElement
namespace MetricProof

variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
lemma bound (p : ℕ) (a b : G) (H : Subgroup G) [H.Normal] (h : a * b⁻¹ ∈ H) :
    dt p a b ≤ (padicValNat p (Nat.card H) : ℕ∞) :=
  sInf_le ⟨H, inferInstance, h, rfl⟩

lemma weight [Fact p.Prime] (hg : IsPGroup p G) (H : Subgroup G) :
    Nat.card H = p ^ padicValNat p (Nat.card H) := by
  obtain ⟨n, hn⟩ := (hg.to_subgroup H).exists_card_eq
  rw [hn, padicValNat.pow, padicValNat.self (Fact.out : p.Prime).one_lt, mul_one]

lemma forward [Fact p.Prime] (hg : IsPGroup p G) (a b : G) (hab : a ≠ b)
    (hc : ∃ h : G, h⁻¹ * a * h = b) : dt p a b < dc p a b := by
  classical
  obtain ⟨y, hy⟩ := hc
  unfold dc
  generalize hs : {k : ℕ∞ | ∃ H : Subgroup G, H.Normal ∧ (∃ h ∈ H, h⁻¹ * a * h = b) ∧
    k = (padicValNat p (Nat.card H) : ℕ∞)} = S
  have hne : S.Nonempty := by
    rw [← hs]
    exact ⟨_, ⊤, inferInstance, ⟨y, mem_top _, hy⟩, rfl⟩
  have hm := csInf_mem hne
  rw [← hs] at hm ⊢
  obtain ⟨H, hn, ⟨h, hh, rfl⟩, he⟩ := hm
  rw [he]
  have hex : ∃ n, h ∈ Subgroup.upperCentralSeries G n := by
    obtain ⟨n, ht⟩ := hg.isNilpotent.nilpotent'
    exact ⟨n, ht.symm ▸ (mem_top h)⟩
  have hu := Nat.find_spec hex
  cases e : Nat.find hex with
  | zero =>
    rw [e, Subgroup.upperCentralSeries_zero, mem_bot] at hu
    exact (hab (by simp [hu])).elim
  | succ n =>
    rw [e, Subgroup.mem_upperCentralSeries_succ_iff] at hu
    -- 降低一层仍保留差元素，但排除了共轭元 h。
    let K := H ⊓ Subgroup.upperCentralSeries G n
    have hk : a * (h⁻¹ * a * h)⁻¹ ∈ K := by
      refine ⟨?_, ?_⟩
      · rw [show a * (h⁻¹ * a * h)⁻¹ = a * h⁻¹ * a⁻¹ * h by group]
        exact H.mul_mem (hn.conj_mem h⁻¹ (H.inv_mem hh) a) hh
      · rw [show a * (h⁻¹ * a * h)⁻¹ = ⁅h⁻¹, a⁆⁻¹ by rw [commutatorElement_def]; group]
        exact (Subgroup.upperCentralSeries G n).inv_mem
          ((Subgroup.mem_upperCentralSeries_succ_iff.mp
            ((Subgroup.upperCentralSeries G (n+1)).inv_mem
              (Subgroup.mem_upperCentralSeries_succ_iff.mpr hu))) a)
    refine lt_of_le_of_lt (bound p _ _ K hk) ?_
    have hlt : Nat.card K < Nat.card H := by
      by_contra! hle
      have heq : K = H := eq_of_le_of_card_ge inf_le_left hle
      have hmem : h ∈ K := heq.symm ▸ hh
      exact Nat.find_min hex (by rw [e]; exact Nat.lt_succ_self n) hmem.2
    rw [weight hg K, weight hg H] at hlt
    exact ENat.natCast_lt_natCast.mpr (lt_of_not_ge fun hle =>
      (not_le_of_gt hlt) (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle))

omit [Finite G] in
lemma reverseNil (sep : ∀ a b : G, a ≠ b → 0 < dt p a b)
    (strict : ∀ a b : G, a ≠ b → (∃ h : G, h⁻¹ * a * h = b) → dt p a b < dc p a b) :
    Group.IsNilpotent G := by
  -- 每取一次非平凡换位子，平移距离至少下降一层。
  have level : ∀ n : ℕ, ∀ x : G, dt p x 1 ≤ n → x ∈ Subgroup.upperCentralSeries G n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [Subgroup.upperCentralSeries_zero, mem_bot]
      exact Classical.byContradiction fun h => (not_le_of_gt (sep x 1 h)) (by simpa using hx)
    | succ n ih =>
      intro x hx
      rw [Subgroup.mem_upperCentralSeries_succ_iff]
      intro a
      let b := x * a * x⁻¹
      have he : ⁅x, a⁆ = (a * b⁻¹)⁻¹ := by
        unfold b
        rw [commutatorElement_def]
        group
      rw [he]
      apply inv_mem
      by_cases hab : a = b
      · simp [hab]
      have hdc : dc p a b ≤ dt p x 1 := by
        apply le_sInf
        rintro _ ⟨H, hn, hm, rfl⟩
        simp only [inv_one, mul_one] at hm
        exact sInf_le ⟨H, hn, ⟨x⁻¹, H.inv_mem hm, by simp [b]⟩, rfl⟩
      have hlt := (strict a b hab ⟨x⁻¹, by simp [b]⟩).trans_le (hdc.trans hx)
      apply ih
      have heq : dt p (a * b⁻¹) 1 = dt p a b := by simp [dt]
      rw [heq]
      exact (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mp (by simpa using hlt)
  refine ⟨⟨padicValNat p (Nat.card (⊤ : Subgroup G)), top_unique ?_⟩⟩
  intro x _
  exact level _ x (bound p x 1 ⊤ (mem_top _))

end MetricProof

open MetricProof

theorem OMA.solution : type_of% @OMA.S_mo_498818_c2.main := by
  intro G _ _ p hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hg
    refine ⟨?_, forward hg⟩
    intro a b hab
    refine lt_of_lt_of_le zero_lt_one (le_sInf ?_)
    rintro _ ⟨H, _, hm, rfl⟩
    have hpos : 0 < padicValNat p (Nat.card H) := by
      by_contra! hz
      have hc := weight hg H
      rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hc
      rw [H.eq_bot_of_card_eq hc, mem_bot, mul_inv_eq_one] at hm
      exact hab hm
    exact_mod_cast hpos
  · rintro ⟨sep, strict⟩
    let : Group.IsNilpotent G := reverseNil sep strict
    apply IsPGroup.of_card (n := (Nat.card G).primeFactorsList.length)
    apply Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
    intro q hq hd
    by_contra hne
    let : Fact q.Prime := ⟨hq⟩
    let Q : Sylow q G := Classical.arbitrary _
    let H : Subgroup G := Q
    have hn : H.Normal := inferInstanceAs Q.Normal
    obtain ⟨m, hm⟩ := Q.isPGroup'.exists_card_eq
    have hz : padicValNat p (Nat.card H) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      change ¬p ∣ Nat.card Q
      rw [hm]
      exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)).symm
    have hb : H = ⊥ := by
      apply bot_unique
      intro x hx
      rw [mem_bot]
      by_contra hx'
      have hu := bound p x 1 H (by simpa using hx)
      rw [hz, Nat.cast_zero] at hu
      exact (not_le_of_gt (sep x 1 hx')) hu
    have hd' : q ∣ Nat.card H := Q.dvd_card_of_dvd_card hd
    rw [hb, Subgroup.card_bot] at hd'
    exact hq.not_dvd_one hd'
