import OMAStatements.S_mo_198072_c2

open scoped commutatorElement
open OMA.S_mo_198072_c2

namespace PrimeParts

variable {G : Type} [Group G] {a b : G} {p q : ℕ}

private theorem centralPower (hc : ⁅a, b⁆ ∈ Subgroup.center G) (ha : a ^ p = 1) :
    ⁅a, b⁆ ^ p = 1 := by
  have h : ∀ n : ℕ, ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, commutatorElement_mul_left_eq_conj_mul,
        Subgroup.mem_center_iff.mp hc (a ^ n), mul_inv_cancel_right, ih, pow_succ']
  rw [← h, ha, commutatorElement_one_left]

private theorem centralTrivial (hpq : p.Coprime q) (ha : a ^ p = 1) (hb : b ^ q = 1)
    (hc : ⁅a, b⁆ ∈ Subgroup.center G) : ⁅a, b⁆ = 1 := by
  have hc' := (Subgroup.center G).inv_mem hc
  rw [commutatorElement_inv] at hc'
  have hq := centralPower hc' hb
  rw [← commutatorElement_inv, inv_pow, inv_eq_one] at hq
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hpq
    (orderOf_dvd_of_pow_eq_one (centralPower hc ha)) (orderOf_dvd_of_pow_eq_one hq))

private theorem descend (hpq : p.Coprime q) (ha : a ^ p = 1) (hb : b ^ q = 1)
    (n : ℕ) (hc : ⁅a, b⁆ ∈ Subgroup.upperCentralSeries G n) : ⁅a, b⁆ = 1 := by
  induction n with
  | zero => exact Subgroup.mem_bot.mp hc
  | succ n ih =>
    let N := Subgroup.upperCentralSeries G n
    change ⁅a, b⁆ ∈ Subgroup.upperCentralSeriesStep N at hc
    rw [Subgroup.upperCentralSeriesStep_eq_comap_center, Subgroup.mem_comap,
      map_commutatorElement] at hc
    apply ih
    change ⁅a, b⁆ ∈ N
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement]
    exact centralTrivial hpq (by rw [← map_pow, ha, map_one])
      (by rw [← map_pow, hb, map_one]) hc

private theorem nilTrivial [Group.IsNilpotent G] (hpq : p.Coprime q)
    (ha : a ^ p = 1) (hb : b ^ q = 1) : ⁅a, b⁆ = 1 := by
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent G
  exact descend hpq ha hb n (by rw [hn]; exact Subgroup.mem_top _)

end PrimeParts

open PrimeParts

theorem OMA.solution : type_of% @OMA.S_mo_198072_c2.main := by
  intro G _ _ _ π₁ π₂ hd hu h
  have cop : ∀ {p q : ℕ}, p ∈ π₁ → q ∈ π₂ → p.Coprime q := by
    intro p q hp hq
    have prime : ∀ {r : ℕ}, r ∈ π₁ ∪ π₂ → Nat.Prime r := by
      intro r hr
      rw [hu] at hr
      exact hr.1
    apply (Nat.coprime_primes (prime (.inl hp)) (prime (.inr hq))).mpr
    rintro rfl
    exact Set.disjoint_left.mp hd hp hq
  constructor
  · rintro H hnil ⟨⟨a, ha, hza, hp⟩, b, hb, hzb, hq⟩
    have e := nilTrivial (a := (⟨a, ha⟩ : H)) (b := (⟨b, hb⟩ : H)) (cop hp hq)
      (Subtype.ext (pow_orderOf_eq_one a)) (Subtype.ext (pow_orderOf_eq_one b))
    have he := congrArg H.subtype e
    rw [map_commutatorElement, map_one] at he
    exact h a b hza hzb hp hq (commutatorElement_eq_one_iff_commute.mp he)
  · rintro H K hH hK ⟨a, ha, hza, hp⟩ ⟨b, hb, hzb, hq⟩
    refine ⟨⁅a, b⁆, Subgroup.commutator_le_inf H K
      (Subgroup.commutator_mem_commutator ha hb), ?_, ?_⟩
    · intro n hn
      exact h a b hza hzb hp hq (commutatorElement_eq_one_iff_commute.mp
        (descend (cop hp hq) (pow_orderOf_eq_one a) (pow_orderOf_eq_one b) n hn))
    · intro Q _ _ f
      rw [map_commutatorElement]
      exact nilTrivial (cop hp hq) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
        (by rw [← map_pow, pow_orderOf_eq_one, map_one])
