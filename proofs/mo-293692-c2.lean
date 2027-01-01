import OMAStatements.S_mo_293692_c2

open OMA.S_mo_293692_c2 Subgroup

namespace NiceProof
variable {G H : Type} [Group G] [Group H] {g : G}

private theorem realize (h : ∀ k : ℕ, 0 < k →
    ∃ (K : Type) (_ : Group K) (f : G →* K), orderOf (f g) = k) : Nice g := by
  constructor
  · apply orderOf_eq_zero_iff'.mpr
    intro n hn he
    obtain ⟨K, inst, f, hf⟩ := h (n+1) (by omega)
    have d := orderOf_dvd_of_pow_eq_one (x := f g) (n := n) (by rw [← map_pow, he, map_one])
    rw [hf] at d
    exact (Nat.not_succ_le_self n) (Nat.le_of_dvd hn d)
  intro k hk
  obtain ⟨K, inst, f, hf⟩ := h k hk
  let N := normalClosure ({g ^ k} : Set G)
  let q := QuotientGroup.mk' N
  have sub : N ≤ f.ker := normalClosure_le_normal (by
    rintro x (rfl : x = g ^ k)
    change f (g ^ k) = 1
    rw [map_pow, ← orderOf_dvd_iff_pow_eq_one, hf])
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    change q g ^ k = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  · change k ∣ orderOf (q g)
    have he : g ^ orderOf (q g) ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      change q (g ^ orderOf (q g)) = 1
      rw [map_pow, pow_orderOf_eq_one])
    have hh := MonoidHom.mem_ker.mp (sub he)
    rwa [map_pow, ← orderOf_dvd_iff_pow_eq_one, hf] at hh

private theorem pull (f : G →* H) (h : Nice (f g)) : Nice g := by
  apply realize
  intro k hk
  exact ⟨_, _, (QuotientGroup.mk' (normalClosure {(f g) ^ k})).comp f, h.2 k hk⟩

private theorem fromCEP (hx : orderOf g = 0) (hc : CyclicCEP g) : Nice g := by
  apply realize
  intro k _
  have le : zpowers (g ^ k) ≤ zpowers g := zpowers_le_of_mem (npow_mem_zpowers g k)
  obtain ⟨N, inst, e⟩ := hc _ le
  let q := QuotientGroup.mk' N
  refine ⟨_, _, q, Nat.dvd_antisymm ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact (show g ^ k ∈ zpowers g ⊓ N by rw [e]; exact mem_zpowers _).2
  · have he : g ^ orderOf (q g) ∈ zpowers (g ^ k) := by
      rw [← e]
      refine ⟨npow_mem_zpowers _ _, (QuotientGroup.eq_one_iff _).mp ?_⟩
      change q (g ^ orderOf (q g)) = 1
      rw [map_pow, pow_orderOf_eq_one]
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp he
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast] at hj
    have inj := injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp hx)
    exact Int.natCast_dvd_natCast.mp ⟨j, (inj hj).symm⟩

private theorem toCEP (h : Nice g) : CyclicCEP g := by
  intro L le
  obtain ⟨k, rfl⟩ := (le_zpowers_iff g L).mp le
  by_cases hk : k = 0
  · exact ⟨⊥, inferInstance, by simp [hk]⟩
  let N := normalClosure ({g ^ k} : Set G)
  let q := QuotientGroup.mk' N
  have ho : orderOf (q g) = k := h.2 k (Nat.pos_of_ne_zero hk)
  refine ⟨N, inferInstance, le_antisymm ?_ (le_inf le (zpowers_le_of_mem
    (subset_normalClosure (Set.mem_singleton _))))⟩
  rintro x ⟨hx, hn⟩
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
  have he : q (g ^ i) = 1 := (QuotientGroup.eq_one_iff _).mpr hn
  rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one, ho] at he
  obtain ⟨j, rfl⟩ := he
  rw [zpow_mul, zpow_natCast]
  exact mem_zpowers_iff.mpr ⟨j, rfl⟩

open DihedralGroup in
private theorem family (a b m : ℕ) (hm : 0 < m) :
    Nice (((PresentedGroup.of false : EvenProduct a b) * PresentedGroup.of true) ^ m) := by
  apply realize
  intro k _
  let f : Bool → DihedralGroup (m * k) := fun t => sr (if t then 1 else 0)
  have rel : ∀ w ∈ ({FreeGroup.of false ^ (2 * a), FreeGroup.of true ^ (2 * b)} :
      Set (FreeGroup Bool)), FreeGroup.lift f w = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro w (rfl | rfl) <;>
      simp [map_pow, FreeGroup.lift_apply_of, f, pow_mul, sq]
  refine ⟨_, _, PresentedGroup.toGroup rel, ?_⟩
  rw [map_pow, map_mul, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
  change orderOf ((sr 0 * sr 1 : DihedralGroup (m * k)) ^ m) = k
  rw [sr_mul_sr, sub_zero, orderOf_pow_of_dvd hm.ne' (by rw [orderOf_r_one]; exact dvd_mul_right _ _),
    orderOf_r_one, Nat.mul_div_cancel_left _ hm]

end NiceProof

open NiceProof

theorem OMA.solution : type_of% @OMA.S_mo_293692_c2.main := by
  refine ⟨fun g => ⟨fun h => ⟨h.1, toCEP h⟩, fun h => fromCEP h.1 h.2⟩, ?_,
    fun g N => pull (QuotientGroup.mk' N), ?_, ?_⟩
  · intro G inst g
    constructor
    · exact fun h k hk => ⟨normalClosure {g ^ k}, inferInstance, h.2 k hk⟩
    intro h
    apply realize
    intro k hk
    obtain ⟨N, hn, he⟩ := h k hk
    exact ⟨_, _, QuotientGroup.mk' N, he⟩
  · intro G inst g h
    apply pull Abelianization.of
    apply fromCEP h
    intro L le
    exact ⟨L, inferInstance, inf_eq_right.mpr le⟩
  · intro a b _ _
    exact ⟨by unfold EvenProduct; infer_instance, family a b⟩
