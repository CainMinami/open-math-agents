import OMAStatements.S_mo_509998_c2
import Mathlib

open OMA.S_mo_509998_c2

namespace OMA.P_mo_509998_c2
open Finset

theorem mem_link {K : Finset (Finset ℕ)} {s t : Finset ℕ} :
    t ∈ link K s ↔ t ∈ K ∧ Disjoint t s ∧ t ∪ s ∈ K := by simp [link]

theorem mem_link' {K : Finset (Finset ℕ)} (hK : IsComplex K) {s t : Finset ℕ} :
    t ∈ link K s ↔ Disjoint t s ∧ t ∪ s ∈ K := by
  rw [mem_link]
  exact ⟨fun h => h.2, fun h => ⟨hK.2 _ h.2 _ subset_union_left, h⟩⟩

theorem fresh_of {K : Finset (Finset ℕ)} (hK : IsComplex K) {v : ℕ} (hv : {v} ∉ K) :
    ∀ t ∈ K, v ∉ t := fun t ht hvt => hv (hK.2 t ht _ (singleton_subset_iff.2 hvt))

theorem mem_stellar {K : Finset (Finset ℕ)} (hK : IsComplex K) {s : Finset ℕ} {v : ℕ} (hv : {v} ∉ K)
    {t : Finset ℕ} : t ∈ stellar K s v ↔
      (v ∉ t ∧ t ∈ K ∧ ¬ s ⊆ t) ∨ (v ∈ t ∧ ¬ s ⊆ t.erase v ∧ t.erase v ∪ s ∈ K) := by
  have hf := fresh_of hK hv
  simp only [stellar, mem_union, mem_filter, mem_image]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨u, ⟨h1, h2, h3⟩, rfl⟩)
    · exact Or.inl ⟨hf t h1, h1, h2⟩
    · right
      rw [erase_insert (hf u h1)]
      exact ⟨mem_insert_self _ _, h2, h3⟩
  · rintro (⟨_, h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨t.erase v, ⟨hK.2 _ h3 _ subset_union_left, h2, h3⟩, insert_erase h1⟩

theorem complex_link {K : Finset (Finset ℕ)} (hK : IsComplex K) {s : Finset ℕ} (hs : s ∈ K) :
    IsComplex (link K s) := by
  refine ⟨(mem_link' hK).2 ⟨disjoint_empty_left _, by simpa using hs⟩, fun a ha b hb => ?_⟩
  rw [mem_link' hK] at ha ⊢
  exact ⟨ha.1.mono_left hb, hK.2 _ ha.2 _ (union_subset_union_left hb)⟩

/-- signed count of all simplices -/
def e (K : Finset (Finset ℕ)) : ℤ := ∑ t ∈ K, (-1) ^ t.card

theorem toggle_sum (F : Finset (Finset ℕ)) (x : ℕ) (h1 : ∀ t ∈ F, x ∉ t → insert x t ∈ F)
    (h2 : ∀ t ∈ F, x ∈ t → t.erase x ∈ F) : ∑ t ∈ F, (-1 : ℤ) ^ t.card = 0 := by
  have key : ∑ t ∈ F.filter (fun t => x ∈ t), (-1 : ℤ) ^ t.card
      = ∑ t ∈ F.filter (fun t => x ∉ t), (-1 : ℤ) ^ (t.card + 1) := by
    refine sum_bij' (fun t _ => t.erase x) (fun t _ => insert x t) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [mem_filter] at ht ⊢; exact ⟨h2 t ht.1 ht.2, notMem_erase _ _⟩
    · intro t ht; simp only [mem_filter] at ht ⊢; exact ⟨h1 t ht.1 ht.2, mem_insert_self _ _⟩
    · intro t ht; exact insert_erase (mem_filter.1 ht).2
    · intro t ht; exact erase_insert (mem_filter.1 ht).2
    · intro t ht; rw [card_erase_add_one (mem_filter.1 ht).2]
  rw [← sum_filter_add_sum_filter_not F (fun t => x ∈ t), key, ← sum_add_distrib]
  exact sum_eq_zero fun t _ => by rw [pow_succ]; ring

theorem e_stellar {K : Finset (Finset ℕ)} (hK : IsComplex K) {s : Finset ℕ} {v : ℕ}
    (hne : s.Nonempty) (hv : {v} ∉ K) : e (stellar K s v) = e K := by
  have hf := fresh_of hK hv
  obtain ⟨x, hx⟩ := hne
  have hdis : Disjoint (K.filter (fun t => ¬ s ⊆ t))
      ((K.filter (fun t => ¬ s ⊆ t ∧ t ∪ s ∈ K)).image (insert v)) := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.1 ht'
    exact hf _ (mem_filter.1 ht).1 (mem_insert_self _ _)
  have himg : ∑ t ∈ (K.filter (fun t => ¬ s ⊆ t ∧ t ∪ s ∈ K)).image (insert v), (-1 : ℤ) ^ t.card
      = - ∑ t ∈ K.filter (fun t => ¬ s ⊆ t ∧ t ∪ s ∈ K), (-1 : ℤ) ^ t.card := by
    rw [sum_image, ← sum_neg_distrib]
    · refine sum_congr rfl fun t ht => ?_
      rw [card_insert_of_notMem (hf t (mem_filter.1 ht).1), pow_succ]; ring
    · intro a ha b hb hab
      have h1 := hf a (mem_filter.1 ha).1
      have h2 := hf b (mem_filter.1 hb).1
      rw [← erase_insert h1, ← erase_insert h2]
      exact congrArg (fun z => erase z v) hab
  have htog := toggle_sum (K.filter (fun t => t ∪ s ∈ K)) x (by
      intro t ht _
      simp only [mem_filter] at ht ⊢
      have : insert x t ∪ s = t ∪ s := by grind
      rw [this]
      exact ⟨hK.2 _ ht.2 _ (by grind), ht.2⟩) (by
      intro t ht _
      simp only [mem_filter] at ht ⊢
      have : t.erase x ∪ s = t ∪ s := by grind
      rw [this]
      exact ⟨hK.2 _ ht.2 _ (by grind), ht.2⟩)
  rw [← sum_filter_add_sum_filter_not _ (fun t => s ⊆ t), filter_filter, filter_filter] at htog
  have e1 : K.filter (fun t => t ∪ s ∈ K ∧ s ⊆ t) = K.filter (fun t => s ⊆ t) := by
    refine filter_congr fun t ht => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rwa [union_eq_left.2 h]
  have e2 : K.filter (fun t => t ∪ s ∈ K ∧ ¬ s ⊆ t) = K.filter (fun t => ¬ s ⊆ t ∧ t ∪ s ∈ K) :=
    filter_congr fun t _ => and_comm
  rw [e1, e2] at htog
  unfold e stellar
  rw [sum_union hdis, himg, ← sum_filter_add_sum_filter_not K (fun t => s ⊆ t)]
  linarith

theorem e_inv {K L : Finset (Finset ℕ)} (h : PLEquiv K L) : e K = e L := by
  induction h with
  | refl K => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | rename K f hf =>
    unfold e
    rw [sum_image (fun a _ b _ hab => image_injective hf hab)]
    exact sum_congr rfl fun t _ => by rw [card_image_of_injective _ hf]
  | subdivide K s v hK hs hne hv => exact (e_stellar hK hne hv).symm

theorem e_sphere {k : ℕ} {L : Finset (Finset ℕ)} (h : IsPLSphere k L) : e L = (-1) ^ k := by
  rw [e_inv h]
  have h1 := sum_powerset_neg_one_pow_card_of_nonempty (x := range (k + 1)) ⟨0, by simp⟩
  rw [← add_sum_erase _ _ (mem_powerset_self (range (k + 1)))] at h1
  unfold e
  rw [card_range, pow_succ] at h1
  linarith

theorem e_ball {k : ℕ} {L : Finset (Finset ℕ)} (h : IsPLBall k L) : e L = 0 := by
  rw [e_inv h.2]
  exact sum_powerset_neg_one_pow_card_of_nonempty ⟨0, mem_range.2 h.1⟩

theorem not_ball_of_sphere {k j : ℕ} {L : Finset (Finset ℕ)} (h : IsPLSphere k L) : ¬ IsPLBall j L := by
  intro h'
  have h1 := e_sphere h
  rw [e_ball h'] at h1
  exact pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0) h1.symm

theorem point_inv {K L : Finset (Finset ℕ)} (h : PLEquiv K L) : K = {∅} ↔ L = {∅} := by
  induction h with
  | refl K => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | rename K f hf =>
    constructor
    · rintro rfl; simp
    · intro h
      have : ({∅} : Finset (Finset ℕ)) = ({∅} : Finset (Finset ℕ)).image (image f) := by simp
      rw [this] at h
      exact image_injective (image_injective hf) h
  | subdivide K s v hK hs hne hv =>
    constructor
    · rintro rfl
      exact absurd (mem_singleton.1 hs) hne.ne_empty
    · intro h
      have : ({v} : Finset ℕ) ∈ stellar K s v := by
        rw [mem_stellar hK hv]
        right
        have : ({v} : Finset ℕ).erase v = ∅ := by simp
        rw [this]
        exact ⟨mem_singleton_self v, fun h => hne.ne_empty (subset_empty.1 h), by simpa using hs⟩
      rw [h, mem_singleton] at this
      exact absurd this (singleton_ne_empty v)

theorem sphere_point {k : ℕ} (h : IsPLSphere k {∅}) : k = 0 := by
  have h1 := (point_inv h).1 rfl
  by_contra hk
  have : ({0} : Finset ℕ) ∈ (range (k + 1)).powerset.erase (range (k + 1)) := by
    rw [mem_erase, mem_powerset]
    refine ⟨fun h => ?_, by simp⟩
    have := congrArg card h
    simp at this
    omega
  rw [h1, mem_singleton] at this
  exact singleton_ne_empty 0 this

theorem euler_eq {K : Finset (Finset ℕ)} (h : ∅ ∈ K) : euler K = 1 - e K := by
  unfold euler e
  rw [← add_sum_erase _ _ h]
  simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib, card_empty, pow_zero]
  ring

theorem star_sum {K : Finset (Finset ℕ)} (hK : IsComplex K) (s : Finset ℕ) :
    ∑ t ∈ K.filter (fun t => s ⊆ t), (-1 : ℤ) ^ t.card = (-1) ^ s.card * e (link K s) := by
  unfold e
  rw [mul_sum]
  refine sum_bij' (fun t _ => t \ s) (fun t _ => t ∪ s) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    rw [mem_link' hK, sdiff_union_of_subset h2]
    exact ⟨sdiff_disjoint, h1⟩
  · intro t ht
    exact mem_filter.2 ⟨(mem_link.1 ht).2.2, subset_union_right⟩
  · intro t ht
    exact sdiff_union_of_subset (mem_filter.1 ht).2
  · intro t ht
    exact union_sdiff_cancel_right (mem_link.1 ht).2.1
  · intro t ht
    rw [← pow_add, add_comm, card_sdiff_add_card_eq_card (mem_filter.1 ht).2]

theorem mem_boundary {d : ℕ} {W : Finset (Finset ℕ)} {s : Finset ℕ} :
    s ∈ boundary d W ↔ s ∈ W ∧ (s = ∅ ∨ IsPLBall (d + 1 - s.card) (link W s)) := by
  classical
  simp only [boundary, mem_filter]

theorem dehn {d : ℕ} {W : Finset (Finset ℕ)} (hW : IsPLManifold d W) :
    euler W = (-1) ^ d * (euler W - euler (boundary d W)) := by
  classical
  have hc := hW.1
  have key : ∀ s ∈ W.erase ∅, (-1 : ℤ) ^ s.card * ∑ t ∈ W.filter (fun t => s ⊆ t), (-1 : ℤ) ^ t.card
      = (-1) ^ (d + 1) * ((-1) ^ s.card - if s ∈ boundary d W then (-1) ^ s.card else 0) := by
    intro s hs
    obtain ⟨h0, hs⟩ := mem_erase.1 hs
    obtain ⟨hcard, h⟩ := hW.2 s hs (nonempty_iff_ne_empty.2 h0)
    rw [star_sum hc]
    by_cases hb : IsPLBall (d + 1 - s.card) (link W s)
    · rw [if_pos (mem_boundary.2 ⟨hs, Or.inr hb⟩), e_ball hb]; ring
    · have hnb : s ∉ boundary d W := fun h' => by
        rcases (mem_boundary.1 h').2 with h' | h'
        · exact h0 h'
        · exact hb h'
      rw [if_neg hnb, e_sphere (h.resolve_right hb), ← pow_add, Nat.add_sub_cancel' hcard, sub_zero, mul_comm]
  have h1 := sum_congr rfl key
  rw [← mul_sum, sum_sub_distrib, ← sum_filter] at h1
  have hbd : (W.erase ∅).filter (fun s => s ∈ boundary d W) = (boundary d W).erase ∅ := by
    ext s
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mem_boundary.1 h.2).1⟩, h.2⟩⟩
  rw [hbd] at h1
  have h2 : ∑ s ∈ W.erase ∅, (-1 : ℤ) ^ s.card * ∑ t ∈ W.filter (fun t => s ⊆ t), (-1 : ℤ) ^ t.card
      = euler W := by
    simp only [mul_sum, sum_filter, mul_ite, mul_zero]
    rw [sum_comm]
    have : ∀ t ∈ W, ∑ s ∈ W.erase ∅, (if s ⊆ t then (-1 : ℤ) ^ s.card * (-1) ^ t.card else 0)
        = if t = ∅ then 0 else (-1) ^ (t.card + 1) := by
      intro t ht
      rw [← sum_filter]
      have h3 : (W.erase ∅).filter (fun s => s ⊆ t) = t.powerset.erase ∅ := by
        ext s
        simp only [mem_filter, mem_erase, mem_powerset]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hc.2 t ht s h.2⟩, h.2⟩⟩
      rw [h3, ← sum_mul]
      split_ifs with h4
      · subst h4; simp
      · have h5 := sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.2 h4)
        rw [← add_sum_erase _ _ (empty_mem_powerset t)] at h5
        rw [eq_neg_of_add_eq_zero_right h5, pow_succ]
        simp
    rw [sum_congr rfl this, ← add_sum_erase _ _ hc.1, if_pos rfl, zero_add]
    unfold euler
    exact sum_congr rfl fun t ht => if_neg (mem_erase.1 ht).1
  rw [h2] at h1
  have a1 : ∀ Z : Finset (Finset ℕ), ∑ x ∈ Z.erase ∅, (-1 : ℤ) ^ x.card = - euler Z := by
    intro Z
    unfold euler
    simp only [pow_succ, mul_neg, mul_one, sum_neg_distrib, neg_neg]
  rw [a1, a1] at h1
  exact h1.trans (by rw [pow_succ]; ring)

theorem empty_boundary {d : ℕ} {W : Finset (Finset ℕ)} (hW : IsPLManifold d W) : ∅ ∈ boundary d W :=
  mem_boundary.2 ⟨hW.1.1, Or.inl rfl⟩

theorem part1 {n : ℕ} {M W : Finset (Finset ℕ)} (hn : Even n) (hM : IsClosedConnectedManifold n M)
    (hW : IsNullbordism n M W) : 2 * euler W = euler M := by
  have h1 := dehn hW.1
  rw [hn.add_one.neg_one_pow] at h1
  have h2 : euler (boundary (n + 1) W) = euler M := by
    rw [euler_eq (empty_boundary hW.1), euler_eq hM.1.1.1, e_inv hW.2.2]
  linarith

theorem facet {d : ℕ} {W : Finset (Finset ℕ)} (hW : IsPLManifold d W) (hv : ∃ v, {v} ∈ W) :
    ∃ σ ∈ W, σ.card = d + 1 ∧ ∀ t ∈ W, σ ⊆ t → t = σ := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image W card ⟨_, hv⟩
  have hm : ∀ t ∈ W, σ ⊆ t → t = σ := fun t ht h => (eq_of_subset_of_card_le h (hmax t ht)).symm
  have hpos : 1 ≤ σ.card := by simpa using hmax _ hv
  obtain ⟨hcard, h⟩ := hW.2 σ hσ (card_pos.1 hpos)
  have hl : link W σ = {∅} := by
    ext t
    rw [mem_link' hW.1, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := hm _ h2 subset_union_right
      have : t ⊆ σ := by rw [← h3]; exact subset_union_left
      exact disjoint_self_iff_empty t |>.1 (h1.mono_right this)
    · rintro rfl
      exact ⟨disjoint_empty_left _, by simpa using hσ⟩
  rw [hl] at h
  refine ⟨σ, hσ, ?_, hm⟩
  rcases h with h | h
  · have := sphere_point h; omega
  · have := e_ball h
    simp [e] at this

theorem exists_perm {s t : Finset ℕ} (h : s.card = t.card) : ∃ f : Equiv.Perm ℕ, s.image f = t := by
  let e0 : {x // x ∈ s} ≃ {x // x ∈ t} := Finset.equivOfCardEq h
  refine ⟨e0.extendSubtype, ?_⟩
  refine eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact e0.extendSubtype_mem x hx
  · rw [card_image_of_injective _ (Equiv.injective _), h]

theorem sphere_std {k : ℕ} {V : Finset ℕ} (h : V.card = k + 1) : IsPLSphere k (V.powerset.erase V) := by
  obtain ⟨f, hf⟩ := exists_perm (s := V) (t := range (k + 1)) (by simpa using h)
  have h1 := PLEquiv.rename (V.powerset.erase V) f f.injective
  have h2 : (V.powerset.erase V).image (image f) = (range (k + 1)).powerset.erase (range (k + 1)) := by
    rw [image_erase (image_injective f.injective), ← hf, powerset_image]
  rw [h2] at h1
  exact h1

/-- stage of the cross-polytope replacement -/
def Q (β : ℕ → ℕ) (K : Finset (Finset ℕ)) (ρ D : Finset ℕ) (p : ℕ) : Finset (Finset ℕ) :=
  K ∪ (ρ ∪ (insert p D).image β).powerset.filter
    (fun t => (∀ x ∈ D, ¬ (x ∈ t ∧ β x ∈ t)) ∧ ¬ insert (β p) (ρ \ D) ⊆ t ∧ ¬ ρ ⊆ t)

def Cross (β : ℕ → ℕ) (K : Finset (Finset ℕ)) (ρ : Finset ℕ) : Finset (Finset ℕ) :=
  K ∪ (ρ ∪ ρ.image β).powerset.filter (fun t => (∀ x ∈ ρ, ¬ (x ∈ t ∧ β x ∈ t)) ∧ ¬ ρ ⊆ t)

theorem mem_Q {β : ℕ → ℕ} {K : Finset (Finset ℕ)} {ρ D : Finset ℕ} {p : ℕ} {t : Finset ℕ} :
    t ∈ Q β K ρ D p ↔ t ∈ K ∨ (t ⊆ ρ ∪ (insert p D).image β ∧ (∀ x ∈ D, ¬ (x ∈ t ∧ β x ∈ t)) ∧
      ¬ insert (β p) (ρ \ D) ⊆ t ∧ ¬ ρ ⊆ t) := by
  simp only [Q, mem_union, mem_filter, mem_powerset]

theorem mem_Cross {β : ℕ → ℕ} {K : Finset (Finset ℕ)} {ρ : Finset ℕ} {t : Finset ℕ} :
    t ∈ Cross β K ρ ↔ t ∈ K ∨ (t ⊆ ρ ∪ ρ.image β ∧ (∀ x ∈ ρ, ¬ (x ∈ t ∧ β x ∈ t)) ∧ ¬ ρ ⊆ t) := by
  simp only [Cross, mem_union, mem_filter, mem_powerset]

theorem Q_complex {β : ℕ → ℕ} {K : Finset (Finset ℕ)} (hK : IsComplex K) (ρ D : Finset ℕ) (p : ℕ) :
    IsComplex (Q β K ρ D p) := by
  refine ⟨mem_Q.2 (Or.inl hK.1), fun a ha b hb => ?_⟩
  rw [mem_Q] at ha ⊢
  rcases ha with ha | ⟨h1, h2, h3, h4⟩
  · exact Or.inl (hK.2 a ha b hb)
  · exact Or.inr ⟨hb.trans h1, fun x hx h => h2 x hx ⟨hb h.1, hb h.2⟩, fun h => h3 (h.trans hb),
      fun h => h4 (h.trans hb)⟩

theorem Q_step {β : ℕ → ℕ} (hβ : Function.Injective β) {K : Finset (Finset ℕ)} (hK : IsComplex K)
    {ρ D : Finset ℕ} {p q : ℕ} (hβρ : ∀ x ∈ ρ, β x ∉ ρ) (hfr : ∀ x ∈ ρ, {β x} ∉ K)
    (hD : D ⊆ ρ) (hp : p ∈ ρ) (hpD : p ∉ D) (hq : q ∈ ρ) (hqp : q ≠ p) (hqD : q ∉ D) :
    PLEquiv (Q β K ρ D p) (Q β K ρ (insert p D) q) := by
  have hQ := Q_complex (β := β) hK ρ D p
  have hf : ∀ x ∈ ρ, ∀ t ∈ K, β x ∉ t := fun x hx => fresh_of hK (hfr x hx)
  have hv : {β q} ∉ Q β K ρ D p := by
    rw [mem_Q]
    rintro (h | ⟨h, _⟩)
    · exact hfr q hq h
    · rw [singleton_subset_iff, mem_union, mem_image] at h
      rcases h with h | ⟨x, hx, hxq⟩
      · exact hβρ q hq h
      · have := hβ hxq
        subst this
        rcases mem_insert.1 hx with h | h
        · exact hqp h
        · exact hqD h
  have hs : ({β p, p} : Finset ℕ) ∈ Q β K ρ D p := by
    rw [mem_Q]
    right
    have hqn : q ∉ ({β p, p} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hβρ p hp (h ▸ hq), hqp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_union_right _ (mem_image_of_mem _ (mem_insert_self _ _))
      · exact mem_union_left _ hp
    · rintro x hx ⟨h1, _⟩
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact hβρ p hp (h1 ▸ hD hx)
      · exact hpD (h1 ▸ hx)
    · exact fun h => hqn (h (mem_insert_of_mem (mem_sdiff.2 ⟨hq, hqD⟩)))
    · exact fun h => hqn (h hq)
  have key : stellar (Q β K ρ D p) {β p, p} (β q) = Q β K ρ (insert p D) q := by
    ext t
    rw [mem_stellar hQ hv, mem_Q, mem_Q, mem_Q]
    have pair : ∀ u : Finset ℕ, ({β p, p} : Finset ℕ) ⊆ u ↔ β p ∈ u ∧ p ∈ u := by
      intro u; simp [insert_subset_iff]
    have hpq : β p ≠ β q := fun h => hqp (hβ h).symm
    have hpq' : p ≠ β q := fun h => hβρ q hq (h ▸ hp)
    by_cases hqt : β q ∈ t
    · have h0 : t ∉ K := fun h => hf q hq t h hqt
      have h1 : t.erase (β q) ∪ {β p, p} ∉ K := fun h => hf p hp _ h (by simp)
      simp only [hqt, h0, h1, not_true, false_and, true_and, false_or, pair, mem_erase, ne_eq, hpq, hpq',
        not_false_eq_true]
      constructor
      · rintro ⟨a1, a2, a3, a4, a5⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro y hy
          by_cases hyq : y = β q
          · subst hyq
            exact mem_union_right _ (mem_image_of_mem _ (mem_insert_self _ _))
          · have := a2 (mem_union_left _ (mem_erase.2 ⟨hyq, hy⟩))
            rcases mem_union.1 this with h | h
            · exact mem_union_left _ h
            · exact mem_union_right _ (image_subset_image (subset_insert _ _) h)
        · intro x hx hx2
          rcases mem_insert.1 hx with rfl | hx
          · exact a1 ⟨hx2.2, hx2.1⟩
          · refine a3 x hx ⟨mem_union_left _ (mem_erase.2 ⟨?_, hx2.1⟩), mem_union_left _ (mem_erase.2 ⟨?_, hx2.2⟩)⟩
            · exact fun h => hβρ q hq (h ▸ hD hx)
            · exact fun h => hqD (hβ h ▸ hx)
        · intro h
          apply a4
          intro y hy
          rcases mem_insert.1 hy with rfl | hy
          · simp
          · obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
            by_cases hyp : y = p
            · subst hyp; simp
            · refine mem_union_left _ (mem_erase.2 ⟨fun h' => hβρ q hq (h' ▸ y1), h ?_⟩)
              exact mem_insert_of_mem (mem_sdiff.2 ⟨y1, by simp [hyp, y2]⟩)
        · intro h
          exact a5 fun y hy => mem_union_left _ (mem_erase.2 ⟨fun h' => hβρ q hq (h' ▸ hy), h hy⟩)
      · rintro ⟨a1, a2, a3, a4⟩
        have a3' : ¬ ρ \ insert p D ⊆ t := fun h => a3 (insert_subset hqt h)
        refine ⟨fun h => a2 p (mem_insert_self _ _) ⟨h.2, h.1⟩, ?_, ?_, ?_, ?_⟩
        · intro y hy
          rcases mem_union.1 hy with hy | hy
          · obtain ⟨y1, y2⟩ := mem_erase.1 hy
            rcases mem_union.1 (a1 y2) with h | h
            · exact mem_union_left _ h
            · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
              rcases mem_insert.1 hx with rfl | hx
              · exact absurd rfl y1
              · exact mem_union_right _ (mem_image_of_mem _ hx)
          · simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mem_union_right _ (mem_image_of_mem _ (mem_insert_self _ _))
            · exact mem_union_left _ hp
        · rintro x hx ⟨h1, h2⟩
          have hxp : x ≠ p := fun h => hpD (h ▸ hx)
          have hxp' : x ≠ β p := fun h => hβρ p hp (h ▸ hD hx)
          have hxp2 : β x ≠ β p := fun h => hxp (hβ h)
          have hxp3 : β x ≠ p := fun h => hβρ x (hD hx) (h ▸ hp)
          simp only [mem_union, mem_erase, mem_insert, mem_singleton, hxp, hxp', hxp2, hxp3, or_false] at h1 h2
          exact a2 x (mem_insert_of_mem hx) ⟨h1.2, h2.2⟩
        · intro h
          apply a3'
          intro y hy
          obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
          simp only [mem_insert, not_or] at y2
          have := h (mem_insert_of_mem (mem_sdiff.2 ⟨y1, y2.2⟩))
          have hy3 : y ≠ β p := fun h => hβρ p hp (h ▸ y1)
          simp only [mem_union, mem_erase, mem_insert, mem_singleton, y2.1, hy3, or_false] at this
          exact this.2
        · intro h
          apply a3'
          intro y hy
          obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
          simp only [mem_insert, not_or] at y2
          have := h y1
          have hy3 : y ≠ β p := fun h => hβρ p hp (h ▸ y1)
          simp only [mem_union, mem_erase, mem_insert, mem_singleton, y2.1, hy3, or_false] at this
          exact this.2
    · simp only [hqt, not_false_eq_true, true_and, false_and, or_false, pair]
      constructor
      · rintro ⟨h | ⟨a1, a2, a3, a4⟩, h5⟩
        · exact Or.inl h
        · refine Or.inr ⟨a1.trans (union_subset_union_right (image_subset_image (subset_insert _ _))), ?_,
            fun h => hqt (h (mem_insert_self _ _)), a4⟩
          intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · exact fun h => h5 ⟨h.2, h.1⟩
          · exact a2 x hx
      · rintro (h | ⟨a1, a2, a3, a4⟩)
        · exact ⟨Or.inl h, fun h' => hf p hp t h h'.1⟩
        · have h5 := a2 p (mem_insert_self _ _)
          refine ⟨Or.inr ⟨?_, fun x hx => a2 x (mem_insert_of_mem hx), ?_, a4⟩, fun h => h5 ⟨h.2, h.1⟩⟩
          · intro y hy
            rcases mem_union.1 (a1 hy) with h | h
            · exact mem_union_left _ h
            · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
              rcases mem_insert.1 hx with rfl | hx
              · exact absurd hy hqt
              · exact mem_union_right _ (mem_image_of_mem _ hx)
          · exact fun h => h5 ⟨h (mem_insert_of_mem (mem_sdiff.2 ⟨hp, hpD⟩)), h (mem_insert_self _ _)⟩
  rw [← key]
  exact PLEquiv.subdivide _ _ _ hQ hs ⟨p, by simp⟩ hv

theorem Q_chain {β : ℕ → ℕ} (hβ : Function.Injective β) {K : Finset (Finset ℕ)} (hK : IsComplex K)
    {ρ : Finset ℕ} (hβρ : ∀ x ∈ ρ, β x ∉ ρ) (hfr : ∀ x ∈ ρ, {β x} ∉ K) (D : Finset ℕ) :
    D ⊆ ρ → ∀ p ∈ ρ, p ∉ D → ∃ p0 ∈ ρ, PLEquiv (Q β K ρ ∅ p0) (Q β K ρ D p) := by
  induction D using Finset.induction_on with
  | empty => exact fun _ p hp _ => ⟨p, hp, PLEquiv.refl _⟩
  | insert a D ha ih =>
    intro hD p hp hpD
    have hD' : D ⊆ ρ := (subset_insert _ _).trans hD
    have haρ : a ∈ ρ := hD (mem_insert_self _ _)
    obtain ⟨p0, h0, h1⟩ := ih hD' a haρ ha
    refine ⟨p0, h0, h1.trans (Q_step hβ hK hβρ hfr hD' haρ ha hp ?_ ?_)⟩
    · exact fun h => hpD (h ▸ mem_insert_self _ _)
    · exact fun h => hpD (mem_insert_of_mem h)

theorem Q_Cross {β : ℕ → ℕ} (hβ : Function.Injective β) {K : Finset (Finset ℕ)} (hK : IsComplex K)
    {ρ : Finset ℕ} (hne : ρ.Nonempty) (hβρ : ∀ x ∈ ρ, β x ∉ ρ) (hfr : ∀ x ∈ ρ, {β x} ∉ K) :
    ∃ p0 ∈ ρ, PLEquiv (Q β K ρ ∅ p0) (Cross β K ρ) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨p0, h0, h1⟩ := Q_chain hβ hK hβρ hfr (ρ.erase p) (erase_subset _ _) p hp (notMem_erase _ _)
  refine ⟨p0, h0, ?_⟩
  have : Q β K ρ (ρ.erase p) p = Cross β K ρ := by
    ext t
    rw [mem_Q, mem_Cross, insert_erase hp]
    have h2 : insert (β p) (ρ \ ρ.erase p) = {β p, p} := by
      ext y; simp only [mem_insert, mem_sdiff, mem_erase, mem_singleton]; grind
    rw [h2]
    refine or_congr_right (and_congr_right fun _ => ?_)
    rw [← and_assoc]
    refine and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨a1, a2⟩ x hx
      by_cases hxp : x = p
      · subst hxp
        exact fun h => a2 (by simp [insert_subset_iff, h.1, h.2])
      · exact a1 x (mem_erase.2 ⟨hxp, hx⟩)
    · intro a
      refine ⟨fun x hx => a x (mem_of_mem_erase hx), fun h => a p hp ⟨h (by simp), h (by simp)⟩⟩
  rwa [this] at h1

theorem cross_sub {β : ℕ → ℕ} (hβ : Function.Injective β) {L : Finset (Finset ℕ)} (hL : IsComplex L)
    {ρ : Finset ℕ} (hρ : ρ ∈ L) (hmax : ∀ t ∈ L, ρ ⊆ t → t = ρ)
    (hne : ρ.Nonempty) (hβρ : ∀ x ∈ ρ, β x ∉ ρ) (hfr : ∀ x ∈ ρ, {β x} ∉ L) :
    PLEquiv L (Cross β (L.erase ρ) ρ) := by
  have hK : IsComplex (L.erase ρ) := by
    refine ⟨mem_erase.2 ⟨hne.ne_empty.symm, hL.1⟩, fun a ha b hb => ?_⟩
    obtain ⟨h1, h2⟩ := mem_erase.1 ha
    refine mem_erase.2 ⟨?_, hL.2 a h2 b hb⟩
    rintro rfl
    exact h1 (hmax a h2 hb)
  obtain ⟨p, hp, h⟩ := Q_Cross hβ hK hne hβρ (fun x hx h => hfr x hx (mem_of_mem_erase h))
  refine PLEquiv.trans ?_ h
  have key : stellar L ρ (β p) = Q β (L.erase ρ) ρ ∅ p := by
    ext t
    rw [mem_stellar hL (hfr p hp), mem_Q]
    have h0 : ρ ∪ (insert p ∅ : Finset ℕ).image β = insert (β p) ρ := by ext y; simp
    simp only [h0, sdiff_empty, notMem_empty, false_imp_iff, implies_true, true_and, mem_erase]
    by_cases hpt : β p ∈ t
    · have h1 : t ∉ L := fun h => fresh_of hL (hfr p hp) t h hpt
      simp only [hpt, h1, not_true, false_and, true_and, and_false, false_or]
      have h2 : ρ ⊆ t.erase (β p) ↔ ρ ⊆ t :=
        ⟨fun h => h.trans (erase_subset _ _), fun h y hy => mem_erase.2 ⟨fun h' => hβρ p hp (h' ▸ hy), h hy⟩⟩
      rw [h2]
      constructor
      · rintro ⟨a1, a2⟩
        refine ⟨?_, fun h => a1 ((subset_insert _ _).trans h), a1⟩
        have := hmax _ a2 subset_union_right
        rw [subset_insert_iff, ← this]
        exact subset_union_left
      · rintro ⟨a1, _, a2⟩
        refine ⟨a2, ?_⟩
        rwa [union_eq_right.2 (subset_insert_iff.1 a1)]
    · simp only [hpt, not_false_eq_true, true_and, false_and, or_false]
      constructor
      · rintro ⟨a1, a2⟩
        exact Or.inl ⟨fun h => a2 h.ge, a1⟩
      · rintro (⟨a1, a2⟩ | ⟨a1, _, a2⟩)
        · exact ⟨a2, fun h => a1 (hmax t a2 h)⟩
        · refine ⟨hL.2 ρ hρ t fun y hy => ?_, a2⟩
          rcases mem_insert.1 (a1 hy) with h | h
          · exact absurd (h ▸ hy) hpt
          · exact h
  rw [← key]
  exact PLEquiv.subdivide _ _ _ hL hρ hne (hfr p hp)

/-- boundary of the cross-polytope on `ρ` -/
def Dia (β : ℕ → ℕ) (ρ : Finset ℕ) : Finset (Finset ℕ) :=
  (ρ ∪ ρ.image β).powerset.filter (fun t => ∀ x ∈ ρ, ¬ (x ∈ t ∧ β x ∈ t))

theorem mem_Dia {β : ℕ → ℕ} {ρ t : Finset ℕ} :
    t ∈ Dia β ρ ↔ t ⊆ ρ ∪ ρ.image β ∧ ∀ x ∈ ρ, ¬ (x ∈ t ∧ β x ∈ t) := by
  simp only [Dia, mem_filter, mem_powerset]

theorem Dia_sphere {β : ℕ → ℕ} (hβ : Function.Injective β) {ρ : Finset ℕ} (hβρ : ∀ x ∈ ρ, β x ∉ ρ) :
    IsPLSphere ρ.card (Dia β ρ) := by
  rcases ρ.eq_empty_or_nonempty with rfl | hne
  · have h1 : Dia β ∅ = {∅} := by ext t; simp [mem_Dia]
    rw [h1, show ({∅} : Finset (Finset ℕ)) = ({0} : Finset ℕ).powerset.erase {0} by decide]
    exact sphere_std (by simp)
  · have hK : IsComplex ρ.powerset :=
      ⟨empty_mem_powerset _, fun a ha b hb => mem_powerset.2 (hb.trans (mem_powerset.1 ha))⟩
    obtain ⟨p, hp, h⟩ := Q_Cross hβ hK hne hβρ
      (fun x hx h => hβρ x hx (singleton_subset_iff.1 (mem_powerset.1 h)))
    have h1 : Cross β ρ.powerset ρ = Dia β ρ := by
      ext t
      rw [mem_Cross, mem_Dia, mem_powerset]
      constructor
      · rintro (h | ⟨h1, h2, _⟩)
        · exact ⟨h.trans subset_union_left, fun x hx h' => hβρ x hx (h h'.2)⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : ρ ⊆ t
        · left
          intro y hy
          rcases mem_union.1 (h1 hy) with h | h
          · exact h
          · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
            exact absurd ⟨h3 hx, hy⟩ (h2 x hx)
        · exact Or.inr ⟨h1, h2, h3⟩
    have h2 : Q β ρ.powerset ρ ∅ p = (insert (β p) ρ).powerset.erase (insert (β p) ρ) := by
      ext t
      have h0 : ρ ∪ (insert p ∅ : Finset ℕ).image β = insert (β p) ρ := by ext y; simp
      simp only [mem_Q, h0, sdiff_empty, notMem_empty, false_imp_iff, implies_true, true_and, mem_erase,
        mem_powerset]
      constructor
      · rintro (h | ⟨h1, h2, _⟩)
        · refine ⟨?_, h.trans (subset_insert _ _)⟩
          rintro rfl
          exact hβρ p hp (h (mem_insert_self _ _))
        · exact ⟨fun h => h2 h.ge, h1⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : ρ ⊆ t
        · left
          have : β p ∉ t := fun h => h1 (subset_antisymm h2 (insert_subset h h3))
          intro y hy
          rcases mem_insert.1 (h2 hy) with h | h
          · exact absurd (h ▸ hy) this
          · exact h
        · exact Or.inr ⟨h2, fun h => h1 (subset_antisymm h2 h), h3⟩
    rw [h1, h2] at h
    exact h.symm.trans (sphere_std (card_insert_of_notMem (hβρ p hp)))

structure Glue (W X : Finset (Finset ℕ)) (σ τ : Finset ℕ) (β : ℕ → ℕ) : Prop where
  cW : IsComplex W
  cX : IsComplex X
  hσ : σ ∈ W
  hτ : τ ∈ X
  mσ : ∀ t ∈ W, σ ⊆ t → t = σ
  mτ : ∀ t ∈ X, τ ⊆ t → t = τ
  inv : ∀ x, β (β x) = x
  im : ∀ x, x ∈ σ ↔ β x ∈ τ
  dis : ∀ a ∈ W, ∀ b ∈ X, ∀ v, v ∈ a → v ∈ b → False

theorem Glue.symm {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β) :
    Glue X W τ σ β :=
  ⟨g.cX, g.cW, g.hτ, g.hσ, g.mτ, g.mσ, g.inv, fun x => by rw [g.im (β x), g.inv],
    fun a ha b hb v h1 h2 => g.dis b hb a ha v h2 h1⟩

theorem Glue.inj {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β) :
    Function.Injective β := fun a b h => by rw [← g.inv a, h, g.inv]

theorem Glue.im_eq {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β) :
    σ.image β = τ := by
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (g.im x).1 hx
  · intro hy; exact ⟨β y, (g.im _).2 (by rwa [g.inv]), g.inv y⟩

def CS (W X : Finset (Finset ℕ)) (σ τ : Finset ℕ) (β : ℕ → ℕ) : Finset (Finset ℕ) :=
  W.erase σ ∪ X.erase τ ∪ (σ ∪ τ).powerset.filter
    (fun t => (∀ x ∈ σ, ¬ (x ∈ t ∧ β x ∈ t)) ∧ ¬ σ ⊆ t ∧ ¬ τ ⊆ t)

theorem mem_CS {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} {t : Finset ℕ} :
    t ∈ CS W X σ τ β ↔ (t ∈ W ∧ t ≠ σ) ∨ (t ∈ X ∧ t ≠ τ) ∨
      (t ⊆ σ ∪ τ ∧ (∀ x ∈ σ, ¬ (x ∈ t ∧ β x ∈ t)) ∧ ¬ σ ⊆ t ∧ ¬ τ ⊆ t) := by
  simp only [CS, mem_union, mem_filter, mem_powerset, mem_erase, or_assoc, ne_eq, and_comm (b := _ ∈ W),
    and_comm (b := _ ∈ X)]

theorem CS_symm {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β) :
    CS W X σ τ β = CS X W τ σ β := by
  ext t
  rw [mem_CS, mem_CS]
  have h : (∀ x ∈ σ, ¬ (x ∈ t ∧ β x ∈ t)) ↔ (∀ x ∈ τ, ¬ (x ∈ t ∧ β x ∈ t)) := by
    constructor
    · intro h x hx h'
      refine h (β x) ((g.im _).2 (by rwa [g.inv])) ⟨h'.2, by rw [g.inv]; exact h'.1⟩
    · intro h x hx h'
      refine h (β x) ((g.im _).1 hx) ⟨h'.2, by rw [g.inv]; exact h'.1⟩
  rw [h, union_comm σ τ]
  tauto

theorem CS_complex {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β)
    (hne : σ.Nonempty) : IsComplex (CS W X σ τ β) := by
  refine ⟨mem_CS.2 (Or.inl ⟨g.cW.1, hne.ne_empty.symm⟩), fun a ha b hb => ?_⟩
  rw [mem_CS] at ha ⊢
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨g.cW.2 a h1 b hb, fun h => h2 (g.mσ a h1 (h ▸ hb))⟩
  · exact Or.inr (Or.inl ⟨g.cX.2 a h1 b hb, fun h => h2 (g.mτ a h1 (h ▸ hb))⟩)
  · exact Or.inr (Or.inr ⟨hb.trans h1, fun x hx h => h2 x hx ⟨hb h.1, hb h.2⟩, fun h => h3 (h.trans hb),
      fun h => h4 (h.trans hb)⟩)

theorem link_left {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β)
    {s : Finset ℕ} (hs : s ∈ W) (hsσ : s ≠ σ) (hne : s.Nonempty) :
    PLEquiv (link W s) (link (CS W X σ τ β) s) := by
  have hσne : σ.Nonempty := by
    rcases σ.eq_empty_or_nonempty with h | h
    · exact absurd (g.mσ s hs (h ▸ empty_subset _)) hsσ
    · exact h
  have hc := CS_complex g hσne
  by_cases hsub : s ⊆ σ
  · have hρne : (σ \ s).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hsσ (subset_antisymm hsub h)
    have hτW : ∀ x ∈ σ, ∀ a ∈ W, β x ∉ a := fun x hx a ha h => g.dis a ha τ g.hτ _ h ((g.im x).1 hx)
    have h1 := cross_sub (β := β) g.inj (complex_link g.cW hs) (ρ := σ \ s)
      ((mem_link' g.cW).2 ⟨sdiff_disjoint, by rw [sdiff_union_of_subset hsub]; exact g.hσ⟩)
      (by
        intro t ht h
        obtain ⟨a1, a2⟩ := (mem_link' g.cW).1 ht
        have := g.mσ _ a2 (by rw [← sdiff_union_of_subset hsub]; exact union_subset_union_left h)
        rw [← this, union_sdiff_cancel_right a1])
      hρne (fun x hx h => hτW x (mem_sdiff.1 hx).1 σ g.hσ (mem_sdiff.1 h).1)
      (fun x hx h => hτW x (mem_sdiff.1 hx).1 _ (mem_link.1 h).1 (mem_singleton_self _))
    convert h1 using 1
    ext t
    rw [mem_link' hc, mem_Cross, mem_erase, mem_link' g.cW, mem_CS]
    obtain ⟨z, hz⟩ := hne
    constructor
    · rintro ⟨h0, ⟨a1, a2⟩ | ⟨a1, _⟩ | ⟨a1, a2, a3, a4⟩⟩
      · refine Or.inl ⟨?_, h0, a1⟩
        rintro rfl
        exact a2 (sdiff_union_of_subset hsub)
      · exact (g.dis s hs _ a1 z hz (mem_union_right _ hz)).elim
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · intro y hy
          have hys : y ∉ s := disjoint_left.1 h0 hy
          rcases mem_union.1 (a1 (mem_union_left _ hy)) with h | h
          · exact mem_union_left _ (mem_sdiff.2 ⟨h, hys⟩)
          · have hx : β y ∈ σ := (g.im _).2 (by rwa [g.inv])
            refine mem_union_right _ (mem_image.2 ⟨β y, mem_sdiff.2 ⟨hx, fun h' => ?_⟩, g.inv y⟩)
            exact a2 _ hx ⟨mem_union_right _ h', by rw [g.inv]; exact mem_union_left _ hy⟩
        · intro x hx h
          exact a2 x (mem_sdiff.1 hx).1 ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩
        · intro h
          apply a3
          rw [← sdiff_union_of_subset hsub]
          exact union_subset_union_left h
    · rintro (⟨a1, h0, a2⟩ | ⟨a1, a2, a3⟩)
      · refine ⟨h0, Or.inl ⟨a2, fun h => a1 ?_⟩⟩
        rw [← h, union_sdiff_cancel_right h0]
      · have h0 : Disjoint t s := by
          rw [disjoint_left]
          intro y hy hys
          rcases mem_union.1 (a1 hy) with h | h
          · exact (mem_sdiff.1 h).2 hys
          · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
            exact hτW x (mem_sdiff.1 hx).1 s hs hys
        have back : ∀ x ∈ σ, β x ∈ t ∪ s → x ∈ σ \ s ∧ β x ∈ t := by
          intro x hx h
          have h1 : β x ∈ t := (mem_union.1 h).resolve_right (hτW x hx s hs)
          refine ⟨?_, h1⟩
          rcases mem_union.1 (a1 h1) with h | h
          · exact absurd (mem_sdiff.1 h).1 (hτW x hx σ g.hσ)
          · obtain ⟨x', hx', h⟩ := mem_image.1 h
            exact g.inj h ▸ hx'
        refine ⟨h0, Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)⟩
        · refine union_subset (a1.trans ?_) (hsub.trans subset_union_left)
          refine union_subset_union sdiff_subset ?_
          rw [← g.im_eq]
          exact image_subset_image sdiff_subset
        · rintro x hx ⟨h1, h2⟩
          obtain ⟨b1, b2⟩ := back x hx h2
          exact a2 x b1 ⟨(mem_union.1 h1).resolve_right (mem_sdiff.1 b1).2, b2⟩
        · intro h
          apply a3
          intro y hy
          exact (mem_union.1 (h (mem_sdiff.1 hy).1)).resolve_right (mem_sdiff.1 hy).2
        · intro h
          exact (mem_sdiff.1 (back z (hsub hz) (h ((g.im z).1 (hsub hz)))).1).2 hz
  · obtain ⟨z, hz, hzσ⟩ := not_subset.1 hsub
    have : link W s = link (CS W X σ τ β) s := by
      ext t
      rw [mem_link' hc, mem_link' g.cW, mem_CS]
      refine and_congr_right fun _ => ⟨fun h => Or.inl ⟨h, ?_⟩, ?_⟩
      · intro h'
        exact hzσ (h' ▸ mem_union_right _ hz)
      · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
        · exact h.1
        · exact (g.dis s hs _ h z hz (mem_union_right _ hz)).elim
        · rcases mem_union.1 (h (mem_union_right _ hz)) with h | h
          · exact absurd h hzσ
          · exact (g.dis s hs _ g.hτ z hz h).elim
    rw [this]
    exact PLEquiv.refl _

theorem link_mixed {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β)
    {s : Finset ℕ} (hs1 : s ⊆ σ ∪ τ) (hs2 : ∀ x ∈ σ, ¬ (x ∈ s ∧ β x ∈ s))
    {y z : ℕ} (hy : y ∈ s) (hyσ : y ∈ σ) (hz : z ∈ s) (hzτ : z ∈ τ) :
    s.card ≤ σ.card ∧ IsPLSphere (σ.card - s.card) (link (CS W X σ τ β) s) := by
  have hc := CS_complex g ⟨y, hyσ⟩
  have hστ : ∀ x ∈ σ, x ∉ τ := fun x h1 h2 => g.dis σ g.hσ τ g.hτ x h1 h2
  have hβσ : ∀ x ∈ σ, β x ∉ σ := fun x h1 h2 => hστ _ h2 ((g.im x).1 h1)
  set ρ := σ.filter (fun x => x ∉ s ∧ β x ∉ s) with hρ
  have hcard : ρ.card + s.card = σ.card := by
    have h1 : (σ.filter (fun x => x ∈ s ∨ β x ∈ s)).card = s.card := by
      refine card_bij (fun x _ => if x ∈ s then x else β x) ?_ ?_ ?_
      · intro a ha
        have := (mem_filter.1 ha).2
        split_ifs with h
        · exact h
        · exact this.resolve_left h
      · intro a ha b hb hab
        have ha' := (mem_filter.1 ha).1
        have hb' := (mem_filter.1 hb).1
        split_ifs at hab with h1 h2 h2
        · exact hab
        · exact absurd (hab ▸ ha') (hβσ b hb')
        · exact absurd (hab ▸ hb') (hβσ a ha')
        · exact g.inj hab
      · intro b hb
        rcases mem_union.1 (hs1 hb) with h | h
        · exact ⟨b, mem_filter.2 ⟨h, Or.inl hb⟩, if_pos hb⟩
        · have h3 : β b ∈ σ := (g.im _).2 (by rwa [g.inv])
          have h4 : β b ∉ s := fun h' => hs2 _ h3 ⟨h', by rwa [g.inv]⟩
          exact ⟨β b, mem_filter.2 ⟨h3, Or.inr (by rwa [g.inv])⟩, by rw [if_neg h4, g.inv]⟩
    rw [← h1, ← card_filter_add_card_filter_not (s := σ) (fun x => x ∉ s ∧ β x ∉ s)]
    congr 2
    exact filter_congr fun x _ => by tauto
  have hl : link (CS W X σ τ β) s = Dia β ρ := by
    ext t
    rw [mem_link' hc, mem_Dia, mem_CS]
    constructor
    · rintro ⟨h0, ⟨h, _⟩ | ⟨h, _⟩ | ⟨a1, a2, _, _⟩⟩
      · exact (g.dis _ h τ g.hτ z (mem_union_right _ hz) hzτ).elim
      · exact (g.dis σ g.hσ _ h y hyσ (mem_union_right _ hy)).elim
      · refine ⟨?_, fun x hx h => a2 x (mem_filter.1 hx).1 ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩⟩
        intro w hw
        have hws : w ∉ s := disjoint_left.1 h0 hw
        rcases mem_union.1 (a1 (mem_union_left _ hw)) with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨h, hws, fun h' => a2 w h ⟨mem_union_left _ hw, mem_union_right _ h'⟩⟩)
        · have h3 : β w ∈ σ := (g.im _).2 (by rwa [g.inv])
          refine mem_union_right _ (mem_image.2 ⟨β w, mem_filter.2 ⟨h3, ?_, by rwa [g.inv]⟩, g.inv w⟩)
          exact fun h' => a2 _ h3 ⟨mem_union_right _ h', by rw [g.inv]; exact mem_union_left _ hw⟩
    · rintro ⟨a1, a2⟩
      have hst : ∀ x ∈ σ, x ∈ t → x ∈ ρ := by
        intro x hx h
        rcases mem_union.1 (a1 h) with h | h
        · exact h
        · obtain ⟨x', hx', rfl⟩ := mem_image.1 h
          exact absurd hx (hβσ x' (mem_filter.1 hx').1)
      have hst' : ∀ x ∈ σ, β x ∈ t → x ∈ ρ := by
        intro x hx h
        rcases mem_union.1 (a1 h) with h | h
        · exact absurd (mem_filter.1 h).1 (hβσ x hx)
        · obtain ⟨x', hx', h⟩ := mem_image.1 h
          exact g.inj h ▸ hx'
      have hpair : ∀ x ∈ σ, ¬ (x ∈ t ∪ s ∧ β x ∈ t ∪ s) := by
        rintro x hx ⟨h1, h2⟩
        rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
        · exact a2 x (hst x hx h1) ⟨h1, h2⟩
        · exact (mem_filter.1 (hst x hx h1)).2.2 h2
        · exact (mem_filter.1 (hst' x hx h2)).2.1 h1
        · exact hs2 x hx ⟨h1, h2⟩
      refine ⟨?_, Or.inr (Or.inr ⟨?_, hpair, ?_, ?_⟩)⟩
      · rw [disjoint_left]
        intro w hw hws
        rcases mem_union.1 (a1 hw) with h | h
        · exact (mem_filter.1 h).2.1 hws
        · obtain ⟨x', hx', rfl⟩ := mem_image.1 h
          exact (mem_filter.1 hx').2.2 hws
      · refine union_subset (a1.trans ?_) hs1
        refine union_subset_union (filter_subset _ _) ?_
        rw [← g.im_eq]
        exact image_subset_image (filter_subset _ _)
      · intro h
        have h3 : β z ∈ σ := (g.im _).2 (by rwa [g.inv])
        exact hpair _ h3 ⟨h h3, by rw [g.inv]; exact mem_union_right _ hz⟩
      · intro h
        exact hpair y hyσ ⟨mem_union_right _ hy, h ((g.im y).1 hyσ)⟩
  refine ⟨by omega, ?_⟩
  rw [hl, show σ.card - s.card = ρ.card by omega]
  exact Dia_sphere g.inj fun x hx h => hβσ x (mem_filter.1 hx).1 (mem_filter.1 h).1

theorem CS_cases {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β)
    {s : Finset ℕ} (hs : s ∈ CS W X σ τ β) (hne : s.Nonempty) :
    (s ∈ W ∧ PLEquiv (link W s) (link (CS W X σ τ β) s)) ∨
    (s ∈ X ∧ PLEquiv (link X s) (link (CS W X σ τ β) s)) ∨
    (s ∉ W ∧ s.card ≤ σ.card ∧ IsPLSphere (σ.card - s.card) (link (CS W X σ τ β) s)) := by
  have hL : s ∈ W → s ≠ σ → s ∈ W ∧ PLEquiv (link W s) (link (CS W X σ τ β) s) :=
    fun h1 h2 => ⟨h1, link_left g h1 h2 hne⟩
  have hR : s ∈ X → s ≠ τ → s ∈ X ∧ PLEquiv (link X s) (link (CS W X σ τ β) s) := by
    intro h1 h2
    rw [CS_symm g]
    exact ⟨h1, link_left g.symm h1 h2 hne⟩
  rcases mem_CS.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl (hL h1 h2)
  · exact Or.inr (Or.inl (hR h1 h2))
  · by_cases hσ : s ⊆ σ
    · exact Or.inl (hL (g.cW.2 _ g.hσ _ hσ) fun h => h3 h.ge)
    by_cases hτ : s ⊆ τ
    · exact Or.inr (Or.inl (hR (g.cX.2 _ g.hτ _ hτ) fun h => h4 h.ge))
    obtain ⟨z, hz, hz'⟩ := not_subset.1 hσ
    obtain ⟨y, hy, hy'⟩ := not_subset.1 hτ
    have hzτ := (mem_union.1 (h1 hz)).resolve_left hz'
    have hyσ := (mem_union.1 (h1 hy)).resolve_right hy'
    exact Or.inr (Or.inr ⟨fun h => g.dis s h τ g.hτ z hz hzτ, link_mixed g h1 h2 hy hyσ hz hzτ⟩)

theorem CS_manifold {d : ℕ} {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β)
    (hW : IsPLManifold d W) (hX : IsPLManifold d X) (hbX : boundary d X = {∅}) (hσ : σ.card = d + 1) :
    IsPLManifold d (CS W X σ τ β) ∧ boundary d (CS W X σ τ β) = boundary d W := by
  have hσne : σ.Nonempty := card_pos.1 (by omega)
  have hXb : ∀ s ∈ X, s.Nonempty → ¬ IsPLBall (d + 1 - s.card) (link X s) := by
    intro s hs hne h
    have : s ∈ boundary d X := mem_boundary.2 ⟨hs, Or.inr h⟩
    rw [hbX, mem_singleton] at this
    exact hne.ne_empty this
  refine ⟨⟨CS_complex g hσne, fun s hs hne => ?_⟩, ?_⟩
  · rcases CS_cases g hs hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h1, h2⟩
    · obtain ⟨a1, a2⟩ := hW.2 s h1 hne
      exact ⟨a1, a2.imp (fun h => h2.symm.trans h) (fun h => ⟨h.1, h2.symm.trans h.2⟩)⟩
    · obtain ⟨a1, a2⟩ := hX.2 s h1 hne
      exact ⟨a1, a2.imp (fun h => h2.symm.trans h) (fun h => ⟨h.1, h2.symm.trans h.2⟩)⟩
    · rw [hσ] at h1 h2
      exact ⟨h1, Or.inl h2⟩
  · ext s
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [mem_boundary, true_or, and_true]
      exact ⟨fun _ => g.cW.1, fun _ => (CS_complex g hσne).1⟩
    have hne' := hne.ne_empty
    simp only [mem_boundary, hne', false_or]
    constructor
    · rintro ⟨h1, h2⟩
      rcases CS_cases g h1 hne with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨_, b1, b2⟩
      · exact ⟨b1, h2.1, b2.trans h2.2⟩
      · exact absurd ⟨h2.1, b2.trans h2.2⟩ (hXb s b1 hne)
      · exact absurd h2 (not_ball_of_sphere b2)
    · rintro ⟨h1, h2⟩
      have hsσ : s ≠ σ := by
        rintro rfl
        have := h2.1
        omega
      exact ⟨mem_CS.2 (Or.inl ⟨h1, hsσ⟩), h2.1, (link_left g h1 hsσ hne).symm.trans h2.2⟩

theorem CS_euler {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β)
    (hodd : Odd σ.card) : euler (CS W X σ τ β) = euler W + euler X - 2 := by
  have hσne : σ.Nonempty := card_pos.1 hodd.pos
  have hτne : τ.Nonempty := by rw [← g.im_eq]; exact hσne.image _
  have hτc : τ.card = σ.card := by rw [← g.im_eq, card_image_of_injective _ g.inj]
  have hστ : ∀ x ∈ σ, x ∉ τ := fun x h1 h2 => g.dis σ g.hσ τ g.hτ x h1 h2
  have hβσ : ∀ x ∈ σ, β x ∉ σ := fun x h1 h2 => hστ _ h2 ((g.im x).1 h1)
  set M := (Dia β σ).filter (fun t => ¬ t ⊆ σ ∧ ¬ t ⊆ τ) with hM
  have hemp : ∀ t : Finset ℕ, t ⊆ σ → t ⊆ τ → t = ∅ := by
    intro t h1 h2
    by_contra h
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h
    exact hστ x (h1 hx) (h2 hx)
  have hD : Dia β σ = (σ.powerset ∪ τ.powerset.erase ∅) ∪ M := by
    ext t
    simp only [hM, mem_union, mem_filter, mem_powerset, mem_erase, mem_Dia, g.im_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases a : t ⊆ σ
      · exact Or.inl (Or.inl a)
      · by_cases b : t ⊆ τ
        · exact Or.inl (Or.inr ⟨fun h => a (h ▸ empty_subset _), b⟩)
        · exact Or.inr ⟨⟨h1, h2⟩, a, b⟩
    · rintro ((h | ⟨_, h⟩) | h)
      · exact ⟨h.trans subset_union_left, fun x hx h' => hβσ x hx (h h'.2)⟩
      · exact ⟨h.trans subset_union_right, fun x hx h' => hστ x hx (h h'.1)⟩
      · exact h.1
  have hC : CS W X σ τ β = (W.erase σ ∪ (X.erase τ).erase ∅) ∪ M := by
    ext t
    simp only [hM, mem_union, mem_filter, mem_erase, mem_Dia, mem_CS, g.im_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl (Or.inl ⟨h2, h1⟩)
      · by_cases h : t = ∅
        · subst h; exact Or.inl (Or.inl ⟨hσne.ne_empty.symm, g.cW.1⟩)
        · exact Or.inl (Or.inr ⟨h, h2, h1⟩)
      · by_cases a : t ⊆ σ
        · exact Or.inl (Or.inl ⟨fun h => h3 h.ge, g.cW.2 _ g.hσ _ a⟩)
        · by_cases b : t ⊆ τ
          · exact Or.inl (Or.inr ⟨fun h => a (h ▸ empty_subset _), fun h => h4 h.ge, g.cX.2 _ g.hτ _ b⟩)
          · exact Or.inr ⟨⟨h1, h2⟩, a, b⟩
    · rintro ((⟨h1, h2⟩ | ⟨_, h1, h2⟩) | ⟨⟨h1, h2⟩, h3, h4⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · refine Or.inr (Or.inr ⟨h1, h2, fun h => h4 ?_, fun h => h3 ?_⟩)
        · intro y hy
          refine (mem_union.1 (h1 hy)).resolve_left fun hyσ => ?_
          obtain ⟨z, hz, hz'⟩ := not_subset.1 h3
          have hzτ := (mem_union.1 (h1 hz)).resolve_left hz'
          have h5 : β z ∈ σ := (g.im _).2 (by rwa [g.inv])
          exact h2 _ h5 ⟨h h5, by rwa [g.inv]⟩
        · intro y hy
          refine (mem_union.1 (h1 hy)).resolve_right fun hyτ => ?_
          obtain ⟨z, hz, hz'⟩ := not_subset.1 h4
          have hzσ := (mem_union.1 (h1 hz)).resolve_right hz'
          exact h2 z hzσ ⟨hz, h ((g.im z).1 hzσ)⟩
  have hWX : ∀ t ∈ W, t ∈ X → t = ∅ := by
    intro t h1 h2
    by_contra h
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h
    exact g.dis t h1 t h2 x hx hx
  have d1 : Disjoint σ.powerset (τ.powerset.erase ∅) := by
    rw [disjoint_left]; intro t h1 h2
    obtain ⟨h2, h3⟩ := mem_erase.1 h2
    exact h2 (hemp t (mem_powerset.1 h1) (mem_powerset.1 h3))
  have d2 : Disjoint (σ.powerset ∪ τ.powerset.erase ∅) M := by
    rw [disjoint_left]; intro t h1 h2
    obtain ⟨_, h3, h4⟩ := mem_filter.1 h2
    rcases mem_union.1 h1 with h | h
    · exact h3 (mem_powerset.1 h)
    · exact h4 (mem_powerset.1 (mem_erase.1 h).2)
  have d3 : Disjoint (W.erase σ) ((X.erase τ).erase ∅) := by
    rw [disjoint_left]; intro t h1 h2
    simp only [mem_erase] at h1 h2
    exact h2.1 (hWX t h1.2 h2.2.2)
  have d4 : Disjoint (W.erase σ ∪ (X.erase τ).erase ∅) M := by
    rw [disjoint_left]; intro t h1 h2
    obtain ⟨h5, h3, h4⟩ := mem_filter.1 h2
    have h5 := (mem_Dia.1 h5).1
    rw [g.im_eq] at h5
    obtain ⟨z, hz, hz'⟩ := not_subset.1 h3
    obtain ⟨y, hy, hy'⟩ := not_subset.1 h4
    have hzτ := (mem_union.1 (h5 hz)).resolve_left hz'
    have hyσ := (mem_union.1 (h5 hy)).resolve_right hy'
    simp only [mem_union, mem_erase] at h1
    rcases h1 with h | h
    · exact g.dis t h.2 τ g.hτ z hz hzτ
    · exact g.dis σ g.hσ t h.2.2 y hyσ hy
  have s1 := e_sphere (Dia_sphere g.inj hβσ)
  rw [hodd.neg_one_pow, hD] at s1
  unfold e at s1
  rw [sum_union d2, sum_union d1, sum_powerset_neg_one_pow_card_of_nonempty hσne] at s1
  have s2 := sum_powerset_neg_one_pow_card_of_nonempty hτne
  rw [← add_sum_erase _ _ (empty_mem_powerset τ)] at s2
  have s3 := add_sum_erase W (fun t => (-1 : ℤ) ^ t.card) g.hσ
  have s4 := add_sum_erase X (fun t => (-1 : ℤ) ^ t.card) g.hτ
  have s5 := add_sum_erase (X.erase τ) (fun t => (-1 : ℤ) ^ t.card)
    (mem_erase.2 ⟨hτne.ne_empty.symm, g.cX.1⟩)
  rw [euler_eq (CS_complex g hσne).1, euler_eq g.cW.1, euler_eq g.cX.1, hC]
  unfold e
  rw [sum_union d4, sum_union d3]
  simp only [hτc, hodd.neg_one_pow, card_empty, pow_zero] at s2 s3 s4 s5
  linarith

theorem CS_conn {W X : Finset (Finset ℕ)} {σ τ : Finset ℕ} {β : ℕ → ℕ} (g : Glue W X σ τ β)
    (h3 : 3 ≤ σ.card) (hW : IsConnectedComplex W) (hX : IsConnectedComplex X) :
    IsConnectedComplex (CS W X σ τ β) := by
  have hτc : τ.card = σ.card := by rw [← g.im_eq, card_image_of_injective _ g.inj]
  have hστ : ∀ x ∈ σ, x ∉ τ := fun x h1 h2 => g.dis σ g.hσ τ g.hτ x h1 h2
  have eW : ∀ a b, {a, b} ∈ W → {a, b} ∈ CS W X σ τ β := fun a b h =>
    mem_CS.2 (Or.inl ⟨h, fun h' => by have := card_le_two (a := a) (b := b); rw [h'] at this; omega⟩)
  have eX : ∀ a b, {a, b} ∈ X → {a, b} ∈ CS W X σ τ β := fun a b h =>
    mem_CS.2 (Or.inr (Or.inl ⟨h, fun h' => by have := card_le_two (a := a) (b := b); rw [h'] at this; omega⟩))
  have vert : ∀ u, {u} ∈ CS W X σ τ β → {u} ∈ W ∨ {u} ∈ X := by
    intro u hu
    rcases mem_CS.1 hu with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · rcases mem_union.1 (singleton_subset_iff.1 h.1) with h | h
      · exact Or.inl (g.cW.2 _ g.hσ _ (singleton_subset_iff.2 h))
      · exact Or.inr (g.cX.2 _ g.hτ _ (singleton_subset_iff.2 h))
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < σ.card)
  have hbτ := (g.im b).1 hb
  have haW : {a} ∈ W := g.cW.2 _ g.hσ _ (singleton_subset_iff.2 ha)
  have hbX : {β b} ∈ X := g.cX.2 _ g.hτ _ (singleton_subset_iff.2 hbτ)
  have bridge : {a, β b} ∈ CS W X σ τ β := by
    refine mem_CS.2 (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩))
    · exact insert_subset (mem_union_left _ ha) (singleton_subset_iff.2 (mem_union_right _ hbτ))
    · rintro x hx ⟨h1, h2⟩
      simp only [mem_insert, mem_singleton] at h1 h2
      have hxa : x = a := h1.resolve_right fun h => hστ x hx (h ▸ hbτ)
      have hxb : β x = β b := h2.resolve_left fun h => hστ a ha (h ▸ (g.im x).1 hx)
      exact hab (hxa ▸ g.inj hxb)
    · intro h
      have := (card_le_card h).trans card_le_two
      omega
    · intro h
      have := (card_le_card h).trans card_le_two
      omega
  have hsym : ∀ a b : ℕ, ({a, b} : Finset ℕ) ∈ CS W X σ τ β → ({b, a} : Finset ℕ) ∈ CS W X σ τ β := by
    intro a b h; rwa [pair_comm]
  have toa : ∀ u, {u} ∈ CS W X σ τ β → Relation.ReflTransGen (fun a b => {a, b} ∈ CS W X σ τ β) u a := by
    intro u hu
    rcases vert u hu with h | h
    · exact Relation.ReflTransGen.mono (r := fun a b => {a, b} ∈ W) eW _ _ (hW.2 u a h haW)
    · exact (Relation.ReflTransGen.mono (r := fun a b => {a, b} ∈ X) eX _ _ (hX.2 u _ h hbX)).tail (hsym _ _ bridge)
  have back : ∀ u v, Relation.ReflTransGen (fun a b => {a, b} ∈ CS W X σ τ β) u v →
      Relation.ReflTransGen (fun a b => {a, b} ∈ CS W X σ τ β) v u := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h2 ih => exact Relation.ReflTransGen.head (hsym _ _ h2) ih
  refine ⟨⟨a, ?_⟩, fun u v hu hv => (toa u hu).trans (back _ _ (toa v hv))⟩
  have := eW a a (by simpa using haW)
  simpa using this

theorem closed_rename {d : ℕ} {X : Finset (Finset ℕ)} (hX : IsClosedConnectedManifold d X) {f : ℕ → ℕ}
    (hf : Function.Injective f) : IsClosedConnectedManifold d (X.image (image f)) := by
  obtain ⟨⟨hc, hm⟩, hb, ⟨v, hv⟩, hconn⟩ := hX
  have hF := image_injective hf
  have hmem : ∀ t : Finset ℕ, t.image f ∈ X.image (image f) ↔ t ∈ X := by
    intro t
    rw [mem_image]
    exact ⟨fun ⟨a, h1, h2⟩ => hF h2 ▸ h1, fun h => ⟨t, h, rfl⟩⟩
  have hc' : IsComplex (X.image (image f)) := by
    refine ⟨mem_image.2 ⟨∅, hc.1, image_empty _⟩, fun a ha b hb => ?_⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := subset_image_iff.1 hb
    exact (hmem b').2 (hc.2 a' ha' b' hb')
  have hl : ∀ s : Finset ℕ, link (X.image (image f)) (s.image f) = (link X s).image (image f) := by
    intro s
    ext t
    refine (mem_link' hc').trans (Iff.trans ?_ mem_image.symm)
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨t', _, rfl⟩ := mem_image.1 (hc'.2 _ h2 t subset_union_left)
      have h2 := (hmem (t' ∪ s)).1 (by rwa [image_union])
      exact ⟨t', (mem_link' hc).2 ⟨(disjoint_image hf).1 h1, h2⟩, rfl⟩
    · rintro ⟨t', h, rfl⟩
      rw [mem_link' hc] at h
      exact ⟨(disjoint_image hf).2 h.1, by rw [← image_union]; exact (hmem _).2 h.2⟩
  have hlink : ∀ s, PLEquiv (link X s) (link (X.image (image f)) (s.image f)) := by
    intro s; rw [hl]; exact PLEquiv.rename _ f hf
  refine ⟨⟨hc', ?_⟩, ?_, ?_, ?_⟩
  · intro s hs hne
    obtain ⟨s', hs', rfl⟩ := mem_image.1 hs
    rw [card_image_of_injective _ hf]
    obtain ⟨a1, a2⟩ := hm s' hs' (image_nonempty.1 hne)
    exact ⟨a1, a2.imp (fun h => (hlink s').symm.trans h) (fun h => ⟨h.1, (hlink s').symm.trans h.2⟩)⟩
  · ext s
    rw [mem_boundary, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      obtain ⟨s, hs, rfl⟩ := mem_image.1 h1
      have h2 := h2.resolve_left h3
      rw [card_image_of_injective _ hf] at h2
      have : s ∈ boundary d X := mem_boundary.2 ⟨hs, Or.inr ⟨h2.1, (hlink s).trans h2.2⟩⟩
      rw [hb, mem_singleton] at this
      subst this
      exact h3 (image_empty _)
    · rintro rfl
      exact ⟨hc'.1, Or.inl rfl⟩
  · exact ⟨f v, by rw [← image_singleton]; exact (hmem _).2 hv⟩
  · intro u w hu hw
    have hex : ∀ u, {u} ∈ X.image (image f) → ∃ u', f u' = u ∧ {u'} ∈ X := by
      intro u hu
      obtain ⟨s, hs, h⟩ := mem_image.1 hu
      have : u ∈ s.image f := by rw [h]; exact mem_singleton_self u
      obtain ⟨u', h1, h2⟩ := mem_image.1 this
      exact ⟨u', h2, hc.2 s hs _ (singleton_subset_iff.2 h1)⟩
    obtain ⟨u', rfl, hu'⟩ := hex u hu
    obtain ⟨w', rfl, hw'⟩ := hex w hw
    refine Relation.ReflTransGen.lift (r := fun a b => {a, b} ∈ X) (p := fun a b => {a, b} ∈ X.image (image f)) f ?_ _ _
      (hconn u' w' hu' hw')
    intro a b h
    have := (hmem _).2 h
    rwa [image_insert, image_singleton] at this

theorem add_step {n : ℕ} (hn : Odd n) {M W X : Finset (Finset ℕ)} (hW : IsNullbordism n M W)
    (hX : IsClosedConnectedManifold (n + 1) X) :
    ∃ W', IsNullbordism n M W' ∧ euler W' = euler W + euler X - 2 := by
  obtain ⟨hWm, hWc, hWb⟩ := hW
  obtain ⟨σ, hσ, hσc, hσm⟩ := facet hWm hWc.1
  obtain ⟨τ0, hτ0, hτ0c, _⟩ := facet hX.1 hX.2.2.1
  obtain ⟨π, hπ⟩ := exists_perm (hτ0c.trans hσc.symm)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a ∈ W, ∀ x ∈ a, x < N := by
    refine ⟨(W.biUnion id).sup id + 1, fun a ha x hx => Nat.lt_succ_of_le ?_⟩
    exact le_sup (f := id) (mem_biUnion.2 ⟨a, ha, hx⟩)
  set f : ℕ → ℕ := fun x => π x + N with hf
  have hfi : Function.Injective f := fun a b h => π.injective (Nat.add_right_cancel h)
  have hX' := closed_rename hX hfi
  have heX : euler (X.image (image f)) = euler X := by
    rw [euler_eq hX'.1.1.1, euler_eq hX.1.1.1, ← e_inv (PLEquiv.rename X f hfi)]
  have hτ : τ0.image f ∈ X.image (image f) := mem_image_of_mem _ hτ0
  have hτc : (τ0.image f).card = n + 1 + 1 := by rw [card_image_of_injective _ hfi, hτ0c]
  have hτe : τ0.image f = σ.image (fun x => x + N) := by rw [← hπ, image_image]; rfl
  set β : ℕ → ℕ := fun x => if x < N then x + N else if x < 2 * N then x - N else x with hβ
  have hinv : ∀ x, β (β x) = x := by
    intro x; simp only [hβ]; split_ifs <;> omega
  have hge : ∀ b ∈ X.image (image f), ∀ v ∈ b, N ≤ v := by
    intro b hb v hv
    obtain ⟨b, _, rfl⟩ := mem_image.1 hb
    obtain ⟨y, _, rfl⟩ := mem_image.1 hv
    exact Nat.le_add_left _ _
  have g : Glue W (X.image (image f)) σ (τ0.image f) β := by
    refine ⟨hWm.1, hX'.1.1, hσ, hτ, hσm, ?_, hinv, ?_, ?_⟩
    · intro t ht h
      have h1 : t.card ≤ n + 1 + 1 := by
        refine (hX'.1.2 t ht ?_).1
        exact (card_pos.1 (by omega)).mono h
      exact (eq_of_subset_of_card_le h (by omega)).symm
    · intro x
      rw [hτe, mem_image]
      constructor
      · intro hx
        exact ⟨x, hx, by simp only [hβ]; rw [if_pos (hN σ hσ x hx)]⟩
      · rintro ⟨y, hy, h⟩
        have hyN := hN σ hσ y hy
        have : β y = y + N := by simp only [hβ]; rw [if_pos hyN]
        have h2 : β y = β x := this.trans h
        have h3 : y = x := by rw [← hinv y, h2, hinv]
        exact h3 ▸ hy
    · intro a ha b hb v h1 h2
      have := hN a ha v h1
      have := hge b hb v h2
      omega
  obtain ⟨h1, h2⟩ := CS_manifold g hWm hX'.1 hX'.2.1 hσc
  refine ⟨_, ⟨h1, CS_conn g ?_ hWc hX'.2.2, by rw [h2]; exact hWb⟩, ?_⟩
  · have := hn.pos; omega
  · rw [CS_euler g (by rw [hσc]; exact hn.add_one.add_one), heX]

theorem part2 {n : ℕ} {M : Finset (Finset ℕ)} (hW : ∃ W, IsNullbordism n M W)
    (hX : ∃ X, IsClosedConnectedManifold (n + 1) X ∧ 2 < euler X) :
    (∀ B : ℤ, ∃ W, IsNullbordism n M W ∧ B < euler W) ∧ ¬ HasMaximalNullbordism n M := by
  obtain ⟨X, hX, hX2⟩ := hX
  have hn : Odd n := by
    rw [← Nat.not_even_iff_odd]
    intro hn
    have h1 := dehn hX.1
    have h2 : euler (boundary (n + 1) X) = 0 := by rw [hX.2.1]; rfl
    rw [hn.add_one.neg_one_pow, h2] at h1
    linarith
  obtain ⟨W, hW⟩ := hW
  have h : ∀ k : ℕ, ∃ W', IsNullbordism n M W' ∧ euler W + k ≤ euler W' := by
    intro k
    induction k with
    | zero => exact ⟨W, hW, by simp⟩
    | succ k ih =>
      obtain ⟨W1, h1, h2⟩ := ih
      obtain ⟨W2, h3, h4⟩ := add_step hn h1 hX
      exact ⟨W2, h3, by push_cast; linarith⟩
  have hB : ∀ B : ℤ, ∃ W, IsNullbordism n M W ∧ B < euler W := by
    intro B
    obtain ⟨W', h1, h2⟩ := h (B - euler W + 1).toNat
    refine ⟨W', h1, ?_⟩
    have := Int.self_le_toNat (B - euler W + 1)
    linarith
  refine ⟨hB, ?_⟩
  rintro ⟨W0, _, h0⟩
  obtain ⟨W', h1, h2⟩ := hB (euler W0)
  exact absurd (h0 W' h1) (not_le.2 h2)

theorem stellar_complex {K : Finset (Finset ℕ)} (hK : IsComplex K) {s : Finset ℕ} {v : ℕ}
    (hne : s.Nonempty) (hv : {v} ∉ K) : IsComplex (stellar K s v) := by
  constructor
  · rw [mem_stellar hK hv]
    exact Or.inl ⟨notMem_empty _, hK.1, fun h => hne.ne_empty (subset_empty.1 h)⟩
  · intro a ha b hb
    rw [mem_stellar hK hv] at ha ⊢
    rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨fun h => h1 (hb h), hK.2 _ h2 _ hb, fun h => h3 (h.trans hb)⟩
    · by_cases hvb : v ∈ b
      · exact Or.inr ⟨hvb, fun h => h2 (h.trans (erase_subset_erase _ hb)),
          hK.2 _ h3 _ (union_subset_union_left (erase_subset_erase _ hb))⟩
      · have hb' : b ⊆ a.erase v := fun x hx => mem_erase.2 ⟨fun h => hvb (h ▸ hx), hb hx⟩
        exact Or.inl ⟨hvb, hK.2 _ h3 _ (hb'.trans subset_union_left), fun h => h2 (h.trans hb')⟩

theorem complex_of_faces {K : Finset (Finset ℕ)} (h0 : ∅ ∈ K) (h : ∀ s ∈ K, ∀ x ∈ s, s.erase x ∈ K) :
    IsComplex K := by
  refine ⟨h0, ?_⟩
  have : ∀ n : ℕ, ∀ s ∈ K, ∀ t, t ⊆ s → (s \ t).card = n → t ∈ K := by
    intro n
    induction n with
    | zero =>
      intro s hs t ht hc
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hc
      rwa [subset_antisymm ht hc]
    | succ n ih =>
      intro s hs t ht hc
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (s \ t).card)
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      refine ih _ (h s hs x hx1) t (fun y hy => mem_erase.2 ⟨fun h => hx2 (h ▸ hy), ht hy⟩) ?_
      have : s.erase x \ t = (s \ t).erase x := by grind
      rw [this, card_erase_of_mem hx, hc]; rfl
  exact fun s hs t ht => this _ s hs t ht rfl

/-- the vertex set coded by a bit mask -/
def D (n : ℕ) : Finset ℕ := (range 10).filter (fun i => n.testBit i = true)

def R (L : List ℕ) : Finset (Finset ℕ) := (L.map D).toFinset

def mkS (L : List ℕ) : ℕ := L.foldr (fun a S => 2 ^ a ||| S) 0

theorem mem_D {n i : ℕ} : i ∈ D n ↔ i < 10 ∧ n.testBit i = true := by simp [D]

theorem mem_R {L : List ℕ} {t : Finset ℕ} : t ∈ R L ↔ ∃ a ∈ L, D a = t := by simp [R]

theorem mkS_iff {L : List ℕ} {a : ℕ} : (mkS L).testBit a = true ↔ a ∈ L := by
  induction L with
  | nil => simp [mkS]
  | cons b L ih =>
    have : mkS (b :: L) = 2 ^ b ||| mkS L := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
    exact or_congr_left eq_comm

theorem D_or (a b : ℕ) : D (a ||| b) = D a ∪ D b := by
  ext i; simp only [mem_union, mem_D, Nat.testBit_or, Bool.or_eq_true]; tauto

theorem D_bit {v : ℕ} (hv : v < 10) : D (2 ^ v) = {v} := by
  ext i; simp only [mem_D, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]
  constructor
  · rintro ⟨_, h⟩; exact h.symm
  · rintro rfl; exact ⟨hv, rfl⟩

theorem D_xor {a v : ℕ} (h : a.testBit v = true) : D (a ^^^ 2 ^ v) = (D a).erase v := by
  ext i
  simp only [mem_D, mem_erase, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : v = i
  · subst hi; simp [h]
  · simp [hi, Ne.symm hi]

theorem bit_hi {a i : ℕ} (ha : a < 1024) (hi : ¬ i < 10) : a.testBit i = false := by
  refine Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha ?_)
  calc 1024 = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)

theorem D_sub {a b : ℕ} (ha : a < 1024) : D a ⊆ D b ↔ a &&& b = a := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    by_cases hi : i < 10
    · cases hai : a.testBit i
      · rfl
      · rw [(mem_D.1 (h (mem_D.2 ⟨hi, hai⟩))).2]; rfl
    · rw [bit_hi ha hi]; rfl
  · intro h i hi
    obtain ⟨h1, h2⟩ := mem_D.1 hi
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at h2
    exact mem_D.2 ⟨h1, h2.2⟩

theorem D_inj {a b : ℕ} (ha : a < 1024) (hb : b < 1024) (h : D a = D b) : a = b := by
  have h1 := (D_sub ha).1 h.subset
  have h2 := (D_sub hb).1 h.symm.subset
  rw [← h1, Nat.and_comm, h2]

def facesOK (L : List ℕ) : Bool :=
  (mkS L).testBit 0 && L.all fun a => decide (a < 1024) &&
    (List.range 10).all fun i => !(a.testBit i) || (mkS L).testBit (a ^^^ 2 ^ i)

theorem facesOK_sound {L : List ℕ} (h : facesOK L = true) : IsComplex (R L) ∧ ∀ a ∈ L, a < 1024 := by
  simp only [facesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, mkS_iff,
    Bool.not_eq_true', List.mem_range] at h
  refine ⟨complex_of_faces (mem_R.2 ⟨0, h.1, by simp [D]⟩) ?_, fun a ha => (h.2 a ha).1⟩
  intro s hs x hx
  obtain ⟨a, ha, rfl⟩ := mem_R.1 hs
  obtain ⟨h1, h2⟩ := mem_D.1 hx
  refine mem_R.2 ⟨_, ((h.2 a ha).2 x h1).resolve_left (by simp [h2]), D_xor h2⟩

theorem mem_R_iff {L : List ℕ} (hL : ∀ a ∈ L, a < 1024) {a : ℕ} (ha : a < 1024) : D a ∈ R L ↔ a ∈ L := by
  rw [mem_R]
  exact ⟨fun ⟨b, h1, h2⟩ => D_inj (hL b h1) ha h2 ▸ h1, fun h => ⟨a, h, rfl⟩⟩

/-- checks that `M` is the stellar subdivision of `L` at `s` with new vertex `v` -/
def stepOK (L M : List ℕ) (s v : ℕ) : Bool :=
  (facesOK L && (mkS L).testBit s && decide (s ≠ 0) && decide (v < 10) && !((mkS L).testBit (2 ^ v))) &&
  ((M.all fun a => if a.testBit v then
      decide (s &&& (a ^^^ 2 ^ v) ≠ s) && (mkS L).testBit ((a ^^^ 2 ^ v) ||| s)
    else (mkS L).testBit a && decide (s &&& a ≠ s)) &&
  (L.all fun a => decide (s &&& a = s) || ((mkS M).testBit a &&
      (!((mkS L).testBit (a ||| s)) || (mkS M).testBit (a ||| 2 ^ v)))))

theorem stepOK_sound {L M : List ℕ} {s v : ℕ} (h : stepOK L M s v = true) : PLEquiv (R L) (R M) := by
  simp only [stepOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, mkS_iff,
    Bool.not_eq_true', ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩ := h
  obtain ⟨hc, hb⟩ := facesOK_sound h1
  have hs := hb s h2
  have h2v : 2 ^ v < 1024 := by
    calc 2 ^ v < 2 ^ 10 := Nat.pow_lt_pow_right (by norm_num) h4
      _ = 1024 := by norm_num
  have h5' : 2 ^ v ∉ L := fun h => by rw [mkS_iff.2 h] at h5; exact Bool.noConfusion h5
  have hv : {v} ∉ R L := by rwa [← D_bit h4, mem_R_iff hb h2v]
  have hsR : D s ∈ R L := mem_R.2 ⟨s, h2, rfl⟩
  have hne : (D s).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    exact h3 (D_inj hs (by norm_num) (h.trans (by simp [D])))
  have key : stellar (R L) (D s) v = R M := by
    ext t
    rw [mem_stellar hc hv]
    constructor
    · rintro (⟨_, a2, a3⟩ | ⟨a1, a2, a3⟩)
      · obtain ⟨a, ha, rfl⟩ := mem_R.1 a2
        rw [D_sub hs] at a3
        exact mem_R.2 ⟨a, ((h7 a ha).resolve_left a3).1, rfl⟩
      · obtain ⟨a, ha, hat⟩ := mem_R.1 (hc.2 _ a3 _ subset_union_left)
        rw [← hat, D_sub hs] at a2
        rw [← hat, ← D_or] at a3
        have hlt : a ||| s < 1024 := Nat.or_lt_two_pow (n := 10) (hb a ha) hs
        rw [mem_R_iff hb hlt] at a3
        have a4 := ((h7 a ha).resolve_left a2).2.resolve_left (by rw [mkS_iff.2 a3]; exact Bool.noConfusion)
        refine mem_R.2 ⟨_, a4, ?_⟩
        rw [D_or, D_bit h4, hat, union_comm, ← insert_eq, insert_erase a1]
    · intro ht
      obtain ⟨a, ha, rfl⟩ := mem_R.1 ht
      have h8 := h6 a ha
      by_cases hav : a.testBit v = true
      · rw [if_pos hav] at h8
        simp only [Bool.and_eq_true, decide_eq_true_eq, mkS_iff] at h8
        refine Or.inr ⟨mem_D.2 ⟨h4, hav⟩, ?_, ?_⟩
        · rw [← D_xor hav, D_sub hs]; exact h8.1
        · rw [← D_xor hav, ← D_or]; exact mem_R.2 ⟨_, h8.2, rfl⟩
      · rw [if_neg hav] at h8
        simp only [Bool.and_eq_true, decide_eq_true_eq, mkS_iff] at h8
        exact Or.inl ⟨fun h => hav (mem_D.1 h).2, mem_R.2 ⟨a, h8.1, rfl⟩, by rw [D_sub hs]; exact h8.2⟩
  rw [← key]
  exact PLEquiv.subdivide _ _ _ hc hsR hne hv

def finalOK (k : ℕ) (L : List ℕ) : Bool :=
  decide (((R L).biUnion id).card = k + 1 ∧ R L = ((R L).biUnion id).powerset.erase ((R L).biUnion id))

def chain (k : ℕ) : List ℕ → List (Bool × ℕ × ℕ × List ℕ) → Bool
  | L, [] => finalOK k L
  | L, (true, s, v, M) :: r => stepOK L M s v && chain k M r
  | L, (false, s, v, M) :: r => stepOK M L s v && chain k M r

theorem chain_sound (k : ℕ) (r : List (Bool × ℕ × ℕ × List ℕ)) :
    ∀ L, chain k L r = true → IsPLSphere k (R L) := by
  induction r with
  | nil =>
    intro L h
    simp only [chain, finalOK, decide_eq_true_eq] at h
    rw [h.2]
    exact sphere_std h.1
  | cons a r ih =>
    obtain ⟨b, s, v, M⟩ := a
    intro L h
    cases b
    · simp only [chain, Bool.and_eq_true] at h
      exact (stepOK_sound h.1).symm.trans (ih M h.2)
    · simp only [chain, Bool.and_eq_true] at h
      exact (stepOK_sound h.1).trans (ih M h.2)

def FM : List ℕ := [199, 327, 391, 59, 283, 107, 331, 179, 403, 227, 61, 93, 173, 205, 309, 341, 421, 345, 233, 433, 62, 158, 302, 398, 118, 214, 358, 410, 362, 242, 220, 428, 372, 472, 488, 496]

def CP : Finset (Finset ℕ) := (range 9).powerset.filter (fun t => ∃ f ∈ FM, t ⊆ D f)

theorem fm1 : ∀ f ∈ FM, (D f).card = 5 ∧ D f ⊆ range 9 ∧ f < 1024 := by decide +kernel

theorem mem_CP {t : Finset ℕ} : t ∈ CP ↔ ∃ f ∈ FM, t ⊆ D f := by
  simp only [CP, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun ⟨f, h1, h2⟩ => ⟨h2.trans (fm1 f h1).2.1, f, h1, h2⟩⟩

theorem cp_complex : IsComplex CP := by
  constructor
  · exact mem_CP.2 ⟨_, List.mem_cons_self, empty_subset _⟩
  · intro s hs t ht
    obtain ⟨f, h2, h3⟩ := mem_CP.1 hs
    exact mem_CP.2 ⟨f, h2, ht.trans h3⟩

def Good (s : Finset ℕ) : Prop := IsPLSphere (5 - s.card) (link CP s)

/-- checks that `L` codes the link of the simplex `s` -/
def start (s : ℕ) (L : List ℕ) : Bool :=
  (facesOK L && decide (s < 1024)) &&
  ((L.all fun a => decide (a &&& s = 0) && FM.any fun f => decide ((a ||| s) &&& f = a ||| s)) &&
  (FM.all fun f => decide (s &&& f ≠ s) || (mkS L).testBit (f ^^^ s)))

theorem start_sound {s : ℕ} {L : List ℕ} (h : start s L = true) : link CP (D s) = R L := by
  simp only [start, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    mkS_iff, ne_eq] at h
  obtain ⟨⟨h1, hs⟩, h2, h3⟩ := h
  obtain ⟨hc, hb⟩ := facesOK_sound h1
  ext t
  rw [mem_link' cp_complex, mem_CP]
  constructor
  · rintro ⟨a1, f, hf, a2⟩
    have a3 : s &&& f = s := (D_sub hs).1 (subset_union_right.trans a2)
    have a4 := (h3 f hf).resolve_left (not_not.2 a3)
    refine hc.2 _ (mem_R.2 ⟨_, a4, rfl⟩) t fun i hi => ?_
    have b1 := mem_D.1 (a2 (mem_union_left _ hi))
    refine mem_D.2 ⟨b1.1, ?_⟩
    have b2 : s.testBit i = false := by
      by_contra h
      exact disjoint_left.1 a1 hi (mem_D.2 ⟨b1.1, by simpa using h⟩)
    rw [Nat.testBit_xor, b1.2, b2]; rfl
  · intro ht
    obtain ⟨a, ha, rfl⟩ := mem_R.1 ht
    obtain ⟨b1, f, hf, b2⟩ := h2 a ha
    refine ⟨?_, f, hf, ?_⟩
    · rw [disjoint_left]
      intro i h1 h2
      have : (a &&& s).testBit i = true := by rw [Nat.testBit_and, (mem_D.1 h1).2, (mem_D.1 h2).2]; rfl
      rw [b1, Nat.zero_testBit] at this
      exact Bool.noConfusion this
    · rw [← D_or, D_sub (Nat.or_lt_two_pow (n := 10) (hb a ha) hs)]
      exact b2

theorem good_of_mask {s : Finset ℕ} {m k : ℕ} {L : List ℕ} {r : List (Bool × ℕ × ℕ × List ℕ)}
    (h1 : D m = s) (h2 : 5 - s.card = k) (h3 : start m L = true) (h4 : chain k L r = true) : Good s := by
  unfold Good
  rw [h2, ← h1, start_sound h3]
  exact chain_sound k r L h4

def g0 : List ℕ := [3, 5, 4, 6, 8, 7, 0, 2, 1]

def g1 : List ℕ := [6, 8, 7, 1, 0, 2, 5, 4, 3]

def rL0 : List ℕ := [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 160, 162, 164, 168, 172, 176, 178, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 264, 266, 272, 274, 276, 280, 282, 288, 292, 304, 308, 320, 322, 324, 326, 328, 330, 336, 340, 344, 384, 386, 388, 390, 400, 402, 416, 420, 432]

def rC0 : List (Bool × ℕ × ℕ × List ℕ) := [(true, 288, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 160, 162, 164, 168, 172, 176, 178, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 264, 266, 272, 274, 276, 280, 282, 320, 322, 324, 326, 328, 330, 336, 340, 344, 384, 386, 388, 390, 400, 402, 512, 516, 528, 532, 544, 548, 560, 564, 640, 644, 656, 672, 676, 688, 768, 772, 784, 788, 896, 900, 912]),
  (false, 148, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 148, 160, 162, 164, 168, 172, 176, 178, 180, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 264, 266, 272, 274, 276, 280, 282, 320, 322, 324, 326, 328, 330, 336, 340, 344, 384, 386, 388, 390, 400, 402, 404]),
  (true, 384, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 148, 160, 162, 164, 168, 172, 176, 178, 180, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 264, 266, 272, 274, 276, 280, 282, 320, 322, 324, 326, 328, 330, 336, 340, 344, 512, 514, 516, 518, 528, 530, 532, 640, 642, 644, 646, 656, 658, 660, 768, 770, 772, 774, 784, 786, 788]),
  (false, 22, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 148, 150, 160, 162, 164, 168, 172, 176, 178, 180, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 264, 266, 272, 274, 276, 278, 280, 282, 320, 322, 324, 326, 328, 330, 336, 340, 344]),
  (true, 36, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 40, 42, 48, 50, 56, 58, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 148, 150, 160, 162, 168, 176, 178, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 264, 266, 272, 274, 276, 278, 280, 282, 320, 322, 324, 326, 328, 330, 336, 340, 344, 512, 516, 520, 524, 528, 532, 536, 540, 544, 552, 560, 568, 640, 644, 648, 652, 656, 660, 672, 680, 688]),
  (false, 152, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 40, 42, 48, 50, 56, 58, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 148, 150, 152, 156, 160, 162, 168, 176, 178, 184, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 264, 266, 272, 274, 276, 278, 280, 282, 320, 322, 324, 326, 328, 330, 336, 340, 344]),
  (true, 264, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 40, 42, 48, 50, 56, 58, 64, 66, 68, 70, 72, 74, 76, 80, 84, 88, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 148, 150, 152, 156, 160, 162, 168, 176, 178, 184, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 272, 274, 276, 278, 320, 322, 324, 326, 336, 340, 512, 514, 520, 522, 528, 530, 536, 538, 576, 578, 584, 586, 592, 600, 768, 770, 784, 786, 832, 834, 848]),
  (false, 82, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 40, 42, 48, 50, 56, 58, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 148, 150, 152, 156, 160, 162, 168, 176, 178, 184, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 272, 274, 276, 278, 320, 322, 324, 326, 336, 338, 340]),
  (true, 48, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 40, 42, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 140, 144, 146, 148, 150, 152, 156, 160, 162, 168, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 272, 274, 276, 278, 320, 322, 324, 326, 336, 338, 340, 512, 514, 520, 522, 528, 530, 536, 538, 544, 546, 552, 554, 640, 642, 648, 656, 658, 664, 672, 674, 680]),
  (false, 138, 9, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 40, 42, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 88, 90, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 138, 140, 144, 146, 148, 150, 152, 154, 156, 160, 162, 168, 170, 192, 194, 196, 198, 200, 204, 224, 226, 232, 256, 258, 260, 262, 272, 274, 276, 278, 320, 322, 324, 326, 336, 338, 340]),
  (false, 86, 8, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 32, 34, 40, 42, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 96, 98, 104, 106, 128, 130, 132, 134, 136, 138, 140, 144, 146, 148, 150, 152, 154, 156, 160, 162, 168, 170, 192, 194, 196, 198, 200, 204, 224, 226, 232]),
  (false, 202, 5, [0, 2, 4, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 64, 66, 68, 70, 72, 74, 76, 80, 82, 84, 86, 88, 90, 92, 128, 130, 132, 134, 136, 138, 140, 144, 146, 148, 150, 152, 154, 156, 192, 194, 196, 198, 200, 202, 204]),
  (true, 12, 9, [0, 2, 4, 6, 8, 10, 16, 18, 20, 22, 24, 26, 64, 66, 68, 70, 72, 74, 80, 82, 84, 86, 88, 90, 128, 130, 132, 134, 136, 138, 144, 146, 148, 150, 152, 154, 192, 194, 196, 198, 200, 202, 512, 516, 520, 528, 532, 536, 576, 580, 584, 592, 596, 600, 640, 644, 648, 656, 660, 664, 704, 708, 712]),
  (false, 208, 9, [0, 2, 4, 6, 8, 10, 16, 18, 20, 22, 24, 26, 64, 66, 68, 70, 72, 74, 80, 82, 84, 86, 88, 90, 128, 130, 132, 134, 136, 138, 144, 146, 148, 150, 152, 154, 192, 194, 196, 198, 200, 202, 208, 212, 216]),
  (false, 210, 3, [0, 2, 4, 6, 16, 18, 20, 22, 64, 66, 68, 70, 80, 82, 84, 86, 128, 130, 132, 134, 144, 146, 148, 150, 192, 194, 196, 198, 208, 210, 212])]

theorem rk0 : start 1 rL0 = true ∧ chain 4 rL0 rC0 = true := by decide +kernel

def rL1 : List ℕ := [0, 2, 4, 16, 18, 20, 32, 34, 36, 48, 50, 52, 64, 66, 68, 80, 84, 96, 98, 128, 132, 160, 164, 192, 196, 224, 256, 258, 272, 274, 320, 322, 336]

def rC1 : List (Bool × ℕ × ℕ × List ℕ) := [(false, 82, 8, [0, 2, 4, 16, 18, 20, 32, 34, 36, 48, 50, 52, 64, 66, 68, 80, 82, 84, 96, 98, 128, 132, 160, 164, 192, 196, 224]),
  (false, 100, 7, [0, 2, 4, 16, 18, 20, 32, 34, 36, 48, 50, 52, 64, 66, 68, 80, 82, 84, 96, 98, 100]),
  (false, 112, 2, [0, 2, 16, 18, 32, 34, 48, 50, 64, 66, 80, 82, 96, 98, 112])]

theorem rk1 : start 9 rL1 = true ∧ chain 3 rL1 rC1 = true := by decide +kernel

def rL2 : List ℕ := [0, 4, 8, 16, 24, 32, 40, 48, 56, 64, 68, 72, 96, 104, 128, 132, 144, 160, 176, 192, 196, 224, 256, 260, 264, 272, 280, 320, 324, 328, 384, 388, 400]

def rC2 : List (Bool × ℕ × ℕ × List ℕ) := [(false, 448, 2, [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 96, 104, 128, 144, 160, 176, 192, 224, 256, 264, 272, 280, 320, 328, 384, 400, 448]),
  (true, 24, 9, [0, 8, 16, 32, 40, 48, 64, 72, 96, 104, 128, 144, 160, 176, 192, 224, 256, 264, 272, 320, 328, 384, 400, 448, 512, 520, 528, 544, 552, 560, 768, 776, 784]),
  (false, 288, 9, [0, 8, 16, 32, 40, 48, 64, 72, 96, 104, 128, 144, 160, 176, 192, 224, 256, 264, 272, 288, 296, 304, 320, 328, 384, 400, 448]),
  (false, 352, 3, [0, 16, 32, 48, 64, 96, 128, 144, 160, 176, 192, 224, 256, 272, 288, 304, 320, 352, 384, 400, 448]),
  (false, 416, 4, [0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448])]

theorem rk2 : start 3 rL2 = true ∧ chain 3 rL2 rC2 = true := by decide +kernel

def rL3 : List ℕ := [0, 64, 128, 192, 256, 320, 384]

def rC3 : List (Bool × ℕ × ℕ × List ℕ) := []

theorem rk3 : start 7 rL3 = true ∧ chain 2 rL3 rC3 = true := by decide +kernel

def rL4 : List ℕ := [0, 4, 32, 36, 64, 68, 96]

def rC4 : List (Bool × ℕ × ℕ × List ℕ) := []

theorem rk4 : start 137 rL4 = true ∧ chain 2 rL4 rC4 = true := by decide +kernel

def rL5 : List ℕ := [0, 16, 32, 48, 64, 96, 256, 272, 320]

def rC5 : List (Bool × ℕ × ℕ × List ℕ) := [(false, 80, 5, [0, 16, 64, 80, 256, 272, 320])]

theorem rk5 : start 11 rL5 = true ∧ chain 2 rL5 rC5 = true := by decide +kernel

def rL6 : List ℕ := [0, 4, 8, 32, 40, 128, 132, 160, 256, 260, 264]

def rC6 : List (Bool × ℕ × ℕ × List ℕ) := [(false, 288, 3, [0, 4, 32, 128, 132, 160, 256, 260, 288]),
  (false, 384, 5, [0, 4, 128, 132, 256, 260, 384])]

theorem rk6 : start 67 rL6 = true ∧ chain 2 rL6 rC6 = true := by decide +kernel

def rL7 : List ℕ := [0, 2, 4, 16, 20, 32, 34, 128, 132, 160, 256, 258, 272]

def rC7 : List (Bool × ℕ × ℕ × List ℕ) := [(false, 36, 7, [0, 2, 4, 16, 20, 32, 34, 36, 256, 258, 272]),
  (false, 6, 5, [0, 2, 4, 6, 16, 20, 256, 258, 272]),
  (false, 18, 8, [0, 2, 4, 6, 16, 18, 20])]

theorem rk7 : start 73 rL7 = true ∧ chain 2 rL7 rC7 = true := by decide +kernel

def words : List (Finset ℕ × List Bool) := [({0}, []),
  ({1}, [false, false, true, true]),
  ({2}, [false, true]),
  ({3}, [false, false]),
  ({4}, [true]),
  ({5}, [false, true, true]),
  ({6}, [false]),
  ({7}, [true, true]),
  ({8}, [true, false, false]),
  ({0, 1}, []),
  ({0, 2}, [false, true]),
  ({0, 3}, []),
  ({0, 4}, [true, false]),
  ({0, 5}, [true, false, true, false]),
  ({0, 6}, [false]),
  ({0, 7}, [false, true, true, true]),
  ({0, 8}, [true, false, false]),
  ({1, 2}, [true, true, true]),
  ({1, 3}, [false, false, false, true, true, true]),
  ({1, 4}, [false, false, true, true]),
  ({1, 5}, [false, true, false, true]),
  ({1, 6}, [true, false, true, true]),
  ({1, 7}, [true, true]),
  ({1, 8}, [false, false, true, false, true]),
  ({2, 3}, [true, true, true]),
  ({2, 4}, [false, true]),
  ({2, 5}, [false, true, true, false]),
  ({2, 6}, [false, true, false]),
  ({2, 7}, [false, false, true]),
  ({2, 8}, [false, false, false, true, true]),
  ({3, 4}, [true]),
  ({3, 5}, [false, false, false, true]),
  ({3, 6}, [false, false]),
  ({3, 7}, [false, false, true, false]),
  ({3, 8}, [false, true, false, true, true]),
  ({4, 5}, [false, true, true]),
  ({4, 6}, [false, true, false, false]),
  ({4, 7}, [true, true, false]),
  ({4, 8}, [true]),
  ({5, 6}, [false, false, true, true, true]),
  ({5, 7}, [true, false, true]),
  ({5, 8}, [false, true, true]),
  ({6, 7}, [false, false, true]),
  ({6, 8}, [false]),
  ({7, 8}, [true, true]),
  ({0, 1, 2}, []),
  ({0, 1, 3}, []),
  ({0, 1, 4}, [true, false]),
  ({0, 1, 5}, [true, false, true, false]),
  ({0, 1, 6}, []),
  ({0, 1, 7}, [true, false, true, false]),
  ({0, 1, 8}, [true, false]),
  ({0, 2, 3}, [false, false, false]),
  ({0, 2, 4}, [false, true]),
  ({0, 2, 5}, [false, true, true, false]),
  ({0, 2, 6}, [false, true]),
  ({0, 2, 7}, [false, false, false, true, false]),
  ({0, 2, 8}, [false, true, true, false]),
  ({0, 3, 4}, [true]),
  ({0, 3, 5}, [false, false, false, true]),
  ({0, 3, 6}, []),
  ({0, 3, 7}, []),
  ({0, 3, 8}, [false, false, false]),
  ({0, 4, 5}, [true, false, true]),
  ({0, 4, 6}, [true, false]),
  ({0, 4, 7}, [true, true, false]),
  ({0, 4, 8}, [true]),
  ({0, 5, 6}, [false]),
  ({0, 5, 7}, [true, false, true]),
  ({0, 5, 8}, [true, false, true, false]),
  ({0, 6, 7}, [false, false, false, false]),
  ({0, 6, 8}, [false]),
  ({0, 7, 8}, [true, false, false]),
  ({1, 2, 3}, [true, true, true]),
  ({1, 2, 4}, [false, false, true, true]),
  ({1, 2, 5}, [false, true, false, true]),
  ({1, 2, 6}, [false, true, false, true]),
  ({1, 2, 7}, [true, true, true]),
  ({1, 2, 8}, [true, true, true, true, false]),
  ({1, 3, 4}, [true, true, false]),
  ({1, 3, 5}, [false, true, false, true, true]),
  ({1, 3, 6}, [false, false]),
  ({1, 3, 7}, [false, false, true, true, false]),
  ({1, 3, 8}, [false, false, true, false, true]),
  ({1, 4, 5}, [false, false, true, true, true]),
  ({1, 4, 6}, [false, true, false, true, false]),
  ({1, 4, 7}, [true, true]),
  ({1, 4, 8}, [false, false, true, true]),
  ({1, 5, 6}, [false, true, false, true]),
  ({1, 5, 7}, [true, true]),
  ({1, 5, 8}, [false, true, true]),
  ({1, 6, 7}, [true, false, true, true]),
  ({1, 6, 8}, [false, true, false, true, false]),
  ({1, 7, 8}, [true, true]),
  ({2, 3, 4}, [false, false, true, false]),
  ({2, 3, 5}, [true, true, true, true]),
  ({2, 3, 6}, [false, true, false]),
  ({2, 3, 7}, [false, false, true]),
  ({2, 3, 8}, [false, false, true, false, true, false]),
  ({2, 4, 5}, [false, true, true]),
  ({2, 4, 6}, [false, true]),
  ({2, 4, 7}, [false, true]),
  ({2, 4, 8}, [true]),
  ({2, 5, 6}, [false, true, true, false]),
  ({2, 5, 7}, [false, false, true]),
  ({2, 5, 8}, [false, true, true]),
  ({2, 6, 7}, [false, false, true]),
  ({2, 6, 8}, [false, true, false]),
  ({2, 7, 8}, [true, true, true, false]),
  ({3, 4, 5}, [true]),
  ({3, 4, 6}, [false, false]),
  ({3, 4, 7}, [true, true, false]),
  ({3, 4, 8}, [true]),
  ({3, 5, 6}, [false, false, false, false, false]),
  ({3, 5, 7}, [false, false, false, true]),
  ({3, 5, 8}, [true, true, true, true]),
  ({3, 6, 7}, [false, false, true]),
  ({3, 6, 8}, [false]),
  ({3, 7, 8}, [true, true, true, false]),
  ({4, 5, 6}, [false, true, false, false]),
  ({4, 5, 7}, [true, false, true]),
  ({4, 5, 8}, [false, true, true]),
  ({4, 6, 7}, [true, true, false, true]),
  ({4, 6, 8}, [false, true, false]),
  ({4, 7, 8}, [true, true]),
  ({5, 6, 7}, [true, false, true, true]),
  ({5, 6, 8}, [false, true, false, true, false]),
  ({5, 7, 8}, [false, true, true, true]),
  ({6, 7, 8}, [false])]

def reps : List (Finset ℕ) := [{0}, {0, 3}, {0, 1}, {0, 1, 2}, {0, 3, 7}, {0, 1, 3}, {0, 1, 6}, {0, 3, 6}]

theorem reps_good : ∀ s ∈ reps, Good s := by
  intro s hs
  simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_of_mask (m := 1) (by decide +kernel) (by decide) rk0.1 rk0.2
  · exact good_of_mask (m := 9) (by decide +kernel) (by decide) rk1.1 rk1.2
  · exact good_of_mask (m := 3) (by decide +kernel) (by decide) rk2.1 rk2.2
  · exact good_of_mask (m := 7) (by decide +kernel) (by decide) rk3.1 rk3.2
  · exact good_of_mask (m := 137) (by decide +kernel) (by decide) rk4.1 rk4.2
  · exact good_of_mask (m := 11) (by decide +kernel) (by decide) rk5.1 rk5.2
  · exact good_of_mask (m := 67) (by decide +kernel) (by decide) rk6.1 rk6.2
  · exact good_of_mask (m := 73) (by decide +kernel) (by decide) rk7.1 rk7.2


def tb (l : List ℕ) (x : ℕ) : ℕ := if x < 9 then l.getD x 0 else x

theorem tb_inj {l : List ℕ} (h : ∀ x ∈ range 9, tb l x < 9 ∧ ∀ y ∈ range 9, tb l x = tb l y → x = y) :
    Function.Injective (tb l) := by
  intro x y hxy
  by_cases hx : x < 9 <;> by_cases hy : y < 9
  · exact (h x (mem_range.2 hx)).2 y (mem_range.2 hy) hxy
  · have := (h x (mem_range.2 hx)).1
    rw [hxy] at this; simp only [tb, hy, if_false] at this
  · have := (h y (mem_range.2 hy)).1
    rw [← hxy] at this; simp only [tb, hx, if_false] at this
  · simpa [tb, hx, hy] using hxy

theorem good_act {l : List ℕ} (hi : Function.Injective (tb l))
    (h : ∀ f ∈ FM, ∃ f' ∈ FM, (D f).image (tb l) = D f') {s : Finset ℕ} (hg : Good (s.image (tb l))) :
    Good s := by
  have h1 : CP.image (image (tb l)) = CP := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ (image_injective hi)])
    intro t ht
    obtain ⟨t2, ht2, rfl⟩ := mem_image.1 ht
    obtain ⟨f, hf, htf⟩ := mem_CP.1 ht2
    obtain ⟨f', hf', he⟩ := h f hf
    exact mem_CP.2 ⟨f', hf', he ▸ image_subset_image htf⟩
  have hmem : ∀ t : Finset ℕ, t.image (tb l) ∈ CP ↔ t ∈ CP := by
    intro t
    conv_lhs => rw [← h1]
    rw [mem_image]
    exact ⟨fun ⟨a, h1, h2⟩ => image_injective hi h2 ▸ h1, fun h => ⟨t, h, rfl⟩⟩
  have hl : link CP (s.image (tb l)) = (link CP s).image (image (tb l)) := by
    ext t
    rw [mem_link' cp_complex, mem_image]
    constructor
    · rintro ⟨a1, a2⟩
      have a3 := cp_complex.2 _ a2 t subset_union_left
      rw [← h1] at a3
      obtain ⟨t', _, rfl⟩ := mem_image.1 a3
      rw [← image_union, hmem] at a2
      exact ⟨t', (mem_link' cp_complex).2 ⟨(disjoint_image hi).1 a1, a2⟩, rfl⟩
    · rintro ⟨t', h, rfl⟩
      rw [mem_link' cp_complex] at h
      rw [← image_union, hmem]
      exact ⟨(disjoint_image hi).2 h.1, h.2⟩
  unfold Good at hg ⊢
  rw [card_image_of_injective _ hi, hl] at hg
  exact (PLEquiv.rename _ _ hi).trans hg

theorem i0 : Function.Injective (tb g0) := tb_inj (by decide +kernel)
theorem i1 : Function.Injective (tb g1) := tb_inj (by decide +kernel)
theorem a0 : ∀ f ∈ FM, ∃ f' ∈ FM, (D f).image (tb g0) = D f' := by decide +kernel
theorem a1 : ∀ f ∈ FM, ∃ f' ∈ FM, (D f).image (tb g1) = D f' := by decide +kernel

def act : List Bool → Finset ℕ → Finset ℕ
  | [], s => s
  | b :: r, s => act r (s.image (tb (if b then g1 else g0)))

theorem good_word (w : List Bool) : ∀ s, Good (act w s) → Good s := by
  induction w with
  | nil => exact fun _ h => h
  | cons b r ih =>
    intro s h
    have := ih _ h
    cases b
    · exact good_act i0 a0 this
    · exact good_act i1 a1 this

theorem words_ok : ∀ p ∈ words, act p.2 p.1 ∈ reps := by decide +kernel
theorem words_all : ∀ j ∈ ({1, 2, 3} : Finset ℕ), ∀ s ∈ powersetCard j (range 9), ∃ p ∈ words, p.1 = s := by
  decide +kernel

/-- the two vertices of the link of a simplex with four vertices -/
def mates (s : Finset ℕ) : Finset ℕ := (range 9).filter (fun v => v ∉ s ∧ ∃ f ∈ FM, insert v s ⊆ D f)

theorem mates_two : ∀ s ∈ powersetCard 4 (range 9), (∃ f ∈ FM, s ⊆ D f) → (mates s).card = 2 := by
  decide +kernel

theorem cp_card {s : Finset ℕ} (hs : s ∈ CP) : s.card ≤ 5 := by
  obtain ⟨f, hf, hsf⟩ := mem_CP.1 hs
  rw [← (fm1 f hf).1]; exact card_le_card hsf

theorem cp_sphere {s : Finset ℕ} (hs : s ∈ CP) (hne : s.Nonempty) :
    s.card ≤ 5 ∧ IsPLSphere (5 - s.card) (link CP s) := by
  have hr : s ⊆ range 9 := mem_powerset.1 (mem_filter.1 hs).1
  have hc := cp_card hs
  refine ⟨hc, ?_⟩
  have hpos := card_pos.2 hne
  by_cases h3 : s.card ≤ 3
  · obtain ⟨p, hp, rfl⟩ := words_all s.card (by simp only [mem_insert, mem_singleton]; omega) s
      (mem_powersetCard.2 ⟨hr, rfl⟩)
    exact good_word p.2 _ (reps_good _ (words_ok p hp))
  by_cases h4 : s.card = 4
  · have h5 := mates_two s (mem_powersetCard.2 ⟨hr, h4⟩) (mem_CP.1 hs)
    have h6 : link CP s = (mates s).powerset.erase (mates s) := by
      ext t
      rw [mem_link' cp_complex, mem_erase, mem_powerset]
      have hv : ∀ v, v ∈ mates s ↔ v ∉ s ∧ insert v s ∈ CP := by
        intro v
        rw [mates, mem_filter, mem_CP]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        obtain ⟨f, hf, h7⟩ := h.2
        exact (fm1 f hf).2.1 (h7 (mem_insert_self _ _))
      constructor
      · rintro ⟨b1, b2⟩
        have b3 := cp_card b2
        rw [card_union_of_disjoint b1] at b3
        refine ⟨?_, ?_⟩
        · rintro rfl; omega
        · intro v hvt
          refine (hv v).2 ⟨disjoint_left.1 b1 hvt, cp_complex.2 _ b2 _ ?_⟩
          exact insert_subset (mem_union_left _ hvt) subset_union_right
      · rintro ⟨b1, b2⟩
        have b3 : t.card < 2 := by rw [← h5]; exact card_lt_card (lt_of_le_of_ne b2 b1)
        rcases t.eq_empty_or_nonempty with rfl | hne'
        · exact ⟨disjoint_empty_left _, by simpa using hs⟩
        · obtain ⟨v, rfl⟩ := card_eq_one.1 (by have := card_pos.2 hne'; omega : t.card = 1)
          obtain ⟨b4, b5⟩ := (hv v).1 (singleton_subset_iff.1 b2)
          exact ⟨disjoint_singleton_left.2 b4, by rwa [← insert_eq]⟩
    rw [h6, h4]
    exact sphere_std h5
  · have h5 : s.card = 5 := by omega
    have h6 : link CP s = ({0} : Finset ℕ).powerset.erase {0} := by
      rw [show ({0} : Finset ℕ).powerset.erase {0} = ({∅} : Finset (Finset ℕ)) by decide]
      ext t
      rw [mem_link' cp_complex, mem_singleton]
      constructor
      · rintro ⟨b1, b2⟩
        have b3 := cp_card b2
        rw [card_union_of_disjoint b1] at b3
        exact card_eq_zero.1 (by omega)
      · rintro rfl
        exact ⟨disjoint_empty_left _, by simpa using hs⟩
    rw [h6, h5]
    exact sphere_std (by simp)

theorem cp_edge : ∀ u ∈ range 9, ∀ v ∈ range 9, ∃ f ∈ FM, {u, v} ⊆ D f := by decide +kernel

theorem cp_closed : IsClosedConnectedManifold 4 CP := by
  refine ⟨⟨cp_complex, fun s hs hne => ⟨(cp_sphere hs hne).1, Or.inl (cp_sphere hs hne).2⟩⟩, ?_, ?_, ?_⟩
  · ext s
    rw [mem_boundary, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact not_ball_of_sphere (cp_sphere h1 (nonempty_iff_ne_empty.2 h3)).2 (h2.resolve_left h3)
    · rintro rfl
      exact ⟨cp_complex.1, Or.inl rfl⟩
  · exact ⟨0, mem_CP.2 (by simpa using cp_edge 0 (by simp) 0 (by simp))⟩
  · intro u v hu hv
    have h1 : u ∈ range 9 := by simpa using (mem_powerset.1 (mem_filter.1 hu).1)
    have h2 : v ∈ range 9 := by simpa using (mem_powerset.1 (mem_filter.1 hv).1)
    exact Relation.ReflTransGen.single (mem_CP.2 (cp_edge u h1 v h2))

theorem cp_euler : 2 < euler CP := by
  have h : euler CP = ∑ t ∈ (range 9).powerset, if t ≠ ∅ ∧ ∃ f ∈ FM, t ⊆ D f then (-1) ^ (t.card + 1) else 0 := by
    unfold euler CP
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_erase, mem_filter]
    tauto
  rw [h]
  decide +kernel

end OMA.P_mo_509998_c2

open OMA.P_mo_509998_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_509998_c2.main := by
  refine ⟨fun n M hn hM hW => ⟨fun W h => part1 hn hM h, ?_⟩, fun n M _ hW hX => part2 hW hX,
    fun M _ hW => part2 hW ⟨CP, cp_closed, cp_euler⟩⟩
  obtain ⟨W, hW⟩ := hW
  refine ⟨W, hW, fun W' h' => ?_⟩
  have h1 := part1 hn hM hW
  have h2 := part1 hn hM h'
  omega
