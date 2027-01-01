import OMAStatements.S_mo_236372_c2

open Subgroup OMA.S_mo_236372_c2
open scoped commutatorElement

private theorem nilDerived {G : Type} [Group G] (hs : Supersolvable G) :
    Group.IsNilpotent (commutator G) := by
  obtain ⟨H, hn, h0, _, ⟨n, ht⟩, hc⟩ := hs
  let D := commutator G
  refine (Subgroup.nilpotent_iff_finite_ascending_central_series _).mpr
    ⟨n, fun i => (H i).comap D.subtype, ⟨?_, ?_⟩, ?_⟩
  · simp [h0]
  · intro x i hx y
    let := hn i
    let := hn (i + 1)
    let q := QuotientGroup.mk' (H i)
    let C := (H (i + 1)).map q
    let : C.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
    let : IsCyclic C := hc i
    let f : G →* MulAut C := MulAut.conjNormal.comp q
    have hy : f y = 1 := by
      apply (IsCyclic.mulAutMulEquiv C).injective
      rw [map_one]
      exact Abelianization.commutator_subset_ker
        ((IsCyclic.mulAutMulEquiv C).toMonoidHom.comp f) y.property
    let z : C := ⟨q x, x, hx, rfl⟩
    have he : q y * q x * (q y)⁻¹ = q x := by
      change ((f y z : C) : G ⧸ H i) = ↑z
      rw [hy]
      rfl
    have he' : q y * q x = q x * q y := mul_inv_eq_iff_eq_mul.mp he
    change D.subtype ⁅x,y⁆ ∈ H i
    rw [← QuotientGroup.ker_mk' (H i), MonoidHom.mem_ker]
    change q (D.subtype ⁅x,y⁆) = 1
    simp only [commutatorElement_def, map_mul, map_inv, coe_subtype, ← he']
    group
  · simp [ht]

private theorem bounds {G : Type} [Group G] (a b : G) (k : ℕ)
    (hk : 2 < 2 ^ k) (ha : orderOf a = 2) (hb : orderOf b = 2 ^ k)
    (hg : closure ({a,b} : Set G) = ⊤) :
    Nat.card (Abelianization G) ∣ 2 ^ (k + 1) ∧
    ∀ x : Abelianization G, x ^ (2 ^ k) = 1 := by
  let π : G →* Abelianization G := Abelianization.of
  let f : (zpowers a × zpowers b) →* Abelianization G :=
    { toFun := fun z => π z.1 * π z.2
      map_one' := by simp
      map_mul' := by intros; simp [mul_mul_mul_comm] }
  have hr : closure ({a,b} : Set G) ≤ f.range.comap π := by
    rw [closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · exact ⟨(⟨a, mem_zpowers a⟩, 1), by simp [f]⟩
    · exact ⟨(1, ⟨b, mem_zpowers b⟩), by simp [f]⟩
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective (commutator G)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := hπ x
    exact hr (show g ∈ closure ({a,b} : Set G) by rw [hg]; trivial)
  constructor
  · have h := card_dvd_of_surjective f hf
    rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, ha, hb, mul_comm] at h
    rwa [pow_succ]
  · intro x
    obtain ⟨g, rfl⟩ := hπ x
    have hmem : g ∈ closure ({a,b} : Set G) := by rw [hg]; trivial
    induction hmem using Subgroup.closure_induction with
    | mem z hz =>
      rw [← map_pow, show z ^ (2 ^ k) = 1 from ?_, map_one]
      apply orderOf_dvd_iff_pow_eq_one.mp
      rcases hz with rfl | hz
      · rw [ha]
        exact dvd_pow_self _ (by intro h; simp [h] at hk)
      · obtain rfl : z = b := hz
        exact hb.dvd
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, mul_pow, hx, hy, one_mul]
    | inv x _ hx => rw [map_inv, inv_pow, hx, inv_one]

theorem OMA.solution : type_of% @OMA.S_mo_236372_c2.main := by
  intro G _ _ a b k hs hk ha hb hg
  have hD := nilDerived hs
  obtain ⟨hcard, hexp⟩ := bounds a b k hk ha hb hg
  refine ⟨hD, hcard, hexp, ?_⟩
  intro p hp hne
  have hle (P : Sylow p G) : (P : Subgroup G) ≤ commutator G := by
    intro x hx
    obtain ⟨n, hn⟩ := P.isPGroup' (⟨x, hx⟩ : P)
    have hx' : x ^ p ^ n = 1 := congrArg (P : Subgroup G).subtype hn
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← orderOf_eq_one_iff]
    have hc := (Nat.coprime_primes hp.out Nat.prime_two).mpr hne
    exact Nat.eq_one_of_dvd_coprimes ((hc.pow_left n).pow_right k)
      (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx', map_one]))
      (orderOf_dvd_of_pow_eq_one (hexp _))
  intro P
  refine ⟨hle P, ?_⟩
  let := Sylow.unique_of_normal (P.subtype (hle P)) inferInstance
  have : Subsingleton (Sylow p G) :=
    ⟨fun Q R => Sylow.subtype_injective
      (Subsingleton.elim (Q.subtype (hle Q)) (R.subtype (hle R)))⟩
  exact Sylow.normal_of_subsingleton P
