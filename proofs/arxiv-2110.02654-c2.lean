import OMAStatements.S_arxiv_2110_02654_c2
import Mathlib

namespace GW2110

open OMA.S_arxiv_2110_02654_c2

theorem codegree_dvd {G : Type} [Group G] [Finite G] {q : ℕ} (h : q ∈ codegrees G) :
    q ∣ Nat.card G := by
  obtain ⟨d, _, ρ, _, he⟩ := h
  exact (Dvd.intro d he).trans (Subgroup.index_dvd_card _)

theorem codegree_finite {G : Type} [Group G] [Finite G] (p : ℕ) :
    {q ∈ codegrees G | p ∣ q}.Finite :=
  (Nat.card G).divisors.finite_toSet.subset fun q hq =>
    Nat.mem_divisors.2 ⟨codegree_dvd hq.1, Nat.card_pos.ne'⟩

/-- the one-dimensional representation attached to a linear character -/
noncomputable def lin {G : Type} [Group G] (χ : G →* ℂˣ) : Representation ℂ G (Fin 1 → ℂ) where
  toFun g := (χ g : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]; try ring

theorem lin_irred {G : Type} [Group G] (χ : G →* ℂˣ) : Representation.IsIrreducible (lin χ) := by
  have hbt : ∀ S : Subrepresentation (lin χ), S.toSubmodule = ⊥ ∨ S.toSubmodule = ⊤ := by
    have : IsSimpleModule ℂ (Fin 1 → ℂ) := by
      rw [isSimpleModule_iff_finrank_eq_one]; simp
    intro S
    exact eq_bot_or_eq_top S.toSubmodule
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · have h1 : (fun _ => 1 : Fin 1 → ℂ) ∈ (⊤ : Subrepresentation (lin χ)) := trivial
    rw [← h] at h1
    have h2 : (fun _ => 1 : Fin 1 → ℂ) = 0 := h1
    simpa using congrFun h2 0
  · rcases hbt S with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

theorem lin_ker {G : Type} [Group G] (χ : G →* ℂˣ) : MonoidHom.ker (lin χ) = χ.ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    have := congrFun (LinearMap.congr_fun h (fun _ => 1)) 0
    apply Units.ext
    simpa [lin] using this
  · intro h
    ext; simp [lin, h]

theorem mem_codegrees {G : Type} [Group G] (χ : G →* ℂˣ) : χ.ker.index ∈ codegrees G :=
  ⟨1, one_pos, lin χ, lin_irred χ, by rw [mul_one, lin_ker]⟩

/-- a character of order `n` has codegree `n` -/
theorem index_ker {G : Type} [Group G] [Finite G] (χ : G →* ℂˣ) : χ.ker.index = orderOf χ := by
  rw [Subgroup.index_ker]
  have hf : Finite χ.range := Set.finite_range χ |>.to_subtype
  have hc : IsCyclic χ.range := inferInstance
  rw [← IsCyclic.exponent_eq_card]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun ⟨_, g, rfl⟩ => ?_
    apply Subtype.ext
    exact DFunLike.congr_fun (pow_orderOf_eq_one χ) g
  · refine orderOf_dvd_of_pow_eq_one ?_
    ext g
    have := Monoid.pow_exponent_eq_one (⟨χ g, g, rfl⟩ : χ.range)
    have := congrArg Subtype.val this
    simpa using congrArg Units.val this

/-- every squarefree product of primes dividing `|G/G'|` is a codegree -/
theorem prod_mem {G : Type} [Group G] [Finite G] (S : Finset ℕ)
    (hS : S ⊆ (Nat.card (Abelianization G)).primeFactors) : ∏ p ∈ S, p ∈ codegrees G := by
  have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
  have hdvd : ∏ p ∈ S, p ∣ Monoid.exponent (Abelianization G) := by
    refine Finset.prod_primes_dvd _ (fun p hp => (hpr p hp).prime) fun p hp => ?_
    have : Fact p.Prime := ⟨hpr p hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p (Nat.dvd_of_mem_primeFactors (hS hp))
    exact hy ▸ Monoid.order_dvd_exponent y
  have hexp : Monoid.ExponentExists (Abelianization G) := Monoid.ExponentExists.of_finite
  obtain ⟨x, hx⟩ := Monoid.exists_orderOf_eq_exponent hexp
  have : NeZero (Monoid.exponent (Abelianization G)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Abelianization G)) := inferInstance
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Abelianization G) ℂ
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := fun h => NeZero.ne (Monoid.exponent (Abelianization G)) (by rw [hm, h, mul_zero])
  set χ0 : Abelianization G →* ℂˣ := (e.symm x) ^ m with hχ0
  have ho : orderOf χ0 = ∏ p ∈ S, p := by
    have h1 : orderOf (e.symm x) = (∏ p ∈ S, p) * m := by
      rw [MulEquiv.orderOf_eq, hx, hm]
    rw [hχ0, orderOf_pow_of_dvd hm0 (by rw [h1]; exact Dvd.intro_left _ rfl), h1,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
  have h2 : orderOf (χ0.comp Abelianization.of) = ∏ p ∈ S, p := by
    rw [← ho]
    refine orderOf_eq_orderOf_iff.2 fun n => ?_
    constructor
    · intro h
      refine MonoidHom.ext fun g => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (s := commutator G) g
      exact DFunLike.congr_fun h g
    · intro h
      ext g
      have := DFunLike.congr_fun h (Abelianization.of g)
      simpa using congrArg Units.val this
  rw [← h2, ← index_ker]
  exact mem_codegrees _

theorem part1 (G : Type) [Group G] [Finite G] (k : ℕ) (hk : 0 < k) (h : AtMostDivisible G k) :
    2 ^ ((Nat.card (Abelianization G)).primeFactors.card - 1) ≤ k := by
  classical
  set P := (Nat.card (Abelianization G)).primeFactors with hP
  rcases P.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · rw [h0]; simpa using Nat.succ_le_of_lt hk
  have hpr : ∀ q ∈ P, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  refine le_trans ?_ (h p (hpr p hp))
  rw [← Finset.card_erase_of_mem hp, ← Finset.card_powerset, ← Set.ncard_coe_finset]
  have hins : ∀ S ∈ (P.erase p).powerset, insert p S ⊆ P := fun S hS =>
    Finset.insert_subset hp ((Finset.mem_powerset.1 hS).trans (Finset.erase_subset _ _))
  refine Set.ncard_le_ncard_of_injOn (fun S => ∏ q ∈ insert p S, q) ?_ ?_ (codegree_finite p)
  · intro S hS
    exact ⟨prod_mem _ (hins S hS), Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_insert_self _ _)⟩
  · intro S hS T hT hST
    have h1 := congrArg Nat.primeFactors hST
    simp only at h1
    rw [Nat.primeFactors_prod (fun q hq => hpr q (hins S hS hq)),
      Nat.primeFactors_prod (fun q hq => hpr q (hins T hT hq))] at h1
    have hS' : p ∉ S := fun h => by simpa using (Finset.mem_powerset.1 hS) h
    have hT' : p ∉ T := fun h => by simpa using (Finset.mem_powerset.1 hT) h
    rw [← Finset.erase_insert hS', h1, Finset.erase_insert hT']

theorem nil_primes (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    (Nat.card G).primeFactors ⊆ (Nat.card (Abelianization G)).primeFactors := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpp⟩
  have hnil : Group.IsNilpotent G := inferInstance
  obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 4).1 hnil
  obtain ⟨Q⟩ : Nonempty (Sylow p G) := inferInstance
  let φ : G →* Q := ((Pi.evalMonoidHom _ Q).comp (Pi.evalMonoidHom
    (fun p : (Nat.card G).primeFactors => ∀ P : Sylow p G, (↑P : Subgroup G)) ⟨p, hp⟩)).comp
      e.symm.toMonoidHom
  have hφ : Function.Surjective φ := by
    intro y
    classical
    refine ⟨e (Pi.mulSingle ⟨p, hp⟩ (Pi.mulSingle Q y)), ?_⟩
    simp [φ]
  have hQp : IsPGroup p Q := Q.isPGroup'
  have hnt : Nontrivial Q := by
    have h1 : p ∣ Nat.card Q := Q.dvd_card_of_dvd_card (Nat.dvd_of_mem_primeFactors hp)
    exact Finite.one_lt_card_iff_nontrivial.1
      (hpp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos h1))
  have hnQ : Group.IsNilpotent Q := hQp.isNilpotent
  have hlt : commutator Q < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial Q
  have hntA : Nontrivial (Abelianization Q) := (QuotientGroup.nontrivial_iff (N := commutator Q)).2 hlt.ne
  have hpA : p ∣ Nat.card (Abelianization Q) :=
    ((hQp.to_quotient (commutator Q)).nontrivial_iff_card.1 hntA).elim fun n hn => by
      have h2 : Nat.card (Abelianization Q) = p ^ n := hn.2
      rw [h2]; exact dvd_pow_self _ hn.1.ne'
  have hsurj : Function.Surjective (Abelianization.map φ) := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨Abelianization.of x, rfl⟩
  exact Nat.mem_primeFactors.2 ⟨hpp, hpA.trans (Subgroup.card_dvd_of_surjective _ hsurj),
    Nat.card_pos.ne'⟩

end GW2110

open GW2110 OMA.S_arxiv_2110_02654_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_02654_c2.main := by
  classical
  refine ⟨fun G _ _ k hk h => part1 G k hk h, fun G _ _ _ k hk h => ?_, fun r hr => ?_⟩
  · refine le_trans (Nat.pow_le_pow_right two_pos ?_) (part1 G k hk h)
    exact Nat.sub_le_sub_right (Finset.card_le_card (nil_primes G)) 1
  · obtain ⟨S, hS, hSr⟩ := Nat.infinite_setOf_prime.exists_subset_card_eq r
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => hS hp
    set n := ∏ p ∈ S, p with hn
    have hn0 : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hpr p hp).ne_zero
    have : NeZero n := ⟨hn0⟩
    have hcard : Nat.card (Multiplicative (ZMod n)) = n := by simp
    have hpf : n.primeFactors = S := Nat.primeFactors_prod hpr
    have hsq : Squarefree n := by
      rw [hn]
      exact Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hpr p hp) (hpr q hq)).2 hpq))
        fun p hp => (hpr p hp).squarefree
    refine ⟨Multiplicative (ZMod n), inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rw [hcard, hpf, hSr]
    · intro p hp
      by_cases hpS : p ∈ S
      · rw [← hSr, ← Finset.card_erase_of_mem hpS, ← Finset.card_powerset, ← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn (fun q => q.primeFactors.erase p) ?_ ?_
          (Finset.finite_toSet _)
        · intro q hq
          have h1 : q ∣ n := hcard ▸ codegree_dvd hq.1
          refine Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.erase_subset_erase _ ?_))
          rw [← hpf]
          exact Nat.primeFactors_mono h1 hn0
        · intro q hq q' hq' h
          have h1 : q ∣ n := hcard ▸ codegree_dvd hq.1
          have h2 : q' ∣ n := hcard ▸ codegree_dvd hq'.1
          have h3 : q.primeFactors = q'.primeFactors := by
            rw [← Finset.insert_erase (Nat.mem_primeFactors.2 ⟨hp, hq.2, ne_zero_of_dvd_ne_zero hn0 h1⟩),
              ← Finset.insert_erase (Nat.mem_primeFactors.2 ⟨hp, hq'.2, ne_zero_of_dvd_ne_zero hn0 h2⟩)]
            exact congrArg _ h
          rw [← Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd h1), h3,
            Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd h2)]
      · have : {q ∈ codegrees (Multiplicative (ZMod n)) | p ∣ q} = ∅ := by
          ext q
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hq hpq
          have h1 : q ∣ n := hcard ▸ codegree_dvd hq
          exact hpS (hpf ▸ Nat.mem_primeFactors.2 ⟨hp, hpq.trans h1, hn0⟩)
        rw [this]; simp
