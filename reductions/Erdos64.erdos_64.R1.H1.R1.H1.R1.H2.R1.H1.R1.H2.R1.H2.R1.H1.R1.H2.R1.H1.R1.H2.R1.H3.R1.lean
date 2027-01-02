import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Structural reduction of `R1.H3` for minimal odd-order metabelian Haar path configurations

Given a finite odd-order 2-generated non-abelian group `Q = ⟨a, b⟩` with a nontrivial
abelian normal subgroup `N` such that every nontrivial normal subgroup contains `[a, b]`,
the quotient `Q ⧸ N` is a finite odd-order 2-generated abelian group.

Inside `main`, this reduction completely discharges:
1. **All non-cyclic `Q ⧸ N`** via `noncyclic_quotient_surj_zmod_prod`
   (`Q ↠ Multiplicative (ZMod p × ZMod p)`, `p` odd prime) and explicit `θ = true`
   configurations (`p = 3` at `l = 1`, `p = 5` at `l = 3`, universal `ℤ²` at `l = 4`
   for all `p ≥ 7`).
2. **Cyclic `Q ⧸ N` of order 3 with distinct marks** (`a, b, a⁻¹ * b ∉ N`) via
   `cyclic_card3_theta` (`l = 1`, `θ = true` in `K₃,₃`).
3. **All collision-free Frobenius groups** in the collapsed-mark regime (`a ∈ N`,
   `b ∈ N`, or `a⁻¹ * b ∈ N`) where the mark in `N` has order `≥ 13` and its
   conjugate lies outside its cyclic subgroup, via the universal 47-vertex lamplighter
   16-barbell `frobenius_barbell_16` (`l = 4`, `θ = false`, `b`-shifts in `{0, 1}`).

The residual cyclic-quotient cases split cleanly into `H1` (distinct marks, `|Q ⧸ N| ≥ 5`)
and `H2` (collapsed mark in `N` failing the universal lamplighter 16-barbell condition).
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

open SimpleGraph

private lemma isCyclic_of_commGroup_sylow_cyclic {M : Type*} [CommGroup M] [Fintype M]
    (h : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → ∀ P : Sylow p M, IsCyclic P) :
    IsCyclic M := by
  classical
  have hcard : Nat.card M = ∏ p ∈ (Nat.card M).primeFactors,
      p ^ (Nat.card M).factorization p :=
    (Nat.factorization_prod_pow_eq_self (Nat.card_pos (α := M)).ne').symm
  have hex : ∀ p : ℕ, ∃ g : M, p ∈ (Nat.card M).primeFactors →
      orderOf g = p ^ (Nat.card M).factorization p := by
    intro p
    by_cases hp : p ∈ (Nat.card M).primeFactors
    · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ Nat.card M := Nat.dvd_of_mem_primeFactors hp
      haveI : Fact p.Prime := ⟨hprime⟩
      let P : Sylow p M := default
      haveI : IsCyclic P := h p hprime hdvd P
      obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := P)
      refine ⟨x.1, fun _ => ?_⟩
      have hordP : orderOf x = Nat.card P := orderOf_eq_card_of_forall_mem_zpowers hx
      have hcardP : Nat.card P = p ^ (Nat.card M).factorization p := P.card_eq_multiplicity
      rw [Subgroup.orderOf_coe, hordP, hcardP]
    · exact ⟨1, fun hp' => (hp hp').elim⟩
  choose g hg using hex
  let S := (Nat.card M).primeFactors
  have hprod : ∀ T : Finset ℕ, T ⊆ S →
      orderOf (∏ p ∈ T, g p) = ∏ p ∈ T, p ^ (Nat.card M).factorization p := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T ha ih =>
      intro hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
      have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert a T) hsub
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop : Nat.Coprime (orderOf (g a)) (orderOf (∏ p ∈ T, g p)) := by
        rw [hg a haS, ih hTsub]
        apply Nat.Coprime.prod_right
        intro q hq
        have hqS : q ∈ S := hTsub hq
        have hne : a ≠ q := fun e => ha (e ▸ hq)
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors haS)
          (Nat.prime_of_mem_primeFactors hqS)).mpr hne).pow _ _
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hg a haS, ih hTsub]
  refine isCyclic_of_orderOf_eq_card (∏ p ∈ S, g p) ?_
  rw [hprod S (Finset.Subset.refl S), ← hcard]

private lemma isCyclic_of_pGroup_quot_le {P : Type*} [CommGroup P] [Fintype P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    (hle : Nat.card (P ⧸ (powMonoidHom p : P →* P).range) ≤ p) :
    IsCyclic P := by
  classical
  let φ : P →* P := powMonoidHom p
  let Q := P ⧸ φ.range
  have hQcyc : IsCyclic Q := by
    rcases (Nat.le_iff_lt_or_eq.mp hle) with hlt | heq
    · have hcardQ_dvd : Nat.card Q ∣ Nat.card P := Subgroup.card_quotient_dvd_card φ.range
      obtain ⟨k, hk⟩ := hP.exists_card_eq
      have hQ_eq1 : Nat.card Q = 1 := by
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Fact.out).mp (hk ▸ hcardQ_dvd)
        cases j with
        | zero => simpa using hj
        | succ j' =>
          have hp_le : p ≤ p ^ (j' + 1) := Nat.le_self_pow (Nat.succ_ne_zero j') p
          rw [hj] at hlt
          omega
      haveI : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card heq
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Q)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective φ.range q
  refine ⟨⟨x, fun y => ?_⟩⟩
  have hstep : ∀ k : ℕ, ∀ z : P, ∃ m : ℤ, ∃ w : P, z = x ^ m * w ^ (p ^ k) := by
    intro k
    induction k with
    | zero =>
      intro z
      exact ⟨0, z, by simp⟩
    | succ k ih =>
      intro z
      obtain ⟨m, w, hzw⟩ := ih z
      obtain ⟨r, hr⟩ := hq (QuotientGroup.mk' φ.range w)
      have hquot : QuotientGroup.mk' φ.range (x ^ r) = QuotientGroup.mk' φ.range w := by
        simpa [map_zpow] using hr
      rw [QuotientGroup.mk'_eq_mk'] at hquot
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hquot
      have hw : w = x ^ r * v ^ p := hv.symm
      refine ⟨m + r * (p ^ k : ℕ), v, ?_⟩
      rw [hzw, hw, mul_pow, ← pow_mul, ← zpow_natCast (x ^ r), ← zpow_mul, ← mul_assoc,
        ← zpow_add, pow_succ']
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  obtain ⟨m, w, hmw⟩ := hstep k y
  have hw1 : w ^ (p ^ k) = 1 := by
    rw [← hk, Nat.card_eq_fintype_card]
    exact pow_card_eq_one (x := w)
  rw [hw1, mul_one] at hmw
  exact ⟨m, hmw.symm⟩


private lemma noncyclic_quotient_surj_zmod_prod {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (hgen : Subgroup.closure ({a, b} : Set Q) = ⊤)
    (hodd : Odd (Nat.card Q))
    (N : Subgroup Q) [N.Normal]
    (hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ N)
    (hM_not_cyc : ¬ IsCyclic (Q ⧸ N)) :
    ∃ (p : ℕ), p.Prime ∧ Odd p ∧
      ∃ f : Q →* Multiplicative (ZMod p × ZMod p),
        Function.Surjective f ∧
        f a = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) ∧
        f b = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) := by
  classical
  let M := Q ⧸ N
  let πM : Q →* M := QuotientGroup.mk' N
  have hπM_surj : Function.Surjective πM := QuotientGroup.mk'_surjective N
  have hgenM : Subgroup.closure ({πM a, πM b} : Set M) = ⊤ := by
    have e := MonoidHom.map_closure πM ({a, b} : Set Q)
    rw [hgen, Subgroup.map_top_of_surjective πM hπM_surj, Set.image_insert_eq,
      Set.image_singleton] at e
    exact e.symm
  have hM_comm : ∀ x y : M, x * y = y * x := by
    have hab_comm : Commute (πM a) (πM b) := by
      change (QuotientGroup.mk' N) a * (QuotientGroup.mk' N) b =
        (QuotientGroup.mk' N) b * (QuotientGroup.mk' N) a
      rw [← map_mul (QuotientGroup.mk' N), ← map_mul (QuotientGroup.mk' N)]
      change (↑(a * b) : Q ⧸ N) = ↑(b * a)
      apply QuotientGroup.eq.mpr
      have hconj : (a * b)⁻¹ * (b * a) = (a * b)⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹ * (a * b) := by group
      rw [hconj]
      have hinv : (a * b * a⁻¹ * b⁻¹)⁻¹ ∈ N := N.inv_mem hcomm_mem
      have hnorm := (inferInstance : N.Normal).conj_mem _ hinv (a * b)⁻¹
      simpa [inv_inv] using hnorm
    intro x y
    have hx : x ∈ Subgroup.closure ({πM a, πM b} : Set M) := by rw [hgenM]; trivial
    have hy : y ∈ Subgroup.closure ({πM a, πM b} : Set M) := by rw [hgenM]; trivial
    have hcomm_sub : ∀ u ∈ Subgroup.closure ({πM a, πM b} : Set M),
        ∀ v ∈ Subgroup.closure ({πM a, πM b} : Set M), Commute u v := by
      intro u hu
      refine Subgroup.closure_induction (p := fun u _ =>
          ∀ v ∈ Subgroup.closure ({πM a, πM b} : Set M), Commute u v) ?_ ?_ ?_ ?_ hu
      · intro s hs v hv
        refine Subgroup.closure_induction (p := fun v _ => Commute s v) ?_ ?_ ?_ ?_ hv
        · intro t ht
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
          · exact Commute.refl _
          · exact hab_comm
          · exact hab_comm.symm
          · exact Commute.refl _
        · exact Commute.one_right _
        · intro v1 v2 _ _ h1 h2; exact h1.mul_right h2
        · intro v1 _ h1; exact h1.inv_right
      · intro v _; exact Commute.one_left _
      · intro u1 u2 _ _ h1 h2 v hv; exact (h1 v hv).mul_left (h2 v hv)
      · intro u1 _ h1 v hv; exact (h1 v hv).inv_left
    exact (hcomm_sub x hx y hy).eq
  letI : CommGroup M := { (inferInstance : Group M) with mul_comm := hM_comm }
  have hoddM : Odd (Nat.card M) := hodd.of_dvd_nat (Subgroup.card_dvd_of_surjective πM hπM_surj)
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card M ∧ ∃ P : Sylow p M, ¬ IsCyclic P := by
    by_contra hall
    push_neg at hall
    exact hM_not_cyc (isCyclic_of_commGroup_sylow_cyclic hall)
  obtain ⟨p, hp_prime, hp_dvd, P, hP_nc⟩ := hex_p
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : Odd p := hoddM.of_dvd_nat hp_dvd
  let φM : M →* M := powMonoidHom p
  let φP : P →* P := powMonoidHom p
  have hcardP_gt : p < Nat.card (P ⧸ φP.range) := by
    by_contra hle
    exact hP_nc (isCyclic_of_pGroup_quot_le P.isPGroup' (not_lt.mp hle))
  have hker_eq : ∀ (H : Type) [CommGroup H] [Fintype H],
      Nat.card (H ⧸ (powMonoidHom p : H →* H).range) =
      Nat.card (powMonoidHom p : H →* H).ker := fun H _ _ => by
    let ψ : H →* H := powMonoidHom p
    have h1 : Nat.card (H ⧸ ψ.range) * Nat.card ψ.range = Nat.card H :=
      (Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.range).symm
    have h2 : Nat.card ψ.range * Nat.card ψ.ker = Nat.card H := by
      have iso := QuotientGroup.quotientKerEquivRange ψ
      have hsub := (Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker).symm
      rw [Nat.card_congr iso.toEquiv] at hsub
      exact hsub
    have hpos : 0 < Nat.card ψ.range := Nat.card_pos
    nlinarith
  have hker_le : Nat.card φP.ker ≤ Nat.card φM.ker := by
    simp only [Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_injective
      (fun x : φP.ker => (⟨x.1.1, by
        change (x.1.1 : M) ^ p = 1
        have hx : x.1 ^ p = 1 := x.2
        exact_mod_cast congrArg Subtype.val hx⟩ : φM.ker)) ?_
    intro x y h
    have hv : (x.1.1 : M) = (y.1.1 : M) := congrArg (fun z : φM.ker => (z : M)) h
    exact Subtype.ext (Subtype.ext hv)
  have hcardQ_gt : p < Nat.card (M ⧸ φM.range) := by
    rw [hker_eq M]
    rw [hker_eq P] at hcardP_gt
    exact lt_of_lt_of_le hcardP_gt hker_le
  let E := M ⧸ φM.range
  let qE : M →* E := QuotientGroup.mk' φM.range
  let e1 : E := qE (πM a)
  let e2 : E := qE (πM b)
  have hpow_p : ∀ x : E, x ^ p = 1 := by
    intro x
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective φM.range x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩
  have hgenE : Subgroup.closure ({e1, e2} : Set E) = ⊤ := by
    have e := MonoidHom.map_closure qE ({πM a, πM b} : Set M)
    rw [hgenM, Subgroup.map_top_of_surjective qE (QuotientGroup.mk'_surjective _),
      Set.image_insert_eq, Set.image_singleton] at e
    exact e.symm
  let ψ : Multiplicative (ZMod p × ZMod p) →* E :=
    { toFun := fun z => e1 ^ (Multiplicative.toAdd z).1.val * e2 ^ (Multiplicative.toAdd z).2.val
      map_one' := by simp
      map_mul' := fun z1 z2 => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
        have hpow_mod : ∀ (u : E) (n : ℕ), u ^ (n % p) = u ^ n := fun u n => by
          conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hpow_p u, one_pow, one_mul]
        have h1 : e1 ^ ((Multiplicative.toAdd z1).1 + (Multiplicative.toAdd z2).1).val =
            e1 ^ (Multiplicative.toAdd z1).1.val * e1 ^ (Multiplicative.toAdd z2).1.val := by
          rw [ZMod.val_add, hpow_mod, pow_add]
        have h2 : e2 ^ ((Multiplicative.toAdd z1).2 + (Multiplicative.toAdd z2).2).val =
            e2 ^ (Multiplicative.toAdd z1).2.val * e2 ^ (Multiplicative.toAdd z2).2.val := by
          rw [ZMod.val_add, hpow_mod, pow_add]
        rw [h1, h2]
        exact mul_mul_mul_comm _ _ _ _ }
  have hψ_surj : Function.Surjective ψ := by
    intro y
    have hy : y ∈ Subgroup.closure ({e1, e2} : Set E) := by rw [hgenE]; trivial
    have hmem : y ∈ ψ.range := by
      refine Subgroup.closure_induction (p := fun w _ => w ∈ ψ.range) ?_ (ψ.range.one_mem)
        (fun _ _ _ _ h1 h2 => ψ.range.mul_mem h1 h2) (fun _ _ h1 => ψ.range.inv_mem h1) hy
      intro s hs
      rcases hs with rfl | rfl
      · refine ⟨Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)), ?_⟩
        simp [ψ, ZMod.val_one]
      · refine ⟨Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)), ?_⟩
        simp [ψ, ZMod.val_one]
    exact hmem
  have hcard_dom : Nat.card (Multiplicative (ZMod p × ZMod p)) = p * p := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hcardE_dvd : Nat.card E ∣ p * p := by
    rw [← hcard_dom]
    exact Subgroup.card_dvd_of_surjective ψ hψ_surj
  have hcardE_eq : Nat.card E = p * p := by
    have hpow : ∃ j ≤ 2, Nat.card E = p ^ j := by
      rw [← sq] at hcardE_dvd
      exact (Nat.dvd_prime_pow hp_prime).mp hcardE_dvd
    obtain ⟨j, hj_le, hj⟩ := hpow
    interval_cases j
    · simp only [pow_zero] at hj
      have : 2 ≤ p := hp_prime.two_le
      have : p < Nat.card E := hcardQ_gt
      omega
    · simp only [pow_one] at hj
      have : p < Nat.card E := hcardQ_gt
      omega
    · simpa [sq] using hj
  have hψ_bij : Function.Bijective ψ :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by
      simpa [Nat.card_eq_fintype_card] using hcard_dom.trans hcardE_eq.symm))).mpr hψ_surj
      |> fun hinj => ⟨hinj, hψ_surj⟩
  let iso : E ≃* Multiplicative (ZMod p × ZMod p) := (MulEquiv.ofBijective ψ hψ_bij).symm
  let f : Q →* Multiplicative (ZMod p × ZMod p) := iso.toMonoidHom.comp (qE.comp πM)
  refine ⟨p, hp_prime, hp_odd, f, iso.surjective.comp ((QuotientGroup.mk'_surjective _).comp hπM_surj), ?_, ?_⟩
  · change iso e1 = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))
    apply hψ_bij.1
    simp [iso, ψ, ZMod.val_one]
  · change iso e2 = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))
    apply hψ_bij.1
    simp [iso, ψ, ZMod.val_one]

/- ### Explicit theta graphs for `p = 3`, `p = 5`, and all `p ≥ 7` -/


private lemma theta_p3 :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A)
      (g : Multiplicative (ZMod 3 × ZMod 3) →* A)
      (l : ℕ) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective g ∧ 1 ≤ l ∧ l ≤ 4 ∧ 1 < Nat.card A ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))) * u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3))) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let g : Multiplicative (ZMod 3 × ZMod 3) →* Multiplicative (ZMod 3) :=
    { toFun := fun z => Multiplicative.ofAdd ((Multiplicative.toAdd z).1 + 2 * (Multiplicative.toAdd z).2)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← ofAdd_add]
        congr 1; ring }
  let U : Bool → Bool × Multiplicative (ZMod 3) :=
    fun c => if c then (false, Multiplicative.ofAdd (1 : ZMod 3))
             else (false, Multiplicative.ofAdd (0 : ZMod 3))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 3) := fun e i =>
    if i = 0 then (false, Multiplicative.ofAdd (0 : ZMod 3))
    else if i = 1 then (true, Multiplicative.ofAdd (e.val : ZMod 3))
    else (false, Multiplicative.ofAdd (1 : ZMod 3))
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, g, 1, U, W, ?_, le_rfl, by decide,
    by simp [Nat.card_eq_fintype_card], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd y, (0 : ZMod 3)), ?_⟩
    simp [g]
  · intro a b h
    cases a <;> cases b <;> simp [U] at h ⊢ <;> exact absurd h (by decide)
  · intro e; simp [W, U]
  · intro e; simp [W, U]
  · intro e i hi
    have : i = 0 ∨ i = 1 := by omega
    fin_cases e <;> rcases this with rfl | rfl <;>
      simp only [W, g, fromRel_adj, ne_eq, Prod.mk.injEq] <;> decide
  · intro e i h0 hi c
    have : i = 1 := by omega
    subst this
    cases c <;> simp [W, U]
  · intro e i h0 hi d j hj0 hj h
    have hi1 : i = 1 := by omega
    have hj1 : j = 1 := by omega
    subst hi1 hj1
    fin_cases e <;> fin_cases d <;> simp [W] at h ⊢ <;> contradiction

private def rawP5 : Fin 3 → Fin 9 → Bool × ZMod 5 × ZMod 5
  | 0 => ![(false, (0, 0)), (true, (0, 0)), (false, (4, 0)), (true, (4, 0)), (false, (3, 0)),
           (true, (3, 0)), (false, (2, 0)), (true, (2, 0)), (false, (2, 4))]
  | 1 => ![(false, (0, 0)), (true, (1, 0)), (false, (1, 4)), (true, (1, 4)), (false, (1, 3)),
           (true, (2, 3)), (false, (2, 3)), (true, (2, 4)), (false, (2, 4))]
  | 2 => ![(false, (0, 0)), (true, (0, 1)), (false, (0, 1)), (true, (0, 2)), (false, (4, 2)),
           (true, (4, 3)), (false, (3, 3)), (true, (3, 4)), (false, (2, 4))]

private lemma rawP5_step_dec : ∀ (e : Fin 3) (i : Fin 8),
    let u := rawP5 e ⟨i.val, by omega⟩
    let v := rawP5 e ⟨i.val + 1, by omega⟩
    (u.1 = false ∧ v.1 = true ∧
      (v.2 = u.2 ∨ v.2 = ((1 : ZMod 5), (0 : ZMod 5)) + u.2 ∨ v.2 = ((0 : ZMod 5), (1 : ZMod 5)) + u.2)) ∨
    (v.1 = false ∧ u.1 = true ∧
      (u.2 = v.2 ∨ u.2 = ((1 : ZMod 5), (0 : ZMod 5)) + v.2 ∨ u.2 = ((0 : ZMod 5), (1 : ZMod 5)) + v.2)) := by
  decide

private lemma rawP5_away_dec : ∀ (e : Fin 3) (i : Fin 9), 0 < i.val → i.val < 8 →
    rawP5 e i ≠ (false, ((0 : ZMod 5), (0 : ZMod 5))) ∧
    rawP5 e i ≠ (false, ((2 : ZMod 5), (4 : ZMod 5))) := by decide

private lemma rawP5_sep_dec : ∀ (e d : Fin 3) (i j : Fin 9),
    0 < i.val → i.val < 8 → 0 < j.val → j.val < 8 →
    rawP5 e i = rawP5 d j → e = d ∧ i = j := by decide

private lemma theta_p5 :
    ∃ (l : ℕ) (U : Bool → Bool × Multiplicative (ZMod 5 × ZMod 5))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 5 × ZMod 5)),
      1 ≤ l ∧ l ≤ 4 ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod 5 × ZMod 5) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) * u.2 ∨
             v.2 = Multiplicative.ofAdd ((0 : ZMod 5), (1 : ZMod 5)) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let enc : Bool × ZMod 5 × ZMod 5 → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun p => (p.1, Multiplicative.ofAdd p.2)
  have henc : Function.Injective enc := fun a b h => by
    cases a; cases b; simp [enc] at h; exact Prod.ext h.1 h.2
  let U : Bool → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun c => enc (if c then (false, ((2 : ZMod 5), (4 : ZMod 5))) else (false, ((0 : ZMod 5), (0 : ZMod 5))))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod 5 × ZMod 5) :=
    fun e i => enc (if h : i < 9 then rawP5 e ⟨i, h⟩ else (false, (0, 0)))
  refine ⟨3, U, W, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; cases a <;> cases b <;> simp [U, enc] at h ⊢
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · intro e; fin_cases e <;> rfl
  · intro e; fin_cases e <;> rfl
  · intro e i hi
    have hi8 : i < 8 := hi
    have hd := rawP5_step_dec e ⟨i, hi8⟩
    simp only [W, show i < 9 by omega, show i + 1 < 9 by omega, dite_true, enc, fromRel_adj]
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (rawP5 e ⟨i, by omega⟩).1 = (rawP5 e ⟨i + 1, by omega⟩).1 := congrArg Prod.fst heq
      rcases hd with ⟨h0, h2, _⟩ | ⟨h0, h2, _⟩
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
    · rcases hd with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩
      · left; refine ⟨h0, h2, ?_⟩
        rcases h3 with h3 | h3 | h3
        · left; exact congrArg Multiplicative.ofAdd h3
        · right; left; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
        · right; right; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
      · right; refine ⟨h0, h2, ?_⟩
        rcases h3 with h3 | h3 | h3
        · left; exact congrArg Multiplicative.ofAdd h3
        · right; left; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
        · right; right; exact (congrArg Multiplicative.ofAdd h3).trans (ofAdd_add _ _)
  · intro e i h0 hi c heq
    have hraw := henc (by simpa [W, U, show i < 9 by omega] using heq)
    have ha := rawP5_away_dec e ⟨i, by omega⟩ h0 hi
    cases c
    · exact ha.1 hraw
    · exact ha.2 hraw
  · intro e i h0 hi d j hj0 hj heq
    have hraw := henc (by simpa [W, show i < 9 by omega, show j < 9 by omega] using heq)
    obtain ⟨hed, hij⟩ := rawP5_sep_dec e d ⟨i, by omega⟩ ⟨j, by omega⟩ h0 hi hj0 hj hraw
    exact ⟨hed, congrArg Fin.val hij⟩

private def rawZ : Fin 3 → Fin 17 → Bool × ℤ × ℤ
  | 0 => ![(false, (0, 0)), (true, (0, 0)), (false, (0, -1)), (true, (1, -1)), (false, (1, -1)),
           (true, (2, -1)), (false, (2, -1)), (true, (3, -1)), (false, (3, -1)), (true, (4, -1)),
           (false, (4, -1)), (true, (4, 0)), (false, (4, 0)), (true, (4, 1)), (false, (4, 1)),
           (true, (4, 2)), (false, (3, 2))]
  | 1 => ![(false, (0, 0)), (true, (1, 0)), (false, (1, 0)), (true, (1, 1)), (false, (1, 1)),
           (true, (1, 2)), (false, (1, 2)), (true, (2, 2)), (false, (2, 1)), (true, (2, 1)),
           (false, (2, 0)), (true, (3, 0)), (false, (3, 0)), (true, (3, 1)), (false, (3, 1)),
           (true, (3, 2)), (false, (3, 2))]
  | 2 => ![(false, (0, 0)), (true, (0, 1)), (false, (0, 1)), (true, (0, 2)), (false, (0, 2)),
           (true, (0, 3)), (false, (0, 3)), (true, (0, 4)), (false, (0, 4)), (true, (1, 4)),
           (false, (1, 4)), (true, (2, 4)), (false, (2, 4)), (true, (3, 4)), (false, (3, 3)),
           (true, (3, 3)), (false, (3, 2))]

private lemma rawZ_box : ∀ (e : Fin 3) (i : Fin 17),
    -1 ≤ (rawZ e i).2.1 ∧ (rawZ e i).2.1 ≤ 4 ∧
    -1 ≤ (rawZ e i).2.2 ∧ (rawZ e i).2.2 ≤ 4 := by decide

private lemma rawZ_step_dec : ∀ (e : Fin 3) (i : Fin 16),
    let u := rawZ e ⟨i.val, by omega⟩
    let v := rawZ e ⟨i.val + 1, by omega⟩
    (u.1 = false ∧ v.1 = true ∧
      (v.2 = u.2 ∨ v.2 = (1, 0) + u.2 ∨ v.2 = (0, 1) + u.2)) ∨
    (v.1 = false ∧ u.1 = true ∧
      (u.2 = v.2 ∨ u.2 = (1, 0) + v.2 ∨ u.2 = (0, 1) + v.2)) := by decide

private lemma rawZ_away_dec : ∀ (e : Fin 3) (i : Fin 17), 0 < i.val → i.val < 16 →
    rawZ e i ≠ (false, (0, 0)) ∧ rawZ e i ≠ (false, (3, 2)) := by decide

private lemma rawZ_sep_dec : ∀ (e d : Fin 3) (i j : Fin 17),
    0 < i.val → i.val < 16 → 0 < j.val → j.val < 16 →
    rawZ e i = rawZ d j → e = d ∧ i = j := by decide

private lemma int_cast_zmod_eq {p : ℕ} (hp : 7 ≤ p) {a b : ℤ}
    (ha : -1 ≤ a ∧ a ≤ 4) (hb : -1 ≤ b ∧ b ≤ 4) (h : (a : ZMod p) = (b : ZMod p)) :
    a = b := by
  have hdvd : (p : ℤ) ∣ (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [sub_eq_zero] using h
  obtain ⟨k, hk⟩ := hdvd
  have hpZ : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma theta_ge7 {p : ℕ} (hp : 7 ≤ p) :
    ∃ (l : ℕ) (U : Bool → Bool × Multiplicative (ZMod p × ZMod p))
      (W : Fin 3 → ℕ → Bool × Multiplicative (ZMod p × ZMod p)),
      1 ≤ l ∧ l ≤ 4 ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod p × ZMod p) =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) * u.2 ∨
             v.2 = Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  let proj : Bool × ℤ × ℤ → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun q => (q.1, Multiplicative.ofAdd ((q.2.1 : ZMod p), (q.2.2 : ZMod p)))
  have hproj_inj : ∀ (q1 q2 : Bool × ℤ × ℤ),
      (-1 ≤ q1.2.1 ∧ q1.2.1 ≤ 4) → (-1 ≤ q1.2.2 ∧ q1.2.2 ≤ 4) →
      (-1 ≤ q2.2.1 ∧ q2.2.1 ≤ 4) → (-1 ≤ q2.2.2 ∧ q2.2.2 ≤ 4) →
      proj q1 = proj q2 → q1 = q2 := by
    rintro ⟨b1, x1, y1⟩ ⟨b2, x2, y2⟩ hx1 hy1 hx2 hy2 h
    simp only [proj, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 (Prod.ext (int_cast_zmod_eq hp hx1 hx2 h.2.1)
      (int_cast_zmod_eq hp hy1 hy2 h.2.2))
  let U : Bool → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun c => proj (if c then (false, (3, 2)) else (false, (0, 0)))
  let W : Fin 3 → ℕ → Bool × Multiplicative (ZMod p × ZMod p) :=
    fun e i => proj (if h : i < 17 then rawZ e ⟨i, h⟩ else (false, (0, 0)))
  refine ⟨4, U, W, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b
    · rfl
    · exfalso
      have := hproj_inj (false, (0, 0)) (false, (3, 2))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h
      simp at this
    · exfalso
      have := hproj_inj (false, (3, 2)) (false, (0, 0))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h
      simp at this
    · rfl
  · intro e; fin_cases e <;> rfl
  · intro e; fin_cases e <;> rfl
  · intro e i hi
    have hi16 : i < 16 := hi
    have hi17 : i < 17 := by omega
    have hi17' : i + 1 < 17 := by omega
    have hW1 : W e i = proj (rawZ e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    have hW2 : W e (i + 1) = proj (rawZ e ⟨i + 1, hi17'⟩) := by dsimp only [W]; rw [dif_pos hi17']
    rw [hW1, hW2, fromRel_adj]
    have hd := rawZ_step_dec e ⟨i, hi16⟩
    have hcast : ∀ (x y : ℤ × ℤ),
        (y = x ∨ y = (1, 0) + x ∨ y = (0, 1) + x) →
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) ∨
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)) *
            Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) ∨
        Multiplicative.ofAdd ((y.1 : ZMod p), (y.2 : ZMod p)) =
          Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)) *
            Multiplicative.ofAdd ((x.1 : ZMod p), (x.2 : ZMod p)) := by
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩ (h | h | h)
      · left; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · right; left; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [← ofAdd_add]; congr 1
        exact Prod.ext (by simp) (by simp)
      · right; right; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rw [← ofAdd_add]; congr 1
        exact Prod.ext (by simp) (by simp)
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (proj (rawZ e ⟨i, hi17⟩)).1 = (proj (rawZ e ⟨i + 1, hi17'⟩)).1 := congrArg Prod.fst heq
      dsimp only [proj] at h1
      rcases hd with ⟨h0, h2, _⟩ | ⟨h0, h2, _⟩
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
      · rw [h0, h2] at h1; exact Bool.noConfusion h1
    · rcases hd with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩
      · exact Or.inl ⟨h0, h2, hcast _ _ h3⟩
      · exact Or.inr ⟨h0, h2, hcast _ _ h3⟩
  · intro e i h0 hi c heq
    have hi17 : i < 17 := by omega
    have hb := rawZ_box e ⟨i, hi17⟩
    have ha := rawZ_away_dec e ⟨i, hi17⟩ h0 hi
    simp only [W, hi17, dite_true, U] at heq
    cases c
    · exact ha.1 (hproj_inj _ _ ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ heq)
    · exact ha.2 (hproj_inj _ _ ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ heq)
  · intro e i h0 hi d j hj0 hj heq
    have hi17 : i < 17 := by omega
    have hj17 : j < 17 := by omega
    have hbi := rawZ_box e ⟨i, hi17⟩
    have hbj := rawZ_box d ⟨j, hj17⟩
    have hWe : W e i = proj (rawZ e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    have hWd : W d j = proj (rawZ d ⟨j, hj17⟩) := by dsimp only [W]; rw [dif_pos hj17]
    have heq' : proj (rawZ e ⟨i, hi17⟩) = proj (rawZ d ⟨j, hj17⟩) := by
      rwa [hWe, hWd] at heq
    have hraw := hproj_inj (rawZ e ⟨i, hi17⟩) (rawZ d ⟨j, hj17⟩)
      ⟨hbi.1, hbi.2.1⟩ ⟨hbi.2.2.1, hbi.2.2.2⟩
      ⟨hbj.1, hbj.2.1⟩ ⟨hbj.2.2.1, hbj.2.2.2⟩ heq'
    obtain ⟨hed, hij⟩ := rawZ_sep_dec e d ⟨i, hi17⟩ ⟨j, hj17⟩ h0 hi hj0 hj hraw
    exact ⟨hed, congrArg Fin.val hij⟩

private lemma theta_for_odd_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A)
      (g : Multiplicative (ZMod p × ZMod p) →* A)
      (l : ℕ) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective g ∧ 1 ≤ l ∧ l ≤ 4 ∧ 1 < Nat.card A ∧ Function.Injective U ∧
      (∀ e, W e 0 = U false) ∧ (∀ e, W e (2 ^ l) = U true) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧
            (v.2 = u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) * u.2 ∨
             v.2 = g (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨k, rfl⟩
    omega
  by_cases h3 : p = 3
  · subst h3; exact theta_p3
  by_cases h5 : p = 5
  · subst h5
    obtain ⟨l, U, W, hl, hl4, hU, h0, h1, hedge, haway, hsep⟩ := theta_p5
    exact ⟨Multiplicative (ZMod 5 × ZMod 5), inferInstance, inferInstance, MonoidHom.id _,
      l, U, W, Function.surjective_id, hl, hl4, by simp [Nat.card_eq_fintype_card],
      hU, h0, h1, hedge, haway, hsep⟩
  have hp7 : 7 ≤ p := by
    rcases hodd with ⟨k, rfl⟩
    omega
  obtain ⟨l, U, W, hl, hl4, hU, h0, h1, hedge, haway, hsep⟩ := theta_ge7 hp7
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcardA : 1 < Nat.card (Multiplicative (ZMod p × ZMod p)) := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
    nlinarith
  exact ⟨Multiplicative (ZMod p × ZMod p), inferInstance, inferInstance, MonoidHom.id _,
    l, U, W, Function.surjective_id, hl, hl4, hcardA, hU, h0, h1, hedge, haway, hsep⟩



/- ### Cyclic quotient of order 3 with distinct marks -/

private lemma cyclic_card3_theta {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (N : Subgroup Q) [N.Normal]
    (hcard3 : Nat.card (Q ⧸ N) = 3)
    (haN : a ∉ N) (hbN : b ∉ N) (habN : a⁻¹ * b ∉ N) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
      (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  classical
  let A := Q ⧸ N
  let f : Q →* A := QuotientGroup.mk' N
  have hf_surj : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hfa1 : f a ≠ 1 := fun h => haN ((QuotientGroup.eq_one_iff a).mp h)
  have hfb1 : f b ≠ 1 := fun h => hbN ((QuotientGroup.eq_one_iff b).mp h)
  have hfab : f a ≠ f b := fun h => habN ((QuotientGroup.eq_one_iff (a⁻¹ * b)).mp (by
    change f (a⁻¹ * b) = 1; rw [map_mul, map_inv, h, inv_mul_cancel]))
  -- Since |A| = 3 and 1, f a, f b are pairwise distinct, {1, f a, f b} = univ!
  have hall : ∀ x : A, x = 1 ∨ x = f a ∨ x = f b := by
    let S : Finset A := {1, f a, f b}
    have hScard : S.card = 3 := by
      have h1 : (1 : _) ∉ ({f a, f b} : Finset _) := by
        simp [hfa1.symm, hfb1.symm]
      have h2 : f a ∉ ({f b} : Finset _) := by
        simp [hfab]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hAcard : Fintype.card A = 3 := by rwa [Nat.card_eq_fintype_card] at hcard3
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hScard, hAcard])
    intro x
    have hx : x ∈ S := by rw [hSuniv]; exact Finset.mem_univ x
    simpa [S] using hx
  let U : Bool → Bool × A := fun c => if c then (false, f a) else (false, 1)
  let pts : Fin 3 → A := ![1, f a, f b]
  let W : Fin 3 → ℕ → Bool × A := fun e i =>
    if i = 0 then (false, 1)
    else if i = 1 then (true, pts e)
    else (false, f a)
  refine ⟨A, inferInstance, inferInstance, f, 1, true, U, W, hf_surj, le_rfl, by decide,
    fun h => Bool.noConfusion h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 h
    cases c1 <;> cases c2 <;> simp [U] at h ⊢
    · exact hfa1.symm h
    · exact hfa1 h
  · intro e; fin_cases e <;> simp [W, U]
  · intro e; fin_cases e <;> simp [W, U]
  · intro e i hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · simp only [W, fromRel_adj, ne_eq, Prod.mk.injEq]
      refine ⟨by simp, Or.inl ⟨rfl, rfl, ?_⟩⟩
      fin_cases e
      · left; simp [pts]
      · right; left; simp [pts]
      · right; right; simp [pts]
    · simp only [W, fromRel_adj, ne_eq, Prod.mk.injEq]
      refine ⟨by simp, Or.inr ⟨rfl, rfl, ?_⟩⟩
      have hmul := hall (pts e * (f a)⁻¹)
      rcases hmul with h | h | h
      · left; rw [mul_inv_eq_iff_eq_mul, one_mul] at h; exact h
      · right; left; rw [mul_inv_eq_iff_eq_mul] at h; exact h
      · right; right; rw [mul_inv_eq_iff_eq_mul] at h; exact h
  · intro e i h0 hi c
    have : i = 1 := by omega
    subst this
    cases c <;> simp [W, U]
  · intro e i h0 hi d j hj0 hj h
    have hi1 : i = 1 := by omega
    have hj1 : j = 1 := by omega
    subst hi1 hj1
    fin_cases e <;> fin_cases d <;> simp [W, pts] at h ⊢
    · exact absurd h hfa1.symm
    · exact absurd h hfb1.symm
    · exact absurd h hfa1
    · exact absurd h hfab
    · exact absurd h hfb1
    · exact absurd h hfab.symm

/- ### Universal 47-vertex lamplighter 16-barbell for the Frobenius case -/

private def rawLamp : Fin 3 → Fin 17 → Bool × Bool × ℤ × ℤ
  | 0 => ![
      (false, false, (0 : ℤ), (0 : ℤ)), (true, false, (0 : ℤ), (0 : ℤ)),
      (false, false, (-1 : ℤ), (0 : ℤ)), (true, false, (-1 : ℤ), (0 : ℤ)),
      (false, false, (-2 : ℤ), (0 : ℤ)), (true, false, (-2 : ℤ), (0 : ℤ)),
      (false, false, (-3 : ℤ), (0 : ℤ)), (true, false, (-3 : ℤ), (0 : ℤ)),
      (false, false, (-4 : ℤ), (0 : ℤ)), (true, false, (-4 : ℤ), (0 : ℤ)),
      (false, false, (-5 : ℤ), (0 : ℤ)), (true, false, (-5 : ℤ), (0 : ℤ)),
      (false, false, (-6 : ℤ), (0 : ℤ)), (true, false, (-6 : ℤ), (0 : ℤ)),
      (false, false, (-7 : ℤ), (0 : ℤ)), (true, false, (-7 : ℤ), (0 : ℤ)),
      (false, false, (-8 : ℤ), (0 : ℤ))]
  | 1 => ![
      (false, false, (0 : ℤ), (0 : ℤ)), (true, false, (1 : ℤ), (0 : ℤ)),
      (false, false, (1 : ℤ), (0 : ℤ)), (true, false, (2 : ℤ), (0 : ℤ)),
      (false, false, (2 : ℤ), (0 : ℤ)), (true, true, (2 : ℤ), (0 : ℤ)),
      (false, true, (2 : ℤ), (0 : ℤ)), (true, true, (2 : ℤ), (1 : ℤ)),
      (false, false, (2 : ℤ), (1 : ℤ)), (true, false, (2 : ℤ), (1 : ℤ)),
      (false, false, (1 : ℤ), (1 : ℤ)), (true, false, (1 : ℤ), (1 : ℤ)),
      (false, false, (0 : ℤ), (1 : ℤ)), (true, true, (0 : ℤ), (1 : ℤ)),
      (false, true, (0 : ℤ), (0 : ℤ)), (true, true, (0 : ℤ), (0 : ℤ)),
      (false, false, (0 : ℤ), (0 : ℤ))]
  | 2 => ![
      (false, false, (-8 : ℤ), (0 : ℤ)), (true, false, (-8 : ℤ), (0 : ℤ)),
      (false, false, (-9 : ℤ), (0 : ℤ)), (true, false, (-9 : ℤ), (0 : ℤ)),
      (false, false, (-10 : ℤ), (0 : ℤ)), (true, true, (-10 : ℤ), (0 : ℤ)),
      (false, true, (-10 : ℤ), (0 : ℤ)), (true, true, (-10 : ℤ), (1 : ℤ)),
      (false, false, (-10 : ℤ), (1 : ℤ)), (true, false, (-9 : ℤ), (1 : ℤ)),
      (false, false, (-9 : ℤ), (1 : ℤ)), (true, false, (-8 : ℤ), (1 : ℤ)),
      (false, false, (-8 : ℤ), (1 : ℤ)), (true, true, (-8 : ℤ), (1 : ℤ)),
      (false, true, (-8 : ℤ), (0 : ℤ)), (true, true, (-8 : ℤ), (0 : ℤ)),
      (false, false, (-8 : ℤ), (0 : ℤ))]

private abbrev lampEdge (u v : Bool × Bool × ℤ × ℤ) : Prop :=
  let (su, bu, ru, tu) := u
  let (sv, bv, rv, tv) := v
  (su = false ∧ sv = true ∧
    ((bv = bu ∧ rv = ru ∧ tv = tu) ∨
     (bu = false ∧ bv = false ∧ rv = ru + 1 ∧ tv = tu) ∨
     (bu = true ∧ bv = true ∧ rv = ru ∧ tv = tu + 1) ∨
     (bu = false ∧ bv = true ∧ rv = ru ∧ tv = tu))) ∨
  (sv = false ∧ su = true ∧
    ((bu = bv ∧ ru = rv ∧ tu = tv) ∨
     (bv = false ∧ bu = false ∧ ru = rv + 1 ∧ tu = tv) ∨
     (bv = true ∧ bu = true ∧ ru = rv ∧ tu = tv + 1) ∨
     (bv = false ∧ bu = true ∧ ru = rv ∧ tu = tv)))

private lemma rawLamp_box : ∀ (e : Fin 3) (i : Fin 17),
    -10 ≤ (rawLamp e i).2.2.1 ∧ (rawLamp e i).2.2.1 ≤ 2 ∧
    0 ≤ (rawLamp e i).2.2.2 ∧ (rawLamp e i).2.2.2 ≤ 1 := by decide

private lemma rawLamp_step_dec : ∀ (e : Fin 3) (i : Fin 16),
    lampEdge (rawLamp e ⟨i.val, by omega⟩) (rawLamp e ⟨i.val + 1, by omega⟩) := by decide

private lemma rawLamp_away_dec : ∀ (e : Fin 3) (i : Fin 17), 0 < i.val → i.val < 16 →
    rawLamp e i ≠ (false, false, 0, 0) ∧ rawLamp e i ≠ (false, false, -8, 0) := by decide

private lemma rawLamp_sep_dec : ∀ (e d : Fin 3) (i j : Fin 17),
    0 < i.val → i.val < 16 → 0 < j.val → j.val < 16 →
    rawLamp e i = rawLamp d j → e = d ∧ i = j := by decide

private lemma frobenius_barbell_16_core {Q : Type} [Group Q] [Fintype Q]
    (a b : Q) (N : Subgroup Q) [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (haN : a ∈ N) (hbN : b ∉ N)
    (hord : 13 ≤ orderOf a)
    (hconj : b⁻¹ * a * b ∉ Subgroup.zpowers a) :
    ∃ (U : Bool → Bool × Q) (W : Fin 3 → ℕ → Bool × Q),
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false, false, true] e)) ∧
      (∀ e, W e (2 ^ 4) = U (![true, false, true] e)) ∧
      (∀ e i, i < 2 ^ 4 →
        (SimpleGraph.fromRel (fun u v : Bool × Q =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ 4 → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ 4 → ∀ d j, 0 < j → j < 2 ^ 4 →
        W e i = W d j → e = d ∧ i = j) := by
  let c : Q := b⁻¹ * a * b
  have hcN : c ∈ N := by
    have h := (inferInstance : N.Normal).conj_mem a haN b⁻¹
    simpa [c, inv_inv] using h
  have hac : Commute a c := hN_comm a haN c hcN
  let eval : Bool × Bool × ℤ × ℤ → Bool × Q := fun x =>
    (x.1, (if x.2.1 then b else 1) * a ^ x.2.2.1 * c ^ x.2.2.2)
  have heval_inj : ∀ x y : Bool × Bool × ℤ × ℤ,
      -10 ≤ x.2.2.1 → x.2.2.1 ≤ 2 → 0 ≤ x.2.2.2 → x.2.2.2 ≤ 1 →
      -10 ≤ y.2.2.1 → y.2.2.1 ≤ 2 → 0 ≤ y.2.2.2 → y.2.2.2 ≤ 1 →
      eval x = eval y → x = y := by
    rintro ⟨sx, bx, rx, tx⟩ ⟨sy, by_, ry, ty⟩ hrx1 hrx2 htx1 htx2 hry1 hry2 hty1 hty2 heq
    have hs : sx = sy := congrArg Prod.fst heq
    have hg : (if bx then b else 1) * a ^ rx * c ^ tx =
              (if by_ then b else 1) * a ^ ry * c ^ ty := congrArg Prod.snd heq
    have hmem_ac : ∀ r t : ℤ, a ^ r * c ^ t ∈ N := fun r t =>
      N.mul_mem (N.zpow_mem haN r) (N.zpow_mem hcN t)
    have hb_eq : bx = by_ := by
      cases bx <;> cases by_
      · rfl
      · exfalso
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hg
        have hb_eq' : b = (a ^ rx * c ^ tx) * (a ^ ry * c ^ ty)⁻¹ := by
          calc b = (b * a ^ ry * c ^ ty) * (a ^ ry * c ^ ty)⁻¹ := by group
            _ = (a ^ rx * c ^ tx) * (a ^ ry * c ^ ty)⁻¹ := by rw [← hg]
        rw [hb_eq'] at hbN
        exact hbN (N.mul_mem (hmem_ac rx tx) (N.inv_mem (hmem_ac ry ty)))
      · exfalso
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hg
        have hb_eq' : b = (a ^ ry * c ^ ty) * (a ^ rx * c ^ tx)⁻¹ := by
          calc b = (b * a ^ rx * c ^ tx) * (a ^ rx * c ^ tx)⁻¹ := by group
            _ = (a ^ ry * c ^ ty) * (a ^ rx * c ^ tx)⁻¹ := by rw [hg]
        rw [hb_eq'] at hbN
        exact hbN (N.mul_mem (hmem_ac ry ty) (N.inv_mem (hmem_ac rx tx)))
      · rfl
    subst hs hb_eq
    have hg' : a ^ rx * c ^ tx = a ^ ry * c ^ ty := by
      have hg2 : (if bx then b else 1) * (a ^ rx * c ^ tx) =
                 (if bx then b else 1) * (a ^ ry * c ^ ty) := by
        simpa [mul_assoc] using hg
      exact mul_left_cancel hg2
    have hdiff : a ^ (rx - ry) = c ^ (ty - tx) := by
      calc a ^ (rx - ry) = a ^ rx * (a ^ ry)⁻¹ := by rw [zpow_sub]
        _ = (a ^ rx * c ^ tx) * (c ^ tx)⁻¹ * (a ^ ry)⁻¹ := by group
        _ = (a ^ ry * c ^ ty) * (c ^ tx)⁻¹ * (a ^ ry)⁻¹ := by rw [hg']
        _ = a ^ ry * (c ^ ty * (c ^ tx)⁻¹) * (a ^ ry)⁻¹ := by group
        _ = (c ^ ty * (c ^ tx)⁻¹) * a ^ ry * (a ^ ry)⁻¹ := by
            have h1 : Commute (a ^ ry) (c ^ ty * (c ^ tx)⁻¹) :=
              (hac.zpow_left ry).mul_right ((hac.zpow_left ry).zpow_right ty)
                |> fun _ => ((hac.zpow_left ry).zpow_right ty).mul_right
                   ((hac.zpow_left ry).zpow_right tx).inv_right
            rw [h1.eq]
        _ = c ^ ty * (c ^ tx)⁻¹ := by group
        _ = c ^ (ty - tx) := by rw [zpow_sub]
    have ht_eq : tx = ty := by
      by_contra hne
      have hcases : ty - tx = 1 ∨ ty - tx = -1 := by
        dsimp only at htx1 htx2 hty1 hty2; omega
      rcases hcases with h1 | h1
      · rw [h1, zpow_one] at hdiff
        exact hconj ⟨rx - ry, hdiff⟩
      · rw [h1, zpow_neg_one] at hdiff
        have hdiff' : c = a ^ (ry - rx) := by
          have := congrArg Inv.inv hdiff
          simpa [inv_inv, ← zpow_neg, neg_sub] using this.symm
        exact hconj ⟨ry - rx, hdiff'.symm⟩
    subst ht_eq
    rw [sub_self, zpow_zero] at hdiff
    have hr_eq : rx = ry := by
      by_contra hne
      have hnat : (a ^ (rx - ry).natAbs) = 1 := by
        cases hsign : rx - ry with
        | ofNat n =>
          have : (a ^ (n : ℤ)) = 1 := by rwa [hsign] at hdiff
          simpa using this
        | negSucc n =>
          have : (a ^ Int.negSucc n) = 1 := by rwa [hsign] at hdiff
          rw [zpow_negSucc, inv_eq_one] at this
          simpa using this
      have hdvd : orderOf a ∣ (rx - ry).natAbs := orderOf_dvd_of_pow_eq_one hnat
      have hpos : 0 < (rx - ry).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      have hle : orderOf a ≤ (rx - ry).natAbs := Nat.le_of_dvd hpos hdvd
      have habs : (rx - ry).natAbs ≤ 12 := by
        dsimp only at hrx1 hrx2 hry1 hry2; omega
      omega
    subst hr_eq; rfl
  let U : Bool → Bool × Q := fun d =>
    eval (if d then (false, false, -8, 0) else (false, false, 0, 0))
  let W : Fin 3 → ℕ → Bool × Q := fun e i =>
    eval (if h : i < 17 then rawLamp e ⟨i, h⟩ else (false, false, 0, 0))
  have hstep_adj : ∀ u v : Bool × Bool × ℤ × ℤ, lampEdge u v →
      (SimpleGraph.fromRel (fun p q : Bool × Q =>
        p.1 = false ∧ q.1 = true ∧ (q.2 = p.2 ∨ q.2 = a * p.2 ∨ q.2 = b * p.2))).Adj
        (eval u) (eval v) := by
    rintro ⟨su, bu, ru, tu⟩ ⟨sv, bv, rv, tv⟩ h
    rw [fromRel_adj]
    have hdir : ∀ (b1 b2 : Bool) (r1 t1 r2 t2 : ℤ),
        ((b2 = b1 ∧ r2 = r1 ∧ t2 = t1) ∨
         (b1 = false ∧ b2 = false ∧ r2 = r1 + 1 ∧ t2 = t1) ∨
         (b1 = true ∧ b2 = true ∧ r2 = r1 ∧ t2 = t1 + 1) ∨
         (b1 = false ∧ b2 = true ∧ r2 = r1 ∧ t2 = t1)) →
        let p := (if b1 then b else 1) * a ^ r1 * c ^ t1
        let q := (if b2 then b else 1) * a ^ r2 * c ^ t2
        q = p ∨ q = a * p ∨ q = b * p := by
      intro b1 b2 r1 t1 r2 t2 hd
      rcases hd with ⟨hb, hr, ht⟩ | ⟨hb1, hb2, hr, ht⟩ | ⟨hb1, hb2, hr, ht⟩ | ⟨hb1, hb2, hr, ht⟩
      · left; subst hb; rw [hr, ht]
      · right; left; subst hb1 hb2; rw [hr, ht]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [add_comm r1 1, zpow_one_add, mul_assoc]
      · right; left; subst hb1 hb2; rw [hr, ht]
        simp only [↓reduceIte]
        have habc : a * b = b * c := by simp [c, mul_assoc]
        have hcomm_ar : c * a ^ r1 = a ^ r1 * c := (hac.zpow_left r1).symm.eq
        calc b * a ^ r1 * c ^ (t1 + 1)
            = b * a ^ r1 * (c * c ^ t1) := by rw [add_comm t1 1, zpow_one_add]
          _ = b * (a ^ r1 * c) * c ^ t1 := by group
          _ = b * (c * a ^ r1) * c ^ t1 := by rw [hcomm_ar]
          _ = (b * c) * a ^ r1 * c ^ t1 := by group
          _ = (a * b) * a ^ r1 * c ^ t1 := by rw [habc]
          _ = a * (b * a ^ r1 * c ^ t1) := by group
      · right; right; subst hb1 hb2; rw [hr, ht]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_assoc]
    rcases h with ⟨rfl, rfl, hd⟩ | ⟨rfl, rfl, hd⟩
    · refine ⟨by intro heq; exact Bool.noConfusion (congrArg Prod.fst heq), Or.inl ⟨rfl, rfl, hdir _ _ _ _ _ _ hd⟩⟩
    · refine ⟨by intro heq; exact Bool.noConfusion (congrArg Prod.fst heq), Or.inr ⟨rfl, rfl, hdir _ _ _ _ _ _ hd⟩⟩
  refine ⟨U, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d1 d2 h
    cases d1 <;> cases d2
    · rfl
    · exfalso
      have := heval_inj (false, false, 0, 0) (false, false, -8, 0)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h
      simp at this
    · exfalso
      have := heval_inj (false, false, -8, 0) (false, false, 0, 0)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h
      simp at this
    · rfl
  · intro e; fin_cases e <;> rfl
  · intro e; fin_cases e <;> rfl
  · intro e i hi
    have hi16 : i < 16 := hi
    have hi17 : i < 17 := by omega
    have hi17' : i + 1 < 17 := by omega
    have hW1 : W e i = eval (rawLamp e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    have hW2 : W e (i + 1) = eval (rawLamp e ⟨i + 1, hi17'⟩) := by dsimp only [W]; rw [dif_pos hi17']
    rw [hW1, hW2]
    exact hstep_adj _ _ (rawLamp_step_dec e ⟨i, hi16⟩)
  · intro e i h0 hi d heq
    have hi17 : i < 17 := by omega
    have hb := rawLamp_box e ⟨i, hi17⟩
    have ha := rawLamp_away_dec e ⟨i, hi17⟩ h0 hi
    have hWe : W e i = eval (rawLamp e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    rw [hWe] at heq
    cases d
    · exact ha.1 (heval_inj (rawLamp e ⟨i, hi17⟩) (false, false, 0, 0)
        hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (by decide) (by decide) (by decide) (by decide) heq)
    · exact ha.2 (heval_inj (rawLamp e ⟨i, hi17⟩) (false, false, -8, 0)
        hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (by decide) (by decide) (by decide) (by decide) heq)
  · intro e i h0 hi d j hj0 hj heq
    have hi17 : i < 17 := by omega
    have hj17 : j < 17 := by omega
    have hbi := rawLamp_box e ⟨i, hi17⟩
    have hbj := rawLamp_box d ⟨j, hj17⟩
    have hWe : W e i = eval (rawLamp e ⟨i, hi17⟩) := by dsimp only [W]; rw [dif_pos hi17]
    have hWd : W d j = eval (rawLamp d ⟨j, hj17⟩) := by dsimp only [W]; rw [dif_pos hj17]
    rw [hWe, hWd] at heq
    have hraw := heval_inj (rawLamp e ⟨i, hi17⟩) (rawLamp d ⟨j, hj17⟩)
      hbi.1 hbi.2.1 hbi.2.2.1 hbi.2.2.2 hbj.1 hbj.2.1 hbj.2.2.1 hbj.2.2.2 heq
    obtain ⟨hed, hij⟩ := rawLamp_sep_dec e d ⟨i, hi17⟩ ⟨j, hj17⟩ h0 hi hj0 hj hraw
    exact ⟨hed, congrArg Fin.val hij⟩

private lemma frobenius_barbell_16 {Q : Type} [Group Q] [Fintype Q]
    (a b : Q) (N : Subgroup Q) [N.Normal]
    (hN_comm : ∀ u ∈ N, ∀ v ∈ N, Commute u v)
    (hcase : (a ∈ N ∧ b ∉ N ∧ 13 ≤ orderOf a ∧ b⁻¹ * a * b ∉ Subgroup.zpowers a) ∨
             (b ∈ N ∧ a ∉ N ∧ 13 ≤ orderOf b ∧ a⁻¹ * b * a ∉ Subgroup.zpowers b) ∨
             (a⁻¹ * b ∈ N ∧ a ∉ N ∧ 13 ≤ orderOf (a⁻¹ * b) ∧
                a * (a⁻¹ * b) * a⁻¹ ∉ Subgroup.zpowers (a⁻¹ * b))) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
      (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i + 1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j) := by
  rcases hcase with ⟨haN, hbN, hord, hconj⟩ | ⟨hbN, haN, hord, hconj⟩ | ⟨habN, haN, hord, hconj⟩
  · obtain ⟨U, W, hU, h0, h1, hedge, haway, hsep⟩ :=
      frobenius_barbell_16_core a b N hN_comm haN hbN hord hconj
    exact ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, 4, false, U, W,
      Function.surjective_id, by decide, by decide, fun _ => by decide,
      hU, h0, h1, hedge, haway, hsep⟩
  · obtain ⟨U, W, hU, h0, h1, hedge, haway, hsep⟩ :=
      frobenius_barbell_16_core b a N hN_comm hbN haN hord hconj
    refine ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, 4, false, U, W,
      Function.surjective_id, by decide, by decide, fun _ => by decide,
      hU, h0, h1, ?_, haway, hsep⟩
    intro e i hi
    have h := hedge e i hi
    rw [fromRel_adj] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨h1, h2, h3 | h3 | h3⟩ | ⟨h1, h2, h3 | h3 | h3⟩
    · exact Or.inl ⟨h1, h2, Or.inl h3⟩
    · exact Or.inl ⟨h1, h2, Or.inr (Or.inr h3)⟩
    · exact Or.inl ⟨h1, h2, Or.inr (Or.inl h3)⟩
    · exact Or.inr ⟨h1, h2, Or.inl h3⟩
    · exact Or.inr ⟨h1, h2, Or.inr (Or.inr h3)⟩
    · exact Or.inr ⟨h1, h2, Or.inr (Or.inl h3)⟩
  · have ha_invN : a⁻¹ ∉ N := fun h => haN (by simpa using N.inv_mem h)
    have hconj' : (a⁻¹)⁻¹ * (a⁻¹ * b) * a⁻¹ ∉ Subgroup.zpowers (a⁻¹ * b) := by
      simpa [inv_inv] using hconj
    obtain ⟨U0, W0, hU, h0, h1, hedge, haway, hsep⟩ :=
      frobenius_barbell_16_core (a⁻¹ * b) a⁻¹ N hN_comm habN ha_invN hord hconj'
    let shift : Bool × Q → Bool × Q := fun p => (p.1, if p.1 then a * p.2 else p.2)
    have hshift_inj : Function.Injective shift := by
      rintro ⟨s1, g1⟩ ⟨s2, g2⟩ h
      have hs : s1 = s2 := congrArg Prod.fst h
      subst hs
      have hg := congrArg Prod.snd h
      cases s1
      · exact Prod.ext rfl hg
      · exact Prod.ext rfl (mul_left_cancel hg)
    let U : Bool → Bool × Q := fun c => shift (U0 c)
    let W : Fin 3 → ℕ → Bool × Q := fun e i => shift (W0 e i)
    refine ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, 4, false, U, W,
      Function.surjective_id, by decide, by decide, fun _ => by decide,
      hshift_inj.comp hU, fun e => congrArg shift (h0 e), fun e => congrArg shift (h1 e),
      ?_, fun e i h0i hi c hc => haway e i h0i hi c (hshift_inj hc),
      fun e i h0i hi d j hj0 hj heq => hsep e i h0i hi d j hj0 hj (hshift_inj heq)⟩
    intro e i hi
    have h := hedge e i hi
    rw [fromRel_adj] at h ⊢
    refine ⟨fun heq => h.1 (hshift_inj heq), ?_⟩
    have hdir : ∀ p q : Bool × Q,
        p.1 = false → q.1 = true →
        (q.2 = p.2 ∨ q.2 = (a⁻¹ * b) * p.2 ∨ q.2 = a⁻¹ * p.2) →
        (shift p).1 = false ∧ (shift q).1 = true ∧
          ((shift q).2 = (shift p).2 ∨ (shift q).2 = a * (shift p).2 ∨ (shift q).2 = b * (shift p).2) := by
      intro p q hp hq hrel
      refine ⟨hp, hq, ?_⟩
      simp only [shift, hp, hq, Bool.false_eq_true, ↓reduceIte]
      rcases hrel with hr | hr | hr
      · right; left; rw [hr]
      · right; right; rw [hr]; group
      · left; rw [hr]; group
    rcases h.2 with ⟨hp, hq, hr⟩ | ⟨hq, hp, hr⟩
    · exact Or.inl (hdir _ _ hp hq hr)
    · exact Or.inr (hdir _ _ hq hp hr)


/-- Residual cyclic-quotient regime with three distinct marks in `Q ⧸ N` and `|Q ⧸ N| ≥ 5`. -/
def H1 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ (N : Subgroup Q) (_ : N.Normal), N ≠ ⊥ ∧ (∀ u ∈ N, ∀ v ∈ N, Commute u v) ∧
      IsCyclic (Q ⧸ N) ∧ 5 ≤ Nat.card (Q ⧸ N) ∧ a ∉ N ∧ b ∉ N ∧ a⁻¹ * b ∉ N) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ¬ ((10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (10 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ¬ ((QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹ ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ 2) ∧
      6 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

/-- Residual Frobenius/collapsed-mark cyclic-quotient regime: at least one of `a, b, a⁻¹ * b`
lies in `N`, and it fails the universal lamplighter 16-barbell condition (so either its order
is `≤ 11` or its conjugate lies in its own cyclic subgroup). -/
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
    Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
    (∃ (N : Subgroup Q) (_ : N.Normal), N ≠ ⊥ ∧ (∀ u ∈ N, ∀ v ∈ N, Commute u v) ∧
      IsCyclic (Q ⧸ N) ∧ (a ∈ N ∨ b ∈ N ∨ a⁻¹ * b ∈ N) ∧
      ¬ ((a ∈ N ∧ b ∉ N ∧ 13 ≤ orderOf a ∧ b⁻¹ * a * b ∉ Subgroup.zpowers a) ∨
         (b ∈ N ∧ a ∉ N ∧ 13 ≤ orderOf b ∧ a⁻¹ * b * a ∉ Subgroup.zpowers b) ∨
         (a⁻¹ * b ∈ N ∧ a ∉ N ∧ 13 ≤ orderOf (a⁻¹ * b) ∧
            a * (a⁻¹ * b) * a⁻¹ ∉ Subgroup.zpowers (a⁻¹ * b)))) →
    (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
    ¬ ((10 ≤ orderOf (QuotientGroup.mk' (commutator Q) a) ∧
      QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) ∨
     (10 ≤ orderOf (QuotientGroup.mk' (commutator Q) b) ∧
      QuotientGroup.mk' (commutator Q) a ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) b))) →
    ¬ ((QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a)⁻¹ ∨
        QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ 2) ∧
      6 ≤ orderOf (QuotientGroup.mk' (commutator Q) a)) →
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 1 ≤ l ∧ l ≤ 4 ∧ (θ = false → 2 ≤ l) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = f a * u.2 ∨ v.2 = f b * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro h1 h2 Q _ _ a b hgen hodd hnc hexN hmin hR1 hR2
  obtain ⟨N, hN_norm, hN_ne, hN_comm⟩ := hexN
  haveI : N.Normal := hN_norm
  by_cases hcyc : IsCyclic (Q ⧸ N)
  · by_cases hcol : a ∈ N ∨ b ∈ N ∨ a⁻¹ * b ∈ N
    · by_cases hlamp :
          (a ∈ N ∧ b ∉ N ∧ 13 ≤ orderOf a ∧ b⁻¹ * a * b ∉ Subgroup.zpowers a) ∨
          (b ∈ N ∧ a ∉ N ∧ 13 ≤ orderOf b ∧ a⁻¹ * b * a ∉ Subgroup.zpowers b) ∨
          (a⁻¹ * b ∈ N ∧ a ∉ N ∧ 13 ≤ orderOf (a⁻¹ * b) ∧
            a * (a⁻¹ * b) * a⁻¹ ∉ Subgroup.zpowers (a⁻¹ * b))
      · exact frobenius_barbell_16 a b N hN_comm hlamp
      · exact h2 Q a b hgen hodd hnc ⟨N, hN_norm, hN_ne, hN_comm, hcyc, hcol, hlamp⟩ hmin hR1 hR2
    · push Not at hcol
      have hoddQ : Odd (Nat.card (Q ⧸ N)) :=
        hodd.of_dvd_nat (Subgroup.card_dvd_of_surjective (QuotientGroup.mk' N)
          (QuotientGroup.mk'_surjective N))
      have hcard_ge3 : 3 ≤ Nat.card (Q ⧸ N) := by
        have hfa1 : QuotientGroup.mk' N a ≠ 1 := fun h => hcol.1 ((QuotientGroup.eq_one_iff a).mp h)
        have hfb1 : QuotientGroup.mk' N b ≠ 1 := fun h => hcol.2.1 ((QuotientGroup.eq_one_iff b).mp h)
        have hfab : QuotientGroup.mk' N a ≠ QuotientGroup.mk' N b := fun h =>
          hcol.2.2 ((QuotientGroup.eq_one_iff (a⁻¹ * b)).mp (by
            change QuotientGroup.mk' N (a⁻¹ * b) = 1; rw [map_mul, map_inv, h, inv_mul_cancel]))
        let S : Finset (Q ⧸ N) := {1, QuotientGroup.mk' N a, QuotientGroup.mk' N b}
        have hScard : S.card = 3 := by
          have h1 : (1 : Q ⧸ N) ∉ ({QuotientGroup.mk' N a, QuotientGroup.mk' N b} : Finset (Q ⧸ N)) := by
            intro h; rcases Finset.mem_insert.mp h with h | h
            · exact hfa1 h.symm
            · exact hfb1 (Finset.mem_singleton.mp h).symm
          have h2 : QuotientGroup.mk' N a ∉ ({QuotientGroup.mk' N b} : Finset (Q ⧸ N)) := by
            intro h; exact hfab (Finset.mem_singleton.mp h)
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
        rw [Nat.card_eq_fintype_card, ← hScard]
        exact Finset.card_le_univ S
      by_cases h3 : Nat.card (Q ⧸ N) = 3
      · exact cyclic_card3_theta N h3 hcol.1 hcol.2.1 hcol.2.2
      · have h5 : 5 ≤ Nat.card (Q ⧸ N) := by
          rcases hoddQ with ⟨k, hk⟩
          omega
        exact h1 Q a b hgen hodd hnc ⟨N, hN_norm, hN_ne, hN_comm, hcyc, h5, hcol.1, hcol.2.1, hcol.2.2⟩
          hmin hR1 hR2
  · have hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ N := hmin N hN_norm hN_ne
    obtain ⟨p, hp, hodd_p, f0, hf0_surj, hfa0, hfb0⟩ :=
      noncyclic_quotient_surj_zmod_prod hgen hodd N hcomm_mem hcyc
    obtain ⟨A, gA, fA, g, l, U, W, hg_surj, hl1, hl4, _, hU_inj, hW0, hW1, hW_edge, hW_away, hW_sep⟩ :=
      theta_for_odd_prime p hp hodd_p
    let f : Q →* A := g.comp f0
    have hf_surj : Function.Surjective f := hg_surj.comp hf0_surj
    refine ⟨A, gA, fA, f, l, true, U, W, hf_surj, hl1, hl4, fun h => Bool.noConfusion h, hU_inj,
      ?_, ?_, ?_, hW_away, hW_sep⟩
    · intro e; fin_cases e <;> exact hW0 _
    · intro e; fin_cases e <;> exact hW1 _
    · intro e i hi
      have h' := hW_edge e i hi
      simpa only [f, MonoidHom.comp_apply, hfa0, hfb0] using h'

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
