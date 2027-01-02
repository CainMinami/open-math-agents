import OMAStatements.S_mo_359217_c2

namespace OMA.P_mo_359217_c2

open OMA.S_mo_359217_c2

private lemma countMod_eq_zmod {m : ℕ} [NeZero m] [DecidablePred fun x : ZMod m => IsUnit (x ^ 2 + 1)] :
    countMod m = (Finset.univ.filter fun x : ZMod m => IsUnit (x ^ 2 + 1)).card := by
  unfold countMod
  refine Finset.card_bij (fun n _ => (n : ZMod m)) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hn ⊢
    have h1 : ((n ^ 2 + 1 : ℕ) : ZMod m) = (n : ZMod m) ^ 2 + 1 := by push_cast; rfl
    rw [← h1]
    exact (ZMod.isUnit_iff_coprime (n ^ 2 + 1) m).mpr hn.2
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
    have := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hn₁.1, ZMod.val_natCast_of_lt hn₂.1] at this
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨x.val_lt, ?_⟩
    rw [← ZMod.isUnit_iff_coprime]
    simpa [ZMod.natCast_zmod_val] using hx

private lemma countMod_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    countMod (a * b) = countMod a * countMod b := by
  classical
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [countMod_eq_zmod, countMod_eq_zmod, countMod_eq_zmod,
    ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
    have hu : IsUnit (e (x ^ 2 + 1)) := hx.map e.toRingHom
    rw [map_add, map_pow, map_one] at hu
    exact Prod.isUnit_iff.mp hu
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hu : IsUnit ((p.1 ^ 2 + 1, p.2 ^ 2 + 1) : ZMod a × ZMod b) :=
      Prod.isUnit_iff.mpr hp
    have hu' : IsUnit (e.symm (p.1 ^ 2 + 1, p.2 ^ 2 + 1)) := hu.map e.symm.toRingHom
    have hmap : e.symm (p.1 ^ 2 + 1, p.2 ^ 2 + 1) = (e.symm p) ^ 2 + 1 := by
      apply e.injective
      rw [e.apply_symm_apply, map_add, map_pow, map_one, e.apply_symm_apply]
      rfl
    rwa [← hmap]

private lemma countMod_prime {p : ℕ} (hp : p.Prime) :
    countMod p = if p = 2 then 1 else if p % 4 = 3 then p else p - 2 := by
  classical
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos rfl]
    decide
  · rw [if_neg hp2]
    have : Fact p.Prime := ⟨hp⟩
    rw [countMod_eq_zmod]
    have hunit : ∀ x : ZMod p, IsUnit (x ^ 2 + 1) ↔ x ^ 2 ≠ -1 := by
      intro x
      rw [isUnit_iff_ne_zero]
      constructor <;> intro h h'
      · apply h; linear_combination h'
      · apply h; linear_combination h'
    by_cases hmod : p % 4 = 3
    · rw [if_pos hmod]
      have hno : ∀ x : ZMod p, x ^ 2 ≠ -1 := by
        intro x hx
        have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨x, by simpa [sq] using hx.symm⟩
        exact hne3 hmod
      have hall : (Finset.univ.filter fun x : ZMod p => IsUnit (x ^ 2 + 1)) = Finset.univ := by
        ext x
        rw [Finset.mem_filter]
        exact ⟨fun h => h.1, fun h => ⟨h, (hunit x).mpr (hno x)⟩⟩
      rw [hall, Finset.card_univ, ZMod.card]
    · rw [if_neg hmod]
      obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hmod
      have hr2 : r ^ 2 = -1 := by simpa [sq] using hr.symm
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hr2
        exact neg_ne_zero.mpr one_ne_zero hr2.symm
      have hne : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by
          calc (2 : ZMod p) * r = r + r := by ring
            _ = r + (-r) := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel r
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
          have := Nat.le_of_dvd (by omega) hdvd
          have := hp.two_le
          omega
        exact hr0 ((mul_eq_zero.mp h2r).resolve_left h2ne)
      have hcompl : (Finset.univ.filter fun x : ZMod p => IsUnit (x ^ 2 + 1)) =
          Finset.univ \ {r, -r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or, hunit]
        rw [← hr2, ne_eq, sq_eq_sq_iff_eq_or_eq_neg, not_or]
      rw [hcompl, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, ZMod.card, Finset.card_pair hne]

private lemma countMod_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    countMod (∏ p ∈ S, p) = ∏ p ∈ S, countMod p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [countMod]
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS_prime q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hS_prime q hq)).mpr (fun h => hp (h ▸ hq))
    rw [countMod_mul hp_prime.pos hprod_pos hcop, ih hS_prime]

private lemma countMod_primorial (q : ℕ) : countMod (primorial q) = formula q := by
  unfold primorial formula
  rw [countMod_prod_primes _ (fun p hp => (Finset.mem_filter.mp hp).2)]
  set P := (Finset.range (q + 1)).filter Nat.Prime
  have hterm : ∀ p ∈ P, countMod p = if p = 2 then 1 else if p % 4 = 3 then p else p - 2 :=
    fun p hp => countMod_prime (Finset.mem_filter.mp hp).2
  rw [Finset.prod_congr rfl hterm]
  have hpart : ∏ p ∈ P, (if p = 2 then 1 else if p % 4 = 3 then p else p - 2) =
      (∏ p ∈ P.filter (fun p => p % 4 = 3), p) *
      (∏ p ∈ P.filter (fun p => p % 4 = 1), (p - 2)) := by
    have h1 : P.filter (fun p => p % 4 = 3) =
        (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 3) := by
      ext p; simp [P, and_assoc]
    have h2 : P.filter (fun p => p % 4 = 1) =
        (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 1) := by
      ext p; simp [P, and_assoc]
    have hdisj : Disjoint (P.filter (fun p => p % 4 = 3)) (P.filter (fun p => p % 4 = 1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h3 h1'; omega
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p % 4 = 3)]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : p % 4 = 3 := (Finset.mem_filter.mp hp).2
      rw [if_neg (by omega), if_pos hp3]
    · rw [← Finset.prod_filter_mul_prod_filter_not (P.filter (fun p => ¬ p % 4 = 3))
        (fun p => p % 4 = 1)]
      have hleft : (P.filter (fun p => ¬ p % 4 = 3)).filter (fun p => p % 4 = 1) =
          P.filter (fun p => p % 4 = 1) := by
        ext p; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨hp, _⟩, h1'⟩; exact ⟨hp, h1'⟩
        · rintro ⟨hp, h1'⟩; exact ⟨⟨hp, by omega⟩, h1'⟩
      have hright : ∏ p ∈ (P.filter (fun p => ¬ p % 4 = 3)).filter (fun p => ¬ p % 4 = 1),
          (if p = 2 then 1 else if p % 4 = 3 then p else p - 2) = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        simp only [Finset.mem_filter, P] at hp
        have hp2 : p = 2 := by
          rcases hp.1.1.2.eq_two_or_odd with rfl | hodd
          · rfl
          · omega
        rw [if_pos hp2]
      rw [hleft, hright, mul_one]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : p % 4 = 1 := (Finset.mem_filter.mp hp).2
      rw [if_neg (by omega), if_neg (by omega)]
  rw [hpart]
  congr 1
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp [P, and_assoc]
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp [P, and_assoc]

private lemma N_lt_formula (q : ℕ) (hq : 3 ≤ q) : N q < formula q := by
  rw [← countMod_primorial q]
  set P := primorial q
  have hP6 : 6 ≤ P := by
    have h2 : 2 ∈ (Finset.range (q + 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, Nat.prime_two⟩
    have h3 : 3 ∈ (Finset.range (q + 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, Nat.prime_three⟩
    have hsub : ({2, 3} : Finset ℕ) ⊆ (Finset.range (q + 1)).filter Nat.Prime := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hdvd : (∏ p ∈ ({2, 3} : Finset ℕ), p) ∣ P := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have h6 : ∏ p ∈ ({2, 3} : Finset ℕ), p = 6 := by decide
    rw [h6] at hdvd
    have hPpos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    exact Nat.le_of_dvd hPpos hdvd
  have hsub : (Finset.range (P + 1)).filter
      (fun n => Nat.Coprime (n ^ 2 + 1) P ∧ n ^ 2 + 1 ≤ P) ⊆
      (Finset.range P).filter (fun n => Nat.Coprime (n ^ 2 + 1) P) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨?_, hn.2.1⟩
    nlinarith
  have hform_ge : 3 ≤ formula q := by
    unfold formula
    have h3mem : 3 ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 3) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_three, by norm_num⟩
    have hprod3 : 3 ≤ ∏ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 3), p := by
      have hdvd := Finset.dvd_prod_of_mem id h3mem
      have hpos : 0 < ∏ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 3), p :=
        Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
      exact Nat.le_of_dvd hpos hdvd
    have hprod1 : 1 ≤ ∏ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 1), (p - 2) := by
      refine Finset.one_le_prod' fun p hp => ?_
      have hp' := (Finset.mem_filter.mp hp).2
      have := hp'.1.two_le
      omega
    nlinarith
  have hcount_ge : 3 ≤ countMod P := by rw [countMod_primorial q]; exact hform_ge
  have hex : ∃ n ∈ (Finset.range P).filter (fun n => Nat.Coprime (n ^ 2 + 1) P),
      ¬ (n ^ 2 + 1 ≤ P) := by
    have hne : ((Finset.range P).filter (fun n => Nat.Coprime (n ^ 2 + 1) P) \ {0}).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hle : countMod P ≤ 1 := by
        unfold countMod
        have hsub0 : (Finset.range P).filter (fun n => Nat.Coprime (n ^ 2 + 1) P) ⊆ {0} :=
          Finset.sdiff_eq_empty_iff_subset.mp hempty
        exact (Finset.card_le_card hsub0).trans (by simp)
      omega
    rcases hne with ⟨n, hn⟩
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range,
      Finset.mem_singleton] at hn
    by_cases hbig : P < n ^ 2 + 1
    · exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn.1.1, hn.1.2⟩, by omega⟩
    · refine ⟨P - n, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        have hcong : (((P - n) ^ 2 + 1 : ℕ) : ℤ) ≡ ((n ^ 2 + 1 : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨(2 * (n : ℤ) - (P : ℤ)), ?_⟩
          push_cast
          rw [Nat.cast_sub (le_of_lt hn.1.1)]
          ring
        have hnat : (P - n) ^ 2 + 1 ≡ n ^ 2 + 1 [MOD P] := Int.natCast_modEq_iff.mp hcong
        rw [Nat.Coprime, hnat.gcd_eq]
        exact hn.1.2
      · intro hle
        have h1 : (P - n) ^ 2 + n ^ 2 + 2 ≤ 2 * P := by omega
        have h2 : ((P : ℤ) - (n : ℤ)) ^ 2 + (n : ℤ) ^ 2 + 2 ≤ 2 * (P : ℤ) := by
          zify [le_of_lt hn.1.1] at h1
          exact h1
        have h3 : (6 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP6
        nlinarith [sq_nonneg ((P : ℤ) - 2 * (n : ℤ))]
  rcases hex with ⟨w, hw_mem, hw_not⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
  intro heq
  have hw' := heq ▸ hw_mem
  exact hw_not (Finset.mem_filter.mp hw').2.2

theorem main :
    (∀ q : ℕ, countMod (primorial q) = formula q) ∧
    (∀ q : ℕ, 3 ≤ q → N q < formula q) :=
  ⟨countMod_primorial, N_lt_formula⟩

end OMA.P_mo_359217_c2

theorem OMA.solution : type_of% @OMA.S_mo_359217_c2.main :=
  OMA.P_mo_359217_c2.main
