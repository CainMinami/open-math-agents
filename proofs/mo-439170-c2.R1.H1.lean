import OMAReductions.R_mo_439170_c2_R1

-- Proof of mo-439170-c2.R1.H1: unbounded simplex dimension in the odd-prime-support complex.
-- Uses Bezout + CRT over n distinct odd primes, absorbing extraneous odd prime divisors into a common core B.
-- Credit: @tanaeem-moosa

namespace OMA.R_mo_439170_c2_R1_H1

open OMA.S_mo_439170_c2

private lemma P_mul (a b : ℤ) : P (a * b) = P a ∪ P b := by
  ext p
  simp only [P, Set.mem_ofPred_eq, Set.mem_union]
  have hp : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property.1
  exact ⟨fun h => hp.dvd_or_dvd h, fun h => h.elim (dvd_mul_of_dvd_left · b) (dvd_mul_of_dvd_right · a)⟩

private lemma P_prime (q : OddPrime) : P (q.val : ℤ) = {q} := by
  ext p
  simp only [P, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have hd : p.val ∣ q.val := by exact_mod_cast h
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property.1 q.property.1).mp hd)
  · rintro rfl; exact dvd_refl _

private lemma P_prod_primes (B : Finset OddPrime) :
    P (∏ p ∈ B, (p.val : ℤ)) = (B : Set OddPrime) := by
  induction B using Finset.cons_induction with
  | empty =>
    ext p
    simp only [Finset.prod_empty, P, Set.mem_ofPred_eq, Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
    intro h
    have hd : p.val ∣ 1 := by exact_mod_cast h
    have := Nat.le_of_dvd one_pos hd
    have := p.property.2
    omega
  | cons a s ha ih =>
    rw [Finset.prod_cons, P_mul, P_prime, ih, Finset.coe_cons, Set.singleton_union]

private lemma P_finite_of_ne_zero {x : ℤ} (hx : x ≠ 0) : (P x).Finite := by
  have hsub : P x ⊆ {p : OddPrime | p.val ≤ x.natAbs} := by
    intro p hp
    have hd : p.val ∣ x.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr hp
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd
  have hfin : ({p : OddPrime | p.val ≤ x.natAbs}).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    exact (Set.finite_Iic x.natAbs).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp)
  exact hfin.subset hsub

private lemma exists_distinct_oddPrimes (n : ℕ) :
    ∃ q : Fin n → OddPrime, Function.Injective q := by
  have hinf : Infinite OddPrime := by
    have : Set.Infinite {p : ℕ | p.Prime ∧ 2 < p} :=
      (Nat.infinite_setOfPred_prime.sdiff (Set.finite_Iic 2)).mono fun p hp =>
        ⟨hp.1, lt_of_not_ge (fun h => hp.2 h)⟩
    exact Set.infinite_coe_iff.mpr this
  let emb : ℕ ↪ OddPrime := Infinite.natEmbedding OddPrime
  exact ⟨fun i => emb i.val, fun a b h => Fin.ext (emb.injective h)⟩

private lemma crt_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (m : ι → ℕ) (r : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    (hpos : ∀ i ∈ s, 0 < m i) :
    ∃ t : ℕ, ∀ i ∈ s, t ≡ r i [MOD m i] := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s ha ih =>
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j) :=
      fun i hi j hj hij => hcop i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij
    have hpos_s : ∀ i ∈ s, 0 < m i := fun i hi => hpos i (Finset.mem_cons_of_mem hi)
    obtain ⟨t₀, ht₀⟩ := ih hcop_s hpos_s
    let M : ℕ := ∏ i ∈ s, m i
    have hM_cop : Nat.Coprime (m a) M := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      exact hcop a (Finset.mem_cons_self a s) i (Finset.mem_cons_of_mem hi) (fun h => ha (h ▸ hi))
    let sol := Nat.chineseRemainder hM_cop (r a) t₀
    refine ⟨sol.val, fun i hi => ?_⟩
    rcases Finset.mem_cons.mp hi with rfl | his
    · exact sol.property.1
    · have hdiv : m i ∣ M := Finset.dvd_prod_of_mem m his
      exact (sol.property.2.of_dvd hdiv).trans (ht₀ i his)

private lemma exists_triple_witness {n : ℕ} (q : Fin n → OddPrime) (hq : Function.Injective q)
    (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ x + y = (q k).val ∧
      (∀ l : Fin n, ((q l).val : ℤ) ∣ x ↔ l = i) ∧
      (∀ l : Fin n, ((q l).val : ℤ) ∣ y ↔ l = j) := by
  have hpi := (q i).property.1
  have hpj := (q j).property.1
  have hne_ij : (q i).val ≠ (q j).val := fun h => hij (hq (Subtype.ext h))
  have hcop_ij : IsCoprime ((q i).val : ℤ) ((q j).val : ℤ) :=
    (Nat.coprime_primes hpi hpj |>.mpr hne_ij).isCoprime
  obtain ⟨u₁, v₁, huv₁⟩ := hcop_ij
  let u₀ : ℤ := u₁ * (q k).val
  let v₀ : ℤ := v₁ * (q k).val
  have huv₀ : (q i).val * u₀ + (q j).val * v₀ = (q k).val := by
    dsimp [u₀, v₀]; linear_combination (q k).val * huv₁
  have havoid : ∀ l : Fin n, ∃ r : ℕ,
      (l ≠ i → l ≠ j → ¬ ((q l).val : ℤ) ∣ u₀ + (r : ℤ) * (q j).val) ∧
      (l ≠ i → l ≠ j → ¬ ((q l).val : ℤ) ∣ v₀ - (r : ℤ) * (q i).val) := by
    intro l
    by_cases hli : l = i
    · exact ⟨0, fun h => absurd hli h, fun h => absurd hli h⟩
    by_cases hlj : l = j
    · exact ⟨0, fun _ h => absurd hlj h, fun _ h => absurd hlj h⟩
    haveI : Fact (q l).val.Prime := ⟨(q l).property.1⟩
    have hql_gt : 2 < (q l).val := (q l).property.2
    have hne_li : (q l).val ≠ (q i).val := fun h => hli (hq (Subtype.ext h))
    have hne_lj : (q l).val ≠ (q j).val := fun h => hlj (hq (Subtype.ext h))
    have hqj_nz : ((q j).val : ZMod (q l).val) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hne_lj ((Nat.prime_dvd_prime_iff_eq (q l).property.1 hpj).mp hd)
    have hqi_nz : ((q i).val : ZMod (q l).val) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hne_li ((Nat.prime_dvd_prime_iff_eq (q l).property.1 hpi).mp hd)
    let bad1 : ZMod (q l).val := -(u₀ : ZMod (q l).val) * ((q j).val : ZMod (q l).val)⁻¹
    let bad2 : ZMod (q l).val := (v₀ : ZMod (q l).val) * ((q i).val : ZMod (q l).val)⁻¹
    have hcard_lt : ({bad1, bad2} : Finset (ZMod (q l).val)).card <
        (Finset.univ : Finset (ZMod (q l).val)).card := by
      have h1 : ({bad1, bad2} : Finset (ZMod (q l).val)).card ≤ 2 := Finset.card_le_two
      have h2 : (Finset.univ : Finset (ZMod (q l).val)).card = (q l).val := by
        rw [Finset.card_univ, ZMod.card]
      omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    refine ⟨z.val, ?_, ?_⟩
    · intro _ _ hd
      have hz0 : ((u₀ + (z.val : ℤ) * (q j).val : ℤ) : ZMod (q l).val) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      push_cast at hz0
      have hzeq : (z.val : ZMod (q l).val) = z := ZMod.natCast_zmod_val z
      rw [hzeq] at hz0
      apply hz.1
      have : z * ((q j).val : ZMod (q l).val) = -(u₀ : ZMod (q l).val) := eq_neg_of_add_eq_zero_right hz0
      calc z = z * ((q j).val : ZMod (q l).val) * ((q j).val : ZMod (q l).val)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hqj_nz, mul_one]
        _ = bad1 := by rw [this]
    · intro _ _ hd
      have hz0 : ((v₀ - (z.val : ℤ) * (q i).val : ℤ) : ZMod (q l).val) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      push_cast at hz0
      have hzeq : (z.val : ZMod (q l).val) = z := ZMod.natCast_zmod_val z
      rw [hzeq] at hz0
      apply hz.2
      have : z * ((q i).val : ZMod (q l).val) = (v₀ : ZMod (q l).val) := (sub_eq_zero.mp hz0).symm
      calc z = z * ((q i).val : ZMod (q l).val) * ((q i).val : ZMod (q l).val)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hqi_nz, mul_one]
        _ = bad2 := by rw [this]
  choose r hr1 hr2 using havoid
  obtain ⟨t, ht⟩ := crt_finset Finset.univ (fun l => (q l).val) r
    (fun a _ b _ hab => (Nat.coprime_primes (q a).property.1 (q b).property.1).mpr
      (fun h => hab (hq (Subtype.ext h))))
    (fun a _ => (q a).property.1.pos)
  let u : ℤ := u₀ + (t : ℤ) * (q j).val
  let v : ℤ := v₀ - (t : ℤ) * (q i).val
  let x : ℤ := (q i).val * u
  let y : ℤ := (q j).val * v
  have hsum : x + y = (q k).val := by
    dsimp [x, y, u, v]; linarith [huv₀]
  have hmod : ∀ l : Fin n, ((q l).val : ℤ) ∣ (t : ℤ) - (r l : ℤ) := by
    intro l
    have hml := ht l (Finset.mem_univ l)
    have : ((t : ℤ) : ZMod (q l).val) = ((r l : ℤ) : ZMod (q l).val) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff t (r l) (q l).val).mpr hml
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [sub_eq_zero]; exact_mod_cast this)
  have hdu : ∀ l : Fin n, ((q l).val : ℤ) ∣ u ↔ ((q l).val : ℤ) ∣ u₀ + (r l : ℤ) * (q j).val := by
    intro l
    have hdiff : u - (u₀ + (r l : ℤ) * (q j).val) = ((t : ℤ) - (r l : ℤ)) * (q j).val := by
      dsimp [u]; ring
    have hd : ((q l).val : ℤ) ∣ u - (u₀ + (r l : ℤ) * (q j).val) := by
      rw [hdiff]; exact dvd_mul_of_dvd_left (hmod l) _
    constructor
    · intro hu; have := dvd_sub hu hd; simpa using this
    · intro h0; have := dvd_add h0 hd; simpa using this
  have hdv : ∀ l : Fin n, ((q l).val : ℤ) ∣ v ↔ ((q l).val : ℤ) ∣ v₀ - (r l : ℤ) * (q i).val := by
    intro l
    have hdiff : (v₀ - (r l : ℤ) * (q i).val) - v = ((t : ℤ) - (r l : ℤ)) * (q i).val := by
      dsimp [v]; ring
    have hd : ((q l).val : ℤ) ∣ (v₀ - (r l : ℤ) * (q i).val) - v := by
      rw [hdiff]; exact dvd_mul_of_dvd_left (hmod l) _
    constructor
    · intro hv; have := dvd_add hv hd; simpa using this
    · intro h0; have := dvd_sub h0 hd; simpa using this
  have hdx : ∀ l : Fin n, ((q l).val : ℤ) ∣ x ↔ l = i := by
    intro l
    constructor
    · intro h
      by_contra hli
      have hpl : Prime ((q l).val : ℤ) := Nat.prime_iff_prime_int.mp (q l).property.1
      have hnot_qi : ¬ ((q l).val : ℤ) ∣ (q i).val := by
        intro hd
        have : (q l).val ∣ (q i).val := by exact_mod_cast hd
        exact hli (hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (q l).property.1 hpi).mp this)))
      have hu : ((q l).val : ℤ) ∣ u := (hpl.dvd_or_dvd h).resolve_left hnot_qi
      by_cases hlj : l = j
      · subst hlj
        have hdy : ((q l).val : ℤ) ∣ y := dvd_mul_right _ _
        have hdk : ((q l).val : ℤ) ∣ (q k).val := by rw [← hsum]; exact dvd_add h hdy
        have : (q l).val ∣ (q k).val := by exact_mod_cast hdk
        exact hjk (hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hpj (q k).property.1).mp this)))
      · exact hr1 l hli hlj ((hdu l).mp hu)
    · rintro rfl; exact dvd_mul_right _ _
  have hdy : ∀ l : Fin n, ((q l).val : ℤ) ∣ y ↔ l = j := by
    intro l
    constructor
    · intro h
      by_contra hlj
      have hpl : Prime ((q l).val : ℤ) := Nat.prime_iff_prime_int.mp (q l).property.1
      have hnot_qj : ¬ ((q l).val : ℤ) ∣ (q j).val := by
        intro hd
        have : (q l).val ∣ (q j).val := by exact_mod_cast hd
        exact hlj (hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (q l).property.1 hpj).mp this)))
      have hv : ((q l).val : ℤ) ∣ v := (hpl.dvd_or_dvd h).resolve_left hnot_qj
      by_cases hli : l = i
      · subst hli
        have hdx' : ((q l).val : ℤ) ∣ x := dvd_mul_right _ _
        have hdk : ((q l).val : ℤ) ∣ (q k).val := by rw [← hsum]; exact dvd_add hdx' h
        have : (q l).val ∣ (q k).val := by exact_mod_cast hdk
        exact hik (hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hpi (q k).property.1).mp this)))
      · exact hr2 l hli hlj ((hdv l).mp hv)
    · rintro rfl; exact dvd_mul_right _ _
  have hx_ne : x ≠ 0 := fun h => by
    have := (hdx j).mp (h ▸ dvd_zero _); exact hij this.symm
  have hy_ne : y ≠ 0 := fun h => by
    have := (hdy i).mp (h ▸ dvd_zero _); exact hij this
  exact ⟨x, y, hx_ne, hy_ne, hsum, hdx, hdy⟩

end OMA.R_mo_439170_c2_R1_H1

theorem OMA.solution : OMA.R_mo_439170_c2_R1.H1 := by
  intro n
  open OMA.S_mo_439170_c2 OMA.R_mo_439170_c2_R1_H1 in
  obtain ⟨q, hq⟩ := exists_distinct_oddPrimes n
  let T : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hwit : ∀ t : Fin n × Fin n × Fin n, t ∈ T →
      ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ x + y = (q t.2.2).val ∧
        (∀ l : Fin n, ((q l).val : ℤ) ∣ x ↔ l = t.1) ∧
        (∀ l : Fin n, ((q l).val : ℤ) ∣ y ↔ l = t.2.1) := by
    intro t ht
    have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp ht).2
    exact exists_triple_witness q hq t.1 t.2.1 t.2.2 h1 h2 h3
  choose xs ys hxs_ne hys_ne hsum hdx hdy using fun (t : T) => hwit t.val t.property
  let Qset : Finset OddPrime := Finset.univ.image q
  let B : Finset OddPrime :=
    T.attach.biUnion (fun t =>
      ((P_finite_of_ne_zero (hxs_ne t)).union (P_finite_of_ne_zero (hys_ne t))).toFinset \ Qset)
  have hq_not_B : ∀ i : Fin n, q i ∉ B := by
    intro i hi
    simp only [B, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_sdiff] at hi
    obtain ⟨_, _, hnq⟩ := hi
    exact hnq (Finset.mem_image_of_mem q (Finset.mem_univ i))
  let M : ℤ := ∏ p ∈ B, (p.val : ℤ)
  have hPM : P M = (B : Set OddPrime) := P_prod_primes B
  let f : Fin n → Vertex := fun i => (B : Set OddPrime) ∪ {q i}
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hm : q i ∈ f j := by rw [← hij]; exact Or.inr rfl
    rcases hm with hB | heq
    · exact absurd hB (hq_not_B i)
    · exact hq heq
  refine ⟨f, hf_inj, Set.finite_range f, ?_⟩
  rintro A ⟨i, rfl⟩ B' ⟨j, rfl⟩ C ⟨k, rfl⟩ hAB hAC hBC
  have hij : i ≠ j := fun h => hAB (by rw [h])
  have hik : i ≠ k := fun h => hAC (by rw [h])
  have hjk : j ≠ k := fun h => hBC (by rw [h])
  let t : T := ⟨(i, j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩⟩
  refine ⟨M * xs t, M * ys t, ?_, ?_, ?_⟩
  · rw [P_mul, hPM]
    ext p
    simp only [f, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro (hpB | hpx)
      · exact Or.inl hpB
      · by_cases hpQ : p ∈ Qset
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hpQ
          exact Or.inr (congrArg q ((hdx t l).mp hpx))
        · left
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_attach _ _, Finset.mem_sdiff.mpr ⟨?_, hpQ⟩⟩
          exact (Set.Finite.mem_toFinset _).mpr (Or.inl hpx)
    · rintro (hpB | rfl)
      · exact Or.inl hpB
      · exact Or.inr ((hdx t i).mpr rfl)
  · rw [P_mul, hPM]
    ext p
    simp only [f, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro (hpB | hpy)
      · exact Or.inl hpB
      · by_cases hpQ : p ∈ Qset
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hpQ
          exact Or.inr (congrArg q ((hdy t l).mp hpy))
        · left
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_attach _ _, Finset.mem_sdiff.mpr ⟨?_, hpQ⟩⟩
          exact (Set.Finite.mem_toFinset _).mpr (Or.inr hpy)
    · rintro (hpB | rfl)
      · exact Or.inl hpB
      · exact Or.inr ((hdy t j).mpr rfl)
  · have : M * xs t + M * ys t = M * (q k).val := by rw [← mul_add, hsum t]
    rw [this, P_mul, hPM, P_prime]
