import OMAReductions.R_Erdos159_erdos_159_R4_H1_R1_H2_R1

/-!
# Sampling independent sets in affine polarity graphs over finite fields

Proof of `Erdos159.erdos_159.R4.H1.R1.H2.R1.H2`.
-/

namespace OMA.Erdos159Sampling

open Finset
open scoped Classical Matrix

/- ============================================================================
   SECTION 0: Reindexing helper from any Fintype
   ============================================================================ -/

private lemma ofFintype {N : ℕ} {S : Finset (Fin N)} {F : Type} [Field F]
    {x u : Fin N → F} {r : ℕ} {ι : Type*} [Fintype ι]
    (D B : ℕ) (A : ι → Finset (Fin N))
    (hD : 0 < D) (ht : Fintype.card ι ≤ 48 * r * D)
    (hB : B * Fintype.card ι ≤ 144 * D ^ 2)
    (hsum : #S * D ≤ ∑ i : ι, #(A i))
    (hsub : ∀ i, A i ⊆ S)
    (hind : ∀ i, ∀ v ∈ A i, ∀ w ∈ A i, v ≠ w → x v * x w ≠ u v + u w)
    (hov : ∀ v w : Fin N, v ≠ w → #{i : ι | v ∈ A i ∧ w ∈ A i} ≤ B) :
    ∃ (t D' B' : ℕ) (A' : Fin t → Finset (Fin N)),
      0 < D' ∧ t ≤ 48 * r * D' ∧ B' * t ≤ 144 * D' ^ 2 ∧
      #S * D' ≤ ∑ i, #(A' i) ∧
      (∀ i, A' i ⊆ S) ∧
      (∀ i, ∀ v ∈ A' i, ∀ w ∈ A' i, v ≠ w → x v * x w ≠ u v + u w) ∧
      (∀ v w : Fin N, v ≠ w → #{i | v ∈ A' i ∧ w ∈ A' i} ≤ B') := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, D, B, fun i => A (e i), hD, ht, hB, ?_, fun i => hsub (e i),
    fun i => hind (e i), fun v w hvw => ?_⟩
  · simpa only [Equiv.sum_comp e (fun i => #(A i))] using hsum
  · have heq : #{i : Fin (Fintype.card ι) | v ∈ A (e i) ∧ w ∈ A (e i)} =
        #{i : ι | v ∈ A i ∧ w ∈ A i} := by
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact e.injective h
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        simp only [mem_filter, mem_univ, true_and, e.apply_symm_apply]
        exact hj
    rw [heq]
    exact hov v w hvw

/- ============================================================================
   SECTION 1: Branch 1 (q <= 576) via 2-colored affine neighborhoods
   ============================================================================ -/

private lemma branchSmall {N : ℕ} {S : Finset (Fin N)} {F : Type} [Field F] [Fintype F]
    {x u : Fin N → F} {r : ℕ}
    (hq : Fintype.card F ≤ r ^ 2)
    (hsmall : Fintype.card F ≤ 576)
    (hoff : ∀ v ∈ S, x v * x v ≠ u v + u v)
    (hinj : ∀ v ∈ S, ∀ w ∈ S, x v = x w → u v = u w → v = w) :
    ∃ (t D B : ℕ) (A : Fin t → Finset (Fin N)),
      0 < D ∧ t ≤ 48 * r * D ∧ B * t ≤ 144 * D ^ 2 ∧
      #S * D ≤ ∑ i, #(A i) ∧
      (∀ i, A i ⊆ S) ∧
      (∀ i, ∀ v ∈ A i, ∀ w ∈ A i, v ≠ w → x v * x w ≠ u v + u w) ∧
      (∀ v w : Fin N, v ≠ w → #{i | v ∈ A i ∧ w ∈ A i} ≤ B) := by
  let q := Fintype.card F
  let Nset (z : F × F) : Finset (Fin N) := S.filter fun v => z.1 * x v = z.2 + u v
  let keep (z : F × F) (v : Fin N) : Prop :=
    ∀ w ∈ Nset z, x v * x w = u v + u w → v < w
  let A (i : Bool × F × F) : Finset (Fin N) :=
    if i.1 then (Nset i.2).filter (keep i.2) else (Nset i.2).filter (fun v => ¬ keep i.2 v)
  have hqpos : 0 < q := Fintype.card_pos
  have hcardι : Fintype.card (Bool × F × F) = 2 * q ^ 2 := by
    simp [q, Fintype.card_prod, sq]
  have hqle : q ≤ 24 * r := by
    have h1 : q ^ 2 ≤ (24 * r) ^ 2 := by nlinarith
    nlinarith
  have ht : Fintype.card (Bool × F × F) ≤ 48 * r * q := by
    rw [hcardι]
    nlinarith
  have hB : 1 * Fintype.card (Bool × F × F) ≤ 144 * q ^ 2 := by
    rw [hcardι]
    omega
  have hsum : #S * q ≤ ∑ i : Bool × F × F, #(A i) := by
    have h1 : (∑ i : Bool × F × F, #(A i)) = ∑ z : F × F, #(Nset z) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, A, ite_true, Bool.false_eq_true, ite_false]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      exact Finset.card_filter_add_card_filter_not (keep z)
    rw [h1]
    have h2 : (∑ z : F × F, #(Nset z)) = ∑ v ∈ S, #{z : F × F | z.1 * x v = z.2 + u v} := by
      simp only [Nset, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h2]
    have hfiber : ∀ v ∈ S, #{z : F × F | z.1 * x v = z.2 + u v} = q := by
      intro v _
      change #{z : F × F | z.1 * x v = z.2 + u v} = #Finset.univ
      refine (Finset.card_bij (fun a _ => (a, a * x v - u v)) ?_ ?_ ?_).symm
      · intro a _
        simp only [mem_filter, mem_univ, true_and]
        ring
      · intro a₁ _ a₂ _ h
        exact congrArg Prod.fst h
      · rintro ⟨a, b⟩ hab
        simp only [mem_filter, mem_univ, true_and] at hab
        refine ⟨a, mem_univ a, Prod.ext rfl ?_⟩
        linear_combination hab
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hsub : ∀ i : Bool × F × F, A i ⊆ S := by
    rintro ⟨b, z⟩
    cases b <;> exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have huniq : ∀ (z : F × F) (v w₁ w₂ : Fin N),
      v ∈ Nset z → w₁ ∈ Nset z → w₂ ∈ Nset z →
      x v * x w₁ = u v + u w₁ → x v * x w₂ = u v + u w₂ → w₁ = w₂ := by
    intro z v w₁ w₂ hv hw₁ hw₂ he₁ he₂
    obtain ⟨hvS, hvz⟩ := mem_filter.mp hv
    obtain ⟨hw₁S, hw₁z⟩ := mem_filter.mp hw₁
    obtain ⟨hw₂S, hw₂z⟩ := mem_filter.mp hw₂
    have hdiff₁ : (x v - z.1) * x w₁ = u v - z.2 := by linear_combination he₁ - hw₁z
    have hdiff₂ : (x v - z.1) * x w₂ = u v - z.2 := by linear_combination he₂ - hw₂z
    by_cases hxz : x v = z.1
    · have huz : u v = z.2 := by
        have h0 : (0 : F) = u v - z.2 := by simpa [hxz] using hdiff₁
        linear_combination -h0
      exfalso
      apply hoff v hvS
      rw [hxz, huz] at hvz ⊢
      exact hvz
    · have hne : x v - z.1 ≠ 0 := sub_ne_zero.mpr hxz
      have hxw : x w₁ = x w₂ := mul_left_cancel₀ hne (hdiff₁.trans hdiff₂.symm)
      have huw : u w₁ = u w₂ := by linear_combination -he₁ + he₂ + congrArg (x v * ·) hxw
      exact hinj w₁ hw₁S w₂ hw₂S hxw huw
  have hind : ∀ i : Bool × F × F, ∀ v ∈ A i, ∀ w ∈ A i, v ≠ w → x v * x w ≠ u v + u w := by
    rintro ⟨b, z⟩ v hv w hw hvw hadj
    cases b
    · simp only [A, Bool.false_eq_true, ite_false, mem_filter] at hv hw
      rcases lt_or_gt_of_ne hvw with hlt | hlt
      · apply hv.2
        intro y hy hyadj
        have hyw : y = w := huniq z v y w hv.1 hy hw.1 hyadj hadj
        rw [hyw]
        exact hlt
      · apply hw.2
        intro y hy hyadj
        have hadj' : x w * x v = u w + u v := by linear_combination hadj
        have hyv : y = v := huniq z w y v hw.1 hy hv.1 hyadj hadj'
        rw [hyv]
        exact hlt
    · simp only [A, ite_true, mem_filter] at hv hw
      have h1 : v < w := hv.2 w hw.1 hadj
      have h2 : w < v := hw.2 v hv.1 (by linear_combination hadj)
      exact lt_asymm h1 h2
  have hov : ∀ v w : Fin N, v ≠ w → #{i : Bool × F × F | v ∈ A i ∧ w ∈ A i} ≤ 1 := by
    intro v w hvw
    refine Finset.card_le_one.mpr ?_
    rintro ⟨b₁, z₁⟩ h₁ ⟨b₂, z₂⟩ h₂
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have hv₁ : v ∈ Nset z₁ := by
      cases b₁ <;> exact (mem_filter.mp h₁.1).1
    have hw₁ : w ∈ Nset z₁ := by
      cases b₁ <;> exact (mem_filter.mp h₁.2).1
    have hv₂ : v ∈ Nset z₂ := by
      cases b₂ <;> exact (mem_filter.mp h₂.1).1
    have hw₂ : w ∈ Nset z₂ := by
      cases b₂ <;> exact (mem_filter.mp h₂.2).1
    obtain ⟨hvS, hvz₁⟩ := mem_filter.mp hv₁
    obtain ⟨hwS, hwz₁⟩ := mem_filter.mp hw₁
    obtain ⟨_, hvz₂⟩ := mem_filter.mp hv₂
    obtain ⟨_, hwz₂⟩ := mem_filter.mp hw₂
    have hxne : x v ≠ x w := by
      intro hxeq
      have hueq : u v = u w := by linear_combination -hvz₁ + hwz₁ + congrArg (z₁.1 * ·) hxeq
      exact hvw (hinj v hvS w hwS hxeq hueq)
    have hz1eq : z₁.1 = z₂.1 := by
      have h1 : z₁.1 * (x v - x w) = u v - u w := by linear_combination hvz₁ - hwz₁
      have h2 : z₂.1 * (x v - x w) = u v - u w := by linear_combination hvz₂ - hwz₂
      exact mul_right_cancel₀ (sub_ne_zero.mpr hxne) (h1.trans h2.symm)
    have hz2eq : z₁.2 = z₂.2 := by
      linear_combination hvz₂ - hvz₁ + congrArg (· * x v) hz1eq
    have hzeq : z₁ = z₂ := Prod.ext hz1eq hz2eq
    subst hzeq
    have hbeq : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        simp only [A, Bool.false_eq_true, ite_false, ite_true, mem_filter] at h₁ h₂
        exact h₁.1.2 h₂.1.2
      · exfalso
        simp only [A, Bool.false_eq_true, ite_false, ite_true, mem_filter] at h₁ h₂
        exact h₂.1.2 h₁.1.2
      · rfl
    rw [hbeq]
  exact ofFintype q 1 A hqpos ht hB hsum hsub hind hov

/- ============================================================================
   SECTION 2: Branch 2 (q > 576, char F != 2) via GL2(F) and quadraticChar
   ============================================================================ -/

section OddChar

private lemma card_GL2 (F : Type) [Field F] [Fintype F] :
    let q := Fintype.card F
    Fintype.card {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} =
      q * (q - 1) * (q - 1) * (q + 1) := by
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let E : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} ≃
      Σ v : {v : F × F // v ≠ (0, 0)}, {w : F × F // v.1.1 * w.2 - v.1.2 * w.1 ≠ 0} :=
    { toFun := fun A =>
        ⟨⟨(A.1 0 0, A.1 1 0), by
          intro h
          have h00 : A.1 0 0 = 0 := congrArg Prod.fst h
          have h10 : A.1 1 0 = 0 := congrArg Prod.snd h
          apply A.2
          simp [Matrix.det_fin_two, h00, h10]⟩,
         ⟨(A.1 0 1, A.1 1 1), by
          simpa [Matrix.det_fin_two, mul_comm] using A.2⟩⟩
      invFun := fun p =>
        ⟨!![p.1.1.1, p.2.1.1; p.1.1.2, p.2.1.2], by
          simpa [Matrix.det_fin_two, mul_comm] using p.2.2⟩
      left_inv := fun A => by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun p => by
        rcases p with ⟨⟨⟨a, c⟩, hv⟩, ⟨⟨b, d⟩, hw⟩⟩
        rfl }
  rw [Fintype.card_congr E, Fintype.card_sigma]
  have hfiber : ∀ v : {v : F × F // v ≠ (0, 0)},
      Fintype.card {w : F × F // v.1.1 * w.2 - v.1.2 * w.1 ≠ 0} = q ^ 2 - q := by
    rintro ⟨⟨a, c⟩, hv⟩
    have hcomp : Fintype.card {w : F × F // a * w.2 - c * w.1 ≠ 0} +
        Fintype.card {w : F × F // a * w.2 - c * w.1 = 0} = Fintype.card (F × F) := by
      have h1 := Fintype.card_subtype_compl (fun w : F × F => a * w.2 - c * w.1 = 0)
      have h2 := Fintype.card_subtype_le (fun w : F × F => a * w.2 - c * w.1 = 0)
      dsimp only [ne_eq] at h1 ⊢
      omega
    have hzero : Fintype.card {w : F × F // a * w.2 - c * w.1 = 0} = q := by
      by_cases ha : a ≠ 0
      · let e0 : F ≃ {w : F × F // a * w.2 - c * w.1 = 0} :=
          { toFun := fun b => ⟨(b, c * b / a), by field_simp; ring⟩
            invFun := fun w => w.1.1
            left_inv := fun _ => rfl
            right_inv := fun w => by
              apply Subtype.ext
              dsimp only
              refine Prod.ext rfl ?_
              have hw := w.2
              have : a * w.1.2 = c * w.1.1 := sub_eq_zero.mp hw
              field_simp
              linear_combination -this }
        exact (Fintype.card_congr e0).symm
      · push Not at ha
        have hc : c ≠ 0 := by
          intro hc0
          exact hv (Prod.ext ha hc0)
        let e0 : F ≃ {w : F × F // a * w.2 - c * w.1 = 0} :=
          { toFun := fun d => ⟨(0, d), by simp [ha]⟩
            invFun := fun w => w.1.2
            left_inv := fun _ => rfl
            right_inv := fun w => by
              apply Subtype.ext
              have hw := w.2
              simp [ha] at hw
              have hw1 : w.1.1 = 0 := hw.resolve_left hc
              exact Prod.ext hw1.symm rfl }
        exact (Fintype.card_congr e0).symm
    have htot : Fintype.card (F × F) = q ^ 2 := by simp [q, Fintype.card_prod, sq]
    dsimp only at hcomp ⊢
    omega
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hvcard : Fintype.card {v : F × F // v ≠ (0, 0)} = q ^ 2 - 1 := by
    have h := Fintype.card_subtype_compl (fun v : F × F => v = (0, 0))
    have h0 : Fintype.card {v : F × F // v = (0, 0)} = 1 := Fintype.card_unique
    have htot : Fintype.card (F × F) = q ^ 2 := by simp [q, Fintype.card_prod, sq]
    dsimp only [ne_eq] at h ⊢
    rw [h, htot, h0]
  rw [hvcard]
  have hq1 : 1 ≤ q := by omega
  zify [hq1, show 1 ≤ q ^ 2 by nlinarith, show q ≤ q ^ 2 by nlinarith]
  ring

private lemma odd_prime_box_exists (p' : ℕ) (hp'_prime : p'.Prime) (hp'3 : 3 ≤ p') (hp'_odd : Odd p') :
    ∃ (AX AU : Finset (ZMod p')),
      (∀ a ∈ AX, ∀ b ∈ AX, ∀ c ∈ AU, ∀ d ∈ AU, a * b ≠ c + d) ∧
      (∀ a ∈ AX, ∀ b ∈ AX, a ≠ -b) ∧
      5 * #AU ≥ p' ∧
      80 * (#AX * #AU) ^ 2 ≥ p' ^ 3 := by
  have : NeZero p' := ⟨by omega⟩
  by_cases hp3eq : p' = 3
  · subst hp3eq
    refine ⟨{1}, {1}, ?_, ?_, by decide, by decide⟩
    · intro a ha b hb c hc d hd
      simp only [mem_singleton] at ha hb hc hd
      subst ha hb hc hd; decide
    · intro a ha b hb
      simp only [mem_singleton] at ha hb
      subst ha hb; decide
  · by_cases hp5eq : p' = 5
    · subst hp5eq
      refine ⟨{1, 2}, {0}, ?_, ?_, by decide, by decide⟩
      · intro a ha b hb c hc d hd
        simp only [mem_insert, mem_singleton] at ha hb hc hd
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          subst hc hd <;> decide
      · intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    · by_cases hp7eq : p' = 7
      · subst hp7eq
        refine ⟨{1, 2}, {0, 3}, ?_, ?_, by decide, by decide⟩
        · intro a ha b hb c hc d hd
          simp only [mem_insert, mem_singleton] at ha hb hc hd
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide
        · intro a ha b hb
          simp only [mem_insert, mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
      · have hp11 : 11 ≤ p' := by
          obtain ⟨t, ht⟩ := hp'_odd
          have hne9 : p' ≠ 9 := by intro h; rw [h] at hp'_prime; exact absurd hp'_prime (by decide)
          omega
        let M := Nat.sqrt (p' / 2)
        have hM2 : M * M ≤ p' / 2 := Nat.sqrt_le (p' / 2)
        have hMsucc : p' / 2 < (M + 1) * (M + 1) := Nat.lt_succ_sqrt (p' / 2)
        have h2Mlt : 2 * M < p' := by
          by_contra hge
          have h1 : p' ≤ 2 * M := by omega
          have h2' : p' * p' ≤ (2 * M) * (2 * M) := Nat.mul_le_mul h1 h1
          have h3' : (2 * M) * (2 * M) ≤ 2 * p' := by
            calc (2 * M) * (2 * M) = 4 * (M * M) := by ring
              _ ≤ 4 * (p' / 2) := Nat.mul_le_mul_left 4 hM2
              _ ≤ 2 * p' := by omega
          have h4' : 3 * p' ≤ p' * p' := Nat.mul_le_mul_right p' hp'3
          omega
        let AX : Finset (ZMod p') := (Finset.Icc 1 M).image (Nat.cast : ℕ → ZMod p')
        let AU : Finset (ZMod p') := (Finset.Icc (p' / 4 + 1) ((p' - 1) / 2)).image (Nat.cast : ℕ → ZMod p')
        have hAXcard : #AX = M := by
          rw [Finset.card_image_of_injOn]
          · simp
          · intro a ha b hb hab
            simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
            have h1 : a % p' = b % p' := by
              simpa only [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hab
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            exact h1
        have hAUcard : #AU = (p' - 1) / 2 - p' / 4 := by
          rw [Finset.card_image_of_injOn]
          · simp
          · intro a ha b hb hab
            simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
            have h1 : a % p' = b % p' := by
              simpa only [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hab
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            exact h1
        refine ⟨AX, AU, ?_, ?_, ?_, ?_⟩
        · intro a ha b hb c hc d hd heq
          obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
          obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
          obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
          simp only [mem_Icc] at ha' hb' hc' hd'
          have hprod_le : a' * b' ≤ p' / 2 := (Nat.mul_le_mul ha'.2 hb'.2).trans hM2
          have hprod_lt : a' * b' < p' := by omega
          have hsum_gt : p' / 2 < c' + d' := by omega
          have hsum_lt : c' + d' < p' := by omega
          have hmod : (a' * b') % p' = (c' + d') % p' := by
            rw [← Nat.cast_mul, ← Nat.cast_add] at heq
            simpa only [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using heq
          rw [Nat.mod_eq_of_lt hprod_lt, Nat.mod_eq_of_lt hsum_lt] at hmod
          omega
        · intro a ha b hb heq
          obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
          obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
          simp only [mem_Icc] at ha' hb'
          have h0 : ((a' + b' : ℕ) : ZMod p') = 0 := by
            rw [Nat.cast_add, heq, neg_add_cancel]
          have hdvd : p' ∣ a' + b' := (ZMod.natCast_eq_zero_iff (a' + b') p').mp h0
          have hlt : a' + b' < p' := by omega
          have hpos : 0 < a' + b' := by omega
          exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
        · have hp'mod : p' % 2 = 1 := Nat.odd_iff.mp hp'_odd
          rw [hAUcard]; omega
        · have hp'mod : p' % 2 = 1 := Nat.odd_iff.mp hp'_odd
          rw [hAXcard, hAUcard]
          by_cases hp50 : p' < 50
          · let M_lb : ℕ := if p' < 18 then 2 else if p' < 32 then 3 else 4
            have hM_lb : M_lb ≤ M := Nat.le_sqrt.mpr (by dsimp [M_lb]; split_ifs <;> omega)
            have hfin : ∀ q : ℕ, 11 ≤ q → q < 50 → q % 2 = 1 →
                q ^ 3 ≤ 80 * ((if q < 18 then 2 else if q < 32 then 3 else 4) *
                  ((q - 1) / 2 - q / 4)) ^ 2 := by
              decide
            exact le_trans (hfin p' hp11 hp50 hp'mod)
              (Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hM_lb) 2))
          · have hM5 : 5 ≤ M := by
              have : 5 * 5 ≤ p' / 2 := by omega
              exact Nat.le_sqrt.mpr this
            have h3M : p' ≤ 3 * M ^ 2 := by
              have h1 : 2 * ((M + 1) * (M + 1)) ≤ 3 * M ^ 2 := by nlinarith
              have h2 : p' ≤ 2 * ((M + 1) * (M + 1)) := by
                have hp2 : p' ≤ 2 * (p' / 2 + 1) := by omega
                have hMs : p' / 2 + 1 ≤ (M + 1) * (M + 1) := hMsucc
                omega
              omega
            have h5U : p' ≤ 5 * ((p' - 1) / 2 - p' / 4) := by omega
            have h25U : p' ^ 2 ≤ 25 * ((p' - 1) / 2 - p' / 4) ^ 2 := by nlinarith [h5U]
            calc p' ^ 3 = p' * p' ^ 2 := by ring
              _ ≤ (3 * M ^ 2) * (25 * ((p' - 1) / 2 - p' / 4) ^ 2) :=
                Nat.mul_le_mul h3M h25U
              _ = 75 * (M * ((p' - 1) / 2 - p' / 4)) ^ 2 := by ring
              _ ≤ 80 * (M * ((p' - 1) / 2 - p' / 4)) ^ 2 := Nat.mul_le_mul_right _ (by decide)

private lemma odd_box_exists (F : Type) [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (hbig : 576 < Fintype.card F) :
    ∃ (X₀ U₀ : Finset F),
      (∀ x ∈ X₀, ∀ y ∈ X₀, ∀ u ∈ U₀, ∀ w ∈ U₀, x * y ≠ u + w) ∧
      (∀ x ∈ X₀, ∀ y ∈ X₀, x ≠ -y) ∧
      5 * #U₀ ≥ Fintype.card F ∧
      80 * (#X₀ * #U₀) ^ 2 ≥ (Fintype.card F) ^ 3 := by
  let p := ringChar F
  have hp_char : CharP F p := ringChar.charP F
  have hp_ne0 : p ≠ 0 := CharP.char_ne_zero_of_finite F p
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp2 : p ≠ 2 := by
    intro h
    apply h2
    have h0 : (p : F) = 0 := CharP.cast_eq_zero F p
    simpa [h] using h0
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  let : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) F
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  have htop : Algebra.adjoin (ZMod p) {α} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin (ZMod p) {α} := by rw [hα]; trivial
    have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
    change y ∈ (IntermediateField.adjoin (ZMod p) {α}).toSubalgebra at hy
    rwa [heq] at hy
  let pb : PowerBasis (ZMod p) F :=
    (Algebra.adjoin.powerBasis' hint).map
      ((Subalgebra.equivOfEq _ _ htop).trans Subalgebra.topEquiv)
  let k := pb.dim
  have hcardF : Fintype.card F = p ^ k := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card, pb.finrank] at h1
    simpa [k, Nat.card_eq_fintype_card] using h1
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at hcardF
    omega
  -- Helper: coordinates under pb.basis
  let eFun : F ≃ₗ[ZMod p] (Fin k → ZMod p) := pb.basis.equivFun
  have hbasis_pow : ∀ i : Fin k, pb.basis i = pb.gen ^ i.val := fun i => pb.basis_eq_pow i
  have hrepr_pow : ∀ (a : ℕ) (ha : a < k) (j : Fin k),
      eFun (pb.gen ^ a) j = if j.val = a then 1 else 0 := by
    intro a ha j
    have h1 : pb.gen ^ a = pb.basis ⟨a, ha⟩ := (pb.basis_eq_pow ⟨a, ha⟩).symm
    rw [h1]
    change pb.basis.repr (pb.basis ⟨a, ha⟩) j = _
    rw [pb.basis.repr_self, Finsupp.single_apply]
    by_cases hja : j.val = a
    · have hj : (⟨a, ha⟩ : Fin k) = j := Fin.ext hja.symm
      simp [hj, hja]
    · have hj : (⟨a, ha⟩ : Fin k) ≠ j := fun h => hja (congrArg Fin.val h).symm
      simp [hj, hja]
  have hmul_repr : ∀ (x y : F) (d : ℕ) (hd : d < k),
      (∀ i : Fin k, ∀ j : Fin k, eFun x i ≠ 0 → eFun y j ≠ 0 → i.val + j.val ≤ d) →
      eFun (x * y) ⟨d, hd⟩ =
        ∑ i : Fin k, ∑ j : Fin k, if i.val + j.val = d then eFun x i * eFun y j else 0 := by
    intro x y d hd hdeg
    have hx : x = ∑ i : Fin k, eFun x i • pb.gen ^ i.val := by
      simpa [eFun, hbasis_pow] using (pb.basis.sum_repr x).symm
    have hy : y = ∑ j : Fin k, eFun y j • pb.gen ^ j.val := by
      simpa [eFun, hbasis_pow] using (pb.basis.sum_repr y).symm
    conv_lhs => rw [hx, hy]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
    rw [map_sum]
    simp only [Finset.sum_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hzero : eFun x i = 0 ∨ eFun y j = 0
    · rcases hzero with hxi | hyj
      · simp [hxi]
      · simp [hyj]
    · push Not at hzero
      have hle : i.val + j.val ≤ d := hdeg i j hzero.1 hzero.2
      have hlt : i.val + j.val < k := lt_of_le_of_lt hle hd
      rw [hrepr_pow (i.val + j.val) hlt ⟨d, hd⟩]
      by_cases heq : d = i.val + j.val
      · simp [heq]
      · have heq' : i.val + j.val ≠ d := Ne.symm heq
        simp [heq, heq']
  -- Split by parity of k
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Case 2b: k = m + m even
    have hmpos : 0 < m := by omega
    have h2m1 : 2 * m - 1 < k := by omega
    have hpm25 : 25 ≤ p ^ m := by
      have hq : 576 < p ^ m * p ^ m := by
        simpa [hcardF, hm, pow_add] using hbig
      by_contra hlt
      have hle : p ^ m ≤ 24 := by omega
      have hmul : p ^ m * p ^ m ≤ 24 * 24 := Nat.mul_le_mul hle hle
      omega
    let half : Finset (ZMod p) := (Finset.Icc 1 ((p - 1) / 2)).image (Nat.cast : ℕ → ZMod p)
    have hhalf_card : #half = (p - 1) / 2 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
        have h1 : a % p = b % p := by
          simpa only [ZMod.natCast_eq_natCast_iff, Nat.ModEq] using hab
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
    have hhalf_add_ne0 : ∀ a ∈ half, ∀ b ∈ half, a + b ≠ 0 := by
      intro a ha b hb h0
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      simp only [mem_Icc] at ha' hb'
      have hdvd : p ∣ a' + b' := by
        rw [← Nat.cast_add] at h0
        exact (ZMod.natCast_eq_zero_iff (a' + b') p).mp h0
      have hlt : a' + b' < p := by omega
      have hpos : 0 < a' + b' := by omega
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    have hhalf_part : ∀ z : ZMod p, z ≠ 0 → (z ∈ half ∧ -z ∉ half) ∨ (-z ∈ half ∧ z ∉ half) := by
      intro z hz
      obtain ⟨tp, htp⟩ := hp_odd
      have hval_pos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz (by
        have := ZMod.natCast_zmod_val z
        rw [h, Nat.cast_zero] at this
        exact this.symm))
      have hval_lt : z.val < p := z.val_lt
      by_cases hle : z.val ≤ (p - 1) / 2
      · left
        have hzmem : z ∈ half := mem_image.mpr ⟨z.val, mem_Icc.mpr ⟨hval_pos, hle⟩, ZMod.natCast_zmod_val z⟩
        exact ⟨hzmem, fun hneg => hhalf_add_ne0 z hzmem (-z) hneg (add_neg_cancel z)⟩
      · right
        have hneg_val : (-z).val = p - z.val := by
          rw [ZMod.neg_val]
          simp [hz]
        have hneg_mem : -z ∈ half := mem_image.mpr ⟨p - z.val, mem_Icc.mpr ⟨by omega, by omega⟩, by
          rw [← hneg_val, ZMod.natCast_zmod_val]⟩
        exact ⟨hneg_mem, fun hzmem => hhalf_add_ne0 z hzmem (-z) hneg_mem (add_neg_cancel z)⟩
    -- Low-degree space L = {x : F | ∀ i ≥ m, eFun x i = 0}
    let L : Finset F := Finset.univ.filter fun x => ∀ i : Fin k, m ≤ i.val → eFun x i = 0
    have hLcard : #L = p ^ m := by
      let emb : (Fin m → ZMod p) → F := fun f =>
        eFun.symm (fun i : Fin k => if h : i.val < m then f ⟨i.val, h⟩ else 0)
      have hcard : #L = Fintype.card (Fin m → ZMod p) := by
        refine (Finset.card_bij (fun f _ => emb f) ?_ ?_ ?_).symm
        · intro f _
          simp only [L, mem_filter, mem_univ, true_and, emb, LinearEquiv.apply_symm_apply]
          intro i hi
          rw [dif_neg (by omega)]
        · intro f₁ _ f₂ _ heq
          have h' := congrArg eFun heq
          simp only [emb, LinearEquiv.apply_symm_apply] at h'
          funext j
          have hj := congrFun h' ⟨j.val, by omega⟩
          simpa [j.isLt] using hj
        · intro x hx
          simp only [L, mem_filter, mem_univ, true_and] at hx
          refine ⟨fun j => eFun x ⟨j.val, by omega⟩, mem_univ _, ?_⟩
          apply eFun.injective
          simp only [emb, LinearEquiv.apply_symm_apply]
          funext i
          by_cases hi : i.val < m
          · simp [hi]
          · simp [hi, hx i (by omega)]
      rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    -- X0: nonzero elements of L whose max nonzero index has coeff in half
    let topHalf (x : F) : Prop :=
      ∃ j : Fin k, j.val < m ∧ eFun x j ∈ half ∧ ∀ i : Fin k, j.val < i.val → eFun x i = 0
    let X₀ : Finset F := L.filter topHalf
    have hX_disj : ∀ x ∈ X₀, ∀ y ∈ X₀, x ≠ -y := by
      intro x hx y hy hxy
      obtain ⟨_, jx, hjm, hxh, hxtop⟩ := mem_filter.mp hx
      obtain ⟨_, jy, hym, hyh, hytop⟩ := mem_filter.mp hy
      have hne_x : eFun x jx ≠ 0 := by
        intro h0
        have := hhalf_add_ne0 _ hxh _ hxh
        rw [h0, add_zero] at this
        exact this rfl
      have hne_y : eFun y jy ≠ 0 := by
        intro h0
        have := hhalf_add_ne0 _ hyh _ hyh
        rw [h0, add_zero] at this
        exact this rfl
      have hneg_e : ∀ i, eFun x i = -eFun y i := fun i => by rw [hxy, map_neg, Pi.neg_apply]
      have hjxy : jx = jy := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hxtop jy hlt
          rw [hneg_e jy, neg_eq_zero] at this
          exact hne_y this
        · have := hytop jx hlt
          have := hneg_e jx
          rw [hytop jx hlt, neg_zero] at this
          exact hne_x this
      subst hjxy
      have := hhalf_add_ne0 _ hxh _ hyh
      rw [hneg_e jx, neg_add_cancel] at this
      exact this rfl
    have hX_card2 : 2 * #X₀ = p ^ m - 1 := by
      have h0L : (0 : F) ∈ L := by simp [L]
      have hXsub : X₀ ⊆ L.erase 0 := by
        intro x hx
        refine mem_erase.mpr ⟨?_, (mem_filter.mp hx).1⟩
        intro hx0
        have := hX_disj x hx x hx
        rw [hx0, neg_zero] at this
        exact this rfl
      have hneg_sub : X₀.image (-·) ⊆ L.erase 0 := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        refine mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp (hXsub hx)).1, ?_⟩
        simp only [L, mem_filter, mem_univ, true_and, map_neg, Pi.neg_apply, neg_eq_zero]
        exact (mem_filter.mp (mem_filter.mp hx).1).2
      have hdisj : Disjoint X₀ (X₀.image (-·)) := by
        rw [Finset.disjoint_left]
        intro x hx hneg
        obtain ⟨y, hy, hyx⟩ := mem_image.mp hneg
        exact hX_disj x hx y hy hyx.symm
      have hunion : X₀ ∪ X₀.image (-·) = L.erase 0 := by
        refine Subset.antisymm (union_subset hXsub hneg_sub) ?_
        intro x hx
        obtain ⟨hx0, hxL⟩ := mem_erase.mp hx
        have hsupp : (Finset.univ.filter fun i : Fin k => eFun x i ≠ 0).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          apply hx0
          apply eFun.injective
          funext i
          rw [map_zero]
          by_contra hne
          have : i ∈ Finset.univ.filter fun i : Fin k => eFun x i ≠ 0 := mem_filter.mpr ⟨mem_univ _, hne⟩
          rw [hem] at this
          exact notMem_empty i this
        let j := (Finset.univ.filter fun i : Fin k => eFun x i ≠ 0).max' hsupp
        have hj_mem : j ∈ Finset.univ.filter fun i : Fin k => eFun x i ≠ 0 := Finset.max'_mem _ hsupp
        have hj_ne : eFun x j ≠ 0 := (mem_filter.mp hj_mem).2
        have hj_lt : j.val < m := by
          by_contra hge
          exact hj_ne ((mem_filter.mp hxL).2 j (by omega))
        have hj_top : ∀ i : Fin k, j.val < i.val → eFun x i = 0 := by
          intro i hi
          by_contra hne
          have hle : i ≤ j := Finset.le_max' _ i (mem_filter.mpr ⟨mem_univ _, hne⟩)
          exact not_lt_of_ge (Fin.le_def.mp hle) hi
        rcases hhalf_part (eFun x j) hj_ne with ⟨h1, _⟩ | ⟨h2', _⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨hxL, j, hj_lt, h1, hj_top⟩)
        · refine mem_union_right _ (mem_image.mpr ⟨-x, ?_, neg_neg x⟩)
          refine mem_filter.mpr ⟨?_, j, hj_lt, ?_, ?_⟩
          · simp only [L, mem_filter, mem_univ, true_and, map_neg, Pi.neg_apply, neg_eq_zero]
            exact (mem_filter.mp hxL).2
          · simpa only [map_neg, Pi.neg_apply] using h2'
          · intro i hi
            simp only [map_neg, Pi.neg_apply, neg_eq_zero]
            exact hj_top i hi
      have hcard_u : #(X₀ ∪ X₀.image (-·)) = #(L.erase 0) := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective,
        Finset.card_erase_of_mem h0L, hLcard] at hcard_u
      omega
    -- U0 = {u : F | eFun u (2m - 1) ∈ half}
    let U₀ : Finset F := Finset.univ.filter fun u => eFun u ⟨2 * m - 1, h2m1⟩ ∈ half
    have hUcard : #U₀ = ((p - 1) / 2) * p ^ (2 * m - 1) := by
      let idx : Fin k := ⟨2 * m - 1, h2m1⟩
      have h1 : #U₀ = #(Finset.univ.filter fun f : Fin k → ZMod p => f idx ∈ half) := by
        refine Finset.card_bij (fun u _ => eFun u) ?_ ?_ ?_
        · intro u hu
          simp only [U₀, mem_filter, mem_univ, true_and] at hu ⊢
          exact hu
        · intro u₁ _ u₂ _ h
          exact eFun.injective h
        · intro f hf
          simp only [mem_filter, mem_univ, true_and] at hf
          refine ⟨eFun.symm f, ?_, eFun.apply_symm_apply f⟩
          simp only [U₀, mem_filter, mem_univ, true_and, LinearEquiv.apply_symm_apply]
          exact hf
      rw [h1]
      let eSplit : (Fin k → ZMod p) ≃ ZMod p × ({i : Fin k // i ≠ idx} → ZMod p) :=
        { toFun := fun f => (f idx, fun i => f i.1)
          invFun := fun q i => if h : i = idx then q.1 else q.2 ⟨i, h⟩
          left_inv := fun f => by funext i; by_cases h : i = idx <;> simp [h]
          right_inv := fun q => by
            apply Prod.ext
            · simp
            · funext i; simp [i.2] }
      have h2 : #(Finset.univ.filter fun f : Fin k → ZMod p => f idx ∈ half) =
          #(half ×ˢ (Finset.univ : Finset ({i : Fin k // i ≠ idx} → ZMod p))) := by
        refine Finset.card_bij (fun f _ => eSplit f) ?_ ?_ ?_
        · intro f hf
          simp only [mem_filter, mem_univ, true_and] at hf
          exact mem_product.mpr ⟨hf, mem_univ _⟩
        · intro f₁ _ f₂ _ h
          exact eSplit.injective h
        · intro q hq
          refine ⟨eSplit.symm q, ?_, eSplit.apply_symm_apply q⟩
          simp only [mem_filter, mem_univ, true_and, eSplit, Equiv.coe_fn_symm_mk, dite_true]
          exact (mem_product.mp hq).1
      rw [h2, Finset.card_product, hhalf_card, Finset.card_univ, Fintype.card_fun, ZMod.card]
      have hsubcard : Fintype.card {i : Fin k // i ≠ idx} = 2 * m - 1 := by
        have hc := Fintype.card_subtype_compl (fun i : Fin k => i = idx)
        have h1' : Fintype.card {i : Fin k // i = idx} = 1 := Fintype.card_unique
        rw [Fintype.card_fin] at hc
        dsimp only [ne_eq] at hc ⊢
        rw [hc, h1']
        omega
      rw [hsubcard]
    refine ⟨X₀, U₀, ?_, hX_disj, ?_, ?_⟩
    · intro x hx y hy u hu w hw heq
      have hxdeg : ∀ i : Fin k, eFun x i ≠ 0 → i.val < m := fun i hi => by
        by_contra hge
        exact hi ((mem_filter.mp (mem_filter.mp hx).1).2 i (by omega))
      have hydeg : ∀ j : Fin k, eFun y j ≠ 0 → j.val < m := fun j hj => by
        by_contra hge
        exact hj ((mem_filter.mp (mem_filter.mp hy).1).2 j (by omega))
      have hxy0 : eFun (x * y) ⟨2 * m - 1, h2m1⟩ = 0 := by
        rw [hmul_repr x y (2 * m - 1) h2m1 (fun i j hi hj => by
          have := hxdeg i hi; have := hydeg j hj; omega)]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hsum : i.val + j.val = 2 * m - 1
        · by_cases hi : eFun x i = 0
          · simp [hi]
          · by_cases hj : eFun y j = 0
            · simp [hj]
            · have := hxdeg i hi; have := hydeg j hj; omega
        · simp [hsum]
      have huw : eFun (u + w) ⟨2 * m - 1, h2m1⟩ ≠ 0 := by
        rw [map_add, Pi.add_apply]
        exact hhalf_add_ne0 _ (mem_filter.mp hu).2 _ (mem_filter.mp hw).2
      rw [heq] at hxy0
      exact huw hxy0
    · rw [hcardF, hUcard]
      have hpk : p ^ k = p * p ^ (2 * m - 1) := by
        rw [← pow_succ', show (2 * m - 1) + 1 = k by omega]
      rw [hpk]
      have h3 : p ≤ 3 * ((p - 1) / 2) := by
        obtain ⟨t, ht⟩ := hp_odd
        omega
      nlinarith [Nat.one_le_pow (2 * m - 1) p (by omega)]
    · rw [hcardF, hUcard]
      have hpk : p ^ k = p * p ^ (2 * m - 1) := by
        rw [← pow_succ', show (2 * m - 1) + 1 = k by omega]
      have hpm : p ^ k = p ^ m * p ^ m := by rw [← pow_add, hm]
      have h3 : p ≤ 3 * ((p - 1) / 2) := by
        obtain ⟨t, ht⟩ := hp_odd
        omega
      have hU3 : p ^ k ≤ 3 * (((p - 1) / 2) * p ^ (2 * m - 1)) := by
        rw [hpk]
        nlinarith [Nat.one_le_pow (2 * m - 1) p (by omega)]
      have hX5 : p ^ k ≤ 5 * (#X₀) ^ 2 := by
        rw [hpm]
        have h1 : 4 * (p ^ m * p ^ m) ≤ 5 * (p ^ m - 1) ^ 2 := by
          zify [show 1 ≤ p ^ m by omega]
          nlinarith [show (25 : ℤ) ≤ p ^ m by exact_mod_cast hpm25]
        have h2 : (p ^ m - 1) ^ 2 = 4 * (#X₀) ^ 2 := by
          rw [← hX_card2]
          ring
        linarith
      have hU_sq : (p ^ k) ^ 2 ≤ 9 * (((p - 1) / 2) * p ^ (2 * m - 1)) ^ 2 := by nlinarith
      have hcomb : (p ^ k) ^ 3 ≤ 45 * (#X₀ * (((p - 1) / 2) * p ^ (2 * m - 1))) ^ 2 := by
        calc (p ^ k) ^ 3 = p ^ k * (p ^ k) ^ 2 := by ring
          _ ≤ (5 * (#X₀) ^ 2) * (9 * (((p - 1) / 2) * p ^ (2 * m - 1)) ^ 2) :=
            Nat.mul_le_mul hX5 hU_sq
          _ = 45 * (#X₀ * (((p - 1) / 2) * p ^ (2 * m - 1))) ^ 2 := by ring
      nlinarith
  · -- Case 2a: k = 2 * m + 1 odd
    have hmk : m < k := by omega
    have h2mk : 2 * m < k := by omega
    obtain ⟨AX, AU, hAXU_disj, hAX_neg, hAU5, hAXU80⟩ :=
      odd_prime_box_exists p hp_prime hp3 hp_odd
    let X₀ : Finset F := Finset.univ.filter fun x =>
      eFun x ⟨m, hmk⟩ ∈ AX ∧ ∀ i : Fin k, m < i.val → eFun x i = 0
    let U₀ : Finset F := Finset.univ.filter fun u => eFun u ⟨2 * m, h2mk⟩ ∈ AU
    have hXcard : #X₀ = #AX * p ^ m := by
      let eX : (AX × (Fin m → ZMod p)) → F := fun q =>
        eFun.symm (fun i : Fin k =>
          if h1 : i.val < m then q.2 ⟨i.val, h1⟩
          else if i.val = m then q.1.1 else 0)
      have hc : #X₀ = Fintype.card (AX × (Fin m → ZMod p)) := by
        refine (Finset.card_bij (fun q _ => eX q) ?_ ?_ ?_).symm
        · intro q _
          simp only [X₀, mem_filter, mem_univ, true_and, eX, LinearEquiv.apply_symm_apply]
          refine ⟨by simp [q.1.2], fun i hi => ?_⟩
          have h1 : ¬ i.val < m := by omega
          have h2' : i.val ≠ m := by omega
          simp [h1, h2']
        · intro q₁ _ q₂ _ heq
          have h' := congrArg eFun heq
          simp only [eX, LinearEquiv.apply_symm_apply] at h'
          apply Prod.ext
          · apply Subtype.ext
            have hm' := congrFun h' ⟨m, hmk⟩
            simpa using hm'
          · funext j
            have hj := congrFun h' ⟨j.val, by omega⟩
            simpa [j.isLt] using hj
        · intro x hx
          simp only [X₀, mem_filter, mem_univ, true_and] at hx
          refine ⟨(⟨eFun x ⟨m, hmk⟩, hx.1⟩, fun j => eFun x ⟨j.val, by omega⟩), mem_univ _, ?_⟩
          apply eFun.injective
          simp only [eX, LinearEquiv.apply_symm_apply]
          funext i
          by_cases h1 : i.val < m
          · simp [h1]
          · by_cases h2' : i.val = m
            · have hi : i = ⟨m, hmk⟩ := Fin.ext h2'
              rw [dif_neg h1, if_pos h2', hi]
            · simp [h1, h2', hx.2 i (by omega)]
      rw [hc, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hUcard : #U₀ = #AU * p ^ (2 * m) := by
      let idx : Fin k := ⟨2 * m, h2mk⟩
      let eU : (AU × ({i : Fin k // i ≠ idx} → ZMod p)) → F := fun q =>
        eFun.symm (fun i : Fin k => if h : i = idx then q.1.1 else q.2 ⟨i, h⟩)
      have hc : #U₀ = Fintype.card (AU × ({i : Fin k // i ≠ idx} → ZMod p)) := by
        refine (Finset.card_bij (fun q _ => eU q) ?_ ?_ ?_).symm
        · intro q _
          simp only [U₀, mem_filter, mem_univ, true_and, eU, idx, LinearEquiv.apply_symm_apply,
            dite_true]
          exact q.1.2
        · intro q₁ _ q₂ _ heq
          have h' := congrArg eFun heq
          simp only [eU, LinearEquiv.apply_symm_apply] at h'
          apply Prod.ext
          · apply Subtype.ext
            have := congrFun h' idx
            simpa using this
          · funext i
            have := congrFun h' i.1
            simpa [i.2] using this
        · intro u hu
          simp only [U₀, mem_filter, mem_univ, true_and] at hu
          refine ⟨(⟨eFun u idx, hu⟩, fun i => eFun u i.1), mem_univ _, ?_⟩
          apply eFun.injective
          simp only [eU, LinearEquiv.apply_symm_apply]
          funext i
          by_cases h : i = idx <;> simp [h]
      have hsub : Fintype.card {i : Fin k // i ≠ idx} = 2 * m := by
        have hc' := Fintype.card_subtype_compl (fun i : Fin k => i = idx)
        have h1' : Fintype.card {i : Fin k // i = idx} = 1 := Fintype.card_unique
        rw [Fintype.card_fin] at hc'
        dsimp only [ne_eq] at hc' ⊢
        omega
      rw [hc, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card, hsub]
    refine ⟨X₀, U₀, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy u hu w hw heq
      obtain ⟨hxAX, hxtop⟩ := (mem_filter.mp hx).2
      obtain ⟨hyAX, hytop⟩ := (mem_filter.mp hy).2
      have hxle : ∀ i : Fin k, eFun x i ≠ 0 → i.val ≤ m := fun i hi => by
        by_contra hgt; exact hi (hxtop i (by omega))
      have hyle : ∀ j : Fin k, eFun y j ≠ 0 → j.val ≤ m := fun j hj => by
        by_contra hgt; exact hj (hytop j (by omega))
      have hxy : eFun (x * y) ⟨2 * m, h2mk⟩ = eFun x ⟨m, hmk⟩ * eFun y ⟨m, hmk⟩ := by
        rw [hmul_repr x y (2 * m) h2mk (fun i j hi hj => by
          have := hxle i hi; have := hyle j hj; omega)]
        rw [Finset.sum_eq_single ⟨m, hmk⟩]
        · rw [Finset.sum_eq_single ⟨m, hmk⟩]
          · simp [two_mul]
          · intro j _ hj
            have : m + j.val ≠ 2 * m := fun h => hj (Fin.ext (show j.val = m by omega))
            simp [this]
          · intro h; exact (h (mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hsum : i.val + j.val = 2 * m
          · by_cases hxi : eFun x i = 0
            · simp [hxi]
            · by_cases hyj : eFun y j = 0
              · simp [hyj]
              · have := hxle i hxi; have := hyle j hyj
                have him : i = ⟨m, hmk⟩ := Fin.ext (show i.val = m by omega)
                exact (hi him).elim
          · simp [hsum]
        · intro h; exact (h (mem_univ _)).elim
      have huw : eFun (u + w) ⟨2 * m, h2mk⟩ = eFun u ⟨2 * m, h2mk⟩ + eFun w ⟨2 * m, h2mk⟩ := by
        rw [map_add, Pi.add_apply]
      rw [heq, huw] at hxy
      exact hAXU_disj _ hxAX _ hyAX _ (mem_filter.mp hu).2 _ (mem_filter.mp hw).2 hxy.symm
    · intro x hx y hy hxy
      have h1 : eFun x ⟨m, hmk⟩ = -eFun y ⟨m, hmk⟩ := by rw [hxy, map_neg, Pi.neg_apply]
      exact hAX_neg _ (mem_filter.mp hx).2.1 _ (mem_filter.mp hy).2.1 h1
    · rw [hcardF, hUcard, hm, pow_succ, mul_comm (p ^ (2 * m)) p, ← mul_assoc]
      exact Nat.mul_le_mul_right (p ^ (2 * m)) hAU5
    · rw [hcardF, hXcard, hUcard, hm]
      have h1 : (p ^ (2 * m + 1)) ^ 3 = p ^ 3 * (p ^ (3 * m)) ^ 2 := by ring
      have h2 : (#AX * p ^ m * (#AU * p ^ (2 * m))) ^ 2 = (#AX * #AU) ^ 2 * (p ^ (3 * m)) ^ 2 := by
        ring
      rw [h1, h2, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hAXU80

private lemma quad_sum_shift (F : Type) [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) :
    (∑ v : F, (quadraticChar F v : ℤ) * (quadraticChar F (v + d) : ℤ)) = -1 := by
  have hr2 : ringChar F ≠ 2 := by
    intro h
    apply h2
    have h0 : (ringChar F : F) = 0 := CharP.cast_eq_zero F (ringChar F)
    simpa [h] using h0
  have hsum0 : (∑ w : F, (quadraticChar F w : ℤ)) = 0 := quadraticChar_sum_zero hr2
  have h1 : (∑ v : F, (quadraticChar F v : ℤ) * (quadraticChar F (v + d) : ℤ)) =
      ∑ v ∈ Finset.univ.erase (0 : F), (quadraticChar F (1 + d * v⁻¹) : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun v : F => (quadraticChar F v : ℤ) * (quadraticChar F (v + d) : ℤ)) (mem_univ (0 : F))]
    simp only [quadraticChar_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv0 : v ≠ 0 := (mem_erase.mp hv).1
    have heq : v * (v + d) = v ^ 2 * (1 + d * v⁻¹) := by field_simp
    rw [← map_mul, heq, map_mul, map_pow, quadraticChar_sq_one hv0, one_mul]
  rw [h1]
  have hbij : (∑ v ∈ Finset.univ.erase (0 : F), (quadraticChar F (1 + d * v⁻¹) : ℤ)) =
      ∑ w ∈ Finset.univ.erase (1 : F), (quadraticChar F w : ℤ) := by
    refine Finset.sum_bij (fun v _ => 1 + d * v⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      have hv0 : v ≠ 0 := (mem_erase.mp hv).1
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro heq
      have hdv : d * v⁻¹ = 0 := by linear_combination heq
      exact mul_ne_zero hd (inv_ne_zero hv0) hdv
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv₁0 : v₁ ≠ 0 := (mem_erase.mp hv₁).1
      have hv₂0 : v₂ ≠ 0 := (mem_erase.mp hv₂).1
      have hmul : d * v₁⁻¹ = d * v₂⁻¹ := by linear_combination heq
      exact inv_injective (mul_left_cancel₀ hd hmul)
    · intro w hw
      have hw1 : w ≠ 1 := (mem_erase.mp hw).1
      have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
      refine ⟨d * (w - 1)⁻¹, mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hne), mem_univ _⟩, ?_⟩
      field_simp
      ring
  rw [hbij]
  have hsplit := Finset.add_sum_erase Finset.univ (fun w : F => (quadraticChar F w : ℤ)) (mem_univ (1 : F))
  rw [hsum0, map_one] at hsplit
  omega

private lemma box_ext_int_balance (F : Type) [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (X₀ U₀ : Finset F)
    (hdisj : ∀ x ∈ X₀, ∀ y ∈ X₀, ∀ u ∈ U₀, ∀ w ∈ U₀, x * y ≠ u + w)
    (hneg : ∀ x ∈ X₀, ∀ y ∈ X₀, x ≠ -y) :
    let I₀ := X₀ ×ˢ U₀
    let Iext := I₀.filter fun p => IsSquare (p.1 * p.1 - 2 * p.2)
    let Iint := I₀.filter fun p => ¬ IsSquare (p.1 * p.1 - 2 * p.2)
    (2 * (#Iext : ℤ) - (#I₀ : ℤ)) ^ 2 ≤ (Fintype.card F : ℤ) * (#I₀ : ℤ) ∧
    (2 * (#Iint : ℤ) - (#I₀ : ℤ)) ^ 2 ≤ (Fintype.card F : ℤ) * (#I₀ : ℤ) := by
  intro I₀ Iext Iint
  have hnz : ∀ p ∈ I₀, p.1 * p.1 - 2 * p.2 ≠ 0 := by
    intro p hp h0
    obtain ⟨hx, hu⟩ := mem_product.mp hp
    apply hdisj p.1 hx p.1 hx p.2 hu p.2 hu
    linear_combination h0
  let S : ℤ := ∑ p ∈ I₀, (quadraticChar F (p.1 * p.1 - 2 * p.2) : ℤ)
  have hdiff : S = (#Iext : ℤ) - (#Iint : ℤ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not I₀
      (fun p : F × F => IsSquare (p.1 * p.1 - 2 * p.2))
      (fun p : F × F => (quadraticChar F (p.1 * p.1 - 2 * p.2) : ℤ))).symm
    change S = _ at hsplit
    rw [hsplit]
    have h1 : (∑ p ∈ Iext, (quadraticChar F (p.1 * p.1 - 2 * p.2) : ℤ)) = (#Iext : ℤ) := by
      have hterm : ∀ p ∈ Iext, (quadraticChar F (p.1 * p.1 - 2 * p.2) : ℤ) = 1 := by
        intro p hp
        obtain ⟨hpI, r, hr⟩ := mem_filter.mp hp
        have hr0 : r ≠ 0 := fun h0 => hnz p hpI (by rw [hr, h0, mul_zero])
        rw [hr, ← sq, map_pow, quadraticChar_sq_one hr0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2' : (∑ p ∈ Iint, (quadraticChar F (p.1 * p.1 - 2 * p.2) : ℤ)) = -(#Iint : ℤ) := by
      have hterm : ∀ p ∈ Iint, (quadraticChar F (p.1 * p.1 - 2 * p.2) : ℤ) = -1 := by
        intro p hp
        obtain ⟨_, hnsq⟩ := mem_filter.mp hp
        exact quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    change (∑ p ∈ Iext, _) + (∑ p ∈ Iint, _) = _
    rw [h1, h2']
    ring
  have hsum_card : (#Iext : ℤ) + (#Iint : ℤ) = (#I₀ : ℤ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := I₀) (fun p : F × F => IsSquare (p.1 * p.1 - 2 * p.2))
  have hS_sq : S ^ 2 ≤ (Fintype.card F : ℤ) * (#I₀ : ℤ) := by
    have hS_eq : S = ∑ u ∈ U₀, ∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ) := by
      simp only [S, I₀, Finset.sum_product, Finset.sum_comm (s := X₀)]
    rw [hS_eq]
    have hcs : (∑ u ∈ U₀, ∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)) ^ 2 ≤
        (#U₀ : ℤ) * ∑ u ∈ U₀, (∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)) ^ 2 := by
      let f : F → ℤ := fun u => ∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)
      have hnn : 0 ≤ ∑ a ∈ U₀, ∑ b ∈ U₀, (f a - f b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ a ∈ U₀, ∑ b ∈ U₀, (f a - f b) ^ 2) =
          2 * ((#U₀ : ℤ) * ∑ u ∈ U₀, (f u) ^ 2 - (∑ u ∈ U₀, f u) ^ 2) := by
        have h1 : (∑ a ∈ U₀, ∑ b ∈ U₀, (f a - f b) ^ 2) =
            (∑ a ∈ U₀, ∑ _b ∈ U₀, f a ^ 2) - (∑ a ∈ U₀, ∑ b ∈ U₀, 2 * f a * f b) +
            (∑ _a ∈ U₀, ∑ b ∈ U₀, f b ^ 2) := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hA : (∑ a ∈ U₀, ∑ _b ∈ U₀, f a ^ 2) = (#U₀ : ℤ) * ∑ a ∈ U₀, f a ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have hC : (∑ _a ∈ U₀, ∑ b ∈ U₀, f b ^ 2) = (#U₀ : ℤ) * ∑ b ∈ U₀, f b ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        have hB : (∑ a ∈ U₀, ∑ b ∈ U₀, 2 * f a * f b) = 2 * (∑ u ∈ U₀, f u) ^ 2 := by
          calc (∑ a ∈ U₀, ∑ b ∈ U₀, 2 * f a * f b)
              = ∑ a ∈ U₀, (2 * f a) * ∑ b ∈ U₀, f b :=
                Finset.sum_congr rfl fun a _ => (Finset.mul_sum U₀ f (2 * f a)).symm
            _ = (∑ a ∈ U₀, 2 * f a) * ∑ b ∈ U₀, f b := (Finset.sum_mul U₀ _ _).symm
            _ = (2 * ∑ a ∈ U₀, f a) * ∑ b ∈ U₀, f b := by rw [← Finset.mul_sum]
            _ = 2 * (∑ u ∈ U₀, f u) ^ 2 := by ring
        rw [h1, hA, hB, hC]
        ring
      change (∑ u ∈ U₀, f u) ^ 2 ≤ (#U₀ : ℤ) * ∑ u ∈ U₀, (f u) ^ 2
      linarith
    have hext : (∑ u ∈ U₀, (∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)) ^ 2) ≤
        ∑ u : F, (∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hexpand : (∑ u : F, (∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)) ^ 2) =
        ∑ x₁ ∈ X₀, ∑ x₂ ∈ X₀,
          ∑ u : F, (quadraticChar F (x₁ * x₁ - 2 * u) : ℤ) *
            (quadraticChar F (x₂ * x₂ - 2 * u) : ℤ) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
    have hinner : ∀ x₁ ∈ X₀, ∀ x₂ ∈ X₀,
        (∑ u : F, (quadraticChar F (x₁ * x₁ - 2 * u) : ℤ) *
          (quadraticChar F (x₂ * x₂ - 2 * u) : ℤ)) ≤
        if x₁ = x₂ then (Fintype.card F : ℤ) else 0 := by
      intro x₁ hx₁ x₂ hx₂
      by_cases heq : x₁ = x₂
      · subst heq
        rw [if_pos rfl]
        have hle1 : ∀ u : F, (quadraticChar F (x₁ * x₁ - 2 * u) : ℤ) *
            (quadraticChar F (x₁ * x₁ - 2 * u) : ℤ) ≤ 1 := by
          intro u
          by_cases h0 : x₁ * x₁ - 2 * u = 0
          · rw [h0, quadraticChar_zero]; norm_num
          · rw [← sq, quadraticChar_sq_one h0]
        calc (∑ u : F, _) ≤ ∑ _u : F, (1 : ℤ) := Finset.sum_le_sum fun u _ => hle1 u
          _ = (Fintype.card F : ℤ) := by simp
      · rw [if_neg heq]
        have hd : x₂ * x₂ - x₁ * x₁ ≠ 0 := by
          intro h0
          have hfac : (x₂ - x₁) * (x₂ + x₁) = 0 := by linear_combination h0
          rcases mul_eq_zero.mp hfac with hsub | hadd
          · exact heq (sub_eq_zero.mp hsub).symm
          · exact hneg x₂ hx₂ x₁ hx₁ (eq_neg_of_add_eq_zero_left hadd)
        have hbij : (∑ u : F, (quadraticChar F (x₁ * x₁ - 2 * u) : ℤ) *
              (quadraticChar F (x₂ * x₂ - 2 * u) : ℤ)) =
            ∑ v : F, (quadraticChar F v : ℤ) *
              (quadraticChar F (v + (x₂ * x₂ - x₁ * x₁)) : ℤ) := by
          refine Finset.sum_bij (fun u _ => x₁ * x₁ - 2 * u) (fun _ _ => mem_univ _) ?_ ?_ ?_
          · intro u₁ _ u₂ _ h
            have h2u : (2 : F) * u₁ = (2 : F) * u₂ := by linear_combination -h
            exact mul_left_cancel₀ h2 h2u
          · intro v _
            refine ⟨(2 : F)⁻¹ * (x₁ * x₁ - v), mem_univ _, ?_⟩
            field_simp
            ring
          · intro u _
            have : x₁ * x₁ - 2 * u + (x₂ * x₂ - x₁ * x₁) = x₂ * x₂ - 2 * u := by ring
            rw [this]
        rw [hbij, quad_sum_shift F h2 hd]
        norm_num
    have htot : (∑ x₁ ∈ X₀, ∑ x₂ ∈ X₀,
        ∑ u : F, (quadraticChar F (x₁ * x₁ - 2 * u) : ℤ) *
          (quadraticChar F (x₂ * x₂ - 2 * u) : ℤ)) ≤ (#X₀ : ℤ) * (Fintype.card F : ℤ) := by
      calc _ ≤ ∑ x₁ ∈ X₀, ∑ x₂ ∈ X₀, (if x₁ = x₂ then (Fintype.card F : ℤ) else 0) :=
            Finset.sum_le_sum fun x₁ hx₁ => Finset.sum_le_sum fun x₂ hx₂ => hinner x₁ hx₁ x₂ hx₂
        _ = ∑ x₁ ∈ X₀, (Fintype.card F : ℤ) := by
            refine Finset.sum_congr rfl fun x₁ hx₁ => by simp [hx₁]
        _ = (#X₀ : ℤ) * (Fintype.card F : ℤ) := by simp
    have hI0 : (#I₀ : ℤ) = (#X₀ : ℤ) * (#U₀ : ℤ) := by
      simp [I₀, Finset.card_product]
    have hU0nn : (0 : ℤ) ≤ (#U₀ : ℤ) := Nat.cast_nonneg _
    calc (∑ u ∈ U₀, ∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)) ^ 2
        ≤ (#U₀ : ℤ) * ∑ u ∈ U₀, (∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)) ^ 2 := hcs
      _ ≤ (#U₀ : ℤ) * ∑ u : F, (∑ x ∈ X₀, (quadraticChar F (x * x - 2 * u) : ℤ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hext hU0nn
      _ = (#U₀ : ℤ) * ∑ x₁ ∈ X₀, ∑ x₂ ∈ X₀,
            ∑ u : F, (quadraticChar F (x₁ * x₁ - 2 * u) : ℤ) *
              (quadraticChar F (x₂ * x₂ - 2 * u) : ℤ) := by rw [hexpand]
      _ ≤ (#U₀ : ℤ) * ((#X₀ : ℤ) * (Fintype.card F : ℤ)) :=
          mul_le_mul_of_nonneg_left htot hU0nn
      _ = (Fintype.card F : ℤ) * (#I₀ : ℤ) := by rw [hI0]; ring
  constructor
  · have : 2 * (#Iext : ℤ) - (#I₀ : ℤ) = S := by linarith
    rw [this]; exact hS_sq
  · have : 2 * (#Iint : ℤ) - (#I₀ : ℤ) = -S := by linarith
    rw [this, neg_sq]; exact hS_sq

-- Symmetric 2x2 matrix representation of (x, u, z) in odd characteristic
private def symM {F : Type} [Field F] (v : F × F × F) : Matrix (Fin 2) (Fin 2) F :=
  !![v.2.1, v.1; v.1, 2 * v.2.2]

private def oddB {F : Type} [Field F] (v w : F × F × F) : F :=
  v.1 * w.1 - v.2.1 * w.2.2 - w.2.1 * v.2.2

private def oddPhi {F : Type} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (v : F × F × F) :
    F × F × F :=
  let P := A * symM v * Aᵀ
  (P 0 1, P 0 0, (2 : F)⁻¹ * P 1 1)

private lemma symM_oddPhi {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) F) (v : F × F × F) :
    symM (oddPhi A v) = A * symM v * Aᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symM, oddPhi, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · field_simp

private lemma symM_injective {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    Function.Injective (symM (F := F)) := by
  rintro ⟨x₁, u₁, z₁⟩ ⟨x₂, u₂, z₂⟩ h
  have hx : x₁ = x₂ := by simpa [symM] using congrFun (congrFun h 0) 1
  have hu : u₁ = u₂ := by simpa [symM] using congrFun (congrFun h 0) 0
  have hz2 : (2 : F) * z₁ = (2 : F) * z₂ := by simpa [symM] using congrFun (congrFun h 1) 1
  exact Prod.ext hx (Prod.ext hu (mul_left_cancel₀ h2 hz2))

private lemma oddPhi_mul {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A B : Matrix (Fin 2) (Fin 2) F) (v : F × F × F) :
    oddPhi (A * B) v = oddPhi A (oddPhi B v) := by
  apply symM_injective h2
  rw [symM_oddPhi h2, symM_oddPhi h2, symM_oddPhi h2, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma oddPhi_one {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (v : F × F × F) :
    oddPhi 1 v = v := by
  apply symM_injective h2
  rw [symM_oddPhi h2]
  simp

private lemma oddPhi_smul {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) F) (c : F) (v : F × F × F) :
    oddPhi A (c • v) = c • oddPhi A v := by
  have hM : symM (c • v) = c • symM v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symM]; ring
  apply symM_injective h2
  have hM2 : symM (c • oddPhi A v) = c • symM (oddPhi A v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symM]; ring
  rw [symM_oddPhi h2, hM2, symM_oddPhi h2, hM, Matrix.mul_smul, Matrix.smul_mul]

private lemma oddB_oddPhi {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) F) (v w : F × F × F) :
    oddB (oddPhi A v) (oddPhi A w) = A.det ^ 2 * oddB v w := by
  have hdet_self : ∀ u : F × F × F, (symM u).det = -oddB u u := by
    intro u; simp [symM, oddB, Matrix.det_fin_two]; ring
  have hpol : ∀ a b : F × F × F, 2 * oddB a b = oddB (a + b) (a + b) - oddB a a - oddB b b := by
    intro a b; simp [oddB]; ring
  have hadd : symM (v + w) = symM v + symM w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symM]; ring
  have hphi_add : oddPhi A (v + w) = oddPhi A v + oddPhi A w := by
    apply symM_injective h2
    have hadd' : symM (oddPhi A v + oddPhi A w) = symM (oddPhi A v) + symM (oddPhi A w) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [symM]; ring
    rw [symM_oddPhi h2, hadd', symM_oddPhi h2, symM_oddPhi h2, hadd, Matrix.mul_add, Matrix.add_mul]
  have hdet_phi : ∀ u : F × F × F, oddB (oddPhi A u) (oddPhi A u) = A.det ^ 2 * oddB u u := by
    intro u
    have := congrArg Matrix.det (symM_oddPhi h2 A u)
    rw [hdet_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_self] at this
    linear_combination -this
  apply mul_left_cancel₀ h2
  rw [hpol, ← hphi_add, hdet_phi, hdet_phi, hdet_phi, mul_left_comm, hpol]
  ring

private lemma mat2_comm_nonscalar {F : Type} [Field F]
    {K A : Matrix (Fin 2) (Fin 2) F}
    (hns : ∀ c : F, K ≠ c • (1 : Matrix (Fin 2) (Fin 2) F))
    (hcomm : A * K = K * A) :
    ∃ α β : F, A = α • (1 : Matrix (Fin 2) (Fin 2) F) + β • K := by
  have h00 : (A * K) 0 0 = (K * A) 0 0 := congrFun (congrFun hcomm 0) 0
  have h01 : (A * K) 0 1 = (K * A) 0 1 := congrFun (congrFun hcomm 0) 1
  have h10 : (A * K) 1 0 = (K * A) 1 0 := congrFun (congrFun hcomm 1) 0
  have h11 : (A * K) 1 1 = (K * A) 1 1 := congrFun (congrFun hcomm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  by_cases hk01 : K 0 1 ≠ 0
  · refine ⟨A 0 0 - (A 0 1 / K 0 1) * K 0 0, A 0 1 / K 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp; field_simp
    · simp
      apply mul_right_cancel₀ hk01
      field_simp
      linear_combination -h00
    · simp
      apply mul_right_cancel₀ hk01
      field_simp
      linear_combination -h01
  · push Not at hk01
    by_cases hk10 : K 1 0 ≠ 0
    · refine ⟨A 0 0 - (A 1 0 / K 1 0) * K 0 0, A 1 0 / K 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simp
        apply mul_right_cancel₀ hk10
        field_simp
        linear_combination h00
      · simp; field_simp
      · simp
        apply mul_right_cancel₀ hk10
        field_simp
        linear_combination h10
    · push Not at hk10
      have hdiag : K 0 0 ≠ K 1 1 := by
        intro heq
        apply hns (K 0 0)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hk01, hk10, heq]
      have hdne : K 0 0 - K 1 1 ≠ 0 := sub_ne_zero.mpr hdiag
      have ha01 : A 0 1 = 0 := by
        have : A 0 1 * (K 0 0 - K 1 1) = 0 := by
          simp [hk01] at h01
          linear_combination -h01
        exact (mul_eq_zero.mp this).resolve_right hdne
      have ha10 : A 1 0 = 0 := by
        have : A 1 0 * (K 0 0 - K 1 1) = 0 := by
          simp [hk10] at h10
          linear_combination h10
        exact (mul_eq_zero.mp this).resolve_right hdne
      let β := (A 0 0 - A 1 1) / (K 0 0 - K 1 1)
      let α := A 0 0 - β * K 0 0
      refine ⟨α, β, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp [α, β]
      · simp [hk01, ha01]
      · simp [hk10, ha10]
      · simp [α, β]; field_simp; ring

private lemma pair_stab_le {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (p₁ p₂ : F × F)
    (h1 : p₁.1 * p₁.1 ≠ p₁.2 + p₁.2)
    (h2' : p₂.1 * p₂.1 ≠ p₂.2 + p₂.2)
    (hne : p₁ ≠ p₂)
    (hnadj : p₁.1 * p₂.1 ≠ p₁.2 + p₂.2) :
    #{A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} |
      (∃ c₁ : F, c₁ ≠ 0 ∧ oddPhi A.1 (p₁.1, p₁.2, 1) = c₁ • (p₁.1, p₁.2, 1)) ∧
      (∃ c₂ : F, c₂ ≠ 0 ∧ oddPhi A.1 (p₂.1, p₂.2, 1) = c₂ • (p₂.1, p₂.2, 1))} ≤
      2 * (Fintype.card F - 1) := by
  let v₁ : F × F × F := (p₁.1, p₁.2, 1)
  let v₂ : F × F × F := (p₂.1, p₂.2, 1)
  let M₁ := symM v₁
  let M₂ := symM v₂
  have hB1 : oddB v₁ v₁ ≠ 0 := by
    simp only [oddB, v₁, mul_one]; intro h; apply h1; linear_combination h
  have hB2 : oddB v₂ v₂ ≠ 0 := by
    simp only [oddB, v₂, mul_one]; intro h; apply h2'; linear_combination h
  have hB12 : oddB v₁ v₂ ≠ 0 := by
    simp only [oddB, v₁, v₂, mul_one]; intro h; apply hnadj; linear_combination h
  have hdet1 : M₁.det ≠ 0 := by
    have : M₁.det = -oddB v₁ v₁ := by simp [M₁, symM, oddB, Matrix.det_fin_two]; ring
    rw [this]; exact neg_ne_zero.mpr hB1
  have hdet2 : M₂.det ≠ 0 := by
    have : M₂.det = -oddB v₂ v₂ := by simp [M₂, symM, oddB, Matrix.det_fin_two]; ring
    rw [this]; exact neg_ne_zero.mpr hB2
  have hM1sym : M₁ᵀ = M₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, symM]
  have hM2sym : M₂ᵀ = M₂ := by ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, symM]
  let K : Matrix (Fin 2) (Fin 2) F := M₁ * M₂⁻¹
  have hM1inv : M₁ * M₁⁻¹ = 1 := Matrix.mul_nonsing_inv M₁ (isUnit_iff_ne_zero.mpr hdet1)
  have hM2inv : M₂ * M₂⁻¹ = 1 := Matrix.mul_nonsing_inv M₂ (isUnit_iff_ne_zero.mpr hdet2)
  have hM2inv' : M₂⁻¹ * M₂ = 1 := Matrix.nonsing_inv_mul M₂ (isUnit_iff_ne_zero.mpr hdet2)
  have hKns : ∀ c : F, K ≠ c • (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro c hc
    have hM12 : M₁ = c • M₂ := by
      calc M₁ = M₁ * (M₂⁻¹ * M₂) := by rw [hM2inv', Matrix.mul_one]
        _ = K * M₂ := by rw [Matrix.mul_assoc]
        _ = (c • (1 : Matrix (Fin 2) (Fin 2) F)) * M₂ := by rw [hc]
        _ = c • M₂ := by simp
    have h11 : (2 : F) = c * (2 : F) := by
      simpa [M₁, M₂, symM, v₁, v₂, mul_comm] using congrFun (congrFun hM12 1) 1
    have hc1 : c = 1 := by
      apply mul_right_cancel₀ h2
      linear_combination -h11
    rw [hc1, one_smul] at hM12
    have heqv := symM_injective h2 hM12
    dsimp only [v₁, v₂] at heqv
    have hx_eq : p₁.1 = p₂.1 := congrArg (fun t : F × F × F => t.1) heqv
    have hu_eq : p₁.2 = p₂.2 := congrArg (fun t : F × F × F => t.2.1) heqv
    exact hne (Prod.ext hx_eq hu_eq)
  have hM1Kt : M₁ * Kᵀ = K * M₁ := by
    have hM2invT : (M₂⁻¹)ᵀ = M₂⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hM2sym]
    calc M₁ * Kᵀ = M₁ * ((M₂⁻¹)ᵀ * M₁ᵀ) := by simp [K, Matrix.transpose_mul]
      _ = M₁ * (M₂⁻¹ * M₁) := by rw [hM2invT, hM1sym]
      _ = K * M₁ := by rw [Matrix.mul_assoc]
  let J : Matrix (Fin 2) (Fin 2) F := K - ((2 : F)⁻¹ * K.trace) • (1 : Matrix (Fin 2) (Fin 2) F)
  let S1 : Finset (Matrix (Fin 2) (Fin 2) F) :=
    (Finset.univ.erase (0 : F)).image fun s => s • (1 : Matrix (Fin 2) (Fin 2) F)
  let S2 : Finset (Matrix (Fin 2) (Fin 2) F) :=
    (Finset.univ.erase (0 : F)).image fun s => s • J
  have hsub : (Finset.univ.filter fun A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} =>
      (∃ c₁ : F, c₁ ≠ 0 ∧ oddPhi A.1 v₁ = c₁ • v₁) ∧
      (∃ c₂ : F, c₂ ≠ 0 ∧ oddPhi A.1 v₂ = c₂ • v₂)).image Subtype.val ⊆ S1 ∪ S2 := by
    intro X hX
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨⟨c₁, hc₁, hφ₁⟩, ⟨c₂, hc₂, hφ₂⟩⟩ := (mem_filter.mp hA).2
    have hB1' := oddB_oddPhi h2 A.1 v₁ v₁
    have hB2' := oddB_oddPhi h2 A.1 v₂ v₂
    have hB12' := oddB_oddPhi h2 A.1 v₁ v₂
    have hBsmul : ∀ (a b : F) (u w : F × F × F), oddB (a • u) (b • w) = a * b * oddB u w := by
      intro a b u w; simp [oddB]; ring
    rw [hφ₁, hBsmul] at hB1'
    rw [hφ₂, hBsmul] at hB2'
    rw [hφ₁, hφ₂, hBsmul] at hB12'
    have hc1sq : c₁ * c₁ = A.1.det ^ 2 := mul_right_cancel₀ hB1 hB1'
    have hc2sq : c₂ * c₂ = A.1.det ^ 2 := mul_right_cancel₀ hB2 hB2'
    have hc12 : c₁ * c₂ = A.1.det ^ 2 := mul_right_cancel₀ hB12 hB12'
    have hc_eq : c₁ = c₂ := mul_left_cancel₀ hc₁ (hc1sq.trans hc12.symm)
    subst hc_eq
    have hpm : c₁ = A.1.det ∨ c₁ = -A.1.det := by
      have : (c₁ - A.1.det) * (c₁ + A.1.det) = 0 := by linear_combination hc1sq
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hAM1 : A.1 * M₁ * A.1ᵀ = c₁ • M₁ := by
      rw [← symM_oddPhi h2, hφ₁]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, symM]; ring
    have hAM2 : A.1 * M₂ * A.1ᵀ = c₁ • M₂ := by
      rw [← symM_oddPhi h2, hφ₂]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, symM]; ring
    have hAtdet : A.1ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact A.2
    have hAtinv : A.1ᵀ * (A.1ᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAtdet)
    have hAtinv' : (A.1ᵀ)⁻¹ * A.1ᵀ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAtdet)
    have hAinv' : A.1⁻¹ * A.1 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr A.2)
    have hcomm : A.1 * K = K * A.1 := by
      have h1' : A.1 * M₁ = c₁ • (M₁ * (A.1ᵀ)⁻¹) := by
        calc A.1 * M₁ = (A.1 * M₁ * A.1ᵀ) * (A.1ᵀ)⁻¹ := by rw [Matrix.mul_assoc, hAtinv, Matrix.mul_one]
          _ = (c₁ • M₁) * (A.1ᵀ)⁻¹ := by rw [hAM1]
          _ = c₁ • (M₁ * (A.1ᵀ)⁻¹) := by rw [Matrix.smul_mul]
      have h2'' : (A.1ᵀ)⁻¹ * M₂⁻¹ = c₁⁻¹ • (M₂⁻¹ * A.1) := by
        have hstep : M₂ * (A.1ᵀ * (M₂⁻¹ * A.1)) = c₁ • (1 : Matrix (Fin 2) (Fin 2) F) := by
          calc M₂ * (A.1ᵀ * (M₂⁻¹ * A.1))
              = (A.1⁻¹ * A.1) * (M₂ * (A.1ᵀ * (M₂⁻¹ * A.1))) := by rw [hAinv', Matrix.one_mul]
            _ = A.1⁻¹ * ((A.1 * M₂ * A.1ᵀ) * M₂⁻¹ * A.1) := by simp only [Matrix.mul_assoc]
            _ = A.1⁻¹ * ((c₁ • M₂) * M₂⁻¹ * A.1) := by rw [hAM2]
            _ = c₁ • (A.1⁻¹ * ((M₂ * M₂⁻¹) * A.1)) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
            _ = c₁ • 1 := by rw [hM2inv, Matrix.one_mul, hAinv']
        calc (A.1ᵀ)⁻¹ * M₂⁻¹ = (A.1ᵀ)⁻¹ * M₂⁻¹ * (c₁⁻¹ • (c₁ • (1 : Matrix (Fin 2) (Fin 2) F))) := by
              rw [smul_smul, inv_mul_cancel₀ hc₁, one_smul, Matrix.mul_one]
          _ = c₁⁻¹ • ((A.1ᵀ)⁻¹ * (M₂⁻¹ * (M₂ * (A.1ᵀ * (M₂⁻¹ * A.1))))) := by
              rw [← hstep, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
          _ = c₁⁻¹ • (M₂⁻¹ * A.1) := by
              rw [← Matrix.mul_assoc M₂⁻¹ M₂, hM2inv', Matrix.one_mul,
                ← Matrix.mul_assoc (A.1ᵀ)⁻¹ A.1ᵀ, hAtinv', Matrix.one_mul]
      calc A.1 * K = (A.1 * M₁) * M₂⁻¹ := by rw [Matrix.mul_assoc]
        _ = (c₁ • (M₁ * (A.1ᵀ)⁻¹)) * M₂⁻¹ := by rw [h1']
        _ = c₁ • (M₁ * ((A.1ᵀ)⁻¹ * M₂⁻¹)) := by rw [Matrix.smul_mul, Matrix.mul_assoc]
        _ = c₁ • (M₁ * (c₁⁻¹ • (M₂⁻¹ * A.1))) := by rw [h2'']
        _ = (c₁ * c₁⁻¹) • (M₁ * M₂⁻¹ * A.1) := by
            rw [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = K * A.1 := by rw [mul_inv_cancel₀ hc₁, one_smul]
    obtain ⟨α, β, hAαβ⟩ := mat2_comm_nonscalar hKns hcomm
    have hAsqM1 : A.1 * A.1 * M₁ = c₁ • M₁ := by
      rw [← hAM1]
      have hM1At : M₁ * A.1ᵀ = A.1 * M₁ := by
        rw [hAαβ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
          Matrix.transpose_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hM1Kt]
      calc A.1 * A.1 * M₁ = A.1 * (A.1 * M₁) := by rw [Matrix.mul_assoc]
        _ = A.1 * (M₁ * A.1ᵀ) := by rw [hM1At]
        _ = A.1 * M₁ * A.1ᵀ := by rw [← Matrix.mul_assoc]
    have hAsq : A.1 * A.1 = c₁ • (1 : Matrix (Fin 2) (Fin 2) F) := by
      calc A.1 * A.1 = (A.1 * A.1 * M₁) * M₁⁻¹ := by rw [Matrix.mul_assoc, hM1inv, Matrix.mul_one]
        _ = (c₁ • M₁) * M₁⁻¹ := by rw [hAsqM1]
        _ = c₁ • 1 := by rw [Matrix.smul_mul, hM1inv]
    have hCH : A.1 * A.1 - A.1.trace • A.1 + A.1.det • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
    rcases hpm with hcpos | hcneg
    · -- c1 = det A => tr A * A = 2 * det A * I => A in S1
      have htrA : A.1.trace • A.1 = (2 * A.1.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [hAsq, hcpos] at hCH
        ext i j
        have := congrFun (congrFun hCH i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul] at this ⊢
        linear_combination -this
      have htr_ne : A.1.trace ≠ 0 := by
        intro htr0
        rw [htr0, zero_smul] at htrA
        have h00 := congrFun (congrFun htrA 0) 0
        simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] at h00
        exact mul_ne_zero h2 A.2 h00.symm
      have hA_eq : A.1 = (2 * A.1.det / A.1.trace) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        calc A.1 = A.1.trace⁻¹ • (A.1.trace • A.1) := by rw [smul_smul, inv_mul_cancel₀ htr_ne, one_smul]
          _ = A.1.trace⁻¹ • ((2 * A.1.det) • 1) := by rw [htrA]
          _ = (2 * A.1.det / A.1.trace) • 1 := by rw [smul_smul, div_eq_inv_mul]
      refine mem_union_left _ (mem_image.mpr ⟨2 * A.1.det / A.1.trace, ?_, hA_eq.symm⟩)
      exact mem_erase.mpr ⟨div_ne_zero (mul_ne_zero h2 A.2) htr_ne, mem_univ _⟩
    · -- c1 = -det A => tr A * A = 0 => tr A = 0 => A = beta * J in S2
      have htrA : A.1.trace • A.1 = 0 := by
        rw [hAsq, hcneg] at hCH
        ext i j
        have := congrFun (congrFun hCH i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul] at this ⊢
        linear_combination -this
      have htr0 : A.1.trace = 0 := by
        by_contra hne'
        have hA0 : A.1 = 0 := by
          calc A.1 = A.1.trace⁻¹ • (A.1.trace • A.1) := by
                rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
            _ = 0 := by rw [htrA, smul_zero]
        apply A.2
        rw [hA0, Matrix.det_zero]
      have htr_rel : 2 * α + β * K.trace = 0 := by
        have htr_calc : A.1.trace = 2 * α + β * K.trace := by
          rw [hAαβ]
          simp [Matrix.trace, Fin.sum_univ_two]
          ring
        rw [htr0] at htr_calc
        exact htr_calc.symm
      have hα_eq : α = -(2 : F)⁻¹ * β * K.trace := by
        apply mul_left_cancel₀ h2
        field_simp
        linear_combination htr_rel
      have hA_eq : A.1 = β • J := by
        rw [hAαβ, hα_eq]
        ext i j
        simp only [J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        rw [hβ0, zero_smul] at hA_eq
        apply A.2
        rw [hA_eq, Matrix.det_zero]
      exact mem_union_right _ (mem_image.mpr ⟨β, mem_erase.mpr ⟨hβ_ne, mem_univ _⟩, hA_eq.symm⟩)
  have hc1 : #(Finset.univ.filter fun A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} =>
      (∃ c₁ : F, c₁ ≠ 0 ∧ oddPhi A.1 v₁ = c₁ • v₁) ∧
      (∃ c₂ : F, c₂ ≠ 0 ∧ oddPhi A.1 v₂ = c₂ • v₂)) =
      #((Finset.univ.filter fun A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} =>
      (∃ c₁ : F, c₁ ≠ 0 ∧ oddPhi A.1 v₁ = c₁ • v₁) ∧
      (∃ c₂ : F, c₂ ≠ 0 ∧ oddPhi A.1 v₂ = c₂ • v₂)).image Subtype.val) :=
    (Finset.card_image_of_injective _ Subtype.val_injective).symm
  rw [hc1]
  calc _ ≤ #(S1 ∪ S2) := Finset.card_le_card hsub
    _ ≤ #S1 + #S2 := Finset.card_union_le S1 S2
    _ ≤ #(Finset.univ.erase (0 : F)) + #(Finset.univ.erase (0 : F)) :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (Fintype.card F - 1) := by
        rw [Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ]
        omega

private lemma quad_roots_le_two {F : Type} [Field F] [Fintype F] (α β : F) :
    #{u : F | u * u + α * u + β = 0} ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ #{u : F | u * u + α * u + β = 0} := hgt
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < #{u : F | u * u + α * u + β = 0})
  have h2' : 2 ≤ #((Finset.univ.filter fun u : F => u * u + α * u + β = 0).erase u₁) := by
    rw [Finset.card_erase_of_mem hu₁]; omega
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < #((Finset.univ.filter fun u : F => u * u + α * u + β = 0).erase u₁))
  have h1' : 1 ≤ #(((Finset.univ.filter fun u : F => u * u + α * u + β = 0).erase u₁).erase u₂) := by
    rw [Finset.card_erase_of_mem hu₂]; omega
  obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < #(((Finset.univ.filter fun u : F => u * u + α * u + β = 0).erase u₁).erase u₂))
  have hu₁eq : u₁ * u₁ + α * u₁ + β = 0 := (mem_filter.mp hu₁).2
  have hu₂ne : u₂ ≠ u₁ := (mem_erase.mp hu₂).1
  have hu₂eq : u₂ * u₂ + α * u₂ + β = 0 := (mem_filter.mp (mem_erase.mp hu₂).2).2
  have hu₃ne₂ : u₃ ≠ u₂ := (mem_erase.mp hu₃).1
  have hu₃ne₁ : u₃ ≠ u₁ := (mem_erase.mp (mem_erase.mp hu₃).2).1
  have hu₃eq : u₃ * u₃ + α * u₃ + β = 0 := (mem_filter.mp (mem_erase.mp (mem_erase.mp hu₃).2).2).2
  have h12 : (u₂ - u₁) * (u₂ + u₁ + α) = 0 := by linear_combination hu₂eq - hu₁eq
  have h13 : (u₃ - u₁) * (u₃ + u₁ + α) = 0 := by linear_combination hu₃eq - hu₁eq
  have hs12 : u₂ + u₁ + α = 0 := (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hu₂ne)
  have hs13 : u₃ + u₁ + α = 0 := (mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr hu₃ne₁)
  exact hu₃ne₂ (by linear_combination hs13 - hs12)

-- Projective congruence transitivity on Ext and Int
private lemma odd_ext_trans {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (v : F × F × F) (hs : ∃ s : F, s ≠ 0 ∧ oddB v v = s ^ 2) :
    ∃ (A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0}) (c : F),
      c ≠ 0 ∧ oddPhi A.1 v = c • (1, 0, 0) := by
  obtain ⟨s, hs0, hB⟩ := hs
  let a := v.2.1
  let b := v.1
  let d := 2 * v.2.2
  have hdetM : a * d - b ^ 2 = -s ^ 2 := by
    simp only [a, b, d, oddB] at hB ⊢
    linear_combination -hB
  have hM0 : symM ((1, 0, 0) : F × F × F) = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symM]
  suffices h : ∃ (A : Matrix (Fin 2) (Fin 2) F) (c : F),
      A.det ≠ 0 ∧ c ≠ 0 ∧ A * symM v * Aᵀ = c • !![0, 1; 1, 0] by
    obtain ⟨A, c, hAdet, hc, heq⟩ := h
    refine ⟨⟨A, hAdet⟩, c, hc, ?_⟩
    apply symM_injective h2
    rw [symM_oddPhi h2, heq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [symM]
  by_cases ha : a ≠ 0
  · let A₁ : Matrix (Fin 2) (Fin 2) F := !![1, 0; -b / a, 1]
    let C : Matrix (Fin 2) (Fin 2) F := !![1, a / s; 1, -a / s]
    refine ⟨C * A₁, 2 * a, ?_, mul_ne_zero h2 ha, ?_⟩
    · rw [Matrix.det_mul]
      have hd1 : A₁.det = 1 := by simp [A₁, Matrix.det_fin_two]
      have hdC : C.det = -(2 * a / s) := by simp [C, Matrix.det_fin_two]; field_simp; ring
      rw [hd1, hdC, mul_one]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h2 ha) hs0)
    · have hD : A₁ * symM v * A₁ᵀ = !![a, 0; 0, -s ^ 2 / a] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [A₁, symM, Matrix.mul_apply, Fin.sum_univ_two]
        · change a = a; rfl
        · change a * (-b / a) + b = 0; field_simp [ha]; ring
        · change -b / a * a + b = 0; field_simp [ha]; ring
        · change (-b / a * a + b) * (-b / a) + (-b / a * b + d) = -s ^ 2 / a
          field_simp [ha]
          linear_combination hdetM
      calc (C * A₁) * symM v * (C * A₁)ᵀ
          = C * (A₁ * symM v * A₁ᵀ) * Cᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = C * !![a, 0; 0, -s ^ 2 / a] * Cᵀ := by rw [hD]
        _ = (2 * a) • !![0, 1; 1, 0] := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;>
              field_simp [ha, hs0] <;> ring
  · push Not at ha
    by_cases hd' : d ≠ 0
    · let S : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 0]
      let A₁ : Matrix (Fin 2) (Fin 2) F := !![1, 0; -b / d, 1]
      let C : Matrix (Fin 2) (Fin 2) F := !![1, d / s; 1, -d / s]
      refine ⟨C * A₁ * S, 2 * d, ?_, mul_ne_zero h2 hd', ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul]
        have hdS : S.det = -1 := by simp [S, Matrix.det_fin_two]
        have hd1 : A₁.det = 1 := by simp [A₁, Matrix.det_fin_two]
        have hdC : C.det = -(2 * d / s) := by simp [C, Matrix.det_fin_two]; field_simp; ring
        rw [hdS, hd1, hdC]
        have hpos : 2 * d / s ≠ 0 := div_ne_zero (mul_ne_zero h2 hd') hs0
        simpa using hpos
      · have hS : S * symM v * Sᵀ = !![d, b; b, 0] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [S, symM, show v.2.1 = 0 from ha, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl
        have hb2 : b ^ 2 = s ^ 2 := by
          have h0 : 0 * d - b ^ 2 = -s ^ 2 := by rwa [ha] at hdetM
          linear_combination -h0
        have hD : A₁ * !![d, b; b, 0] * A₁ᵀ = !![d, 0; 0, -s ^ 2 / d] := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [A₁, Matrix.mul_apply, Fin.sum_univ_two]
          · field_simp [hd']; ring
          · field_simp [hd']; ring
          · field_simp [hd']; linear_combination -hb2
        calc (C * A₁ * S) * symM v * (C * A₁ * S)ᵀ
            = C * (A₁ * (S * symM v * Sᵀ) * A₁ᵀ) * Cᵀ := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = C * !![d, 0; 0, -s ^ 2 / d] * Cᵀ := by rw [hS, hD]
          _ = (2 * d) • !![0, 1; 1, 0] := by
              ext i j
              fin_cases i <;> fin_cases j <;>
                simp [C, Matrix.mul_apply, Fin.sum_univ_two] <;>
                field_simp [hd', hs0] <;> ring
    · push Not at hd'
      have hbne : b ≠ 0 := by
        intro hb0
        rw [ha, hb0] at hdetM
        exact hs0 (sq_eq_zero_iff.mp (by linear_combination hdetM))
      refine ⟨1, b, by simp, hbne, ?_⟩
      have hv2 : v.2.2 = 0 := (mul_eq_zero.mp hd').resolve_left h2
      ext i j; fin_cases i <;> fin_cases j <;> simp [symM, show v.2.1 = 0 from ha, hv2, b]

private lemma odd_int_trans {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (η : F) (hη : ¬ IsSquare η)
    (v : F × F × F) (hs : ∃ s : F, s ≠ 0 ∧ oddB v v = η * s ^ 2) :
    ∃ (A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0}) (c : F),
      c ≠ 0 ∧ oddPhi A.1 v = c • (0, 1, -(2 : F)⁻¹ * η) := by
  obtain ⟨s, hs0, hB⟩ := hs
  let a := v.2.1
  let b := v.1
  let d := 2 * v.2.2
  have hdetM : a * d - b ^ 2 = -η * s ^ 2 := by
    simp only [a, b, d, oddB] at hB ⊢
    linear_combination -hB
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_mul, zero_sub] at hdetM
    apply hη
    refine ⟨b / s, ?_⟩
    field_simp
    linear_combination hdetM
  let A₁ : Matrix (Fin 2) (Fin 2) F := !![1, 0; -b / a, 1]
  let C : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, a / s]
  refine ⟨⟨C * A₁, ?_⟩, a, ha, ?_⟩
  · rw [Matrix.det_mul]
    have hd1 : A₁.det = 1 := by simp [A₁, Matrix.det_fin_two]
    have hdC : C.det = a / s := by simp [C, Matrix.det_fin_two]
    rw [hd1, hdC, mul_one]
    exact div_ne_zero ha hs0
  · apply symM_injective h2
    rw [symM_oddPhi h2]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [C, A₁, symM, Matrix.mul_apply, Fin.sum_univ_two, a]
    · simp [C, A₁, symM, Matrix.mul_apply, Fin.sum_univ_two, a, b]; field_simp; ring
    · simp [C, A₁, symM, Matrix.mul_apply, Fin.sum_univ_two, a, b]; field_simp; ring
    · simp [C, A₁, symM, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      linear_combination a * hdetM

private lemma ext_stab_card {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    #{A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} |
      ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (1, 0, 0) = c • (1, 0, 0)} =
      2 * (Fintype.card F - 1) ^ 2 := by
  let S := Finset.univ.filter fun A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} =>
    ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (1, 0, 0) = c • (1, 0, 0)
  let nz := Finset.univ.erase (0 : F)
  let f : Bool × {x : F // x ≠ 0} × {y : F // y ≠ 0} →
      {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} := fun q =>
    if q.1 then ⟨!![q.2.1.1, 0; 0, q.2.2.1], by simp [Matrix.det_fin_two, q.2.1.2, q.2.2.2]⟩
    else ⟨!![0, q.2.1.1; q.2.2.1, 0], by
      simp [Matrix.det_fin_two, mul_ne_zero q.2.1.2 q.2.2.2]⟩
  have hc : #S = Fintype.card (Bool × {x : F // x ≠ 0} × {y : F // y ≠ 0}) := by
    refine (Finset.card_bij (fun q _ => f q) ?_ ?_ ?_).symm
    · rintro ⟨b, ⟨a, ha⟩, ⟨d, hd⟩⟩ _
      simp only [S, mem_filter, mem_univ, true_and, f]
      cases b
      · refine ⟨a * d, mul_ne_zero ha hd, ?_⟩
        apply symM_injective h2
        rw [symM_oddPhi h2]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [symM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      · refine ⟨a * d, mul_ne_zero ha hd, ?_⟩
        apply symM_injective h2
        rw [symM_oddPhi h2]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [symM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · rintro ⟨b₁, ⟨a₁, ha₁⟩, ⟨d₁, hd₁⟩⟩ _ ⟨b₂, ⟨a₂, ha₂⟩, ⟨d₂, hd₂⟩⟩ _ heq
      have hmat := congrArg Subtype.val heq
      cases b₁ <;> cases b₂
      · have h01 : a₁ = a₂ := by simpa [f] using congrFun (congrFun hmat 0) 1
        have h10 : d₁ = d₂ := by simpa [f] using congrFun (congrFun hmat 1) 0
        subst h01 h10; rfl
      · exfalso
        have h00 : (0 : F) = a₂ := by simpa [f] using congrFun (congrFun hmat 0) 0
        exact ha₂ h00.symm
      · exfalso
        have h00 : a₁ = 0 := by simpa [f] using congrFun (congrFun hmat 0) 0
        exact ha₁ h00
      · have h00 : a₁ = a₂ := by simpa [f] using congrFun (congrFun hmat 0) 0
        have h11 : d₁ = d₂ := by simpa [f] using congrFun (congrFun hmat 1) 1
        subst h00 h11; rfl
    · intro A hA
      obtain ⟨c, hc0, hφ⟩ := (mem_filter.mp hA).2
      have hM : A.1 * !![0, 1; 1, 0] * A.1ᵀ = c • !![0, 1; 1, 0] := by
        have h1 := symM_oddPhi h2 A.1 (1, 0, 0)
        rw [hφ] at h1
        have h2' : symM ((1, 0, 0) : F × F × F) = !![0, 1; 1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [symM]
        have h3' : symM (c • ((1, 0, 0) : F × F × F)) = c • !![0, 1; 1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [symM]
        rw [h2', h3'] at h1
        exact h1.symm
      have h00 : (2 : F) * (A.1 0 0 * A.1 0 1) = 0 := by
        have := congrFun (congrFun hM 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at this
        linear_combination this
      have h11 : (2 : F) * (A.1 1 0 * A.1 1 1) = 0 := by
        have := congrFun (congrFun hM 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at this
        linear_combination this
      have h00' : A.1 0 0 = 0 ∨ A.1 0 1 = 0 := mul_eq_zero.mp ((mul_eq_zero.mp h00).resolve_left h2)
      have h11' : A.1 1 0 = 0 ∨ A.1 1 1 = 0 := mul_eq_zero.mp ((mul_eq_zero.mp h11).resolve_left h2)
      rcases h00' with h00z | h01z
      · have h01ne : A.1 0 1 ≠ 0 := by
          intro h; apply A.2; simp [Matrix.det_fin_two, h00z, h]
        have h10ne : A.1 1 0 ≠ 0 := by
          intro h; apply A.2; simp [Matrix.det_fin_two, h00z, h]
        have h11z : A.1 1 1 = 0 := h11'.resolve_left h10ne
        refine ⟨(false, ⟨A.1 0 1, h01ne⟩, ⟨A.1 1 0, h10ne⟩), mem_univ _, ?_⟩
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [f, h00z, h11z]
      · have h00ne : A.1 0 0 ≠ 0 := by
          intro h; apply A.2; simp [Matrix.det_fin_two, h, h01z]
        have h11ne : A.1 1 1 ≠ 0 := by
          intro h; apply A.2; simp [Matrix.det_fin_two, h01z, h]
        have h10z : A.1 1 0 = 0 := h11'.resolve_right h11ne
        refine ⟨(true, ⟨A.1 0 0, h00ne⟩, ⟨A.1 1 1, h11ne⟩), mem_univ _, ?_⟩
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [f, h01z, h10z]
  rw [hc, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  have hnz : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    have := Fintype.card_subtype_compl (fun x : F => x = 0)
    have h1 : Fintype.card {x : F // x = 0} = 1 := Fintype.card_unique
    dsimp only [ne_eq] at this ⊢
    rw [this, h1]
  rw [hnz, sq]

private lemma int_stab_card {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (η : F) (hη : ¬ IsSquare η) :
    #{A : {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0} |
      ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (0, 1, -(2 : F)⁻¹ * η) = c • (0, 1, -(2 : F)⁻¹ * η)} =
      2 * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  let q := Fintype.card F
  let G2 := {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0}
  let v₀ : F × F × F := (0, 1, -(2 : F)⁻¹ * η)
  let M₀ : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, -η]
  have hM₀ : symM v₀ = M₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symM, v₀, M₀]
    field_simp
  have hη0 : η ≠ 0 := fun h => hη (h ▸ ⟨0, by simp⟩)
  let f : Bool × {p : F × F // p ≠ (0, 0)} → G2 := fun q =>
    let a := q.2.1.1
    let b := q.2.1.2
    if q.1 then ⟨!![a, b; η * b, a], by
      simp [Matrix.det_fin_two]
      intro h0
      have hsq : a ^ 2 = η * b ^ 2 := by linear_combination h0
      by_cases hb : b = 0
      · rw [hb, zero_pow two_ne_zero, mul_zero] at hsq
        exact q.2.2 (Prod.ext (sq_eq_zero_iff.mp hsq) hb)
      · exact hη ⟨a / b, by field_simp; linear_combination -hsq⟩⟩
    else ⟨!![a, b; -(η * b), -a], by
      simp [Matrix.det_fin_two]
      intro h0
      have hsq : a ^ 2 = η * b ^ 2 := by linear_combination -h0
      by_cases hb : b = 0
      · rw [hb, zero_pow two_ne_zero, mul_zero] at hsq
        exact q.2.2 (Prod.ext (sq_eq_zero_iff.mp hsq) hb)
      · exact hη ⟨a / b, by field_simp; linear_combination -hsq⟩⟩
  let S := Finset.univ.filter fun A : G2 => ∃ c : F, c ≠ 0 ∧ oddPhi A.1 v₀ = c • v₀
  have hc : #S = Fintype.card (Bool × {p : F × F // p ≠ (0, 0)}) := by
    refine (Finset.card_bij (fun q _ => f q) ?_ ?_ ?_).symm
    · rintro ⟨s, ⟨⟨a, b⟩, hp⟩⟩ _
      have hlam : a ^ 2 - η * b ^ 2 ≠ 0 := by
        intro h0
        by_cases hb : b = 0
        · rw [hb, zero_pow two_ne_zero, mul_zero, sub_zero] at h0
          exact hp (Prod.ext (sq_eq_zero_iff.mp h0) hb)
        · exact hη ⟨a / b, by field_simp; linear_combination -h0⟩
      simp only [S, mem_filter, mem_univ, true_and, f]
      cases s
      · refine ⟨a ^ 2 - η * b ^ 2, hlam, ?_⟩
        apply symM_injective h2
        have hsm : symM ((a ^ 2 - η * b ^ 2) • v₀) = (a ^ 2 - η * b ^ 2) • M₀ := by
          rw [← hM₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [symM]; ring
        rw [symM_oddPhi h2, hM₀, hsm]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      · refine ⟨a ^ 2 - η * b ^ 2, hlam, ?_⟩
        apply symM_injective h2
        have hsm : symM ((a ^ 2 - η * b ^ 2) • v₀) = (a ^ 2 - η * b ^ 2) • M₀ := by
          rw [← hM₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [symM]; ring
        rw [symM_oddPhi h2, hM₀, hsm]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [M₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · rintro ⟨s₁, ⟨⟨a₁, b₁⟩, hp₁⟩⟩ _ ⟨s₂, ⟨⟨a₂, b₂⟩, hp₂⟩⟩ _ heq
      have hmat := congrArg Subtype.val heq
      have ha : a₁ = a₂ := by
        cases s₁ <;> cases s₂ <;> simpa [f] using congrFun (congrFun hmat 0) 0
      have hb : b₁ = b₂ := by
        cases s₁ <;> cases s₂ <;> simpa [f] using congrFun (congrFun hmat 0) 1
      subst ha hb
      have hs : s₁ = s₂ := by
        cases s₁ <;> cases s₂
        · rfl
        · exfalso
          have h11 : -a₁ = a₁ := by simpa [f] using congrFun (congrFun hmat 1) 1
          have h10 : -(η * b₁) = η * b₁ := by simpa [f] using congrFun (congrFun hmat 1) 0
          have ha0 : a₁ = 0 := (mul_eq_zero.mp (show 2 * a₁ = 0 by linear_combination -h11)).resolve_left h2
          have hηb0 : η * b₁ = 0 := (mul_eq_zero.mp (show 2 * (η * b₁) = 0 by linear_combination -h10)).resolve_left h2
          exact hp₁ (Prod.ext ha0 ((mul_eq_zero.mp hηb0).resolve_left hη0))
        · exfalso
          have h11 : a₁ = -a₁ := by simpa [f] using congrFun (congrFun hmat 1) 1
          have h10 : η * b₁ = -(η * b₁) := by simpa [f] using congrFun (congrFun hmat 1) 0
          have ha0 : a₁ = 0 := (mul_eq_zero.mp (show 2 * a₁ = 0 by linear_combination h11)).resolve_left h2
          have hηb0 : η * b₁ = 0 := (mul_eq_zero.mp (show 2 * (η * b₁) = 0 by linear_combination h10)).resolve_left h2
          exact hp₁ (Prod.ext ha0 ((mul_eq_zero.mp hηb0).resolve_left hη0))
        · rfl
      subst hs; rfl
    · intro A hA
      obtain ⟨lam, hlam0, hφ⟩ := (mem_filter.mp hA).2
      have hM : A.1 * M₀ * A.1ᵀ = lam • M₀ := by
        have h1 := symM_oddPhi h2 A.1 v₀
        rw [hφ, hM₀] at h1
        have hsm : symM (lam • v₀) = lam • M₀ := by
          rw [← hM₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [symM]; ring
        rw [hsm] at h1
        exact h1.symm
      let a := A.1 0 0
      let b := A.1 0 1
      let c := A.1 1 0
      let d := A.1 1 1
      have h00 : a ^ 2 - η * b ^ 2 = lam := by
        have := congrFun (congrFun hM 0) 0
        simp [M₀, Matrix.mul_apply, Fin.sum_univ_two] at this
        linear_combination this
      have h01 : a * c - η * b * d = 0 := by
        have := congrFun (congrFun hM 0) 1
        simp [M₀, Matrix.mul_apply, Fin.sum_univ_two] at this
        linear_combination this
      have h11 : c ^ 2 - η * d ^ 2 = -η * lam := by
        have := congrFun (congrFun hM 1) 1
        simp [M₀, Matrix.mul_apply, Fin.sum_univ_two] at this
        linear_combination this
      have hp : (a, b) ≠ (0, 0) := by
        intro h0
        have ha0 : a = 0 := congrArg Prod.fst h0
        have hb0 : b = 0 := congrArg Prod.snd h0
        apply hlam0
        rw [← h00, ha0, hb0]; ring
      have hdet_sq : (a * d - b * c) ^ 2 = lam ^ 2 := by
        have := congrArg Matrix.det hM
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
        have hdM0 : M₀.det = -η := by simp [M₀, Matrix.det_fin_two]
        have hdsm : (lam • M₀).det = lam ^ 2 * (-η) := by
          simp [M₀, Matrix.det_fin_two]; ring
        rw [hdM0, hdsm] at this
        have hdA : A.1.det = a * d - b * c := Matrix.det_fin_two A.1
        rw [hdA] at this
        exact mul_right_cancel₀ (neg_ne_zero.mpr hη0) (by linear_combination this)
      have hpm : a * d - b * c = lam ∨ a * d - b * c = -lam := by
        have : (a * d - b * c - lam) * (a * d - b * c + lam) = 0 := by linear_combination hdet_sq
        rcases mul_eq_zero.mp this with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      rcases hpm with hpos | hneg
      · have hd_eq : d = a := by
          have : lam * d = lam * a := by
            linear_combination -d * h00 + a * hpos + b * h01
          exact mul_left_cancel₀ hlam0 this
        have hc_eq : c = η * b := by
          have : lam * c = lam * (η * b) := by
            linear_combination -c * h00 + η * b * hpos + a * h01
          exact mul_left_cancel₀ hlam0 this
        refine ⟨(true, ⟨(a, b), hp⟩), mem_univ _, ?_⟩
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [f, a, b, c, d, hc_eq, hd_eq]
      · have hd_eq : d = -a := by
          have : lam * d = lam * (-a) := by
            linear_combination -d * h00 + a * hneg + b * h01
          exact mul_left_cancel₀ hlam0 this
        have hc_eq : c = -(η * b) := by
          have : lam * c = lam * (-(η * b)) := by
            linear_combination -c * h00 + η * b * hneg + a * h01
          exact mul_left_cancel₀ hlam0 this
        refine ⟨(false, ⟨(a, b), hp⟩), mem_univ _, ?_⟩
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [f, a, b, c, d, hc_eq, hd_eq]
  rw [hc, Fintype.card_prod, Fintype.card_bool]
  have hp2 : Fintype.card {p : F × F // p ≠ (0, 0)} = q ^ 2 - 1 := by
    have := Fintype.card_subtype_compl (fun p : F × F => p = (0, 0))
    have h1 : Fintype.card {p : F × F // p = (0, 0)} = 1 := Fintype.card_unique
    have htot : Fintype.card (F × F) = q ^ 2 := by simp [q, Fintype.card_prod, sq]
    dsimp only [ne_eq] at this ⊢
    rw [this, htot, h1]
  rw [hp2]
  have hsq : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    simpa [mul_comm] using Nat.sq_sub_sq q 1
  rw [hsq]
  ring

private lemma branchOddLarge {N : ℕ} {S : Finset (Fin N)} {F : Type} [Field F] [Fintype F]
    {x u : Fin N → F} {r : ℕ}
    (hq : Fintype.card F ≤ r ^ 2)
    (hbig : 576 < Fintype.card F)
    (h2 : (2 : F) ≠ 0)
    (hoff : ∀ v ∈ S, x v * x v ≠ u v + u v)
    (hinj : ∀ v ∈ S, ∀ w ∈ S, x v = x w → u v = u w → v = w) :
    ∃ (t D B : ℕ) (A : Fin t → Finset (Fin N)),
      0 < D ∧ t ≤ 48 * r * D ∧ B * t ≤ 144 * D ^ 2 ∧
      #S * D ≤ ∑ i, #(A i) ∧
      (∀ i, A i ⊆ S) ∧
      (∀ i, ∀ v ∈ A i, ∀ w ∈ A i, v ≠ w → x v * x w ≠ u v + u w) ∧
      (∀ v w : Fin N, v ≠ w → #{i | v ∈ A i ∧ w ∈ A i} ≤ B) := by
  let q := Fintype.card F
  let G2 := {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0}
  obtain ⟨X₀, U₀, hdisj, hneg, hU5, hI80⟩ := odd_box_exists F h2 hbig
  let I₀ : Finset (F × F) := X₀ ×ˢ U₀
  let Iext := I₀.filter fun p => IsSquare (p.1 * p.1 - 2 * p.2)
  let Iint := I₀.filter fun p => ¬ IsSquare (p.1 * p.1 - 2 * p.2)
  obtain ⟨hbal_ext, hbal_int⟩ := box_ext_int_balance F h2 X₀ U₀ hdisj hneg
  have hI0_card : #I₀ = #X₀ * #U₀ := Finset.card_product X₀ U₀
  have hI80' : q ^ 3 ≤ 80 * (#I₀) ^ 2 := by simpa [q, hI0_card] using hI80
  have hI_min_bound : ∀ m : ℕ, (2 * (m : ℤ) - (#I₀ : ℤ)) ^ 2 ≤ (q : ℤ) * (#I₀ : ℤ) →
      19 * #I₀ ≤ 100 * m := by
    intro m hm
    have hIpos : 0 < #I₀ := by
      by_contra h0
      have h0' : #I₀ = 0 := by omega
      rw [h0'] at hI80'
      have : 0 < q ^ 3 := by positivity
      omega
    have h62 : (10000 : ℤ) * (q : ℤ) ≤ (62 ^ 2 : ℤ) * (#I₀ : ℤ) := by
      have h1 : (q : ℤ) ^ 3 ≤ 80 * (#I₀ : ℤ) ^ 2 := by exact_mod_cast hI80'
      have h2'' : (577 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hbig
      have hsq : (80 : ℤ) * ((10000 : ℤ) * (q : ℤ)) ^ 2 ≤ 80 * ((62 ^ 2 : ℤ) * (#I₀ : ℤ)) ^ 2 := by
        have hq3 : (80 : ℤ) * 10000 ^ 2 * (q : ℤ) ^ 2 ≤ 62 ^ 4 * (q : ℤ) ^ 3 := by nlinarith
        calc (80 : ℤ) * ((10000 : ℤ) * (q : ℤ)) ^ 2 = (80 : ℤ) * 10000 ^ 2 * (q : ℤ) ^ 2 := by ring
          _ ≤ 62 ^ 4 * (q : ℤ) ^ 3 := hq3
          _ ≤ 62 ^ 4 * (80 * (#I₀ : ℤ) ^ 2) := by nlinarith
          _ = 80 * ((62 ^ 2 : ℤ) * (#I₀ : ℤ)) ^ 2 := by ring
      nlinarith
    have hdiff_le : (100 : ℤ) * (2 * (m : ℤ) - (#I₀ : ℤ)) ≥ -62 * (#I₀ : ℤ) := by
      have hsq : (100 * (2 * (m : ℤ) - (#I₀ : ℤ))) ^ 2 ≤ (62 * (#I₀ : ℤ)) ^ 2 := by
        calc (100 * (2 * (m : ℤ) - (#I₀ : ℤ))) ^ 2
            = 10000 * (2 * (m : ℤ) - (#I₀ : ℤ)) ^ 2 := by ring
          _ ≤ 10000 * ((q : ℤ) * (#I₀ : ℤ)) := by nlinarith
          _ = (10000 * (q : ℤ)) * (#I₀ : ℤ) := by ring
          _ ≤ (62 ^ 2 * (#I₀ : ℤ)) * (#I₀ : ℤ) :=
              mul_le_mul_of_nonneg_right h62 (Nat.cast_nonneg _)
          _ = (62 * (#I₀ : ℤ)) ^ 2 := by ring
      nlinarith
    omega
  have hIext_lb : 19 * #I₀ ≤ 100 * #Iext := hI_min_bound #Iext hbal_ext
  have hIint_lb : 19 * #I₀ ≤ 100 * #Iint := hI_min_bound #Iint hbal_int
  let Mmin := min #Iext #Iint
  have hMmin_lb : 19 * #I₀ ≤ 100 * Mmin := by
    dsimp [Mmin]
    rcases min_cases #Iext #Iint with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact hIext_lb
    · exact hIint_lb
  have hI0_pos : 0 < #I₀ := by
    by_contra h0
    have h0' : #I₀ = 0 := by omega
    rw [h0'] at hI80'
    have : 0 < q ^ 3 := by positivity
    omega
  have hMmin_pos : 0 < Mmin := by omega
  -- Existence of a nonsquare in F
  have hnsq_ex : ∃ η : F, ¬ IsSquare η := by
    have hr2 : ringChar F ≠ 2 := by
      intro h; apply h2
      have h0 : (ringChar F : F) = 0 := CharP.cast_eq_zero F (ringChar F)
      simpa [h] using h0
    by_contra hall
    push Not at hall
    have hsum := quadraticChar_sum_zero (F := F) hr2
    have hpos : 0 < ∑ a : F, (quadraticChar F a : ℤ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun a : F => (quadraticChar F a : ℤ)) (mem_univ (0 : F)),
        quadraticChar_zero, zero_add]
      have hterm : ∀ a ∈ Finset.univ.erase (0 : F), (quadraticChar F a : ℤ) = 1 := by
        intro a ha
        obtain ⟨r, hr⟩ := hall a
        have hr0 : r ≠ 0 := fun h0 => (mem_erase.mp ha).1 (by rw [hr, h0, mul_zero])
        rw [hr, ← sq, map_pow, quadraticChar_sq_one hr0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ]
      omega
    omega
  obtain ⟨η, hη⟩ := hnsq_ex
  have hη_mul : ∀ a : F, a ≠ 0 → ¬ IsSquare a → ∃ s : F, s ≠ 0 ∧ a = η * s ^ 2 := by
    intro a ha0 hna
    have hχa : quadraticChar F a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hna
    have hχη : quadraticChar F η = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hη
    have hη0 : η ≠ 0 := fun h => hη (h ▸ ⟨0, by simp⟩)
    have hχq : quadraticChar F (a * η⁻¹) = 1 := by
      have hmul : quadraticChar F (a * η⁻¹) * quadraticChar F η = quadraticChar F a := by
        rw [← map_mul, inv_mul_cancel_right₀ hη0]
      rw [hχη, hχa] at hmul
      omega
    have hsq : IsSquare (a * η⁻¹) := by
      by_contra hns
      have hneg := quadraticChar_neg_one_iff_not_isSquare.mpr hns
      rw [hχq] at hneg
      norm_num at hneg
    obtain ⟨s, hs⟩ := hsq
    have hs0 : s ≠ 0 := by
      intro hs0; rw [hs0, mul_zero] at hs
      exact mul_ne_zero ha0 (inv_ne_zero hη0) hs
    refine ⟨s, hs0, ?_⟩
    have : a = η * (s * s) := by
      calc a = η * (a * η⁻¹) := by field_simp
        _ = η * (s * s) := by rw [hs]
    simpa [sq] using this
  -- Define the sampled independent sets A : G2 -> Finset (Fin N)
  let mapsTo (A : G2) (p q' : F × F) : Prop :=
    let res := oddPhi A.1 (p.1, p.2, 1)
    res.2.2 ≠ 0 ∧ res.1 / res.2.2 = q'.1 ∧ res.2.1 / res.2.2 = q'.2
  have hmapsTo_iff : ∀ (A : G2) (p q' : F × F),
      mapsTo A p q' ↔ ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (p.1, p.2, 1) = c • (q'.1, q'.2, 1) := by
    intro A p q'
    constructor
    · rintro ⟨hz, hx', hu'⟩
      refine ⟨(oddPhi A.1 (p.1, p.2, 1)).2.2, hz, ?_⟩
      apply Prod.ext
      · change (oddPhi A.1 (p.1, p.2, 1)).1 = (oddPhi A.1 (p.1, p.2, 1)).2.2 * q'.1
        rw [← hx', mul_div_cancel₀ _ hz]
      · apply Prod.ext
        · change (oddPhi A.1 (p.1, p.2, 1)).2.1 = (oddPhi A.1 (p.1, p.2, 1)).2.2 * q'.2
          rw [← hu', mul_div_cancel₀ _ hz]
        · simp
    · rintro ⟨c, hc, heq⟩
      have hz : (oddPhi A.1 (p.1, p.2, 1)).2.2 = c := by
        simpa using congrArg (fun t => t.2.2) heq
      have hx' : (oddPhi A.1 (p.1, p.2, 1)).1 = c * q'.1 := by
        simpa using congrArg Prod.fst heq
      have hu' : (oddPhi A.1 (p.1, p.2, 1)).2.1 = c * q'.2 := by
        simpa using congrArg (fun t => t.2.1) heq
      refine ⟨hz.symm ▸ hc, ?_, ?_⟩
      · rw [hx', hz, mul_div_cancel_left₀ _ hc]
      · rw [hu', hz, mul_div_cancel_left₀ _ hc]
  let Aset (A : G2) : Finset (Fin N) :=
    S.filter fun v => ∃ q' ∈ I₀, mapsTo A (x v, u v) q'
  -- Independence of Aset A
  have hind : ∀ (A : G2), ∀ v ∈ Aset A, ∀ w ∈ Aset A, v ≠ w → x v * x w ≠ u v + u w := by
    intro A v hv w hw _ hadj
    obtain ⟨q₁, hq₁, h1⟩ := (mem_filter.mp hv).2
    obtain ⟨q₂, hq₂, h2''⟩ := (mem_filter.mp hw).2
    obtain ⟨c₁, hc₁, he₁⟩ := (hmapsTo_iff A _ _).mp h1
    obtain ⟨c₂, hc₂, he₂⟩ := (hmapsTo_iff A _ _).mp h2''
    have hB0 : oddB (x v, u v, 1) (x w, u w, 1) = 0 := by
      simp only [oddB, mul_one]; linear_combination hadj
    have hB' := oddB_oddPhi h2 A.1 (x v, u v, 1) (x w, u w, 1)
    rw [hB0, mul_zero, he₁, he₂] at hB'
    have hBsmul : oddB (c₁ • (q₁.1, q₁.2, 1)) (c₂ • (q₂.1, q₂.2, 1)) =
        c₁ * c₂ * (q₁.1 * q₂.1 - q₁.2 - q₂.2) := by
      simp [oddB]; ring
    rw [hBsmul] at hB'
    have hqeq : q₁.1 * q₂.1 = q₁.2 + q₂.2 := by
      have := (mul_eq_zero.mp hB').resolve_left (mul_ne_zero hc₁ hc₂)
      linear_combination this
    exact hdisj q₁.1 (mem_product.mp hq₁).1 q₂.1 (mem_product.mp hq₂).1
      q₁.2 (mem_product.mp hq₁).2 q₂.2 (mem_product.mp hq₂).2 hqeq
  -- Helper: fiber size of A in G2 mapping [v] to [w] equals stab size
  have hfiber_eq : ∀ (v w : F × F × F) (A₀ : G2) (c₀ : F), c₀ ≠ 0 →
      oddPhi A₀.1 v = c₀ • w →
      #{A : G2 | ∃ c : F, c ≠ 0 ∧ oddPhi A.1 v = c • w} =
      #{A : G2 | ∃ c : F, c ≠ 0 ∧ oddPhi A.1 w = c • w} := by
    intro v w A₀ c₀ hc₀ hA₀
    have hA₀inv : A₀.1⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero A₀.2
    let A₀inv : G2 := ⟨A₀.1⁻¹, hA₀inv⟩
    have hmul_id : A₀.1 * A₀.1⁻¹ = 1 := Matrix.mul_nonsing_inv A₀.1 (isUnit_iff_ne_zero.mpr A₀.2)
    have hmul_id' : A₀.1⁻¹ * A₀.1 = 1 := Matrix.nonsing_inv_mul A₀.1 (isUnit_iff_ne_zero.mpr A₀.2)
    refine Finset.card_bij (fun A _ => ⟨A.1 * A₀.1⁻¹, by rw [Matrix.det_mul]; exact mul_ne_zero A.2 hA₀inv⟩) ?_ ?_ ?_
    · intro A hA
      obtain ⟨c, hc, hφ⟩ := (mem_filter.mp hA).2
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨c * c₀⁻¹, mul_ne_zero hc (inv_ne_zero hc₀), ?_⟩
      have h1 : oddPhi A₀.1⁻¹ w = c₀⁻¹ • v := by
        have htmp := congrArg (oddPhi A₀.1⁻¹) hA₀
        rw [← oddPhi_mul h2, hmul_id', oddPhi_one h2, oddPhi_smul h2] at htmp
        rw [htmp, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
      rw [oddPhi_mul h2, h1, oddPhi_smul h2, hφ, smul_smul, mul_comm c₀⁻¹ c]
    · intro A₁ _ A₂ _ heq
      have h := congrArg (fun X : G2 => X.1 * A₀.1) heq
      simp only [Matrix.mul_assoc, hmul_id', Matrix.mul_one] at h
      exact Subtype.ext h
    · intro B hB
      obtain ⟨c, hc, hφ⟩ := (mem_filter.mp hB).2
      refine ⟨⟨B.1 * A₀.1, by rw [Matrix.det_mul]; exact mul_ne_zero B.2 A₀.2⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        refine ⟨c₀ * c, mul_ne_zero hc₀ hc, ?_⟩
        rw [oddPhi_mul h2, hA₀, oddPhi_smul h2, hφ, smul_smul]
      · apply Subtype.ext
        simp only [Matrix.mul_assoc, hmul_id, Matrix.mul_one]
  -- One-point inclusion count >= D := 2 * (q - 1)^2 * Mmin
  let D : ℕ := 2 * (q - 1) ^ 2 * Mmin
  have hDpos : 0 < D := by
    have hq1 : 0 < q - 1 := by omega
    positivity
  have hsum : #S * D ≤ ∑ A : G2, #(Aset A) := by
    have hswap : (∑ A : G2, #(Aset A)) = ∑ v ∈ S, #{A : G2 | ∃ q' ∈ I₀, mapsTo A (x v, u v) q'} := by
      simp only [Aset, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    have hsc : #S * D = ∑ _v ∈ S, D := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsc]
    refine Finset.sum_le_sum fun v hv => ?_
    have hB_nz : oddB (x v, u v, 1) (x v, u v, 1) ≠ 0 := by
      simp only [oddB, mul_one]; intro h; apply hoff v hv; linear_combination h
    -- Note that for fixed A and v, mapsTo A (x v, u v) q' has at most one q'
    have hdisj_q : ∀ (T : Finset (F × F)),
        T ⊆ I₀ →
        (∑ q' ∈ T, #{A : G2 | mapsTo A (x v, u v) q'}) ≤
          #{A : G2 | ∃ q' ∈ I₀, mapsTo A (x v, u v) q'} := by
      intro T hTI
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun A hA => ?_
        obtain ⟨q', hq'T, hAm⟩ := mem_biUnion.mp hA
        exact mem_filter.mpr ⟨mem_univ _, q', hTI hq'T, (mem_filter.mp hAm).2⟩
      · intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro A h1 h2''
        obtain ⟨hz, hx1, hu1⟩ := (mem_filter.mp h1).2
        obtain ⟨_, hx2, hu2⟩ := (mem_filter.mp h2'').2
        exact hne (Prod.ext (hx1.symm.trans hx2) (hu1.symm.trans hu2))
    by_cases hvext : IsSquare (oddB (x v, u v, 1) (x v, u v, 1))
    · obtain ⟨sv, hsv⟩ := hvext
      have hsv0 : sv ≠ 0 := fun h => hB_nz (by rw [hsv, h, mul_zero])
      obtain ⟨Av, cv, hcv, hAv⟩ := odd_ext_trans h2 (x v, u v, 1) ⟨sv, hsv0, by rw [sq, hsv]⟩
      have hterm : ∀ q' ∈ Iext, #{A : G2 | mapsTo A (x v, u v) q'} = 2 * (q - 1) ^ 2 := by
        intro q' hq'
        obtain ⟨hq'I, sq', hsq'⟩ := mem_filter.mp hq'
        have hq'B : oddB (q'.1, q'.2, 1) (q'.1, q'.2, 1) = sq' ^ 2 := by
          simp only [oddB, mul_one]; linear_combination hsq'
        have hsq'0 : sq' ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero] at hq'B
          apply hdisj q'.1 (mem_product.mp hq'I).1 q'.1 (mem_product.mp hq'I).1
            q'.2 (mem_product.mp hq'I).2 q'.2 (mem_product.mp hq'I).2
          simp only [oddB, mul_one] at hq'B; linear_combination hq'B
        obtain ⟨Aq, cq, hcq, hAq⟩ := odd_ext_trans h2 (q'.1, q'.2, 1) ⟨sq', hsq'0, hq'B⟩
        have hAqinv : Aq.1⁻¹.det ≠ 0 := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero Aq.2
        have hm1 : Aq.1⁻¹ * Aq.1 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr Aq.2)
        have hm2 : Aq.1 * Aq.1⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr Aq.2)
        have h1' : oddPhi Aq.1⁻¹ (1, 0, 0) = cq⁻¹ • (q'.1, q'.2, 1) := by
          have htmp := congrArg (oddPhi Aq.1⁻¹) hAq
          rw [← oddPhi_mul h2, hm1, oddPhi_one h2, oddPhi_smul h2] at htmp
          rw [htmp, smul_smul, inv_mul_cancel₀ hcq, one_smul]
        have hmap_vq : oddPhi (Aq.1⁻¹ * Av.1) (x v, u v, 1) = (cv * cq⁻¹) • (q'.1, q'.2, 1) := by
          rw [oddPhi_mul h2, hAv, oddPhi_smul h2, h1', smul_smul]
        have hrew : #{A : G2 | mapsTo A (x v, u v) q'} =
            #{A : G2 | ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (x v, u v, 1) = c • (q'.1, q'.2, 1)} := by
          congr 1; ext A; simp [hmapsTo_iff]
        rw [hrew]
        have h1 := hfiber_eq (x v, u v, 1) (q'.1, q'.2, 1)
          ⟨Aq.1⁻¹ * Av.1, by rw [Matrix.det_mul]; exact mul_ne_zero hAqinv Av.2⟩
          (cv * cq⁻¹) (mul_ne_zero hcv (inv_ne_zero hcq)) hmap_vq
        have h3'' : #{A : G2 | ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (q'.1, q'.2, 1) = c • (q'.1, q'.2, 1)} =
            #{A : G2 | ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (1, 0, 0) = c • (1, 0, 0)} := by
          -- Conjugate stabilizer: A fixes [q'] iff Aq * A * Aq^-1 fixes [(1,0,0)]
          refine Finset.card_bij (fun A _ => ⟨Aq.1 * A.1 * Aq.1⁻¹, by
            rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero Aq.2 A.2) hAqinv⟩) ?_ ?_ ?_
          · intro A hA
            obtain ⟨c, hc, hφ⟩ := (mem_filter.mp hA).2
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨c, hc, ?_⟩
            rw [oddPhi_mul h2, oddPhi_mul h2, h1', oddPhi_smul h2, hφ, oddPhi_smul h2,
              oddPhi_smul h2, hAq, smul_smul, smul_smul]
            have : cq⁻¹ * c * cq = c := by field_simp
            rw [this]
          · intro A₁ _ A₂ _ heq
            have h := congrArg (fun X : G2 => Aq.1⁻¹ * X.1 * Aq.1) heq
            simp only [Matrix.mul_assoc, hm1, Matrix.mul_one] at h
            rw [← Matrix.mul_assoc, hm1, Matrix.one_mul, ← Matrix.mul_assoc, hm1, Matrix.one_mul] at h
            exact Subtype.ext h
          · intro B hB
            obtain ⟨c, hc, hφ⟩ := (mem_filter.mp hB).2
            refine ⟨⟨Aq.1⁻¹ * B.1 * Aq.1, by
              rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hAqinv B.2) Aq.2⟩, ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]
              refine ⟨c, hc, ?_⟩
              rw [oddPhi_mul h2, oddPhi_mul h2, hAq, oddPhi_smul h2, hφ, oddPhi_smul h2,
                oddPhi_smul h2, h1', smul_smul, smul_smul]
              have : cq * c * cq⁻¹ = c := by field_simp
              rw [this]
            · apply Subtype.ext
              simp only [Matrix.mul_assoc, hm2, Matrix.mul_one]
              rw [← Matrix.mul_assoc, hm2, Matrix.one_mul]
        rw [h1, h3'', ext_stab_card h2]
      calc D ≤ 2 * (q - 1) ^ 2 * #Iext := Nat.mul_le_mul_left _ (min_le_left _ _)
        _ = ∑ q' ∈ Iext, (2 * (q - 1) ^ 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ q' ∈ Iext, #{A : G2 | mapsTo A (x v, u v) q'} :=
            (Finset.sum_congr rfl hterm).symm
        _ ≤ #{A : G2 | ∃ q' ∈ I₀, mapsTo A (x v, u v) q'} := hdisj_q Iext (Finset.filter_subset _ _)
    · obtain ⟨sv, hsv0, hsv⟩ := hη_mul _ hB_nz hvext
      obtain ⟨Av, cv, hcv, hAv⟩ := odd_int_trans h2 η hη (x v, u v, 1) ⟨sv, hsv0, hsv⟩
      have hterm : ∀ q' ∈ Iint, #{A : G2 | mapsTo A (x v, u v) q'} = 2 * (q - 1) * (q + 1) := by
        intro q' hq'
        obtain ⟨hq'I, hq'nsq⟩ := mem_filter.mp hq'
        have hq'nz : oddB (q'.1, q'.2, 1) (q'.1, q'.2, 1) ≠ 0 := by
          intro h0
          apply hdisj q'.1 (mem_product.mp hq'I).1 q'.1 (mem_product.mp hq'I).1
            q'.2 (mem_product.mp hq'I).2 q'.2 (mem_product.mp hq'I).2
          simp only [oddB, mul_one] at h0; linear_combination h0
        have hq'nsq' : ¬ IsSquare (oddB (q'.1, q'.2, 1) (q'.1, q'.2, 1)) := by
          simpa [oddB, two_mul, sub_sub] using hq'nsq
        obtain ⟨sq', hsq'0, hsq'⟩ := hη_mul _ hq'nz hq'nsq'
        obtain ⟨Aq, cq, hcq, hAq⟩ := odd_int_trans h2 η hη (q'.1, q'.2, 1) ⟨sq', hsq'0, hsq'⟩
        have hAqinv : Aq.1⁻¹.det ≠ 0 := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero Aq.2
        have hm1 : Aq.1⁻¹ * Aq.1 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr Aq.2)
        have hm2 : Aq.1 * Aq.1⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr Aq.2)
        have h1' : oddPhi Aq.1⁻¹ (0, 1, -(2 : F)⁻¹ * η) = cq⁻¹ • (q'.1, q'.2, 1) := by
          have htmp := congrArg (oddPhi Aq.1⁻¹) hAq
          rw [← oddPhi_mul h2, hm1, oddPhi_one h2, oddPhi_smul h2] at htmp
          rw [htmp, smul_smul, inv_mul_cancel₀ hcq, one_smul]
        have hmap_vq : oddPhi (Aq.1⁻¹ * Av.1) (x v, u v, 1) = (cv * cq⁻¹) • (q'.1, q'.2, 1) := by
          rw [oddPhi_mul h2, hAv, oddPhi_smul h2, h1', smul_smul]
        have hrew : #{A : G2 | mapsTo A (x v, u v) q'} =
            #{A : G2 | ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (x v, u v, 1) = c • (q'.1, q'.2, 1)} := by
          congr 1; ext A; simp [hmapsTo_iff]
        rw [hrew]
        have h1 := hfiber_eq (x v, u v, 1) (q'.1, q'.2, 1)
          ⟨Aq.1⁻¹ * Av.1, by rw [Matrix.det_mul]; exact mul_ne_zero hAqinv Av.2⟩
          (cv * cq⁻¹) (mul_ne_zero hcv (inv_ne_zero hcq)) hmap_vq
        have h3'' : #{A : G2 | ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (q'.1, q'.2, 1) = c • (q'.1, q'.2, 1)} =
            #{A : G2 | ∃ c : F, c ≠ 0 ∧ oddPhi A.1 (0, 1, -(2 : F)⁻¹ * η) = c • (0, 1, -(2 : F)⁻¹ * η)} := by
          refine Finset.card_bij (fun A _ => ⟨Aq.1 * A.1 * Aq.1⁻¹, by
            rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero Aq.2 A.2) hAqinv⟩) ?_ ?_ ?_
          · intro A hA
            obtain ⟨c, hc, hφ⟩ := (mem_filter.mp hA).2
            simp only [mem_filter, mem_univ, true_and]
            refine ⟨c, hc, ?_⟩
            rw [oddPhi_mul h2, oddPhi_mul h2, h1', oddPhi_smul h2, hφ, oddPhi_smul h2,
              oddPhi_smul h2, hAq, smul_smul, smul_smul]
            have : cq⁻¹ * c * cq = c := by field_simp
            rw [this]
          · intro A₁ _ A₂ _ heq
            have h := congrArg (fun X : G2 => Aq.1⁻¹ * X.1 * Aq.1) heq
            simp only [Matrix.mul_assoc, hm1, Matrix.mul_one] at h
            rw [← Matrix.mul_assoc, hm1, Matrix.one_mul, ← Matrix.mul_assoc, hm1, Matrix.one_mul] at h
            exact Subtype.ext h
          · intro B hB
            obtain ⟨c, hc, hφ⟩ := (mem_filter.mp hB).2
            refine ⟨⟨Aq.1⁻¹ * B.1 * Aq.1, by
              rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hAqinv B.2) Aq.2⟩, ?_, ?_⟩
            · simp only [mem_filter, mem_univ, true_and]
              refine ⟨c, hc, ?_⟩
              rw [oddPhi_mul h2, oddPhi_mul h2, hAq, oddPhi_smul h2, hφ, oddPhi_smul h2,
                oddPhi_smul h2, h1', smul_smul, smul_smul]
              have : cq * c * cq⁻¹ = c := by field_simp
              rw [this]
            · apply Subtype.ext
              simp only [Matrix.mul_assoc, hm2, Matrix.mul_one]
              rw [← Matrix.mul_assoc, hm2, Matrix.one_mul]
        rw [h1, h3'', int_stab_card h2 η hη]
      have hge_stab : 2 * (q - 1) ^ 2 ≤ 2 * (q - 1) * (q + 1) := by
        rw [sq, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      calc D ≤ 2 * (q - 1) ^ 2 * #Iint := Nat.mul_le_mul_left _ (min_le_right _ _)
        _ ≤ 2 * (q - 1) * (q + 1) * #Iint := Nat.mul_le_mul_right _ hge_stab
        _ = ∑ q' ∈ Iint, (2 * (q - 1) * (q + 1)) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ q' ∈ Iint, #{A : G2 | mapsTo A (x v, u v) q'} :=
            (Finset.sum_congr rfl hterm).symm
        _ ≤ #{A : G2 | ∃ q' ∈ I₀, mapsTo A (x v, u v) q'} := hdisj_q Iint (Finset.filter_subset _ _)
  -- Pair overlap bound B := 4 * (q - 1) * #I0 * #X0
  let B : ℕ := 4 * (q - 1) * #I₀ * #X₀
  have hov : ∀ v w : Fin N, v ≠ w → #{A : G2 | v ∈ Aset A ∧ w ∈ Aset A} ≤ B := by
    intro v w hvw
    by_cases hvS : v ∈ S
    swap
    · have : #{A : G2 | v ∈ Aset A ∧ w ∈ Aset A} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ h; exact hvS (mem_filter.mp h.1).1
      omega
    by_cases hwS : w ∈ S
    swap
    · have : #{A : G2 | v ∈ Aset A ∧ w ∈ Aset A} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ h; exact hwS (mem_filter.mp h.2).1
      omega
    by_cases hadj : x v * x w = u v + u w
    · have : #{A : G2 | v ∈ Aset A ∧ w ∈ Aset A} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ h; exact hind A v h.1 w h.2 hvw hadj
      omega
    let pv : F × F := (x v, u v)
    let pw : F × F := (x w, u w)
    have hpne : pv ≠ pw := fun h => hvw (hinj v hvS w hwS (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hBv : oddB (pv.1, pv.2, 1) (pv.1, pv.2, 1) ≠ 0 := by
      simp only [oddB, pv, mul_one]; intro h; apply hoff v hvS; linear_combination h
    have hBw : oddB (pw.1, pw.2, 1) (pw.1, pw.2, 1) ≠ 0 := by
      simp only [oddB, pw, mul_one]; intro h; apply hoff w hwS; linear_combination h
    let Jval : F := oddB (pv.1, pv.2, 1) (pw.1, pw.2, 1) ^ 2 /
      (oddB (pv.1, pv.2, 1) (pv.1, pv.2, 1) * oddB (pw.1, pw.2, 1) (pw.1, pw.2, 1))
    let goodPairs : Finset ((F × F) × (F × F)) :=
      (I₀ ×ˢ I₀).filter fun pq =>
        oddB (pq.1.1, pq.1.2, 1) (pq.2.1, pq.2.2, 1) ^ 2 =
          Jval * (oddB (pq.1.1, pq.1.2, 1) (pq.1.1, pq.1.2, 1) *
            oddB (pq.2.1, pq.2.2, 1) (pq.2.1, pq.2.2, 1))
    have hcov : (Finset.univ.filter fun A : G2 => v ∈ Aset A ∧ w ∈ Aset A) ⊆
        goodPairs.biUnion fun pq =>
          Finset.univ.filter fun A : G2 => mapsTo A pv pq.1 ∧ mapsTo A pw pq.2 := by
      intro A hA
      obtain ⟨hvA, hwA⟩ := (mem_filter.mp hA).2
      obtain ⟨q₁, hq₁, hm₁⟩ := (mem_filter.mp hvA).2
      obtain ⟨q₂, hq₂, hm₂⟩ := (mem_filter.mp hwA).2
      refine mem_biUnion.mpr ⟨(q₁, q₂), ?_, mem_filter.mpr ⟨mem_univ _, hm₁, hm₂⟩⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hq₁, hq₂⟩, ?_⟩
      obtain ⟨c₁, hc₁, he₁⟩ := (hmapsTo_iff A pv q₁).mp hm₁
      obtain ⟨c₂, hc₂, he₂⟩ := (hmapsTo_iff A pw q₂).mp hm₂
      have hB1 := oddB_oddPhi h2 A.1 (pv.1, pv.2, 1) (pv.1, pv.2, 1)
      have hB2 := oddB_oddPhi h2 A.1 (pw.1, pw.2, 1) (pw.1, pw.2, 1)
      have hB12 := oddB_oddPhi h2 A.1 (pv.1, pv.2, 1) (pw.1, pw.2, 1)
      have hBsmul : ∀ (a b : F) (v₁ v₂ : F × F × F), oddB (a • v₁) (b • v₂) = a * b * oddB v₁ v₂ := by
        intro a b v₁ v₂; simp [oddB]; ring
      rw [he₁, hBsmul] at hB1
      rw [he₂, hBsmul] at hB2
      rw [he₁, he₂, hBsmul] at hB12
      dsimp only [Jval]
      have hc22 : c₁ ^ 2 * c₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc₁) (pow_ne_zero 2 hc₂)
      apply mul_left_cancel₀ hc22
      have hL : c₁ ^ 2 * c₂ ^ 2 * oddB (q₁.1, q₁.2, 1) (q₂.1, q₂.2, 1) ^ 2 =
          A.1.det ^ 4 * oddB (pv.1, pv.2, 1) (pw.1, pw.2, 1) ^ 2 := by
        linear_combination (c₁ * c₂ * oddB (q₁.1, q₁.2, 1) (q₂.1, q₂.2, 1) +
          A.1.det ^ 2 * oddB (pv.1, pv.2, 1) (pw.1, pw.2, 1)) * hB12
      have hR : c₁ ^ 2 * c₂ ^ 2 * (oddB (q₁.1, q₁.2, 1) (q₁.1, q₁.2, 1) *
            oddB (q₂.1, q₂.2, 1) (q₂.1, q₂.2, 1)) =
          A.1.det ^ 4 * (oddB (pv.1, pv.2, 1) (pv.1, pv.2, 1) *
            oddB (pw.1, pw.2, 1) (pw.1, pw.2, 1)) := by
        linear_combination (c₂ * c₂ * oddB (q₂.1, q₂.2, 1) (q₂.1, q₂.2, 1)) * hB1 +
          (A.1.det ^ 2 * oddB (pv.1, pv.2, 1) (pv.1, pv.2, 1)) * hB2
      rw [hL, mul_left_comm, hR]
      field_simp [hBv, hBw]
    have hfiber_pair : ∀ pq ∈ goodPairs,
        #{A : G2 | mapsTo A pv pq.1 ∧ mapsTo A pw pq.2} ≤ 2 * (q - 1) := by
      intro pq _
      by_cases hem : (Finset.univ.filter fun A : G2 => mapsTo A pv pq.1 ∧ mapsTo A pw pq.2).Nonempty
      · obtain ⟨A₀, hA₀⟩ := hem
        obtain ⟨hm₁, hm₂⟩ := (mem_filter.mp hA₀).2
        obtain ⟨c₁₀, hc₁₀, he₁₀⟩ := (hmapsTo_iff A₀ pv pq.1).mp hm₁
        obtain ⟨c₂₀, hc₂₀, he₂₀⟩ := (hmapsTo_iff A₀ pw pq.2).mp hm₂
        have hA₀inv : A₀.1⁻¹.det ≠ 0 := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero A₀.2
        have hm1 : A₀.1⁻¹ * A₀.1 = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr A₀.2)
        have hcard_le : #{A : G2 | mapsTo A pv pq.1 ∧ mapsTo A pw pq.2} ≤
            #{A : G2 |
              (∃ c₁ : F, c₁ ≠ 0 ∧ oddPhi A.1 (pv.1, pv.2, 1) = c₁ • (pv.1, pv.2, 1)) ∧
              (∃ c₂ : F, c₂ ≠ 0 ∧ oddPhi A.1 (pw.1, pw.2, 1) = c₂ • (pw.1, pw.2, 1))} := by
          refine Finset.card_le_card_of_injOn
            (fun A : G2 => ⟨A₀.1⁻¹ * A.1, by rw [Matrix.det_mul]; exact mul_ne_zero hA₀inv A.2⟩) ?_ ?_
          · intro A hA
            obtain ⟨h1', h2''⟩ := (mem_filter.mp hA).2
            obtain ⟨c₁, hc₁, he₁⟩ := (hmapsTo_iff A pv pq.1).mp h1'
            obtain ⟨c₂, hc₂, he₂⟩ := (hmapsTo_iff A pw pq.2).mp h2''
            have hinv1 : oddPhi A₀.1⁻¹ (pq.1.1, pq.1.2, 1) = c₁₀⁻¹ • (pv.1, pv.2, 1) := by
              have htmp := congrArg (oddPhi A₀.1⁻¹) he₁₀
              rw [← oddPhi_mul h2, hm1, oddPhi_one h2, oddPhi_smul h2] at htmp
              rw [htmp, smul_smul, inv_mul_cancel₀ hc₁₀, one_smul]
            have hinv2 : oddPhi A₀.1⁻¹ (pq.2.1, pq.2.2, 1) = c₂₀⁻¹ • (pw.1, pw.2, 1) := by
              have htmp := congrArg (oddPhi A₀.1⁻¹) he₂₀
              rw [← oddPhi_mul h2, hm1, oddPhi_one h2, oddPhi_smul h2] at htmp
              rw [htmp, smul_smul, inv_mul_cancel₀ hc₂₀, one_smul]
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
            exact ⟨⟨c₁ * c₁₀⁻¹, mul_ne_zero hc₁ (inv_ne_zero hc₁₀), by
                rw [oddPhi_mul h2, he₁, oddPhi_smul h2, hinv1, smul_smul]⟩,
              ⟨c₂ * c₂₀⁻¹, mul_ne_zero hc₂ (inv_ne_zero hc₂₀), by
                rw [oddPhi_mul h2, he₂, oddPhi_smul h2, hinv2, smul_smul]⟩⟩
          · intro A₁ _ A₂ _ heq
            have h := congrArg (fun X : G2 => A₀.1 * X.1) heq
            have hm2 : A₀.1 * A₀.1⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr A₀.2)
            simp only [← Matrix.mul_assoc, hm2, Matrix.one_mul] at h
            exact Subtype.ext h
        exact hcard_le.trans (pair_stab_le h2 pv pw (hoff v hvS) (hoff w hwS) hpne hadj)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty]
        exact Nat.zero_le _
    have hgood_card : #goodPairs ≤ 2 * #I₀ * #X₀ := by
      have h1 : goodPairs ⊆ (I₀ ×ˢ X₀).biUnion fun qx =>
          (Finset.univ.filter fun u₂ : F =>
            u₂ * u₂ + (2 * (qx.1.2 - qx.1.1 * qx.2 + Jval * (qx.1.1 * qx.1.1 - 2 * qx.1.2))) * u₂ +
              ((qx.1.1 * qx.2 - qx.1.2) ^ 2 - Jval * (qx.1.1 * qx.1.1 - 2 * qx.1.2) * (qx.2 * qx.2)) = 0).image
            fun u₂ => (qx.1, (qx.2, u₂)) := by
        rintro ⟨q₁, ⟨x₂, u₂⟩⟩ hpq
        obtain ⟨hmem, heq⟩ := mem_filter.mp hpq
        obtain ⟨hq₁, hq₂⟩ := mem_product.mp hmem
        refine mem_biUnion.mpr ⟨(q₁, x₂), mem_product.mpr ⟨hq₁, (mem_product.mp hq₂).1⟩, ?_⟩
        refine mem_image.mpr ⟨u₂, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        simp only [oddB, mul_one] at heq
        linear_combination heq
      calc #goodPairs ≤ #((I₀ ×ˢ X₀).biUnion _) := Finset.card_le_card h1
        _ ≤ ∑ qx ∈ I₀ ×ˢ X₀, #((Finset.univ.filter fun u₂ : F => _).image _) := Finset.card_biUnion_le
        _ ≤ ∑ qx ∈ I₀ ×ˢ X₀, 2 := Finset.sum_le_sum fun qx _ =>
            Finset.card_image_le.trans (quad_roots_le_two _ _)
        _ = 2 * #I₀ * #X₀ := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul]; ring
    calc #{A : G2 | v ∈ Aset A ∧ w ∈ Aset A}
        ≤ #(goodPairs.biUnion _) := Finset.card_le_card hcov
      _ ≤ ∑ pq ∈ goodPairs, #{A : G2 | mapsTo A pv pq.1 ∧ mapsTo A pw pq.2} := Finset.card_biUnion_le
      _ ≤ ∑ _pq ∈ goodPairs, (2 * (q - 1)) := Finset.sum_le_sum hfiber_pair
      _ = #goodPairs * (2 * (q - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * #I₀ * #X₀) * (2 * (q - 1)) := Nat.mul_le_mul_right _ hgood_card
      _ = B := by dsimp [B]; ring
  -- Check the two arithmetic inequalities:
  -- 1) Fintype.card G2 <= 48 * r * D
  -- 2) B * Fintype.card G2 <= 144 * D ^ 2
  have hcardG2 : Fintype.card G2 = q * (q - 1) * (q - 1) * (q + 1) := card_GL2 F
  have ht : Fintype.card G2 ≤ 48 * r * D := by
    rw [hcardG2]
    dsimp [D]
    have hcancel : q * (q + 1) ≤ 96 * r * Mmin := by
      have hsq : (q * (q + 1)) ^ 2 ≤ (96 * r * Mmin) ^ 2 := by
        have h1 : (19 * #I₀) ^ 2 ≤ (100 * Mmin) ^ 2 := Nat.pow_le_pow_left hMmin_lb 2
        have h2' : q ^ 3 ≤ 80 * (#I₀) ^ 2 := by simpa [hI0_card] using hI80
        have hq1_le : (q + 1) ^ 2 ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h3' : 80 * 10000 * (q + 1) ^ 2 ≤ 96 ^ 2 * 19 ^ 2 * q ^ 2 := by
          calc 80 * 10000 * (q + 1) ^ 2
              ≤ 80 * 10000 * (2 * q) ^ 2 := Nat.mul_le_mul_left _ hq1_le
            _ = 3200000 * q ^ 2 := by ring
            _ ≤ 96 ^ 2 * 19 ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ (by decide)
        have h4' : 80 * 10000 * (q * (q + 1)) ^ 2 ≤ 96 ^ 2 * q * (80 * (19 * #I₀) ^ 2) := by
          calc 80 * 10000 * (q * (q + 1)) ^ 2 = q ^ 2 * (80 * 10000 * (q + 1) ^ 2) := by ring
            _ ≤ q ^ 2 * (96 ^ 2 * 19 ^ 2 * q ^ 2) := Nat.mul_le_mul_left _ h3'
            _ = 96 ^ 2 * 19 ^ 2 * q * q ^ 3 := by ring
            _ ≤ 96 ^ 2 * 19 ^ 2 * q * (80 * (#I₀) ^ 2) := Nat.mul_le_mul_left _ h2'
            _ = 96 ^ 2 * q * (80 * (19 * #I₀) ^ 2) := by ring
        have h5' : 80 * 10000 * (q * (q + 1)) ^ 2 ≤ 80 * 10000 * (96 * r * Mmin) ^ 2 := by
          calc 80 * 10000 * (q * (q + 1)) ^ 2
              ≤ 96 ^ 2 * q * (80 * (19 * #I₀) ^ 2) := h4'
            _ ≤ 96 ^ 2 * r ^ 2 * (80 * (100 * Mmin) ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) (Nat.mul_le_mul_left _ h1)
            _ = 80 * 10000 * (96 * r * Mmin) ^ 2 := by ring
        exact Nat.le_of_mul_le_mul_left h5' (by decide)
      exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) hsq
    calc q * (q - 1) * (q - 1) * (q + 1) = (q - 1) ^ 2 * (q * (q + 1)) := by ring
      _ ≤ (q - 1) ^ 2 * (96 * r * Mmin) := Nat.mul_le_mul_left _ hcancel
      _ = 48 * r * (2 * (q - 1) ^ 2 * Mmin) := by ring
  have hB : B * Fintype.card G2 ≤ 144 * D ^ 2 := by
    rw [hcardG2]
    dsimp [B, D]
    have hmain : #I₀ * #X₀ * q * (q + 1) ≤ 144 * (q - 1) * Mmin ^ 2 := by
      have h1 : (19 * #I₀) ^ 2 ≤ (100 * Mmin) ^ 2 := Nat.pow_le_pow_left hMmin_lb 2
      have h2' : 10000 * q * (q + 1) ≤ 144 * 19 ^ 2 * (q - 1) * #U₀ := by
        have hlin : 50000 * (q + 1) ≤ 144 * 19 ^ 2 * (q - 1) := by omega
        have h5 : 5 * (10000 * q * (q + 1)) ≤ 5 * (144 * 19 ^ 2 * (q - 1) * #U₀) := by
          calc 5 * (10000 * q * (q + 1)) = q * (50000 * (q + 1)) := by ring
            _ ≤ q * (144 * 19 ^ 2 * (q - 1)) := Nat.mul_le_mul_left q hlin
            _ = 144 * 19 ^ 2 * (q - 1) * q := by ring
            _ ≤ 144 * 19 ^ 2 * (q - 1) * (5 * #U₀) := Nat.mul_le_mul_left _ hU5
            _ = 5 * (144 * 19 ^ 2 * (q - 1) * #U₀) := by ring
        exact Nat.le_of_mul_le_mul_left h5 (by decide)
      have h3' : 10000 * (#I₀ * #X₀ * q * (q + 1)) ≤ 10000 * (144 * (q - 1) * Mmin ^ 2) := by
        calc 10000 * (#I₀ * #X₀ * q * (q + 1))
            = #I₀ * #X₀ * (10000 * q * (q + 1)) := by ring
          _ ≤ #I₀ * #X₀ * (144 * 19 ^ 2 * (q - 1) * #U₀) := Nat.mul_le_mul_left _ h2'
          _ = 144 * (q - 1) * (19 * (#X₀ * #U₀)) ^ 2 := by rw [hI0_card]; ring
          _ = 144 * (q - 1) * (19 * #I₀) ^ 2 := by rw [hI0_card]
          _ ≤ 144 * (q - 1) * (100 * Mmin) ^ 2 := Nat.mul_le_mul_left _ h1
          _ = 10000 * (144 * (q - 1) * Mmin ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h3' (by decide)
    calc 4 * (q - 1) * #I₀ * #X₀ * (q * (q - 1) * (q - 1) * (q + 1))
        = 4 * (q - 1) ^ 3 * (#I₀ * #X₀ * q * (q + 1)) := by ring
      _ ≤ 4 * (q - 1) ^ 3 * (144 * (q - 1) * Mmin ^ 2) := Nat.mul_le_mul_left _ hmain
      _ = 144 * (2 * (q - 1) ^ 2 * Mmin) ^ 2 := by ring
  exact ofFintype D B Aset hDpos ht hB hsum (fun _ => Finset.filter_subset _ _) hind hov

end OddChar

/- ============================================================================
   SECTION 3: Branch 3 (q > 576, char F = 2) via GL2(F) x Symplectic Tuples
   ============================================================================ -/

section CharTwo

private lemma card_span_fin_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {k : ℕ} (v : Fin k → V) (hli : LinearIndependent (ZMod 2) v) :
    Fintype.card (Submodule.span (ZMod 2) (Set.range v)) = 2 ^ k := by
  let b := Module.Basis.span hli
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2)
    (V := Submodule.span (ZMod 2) (Set.range v))
  rw [ZMod.card, Module.finrank_eq_card_basis b, Fintype.card_fin] at h1
  simpa [Nat.card_eq_fintype_card] using h1

private def orthSub {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) {k : ℕ} (v : Fin k → V) : Submodule (ZMod 2) V :=
  { carrier := {x : V | ∀ i : Fin k, β (v i) x = 0}
    add_mem' := fun hx hy i => by rw [map_add, hx i, hy i, add_zero]
    zero_mem' := fun _ => map_zero _
    smul_mem' := fun c _ hx i => by rw [map_smul, hx i, smul_zero] }

private lemma finrank_orth_sub {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hnondeg : ∀ x : V, (∀ y : V, β x y = 0) → x = 0)
    {k : ℕ} (v : Fin k → V) (hli : LinearIndependent (ZMod 2) v) :
    Module.finrank (ZMod 2) (orthSub β v) + k = Module.finrank (ZMod 2) V := by
  let L : V →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun x i => β (v i) x
      map_add' := fun x y => by funext i; simp
      map_smul' := fun c x => by funext i; simp }
  have hker : LinearMap.ker L = orthSub β v := by
    ext x; simp [L, orthSub, funext_iff]
  have hsurj : Function.Surjective L := by
    have hcard_dual : Module.finrank (ZMod 2) (LinearMap.range L) = k := by
      let dualMap : (Fin k → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V :=
        { toFun := fun c => ∑ i : Fin k, c i • β (v i)
          map_add' := fun c₁ c₂ => by
            ext x; simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by
            ext x; simp [mul_smul, Finset.smul_sum] }
      have hinj : Function.Injective dualMap := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have hsum0 : ∑ i : Fin k, c i • v i = 0 := by
          apply hnondeg
          intro y
          have hy := LinearMap.congr_fun hc y
          simpa [dualMap, map_sum, map_smul] using hy
        exact funext fun i => (Fintype.linearIndependent_iff.mp hli c hsum0) i
      by_contra hne
      have hlt : LinearMap.range L < ⊤ := by
        exact lt_top_iff_ne_top.mpr fun htop => by
          rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hne
          exact hne rfl
      obtain ⟨φ, hφ0, hφker⟩ : ∃ φ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2,
          φ ≠ 0 ∧ ∀ x : V, φ (L x) = 0 := by
        obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range L)
        have hWne : W ≠ ⊥ := by
          intro hbot
          have htop : LinearMap.range L = ⊤ := by
            have := hW.sup_eq_top
            rwa [hbot, sup_bot_eq] at this
          exact hlt.ne htop
        obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
        let bW := Module.Basis.ofVectorSpace (ZMod 2) W
        have hrepr_ne : bW.repr ⟨w, hwW⟩ ≠ 0 := by
          intro h0
          have hw' : (⟨w, hwW⟩ : W) = 0 := bW.repr.injective (h0.trans (map_zero _).symm)
          exact hw0 (congrArg Subtype.val hw')
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, bW.repr ⟨w, hwW⟩ i₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hrepr_ne (Finsupp.ext hall)
        let ψ : W →ₗ[ZMod 2] ZMod 2 := bW.coord i₀
        let projW := W.projectionOnto (LinearMap.range L) hW.symm
        refine ⟨ψ.comp projW, ?_, ?_⟩
        · intro h0
          have := LinearMap.congr_fun h0 w
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, projW, ψ,
            Module.Basis.coord_apply] at this
          rw [show w = (⟨w, hwW⟩ : W).1 from rfl,
            Submodule.projectionOnto_apply_left hW.symm ⟨w, hwW⟩] at this
          exact hi₀ this
        · intro x
          simp only [LinearMap.comp_apply, projW]
          rw [show L x = (⟨L x, LinearMap.mem_range_self L x⟩ : LinearMap.range L).1 from rfl,
            Submodule.projectionOnto_apply_right hW.symm ⟨L x, LinearMap.mem_range_self L x⟩,
            map_zero]
      let c : Fin k → ZMod 2 := fun i => φ (Pi.single i 1)
      have hc0 : c ≠ 0 := by
        intro hc0'
        apply hφ0
        refine LinearMap.ext fun y => ?_
        have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : ZMod 2) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hy, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, show φ (Pi.single i 1) = c i from rfl, hc0', Pi.zero_apply, smul_zero]
      have hdual0 : dualMap c = 0 := by
        ext x
        have hLx : L x = ∑ i : Fin k, (L x i) • Pi.single i (1 : ZMod 2) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        have h0 := hφker x
        rw [hLx, map_sum] at h0
        simp only [dualMap, LinearMap.zero_apply]
        simpa [c, L, smul_eq_mul, mul_comm] using h0
      exact hc0 (hinj (hdual0.trans (map_zero dualMap).symm))
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [hcard_dual, Module.finrank_pi, Fintype.card_fin])
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin, hker,
    add_comm] at hrk
  exact hrk

-- Count ordered linearly independent isotropic extensions of an isotropic r-tuple in a 2d-dim symplectic F2-space
private lemma count_iso_ext {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ x : V, β x x = 0)
    (hsym : ∀ x y : V, β x y = β y x)
    (hnondeg : ∀ x : V, (∀ y : V, β x y = 0) → x = 0)
    (d : ℕ) (hdim : Module.finrank (ZMod 2) V = 2 * d) :
    ∀ (s r : ℕ), r + s ≤ d →
    ∀ (u : Fin r → V),
      LinearIndependent (ZMod 2) u →
      (∀ i j, β (u i) (u j) = 0) →
      #{e : Fin s → V |
        LinearIndependent (ZMod 2) (Fin.append u e) ∧
        (∀ i j, β (Fin.append u e i) (Fin.append u e j) = 0)} =
      ∏ j ∈ Finset.range s, (2 ^ (2 * d - r - j) - 2 ^ (r + j)) := by
  intro s
  induction s with
  | zero =>
    intro r _ u hli hiso
    rw [Finset.prod_range_zero]
    have huniq : (Finset.univ.filter fun e : Fin 0 → V =>
        LinearIndependent (ZMod 2) (Fin.append u e) ∧
        (∀ i j, β (Fin.append u e i) (Fin.append u e j) = 0)) = Finset.univ := by
      ext e
      simp only [mem_filter, mem_univ, true_and, iff_true]
      have happ : Fin.append u e = u ∘ (finCongr (Nat.add_zero r)) := by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => Fin.elim0 b) i
        rw [Fin.append_left]
        exact congrArg u (Fin.ext (by simp)).symm
      rw [happ]
      exact ⟨hli.comp _ (finCongr (Nat.add_zero r)).injective, fun i j => hiso _ _⟩
    rw [huniq, Finset.card_univ, Fintype.card_unique]
  | succ s ih =>
    intro r hrs u hli hiso
    -- Split e : Fin (s + 1) -> V into e 0 : V and tail : Fin s -> V
    let S_all := Finset.univ.filter fun e : Fin (s + 1) → V =>
      LinearIndependent (ZMod 2) (Fin.append u e) ∧
      (∀ i j, β (Fin.append u e i) (Fin.append u e j) = 0)
    let Usub : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Set.range u)
    let Uorth : Submodule (ZMod 2) V := orthSub β u
    have hUle : Usub ≤ Uorth := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩ j
      exact hiso j i
    let choices : Finset V := Finset.univ.filter fun x => x ∈ Uorth ∧ x ∉ Usub
    have hchoices_card : #choices = 2 ^ (2 * d - r) - 2 ^ r := by
      have hcard_orth : Fintype.card Uorth = 2 ^ (2 * d - r) := by
        have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Uorth)
        have h2' : Module.finrank (ZMod 2) Uorth + r = 2 * d := by
          have := finrank_orth_sub β hnondeg u hli
          rwa [hdim] at this
        rw [ZMod.card, show Module.finrank (ZMod 2) Uorth = 2 * d - r by omega] at h1
        simpa [Nat.card_eq_fintype_card] using h1
      have hcard_sub : Fintype.card Usub = 2 ^ r := card_span_fin_two u hli
      have hadd : #choices + #(Finset.univ.filter fun x : V => x ∈ Usub) =
          #(Finset.univ.filter fun x : V => x ∈ Uorth) := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [choices, mem_union, mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.elim And.left (fun hx => hUle hx),
            fun hx => by by_cases h : x ∈ Usub; exact Or.inr h; exact Or.inl ⟨hx, h⟩⟩
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (mem_filter.mp hx1).2.2 (mem_filter.mp hx2).2
      have h1' : #(Finset.univ.filter fun x : V => x ∈ Uorth) = Fintype.card Uorth :=
        (Fintype.card_subtype (· ∈ Uorth)).symm
      have h2' : #(Finset.univ.filter fun x : V => x ∈ Usub) = Fintype.card Usub :=
        (Fintype.card_subtype (· ∈ Usub)).symm
      omega
    -- Fiber over x = e 0 in choices
    have hsplit : #S_all = ∑ x ∈ choices,
        #{t : Fin s → V |
          LinearIndependent (ZMod 2) (Fin.append (Fin.snoc u x) t) ∧
          (∀ i j, β (Fin.append (Fin.snoc u x) t i) (Fin.append (Fin.snoc u x) t j) = 0)} := by
      let equivApp : Fin (r + (s + 1)) ≃ Fin ((r + 1) + s) := finCongr (by omega)
      have happ_eq : ∀ (x : V) (t : Fin s → V),
          Fin.append u (Fin.cons x t) = Fin.append (Fin.snoc u x) t ∘ equivApp := by
        intro x t
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Function.comp_apply, Fin.append_left]
          have h1 : equivApp (Fin.castAdd (s + 1) a) = Fin.castAdd s a.castSucc :=
            Fin.ext (by simp [equivApp])
          rw [h1, Fin.append_left, Fin.snoc_castSucc]
        · refine Fin.cases ?_ (fun b' => ?_) b
          · simp only [Function.comp_apply, Fin.append_right, Fin.cons_zero]
            have h1 : equivApp (Fin.natAdd r 0) = Fin.castAdd s (Fin.last r) :=
              Fin.ext (by simp [equivApp])
            rw [h1, Fin.append_left, Fin.snoc_last]
          · simp only [Function.comp_apply, Fin.append_right, Fin.cons_succ]
            have h1 : equivApp (Fin.natAdd r b'.succ) = Fin.natAdd (r + 1) b' :=
              Fin.ext (by simp [equivApp]; omega)
            rw [h1, Fin.append_right]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun e _ => ⟨e 0, fun j => e j.succ⟩) ?_ ?_ ?_
      · intro e he
        obtain ⟨hli_e, hiso_e⟩ := (mem_filter.mp he).2
        have he_cons : e = Fin.cons (e 0) (fun j => e j.succ) := (Fin.cons_self_tail e).symm
        have hx_orth : e 0 ∈ Uorth := fun i => by
          have := hiso_e (Fin.castAdd (s + 1) i) (Fin.natAdd r 0)
          simpa [Fin.append_left, Fin.append_right] using this
        have hx_nmem : e 0 ∉ Usub := by
          intro hxmem
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hxmem
          let f : Fin (r + (s + 1)) → ZMod 2 :=
            Fin.append c (Fin.cons (1 : ZMod 2) (fun _ => 0))
          have hsum0 : ∑ i, f i • Fin.append u e i = 0 := by
            rw [Fin.sum_univ_add]
            have hleft : ∑ i : Fin r, f (Fin.castAdd (s + 1) i) • Fin.append u e (Fin.castAdd (s + 1) i) =
                e 0 := by
              simpa [f, Fin.append_left] using hc
            have hright : ∑ j : Fin (s + 1), f (Fin.natAdd r j) • Fin.append u e (Fin.natAdd r j) =
                e 0 := by
              rw [Fin.sum_univ_succ]
              simp [f, Fin.append_right]
            rw [hleft, hright]
            rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
          have hf0 := Fintype.linearIndependent_iff.mp hli_e f hsum0 (Fin.natAdd r 0)
          simp [f, Fin.append_right] at hf0
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx_orth, hx_nmem⟩,
          mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
        · rw [he_cons, happ_eq] at hli_e
          exact (linearIndependent_equiv equivApp).mp hli_e
        · rw [he_cons, happ_eq] at hiso_e
          intro i j
          simpa [Equiv.apply_symm_apply] using hiso_e (equivApp.symm i) (equivApp.symm j)
      · intro e₁ _ e₂ _ heq
        have h0 : e₁ 0 = e₂ 0 := congrArg Sigma.fst heq
        have ht : (fun j : Fin s => e₁ j.succ) = (fun j : Fin s => e₂ j.succ) := by
          have := congrArg Sigma.snd heq
          simpa using this
        funext j
        refine Fin.cases h0 (fun k => congrFun ht k) j
      · rintro ⟨x, t⟩ hxt
        obtain ⟨hx, ht⟩ := mem_sigma.mp hxt
        obtain ⟨hli_t, hiso_t⟩ := (mem_filter.mp ht).2
        refine ⟨Fin.cons x t, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [happ_eq]
          exact hli_t.comp _ equivApp.injective
        · rw [happ_eq]
          intro i j
          exact hiso_t (equivApp i) (equivApp j)
        · ext <;> simp
    rw [hsplit]
    have hterm : ∀ x ∈ choices,
        #{t : Fin s → V |
          LinearIndependent (ZMod 2) (Fin.append (Fin.snoc u x) t) ∧
          (∀ i j, β (Fin.append (Fin.snoc u x) t i) (Fin.append (Fin.snoc u x) t j) = 0)} =
        ∏ j ∈ Finset.range s, (2 ^ (2 * d - (r + 1) - j) - 2 ^ ((r + 1) + j)) := by
      intro x hx
      obtain ⟨hx_orth, hx_nmem⟩ := (mem_filter.mp hx).2
      have hli_ux : LinearIndependent (ZMod 2) (Fin.snoc u x) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hlast : c (Fin.last r) = 0 := by
          by_contra hne
          have hc1 : c (Fin.last r) = 1 :=
            (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hne
          rw [hc1, one_smul] at hc
          have hx_in : x ∈ Usub := by
            rw [Submodule.mem_span_range_iff_exists_fun]
            refine ⟨fun i => c i.castSucc, ?_⟩
            have h2x : ∑ i : Fin r, c i.castSucc • u i + x = 0 := hc
            have h20 : x + x = 0 := by
              rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
            have hadd := congrArg (· + x) h2x
            rw [add_assoc, h20, add_zero, zero_add] at hadd
            exact hadd
          exact hx_nmem hx_in
        rw [hlast, zero_smul, add_zero] at hc
        have hinit := Fintype.linearIndependent_iff.mp hli (fun i => c i.castSucc) hc
        intro i
        refine Fin.lastCases hlast (fun j => hinit j) i
      have hiso_ux : ∀ i j : Fin (r + 1),
          β ((Fin.snoc u x : Fin (r + 1) → V) i) ((Fin.snoc u x : Fin (r + 1) → V) j) = 0 := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [Fin.snoc_last, halt]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [hsym]; exact hx_orth j'
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact hx_orth i'
          · simp only [Fin.snoc_castSucc]
            exact hiso i' j'
      exact ih (r + 1) (by omega) (Fin.snoc u x) hli_ux hiso_ux
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hchoices_card,
      Finset.prod_range_succ']
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    · congr 1; omega
    · congr 1; omega

-- Exact 1-vector and 2-vector span containment ratios in Omega
private lemma omega_span_counts {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (halt : ∀ x : V, β x x = 0)
    (hsym : ∀ x y : V, β x y = β y x)
    (hnondeg : ∀ x : V, (∀ y : V, β x y = 0) → x = 0)
    (d : ℕ) (hd : 2 ≤ d) (hdim : Module.finrank (ZMod 2) V = 2 * d) :
    let Ω : Finset (Fin d → V) := Finset.univ.filter fun e =>
      LinearIndependent (ZMod 2) e ∧ (∀ i j, β (e i) (e j) = 0)
    0 < #Ω ∧
    (∀ z : V, z ≠ 0 →
      #{e ∈ Ω | z ∈ Submodule.span (ZMod 2) (Set.range e)} * (2 ^ d + 1) = #Ω) ∧
    (∀ z₁ z₂ : V, z₁ ≠ 0 → z₂ ≠ 0 → z₁ ≠ z₂ → β z₁ z₂ = 0 →
      #{e ∈ Ω | z₁ ∈ Submodule.span (ZMod 2) (Set.range e) ∧
        z₂ ∈ Submodule.span (ZMod 2) (Set.range e)} *
        ((2 ^ d + 1) * (2 ^ (d - 1) + 1)) = #Ω) := by
  intro Ω
  have hΩ_card : #Ω = ∏ j ∈ Finset.range d, (2 ^ (2 * d - j) - 2 ^ j) := by
    have h0 := count_iso_ext β halt hsym hnondeg d hdim d 0 (by omega) Fin.elim0
      (linearIndependent_empty_type) (fun i => Fin.elim0 i)
    have heq : #Ω = #{e : Fin d → V |
        LinearIndependent (ZMod 2) (Fin.append (Fin.elim0 : Fin 0 → V) e) ∧
        (∀ i j, β (Fin.append (Fin.elim0 : Fin 0 → V) e i)
          (Fin.append (Fin.elim0 : Fin 0 → V) e j) = 0)} := by
      congr 1; ext e
      have happ : Fin.append (Fin.elim0 : Fin 0 → V) e = e ∘ finCongr (Nat.zero_add d) := by
        funext i; simp [Fin.append, Fin.addCases]
      simp only [Ω, mem_filter, mem_univ, true_and, happ]
      exact ⟨fun ⟨h1, h2'⟩ => ⟨h1.comp _ (finCongr (Nat.zero_add d)).injective, fun i j => h2' _ _⟩,
        fun ⟨h1, h2'⟩ => ⟨(linearIndependent_equiv (finCongr (Nat.zero_add d))).mp h1, fun i j => by
          simpa [Equiv.apply_symm_apply] using
            h2' ((finCongr (Nat.zero_add d)).symm i) ((finCongr (Nat.zero_add d)).symm j)⟩⟩
    rw [heq, h0]
    simp
  have hΩ_pos : 0 < #Ω := by
    rw [hΩ_card]
    refine Finset.prod_pos fun j hj => ?_
    have hj' : j < d := mem_range.mp hj
    have hlt : 2 ^ j < 2 ^ (2 * d - j) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  -- Helper: number of e in Omega with ∑ i ∈ S, e i = z (for nonempty S ⊆ univ, z ≠ 0)
  have hsum_one : ∀ (z : V) (hz : z ≠ 0) (S : Finset (Fin d)) (hS : S.Nonempty),
      #{e ∈ Ω | ∑ i ∈ S, e i = z} =
        ∏ j ∈ Finset.range (d - 1), (2 ^ (2 * d - 1 - j) - 2 ^ (1 + j)) := by
    intro z hz S hS
    obtain ⟨i₀, hi₀⟩ := hS
    let u1 : Fin 1 → V := fun _ => z
    have hli1 : LinearIndependent (ZMod 2) u1 :=
      linearIndependent_unique_iff.mpr hz
    have hiso1 : ∀ a b : Fin 1, β (u1 a) (u1 b) = 0 := fun _ _ => halt z
    have hc1 := count_iso_ext β halt hsym hnondeg d hdim (d - 1) 1 (by omega) u1 hli1 hiso1
    -- Bijection between {e in Omega | ∑ i in S, e i = z} and extensions t : Fin (d - 1) -> V of u1
    let eqv : Fin (d - 1) ≃ {i : Fin d // i ≠ i₀} :=
      (Fintype.equivOfCardEq (by
        have h := Fintype.card_subtype_compl (fun i : Fin d => i = i₀)
        have h1 : Fintype.card {i : Fin d // i = i₀} = 1 := Fintype.card_unique
        dsimp only [ne_eq] at h ⊢
        rw [Fintype.card_fin] at h ⊢; omega))
    let toExt (e : Fin d → V) : Fin (d - 1) → V := fun k => e (eqv k).1
    let fromExt' (t : Fin (d - 1) → V) : Fin d → V := fun i =>
      if h : i = i₀ then z + ∑ k : Fin (d - 1), if (eqv k).1 ∈ S then t k else 0
      else t (eqv.symm ⟨i, h⟩)
    have hbi : #{e ∈ Ω | ∑ i ∈ S, e i = z} =
        #{t : Fin (d - 1) → V |
          LinearIndependent (ZMod 2) (Fin.append u1 t) ∧
          (∀ a b, β (Fin.append u1 t a) (Fin.append u1 t b) = 0)} := by
      refine Finset.card_bij (fun e _ => toExt e) ?_ ?_ ?_
      · intro e he
        obtain ⟨heΩ, hsumz⟩ := mem_filter.mp he
        obtain ⟨hli_e, hiso_e⟩ := (mem_filter.mp heΩ).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_add] at hc
          simp only [Fin.append_left, Fin.append_right, u1, toExt, Fin.sum_univ_one] at hc
          rw [← hsumz, smul_sum] at hc
          let c' : Fin d → ZMod 2 := fun i =>
            (if i ∈ S then c (Fin.castAdd (d - 1) 0) else 0) +
            (if h : i = i₀ then 0 else c (Fin.natAdd 1 (eqv.symm ⟨i, h⟩)))
          have hsum_eq : ∑ i : Fin d, c' i • e i = 0 := by
            have h1 : (∑ i : Fin d, (if i ∈ S then c (Fin.castAdd (d - 1) 0) else 0) • e i) =
                ∑ i ∈ S, c (Fin.castAdd (d - 1) 0) • e i := by
              simp only [ite_smul, zero_smul]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
            have h2' : (∑ i : Fin d, (if h : i = i₀ then (0 : ZMod 2) else c (Fin.natAdd 1 (eqv.symm ⟨i, h⟩))) • e i) =
                ∑ k : Fin (d - 1), c (Fin.natAdd 1 k) • e (eqv k).1 := by
              rw [← Finset.add_sum_erase _ _ (mem_univ i₀), dif_pos rfl, zero_smul, zero_add]
              refine Finset.sum_bij (fun i hi => eqv.symm ⟨i, (mem_erase.mp hi).1⟩)
                (fun _ _ => mem_univ _) ?_ ?_ ?_
              · intro i₁ hi₁ i₂ hi₂ h
                exact congrArg Subtype.val (eqv.symm.injective h)
              · intro k _
                refine ⟨(eqv k).1, mem_erase.mpr ⟨(eqv k).2, mem_univ _⟩, ?_⟩
                simp
              · intro i hi
                have hne : i ≠ i₀ := (mem_erase.mp hi).1
                simp [hne]
            simp only [c', add_smul, Finset.sum_add_distrib, h1, h2']
            exact hc
          have hc'0 := Fintype.linearIndependent_iff.mp hli_e c' hsum_eq
          have hc0 : c (Fin.castAdd (d - 1) 0) = 0 := by
            have := hc'0 i₀
            simp [c', hi₀] at this
            exact this
          intro idx
          refine Fin.addCases (fun a => ?_) (fun k => ?_) idx
          · fin_cases a; exact hc0
          · have := hc'0 (eqv k).1
            simp [c', hc0, (eqv k).2] at this
            exact this
        · intro a b
          have hbe : ∀ k : Fin (d - 1), β z (toExt e k) = 0 := fun k => by
            rw [← hsumz, map_sum, LinearMap.coe_sum, Finset.sum_apply]
            exact Finset.sum_eq_zero fun i _ => hiso_e i (eqv k).1
          refine Fin.addCases (fun a' => ?_) (fun k₁ => ?_) a
          · refine Fin.addCases (fun b' => ?_) (fun k₂ => ?_) b
            · simp [Fin.append_left, u1, halt]
            · simp only [Fin.append_left, Fin.append_right, u1]
              exact hbe k₂
          · refine Fin.addCases (fun b' => ?_) (fun k₂ => ?_) b
            · simp only [Fin.append_left, Fin.append_right, u1]
              rw [hsym]; exact hbe k₁
            · simp only [Fin.append_right, toExt]
              exact hiso_e (eqv k₁).1 (eqv k₂).1
      · intro e₁ he₁ e₂ he₂ heq
        have hsum1 : ∑ i ∈ S, e₁ i = z := (mem_filter.mp he₁).2
        have hsum2 : ∑ i ∈ S, e₂ i = z := (mem_filter.mp he₂).2
        have hne_eq : ∀ i : Fin d, i ≠ i₀ → e₁ i = e₂ i := fun i hi => by
          have := congrFun heq (eqv.symm ⟨i, hi⟩)
          simpa [toExt] using this
        funext i
        by_cases hi : i = i₀
        · rw [hi]
          have h1 := Finset.add_sum_erase S e₁ hi₀
          have h2' := Finset.add_sum_erase S e₂ hi₀
          have hrest : ∑ x ∈ S.erase i₀, e₁ x = ∑ x ∈ S.erase i₀, e₂ x :=
            Finset.sum_congr rfl fun j hj => hne_eq j (mem_erase.mp hj).1
          rw [hsum1] at h1
          rw [hsum2, ← hrest] at h2'
          exact add_right_cancel (h1.trans h2'.symm)
        · exact hne_eq i hi
      · intro t ht
        obtain ⟨hli_t, hiso_t⟩ := (mem_filter.mp ht).2
        refine ⟨fromExt' t, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          let c' : Fin (1 + (d - 1)) → ZMod 2 :=
            Fin.append (fun _ => c i₀) (fun k =>
              c (eqv k).1 + if (eqv k).1 ∈ S then c i₀ else 0)
          have hsum_eq : ∑ idx, c' idx • Fin.append u1 t idx = 0 := by
            rw [Fin.sum_univ_add, Fin.sum_univ_one]
            simp only [c', Fin.append_left, Fin.append_right, u1]
            have hleft : ∑ i : Fin d, c i • fromExt' t i =
                c i₀ • (z + ∑ k : Fin (d - 1), if (eqv k).1 ∈ S then t k else 0) +
                ∑ k : Fin (d - 1), c (eqv k).1 • t k := by
              rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
              congr 1
              · simp [fromExt']
              · refine Finset.sum_bij (fun i hi => eqv.symm ⟨i, (mem_erase.mp hi).1⟩)
                  (fun _ _ => mem_univ _) ?_ ?_ ?_
                · intro i₁ _ i₂ _ h; exact congrArg Subtype.val (eqv.symm.injective h)
                · intro k _; exact ⟨(eqv k).1, mem_erase.mpr ⟨(eqv k).2, mem_univ _⟩, by simp⟩
                · intro i hi; simp [fromExt', (mem_erase.mp hi).1]
            rw [hleft] at hc
            rw [← hc, smul_add, smul_sum, add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : (eqv k).1 ∈ S <;> simp [hk, add_smul, add_comm]
          have hc'0 := Fintype.linearIndependent_iff.mp hli_t c' hsum_eq
          have hci0 : c i₀ = 0 := by simpa [c', Fin.append_left] using hc'0 (Fin.castAdd (d - 1) 0)
          intro i
          by_cases hi : i = i₀
          · rw [hi]; exact hci0
          · have := hc'0 (Fin.natAdd 1 (eqv.symm ⟨i, hi⟩))
            simpa [c', Fin.append_right, hci0] using this
        · intro i j
          have hzt : ∀ k, β z (t k) = 0 := fun k => by
            simpa [Fin.append_left, Fin.append_right, u1] using
              hiso_t (Fin.castAdd (d - 1) 0) (Fin.natAdd 1 k)
          have htt : ∀ k₁ k₂, β (t k₁) (t k₂) = 0 := fun k₁ k₂ => by
            simpa [Fin.append_right] using hiso_t (Fin.natAdd 1 k₁) (Fin.natAdd 1 k₂)
          have hsum_orth : ∀ k, β (z + ∑ l : Fin (d - 1), if (eqv l).1 ∈ S then t l else 0) (t k) = 0 := by
            intro k
            rw [map_add, LinearMap.add_apply, hzt k, zero_add, map_sum, LinearMap.coe_sum,
              Finset.sum_apply]
            exact Finset.sum_eq_zero fun l _ => by split_ifs <;> simp [htt]
          by_cases hi : i = i₀ <;> by_cases hj : j = i₀
          · rw [hi, hj]; exact halt _
          · simp only [fromExt', dif_pos hi, dif_neg hj]; exact hsum_orth _
          · simp only [fromExt', dif_neg hi, dif_pos hj]; rw [hsym]; exact hsum_orth _
          · simp only [fromExt', dif_neg hi, dif_neg hj]; exact htt _ _
        · rw [← Finset.add_sum_erase S (fromExt' t) hi₀]
          simp only [fromExt', dif_pos rfl]
          have hrest : ∑ j ∈ S.erase i₀, fromExt' t j =
              ∑ k : Fin (d - 1), if (eqv k).1 ∈ S then t k else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun j hj => eqv.symm ⟨j, (mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
            · intro j hj
              simp [mem_filter, (mem_erase.mp hj).2]
            · intro j₁ _ j₂ _ h; exact congrArg Subtype.val (eqv.symm.injective h)
            · intro k hk
              exact ⟨(eqv k).1, mem_erase.mpr ⟨(eqv k).2, (mem_filter.mp hk).2⟩, by simp⟩
            · intro j hj; simp [fromExt', (mem_erase.mp hj).1]
          rw [hrest, add_assoc]
          have h2sum : (∑ k : Fin (d - 1), if (eqv k).1 ∈ S then t k else 0) +
              (∑ k : Fin (d - 1), if (eqv k).1 ∈ S then t k else 0) = 0 := by
            rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
          rw [h2sum, add_zero]
        · funext k
          simp [toExt, fromExt', (eqv k).2]
    rw [hbi, hc1]
  -- Helper: number of e in Omega with ∑ i ∈ S1, e i = z1 ∧ ∑ i ∈ S2, e i = z2
  -- for distinct nonempty S1, S2 ⊆ univ and distinct nonzero orthogonal z1, z2
  have hsum_two : ∀ (z₁ z₂ : V), z₁ ≠ 0 → z₂ ≠ 0 → z₁ ≠ z₂ → β z₁ z₂ = 0 →
      ∀ (S₁ S₂ : Finset (Fin d)), S₁.Nonempty → S₂.Nonempty → S₁ ≠ S₂ →
      #{e ∈ Ω | (∑ i ∈ S₁, e i = z₁) ∧ (∑ i ∈ S₂, e i = z₂)} =
        ∏ j ∈ Finset.range (d - 2), (2 ^ (2 * d - 2 - j) - 2 ^ (2 + j)) := by
    intro z₁ z₂ hz₁ hz₂ hz12 hβ12 S₁ S₂ hS₁ hS₂ hS12
    -- Pick pivots (i1, i2) with i1 != i2 such that the 2x2 incidence matrix on (S1, S2) x (i1, i2) is invertible over F2!
    -- Case A: ∃ i1 ∈ S1 \ S2; then pick any i2 ∈ S2 (so i1 ≠ i2, i1 ∈ S1, i1 ∉ S2, i2 ∈ S2).
    -- Case B: S1 ⊆ S2; then since S1 ≠ S2, ∃ i2 ∈ S2 \ S1, and pick any i1 ∈ S1 (i1 ∈ S1, i2 ∉ S1, i2 ∈ S2).
    have hpiv : ∃ (i₁ i₂ : Fin d), i₁ ≠ i₂ ∧
        ((i₁ ∈ S₁ ∧ i₁ ∉ S₂ ∧ i₂ ∈ S₂) ∨ (i₁ ∈ S₁ ∧ i₂ ∉ S₁ ∧ i₂ ∈ S₂)) := by
      by_cases hsub : S₁ ⊆ S₂
      · have hne : (S₂ \ S₁).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          exact hS12 (Subset.antisymm hsub hem)
        obtain ⟨i₂, hi₂⟩ := hne
        obtain ⟨i₁, hi₁⟩ := hS₁
        obtain ⟨hi₂S2, hi₂nS1⟩ := mem_sdiff.mp hi₂
        exact ⟨i₁, i₂, fun h => hi₂nS1 (h ▸ hi₁), Or.inr ⟨hi₁, hi₂nS1, hi₂S2⟩⟩
      · rw [Finset.not_subset] at hsub
        obtain ⟨i₁, hi₁S1, hi₁nS2⟩ := hsub
        obtain ⟨i₂, hi₂S2⟩ := hS₂
        exact ⟨i₁, i₂, fun h => hi₁nS2 (h ▸ hi₂S2), Or.inl ⟨hi₁S1, hi₁nS2, hi₂S2⟩⟩
    obtain ⟨i₁, i₂, hi12, hpiv_case⟩ := hpiv
    -- Reduce Case B to Case A by swapping (S1, z1) <-> (S2, z2) if needed, or prove a symmetric lemma for Case A!
    suffices hCaseA : ∀ (w₁ w₂ : V), w₁ ≠ 0 → w₂ ≠ 0 → w₁ ≠ w₂ → β w₁ w₂ = 0 →
        ∀ (T₁ T₂ : Finset (Fin d)) (a b : Fin d), a ≠ b → a ∈ T₁ → a ∉ T₂ → b ∈ T₂ →
        #{e ∈ Ω | (∑ i ∈ T₁, e i = w₁) ∧ (∑ i ∈ T₂, e i = w₂)} =
          ∏ j ∈ Finset.range (d - 2), (2 ^ (2 * d - 2 - j) - 2 ^ (2 + j)) by
      rcases hpiv_case with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
      · exact hCaseA z₁ z₂ hz₁ hz₂ hz12 hβ12 S₁ S₂ i₁ i₂ hi12 h1 h2' h3
      · have hcomm : #{e ∈ Ω | (∑ i ∈ S₁, e i = z₁) ∧ (∑ i ∈ S₂, e i = z₂)} =
            #{e ∈ Ω | (∑ i ∈ S₂, e i = z₂) ∧ (∑ i ∈ S₁, e i = z₁)} := by
          congr 1; ext e; simp [and_comm]
        rw [hcomm]
        exact hCaseA z₂ z₁ hz₂ hz₁ hz12.symm (by rw [hsym]; exact hβ12) S₂ S₁ i₂ i₁ hi12.symm h3 h2' h1
    intro w₁ w₂ hw₁ hw₂ hw12 hβw T₁ T₂ a b hab ha1 han2 hb2
    let u2 : Fin 2 → V := ![w₁, w₂]
    have hli2 : LinearIndependent (ZMod 2) u2 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [u2, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have h0 : c 0 = 0 := by
        rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (c 0) with h0' | h0'
        · exact h0'
        · rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (c 1) with h1' | h1'
          · rw [h0', h1', one_smul, zero_smul, add_zero] at hc; exact (hw₁ hc).elim
          · rw [h0', h1', one_smul, one_smul] at hc
            have heq : w₁ = w₂ := by
              have h2w : w₂ + w₂ = 0 := by
                rw [← two_smul (ZMod 2) w₂, show (2 : ZMod 2) = 0 by decide, zero_smul]
              have := congrArg (· + w₂) hc
              rw [add_assoc, h2w, add_zero, zero_add] at this
              exact this
            exact (hw12 heq).elim
      have h1 : c 1 = 0 := by
        rw [h0, zero_smul, zero_add] at hc
        rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (c 1) with h1' | h1'
        · exact h1'
        · rw [h1', one_smul] at hc; exact (hw₂ hc).elim
      intro i; fin_cases i <;> assumption
    have hiso2 : ∀ i j : Fin 2, β (u2 i) (u2 j) = 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [u2, halt, hβw, hsym]
    have hc2 := count_iso_ext β halt hsym hnondeg d hdim (d - 2) 2 (by omega) u2 hli2 hiso2
    let eqv : Fin (d - 2) ≃ {i : Fin d // i ≠ a ∧ i ≠ b} :=
      Fintype.equivOfCardEq (by
        have h1 : #{i : Fin d | i = a ∨ i = b} = 2 := by
          have : (Finset.univ.filter fun i : Fin d => i = a ∨ i = b) = {a, b} := by
            ext i; simp
          rw [this, Finset.card_pair hab]
        have h2' := Fintype.card_subtype_compl (fun i : Fin d => i = a ∨ i = b)
        have h3' : Fintype.card {i : Fin d // ¬ (i = a ∨ i = b)} =
            Fintype.card {i : Fin d // i ≠ a ∧ i ≠ b} :=
          Fintype.card_congr ⟨fun x => ⟨x.1, not_or.mp x.2⟩,
            fun x => ⟨x.1, not_or.mpr x.2⟩, fun _ => rfl, fun _ => rfl⟩
        have h4' : Fintype.card {i : Fin d // i = a ∨ i = b} = 2 := by
          simpa [Fintype.card_subtype] using h1
        rw [Fintype.card_fin] at h2' ⊢
        omega)
    let toExt (e : Fin d → V) : Fin (d - 2) → V := fun k => e (eqv k).1
    let eb_of (t : Fin (d - 2) → V) : V :=
      w₂ + ∑ k : Fin (d - 2), if (eqv k).1 ∈ T₂ then t k else 0
    let ea_of (t : Fin (d - 2) → V) : V :=
      w₁ + (if b ∈ T₁ then eb_of t else 0) + ∑ k : Fin (d - 2), if (eqv k).1 ∈ T₁ then t k else 0
    let fromExt (t : Fin (d - 2) → V) : Fin d → V := fun i =>
      if ha' : i = a then ea_of t
      else if hb' : i = b then eb_of t
      else t (eqv.symm ⟨i, ha', hb'⟩)
    have hbi : #{e ∈ Ω | (∑ i ∈ T₁, e i = w₁) ∧ (∑ i ∈ T₂, e i = w₂)} =
        #{t : Fin (d - 2) → V |
          LinearIndependent (ZMod 2) (Fin.append u2 t) ∧
          (∀ i j, β (Fin.append u2 t i) (Fin.append u2 t j) = 0)} := by
      refine Finset.card_bij (fun e _ => toExt e) ?_ ?_ ?_
      · intro e he
        obtain ⟨heΩ, hsum1, hsum2⟩ := mem_filter.mp he
        obtain ⟨hli_e, hiso_e⟩ := (mem_filter.mp heΩ).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_add, Fin.sum_univ_two] at hc
          simp only [Fin.append_left, Fin.append_right, u2, Matrix.cons_val_zero,
            Matrix.cons_val_one, toExt] at hc
          rw [← hsum1, ← hsum2, smul_sum, smul_sum] at hc
          let c0 := c (Fin.castAdd (d - 2) 0)
          let c1 := c (Fin.castAdd (d - 2) 1)
          let c' : Fin d → ZMod 2 := fun i =>
            (if i ∈ T₁ then c0 else 0) + (if i ∈ T₂ then c1 else 0) +
            (if h : i ≠ a ∧ i ≠ b then c (Fin.natAdd 2 (eqv.symm ⟨i, h⟩)) else 0)
          have hsum_eq : ∑ i : Fin d, c' i • e i = 0 := by
            have hT1 : (∑ i : Fin d, (if i ∈ T₁ then c0 else 0) • e i) = ∑ i ∈ T₁, c0 • e i := by
              simp only [ite_smul, zero_smul]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
            have hT2 : (∑ i : Fin d, (if i ∈ T₂ then c1 else 0) • e i) = ∑ i ∈ T₂, c1 • e i := by
              simp only [ite_smul, zero_smul]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
            have hrest : (∑ i : Fin d, (if h : i ≠ a ∧ i ≠ b then c (Fin.natAdd 2 (eqv.symm ⟨i, h⟩)) else 0) • e i) =
                ∑ k : Fin (d - 2), c (Fin.natAdd 2 k) • e (eqv k).1 := by
              have hrew : (∑ i : Fin d, (if h : i ≠ a ∧ i ≠ b then c (Fin.natAdd 2 (eqv.symm ⟨i, h⟩)) else 0) • e i) =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i ≠ a ∧ i ≠ b),
                    (if h : i ≠ a ∧ i ≠ b then c (Fin.natAdd 2 (eqv.symm ⟨i, h⟩)) • e i else 0) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
              rw [hrew]
              refine Finset.sum_bij (fun i hi => eqv.symm ⟨i, (mem_filter.mp hi).2⟩)
                (fun _ _ => mem_univ _) ?_ ?_ ?_
              · intro i₁ _ i₂ _ h; exact congrArg Subtype.val (eqv.symm.injective h)
              · intro k _; exact ⟨(eqv k).1, mem_filter.mpr ⟨mem_univ _, (eqv k).2⟩, by simp⟩
              · intro i hi; simp [(mem_filter.mp hi).2]
            simp only [c', add_smul, Finset.sum_add_distrib, hT1, hT2, hrest]
            exact hc
          have hc'0 := Fintype.linearIndependent_iff.mp hli_e c' hsum_eq
          have hc0_eq : c0 = 0 := by
            have := hc'0 a
            simp [c', ha1, han2] at this
            exact this
          have hc1_eq : c1 = 0 := by
            have := hc'0 b
            simp [c', hc0_eq, hb2] at this
            exact this
          intro idx
          refine Fin.addCases (fun i => ?_) (fun k => ?_) idx
          · fin_cases i
            · exact hc0_eq
            · exact hc1_eq
          · have := hc'0 (eqv k).1
            simp [c', hc0_eq, hc1_eq, (eqv k).2] at this
            exact this
        · intro i j
          have hw1t : ∀ k, β w₁ (toExt e k) = 0 := fun k => by
            rw [← hsum1, map_sum, LinearMap.coe_sum, Finset.sum_apply]
            exact Finset.sum_eq_zero fun l _ => hiso_e l (eqv k).1
          have hw2t : ∀ k, β w₂ (toExt e k) = 0 := fun k => by
            rw [← hsum2, map_sum, LinearMap.coe_sum, Finset.sum_apply]
            exact Finset.sum_eq_zero fun l _ => hiso_e l (eqv k).1
          refine Fin.addCases (fun a' => ?_) (fun k₁ => ?_) i
          · refine Fin.addCases (fun b' => ?_) (fun k₂ => ?_) j
            · simp only [Fin.append_left]; exact hiso2 a' b'
            · simp only [Fin.append_left, Fin.append_right]
              fin_cases a'
              · exact hw1t k₂
              · exact hw2t k₂
          · refine Fin.addCases (fun b' => ?_) (fun k₂ => ?_) j
            · simp only [Fin.append_left, Fin.append_right]
              rw [hsym]
              fin_cases b'
              · exact hw1t k₁
              · exact hw2t k₁
            · simp only [Fin.append_right, toExt]
              exact hiso_e (eqv k₁).1 (eqv k₂).1
      · intro e₁ he₁ e₂ he₂ heq
        obtain ⟨_, h1a, h1b⟩ := mem_filter.mp he₁
        obtain ⟨_, h2a, h2b⟩ := mem_filter.mp he₂
        have hrest : ∀ i : Fin d, i ≠ a → i ≠ b → e₁ i = e₂ i := fun i hia hib => by
          have := congrFun heq (eqv.symm ⟨i, hia, hib⟩)
          simpa [toExt] using this
        have heb : e₁ b = e₂ b := by
          have s1 := Finset.add_sum_erase T₂ e₁ hb2
          have s2 := Finset.add_sum_erase T₂ e₂ hb2
          have heq_rest : ∑ j ∈ T₂.erase b, e₁ j = ∑ j ∈ T₂.erase b, e₂ j :=
            Finset.sum_congr rfl fun j hj => hrest j
              (fun hja => han2 (hja ▸ (mem_erase.mp hj).2)) (mem_erase.mp hj).1
          rw [h1b] at s1; rw [h2b, ← heq_rest] at s2
          exact add_right_cancel (s1.trans s2.symm)
        have hea : e₁ a = e₂ a := by
          have s1 := Finset.add_sum_erase T₁ e₁ ha1
          have s2 := Finset.add_sum_erase T₁ e₂ ha1
          have heq_rest : ∑ j ∈ T₁.erase a, e₁ j = ∑ j ∈ T₁.erase a, e₂ j :=
            Finset.sum_congr rfl fun j hj => by
              by_cases hjb : j = b
              · rw [hjb]; exact heb
              · exact hrest j (mem_erase.mp hj).1 hjb
          rw [h1a] at s1; rw [h2a, ← heq_rest] at s2
          exact add_right_cancel (s1.trans s2.symm)
        funext i
        by_cases hia : i = a
        · rw [hia]; exact hea
        · by_cases hib : i = b
          · rw [hib]; exact heb
          · exact hrest i hia hib
      · intro t ht
        obtain ⟨hli_t, hiso_t⟩ := (mem_filter.mp ht).2
        have h2zero : ∀ x : V, x + x = 0 := fun x => by
          rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]
        refine ⟨fromExt t, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          let cb' : ZMod 2 := c b + if b ∈ T₁ then c a else 0
          let c' : Fin (2 + (d - 2)) → ZMod 2 :=
            Fin.append ![c a, cb'] (fun k =>
              c (eqv k).1 + (if (eqv k).1 ∈ T₁ then c a else 0) + (if (eqv k).1 ∈ T₂ then cb' else 0))
          have hsum_eq : ∑ idx, c' idx • Fin.append u2 t idx = 0 := by
            rw [Fin.sum_univ_add, Fin.sum_univ_two]
            simp only [c', Fin.append_left, Fin.append_right, u2,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            have hdecomp : ∑ i : Fin d, c i • fromExt t i =
                c a • ea_of t + c b • eb_of t + ∑ k : Fin (d - 2), c (eqv k).1 • t k := by
              rw [← Finset.add_sum_erase _ _ (mem_univ a)]
              have hb_in : b ∈ Finset.univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hb_in, ← add_assoc]
              congr 1
              · simp [fromExt, hab.symm]
              · refine Finset.sum_bij (fun i hi => eqv.symm ⟨i,
                    (mem_erase.mp (mem_erase.mp hi).2).1, (mem_erase.mp hi).1⟩)
                  (fun _ _ => mem_univ _) ?_ ?_ ?_
                · intro i₁ _ i₂ _ h; exact congrArg Subtype.val (eqv.symm.injective h)
                · intro k _
                  exact ⟨(eqv k).1, mem_erase.mpr ⟨(eqv k).2.2, mem_erase.mpr ⟨(eqv k).2.1, mem_univ _⟩⟩, by simp⟩
                · intro i hi
                  have hib : i ≠ b := (mem_erase.mp hi).1
                  have hia : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
                  simp [fromExt, hia, hib]
            rw [hdecomp] at hc
            have hcollect : c a • ea_of t + c b • eb_of t =
                c a • w₁ + cb' • w₂ +
                ∑ k : Fin (d - 2), ((if (eqv k).1 ∈ T₁ then c a else 0) + (if (eqv k).1 ∈ T₂ then cb' else 0)) • t k := by
              have hcb : (c a • if b ∈ T₁ then eb_of t else 0) + c b • eb_of t = cb' • eb_of t := by
                by_cases hb1 : b ∈ T₁ <;> simp [hb1, cb', add_smul, add_comm]
              have hrearr : c a • ea_of t + c b • eb_of t =
                  c a • w₁ + ((c a • if b ∈ T₁ then eb_of t else 0) + c b • eb_of t) +
                  c a • ∑ k : Fin (d - 2), if (eqv k).1 ∈ T₁ then t k else 0 := by
                simp only [ea_of, smul_add]; abel
              rw [hrearr, hcb]
              simp only [eb_of, smul_add, smul_sum]
              rw [← add_assoc, add_assoc (c a • w₁ + cb' • w₂), ← Finset.sum_add_distrib]
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases h1 : (eqv k).1 ∈ T₁ <;> by_cases h2' : (eqv k).1 ∈ T₂ <;>
                simp [h1, h2', add_smul, add_comm]
            rw [hcollect, add_assoc, ← Finset.sum_add_distrib] at hc
            rw [← hc]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [add_smul]
            abel
          have hc'0 := Fintype.linearIndependent_iff.mp hli_t c' hsum_eq
          have hca0 : c a = 0 := by simpa [c', Fin.append_left] using hc'0 (Fin.castAdd (d - 2) 0)
          have hcb'0 : cb' = 0 := by simpa [c', Fin.append_left] using hc'0 (Fin.castAdd (d - 2) 1)
          have hcb0 : c b = 0 := by simpa [cb', hca0] using hcb'0
          intro i
          by_cases hia : i = a
          · rw [hia]; exact hca0
          · by_cases hib : i = b
            · rw [hib]; exact hcb0
            · have := hc'0 (Fin.natAdd 2 (eqv.symm ⟨i, hia, hib⟩))
              simpa [c', Fin.append_right, hca0, hcb'0] using this
        · intro i j
          have hw1t : ∀ k, β w₁ (t k) = 0 := fun k => by
            simpa [Fin.append_left, Fin.append_right, u2] using
              hiso_t (Fin.castAdd (d - 2) 0) (Fin.natAdd 2 k)
          have hw2t : ∀ k, β w₂ (t k) = 0 := fun k => by
            simpa [Fin.append_left, Fin.append_right, u2] using
              hiso_t (Fin.castAdd (d - 2) 1) (Fin.natAdd 2 k)
          have htt : ∀ k₁ k₂, β (t k₁) (t k₂) = 0 := fun k₁ k₂ => by
            simpa [Fin.append_right] using hiso_t (Fin.natAdd 2 k₁) (Fin.natAdd 2 k₂)
          have hspan : ∀ x : V, (x = ea_of t ∨ x = eb_of t ∨ ∃ k, x = t k) →
              ∀ y : V, (y = ea_of t ∨ y = eb_of t ∨ ∃ k, y = t k) → β x y = 0 := by
            have hall : ∀ y : V, (β w₁ y = 0 ∧ β w₂ y = 0 ∧ ∀ k, β (t k) y = 0) →
                β (ea_of t) y = 0 ∧ β (eb_of t) y = 0 := by
              intro y ⟨h1, h2', hk⟩
              have heb_y : β (eb_of t) y = 0 := by
                simp only [eb_of, map_add, LinearMap.add_apply, h2', zero_add,
                  map_sum, LinearMap.coe_sum, Finset.sum_apply]
                exact Finset.sum_eq_zero fun k _ => by split_ifs <;> simp [hk]
              have hea_y : β (ea_of t) y = 0 := by
                simp only [ea_of, map_add, LinearMap.add_apply, h1, zero_add,
                  map_sum, LinearMap.coe_sum, Finset.sum_apply]
                have hite : β (if b ∈ T₁ then eb_of t else 0) y = 0 := by
                  split_ifs <;> simp [heb_y]
                rw [hite, zero_add]
                exact Finset.sum_eq_zero fun k _ => by split_ifs <;> simp [hk]
              exact ⟨hea_y, heb_y⟩
            have hy_ok : ∀ y, (y = ea_of t ∨ y = eb_of t ∨ ∃ k, y = t k) →
                β w₁ y = 0 ∧ β w₂ y = 0 ∧ ∀ k, β (t k) y = 0 := by
              have hbase : ∀ x, (x = w₁ ∨ x = w₂ ∨ ∃ k, x = t k) →
                  β (ea_of t) x = 0 ∧ β (eb_of t) x = 0 := by
                intro x hx
                apply hall
                rcases hx with rfl | rfl | ⟨k, rfl⟩
                · exact ⟨halt x, by rw [hsym]; exact hβw, fun k => by rw [hsym]; exact hw1t k⟩
                · exact ⟨hβw, halt x, fun k => by rw [hsym]; exact hw2t k⟩
                · exact ⟨hw1t k, hw2t k, fun l => htt l k⟩
              intro y hy
              rcases hy with rfl | rfl | ⟨k, rfl⟩
              · exact ⟨by rw [hsym]; exact (hbase w₁ (Or.inl rfl)).1,
                  by rw [hsym]; exact (hbase w₂ (Or.inr (Or.inl rfl))).1,
                  fun k => by rw [hsym]; exact (hbase (t k) (Or.inr (Or.inr ⟨k, rfl⟩))).1⟩
              · exact ⟨by rw [hsym]; exact (hbase w₁ (Or.inl rfl)).2,
                  by rw [hsym]; exact (hbase w₂ (Or.inr (Or.inl rfl))).2,
                  fun k => by rw [hsym]; exact (hbase (t k) (Or.inr (Or.inr ⟨k, rfl⟩))).2⟩
              · exact ⟨hw1t k, hw2t k, fun l => htt l k⟩
            intro x hx y hy
            have hy' := hy_ok y hy
            rcases hx with rfl | rfl | ⟨k, rfl⟩
            · exact (hall y hy').1
            · exact (hall y hy').2
            · exact hy'.2.2 k
          have hmem_f : ∀ l : Fin d, fromExt t l = ea_of t ∨ fromExt t l = eb_of t ∨ ∃ k, fromExt t l = t k := by
            intro l
            by_cases ha' : l = a
            · exact Or.inl (by simp only [fromExt, dif_pos ha'])
            · by_cases hb' : l = b
              · exact Or.inr (Or.inl (by simp only [fromExt, dif_neg ha', dif_pos hb']))
              · exact Or.inr (Or.inr ⟨eqv.symm ⟨l, ha', hb'⟩, by simp only [fromExt, dif_neg ha', dif_neg hb']⟩)
          exact hspan _ (hmem_f i) _ (hmem_f j)
        · -- ∑ i ∈ T₁, fromExt t i = w₁
          rw [← Finset.add_sum_erase T₁ (fromExt t) ha1]
          simp only [fromExt, dif_pos rfl, ea_of]
          have hrest : ∑ j ∈ T₁.erase a, fromExt t j =
              (if b ∈ T₁ then eb_of t else 0) + ∑ k : Fin (d - 2), if (eqv k).1 ∈ T₁ then t k else 0 := by
            by_cases hb1 : b ∈ T₁
            · have hb_er : b ∈ T₁.erase a := mem_erase.mpr ⟨hab.symm, hb1⟩
              rw [← Finset.add_sum_erase _ _ hb_er, if_pos hb1]
              congr 1
              · simp [fromExt, hab.symm]
              · rw [← Finset.sum_filter]
                refine Finset.sum_bij (fun j hj => eqv.symm ⟨j,
                    (mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
                · intro j hj; simp [mem_filter, (mem_erase.mp (mem_erase.mp hj).2).2]
                · intro j₁ _ j₂ _ h; exact congrArg Subtype.val (eqv.symm.injective h)
                · intro k hk
                  exact ⟨(eqv k).1, mem_erase.mpr ⟨(eqv k).2.2,
                    mem_erase.mpr ⟨(eqv k).2.1, (mem_filter.mp hk).2⟩⟩, by simp⟩
                · intro j hj
                  have hjb : j ≠ b := (mem_erase.mp hj).1
                  have hja : j ≠ a := (mem_erase.mp (mem_erase.mp hj).2).1
                  simp [fromExt, hja, hjb]
            · rw [if_neg hb1, zero_add, ← Finset.sum_filter]
              refine Finset.sum_bij (fun j hj => eqv.symm ⟨j,
                  (mem_erase.mp hj).1, fun hjb => hb1 (hjb ▸ (mem_erase.mp hj).2)⟩) ?_ ?_ ?_ ?_
              · intro j hj; simp [mem_filter, (mem_erase.mp hj).2]
              · intro j₁ _ j₂ _ h; exact congrArg Subtype.val (eqv.symm.injective h)
              · intro k hk
                exact ⟨(eqv k).1, mem_erase.mpr ⟨(eqv k).2.1, (mem_filter.mp hk).2⟩, by simp⟩
              · intro j hj
                have hja : j ≠ a := (mem_erase.mp hj).1
                have hjb : j ≠ b := fun h => hb1 (h ▸ (mem_erase.mp hj).2)
                simp [fromExt, hja, hjb]
          rw [hrest]
          have hrearr : ∀ x y z : V, (x + y) + z + (y + z) = x + ((y + z) + (y + z)) :=
            fun x y z => by abel
          rw [hrearr, h2zero, add_zero]
        · -- ∑ i ∈ T₂, fromExt t i = w₂
          rw [← Finset.add_sum_erase T₂ (fromExt t) hb2]
          simp only [fromExt, dif_neg hab.symm, dite_true, eb_of]
          have hrest : ∑ j ∈ T₂.erase b, fromExt t j =
              ∑ k : Fin (d - 2), if (eqv k).1 ∈ T₂ then t k else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun j hj => eqv.symm ⟨j,
                fun hja => han2 (hja ▸ (mem_erase.mp hj).2), (mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
            · intro j hj; simp [mem_filter, (mem_erase.mp hj).2]
            · intro j₁ _ j₂ _ h; exact congrArg Subtype.val (eqv.symm.injective h)
            · intro k hk
              exact ⟨(eqv k).1, mem_erase.mpr ⟨(eqv k).2.2, (mem_filter.mp hk).2⟩, by simp⟩
            · intro j hj
              have hjb : j ≠ b := (mem_erase.mp hj).1
              have hja : j ≠ a := fun h => han2 (h ▸ (mem_erase.mp hj).2)
              simp [fromExt, hja, hjb]
          rw [hrest, add_assoc, h2zero, add_zero]
        · funext k
          simp [toExt, fromExt, (eqv k).2.1, (eqv k).2.2]
    rw [hbi, hc2]
  -- Helper: membership in span over ZMod 2 iff unique subset sum
  have hspan_iff : ∀ (e : Fin d → V), LinearIndependent (ZMod 2) e → ∀ (z : V), z ≠ 0 →
      (z ∈ Submodule.span (ZMod 2) (Set.range e) ↔
        ∃! S : Finset (Fin d), S.Nonempty ∧ ∑ i ∈ S, e i = z) := by
    intro e hli z hz
    constructor
    · intro hmem
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
      let S := Finset.univ.filter fun i : Fin d => c i = 1
      have hsumS : ∑ i ∈ S, e i = z := by
        rw [← hc]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => c i = 1)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => c i = 1), c i • e i = ∑ i ∈ S, e i :=
          Finset.sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
        have h2' : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ c i = 1), c i • e i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hne := (mem_filter.mp hi).2
            have h0 : c i = 0 := (show ∀ z : ZMod 2, ¬ z = 1 → z = 0 by decide) _ hne
            rw [h0, zero_smul]
        rw [h1, h2', add_zero]
      have hSne : S.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        rw [hem, Finset.sum_empty] at hsumS
        exact hz hsumS.symm
      refine ⟨S, ⟨hSne, hsumS⟩, ?_⟩
      rintro T ⟨_, hsumT⟩
      have hlin : ∑ i : Fin d, ((if i ∈ T then (1 : ZMod 2) else 0) - (if i ∈ S then 1 else 0)) • e i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_mem, Finset.univ_inter, hsumT, hsumS, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp hli _ hlin
      ext i
      have hi := h0 i
      by_cases hT : i ∈ T <;> by_cases hS : i ∈ S <;> simp [hT, hS] at hi ⊢
    · rintro ⟨S, ⟨_, hsumS⟩, _⟩
      rw [← hsumS]
      exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨hΩ_pos, ?_, ?_⟩
  · -- 1-vector ratio
    intro z hz
    let nonEmptySub : Finset (Finset (Fin d)) := Finset.univ.erase ∅
    have hcard_sub : #nonEmptySub = 2 ^ d - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ ∅), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    have hpart : (Ω.filter fun e => z ∈ Submodule.span (ZMod 2) (Set.range e)) =
        nonEmptySub.biUnion fun S => Ω.filter fun e => ∑ i ∈ S, e i = z := by
      ext e
      simp only [mem_filter, mem_biUnion, nonEmptySub, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨heΩ, hzmem⟩
        obtain ⟨S, ⟨hSne, hsumS⟩, _⟩ := (hspan_iff e (mem_filter.mp heΩ).2.1 z hz).mp hzmem
        exact ⟨S, Finset.nonempty_iff_ne_empty.mp hSne, heΩ, hsumS⟩
      · rintro ⟨S, hSne, heΩ, hsumS⟩
        refine ⟨heΩ, ?_⟩
        rw [← hsumS]
        exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
    have hdisj_S : (nonEmptySub : Set (Finset (Fin d))).PairwiseDisjoint
        (fun S => Ω.filter fun e => ∑ i ∈ S, e i = z) := by
      intro S₁ hS₁ S₂ hS₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨heΩ, h1⟩ := mem_filter.mp he₁
      obtain ⟨_, h2'⟩ := mem_filter.mp he₂
      have huniq := (hspan_iff e (mem_filter.mp heΩ).2.1 z hz).mp
        (by rw [← h1]; exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨S₀, _, hS₀⟩ := huniq
      have e1 : S₁ = S₀ := hS₀ S₁ ⟨Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hS₁).1, h1⟩
      have e2 : S₂ = S₀ := hS₀ S₂ ⟨Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hS₂).1, h2'⟩
      exact hne (e1.trans e2.symm)
    rw [hpart, Finset.card_biUnion hdisj_S]
    have hsum_val : (∑ S ∈ nonEmptySub, #{e ∈ Ω | ∑ i ∈ S, e i = z}) =
        (2 ^ d - 1) * ∏ j ∈ Finset.range (d - 1), (2 ^ (2 * d - 1 - j) - 2 ^ (1 + j)) := by
      rw [Finset.sum_congr rfl fun S hS =>
        hsum_one z hz S (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1),
        Finset.sum_const, smul_eq_mul, hcard_sub]
    rw [hsum_val, hΩ_card]
    have hΩ_step : (∏ j ∈ Finset.range d, (2 ^ (2 * d - j) - 2 ^ j)) =
        (2 ^ (2 * d) - 1) * ∏ j ∈ Finset.range (d - 1), (2 ^ (2 * d - 1 - j) - 2 ^ (1 + j)) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hd1]
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      · congr 1; omega
      · congr 1; omega
    rw [hΩ_step]
    have hdiff_sq : (2 ^ d - 1) * (2 ^ d + 1) = 2 ^ (2 * d) - 1 := by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have h2' : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow (2 * d) 2 (by decide)
      zify [h1, h2']
      rw [two_mul, pow_add]
      ring
    calc (2 ^ d - 1) * (∏ j ∈ Finset.range (d - 1), (2 ^ (2 * d - 1 - j) - 2 ^ (1 + j))) * (2 ^ d + 1)
        = ((2 ^ d - 1) * (2 ^ d + 1)) * ∏ j ∈ Finset.range (d - 1), (2 ^ (2 * d - 1 - j) - 2 ^ (1 + j)) := by ring
      _ = (2 ^ (2 * d) - 1) * ∏ j ∈ Finset.range (d - 1), (2 ^ (2 * d - 1 - j) - 2 ^ (1 + j)) := by rw [hdiff_sq]
  · -- 2-vector ratio
    intro z₁ z₂ hz₁ hz₂ hz12 hβ12
    let nonEmptySub : Finset (Finset (Fin d)) := Finset.univ.erase ∅
    let pairSub : Finset (Finset (Fin d) × Finset (Fin d)) :=
      (nonEmptySub ×ˢ nonEmptySub).filter fun p => p.1 ≠ p.2
    have hcard_ne : #nonEmptySub = 2 ^ d - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ ∅), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    have hcard_pair : #pairSub = (2 ^ d - 1) * (2 ^ d - 2) := by
      have hdiag : ((nonEmptySub ×ˢ nonEmptySub).filter fun p => p.1 = p.2).card = #nonEmptySub := by
        refine (Finset.card_bij (fun S _ => (S, S)) ?_ ?_ ?_).symm
        · intro S hS; simp [mem_filter, mem_product, hS]
        · intro _ _ _ _ h; exact congrArg Prod.fst h
        · rintro ⟨S₁, S₂⟩ h
          obtain ⟨hmem, heq⟩ := mem_filter.mp h
          exact ⟨S₁, (mem_product.mp hmem).1, Prod.ext rfl heq⟩
      have hadd := Finset.card_filter_add_card_filter_not
        (s := nonEmptySub ×ˢ nonEmptySub) (fun p => p.1 = p.2)
      rw [Finset.card_product, hdiag, hcard_ne] at hadd
      change #pairSub = _
      have h1 : #pairSub = (2 ^ d - 1) * (2 ^ d - 1) - (2 ^ d - 1) := by
        dsimp only [pairSub, ne_eq]; omega
      rw [h1]
      have hge2 : 2 ≤ 2 ^ d := by
        have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      zify [show 1 ≤ 2 ^ d by omega, hge2,
        show 2 ^ d - 1 ≤ (2 ^ d - 1) * (2 ^ d - 1) by nlinarith]
      ring
    have hpart : (Ω.filter fun e => z₁ ∈ Submodule.span (ZMod 2) (Set.range e) ∧
          z₂ ∈ Submodule.span (ZMod 2) (Set.range e)) =
        pairSub.biUnion fun p => Ω.filter fun e => (∑ i ∈ p.1, e i = z₁) ∧ (∑ i ∈ p.2, e i = z₂) := by
      ext e
      simp only [mem_filter, mem_biUnion, pairSub, mem_product, nonEmptySub, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨heΩ, hz1m, hz2m⟩
        obtain ⟨S₁, ⟨hS1ne, h1⟩, _⟩ := (hspan_iff e (mem_filter.mp heΩ).2.1 z₁ hz₁).mp hz1m
        obtain ⟨S₂, ⟨hS2ne, h2'⟩, _⟩ := (hspan_iff e (mem_filter.mp heΩ).2.1 z₂ hz₂).mp hz2m
        have hS12 : S₁ ≠ S₂ := fun h => by rw [h] at h1; exact hz12 (h1.symm.trans h2')
        exact ⟨(S₁, S₂), ⟨⟨Finset.nonempty_iff_ne_empty.mp hS1ne,
          Finset.nonempty_iff_ne_empty.mp hS2ne⟩, hS12⟩, heΩ, h1, h2'⟩
      · rintro ⟨⟨S₁, S₂⟩, _, heΩ, h1, h2'⟩
        refine ⟨heΩ, ?_, ?_⟩
        · rw [← h1]; exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
        · rw [← h2']; exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
    have hdisj_P : (pairSub : Set (Finset (Fin d) × Finset (Fin d))).PairwiseDisjoint
        (fun p => Ω.filter fun e => (∑ i ∈ p.1, e i = z₁) ∧ (∑ i ∈ p.2, e i = z₂)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨heΩ, h1a, h1b⟩ := mem_filter.mp he₁
      obtain ⟨_, h2a, h2b⟩ := mem_filter.mp he₂
      obtain ⟨hp1p, _⟩ := mem_filter.mp hp₁
      obtain ⟨hp1a, hp1b⟩ := mem_product.mp hp1p
      obtain ⟨hp2p, _⟩ := mem_filter.mp hp₂
      obtain ⟨hp2a, hp2b⟩ := mem_product.mp hp2p
      have hu1 := (hspan_iff e (mem_filter.mp heΩ).2.1 z₁ hz₁).mp
        (by rw [← h1a]; exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)
      have hu2 := (hspan_iff e (mem_filter.mp heΩ).2.1 z₂ hz₂).mp
        (by rw [← h1b]; exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨T₁, _, hT₁⟩ := hu1
      obtain ⟨T₂, _, hT₂⟩ := hu2
      have eq1 : p₁.1 = p₂.1 :=
        (hT₁ p₁.1 ⟨Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hp1a).1, h1a⟩).trans
          (hT₁ p₂.1 ⟨Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hp2a).1, h2a⟩).symm
      have eq2 : p₁.2 = p₂.2 :=
        (hT₂ p₁.2 ⟨Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hp1b).1, h1b⟩).trans
          (hT₂ p₂.2 ⟨Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hp2b).1, h2b⟩).symm
      exact hne (Prod.ext eq1 eq2)
    rw [hpart, Finset.card_biUnion hdisj_P]
    have hsum_val : (∑ p ∈ pairSub, #{e ∈ Ω | (∑ i ∈ p.1, e i = z₁) ∧ (∑ i ∈ p.2, e i = z₂)}) =
        (2 ^ d - 1) * (2 ^ d - 2) *
          ∏ j ∈ Finset.range (d - 2), (2 ^ (2 * d - 2 - j) - 2 ^ (2 + j)) := by
      rw [Finset.sum_congr rfl fun p hp => by
        obtain ⟨hpprod, hpne⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpprod
        exact hsum_two z₁ z₂ hz₁ hz₂ hz12 hβ12 p.1 p.2
          (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hp1).1)
          (Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hp2).1) hpne,
        Finset.sum_const, smul_eq_mul, hcard_pair]
    rw [hsum_val, hΩ_card]
    have hΩ_step : (∏ j ∈ Finset.range d, (2 ^ (2 * d - j) - 2 ^ j)) =
        (2 ^ (2 * d) - 1) * (2 ^ (2 * d - 1) - 2) *
          ∏ j ∈ Finset.range (d - 2), (2 ^ (2 * d - 2 - j) - 2 ^ (2 + j)) := by
      have hd2 : d = (d - 2) + 1 + 1 := by omega
      conv_lhs => arg 1; rw [hd2]
      rw [Finset.prod_range_succ', Finset.prod_range_succ']
      have hpr : (∏ j ∈ Finset.range (d - 2), (2 ^ (2 * d - (j + 1 + 1)) - 2 ^ (j + 1 + 1))) =
          ∏ j ∈ Finset.range (d - 2), (2 ^ (2 * d - 2 - j) - 2 ^ (2 + j)) :=
        Finset.prod_congr rfl fun j _ => by
          congr 1
          · congr 1; omega
          · congr 1; omega
      rw [hpr]
      simp only [Nat.sub_zero, pow_zero, zero_add, pow_one]
      ring
    rw [hΩ_step]
    have hfac : (2 ^ d - 1) * (2 ^ d - 2) * ((2 ^ d + 1) * (2 ^ (d - 1) + 1)) =
        (2 ^ (2 * d) - 1) * (2 ^ (2 * d - 1) - 2) := by
      have h1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
        rw [← pow_succ', show d - 1 + 1 = d by omega]
      have h2' : 2 ^ (2 * d - 1) = 2 * (2 ^ (d - 1)) ^ 2 := by
        rw [sq, ← pow_add, ← pow_succ', show d - 1 + (d - 1) + 1 = 2 * d - 1 by omega]
      have h3' : 2 ^ (2 * d) = (2 ^ d) ^ 2 := by rw [sq, ← pow_add, two_mul]
      rw [h3', h2', h1]
      have hge1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow (d - 1) 2 (by decide)
      have hge2 : 2 ≤ 2 * 2 ^ (d - 1) := by omega
      have hge1' : 1 ≤ (2 * 2 ^ (d - 1)) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      have hge2' : 2 ≤ 2 * (2 ^ (d - 1)) ^ 2 := by
        have : 1 ≤ (2 ^ (d - 1)) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        omega
      zify [show 1 ≤ 2 * 2 ^ (d - 1) by omega, hge2, hge1', hge2']
      ring
    calc (2 ^ d - 1) * (2 ^ d - 2) * (∏ j ∈ Finset.range (d - 2), _) * ((2 ^ d + 1) * (2 ^ (d - 1) + 1))
        = ((2 ^ d - 1) * (2 ^ d - 2) * ((2 ^ d + 1) * (2 ^ (d - 1) + 1))) *
            ∏ j ∈ Finset.range (d - 2), _ := by ring
      _ = (2 ^ (2 * d) - 1) * (2 ^ (2 * d - 1) - 2) * ∏ j ∈ Finset.range (d - 2), _ := by rw [hfac]

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  (zmod2_cases z).resolve_left hz

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_cases z with rfl | rfl <;> rfl

private lemma zmod2_mul_self (z : ZMod 2) : z * z = z := by
  rcases zmod2_cases z with rfl | rfl <;> rfl

private lemma branchCharTwoLarge {N : ℕ} {S : Finset (Fin N)} {F : Type} [Field F] [Fintype F]
    {x u : Fin N → F} {r : ℕ}
    (hq : Fintype.card F ≤ r ^ 2)
    (hbig : 576 < Fintype.card F)
    (h2 : (2 : F) = 0)
    (hoff : ∀ v ∈ S, x v * x v ≠ u v + u v)
    (hinj : ∀ v ∈ S, ∀ w ∈ S, x v = x w → u v = u w → v = w) :
    ∃ (t D B : ℕ) (A : Fin t → Finset (Fin N)),
      0 < D ∧ t ≤ 48 * r * D ∧ B * t ≤ 144 * D ^ 2 ∧
      #S * D ≤ ∑ i, #(A i) ∧
      (∀ i, A i ⊆ S) ∧
      (∀ i, ∀ v ∈ A i, ∀ w ∈ A i, v ≠ w → x v * x w ≠ u v + u w) ∧
      (∀ v w : Fin N, v ≠ w → #{i | v ∈ A i ∧ w ∈ A i} ≤ B) := by
  let q := Fintype.card F
  have hchar2 : CharP F 2 := by
    have hne0 : ringChar F ≠ 0 := CharP.char_ne_zero_of_finite F (ringChar F)
    have hpr : (ringChar F).Prime := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hne0
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
    have hrc : ringChar F = 2 := by
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hge := hpr.two_le
      omega
    rw [← hrc]
    exact ringChar.charP F
  have hadd_self : ∀ a : F, a + a = 0 := fun a => by
    have := mul_zero a
    rw [← two_mul, h2, zero_mul]
  have hsub_eq_add : ∀ a b : F, a - b = a + b := fun a b => by
    have h := hadd_self b
    linear_combination -h
  have hxne0 : ∀ v ∈ S, x v ≠ 0 := fun v hv hx0 =>
    hoff v hv (by rw [hx0, mul_zero, hadd_self])
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Dimension k >= 10 with q = 2^k
  let k := Module.finrank (ZMod 2) F
  have hcardF : q = 2 ^ k := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card] at h1
    simpa [q, k, Nat.card_eq_fintype_card] using h1
  have hk10 : 10 ≤ k := by
    by_contra hlt
    have hle : k ≤ 9 := by omega
    have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hle
    omega
  -- Frobenius square root in char 2 finite field
  have hfrob_inj : Function.Injective (fun a : F => a * a) := by
    intro a b hab
    dsimp only at hab
    have hsq : (a - b) * (a - b) = 0 := by
      have : (a - b) * (a - b) = a * a - b * b - 2 * b * (a - b) := by ring
      rw [this, h2, zero_mul, zero_mul, sub_zero, hab, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
  let frobEquiv : F ≃ F := Equiv.ofBijective (fun a : F => a * a)
    (Finite.injective_iff_bijective.mp hfrob_inj)
  let sqrt2 : F → F := frobEquiv.symm
  have hsqrt2_sq : ∀ a : F, sqrt2 a * sqrt2 a = a := fun a => frobEquiv.apply_symm_apply a
  have hsqrt2_eq : ∀ a b : F, a * a = b → sqrt2 b = a := fun a b h => by
    apply frobEquiv.injective
    simpa [frobEquiv, hsqrt2_sq] using h.symm
  -- Trace form over ZMod 2
  let Tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F
  have hTr_surj : Function.Surjective Tr := by
    have hne : Tr ≠ 0 := Algebra.trace_ne_zero (ZMod 2) F
    have hex : ∃ w : F, Tr w ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
    obtain ⟨w, hw⟩ := hex
    have hw1 : Tr w = 1 := zmod2_eq_one_of_ne_zero hw
    intro z
    rcases zmod2_cases z with rfl | rfl
    · exact ⟨0, map_zero Tr⟩
    · exact ⟨w, hw1⟩
  have hTr_sq : ∀ a : F, Tr (a * a) = Tr a := by
    intro a
    let b := Module.finBasis (ZMod 2) F
    have hLsq : LinearMap.mulLeft (ZMod 2) (a * a) =
        (LinearMap.mulLeft (ZMod 2) a) * (LinearMap.mulLeft (ZMod 2) a) := by
      ext y; simp
    change LinearMap.trace (ZMod 2) F (LinearMap.mulLeft (ZMod 2) (a * a)) =
      LinearMap.trace (ZMod 2) F (LinearMap.mulLeft (ZMod 2) a)
    rw [hLsq, LinearMap.trace_eq_matrix_trace (ZMod 2) b,
      LinearMap.trace_eq_matrix_trace (ZMod 2) b, LinearMap.toMatrix_mul]
    let M := LinearMap.toMatrix b b (LinearMap.mulLeft (ZMod 2) a)
    change (M * M).trace = M.trace
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hsplit : ∀ i : Fin k,
        (∑ j : Fin k, M i j * M j i) =
        M i i * M i i + ∑ j ∈ Finset.univ.erase i, M i j * M j i :=
      fun i => (Finset.add_sum_erase _ _ (mem_univ i)).symm
    have hsplit_sum : (∑ i : Fin k, ∑ j : Fin k, M i j * M j i) =
        (∑ i : Fin k, M i i * M i i) +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * M j i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hsplit i
    rw [hsplit_sum]
    have hpair : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * M j i) = 0 := by
      let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2
      have h1 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, M i j * M j i) =
          ∑ p ∈ pairs, M p.1 p.2 * M p.2 p.1 := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro s hs
          simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at hs
          exact mem_filter.mpr ⟨mem_univ _, hs.symm⟩
        · intro s₁ _ s₂ _ h
          exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
        · rintro ⟨i, j⟩ hp
          have hne := (mem_filter.mp hp).2
          exact ⟨⟨i, j⟩, mem_sigma.mpr ⟨mem_univ _, mem_erase.mpr ⟨hne.symm, mem_univ _⟩⟩, rfl⟩
      rw [h1]
      -- Split pairs into p.1 < p.2 and p.2 < p.1
      let upper := pairs.filter fun p => p.1 < p.2
      let lower := pairs.filter fun p => p.2 < p.1
      have hu : pairs = upper ∪ lower := by
        ext ⟨i, j⟩
        simp only [pairs, upper, lower, mem_union, mem_filter, mem_univ, true_and]
        exact ⟨fun h => (lt_or_gt_of_ne h).elim (fun hl => Or.inl ⟨h, hl⟩) (fun hg => Or.inr ⟨h, hg⟩),
          fun h => h.elim And.left And.left⟩
      have hd : Disjoint upper lower := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact lt_asymm (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
      have hsym_sum : (∑ p ∈ lower, M p.1 p.2 * M p.2 p.1) = ∑ p ∈ upper, M p.1 p.2 * M p.2 p.1 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp', hlt⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp').2.symm⟩, hlt⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          obtain ⟨hp', hlt⟩ := mem_filter.mp hp
          exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp').2.symm⟩, hlt⟩, rfl⟩
        · intro p _; ring
      rw [hu, Finset.sum_union hd, hsym_sum]
      exact zmod2_add_self _
    rw [hpair, add_zero]
    refine Finset.sum_congr rfl fun i _ => zmod2_mul_self (M i i)
  -- Nondegenerate symmetric bilinear form β(a, b) = Tr(a * b)
  let βF : F →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => Tr.comp (LinearMap.mulLeft (ZMod 2) a)
      map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
      map_smul' := fun c a => by ext b; simp }
  have hβF_apply : ∀ a b : F, βF a b = Tr (a * b) := fun _ _ => rfl
  have hβF_sym : ∀ a b : F, βF a b = βF b a := fun a b => by simp [hβF_apply, mul_comm]
  have hβF_nondeg : ∀ a : F, (∀ b : F, βF a b = 0) → a = 0 := by
    intro a ha
    by_contra ha0
    obtain ⟨w, hw⟩ := hTr_surj 1
    have h0 := ha (a⁻¹ * w)
    rw [hβF_apply, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul, hw] at h0
    exact one_ne_zero h0
  -- Hyperplane H = ker Tr (card q / 2)
  let Hsub : Submodule (ZMod 2) F := LinearMap.ker Tr
  let H : Finset F := Finset.univ.filter fun a => Tr a = 0
  have hH_dim : Module.finrank (ZMod 2) Hsub = k - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Tr
    rw [LinearMap.range_eq_top.mpr hTr_surj, finrank_top, Module.finrank_self] at hrk
    change 1 + Module.finrank (ZMod 2) Hsub = k at hrk
    omega
  have hH_card : #H = 2 ^ (k - 1) := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Hsub)
    rw [ZMod.card, hH_dim] at h1
    have h2' : #H = Fintype.card Hsub := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h2']
    simpa [Nat.card_eq_fintype_card] using h1
  -- Construct v0 in F \ H (Tr v0 = 1) and symplectic subspace V <= H ∩ v0^perp of dim 2*d
  -- with 2 <= d, 2^(2*d) <= q/2, and q <= 4 * 2^(2*d)
  have hsymp_data : ∃ (v₀ : F) (d : ℕ) (Vsub : Submodule (ZMod 2) F),
      Tr v₀ = 1 ∧
      2 ≤ d ∧
      2 ^ (2 * d) ≤ 2 ^ (k - 1) ∧
      2 ^ k ≤ 4 * 2 ^ (2 * d) ∧
      (∀ x ∈ Vsub, Tr x = 0) ∧
      (∀ x ∈ Vsub, βF v₀ x = 0) ∧
      Module.finrank (ZMod 2) Vsub = 2 * d ∧
      (∀ x : Vsub, (∀ y : Vsub, βF x.1 y.1 = 0) → x = 0) := by
    have hZ2_add_self : ∀ z : ZMod 2, z + z = 0 := zmod2_add_self
    have hmul1 : LinearMap.mulLeft (ZMod 2) (1 : F) = 1 := by ext y; simp
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- k = m + m even => any v0 with Tr v0 = 1, d = m - 1, Vsub = Hsub ∩ v0^perp
      obtain ⟨v₀, hv₀⟩ := hTr_surj 1
      let Vsub : Submodule (ZMod 2) F :=
        { carrier := {x : F | Tr x = 0 ∧ βF v₀ x = 0}
          add_mem' := fun hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero],
            by rw [map_add, hx.2, hy.2, add_zero]⟩
          zero_mem' := ⟨map_zero _, map_zero _⟩
          smul_mem' := fun c _ hx => ⟨by rw [map_smul, hx.1, smul_zero],
            by rw [map_smul, hx.2, smul_zero]⟩ }
      have hTr1 : Tr (1 : F) = 0 := by
        change LinearMap.trace (ZMod 2) F (LinearMap.mulLeft (ZMod 2) (1 : F)) = 0
        rw [hmul1, LinearMap.trace_one, show Module.finrank (ZMod 2) F = m + m from hm,
          ← two_mul, Nat.cast_mul]
        simp
        exact Or.inl rfl
      have hli1v : LinearIndependent (ZMod 2) (![1, v₀] : Fin 2 → F) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_two] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hTr_c := congrArg Tr hc
        simp only [map_add, map_smul, hTr1, hv₀, smul_eq_mul, mul_zero, zero_add, mul_one,
          map_zero] at hTr_c
        have hc0 : c 0 = 0 := by
          rw [hTr_c, zero_smul, add_zero] at hc
          rcases zmod2_cases (c 0) with h0 | h1
          · exact h0
          · rw [h1, one_smul] at hc; exact absurd hc one_ne_zero
        intro i; fin_cases i
        · exact hc0
        · simpa using hTr_c
      have hV_eq : Vsub = orthSub βF (![1, v₀] : Fin 2 → F) := by
        ext x
        simp only [Vsub, orthSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          hβF_apply, one_mul]
      have hVdim : Module.finrank (ZMod 2) Vsub = 2 * (m - 1) := by
        rw [hV_eq]
        have h := finrank_orth_sub βF hβF_nondeg (![1, v₀] : Fin 2 → F) hli1v
        change Module.finrank (ZMod 2) _ + 2 = k at h
        omega
      have hVnondeg : ∀ x : Vsub, (∀ y : Vsub, βF x.1 y.1 = 0) → x = 0 := by
        intro x hx
        apply Subtype.ext
        apply hβF_nondeg
        intro y
        let c₂ : ZMod 2 := Tr y
        let c₁ : ZMod 2 := Tr y + βF v₀ y
        let y' : F := y + c₁ • (1 : F) + c₂ • v₀
        have hy'_Tr : Tr y' = 0 := by
          simp only [y', map_add, map_smul, hTr1, hv₀, smul_eq_mul, mul_zero, add_zero, mul_one, c₂]
          exact hZ2_add_self (Tr y)
        have hy'_β : βF v₀ y' = 0 := by
          have hβv1 : βF v₀ 1 = 1 := by simp [hβF_apply, hv₀]
          have hβvv : βF v₀ v₀ = 1 := by rw [hβF_apply, hTr_sq, hv₀]
          simp only [y', map_add, map_smul, hβv1, hβvv, smul_eq_mul, mul_one, c₁, c₂]
          have htmp : βF v₀ y + (Tr y + βF v₀ y) + Tr y = (βF v₀ y + βF v₀ y) + (Tr y + Tr y) := by ring
          rw [htmp, hZ2_add_self, hZ2_add_self, add_zero]
        have hxy' : βF x.1 y' = 0 := hx ⟨y', hy'_Tr, hy'_β⟩
        have hx1 : βF x.1 1 = 0 := by simp [hβF_apply, x.2.1]
        have hxv0 : βF x.1 v₀ = 0 := by rw [hβF_sym]; exact x.2.2
        simpa only [y', map_add, map_smul, hx1, hxv0, smul_zero, add_zero] using hxy'
      refine ⟨v₀, m - 1, Vsub, hv₀, by omega, ?_, ?_, fun _ h => h.1, fun _ h => h.2, hVdim, hVnondeg⟩
      · exact Nat.pow_le_pow_right (by decide) (by omega)
      · rw [show 4 * 2 ^ (2 * (m - 1)) = 2 ^ (2 * (m - 1) + 2) by ring]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    · -- k = 2 * m + 1 odd => v0 = 1 (Tr 1 = 1), d = m, Vsub = Hsub
      have hTr1 : Tr (1 : F) = 1 := by
        change LinearMap.trace (ZMod 2) F (LinearMap.mulLeft (ZMod 2) (1 : F)) = 1
        rw [hmul1, LinearMap.trace_one, show Module.finrank (ZMod 2) F = 2 * m + 1 from hm]
        push_cast
        simp
        exact Or.inl rfl
      have hHnondeg : ∀ x : Hsub, (∀ y : Hsub, βF x.1 y.1 = 0) → x = 0 := by
        intro x hx
        apply Subtype.ext
        apply hβF_nondeg
        intro y
        let c : ZMod 2 := Tr y
        let y' : F := y + c • (1 : F)
        have hy'_Tr : Tr y' = 0 := by
          simp only [y', map_add, map_smul, hTr1, smul_eq_mul, mul_one, c]
          exact hZ2_add_self (Tr y)
        have hxy' : βF x.1 y' = 0 := hx ⟨y', hy'_Tr⟩
        have hx1 : βF x.1 1 = 0 := by
          rw [hβF_apply, mul_one]; exact x.2
        simpa only [y', map_add, map_smul, hx1, smul_zero, add_zero] using hxy'
      refine ⟨1, m, Hsub, hTr1, by omega, ?_, ?_, fun _ hx => hx,
        fun x hx => by rw [hβF_apply, one_mul]; exact hx, by rw [hH_dim, hm]; omega, hHnondeg⟩
      · exact Nat.pow_le_pow_right (by decide) (by omega)
      · rw [show 4 * 2 ^ (2 * m) = 2 ^ (2 * m + 2) by ring]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨v₀, d, Vsub, hv₀, hd2, h2d_le, hq_le_4, hV_Tr, hV_orth, hV_dim, hV_nondeg⟩ := hsymp_data
  have hV_card : Fintype.card Vsub = 2 ^ (2 * d) := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := Vsub)
    rw [ZMod.card, hV_dim] at h1
    simpa [Nat.card_eq_fintype_card] using h1
  -- Symplectic form on Vsub
  let βV : Vsub →ₗ[ZMod 2] Vsub →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => (βF a.1).comp Vsub.subtype
      map_add' := fun a₁ a₂ => by ext b; simp
      map_smul' := fun c a => by ext b; simp }
  have hβV_alt : ∀ a : Vsub, βV a a = 0 := fun a => by
    change βF a.1 a.1 = 0
    rw [hβF_apply, hTr_sq]
    exact hV_Tr a.1 a.2
  have hβV_sym : ∀ a b : Vsub, βV a b = βV b a := fun a b => hβF_sym a.1 b.1
  have hβV_nondeg : ∀ a : Vsub, (∀ b : Vsub, βV a b = 0) → a = 0 := hV_nondeg
  -- Ordered linearly independent isotropic d-tuples in Vsub
  let Ω : Finset (Fin d → Vsub) := Finset.univ.filter fun e =>
    LinearIndependent (ZMod 2) e ∧ (∀ i j, βV (e i) (e j) = 0)
  obtain ⟨hΩ_pos, hΩ_one, hΩ_two⟩ :=
    omega_span_counts βV hβV_alt hβV_sym hβV_nondeg d hd2 hV_dim
  -- Affine isotropic subspace Xset e = v0 + span(range e)
  let Xset (e : Fin d → Vsub) : Finset F :=
    Finset.univ.filter fun y : F =>
      ∃ w : Vsub, w ∈ Submodule.span (ZMod 2) (Set.range e) ∧ y = v₀ + w.1
  have hXset_card : ∀ e ∈ Ω, #(Xset e) = 2 ^ d := by
    intro e he
    have hli : LinearIndependent (ZMod 2) e := (mem_filter.mp he).2.1
    rw [← card_span_fin_two e hli, ← Finset.card_univ]
    refine (Finset.card_bij (fun (w : Submodule.span (ZMod 2) (Set.range e)) _ => v₀ + w.1.1)
      ?_ ?_ ?_).symm
    · intro w _
      exact mem_filter.mpr ⟨mem_univ _, w.1, w.2, rfl⟩
    · intro w₁ _ w₂ _ h
      exact Subtype.ext (Subtype.ext (add_left_cancel h))
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := (mem_filter.mp hy).2
      exact ⟨⟨w, hw⟩, mem_univ _, rfl⟩
  have hXset_ne0 : ∀ e, ∀ y ∈ Xset e, y ≠ 0 := by
    intro e y hy hy0
    obtain ⟨w, _, rfl⟩ := (mem_filter.mp hy).2
    have h1 : Tr (v₀ + w.1) = 1 := by rw [map_add, hv₀, hV_Tr w.1 w.2, add_zero]
    rw [hy0, map_zero] at h1
    exact zero_ne_one h1
  have hXset_prod_Tr : ∀ e ∈ Ω, ∀ y₁ ∈ Xset e, ∀ y₂ ∈ Xset e, Tr (y₁ * y₂) = 1 := by
    intro e he y₁ hy₁ y₂ hy₂
    have hiso : ∀ i j, βV (e i) (e j) = 0 := (mem_filter.mp he).2.2
    obtain ⟨w₁, hw₁, rfl⟩ := (mem_filter.mp hy₁).2
    obtain ⟨w₂, hw₂, rfl⟩ := (mem_filter.mp hy₂).2
    have hβ12 : βV w₁ w₂ = 0 := by
      obtain ⟨c₁, hc₁⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw₁
      obtain ⟨c₂, hc₂⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw₂
      rw [← hc₁, ← hc₂, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, map_sum, LinearMap.coe_sum, Finset.sum_apply]
      rw [Finset.sum_eq_zero fun i _ => by
        rw [map_smul, LinearMap.smul_apply, hiso i j, smul_zero], smul_zero]
    have hexp : (v₀ + w₁.1) * (v₀ + w₂.1) = v₀ * v₀ + v₀ * w₂.1 + w₁.1 * v₀ + w₁.1 * w₂.1 := by ring
    rw [hexp, map_add, map_add, map_add, hTr_sq, hv₀]
    have h1 : Tr (v₀ * w₂.1) = 0 := hV_orth w₂.1 w₂.2
    have h2' : Tr (w₁.1 * v₀) = 0 := by rw [mul_comm]; exact hV_orth w₁.1 w₁.2
    have h3' : Tr (w₁.1 * w₂.1) = 0 := hβ12
    rw [h1, h2', h3', add_zero, add_zero, add_zero]
  -- GL2(F) x Omega family
  let G2 := {A : Matrix (Fin 2) (Fin 2) F // A.det ≠ 0}
  let Ωsub := {e : Fin d → Vsub // e ∈ Ω}
  let gAct (A : G2) (px pu : F) : F × F :=
    (sqrt2 A.1.det * px / (A.1 1 0 * pu + A.1 1 1),
     (A.1 0 0 * pu + A.1 0 1) / (A.1 1 0 * pu + A.1 1 1))
  let Aset (idx : G2 × Ωsub) : Finset (Fin N) :=
    S.filter fun v =>
      idx.1.1 1 0 * u v + idx.1.1 1 1 ≠ 0 ∧
      (gAct idx.1 (x v) (u v)).1 ∈ Xset idx.2.1 ∧
      (gAct idx.1 (x v) (u v)).2 ∈ H
  -- Preserves adjacency: x1*x2 = u1 + u2 => x1'*x2' = u1' + u2'
  have hpres_adj : ∀ (A : G2) (x₁ u₁ x₂ u₂ : F),
      A.1 1 0 * u₁ + A.1 1 1 ≠ 0 → A.1 1 0 * u₂ + A.1 1 1 ≠ 0 →
      x₁ * x₂ = u₁ + u₂ →
      (gAct A x₁ u₁).1 * (gAct A x₂ u₂).1 = (gAct A x₁ u₁).2 + (gAct A x₂ u₂).2 := by
    intro A x₁ u₁ x₂ u₂ hd₁ hd₂ hadj
    simp only [gAct]
    have hdet : A.1.det = A.1 0 0 * A.1 1 1 + A.1 0 1 * A.1 1 0 := by
      rw [Matrix.det_fin_two, hsub_eq_add]
    field_simp [hd₁, hd₂]
    have hsq : sqrt2 A.1.det ^ 2 = A.1.det := by rw [sq, hsqrt2_sq]
    rw [hsq, mul_assoc, hadj, hdet]
    linear_combination -(A.1 0 0 * A.1 1 0 * u₁ * u₂ + A.1 0 1 * A.1 1 1) * h2
  -- Independence of Aset
  have hind : ∀ idx : G2 × Ωsub, ∀ v ∈ Aset idx, ∀ w ∈ Aset idx, v ≠ w →
      x v * x w ≠ u v + u w := by
    intro ⟨A, e⟩ v hv w hw _ hadj
    obtain ⟨_, hd₁, hx₁, hu₁⟩ := mem_filter.mp hv
    obtain ⟨_, hd₂, hx₂, hu₂⟩ := mem_filter.mp hw
    have h' := hpres_adj A (x v) (u v) (x w) (u w) hd₁ hd₂ hadj
    have hTrL : Tr ((gAct A (x v) (u v)).1 * (gAct A (x w) (u w)).1) = 1 :=
      hXset_prod_Tr e.1 e.2 _ hx₁ _ hx₂
    have hTrR : Tr ((gAct A (x v) (u v)).2 + (gAct A (x w) (u w)).2) = 0 := by
      rw [map_add, (mem_filter.mp hu₁).2, (mem_filter.mp hu₂).2, add_zero]
    rw [h', hTrR] at hTrL
    exact zero_ne_one hTrL
  -- Explicit parameterization of {A : G2 | denom != 0 ∧ gAct A x0 u0 = (x', u')}
  let Fneq0 : Finset F := Finset.univ.erase 0
  have hFneq0_card : #Fneq0 = q - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ]
  let mkMat (x₀ u₀ x' u' c s : F) : Matrix (Fin 2) (Fin 2) F :=
    let a := c * u' + s * (x' / x₀) ^ 2
    !![a, s * u' + a * u₀; c, s + c * u₀]
  have hmkMat_det : ∀ x₀ u₀ x' u' c s : F,
      (mkMat x₀ u₀ x' u' c s).det = (s * (x' / x₀)) ^ 2 := by
    intro x₀ u₀ x' u' c s
    simp only [mkMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hmkMat_eq : ∀ (x₀ u₀ x' u' : F), x₀ ≠ 0 → x' ≠ 0 →
      ∀ (A : G2), A.1 1 0 * u₀ + A.1 1 1 ≠ 0 → gAct A x₀ u₀ = (x', u') →
      A.1 = mkMat x₀ u₀ x' u' (A.1 1 0) (A.1 1 0 * u₀ + A.1 1 1) := by
    intro x₀ u₀ x' u' hx₀ hx' A hden hact
    let c := A.1 1 0
    let s := A.1 1 0 * u₀ + A.1 1 1
    have hs : s ≠ 0 := hden
    have hd : A.1 1 1 = s + c * u₀ := by
      have := hadd_self (c * u₀)
      dsimp only [s, c]; linear_combination -this
    have hx_eq : sqrt2 A.1.det * x₀ / s = x' := congrArg Prod.fst hact
    have hu_eq : (A.1 0 0 * u₀ + A.1 0 1) / s = u' := congrArg Prod.snd hact
    have hb : A.1 0 1 = s * u' + A.1 0 0 * u₀ := by
      have h1 : A.1 0 0 * u₀ + A.1 0 1 = s * u' := by
        rw [← hu_eq]; field_simp [hs]
      have h2' := hadd_self (A.1 0 0 * u₀)
      linear_combination h1 - h2'
    have hdet_val : A.1.det = (s * (x' / x₀)) ^ 2 := by
      have h1 : sqrt2 A.1.det = s * (x' / x₀) := by
        have h2' : sqrt2 A.1.det * x₀ = s * x' := by
          rw [← hx_eq]; field_simp [hs]
        field_simp [hx₀]
        linear_combination h2'
      rw [← hsqrt2_sq A.1.det, h1, sq]
    have hdet_lin : A.1.det = s * (A.1 0 0 - c * u') := by
      rw [Matrix.det_fin_two, hd, hb]
      change A.1 0 0 * (s + c * u₀) - (s * u' + A.1 0 0 * u₀) * c = s * (A.1 0 0 - c * u')
      ring
    have ha : A.1 0 0 = c * u' + s * (x' / x₀) ^ 2 := by
      have h1 : s * (A.1 0 0 - c * u') = s * (s * (x' / x₀) ^ 2) := by
        rw [← hdet_lin, hdet_val]; ring
      have h2' : A.1 0 0 - c * u' = s * (x' / x₀) ^ 2 := mul_left_cancel₀ hs h1
      linear_combination h2'
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [mkMat, Matrix.of_apply]; exact ha
    · change A.1 0 1 = s * u' + (c * u' + s * (x' / x₀) ^ 2) * u₀
      rw [hb, ha]
    · rfl
    · simp only [mkMat, Matrix.of_apply]; exact hd
  have hfiber_one : ∀ (x₀ u₀ x' u' : F), x₀ ≠ 0 → x' ≠ 0 →
      #{A : G2 | A.1 1 0 * u₀ + A.1 1 1 ≠ 0 ∧ gAct A x₀ u₀ = (x', u')} = q * (q - 1) := by
    intro x₀ u₀ x' u' hx₀ hx'
    rw [← hFneq0_card, show q = #(Finset.univ : Finset F) from (Finset.card_univ).symm,
      ← Finset.card_product]
    refine (Finset.card_bij
      (fun (cs : F × F) (hcs : cs ∈ Finset.univ ×ˢ Fneq0) =>
        (⟨mkMat x₀ u₀ x' u' cs.1 cs.2, by
          rw [hmkMat_det]
          have hs : cs.2 ≠ 0 := (mem_erase.mp (mem_product.mp hcs).2).1
          exact pow_ne_zero 2 (mul_ne_zero hs (div_ne_zero hx' hx₀))⟩ : G2))
      ?_ ?_ ?_).symm
    · intro ⟨c, s⟩ hcs
      have hs : s ≠ 0 := (mem_erase.mp (mem_product.mp hcs).2).1
      have hden : mkMat x₀ u₀ x' u' c s 1 0 * u₀ + mkMat x₀ u₀ x' u' c s 1 1 = s := by
        simp only [mkMat, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        have := hadd_self (c * u₀)
        linear_combination this
      refine mem_filter.mpr ⟨mem_univ _, by rw [hden]; exact hs, ?_⟩
      ext
      · simp only [gAct, hden, hmkMat_det]
        rw [hsqrt2_eq (s * (x' / x₀)) _ (by ring)]
        field_simp [hs, hx₀]
      · simp only [gAct, hden]
        have hnum : mkMat x₀ u₀ x' u' c s 0 0 * u₀ + mkMat x₀ u₀ x' u' c s 0 1 = s * u' := by
          simp only [mkMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have := hadd_self ((c * u' + s * (x' / x₀) ^ 2) * u₀)
          linear_combination this
        rw [hnum]
        field_simp [hs]
    · intro ⟨c₁, s₁⟩ _ ⟨c₂, s₂⟩ _ heq
      have hM : mkMat x₀ u₀ x' u' c₁ s₁ = mkMat x₀ u₀ x' u' c₂ s₂ := congrArg Subtype.val heq
      have hc : c₁ = c₂ := by simpa [mkMat] using congrFun (congrFun hM 1) 0
      have hd : s₁ + c₁ * u₀ = s₂ + c₂ * u₀ := by simpa [mkMat] using congrFun (congrFun hM 1) 1
      rw [hc] at hd
      exact Prod.ext hc (add_right_cancel hd)
    · intro A hA
      obtain ⟨hden, hact⟩ := (mem_filter.mp hA).2
      refine ⟨(A.1 1 0, A.1 1 0 * u₀ + A.1 1 1),
        mem_product.mpr ⟨mem_univ _, mem_erase.mpr ⟨hden, mem_univ _⟩⟩, ?_⟩
      exact Subtype.ext (hmkMat_eq x₀ u₀ x' u' hx₀ hx' A hden hact).symm
  -- Exact one-point degree D
  let D : ℕ := q * (q - 1) * 2 ^ d * 2 ^ (k - 1) * #Ω
  have hDpos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (Nat.pos_of_ne_zero (pow_ne_zero d (by decide))))
      (Nat.pos_of_ne_zero (pow_ne_zero (k - 1) (by decide)))) hΩ_pos
  have hdeg : ∀ v ∈ S, #{idx : G2 × Ωsub | v ∈ Aset idx} = D := by
    intro v hvS
    have hxv : x v ≠ 0 := hxne0 v hvS
    have hpart : (Finset.univ.filter fun idx : G2 × Ωsub => v ∈ Aset idx) =
        (Finset.univ : Finset Ωsub).biUnion fun e =>
          (Xset e.1 ×ˢ H).biUnion fun xu =>
            (Finset.univ.filter fun A : G2 =>
              A.1 1 0 * u v + A.1 1 1 ≠ 0 ∧ gAct A (x v) (u v) = xu).image fun A => (A, e) := by
      ext ⟨A, e⟩
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_product, Aset, hvS]
      constructor
      · rintro ⟨hden, hx', hu'⟩
        exact ⟨e, gAct A (x v) (u v), ⟨hx', hu'⟩, A, ⟨hden, rfl⟩, rfl⟩
      · rintro ⟨e', xu, ⟨hx', hu'⟩, A', ⟨hden, hact⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [hact]
        exact ⟨hden, hx', hu'⟩
    rw [hpart, Finset.card_biUnion]
    · have hinner : ∀ e : Ωsub,
          #((Xset e.1 ×ˢ H).biUnion fun xu =>
              (Finset.univ.filter fun A : G2 =>
                A.1 1 0 * u v + A.1 1 1 ≠ 0 ∧ gAct A (x v) (u v) = xu).image fun A => (A, e)) =
          q * (q - 1) * 2 ^ d * 2 ^ (k - 1) := by
        intro e
        rw [Finset.card_biUnion]
        · have hterm : ∀ xu ∈ Xset e.1 ×ˢ H,
              #((Finset.univ.filter fun A : G2 =>
                A.1 1 0 * u v + A.1 1 1 ≠ 0 ∧ gAct A (x v) (u v) = xu).image fun A => (A, e)) =
              q * (q - 1) := by
            intro ⟨x', u'⟩ hxu
            rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
            exact hfiber_one (x v) (u v) x' u' hxv (hXset_ne0 e.1 x' (mem_product.mp hxu).1)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product,
            hXset_card e.1 e.2, hH_card, smul_eq_mul]
          ring
        · intro xu₁ _ xu₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hp₁
          obtain ⟨A₂, hA₂, heq⟩ := mem_image.mp hp₂
          obtain ⟨rfl, _⟩ := Prod.mk.inj heq
          exact hne ((mem_filter.mp hA₁).2.2.symm.trans (mem_filter.mp hA₂).2.2)
      rw [Finset.sum_congr rfl fun e _ => hinner e, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul]
      dsimp [D]; ring
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, hp₁'⟩ := mem_biUnion.mp hp₁
      obtain ⟨_, _, hp₂'⟩ := mem_biUnion.mp hp₂
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁'
      obtain ⟨_, _, heq⟩ := mem_image.mp hp₂'
      exact hne (Prod.mk.inj heq).2.symm
  have hsum : #S * D ≤ ∑ idx : G2 × Ωsub, #(Aset idx) := by
    have hdbl : ∑ idx : G2 × Ωsub, #(Aset idx) = ∑ v ∈ S, #{idx : G2 × Ωsub | v ∈ Aset idx} := by
      simp_rw [Finset.card_eq_sum_ones]
      calc ∑ idx : G2 × Ωsub, ∑ _v ∈ Aset idx, 1
          = ∑ idx : G2 × Ωsub, ∑ v ∈ S, if v ∈ Aset idx then 1 else 0 :=
            Finset.sum_congr rfl fun idx _ => by
              rw [← Finset.sum_filter]
              congr 1; ext v; simp [Aset]
        _ = ∑ v ∈ S, ∑ idx : G2 × Ωsub, if v ∈ Aset idx then 1 else 0 := Finset.sum_comm
        _ = ∑ v ∈ S, ∑ _idx ∈ Finset.univ.filter fun idx : G2 × Ωsub => v ∈ Aset idx, 1 :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
    rw [hdbl, Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  -- Pair overlap bound B = q^2 * (q - 1) * #Ω
  let B : ℕ := q * q * (q - 1) * #Ω
  have hov : ∀ v w : Fin N, v ≠ w → #{idx : G2 × Ωsub | v ∈ Aset idx ∧ w ∈ Aset idx} ≤ B := by
    intro v w hvw
    by_cases hvS : v ∈ S
    · by_cases hwS : w ∈ S
      · have hxv : x v ≠ 0 := hxne0 v hvS
        have hxw : x w ≠ 0 := hxne0 w hwS
        by_cases huv : u v = u w
        · -- Case 2: u v = u w => x v != x w, ratio ρ = x w / x v
          have hxvw : x v ≠ x w := fun h => hvw (hinj v hvS w hwS h huv)
          let ρ : F := x w / x v
          have hρ0 : ρ ≠ 0 := div_ne_zero hxw hxv
          have hρ1 : ρ ≠ 1 := fun h => hxvw (by
            have h1 : x w = x v := by rw [← mul_one (x v), ← h]; dsimp [ρ]; field_simp [hxv]
            exact h1.symm)
          let goodXE : Finset (F × Ωsub) :=
            Finset.univ.filter fun p => p.1 ∈ Xset p.2.1 ∧ ρ * p.1 ∈ Xset p.2.1
          -- Map (A, e) -> ((c, s, u1'), (x1', e)) is injective into (univ x Fneq0 x H) x goodXE
          have hinj_map : #{idx : G2 × Ωsub | v ∈ Aset idx ∧ w ∈ Aset idx} ≤
              #(((Finset.univ : Finset F) ×ˢ Fneq0 ×ˢ H) ×ˢ goodXE) := by
            refine Finset.card_le_card_of_injOn
              (fun idx : G2 × Ωsub =>
                ((idx.1.1 1 0, idx.1.1 1 0 * u v + idx.1.1 1 1, (gAct idx.1 (x v) (u v)).2),
                 ((gAct idx.1 (x v) (u v)).1, idx.2))) ?_ ?_
            · intro ⟨A, e⟩ hmem
              obtain ⟨hvA, hwA⟩ := (mem_filter.mp hmem).2
              obtain ⟨_, hd₁, hx₁, hu₁⟩ := mem_filter.mp hvA
              obtain ⟨_, _, hx₂, _⟩ := mem_filter.mp hwA
              have hx₂_eq : (gAct A (x w) (u w)).1 = ρ * (gAct A (x v) (u v)).1 := by
                simp only [gAct, ← huv, ρ]
                field_simp [hxv, hd₁]
              rw [hx₂_eq] at hx₂
              simp only [Finset.mem_coe, mem_product, mem_univ, Fneq0, mem_erase, true_and, and_true,
                goodXE, mem_filter]
              exact ⟨⟨hd₁, hu₁⟩, hx₁, hx₂⟩
            · intro ⟨A₁, e₁⟩ h₁ ⟨A₂, e₂⟩ h₂ heq
              obtain ⟨hvA₁, _⟩ := (mem_filter.mp h₁).2
              obtain ⟨hvA₂, _⟩ := (mem_filter.mp h₂).2
              obtain ⟨_, hd₁, hx₁, _⟩ := mem_filter.mp hvA₁
              obtain ⟨_, hd₂, _, _⟩ := mem_filter.mp hvA₂
              have hleft := congrArg Prod.fst heq
              have hright := congrArg Prod.snd heq
              dsimp only at hleft hright
              have he : e₁ = e₂ := congrArg Prod.snd hright
              have hx' : (gAct A₁ (x v) (u v)).1 = (gAct A₂ (x v) (u v)).1 :=
                congrArg (fun t : F × Ωsub => t.1) hright
              have hc : A₁.1 1 0 = A₂.1 1 0 := congrArg Prod.fst hleft
              have hs : A₁.1 1 0 * u v + A₁.1 1 1 = A₂.1 1 0 * u v + A₂.1 1 1 :=
                congrArg (fun t => t.2.1) hleft
              have hu' : (gAct A₁ (x v) (u v)).2 = (gAct A₂ (x v) (u v)).2 :=
                congrArg (fun t => t.2.2) hleft
              have hx1ne : (gAct A₁ (x v) (u v)).1 ≠ 0 := hXset_ne0 e₁.1 _ hx₁
              have hM₁ := hmkMat_eq (x v) (u v) (gAct A₁ (x v) (u v)).1 (gAct A₁ (x v) (u v)).2
                hxv hx1ne A₁ hd₁ rfl
              have hM₂ := hmkMat_eq (x v) (u v) (gAct A₁ (x v) (u v)).1 (gAct A₁ (x v) (u v)).2
                hxv hx1ne A₂ hd₂ (Prod.ext hx'.symm hu'.symm)
              rw [← hs, ← hc] at hM₂
              exact Prod.ext (Subtype.ext (hM₁.trans hM₂.symm)) he
          -- Bound #goodXE <= 2 * #Ω via omega_span_counts
          have hgoodXE_le : #goodXE ≤ 2 * #Ω := by
            let M : ℕ := (2 ^ d + 1) * (2 ^ (d - 1) + 1)
            have hMpos : 0 < M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            let E1 := goodXE.filter fun p => p.1 = v₀
            let E2 := goodXE.filter fun p => p.1 = ρ⁻¹ * v₀
            let E3 := goodXE.filter fun p => p.1 ≠ v₀ ∧ p.1 ≠ ρ⁻¹ * v₀
            have hcovE : goodXE ⊆ E1 ∪ E2 ∪ E3 := by
              intro p hp
              simp only [E1, E2, E3, mem_union, mem_filter]
              by_cases h1 : p.1 = v₀
              · exact Or.inl (Or.inl ⟨hp, h1⟩)
              · by_cases h2' : p.1 = ρ⁻¹ * v₀
                · exact Or.inl (Or.inr ⟨hp, h2'⟩)
                · exact Or.inr ⟨hp, h1, h2'⟩
            have hE1 : #E1 * (2 ^ d + 1) ≤ #Ω := by
              by_cases hem : E1.Nonempty
              · obtain ⟨⟨y₀, e₀⟩, hye⟩ := hem
                obtain ⟨hgood, hy0⟩ := mem_filter.mp hye
                obtain ⟨_, hρy⟩ := (mem_filter.mp hgood).2
                rw [hy0] at hρy
                obtain ⟨w₂, _, hw₂eq⟩ := (mem_filter.mp hρy).2
                have hw₂_ne0 : w₂ ≠ 0 := by
                  intro h0
                  rw [h0, ZeroMemClass.coe_zero, add_zero] at hw₂eq
                  have hv0ne : v₀ ≠ 0 := fun h => by
                    rw [h, map_zero] at hv₀; exact zero_ne_one hv₀
                  have h1 : (ρ - 1) * v₀ = 0 := by linear_combination hw₂eq
                  exact hρ1 (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hv0ne))
                have hle : #E1 ≤ #{e ∈ Ω | w₂ ∈ Submodule.span (ZMod 2) (Set.range e)} := by
                  refine Finset.card_le_card_of_injOn (fun p => p.2.1) ?_ ?_
                  · intro ⟨y, e⟩ hp
                    obtain ⟨hg, hy⟩ := mem_filter.mp hp
                    obtain ⟨_, hρ⟩ := (mem_filter.mp hg).2
                    rw [hy] at hρ
                    obtain ⟨w', hw', hw'eq⟩ := (mem_filter.mp hρ).2
                    have heqw : w' = w₂ := Subtype.ext (add_left_cancel (hw'eq.symm.trans hw₂eq))
                    rw [heqw] at hw'
                    exact mem_filter.mpr ⟨e.2, hw'⟩
                  · intro ⟨y₁, e₁⟩ h₁ ⟨y₂, e₂⟩ h₂ heq
                    exact Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
                      (Subtype.ext heq)
                calc #E1 * (2 ^ d + 1)
                    ≤ #{e ∈ Ω | w₂ ∈ Submodule.span (ZMod 2) (Set.range e)} * (2 ^ d + 1) :=
                      Nat.mul_le_mul_right _ hle
                  _ = #Ω := hΩ_one w₂ hw₂_ne0
              · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty, zero_mul]
                exact Nat.zero_le _
            have hE2 : #E2 * (2 ^ d + 1) ≤ #Ω := by
              by_cases hem : E2.Nonempty
              · obtain ⟨⟨y₀, e₀⟩, hye⟩ := hem
                obtain ⟨hgood, hy0⟩ := mem_filter.mp hye
                obtain ⟨hy1, _⟩ := (mem_filter.mp hgood).2
                rw [hy0] at hy1
                obtain ⟨w₁, _, hw₁eq⟩ := (mem_filter.mp hy1).2
                have hw₁_ne0 : w₁ ≠ 0 := by
                  intro h0
                  rw [h0, ZeroMemClass.coe_zero, add_zero] at hw₁eq
                  have hv0ne : v₀ ≠ 0 := fun h => by
                    rw [h, map_zero] at hv₀; exact zero_ne_one hv₀
                  have h1 : (1 - ρ) * v₀ = 0 := by
                    have := congrArg (ρ * ·) hw₁eq
                    rw [← mul_assoc, mul_inv_cancel₀ hρ0, one_mul] at this
                    linear_combination this
                  exact hρ1 (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hv0ne)).symm
                have hle : #E2 ≤ #{e ∈ Ω | w₁ ∈ Submodule.span (ZMod 2) (Set.range e)} := by
                  refine Finset.card_le_card_of_injOn (fun p => p.2.1) ?_ ?_
                  · intro ⟨y, e⟩ hp
                    obtain ⟨hg, hy⟩ := mem_filter.mp hp
                    obtain ⟨h1', _⟩ := (mem_filter.mp hg).2
                    rw [hy] at h1'
                    obtain ⟨w', hw', hw'eq⟩ := (mem_filter.mp h1').2
                    have heqw : w' = w₁ := Subtype.ext (add_left_cancel (hw'eq.symm.trans hw₁eq))
                    rw [heqw] at hw'
                    exact mem_filter.mpr ⟨e.2, hw'⟩
                  · intro ⟨y₁, e₁⟩ h₁ ⟨y₂, e₂⟩ h₂ heq
                    exact Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
                      (Subtype.ext heq)
                calc #E2 * (2 ^ d + 1)
                    ≤ #{e ∈ Ω | w₁ ∈ Submodule.span (ZMod 2) (Set.range e)} * (2 ^ d + 1) :=
                      Nat.mul_le_mul_right _ hle
                  _ = #Ω := hΩ_one w₁ hw₁_ne0
              · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty, zero_mul]
                exact Nat.zero_le _
            have hE3 : #E3 * M ≤ 2 ^ (2 * d) * #Ω := by
              have hpart3 : E3 ⊆ (Finset.univ : Finset Vsub).biUnion fun w₁ =>
                  E3.filter fun p => p.1 = v₀ + w₁.1 := by
                intro ⟨y, e⟩ hp
                obtain ⟨hg, _, _⟩ := mem_filter.mp hp
                obtain ⟨w₁, _, hy⟩ := (mem_filter.mp (mem_filter.mp hg).2.1).2
                exact mem_biUnion.mpr ⟨w₁, mem_univ _, mem_filter.mpr ⟨hp, hy⟩⟩
              have hfib3 : ∀ w₁ : Vsub, #(E3.filter fun p => p.1 = v₀ + w₁.1) * M ≤ #Ω := by
                intro w₁
                by_cases hem : (E3.filter fun p => p.1 = v₀ + w₁.1).Nonempty
                · obtain ⟨⟨y₀, e₀⟩, hye⟩ := hem
                  obtain ⟨hE3m, hy0⟩ := mem_filter.mp hye
                  obtain ⟨hgood, hyne1, hyne2⟩ := mem_filter.mp hE3m
                  obtain ⟨hy1m, hρym⟩ := (mem_filter.mp hgood).2
                  obtain ⟨w₁', hw₁', hw₁'eq⟩ := (mem_filter.mp hy1m).2
                  obtain ⟨w₂, hw₂, hw₂eq⟩ := (mem_filter.mp hρym).2
                  have hw1eq : w₁' = w₁ := Subtype.ext (add_left_cancel (hw₁'eq.symm.trans hy0))
                  rw [hw1eq] at hw₁'
                  have hw₁_ne0 : w₁ ≠ 0 := by
                    intro h0; apply hyne1; rw [hy0, h0, ZeroMemClass.coe_zero, add_zero]
                  have hw₂_ne0 : w₂ ≠ 0 := by
                    intro h0
                    apply hyne2
                    rw [h0, ZeroMemClass.coe_zero, add_zero] at hw₂eq
                    have := congrArg (ρ⁻¹ * ·) hw₂eq
                    rw [← mul_assoc, inv_mul_cancel₀ hρ0, one_mul] at this
                    exact this
                  have hw12_ne : w₁ ≠ w₂ := by
                    intro heq
                    have hyne0 : y₀ ≠ 0 := hXset_ne0 e₀.1 y₀ hy1m
                    have h1 : y₀ = ρ * y₀ := hy0.trans ((congrArg (v₀ + Subtype.val ·) heq).trans hw₂eq.symm)
                    have h2' : (1 - ρ) * y₀ = 0 := by linear_combination h1
                    exact hρ1 (sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right hyne0)).symm
                  have hβ12 : βV w₁ w₂ = 0 := by
                    have hiso := (mem_filter.mp e₀.2).2.2
                    obtain ⟨c₁, hc₁⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw₁'
                    obtain ⟨c₂, hc₂⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw₂
                    rw [← hc₁, ← hc₂, map_sum]
                    refine Finset.sum_eq_zero fun j _ => ?_
                    rw [map_smul, map_sum, LinearMap.coe_sum, Finset.sum_apply]
                    rw [Finset.sum_eq_zero fun i _ => by
                      rw [map_smul, LinearMap.smul_apply, hiso i j, smul_zero], smul_zero]
                  have hle : #(E3.filter fun p => p.1 = v₀ + w₁.1) ≤
                      #{e ∈ Ω | w₁ ∈ Submodule.span (ZMod 2) (Set.range e) ∧
                        w₂ ∈ Submodule.span (ZMod 2) (Set.range e)} := by
                    refine Finset.card_le_card_of_injOn (fun p => p.2.1) ?_ ?_
                    · intro ⟨y, e⟩ hp
                      obtain ⟨hE3p, hyp⟩ := mem_filter.mp hp
                      obtain ⟨hgp, _, _⟩ := mem_filter.mp hE3p
                      obtain ⟨h1p, h2p⟩ := (mem_filter.mp hgp).2
                      obtain ⟨u₁, hu₁, hu₁eq⟩ := (mem_filter.mp h1p).2
                      obtain ⟨u₂, hu₂, hu₂eq⟩ := (mem_filter.mp h2p).2
                      have eu1 : u₁ = w₁ := Subtype.ext (add_left_cancel (hu₁eq.symm.trans hyp))
                      have eu2 : u₂ = w₂ := Subtype.ext (add_left_cancel
                        (hu₂eq.symm.trans ((congrArg (ρ * ·) (hyp.trans hy0.symm)).trans hw₂eq)))
                      rw [eu1] at hu₁; rw [eu2] at hu₂
                      exact mem_filter.mpr ⟨e.2, hu₁, hu₂⟩
                    · intro ⟨y₁, e₁⟩ h₁ ⟨y₂, e₂⟩ h₂ heq
                      exact Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
                        (Subtype.ext heq)
                  calc #(E3.filter fun p => p.1 = v₀ + w₁.1) * M
                      ≤ #{e ∈ Ω | w₁ ∈ Submodule.span (ZMod 2) (Set.range e) ∧
                          w₂ ∈ Submodule.span (ZMod 2) (Set.range e)} * M :=
                        Nat.mul_le_mul_right _ hle
                    _ = #Ω := hΩ_two w₁ w₂ hw₁_ne0 hw₂_ne0 hw12_ne hβ12
                · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty, zero_mul]
                  exact Nat.zero_le _
              calc #E3 * M
                  ≤ #((Finset.univ : Finset Vsub).biUnion fun w₁ =>
                      E3.filter fun p => p.1 = v₀ + w₁.1) * M :=
                    Nat.mul_le_mul_right _ (Finset.card_le_card hpart3)
                _ ≤ (∑ w₁ : Vsub, #(E3.filter fun p => p.1 = v₀ + w₁.1)) * M :=
                    Nat.mul_le_mul_right _ Finset.card_biUnion_le
                _ = ∑ w₁ : Vsub, #(E3.filter fun p => p.1 = v₀ + w₁.1) * M := Finset.sum_mul _ _ _
                _ ≤ ∑ _w₁ : Vsub, #Ω := Finset.sum_le_sum fun w₁ _ => hfib3 w₁
                _ = 2 ^ (2 * d) * #Ω := by
                    rw [Finset.sum_const, Finset.card_univ, hV_card, smul_eq_mul]
            have hE_sum : #goodXE ≤ #E1 + #E2 + #E3 :=
              (Finset.card_le_card hcovE).trans
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
            have h2d_eq : 2 ^ d = 2 * 2 ^ (d - 1) := by
              rw [← pow_succ', show d - 1 + 1 = d by omega]
            have h22d_eq : 2 ^ (2 * d) = 4 * (2 ^ (d - 1)) ^ 2 := by
              rw [two_mul, pow_add, h2d_eq]; ring
            have hcoef : 2 * (2 ^ (d - 1) + 1) + 2 ^ (2 * d) ≤ 2 * M := by
              dsimp [M]; rw [h2d_eq, h22d_eq]
              have hrhs : 2 * ((2 * 2 ^ (d - 1) + 1) * (2 ^ (d - 1) + 1)) =
                  2 * (2 ^ (d - 1) + 1) + 4 * (2 ^ (d - 1)) ^ 2 + 4 * 2 ^ (d - 1) := by ring
              rw [hrhs]
              exact Nat.le_add_right _ _
            have htotM : #goodXE * M ≤ 2 * #Ω * M := by
              calc #goodXE * M ≤ (#E1 + #E2 + #E3) * M := Nat.mul_le_mul_right _ hE_sum
                _ = #E1 * (2 ^ d + 1) * (2 ^ (d - 1) + 1) +
                    #E2 * (2 ^ d + 1) * (2 ^ (d - 1) + 1) + #E3 * M := by dsimp [M]; ring
                _ ≤ #Ω * (2 ^ (d - 1) + 1) + #Ω * (2 ^ (d - 1) + 1) + 2 ^ (2 * d) * #Ω :=
                    Nat.add_le_add
                      (Nat.add_le_add (Nat.mul_le_mul_right _ hE1) (Nat.mul_le_mul_right _ hE2))
                      hE3
                _ = (2 * (2 ^ (d - 1) + 1) + 2 ^ (2 * d)) * #Ω := by ring
                _ ≤ (2 * M) * #Ω := Nat.mul_le_mul_right _ hcoef
                _ = 2 * #Ω * M := by ring
            exact Nat.le_of_mul_le_mul_right htotM hMpos
          have h2k : 2 * 2 ^ (k - 1) = q := by
            rw [hcardF, ← pow_succ', show k - 1 + 1 = k by omega]
          calc #{idx : G2 × Ωsub | v ∈ Aset idx ∧ w ∈ Aset idx}
              ≤ #(((Finset.univ : Finset F) ×ˢ Fneq0 ×ˢ H) ×ˢ goodXE) := hinj_map
            _ = q * (q - 1) * 2 ^ (k - 1) * #goodXE := by
                simp only [Finset.card_product, Finset.card_univ, hFneq0_card, hH_card]; ring
            _ ≤ q * (q - 1) * 2 ^ (k - 1) * (2 * #Ω) := Nat.mul_le_mul_left _ hgoodXE_le
            _ = q * (2 * 2 ^ (k - 1)) * (q - 1) * #Ω := by ring
            _ = B := by rw [h2k]
        · -- Case 1: u v != u w => c uniquely determined by (e, s, u1', x1', x2')
          let Δu : F := u v + u w
          have hΔu : Δu ≠ 0 := by
            intro h0
            apply huv
            have h1 := hadd_self (u w)
            dsimp only [Δu] at h0
            linear_combination h0 - h1
          let target : Finset (Σ e : Ωsub, F × F × F × F) :=
            (Finset.univ : Finset Ωsub).sigma fun e => Fneq0 ×ˢ H ×ˢ Xset e.1 ×ˢ Xset e.1
          have hinj_map : #{idx : G2 × Ωsub | v ∈ Aset idx ∧ w ∈ Aset idx} ≤ #target := by
            refine Finset.card_le_card_of_injOn
              (fun idx : G2 × Ωsub =>
                ⟨idx.2, (idx.1.1 1 0 * u v + idx.1.1 1 1,
                  (gAct idx.1 (x v) (u v)).2,
                  (gAct idx.1 (x v) (u v)).1,
                  (gAct idx.1 (x w) (u w)).1)⟩) ?_ ?_
            · intro ⟨A, e⟩ hmem
              obtain ⟨hvA, hwA⟩ := (mem_filter.mp hmem).2
              obtain ⟨_, hd₁, hx₁, hu₁⟩ := mem_filter.mp hvA
              obtain ⟨_, _, hx₂, _⟩ := mem_filter.mp hwA
              simp only [Finset.mem_coe, target, mem_sigma, mem_univ, true_and, and_true,
                mem_product, Fneq0, mem_erase]
              exact ⟨hd₁, hu₁, hx₁, hx₂⟩
            · intro ⟨A₁, e₁⟩ h₁ ⟨A₂, e₂⟩ h₂ heq
              obtain ⟨hvA₁, hwA₁⟩ := (mem_filter.mp h₁).2
              obtain ⟨hvA₂, hwA₂⟩ := (mem_filter.mp h₂).2
              obtain ⟨_, hd₁v, hx₁v, _⟩ := mem_filter.mp hvA₁
              obtain ⟨_, hd₁w, hx₁w, _⟩ := mem_filter.mp hwA₁
              obtain ⟨_, hd₂v, _, _⟩ := mem_filter.mp hvA₂
              obtain ⟨_, hd₂w, _, _⟩ := mem_filter.mp hwA₂
              have he : e₁ = e₂ := congrArg Sigma.fst heq
              have hval : (A₁.1 1 0 * u v + A₁.1 1 1, (gAct A₁ (x v) (u v)).2,
                    (gAct A₁ (x v) (u v)).1, (gAct A₁ (x w) (u w)).1) =
                  (A₂.1 1 0 * u v + A₂.1 1 1, (gAct A₂ (x v) (u v)).2,
                    (gAct A₂ (x v) (u v)).1, (gAct A₂ (x w) (u w)).1) := by
                have := congrArg Sigma.snd heq
                simpa using this
              have hs : A₁.1 1 0 * u v + A₁.1 1 1 = A₂.1 1 0 * u v + A₂.1 1 1 :=
                congrArg Prod.fst hval
              have hu' : (gAct A₁ (x v) (u v)).2 = (gAct A₂ (x v) (u v)).2 :=
                congrArg (fun t => t.2.1) hval
              have hx1' : (gAct A₁ (x v) (u v)).1 = (gAct A₂ (x v) (u v)).1 :=
                congrArg (fun t => t.2.2.1) hval
              have hx2' : (gAct A₁ (x w) (u w)).1 = (gAct A₂ (x w) (u w)).1 :=
                congrArg (fun t => t.2.2.2) hval
              -- Recover c uniquely from s, x1', x2'
              have hc_formula : ∀ (A : G2),
                  A.1 1 0 * u v + A.1 1 1 ≠ 0 → A.1 1 0 * u w + A.1 1 1 ≠ 0 →
                  (gAct A (x w) (u w)).1 ≠ 0 →
                  A.1 1 0 * Δu = (A.1 1 0 * u v + A.1 1 1) +
                    ((A.1 1 0 * u v + A.1 1 1) * (gAct A (x v) (u v)).1 / x v) * x w /
                      (gAct A (x w) (u w)).1 := by
                intro A hdv hdw hxw'
                have hdiff : (A.1 1 0 * u v + A.1 1 1) + (A.1 1 0 * u w + A.1 1 1) = A.1 1 0 * Δu := by
                  have := hadd_self (A.1 1 1)
                  dsimp only [Δu]; linear_combination this
                have hsqrt : sqrt2 A.1.det =
                    (A.1 1 0 * u v + A.1 1 1) * (gAct A (x v) (u v)).1 / x v := by
                  simp only [gAct]; field_simp [hdv, hxv]
                have hdw_eq : A.1 1 0 * u w + A.1 1 1 =
                    sqrt2 A.1.det * x w / (gAct A (x w) (u w)).1 := by
                  have hsqrt2_ne0 : sqrt2 A.1.det ≠ 0 := fun h0 =>
                    A.2 (by rw [← hsqrt2_sq A.1.det, h0, zero_mul])
                  simp only [gAct] at hxw' ⊢; field_simp [hdw, hxw', hsqrt2_ne0]
                rw [← hdiff, hdw_eq, hsqrt]
              have hx2ne : (gAct A₁ (x w) (u w)).1 ≠ 0 := hXset_ne0 e₁.1 _ hx₁w
              have hc1 := hc_formula A₁ hd₁v hd₁w hx2ne
              have hc2 := hc_formula A₂ hd₂v hd₂w (hx2' ▸ hx2ne)
              rw [← hs, ← hx1', ← hx2'] at hc2
              have hc : A₁.1 1 0 = A₂.1 1 0 := mul_right_cancel₀ hΔu (hc1.trans hc2.symm)
              have hx1ne : (gAct A₁ (x v) (u v)).1 ≠ 0 := hXset_ne0 e₁.1 _ hx₁v
              have hM₁ := hmkMat_eq (x v) (u v) (gAct A₁ (x v) (u v)).1 (gAct A₁ (x v) (u v)).2
                hxv hx1ne A₁ hd₁v rfl
              have hM₂ := hmkMat_eq (x v) (u v) (gAct A₁ (x v) (u v)).1 (gAct A₁ (x v) (u v)).2
                hxv hx1ne A₂ hd₂v (Prod.ext hx1'.symm hu'.symm)
              rw [← hs, ← hc] at hM₂
              exact Prod.ext (Subtype.ext (hM₁.trans hM₂.symm)) he
          have ht_card : #target = #Ω * (q - 1) * 2 ^ (k - 1) * 2 ^ (2 * d) := by
            simp only [target, Finset.card_sigma, Finset.card_product, hFneq0_card, hH_card]
            have hterm : ∀ e : Ωsub, (q - 1) * (2 ^ (k - 1) * (#(Xset e.1) * #(Xset e.1))) =
                (q - 1) * 2 ^ (k - 1) * 2 ^ (2 * d) := fun e => by
              rw [hXset_card e.1 e.2, two_mul, pow_add]; ring
            rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_const, Finset.card_univ,
              Fintype.card_coe, smul_eq_mul]
            ring
          have h2k_le : 2 ^ (k - 1) ≤ q := by
            rw [hcardF]; exact Nat.pow_le_pow_right (by decide) (by omega)
          calc #{idx : G2 × Ωsub | v ∈ Aset idx ∧ w ∈ Aset idx}
              ≤ #target := hinj_map
            _ = #Ω * (q - 1) * (2 ^ (k - 1) * 2 ^ (2 * d)) := by rw [ht_card]; ring
            _ ≤ #Ω * (q - 1) * (q * q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul h2k_le (h2d_le.trans h2k_le))
            _ = B := by dsimp [B]; ring
      · have h0 : #{idx : G2 × Ωsub | v ∈ Aset idx ∧ w ∈ Aset idx} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro idx _ h; exact hwS (mem_filter.mp h.2).1
        omega
    · have h0 : #{idx : G2 × Ωsub | v ∈ Aset idx ∧ w ∈ Aset idx} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro idx _ h; exact hvS (mem_filter.mp h.1).1
      omega
  -- Check the two arithmetic inequalities
  have hcard_idx : Fintype.card (G2 × Ωsub) = q * (q - 1) * (q - 1) * (q + 1) * #Ω := by
    rw [Fintype.card_prod, card_GL2 F, Fintype.card_coe]
  have h2k : 2 * 2 ^ (k - 1) = q := by
    rw [hcardF, ← pow_succ', show k - 1 + 1 = k by omega]
  have hq_le_2r2d : q ≤ 2 * r * 2 ^ d := by
    have hsq : q ^ 2 ≤ (2 * r * 2 ^ d) ^ 2 := by
      have h1 : q ≤ 4 * 2 ^ (2 * d) := by rw [hcardF]; exact hq_le_4
      have h2' : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [two_mul, pow_add, sq]
      calc q ^ 2 = q * q := sq q
        _ ≤ r ^ 2 * (4 * 2 ^ (2 * d)) := Nat.mul_le_mul hq h1
        _ = (2 * r * 2 ^ d) ^ 2 := by rw [← h2']; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.zero_le _) hsq
  have hq1_mul : (q - 1) * (q + 1) ≤ q * q := by
    have hsq : (q - 1) * (q + 1) = q ^ 2 - 1 := by
      simpa [mul_comm] using (Nat.sq_sub_sq q 1).symm
    rw [hsq, sq]
    exact Nat.sub_le _ _
  have ht : Fintype.card (G2 × Ωsub) ≤ 48 * r * D := by
    rw [hcard_idx]
    dsimp [D]
    have hcore : (q - 1) * (q + 1) ≤ 48 * r * 2 ^ d * 2 ^ (k - 1) := by
      calc (q - 1) * (q + 1) ≤ q * q := hq1_mul
        _ ≤ (2 * r * 2 ^ d) * q := Nat.mul_le_mul_right q hq_le_2r2d
        _ = (2 * r * 2 ^ d) * (2 * 2 ^ (k - 1)) := by rw [h2k]
        _ = 4 * (r * 2 ^ d * 2 ^ (k - 1)) := by ring
        _ ≤ 48 * (r * 2 ^ d * 2 ^ (k - 1)) := Nat.mul_le_mul_right _ (by decide)
        _ = 48 * r * 2 ^ d * 2 ^ (k - 1) := by ring
    calc q * (q - 1) * (q - 1) * (q + 1) * #Ω
        = q * (q - 1) * #Ω * ((q - 1) * (q + 1)) := by ring
      _ ≤ q * (q - 1) * #Ω * (48 * r * 2 ^ d * 2 ^ (k - 1)) := Nat.mul_le_mul_left _ hcore
      _ = 48 * r * (q * (q - 1) * 2 ^ d * 2 ^ (k - 1) * #Ω) := by ring
  have hB : B * Fintype.card (G2 × Ωsub) ≤ 144 * D ^ 2 := by
    rw [hcard_idx]
    dsimp [B, D]
    have hq3 : q * (q - 1) * (q + 1) ≤ 144 * (2 ^ d) ^ 2 * (2 ^ (k - 1)) ^ 2 := by
      have h1 : q ≤ 4 * (2 ^ d) ^ 2 := by
        rw [sq, ← pow_add, ← two_mul, hcardF]; exact hq_le_4
      have h2' : q ^ 2 = 4 * (2 ^ (k - 1)) ^ 2 := by
        calc q ^ 2 = (2 * 2 ^ (k - 1)) ^ 2 := by rw [h2k]
          _ = 4 * (2 ^ (k - 1)) ^ 2 := by ring
      calc q * (q - 1) * (q + 1) = q * ((q - 1) * (q + 1)) := by ring
        _ ≤ q * (q * q) := Nat.mul_le_mul_left q hq1_mul
        _ = q * q ^ 2 := by ring
        _ ≤ (4 * (2 ^ d) ^ 2) * (4 * (2 ^ (k - 1)) ^ 2) := by rw [← h2']; exact Nat.mul_le_mul_right _ h1
        _ = 16 * ((2 ^ d) ^ 2 * (2 ^ (k - 1)) ^ 2) := by ring
        _ ≤ 144 * ((2 ^ d) ^ 2 * (2 ^ (k - 1)) ^ 2) := Nat.mul_le_mul_right _ (by decide)
        _ = 144 * (2 ^ d) ^ 2 * (2 ^ (k - 1)) ^ 2 := by ring
    calc q * q * (q - 1) * #Ω * (q * (q - 1) * (q - 1) * (q + 1) * #Ω)
        = q ^ 2 * (q - 1) ^ 2 * (#Ω) ^ 2 * (q * (q - 1) * (q + 1)) := by ring
      _ ≤ q ^ 2 * (q - 1) ^ 2 * (#Ω) ^ 2 * (144 * (2 ^ d) ^ 2 * (2 ^ (k - 1)) ^ 2) :=
          Nat.mul_le_mul_left _ hq3
      _ = 144 * (q * (q - 1) * 2 ^ d * 2 ^ (k - 1) * #Ω) ^ 2 := by ring
  exact ofFintype D B Aset hDpos ht hB hsum (fun _ => Finset.filter_subset _ _) hind hov

end CharTwo

end OMA.Erdos159Sampling

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4_H1_R1_H2_R1.H2 := by
  intro N S F _ _ x u r hq hoff hinj
  by_cases hsmall : Fintype.card F ≤ 576
  · exact OMA.Erdos159Sampling.branchSmall hq hsmall hoff hinj
  · by_cases h2 : (2 : F) ≠ 0
    · exact OMA.Erdos159Sampling.branchOddLarge hq (by omega) h2 hoff hinj
    · push Not at h2
      exact OMA.Erdos159Sampling.branchCharTwoLarge hq (by omega) h2 hoff hinj
