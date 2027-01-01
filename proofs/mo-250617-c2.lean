import OMAStatements.S_mo_250617_c2

open OMA.S_mo_250617_c2

namespace OMA.P_mo_250617_c2

open Equiv Equiv.Perm BigOperators Finset Polynomial

private lemma coeff_X_pow_mul_C_eq (d m : ℕ) (a : ℤ) :
    (Polynomial.X ^ m * Polynomial.C a).coeff d = if m = d then a else 0 := by
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
  by_cases h1 : m ≤ d
  · by_cases h2 : d - m = 0
    · have hmd : m = d := by omega
      simp [h1, h2, hmd]
    · have hmd : m ≠ d := by omega
      simp [h1, h2, hmd]
  · have hmd : m ≠ d := by omega
    simp [h1, hmd]

private lemma two_mul_card_le_sum (m : Multiset ℕ) (h : ∀ x ∈ m, 2 ≤ x) :
    2 * Multiset.card m ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      have ha : 2 ≤ a := h a (Multiset.mem_cons_self a t)
      have ht : 2 * t.card ≤ t.sum := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.card_cons, Multiset.sum_cons]; omega

private lemma neg_one_pow_sub {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  have heq : (-1 : ℤ) ^ a = (-1 : ℤ) ^ (a - b) * (-1 : ℤ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [heq, mul_assoc, ← mul_pow]; norm_num

private lemma sum_sub_one_add_card (m : Multiset ℕ) (h : ∀ x ∈ m, 1 ≤ x) :
    (m.map (fun x => x - 1)).sum + m.card = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      have ha : 1 ≤ a := h a (Multiset.mem_cons_self a t)
      have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega

private lemma card_le_sum_sub_one (m : Multiset ℕ) (h : ∀ x ∈ m, 2 ≤ x) :
    m.card ≤ (m.map (fun x => x - 1)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
      have ha : 2 ≤ a := h a (Multiset.mem_cons_self a t)
      have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega

/-! ### Section 0: Core properties of `cyc`, `SameCycle`, and `IsFullCycle` -/

private lemma card_support_add_card_fixed {k : ℕ} (π : Perm (Fin k)) :
    π.support.card + (Finset.univ.filter fun x => π x = x).card = k := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (p := fun x => π x = x)
  have hsupp : Finset.univ.filter (fun x => ¬ π x = x) = π.support := by
    ext x; simp [Perm.mem_support]
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma cyc_eq_add_sub_support {k : ℕ} (π : Perm (Fin k)) :
    cyc π = Multiset.card π.cycleType + (k - π.support.card) := by
  unfold cyc
  have := card_support_add_card_fixed π
  omega

private lemma cyc_le_and_eq_iff {k : ℕ} (π : Perm (Fin k)) :
    cyc π ≤ k ∧ (cyc π = k ↔ π = 1) := by
  have h2card : 2 * Multiset.card π.cycleType ≤ π.cycleType.sum :=
    two_mul_card_le_sum π.cycleType (fun m hm => Perm.two_le_of_mem_cycleType hm)
  rw [Perm.sum_cycleType] at h2card
  have hsf := card_support_add_card_fixed π
  have hcyc := cyc_eq_add_sub_support π
  constructor
  · omega
  · constructor
    · intro heq
      have hc0 : Multiset.card π.cycleType = 0 := by omega
      exact Perm.card_cycleType_eq_zero.mp hc0
    · rintro rfl
      simp [cyc]

private lemma cyc_conj {k : ℕ} (τ π : Perm (Fin k)) : cyc (τ * π * τ⁻¹) = cyc π := by
  unfold cyc
  rw [Perm.cycleType_conj]
  congr 1
  refine Finset.card_bij (fun x _ => τ⁻¹ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have := congrArg (⇑τ⁻¹) hx
    simpa [Perm.mul_apply] using this
  · intro x₁ _ x₂ _ h
    exact τ⁻¹.injective h
  · intro y hy
    refine ⟨τ y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simp [Perm.mul_apply, hy]

private lemma cyc_inv {k : ℕ} (π : Perm (Fin k)) : cyc π⁻¹ = cyc π := by
  unfold cyc
  rw [Perm.cycleType_inv]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => by simpa using congrArg (⇑π) h.symm, fun h => by simpa using congrArg (⇑π⁻¹) h.symm⟩

private lemma cyc_mul_comm {k : ℕ} (σ τ : Perm (Fin k)) : cyc (σ * τ) = cyc (τ * σ) := by
  have h : τ * (σ * τ) * τ⁻¹ = τ * σ := by group
  rw [← h, cyc_conj]

private lemma sign_eq_neg_one_pow_sub_cyc {k : ℕ} (π : Perm (Fin k)) :
    (Perm.sign π : ℤ) = (-1 : ℤ) ^ (k - cyc π) := by
  have hsign := Perm.sign_of_cycleType π
  have hcast : ((Perm.sign π : ℤˣ) : ℤ) = (-1 : ℤ) ^ (π.cycleType.sum + Multiset.card π.cycleType) := by
    have := congrArg (fun u : ℤˣ => (u : ℤ)) hsign
    simpa [Units.val_pow_eq_pow_val] using this
  rw [hcast]
  have hsum : π.cycleType.sum = π.support.card := Perm.sum_cycleType π
  have hle : π.support.card ≤ k := by have := card_support_add_card_fixed π; omega
  have hcyc := cyc_eq_add_sub_support π
  have hcle : cyc π ≤ k := (cyc_le_and_eq_iff π).1
  have h2card : 2 * Multiset.card π.cycleType ≤ π.support.card := by
    rw [← hsum]
    exact two_mul_card_le_sum π.cycleType (fun m hm => Perm.two_le_of_mem_cycleType hm)
  rw [hsum]
  have hdiff : π.support.card + Multiset.card π.cycleType =
      (k - cyc π) + 2 * Multiset.card π.cycleType := by omega
  rw [hdiff, pow_add, pow_mul]
  norm_num

private lemma cyc_finRotate {k : ℕ} (hk : 1 ≤ k) : cyc (finRotate k) = 1 := by
  by_cases h1 : k = 1
  · subst h1
    have hfr : finRotate 1 = 1 := Subsingleton.elim _ _
    simp [hfr, cyc]
  · have h2 : 2 ≤ k := by omega
    unfold cyc
    rw [cycleType_finRotate_of_le h2, Multiset.card_singleton]
    have hfix : (Finset.univ.filter fun x : Fin k => finRotate k x = x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hx
      have hm : x ∈ (finRotate k).support := by
        rw [support_finRotate_of_le h2]; exact Finset.mem_univ x
      exact (Perm.mem_support.mp hm) hx
    rw [hfix, Finset.card_empty]

private lemma cyc_of_isFullCycle {k : ℕ} (hk : 1 ≤ k) {ξ : Perm (Fin k)} (hξ : IsFullCycle ξ) :
    cyc ξ = 1 := by
  obtain ⟨τ, rfl⟩ := hξ
  rw [cyc_conj, cyc_finRotate hk]

private lemma cyc_finRotate_sq {k : ℕ} (hk : 1 ≤ k) :
    cyc (finRotate k * finRotate k) = if Even k then 2 else 1 := by
  have hfr_val : ∀ (i : Fin k), (finRotate k i).val = (i.val + 1) % k := by
    intro i
    cases k with
    | zero => omega
    | succ m =>
        simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hsq_val : ∀ (i : Fin k), ((finRotate k * finRotate k) i).val = (i.val + 2) % k := by
    intro i
    rw [Perm.mul_apply, hfr_val, hfr_val, Nat.mod_add_mod]
  by_cases h1 : k = 1
  · subst h1
    have hfr : finRotate 1 = 1 := Subsingleton.elim _ _
    simp [hfr, cyc]
  · by_cases h2 : k = 2
    · subst h2
      have hfr : finRotate 2 * finRotate 2 = 1 := by decide
      simp [hfr, cyc]
    · have hk3 : 3 ≤ k := by omega
      have hsq_pow : ∀ (t : ℕ) (i : Fin k),
          (((finRotate k * finRotate k) ^ t) i).val = (i.val + 2 * t) % k := by
        intro t
        induction t with
        | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
        | succ t ih =>
            intro i
            rw [pow_succ', Perm.mul_apply, hsq_val, ih, Nat.mod_add_mod,
              show i.val + 2 * t + 2 = i.val + 2 * (t + 1) by ring]
      by_cases hev : Even k
      · rw [if_pos hev]
        obtain ⟨m, hm⟩ := hev
        have hm2 : 2 ≤ m := by omega
        let c0 : Perm (Fin k) :=
          (finRotate k * finRotate k).cycleOf ⟨0, by omega⟩
        -- Count cycles directly via SameCycle quotient = 2 (even/odd parity classes)
        have hsc_iff : ∀ i j : Fin k,
            Perm.SameCycle (finRotate k * finRotate k) i j ↔ i.val % 2 = j.val % 2 := by
          intro i j
          constructor
          · rintro ⟨z, hz⟩
            have hstep : ∀ x : Fin k, ((finRotate k * finRotate k) x).val % 2 = x.val % 2 := by
              intro x; rw [hsq_val]
              have hk2 : 2 ∣ k := ⟨m, by omega⟩
              rw [Nat.mod_mod_of_dvd _ hk2]; omega
            have hnat : ∀ t : ℕ, (((finRotate k * finRotate k) ^ t) i).val % 2 = i.val % 2 := by
              intro t; induction t with
              | zero => simp
              | succ t ih => rw [pow_succ', Perm.mul_apply, hstep, ih]
            have hz' : (((finRotate k * finRotate k) ^ z) i).val % 2 = i.val % 2 := by
              cases z with
              | ofNat t => simpa using hnat t
              | negSucc t =>
                  rw [zpow_negSucc]
                  have hi_eq : ((finRotate k * finRotate k) ^ (t + 1)) j = i := by
                    have := congrArg (⇑((finRotate k * finRotate k) ^ (t + 1))) hz
                    simpa [zpow_negSucc] using this.symm
                  have hnat_j : (((finRotate k * finRotate k) ^ (t + 1)) j).val % 2 = j.val % 2 := by
                    clear hi_eq hz
                    induction (t + 1) with
                    | zero => simp
                    | succ s ihs => rw [pow_succ', Perm.mul_apply, hstep, ihs]
                  rw [hi_eq] at hnat_j
                  have hj_eq : ((finRotate k * finRotate k) ^ (t + 1))⁻¹ i = j := by
                    simpa [zpow_negSucc] using hz
                  rw [hj_eq]
                  exact hnat_j.symm
            rw [hz] at hz'
            exact hz'.symm
          · intro hpar
            by_cases hle : i.val ≤ j.val
            · refine ⟨((j.val - i.val) / 2 : ℕ), ?_⟩
              apply Fin.ext
              rw [zpow_natCast, hsq_pow]
              have : i.val + 2 * ((j.val - i.val) / 2) = j.val := by omega
              rw [this, Nat.mod_eq_of_lt j.isLt]
            · refine ⟨((j.val + k - i.val) / 2 : ℕ), ?_⟩
              apply Fin.ext
              rw [zpow_natCast, hsq_pow]
              have : i.val + 2 * ((j.val + k - i.val) / 2) = j.val + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        -- Direct cycleType = {m, m} via fixed-point-free + 2 orbits of size m
        let σ := finRotate k * finRotate k
        have hno_fix : ∀ i : Fin k, σ i ≠ i := by
          intro i hi
          have hv := congrArg Fin.val hi
          rw [hsq_val] at hv
          have hlt := i.isLt
          by_cases h1 : i.val + 2 < k
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hfix_empty : (Finset.univ.filter fun x : Fin k => σ x = x) = ∅ := by
          ext x; simp [hno_fix x]
        have hsupp_univ : σ.support = Finset.univ := by
          ext x; simp [Perm.mem_support, hno_fix x]
        have hcycf_card : σ.cycleFactorsFinset.card = 2 := by
          have hmem : ∀ x : Fin k, x ∈ σ.support := fun x => by simp [hsupp_univ]
          let e0 : Fin k := ⟨0, by omega⟩
          let e1 : Fin k := ⟨1, by omega⟩
          have h01 : σ.cycleOf e0 ≠ σ.cycleOf e1 := by
            intro heq
            have h1_mem : e1 ∈ (σ.cycleOf e0).support := by
              rw [heq]; exact Perm.mem_support_cycleOf_iff.mpr ⟨Perm.SameCycle.refl _ _, Perm.mem_support.mpr (hno_fix e1)⟩
            have hsc := (Perm.mem_support_cycleOf_iff.mp h1_mem).1
            have hp := (hsc_iff e0 e1).mp hsc
            simp [e0, e1] at hp
          have hset : σ.cycleFactorsFinset = {σ.cycleOf e0, σ.cycleOf e1} := by
            ext c; constructor
            · intro hc
              have hcyc_c : c.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp hc).1
              obtain ⟨x, hx⟩ := hcyc_c.nonempty_support
              have hceq : c = σ.cycleOf x :=
                (Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc x).mpr hx
              rw [hceq]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hxp : x.val % 2 = 0
              · left
                exact (Perm.sameCycle_iff_cycleOf_eq_of_mem_support (hmem x) (hmem e0)).mp
                  ((hsc_iff x e0).mpr (by simpa [e0] using hxp))
              · right
                exact (Perm.sameCycle_iff_cycleOf_eq_of_mem_support (hmem x) (hmem e1)).mp
                  ((hsc_iff x e1).mpr (by simp [e1]; omega))
            · intro hc
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with rfl | rfl
              · exact Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (hmem e0)
              · exact Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (hmem e1)
          rw [hset, Finset.card_pair h01]
        have hct_card : Multiset.card σ.cycleType = 2 := by
          rw [Perm.cycleType_def, Multiset.card_map, Finset.card_val, hcycf_card]
        unfold cyc; change Multiset.card σ.cycleType + (Finset.univ.filter fun x => σ x = x).card = 2; rw [hct_card, hfix_empty, Finset.card_empty]
      · rw [if_neg hev]
        let σ := finRotate k * finRotate k
        have hodd : k % 2 = 1 := by
          rw [Nat.even_iff] at hev; omega
        have hno_fix : ∀ i : Fin k, σ i ≠ i := by
          intro i hi
          have hv := congrArg Fin.val hi
          rw [hsq_val] at hv
          have hlt := i.isLt
          by_cases h1 : i.val + 2 < k
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hfix_empty : (Finset.univ.filter fun x : Fin k => σ x = x) = ∅ := by
          ext x; simp [hno_fix x]
        have hsc_all : ∀ i j : Fin k, Perm.SameCycle σ i j := by
          intro i j
          have h0 : ∀ x : Fin k, Perm.SameCycle σ ⟨0, by omega⟩ x := by
            intro x
            by_cases hxe : x.val % 2 = 0
            · refine ⟨(x.val / 2 : ℕ), ?_⟩
              apply Fin.ext; rw [zpow_natCast, hsq_pow]
              have : 0 + 2 * (x.val / 2) = x.val := by omega
              rw [this, Nat.mod_eq_of_lt x.isLt]
            · refine ⟨((x.val + k) / 2 : ℕ), ?_⟩
              apply Fin.ext; rw [zpow_natCast, hsq_pow]
              have : 0 + 2 * ((x.val + k) / 2) = x.val + k := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
          exact (h0 i).symm.trans (h0 j)
        have hcyc_s : σ.IsCycle := by
          refine ⟨⟨0, by omega⟩, hno_fix _, fun y _ => hsc_all _ y⟩
        have hct_card : Multiset.card σ.cycleType = 1 :=
          Perm.card_cycleType_eq_one.mpr hcyc_s
        unfold cyc; change Multiset.card σ.cycleType + (Finset.univ.filter fun x => σ x = x).card = 1; rw [hct_card, hfix_empty, Finset.card_empty]

/-! ### Section 1: Orbit-quotient characterization of `cyc` and Burnside counts -/

private def sameCycleSetoid {k : ℕ} (π : Perm (Fin k)) : Setoid (Fin k) where
  r := Perm.SameCycle π
  iseqv := ⟨Perm.SameCycle.refl π, Perm.SameCycle.symm, Perm.SameCycle.trans⟩

private lemma cyc_eq_card_quotient {k : ℕ} (π : Perm (Fin k))
    [Fintype (Quotient (sameCycleSetoid π))] :
    cyc π = Fintype.card (Quotient (sameCycleSetoid π)) := by
  classical
  let f : Quot (sameCycleSetoid π).r → π.cycleFactorsFinset ⊕ {x : Fin k // π x = x} :=
    Quot.lift (fun x =>
      if h : π x = x then Sum.inr ⟨x, h⟩
      else Sum.inl ⟨π.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr h)⟩)
      (by
        intro x y hxy
        by_cases hx : π x = x
        · have hy : π y = y := by
            have := hxy.mem_support_iff
            by_contra hny
            exact (Perm.mem_support.mp (this.mpr (Perm.mem_support.mpr hny))) hx
          have hxeq : x = y := by
            obtain ⟨z, hz⟩ := hxy
            have hpow : ∀ z : ℤ, (π ^ z) x = x := by
              intro z
              have hn : ∀ t : ℕ, (π ^ t) x = x := fun t => by
                induction t with | zero => simp | succ t ih => rw [pow_succ', Perm.mul_apply, ih, hx]
              cases z with
              | ofNat t => simpa using hn t
              | negSucc t =>
                  rw [zpow_negSucc]
                  have := hn (t + 1)
                  exact (π ^ (t + 1)).injective (by simpa using this.symm)
            exact (hpow z).symm.trans hz
          subst hxeq; simp [hx]
        · have hy : π y ≠ y := by
            intro hy
            exact hx (by
              have := hxy.mem_support_iff.mp (Perm.mem_support.mpr hx)
              exact absurd hy (Perm.mem_support.mp this))
          simp only [hx, hy, dif_neg, not_false_eq_true]
          congr 1; apply Subtype.ext
          exact (Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Perm.mem_support.mpr hx) (Perm.mem_support.mpr hy)).mp hxy)
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
      apply Quotient.sound
      change f (Quot.mk _ x) = f (Quot.mk _ y) at hxy
      by_cases hx : π x = x <;> by_cases hy : π y = y
      · simp only [f, hx, hy, dif_pos, Sum.inr.injEq, Subtype.mk.injEq] at hxy
        subst hxy; exact Perm.SameCycle.refl _ _
      · simp [f, hx, hy] at hxy
      · simp [f, hx, hy] at hxy
      · simp only [f, hx, hy, dif_neg, not_false_eq_true, Sum.inl.injEq, Subtype.mk.injEq] at hxy
        have hym : y ∈ (π.cycleOf y).support :=
          Perm.mem_support_cycleOf_iff.mpr ⟨Perm.SameCycle.refl _ _, Perm.mem_support.mpr hy⟩
        rw [← hxy] at hym
        exact (Perm.mem_support_cycleOf_iff.mp hym).1
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp hc).1
        obtain ⟨x, hx⟩ := hcyc.nonempty_support
        have hceq : c = π.cycleOf x :=
          (Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff π c hc x).mpr hx
        have hnx : π x ≠ x := by
          have hxm := (Perm.mem_support_cycleOf_iff.mp (by rwa [hceq] at hx)).2
          exact Perm.mem_support.mp hxm
        refine ⟨Quot.mk _ x, ?_⟩
        simp only [f, hnx, dif_neg, not_false_eq_true, Sum.inl.injEq, Subtype.mk.injEq]
        exact hceq.symm
      · refine ⟨Quot.mk _ x, ?_⟩
        simp [f, hx]
  have hcard : Fintype.card (Quotient (sameCycleSetoid π)) =
      Fintype.card (π.cycleFactorsFinset ⊕ {x : Fin k // π x = x}) :=
    Fintype.card_of_bijective hbij
  rw [hcard, Fintype.card_sum, Fintype.card_coe, Fintype.card_subtype]
  unfold cyc
  rw [Perm.cycleType_def, Multiset.card_map, Finset.card_val]

private lemma card_inv_colorings {k n : ℕ} (σ : Perm (Fin k)) :
    Fintype.card {f : Fin k → Fin n // ∀ i, f (σ i) = f i} = n ^ cyc σ := by
  classical
  haveI : Fintype (Quotient (sameCycleSetoid σ)) := Quotient.fintype _
  let e : {f : Fin k → Fin n // ∀ i, f (σ i) = f i} ≃
      (Quotient (sameCycleSetoid σ) → Fin n) :=
    { toFun := fun ⟨f, hf⟩ => Quotient.lift f (by
        intro x y ⟨z, hz⟩
        have hnat : ∀ t : ℕ, f ((σ ^ t) x) = f x := fun t => by
          induction t with | zero => simp | succ t ih => rw [pow_succ', Perm.mul_apply, hf, ih]
        cases z with
        | ofNat t => rw [← hz, Int.ofNat_eq_natCast, zpow_natCast, hnat]
        | negSucc t =>
            have h1 : (σ ^ (t + 1)) y = x := by
              have := congrArg (⇑(σ ^ (t + 1))) hz; simpa [zpow_negSucc] using this.symm
            rw [← h1]
            clear h1 hz
            induction (t + 1) with | zero => simp | succ s ihs => rw [pow_succ', Perm.mul_apply, hf, ihs])
      invFun := fun g => ⟨fun i => g (Quot.mk _ i), fun i =>
        congrArg g (Quotient.sound (show Perm.SameCycle σ (σ i) i from Perm.SameCycle.symm ⟨1, by simp⟩))⟩
      left_inv := fun ⟨f, hf⟩ => by ext i; rfl
      right_inv := fun g => by
        funext q; refine Quotient.inductionOn q fun i => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, cyc_eq_card_quotient]

private lemma part3_burnside1 (k n : ℕ) :
    ∑ π : Perm (Fin k), n ^ cyc π =
      Fintype.card {p : Perm (Fin k) × (Fin k → Fin n) // ∀ i, p.2 (p.1 i) = p.2 i} := by
  classical
  let e : {p : Perm (Fin k) × (Fin k → Fin n) // ∀ i, p.2 (p.1 i) = p.2 i} ≃
      Σ π : Perm (Fin k), {f : Fin k → Fin n // ∀ i, f (π i) = f i} :=
    { toFun := fun ⟨⟨π, f⟩, h⟩ => ⟨π, ⟨f, h⟩⟩
      invFun := fun ⟨π, ⟨f, h⟩⟩ => ⟨⟨π, f⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun π _ => (card_inv_colorings π).symm

private lemma part3_burnside3 (k n₁ n₂ n₃ : ℕ) (ξ : Perm (Fin k)) :
    ∑ π : Perm (Fin k), n₁ ^ cyc π * n₂ ^ cyc (π * ξ) * n₃ ^ cyc (π * ξ⁻¹) =
      Fintype.card
        {q : Perm (Fin k) × (Fin k → Fin n₁) × (Fin k → Fin n₂) × (Fin k → Fin n₃) //
          (∀ i, q.2.1 (q.1 i) = q.2.1 i) ∧
          (∀ i, q.2.2.1 ((q.1 * ξ) i) = q.2.2.1 i) ∧
          (∀ i, q.2.2.2 ((q.1 * ξ⁻¹) i) = q.2.2.2 i)} := by
  classical
  let e : {q : Perm (Fin k) × (Fin k → Fin n₁) × (Fin k → Fin n₂) × (Fin k → Fin n₃) //
          (∀ i, q.2.1 (q.1 i) = q.2.1 i) ∧
          (∀ i, q.2.2.1 ((q.1 * ξ) i) = q.2.2.1 i) ∧
          (∀ i, q.2.2.2 ((q.1 * ξ⁻¹) i) = q.2.2.2 i)} ≃
      Σ π : Perm (Fin k),
        {f₁ : Fin k → Fin n₁ // ∀ i, f₁ (π i) = f₁ i} ×
        {f₂ : Fin k → Fin n₂ // ∀ i, f₂ ((π * ξ) i) = f₂ i} ×
        {f₃ : Fin k → Fin n₃ // ∀ i, f₃ ((π * ξ⁻¹) i) = f₃ i} :=
    { toFun := fun ⟨⟨π, f₁, f₂, f₃⟩, h1, h2, h3⟩ => ⟨π, ⟨f₁, h1⟩, ⟨f₂, h2⟩, ⟨f₃, h3⟩⟩
      invFun := fun ⟨π, ⟨f₁, h1⟩, ⟨f₂, h2⟩, ⟨f₃, h3⟩⟩ => ⟨⟨π, f₁, f₂, f₃⟩, h1, h2, h3⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _, _, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_inv_colorings, card_inv_colorings,
    card_inv_colorings, mul_assoc]

/-! ### Section 2: General-`k` rising-factorial, binomial, and alternating identities -/

private lemma cyc_extend_fix {k : ℕ} (σ : Perm (Fin k)) :
    cyc (Perm.decomposeFin.symm (0, σ)) = cyc σ + 1 := by
  classical
  let π : Perm (Fin (k + 1)) := Perm.decomposeFin.symm (0, σ)
  have h0 : π 0 = 0 := by simp [π]
  have hs : ∀ i : Fin k, π i.succ = (σ i).succ := by intro i; simp [π]
  have hpow : ∀ (z : ℤ) (i : Fin k), (π ^ z) i.succ = ((σ ^ z) i).succ := by
    intro z
    have hnat : ∀ (t : ℕ) (i : Fin k), (π ^ t) i.succ = ((σ ^ t) i).succ := fun t => by
      induction t with
      | zero => intro i; simp
      | succ t ih => intro i; rw [pow_succ', Perm.mul_apply, ih, hs, pow_succ', Perm.mul_apply]
    cases z with
    | ofNat t => intro i; simpa using hnat t i
    | negSucc t =>
        intro i; rw [zpow_negSucc, zpow_negSucc]
        apply (π ^ (t + 1)).injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hnat, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have h0_pow : ∀ z : ℤ, (π ^ z) 0 = 0 := fun z => by
    have hnat : ∀ t : ℕ, (π ^ t) 0 = 0 := fun t => by
      induction t with | zero => simp | succ t ih => rw [pow_succ', Perm.mul_apply, ih, h0]
    cases z with
    | ofNat t => simpa using hnat t
    | negSucc t =>
        rw [zpow_negSucc]; apply (π ^ (t + 1)).injective
        simp [hnat]
  haveI : Fintype (Quotient (sameCycleSetoid π)) := Quotient.fintype _
  haveI : Fintype (Quotient (sameCycleSetoid σ)) := Quotient.fintype _
  let e : Quotient (sameCycleSetoid π) ≃ Option (Quotient (sameCycleSetoid σ)) :=
    { toFun := Quotient.lift (Fin.cases none (fun i => some (Quot.mk _ i))) (by
        intro x y ⟨z, hz⟩
        cases x using Fin.cases with
        | zero =>
            rw [h0_pow] at hz; subst hz; simp
        | succ i =>
            rw [hpow] at hz; subst hz
            simp only [Fin.cases_succ, Option.some.injEq]
            exact congrArg some (show Quot.mk (sameCycleSetoid σ) i = Quot.mk (sameCycleSetoid σ) _ from Quotient.sound ⟨z, rfl⟩))
      invFun := fun
        | none => Quot.mk _ 0
        | some q => Quotient.lift (fun i => Quot.mk _ i.succ) (by
            intro i j ⟨z, hz⟩; exact Quotient.sound ⟨z, by rw [hpow, hz]⟩) q
      left_inv := fun q => Quotient.inductionOn q fun x => by
        cases x using Fin.cases <;> rfl
      right_inv := fun
        | none => rfl
        | some q => Quotient.inductionOn q fun i => rfl }
  rw [cyc_eq_card_quotient, cyc_eq_card_quotient, Fintype.card_congr e, Fintype.card_option]

private lemma cyc_extend_insert {k : ℕ} (j : Fin k) (σ : Perm (Fin k)) :
    cyc (Perm.decomposeFin.symm (j.succ, σ)) = cyc σ := by
  classical
  let π : Perm (Fin (k + 1)) := Perm.decomposeFin.symm (j.succ, σ)
  have hpi_eq : π = swap 0 j.succ * Perm.decomposeFin.symm (0, σ) := by
    ext x
    cases x using Fin.cases with
    | zero => simp [π, Perm.mul_apply]
    | succ i =>
        simp only [π, Perm.decomposeFin_symm_apply_succ, Perm.mul_apply,
          Perm.decomposeFin_symm_apply_zero, swap_apply_def]
        by_cases hσ : σ i = j
        · simp [hσ]
        · simp [hσ, Fin.succ_ne_zero, show (σ i).succ ≠ j.succ from fun h => hσ (Fin.succ_inj.mp h)]
  -- Show SameCycle π x.succ y.succ ↔ SameCycle σ x y and SameCycle π 0 (σ⁻¹ j).succ!
  let π₀ : Perm (Fin (k + 1)) := Perm.decomposeFin.symm (0, σ)
  have h0_eq : π 0 = j.succ := by simp [π]
  have hs_eq : ∀ i : Fin k, π i.succ = if σ i = j then 0 else (σ i).succ := by
    intro i
    simp only [hpi_eq, Perm.mul_apply, Perm.decomposeFin_symm_apply_succ, swap_apply_def]
    by_cases h : σ i = j
    · simp [h]
    · simp [h, Fin.succ_ne_zero, show (σ i).succ ≠ j.succ from fun h' => h (Fin.succ_inj.mp h')]
  have hstep_sc : ∀ i : Fin k, Perm.SameCycle π i.succ (σ i).succ := by
    intro i
    by_cases h : σ i = j
    · refine ⟨2, ?_⟩
      rw [zpow_ofNat, pow_succ', pow_one, Perm.mul_apply, hs_eq, if_pos h, h0_eq, h]
    · refine ⟨1, ?_⟩
      rw [zpow_one, hs_eq, if_neg h]
  have hsc_fwd : ∀ x y : Fin k, Perm.SameCycle σ x y → Perm.SameCycle π x.succ y.succ := by
    intro x y ⟨z, hz⟩
    have hnat : ∀ (t : ℕ) (a : Fin k), Perm.SameCycle π a.succ ((σ ^ t) a).succ := fun t => by
      induction t with
      | zero => intro a; exact Perm.SameCycle.refl _ _
      | succ t ih =>
          intro a; rw [pow_succ', Perm.mul_apply]
          exact (ih a).trans (hstep_sc _)
    cases z with
    | ofNat t => rw [← hz, Int.ofNat_eq_natCast, zpow_natCast]; exact hnat t x
    | negSucc t =>
        have h1 : (σ ^ (t + 1)) y = x := by
          have := congrArg (⇑(σ ^ (t + 1))) hz; simpa [zpow_negSucc] using this.symm
        have := hnat (t + 1) y
        rw [h1] at this
        exact this.symm
  -- Map each element of Fin (k+1) to Fin k sending 0 ↦ j and i.succ ↦ i
  let proj : Fin (k + 1) → Fin k := Fin.cases j id
  have hproj_step : ∀ x : Fin (k + 1), Perm.SameCycle σ (proj x) (proj (π x)) := by
    intro x
    cases x using Fin.cases with
    | zero => simp [proj, h0_eq]; exact Perm.SameCycle.refl _ _
    | succ i =>
        simp only [proj, Fin.cases_succ, id_eq, hs_eq]
        by_cases h : σ i = j
        · rw [if_pos h, Fin.cases_zero, ← h]; exact ⟨1, by simp⟩
        · rw [if_neg h, Fin.cases_succ, id_eq]; exact ⟨1, by simp⟩
  have hsc_bwd : ∀ x y : Fin (k + 1), Perm.SameCycle π x y → Perm.SameCycle σ (proj x) (proj y) := by
    intro x y ⟨z, hz⟩
    have hnat : ∀ (t : ℕ) (a : Fin (k + 1)), Perm.SameCycle σ (proj a) (proj ((π ^ t) a)) :=
      fun t => by
        induction t with
        | zero => intro a; exact Perm.SameCycle.refl _ _
        | succ t ih =>
            intro a; rw [pow_succ', Perm.mul_apply]
            exact (ih a).trans (hproj_step _)
    cases z with
    | ofNat t => rw [← hz, Int.ofNat_eq_natCast, zpow_natCast]; exact hnat t x
    | negSucc t =>
        have h1 : (π ^ (t + 1)) y = x := by
          have := congrArg (⇑(π ^ (t + 1))) hz; simpa [zpow_negSucc] using this.symm
        have := hnat (t + 1) y
        rw [h1] at this
        exact this.symm
  haveI : Fintype (Quotient (sameCycleSetoid π)) := Quotient.fintype _
  haveI : Fintype (Quotient (sameCycleSetoid σ)) := Quotient.fintype _
  let e : Quotient (sameCycleSetoid π) ≃ Quotient (sameCycleSetoid σ) :=
    { toFun := Quotient.lift (fun x => Quot.mk _ (proj x)) (fun x y h => Quotient.sound (hsc_bwd x y h))
      invFun := Quotient.lift (fun i => Quot.mk _ i.succ) (fun i j h => Quotient.sound (hsc_fwd i j h))
      left_inv := fun q => Quotient.inductionOn q fun x => by
        cases x using Fin.cases with
        | zero =>
            apply Quotient.sound
            exact ⟨-1, by
              rw [zpow_neg_one]; apply π.injective; simp [h0_eq, proj]⟩
        | succ i => rfl
      right_inv := fun q => Quotient.inductionOn q fun i => rfl }
  rw [cyc_eq_card_quotient, cyc_eq_card_quotient, Fintype.card_congr e]

private lemma part2_rising (k : ℕ) (x : ℤ) :
    ∑ π : Perm (Fin k), x ^ cyc π = risingFac x k := by
  induction k with
  | zero =>
      simp [risingFac, cyc]
  | succ k ih =>
      rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
      simp_rw [cyc_extend_fix, cyc_extend_insert, pow_succ, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ih]
      simp only [risingFac, Finset.prod_range_succ]
      ring

private lemma part2_binom (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∑ π : Perm (Fin k), n ^ cyc π = k.factorial * Nat.choose (n + k - 1) k := by
  have hz : (∑ π : Perm (Fin k), (n : ℤ) ^ cyc π) =
      (k.factorial * Nat.choose (n + k - 1) k : ℕ) := by
    rw [part2_rising]
    have h1 : ∀ m : ℕ, risingFac (n : ℤ) m = ((∏ j ∈ Finset.range m, (n + j) : ℕ) : ℤ) := by
      intro m; simp [risingFac]
    rw [h1]
    congr 1
    have hnat : ∀ m : ℕ, 1 ≤ m →
        ∏ j ∈ Finset.range m, (n + j) = m.factorial * Nat.choose (n + m - 1) m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
          cases m with
          | zero => simp
          | succ m' =>
              have hchoose := Nat.choose_succ_right_eq (n + (m' + 1)) (m' + 1)
              have hsub : n + (m' + 2) - 1 = n + (m' + 1) := by omega
              have hsub2 : n + (m' + 1) - 1 = n + m' := by omega
              have hstep : ∏ j ∈ Finset.range (m' + 2), (n + j) =
                  (∏ j ∈ Finset.range (m' + 1), (n + j)) * (n + (m' + 1)) :=
                Finset.prod_range_succ _ _
              rw [hstep, ihm (by omega), hsub, hsub2]
              have hfac : (m' + 2).factorial = (m' + 2) * (m' + 1).factorial :=
                Nat.factorial_succ _
              rw [hfac]
              have hrec : (m' + 2).factorial * Nat.choose (n + (m' + 1)) (m' + 2) =
                  (n + (m' + 1)) * ((m' + 1).factorial * Nat.choose (n + m') (m' + 1)) := by
                rw [← Nat.descFactorial_eq_factorial_mul_choose,
                    ← Nat.descFactorial_eq_factorial_mul_choose,
                    show n + (m' + 1) = (n + m') + 1 by omega,
                    Nat.succ_descFactorial_succ]
              calc (m' + 1).factorial * Nat.choose (n + m') (m' + 1) * (n + (m' + 1))
                  = (n + (m' + 1)) * ((m' + 1).factorial * Nat.choose (n + m') (m' + 1)) := by ring
                _ = (m' + 2).factorial * Nat.choose (n + (m' + 1)) (m' + 2) := hrec.symm
                _ = (m' + 2) * (m' + 1).factorial * Nat.choose (n + (m' + 1)) (m' + 2) := by
                    rw [Nat.factorial_succ]
    exact hnat k hk
  exact_mod_cast hz

private lemma part4_parity (k : ℕ) (hk : 1 ≤ k) (ξ : Perm (Fin k)) (hξ : IsFullCycle ξ) :
    (Odd k → ∀ π : Perm (Fin k), Even (cyc π) ↔ Even (cyc (π * ξ))) ∧
    (Even k → ∀ π : Perm (Fin k), Even (cyc π) ↔ Odd (cyc (π * ξ))) ∧
    (∀ π : Perm (Fin k), Even (cyc (π * ξ)) ↔ Even (cyc (π * ξ⁻¹))) := by
  have hsign_ξ : Perm.sign ξ = (-1 : ℤˣ) ^ (k - 1) := by
    obtain ⟨τ, rfl⟩ := hξ
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, sign_finRotate]
  have hpar_eq : ∀ σ τ : Perm (Fin k),
      (Perm.sign σ : ℤ) = (Perm.sign τ : ℤ) → (Even (cyc σ) ↔ Even (cyc τ)) := by
    intro σ τ h
    rw [sign_eq_neg_one_pow_sub_cyc, sign_eq_neg_one_pow_sub_cyc] at h
    have h1 := (cyc_le_and_eq_iff σ).1
    have h2 := (cyc_le_and_eq_iff τ).1
    have hpow : ∀ a b : ℕ, (-1 : ℤ) ^ a = (-1 : ℤ) ^ b → (Even a ↔ Even b) := by
      intro a b hab
      simp only [neg_one_pow_eq_ite] at hab
      constructor <;> intro ha
      · by_contra hb; simp [ha, hb] at hab
      · by_contra hna; simp [ha, hna] at hab
    have hev_sub := hpow _ _ h
    rw [Nat.even_sub h1, Nat.even_sub h2] at hev_sub
    tauto
  have hpar_ne : ∀ σ τ : Perm (Fin k),
      (Perm.sign σ : ℤ) = -(Perm.sign τ : ℤ) → (Even (cyc σ) ↔ Odd (cyc τ)) := by
    intro σ τ h
    rw [sign_eq_neg_one_pow_sub_cyc, sign_eq_neg_one_pow_sub_cyc] at h
    have h1 := (cyc_le_and_eq_iff σ).1
    have h2 := (cyc_le_and_eq_iff τ).1
    have hpow : ∀ a b : ℕ, (-1 : ℤ) ^ a = -(-1 : ℤ) ^ b → (Even a ↔ Odd b) := by
      intro a b hab
      rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
      · rw [ha.neg_one_pow, hb.neg_one_pow] at hab; norm_num at hab
      · exact ⟨fun _ => hb, fun _ => ha⟩
      · exact ⟨fun h' => absurd h' (Nat.not_even_iff_odd.mpr ha),
          fun h' => absurd h' (Nat.not_odd_iff_even.mpr hb)⟩
      · rw [ha.neg_one_pow, hb.neg_one_pow] at hab; norm_num at hab
    have hsub := hpow _ _ h
    rw [Nat.even_sub h1, Nat.odd_iff, Nat.even_iff, Nat.even_iff] at hsub
    have h2' : (k - cyc τ) % 2 = 1 ↔ (k + cyc τ) % 2 = 1 := by omega
    rw [h2'] at hsub
    rw [Nat.odd_iff, Nat.even_iff]
    rcases Nat.even_or_odd k with hk' | hk' <;>
      rcases Nat.even_or_odd (cyc σ) with hs | hs <;>
      rcases Nat.even_or_odd (cyc τ) with ht | ht <;>
      simp_all [Nat.odd_iff, Nat.even_iff] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro hodd π
    have hs : Perm.sign ξ = 1 := by
      rw [hsign_ξ]
      have : Even (k - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
      exact this.neg_one_pow
    exact hpar_eq π (π * ξ) (by simp [map_mul, hs])
  · intro hev π
    have hs : Perm.sign ξ = -1 := by
      rw [hsign_ξ]
      have : Odd (k - 1) := by obtain ⟨m, hm⟩ := hev; exact ⟨m - 1, by omega⟩
      exact this.neg_one_pow
    exact hpar_ne π (π * ξ) (by simp [map_mul, hs])
  · intro π
    have hs : Perm.sign (π * ξ) = Perm.sign (π * ξ⁻¹) := by
      simp only [map_mul, map_inv, hsign_ξ]
      have : ((-1 : ℤˣ) ^ (k - 1))⁻¹ = (-1 : ℤˣ) ^ (k - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [this]
    exact hpar_eq _ _ (congrArg (fun u : ℤˣ => (u : ℤ)) hs)

private lemma part4_signed (k : ℕ) (x : ℤ) :
    ∑ π : Perm (Fin k), (Perm.sign π : ℤ) * x ^ cyc π = fallingFac x k := by
  have h1 := part2_rising k (-x)
  have hterm : ∀ π : Perm (Fin k),
      (Perm.sign π : ℤ) * x ^ cyc π = (-1 : ℤ) ^ k * (-x) ^ cyc π := by
    intro π
    rw [sign_eq_neg_one_pow_sub_cyc, neg_eq_neg_one_mul x, mul_pow]
    have hle := (cyc_le_and_eq_iff π).1
    have hpow : (-1 : ℤ) ^ (k - cyc π) = (-1 : ℤ) ^ k * (-1 : ℤ) ^ cyc π := neg_one_pow_sub hle
    rw [hpow]; ring
  simp_rw [hterm, ← Finset.mul_sum, h1, risingFac, fallingFac]
  rw [show (-1 : ℤ) ^ k = ∏ _j ∈ Finset.range k, (-1 : ℤ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => by ring

private lemma part4_alt (k : ℕ) (hk : 1 ≤ k) (ξ : Perm (Fin k)) (hξ : IsFullCycle ξ) (x : ℤ) :
    -(∑ π : Perm (Fin k), x ^ cyc π * (-1 : ℤ) ^ cyc (π * ξ)) = fallingFac x k := by
  have hsign_ξ : (Perm.sign ξ : ℤ) = (-1 : ℤ) ^ (k - 1) := by
    obtain ⟨τ, rfl⟩ := hξ
    have := congrArg (fun u : ℤˣ => (u : ℤ))
      (show Perm.sign (τ * finRotate k * τ⁻¹) = (-1 : ℤˣ) ^ (k - 1) by
        rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul, sign_finRotate])
    simpa [Units.val_pow_eq_pow_val] using this
  have hterm : ∀ π : Perm (Fin k),
      -((-1 : ℤ) ^ cyc (π * ξ)) = (Perm.sign π : ℤ) := by
    intro π
    have hle := (cyc_le_and_eq_iff (π * ξ)).1
    have h1 : (Perm.sign (π * ξ) : ℤ) = (-1 : ℤ) ^ k * (-1 : ℤ) ^ cyc (π * ξ) := by
      rw [sign_eq_neg_one_pow_sub_cyc, neg_one_pow_sub hle]
    have h2 : (Perm.sign (π * ξ) : ℤ) = (Perm.sign π : ℤ) * (-1 : ℤ) ^ (k - 1) := by
      rw [map_mul, Units.val_mul, hsign_ξ]
    have h3 : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      ring
    have h4 : ((-1 : ℤ) ^ (k - 1)) * ((-1 : ℤ) ^ (k - 1)) = 1 := by
      rw [← mul_pow]; norm_num
    rw [h3] at h1
    calc -((-1 : ℤ) ^ cyc (π * ξ))
        = -((-1 : ℤ) ^ cyc (π * ξ)) * (((-1 : ℤ) ^ (k - 1)) * ((-1 : ℤ) ^ (k - 1))) := by
            rw [h4, mul_one]
      _ = (-((-1 : ℤ) ^ (k - 1)) * (-1 : ℤ) ^ cyc (π * ξ)) * (-1 : ℤ) ^ (k - 1) := by ring
      _ = (Perm.sign π : ℤ) * (((-1 : ℤ) ^ (k - 1)) * ((-1 : ℤ) ^ (k - 1))) := by
            rw [← h1, h2]; ring
      _ = (Perm.sign π : ℤ) := by rw [h4, mul_one]
  rw [← Finset.sum_neg_distrib]
  have hsum : ∑ π : Perm (Fin k), -(x ^ cyc π * (-1 : ℤ) ^ cyc (π * ξ)) =
      ∑ π : Perm (Fin k), (Perm.sign π : ℤ) * x ^ cyc π := by
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [show -(x ^ cyc π * (-1 : ℤ) ^ cyc (π * ξ)) = (-((-1 : ℤ) ^ cyc (π * ξ))) * x ^ cyc π by ring,
      hterm π]
  rw [hsum, part4_signed]

/-! ### Section 3: Full-cycle characterization, invariance, symmetries, specializations, leading terms -/

private lemma part5_full_cycle_iff (k : ℕ) (hk : 2 ≤ k) (ξ : Perm (Fin k)) :
    IsFullCycle ξ ↔ ξ.IsCycle ∧ ξ.support.card = k := by
  rw [IsFullCycle]
  have hct : ξ.IsCycle ∧ ξ.support.card = k ↔ ξ.cycleType = (finRotate k).cycleType := by
    rw [cycleType_finRotate_of_le hk]
    constructor
    · rintro ⟨hc, hs⟩
      rw [hc.cycleType, hs]
    · intro h
      refine ⟨Perm.card_cycleType_eq_one.mp (by rw [h]; simp), ?_⟩
      rw [← Perm.sum_cycleType, h, Multiset.sum_singleton]
  rw [hct, ← Perm.isConj_iff_cycleType_eq, isConj_iff]
  constructor
  · rintro ⟨τ, hτ⟩; refine ⟨τ⁻¹, ?_⟩
    rw [hτ]; group
  · rintro ⟨τ, hτ⟩; refine ⟨τ⁻¹, ?_⟩
    rw [← hτ]; group

private lemma part5_conj_inv (k : ℕ) (ξ ξ' : Perm (Fin k))
    (hξ : IsFullCycle ξ) (hξ' : IsFullCycle ξ') (n₁ n₂ n₃ : ℤ) :
    threeSum ξ n₁ n₂ n₃ = threeSum ξ' n₁ n₂ n₃ := by
  obtain ⟨τ, rfl⟩ := hξ
  obtain ⟨τ', rfl⟩ := hξ'
  let σ : Perm (Fin k) := τ * τ'⁻¹
  have hconj_ξ : σ * (τ' * finRotate k * τ'⁻¹) * σ⁻¹ = τ * finRotate k * τ⁻¹ := by
    simp only [σ]; group
  have hconj_inv : σ * (τ' * finRotate k * τ'⁻¹)⁻¹ * σ⁻¹ = (τ * finRotate k * τ⁻¹)⁻¹ := by
    rw [← hconj_ξ]; group
  unfold threeSum
  refine Equiv.sum_comp (Equiv.mulRight σ⁻¹ |>.trans (Equiv.mulLeft σ)) _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  have happ : (Equiv.mulRight σ⁻¹ |>.trans (Equiv.mulLeft σ)) π = σ * π * σ⁻¹ := by
    change σ * (π * σ⁻¹) = σ * π * σ⁻¹; group
  have h2 : cyc (σ * π * σ⁻¹ * (τ * finRotate k * τ⁻¹)) =
      cyc (π * (τ' * finRotate k * τ'⁻¹)) := by
    rw [← hconj_ξ,
      show σ * π * σ⁻¹ * (σ * (τ' * finRotate k * τ'⁻¹) * σ⁻¹) =
        σ * (π * (τ' * finRotate k * τ'⁻¹)) * σ⁻¹ by group, cyc_conj]
  have h3 : cyc (σ * π * σ⁻¹ * (τ * finRotate k * τ⁻¹)⁻¹) =
      cyc (π * (τ' * finRotate k * τ'⁻¹)⁻¹) := by
    rw [← hconj_inv,
      show σ * π * σ⁻¹ * (σ * (τ' * finRotate k * τ'⁻¹)⁻¹ * σ⁻¹) =
        σ * (π * (τ' * finRotate k * τ'⁻¹)⁻¹) * σ⁻¹ by group, cyc_conj]
  rw [happ, cyc_conj, h2, h3]

private lemma part6_sym23 (k : ℕ) (ξ : Perm (Fin k)) (n₁ n₂ n₃ : ℤ) :
    threeSum ξ n₁ n₂ n₃ = threeSum ξ n₁ n₃ n₂ := by
  unfold threeSum
  refine (Equiv.sum_comp (Equiv.inv (Perm (Fin k))) _).symm.trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  change n₁ ^ cyc π⁻¹ * n₂ ^ cyc (π⁻¹ * ξ) * n₃ ^ cyc (π⁻¹ * ξ⁻¹) = _
  have h1 : cyc π⁻¹ = cyc π := cyc_inv π
  have h2 : cyc (π⁻¹ * ξ) = cyc (π * ξ⁻¹) := by
    rw [← cyc_inv (π⁻¹ * ξ), show (π⁻¹ * ξ)⁻¹ = ξ⁻¹ * π by group, cyc_mul_comm]
  have h3 : cyc (π⁻¹ * ξ⁻¹) = cyc (π * ξ) := by
    rw [← cyc_inv (π⁻¹ * ξ⁻¹), show (π⁻¹ * ξ⁻¹)⁻¹ = ξ * π by group, cyc_mul_comm]
  rw [h1, h2, h3]; ring

private lemma part6_sym2f' (k : ℕ) (ξ : Perm (Fin k)) (x y : ℤ) :
    threeSum ξ x y 1 = threeSum ξ y x 1 := by
  unfold threeSum
  simp only [one_pow, mul_one]
  refine (Equiv.sum_comp ((Equiv.inv (Perm (Fin k))).trans (Equiv.mulRight ξ⁻¹)) _).symm.trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  change x ^ cyc (π⁻¹ * ξ⁻¹) * y ^ cyc (π⁻¹ * ξ⁻¹ * ξ) = y ^ cyc π * x ^ cyc (π * ξ)
  rw [show π⁻¹ * ξ⁻¹ * ξ = π⁻¹ by group, cyc_inv,
    ← cyc_inv (π⁻¹ * ξ⁻¹), show (π⁻¹ * ξ⁻¹)⁻¹ = ξ * π by group, cyc_mul_comm, mul_comm]

private lemma part6_specs (k : ℕ) (hk : 1 ≤ k) (ξ : Perm (Fin k)) (hξ : IsFullCycle ξ) (x : ℤ) :
    threeSum ξ x 1 1 = risingFac x k ∧
    threeSum ξ 1 x 1 = risingFac x k ∧
    threeSum ξ 1 1 x = risingFac x k ∧
    threeSum ξ x (-1) 1 = -fallingFac x k ∧
    threeSum ξ (-1) x 1 = -fallingFac x k ∧
    threeSum ξ 1 x (-1) = (-1 : ℤ) ^ k * fallingFac x k ∧
    threeSum ξ x (-1) (-1) = risingFac x k ∧
    threeSum ξ (-1) x (-1) = (-1 : ℤ) ^ (k - 1) * risingFac x k ∧
    threeSum ξ 1 1 1 = (k.factorial : ℤ) := by
  have h111 : threeSum ξ x 1 1 = risingFac x k := by
    simp [threeSum, part2_rising]
  have h1x1 : threeSum ξ 1 x 1 = risingFac x k := by
    rw [part6_sym2f']; exact h111
  have h11x : threeSum ξ 1 1 x = risingFac x k := by
    rw [part6_sym23]; exact h1x1
  have hxm1 : threeSum ξ x (-1) 1 = -fallingFac x k := by
    have := part4_alt k hk ξ hξ x
    simp only [threeSum, one_pow, mul_one]
    linarith
  have hm1x : threeSum ξ (-1) x 1 = -fallingFac x k := by
    rw [part6_sym2f']; exact hxm1
  have hpar := (part4_parity k hk ξ hξ)
  have h1xm1 : threeSum ξ 1 x (-1) = (-1 : ℤ) ^ k * fallingFac x k := by
    unfold threeSum
    simp only [one_pow, one_mul]
    rw [← Equiv.sum_comp (Equiv.mulRight ξ⁻¹)]
    have hstep : ∀ π : Perm (Fin k),
        x ^ cyc (π * ξ⁻¹ * ξ) * (-1 : ℤ) ^ cyc (π * ξ⁻¹ * ξ⁻¹) =
          (-1 : ℤ) ^ k * ((Perm.sign π : ℤ) * x ^ cyc π) := by
      intro π
      rw [show π * ξ⁻¹ * ξ = π by group]
      have hp1 : (-1 : ℤ) ^ cyc (π * ξ⁻¹ * ξ⁻¹) = (-1 : ℤ) ^ cyc π := by
        have hsq_even : Perm.sign (ξ⁻¹ * ξ⁻¹) = 1 := by
          rw [map_mul]
          rcases Int.units_eq_one_or (Perm.sign ξ⁻¹) with h | h <;> rw [h] <;> decide
        have heq_sgn : (Perm.sign (π * ξ⁻¹ * ξ⁻¹) : ℤ) = (Perm.sign π : ℤ) := by
          rw [show π * ξ⁻¹ * ξ⁻¹ = π * (ξ⁻¹ * ξ⁻¹) by group, map_mul, hsq_even, mul_one]
        rw [sign_eq_neg_one_pow_sub_cyc, sign_eq_neg_one_pow_sub_cyc] at heq_sgn
        have hle1 := (cyc_le_and_eq_iff (π * ξ⁻¹ * ξ⁻¹)).1
        have hle2 := (cyc_le_and_eq_iff π).1
        rw [neg_one_pow_sub hle1, neg_one_pow_sub hle2] at heq_sgn
        exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) heq_sgn
      rw [hp1, sign_eq_neg_one_pow_sub_cyc]
      have hle := (cyc_le_and_eq_iff π).1
      have hc : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k - cyc π) = (-1 : ℤ) ^ cyc π := by
        rw [neg_one_pow_sub hle, ← mul_assoc, ← mul_pow]; norm_num
      calc x ^ cyc π * (-1 : ℤ) ^ cyc π = (-1 : ℤ) ^ cyc π * x ^ cyc π := mul_comm _ _
        _ = (-1 : ℤ) ^ k * (-1 : ℤ) ^ (k - cyc π) * x ^ cyc π := by rw [hc]
        _ = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ (k - cyc π) * x ^ cyc π) := by ring
    have hmr : ∀ i : Perm (Fin k), (Equiv.mulRight ξ⁻¹) i = i * ξ⁻¹ := fun _ => rfl
    simp_rw [hmr]
    rw [Finset.sum_congr rfl (fun π _ => hstep π), ← Finset.mul_sum, part4_signed]
  have hxmm : threeSum ξ x (-1) (-1) = risingFac x k := by
    unfold threeSum
    have hstep : ∀ π : Perm (Fin k),
        (-1 : ℤ) ^ cyc (π * ξ) * (-1 : ℤ) ^ cyc (π * ξ⁻¹) = 1 := by
      intro π
      have hiff := hpar.2.2 π
      by_cases he : Even (cyc (π * ξ))
      · have he' : Even (cyc (π * ξ⁻¹)) := hiff.mp he
        rw [he.neg_one_pow, he'.neg_one_pow]; norm_num
      · have ho : Odd (cyc (π * ξ)) := Nat.not_even_iff_odd.mp he
        have ho' : Odd (cyc (π * ξ⁻¹)) := Nat.not_even_iff_odd.mp (fun h => he (hiff.mpr h))
        rw [ho.neg_one_pow, ho'.neg_one_pow]; norm_num
    simp_rw [mul_assoc, hstep, mul_one]
    exact part2_rising k x
  have hm1xm1 : threeSum ξ (-1) x (-1) = (-1 : ℤ) ^ (k - 1) * risingFac x k := by
    unfold threeSum
    rw [← Equiv.sum_comp (Equiv.mulRight ξ⁻¹)]
    have hstep : ∀ π : Perm (Fin k),
        (-1 : ℤ) ^ cyc (π * ξ⁻¹) * x ^ cyc (π * ξ⁻¹ * ξ) * (-1 : ℤ) ^ cyc (π * ξ⁻¹ * ξ⁻¹) =
          (-1 : ℤ) ^ (k - 1) * x ^ cyc π := by
      intro π
      rw [show π * ξ⁻¹ * ξ = π by group]
      have hprod : (-1 : ℤ) ^ cyc (π * ξ⁻¹) * (-1 : ℤ) ^ cyc (π * ξ⁻¹ * ξ⁻¹) =
          (-1 : ℤ) ^ (k - 1) := by
        by_cases hk_odd : Odd k
        · have hev1 : Even (k - 1) := by obtain ⟨m, hm⟩ := hk_odd; exact ⟨m, by omega⟩
          have hiff := hpar.1 hk_odd (π * ξ⁻¹)
          have hiff' : Even (cyc (π * ξ⁻¹)) ↔ Even (cyc (π * ξ⁻¹ * ξ⁻¹)) := by
            rw [← hpar.2.2 (π * ξ⁻¹)]; simpa [show π * ξ⁻¹ * ξ = π by group] using hiff
          rw [hev1.neg_one_pow]
          by_cases he : Even (cyc (π * ξ⁻¹))
          · rw [he.neg_one_pow, (hiff'.mp he).neg_one_pow]; norm_num
          · have ho := Nat.not_even_iff_odd.mp he
            have ho' := Nat.not_even_iff_odd.mp (fun h => he (hiff'.mpr h))
            rw [ho.neg_one_pow, ho'.neg_one_pow]; norm_num
        · have hk_ev : Even k := Nat.not_odd_iff_even.mp hk_odd
          have ho1 : Odd (k - 1) := by obtain ⟨m, hm⟩ := hk_ev; exact ⟨m - 1, by omega⟩
          have hiff := hpar.2.1 hk_ev (π * ξ⁻¹ * ξ⁻¹)
          rw [show π * ξ⁻¹ * ξ⁻¹ * ξ = π * ξ⁻¹ by group] at hiff
          rw [ho1.neg_one_pow]
          by_cases he : Even (cyc (π * ξ⁻¹ * ξ⁻¹))
          · rw [he.neg_one_pow, (hiff.mp he).neg_one_pow]; norm_num
          · have ho := Nat.not_even_iff_odd.mp he
            have he' : Even (cyc (π * ξ⁻¹)) := by
              by_contra hne; have := hiff.mpr (Nat.not_even_iff_odd.mp hne); exact he this
            rw [ho.neg_one_pow, he'.neg_one_pow]; norm_num
      calc (-1 : ℤ) ^ cyc (π * ξ⁻¹) * x ^ cyc π * (-1 : ℤ) ^ cyc (π * ξ⁻¹ * ξ⁻¹)
          = ((-1 : ℤ) ^ cyc (π * ξ⁻¹) * (-1 : ℤ) ^ cyc (π * ξ⁻¹ * ξ⁻¹)) * x ^ cyc π := by ring
        _ = (-1 : ℤ) ^ (k - 1) * x ^ cyc π := by rw [hprod]
    have hmr : ∀ i : Perm (Fin k), (Equiv.mulRight ξ⁻¹) i = i * ξ⁻¹ := fun _ => rfl
    simp_rw [hmr]
    rw [Finset.sum_congr rfl (fun π _ => hstep π), ← Finset.mul_sum, part2_rising]
  have h111_fac : threeSum ξ 1 1 1 = (k.factorial : ℤ) := by
    simp [threeSum, Fintype.card_perm]
  exact ⟨h111, h1x1, h11x, hxm1, hm1x, h1xm1, hxmm, hm1xm1, h111_fac⟩

private lemma part7_leading (k : ℕ) (hk : 1 ≤ k) (ξ : Perm (Fin k)) (hξ : IsFullCycle ξ) :
    (∀ π : Perm (Fin k), cyc π ≤ k ∧ (cyc π = k ↔ π = 1)) ∧
    (cyc (1 : Perm (Fin k)) = k ∧ cyc ((1 : Perm (Fin k)) * ξ) = 1 ∧
      cyc ((1 : Perm (Fin k)) * ξ⁻¹) = 1) ∧
    (∀ π : Perm (Fin k), cyc (π * ξ) = k ↔ π = ξ⁻¹) ∧
    (cyc (ξ⁻¹ * ξ) = k ∧ cyc ξ⁻¹ = 1 ∧
      cyc (ξ⁻¹ * ξ⁻¹) = if Even k then 2 else 1) ∧
    (∀ π : Perm (Fin k), cyc (π * ξ⁻¹) = k ↔ π = ξ) ∧
    (cyc (ξ * ξ⁻¹) = k ∧ cyc ξ = 1 ∧
      cyc (ξ * ξ) = if Even k then 2 else 1) := by
  have hcξ : cyc ξ = 1 := cyc_of_isFullCycle hk hξ
  have hcξ2 : cyc (ξ * ξ) = if Even k then 2 else 1 := by
    obtain ⟨τ, rfl⟩ := hξ
    rw [show (τ * finRotate k * τ⁻¹) * (τ * finRotate k * τ⁻¹) =
      τ * (finRotate k * finRotate k) * τ⁻¹ by group, cyc_conj, cyc_finRotate_sq hk]
  have hcξm2 : cyc (ξ⁻¹ * ξ⁻¹) = if Even k then 2 else 1 := by
    have hi : (ξ⁻¹ * ξ⁻¹)⁻¹ = ξ * ξ := by rw [mul_inv_rev, inv_inv]
    calc cyc (ξ⁻¹ * ξ⁻¹) = cyc (ξ⁻¹ * ξ⁻¹)⁻¹ := (cyc_inv _).symm
      _ = cyc (ξ * ξ) := by rw [hi]
      _ = if Even k then 2 else 1 := hcξ2
  refine ⟨cyc_le_and_eq_iff, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(cyc_le_and_eq_iff 1).2.mpr rfl, by simpa using hcξ, by simpa [cyc_inv] using hcξ⟩
  · intro π; rw [(cyc_le_and_eq_iff _).2]; exact ⟨fun h => eq_inv_of_mul_eq_one_left h, fun h => by rw [h, inv_mul_cancel]⟩
  · exact ⟨by rw [inv_mul_cancel]; exact (cyc_le_and_eq_iff 1).2.mpr rfl, by rw [cyc_inv]; exact hcξ, hcξm2⟩
  · intro π; rw [(cyc_le_and_eq_iff _).2]; exact ⟨fun h => eq_of_mul_inv_eq_one h, fun h => by rw [h, mul_inv_cancel]⟩
  · exact ⟨by rw [mul_inv_cancel]; exact (cyc_le_and_eq_iff 1).2.mpr rfl, hcξ, hcξ2⟩

/-! ### Section 4: Asymmetry for all even `k ≥ 2` and `k = 7`, explicit `k = 1..4`, and `S₃`-symmetry for `k = 5` -/

private lemma part8_even_asym (k : ℕ) (hk : 2 ≤ k) (hev : Even k) (ξ : Perm (Fin k))
    (hξ : IsFullCycle ξ) :
    ∃ n₁ n₂ n₃ : ℤ, threeSum ξ n₁ n₂ n₃ ≠ threeSum ξ n₂ n₁ n₃ := by
  by_contra hall
  push Not at hall
  have hlead := part7_leading k (by omega) ξ hξ
  let P : ℤ[X] := ∑ π : Perm (Fin k), Polynomial.X ^ cyc π * Polynomial.C ((2 : ℤ) ^ cyc (π * ξ⁻¹))
  let Q : ℤ[X] := ∑ π : Perm (Fin k), Polynomial.X ^ cyc (π * ξ) * Polynomial.C ((2 : ℤ) ^ cyc (π * ξ⁻¹))
  have hPQ : P = Q := by
    apply Polynomial.funext; intro t
    have h := hall t 1 2
    simpa [P, Q, threeSum, Polynomial.eval_finsetSum] using h
  have hcP : P.coeff k = 2 := by
    simp only [P, Polynomial.finsetSum_coeff, coeff_X_pow_mul_C_eq]
    rw [Finset.sum_eq_single 1]
    · rw [if_pos hlead.2.1.1, hlead.2.1.2.2]; norm_num
    · intro π _ hne
      exact if_neg (fun hc => hne ((hlead.1 π).2.mp hc))
    · intro h; exact absurd (Finset.mem_univ 1) h
  have hcQ : Q.coeff k = 4 := by
    simp only [Q, Polynomial.finsetSum_coeff, coeff_X_pow_mul_C_eq]
    rw [Finset.sum_eq_single ξ⁻¹]
    · rw [if_pos hlead.2.2.2.1.1, hlead.2.2.2.1.2.2, if_pos hev]; norm_num
    · intro π _ hne
      exact if_neg (fun hc => hne ((hlead.2.2.1 π).mp hc))
    · intro h; exact absurd (Finset.mem_univ ξ⁻¹) h
  rw [hPQ, hcQ] at hcP
  norm_num at hcP

/-! #### Computable fast cycle counter and verification of `k = 1, 2, 3, 4, 5, 7` -/

private def orbitMin (k : ℕ) (f : Fin k → Fin k) (i : Fin k) : ℕ :=
  (List.range k).foldl (fun acc t => min acc ((f^[t] i).val)) i.val

private def cycFast (k : ℕ) (f : Fin k → Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin k)).image (orbitMin k f)).card

private lemma foldl_min_le_and_mem {α : Type*} (l : List α) (g : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => min acc (g a)) init ≤ init ∧
    (∀ a ∈ l, l.foldl (fun acc a => min acc (g a)) init ≤ g a) ∧
    (l.foldl (fun acc a => min acc (g a)) init = init ∨
      ∃ a ∈ l, l.foldl (fun acc a => min acc (g a)) init = g a) := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2, h3⟩ := ih (min init (g hd))
      refine ⟨h1.trans (min_le_left _ _), ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | htl
        · exact h1.trans (min_le_right _ _)
        · exact h2 a htl
      · rcases h3 with h | ⟨a, ha, heq⟩
        · rcases min_choice init (g hd) with hm | hm
          · left; rw [h, hm]
          · right; exact ⟨hd, List.mem_cons_self, h.trans hm⟩
        · right; exact ⟨a, List.mem_cons_of_mem _ ha, heq⟩

private lemma sameCycle_exists_lt {k : ℕ} (π : Perm (Fin k)) (i j : Fin k)
    (h : Perm.SameCycle π i j) : ∃ t < k, (π^[t] i) = j := by
  have hpos : ∃ d : ℕ, 0 < d ∧ (π^[d] i) = i := by
    have hinj : ¬ Function.Injective (fun t : Fin (k + 1) => π^[t.val] i) := by
      intro hi; have := Fintype.card_le_of_injective _ hi; simp at this
    rw [Function.not_injective_iff] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hne.symm (by omega)
    refine ⟨b.val - a.val, by omega, ?_⟩
    have hcomp : π^[a.val] (π^[b.val - a.val] i) = π^[a.val] i := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact hab.symm
    exact (π.injective.iterate a.val) hcomp
  let d := Nat.find hpos
  have hd_pos : 0 < d := (Nat.find_spec hpos).1
  have hd_fix : π^[d] i = i := (Nat.find_spec hpos).2
  have hd_le : d ≤ k := by
    by_contra hgt
    push Not at hgt
    have hinj : Function.Injective (fun t : Fin d => π^[t.val] i) := by
      intro a b hab
      by_contra hne
      have hne_v : a.val ≠ b.val := fun h => hne (Fin.ext h)
      have hcontra : ∀ x y : Fin d, π^[x.val] i = π^[y.val] i → x.val < y.val → False := by
        intro x y hxy hlt
        have hsub : π^[y.val - x.val] i = i := by
          apply (π.injective.iterate x.val)
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact hxy.symm
        exact Nat.find_min hpos (show y.val - x.val < d by omega) ⟨by omega, hsub⟩
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · exact hcontra a b hab hlt
      · exact hcontra b a hab.symm hgt
    have := Fintype.card_le_of_injective _ hinj
    simp at this; omega
  have hmod : ∀ t : ℕ, π^[t] i = π^[t % d] i := by
    intro t
    have hdiv : ∀ q r : ℕ, π^[d * q + r] i = π^[r] i := by
      intro q r; induction q with
      | zero => simp
      | succ q ih =>
          rw [show d * (q + 1) + r = d * q + r + d by ring, Function.iterate_add_apply, hd_fix, ih]
    conv_lhs => rw [← Nat.div_add_mod t d]
    exact hdiv (t / d) (t % d)
  obtain ⟨z, hz⟩ := h
  have hnat : ∃ t : ℕ, π^[t] i = j := by
    cases z with
    | ofNat t => exact ⟨t, by simpa [Perm.coe_pow] using hz⟩
    | negSucc t =>
        have h1 : π^[t + 1] j = i := by
          have := congrArg (⇑(π ^ (t + 1))) hz; simpa [zpow_negSucc, Perm.coe_pow] using this.symm
        let q := t + 1
        refine ⟨d * q - q, ?_⟩
        apply (π.injective.iterate q)
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_mul_of_pos_left q hd_pos)]
        have hdq : ∀ m : ℕ, π^[d * m] i = i := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hd_fix, ih]
        rw [hdq, h1]
  obtain ⟨t, ht⟩ := hnat
  refine ⟨t % d, (Nat.mod_lt t hd_pos).trans_le hd_le, by rw [← hmod t, ht]⟩

private lemma cycFast_eq_cyc {k : ℕ} (π : Perm (Fin k)) : cycFast k π = cyc π := by
  classical
  haveI : Fintype (Quotient (sameCycleSetoid π)) := Quotient.fintype _
  have hsc_eq_min : ∀ i j : Fin k,
      orbitMin k π i = orbitMin k π j ↔ Perm.SameCycle π i j := by
    intro i j
    have hmem : ∀ a : Fin k, ∃ t < k, orbitMin k π a = (π^[t] a).val := by
      intro a
      obtain ⟨_, _, h3⟩ := foldl_min_le_and_mem (List.range k) (fun t => (π^[t] a).val) a.val
      rcases h3 with h | ⟨t, ht, heq⟩
      · have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
        exact ⟨0, hk, h⟩
      · exact ⟨t, List.mem_range.mp ht, heq⟩
    have hle_sc : ∀ a b : Fin k, Perm.SameCycle π a b → orbitMin k π a ≤ b.val := by
      intro a b hab
      obtain ⟨t, ht, hEq⟩ := sameCycle_exists_lt π a b hab
      obtain ⟨_, h2, _⟩ := foldl_min_le_and_mem (List.range k) (fun s => (π^[s] a).val) a.val
      exact (h2 t (List.mem_range.mpr ht)).trans (by rw [hEq])
    constructor
    · intro heq
      obtain ⟨ti, _, hti⟩ := hmem i
      obtain ⟨tj, _, htj⟩ := hmem j
      have hfin : π^[ti] i = π^[tj] j := Fin.ext (hti.symm.trans (heq.trans htj))
      have h1 : Perm.SameCycle π i (π^[ti] i) := ⟨ti, by simp [Perm.coe_pow]⟩
      have h2 : Perm.SameCycle π j (π^[tj] j) := ⟨tj, by simp [Perm.coe_pow]⟩
      rw [hfin] at h1
      exact h1.trans h2.symm
    · intro hsc
      apply le_antisymm
      · obtain ⟨tj, _, htj⟩ := hmem j
        rw [htj]
        exact hle_sc i (π^[tj] j) (hsc.trans ⟨tj, by simp [Perm.coe_pow]⟩)
      · obtain ⟨ti, _, hti⟩ := hmem i
        rw [hti]
        exact hle_sc j (π^[ti] i) (hsc.symm.trans ⟨ti, by simp [Perm.coe_pow]⟩)
  rw [cyc_eq_card_quotient, cycFast]
  let g : Quotient (sameCycleSetoid π) → (Finset.univ : Finset (Fin k)).image (orbitMin k π) :=
    Quotient.lift (fun i => ⟨orbitMin k π i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      (fun i j h => Subtype.ext ((hsc_eq_min i j).mpr h))
  have hbij : Function.Bijective g := by
    constructor
    · intro a b hab
      refine Quotient.inductionOn₂ a b (fun i j h => Quotient.sound ((hsc_eq_min i j).mp (congrArg Subtype.val h))) hab
    · rintro ⟨m, hm⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      exact ⟨Quot.mk _ i, Subtype.ext hi⟩
  exact ((Fintype.card_of_bijective hbij).trans (Fintype.card_coe _)).symm

private def rotFn (k : ℕ) (r : Fin k) (f : Fin k → Fin k) : Fin k → Fin k :=
  fun i => if hk : 0 < k then
    ⟨((f ⟨(i.val + k - r.val) % k, Nat.mod_lt _ hk⟩).val + r.val) % k, Nat.mod_lt _ hk⟩
  else i

private lemma rotFn_eq_conj {k : ℕ} (hk : 0 < k) (r : Fin k) (π : Perm (Fin k)) :
    ∀ i, rotFn k r π i = ((finRotate k ^ r.val) * π * (finRotate k ^ r.val)⁻¹) i := by
  have hfr_pow : ∀ (t : ℕ) (j : Fin k), ((finRotate k ^ t) j).val = (j.val + t) % k := by
    intro t
    induction t with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
    | succ t ih =>
        intro j; rw [pow_succ', Perm.mul_apply]
        cases k with
        | zero => omega
        | succ m =>
            simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
            rw [ih j, Nat.mod_add_mod]; ring_nf
  intro i
  apply Fin.ext
  have h1 : ((finRotate k ^ r.val)⁻¹ i).val = (i.val + k - r.val) % k := by
    have hinv_check : (finRotate k ^ r.val) ⟨(i.val + k - r.val) % k, Nat.mod_lt _ hk⟩ = i := by
      apply Fin.ext; rw [hfr_pow, Nat.mod_add_mod,
        show i.val + k - r.val + r.val = i.val + k by have := r.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have := congrArg (⇑(finRotate k ^ r.val)⁻¹) hinv_check
    simpa using congrArg Fin.val this.symm
  simp only [rotFn, dif_pos hk, Perm.mul_apply, hfr_pow]
  rw [show (finRotate k ^ r.val)⁻¹ i = ⟨(i.val + k - r.val) % k, Nat.mod_lt _ hk⟩ from Fin.ext h1]

private def rotList (k r : ℕ) (l : List ℕ) : List ℕ :=
  (List.range k).map fun i => (l.getD ((i + k - r) % k) 0 + r) % k

private def lexLeList : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLeList as bs

private def minRotList (k : ℕ) (l : List ℕ) : List ℕ :=
  ((List.range k).map fun r => rotList k r l).foldl
    (fun acc x => if lexLeList x acc then x else acc) l

private lemma list_ofFn_rotFn {k : ℕ} (hk : 0 < k) (r : Fin k) (π : Perm (Fin k)) :
    (List.ofFn (rotFn k r π)).map Fin.val = rotList k r.val ((List.ofFn π).map Fin.val) := by
  apply List.ext_getElem (by simp [rotList])
  intro i hi _
  have hik : i < k := by simpa using hi
  simp only [List.getElem_map, List.getElem_ofFn, rotFn, dif_pos hk, rotList, List.getElem_range]
  have hlt : (i + k - r.val) % k < k := Nat.mod_lt _ hk
  have hget : ((List.ofFn π).map Fin.val).getD ((i + k - r.val) % k) 0 =
      (π ⟨(i + k - r.val) % k, hlt⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simp [hlt])]
    simp
  rw [hget]

private def rep5 (t : Fin 28) : List ℕ := match t.val with
  | 0 => [0, 1, 2, 3, 4] | 1 => [0, 1, 2, 4, 3] | 2 => [0, 1, 3, 4, 2] | 3 => [0, 1, 4, 2, 3]
  | 4 => [0, 1, 4, 3, 2] | 5 => [0, 2, 1, 4, 3] | 6 => [0, 2, 3, 4, 1] | 7 => [0, 2, 4, 1, 3]
  | 8 => [0, 2, 4, 3, 1] | 9 => [0, 3, 1, 4, 2] | 10 => [0, 3, 4, 1, 2] | 11 => [0, 3, 4, 2, 1]
  | 12 => [0, 4, 1, 2, 3] | 13 => [0, 4, 1, 3, 2] | 14 => [0, 4, 3, 1, 2] | 15 => [0, 4, 3, 2, 1]
  | 16 => [1, 0, 3, 4, 2] | 17 => [1, 0, 4, 2, 3] | 18 => [1, 2, 3, 4, 0] | 19 => [1, 2, 4, 0, 3]
  | 20 => [1, 3, 0, 4, 2] | 21 => [1, 3, 4, 0, 2] | 22 => [1, 4, 0, 2, 3] | 23 => [2, 0, 4, 1, 3]
  | 24 => [2, 3, 4, 0, 1] | 25 => [2, 4, 0, 1, 3] | 26 => [3, 4, 0, 1, 2] | _ => [4, 0, 1, 2, 3]

private def mkP5 (t : Fin 28) : Perm (Fin 5) :=
  { toFun := fun i => ⟨(rep5 t).getD i.val 0 % 5, Nat.mod_lt _ (by omega)⟩
    invFun := fun j => ⟨((List.range 5).find? (fun i => (rep5 t).getD i 0 == j.val)).getD 0 % 5,
      Nat.mod_lt _ (by omega)⟩
    left_inv := fun i => by revert t i; decide
    right_inv := fun j => by revert t j; decide }

private def fr5 (i : Fin 5) : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
private def fr5i (i : Fin 5) : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
private lemma hfr5_eq (i : Fin 5) : finRotate 5 i = fr5 i := by revert i; decide
private lemma hfr5i_eq (i : Fin 5) : (finRotate 5)⁻¹ i = fr5i i := by revert i; decide

private def os5 (t : Fin 28) : ℕ :=
  ((Finset.univ : Finset (Fin 5)).image (fun r => rotList 5 r.val (rep5 t))).card

private def tr5 (t : Fin 28) : ℕ × ℕ × ℕ :=
  (cycFast 5 (mkP5 t), cycFast 5 (fun i => mkP5 t (fr5 i)), cycFast 5 (fun i => mkP5 t (fr5i i)))

private def wt5 (tr : ℕ × ℕ × ℕ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => tr5 t = tr), os5 t

private def trips5 : Finset (ℕ × ℕ × ℕ) :=
  {(1, 1, 1), (1, 1, 3), (1, 1, 5), (1, 3, 1), (1, 3, 3), (1, 5, 1),
   (2, 2, 2), (2, 2, 4), (2, 4, 2), (3, 1, 1), (3, 1, 3), (3, 3, 1),
   (3, 3, 3), (4, 2, 2), (5, 1, 1)}

private lemma hmem5 (t : Fin 28) : tr5 t ∈ trips5 := by revert t; decide

private lemma hwt5 :
    wt5 (1, 1, 1) = 2 ∧ wt5 (1, 1, 3) = 5 ∧ wt5 (1, 1, 5) = 1 ∧
    wt5 (1, 3, 1) = 5 ∧ wt5 (1, 3, 3) = 10 ∧ wt5 (1, 5, 1) = 1 ∧
    wt5 (2, 2, 2) = 30 ∧ wt5 (2, 2, 4) = 10 ∧ wt5 (2, 4, 2) = 10 ∧
    wt5 (3, 1, 1) = 5 ∧ wt5 (3, 1, 3) = 10 ∧ wt5 (3, 3, 1) = 10 ∧
    wt5 (3, 3, 3) = 10 ∧ wt5 (4, 2, 2) = 10 ∧ wt5 (5, 1, 1) = 1 := by decide

private def rep7 (t : Fin 25) : List ℕ := match t.val with
  | 0 => [0,1,2,3,5,6,4] | 1 => [0,1,2,3,6,4,5] | 2 => [0,1,2,4,3,6,5] | 3 => [0,1,2,4,6,5,3]
  | 4 => [0,1,2,5,4,6,3] | 5 => [0,1,2,5,6,3,4] | 6 => [0,1,2,6,3,5,4] | 7 => [0,1,2,6,4,3,5]
  | 8 => [0,1,2,6,5,4,3] | 9 => [0,1,3,2,4,6,5] | 10 => [0,1,3,2,6,5,4] | 11 => [0,1,3,6,4,5,2]
  | 12 => [0,1,4,3,2,6,5] | 13 => [0,1,4,3,6,5,2] | 14 => [0,1,4,6,2,5,3] | 15 => [0,1,5,3,6,2,4]
  | 16 => [0,1,5,6,4,2,3] | 17 => [0,1,6,2,4,5,3] | 18 => [0,1,6,3,2,5,4] | 19 => [0,1,6,3,5,4,2]
  | 20 => [0,1,6,4,3,5,2] | 21 => [0,1,6,5,4,3,2] | 22 => [0,2,1,3,6,5,4] | 23 => [0,3,2,1,6,5,4]
  | _ => [0,4,2,6,1,5,3]

private def mkP7 (t : Fin 25) : Perm (Fin 7) :=
  { toFun := fun i => ⟨(rep7 t).getD i.val 0 % 7, Nat.mod_lt _ (by omega)⟩
    invFun := fun j => ⟨((List.range 7).find? (fun i => (rep7 t).getD i 0 == j.val)).getD 0 % 7,
      Nat.mod_lt _ (by omega)⟩
    left_inv := fun i => by revert t i; decide
    right_inv := fun j => by revert t j; decide }

/-! #### Explicit formulas for `k = 1, 2, 3, 4` and `S₃`-symmetry for `k = 5` -/

private lemma part8_k12345 (n₁ n₂ n₃ : ℤ) :
    threeSum (finRotate 1) n₁ n₂ n₃ = n₁ * n₂ * n₃ ∧
    threeSum (finRotate 2) n₁ n₂ n₃ = n₁ ^ 2 * n₂ * n₃ + n₁ * n₂ ^ 2 * n₃ ^ 2 ∧
    threeSum (finRotate 3) n₁ n₂ n₃ =
      n₁ ^ 3 * n₂ * n₃ + n₁ * n₂ ^ 3 * n₃ + n₁ * n₂ * n₃ ^ 3 + 3 * n₁ ^ 2 * n₂ ^ 2 * n₃ ^ 2 ∧
    threeSum (finRotate 4) n₁ n₂ n₃ =
      n₁ ^ 4 * n₂ * n₃ + 6 * n₁ ^ 3 * n₂ ^ 2 * n₃ ^ 2 + 2 * n₁ ^ 2 * n₂ ^ 3 * n₃ ^ 3 +
      4 * n₁ ^ 2 * n₂ ^ 3 * n₃ + 4 * n₁ ^ 2 * n₂ * n₃ ^ 3 + n₁ ^ 2 * n₂ * n₃ +
      n₁ * n₂ ^ 4 * n₃ ^ 2 + n₁ * n₂ ^ 2 * n₃ ^ 4 + 4 * n₁ * n₂ ^ 2 * n₃ ^ 2 ∧
    threeSum (finRotate 5) n₁ n₂ n₃ = threeSum (finRotate 5) n₂ n₁ n₃ := by
  -- k = 1
  have hk1 : threeSum (finRotate 1) n₁ n₂ n₃ = n₁ * n₂ * n₃ := by
    have hu : (Finset.univ : Finset (Perm (Fin 1))) = {1} := by
      ext π; simp [Subsingleton.elim π 1]
    have hfr : finRotate 1 = 1 := Subsingleton.elim _ _
    simp [threeSum, hu, hfr, cyc]
  -- k = 2
  have hk2 : threeSum (finRotate 2) n₁ n₂ n₃ = n₁ ^ 2 * n₂ * n₃ + n₁ * n₂ ^ 2 * n₃ ^ 2 := by
    have hu : (Finset.univ : Finset (Perm (Fin 2))) = {1, finRotate 2} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h : π 0 = 0
      · left; ext i; fin_cases i
        · exact congrArg Fin.val h
        · have hne : π 1 ≠ 0 := fun h1 => by
            have := congrArg Fin.val (π.injective (h1.trans h.symm)); omega
          have hlt := (π 1).isLt
          have hne_v : (π 1).val ≠ 0 := fun hv => hne (Fin.ext hv)
          change (π 1).val = 1; omega
      · right; ext i; fin_cases i
        · have hlt := (π 0).isLt
          have hne_v : (π 0).val ≠ 0 := fun hv => h (Fin.ext hv)
          change (π 0).val = 1; omega
        · have h0v : (π 0).val = 1 := by
            have hlt := (π 0).isLt
            have hne_v : (π 0).val ≠ 0 := fun hv => h (Fin.ext hv)
            omega
          have hne : π 1 ≠ π 0 := fun h1 => by
            have := congrArg Fin.val (π.injective h1); omega
          have hlt := (π 1).isLt
          have hne_v : (π 1).val ≠ 1 := fun hv => hne (Fin.ext (hv.trans h0v.symm))
          change (π 1).val = 0; omega
    have hne : (1 : Perm (Fin 2)) ≠ finRotate 2 := by decide
    have hfr2 : finRotate 2 * finRotate 2 = 1 := by decide
    have hfri : (finRotate 2)⁻¹ = finRotate 2 := eq_inv_of_mul_eq_one_left hfr2 |>.symm
    rw [threeSum, hu, Finset.sum_pair hne, ← cycFast_eq_cyc, ← cycFast_eq_cyc, ← cycFast_eq_cyc,
      ← cycFast_eq_cyc, ← cycFast_eq_cyc, ← cycFast_eq_cyc]
    have : cycFast 2 (1 : Perm (Fin 2)) = 2 ∧ cycFast 2 (finRotate 2) = 1 ∧
        cycFast 2 ((1 * finRotate 2 : Perm (Fin 2))) = 1 ∧
        cycFast 2 ((1 * (finRotate 2)⁻¹ : Perm (Fin 2))) = 1 ∧
        cycFast 2 ((finRotate 2 * finRotate 2 : Perm (Fin 2))) = 2 ∧
        cycFast 2 ((finRotate 2 * (finRotate 2)⁻¹ : Perm (Fin 2))) = 2 := by decide
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]; ring
  -- k = 3: enumerate all 6 elements explicitly
  have hk3 : threeSum (finRotate 3) n₁ n₂ n₃ =
      n₁ ^ 3 * n₂ * n₃ + n₁ * n₂ ^ 3 * n₃ + n₁ * n₂ * n₃ ^ 3 + 3 * n₁ ^ 2 * n₂ ^ 2 * n₃ ^ 2 := by
    let p : Fin 6 → Perm (Fin 3)
      | 0 => 1
      | 1 => finRotate 3
      | 2 => finRotate 3 * finRotate 3
      | 3 => swap 0 1
      | 4 => swap 0 2
      | 5 => swap 1 2
    have hbij : Function.Bijective p := by
      refine (Fintype.bijective_iff_injective_and_card p).mpr ⟨?_, by decide⟩
      decide
    rw [threeSum, ← Equiv.sum_comp (Equiv.ofBijective p hbij)]
    simp_rw [← cycFast_eq_cyc]
    simp only [Equiv.ofBijective_apply, Fin.sum_univ_six]
    have hc : (cycFast 3 (p 0) = 3 ∧ cycFast 3 ((p 0 * finRotate 3 : Perm (Fin 3))) = 1 ∧ cycFast 3 ((p 0 * (finRotate 3)⁻¹ : Perm (Fin 3))) = 1) ∧
              (cycFast 3 (p 1) = 1 ∧ cycFast 3 ((p 1 * finRotate 3 : Perm (Fin 3))) = 1 ∧ cycFast 3 ((p 1 * (finRotate 3)⁻¹ : Perm (Fin 3))) = 3) ∧
              (cycFast 3 (p 2) = 1 ∧ cycFast 3 ((p 2 * finRotate 3 : Perm (Fin 3))) = 3 ∧ cycFast 3 ((p 2 * (finRotate 3)⁻¹ : Perm (Fin 3))) = 1) ∧
              (cycFast 3 (p 3) = 2 ∧ cycFast 3 ((p 3 * finRotate 3 : Perm (Fin 3))) = 2 ∧ cycFast 3 ((p 3 * (finRotate 3)⁻¹ : Perm (Fin 3))) = 2) ∧
              (cycFast 3 (p 4) = 2 ∧ cycFast 3 ((p 4 * finRotate 3 : Perm (Fin 3))) = 2 ∧ cycFast 3 ((p 4 * (finRotate 3)⁻¹ : Perm (Fin 3))) = 2) ∧
              (cycFast 3 (p 5) = 2 ∧ cycFast 3 ((p 5 * finRotate 3 : Perm (Fin 3))) = 2 ∧ cycFast 3 ((p 5 * (finRotate 3)⁻¹ : Perm (Fin 3))) = 2) := by
      decide
    simp only [hc.1.1, hc.1.2.1, hc.1.2.2, hc.2.1.1, hc.2.1.2.1, hc.2.1.2.2,
      hc.2.2.1.1, hc.2.2.1.2.1, hc.2.2.1.2.2, hc.2.2.2.1.1, hc.2.2.2.1.2.1, hc.2.2.2.1.2.2,
      hc.2.2.2.2.1.1, hc.2.2.2.2.1.2.1, hc.2.2.2.2.1.2.2,
      hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2]
    ring
  -- k = 4: 6 orbits under Z/4Z? Better: direct 24-element function Fin 24 → Perm (Fin 4)!
  have hk4 : threeSum (finRotate 4) n₁ n₂ n₃ =
      n₁ ^ 4 * n₂ * n₃ + 6 * n₁ ^ 3 * n₂ ^ 2 * n₃ ^ 2 + 2 * n₁ ^ 2 * n₂ ^ 3 * n₃ ^ 3 +
      4 * n₁ ^ 2 * n₂ ^ 3 * n₃ + 4 * n₁ ^ 2 * n₂ * n₃ ^ 3 + n₁ ^ 2 * n₂ * n₃ +
      n₁ * n₂ ^ 4 * n₃ ^ 2 + n₁ * n₂ ^ 2 * n₃ ^ 4 + 4 * n₁ * n₂ ^ 2 * n₃ ^ 2 := by
    let f4 : Fin 4 × Fin 3 × Fin 2 → Perm (Fin 4) := fun ⟨a, b, c⟩ =>
      Perm.decomposeFin.symm (a, Perm.decomposeFin.symm (b,
        Perm.decomposeFin.symm (c, (1 : Perm (Fin 1)))))
    let e4 : Fin 4 × Fin 3 × Fin 2 ≃ Perm (Fin 4) :=
      Equiv.ofBijective f4
        ⟨by
          intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
          have h1 := Perm.decomposeFin.symm.injective h
          have ha : a1 = a2 := congrArg Prod.fst h1
          have h2 := Perm.decomposeFin.symm.injective (congrArg Prod.snd h1)
          have hb : b1 = b2 := congrArg Prod.fst h2
          have h3 := Perm.decomposeFin.symm.injective (congrArg Prod.snd h2)
          have hc : c1 = c2 := congrArg Prod.fst h3
          subst ha hb hc; rfl,
         by
          intro π
          rcases h0 : Perm.decomposeFin π with ⟨a, π1⟩
          rcases h1 : Perm.decomposeFin π1 with ⟨b, π2⟩
          rcases h2 : Perm.decomposeFin π2 with ⟨c, π3⟩
          refine ⟨(a, b, c), ?_⟩
          have h3 : π3 = 1 := Subsingleton.elim _ _
          subst h3
          change Perm.decomposeFin.symm (a, Perm.decomposeFin.symm (b,
            Perm.decomposeFin.symm (c, (1 : Perm (Fin 1))))) = π
          rw [show Perm.decomposeFin.symm (c, (1 : Perm (Fin 1))) = π2 from by
                rw [← h2]; exact Perm.decomposeFin.symm_apply_apply π2,
              show Perm.decomposeFin.symm (b, π2) = π1 from by
                rw [← h1]; exact Perm.decomposeFin.symm_apply_apply π1,
              show Perm.decomposeFin.symm (a, π1) = π from by
                rw [← h0]; exact Perm.decomposeFin.symm_apply_apply π]⟩
    -- List-based triple count on the 24 permutations for fast kernel decide
    let t4 : Fin 4 → Fin 3 → Fin 2 → ℕ × ℕ × ℕ := fun a b c =>
      let π := f4 (a, b, c)
      (cycFast 4 π, cycFast 4 (fun i => π (finRotate 4 i)), cycFast 4 (fun i => π ((finRotate 4)⁻¹ i)))
    let cnt4 : ℕ × ℕ × ℕ → ℕ := fun triple =>
      ((Finset.univ : Finset (Fin 4 × Fin 3 × Fin 2)).filter
        (fun p => t4 p.1 p.2.1 p.2.2 = triple)).card
    let trips4 : Finset (ℕ × ℕ × ℕ) :=
      {(1, 2, 2), (1, 2, 4), (1, 4, 2), (2, 1, 1), (2, 1, 3),
       (2, 3, 1), (2, 3, 3), (3, 2, 2), (4, 1, 1)}
    have hmem4 : ∀ p : Fin 4 × Fin 3 × Fin 2, t4 p.1 p.2.1 p.2.2 ∈ trips4 := by decide
    have hcnt4 :
        cnt4 (1, 2, 2) = 4 ∧ cnt4 (1, 2, 4) = 1 ∧ cnt4 (1, 4, 2) = 1 ∧
        cnt4 (2, 1, 1) = 1 ∧ cnt4 (2, 1, 3) = 4 ∧ cnt4 (2, 3, 1) = 4 ∧
        cnt4 (2, 3, 3) = 2 ∧ cnt4 (3, 2, 2) = 6 ∧ cnt4 (4, 1, 1) = 1 := by decide
    let mon4 : ℕ × ℕ × ℕ → ℤ := fun tr => n₁ ^ tr.1 * n₂ ^ tr.2.1 * n₃ ^ tr.2.2
    rw [threeSum, ← Equiv.sum_comp e4]
    have hrew : ∑ p : Fin 4 × Fin 3 × Fin 2,
          n₁ ^ cyc (e4 p) * n₂ ^ cyc (e4 p * finRotate 4) * n₃ ^ cyc (e4 p * (finRotate 4)⁻¹) =
        ∑ p : Fin 4 × Fin 3 × Fin 2, mon4 (t4 p.1 p.2.1 p.2.2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [mon4, t4]
      rw [← cycFast_eq_cyc, ← cycFast_eq_cyc, ← cycFast_eq_cyc]
      rfl
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := trips4)
      (g := fun p : Fin 4 × Fin 3 × Fin 2 => t4 p.1 p.2.1 p.2.2) (fun p _ => hmem4 p)]
    have hfib : ∀ tr ∈ trips4,
        ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 3 × Fin 2 => t4 p.1 p.2.1 p.2.2 = tr),
          mon4 (t4 p.1 p.2.1 p.2.2) = (cnt4 tr : ℤ) * mon4 tr := by
      intro tr _
      trans ∑ _p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 3 × Fin 2 => t4 p.1 p.2.1 p.2.2 = tr),
          mon4 tr
      · exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hfib]
    have hsum_t4 : ∀ g : ℕ × ℕ × ℕ → ℤ,
        ∑ tr ∈ trips4, g tr =
          g (1, 2, 2) + g (1, 2, 4) + g (1, 4, 2) + g (2, 1, 1) + g (2, 1, 3) +
          g (2, 3, 1) + g (2, 3, 3) + g (3, 2, 2) + g (4, 1, 1) := by
      intro g; dsimp only [trips4]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; ring
    rw [hsum_t4, hcnt4.1, hcnt4.2.1, hcnt4.2.2.1, hcnt4.2.2.2.1, hcnt4.2.2.2.2.1,
      hcnt4.2.2.2.2.2.1, hcnt4.2.2.2.2.2.2.1, hcnt4.2.2.2.2.2.2.2.1, hcnt4.2.2.2.2.2.2.2.2]
    dsimp only [mon4]; push_cast; ring
  -- k = 5: exact 28 Z/5Z-orbit reps!
  have hk5 : threeSum (finRotate 5) n₁ n₂ n₃ = threeSum (finRotate 5) n₂ n₁ n₃ := by
    let rep := rep5
    let orbSize : Fin 28 → ℕ := fun t =>
      ((Finset.univ : Finset (Fin 5)).image (fun r => rotFn 5 r (mkP5 t))).card
    -- Map each (t, r) to conj (finRotate 5 ^ r) (mkP5 t); image is ALL of Perm (Fin 5)!
    let conj5 : Fin 28 × Fin 5 → Perm (Fin 5) :=
      fun ⟨t, r⟩ => (finRotate 5 ^ r.val) * mkP5 t * (finRotate 5 ^ r.val)⁻¹
    have hmin5 : ∀ (t : Fin 28) (r : Fin 5), minRotList 5 (rotList 5 r.val (rep t)) = rep t := by
      decide
    have hrep5_inj : ∀ t1 t2 : Fin 28, rep t1 = rep t2 → t1 = t2 := by decide
    have hrep5_eq : ∀ t : Fin 28, (List.ofFn (mkP5 t)).map Fin.val = rep t := by decide
    have hsum_os5 : ∑ t : Fin 28,
        ((Finset.univ : Finset (Fin 5)).image (fun r => rotList 5 r.val (rep t))).card = 120 := by
      decide
    have himg : (Finset.univ : Finset (Fin 28 × Fin 5)).image conj5 = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      let Lorb : Fin 28 → Finset (List ℕ) := fun t =>
        (Finset.univ : Finset (Fin 5)).image (fun r => rotList 5 r.val (rep t))
      have hLdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 28)) : Set (Fin 28)) Lorb := by
        intro t1 _ t2 _ hne
        refine Finset.disjoint_left.mpr fun l h1 h2 => hne ?_
        obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r2, _, heq⟩ := Finset.mem_image.mp h2
        have hm := congrArg (minRotList 5) heq
        rw [hmin5, hmin5] at hm
        exact hrep5_inj t1 t2 hm.symm
      have hcard_list : ((Finset.univ : Finset (Fin 28)).biUnion Lorb).card = 120 := by
        rw [Finset.card_biUnion hLdisj]; exact hsum_os5
      have heq_card : ((Finset.univ : Finset (Fin 28 × Fin 5)).image conj5).card =
          ((Finset.univ : Finset (Fin 28)).biUnion Lorb).card := by
        refine Finset.card_bij (fun π _ => (List.ofFn π).map Fin.val) ?_ ?_ ?_
        · intro π hπ
          obtain ⟨⟨t, r⟩, _, rfl⟩ := Finset.mem_image.mp hπ
          refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩⟩
          rw [← hrep5_eq t, ← list_ofFn_rotFn (show 0 < 5 by omega) r (mkP5 t)]
          apply List.ext_getElem (by simp)
          intro i hi _
          have hi5 : i < 5 := by simpa using hi
          rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
          exact congrArg Fin.val (rotFn_eq_conj (show 0 < 5 by omega) r (mkP5 t) ⟨i, hi5⟩)
        · intro π₁ _ π₂ _ heq
          ext i
          have hi_eq := congrArg (fun l => l.getD i.val 0) heq
          rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getD_eq_getElem _ _ (by simp [i.isLt])] at hi_eq
          simp only [List.getElem_map, List.getElem_ofFn, Fin.eta] at hi_eq
          exact hi_eq
        · intro l hl
          obtain ⟨t, _, hlt⟩ := Finset.mem_biUnion.mp hl
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hlt
          refine ⟨conj5 (t, r), Finset.mem_image_of_mem conj5 (Finset.mem_univ (t, r)), ?_⟩
          rw [← hrep5_eq t, ← list_ofFn_rotFn (show 0 < 5 by omega) r (mkP5 t)]
          apply List.ext_getElem (by simp)
          intro i hi _
          have hi5 : i < 5 := by simpa using hi
          rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
          exact congrArg Fin.val (rotFn_eq_conj (show 0 < 5 by omega) r (mkP5 t) ⟨i, hi5⟩).symm
      rw [heq_card, hcard_list, Fintype.card_perm, Fintype.card_fin]; decide
    -- Each orbit contributes (orbSize t) copies of the same monomial!
    have hconst_orb : ∀ (t : Fin 28) (r : Fin 5),
        cyc (conj5 (t, r)) = cyc (mkP5 t) ∧
        cyc (conj5 (t, r) * finRotate 5) = cyc (mkP5 t * finRotate 5) ∧
        cyc (conj5 (t, r) * (finRotate 5)⁻¹) = cyc (mkP5 t * (finRotate 5)⁻¹) := by
      intro t r
      refine ⟨cyc_conj _ _, ?_, ?_⟩
      · have hcomm : (finRotate 5 ^ r.val) * finRotate 5 = finRotate 5 * (finRotate 5 ^ r.val) := by
          rw [← pow_succ, ← pow_succ']
        have hli : (finRotate 5 ^ r.val)⁻¹ * finRotate 5 = finRotate 5 * (finRotate 5 ^ r.val)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [show conj5 (t, r) * finRotate 5 =
            (finRotate 5 ^ r.val) * (mkP5 t * finRotate 5) * (finRotate 5 ^ r.val)⁻¹ by
              dsimp only [conj5]
              calc (finRotate 5 ^ r.val) * mkP5 t * (finRotate 5 ^ r.val)⁻¹ * finRotate 5
                  = (finRotate 5 ^ r.val) * mkP5 t * ((finRotate 5 ^ r.val)⁻¹ * finRotate 5) := by group
                _ = (finRotate 5 ^ r.val) * mkP5 t * (finRotate 5 * (finRotate 5 ^ r.val)⁻¹) := by rw [hli]
                _ = (finRotate 5 ^ r.val) * (mkP5 t * finRotate 5) * (finRotate 5 ^ r.val)⁻¹ := by group,
          cyc_conj]
      · have hcomm : (finRotate 5 ^ r.val) * finRotate 5 = finRotate 5 * (finRotate 5 ^ r.val) := by
          rw [← pow_succ, ← pow_succ']
        have hri : (finRotate 5 ^ r.val)⁻¹ * (finRotate 5)⁻¹ =
            (finRotate 5)⁻¹ * (finRotate 5 ^ r.val)⁻¹ := by
          rw [← mul_inv_rev, ← hcomm, mul_inv_rev]
        rw [show conj5 (t, r) * (finRotate 5)⁻¹ =
            (finRotate 5 ^ r.val) * (mkP5 t * (finRotate 5)⁻¹) * (finRotate 5 ^ r.val)⁻¹ by
              dsimp only [conj5]
              calc (finRotate 5 ^ r.val) * mkP5 t * (finRotate 5 ^ r.val)⁻¹ * (finRotate 5)⁻¹
                  = (finRotate 5 ^ r.val) * mkP5 t * ((finRotate 5 ^ r.val)⁻¹ * (finRotate 5)⁻¹) := by group
                _ = (finRotate 5 ^ r.val) * mkP5 t * ((finRotate 5)⁻¹ * (finRotate 5 ^ r.val)⁻¹) := by rw [hri]
                _ = (finRotate 5 ^ r.val) * (mkP5 t * (finRotate 5)⁻¹) * (finRotate 5 ^ r.val)⁻¹ := by group,
          cyc_conj]
    -- Compute exact monomial sum via the 28 orbit sizes & cycle triples!
    have hsum5 : ∀ (a b c : ℤ),
        threeSum (finRotate 5) a b c =
          2 * a * b * c + 5 * a * b * c ^ 3 + a * b * c ^ 5 +
          5 * a * b ^ 3 * c + 10 * a * b ^ 3 * c ^ 3 + a * b ^ 5 * c +
          30 * a ^ 2 * b ^ 2 * c ^ 2 + 10 * a ^ 2 * b ^ 2 * c ^ 4 + 10 * a ^ 2 * b ^ 4 * c ^ 2 +
          5 * a ^ 3 * b * c + 10 * a ^ 3 * b * c ^ 3 + 10 * a ^ 3 * b ^ 3 * c +
          10 * a ^ 3 * b ^ 3 * c ^ 3 + 10 * a ^ 4 * b ^ 2 * c ^ 2 + a ^ 5 * b * c := by
      intro a b c
      let val : Fin 28 → ℤ := fun t => a ^ cyc (mkP5 t) * b ^ cyc (mkP5 t * finRotate 5) *
        c ^ cyc (mkP5 t * (finRotate 5)⁻¹)
      let orb : Fin 28 → Finset (Perm (Fin 5)) := fun t =>
        (Finset.univ : Finset (Fin 5)).image (fun r => conj5 (t, r))
      have hdisj5 : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 28)) : Set (Fin 28)) orb := by
        intro t1 _ t2 _ hne
        refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
        obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r2, _, heq⟩ := Finset.mem_image.mp h2
        have hl : (List.ofFn (rotFn 5 r1 (mkP5 t1))).map Fin.val =
            (List.ofFn (rotFn 5 r2 (mkP5 t2))).map Fin.val := by
          apply List.ext_getElem (by simp)
          intro i hi _
          have hi5 : i < 5 := by simpa using hi
          have hi' := congrFun (congrArg DFunLike.coe heq) ⟨i, hi5⟩
          rw [← rotFn_eq_conj (show 0 < 5 by omega) r1 (mkP5 t1),
              ← rotFn_eq_conj (show 0 < 5 by omega) r2 (mkP5 t2)] at hi'
          rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
          exact (congrArg Fin.val hi').symm
        rw [list_ofFn_rotFn (by omega), list_ofFn_rotFn (by omega), hrep5_eq, hrep5_eq] at hl
        have hm := congrArg (minRotList 5) hl
        rw [hmin5, hmin5] at hm
        exact hrep5_inj t1 t2 hm
      have hunion5 : (Finset.univ : Finset (Fin 28)).biUnion orb = Finset.univ := by
        rw [← himg]
        ext π
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, orb, Prod.exists]
      have hsum_orb : threeSum (finRotate 5) a b c = ∑ t : Fin 28, ((orb t).card : ℤ) * val t := by
        rw [threeSum, ← hunion5, Finset.sum_biUnion hdisj5]
        refine Finset.sum_congr rfl fun t _ => ?_
        trans ∑ _π ∈ orb t, val t
        · refine Finset.sum_congr rfl fun π hπ => ?_
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hπ
          obtain ⟨hc1, hc2, hc3⟩ := hconst_orb t r
          simp only [val, hc1, hc2, hc3]
        · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_orb : ∀ t : Fin 28, (orb t).card =
          ((Finset.univ : Finset (Fin 5)).image (fun r => rotList 5 r.val (rep t))).card := by
        intro t
        refine Finset.card_bij (fun π _ => (List.ofFn π).map Fin.val) ?_ ?_ ?_
        · intro π hπ
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hπ
          refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩
          rw [← hrep5_eq t, ← list_ofFn_rotFn (show 0 < 5 by omega) r (mkP5 t)]
          apply List.ext_getElem (by simp)
          intro i hi _
          have hi5 : i < 5 := by simpa using hi
          rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
          exact congrArg Fin.val (rotFn_eq_conj (show 0 < 5 by omega) r (mkP5 t) ⟨i, hi5⟩)
        · intro π₁ _ π₂ _ heq
          ext i
          have hi_eq := congrArg (fun l => l.getD i.val 0) heq
          rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getD_eq_getElem _ _ (by simp [i.isLt])] at hi_eq
          simp only [List.getElem_map, List.getElem_ofFn, Fin.eta] at hi_eq
          exact hi_eq
        · intro l hl
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hl
          refine ⟨conj5 (t, r), Finset.mem_image_of_mem (fun r => conj5 (t, r)) (Finset.mem_univ r), ?_⟩
          rw [← hrep5_eq t, ← list_ofFn_rotFn (show 0 < 5 by omega) r (mkP5 t)]
          apply List.ext_getElem (by simp)
          intro i hi _
          have hi5 : i < 5 := by simpa using hi
          rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
          exact congrArg Fin.val (rotFn_eq_conj (show 0 < 5 by omega) r (mkP5 t) ⟨i, hi5⟩).symm
      let mon5 : ℕ × ℕ × ℕ → ℤ := fun tr => a ^ tr.1 * b ^ tr.2.1 * c ^ tr.2.2
      rw [hsum_orb]
      have hrew5 : ∑ t : Fin 28, ((orb t).card : ℤ) * val t =
          ∑ t : Fin 28, (os5 t : ℤ) * mon5 (tr5 t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hcard_orb t]; dsimp only [os5, val, mon5, tr5]
        rw [← cycFast_eq_cyc, ← cycFast_eq_cyc, ← cycFast_eq_cyc]
        have hf1 : (fun i => (mkP5 t * finRotate 5) i) = fun i => mkP5 t (fr5 i) := by
          funext i; rw [Perm.mul_apply, hfr5_eq]
        have hf2 : (fun i => (mkP5 t * (finRotate 5)⁻¹) i) = fun i => mkP5 t (fr5i i) := by
          funext i; rw [Perm.mul_apply, hfr5i_eq]
        rw [show (⇑(mkP5 t * finRotate 5)) = fun i => mkP5 t (fr5 i) from hf1,
            show (⇑(mkP5 t * (finRotate 5)⁻¹)) = fun i => mkP5 t (fr5i i) from hf2]
      rw [hrew5, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := trips5)
        (g := tr5) (fun t _ => hmem5 t)]
      have hfib5 : ∀ tr ∈ trips5,
          ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => tr5 t = tr), (os5 t : ℤ) * mon5 (tr5 t) =
            (wt5 tr : ℤ) * mon5 tr := by
        intro tr _
        trans ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => tr5 t = tr), (os5 t : ℤ) * mon5 tr
        · exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        · rw [← Finset.sum_mul, ← Nat.cast_sum]; rfl
      rw [Finset.sum_congr rfl hfib5]
      have hsum_t5 : ∀ g : ℕ × ℕ × ℕ → ℤ,
          ∑ tr ∈ trips5, g tr =
            g (1, 1, 1) + g (1, 1, 3) + g (1, 1, 5) + g (1, 3, 1) + g (1, 3, 3) + g (1, 5, 1) +
            g (2, 2, 2) + g (2, 2, 4) + g (2, 4, 2) + g (3, 1, 1) + g (3, 1, 3) + g (3, 3, 1) +
            g (3, 3, 3) + g (4, 2, 2) + g (5, 1, 1) := by
        intro g; dsimp only [trips5]
        repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]; ring
      rw [hsum_t5, hwt5.1, hwt5.2.1, hwt5.2.2.1, hwt5.2.2.2.1, hwt5.2.2.2.2.1,
        hwt5.2.2.2.2.2.1, hwt5.2.2.2.2.2.2.1, hwt5.2.2.2.2.2.2.2.1,
        hwt5.2.2.2.2.2.2.2.2.1, hwt5.2.2.2.2.2.2.2.2.2.1, hwt5.2.2.2.2.2.2.2.2.2.2.1,
        hwt5.2.2.2.2.2.2.2.2.2.2.2.1, hwt5.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hwt5.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hwt5.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      dsimp only [mon5]; push_cast; ring
    rw [hsum5 n₁ n₂ n₃, hsum5 n₂ n₁ n₃]; ring
  exact ⟨hk1, hk2, hk3, hk4, hk5⟩

private lemma part8_k7_asym :
    ∃ n₁ n₂ n₃ : ℤ,
      threeSum (finRotate 7) n₁ n₂ n₃ ≠ threeSum (finRotate 7) n₂ n₁ n₃ := by
  let ξ := finRotate 7
  -- Count A = {π ∈ S_7 | cyc π = 5 ∧ cyc (π * ξ) = 1 ∧ cyc (π * ξ⁻¹) = 1} = 35
  -- and B = {σ ∈ S_7 | cyc σ = 5 ∧ cyc (σ * ξ⁻¹) = 1 ∧ cyc (σ * ξ⁻²) = 1} = 28!
  let A : Finset (Perm (Fin 7)) := Finset.univ.filter fun π =>
    cyc π = 5 ∧ cyc (π * ξ) = 1 ∧ cyc (π * ξ⁻¹) = 1
  let B : Finset (Perm (Fin 7)) := Finset.univ.filter fun π =>
    cyc π = 1 ∧ cyc (π * ξ) = 5 ∧ cyc (π * ξ⁻¹) = 1
  let B' : Finset (Perm (Fin 7)) := Finset.univ.filter fun σ =>
    cyc σ = 5 ∧ cyc (σ * ξ⁻¹) = 1 ∧ cyc (σ * (ξ⁻¹ * ξ⁻¹)) = 1
  have hB_card : B.card = B'.card := by
    refine Finset.card_bij (fun π _ => π * ξ) ?_ ?_ ?_
    · intro π hπ
      simp only [B, B', Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨hπ.2.1, ?_, ?_⟩
      · simpa [show π * ξ * ξ⁻¹ = π by group] using hπ.1
      · simpa [show π * ξ * (ξ⁻¹ * ξ⁻¹) = π * ξ⁻¹ by group] using hπ.2.2
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * ξ⁻¹, ?_, by group⟩
      simp only [B, B', Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨hσ.2.1, by simpa [show σ * ξ⁻¹ * ξ = σ by group] using hσ.1,
        by simpa [show σ * ξ⁻¹ * ξ⁻¹ = σ * (ξ⁻¹ * ξ⁻¹) by group] using hσ.2.2⟩
  -- Build the 25 Z/7Z-orbit representatives of {σ ∈ S_7 | cyc σ = 5}.

  let conj7 : Fin 25 × Fin 7 → Perm (Fin 7) :=
    fun ⟨t, r⟩ => (ξ ^ r.val) * mkP7 t * (ξ ^ r.val)⁻¹
  let C5 : Finset (Perm (Fin 7)) := Finset.univ.filter fun σ => cyc σ = 5
  have hrep7_cyc5 : ∀ t : Fin 25, cycFast 7 (mkP7 t) = 5 := by decide
  have hsub : (Finset.univ : Finset (Fin 25 × Fin 7)).image conj7 ⊆ C5 := by
    intro σ hσ
    obtain ⟨⟨t, r⟩, _, rfl⟩ := Finset.mem_image.mp hσ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [conj7]
    rw [cyc_conj, ← cycFast_eq_cyc]
    exact hrep7_cyc5 t
  have hmin7 : ∀ (t : Fin 25) (r : Fin 7), minRotList 7 (rotList 7 r.val (rep7 t)) = rep7 t := by
    decide
  have hrep7_inj : ∀ t1 t2 : Fin 25, rep7 t1 = rep7 t2 → t1 = t2 := by decide
  have hrep7_eq : ∀ t : Fin 25, (List.ofFn (mkP7 t)).map Fin.val = rep7 t := by decide
  have hfree7 : ∀ (t : Fin 25) (d : Fin 7), rotList 7 d.val (rep7 t) = rep7 t → d = 0 := by decide
  have hinj7 : Function.Injective conj7 := by
    intro ⟨t1, r1⟩ ⟨t2, r2⟩ h
    have hl : (List.ofFn (rotFn 7 r1 (mkP7 t1))).map Fin.val =
        (List.ofFn (rotFn 7 r2 (mkP7 t2))).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi7 : i < 7 := by simpa using hi
      have hi' := congrFun (congrArg DFunLike.coe h) ⟨i, hi7⟩
      rw [← rotFn_eq_conj (show 0 < 7 by omega) r1 (mkP7 t1),
          ← rotFn_eq_conj (show 0 < 7 by omega) r2 (mkP7 t2)] at hi'
      simpa only [List.getElem_map, List.getElem_ofFn] using congrArg Fin.val hi'
    rw [list_ofFn_rotFn (by omega), list_ofFn_rotFn (by omega), hrep7_eq, hrep7_eq] at hl
    have ht : t1 = t2 := hrep7_inj t1 t2 (by
      have hm := congrArg (minRotList 7) hl
      rwa [hmin7, hmin7] at hm)
    subst ht
    have hconj_eq : conj7 (t1, r1 - r2) = mkP7 t1 := by
      have hpow_sub : ξ ^ (r1 - r2).val = (ξ ^ r2.val)⁻¹ * ξ ^ r1.val := by
        have hord7 : ξ ^ 7 = 1 := by
          have hc7 : ξ.IsCycle := isCycle_finRotate_of_le (by omega)
          have hord : orderOf ξ = 7 := by
            rw [hc7.orderOf, support_finRotate_of_le (by omega), Finset.card_univ, Fintype.card_fin]
          have h7 : ξ ^ orderOf ξ = 1 := pow_orderOf_eq_one ξ
          rwa [hord] at h7
        have hsum : (r2.val + (r1 - r2).val) % 7 = r1.val := by
          simp [Fin.val_sub]; have := r1.isLt; have := r2.isLt; omega
        have hmul : ξ ^ r2.val * ξ ^ (r1 - r2).val = ξ ^ r1.val := by
          rw [← pow_add, ← Nat.div_add_mod (r2.val + (r1 - r2).val) 7, pow_add, pow_mul, hord7,
            one_pow, one_mul, hsum]
        exact eq_inv_mul_of_mul_eq hmul
      have hpow_sub_inv : (ξ ^ (r1 - r2).val)⁻¹ = (ξ ^ r1.val)⁻¹ * ξ ^ r2.val := by
        rw [hpow_sub]; group
      have h' : ξ ^ r1.val * mkP7 t1 * (ξ ^ r1.val)⁻¹ = ξ ^ r2.val * mkP7 t1 * (ξ ^ r2.val)⁻¹ := h
      simp only [conj7, hpow_sub]
      calc (ξ ^ r2.val)⁻¹ * ξ ^ r1.val * mkP7 t1 * ((ξ ^ r1.val)⁻¹ * ξ ^ r2.val)
          = (ξ ^ r2.val)⁻¹ * (ξ ^ r1.val * mkP7 t1 * (ξ ^ r1.val)⁻¹) * ξ ^ r2.val := by group
        _ = (ξ ^ r2.val)⁻¹ * (ξ ^ r2.val * mkP7 t1 * (ξ ^ r2.val)⁻¹) * ξ ^ r2.val := by rw [h']
        _ = mkP7 t1 := by group
    have hr_list : rotList 7 (r1 - r2).val (rep7 t1) = rep7 t1 := by
      rw [← hrep7_eq t1, ← list_ofFn_rotFn (by omega) (r1 - r2) (mkP7 t1)]
      apply List.ext_getElem (by simp)
      intro i hi _
      have hi7 : i < 7 := by simpa using hi
      have hi' := congrFun (congrArg DFunLike.coe hconj_eq) ⟨i, hi7⟩
      rw [← rotFn_eq_conj (show 0 < 7 by omega) (r1 - r2) (mkP7 t1)] at hi'
      simpa only [List.getElem_map, List.getElem_ofFn] using congrArg Fin.val hi'
    have hr0 : r1 - r2 = 0 := hfree7 t1 (r1 - r2) hr_list
    exact Prod.ext rfl (sub_eq_zero.mp hr0)
  have hC5_le : C5.card ≤ 175 := by
    -- Every σ ∈ C5 has cycleType ∈ {{3}, {2, 2}}, bounded by 70 + 105 = 175!
    let S3 : Finset (Perm (Fin 7)) :=
      ((Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)).filter
        (fun p => p.1 < p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 ≠ p.2.2)).image
        (fun p => swap p.1 p.2.1 * swap p.2.1 p.2.2)
    let S22 : Finset (Perm (Fin 7)) :=
      ((Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)).filter
        (fun p => p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ p.1 < p.2.2.1 ∧
          p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2)).image
        (fun p => swap p.1 p.2.1 * swap p.2.2.1 p.2.2.2)
    have hcover : C5 ⊆ S3 ∪ S22 := by
      intro σ hσ
      simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hge2 : ∀ m ∈ σ.cycleType, 2 ≤ m := fun m hm => Perm.two_le_of_mem_cycleType hm
      have hsum_sub : (σ.cycleType.map (fun m => m - 1)).sum = 2 := by
        have h1 := Perm.sum_cycleType σ
        have h2 := cyc_eq_add_sub_support σ
        have h3 : (σ.cycleType.map (fun m => m - 1)).sum + Multiset.card σ.cycleType =
            σ.cycleType.sum :=
          sum_sub_one_add_card σ.cycleType (fun m hm => le_trans (by omega) (hge2 m hm))
        have hle := card_support_add_card_fixed σ
        omega
      -- Only multisets of elements ≥ 2 with ∑ (m - 1) = 2 are {3} and {2, 2}
      have hct : σ.cycleType = {3} ∨ σ.cycleType = {2, 2} := by
        cases hcard : Multiset.card σ.cycleType with
        | zero =>
            rw [Multiset.card_eq_zero.mp hcard] at hsum_sub; simp at hsum_sub
        | succ c =>
            cases c with
            | zero =>
                left
                obtain ⟨m, hm⟩ := Multiset.card_eq_one.mp hcard
                rw [hm] at hsum_sub hge2
                have hm3 : m = 3 := by simp at hsum_sub; have := hge2 m (by simp); omega
                rw [hm, hm3]
            | succ c' =>
                cases c' with
                | zero =>
                    right
                    have hc2 : Multiset.card σ.cycleType = 2 := hcard
                    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc2
                    rw [hab] at hsum_sub hge2
                    have hmap : (({a, b} : Multiset ℕ).map (fun m => m - 1)).sum = (a - 1) + (b - 1) := by
                      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
                          Multiset.map_singleton, Multiset.sum_singleton]
                    rw [hmap] at hsum_sub
                    have ha := hge2 a (by simp)
                    have hb := hge2 b (by simp)
                    have ha2 : a = 2 := by omega
                    have hb2 : b = 2 := by omega
                    rw [hab, ha2, hb2]
                | succ c'' =>
                    exfalso
                    have hge_c : Multiset.card σ.cycleType ≤ (σ.cycleType.map (fun m => m - 1)).sum :=
                      card_le_sum_sub_one σ.cycleType hge2
                    omega
      rw [Finset.mem_union]
      rcases hct with h3 | h22
      · left
        have hcyc3 : σ.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [h3]; simp)
        have hsupp3 : σ.support.card = 3 := by rw [← Perm.sum_cycleType, h3]; simp
        obtain ⟨x, hx⟩ := hcyc3.nonempty_support
        -- Rotate the 3-cycle {x, σ x, σ² x} so its minimum element is first!
        let a := min x (min (σ x) (σ (σ x)))
        have ha_mem : a ∈ σ.support := by
          simp only [a]
          rcases min_choice x (min (σ x) (σ (σ x))) with h | h
          · rw [h]; exact hx
          · rw [h]; rcases min_choice (σ x) (σ (σ x)) with h' | h'
            · rw [h']; exact Perm.apply_mem_support.mpr hx
            · rw [h']; exact Perm.apply_mem_support.mpr (Perm.apply_mem_support.mpr hx)
        let b := σ a
        let c := σ (σ a)
        have hab : a ≠ b := (Perm.mem_support.mp ha_mem).symm
        have hbc : b ≠ c := fun h => hab (σ.injective h)
        have h3cyc : σ c = a := by
          have hord : orderOf σ = 3 := by rw [hcyc3.orderOf, hsupp3]
          have : (σ ^ 3) a = a := by rw [← hord, pow_orderOf_eq_one]; rfl
          simpa [b, c, pow_succ', Perm.mul_apply] using this
        have hca : c ≠ a := fun h => hab (by rw [← h3cyc, h])
        have hσ_eq : σ = swap a b * swap b c := by
          ext z
          by_cases hza : z = a
          · subst hza; simp [Perm.mul_apply, swap_apply_of_ne_of_ne hab hca.symm, b]
          · by_cases hzb : z = b
            · subst hzb; exact congrArg Fin.val (show σ b = (swap a b * swap b c) b by rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hca hbc.symm])
            · by_cases hzc : z = c
              · subst hzc; simp [Perm.mul_apply, swap_apply_right, h3cyc]
              · have hnot : z ∉ σ.support := by
                  have hsub3 : ({a, b, c} : Finset (Fin 7)) ⊆ σ.support := by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl | rfl
                    · exact ha_mem
                    · exact Perm.apply_mem_support.mpr ha_mem
                    · exact Perm.apply_mem_support.mpr (Perm.apply_mem_support.mpr ha_mem)
                  have heq3 : ({a, b, c} : Finset (Fin 7)) = σ.support :=
                    Finset.eq_of_subset_of_card_le hsub3 (by
                      rw [hsupp3, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
                        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton])
                  rw [← heq3]; simp [hza, hzb, hzc]
                have hzfix : σ z = z := by
                  by_contra hn; exact hnot (Perm.mem_support.mpr hn)
                simp [Perm.mul_apply, swap_apply_of_ne_of_ne hzb hzc,
                  swap_apply_of_ne_of_ne hza hzb, hzfix]
        have ha_le : a < b ∧ a < c := by
          have : a ≤ x ∧ a ≤ σ x ∧ a ≤ σ (σ x) :=
            ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
             (min_le_right _ _).trans (min_le_right _ _)⟩
          have heq_set : ∀ w ∈ ({x, σ x, σ (σ x)} : Finset (Fin 7)), a ≤ w := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact this.1
            · exact this.2.1
            · exact this.2.2
          have hmem3 : ∀ w ∈ σ.support, w ∈ ({x, σ x, σ (σ x)} : Finset (Fin 7)) := by
            have hord : orderOf σ = 3 := by rw [hcyc3.orderOf, hsupp3]
            have hx3 : σ (σ (σ x)) = x := by
              have : (σ ^ 3) x = x := by rw [← hord, pow_orderOf_eq_one]; rfl
              simpa [pow_succ', Perm.mul_apply] using this
            have hx_ne : x ≠ σ x := (Perm.mem_support.mp hx).symm
            have hxx2 : σ x ≠ σ (σ x) := fun h => hx_ne (σ.injective h)
            have hx2x : σ (σ x) ≠ x := fun h => hx_ne (hx3.symm.trans (congrArg σ h))
            have hsub3 : ({x, σ x, σ (σ x)} : Finset (Fin 7)) ⊆ σ.support := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact hx
              · exact Perm.apply_mem_support.mpr hx
              · exact Perm.apply_mem_support.mpr (Perm.apply_mem_support.mpr hx)
            have heq3 := Finset.eq_of_subset_of_card_le hsub3 (by
              rw [hsupp3, Finset.card_insert_of_notMem (by simp [hx_ne, hx2x.symm]),
                Finset.card_insert_of_notMem (by simp [hxx2]), Finset.card_singleton])
            intro w hw; rwa [heq3]
          exact ⟨lt_of_le_of_ne (heq_set b (hmem3 b (Perm.apply_mem_support.mpr ha_mem))) hab,
            lt_of_le_of_ne (heq_set c (hmem3 c (Perm.apply_mem_support.mpr (Perm.apply_mem_support.mpr ha_mem)))) hca.symm⟩
        exact Finset.mem_image.mpr ⟨(a, b, c), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ha_le.1, ha_le.2, hbc⟩, hσ_eq.symm⟩
      · right
        have hcf_card : σ.cycleFactorsFinset.card = 2 := by
          have := congrArg Multiset.card h22
          rw [Perm.cycleType_def, Multiset.card_map, Finset.card_val] at this
          simpa using this
        obtain ⟨c1, c2, hcne, hcf⟩ := Finset.card_eq_two.mp hcf_card
        have hm1 : c1 ∈ σ.cycleFactorsFinset := by rw [hcf]; simp
        have hm2 : c2 ∈ σ.cycleFactorsFinset := by rw [hcf]; simp
        have hdisj : Perm.Disjoint c1 c2 := σ.cycleFactorsFinset_pairwise_disjoint hm1 hm2 hcne
        have hσ_mul : σ = c1 * c2 := by
          have hcomm_s : (σ.cycleFactorsFinset : Set (Perm (Fin 7))).Pairwise (Function.onFun Commute id) :=
            fun a ha b hb hab => (σ.cycleFactorsFinset_pairwise_disjoint ha hb hab).commute
          have hnc : σ.cycleFactorsFinset.noncommProd id hcomm_s = σ :=
            σ.cycleFactorsFinset_noncommProd _
          have hmem_not : c1 ∉ ({c2} : Finset (Perm (Fin 7))) := by simp [hcne]
          have hcomm_pair : ((insert c1 {c2} : Finset (Perm (Fin 7))) : Set (Perm (Fin 7))).Pairwise
              (Function.onFun Commute id) := by
            intro a ha b hb hab
            have ha' : a ∈ σ.cycleFactorsFinset := by rw [hcf]; exact ha
            have hb' : b ∈ σ.cycleFactorsFinset := by rw [hcf]; exact hb
            exact hcomm_s ha' hb' hab
          have heq_nc : σ.cycleFactorsFinset.noncommProd id hcomm_s =
              (insert c1 {c2} : Finset (Perm (Fin 7))).noncommProd id hcomm_pair := by
            have : ∀ (s₁ s₂ : Finset (Perm (Fin 7)))
                (h1 : (s₁ : Set (Perm (Fin 7))).Pairwise (Function.onFun Commute id))
                (h2 : (s₂ : Set (Perm (Fin 7))).Pairwise (Function.onFun Commute id)),
                s₁ = s₂ → s₁.noncommProd id h1 = s₂.noncommProd id h2 := by
              rintro s₁ _ h1 h2 rfl; rfl
            exact this _ _ hcomm_s hcomm_pair hcf
          rw [← hnc, heq_nc, Finset.noncommProd_insert_of_notMem _ _ _ _ hmem_not,
              Finset.noncommProd_singleton]; rfl
        have hsz : c1.support.card = 2 ∧ c2.support.card = 2 := by
          have hpair : σ.cycleType = {c1.support.card, c2.support.card} := by
            rw [Perm.cycleType_def, hcf, Finset.insert_val_of_notMem (by simp [hcne])]
            simp [Multiset.map_cons]
          have h1m : c1.support.card ∈ ({2, 2} : Multiset ℕ) := by
            rw [← h22, hpair]; exact Multiset.mem_cons_self _ _
          have h2m : c2.support.card ∈ ({2, 2} : Multiset ℕ) := by
            rw [← h22, hpair]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
          have h1e : c1.support.card = 2 := by simpa using h1m
          have h2e : c2.support.card = 2 := by simpa using h2m
          exact ⟨h1e, h2e⟩
        have hc1_sw : ∃ a b : Fin 7, a < b ∧ c1 = swap a b := by
          have hc1c := (Perm.mem_cycleFactorsFinset_iff.mp hm1).1
          obtain ⟨x, hx⟩ := hc1c.nonempty_support
          let y := c1 x
          have hxy : x ≠ y := (Perm.mem_support.mp hx).symm
          have hc1_eq : c1 = swap x y := by
            have hord : orderOf c1 = 2 := by rw [hc1c.orderOf, hsz.1]
            have hcy : c1 y = x := by
              have : (c1 ^ 2) x = x := by rw [← hord, pow_orderOf_eq_one]; rfl
              simpa [y, sq, Perm.mul_apply] using this
            ext z
            by_cases hzx : z = x
            · subst hzx; simp [y]
            · by_cases hzy : z = y
              · subst hzy; simp [hcy]
              · have hnot : z ∉ c1.support := by
                  have hsub2 : ({x, y} : Finset (Fin 7)) ⊆ c1.support := by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl
                    · exact hx
                    · exact Perm.apply_mem_support.mpr hx
                  have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by
                    rw [hsz.1, Finset.card_pair hxy])
                  rw [← heq2]; simp [hzx, hzy]
                have hfz : c1 z = z := by by_contra hn; exact hnot (Perm.mem_support.mpr hn)
                simp [swap_apply_of_ne_of_ne hzx hzy, hfz]
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · exact ⟨x, y, hlt, hc1_eq⟩
          · exact ⟨y, x, hgt, hc1_eq.trans (swap_comm x y)⟩
        have hc2_sw : ∃ c d : Fin 7, c < d ∧ c2 = swap c d := by
          have hc2c := (Perm.mem_cycleFactorsFinset_iff.mp hm2).1
          obtain ⟨x, hx⟩ := hc2c.nonempty_support
          let y := c2 x
          have hxy : x ≠ y := (Perm.mem_support.mp hx).symm
          have hc2_eq : c2 = swap x y := by
            have hord : orderOf c2 = 2 := by rw [hc2c.orderOf, hsz.2]
            have hcy : c2 y = x := by
              have : (c2 ^ 2) x = x := by rw [← hord, pow_orderOf_eq_one]; rfl
              simpa [y, sq, Perm.mul_apply] using this
            ext z
            by_cases hzx : z = x
            · subst hzx; simp [y]
            · by_cases hzy : z = y
              · subst hzy; simp [hcy]
              · have hnot : z ∉ c2.support := by
                  have hsub2 : ({x, y} : Finset (Fin 7)) ⊆ c2.support := by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl
                    · exact hx
                    · exact Perm.apply_mem_support.mpr hx
                  have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by
                    rw [hsz.2, Finset.card_pair hxy])
                  rw [← heq2]; simp [hzx, hzy]
                have hfz : c2 z = z := by by_contra hn; exact hnot (Perm.mem_support.mpr hn)
                simp [swap_apply_of_ne_of_ne hzx hzy, hfz]
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · exact ⟨x, y, hlt, hc2_eq⟩
          · exact ⟨y, x, hgt, hc2_eq.trans (swap_comm x y)⟩
        obtain ⟨a, b, hab, rfl⟩ := hc1_sw
        obtain ⟨c, d, hcd, rfl⟩ := hc2_sw
        have hsd : Disjoint (swap a b).support (swap c d).support :=
          Perm.disjoint_iff_disjoint_support.mp hdisj
        have ha_s : a ∈ (swap a b).support := Perm.mem_support.mpr (by rw [swap_apply_left]; exact hab.ne.symm)
        have hb_s : b ∈ (swap a b).support := Perm.mem_support.mpr (by rw [swap_apply_right]; exact hab.ne)
        have hc_s : c ∈ (swap c d).support := Perm.mem_support.mpr (by rw [swap_apply_left]; exact hcd.ne.symm)
        have hd_s : d ∈ (swap c d).support := Perm.mem_support.mpr (by rw [swap_apply_right]; exact hcd.ne)
        have hne_ac : a ≠ c := fun h => Finset.disjoint_left.mp hsd ha_s (h ▸ hc_s)
        have hne_bc : b ≠ c := fun h => Finset.disjoint_left.mp hsd hb_s (h ▸ hc_s)
        have hne_bd : b ≠ d := fun h => Finset.disjoint_left.mp hsd hb_s (h ▸ hd_s)
        have hne_ad : a ≠ d := fun h => Finset.disjoint_left.mp hsd ha_s (h ▸ hd_s)
        rcases lt_or_gt_of_ne hne_ac with hac | hca
        · exact Finset.mem_image.mpr ⟨(a, b, c, d), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hab, hcd, hac, hne_bc, hne_bd⟩, hσ_mul.symm⟩
        · exact Finset.mem_image.mpr ⟨(c, d, a, b), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hcd, hab, hca, hne_ad.symm, hne_bd.symm⟩,
            by rw [hσ_mul, hdisj.commute.eq]⟩
    calc C5.card ≤ (S3 ∪ S22).card := Finset.card_le_card hcover
      _ ≤ S3.card + S22.card := Finset.card_union_le _ _
      _ ≤ ((Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)).filter
            (fun p => p.1 < p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 ≠ p.2.2)).card +
          ((Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)).filter
            (fun p => p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ p.1 < p.2.2.1 ∧
              p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 175 := by
          have hcS3 : ((Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)).filter
              (fun p => p.1 < p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 ≠ p.2.2)).card = 70 := by
            have hbi : (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)).filter
                (fun p => p.1 < p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 ≠ p.2.2) =
                ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun ab => ab.1 < ab.2)).biUnion (fun ab =>
                  ((Finset.univ : Finset (Fin 7)).filter
                    (fun c => ab.1 < c ∧ ab.2 ≠ c)).image (fun c => (ab.1, ab.2, c))) := by
              ext ⟨a, b, c⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨hab, hac, hbc⟩; exact ⟨(a, b), hab, c, ⟨hac, hbc⟩, rfl, rfl, rfl⟩
              · rintro ⟨⟨a', b'⟩, hab, c', ⟨hac, hbc⟩, rfl, rfl, rfl⟩; exact ⟨hab, hac, hbc⟩
            rw [hbi, Finset.card_biUnion]
            · trans ∑ ab ∈ (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun ab => ab.1 < ab.2),
                  ((Finset.univ : Finset (Fin 7)).filter (fun c => ab.1 < c ∧ ab.2 ≠ c)).card
              · refine Finset.sum_congr rfl fun ab _ =>
                  Finset.card_image_of_injective _ (fun c1 c2 hc => by simpa using hc)
              · decide
            · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ hne
              refine Finset.disjoint_left.mpr fun ⟨a, b, c⟩ h1 h2 => hne ?_
              simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
              rcases h1 with ⟨_, _, rfl, rfl, _⟩; rcases h2 with ⟨_, _, ha, hb, _⟩
              exact Prod.ext ha.symm hb.symm
          have hcS22 : ((Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)).filter
              (fun p => p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ p.1 < p.2.2.1 ∧
                p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2)).card = 105 := by
            let F := fun (a c : Fin 7) => ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
              (fun bd => a < bd.1 ∧ c < bd.2 ∧ bd.1 ≠ c ∧ bd.1 ≠ bd.2)).image
              (fun bd => (a, bd.1, c, bd.2))
            have hbi : (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)).filter
                (fun p => p.1 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ p.1 < p.2.2.1 ∧
                  p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2) =
                ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun ac => ac.1 < ac.2)).biUnion
                  (fun ac => F ac.1 ac.2) := by
              ext ⟨a, b, c, d⟩
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨hab, hcd, hac, hbc, hbd⟩
                exact ⟨(a, c), hac, (b, d), ⟨hab, hcd, hbc, hbd⟩, rfl, rfl, rfl, rfl⟩
              · rintro ⟨⟨a', c'⟩, hac, ⟨b', d'⟩, ⟨hab, hcd, hbc, hbd⟩, rfl, rfl, rfl, rfl⟩
                exact ⟨hab, hcd, hac, hbc, hbd⟩
            rw [hbi, Finset.card_biUnion]
            · trans ∑ ac ∈ (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun ac => ac.1 < ac.2),
                  ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
                    (fun bd => ac.1 < bd.1 ∧ ac.2 < bd.2 ∧ bd.1 ≠ ac.2 ∧ bd.1 ≠ bd.2)).card
              · refine Finset.sum_congr rfl fun ac _ =>
                  Finset.card_image_of_injective _ (fun x y hxy => by
                    simp only [Prod.mk.injEq] at hxy; exact Prod.ext hxy.2.1 hxy.2.2.2)
              · have hinner : ∀ ac : Fin 7 × Fin 7, ac.1 < ac.2 →
                    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
                      (fun bd => ac.1 < bd.1 ∧ ac.2 < bd.2 ∧ bd.1 ≠ ac.2 ∧ bd.1 ≠ bd.2)).card =
                    (6 - ac.2.val) * (4 - ac.1.val) := by
                  intro ⟨a, c⟩ hac
                  have hbd_bi : (Finset.univ : Finset (Fin 7 × Fin 7)).filter
                      (fun bd => a < bd.1 ∧ c < bd.2 ∧ bd.1 ≠ c ∧ bd.1 ≠ bd.2) =
                      ((Finset.univ : Finset (Fin 7)).filter (fun b => a < b ∧ b ≠ c)).biUnion
                        (fun b => ((Finset.univ : Finset (Fin 7)).filter
                          (fun d => c < d ∧ b ≠ d)).image (fun d => (b, d))) := by
                    ext ⟨b, d⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                      Finset.mem_image, Prod.mk.injEq]
                    constructor
                    · rintro ⟨hab, hcd, hbc, hbd⟩; exact ⟨b, ⟨hab, hbc⟩, d, ⟨hcd, hbd⟩, rfl, rfl⟩
                    · rintro ⟨b', ⟨hab, hbc⟩, d', ⟨hcd, hbd⟩, rfl, rfl⟩; exact ⟨hab, hcd, hbc, hbd⟩
                  rw [hbd_bi, Finset.card_biUnion]
                  · trans ∑ b ∈ (Finset.univ : Finset (Fin 7)).filter (fun b => a < b ∧ b ≠ c),
                        ((Finset.univ : Finset (Fin 7)).filter (fun d => c < d ∧ b ≠ d)).card
                    · refine Finset.sum_congr rfl fun b _ =>
                        Finset.card_image_of_injective _ (fun d1 d2 hd => by simpa using hd)
                    · revert a c hac; decide
                  · intro b1 _ b2 _ hne
                    refine Finset.disjoint_left.mpr fun ⟨b, d⟩ h1 h2 => hne ?_
                    simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
                    rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, hb, _⟩; exact hb.symm
                rw [Finset.sum_congr rfl (fun ac hac => hinner ac (Finset.mem_filter.mp hac).2)]
                decide
            · intro ⟨a1, c1⟩ _ ⟨a2, c2⟩ _ hne
              refine Finset.disjoint_left.mpr fun ⟨a, b, c, d⟩ h1 h2 => hne ?_
              simp only [F, Finset.mem_image, Prod.mk.injEq] at h1 h2
              rcases h1 with ⟨_, _, rfl, _, rfl, _⟩
              rcases h2 with ⟨_, _, h1a, _, h2c, _⟩
              exact Prod.ext h1a.symm h2c.symm
          rw [hcS3, hcS22]
  have hC5_eq : (Finset.univ : Finset (Fin 25 × Fin 7)).image conj7 = C5 :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj7, Finset.card_univ]; simp; exact hC5_le)
  have hcomm_ξ : ∀ (r : Fin 7), (ξ ^ r.val) * ξ = ξ * (ξ ^ r.val) := fun r => by
    rw [← pow_succ, ← pow_succ']
  have hcomm_ξi : ∀ (r : Fin 7), (ξ ^ r.val)⁻¹ * ξ⁻¹ = ξ⁻¹ * (ξ ^ r.val)⁻¹ := fun r => by
    have hc := hcomm_ξ r
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← eq_mul_inv_iff_mul_eq]
    have : ξ * (ξ ^ r.val) * ξ⁻¹ = ξ ^ r.val := by rw [← hc]; group
    rw [← this]; group
  have hcard_A : A.card = 35 := by
    have hA_eq : A = ((Finset.univ : Finset (Fin 25 × Fin 7)).filter
        (fun p => cyc (mkP7 p.1 * ξ) = 1 ∧ cyc (mkP7 p.1 * ξ⁻¹) = 1)).image conj7 := by
      ext σ; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hc5, h1, h2⟩
        have hmem : σ ∈ (Finset.univ : Finset (Fin 25 × Fin 7)).image conj7 := by
          rw [hC5_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc5⟩
        obtain ⟨⟨t, r⟩, _, rfl⟩ := Finset.mem_image.mp hmem
        refine ⟨(t, r), ?_, rfl⟩
        have h1' : cyc (conj7 (t, r) * ξ) = cyc (mkP7 t * ξ) := by
          have : (ξ ^ r.val)⁻¹ * ξ = ξ * (ξ ^ r.val)⁻¹ := by
            rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hcomm_ξ r, ← mul_assoc, inv_mul_cancel, one_mul]
          rw [show conj7 (t, r) * ξ = (ξ ^ r.val) * (mkP7 t * ξ) * (ξ ^ r.val)⁻¹ by
            simp only [conj7]
            calc ξ ^ r.val * mkP7 t * (ξ ^ r.val)⁻¹ * ξ
                = ξ ^ r.val * mkP7 t * ((ξ ^ r.val)⁻¹ * ξ) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ * (ξ ^ r.val)⁻¹) := by rw [this]
              _ = ξ ^ r.val * (mkP7 t * ξ) * (ξ ^ r.val)⁻¹ := by group, cyc_conj]
        have h2' : cyc (conj7 (t, r) * ξ⁻¹) = cyc (mkP7 t * ξ⁻¹) := by
          rw [show conj7 (t, r) * ξ⁻¹ = (ξ ^ r.val) * (mkP7 t * ξ⁻¹) * (ξ ^ r.val)⁻¹ by
            simp only [conj7]
            calc ξ ^ r.val * mkP7 t * (ξ ^ r.val)⁻¹ * ξ⁻¹
                = ξ ^ r.val * mkP7 t * ((ξ ^ r.val)⁻¹ * ξ⁻¹) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * (ξ ^ r.val)⁻¹) := by rw [hcomm_ξi r]
              _ = ξ ^ r.val * (mkP7 t * ξ⁻¹) * (ξ ^ r.val)⁻¹ := by group, cyc_conj]
        exact ⟨h1'.symm.trans h1, h2'.symm.trans h2⟩
      · rintro ⟨⟨t, r⟩, ⟨h1, h2⟩, rfl⟩
        have hc5 : cyc (conj7 (t, r)) = 5 := by
          dsimp only [conj7]; rw [cyc_conj, ← cycFast_eq_cyc]; exact hrep7_cyc5 t
        have h1' : cyc (conj7 (t, r) * ξ) = cyc (mkP7 t * ξ) := by
          have : (ξ ^ r.val)⁻¹ * ξ = ξ * (ξ ^ r.val)⁻¹ := by
            rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hcomm_ξ r, ← mul_assoc, inv_mul_cancel, one_mul]
          rw [show conj7 (t, r) * ξ = (ξ ^ r.val) * (mkP7 t * ξ) * (ξ ^ r.val)⁻¹ by
            simp only [conj7]
            calc ξ ^ r.val * mkP7 t * (ξ ^ r.val)⁻¹ * ξ
                = ξ ^ r.val * mkP7 t * ((ξ ^ r.val)⁻¹ * ξ) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ * (ξ ^ r.val)⁻¹) := by rw [this]
              _ = ξ ^ r.val * (mkP7 t * ξ) * (ξ ^ r.val)⁻¹ := by group, cyc_conj]
        have h2' : cyc (conj7 (t, r) * ξ⁻¹) = cyc (mkP7 t * ξ⁻¹) := by
          rw [show conj7 (t, r) * ξ⁻¹ = (ξ ^ r.val) * (mkP7 t * ξ⁻¹) * (ξ ^ r.val)⁻¹ by
            simp only [conj7]
            calc ξ ^ r.val * mkP7 t * (ξ ^ r.val)⁻¹ * ξ⁻¹
                = ξ ^ r.val * mkP7 t * ((ξ ^ r.val)⁻¹ * ξ⁻¹) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * (ξ ^ r.val)⁻¹) := by rw [hcomm_ξi r]
              _ = ξ ^ r.val * (mkP7 t * ξ⁻¹) * (ξ ^ r.val)⁻¹ := by group, cyc_conj]
        exact ⟨hc5, h1'.trans h1, h2'.trans h2⟩
    rw [hA_eq, Finset.card_image_of_injective _ hinj7]
    have hA25 : ((Finset.univ : Finset (Fin 25)).filter
        (fun t => cycFast 7 (fun i => mkP7 t (ξ i)) = 1 ∧
          cycFast 7 (fun i => mkP7 t (ξ⁻¹ i)) = 1)).card = 5 := by decide
    have hprod : (Finset.univ : Finset (Fin 25 × Fin 7)).filter
          (fun p => cyc (mkP7 p.1 * ξ) = 1 ∧ cyc (mkP7 p.1 * ξ⁻¹) = 1) =
        ((Finset.univ : Finset (Fin 25)).filter
          (fun t => cycFast 7 (fun i => mkP7 t (ξ i)) = 1 ∧
            cycFast 7 (fun i => mkP7 t (ξ⁻¹ i)) = 1)) ×ˢ (Finset.univ : Finset (Fin 7)) := by
      ext ⟨t, r⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      rw [← cycFast_eq_cyc, ← cycFast_eq_cyc]; rfl
    rw [hprod, Finset.card_product, hA25]; simp
  have hcard_B' : B'.card = 28 := by
    have hB'_eq : B' = ((Finset.univ : Finset (Fin 25 × Fin 7)).filter
        (fun p => cyc (mkP7 p.1 * ξ⁻¹) = 1 ∧ cyc (mkP7 p.1 * (ξ⁻¹ * ξ⁻¹)) = 1)).image conj7 := by
      ext σ; simp only [B', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨hc5, h1, h2⟩
        have hmem : σ ∈ (Finset.univ : Finset (Fin 25 × Fin 7)).image conj7 := by
          rw [hC5_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc5⟩
        obtain ⟨⟨t, r⟩, _, rfl⟩ := Finset.mem_image.mp hmem
        refine ⟨(t, r), ?_, rfl⟩
        have h1' : cyc (conj7 (t, r) * ξ⁻¹) = cyc (mkP7 t * ξ⁻¹) := by
          rw [show conj7 (t, r) * ξ⁻¹ = (ξ ^ r.val) * (mkP7 t * ξ⁻¹) * (ξ ^ r.val)⁻¹ by
            simp only [conj7]
            calc ξ ^ r.val * mkP7 t * (ξ ^ r.val)⁻¹ * ξ⁻¹
                = ξ ^ r.val * mkP7 t * ((ξ ^ r.val)⁻¹ * ξ⁻¹) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * (ξ ^ r.val)⁻¹) := by rw [hcomm_ξi r]
              _ = ξ ^ r.val * (mkP7 t * ξ⁻¹) * (ξ ^ r.val)⁻¹ := by group, cyc_conj]
        have h2' : cyc (conj7 (t, r) * (ξ⁻¹ * ξ⁻¹)) = cyc (mkP7 t * (ξ⁻¹ * ξ⁻¹)) := by
          rw [show conj7 (t, r) * (ξ⁻¹ * ξ⁻¹) = (ξ ^ r.val) * (mkP7 t * (ξ⁻¹ * ξ⁻¹)) * (ξ ^ r.val)⁻¹ by
            simp only [conj7]
            calc ξ ^ r.val * mkP7 t * (ξ ^ r.val)⁻¹ * (ξ⁻¹ * ξ⁻¹)
                = ξ ^ r.val * mkP7 t * ((ξ ^ r.val)⁻¹ * ξ⁻¹ * ξ⁻¹) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * (ξ ^ r.val)⁻¹ * ξ⁻¹) := by rw [hcomm_ξi r]
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * ((ξ ^ r.val)⁻¹ * ξ⁻¹)) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * (ξ⁻¹ * (ξ ^ r.val)⁻¹)) := by rw [hcomm_ξi r]
              _ = ξ ^ r.val * (mkP7 t * (ξ⁻¹ * ξ⁻¹)) * (ξ ^ r.val)⁻¹ := by group, cyc_conj]
        exact ⟨h1'.symm.trans h1, h2'.symm.trans h2⟩
      · rintro ⟨⟨t, r⟩, ⟨h1, h2⟩, rfl⟩
        have hc5 : cyc (conj7 (t, r)) = 5 := by
          dsimp only [conj7]; rw [cyc_conj, ← cycFast_eq_cyc]; exact hrep7_cyc5 t
        have h1' : cyc (conj7 (t, r) * ξ⁻¹) = cyc (mkP7 t * ξ⁻¹) := by
          rw [show conj7 (t, r) * ξ⁻¹ = (ξ ^ r.val) * (mkP7 t * ξ⁻¹) * (ξ ^ r.val)⁻¹ by
            simp only [conj7]
            calc ξ ^ r.val * mkP7 t * (ξ ^ r.val)⁻¹ * ξ⁻¹
                = ξ ^ r.val * mkP7 t * ((ξ ^ r.val)⁻¹ * ξ⁻¹) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * (ξ ^ r.val)⁻¹) := by rw [hcomm_ξi r]
              _ = ξ ^ r.val * (mkP7 t * ξ⁻¹) * (ξ ^ r.val)⁻¹ := by group, cyc_conj]
        have h2' : cyc (conj7 (t, r) * (ξ⁻¹ * ξ⁻¹)) = cyc (mkP7 t * (ξ⁻¹ * ξ⁻¹)) := by
          rw [show conj7 (t, r) * (ξ⁻¹ * ξ⁻¹) = (ξ ^ r.val) * (mkP7 t * (ξ⁻¹ * ξ⁻¹)) * (ξ ^ r.val)⁻¹ by
            simp only [conj7]
            calc ξ ^ r.val * mkP7 t * (ξ ^ r.val)⁻¹ * (ξ⁻¹ * ξ⁻¹)
                = ξ ^ r.val * mkP7 t * ((ξ ^ r.val)⁻¹ * ξ⁻¹ * ξ⁻¹) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * (ξ ^ r.val)⁻¹ * ξ⁻¹) := by rw [hcomm_ξi r]
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * ((ξ ^ r.val)⁻¹ * ξ⁻¹)) := by group
              _ = ξ ^ r.val * mkP7 t * (ξ⁻¹ * (ξ⁻¹ * (ξ ^ r.val)⁻¹)) := by rw [hcomm_ξi r]
              _ = ξ ^ r.val * (mkP7 t * (ξ⁻¹ * ξ⁻¹)) * (ξ ^ r.val)⁻¹ := by group, cyc_conj]
        exact ⟨hc5, h1'.trans h1, h2'.trans h2⟩
    rw [hB'_eq, Finset.card_image_of_injective _ hinj7]
    have hB25 : ((Finset.univ : Finset (Fin 25)).filter
        (fun t => cycFast 7 (fun i => mkP7 t (ξ⁻¹ i)) = 1 ∧
          cycFast 7 (fun i => mkP7 t (ξ⁻¹ (ξ⁻¹ i))) = 1)).card = 4 := by decide
    have hprod : (Finset.univ : Finset (Fin 25 × Fin 7)).filter
          (fun p => cyc (mkP7 p.1 * ξ⁻¹) = 1 ∧ cyc (mkP7 p.1 * (ξ⁻¹ * ξ⁻¹)) = 1) =
        ((Finset.univ : Finset (Fin 25)).filter
          (fun t => cycFast 7 (fun i => mkP7 t (ξ⁻¹ i)) = 1 ∧
            cycFast 7 (fun i => mkP7 t (ξ⁻¹ (ξ⁻¹ i))) = 1)) ×ˢ (Finset.univ : Finset (Fin 7)) := by
      ext ⟨t, r⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      rw [← cycFast_eq_cyc, ← cycFast_eq_cyc]; rfl
    rw [hprod, Finset.card_product, hB25]; simp
  -- Extract contradiction via Polynomial.funext in n₁, then n₂, then n₃!
  by_contra hall
  push Not at hall
  have h1 : ∀ n₂ n₃ : ℤ,
      ∑ π : Perm (Fin 7), (if cyc π = 5 then n₂ ^ cyc (π * ξ) * n₃ ^ cyc (π * ξ⁻¹) else 0) =
      ∑ π : Perm (Fin 7), (if cyc (π * ξ) = 5 then n₂ ^ cyc π * n₃ ^ cyc (π * ξ⁻¹) else 0) := by
    intro n₂ n₃
    have hpoly : (∑ π : Perm (Fin 7), Polynomial.X ^ cyc π * Polynomial.C (n₂ ^ cyc (π * ξ) * n₃ ^ cyc (π * ξ⁻¹))) =
        (∑ π : Perm (Fin 7), Polynomial.X ^ cyc (π * ξ) * Polynomial.C (n₂ ^ cyc π * n₃ ^ cyc (π * ξ⁻¹))) := by
      apply Polynomial.funext; intro t
      have := hall t n₂ n₃
      simp only [threeSum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at this ⊢
      convert this using 2 <;> ring
    have hc := congrArg (fun p : ℤ[X] => p.coeff 5) hpoly
    simp only [Polynomial.finsetSum_coeff, coeff_X_pow_mul_C_eq] at hc
    exact hc
  have h2 : ∀ n₃ : ℤ,
      ∑ π : Perm (Fin 7), (if cyc π = 5 ∧ cyc (π * ξ) = 1 then n₃ ^ cyc (π * ξ⁻¹) else 0) =
      ∑ π : Perm (Fin 7), (if cyc π = 1 ∧ cyc (π * ξ) = 5 then n₃ ^ cyc (π * ξ⁻¹) else 0) := by
    intro n₃
    have hpoly : (∑ π : Perm (Fin 7),
          if cyc π = 5 then Polynomial.X ^ cyc (π * ξ) * Polynomial.C (n₃ ^ cyc (π * ξ⁻¹)) else 0) =
        (∑ π : Perm (Fin 7),
          if cyc (π * ξ) = 5 then Polynomial.X ^ cyc π * Polynomial.C (n₃ ^ cyc (π * ξ⁻¹)) else 0) := by
      apply Polynomial.funext; intro t
      have := h1 t n₃
      simp only [Polynomial.eval_finsetSum]
      convert this using 2 <;> split_ifs <;> simp
    have hc := congrArg (fun p : ℤ[X] => p.coeff 1) hpoly
    simp only [Polynomial.finsetSum_coeff] at hc
    refine (Eq.trans ?_ (hc.trans ?_))
    · refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hA : cyc π = 5
      · rw [if_pos hA, coeff_X_pow_mul_C_eq]
        by_cases hB : cyc (π * ξ) = 1 <;> simp [hA, hB]
      · rw [if_neg hA, Polynomial.coeff_zero, if_neg (fun h => hA h.1)]
    · refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hA : cyc (π * ξ) = 5
      · rw [if_pos hA, coeff_X_pow_mul_C_eq]
        by_cases hB : cyc π = 1 <;> simp [hA, hB]
      · rw [if_neg hA, Polynomial.coeff_zero, if_neg (fun h => hA h.2)]
  have h3 : A.card = B.card := by
    have hpoly : (∑ π : Perm (Fin 7),
          if cyc π = 5 ∧ cyc (π * ξ) = 1 then Polynomial.X ^ cyc (π * ξ⁻¹) else (0 : ℤ[X])) =
        (∑ π : Perm (Fin 7),
          if cyc π = 1 ∧ cyc (π * ξ) = 5 then Polynomial.X ^ cyc (π * ξ⁻¹) else (0 : ℤ[X])) := by
      apply Polynomial.funext; intro t
      have := h2 t
      simp only [Polynomial.eval_finsetSum]
      convert this using 2 <;> split_ifs <;> simp
    have hc := congrArg (fun p : ℤ[X] => p.coeff 1) hpoly
    simp only [Polynomial.finsetSum_coeff] at hc
    have hl : (∑ π : Perm (Fin 7), (if cyc π = 5 ∧ cyc (π * ξ) = 1 then (Polynomial.X ^ cyc (π * ξ⁻¹) : ℤ[X]) else 0).coeff 1) = (A.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hA : cyc π = 5 ∧ cyc (π * ξ) = 1 ∧ cyc (π * ξ⁻¹) = 1
      · simp [hA, Polynomial.coeff_X_pow]
      · split_ifs with h1 h2
        · have : cyc (π * ξ⁻¹) ≠ 1 := fun h => hA ⟨h1.1, h1.2, h⟩
          simp [Polynomial.coeff_X_pow, Ne.symm this]
        · simp
    have hr : (∑ π : Perm (Fin 7), (if cyc π = 1 ∧ cyc (π * ξ) = 5 then (Polynomial.X ^ cyc (π * ξ⁻¹) : ℤ[X]) else 0).coeff 1) = (B.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hB : cyc π = 1 ∧ cyc (π * ξ) = 5 ∧ cyc (π * ξ⁻¹) = 1
      · simp [hB, Polynomial.coeff_X_pow]
      · split_ifs with h1 h2
        · have : cyc (π * ξ⁻¹) ≠ 1 := fun h => hB ⟨h1.1, h1.2, h⟩
          simp [Polynomial.coeff_X_pow, Ne.symm this]
        · simp
    rw [hl, hr] at hc
    exact_mod_cast hc
  omega

end OMA.P_mo_250617_c2

theorem OMA.solution : type_of% @OMA.S_mo_250617_c2.main :=
  ⟨fun k hk _ n => OMA.P_mo_250617_c2.part2_binom k hk n,
   OMA.P_mo_250617_c2.part2_rising,
   OMA.P_mo_250617_c2.part2_binom,
   OMA.P_mo_250617_c2.part3_burnside1,
   OMA.P_mo_250617_c2.part3_burnside3,
   fun _ π => OMA.P_mo_250617_c2.sign_eq_neg_one_pow_sub_cyc π,
   OMA.P_mo_250617_c2.part4_parity,
   OMA.P_mo_250617_c2.part4_signed,
   OMA.P_mo_250617_c2.part4_alt,
   by simp [OMA.S_mo_250617_c2.cyc, OMA.S_mo_250617_c2.fallingFac],
   OMA.P_mo_250617_c2.part5_full_cycle_iff,
   OMA.P_mo_250617_c2.part5_conj_inv,
   OMA.P_mo_250617_c2.part6_sym23,
   OMA.P_mo_250617_c2.part6_sym2f',
   OMA.P_mo_250617_c2.part6_specs,
   OMA.P_mo_250617_c2.part7_leading,
   OMA.P_mo_250617_c2.part8_even_asym,
   OMA.P_mo_250617_c2.part8_k7_asym,
   OMA.P_mo_250617_c2.part8_k12345⟩
