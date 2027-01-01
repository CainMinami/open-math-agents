import OMAStatements.S_mo_297859_c2

namespace OMA_mo_297859_c2_proof

open Finset
open OMA.S_mo_297859_c2

private lemma sum_multiplicity {b n : ℕ} (G : Groups b n) :
    ∑ a : Fin n, OMA.S_mo_297859_c2.multiplicity G a = ∑ j : Fin b, (G j).card := by
  simp only [OMA.S_mo_297859_c2.multiplicity]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext a
  simp

private lemma multiplicity_le {b n : ℕ} (G : Groups b n) (a : Fin n) :
    OMA.S_mo_297859_c2.multiplicity G a ≤ b := by
  calc OMA.S_mo_297859_c2.multiplicity G a
      ≤ ∑ _j : Fin b, 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    _ = b := by simp

private lemma fits_iff {n b k : ℕ} (c : Counts n) :
    fits c b k ↔ (∑ a, c a) ≤ b * k ∧ ∀ a, c a ≤ b := by
  constructor
  · rintro ⟨G, hG, hcard⟩
    refine ⟨?_, fun a => ?_⟩
    · rw [← hG, sum_multiplicity]
      calc ∑ j : Fin b, (G j).card
          ≤ ∑ _j : Fin b, k := Finset.sum_le_sum fun j _ => hcard j
        _ = b * k := by simp
    · rw [← hG]; exact multiplicity_le G a
  · rintro ⟨hsum, hle⟩
    let m := ∑ a : Fin n, c a
    have hprefix_lt : ∀ a : Fin n,
        (∑ a' ∈ Finset.univ.filter (· < a), c a') + c a ≤ m := by
      intro a
      calc (∑ a' ∈ Finset.univ.filter (· < a), c a') + c a
          = ∑ a' ∈ insert a (Finset.univ.filter (· < a)), c a' := by
              rw [Finset.sum_insert (by simp), add_comm]
        _ ≤ ∑ a' : Fin n, c a' :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    by_cases hb : b = 0
    · subst hb
      have hc0 : c = 0 := by ext a; exact Nat.eq_zero_of_le_zero (hle a)
      exact ⟨fun j => j.elim0, by ext a; simp [OMA.S_mo_297859_c2.multiplicity, hc0], fun j => j.elim0⟩
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      let pref (a : Fin n) : ℕ := ∑ a' ∈ Finset.univ.filter (· < a), c a'
      let G : Groups b n := fun j =>
        Finset.univ.filter fun a => ∃ r : ℕ, r < c a ∧ (pref a + r) % b = j.val
      refine ⟨G, ?_, ?_⟩
      · ext a
        simp only [OMA.S_mo_297859_c2.multiplicity, G, Finset.mem_filter, Finset.mem_univ, true_and]
        have hbij :
            (∑ j : Fin b, if ∃ r < c a, (pref a + r) % b = j.val then 1 else 0) =
              (Finset.range (c a)).card := by
          rw [← Finset.card_filter]
          refine Finset.card_bij
            (fun r _ => (⟨(pref a + r) % b, Nat.mod_lt _ hbpos⟩ : Fin b)) ?_ ?_ ?_ |>.symm
          · intro r hr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, Finset.mem_range.mp hr, rfl⟩
          · intro r₁ hr₁ r₂ hr₂ heq
            have h1 := Finset.mem_range.mp hr₁
            have h2 := Finset.mem_range.mp hr₂
            have hmod : (pref a + r₁) % b = (pref a + r₂) % b := congrArg Fin.val heq
            have hba := hle a
            have : r₁ % b = r₂ % b := by
              have hq1 : pref a + r₁ ≡ pref a + r₂ [MOD b] := hmod
              exact Nat.ModEq.add_left_cancel' (pref a) hq1
            rw [Nat.mod_eq_of_lt (lt_of_lt_of_le h1 hba),
              Nat.mod_eq_of_lt (lt_of_lt_of_le h2 hba)] at this
            exact this
          · intro j hj
            rcases (Finset.mem_filter.mp hj).2 with ⟨r, hr, hmod⟩
            exact ⟨r, Finset.mem_range.mpr hr, Fin.ext hmod⟩
        simpa using hbij
      · intro j
        have hdisj : ∀ a₁ a₂ : Fin n, ∀ r₁ r₂ : ℕ,
            r₁ < c a₁ → r₂ < c a₂ → pref a₁ + r₁ = pref a₂ + r₂ → a₁ = a₂ := by
          have hstep : ∀ x y : Fin n, x < y → pref x + c x ≤ pref y := by
            intro x y hxy
            have hsub : insert x (Finset.univ.filter (· < x)) ⊆ Finset.univ.filter (· < y) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              rcases hz with rfl | hzx
              · exact hxy
              · exact lt_trans hzx hxy
            calc pref x + c x
                = ∑ a' ∈ insert x (Finset.univ.filter (· < x)), c a' := by
                    rw [Finset.sum_insert (by simp)]; simp only [pref]; omega
              _ ≤ ∑ a' ∈ Finset.univ.filter (· < y), c a' :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
          intro a₁ a₂ r₁ r₂ hr₁ hr₂ heq
          rcases lt_trichotomy a₁ a₂ with hlt | he | hgt
          · have := hstep a₁ a₂ hlt; omega
          · exact he
          · have := hstep a₂ a₁ hgt; omega
        let idx (a : Fin n) : ℕ :=
          if h : ∃ r < c a, (pref a + r) % b = j.val then (pref a + h.choose) / b else 0
        have hinj : Set.InjOn idx (G j : Set (Fin n)) := by
          intro a₁ ha₁ a₂ ha₂ heq
          have h1 : ∃ r < c a₁, (pref a₁ + r) % b = j.val := (Finset.mem_filter.mp ha₁).2
          have h2 : ∃ r < c a₂, (pref a₂ + r) % b = j.val := (Finset.mem_filter.mp ha₂).2
          simp only [idx, dif_pos h1, dif_pos h2] at heq
          have hdiv1 := Nat.div_add_mod (pref a₁ + h1.choose) b
          have hdiv2 := Nat.div_add_mod (pref a₂ + h2.choose) b
          rw [h1.choose_spec.2] at hdiv1
          rw [h2.choose_spec.2] at hdiv2
          rw [heq] at hdiv1
          exact hdisj a₁ a₂ h1.choose h2.choose h1.choose_spec.1 h2.choose_spec.1 (by linarith)
        have hmaps : ∀ a ∈ G j, idx a ∈ Finset.range k := by
          intro a ha
          have h1 : ∃ r < c a, (pref a + r) % b = j.val := (Finset.mem_filter.mp ha).2
          simp only [idx, dif_pos h1, Finset.mem_range]
          have hlt : pref a + h1.choose < b * k := by
            have hpa : pref a + c a ≤ ∑ a', c a' := hprefix_lt a
            have hch : h1.choose < c a := h1.choose_spec.1
            omega
          exact Nat.div_lt_of_lt_mul hlt
        exact (Finset.card_le_card_of_injOn idx hmaps hinj).trans_eq (Finset.card_range k)

private lemma full_of_sum_min {n t k : ℕ} (c : Counts n)
    (h : t * k ≤ ∑ a : Fin n, min (c a) t) : full c t k := by
  by_cases ht : t = 0
  · subst ht
    exact ⟨fun j => j.elim0, fun a => by simp [OMA.S_mo_297859_c2.multiplicity], fun j => j.elim0⟩
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht
    let d (a : Fin n) : ℕ := min (c a) t
    let pref (a : Fin n) : ℕ := ∑ a' ∈ Finset.univ.filter (· < a), d a'
    let G : Groups t n := fun j =>
      Finset.univ.filter fun a =>
        ∃ r : ℕ, r < d a ∧ (pref a + r) < t * k ∧ (pref a + r) % t = j.val
    refine ⟨G, ?_, ?_⟩
    · intro a
      simp only [OMA.S_mo_297859_c2.multiplicity, G, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard :
          (Finset.univ.filter fun j : Fin t =>
            ∃ r < d a, pref a + r < t * k ∧ (pref a + r) % t = j.val).card ≤ d a := by
        refine (Finset.card_le_card_of_surjOn
          (fun r => (⟨(pref a + r) % t, Nat.mod_lt _ htpos⟩ : Fin t)) ?_).trans_eq
          (Finset.card_range (d a))
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨r, hr, _, hmod⟩
        exact ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr hr), Fin.ext hmod⟩
      rw [← Finset.card_filter]
      exact hcard.trans (min_le_left _ _)
    · intro j
      have hstep : ∀ x y : Fin n, x < y → pref x + d x ≤ pref y := by
        intro x y hxy
        have hsub : insert x (Finset.univ.filter (· < x)) ⊆ Finset.univ.filter (· < y) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rcases hz with rfl | hzx
          · exact hxy
          · exact lt_trans hzx hxy
        calc pref x + d x
            = ∑ a' ∈ insert x (Finset.univ.filter (· < x)), d a' := by
                rw [Finset.sum_insert (by simp)]; simp only [pref]; omega
          _ ≤ ∑ a' ∈ Finset.univ.filter (· < y), d a' :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      have hdisj : ∀ a₁ a₂ : Fin n, ∀ r₁ r₂ : ℕ,
          r₁ < d a₁ → r₂ < d a₂ → pref a₁ + r₁ = pref a₂ + r₂ → a₁ = a₂ := by
        intro a₁ a₂ r₁ r₂ hr₁ hr₂ heq
        rcases lt_trichotomy a₁ a₂ with hlt | he | hgt
        · have := hstep a₁ a₂ hlt; omega
        · exact he
        · have := hstep a₂ a₁ hgt; omega
      have hcover : ∀ q : ℕ, q < ∑ a : Fin n, d a →
          ∃ a : Fin n, ∃ r < d a, pref a + r = q := by
        intro q hq
        have hex : (Finset.univ.filter fun a : Fin n => pref a ≤ q).Nonempty := by
          have : ∃ a : Fin n, pref a ≤ q := by
            by_contra hall
            push_neg at hall
            have hn0 : 0 < n := by
              by_contra h0
              have : n = 0 := by omega
              subst this
              simp at hq
            have h0 := hall ⟨0, hn0⟩
            have hp0 : pref ⟨0, hn0⟩ = 0 :=
              Finset.sum_eq_zero fun x hx => (Nat.not_lt_zero x.val (Finset.mem_filter.mp hx).2).elim
            omega
          rcases this with ⟨a, ha⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
        let a := (Finset.univ.filter fun a : Fin n => pref a ≤ q).max' hex
        have hpa : pref a ≤ q := (Finset.mem_filter.mp (Finset.max'_mem _ hex)).2
        have hqlt : q < pref a + d a := by
          by_cases hlast : ∃ b : Fin n, a < b
          · have hne : (Finset.univ.filter fun b : Fin n => a < b).Nonempty := by
              rcases hlast with ⟨b, hb⟩
              exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
            let b := (Finset.univ.filter fun b : Fin n => a < b).min' hne
            have hab : a < b := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
            have hbq : q < pref b := by
              by_contra hle
              push_neg at hle
              have hbmem : b ∈ Finset.univ.filter fun x : Fin n => pref x ≤ q :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
              have := Finset.le_max' _ b hbmem
              exact not_lt_of_ge this hab
            have hpb : pref b = pref a + d a := by
              have hset : Finset.univ.filter (· < b) = insert a (Finset.univ.filter (· < a)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_insert, true_and]
                constructor
                · intro hxb
                  rcases lt_trichotomy x a with hxa | rfl | hax
                  · exact Or.inr hxa
                  · exact Or.inl rfl
                  · exfalso
                    have := Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩)
                    exact not_lt_of_ge this hxb
                · rintro (rfl | hxa)
                  · exact hab
                  · exact lt_trans hxa hab
              simp only [pref, hset]
              rw [Finset.sum_insert (by simp)]
              omega
            omega
          · push_neg at hlast
            have htot : pref a + d a = ∑ x : Fin n, d x := by
              have hset : insert a (Finset.univ.filter (· < a)) = Finset.univ := by
                ext x
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                  iff_true]
                rcases lt_or_eq_of_le (hlast x) with hlt | rfl
                · exact Or.inr hlt
                · exact Or.inl rfl
              calc pref a + d a
                  = ∑ x ∈ insert a (Finset.univ.filter (· < a)), d x := by
                      rw [Finset.sum_insert (by simp)]; simp [pref]; omega
                _ = ∑ x : Fin n, d x := by rw [hset]
            omega
        exact ⟨a, q - pref a, by omega, by omega⟩
      have hcard_eq : (G j).card = (Finset.range k).card := by
        refine Finset.card_bij
          (fun a ha =>
            if h1 : ∃ r < d a, pref a + r < t * k ∧ (pref a + r) % t = j.val then
              (pref a + h1.choose) / t
            else 0) ?_ ?_ ?_
        · intro a ha
          have h1 : ∃ r < d a, pref a + r < t * k ∧ (pref a + r) % t = j.val :=
            (Finset.mem_filter.mp ha).2
          rw [dif_pos h1, Finset.mem_range]
          exact Nat.div_lt_of_lt_mul h1.choose_spec.2.1
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 : ∃ r < d a₁, pref a₁ + r < t * k ∧ (pref a₁ + r) % t = j.val :=
            (Finset.mem_filter.mp ha₁).2
          have h2 : ∃ r < d a₂, pref a₂ + r < t * k ∧ (pref a₂ + r) % t = j.val :=
            (Finset.mem_filter.mp ha₂).2
          rw [dif_pos h1, dif_pos h2] at heq
          have hdiv1 := Nat.div_add_mod (pref a₁ + h1.choose) t
          have hdiv2 := Nat.div_add_mod (pref a₂ + h2.choose) t
          rw [h1.choose_spec.2.2] at hdiv1
          rw [h2.choose_spec.2.2] at hdiv2
          rw [heq] at hdiv1
          exact hdisj a₁ a₂ h1.choose h2.choose h1.choose_spec.1 h2.choose_spec.1 (by linarith)
        · intro q hq
          have hqk : q < k := Finset.mem_range.mp hq
          have hval_lt : t * q + j.val < t * k := by
            have := j.isLt
            calc t * q + j.val < t * q + t := by omega
              _ = t * (q + 1) := by ring
              _ ≤ t * k := Nat.mul_le_mul_left t hqk
          have hval_sum : t * q + j.val < ∑ a : Fin n, d a := lt_of_lt_of_le hval_lt h
          rcases hcover (t * q + j.val) hval_sum with ⟨a, r, hr, hpr⟩
          have hmod : (pref a + r) % t = j.val := by
            rw [hpr, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have hmem : a ∈ G j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, by omega, hmod⟩
          refine ⟨a, hmem, ?_⟩
          have h1 : ∃ r' < d a, pref a + r' < t * k ∧ (pref a + r') % t = j.val :=
            (Finset.mem_filter.mp hmem).2
          rw [dif_pos h1]
          have hdiv1 := Nat.div_add_mod (pref a + h1.choose) t
          rw [h1.choose_spec.2.2] at hdiv1
          have ha_lt : h1.choose < t := lt_of_lt_of_le h1.choose_spec.1 (min_le_right _ _)
          have hr_lt : r < t := lt_of_lt_of_le hr (min_le_right _ _)
          have hme : h1.choose % t = r % t :=
            Nat.ModEq.add_left_cancel' (pref a) (by change (pref a + h1.choose) % t = (pref a + r) % t; rw [h1.choose_spec.2.2, hmod])
          rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hr_lt] at hme
          rw [hme, hpr, Nat.mul_add_div htpos, Nat.div_eq_of_lt j.isLt, add_zero]
      simpa using hcard_eq

private lemma completeFull_iff {n t k : ℕ} (c : Counts n) (hk : 0 < k) :
    completeFull c t k ↔ t * k ≤ ∑ a : Fin n, min (c a) t := by
  constructor
  · rintro ⟨b, G, hG, _, hfull⟩
    let G0 : Groups t n := fun j => G (j.castAdd b)
    have h1 : t * k = ∑ a : Fin n, OMA.S_mo_297859_c2.multiplicity G0 a := by
      rw [sum_multiplicity]
      calc t * k = ∑ _j : Fin t, k := by simp
        _ = ∑ j : Fin t, (G (j.castAdd b)).card := Finset.sum_congr rfl fun j _ => (hfull j).symm
    rw [h1]
    refine Finset.sum_le_sum fun a _ => le_min ?_ (multiplicity_le G0 a)
    rw [← hG]
    simp only [OMA.S_mo_297859_c2.multiplicity, G0]
    calc ∑ j : Fin t, (if a ∈ G (j.castAdd b) then 1 else 0)
        ≤ ∑ j ∈ Finset.univ.image (Fin.castAdd b), (if a ∈ G j then 1 else 0) := by
            rw [Finset.sum_image (fun x _ y _ h => Fin.castAdd_injective t b h)]
      _ ≤ ∑ j : Fin (t + b), (if a ∈ G j then 1 else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · intro h
    rcases full_of_sum_min c h with ⟨G0, hle, hcard0⟩
    let r : Counts n := fun a => c a - OMA.S_mo_297859_c2.multiplicity G0 a
    let b := ∑ a : Fin n, r a
    have hr_fits : fits r b k := (fits_iff r).mpr ⟨by
      calc b = b * 1 := by ring
        _ ≤ b * k := Nat.mul_le_mul_left b hk, fun a =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
    rcases hr_fits with ⟨G1, hG1, hcard1⟩
    let G : Groups (t + b) n := Fin.addCases G0 G1
    refine ⟨b, G, ?_, ?_, ?_⟩
    · ext a
      simp only [OMA.S_mo_297859_c2.multiplicity, G, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
      have hG1a : ∑ j : Fin b, (if a ∈ G1 j then 1 else 0) = r a := congrFun hG1 a
      rw [hG1a]
      have h0 := hle a
      simp only [OMA.S_mo_297859_c2.multiplicity, r] at h0 ⊢
      omega
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [G, hcard0 i]
      · simp [G, hcard1 i]
    · intro j
      simp [G, hcard0 j]

private lemma minimumGroups_eq {n k : ℕ} (c : Counts n) (hk : 0 < k) :
    minimumGroups c k = smallFormula c k := by
  have hmem : ∀ b : ℕ, fits c b k ↔ smallFormula c k ≤ b := by
    intro b
    rw [fits_iff]
    simp only [smallFormula, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hsum, hle⟩
      refine ⟨?_, hle⟩
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; rw [mul_comm] at hsum; omega))
    · rintro ⟨hceil, hle⟩
      refine ⟨?_, hle⟩
      have h := Nat.mul_le_mul_right k hceil
      have hmod := Nat.div_add_mod ((∑ a, c a) + k - 1) k
      have hmlt := Nat.mod_lt ((∑ a, c a) + k - 1) hk
      rw [mul_comm] at hmod; omega
  unfold minimumGroups
  have hset : {b | fits c b k} = Set.Ici (smallFormula c k) := by
    ext b; exact hmem b
  rw [hset]
  exact csInf_Ici

private lemma full_cond_le_sum {n t k : ℕ} (c : Counts n) (hk : 0 < k)
    (h : t * k ≤ ∑ a : Fin n, min (c a) t) : t ≤ ∑ a : Fin n, c a := by
  have h1 : t * k ≤ ∑ a : Fin n, c a :=
    h.trans (Finset.sum_le_sum fun a _ => min_le_left _ _)
  have h2 : t ≤ t * k := Nat.le_mul_of_pos_right t hk
  omega

private lemma fullFormula_mem {n k : ℕ} (c : Counts n) :
    fullFormula c k * k ≤ ∑ a : Fin n, min (c a) (fullFormula c k) := by
  let g (t : ℕ) : ℕ := if t * k ≤ ∑ a : Fin n, min (c a) t then t else 0
  have h0 : 0 * k ≤ ∑ a : Fin n, min (c a) 0 := by simp
  have hne : (range ((∑ a, c a) + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hsup : fullFormula c k = (range ((∑ a, c a) + 1)).sup g := rfl
  rcases Finset.exists_mem_eq_sup _ hne g with ⟨t, _, ht⟩
  rw [hsup, ht]
  dsimp [g]
  split_ifs with hc
  · exact hc
  · exact h0

private lemma le_fullFormula_of_cond {n t k : ℕ} (c : Counts n) (hk : 0 < k)
    (h : t * k ≤ ∑ a : Fin n, min (c a) t) : t ≤ fullFormula c k := by
  have hle : t ≤ ∑ a : Fin n, c a := full_cond_le_sum c hk h
  have hmem : t ∈ range ((∑ a, c a) + 1) := Finset.mem_range.mpr (by omega)
  have hterm : (if t * k ≤ ∑ a : Fin n, min (c a) t then t else 0) = t := if_pos h
  rw [← hterm]
  exact Finset.le_sup (f := fun s => if s * k ≤ ∑ a, min (c a) s then s else 0) hmem

private lemma maximumFull_eq {n k : ℕ} (c : Counts n) (hk : 0 < k) :
    maximumFull c k = fullFormula c k := by
  unfold maximumFull
  have hne : {t | completeFull c t k}.Nonempty :=
    ⟨0, (completeFull_iff c hk).mpr (by simp)⟩
  have hbdd : BddAbove {t | completeFull c t k} :=
    ⟨∑ a, c a, fun t ht => full_cond_le_sum c hk ((completeFull_iff c hk).mp ht)⟩
  apply le_antisymm
  · exact csSup_le hne fun t ht =>
      le_fullFormula_of_cond c hk ((completeFull_iff c hk).mp ht)
  · exact le_csSup hbdd ((completeFull_iff c hk).mpr (fullFormula_mem c))

private lemma sum_occupied {m n : ℕ} (w : Fin m → Fin n) :
    ∑ a : Fin n, occupied w a = m := by
  simp only [occupied]
  rw [Finset.sum_comm]
  simp

private lemma expectation_eq_occupancyAverage (m n : ℕ) (f : Counts n → ℕ) :
    expectation m n f = occupancyAverage m n f := by
  unfold expectation occupancyAverage
  congr 1
  let toVec (w : Fin m → Fin n) : Fin n → Fin (m + 1) := fun a =>
    ⟨occupied w a, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (f := occupied w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq (sum_occupied w)⟩
  have hsum :
      ∑ w : Fin m → Fin n, (f (occupied w) : ℚ) =
        ∑ c : Fin n → Fin (m + 1),
          ∑ w ∈ Finset.univ.filter (fun w => toVec w = c), (f (occupied w) : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := toVec) (fun _ _ => Finset.mem_univ _)]
  rw [hsum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : (∑ a : Fin n, (c a).val) = m
  · rw [if_pos hc]
    have hconst : ∀ w ∈ Finset.univ.filter (fun w => toVec w = c),
        (f (occupied w) : ℚ) = (f (fun a => (c a).val) : ℚ) := by
      intro w hw
      have hwc : toVec w = c := (Finset.mem_filter.mp hw).2
      have : occupied w = fun a => (c a).val := by
        ext a; exact congrArg Fin.val (congrFun hwc a)
      rw [this]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    let d : Fin n → ℕ := fun a => (c a).val
    have hcard :
        (Finset.univ.filter (fun w : Fin m → Fin n => toVec w = c)).card =
          Nat.multinomial Finset.univ d := by
      have heq : (Finset.univ.filter (fun w : Fin m → Fin n => toVec w = c)) =
          Finset.univ.filter (fun w : Fin m → Fin n =>
            ∀ a : Fin n, (Finset.univ.filter (fun i : Fin m => w i = a)).card = d a) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.ext_iff,
          toVec, d, occupied, Finset.card_filter]
      rw [heq]
      -- Fiber cardinality via quotient by Perm (Fin m) acting on a base word
      have hbase : ∃ w0 : Fin m → Fin n,
          ∀ a : Fin n, (Finset.univ.filter (fun i : Fin m => w0 i = a)).card = d a := by
        have hsd : ∑ a : Fin n, d a = m := hc
        let s : Finset (Σ a : Fin n, Fin (d a)) := Finset.univ
        have hsc : s.card = m := by
          simp [s, Fintype.card_sigma, hsd]
        let e : Fin m ≃ (Σ a : Fin n, Fin (d a)) :=
          Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hsd])
        refine ⟨fun i => (e i).1, fun a => ?_⟩
        refine Finset.card_bij
          (fun i hi => (Fin.cast (congrArg d (Finset.mem_filter.mp hi).2) (e i).2 : Fin (d a)))
          ?_ ?_ ?_ |>.trans (by rw [Finset.card_univ, Fintype.card_fin])
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 : (e i₁).1 = a := (Finset.mem_filter.mp hi₁).2
          have h2 : (e i₂).1 = a := (Finset.mem_filter.mp hi₂).2
          have hsig : e i₁ = e i₂ := by
            have hv : (e i₁).2.val = (e i₂).2.val := by
              simpa only [Fin.ext_iff, Fin.val_cast] using heq
            have hgen : ∀ (p q : Σ y : Fin n, Fin (d y)),
                p.1 = a → q.1 = a → p.2.val = q.2.val → p = q := by
              rintro ⟨_, x₁⟩ ⟨_, x₂⟩ rfl rfl hx
              exact congrArg (Sigma.mk _) (Fin.ext hx)
            exact hgen (e i₁) (e i₂) h1 h2 hv
          exact e.injective hsig
        · intro x _
          let i := e.symm ⟨a, x⟩
          have hei : e i = ⟨a, x⟩ := e.apply_symm_apply _
          have hi : i ∈ Finset.univ.filter (fun j : Fin m => (e j).1 = a) := by
            simp [hei]
          refine ⟨i, hi, ?_⟩
          apply Fin.ext
          rw [Fin.val_cast]
          have h2 : (e i).2.val = x.val := by
            have : ∀ (p q : Σ y : Fin n, Fin (d y)), p = q → p.2.val = q.2.val := by
              rintro _ _ rfl; rfl
            exact this (e i) ⟨a, x⟩ hei
          exact h2
      rcases hbase with ⟨w0, hw0⟩
      let S := Finset.univ.filter (fun w : Fin m → Fin n =>
        ∀ a : Fin n, (Finset.univ.filter (fun i : Fin m => w i = a)).card = d a)
      let act : Equiv.Perm (Fin m) → (Fin m → Fin n) := fun σ => w0 ∘ σ
      have hmaps_act : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), act σ ∈ S := by
        intro σ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
        rw [← hw0 a]
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro _ _ _ _ h; exact σ.injective h
        · intro i hi
          exact ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [act, (Finset.mem_filter.mp hi).2]⟩, σ.apply_symm_apply i⟩
      have hsurj : ∀ w ∈ S,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => act σ = w).card =
            ∏ a : Fin n, (d a).factorial := by
        intro w hw
        have hw_card : ∀ a : Fin n,
            (Finset.univ.filter (fun i : Fin m => w i = a)).card = d a :=
          (Finset.mem_filter.mp hw).2
        let fib0 (a : Fin n) := Finset.univ.filter (fun i : Fin m => w0 i = a)
        let fib (a : Fin n) := Finset.univ.filter (fun i : Fin m => w i = a)
        let E := ∀ a : Fin n, {i : Fin m // i ∈ fib a} ≃ {i : Fin m // i ∈ fib0 a}
        have hbij_e :
            (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => act σ = w).card =
              Fintype.card E := by
          let fwd : (∀ a : Fin n, {i : Fin m // i ∈ fib a} ≃ {i : Fin m // i ∈ fib0 a}) →
              Equiv.Perm (Fin m) := fun g =>
            { toFun := fun i => (g (w i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
              invFun := fun j =>
                ((g (w0 j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1
              left_inv := fun i => by
                have hm : w0 (g (w i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 = w i :=
                  (Finset.mem_filter.mp (g (w i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2
                have := congrArg Subtype.val ((g (w i)).symm_apply_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
                have hgen : ∀ (a : Fin n) (ha : a = w i) (hj : (g (w i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 ∈ fib0 a),
                    ((g a).symm ⟨(g (w i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1, hj⟩).1 = i := by
                  rintro _ rfl _; exact this
                exact hgen _ hm _
              right_inv := fun j => by
                have hm : w ((g (w0 j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 = w0 j :=
                  (Finset.mem_filter.mp ((g (w0 j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2
                have := congrArg Subtype.val ((g (w0 j)).apply_symm_apply ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
                have hgen : ∀ (a : Fin n) (ha : a = w0 j) (hi : ((g (w0 j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 ∈ fib a),
                    (g a ⟨((g (w0 j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1, hi⟩).1 = j := by
                  rintro _ rfl _; exact this
                exact hgen _ hm _ }
          refine (Finset.card_bij (fun g _ => fwd g) ?_ ?_ ?_).symm
          · intro g _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            funext i
            exact (Finset.mem_filter.mp (g (w i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).2).2
          · intro g₁ _ g₂ _ heq
            funext a
            apply Equiv.ext
            rintro ⟨i, hi⟩
            have hwi : w i = a := (Finset.mem_filter.mp hi).2
            subst hwi
            exact Subtype.ext (congrFun (congrArg DFunLike.coe heq) i)
          · intro σ hσ
            have hact : w0 ∘ σ = w := (Finset.mem_filter.mp hσ).2
            refine ⟨fun a =>
              { toFun := fun ⟨i, hi⟩ =>
                  ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have h := congrFun hact i
                    simpa [Function.comp] using h.trans (Finset.mem_filter.mp hi).2⟩⟩
                invFun := fun ⟨j, hj⟩ =>
                  ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have h := congrFun hact (σ.symm j)
                    simp only [Function.comp, σ.apply_symm_apply] at h
                    exact h.symm.trans (Finset.mem_filter.mp hj).2⟩⟩
                left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
                right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) },
              Finset.mem_univ _, ?_⟩
            ext i; rfl
        rw [hbij_e, Fintype.card_pi]
        refine Finset.prod_congr rfl fun a _ => ?_
        have h1 : Fintype.card {i : Fin m // i ∈ fib a} = d a := by
          rw [Fintype.card_coe]; exact hw_card a
        have h2 : Fintype.card {i : Fin m // i ∈ fib0 a} = d a := by
          rw [Fintype.card_coe]; exact hw0 a
        have hfe : Fintype.card ({i : Fin m // i ∈ fib a} ≃ {i : Fin m // i ∈ fib0 a}) =
            (Fintype.card {i : Fin m // i ∈ fib a}).factorial := by
          rw [Fintype.card_equiv (Fintype.equivOfCardEq (h1.trans h2.symm))]
        rw [hfe, h1]
      have htot : m.factorial = S.card * ∏ a : Fin n, (d a).factorial := by
        calc m.factorial
            = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
                rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          _ = ∑ w ∈ S, (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => act σ = w).card := by
                rw [Finset.sum_card_fiberwise_eq_card_filter]
                congr 1; ext σ; simp [hmaps_act σ (Finset.mem_univ σ)]
          _ = ∑ _w ∈ S, ∏ a : Fin n, (d a).factorial := Finset.sum_congr rfl hsurj
          _ = S.card * ∏ a : Fin n, (d a).factorial := by rw [Finset.sum_const, smul_eq_mul]
      have hspec := Nat.multinomial_spec Finset.univ d
      rw [hc] at hspec
      have hpos : 0 < ∏ a : Fin n, (d a).factorial :=
        Finset.prod_pos fun a _ => Nat.factorial_pos _
      rw [mul_comm] at hspec; exact Nat.eq_of_mul_eq_mul_right hpos (htot.symm.trans hspec.symm)
    exact_mod_cast hcard
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun w hw => ?_
    exfalso
    apply hc
    have hwc : toVec w = c := (Finset.mem_filter.mp hw).2
    have : (∑ a : Fin n, (c a).val) = ∑ a : Fin n, occupied w a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (congrArg Fin.val (congrFun hwc a)).symm
    rw [this, sum_occupied]

private lemma full_cond_antitone {n k t : ℕ} (c : Counts n)
    (h : (t + 1) * k ≤ ∑ a : Fin n, min (c a) (t + 1)) :
    t * k ≤ ∑ a : Fin n, min (c a) t := by
  have hmul : t * ∑ a : Fin n, min (c a) (t + 1) ≤ (t + 1) * ∑ a : Fin n, min (c a) t := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h1 : c a ≤ t
    · simp only [min_eq_left h1, min_eq_left (by omega : c a ≤ t + 1)]
      nlinarith
    · push_neg at h1
      have h2 : t + 1 ≤ c a := h1
      simp only [min_eq_right (le_of_lt h1), min_eq_right h2]
      ring_nf; rfl
  have hchain : (t + 1) * (t * k) ≤ (t + 1) * ∑ a : Fin n, min (c a) t :=
    calc (t + 1) * (t * k) = t * ((t + 1) * k) := by ring
      _ ≤ t * ∑ a : Fin n, min (c a) (t + 1) := Nat.mul_le_mul_left t h
      _ ≤ (t + 1) * ∑ a : Fin n, min (c a) t := hmul
  exact Nat.le_of_mul_le_mul_left hchain (Nat.succ_pos t)

private lemma fullFormula_eq_card {n k : ℕ} (c : Counts n) (hk : 0 < k) :
    fullFormula c k =
      ((Icc 1 ((∑ a, c a) / k)).filter fun t => t * k ≤ ∑ a, min (c a) t).card := by
  set F := (Icc 1 ((∑ a, c a) / k)).filter fun t => t * k ≤ ∑ a, min (c a) t
  set f := fullFormula c k
  have hf_le : f ≤ (∑ a, c a) / k := by
    refine Nat.le_div_iff_mul_le hk |>.mpr ?_
    exact (fullFormula_mem c).trans (Finset.sum_le_sum fun a _ => min_le_left _ _)
  have hF_eq : F = Icc 1 f := by
    ext t
    simp only [F, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, ht⟩
      exact ⟨h1, le_fullFormula_of_cond c hk ht⟩
    · rintro ⟨h1, htf⟩
      refine ⟨⟨h1, htf.trans hf_le⟩, ?_⟩
      have hd : ∀ d : ℕ, (f - d) * k ≤ ∑ a : Fin n, min (c a) (f - d) := by
        intro d
        induction d with
        | zero => simpa using fullFormula_mem c
        | succ d ih =>
          by_cases hfd : f - d = 0
          · simp [show f - (d + 1) = 0 by omega]
          · have hsucc : f - (d + 1) + 1 = f - d := by omega
            rw [← hsucc] at ih
            exact full_cond_antitone c ih
      have := hd (f - t)
      have hft : f - (f - t) = t := by omega
      rwa [hft] at this
  rw [hF_eq, Nat.card_Icc]
  omega

private lemma tail_formulas (m n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    expectation m n (fun c => minimumGroups c k) =
      (((m + k - 1) / k : ℕ) : ℚ) +
        ∑ t ∈ Ico ((m + k - 1) / k) m,
          (∑ w : Fin m → Fin n, if t < univ.sup (occupied w) then (1 : ℚ) else 0) / (n : ℚ) ^ m ∧
    expectation m n (fun c => maximumFull c k) =
      ∑ t ∈ Icc 1 (m / k),
        (∑ w : Fin m → Fin n, if t * k ≤ ∑ a, min (occupied w a) t then (1 : ℚ) else 0) /
          (n : ℚ) ^ m := by
  have hnpos : (0 : ℚ) < (n : ℚ) ^ m := by positivity
  constructor
  · set q := (m + k - 1) / k
    have hq_le : q ≤ m := by
      by_cases hm0 : m = 0
      · subst hm0; simp [q, Nat.div_eq_of_lt (by omega : k - 1 < k)]
      · have h1 : m ≤ k * m := by simpa [mul_comm] using Nat.mul_le_mul_left m hk
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; omega))
    have hpt : ∀ w : Fin m → Fin n,
        (minimumGroups (occupied w) k : ℚ) =
          (q : ℚ) + ∑ t ∈ Ico q m, if t < univ.sup (occupied w) then (1 : ℚ) else 0 := by
      intro w
      rw [minimumGroups_eq _ hk]
      simp only [smallFormula, sum_occupied]
      have hsup_le : univ.sup (occupied w) ≤ m :=
        Finset.sup_le fun a _ =>
          (Finset.single_le_sum (f := occupied w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq (sum_occupied w)
      have hcard :
          (∑ t ∈ Ico q m, if t < univ.sup (occupied w) then (1 : ℚ) else 0) =
            ((max q (univ.sup (occupied w)) - q : ℕ) : ℚ) := by
        rw [show (∑ t ∈ Ico q m, if t < univ.sup (occupied w) then (1 : ℚ) else 0) = (((Ico q m).filter (fun t => t < univ.sup (occupied w))).card : ℚ) by rw [Finset.card_filter]; simp]
        have hflt : (Ico q m).filter (fun t => t < univ.sup (occupied w)) =
            Ico q (max q (univ.sup (occupied w))) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hflt, Nat.card_Ico]
      rw [hcard]
      have hle : q ≤ max q (univ.sup (occupied w)) := le_max_left _ _
      exact_mod_cast (by omega : max q (univ.sup (occupied w)) = q + (max q (univ.sup (occupied w)) - q))
    unfold expectation
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, add_div,
      mul_div_cancel_left₀ _ (ne_of_gt hnpos), Finset.sum_comm, Finset.sum_div]
  · have hpt : ∀ w : Fin m → Fin n,
        (maximumFull (occupied w) k : ℚ) =
          ∑ t ∈ Icc 1 (m / k), if t * k ≤ ∑ a, min (occupied w a) t then (1 : ℚ) else 0 := by
      intro w
      rw [maximumFull_eq _ hk, fullFormula_eq_card _ hk, sum_occupied]
      have h := Finset.card_filter (s := Icc 1 (m / k)) (p := fun t => t * k ≤ ∑ a, min (occupied w a) t)
      exact_mod_cast h
    unfold expectation
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.sum_div]

private lemma fullFormula_two {n : ℕ} (c : Counts n) :
    fullFormula c 2 = min ((∑ a, c a) - univ.sup c) ((∑ a, c a) / 2) := by
  set m := ∑ a : Fin n, c a
  set M := univ.sup c
  have hM_le : M ≤ m := Finset.sup_le fun a _ =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  apply le_antisymm
  · have hmem := fullFormula_mem c (k := 2)
    have h1 : fullFormula c 2 * 2 ≤ m :=
      hmem.trans (Finset.sum_le_sum fun a _ => min_le_left _ _)
    have h2 : fullFormula c 2 ≤ m - M := by
      by_cases hn : n = 0
      · subst hn; simp [m, M] at h1 ⊢; omega
      · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
        rcases Finset.exists_mem_eq_sup _ hne c with ⟨a0, _, ha0⟩
        have hsplit : ∑ a : Fin n, min (c a) (fullFormula c 2) =
            min (c a0) (fullFormula c 2) + ∑ a ∈ Finset.univ.erase a0, min (c a) (fullFormula c 2) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
        have hrest : ∑ a ∈ Finset.univ.erase a0, min (c a) (fullFormula c 2) ≤ m - M := by
          calc ∑ a ∈ Finset.univ.erase a0, min (c a) (fullFormula c 2)
              ≤ ∑ a ∈ Finset.univ.erase a0, c a :=
                  Finset.sum_le_sum fun a _ => min_le_left _ _
            _ = m - c a0 := by
                  have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ a0)
                  omega
            _ = m - M := by rw [← ha0]
        have hm0 : min (c a0) (fullFormula c 2) ≤ fullFormula c 2 := min_le_right _ _
        omega
    exact le_min h2 (by omega)
  · set t := min (m - M) (m / 2)
    refine le_fullFormula_of_cond c (by norm_num) ?_
    by_cases hall : ∀ a : Fin n, c a ≤ t
    · calc t * 2 ≤ m := by omega
        _ = ∑ a : Fin n, min (c a) t :=
              Finset.sum_congr rfl fun a _ => (min_eq_left (hall a)).symm
    · push_neg at hall
      rcases hall with ⟨a1, ha1⟩
      have hM_gt : t < M := lt_of_lt_of_le ha1 (Finset.le_sup (f := c) (Finset.mem_univ a1))
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a1, Finset.mem_univ a1⟩
      rcases Finset.exists_mem_eq_sup _ hne c with ⟨a0, _, ha0⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
      have h0 : min (c a0) t = t := min_eq_right (by rw [← ha0]; omega)
      rw [h0]
      by_cases hother : ∃ a2 ∈ Finset.univ.erase a0, t < c a2
      · rcases hother with ⟨a2, ha2m, ha2⟩
        have h2 : t ≤ ∑ a ∈ Finset.univ.erase a0, min (c a) t := by
          calc t = min (c a2) t := (min_eq_right (le_of_lt ha2)).symm
            _ ≤ ∑ a ∈ Finset.univ.erase a0, min (c a) t :=
                  Finset.single_le_sum (f := fun a => min (c a) t) (fun _ _ => Nat.zero_le _) ha2m
        omega
      · push_neg at hother
        have hrest : ∑ a ∈ Finset.univ.erase a0, min (c a) t = m - M := by
          calc ∑ a ∈ Finset.univ.erase a0, min (c a) t
              = ∑ a ∈ Finset.univ.erase a0, c a :=
                  Finset.sum_congr rfl fun a ha => min_eq_left (hother a ha)
            _ = m - c a0 := by
                  have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ a0)
                  omega
            _ = m - M := by rw [← ha0]
        rw [hrest]
        omega

private lemma formulas_eq_n {n : ℕ} (hn : 0 < n) (c : Counts n) :
    smallFormula c n = univ.sup c ∧
    fullFormula c n = univ.inf' ⟨⟨0, hn⟩, mem_univ _⟩ c := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  constructor
  · simp only [smallFormula]
    have hsum : ∑ a : Fin n, c a ≤ n * univ.sup c :=
      calc ∑ a : Fin n, c a
          ≤ ∑ _a : Fin n, univ.sup c := Finset.sum_le_sum fun a _ => Finset.le_sup (Finset.mem_univ a)
        _ = n * univ.sup c := by simp
    have hceil : ((∑ a, c a) + n - 1) / n ≤ univ.sup c := by
      by_cases h0 : univ.sup c = 0
      · have hs0 : ∑ a, c a = 0 := by rw [h0, mul_zero] at hsum; omega
        rw [hs0, h0, zero_add, Nat.div_eq_of_lt (by omega : n - 1 < n)]
      · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; omega))
    exact max_eq_right hceil
  · set m0 := univ.inf' hne c
    apply le_antisymm
    · have hmem := fullFormula_mem c (k := n)
      by_contra hgt
      push_neg at hgt
      rcases Finset.exists_mem_eq_inf' hne c with ⟨a0, _, ha0⟩
      have hlt : ∑ a : Fin n, min (c a) (fullFormula c n) < fullFormula c n * n := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
        have h0 : min (c a0) (fullFormula c n) < fullFormula c n :=
          lt_of_le_of_lt (min_le_left _ _) (by rw [← ha0]; exact hgt)
        have hrest : ∑ a ∈ Finset.univ.erase a0, min (c a) (fullFormula c n) ≤
            (n - 1) * fullFormula c n := by
          calc ∑ a ∈ Finset.univ.erase a0, min (c a) (fullFormula c n)
              ≤ ∑ _a ∈ Finset.univ.erase a0, fullFormula c n :=
                  Finset.sum_le_sum fun a _ => min_le_right _ _
            _ = (n - 1) * fullFormula c n := by simp
        have : fullFormula c n * n = fullFormula c n + (n - 1) * fullFormula c n := by
          have hne1 : n = 1 + (n - 1) := by omega
          calc fullFormula c n * n = fullFormula c n * (1 + (n - 1)) := by rw [← hne1]
            _ = fullFormula c n + (n - 1) * fullFormula c n := by ring
        omega
      omega
    · refine le_fullFormula_of_cond c hn ?_
      refine le_of_eq ?_
      calc m0 * n = ∑ _a : Fin n, m0 := by simp [mul_comm]
        _ = ∑ a : Fin n, min (c a) m0 :=
              Finset.sum_congr rfl fun a _ => (min_eq_right (Finset.inf'_le c (Finset.mem_univ a))).symm

private lemma special_one (m n : ℕ) (hn : 0 < n) :
    expectation m n (fun c => minimumGroups c 1) = (m : ℚ) ∧
    expectation m n (fun c => maximumFull c 1) = (m : ℚ) := by
  have hnpos : (0 : ℚ) < (n : ℚ) ^ m := by positivity
  have h1 : ∀ w : Fin m → Fin n, minimumGroups (occupied w) 1 = m := by
    intro w
    rw [minimumGroups_eq _ Nat.one_pos]
    simp only [smallFormula, sum_occupied]
    have hle : univ.sup (occupied w) ≤ m :=
      Finset.sup_le fun a _ =>
        (Finset.single_le_sum (f := occupied w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq (sum_occupied w)
    simp [max_eq_left hle]
  have h2 : ∀ w : Fin m → Fin n, maximumFull (occupied w) 1 = m := by
    intro w
    rw [maximumFull_eq _ Nat.one_pos]
    apply le_antisymm
    · have hmem := fullFormula_mem (occupied w) (k := 1)
      have hub : ∑ a : Fin n, min (occupied w a) (fullFormula (occupied w) 1) ≤ m :=
        (Finset.sum_le_sum fun a _ => min_le_left _ _).trans_eq (sum_occupied w)
      exact (by simpa using hmem : fullFormula (occupied w) 1 ≤ _).trans hub
    · refine le_fullFormula_of_cond _ Nat.one_pos ?_
      rw [mul_one]
      have hcard_le : ∀ a : Fin n, occupied w a ≤ m := fun a =>
        (Finset.single_le_sum (f := occupied w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans_eq (sum_occupied w)
      refine le_of_eq ?_
      calc m = ∑ a : Fin n, occupied w a := (sum_occupied w).symm
        _ = ∑ a : Fin n, min (occupied w a) m :=
              Finset.sum_congr rfl fun a _ => (min_eq_left (hcard_le a)).symm
  constructor <;> (unfold expectation; simp [h1, h2, hnpos.ne'])

private lemma maxFull_zero_of_lt_n (m n k : ℕ) (hn : 0 < n) (hnk : n < k) :
    expectation m n (fun c => maximumFull c k) = 0 := by
  have hk : 0 < k := lt_trans hn hnk
  unfold expectation
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun w _ => ?_))
  have h0 : maximumFull (occupied w) k = 0 := by
    rw [maximumFull_eq _ hk]
    have hmem := fullFormula_mem (occupied w) (k := k)
    have hub : ∑ a : Fin n, min (occupied w a) (fullFormula (occupied w) k) ≤
        n * fullFormula (occupied w) k := by
      calc ∑ a : Fin n, min (occupied w a) (fullFormula (occupied w) k)
          ≤ ∑ _a : Fin n, fullFormula (occupied w) k :=
              Finset.sum_le_sum fun a _ => min_le_right _ _
        _ = n * fullFormula (occupied w) k := by simp
    nlinarith
  simp [h0]

private lemma maxFull_zero_of_lt_m (m n k : ℕ) (hn : 0 < n) (hmk : m < k) :
    expectation m n (fun c => maximumFull c k) = 0 := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le m) hmk
  unfold expectation
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun w _ => ?_))
  have h0 : maximumFull (occupied w) k = 0 := by
    rw [maximumFull_eq _ hk]
    have hmem := fullFormula_mem (occupied w) (k := k)
    have hub : ∑ a : Fin n, min (occupied w a) (fullFormula (occupied w) k) ≤ m := by
      calc ∑ a : Fin n, min (occupied w a) (fullFormula (occupied w) k)
          ≤ ∑ a : Fin n, occupied w a := Finset.sum_le_sum fun a _ => min_le_left _ _
        _ = m := sum_occupied w
    nlinarith
  simp [h0]

private lemma maxFull_eq_m (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    expectation k n (fun c => maximumFull c k) = (n.descFactorial k : ℚ) / (n : ℚ) ^ k := by
  unfold expectation
  congr 1
  have hpt : ∀ w : Fin k → Fin n,
      maximumFull (occupied w) k = if Function.Injective w then 1 else 0 := by
    intro w
    rw [maximumFull_eq _ hk]
    have hle1 : fullFormula (occupied w) k ≤ 1 := by
      have hmem := fullFormula_mem (occupied w) (k := k)
      have hub : ∑ a : Fin n, min (occupied w a) (fullFormula (occupied w) k) ≤ k :=
        (Finset.sum_le_sum fun a _ => min_le_left _ _).trans_eq (sum_occupied w)
      nlinarith
    have hiff1 : 1 ≤ fullFormula (occupied w) k ↔ Function.Injective w := by
      constructor
      · intro h1
        have hfeq : fullFormula (occupied w) k = 1 := le_antisymm hle1 h1
        have hmem := fullFormula_mem (occupied w) (k := k)
        rw [hfeq, one_mul] at hmem
        have himg : ∑ a : Fin n, min (occupied w a) 1 = (Finset.univ.image w).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image w))]
          · refine Finset.sum_congr rfl fun a ha => ?_
            rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
            have hpos : 1 ≤ occupied w (w i) := by
              have := Finset.single_le_sum (f := fun j : Fin k => if w j = w i then 1 else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              simpa [occupied] using this
            simp [min_eq_right hpos]
          · intro a _ ha
            have hzero : occupied w a = 0 := Finset.sum_eq_zero fun i _ => by
              rw [if_neg]; intro h; exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
            simp [hzero]
        have hcard_eq : (Finset.univ.image w).card = k :=
          le_antisymm (Finset.card_image_le.trans_eq (by simp)) (himg ▸ hmem)
        have hfinj : Set.InjOn w (Finset.univ : Finset (Fin k)) := Finset.injOn_of_card_image_eq (by simpa using hcard_eq)
        exact fun i j hij => hfinj (Finset.mem_univ i) (Finset.mem_univ j) hij
      · intro hinj
        refine le_fullFormula_of_cond _ hk ?_
        rw [one_mul]
        refine le_of_eq ?_
        calc k = (Finset.univ.image w).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          _ = ∑ a : Fin n, min (occupied w a) 1 := by
                symm
                rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image w))]
                · rw [Finset.card_eq_sum_ones]
                  refine Finset.sum_congr rfl fun a ha => ?_
                  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
                  have hpos : 1 ≤ occupied w (w i) := by
                    have := Finset.single_le_sum (f := fun j : Fin k => if w j = w i then 1 else 0)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    simpa [occupied] using this
                  simp [min_eq_right hpos]
                · intro a _ ha
                  have hzero : occupied w a = 0 := Finset.sum_eq_zero fun i _ => by
                    rw [if_neg]; intro h; exact ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
                  simp [hzero]
    by_cases hinj : Function.Injective w
    · rw [if_pos hinj]; exact le_antisymm hle1 (hiff1.mpr hinj)
    · rw [if_neg hinj]; by_contra hne; exact hinj (hiff1.mp (by omega))
  simp_rw [hpt]
  have hcast :
      (∑ w : Fin k → Fin n, ((if Function.Injective w then 1 else 0 : ℕ) : ℚ)) =
        ((Finset.univ.filter fun w : Fin k → Fin n => Function.Injective w).card : ℚ) := by
    rw [Finset.card_filter]; simp
  rw [hcast]
  congr 1
  have hcard :
      (Finset.univ.filter fun w : Fin k → Fin n => Function.Injective w).card =
        Fintype.card (Fin k ↪ Fin n) :=
    Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg DFunLike.coe h)
      (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩)
  rw [hcard, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private def binomExcess (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), m.choose j * (if m < 2 * j then 2 * j - m else 0)

private lemma binomExcess_odd (r : ℕ) :
    binomExcess (2 * r + 1) = 2 * binomExcess (2 * r) + (2 * r).choose r := by
  unfold binomExcess
  have hstep :
      ∑ j ∈ Finset.range (2 * r + 2),
          (2 * r + 1).choose j * (if 2 * r + 1 < 2 * j then 2 * j - (2 * r + 1) else 0) =
        ∑ j ∈ Finset.range (2 * r + 1),
          (2 * r).choose j * (if 2 * r + 1 < 2 * j then 2 * j - (2 * r + 1) else 0) +
        ∑ j ∈ Finset.range (2 * r + 1),
          (2 * r).choose j * (if 2 * r + 1 < 2 * (j + 1) then 2 * (j + 1) - (2 * r + 1) else 0) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, mul_zero, add_zero, Nat.not_lt_zero,
      if_false, Nat.choose_succ_succ (2 * r), add_mul]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    rw [Finset.sum_range_succ' (fun j => (2 * r).choose j * if 2 * r + 1 < 2 * j then 2 * j - (2 * r + 1) else 0),
        Finset.sum_range_succ]
    simp [Nat.choose_eq_zero_of_lt (by omega : 2 * r < 2 * r + 1)]
  rw [hstep]
  have hcomb :
      ∑ j ∈ Finset.range (2 * r + 1),
        ((2 * r).choose j * (if 2 * r + 1 < 2 * j then 2 * j - (2 * r + 1) else 0) +
         (2 * r).choose j * (if 2 * r + 1 < 2 * (j + 1) then 2 * (j + 1) - (2 * r + 1) else 0)) =
      ∑ j ∈ Finset.range (2 * r + 1),
        (2 * ((2 * r).choose j * (if 2 * r < 2 * j then 2 * j - 2 * r else 0)) +
          if j = r then (2 * r).choose r else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = r
    · subst hj
      rw [if_pos rfl, if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      rw [show 2 * (j + 1) - (2 * j + 1) = 1 by omega]
      ring
    · rw [if_neg hj, add_zero]
      by_cases hgt : r < j
      · have h1 : 2 * r + 1 < 2 * j := by omega
        have h2 : 2 * r + 1 < 2 * (j + 1) := by omega
        have h3 : 2 * r < 2 * j := by omega
        rw [if_pos h1, if_pos h2, if_pos h3]
        have : (2 * j - (2 * r + 1)) + (2 * (j + 1) - (2 * r + 1)) = 2 * (2 * j - 2 * r) := by omega
        rw [← mul_add, this]; ring
      · have hlt : j < r := by omega
        have h1 : ¬ (2 * r + 1 < 2 * j) := by omega
        have h2 : ¬ (2 * r + 1 < 2 * (j + 1)) := by omega
        have h3 : ¬ (2 * r < 2 * j) := by omega
        rw [if_neg h1, if_neg h2, if_neg h3]; simp
  rw [← Finset.sum_add_distrib, hcomb, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr (by omega))]

private lemma binomExcess_even_succ (r : ℕ) :
    binomExcess (2 * r + 2) = 2 * binomExcess (2 * r + 1) := by
  unfold binomExcess
  have hstep :
      ∑ j ∈ Finset.range (2 * r + 3),
          (2 * r + 2).choose j * (if 2 * r + 2 < 2 * j then 2 * j - (2 * r + 2) else 0) =
        ∑ j ∈ Finset.range (2 * r + 2),
          (2 * r + 1).choose j * (if 2 * r + 2 < 2 * j then 2 * j - (2 * r + 2) else 0) +
        ∑ j ∈ Finset.range (2 * r + 2),
          (2 * r + 1).choose j * (if 2 * r + 2 < 2 * (j + 1) then 2 * (j + 1) - (2 * r + 2) else 0) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_mul, mul_zero, add_zero, Nat.not_lt_zero,
      if_false, Nat.choose_succ_succ (2 * r + 1), add_mul]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    rw [Finset.sum_range_succ' (fun j => (2 * r + 1).choose j * if 2 * r + 2 < 2 * j then 2 * j - (2 * r + 2) else 0),
        Finset.sum_range_succ]
    simp [Nat.choose_eq_zero_of_lt (by omega : 2 * r + 1 < 2 * r + 2)]
  rw [hstep, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hgt : r < j
  · have h1 : 2 * r + 2 < 2 * (j + 1) := by omega
    have h2 : 2 * r + 1 < 2 * j := by omega
    rw [if_pos h1, if_pos h2]
    by_cases h3 : 2 * r + 2 < 2 * j
    · rw [if_pos h3]
      have : (2 * j - (2 * r + 2)) + (2 * (j + 1) - (2 * r + 2)) = 2 * (2 * j - (2 * r + 1)) := by omega
      rw [← mul_add, this]; ring
    · rw [if_neg h3]
      have : 2 * (j + 1) - (2 * r + 2) = 2 * (2 * j - (2 * r + 1)) := by omega
      rw [mul_zero, zero_add, this]; ring
  · have h1 : ¬ (2 * r + 2 < 2 * j) := by omega
    have h2 : ¬ (2 * r + 2 < 2 * (j + 1)) := by omega
    have h3 : ¬ (2 * r + 1 < 2 * j) := by omega
    rw [if_neg h1, if_neg h2, if_neg h3]; ring

private lemma binomExcess_eq (r : ℕ) :
    binomExcess (2 * r) = r * (2 * r).choose r ∧
    binomExcess (2 * r + 1) = (2 * r + 1) * (2 * r).choose r := by
  induction r with
  | zero => simp [binomExcess, Finset.sum_range_succ]
  | succ r ih =>
    have hev : binomExcess (2 * (r + 1)) = (r + 1) * (2 * (r + 1)).choose (r + 1) := by
      have h1 : 2 * (r + 1) = 2 * r + 2 := by ring
      rw [h1, binomExcess_even_succ, ih.2]
      have hc : (r + 1) * (2 * r + 2).choose (r + 1) = 2 * (2 * r + 1) * (2 * r).choose r := by
        have hstep2 := Nat.add_one_mul_choose_eq (2 * r) r
        have hsym : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
          have := Nat.choose_symm (by omega : r ≤ 2 * r + 1)
          have hsub : 2 * r + 1 - r = r + 1 := by omega
          rwa [hsub] at this
        have hpas : (2 * r + 2).choose (r + 1) = 2 * (2 * r + 1).choose r := by
          have := Nat.choose_succ_succ (2 * r + 1) r
          rw [hsym] at this
          exact this.trans (by ring)
        have h2 : (r + 1) * (2 * r + 1).choose r = (2 * r + 1) * (2 * r).choose r := by
          rw [← hsym]; linarith [hstep2]
        rw [hpas]
        linarith
      linarith
    have hod : binomExcess (2 * (r + 1) + 1) = (2 * (r + 1) + 1) * (2 * (r + 1)).choose (r + 1) := by
      rw [binomExcess_odd, hev]
      ring
    exact ⟨hev, hod⟩

private lemma sum_max_binom (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), m.choose j * max j (m - j) = m * 2 ^ m / 2 + binomExcess m ∧
    ∑ j ∈ Finset.range (m + 1), m.choose j * min j (m - j) +
      ∑ j ∈ Finset.range (m + 1), m.choose j * max j (m - j) = m * 2 ^ m := by
  have hsum_add :
      ∑ j ∈ Finset.range (m + 1), m.choose j * min j (m - j) +
        ∑ j ∈ Finset.range (m + 1), m.choose j * max j (m - j) = m * 2 ^ m := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j ∈ Finset.range (m + 1), (m.choose j * min j (m - j) + m.choose j * max j (m - j))
        = ∑ j ∈ Finset.range (m + 1), m.choose j * m := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have := Finset.mem_range.mp hj
            rw [← mul_add, min_add_max]; congr 1; omega
      _ = m * ∑ j ∈ Finset.range (m + 1), m.choose j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = m * 2 ^ m := by rw [Nat.sum_range_choose]
  have h2max :
      2 * ∑ j ∈ Finset.range (m + 1), m.choose j * max j (m - j) = m * 2 ^ m + 2 * binomExcess m := by
    have hdiff :
        ∑ j ∈ Finset.range (m + 1), m.choose j * (if m < 2 * j then 2 * j - m else m - 2 * j) =
          2 * binomExcess m := by
      have hsym :
          ∑ j ∈ Finset.range (m + 1), m.choose j * (if m < 2 * j then 0 else m - 2 * j) =
            binomExcess m := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show m + 1 - 1 - j = m - j by omega, Nat.choose_symm hjm]
        congr 1
        split_ifs <;> omega
      have hbe : 2 * binomExcess m = binomExcess m + binomExcess m := two_mul _
      rw [hbe]
      conv_rhs => arg 2; rw [← hsym]
      rw [binomExcess, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_add]
      congr 1
      split_ifs <;> omega
    rw [Finset.mul_sum, ← hdiff]
    calc ∑ j ∈ Finset.range (m + 1), 2 * (m.choose j * max j (m - j))
        = ∑ j ∈ Finset.range (m + 1),
            (m.choose j * m + m.choose j * (if m < 2 * j then 2 * j - m else m - 2 * j)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have := Finset.mem_range.mp hj
            have h : 2 * max j (m - j) = m + (if m < 2 * j then 2 * j - m else m - 2 * j) := by split_ifs <;> omega
            calc 2 * (m.choose j * max j (m - j)) = m.choose j * (2 * max j (m - j)) := by ring
              _ = m.choose j * (m + if m < 2 * j then 2 * j - m else m - 2 * j) := by rw [h]
              _ = m.choose j * m + m.choose j * (if m < 2 * j then 2 * j - m else m - 2 * j) := by ring
      _ = m * 2 ^ m + ∑ j ∈ Finset.range (m + 1),
            m.choose j * (if m < 2 * j then 2 * j - m else m - 2 * j) := by
            rw [Finset.sum_add_distrib]
            congr 1
            rw [← Finset.sum_mul, Nat.sum_range_choose, mul_comm]
  have heven : 2 ∣ m * 2 ^ m := by
    cases m with
    | zero => simp
    | succ m =>
      refine ⟨(m + 1) * 2 ^ m, ?_⟩
      ring
  exact ⟨by omega, hsum_add⟩

private lemma expectation_two_two (m : ℕ) :
    expectation m 2 (fun c => minimumGroups c 2) =
      (m : ℚ) / 2 + (binomExcess m : ℚ) / (2 : ℚ) ^ m ∧
    expectation m 2 (fun c => maximumFull c 2) =
      (m : ℚ) / 2 - (binomExcess m : ℚ) / (2 : ℚ) ^ m := by
  have hmin_sum :
      ∑ w : Fin m → Fin 2, (minimumGroups (occupied w) 2 : ℕ) =
        ∑ j ∈ Finset.range (m + 1), m.choose j * max j (m - j) := by
    have hpt : ∀ w : Fin m → Fin 2,
        minimumGroups (occupied w) 2 = max (occupied w 0) (m - occupied w 0) := by
      intro w
      rw [minimumGroups_eq _ (by norm_num), (formulas_eq_n (by norm_num) (occupied w)).1]
      have htot : occupied w 0 + occupied w 1 = m := by
        simpa [Fin.sum_univ_two] using sum_occupied w
      have hsup : univ.sup (occupied w) = max (occupied w 0) (occupied w 1) := by
        apply le_antisymm
        · exact Finset.sup_le fun a _ => by fin_cases a <;> simp
        · exact max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1))
      rw [hsup]; omega
    simp_rw [hpt]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin m → Fin 2 => occupied w 0)
      (t := Finset.range (m + 1)) (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := sum_occupied w; rw [Fin.sum_univ_two] at this; omega)))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hconst : ∀ w ∈ Finset.univ.filter (fun w : Fin m → Fin 2 => occupied w 0 = j),
        max (occupied w 0) (m - occupied w 0) = max j (m - j) := fun w hw => by
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    refine (Finset.card_bij
      (fun w _ => Finset.univ.filter fun i : Fin m => w i = 0) ?_ ?_ ?_).trans
      (Finset.card_powersetCard j (Finset.univ : Finset (Fin m)) |>.trans (by simp))
    · intro w hw
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have h := (Finset.mem_filter.mp hw).2; simp only [occupied] at h; rwa [← Finset.card_filter] at h
    · intro w₁ _ w₂ _ heq
      funext i
      have hi : (w₁ i = 0) ↔ (w₂ i = 0) := by
        have := Finset.ext_iff.mp heq i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
      have hv1 := (w₁ i).isLt
      have hv2 := (w₂ i).isLt
      have hv : (w₁ i).val = 0 ↔ (w₂ i).val = 0 := by simpa only [Fin.ext_iff, Fin.val_zero] using hi
      exact Fin.ext (by omega)
    · intro s hs
      have hsc : s.card = j := (Finset.mem_powersetCard.mp hs).2
      refine ⟨fun i => if i ∈ s then 0 else 1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [occupied]
        calc (∑ i : Fin m, if (if i ∈ s then (0 : Fin 2) else 1) = 0 then 1 else 0)
            = ∑ i : Fin m, if i ∈ s then 1 else 0 :=
                Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [h]
          _ = s.card := by rw [← Finset.card_filter]; simp
          _ = j := hsc
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_cases h : i ∈ s <;> simp [h]
  have hsum_pair :
      ∑ w : Fin m → Fin 2, (minimumGroups (occupied w) 2 : ℚ) +
        ∑ w : Fin m → Fin 2, (maximumFull (occupied w) 2 : ℚ) = (m : ℚ) * (2 : ℚ) ^ m := by
    have hpt : ∀ w : Fin m → Fin 2,
        minimumGroups (occupied w) 2 + maximumFull (occupied w) 2 = m := by
      intro w
      rw [minimumGroups_eq _ (by norm_num), maximumFull_eq _ (by norm_num)]
      have h := formulas_eq_n (by norm_num : 0 < 2) (occupied w)
      rw [h.1, h.2]
      have htot : occupied w 0 + occupied w 1 = m := by
        simpa [Fin.sum_univ_two] using sum_occupied w
      have hsup : univ.sup (occupied w) = max (occupied w 0) (occupied w 1) := by
        apply le_antisymm
        · exact Finset.sup_le fun a _ => by fin_cases a <;> simp
        · exact max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1))
      have hinf : univ.inf' ⟨0, mem_univ _⟩ (occupied w) = min (occupied w 0) (occupied w 1) := by
        apply le_antisymm
        · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))
        · exact Finset.le_inf' _ _ fun a _ => by fin_cases a <;> simp
      rw [hsup, hinf, max_add_min, htot]
    rw [← Finset.sum_add_distrib]
    exact_mod_cast (by
      calc ∑ w : Fin m → Fin 2, (minimumGroups (occupied w) 2 + maximumFull (occupied w) 2)
          = ∑ _w : Fin m → Fin 2, m := Finset.sum_congr rfl fun w _ => hpt w
        _ = m * 2 ^ m := by simp [mul_comm])
  have hmax := (sum_max_binom m).1
  have h2pow : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hmin_q : expectation m 2 (fun c => minimumGroups c 2) =
      (m : ℚ) / 2 + (binomExcess m : ℚ) / (2 : ℚ) ^ m := by
    unfold expectation
    have hnat : (∑ w : Fin m → Fin 2, minimumGroups (occupied w) 2 : ℕ) * 2 =
        m * 2 ^ m + 2 * binomExcess m := by
      rw [hmin_sum]
      have h := (sum_max_binom m).1
      cases m with
      | zero => simp [binomExcess, Finset.sum_range_succ] at h ⊢
      | succ m =>
        have hdiv : (m + 1) * 2 ^ (m + 1) / 2 * 2 = (m + 1) * 2 ^ (m + 1) := by
          have : (m + 1) * 2 ^ (m + 1) = ((m + 1) * 2 ^ m) * 2 := by ring
          rw [this, Nat.mul_div_cancel _ (by norm_num)]
        omega
    have hq : (∑ w : Fin m → Fin 2, (minimumGroups (occupied w) 2 : ℚ)) * 2 =
        (m : ℚ) * (2 : ℚ) ^ m + 2 * (binomExcess m : ℚ) := by exact_mod_cast hnat
    have h2p : ((2 : ℕ) : ℚ) ^ m = (2 : ℚ) ^ m := by norm_num
    rw [h2p]
    field_simp
    linarith
  refine ⟨hmin_q, ?_⟩
  unfold expectation at hmin_q ⊢
  have hsum_q : (∑ w : Fin m → Fin 2, (maximumFull (occupied w) 2 : ℚ)) =
      (m : ℚ) * (2 : ℚ) ^ m - ∑ w : Fin m → Fin 2, (minimumGroups (occupied w) 2 : ℚ) := by linarith
  have h2p : ((2 : ℕ) : ℚ) ^ m = (2 : ℚ) ^ m := by norm_num
  rw [hsum_q, h2p, sub_div, mul_div_cancel_right₀ _ h2pow]
  rw [h2p] at hmin_q
  linarith

private lemma central_binom_lb (r : ℕ) (hr : 1 ≤ r) :
    (1 : ℝ) / (2 * Real.sqrt r) ≤ ((2 * r).choose r : ℝ) / 4 ^ r := by
  have hsq : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / (4 * (k : ℝ)) ≤ (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; norm_num
      · have hk1 : 1 ≤ k := by omega
        have hih := ih hk1
        have hrat : (2 * (k + 1)).choose (k + 1) * (k + 1) =
            2 * (2 * k + 1) * (2 * k).choose k := by
          have hstep2 := Nat.add_one_mul_choose_eq (2 * k) k
          have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
            have := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
            have hsub : 2 * k + 1 - k = k + 1 := by omega
            rwa [hsub] at this
          have hpas : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
            have := Nat.choose_succ_succ (2 * k + 1) k
            rw [hsym] at this
            exact this.trans (by ring)
          have h2 : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
            rw [← hsym]; linarith [hstep2]
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, hpas]
          linarith
        have hrec : ((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1) =
            ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) * (((2 * k).choose k : ℝ) / 4 ^ k) := by
          have hrat_r : ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
              2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by exact_mod_cast hrat
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h4pos : (0 : ℝ) < 4 ^ k := by positivity
          rw [pow_succ]
          field_simp
          linarith
        rw [hrec, mul_pow]
        have hfac : ((k : ℝ)) / ((k : ℝ) + 1) ≤ ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2 := by
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [div_pow, div_le_div_iff₀ hkpos (by positivity)]
          nlinarith
        calc (1 : ℝ) / (4 * ((k + 1 : ℕ) : ℝ))
            = ((k : ℝ) / ((k : ℝ) + 1)) * (1 / (4 * (k : ℝ))) := by
                have hk0r : (k : ℝ) ≠ 0 := by positivity
                have hk1r : (k : ℝ) + 1 ≠ 0 := by positivity
                push_cast; field_simp
          _ ≤ ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2 *
                (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 :=
                mul_le_mul hfac hih (by positivity) (by positivity)
  have h1 := hsq r hr
  have hrpos : (0 : ℝ) < r := by positivity
  have hlhs_sq : (1 / (2 * Real.sqrt r)) ^ 2 = 1 / (4 * (r : ℝ)) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hrpos)]; norm_num
  rw [← hlhs_sq] at h1
  exact le_of_sq_le_sq h1 (by positivity)

private lemma two_two_sqrt_lb (m : ℕ) (hm : 1 ≤ m) :
    (1 / 4 : ℝ) * Real.sqrt m ≤
      (expectation m 2 (fun c => minimumGroups c 2) : ℝ) - (m : ℝ) / 2 ∧
    (1 / 4 : ℝ) * Real.sqrt m ≤
      (m : ℝ) / 2 - (expectation m 2 (fun c => maximumFull c 2) : ℝ) := by
  have heq := expectation_two_two m
  have hdiff1 : (expectation m 2 (fun c => minimumGroups c 2) : ℝ) - (m : ℝ) / 2 =
      (binomExcess m : ℝ) / (2 : ℝ) ^ m := by
    have : (expectation m 2 (fun c => minimumGroups c 2) : ℝ) =
        (m : ℝ) / 2 + (binomExcess m : ℝ) / (2 : ℝ) ^ m := by
      rw [heq.1]; push_cast; rfl
    linarith
  have hdiff2 : (m : ℝ) / 2 - (expectation m 2 (fun c => maximumFull c 2) : ℝ) =
      (binomExcess m : ℝ) / (2 : ℝ) ^ m := by
    have : (expectation m 2 (fun c => maximumFull c 2) : ℝ) =
        (m : ℝ) / 2 - (binomExcess m : ℝ) / (2 : ℝ) ^ m := by
      rw [heq.2]; push_cast; rfl
    linarith
  have hlb : (1 / 4 : ℝ) * Real.sqrt m ≤ (binomExcess m : ℝ) / (2 : ℝ) ^ m := by
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · have hr : 1 ≤ r := by omega
      rw [(binomExcess_eq r).1]
      have hcb := central_binom_lb r hr
      have h4 : (2 : ℝ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
      have hval : ((r * (2 * r).choose r : ℕ) : ℝ) / (2 : ℝ) ^ (2 * r) =
          (r : ℝ) * (((2 * r).choose r : ℝ) / 4 ^ r) := by rw [h4, Nat.cast_mul, mul_div_assoc]
      rw [hval]
      have hrpos : (0 : ℝ) < r := by positivity
      calc (1 / 4 : ℝ) * Real.sqrt (2 * r : ℕ)
          ≤ Real.sqrt r / 2 := by
              refine le_of_sq_le_sq ?_ (by positivity)
              simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (le_of_lt hrpos)]
              push_cast; nlinarith
        _ = (r : ℝ) * (1 / (2 * Real.sqrt r)) := by
              have hsq : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt (le_of_lt hrpos)
              have hsne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrpos)
              field_simp; linarith
        _ ≤ (r : ℝ) * (((2 * r).choose r : ℝ) / 4 ^ r) :=
              mul_le_mul_of_nonneg_left hcb (le_of_lt hrpos)
    · rw [(binomExcess_eq r).2]
      by_cases hr0 : r = 0
      · subst hr0; norm_num
      · have hr : 1 ≤ r := by omega
        have hcb := central_binom_lb r hr
        have h4 : (2 : ℝ) ^ (2 * r + 1) = 2 * 4 ^ r := by rw [pow_succ', pow_mul]; norm_num
        have hval : (((2 * r + 1) * (2 * r).choose r : ℕ) : ℝ) / (2 : ℝ) ^ (2 * r + 1) =
            ((2 * (r : ℝ) + 1) / 2) * (((2 * r).choose r : ℝ) / 4 ^ r) := by
          rw [h4, Nat.cast_mul]; push_cast; ring
        rw [hval]
        have hrpos : (0 : ℝ) < r := by positivity
        calc (1 / 4 : ℝ) * Real.sqrt (2 * r + 1 : ℕ)
            ≤ ((2 * (r : ℝ) + 1) / 2) * (1 / (2 * Real.sqrt r)) := by
                refine le_of_sq_le_sq ?_ (by positivity)
                simp only [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (le_of_lt hrpos)]
                push_cast
                have h1 : (0 : ℝ) < (r : ℝ) := hrpos
                field_simp
                nlinarith
          _ ≤ ((2 * (r : ℝ) + 1) / 2) * (((2 * r).choose r : ℝ) / 4 ^ r) :=
                mul_le_mul_of_nonneg_left hcb (by positivity)
  rw [hdiff1, hdiff2]
  exact ⟨hlb, hlb⟩

private lemma sum_sq_occupied_centered (m n : ℕ) (hn : 0 < n) (a : Fin n) :
    (∑ w : Fin m → Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2) / (n : ℝ) ^ m =
      (m : ℝ) / n * (1 - 1 / n) := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hpow : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  have hsum1 : ∑ w : Fin m → Fin n, (occupied w a : ℝ) = (m : ℝ) * (n : ℝ) ^ (m - 1) := by
    simp only [occupied, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    have hi : ∀ i : Fin m,
        ∑ w : Fin m → Fin n, (if w i = a then (1 : ℝ) else 0) = (n : ℝ) ^ (m - 1) := by
      intro i
      rw [show (∑ w : Fin m → Fin n, if w i = a then (1 : ℝ) else 0) = ((Finset.univ.filter fun w : Fin m → Fin n => w i = a).card : ℝ) by rw [Finset.card_filter]; simp]
      have hcard :
          (Finset.univ.filter fun w : Fin m → Fin n => w i = a).card = n ^ (m - 1) := by
        let e : {w : Fin m → Fin n // w i = a} ≃ ({j : Fin m // j ≠ i} → Fin n) :=
          { toFun := fun w j => w.1 j.1
            invFun := fun f =>
              ⟨fun j => if h : j = i then a else f ⟨j, h⟩, by simp⟩
            left_inv := fun ⟨w, hw⟩ => Subtype.ext <| funext fun j => by
              by_cases h : j = i <;> simp [h, hw]
            right_inv := fun f => funext fun ⟨j, hj⟩ => by simp [hj] }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
        congr 1
        simp [Fintype.card_subtype_compl]
      rw [hcard, Nat.cast_pow]
    simp [hi]
  have hsum2 : ∑ w : Fin m → Fin n, (occupied w a : ℝ) ^ 2 =
      (m : ℝ) * (n : ℝ) ^ (m - 1) + (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (n : ℝ) ^ (m - 2) := by
    have hexp : ∀ w : Fin m → Fin n,
        (occupied w a : ℝ) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            if w i = a ∧ w j = a then (1 : ℝ) else 0 := by
      intro w
      simp only [occupied, sq, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : w i = a <;> by_cases hj : w j = a <;> simp [hi, hj]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hdiag : ∀ i : Fin m,
        ∑ w : Fin m → Fin n, ∑ j : Fin m, (if w i = a ∧ w j = a then (1 : ℝ) else 0) =
          (n : ℝ) ^ (m - 1) + ((m - 1 : ℕ) : ℝ) * (n : ℝ) ^ (m - 2) := by
      intro i
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · have : ∀ w : Fin m → Fin n,
            (if w i = a ∧ w i = a then (1 : ℝ) else 0) = if w i = a then 1 else 0 := by
          intro w; simp
        simp_rw [this]
        rw [show (∑ w : Fin m → Fin n, if w i = a then (1 : ℝ) else 0) = ((Finset.univ.filter fun w : Fin m → Fin n => w i = a).card : ℝ) by rw [Finset.card_filter]; simp]
        have hcard :
            (Finset.univ.filter fun w : Fin m → Fin n => w i = a).card = n ^ (m - 1) := by
          let e : {w : Fin m → Fin n // w i = a} ≃ ({j : Fin m // j ≠ i} → Fin n) :=
            { toFun := fun w j => w.1 j.1
              invFun := fun f => ⟨fun j => if h : j = i then a else f ⟨j, h⟩, by simp⟩
              left_inv := fun ⟨w, hw⟩ => Subtype.ext <| funext fun j => by
                by_cases h : j = i <;> simp [h, hw]
              right_inv := fun f => funext fun ⟨j, hj⟩ => by simp [hj] }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
          congr 1
          simp [Fintype.card_subtype_compl]
        rw [hcard, Nat.cast_pow]
      · have hpair : ∀ j ∈ Finset.univ.erase i,
            ∑ w : Fin m → Fin n, (if w i = a ∧ w j = a then (1 : ℝ) else 0) =
              (n : ℝ) ^ (m - 2) := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          rw [show (∑ w : Fin m → Fin n, if w i = a ∧ w j = a then (1 : ℝ) else 0) = ((Finset.univ.filter fun w : Fin m → Fin n => w i = a ∧ w j = a).card : ℝ) by rw [Finset.card_filter]; simp]
          have hcard :
              (Finset.univ.filter fun w : Fin m → Fin n => w i = a ∧ w j = a).card =
                n ^ (m - 2) := by
            let e : {w : Fin m → Fin n // w i = a ∧ w j = a} ≃
                ({t : Fin m // t ≠ i ∧ t ≠ j} → Fin n) :=
              { toFun := fun w t => w.1 t.1
                invFun := fun f =>
                  ⟨fun t => if h1 : t = i then a else if h2 : t = j then a else f ⟨t, h1, h2⟩,
                    by simp [hji]⟩
                left_inv := fun ⟨w, hwi, hwj⟩ => Subtype.ext <| funext fun t => by
                  by_cases h1 : t = i
                  · simp [h1, hwi]
                  · by_cases h2 : t = j
                    · simp [h1, h2, hwj]
                    · simp [h1, h2]
                right_inv := fun f => funext fun ⟨t, h1, h2⟩ => by simp [h1, h2] }
            rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
            congr 1
            have hc : (Finset.univ.filter fun t : Fin m => t ≠ i ∧ t ≠ j) =
                (Finset.univ.erase i).erase j := by
              ext t; simp [and_comm]
            have heq_t : Fintype.card {t : Fin m // t ≠ i ∧ t ≠ j} =
                (Finset.univ.filter fun t : Fin m => t ≠ i ∧ t ≠ j).card := by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
            rw [heq_t, hc, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            omega
          rw [hcard, Nat.cast_pow]
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul]
    simp_rw [hdiag]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  cases m with
  | zero => simp [occupied]
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, zero_mul, add_zero] at hsum1 hsum2 ⊢
      have hexp : ∀ w : Fin 1 → Fin n,
          ((occupied w a : ℝ) - (1 : ℝ) / n) ^ 2 =
            (occupied w a : ℝ) ^ 2 - 2 / n * (occupied w a : ℝ) + (1 / n) ^ 2 := by
        intro w; ring
      simp_rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum2, hsum1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    | succ m =>
      have hexp : ∀ w : Fin (m + 2) → Fin n,
          ((occupied w a : ℝ) - ((m + 2 : ℕ) : ℝ) / n) ^ 2 =
            (occupied w a : ℝ) ^ 2 - 2 * ((m + 2 : ℕ) : ℝ) / n * (occupied w a : ℝ) +
              (((m + 2 : ℕ) : ℝ) / n) ^ 2 := by
        intro w; ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum2, hsum1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      have hp1 : (n : ℝ) ^ (m + 2) = (n : ℝ) ^ (m + 1) * n := by ring
      have hp2 : (n : ℝ) ^ (m + 1) = (n : ℝ) ^ m * n := by ring
      rw [Nat.cast_pow, hp1, hp2]
      push_cast
      field_simp
      ring

private lemma const_bounds (m n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) (hm : 1 ≤ m) :
    (m : ℝ) / k ≤ (expectation m n (fun c => minimumGroups c k) : ℝ) ∧
    (expectation m n (fun c => minimumGroups c k) : ℝ) ≤
      (m : ℝ) / k + 1 + ((n - 1 : ℕ) : ℝ) * k / (4 * ((n - k : ℕ) : ℝ)) ∧
    (m : ℝ) / k - 1 - 4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * k / ((n - k : ℕ) : ℝ) ^ 2 ≤
      (expectation m n (fun c => maximumFull c k) : ℝ) ∧
    (expectation m n (fun c => maximumFull c k) : ℝ) ≤ (m : ℝ) / k := by
  have hn : 0 < n := lt_trans hk hkn
  have hkpos : 0 < k := hk
  have hnR : (0 : ℝ) < n := by positivity
  have hkR : (0 : ℝ) < k := by positivity
  have hnkR : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by omega
    positivity
  have hnk_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub (le_of_lt hkn)
  have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  have hpow : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  set δ : ℝ := (m : ℝ) / k - (m : ℝ) / n
  have hδ_eq : δ = (m : ℝ) * ((n - k : ℕ) : ℝ) / ((n : ℝ) * k) := by
    simp only [δ, hnk_eq]; field_simp
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hvar_sum :
      (∑ w : Fin m → Fin n, ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2) / (n : ℝ) ^ m =
        (m : ℝ) * (1 - 1 / n) := by
    rw [Finset.sum_comm, Finset.sum_div]
    simp_rw [sum_sq_occupied_centered m n hn]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmin_lb : (m : ℝ) / k ≤ (expectation m n (fun c => minimumGroups c k) : ℝ) := by
    have hpt : ∀ w : Fin m → Fin n, (m : ℝ) / k ≤ (minimumGroups (occupied w) k : ℝ) := by
      intro w
      rw [minimumGroups_eq _ hkpos]
      have h1 : (m + k - 1) / k ≤ smallFormula (occupied w) k := by
        simp only [smallFormula, sum_occupied]; exact le_max_left _ _
      have h2 : (m : ℝ) ≤ (((m + k - 1) / k : ℕ) : ℝ) * k := by
        have hmod := Nat.div_add_mod (m + k - 1) k
        have hmlt := Nat.mod_lt (m + k - 1) hkpos
        exact_mod_cast (by rw [mul_comm] at hmod; omega : m ≤ ((m + k - 1) / k) * k)
      calc (m : ℝ) / k ≤ (((m + k - 1) / k : ℕ) : ℝ) := (div_le_iff₀ hkR).mpr h2
        _ ≤ (smallFormula (occupied w) k : ℝ) := by exact_mod_cast h1
    have havg : (expectation m n (fun c => minimumGroups c k) : ℝ) =
        (∑ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ)) / (n : ℝ) ^ m := by
      unfold expectation; push_cast; rfl
    rw [havg, le_div_iff₀ hpow]
    calc (m : ℝ) / k * (n : ℝ) ^ m
        = ∑ _w : Fin m → Fin n, (m : ℝ) / k := by simp [mul_comm]
      _ ≤ ∑ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ) := Finset.sum_le_sum fun w _ => hpt w
  have hmin_ub : (expectation m n (fun c => minimumGroups c k) : ℝ) ≤
      (m : ℝ) / k + 1 + ((n - 1 : ℕ) : ℝ) * k / (4 * ((n - k : ℕ) : ℝ)) := by
    have hpt : ∀ w : Fin m → Fin n,
        (minimumGroups (occupied w) k : ℝ) ≤
          (m : ℝ) / k + 1 + ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / (4 * δ) := by
      intro w
      rw [minimumGroups_eq _ hkpos]
      simp only [smallFormula, sum_occupied, Nat.cast_max]
      refine max_le ?_ ?_
      · have hceil : (((m + k - 1) / k : ℕ) : ℝ) ≤ (m : ℝ) / k + 1 := by
          have : (m + k - 1) / k * k ≤ m + k - 1 := Nat.div_mul_le_self _ _
          have hr : (((m + k - 1) / k : ℕ) : ℝ) * k ≤ (m : ℝ) + k := by
            exact_mod_cast (by omega : (m + k - 1) / k * k ≤ m + k)
          have := (le_div_iff₀ hkR).mpr (by linarith : (((m + k - 1) / k : ℕ) : ℝ) * k ≤ (m : ℝ) + k)
          have hdiv : ((m : ℝ) + k) / k = (m : ℝ) / k + 1 := by field_simp
          linarith
        have hnn : 0 ≤ ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / (4 * δ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        rcases Finset.exists_mem_eq_sup _ hne (occupied w) with ⟨a0, _, ha0⟩
        rw [ha0]
        have ham : (occupied w a0 : ℝ) - (m : ℝ) / k ≤
            ((occupied w a0 : ℝ) - (m : ℝ) / n) ^ 2 / (4 * δ) := by
          rw [le_div_iff₀ (by positivity)]
          have hsub : (occupied w a0 : ℝ) - (m : ℝ) / k =
              ((occupied w a0 : ℝ) - (m : ℝ) / n) - δ := by simp only [δ]; ring
          rw [hsub]
          nlinarith [sq_nonneg (((occupied w a0 : ℝ) - (m : ℝ) / n) - 2 * δ)]
        have hle_sum : ((occupied w a0 : ℝ) - (m : ℝ) / n) ^ 2 / (4 * δ) ≤
            ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / (4 * δ) :=
          Finset.single_le_sum (f := fun a : Fin n => ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / (4 * δ)) (fun _ _ => by positivity) (Finset.mem_univ a0)
        linarith
    have havg : (expectation m n (fun c => minimumGroups c k) : ℝ) =
        (∑ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ)) / (n : ℝ) ^ m := by
      unfold expectation; push_cast; rfl
    rw [havg]
    calc (∑ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ)) / (n : ℝ) ^ m
        ≤ (∑ w : Fin m → Fin n,
            ((m : ℝ) / k + 1 + ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / (4 * δ))) /
              (n : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpt w) (le_of_lt hpow)
      _ = (m : ℝ) / k + 1 +
            ((∑ w : Fin m → Fin n, ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2) / (n : ℝ) ^ m) /
              (4 * δ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, add_div,
              mul_div_cancel_left₀ _ (ne_of_gt hpow)]
            simp_rw [← Finset.sum_div]
            ring
      _ = (m : ℝ) / k + 1 + ((n - 1 : ℕ) : ℝ) * k / (4 * ((n - k : ℕ) : ℝ)) := by
            rw [hvar_sum, hδ_eq, hnm1_eq]; field_simp
  have hmax_ub : (expectation m n (fun c => maximumFull c k) : ℝ) ≤ (m : ℝ) / k := by
    have hpt : ∀ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ) ≤ (m : ℝ) / k := by
      intro w
      rw [maximumFull_eq _ hkpos, le_div_iff₀ hkR]
      have h1 : fullFormula (occupied w) k * k ≤ m :=
        (fullFormula_mem _).trans ((Finset.sum_le_sum fun a _ => min_le_left _ _).trans_eq (sum_occupied w))
      exact_mod_cast h1
    have havg : (expectation m n (fun c => maximumFull c k) : ℝ) =
        (∑ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ)) / (n : ℝ) ^ m := by
      unfold expectation; push_cast; rfl
    rw [havg, div_le_iff₀ hpow]
    calc ∑ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ)
        ≤ ∑ _w : Fin m → Fin n, (m : ℝ) / k := Finset.sum_le_sum fun w _ => hpt w
      _ = (m : ℝ) / k * (n : ℝ) ^ m := by simp [mul_comm]
  have hmax_lb :
      (m : ℝ) / k - 1 - 4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * k / ((n - k : ℕ) : ℝ) ^ 2 ≤
        (expectation m n (fun c => maximumFull c k) : ℝ) := by
    have hpt : ∀ w : Fin m → Fin n,
        (m : ℝ) / k - 1 -
          ((m : ℝ) / k) * ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / δ ^ 2 ≤
            (maximumFull (occupied w) k : ℝ) := by
      intro w
      rw [maximumFull_eq _ hkpos]
      by_cases hall : ∀ a : Fin n, occupied w a ≤ m / k
      · have hge : m / k ≤ fullFormula (occupied w) k :=
          le_fullFormula_of_cond _ hkpos <| by
            have h1 : (m / k) * k ≤ m := Nat.div_mul_le_self m k
            calc (m / k) * k ≤ m := h1
              _ = ∑ a : Fin n, occupied w a := (sum_occupied w).symm
              _ = ∑ a : Fin n, min (occupied w a) (m / k) :=
                    Finset.sum_congr rfl fun a _ => (min_eq_left (hall a)).symm
        have hfl : (m : ℝ) / k - 1 ≤ ((m / k : ℕ) : ℝ) := by
          have : m < (m / k + 1) * k := by
            have hmod := Nat.div_add_mod m k
            have hmlt := Nat.mod_lt m hkpos
            nlinarith
          have hr : (m : ℝ) ≤ (((m / k : ℕ) : ℝ) + 1) * k := by exact_mod_cast le_of_lt this
          have := (div_le_iff₀ hkR).mpr hr
          linarith
        have hnn : 0 ≤ ((m : ℝ) / k) * ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / δ ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        have hgeR : ((m / k : ℕ) : ℝ) ≤ (fullFormula (occupied w) k : ℝ) := by exact_mod_cast hge
        linarith
      · push_neg at hall
        rcases hall with ⟨a0, ha0⟩
        have hgt : (m : ℝ) / k < (occupied w a0 : ℝ) := by
          have h1 : m / k + 1 ≤ occupied w a0 := ha0
          have h2 : m < (m / k + 1) * k := by
            have hmod := Nat.div_add_mod m k
            have hmlt := Nat.mod_lt m hkpos
            nlinarith
          have h3 : (m : ℝ) < (occupied w a0 : ℝ) * k := by
            exact_mod_cast (lt_of_lt_of_le h2 (Nat.mul_le_mul_right k h1))
          exact (div_lt_iff₀ hkR).mpr h3
        have hge1 : 1 ≤ ((occupied w a0 : ℝ) - (m : ℝ) / n) ^ 2 / δ ^ 2 := by
          rw [one_le_div (by positivity)]
          have hsub : δ < (occupied w a0 : ℝ) - (m : ℝ) / n := by simp only [δ]; linarith
          nlinarith
        have hsum1 : 1 ≤ ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / δ ^ 2 :=
          hge1.trans (Finset.single_le_sum (f := fun a : Fin n => ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / δ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a0))
        have hmul : (m : ℝ) / k ≤
            ((m : ℝ) / k) * ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / δ ^ 2 :=
          le_mul_of_one_le_right (by positivity) hsum1
        have hnn : (0 : ℝ) ≤ (fullFormula (occupied w) k : ℝ) := by positivity
        linarith
    have havg : (expectation m n (fun c => maximumFull c k) : ℝ) =
        (∑ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ)) / (n : ℝ) ^ m := by
      unfold expectation; push_cast; rfl
    rw [havg]
    calc (m : ℝ) / k - 1 - 4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * k / ((n - k : ℕ) : ℝ) ^ 2
        ≤ (m : ℝ) / k - 1 - (n : ℝ) * ((n - 1 : ℕ) : ℝ) * k / ((n - k : ℕ) : ℝ) ^ 2 := by
            have hnn : 0 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) * k / ((n - k : ℕ) : ℝ) ^ 2 := by positivity
            rw [show 4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * k / ((n - k : ℕ) : ℝ) ^ 2 = 4 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * k / ((n - k : ℕ) : ℝ) ^ 2) by ring]
            linarith
      _ = (m : ℝ) / k - 1 -
            ((m : ℝ) / k) *
              (((∑ w : Fin m → Fin n, ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2) /
                (n : ℝ) ^ m) / δ ^ 2) := by
            rw [hvar_sum, hδ_eq, hnm1_eq]; field_simp
      _ = (∑ w : Fin m → Fin n,
            ((m : ℝ) / k - 1 -
              ((m : ℝ) / k) * ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 / δ ^ 2)) /
              (n : ℝ) ^ m := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
              sub_div, mul_div_cancel_left₀ _ (ne_of_gt hpow)]
            simp_rw [← Finset.sum_div]
            ring
      _ ≤ (∑ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ)) / (n : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpt w) (le_of_lt hpow)
  exact ⟨hmin_lb, hmin_ub, hmax_lb, hmax_ub⟩

private lemma sqrt_bounds (m n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (m : ℝ) / k ≤ (expectation m n (fun c => minimumGroups c k) : ℝ) ∧
    (expectation m n (fun c => minimumGroups c k) : ℝ) ≤ (m : ℝ) / k + 1 + Real.sqrt m ∧
    (m : ℝ) / k - 1 - ((n : ℝ) / k) * Real.sqrt m ≤
      (expectation m n (fun c => maximumFull c k) : ℝ) ∧
    (expectation m n (fun c => maximumFull c k) : ℝ) ≤ (m : ℝ) / k := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hkpos : 0 < k := hk
  have hnR : (0 : ℝ) < n := by positivity
  have hkR : (0 : ℝ) < k := by positivity
  have hpow : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  let D (w : Fin m → Fin n) : ℝ :=
    ((Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun a => |(occupied w a : ℝ) - (m : ℝ) / n|)
  have hD_nn : ∀ w, 0 ≤ D w := fun w =>
    (abs_nonneg _).trans (Finset.le_sup' (f := fun a => |(occupied w a : ℝ) - (m : ℝ) / n|)
      (Finset.mem_univ ⟨0, hn⟩))
  have hED : (∑ w : Fin m → Fin n, D w) / (n : ℝ) ^ m ≤ Real.sqrt m := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    have hcs : (∑ w : Fin m → Fin n, D w) ^ 2 ≤
        (n : ℝ) ^ m * ∑ w : Fin m → Fin n, (D w) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m → Fin n))) (f := D)
      simpa using h
    have hD2 : ∀ w, (D w) ^ 2 ≤ ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2 := by
      intro w
      rcases Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun a => |(occupied w a : ℝ) - (m : ℝ) / n|) with ⟨a0, _, ha0⟩
      rw [show D w = |(occupied w a0 : ℝ) - (m : ℝ) / n| from ha0, sq_abs]
      exact Finset.single_le_sum (f := fun a : Fin n => ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a0)
    have hvar :
        (∑ w : Fin m → Fin n, ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2) / (n : ℝ) ^ m =
          (m : ℝ) * (1 - 1 / n) := by
      rw [Finset.sum_comm, Finset.sum_div]
      simp_rw [sum_sq_occupied_centered m n hn]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    calc ((∑ w : Fin m → Fin n, D w) / (n : ℝ) ^ m) ^ 2
        = (∑ w : Fin m → Fin n, D w) ^ 2 / ((n : ℝ) ^ m) ^ 2 := div_pow _ _ _
      _ ≤ ((n : ℝ) ^ m * ∑ w : Fin m → Fin n, (D w) ^ 2) / ((n : ℝ) ^ m) ^ 2 :=
            div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (∑ w : Fin m → Fin n, (D w) ^ 2) / (n : ℝ) ^ m := by field_simp
      _ ≤ (∑ w : Fin m → Fin n, ∑ a : Fin n, ((occupied w a : ℝ) - (m : ℝ) / n) ^ 2) /
            (n : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hD2 w) (le_of_lt hpow)
      _ = (m : ℝ) * (1 - 1 / n) := hvar
      _ ≤ (m : ℝ) := by
            have : 0 ≤ (m : ℝ) / n := by positivity
            nlinarith [div_pos (show (0 : ℝ) < 1 by norm_num) hnR]
  have hmin_lb : (m : ℝ) / k ≤ (expectation m n (fun c => minimumGroups c k) : ℝ) := by
    have hpt : ∀ w : Fin m → Fin n, (m : ℝ) / k ≤ (minimumGroups (occupied w) k : ℝ) := by
      intro w
      rw [minimumGroups_eq _ hkpos]
      have h1 : (m + k - 1) / k ≤ smallFormula (occupied w) k := by
        simp only [smallFormula, sum_occupied]; exact le_max_left _ _
      have h2 : (m : ℝ) ≤ (((m + k - 1) / k : ℕ) : ℝ) * k := by
        have hmod := Nat.div_add_mod (m + k - 1) k
        have hmlt := Nat.mod_lt (m + k - 1) hkpos
        exact_mod_cast (by rw [mul_comm] at hmod; omega : m ≤ ((m + k - 1) / k) * k)
      calc (m : ℝ) / k ≤ (((m + k - 1) / k : ℕ) : ℝ) := (div_le_iff₀ hkR).mpr h2
        _ ≤ (smallFormula (occupied w) k : ℝ) := by exact_mod_cast h1
    have havg : (expectation m n (fun c => minimumGroups c k) : ℝ) =
        (∑ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ)) / (n : ℝ) ^ m := by
      unfold expectation; push_cast; rfl
    rw [havg, le_div_iff₀ hpow]
    calc (m : ℝ) / k * (n : ℝ) ^ m
        = ∑ _w : Fin m → Fin n, (m : ℝ) / k := by simp [mul_comm]
      _ ≤ ∑ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ) := Finset.sum_le_sum fun w _ => hpt w
  have hmin_ub : (expectation m n (fun c => minimumGroups c k) : ℝ) ≤ (m : ℝ) / k + 1 + Real.sqrt m := by
    have hpt : ∀ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ) ≤ (m : ℝ) / k + 1 + D w := by
      intro w
      rw [minimumGroups_eq _ hkpos]
      simp only [smallFormula, sum_occupied, Nat.cast_max]
      refine max_le ?_ ?_
      · have hceil : (((m + k - 1) / k : ℕ) : ℝ) ≤ (m : ℝ) / k + 1 := by
          have : (m + k - 1) / k * k ≤ m + k - 1 := Nat.div_mul_le_self _ _
          have hr : (((m + k - 1) / k : ℕ) : ℝ) * k ≤ (m : ℝ) + k := by
            exact_mod_cast (by omega : (m + k - 1) / k * k ≤ m + k)
          have := (le_div_iff₀ hkR).mpr hr
          have hdiv : ((m : ℝ) + k) / k = (m : ℝ) / k + 1 := by field_simp
          linarith
        linarith [hD_nn w]
      · rcases Finset.exists_mem_eq_sup _ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (occupied w) with ⟨a0, _, ha0⟩
        rw [ha0]
        have hleD : (occupied w a0 : ℝ) - (m : ℝ) / n ≤ D w :=
          (le_abs_self _).trans (Finset.le_sup' (f := fun a => |(occupied w a : ℝ) - (m : ℝ) / n|)
            (Finset.mem_univ a0))
        have hmnk : (m : ℝ) / n ≤ (m : ℝ) / k :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg m) hkR (by exact_mod_cast hkn)
        linarith
    have havg : (expectation m n (fun c => minimumGroups c k) : ℝ) =
        (∑ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ)) / (n : ℝ) ^ m := by
      unfold expectation; push_cast; rfl
    rw [havg]
    calc (∑ w : Fin m → Fin n, (minimumGroups (occupied w) k : ℝ)) / (n : ℝ) ^ m
        ≤ (∑ w : Fin m → Fin n, ((m : ℝ) / k + 1 + D w)) / (n : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpt w) (le_of_lt hpow)
      _ = (m : ℝ) / k + 1 + (∑ w : Fin m → Fin n, D w) / (n : ℝ) ^ m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, add_div,
              mul_div_cancel_left₀ _ (ne_of_gt hpow)]
      _ ≤ (m : ℝ) / k + 1 + Real.sqrt m := by linarith
  have hmax_ub : (expectation m n (fun c => maximumFull c k) : ℝ) ≤ (m : ℝ) / k := by
    have hpt : ∀ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ) ≤ (m : ℝ) / k := by
      intro w
      rw [maximumFull_eq _ hkpos, le_div_iff₀ hkR]
      have h1 : fullFormula (occupied w) k * k ≤ m :=
        (fullFormula_mem _).trans ((Finset.sum_le_sum fun a _ => min_le_left _ _).trans_eq (sum_occupied w))
      exact_mod_cast h1
    have havg : (expectation m n (fun c => maximumFull c k) : ℝ) =
        (∑ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ)) / (n : ℝ) ^ m := by
      unfold expectation; push_cast; rfl
    rw [havg, div_le_iff₀ hpow]
    calc ∑ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ)
        ≤ ∑ _w : Fin m → Fin n, (m : ℝ) / k := Finset.sum_le_sum fun w _ => hpt w
      _ = (m : ℝ) / k * (n : ℝ) ^ m := by simp [mul_comm]
  have hmax_lb :
      (m : ℝ) / k - 1 - ((n : ℝ) / k) * Real.sqrt m ≤
        (expectation m n (fun c => maximumFull c k) : ℝ) := by
    have hpt : ∀ w : Fin m → Fin n,
        (m : ℝ) / k - 1 - ((n : ℝ) / k) * D w ≤ (maximumFull (occupied w) k : ℝ) := by
      intro w
      rw [maximumFull_eq _ hkpos]
      by_cases hneg : (m : ℝ) ≤ (n : ℝ) * D w
      · have h1 : (m : ℝ) / k - ((n : ℝ) / k) * D w ≤ 0 := by
          rw [show (m : ℝ) / k - ((n : ℝ) / k) * D w = ((m : ℝ) - (n : ℝ) * D w) / k by ring]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hkR)
        linarith [show (0 : ℝ) ≤ (fullFormula (occupied w) k : ℝ) by positivity]
      · push_neg at hneg
        let q : ℕ := Nat.floor (((m : ℝ) - (n : ℝ) * D w) / k)
        have hq_le_real : (q : ℝ) ≤ ((m : ℝ) - (n : ℝ) * D w) / k :=
          Nat.floor_le (div_nonneg (by linarith) (le_of_lt hkR))
        have hq_gt_real : ((m : ℝ) - (n : ℝ) * D w) / k - 1 < (q : ℝ) := by
          have := Nat.lt_floor_add_one (((m : ℝ) - (n : ℝ) * D w) / k)
          linarith
        have hq_cond : q * k ≤ ∑ a : Fin n, min (occupied w a) q := by
          have hca : ∀ a : Fin n, (m : ℝ) / n - D w ≤ (occupied w a : ℝ) := by
            intro a
            have h1 : |(occupied w a : ℝ) - (m : ℝ) / n| ≤ D w :=
              Finset.le_sup' (f := fun b => |(occupied w b : ℝ) - (m : ℝ) / n|) (Finset.mem_univ a)
            have := neg_le_of_abs_le h1
            linarith
          by_cases hall : ∀ a : Fin n, q ≤ occupied w a
          · calc q * k ≤ q * n := Nat.mul_le_mul_left q hkn
              _ = ∑ _a : Fin n, q := by simp [mul_comm]
              _ = ∑ a : Fin n, min (occupied w a) q :=
                    Finset.sum_congr rfl fun a _ => (min_eq_right (hall a)).symm
          · push_neg at hall
            rcases hall with ⟨a0, ha0⟩
            have hq_ge : (m : ℝ) / n - D w ≤ (q : ℝ) := by
              have h1 : (occupied w a0 : ℝ) < (q : ℝ) := by exact_mod_cast ha0
              linarith [hca a0]
            have hreal : (q : ℝ) * k ≤ ∑ a : Fin n, (min (occupied w a) q : ℝ) := by
              calc (q : ℝ) * k ≤ (m : ℝ) - (n : ℝ) * D w := (le_div_iff₀ hkR).mp hq_le_real
                _ = ∑ _a : Fin n, ((m : ℝ) / n - D w) := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      field_simp
                _ ≤ ∑ a : Fin n, (min (occupied w a) q : ℝ) :=
                      Finset.sum_le_sum fun a _ => le_min (hca a) hq_ge
            exact_mod_cast hreal
        have hq_le_ff : (q : ℝ) ≤ (fullFormula (occupied w) k : ℝ) := by
          exact_mod_cast le_fullFormula_of_cond _ hkpos hq_cond
        have hrw : ((m : ℝ) - (n : ℝ) * D w) / k = (m : ℝ) / k - ((n : ℝ) / k) * D w := by ring
        linarith
    have havg : (expectation m n (fun c => maximumFull c k) : ℝ) =
        (∑ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ)) / (n : ℝ) ^ m := by
      unfold expectation; push_cast; rfl
    rw [havg]
    calc (m : ℝ) / k - 1 - ((n : ℝ) / k) * Real.sqrt m
        ≤ (m : ℝ) / k - 1 - ((n : ℝ) / k) * ((∑ w : Fin m → Fin n, D w) / (n : ℝ) ^ m) := by
            have : ((n : ℝ) / k) * ((∑ w : Fin m → Fin n, D w) / (n : ℝ) ^ m) ≤
                ((n : ℝ) / k) * Real.sqrt m :=
              mul_le_mul_of_nonneg_left hED (by positivity)
            linarith
      _ = (∑ w : Fin m → Fin n, ((m : ℝ) / k - 1 - ((n : ℝ) / k) * D w)) / (n : ℝ) ^ m := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
              sub_div, mul_div_cancel_left₀ _ (ne_of_gt hpow)]
            ring
      _ ≤ (∑ w : Fin m → Fin n, (maximumFull (occupied w) k : ℝ)) / (n : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => hpt w) (le_of_lt hpow)
  exact ⟨hmin_lb, hmin_ub, hmax_lb, hmax_ub⟩

private lemma tendsto_ratio (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Filter.Tendsto
      (fun m : ℕ => (expectation m n (fun c => minimumGroups c k) : ℝ) / ((m : ℝ) / k))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun m : ℕ => (expectation m n (fun c => maximumFull c k) : ℝ) / ((m : ℝ) / k))
      Filter.atTop (nhds 1) := by
  have hkR : (0 : ℝ) < k := by positivity
  have hsqrt_div : Filter.Tendsto (fun m : ℕ => Real.sqrt m / (m : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / Real.sqrt m) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < m := by positivity
    have hsne : Real.sqrt m ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hmpos)
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hmpos)
    field_simp; linarith
  have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hub_t : Filter.Tendsto (fun m : ℕ => 1 + (k : ℝ) * (1 / (m : ℝ)) + (k : ℝ) * (Real.sqrt m / (m : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (k : ℝ)) |>.add (hsqrt_div.const_mul (k : ℝ))
  have hlb_t : Filter.Tendsto (fun m : ℕ => 1 - (k : ℝ) * (1 / (m : ℝ)) - (n : ℝ) * (Real.sqrt m / (m : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (k : ℝ)) |>.sub (hsqrt_div.const_mul (n : ℝ))
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_t ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hpos : (0 : ℝ) < (m : ℝ) / k := by positivity
      exact (one_le_div hpos).mpr (sqrt_bounds m n k hk hkn).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hpos : (0 : ℝ) < (m : ℝ) / k := by positivity
      have hb := (sqrt_bounds m n k hk hkn).2.1
      calc (expectation m n (fun c => minimumGroups c k) : ℝ) / ((m : ℝ) / k)
          ≤ ((m : ℝ) / k + 1 + Real.sqrt m) / ((m : ℝ) / k) :=
              div_le_div_of_nonneg_right hb (le_of_lt hpos)
        _ = 1 + (k : ℝ) * (1 / (m : ℝ)) + (k : ℝ) * (Real.sqrt m / (m : ℝ)) := by
              have hmne : (m : ℝ) ≠ 0 := by positivity
              field_simp
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_t tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hpos : (0 : ℝ) < (m : ℝ) / k := by positivity
      have hb := (sqrt_bounds m n k hk hkn).2.2.1
      calc 1 - (k : ℝ) * (1 / (m : ℝ)) - (n : ℝ) * (Real.sqrt m / (m : ℝ))
          = ((m : ℝ) / k - 1 - ((n : ℝ) / k) * Real.sqrt m) / ((m : ℝ) / k) := by
              have hmne : (m : ℝ) ≠ 0 := by positivity
              field_simp
        _ ≤ (expectation m n (fun c => maximumFull c k) : ℝ) / ((m : ℝ) / k) :=
              div_le_div_of_nonneg_right hb (le_of_lt hpos)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hpos : (0 : ℝ) < (m : ℝ) / k := by positivity
      exact (div_le_one hpos).mpr (sqrt_bounds m n k hk hkn).2.2.2

private lemma toy_example :
    minimumGroups ![6, 3, 1] 2 = 6 ∧ maximumFull ![6, 3, 1] 2 = 4 := by
  rw [minimumGroups_eq _ (by norm_num), maximumFull_eq _ (by norm_num)]
  have hsum : ∑ a : Fin 3, (![6, 3, 1] : Counts 3) a = 10 := by
    simp [Fin.sum_univ_three]
  have hsup : univ.sup (![6, 3, 1] : Counts 3) = 6 := by
    apply le_antisymm
    · exact Finset.sup_le fun a _ => by fin_cases a <;> norm_num
    · exact le_trans (by norm_num : 6 ≤ (![6, 3, 1] : Counts 3) 0) (Finset.le_sup (Finset.mem_univ 0))
  constructor
  · simp [smallFormula, hsum, hsup]
  · rw [fullFormula_two, hsum, hsup]; norm_num

end OMA_mo_297859_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_297859_c2.main :=
  ⟨@OMA_mo_297859_c2_proof.fits_iff,
   @OMA_mo_297859_c2_proof.completeFull_iff,
   fun c hk => ⟨OMA_mo_297859_c2_proof.minimumGroups_eq c hk,
                OMA_mo_297859_c2_proof.maximumFull_eq c hk⟩,
   fun m n k hn hk =>
     ⟨by rw [OMA_mo_297859_c2_proof.expectation_eq_occupancyAverage]
         unfold OMA.S_mo_297859_c2.occupancyAverage
         congr 1; refine Finset.sum_congr rfl fun c _ => ?_
         split_ifs
         · dsimp only; rw [OMA_mo_297859_c2_proof.minimumGroups_eq _ hk]
         · rfl,
      by rw [OMA_mo_297859_c2_proof.expectation_eq_occupancyAverage]
         unfold OMA.S_mo_297859_c2.occupancyAverage
         congr 1; refine Finset.sum_congr rfl fun c _ => ?_
         split_ifs
         · dsimp only; rw [OMA_mo_297859_c2_proof.maximumFull_eq _ hk]
         · rfl⟩,
   OMA_mo_297859_c2_proof.tail_formulas,
   OMA_mo_297859_c2_proof.special_one,
   OMA_mo_297859_c2_proof.maxFull_zero_of_lt_n,
   OMA_mo_297859_c2_proof.maxFull_zero_of_lt_m,
   OMA_mo_297859_c2_proof.maxFull_eq_m,
   @OMA_mo_297859_c2_proof.fullFormula_two,
   @OMA_mo_297859_c2_proof.formulas_eq_n,
   fun r => by
     have h := OMA_mo_297859_c2_proof.expectation_two_two (2 * r)
     rw [(OMA_mo_297859_c2_proof.binomExcess_eq r).1] at h
     have h4 : (2 : ℚ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
     rw [h4] at h
     constructor
     · rw [h.1]; push_cast; ring
     · rw [h.2]; push_cast; ring,
   fun r => by
     have h := OMA_mo_297859_c2_proof.expectation_two_two (2 * r + 1)
     rw [(OMA_mo_297859_c2_proof.binomExcess_eq r).2] at h
     have h4 : (2 : ℚ) ^ (2 * r + 1) = 2 * 4 ^ r := by rw [pow_succ', pow_mul]; norm_num
     rw [h4] at h
     constructor
     · rw [h.1]; push_cast; ring
     · rw [h.2]; push_cast; ring,
   OMA_mo_297859_c2_proof.two_two_sqrt_lb,
   OMA_mo_297859_c2_proof.const_bounds,
   OMA_mo_297859_c2_proof.sqrt_bounds,
   OMA_mo_297859_c2_proof.tendsto_ratio,
   OMA_mo_297859_c2_proof.toy_example⟩
