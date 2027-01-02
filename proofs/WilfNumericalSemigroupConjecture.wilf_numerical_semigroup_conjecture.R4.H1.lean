import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R4

/-
Proof of `WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R4.H1`
(Sylvester 1884): every 2-generated numerical semigroup (`embeddingDim S = 2`)
satisfies `conductor S ≤ 2 * sporadicCount S`.

Proof outline:
1. Any element of `S` is a finite sum of minimal generators (`mem_closure_minGen`),
   so when the minimal generating set is `{a, b}` (`0 < a < b`), `S` consists of all
   nonnegative integer combinations `u * a + v * b`.
2. Finite complement forces `Nat.Coprime a b`.
3. For every `x < c(S) ≤ (a - 1) * (b - 1)`, writing `x ≡ u * a (mod b)` with `0 ≤ u < b`
   gives either `u * a ≤ x` (so `x ∈ S`) or `x + b ≤ u * a` (so `(a-1)*(b-1) - 1 - x ∈ S`,
   and since `S.conductor = (a - 1) * (b - 1)`, `c(S) - 1 - x ∈ S`).
4. Thus `x ↦ c(S) - 1 - x` maps gaps below `c(S)` injectively into sporadic elements
   below `c(S)`, giving `c(S) - n(S) ≤ n(S)`, i.e. `c(S) ≤ 2 * n(S)`.
-/

open AddSubmonoid Finset WilfNumericalSemigroupConjecture
open OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R4

private lemma mem_closure_minGen {S : AddSubmonoid ℕ} {a b : ℕ}
    (hM : {x : ℕ | 0 < x ∧ x ∈ S ∧
      ¬ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p ∈ S ∧ q ∈ S ∧ x = p + q} = {a, b}) :
    ∀ x : ℕ, x ∈ S → ∃ u v : ℕ, x = u * a + v * b := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxS
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, 0, by simp⟩
    · by_cases hsplit : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p ∈ S ∧ q ∈ S ∧ x = p + q
      · obtain ⟨p, q, hp, hq, hpS, hqS, rfl⟩ := hsplit
        obtain ⟨u₁, v₁, hp_eq⟩ := ih p (by omega) hpS
        obtain ⟨u₂, v₂, hq_eq⟩ := ih q (by omega) hqS
        exact ⟨u₁ + u₂, v₁ + v₂, by rw [hp_eq, hq_eq]; ring⟩
      · have hxM : x ∈ ({a, b} : Set ℕ) := by
          rw [← hM]
          exact ⟨by omega, hxS, hsplit⟩
        rcases hxM with rfl | rfl
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩

theorem OMA.solution :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R4.H1 := by
  classical
  intro S hS he2
  let M : Set ℕ := {x : ℕ | 0 < x ∧ x ∈ S ∧
    ¬ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p ∈ S ∧ q ∈ S ∧ x = p + q}
  have hM_card : M.ncard = 2 := he2
  obtain ⟨a, b, hab, hM_eq⟩ := Set.ncard_eq_two.mp hM_card
  have haM : a ∈ M := hM_eq.symm ▸ Or.inl rfl
  have hbM : b ∈ M := hM_eq.symm ▸ Or.inr rfl
  have ha_pos : 0 < a := haM.1
  have hb_pos : 0 < b := hbM.1
  have haS : a ∈ S := haM.2.1
  have hbS : b ∈ S := hbM.2.1
  have hgen : ∀ x : ℕ, x ∈ S ↔ ∃ u v : ℕ, x = u * a + v * b := by
    intro x
    constructor
    · exact mem_closure_minGen hM_eq x
    · rintro ⟨u, v, rfl⟩
      exact S.add_mem (by simpa using mem_of_add_mul_mem S.zero_mem haS u)
        (by simpa using mem_of_add_mul_mem S.zero_mem hbS v)
  have hcop : Nat.Coprime a b := by
    let d := Nat.gcd a b
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha_pos
    have hd_div_S : ∀ x ∈ S, d ∣ x := by
      intro x hxS
      obtain ⟨u, v, rfl⟩ := (hgen x).mp hxS
      exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v)
    have hd1 : d ∣ S.conductor := hd_div_S S.conductor (hS.mem_of_conductor_le le_rfl)
    have hd2 : d ∣ S.conductor + 1 := hd_div_S (S.conductor + 1) (hS.mem_of_conductor_le (by omega))
    have hd_one : d ∣ 1 := by
      have := Nat.dvd_sub hd2 hd1
      simpa [Nat.add_sub_cancel_left] using this
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hd_one) hd_pos
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    subst ha1
    exact hbM.2.2 ⟨1, b - 1, by omega, by omega, haS,
      (hgen (b - 1)).mpr ⟨b - 1, 0, by omega⟩, by omega⟩
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb1 : b = 1 := by omega
    subst hb1
    exact haM.2.2 ⟨1, a - 1, by omega, by omega, hbS,
      (hgen (a - 1)).mpr ⟨0, a - 1, by omega⟩, by omega⟩
  let F : ℕ := (a - 1) * (b - 1)
  have hF_eq : F + a + b = a * b + 1 := by
    dsimp only [F]
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
    ring
  -- For every `x`, there is `u < b` with `(u * a) % b = x % b`
  have hex_mod : ∀ x : ℕ, ∃ u : ℕ, u < b ∧ (u * a) % b = x % b := by
    intro x
    have hsurj : Function.Surjective (fun u : ZMod b => u * (a : ZMod b)) := by
      have : NeZero b := ⟨by omega⟩
      have hunit : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hcop
      intro z
      obtain ⟨u, hu⟩ := hunit
      refine ⟨z * (u⁻¹ : (ZMod b)ˣ), ?_⟩
      dsimp only
      rw [mul_assoc, ← hu, Units.inv_mul, mul_one]
    obtain ⟨u, hu⟩ := hsurj (x : ZMod b)
    have : NeZero b := ⟨by omega⟩
    refine ⟨u.val, u.val_lt, ?_⟩
    have h1 : ((u.val * a : ℕ) : ZMod b) = (x : ZMod b) := by
      push_cast
      simpa using hu
    exact (ZMod.natCast_eq_natCast_iff' _ _ b).mp h1
  have h1F : 1 ≤ F := by
    dsimp only [F]
    have ha1 : 1 ≤ a - 1 := by omega
    have hb1 : 1 ≤ b - 1 := by omega
    nlinarith
  have hdiv_of_mod : ∀ p q : ℕ, q ≤ p → p % b = q % b → b ∣ p - q := by
    intro p q hqp hmod
    have hp := Nat.div_add_mod p b
    have hq := Nat.div_add_mod q b
    have hdiv_le : q / b ≤ p / b := Nat.div_le_div_right hqp
    refine ⟨p / b - q / b, ?_⟩
    rw [Nat.mul_sub]
    zify [hqp, hdiv_le, show b * (q / b) ≤ b * (p / b) from Nat.mul_le_mul_left b hdiv_le]
    linarith
  have hstep_of_lt : ∀ p q : ℕ, q < p → p % b = q % b → q + b ≤ p := by
    intro p q hqp hmod
    have hp := Nat.div_add_mod p b
    have hq := Nat.div_add_mod q b
    have hlt_div : q / b + 1 ≤ p / b := by
      by_contra hge
      nlinarith
    nlinarith
  -- Frobenius number is `F - 1`, so `S.conductor = F`
  have hcond_le : S.conductor ≤ F := by
    refine Nat.sInf_le fun x hx => ?_
    obtain ⟨u, hub, hmod⟩ := hex_mod x
    have hua_le : u * a ≤ x := by
      by_contra hgt
      have h1 : x + b ≤ u * a := hstep_of_lt (u * a) x (by omega) hmod
      have h2 : u * a ≤ (b - 1) * a := Nat.mul_le_mul_right a (by omega)
      have h3 : (b - 1) * a + 1 = F + b := by
        dsimp only [F]
        zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
        ring
      omega
    have hdiv : b ∣ x - u * a := hdiv_of_mod x (u * a) hua_le hmod.symm
    obtain ⟨v, hv⟩ := hdiv
    exact (hgen x).mpr ⟨u, v, by rw [mul_comm v b, ← hv]; omega⟩
  have hF_sub1_not : F - 1 ∉ S := by
    intro hmem
    obtain ⟨u, v, huv⟩ := (hgen (F - 1)).mp hmem
    have h1 : u * a + v * b + a + b = a * b := by omega
    have hmod_b : b ∣ (u + 1) * a := by
      have hv1 : v + 1 ≤ a := by nlinarith
      refine ⟨a - (v + 1), ?_⟩
      zify [hv1]
      nlinarith
    have hb_div : b ∣ u + 1 := hcop.symm.dvd_of_dvd_mul_right hmod_b
    have hu_ge : b ≤ u + 1 := Nat.le_of_dvd (by omega) hb_div
    have : (b - 1) * a ≤ u * a := Nat.mul_le_mul_right a (by omega)
    nlinarith
  have hcond_eq : S.conductor = F := by
    refine le_antisymm hcond_le ?_
    by_contra hlt
    exact hF_sub1_not (hS.mem_of_conductor_le (by omega))
  -- Symmetry: for every `x < F`, `x ∉ S → F - 1 - x ∈ S`
  have hsymm : ∀ x : ℕ, x < F → x ∉ S → F - 1 - x ∈ S := by
    intro x hxF hxnot
    obtain ⟨u, hub, hmod⟩ := hex_mod x
    have hlt_ua : x < u * a := by
      by_contra hge
      have hdiv : b ∣ x - u * a := hdiv_of_mod x (u * a) (by omega) hmod.symm
      obtain ⟨v, hv⟩ := hdiv
      exact hxnot ((hgen x).mpr ⟨u, v, by rw [mul_comm v b, ← hv]; omega⟩)
    have hstep : x + b ≤ u * a := hstep_of_lt (u * a) x hlt_ua hmod
    have hle_term : (b - 1 - u) * a ≤ F - 1 - x := by
      have hF_z : (F : ℤ) + (a : ℤ) + (b : ℤ) = (a : ℤ) * (b : ℤ) + 1 := by exact_mod_cast hF_eq
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show u ≤ b - 1 by omega,
        h1F, show x ≤ F - 1 by omega]
      nlinarith
    have hdiff_eq : (F - 1 - x) - (b - 1 - u) * a = u * a - (x + b) := by
      have hF_z : (F : ℤ) + (a : ℤ) + (b : ℤ) = (a : ℤ) * (b : ℤ) + 1 := by exact_mod_cast hF_eq
      zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show u ≤ b - 1 by omega,
        h1F, show x ≤ F - 1 by omega, hle_term, hstep]
      nlinarith
    have hmod_xb : (x + b) % b = x % b := Nat.add_mod_right x b
    have hdiv : b ∣ u * a - (x + b) := hdiv_of_mod (u * a) (x + b) hstep (hmod.trans hmod_xb.symm)
    obtain ⟨v, hv⟩ := hdiv
    refine (hgen (F - 1 - x)).mpr ⟨b - 1 - u, v, ?_⟩
    rw [mul_comm v b, ← hv, ← hdiff_eq]
    omega
  -- Map gaps below `F` injectively into sporadic elements below `F`
  let gaps : Finset ℕ := (Finset.range F).filter fun x => x ∉ S
  let spor : Finset ℕ := (Finset.range F).filter fun x => x ∈ S
  have hgaps_le_spor : gaps.card ≤ spor.card := by
    refine Finset.card_le_card_of_injOn (fun x => F - 1 - x) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, gaps, Finset.mem_filter, Finset.mem_range] at hx
      simp only [Finset.mem_coe, spor, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hsymm x hx.1 hx.2⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, gaps, Finset.mem_filter, Finset.mem_range] at hx hy
      dsimp only at hxy
      omega
  have hpart : spor.card + gaps.card = F := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range F)
      (p := fun x => x ∈ S)
    rwa [Finset.card_range] at this
  have hspor_eq : sporadicCount S = spor.card := by
    dsimp only [sporadicCount, spor]
    rw [hcond_eq]
  rw [he2, hcond_eq, hspor_eq]
  omega
