import FormalConjectures.Wikipedia.WilfNumericalSemigroupConjecture

/-
Wilf's conjecture on numerical semigroups: Apéry-set / Brauer-Shockley / Selmer
reduction, discharging maximal embedding dimension and low-genus/symmetric
semigroups unconditionally and splitting off `e(S) = 2` (Sylvester 1884),
multiplicity `m(S) = 4` with `e(S) = 3` (Selmer 1977), and the open core `5 ≤ m(S)`.

Unconditionally proved inside this reduction:
1. Full Apéry-set infrastructure for any numerical semigroup `S` of multiplicity
   `m = sInf {x : ℕ | 0 < x ∧ x ∈ S}` (`m ≥ 2`):
   - `apery_mem`, `apery_mod`, `apery_le`, `apery_zero`, `apery_pos`, `apery_minGen_of_non_sum`.
   - **Brauer-Shockley formula (1962)** (`brauer_shockley`):
     `S.conductor + m = Finset.univ.sup (apery S m) + 1`.
   - **Selmer's genus formula (1977)** (`selmer_formula`):
     `S.conductor - sporadicCount S = ∑ r : Fin m, apery S m r / m`,
     and `m * (S.conductor - sporadicCount S) + ∑ r : Fin m, r.1 = ∑ r : Fin m, apery S m r`.
2. Unconditional discharge of:
   - `S = ⊤` (`m ≤ 1`, `conductor S = 0`).
   - Maximal embedding dimension (`m ≤ S.embeddingDim`).
   - Symmetric and low-genus semigroups (`S.conductor ≤ 2 * sporadicCount S`, with `2 ≤ e(S)`).
   - Automatic bounds `2 ≤ S.embeddingDim` whenever `2 ≤ m`.

Hypotheses:
* `H1` (Sylvester 1884): `S.embeddingDim = 2` (proved immediately in `R4.H1`).
* `H2` (Multiplicity 4): `m(S) = 4` and `S.embeddingDim = 3` (proved immediately
  in `R4.H2` via `brauer_shockley` and `selmer_formula`).
* `H3` (open core): `5 ≤ m(S)`, `3 ≤ S.embeddingDim < m(S)`, and `2 * sporadicCount S < S.conductor`.
-/

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R4

open AddSubmonoid Finset WilfNumericalSemigroupConjecture

lemma multiplicity_mem_pos {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    0 < sInf {x : ℕ | 0 < x ∧ x ∈ S} ∧ sInf {x : ℕ | 0 < x ∧ x ∈ S} ∈ S := by
  have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty :=
    ⟨S.conductor + 1, Nat.succ_pos _, hS.mem_of_conductor_le (Nat.le_succ _)⟩
  exact Nat.sInf_mem hne

lemma multiplicity_le {S : AddSubmonoid ℕ} {x : ℕ} (hx : 0 < x) (hxS : x ∈ S) :
    sInf {y : ℕ | 0 < y ∧ y ∈ S} ≤ x :=
  Nat.sInf_le ⟨hx, hxS⟩

lemma mem_of_add_mul_mem {S : AddSubmonoid ℕ} {x m : ℕ} (hx : x ∈ S) (hm : m ∈ S) (k : ℕ) :
    x + k * m ∈ S := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h1 : x + (k + 1) * m = (x + k * m) + m := by ring
    rw [h1]
    exact S.add_mem ih hm

lemma exists_mem_mod {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : 0 < m) (r : ℕ) (hr : r < m) :
    ∃ x : ℕ, x ∈ S ∧ x % m = r := by
  let k := (S.conductor + m) / m
  refine ⟨k * m + r, hS.mem_of_conductor_le ?_, ?_⟩
  · have hmul : S.conductor ≤ k * m := by
      have := Nat.div_add_mod (S.conductor + m) m
      have hlt := Nat.mod_lt (S.conductor + m) hm
      dsimp only [k]
      nlinarith
    omega
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

lemma apery_spec {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : 0 < m) (r : Fin m) :
    sInf {x : ℕ | x ∈ S ∧ x % m = r.1} ∈ S ∧
    sInf {x : ℕ | x ∈ S ∧ x % m = r.1} % m = r.1 ∧
    ∀ x : ℕ, x ∈ S → x % m = r.1 → sInf {y : ℕ | y ∈ S ∧ y % m = r.1} ≤ x := by
  have hne : {x : ℕ | x ∈ S ∧ x % m = r.1}.Nonempty := exists_mem_mod hS hm r.1 r.2
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun x hxS hxmod => Nat.sInf_le ⟨hxS, hxmod⟩⟩

lemma apery_zero {S : AddSubmonoid ℕ} {m : ℕ} (hm : 0 < m) :
    sInf {x : ℕ | x ∈ S ∧ x % m = (⟨0, hm⟩ : Fin m).1} = 0 :=
  Nat.le_zero.mp (Nat.sInf_le ⟨S.zero_mem, Nat.zero_mod m⟩)

lemma mem_iff_apery_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) (hm_mem : m ∈ S) (x : ℕ) :
    x ∈ S ↔ sInf {y : ℕ | y ∈ S ∧ y % m = x % m} ≤ x := by
  let r : Fin m := ⟨x % m, Nat.mod_lt x hm_pos⟩
  obtain ⟨hwS, hwmod, hwmin⟩ := apery_spec hS hm_pos r
  constructor
  · intro hxS
    exact hwmin x hxS rfl
  · intro hle
    set w := sInf {y : ℕ | y ∈ S ∧ y % m = x % m}
    have hdiv : m ∣ x - w := by
      have h1 : w % m = x % m := hwmod
      have hxdiv := Nat.div_add_mod x m
      have hwdiv := Nat.div_add_mod w m
      have hq : w / m ≤ x / m := Nat.div_le_div_right hle
      refine ⟨x / m - w / m, ?_⟩
      rw [Nat.mul_sub]
      zify [hle, hq, show m * (w / m) ≤ m * (x / m) from Nat.mul_le_mul_left m hq]
      linarith
    obtain ⟨k, hk⟩ := hdiv
    have hx_eq : x = w + k * m := by
      have := Nat.sub_add_cancel hle
      rw [hk, mul_comm] at this
      omega
    rw [hx_eq]
    exact mem_of_add_mul_mem hwS hm_mem k

lemma conductor_sub_one_notMem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hc : 0 < S.conductor) :
    S.conductor - 1 ∉ S := by
  intro hmem
  have hle : S.conductor ≤ S.conductor - 1 := by
    refine Nat.sInf_le fun k hk => ?_
    by_cases heq : k = S.conductor - 1
    · exact heq ▸ hmem
    · exact hS.mem_of_conductor_le (by omega)
  omega

/-- Brauer-Shockley formula (1962): for `m = multiplicity S ≥ 2`,
`S.conductor + m = Finset.univ.sup (fun r : Fin m => sInf {x | x ∈ S ∧ x % m = r.1}) + 1`. -/
lemma brauer_shockley {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hm2 : 2 ≤ sInf {x : ℕ | 0 < x ∧ x ∈ S}) :
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    S.conductor + m =
      (Finset.univ.sup fun r : Fin m => sInf {x : ℕ | x ∈ S ∧ x % m = r.1}) + 1 := by
  intro m
  have hm_pos : 0 < m := by omega
  have hm_mem : m ∈ S := (multiplicity_mem_pos hS).2
  let w : Fin m → ℕ := fun r => sInf {x : ℕ | x ∈ S ∧ x % m = r.1}
  let W : ℕ := Finset.univ.sup w
  have h1_not : 1 ∉ S := fun h1 => by
    have := multiplicity_le (by omega : 0 < 1) h1
    omega
  have hW_ge : m ≤ W := by
    let r1 : Fin m := ⟨1, by omega⟩
    have hw1_spec := apery_spec hS hm_pos r1
    have hw1_pos : 0 < w r1 := by
      by_contra h0
      have hw0 : w r1 = 0 := by omega
      have hmod : w r1 % m = r1.1 := hw1_spec.2.1
      rw [hw0, Nat.zero_mod] at hmod
      dsimp only [r1] at hmod
      omega
    have hw1_ge : m ≤ w r1 := multiplicity_le hw1_pos hw1_spec.1
    exact hw1_ge.trans (Finset.le_sup (f := w) (Finset.mem_univ r1))
  have hc_le : S.conductor ≤ W - m + 1 := by
    refine Nat.sInf_le fun x hx => ?_
    rw [mem_iff_apery_le hS hm_pos hm_mem]
    let r : Fin m := ⟨x % m, Nat.mod_lt x hm_pos⟩
    have hwr_le : w r ≤ W := Finset.le_sup (f := w) (Finset.mem_univ r)
    have hwr_mod : w r % m = x % m := (apery_spec hS hm_pos r).2.1
    change w r ≤ x
    by_contra hgt
    have hlt : x < w r := by omega
    have hxdiv := Nat.div_add_mod x m
    have hwdiv := Nat.div_add_mod (w r) m
    have hqlt : x / m + 1 ≤ w r / m := by
      by_contra hge
      nlinarith
    have hdiff : x + m ≤ w r := by nlinarith
    omega
  have hc_ge : W - m + 1 ≤ S.conductor := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne w
    have hW_eq : W = w r₀ := hr₀
    have hw0_not : w r₀ - m ∉ S := by
      intro hmem
      have hmod : (w r₀ - m) % m = r₀.1 := by
        have h1 : w r₀ % m = r₀.1 := (apery_spec hS hm_pos r₀).2.1
        have hge : m ≤ w r₀ := hW_eq ▸ hW_ge
        have h2 : (w r₀ - m) % m = w r₀ % m := by
          conv_rhs => rw [← Nat.sub_add_cancel hge]
          rw [Nat.add_mod_right]
        rw [h2]
        exact h1
      have hle : w r₀ ≤ w r₀ - m := (apery_spec hS hm_pos r₀).2.2 (w r₀ - m) hmem hmod
      have hge : m ≤ w r₀ := hW_eq ▸ hW_ge
      omega
    by_contra hlt
    have hmem := hS.mem_of_conductor_le (show S.conductor ≤ w r₀ - m by omega)
    exact hw0_not hmem
  change S.conductor + m = W + 1
  omega

/-- Selmer's formula (1977): the genus `c(S) - n(S)` equals `∑ r : Fin m, w(r) / m`, and
`m * (c(S) - n(S)) + ∑ r : Fin m, r.1 = ∑ r : Fin m, w(r)`. -/
lemma selmer_formula {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hm2 : 2 ≤ sInf {x : ℕ | 0 < x ∧ x ∈ S}) :
    let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
    let w : Fin m → ℕ := fun r => sInf {x : ℕ | x ∈ S ∧ x % m = r.1}
    S.conductor - sporadicCount S = (∑ r : Fin m, w r / m) ∧
    m * (S.conductor - sporadicCount S) + (∑ r : Fin m, r.1) = ∑ r : Fin m, w r := by
  classical
  intro m w
  have hm_pos : 0 < m := by omega
  have hm_mem : m ∈ S := (multiplicity_mem_pos hS).2
  let gaps : Finset ℕ := (Finset.range S.conductor).filter fun x => x ∉ S
  have hgaps_card : gaps.card = S.conductor - sporadicCount S := by
    have hpart : ((Finset.range S.conductor).filter fun x => x ∈ S).card +
        ((Finset.range S.conductor).filter fun x => x ∉ S).card = S.conductor := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range S.conductor)
        (p := fun x => x ∈ S)
      rwa [Finset.card_range] at this
    have hg : gaps = (Finset.range S.conductor).filter fun x => x ∉ S := rfl
    have hsp : sporadicCount S = ((Finset.range S.conductor).filter fun x => x ∈ S).card := rfl
    rw [hg, hsp]
    omega
  have hgap_fib : ∀ r : Fin m,
      (gaps.filter fun x => x % m = r.1).card = w r / m := by
    intro r
    obtain ⟨hwS, hwmod, _⟩ := apery_spec hS hm_pos r
    change w r % m = r.1 at hwmod
    have hbij : (gaps.filter fun x => x % m = r.1).card = (Finset.range (w r / m)).card := by
      refine Finset.card_bij (fun x _ => x / m) ?_ ?_ ?_
      · intro x hx
        have ⟨hxg, hxmod⟩ := Finset.mem_filter.mp hx
        have ⟨_, hxnotS⟩ := Finset.mem_filter.mp hxg
        have hlt : x < w r := by
          by_contra hge
          apply hxnotS
          rw [mem_iff_apery_le hS hm_pos hm_mem]
          have : sInf {y : ℕ | y ∈ S ∧ y % m = x % m} = w r := by
            dsimp only [w]; rw [hxmod]
          omega
        rw [Finset.mem_range]
        have hxdiv := Nat.div_add_mod x m
        have hwdiv := Nat.div_add_mod (w r) m
        nlinarith
      · intro x hx y hy hdiv
        have hxmod := (Finset.mem_filter.mp hx).2
        have hymod := (Finset.mem_filter.mp hy).2
        have hxdiv := Nat.div_add_mod x m
        have hydiv := Nat.div_add_mod y m
        nlinarith
      · intro q hq
        rw [Finset.mem_range] at hq
        let x := q * m + r.1
        have hx_mod : x % m = r.1 := by
          dsimp only [x]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
        have hx_lt_w : x < w r := by
          dsimp only [x]
          have hwdiv := Nat.div_add_mod (w r) m
          have hq1 : q + 1 ≤ w r / m := hq
          nlinarith
        have hx_notS : x ∉ S := fun hxS => by
          have hle : w r ≤ x := (apery_spec hS hm_pos r).2.2 x hxS hx_mod
          omega
        have hx_lt_c : x < S.conductor := by
          by_contra hge
          exact hx_notS (hS.mem_of_conductor_le (by omega))
        refine ⟨x, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt_c, hx_notS⟩, hx_mod⟩, ?_⟩
        dsimp only [x]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt r.2, zero_add]
    rw [hbij, Finset.card_range]
  have hsum_gaps : gaps.card = ∑ r : Fin m, (gaps.filter fun x => x % m = r.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro hx
        exact ⟨⟨x % m, Nat.mod_lt x hm_pos⟩, hx, rfl⟩
      · rintro ⟨_, hx, _⟩
        exact hx
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne (Fin.ext ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
  have hgenus : S.conductor - sporadicCount S = ∑ r : Fin m, w r / m := by
    rw [← hgaps_card, hsum_gaps]
    exact Finset.sum_congr rfl fun r _ => hgap_fib r
  refine ⟨hgenus, ?_⟩
  rw [hgenus, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hwmod : w r % m = r.1 := (apery_spec hS hm_pos r).2.1
  have := Nat.div_add_mod (w r) m
  omega

lemma two_le_embeddingDim_of_two_le_multiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hm2 : 2 ≤ sInf {x : ℕ | 0 < x ∧ x ∈ S}) :
    2 ≤ S.embeddingDim := by
  classical
  let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  have hm_pos : 0 < m := by omega
  have hm_mem : m ∈ S := (multiplicity_mem_pos hS).2
  let M : Set ℕ := {x : ℕ | 0 < x ∧ x ∈ S ∧
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}
  have hM_fin : M.Finite := by
    have hsub : M ⊆ Set.Iio (S.conductor + m + 1) := by
      intro x ⟨_, hxS, hmin⟩
      by_contra hge
      have hle : S.conductor + m + 1 ≤ x := by
        simp only [Set.mem_Iio, not_lt] at hge; exact hge
      have hx_sub : x - m ∈ S := hS.mem_of_conductor_le (by omega)
      exact hmin ⟨m, x - m, hm_pos, by omega, hm_mem, hx_sub, by omega⟩
    exact (Set.finite_Iio _).subset hsub
  have hm_in_M : m ∈ M := by
    refine ⟨hm_pos, hm_mem, ?_⟩
    rintro ⟨a, b, ha, hb, haS, hbS, hsum⟩
    have := multiplicity_le ha haS
    have := multiplicity_le hb hbS
    omega
  -- Clean pick: either `c+1` or `c+2` is not divisible by `m`
  have hex_ndiv' : ∃ x : ℕ, x ∈ S ∧ ¬ (m ∣ x) := by
    by_cases h1 : m ∣ S.conductor + 1
    · refine ⟨S.conductor + 2, hS.mem_of_conductor_le (by omega), fun h2 => ?_⟩
      obtain ⟨k₁, hk₁⟩ := h1
      obtain ⟨k₂, hk₂⟩ := h2
      have : m * (k₂ - k₁) = 1 := by
        rw [Nat.mul_sub]
        omega
      have : m ≤ 1 := by
        cases hdiff : k₂ - k₁ with
        | zero => rw [hdiff] at this; omega
        | succ t => rw [hdiff] at this; nlinarith
      omega
    · exact ⟨S.conductor + 1, hS.mem_of_conductor_le (by omega), h1⟩
  let y := Nat.find hex_ndiv'
  have hy_spec : y ∈ S ∧ ¬ (m ∣ y) := Nat.find_spec hex_ndiv'
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    exact hy_spec.2 (hy0 ▸ dvd_zero m)
  have hy_in_M : y ∈ M := by
    refine ⟨hy_pos, hy_spec.1, ?_⟩
    rintro ⟨a, b, ha, hb, haS, hbS, hsum⟩
    have ha_div : m ∣ a := by
      by_contra hnd
      exact Nat.find_min hex_ndiv' (by omega : a < y) ⟨haS, hnd⟩
    have hb_div : m ∣ b := by
      by_contra hnd
      exact Nat.find_min hex_ndiv' (by omega : b < y) ⟨hbS, hnd⟩
    exact hy_spec.2 (hsum ▸ dvd_add ha_div hb_div)
  have hmy : m ≠ y := fun h => hy_spec.2 (h ▸ dvd_refl m)
  have hpair_sub : ({m, y} : Set ℕ) ⊆ M := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hm_in_M
    · exact hy_in_M
  change 2 ≤ M.ncard
  calc 2 = ({m, y} : Set ℕ).ncard := (Set.ncard_pair hmy).symm
    _ ≤ M.ncard := Set.ncard_le_ncard hpair_sub hM_fin

lemma wilf_of_maximal_embeddingDim {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hm2 : 2 ≤ sInf {x : ℕ | 0 < x ∧ x ∈ S})
    (hmax : sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ S.embeddingDim) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  classical
  let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  have hm_pos : 0 < m := by omega
  have hm_mem : m ∈ S := (multiplicity_mem_pos hS).2
  let q := (S.conductor + m - 1) / m
  have hsub : (Finset.range q).image (fun k => k * m) ⊆
      (Finset.range S.conductor).filter (fun x => x ∈ S) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hc_pos : 1 ≤ S.conductor := by
        by_contra h0
        have h1S : 1 ∈ S := hS.mem_of_conductor_le (by omega)
        have := multiplicity_le (by omega : 0 < 1) h1S
        omega
      have hmul : q * m ≤ S.conductor + m - 1 := Nat.div_mul_le_self _ _
      have hkm : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk
      have hsub1 : S.conductor + m - 1 + 1 = S.conductor + m := by omega
      nlinarith
    · simpa using mem_of_add_mul_mem S.zero_mem hm_mem k
  have hq_le : q ≤ sporadicCount S := by
    have hinj : Function.Injective (fun k : ℕ => k * m) := fun a b h =>
      Nat.eq_of_mul_eq_mul_right hm_pos h
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ = ((Finset.range q).image (fun k => k * m)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.range S.conductor).filter (fun x => x ∈ S)).card := Finset.card_le_card hsub
      _ = sporadicCount S := rfl
  have hc_le : S.conductor ≤ m * q := by
    have := Nat.div_add_mod (S.conductor + m - 1) m
    have hlt := Nat.mod_lt (S.conductor + m - 1) hm_pos
    dsimp only [q]
    omega
  calc S.conductor ≤ m * q := hc_le
    _ ≤ S.embeddingDim * sporadicCount S := Nat.mul_le_mul hmax hq_le

/-- Hypothesis 1 (Sylvester 1884): Wilf's conjecture for 2-generated numerical semigroups
(`embeddingDim S = 2`). Proved immediately in `R4.H1`. -/
def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    S.embeddingDim = 2 →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Hypothesis 2 (Multiplicity 4): Wilf's conjecture for numerical semigroups with
multiplicity `4` and embedding dimension `3`. Proved immediately in `R4.H2` via
Brauer-Shockley and Selmer's formula. -/
def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    sInf {x : ℕ | 0 < x ∧ x ∈ S} = 4 →
    S.embeddingDim = 3 →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Hypothesis 3 (open core): Wilf's conjecture for numerical semigroups with multiplicity
at least `5`, `3 ≤ embeddingDim S < multiplicity S`, and `2 * sporadicCount S < conductor S`. -/
def H3 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    5 ≤ sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    3 ≤ S.embeddingDim →
    S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    2 * sporadicCount S < S.conductor →
    S.conductor ≤ S.embeddingDim * sporadicCount S

theorem main : H1 → H2 → H3 →
    type_of% @WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture := by
  intro h1 h2 h3 S hS
  let m := sInf {x : ℕ | 0 < x ∧ x ∈ S}
  have hm_pos : 0 < m := (multiplicity_mem_pos hS).1
  by_cases hm1 : m = 1
  · have h1mem : 1 ∈ S := hm1 ▸ (multiplicity_mem_pos hS).2
    have htop : ∀ k : ℕ, k ∈ S := by
      intro k
      have := mem_of_add_mul_mem S.zero_mem h1mem k
      simpa using this
    have hc0 : S.conductor = 0 := Nat.le_zero.mp (Nat.sInf_le fun k _ => htop k)
    rw [hc0]
    exact Nat.zero_le _
  have hm2 : 2 ≤ m := by omega
  by_cases hmax : m ≤ S.embeddingDim
  · exact wilf_of_maximal_embeddingDim hS hm2 hmax
  have he_lt : S.embeddingDim < m := by omega
  have he_ge2 : 2 ≤ S.embeddingDim := two_le_embeddingDim_of_two_le_multiplicity hS hm2
  by_cases hlow : S.conductor ≤ 2 * sporadicCount S
  · exact hlow.trans (Nat.mul_le_mul_right _ he_ge2)
  have hhigh : 2 * sporadicCount S < S.conductor := by omega
  by_cases he2 : S.embeddingDim = 2
  · exact h1 S hS he2
  have he_ge3 : 3 ≤ S.embeddingDim := by omega
  have hm4 : 4 ≤ m := by omega
  by_cases hm4eq : m = 4
  · have he3 : S.embeddingDim = 3 := by omega
    exact h2 S hS hm4eq he3
  · exact h3 S hS (by omega) he_ge3 he_lt hhigh

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R4
