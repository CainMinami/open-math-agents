import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction `R1` for `both1` (`H2.R1.H1`)

Splits `OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1`
(genus-0 `r(a) = 3` covers with `r(b), r(c) ≥ 2`, `a.count 2 ≤ 1`, and leaves `1 ∈ b ∧ 1 ∈ c`)
into three exhaustive, non-trivial structural strata:

- `H1`: Stratum 1 (`r(b) = 2 ∨ r(c) = 2`) and Stratum 2 (`max(b) = 2 ∨ max(c) = 2`).
- `H2`: Stratum 3 (`3 ≤ r(b), r(c)` and `max(b), max(c) ≥ 3`) where either both sides have
  `max ≤ 3` (Pillar 1) or at least one side has a unique `3` and all other parts `≤ 2`.
- `H3`: General Stratum 3 (`max(b) ≥ 4 ∨ max(c) ≥ 4`, neither side `≤ 2` or unique-`3`),
  normalized WLOG to `3 ≤ r(b) ≤ r(c)` via the `(b, c)`-swap involution and explicit
  `a = p ::ₘ q ::ₘ t ::ₘ replicate s 1` decomposition (`2 ≤ p ≤ q ≤ t`, `3 ≤ q`, `1 ≤ s`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private def insertNatDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | hd :: tl => if x ≥ hd then x :: hd :: tl else hd :: insertNatDesc x tl

private def sortNatDesc : List ℕ → List ℕ
  | [] => []
  | x :: tl => insertNatDesc x (sortNatDesc tl)

private lemma insertNatDesc_props (x : ℕ) (L : List ℕ) (hpw : List.Pairwise (· ≥ ·) L) :
    (insertNatDesc x L).length = L.length + 1 ∧
    ((insertNatDesc x L : Multiset ℕ) = x ::ₘ (L : Multiset ℕ)) ∧
    List.Pairwise (· ≥ ·) (insertNatDesc x L) := by
  induction L with
  | nil => simp [insertNatDesc]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    rcases ih htl with ⟨hlen, hms, hpw'⟩
    simp only [insertNatDesc]
    split_ifs with h
    · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · exact le_trans (hhd z hzt) h
    · refine ⟨by simp [hlen], by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap], List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (insertNatDesc x tl : Multiset ℕ) := Multiset.mem_coe.mpr hz
      rw [hms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma sortNatDesc_props (L : List ℕ) :
    (sortNatDesc L).length = L.length ∧
    ((sortNatDesc L : Multiset ℕ) = (L : Multiset ℕ)) ∧
    List.Pairwise (· ≥ ·) (sortNatDesc L) := by
  induction L with
  | nil => simp [sortNatDesc]
  | cons x tl ih =>
    rcases ih with ⟨hlen, hms, hpw⟩
    rcases insertNatDesc_props x (sortNatDesc tl) hpw with ⟨h1, h2, h3⟩
    exact ⟨by simp [sortNatDesc, h1, hlen], by simp [sortNatDesc, h2, hms], h3⟩

private lemma branch_to_desc {d : ℕ} {m : Multiset ℕ} (hm : Branch d m) :
    ∃ (L : List ℕ),
      L.length = (m.filter (2 ≤ ·)).card ∧
      List.Pairwise (· ≥ ·) L ∧
      (∀ x ∈ L, 2 ≤ x) ∧
      (L : Multiset ℕ) = m.filter (2 ≤ ·) ∧
      m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 ∧
      L.sum + m.count 1 = d ∧
      m.card = L.length + m.count 1 := by
  rcases Quotient.exists_rep (m.filter (2 ≤ ·)) with ⟨raw, hraw⟩
  let L := sortNatDesc raw
  rcases sortNatDesc_props raw with ⟨hlen, hms, hpw⟩
  have hL_eq : (L : Multiset ℕ) = m.filter (2 ≤ ·) := by dsimp only [L]; rw [hms]; exact hraw
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx =>
    (Multiset.mem_filter.mp (by rw [← hL_eq]; exact Multiset.mem_coe.mpr hx)).2
  have hm_split : m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 := by
    rw [hL_eq]; apply Multiset.ext.mpr; intro k
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hk2 : 2 ≤ k
      · simp [hk2, Ne.symm hk1]
      · simp [hk2, Ne.symm hk1]; intro hkm; have := hm.1 k hkm; omega
  have hsum := congrArg Multiset.sum hm_split
  rw [hm.2.1, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  have hcard := congrArg Multiset.card hm_split
  rw [Multiset.card_add, Multiset.coe_card, Multiset.card_replicate] at hcard
  exact ⟨L, by have := congrArg Multiset.card hL_eq; simpa using this, hpw, hL_ge2, hL_eq, hm_split, hsum.symm, hcard⟩

private lemma fullCycleType_inv {d : ℕ} (g : Perm (Fin d)) :
    fullCycleType g⁻¹ = fullCycleType g := by
  simp [fullCycleType]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have hyzx : y * z * x = 1 := by
      calc y * z * x = x⁻¹ * (x * y * z) * x := by group
        _ = 1 := by rw [hxyz]; group
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = 1 := by rw [hyzx, inv_one]
  · intro i j
    rcases htr i j with ⟨g, hg, rfl⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact ⟨g, hsub hg, rfl⟩

/-- Stratum 1 (`r(b) = 2 ∨ r(c) = 2`) and Stratum 2 (`max(b) = 2 ∨ max(c) = 2`) of `both1`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    c.card + 6 ≤ d →
    (a.filter (2 ≤ ·)).card = 3 →
    2 ≤ (b.filter (2 ≤ ·)).card →
    2 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 →
    1 ∈ b ∧ 1 ∈ c →
    ((b.filter (2 ≤ ·)).card = 2 ∨ (c.filter (2 ≤ ·)).card = 2 ∨
      (∀ x ∈ b, x ≤ 2) ∨ (∀ y ∈ c, y ≤ 2)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Stratum 3 (`3 ≤ r(b), r(c)`, `max(b), max(c) ≥ 3`) with `max(b), max(c) ≤ 3` or unique `3`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 10 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    4 ≤ a.card → a.card ≤ b.card → b.card ≤ c.card →
    a.card + b.card + c.card = d + 2 →
    (a.filter (2 ≤ ·)).card = 3 →
    3 ≤ (b.filter (2 ≤ ·)).card →
    3 ≤ (c.filter (2 ≤ ·)).card →
    a.count 2 ≤ 1 →
    1 ∈ b ∧ 1 ∈ c →
    (∃ x ∈ b, 3 ≤ x) → (∃ y ∈ c, 3 ≤ y) →
    (((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) ∨
      ((∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1) ∨
      ((∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1)) →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- General Stratum 3 (`max(b) ≥ 4 ∨ max(c) ≥ 4`, neither side `≤ 2` or unique `3`), WLOG `r(b) ≤ r(c)`. -/
def H3 : Prop :=
  ∀ (d p q t s : ℕ) (a b c : Multiset ℕ),
    Branch d a → Branch d b → Branch d c →
    a.card + b.card + c.card = d + 2 →
    a.card ≤ b.card → a.card ≤ c.card →
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
    a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 →
    p + q + t + s = d →
    3 ≤ (b.filter (2 ≤ ·)).card →
    (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    1 ∈ b → 1 ∈ c →
    (∃ x ∈ b, 3 ≤ x) →
    ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) →
    ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 d hd10 a b c ha hb hc ha4 hab hbc heuler hc6 har3 hbr2 hcr2 ha2le1 ⟨h1b, h1c⟩ _ _ _ hlcm
  by_cases h12 : (b.filter (2 ≤ ·)).card = 2 ∨ (c.filter (2 ≤ ·)).card = 2 ∨
      (∀ x ∈ b, x ≤ 2) ∨ (∀ y ∈ c, y ≤ 2)
  · exact hH1 d hd10 a b c ha hb hc ha4 hab hbc heuler hc6 har3 hbr2 hcr2 ha2le1 ⟨h1b, h1c⟩ h12
  · push Not at h12
    rcases h12 with ⟨hbne2, hcne2, ⟨xb, hxb_in, hxb_gt⟩, ⟨yc, hyc_in, hyc_gt⟩⟩
    have hbr3 : 3 ≤ (b.filter (2 ≤ ·)).card := by clear * - hbr2 hbne2; omega
    have hcr3 : 3 ≤ (c.filter (2 ≤ ·)).card := by clear * - hcr2 hcne2; omega
    have hb_ge3 : ∃ x ∈ b, 3 ≤ x := ⟨xb, hxb_in, by omega⟩
    have hc_ge3 : ∃ y ∈ c, 3 ≤ y := ⟨yc, hyc_in, by omega⟩
    by_cases h2 : ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) ∨
        ((∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1) ∨
        ((∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1)
    · exact hH2 d hd10 a b c ha hb hc ha4 hab hbc heuler har3 hbr3 hcr3 ha2le1 ⟨h1b, h1c⟩
        hb_ge3 hc_ge3 h2 hlcm
    · push Not at h2
      rcases h2 with ⟨hnot33, hnot_bu3, hnot_cu3⟩
      have hge4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y) := by
        by_contra hno; push Not at hno
        rcases hnot33 (fun x hx => by have := hno.1 x hx; omega) with ⟨y, hy, hgt⟩
        have := hno.2 y hy; omega
      have hb_nu3 : (∃ x ∈ b, 4 ≤ x) ∨ 2 ≤ b.count 3 := by
        by_cases hle3 : ∀ x ∈ b, x ≤ 3
        · right
          have hne1 : b.count 3 ≠ 1 := hnot_bu3 hle3
          have hpos : 1 ≤ b.count 3 := by
            have hxb3 : xb = 3 := by have := hle3 xb hxb_in; omega
            rw [← hxb3]; exact Multiset.count_pos.mpr hxb_in
          omega
        · left; push Not at hle3; rcases hle3 with ⟨x, hx, hgt⟩; exact ⟨x, hx, by omega⟩
      have hc_nu3 : (∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3 := by
        by_cases hle3 : ∀ y ∈ c, y ≤ 3
        · right
          have hne1 : c.count 3 ≠ 1 := hnot_cu3 hle3
          have hpos : 1 ≤ c.count 3 := by
            have hyc3 : yc = 3 := by have := hle3 yc hyc_in; omega
            rw [← hyc3]; exact Multiset.count_pos.mpr hyc_in
          omega
        · left; push Not at hle3; rcases hle3 with ⟨y, hy, hgt⟩; exact ⟨y, hy, by omega⟩
      rcases branch_to_desc ha with ⟨aL, haL_len, haL_pw, haL_ge2, _, ha_split, haL_sum, ha_card⟩
      rw [har3] at haL_len
      rcases aL with _ | ⟨t, _ | ⟨q, _ | ⟨p, _ | _⟩⟩⟩ <;> simp at haL_len
      have hqt : q ≤ t := (List.pairwise_cons.mp haL_pw).1 q (by simp)
      have hpq : p ≤ q := (List.pairwise_cons.mp (List.pairwise_cons.mp haL_pw).2).1 p (by simp)
      have hp2 : 2 ≤ p := haL_ge2 p (by simp)
      set s := a.count 1
      have ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 := by
        rw [ha_split]; simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, Multiset.zero_add]
        rw [Multiset.cons_swap t q, Multiset.cons_swap t p, Multiset.cons_swap q p]
      have hdA : p + q + t + s = d := by
        simp only [List.sum_cons, List.sum_nil, add_zero] at haL_sum; clear * - haL_sum; omega
      have hs1 : 1 ≤ s := by
        simp only [List.length_cons, List.length_nil] at ha_card; clear * - ha_card ha4; omega
      have hq3 : 3 ≤ q := by
        by_contra hlt; have hq2 : q = 2 := by clear * - hp2 hpq hlt; omega
        have hp2e : p = 2 := by clear * - hp2 hpq hq2; omega
        have hcnt2 : 2 ≤ a.count 2 := by
          rw [ha_eq, hp2e, hq2, Multiset.count_cons_self, Multiset.count_cons_self]; omega
        clear * - hcnt2 ha2le1; omega
      have hac : a.card ≤ c.card := le_trans hab hbc
      by_cases hrc : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card
      · exact hH3 d p q t s a b c ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4
      · exact realizable_swap_bc (hH3 d p q t s a c b ha hc hb (by clear * - heuler; omega) hac hab
          hp2 hpq hq3 hqt hs1 ha_eq hdA hcr3 (by clear * - hrc; omega) h1c h1b hc_ge3 hb_nu3 hge4.symm)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
