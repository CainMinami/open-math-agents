import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction R1.H3.R1.H4.R1 for Exit A (co₁ = [])

Splits Exit A (co₁ = []) via the deterministic 4-tuple Stage-1 loop (tracking maxOpDF
alongside (b₁, sr₁, rem)) into four exhaustive regimes:
- H1: OA-0 high regime ((sr₁ ≤ dcap ∨ M = 3) ∧ ¬(M + 1 ≤ t ∧ M ≤ p + q - 2)).
- H2: OA-0 low regime with maxOpDF ≤ 2.
- H3: OA-0 low regime with 3 ≤ maxOpDF (Family I).
- H4: Over-cap regime (dcap < sr₁ ∧ 4 ≤ M).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private def step3 (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) : List (ℕ × ℕ) × ℕ × ℕ :=
  if acc.2.2 > 0 then (acc.1, acc.2.1, acc.2.2 + 1)
  else if acc.2.1 = 0 then (acc.1, 0, 1)
  else match acc.1 with
    | u :: v :: tl =>
      if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
        (acc.1, acc.2.1, 1)
      else
        let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
        let k := min acc.2.1 (min (y - 1) mk)
        let nw := (u.1 - (k + 1), u.2 + (y - k))
        let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
        ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0)
    | _ => (acc.1, acc.2.1, 1)

private def step4 (acc : List (ℕ × ℕ) × ℕ × ℕ × ℕ) (y : ℕ) : List (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  if acc.2.2.1 > 0 then (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
  else if acc.2.1 = 0 then (acc.1, 0, 1, acc.2.2.2)
  else match acc.1 with
    | u :: v :: tl =>
      if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
        (acc.1, acc.2.1, 1, acc.2.2.2)
      else
        let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
        let k := min acc.2.1 (min (y - 1) mk)
        let nw := (u.1 - (k + 1), u.2 + (y - k))
        let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
        ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0, max acc.2.2.2 (y - k))
    | _ => (acc.1, acc.2.1, 1, acc.2.2.2)

private lemma foldl_step4_proj (L : List ℕ) (b : List (ℕ × ℕ)) (sr r m : ℕ) :
    let s4 := L.foldl step4 (b, sr, r, m)
    (s4.1, s4.2.1, s4.2.2.1) = L.foldl step3 (b, sr, r) := by
  induction L generalizing b sr r m with
  | nil => rfl
  | cons y tl ih =>
    simp only [List.foldl_cons, step4, step3]
    split_ifs with h1 h2
    · exact ih _ _ _ _
    · exact ih _ _ _ _
    · cases b with
      | nil => exact ih _ _ _ _
      | cons u rest =>
        cases rest with
        | nil => exact ih _ _ _ _
        | cons v tl' =>
          simp only
          split_ifs <;> exact ih _ _ _ _

/-- Exit A OA-0 high regime. -/
def H1 : Prop :=
  ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL : List ℕ),
    Branch d a → Branch d b → Branch d c →
    a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
    a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 → p + q + t + s = d →
    3 ≤ bL.length → bL.length ≤ cL.length →
    1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
    ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) → ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    List.Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
    List.Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
    (let st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ × ℕ) (y : ℕ) =>
      if acc.2.2.1 > 0 then (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
      else if acc.2.1 = 0 then (acc.1, 0, 1, acc.2.2.2)
      else match acc.1 with
        | u :: v :: tl =>
          if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
            (acc.1, acc.2.1, 1, acc.2.2.2)
          else
            let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
            let k := min acc.2.1 (min (y - 1) mk)
            let nw := (u.1 - (k + 1), u.2 + (y - k))
            let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
            ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0, max acc.2.2.2 (y - k))
        | _ => (acc.1, acc.2.1, 1, acc.2.2.2)) (bL.map (·, 0), s, 0, 0)
     let dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
     st.2.2.1 = 0 ∧ (st.2.1 ≤ dcap ∨ bL.length = 3) ∧ ¬ (bL.length + 1 ≤ t ∧ bL.length ≤ p + q - 2)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit A OA-0 low regime with maxOpDF ≤ 2. -/
def H2 : Prop :=
  ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL : List ℕ),
    Branch d a → Branch d b → Branch d c →
    a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
    a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 → p + q + t + s = d →
    3 ≤ bL.length → bL.length ≤ cL.length →
    1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
    ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) → ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    List.Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
    List.Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
    (let st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ × ℕ) (y : ℕ) =>
      if acc.2.2.1 > 0 then (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
      else if acc.2.1 = 0 then (acc.1, 0, 1, acc.2.2.2)
      else match acc.1 with
        | u :: v :: tl =>
          if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
            (acc.1, acc.2.1, 1, acc.2.2.2)
          else
            let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
            let k := min acc.2.1 (min (y - 1) mk)
            let nw := (u.1 - (k + 1), u.2 + (y - k))
            let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
            ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0, max acc.2.2.2 (y - k))
        | _ => (acc.1, acc.2.1, 1, acc.2.2.2)) (bL.map (·, 0), s, 0, 0)
     let dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
     st.2.2.1 = 0 ∧ (st.2.1 ≤ dcap ∨ bL.length = 3) ∧ bL.length + 1 ≤ t ∧ bL.length ≤ p + q - 2 ∧ st.2.2.2 ≤ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit A OA-0 low regime with 3 ≤ maxOpDF (Family I). -/
def H3 : Prop :=
  ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL : List ℕ),
    Branch d a → Branch d b → Branch d c →
    a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
    a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 → p + q + t + s = d →
    3 ≤ bL.length → bL.length ≤ cL.length →
    1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
    ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) → ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    List.Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
    List.Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
    (let st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ × ℕ) (y : ℕ) =>
      if acc.2.2.1 > 0 then (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
      else if acc.2.1 = 0 then (acc.1, 0, 1, acc.2.2.2)
      else match acc.1 with
        | u :: v :: tl =>
          if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
            (acc.1, acc.2.1, 1, acc.2.2.2)
          else
            let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
            let k := min acc.2.1 (min (y - 1) mk)
            let nw := (u.1 - (k + 1), u.2 + (y - k))
            let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
            ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0, max acc.2.2.2 (y - k))
        | _ => (acc.1, acc.2.1, 1, acc.2.2.2)) (bL.map (·, 0), s, 0, 0)
     let dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
     st.2.2.1 = 0 ∧ (st.2.1 ≤ dcap ∨ bL.length = 3) ∧ bL.length + 1 ≤ t ∧ bL.length ≤ p + q - 2 ∧ 3 ≤ st.2.2.2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit A over-cap regime (dcap < sr₁ ∧ 4 ≤ M). -/
def H4 : Prop :=
  ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL : List ℕ),
    Branch d a → Branch d b → Branch d c →
    a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
    a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 → p + q + t + s = d →
    3 ≤ bL.length → bL.length ≤ cL.length →
    1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
    ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) → ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    List.Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
    List.Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
    (let st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ × ℕ) (y : ℕ) =>
      if acc.2.2.1 > 0 then (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
      else if acc.2.1 = 0 then (acc.1, 0, 1, acc.2.2.2)
      else match acc.1 with
        | u :: v :: tl =>
          if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
            (acc.1, acc.2.1, 1, acc.2.2.2)
          else
            let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
            let k := min acc.2.1 (min (y - 1) mk)
            let nw := (u.1 - (k + 1), u.2 + (y - k))
            let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
            ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0, max acc.2.2.2 (y - k))
        | _ => (acc.1, acc.2.1, 1, acc.2.2.2)) (bL.map (·, 0), s, 0, 0)
     let dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
     st.2.2.1 = 0 ∧ dcap < st.2.1 ∧ 4 ≤ bL.length) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro hH1 hH2 hH3 hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms hrem3
  have hbl3 : 3 ≤ bL.length := by have := congrArg Multiset.card hbL_ms; simp at this; omega
  have hblc : bL.length ≤ cL.length := by
    have h1 := congrArg Multiset.card hbL_ms; have h2 := congrArg Multiset.card hcL_ms; simp at h1 h2; omega
  set st := (cL.drop bL.length).foldl step4 (bL.map (·, 0), s, 0, 0)
  have hproj : (st.1, st.2.1, st.2.2.1) = (cL.drop bL.length).foldl step3 (bL.map (·, 0), s, 0) :=
    foldl_step4_proj (cL.drop bL.length) (bL.map (·, 0)) s 0 0
  have hrem0 : st.2.2.1 = 0 := by
    have h := congrArg (fun x => x.2.2) hproj; exact h.trans hrem3
  set dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
  by_cases hterm : st.2.1 ≤ dcap ∨ bL.length = 3
  · by_cases hlow : bL.length + 1 ≤ t ∧ bL.length ≤ p + q - 2
    · by_cases hdm2 : st.2.2.2 ≤ 2
      · exact hH2 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hrem0, hterm, hlow.1, hlow.2, hdm2⟩
      · exact hH3 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
          ⟨hrem0, hterm, hlow.1, hlow.2, show 3 ≤ st.2.2.2 by clear * - hdm2; omega⟩
    · exact hH1 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
        hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hrem0, hterm, hlow⟩
  · push Not at hterm
    exact hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
      hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
      ⟨hrem0, hterm.1, by clear * - hbl3 hterm; omega⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
