import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction R1.H3.R1.H4.R1.H2.R1 for Exit A OA-0 (maxOpDF ≤ 2)

Splits Exit A OA-0 low regime with `maxOpDF ≤ 2` into two cases on `maxOpDF`:
- H1: `maxOpDF = 0` (`D = 0`, closed via `s5_originA1_D0_finish_gen`).
- H2: `1 ≤ maxOpDF ≤ 2` (`0 < D`, closed via `s5_originA1_Dm2_from_alloc` / `s5_originA1_Dm2_swap_dispatch`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Exit A OA-0 low regime with `maxOpDF = 0` (`D = 0`). -/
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
     st.2.2.1 = 0 ∧ (st.2.1 ≤ dcap ∨ bL.length = 3) ∧ bL.length + 1 ≤ t ∧ bL.length ≤ p + q - 2 ∧ st.2.2.2 = 0) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit A OA-0 low regime with `1 ≤ maxOpDF ≤ 2` (`0 < D`). -/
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
     st.2.2.1 = 0 ∧ (st.2.1 ≤ dcap ∨ bL.length = 3) ∧ bL.length + 1 ≤ t ∧ bL.length ≤ p + q - 2 ∧ 1 ≤ st.2.2.2 ∧ st.2.2.2 ≤ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro hH1 hH2 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms hcond
  dsimp only at hcond
  rcases hcond with ⟨hrem0, hterm, hMt1, hMpq, hdm2⟩
  by_cases h0 : ((cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ × ℕ) (y : ℕ) =>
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
        | _ => (acc.1, acc.2.1, 1, acc.2.2.2)) (bL.map (·, 0), s, 0, 0)).2.2.2 = 0
  · exact hH1 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
      hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hrem0, hterm, hMt1, hMpq, h0⟩
  · exact hH2 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
      hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hrem0, hterm, hMt1, hMpq, by clear * - h0; omega, hdm2⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
