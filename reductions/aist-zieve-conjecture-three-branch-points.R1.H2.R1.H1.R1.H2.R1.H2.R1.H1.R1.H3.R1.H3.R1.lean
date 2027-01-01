import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction `R1.H3.R1.H3.R1` for Exit C (`Y_top = 2`)

Splits `OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3`
(Exit C of Stage 1 with `Y_top = 2`) into three exhaustive sub-regimes according to the exact
closed-form termination invariant of `s5_b4_looped12_loop_ex` and the top-item defect `u₀`:

- `H1`: Exit C1 (`sr₁ < co₁.length + cap`, so `s5_b4_looped12_loop_ex` stops with `co₂ ≠ []`).
- `H2`: Exit C2 (`b4`) with `u₀ = 0` (`co₁.length + cap ≤ sr₁` and `b₁[0].dF = 0`).
- `H3`: Exit C2 (`b4`) with `1 ≤ u₀` (`co₁.length + cap ≤ sr₁` and `1 ≤ b₁[0].dF`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Exit C1 (`co₂ ≠ []`): `sr₁ < co₁.length + cap` after Stage 1 with `Y_top = 2`. -/
def H1 : Prop :=
  ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL : List ℕ),
    Branch d a → Branch d b → Branch d c →
    a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
    a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 → p + q + t + s = d →
    3 ≤ (b.filter (2 ≤ ·)).card → (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
    ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) → ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    List.Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
    List.Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
    (let st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) =>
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
        | _ => (acc.1, acc.2.1, 1)) (bL.map (·, 0), s, 0)
     let cap := ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1
     0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.1 < st.2.2 + cap) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit C2 (`b4`, `co₂ = []`) with `u₀ = 0` (`b₁[0].dF = 0`). -/
def H2 : Prop :=
  ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL : List ℕ),
    Branch d a → Branch d b → Branch d c →
    a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
    a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 → p + q + t + s = d →
    3 ≤ (b.filter (2 ≤ ·)).card → (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
    ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) → ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    List.Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
    List.Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
    (let st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) =>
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
        | _ => (acc.1, acc.2.1, 1)) (bL.map (·, 0), s, 0)
     let cap := ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1
     let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
     0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.2 + cap ≤ st.2.1 ∧ u0 = 0) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit C2 (`b4`, `co₂ = []`) with `1 ≤ u₀` (`1 ≤ b₁[0].dF`). -/
def H3 : Prop :=
  ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL : List ℕ),
    Branch d a → Branch d b → Branch d c →
    a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
    a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 → p + q + t + s = d →
    3 ≤ (b.filter (2 ≤ ·)).card → (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card →
    1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
    ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) → ((∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y)) →
    List.Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
    List.Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
    (let st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) =>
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
        | _ => (acc.1, acc.2.1, 1)) (bL.map (·, 0), s, 0)
     let cap := ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1
     let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
     0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.2 + cap ≤ st.2.1 ∧ 1 ≤ u0) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro hH1 hH2 hH3 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms hcond
  dsimp only at hcond
  set st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) =>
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
      | _ => (acc.1, acc.2.1, 1)) (bL.map (·, 0), s, 0)
  set cap := ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1
  set u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
  by_cases hc1 : st.2.1 < st.2.2 + cap
  · exact hH1 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
      hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hcond.1, hcond.2.1, hcond.2.2, hc1⟩
  · have hge : st.2.2 + cap ≤ st.2.1 := Nat.le_of_not_lt hc1
    by_cases hu0 : u0 = 0
    · exact hH2 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
        hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hcond.1, hcond.2.1, hcond.2.2, hge, hu0⟩
    · exact hH3 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
        hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
        ⟨hcond.1, hcond.2.1, hcond.2.2, hge, Nat.pos_of_ne_zero hu0⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
