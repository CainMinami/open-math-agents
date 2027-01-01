import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction `R1.H3.R1` for General Stratum 3 (`both1`)

Splits `OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3`
(General Stratum 3, `3 ≤ r(b) ≤ r(c)`) into four exhaustive regimes according to the
deterministic Stage-1 greedy attachment loop on the descending `≥ 2`-part lists `(bL, cL)`:

- `H1`: Exit B (`co₁ ≠ [] ∧ sr₁ = 0`).
- `H2`: Exit C with `Y_top ≥ 3` (`co₁ ≠ [] ∧ 0 < sr₁ ∧ r(b) ≤ |c_{≥3}|`).
- `H3`: Exit C with `Y_top = 2` (`co₁ ≠ [] ∧ 0 < sr₁ ∧ |c_{≥3}| < r(b)`).
- `H4`: Exit A (`co₁ = []`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private def insertNatDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | hd :: tl => if x ≥ hd then x :: hd :: tl else hd :: insertNatDesc x tl

private def sortNatDesc : List ℕ → List ℕ
  | [] => []
  | x :: tl => insertNatDesc x (sortNatDesc tl)

private lemma insertNatDesc_props (x : ℕ) (L : List ℕ) (hpw : List.Pairwise (· ≥ ·) L) :
    ((insertNatDesc x L : Multiset ℕ) = x ::ₘ (L : Multiset ℕ)) ∧
    List.Pairwise (· ≥ ·) (insertNatDesc x L) := by
  induction L with
  | nil => simp [insertNatDesc]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    rcases ih htl with ⟨hms, hpw'⟩
    simp only [insertNatDesc]
    split_ifs with h
    · refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · exact le_trans (hhd z hzt) h
    · refine ⟨by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap], List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (insertNatDesc x tl : Multiset ℕ) := Multiset.mem_coe.mpr hz
      rw [hms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma sortNatDesc_props (L : List ℕ) :
    ((sortNatDesc L : Multiset ℕ) = (L : Multiset ℕ)) ∧
    List.Pairwise (· ≥ ·) (sortNatDesc L) := by
  induction L with
  | nil => simp [sortNatDesc]
  | cons x tl ih =>
    rcases ih with ⟨hms, hpw⟩
    rcases insertNatDesc_props x (sortNatDesc tl) hpw with ⟨h1, h2⟩
    exact ⟨by simp [sortNatDesc, h1, hms], h2⟩

private lemma filter_desc_exists (m : Multiset ℕ) :
    ∃ L : List ℕ, List.Pairwise (· ≥ ·) L ∧ (L : Multiset ℕ) = m.filter (2 ≤ ·) := by
  rcases Quotient.exists_rep (m.filter (2 ≤ ·)) with ⟨raw, hraw⟩
  rcases sortNatDesc_props raw with ⟨hms, hpw⟩
  exact ⟨sortNatDesc raw, hpw, by rw [hms]; exact hraw⟩

/-- Exit B of Stage 1 (`co₁ ≠ [] ∧ sr₁ = 0`). -/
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
     0 < st.2.2 ∧ st.2.1 = 0) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit C of Stage 1 with `Y_top ≥ 3` (`co₁ ≠ [] ∧ 0 < sr₁ ∧ r(b) ≤ |c_{≥3}|`). -/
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
     0 < st.2.2 ∧ 0 < st.2.1 ∧ bL.length ≤ (c.filter (3 ≤ ·)).card) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit C of Stage 1 with `Y_top = 2` (`co₁ ≠ [] ∧ 0 < sr₁ ∧ |c_{≥3}| < r(b)`). -/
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
     0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit A of Stage 1 (`co₁ = []`). -/
def H4 : Prop :=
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
     st.2.2 = 0) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro hH1 hH2 hH3 hH4 d p q t s a b c ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4
  rcases filter_desc_exists b with ⟨bL, hbL_pw, hbL_ms⟩
  rcases filter_desc_exists c with ⟨cL, hcL_pw, hcL_ms⟩
  let st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) =>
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
  by_cases hrem : st.2.2 = 0
  · exact hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
      hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms hrem
  · have hrem_pos : 0 < st.2.2 := Nat.pos_of_ne_zero hrem
    by_cases hsr0 : st.2.1 = 0
    · exact hH1 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
        hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hrem_pos, hsr0⟩
    · have hsr_pos : 0 < st.2.1 := Nat.pos_of_ne_zero hsr0
      by_cases hY3 : bL.length ≤ (c.filter (3 ≤ ·)).card
      · exact hH2 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hrem_pos, hsr_pos, hY3⟩
      · exact hH3 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hrem_pos, hsr_pos, Nat.lt_of_not_ge hY3⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
