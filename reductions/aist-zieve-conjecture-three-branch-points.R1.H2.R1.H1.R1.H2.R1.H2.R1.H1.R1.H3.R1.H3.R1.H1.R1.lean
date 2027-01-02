import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction `R1.H3.R1.H3.R1.H1.R1` for Exit C1 (`Y_top = 2, co₂ ≠ []`)

Splits `OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1`
into three exhaustive regimes after sorting the Stage-1 degree-3 defects `d3` ascending:

- `H1`: High regime after `steps = st.2.1 - cap` `looped12` steps (`t < M₂ ∨ (p + q - 1 ≤ M₂ ∧ p + q - 1 ≤ t)`).
- `H2`: Low regime with `D = 0` or `case1` (`b₂ ≠ [] ∧ p - 2 ≤ max_b2_df`).
- `H3`: Low regime with `0 < D` and `case2` (`b₂ = [] ∨ max_b2_df < p - 2`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points
open Multiset (replicate)
open List (Pairwise)

private def insertNatAsc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | hd :: tl => if x ≤ hd then x :: hd :: tl else hd :: insertNatAsc x tl

private def sortNatAsc : List ℕ → List ℕ
  | [] => []
  | x :: tl => insertNatAsc x (sortNatAsc tl)

private lemma insertNatAsc_props (x : ℕ) (L : List ℕ) (hpw : Pairwise (· ≤ ·) L) :
    ((insertNatAsc x L : Multiset ℕ) = x ::ₘ (L : Multiset ℕ)) ∧
    Pairwise (· ≤ ·) (insertNatAsc x L) := by
  induction L with
  | nil => simp [insertNatAsc]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    rcases ih htl with ⟨hms, hpw'⟩
    simp only [insertNatAsc]
    split_ifs with h
    · refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · exact le_trans h (hhd z hzt)
    · refine ⟨by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap], List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (insertNatAsc x tl : Multiset ℕ) := Multiset.mem_coe.mpr hz
      rw [hms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)

private lemma sortNatAsc_props (L : List ℕ) :
    ((sortNatAsc L : Multiset ℕ) = (L : Multiset ℕ)) ∧
    Pairwise (· ≤ ·) (sortNatAsc L) := by
  induction L with
  | nil => simp [sortNatAsc]
  | cons x tl ih =>
    rcases ih with ⟨hms, hpw⟩
    rcases insertNatAsc_props x (sortNatAsc tl) hpw with ⟨h1, h2⟩
    exact ⟨by simp [sortNatAsc, h1, hms], h2⟩

/-- Exit C1 high regime (`t < M₂ ∨ (p + q - 1 ≤ M₂ ∧ p + q - 1 ≤ t)`). -/
def H1 : Prop :=
 ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL : List ℕ),
 Branch d a → Branch d b → Branch d c →
 a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
 a = p ::ₘ q ::ₘ t ::ₘ replicate s 1 → p + q + t + s = d →
 3 ≤ bL.length → bL.length ≤ cL.length →
 1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
 ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) →
 Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
 Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
 (let st := (cL.drop bL.length).foldl (fun q y =>
  if q.2.2 > 0 then (q.1, q.2.1, q.2.2 + 1)
  else if q.2.1 = 0 then (q.1, 0, 1)
  else match q.1 with
   | u :: v :: r =>
     if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: r).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then (q.1, q.2.1, 1)
     else let m := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
      let k := min q.2.1 (min (y - 1) m); let w := (u.1 - (k + 1), u.2 + (y - k))
      let f := fun z => decide (z.1 > w.1 ∨ (z.1 = w.1 ∧ z.2 < w.2))
      ((v :: r).takeWhile f ++ w :: (v :: r).dropWhile f, q.2.1 - k, 0)
   | _ => (q.1, q.2.1, 1)) (bL.map (·, 0), s, 0)
  let cap := ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1
  let M2 := bL.length - (st.2.1 - cap)
  0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.1 < st.2.2 + cap ∧
  (t < M2 ∨ (p + q - 1 ≤ M2 ∧ p + q - 1 ≤ t))) →
 ∃ x y z : Perm (Fin d),
 fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
 x * y * z = 1 ∧ Transitive x y z

/-- Exit C1 low regime with `D = 0` or `case1` (`b₂ ≠ [] ∧ p - 2 ≤ max_b2_df`). -/
def H2 : Prop :=
 ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL d3 : List ℕ),
 Branch d a → Branch d b → Branch d c →
 a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
 a = p ::ₘ q ::ₘ t ::ₘ replicate s 1 → p + q + t + s = d →
 3 ≤ bL.length → bL.length ≤ cL.length →
 1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
 ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) →
 Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
 Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
 Pairwise (· ≤ ·) d3 →
 (let st := (cL.drop bL.length).foldl (fun q y =>
  if q.2.2 > 0 then (q.1, q.2.1, q.2.2 + 1)
  else if q.2.1 = 0 then (q.1, 0, 1)
  else match q.1 with
   | u :: v :: r =>
     if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: r).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then (q.1, q.2.1, 1)
     else let m := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
      let k := min q.2.1 (min (y - 1) m); let w := (u.1 - (k + 1), u.2 + (y - k))
      let f := fun z => decide (z.1 > w.1 ∨ (z.1 = w.1 ∧ z.2 < w.2))
      ((v :: r).takeWhile f ++ w :: (v :: r).dropWhile f, q.2.1 - k, 0)
   | _ => (q.1, q.2.1, 1)) (bL.map (·, 0), s, 0)
  let cap := ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1
  let stp := st.2.1 - cap; let M2 := bL.length - stp
  let m2 := max (st.1.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0)
   (if stp = 0 then 0 else 3 + d3.getD (2 * stp - 2) 0 + d3.getD (2 * stp - 1) 0)
  (d3 : Multiset ℕ) = ((st.1.filter (·.1 == 3)).map (·.2) : List ℕ) ∧
  0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.1 < st.2.2 + cap ∧
  M2 ≤ t ∧ M2 ≤ p + q - 2 ∧
  (((st.1.map (·.2)).sum = 0 ∧ st.2.1 ≤ cap) ∨ ((0 < stp ∨ st.1.any (·.1 == 2)) ∧ p - 2 ≤ m2))) →
 ∃ x y z : Perm (Fin d),
 fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
 x * y * z = 1 ∧ Transitive x y z

/-- Exit C1 low regime with `0 < D` and `case2` (`b₂ = [] ∨ max_b2_df < p - 2`). -/
def H3 : Prop :=
 ∀ (d p q t s : ℕ) (a b c : Multiset ℕ) (bL cL d3 : List ℕ),
 Branch d a → Branch d b → Branch d c →
 a.card + b.card + c.card = d + 2 → a.card ≤ b.card → a.card ≤ c.card →
 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ s →
 a = p ::ₘ q ::ₘ t ::ₘ replicate s 1 → p + q + t + s = d →
 3 ≤ bL.length → bL.length ≤ cL.length →
 1 ∈ b → 1 ∈ c → (∃ x ∈ b, 3 ≤ x) →
 ((∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) →
 Pairwise (· ≥ ·) bL → (bL : Multiset ℕ) = b.filter (2 ≤ ·) →
 Pairwise (· ≥ ·) cL → (cL : Multiset ℕ) = c.filter (2 ≤ ·) →
 Pairwise (· ≤ ·) d3 →
 (let st := (cL.drop bL.length).foldl (fun q y =>
  if q.2.2 > 0 then (q.1, q.2.1, q.2.2 + 1)
  else if q.2.1 = 0 then (q.1, 0, 1)
  else match q.1 with
   | u :: v :: r =>
     if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: r).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then (q.1, q.2.1, 1)
     else let m := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
      let k := min q.2.1 (min (y - 1) m); let w := (u.1 - (k + 1), u.2 + (y - k))
      let f := fun z => decide (z.1 > w.1 ∨ (z.1 = w.1 ∧ z.2 < w.2))
      ((v :: r).takeWhile f ++ w :: (v :: r).dropWhile f, q.2.1 - k, 0)
   | _ => (q.1, q.2.1, 1)) (bL.map (·, 0), s, 0)
  let cap := ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1
  let stp := st.2.1 - cap; let M2 := bL.length - stp
  let m2 := max (st.1.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0)
   (if stp = 0 then 0 else 3 + d3.getD (2 * stp - 2) 0 + d3.getD (2 * stp - 1) 0)
  (d3 : Multiset ℕ) = ((st.1.filter (·.1 == 3)).map (·.2) : List ℕ) ∧
  0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.1 < st.2.2 + cap ∧
  M2 ≤ t ∧ M2 ≤ p + q - 2 ∧
  (0 < (st.1.map (·.2)).sum ∨ cap < st.2.1) ∧
  ((stp = 0 ∧ st.1.any (·.1 == 2) = false) ∨ m2 < p - 2)) →
 ∃ x y z : Perm (Fin d),
 fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
 x * y * z = 1 ∧ Transitive x y z
theorem main : H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbr3 hrc h1b h1c hb_ge3 hc_nu3 _ hbL_pw hbL_ms hcL_pw hcL_ms hcond
  dsimp only at hcond
  set st := (cL.drop bL.length).foldl (fun (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) =>
    if acc.2.2 > 0 then (acc.1, acc.2.1, acc.2.2 + 1)
    else if acc.2.1 = 0 then (acc.1, 0, 1)
    else match acc.1 with
      | u :: v :: tl =>
        if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then (acc.1, acc.2.1, 1)
        else let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
             let k := min acc.2.1 (min (y - 1) mk); let nw := (u.1 - (k + 1), u.2 + (y - k))
             let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
             ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0)
      | _ => (acc.1, acc.2.1, 1)) (bL.map (·, 0), s, 0)
  obtain ⟨cap, hcap⟩ : ∃ x, x = ((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1 := ⟨_, rfl⟩
  rw [← hcap] at hcond
  set stp := st.2.1 - cap
  set M2 := bL.length - stp
  have hbL_c : bL.length = (b.filter (2 ≤ ·)).card := by have := congrArg Multiset.card hbL_ms; simpa using this
  have hcL_c : cL.length = (c.filter (2 ≤ ·)).card := by have := congrArg Multiset.card hcL_ms; simpa using this
  have hbl3 : 3 ≤ bL.length := by rw [hbL_c]; exact hbr3
  have hblc : bL.length ≤ cL.length := by rw [hbL_c, hcL_c]; exact hrc
  by_cases hhi : t < M2 ∨ (p + q - 1 ≤ M2 ∧ p + q - 1 ≤ t)
  · exact hH1 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
      hbl3 hblc h1b h1c hb_ge3 hc_nu3 hbL_pw hbL_ms hcL_pw hcL_ms
      (by dsimp only; rw [← hcap]; exact ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hhi⟩)
  · have hMt : M2 ≤ t := by clear * - hhi; omega
    have hMpq : M2 ≤ p + q - 2 := by clear * - hhi hMt; omega
    let raw3 := (st.1.filter (·.1 == 3)).map Prod.snd
    let d3 := sortNatAsc raw3
    rcases sortNatAsc_props raw3 with ⟨hd3_ms, hd3_pw⟩
    set m2 := max (st.1.foldl (fun m z => if z.1 = 2 then max m z.2 else m) 0)
      (if stp = 0 then 0 else 3 + d3.getD (2 * stp - 2) 0 + d3.getD (2 * stp - 1) 0)
    by_cases hc2 : ((st.1.map (·.2)).sum = 0 ∧ st.2.1 ≤ cap) ∨
        ((0 < stp ∨ st.1.any (·.1 == 2) = true) ∧ p - 2 ≤ m2)
    · exact hH2 d p q t s a b c bL cL d3 ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
        hbl3 hblc h1b h1c hb_ge3 hc_nu3 hbL_pw hbL_ms hcL_pw hcL_ms hd3_pw
        (by dsimp only; rw [← hcap]; exact ⟨hd3_ms, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hMt, hMpq, hc2⟩)
    · have hDpos : 0 < (st.1.map (·.2)).sum ∨ cap < st.2.1 := by
        by_contra hn; apply hc2; left; push Not at hn; clear * - hn; omega
      have hc2_neg : (stp = 0 ∧ st.1.any (·.1 == 2) = false) ∨ m2 < p - 2 := by
        by_cases hlt : m2 < p - 2
        · exact Or.inr hlt
        · left
          have hna : ¬ (0 < stp ∨ st.1.any (·.1 == 2) = true) :=
            fun h => hc2 (Or.inr ⟨h, by omega⟩)
          refine ⟨by by_contra h0; exact hna (Or.inl (Nat.pos_of_ne_zero h0)),
            by cases hb : st.1.any (·.1 == 2); rfl; exact (hna (Or.inr hb)).elim⟩
      exact hH3 d p q t s a b c bL cL d3 ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
        hbl3 hblc h1b h1c hb_ge3 hc_nu3 hbL_pw hbL_ms hcL_pw hcL_ms hd3_pw
        (by dsimp only; rw [← hcap]; exact ⟨hd3_ms, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hMt, hMpq, hDpos, hc2_neg⟩)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
