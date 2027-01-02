import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction `R1.H3.R1.H3.R1.H3.R1` for Exit C2 (`b4`, `1 ≤ u₀`)

Splits `OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3`
using the exact post-`pk_b4` capacity `dc = kc + (if (st.1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3 then 1 else 0)`,
final size `Mf = bL.length - (st.2.1 - dc)`, and `|gt1| = st.2.1 - dc`:

- `H1`: High regime (`t ≤ Mf ∨ p + q - 2 < Mf`), closed by `s5_originA_hi_regime_close`.
- `H2`: Low regime with `|gt1| = 1` (`st.2.1 = dc + 1`), closed by `s5_originA1_b4_one_gt1_finish`.
- `H3`: Low regime with `2 ≤ |gt1|` and clean `c_fin` (`st.2.1 = st.2.2 + dc`), closed via `hov_bdeg2`.
- `H4`: Low regime with `2 ≤ |gt1|` and dirty `c_fin` (`st.2.2 + dc < st.2.1`), closed via `hov_cops`.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Exit C2 (`1 ≤ u₀`) high regime (`t ≤ Mf ∨ p + q - 2 < Mf`). -/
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
 (let st := (cL.drop bL.length).foldl (fun q y =>
  if q.2.2 > 0 then (q.1, q.2.1, q.2.2 + 1)
  else if q.2.1 = 0 then (q.1, 0, 1)
  else match q.1 with
   | u :: v :: r =>
     if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: r).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then (q.1, q.2.1, 1)
     else let m := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
      let k := min q.2.1 (min (y - 1) m); let w := (u.1 - (k + 1), u.2 + (y - k))
      let f := fun z : ℕ × ℕ => decide (z.1 > w.1 ∨ (z.1 = w.1 ∧ z.2 < w.2))
      ((v :: r).takeWhile f ++ w :: (v :: r).dropWhile f, q.2.1 - k, 0)
   | _ => (q.1, q.2.1, 1)) (bL.map (·, 0), s, 0)
  let kc := ((cL.take bL.length).tail.filter (3 ≤ ·)).length
  let cap := kc + min (cL.headD 3 - 3) 1
  let dc := kc + if (st.1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3 then 1 else 0
  let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
  let Mf := bL.length - (st.2.1 - dc)
  0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.2 + cap ≤ st.2.1 ∧ 1 ≤ u0 ∧
  (t ≤ Mf ∨ p + q - 2 < Mf)) →
 ∃ x y z : Perm (Fin d),
 fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
 x * y * z = 1 ∧ Transitive x y z

/-- Exit C2 (`1 ≤ u₀`) low regime with `|gt1| = 1` (`st.2.1 = dc + 1`). -/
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
 (let st := (cL.drop bL.length).foldl (fun q y =>
  if q.2.2 > 0 then (q.1, q.2.1, q.2.2 + 1)
  else if q.2.1 = 0 then (q.1, 0, 1)
  else match q.1 with
   | u :: v :: r =>
     if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: r).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then (q.1, q.2.1, 1)
     else let m := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
      let k := min q.2.1 (min (y - 1) m); let w := (u.1 - (k + 1), u.2 + (y - k))
      let f := fun z : ℕ × ℕ => decide (z.1 > w.1 ∨ (z.1 = w.1 ∧ z.2 < w.2))
      ((v :: r).takeWhile f ++ w :: (v :: r).dropWhile f, q.2.1 - k, 0)
   | _ => (q.1, q.2.1, 1)) (bL.map (·, 0), s, 0)
  let kc := ((cL.take bL.length).tail.filter (3 ≤ ·)).length
  let cap := kc + min (cL.headD 3 - 3) 1
  let dc := kc + if (st.1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3 then 1 else 0
  let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
  let Mf := bL.length - (st.2.1 - dc)
  0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.2 + cap ≤ st.2.1 ∧ 1 ≤ u0 ∧
  Mf + 1 ≤ t ∧ Mf ≤ p + q - 2 ∧ st.2.1 = dc + 1) →
 ∃ x y z : Perm (Fin d),
 fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
 x * y * z = 1 ∧ Transitive x y z

/-- Exit C2 (`1 ≤ u₀`) low regime with `2 ≤ |gt1|` and clean `c_fin` (`st.2.1 = st.2.2 + dc`). -/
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
 (let st := (cL.drop bL.length).foldl (fun q y =>
  if q.2.2 > 0 then (q.1, q.2.1, q.2.2 + 1)
  else if q.2.1 = 0 then (q.1, 0, 1)
  else match q.1 with
   | u :: v :: r =>
     if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: r).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then (q.1, q.2.1, 1)
     else let m := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
      let k := min q.2.1 (min (y - 1) m); let w := (u.1 - (k + 1), u.2 + (y - k))
      let f := fun z : ℕ × ℕ => decide (z.1 > w.1 ∨ (z.1 = w.1 ∧ z.2 < w.2))
      ((v :: r).takeWhile f ++ w :: (v :: r).dropWhile f, q.2.1 - k, 0)
   | _ => (q.1, q.2.1, 1)) (bL.map (·, 0), s, 0)
  let kc := ((cL.take bL.length).tail.filter (3 ≤ ·)).length
  let cap := kc + min (cL.headD 3 - 3) 1
  let dc := kc + if (st.1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3 then 1 else 0
  let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
  let Mf := bL.length - (st.2.1 - dc)
  0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.2 + cap ≤ st.2.1 ∧ 1 ≤ u0 ∧
  Mf + 1 ≤ t ∧ Mf ≤ p + q - 2 ∧ dc + 2 ≤ st.2.1 ∧ st.2.1 = st.2.2 + dc) →
 ∃ x y z : Perm (Fin d),
 fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
 x * y * z = 1 ∧ Transitive x y z

/-- Exit C2 (`1 ≤ u₀`) low regime with `2 ≤ |gt1|` and dirty `c_fin` (`st.2.2 + dc < st.2.1`). -/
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
 (let st := (cL.drop bL.length).foldl (fun q y =>
  if q.2.2 > 0 then (q.1, q.2.1, q.2.2 + 1)
  else if q.2.1 = 0 then (q.1, 0, 1)
  else match q.1 with
   | u :: v :: r =>
     if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: r).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then (q.1, q.2.1, 1)
     else let m := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
      let k := min q.2.1 (min (y - 1) m); let w := (u.1 - (k + 1), u.2 + (y - k))
      let f := fun z : ℕ × ℕ => decide (z.1 > w.1 ∨ (z.1 = w.1 ∧ z.2 < w.2))
      ((v :: r).takeWhile f ++ w :: (v :: r).dropWhile f, q.2.1 - k, 0)
   | _ => (q.1, q.2.1, 1)) (bL.map (·, 0), s, 0)
  let kc := ((cL.take bL.length).tail.filter (3 ≤ ·)).length
  let cap := kc + min (cL.headD 3 - 3) 1
  let dc := kc + if (st.1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3 then 1 else 0
  let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
  let Mf := bL.length - (st.2.1 - dc)
  0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.2 + cap ≤ st.2.1 ∧ 1 ≤ u0 ∧
  Mf + 1 ≤ t ∧ Mf ≤ p + q - 2 ∧ dc + 2 ≤ st.2.1 ∧ st.2.2 + dc < st.2.1) →
 ∃ x y z : Perm (Fin d),
 fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
 x * y * z = 1 ∧ Transitive x y z
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro hH1 hH2 hH3 hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms hcond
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
  set kc := ((cL.take bL.length).tail.filter (3 ≤ ·)).length
  set cap := kc + min (cL.headD 3 - 3) 1
  set dc := kc + if (st.1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3 then 1 else 0
  set Mf := bL.length - (st.2.1 - dc)
  change 0 < st.2.2 ∧ 0 < st.2.1 ∧ (c.filter (3 ≤ ·)).card < bL.length ∧ st.2.2 + cap ≤ st.2.1 ∧ _ at hcond
  have hdc_le : dc ≤ cap := by dsimp only [dc, cap]; split_ifs <;> omega
  by_cases hhi : t ≤ Mf ∨ p + q - 2 < Mf
  · exact hH1 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
      hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
      ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hhi⟩
  · have hMt : Mf + 1 ≤ t := by clear * - hhi; omega
    have hMpq : Mf ≤ p + q - 2 := by clear * - hhi; omega
    by_cases h1 : st.2.1 = dc + 1
    · exact hH2 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
        hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
        ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hMt, hMpq, h1⟩
    · have h2 : dc + 2 ≤ st.2.1 := by have hco := hcond.1; have hge := hcond.2.2.2.1; clear * - hco hge hdc_le h1; omega
      by_cases hcl : st.2.1 = st.2.2 + dc
      · exact hH3 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
          ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hMt, hMpq, h2, hcl⟩
      · have hdi : st.2.2 + dc < st.2.1 := by have hge := hcond.2.2.2.1; clear * - hge hdc_le hcl; omega
        exact hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
          ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hMt, hMpq, h2, hdi⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
