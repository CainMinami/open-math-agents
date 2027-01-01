import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction `R1.H3.R1.H1.R1` for Exit B (`co₁ ≠ [] ∧ sr₁ = 0`)

Splits `OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1`
into four exhaustive regimes using the Stage-1 output `(st.1, u₀)`:

- `H1`: High regime (`t < M ∨ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t)`), closed directly by `3A`/`t < M`.
- `H2`: Low regime with `u₀` dominating all Stage-1 defects (`∀ z ∈ st.1, z.2 ≤ u₀`).
- `H3`: Low regime where the maximum defect `> u₀` is attained at degree `≥ 3` (`B1`/`B2`).
- `H4`: Low regime where the maximum defect `> u₀` is strictly attained only at degree `≤ 2` (`B3`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma list_max_snd_exists (L : List (ℕ × ℕ)) (hne : L ≠ []) :
    ∃ x ∈ L, ∀ y ∈ L, y.2 ≤ x.2 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a r ih =>
    by_cases hr : r = []
    · subst hr; exact ⟨a, by simp, fun y hy => by simp at hy; rw [hy]⟩
    · rcases ih hr with ⟨m, hm, hmax⟩
      by_cases hle : a.2 ≤ m.2
      · exact ⟨m, by simp [hm], fun y hy => by rcases List.mem_cons.mp hy with rfl | hyr; exact hle; exact hmax y hyr⟩
      · exact ⟨a, by simp, fun y hy => by rcases List.mem_cons.mp hy with rfl | hyr; exact le_rfl; exact le_trans (hmax y hyr) (by omega)⟩

/-- Exit B high regime (`t < M ∨ (p + q - 1 ≤ M ∧ p + q - 1 ≤ t)`). -/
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
     0 < st.2.2 ∧ st.2.1 = 0 ∧ (t < bL.length ∨ (p + q - 1 ≤ bL.length ∧ p + q - 1 ≤ t))) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit B low regime (`M ≤ t ∧ M ≤ p + q - 2`) with `∀ z ∈ st.1, z.2 ≤ u₀`. -/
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
     let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
     0 < st.2.2 ∧ st.2.1 = 0 ∧ bL.length ≤ t ∧ bL.length ≤ p + q - 2 ∧ ∀ z ∈ st.1, z.2 ≤ u0) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit B low regime (`M ≤ t ∧ M ≤ p + q - 2`) with max defect `> u₀` attained at degree `≥ 3`. -/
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
     let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
     0 < st.2.2 ∧ st.2.1 = 0 ∧ bL.length ≤ t ∧ bL.length ≤ p + q - 2 ∧
       ∃ x ∈ st.1, 3 ≤ x.1 ∧ u0 < x.2 ∧ ∀ y ∈ st.1, y.2 ≤ x.2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit B low regime (`M ≤ t ∧ M ≤ p + q - 2`) with max defect `> u₀` attained only at degree `≤ 2`. -/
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
     let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
     0 < st.2.2 ∧ st.2.1 = 0 ∧ bL.length ≤ t ∧ bL.length ≤ p + q - 2 ∧
       ∃ x ∈ st.1, x.1 ≤ 2 ∧ u0 < x.2 ∧ ∀ y ∈ st.1, 3 ≤ y.1 → y.2 < x.2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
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
  set u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
  by_cases hhi : t < bL.length ∨ (p + q - 1 ≤ bL.length ∧ p + q - 1 ≤ t)
  · exact hH1 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
      hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hcond.1, hcond.2, hhi⟩
  · have hMt : bL.length ≤ t := by clear * - hhi; omega
    have hMpq : bL.length ≤ p + q - 2 := by clear * - hhi hMt; omega
    by_cases hdom : ∀ z ∈ st.1, z.2 ≤ u0
    · exact hH2 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
        hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms ⟨hcond.1, hcond.2, hMt, hMpq, hdom⟩
    · have hne : st.1 ≠ [] := by intro h; apply hdom; intro z hz; rw [h] at hz; simp at hz
      rcases list_max_snd_exists st.1 hne with ⟨xm, hxm_in, hxm_max⟩
      have hxm_gt : u0 < xm.2 := by
        by_contra hle; apply hdom; intro z hz; exact le_trans (hxm_max z hz) (Nat.le_of_not_lt hle)
      by_cases hge3 : ∃ x ∈ st.1, 3 ≤ x.1 ∧ x.2 = xm.2
      · rcases hge3 with ⟨x, hx_in, hx3, hxeq⟩
        exact hH3 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
          ⟨hcond.1, hcond.2, hMt, hMpq, ⟨x, hx_in, hx3, hxeq ▸ hxm_gt, fun y hy => hxeq ▸ hxm_max y hy⟩⟩
      · have hxm_le2 : xm.1 ≤ 2 := by by_contra hgt; exact hge3 ⟨xm, hxm_in, by omega, rfl⟩
        exact hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
          hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms
          ⟨hcond.1, hcond.2, hMt, hMpq, ⟨xm, hxm_in, hxm_le2, hxm_gt, fun y hy hy3 => by
            have hle := hxm_max y hy
            have hne' : y.2 ≠ xm.2 := fun heq => hge3 ⟨y, hy, hy3, heq⟩
            omega⟩⟩

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
