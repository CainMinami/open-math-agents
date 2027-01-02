import OMAStatements.S_oeis_a334745_c2

namespace OMA.P_oeis_a334745_c2

open OMA.S_oeis_a334745_c2

/-! ### Part 1: Closed forms for `wave`, `edge`, `spiral`, `table`, and `rows` -/

private lemma wave_eq_choose (r : ℕ) (u v : ℤ) :
    wave r u v = if u.natAbs + v.natAbs = r then r.choose u.natAbs else 0 := by
  induction r generalizing u v with
  | zero =>
    simp only [wave]
    by_cases h0 : u = 0 ∧ v = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · simp [h0]
  | succ r ih =>
    unfold wave
    by_cases h : u.natAbs + v.natAbs = r + 1
    · rw [if_pos h, if_pos h, ih, ih, ih, ih]
      have hsub1 : (u - 1).natAbs + v.natAbs = r ↔ 0 < u := by omega
      have hadd1 : (u + 1).natAbs + v.natAbs = r ↔ u < 0 := by omega
      have hsub2 : u.natAbs + (v - 1).natAbs = r ↔ 0 < v := by omega
      have hadd2 : u.natAbs + (v + 1).natAbs = r ↔ v < 0 := by omega
      rw [if_congr hsub1 rfl rfl, if_congr hadd1 rfl rfl,
          if_congr hsub2 rfl rfl, if_congr hadd2 rfl rfl]
      by_cases hu : u = 0
      · subst hu
        have hv : v.natAbs = r + 1 := by omega
        by_cases hvp : 0 < v
        · simp [hvp, show ¬(v < 0) by omega]
        · have hvn : v < 0 := by omega
          simp [hvp, hvn]
      · by_cases hv : v = 0
        · subst hv
          by_cases hup : 0 < u
          · have ha : (u - 1).natAbs = r := by omega
            have hb : u.natAbs = r + 1 := by omega
            simp [hup, show ¬(u < 0) by omega, ha, hb]
          · have hun : u < 0 := by omega
            have ha : (u + 1).natAbs = r := by omega
            have hb : u.natAbs = r + 1 := by omega
            simp [hup, hun, ha, hb]
        · by_cases hup : 0 < u <;> by_cases hvp : 0 < v
          · have hlt : (u - 1).natAbs + 1 = u.natAbs := by omega
            simp only [hup, show ¬(u < 0) by omega, hvp, show ¬(v < 0) by omega,
              ↓reduceIte, add_zero]
            rw [← hlt, Nat.choose_succ_succ]
          · have hvn : v < 0 := by omega
            have hlt : (u - 1).natAbs + 1 = u.natAbs := by omega
            simp only [hup, show ¬(u < 0) by omega, hvp, hvn, ↓reduceIte, add_zero]
            rw [← hlt, Nat.choose_succ_succ]
          · have hun : u < 0 := by omega
            have hlt : (u + 1).natAbs + 1 = u.natAbs := by omega
            simp only [hup, hun, hvp, show ¬(v < 0) by omega, ↓reduceIte, zero_add, add_zero]
            rw [← hlt, Nat.choose_succ_succ]
          · have hun : u < 0 := by omega
            have hvn : v < 0 := by omega
            have hlt : (u + 1).natAbs + 1 = u.natAbs := by omega
            simp only [hup, hun, hvp, hvn, ↓reduceIte, zero_add, add_zero]
            rw [← hlt, Nat.choose_succ_succ]
    · rw [if_neg h, if_neg h]

private def edgeChoose (r : ℕ) : List ℕ :=
  (List.range r).map fun j => r.choose (j + 1)

private lemma spiral_succ_eq (r : ℕ) :
    spiral (r + 1) =
      spiral r ++ edgeChoose (r + 1) ++ edgeChoose (r + 1) ++
        edgeChoose (r + 1) ++ edgeChoose (r + 1) := by
  have he1 : edge (r + 1) (wave (r + 1)) = edgeChoose (r + 1) := by
    unfold edge edgeChoose
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [wave_eq_choose]
    have hna : ((j + 1 : ℕ) : ℤ).natAbs = j + 1 := Int.natAbs_natCast _
    have hnb : (((r + 1) - (j + 1) : ℕ) : ℤ).natAbs = (r + 1) - (j + 1) := Int.natAbs_natCast _
    rw [hna, hnb, if_pos (by omega)]
  have he2 : edge (r + 1) (fun u v => wave (r + 1) v (-u)) = edgeChoose (r + 1) := by
    unfold edge edgeChoose
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    dsimp only
    rw [wave_eq_choose]
    have hna : ((j + 1 : ℕ) : ℤ).natAbs = j + 1 := Int.natAbs_natCast _
    have hnb : (((r + 1) - (j + 1) : ℕ) : ℤ).natAbs = (r + 1) - (j + 1) := Int.natAbs_natCast _
    rw [Int.natAbs_neg, hna, hnb, if_pos (by omega)]
    have hsym := Nat.choose_symm (show j + 1 ≤ r + 1 by omega)
    exact hsym
  have he3 : edge (r + 1) (fun u v => wave (r + 1) (-u) (-v)) = edgeChoose (r + 1) := by
    unfold edge edgeChoose
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    dsimp only
    rw [wave_eq_choose]
    have hna : ((j + 1 : ℕ) : ℤ).natAbs = j + 1 := Int.natAbs_natCast _
    have hnb : (((r + 1) - (j + 1) : ℕ) : ℤ).natAbs = (r + 1) - (j + 1) := Int.natAbs_natCast _
    rw [Int.natAbs_neg, Int.natAbs_neg, hna, hnb, if_pos (by omega)]
  have he4 : edge (r + 1) (fun u v => wave (r + 1) (-v) u) = edgeChoose (r + 1) := by
    unfold edge edgeChoose
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    dsimp only
    rw [wave_eq_choose]
    have hna : ((j + 1 : ℕ) : ℤ).natAbs = j + 1 := Int.natAbs_natCast _
    have hnb : (((r + 1) - (j + 1) : ℕ) : ℤ).natAbs = (r + 1) - (j + 1) := Int.natAbs_natCast _
    rw [Int.natAbs_neg, hna, hnb, if_pos (by omega)]
    exact Nat.choose_symm (show j + 1 ≤ r + 1 by omega)
  change spiral r ++ edge (r + 1) (wave (r + 1)) ++
      edge (r + 1) (fun u v => wave (r + 1) v (-u)) ++
      edge (r + 1) (fun u v => wave (r + 1) (-u) (-v)) ++
      edge (r + 1) (fun u v => wave (r + 1) (-v) u) = _
  rw [he1, he2, he3, he4]

private lemma spiral_length (r : ℕ) : (spiral r).length = 1 + 2 * r * (r + 1) := by
  induction r with
  | zero => simp [spiral]
  | succ r ih =>
    rw [spiral_succ_eq, List.length_append, List.length_append, List.length_append,
      List.length_append, ih, show (edgeChoose (r + 1)).length = r + 1 by simp [edgeChoose]]
    ring

private lemma table_closed (m : ℕ) :
    (∀ r j : ℕ, m = 2 * r → 1 ≤ r → j < 2 * r → table (2 * r) j = r.choose (j % r)) ∧
    (∀ r j : ℕ, m = 2 * r + 1 → j < 2 * r + 1 →
      table (2 * r + 1) j = if j < r then r.choose j else (r + 1).choose (j - r)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    constructor
    · intro r j hm hr hj
      subst hm
      have hprev : ∀ i, i < 2 * r - 1 →
          table (2 * r - 1) i = if i < r - 1 then (r - 1).choose i else r.choose (i - (r - 1)) := by
        intro i hi
        have := (ih (2 * r - 1) (by omega)).2 (r - 1) i (by omega) (by omega)
        rwa [show 2 * (r - 1) + 1 = 2 * r - 1 by omega, show r - 1 + 1 = r by omega] at this
      have hstep : table (2 * r) j =
          if j = 0 then 1
          else if j + 1 = 2 * r then (2 * r + 1) / 2
          else
            let k := if j < r then j else j - r
            if k = 0 then 1 else table (2 * r - 1) (k - 1) + table (2 * r - 1) k := by
        have h2r' : 2 * r = (2 * r - 1) + 1 := by omega
        conv_lhs => rw [h2r', table]
        simp only [show 2 * r - 1 + 1 = 2 * r by omega,
          show (2 * r) % 2 = 0 by omega, show ¬(0 = 1) by omega, ↓reduceIte,
          show (2 * r) / 2 = r by omega]
      rw [hstep]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [if_neg hj0]
        by_cases hjl : j + 1 = 2 * r
        · rw [if_pos hjl, show (2 * r + 1) / 2 = r by omega,
            show j % r = r - 1 by
              have : j = r + (r - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
          have hsym := Nat.choose_symm (show r - 1 ≤ r by omega)
          rw [show r - (r - 1) = 1 by omega, Nat.choose_one_right] at hsym
          exact hsym
        · rw [if_neg hjl]
          by_cases hjr : j < r
          · have hk : j ≠ 0 := hj0
            simp only [if_pos hjr, if_neg hk]
            rw [hprev (j - 1) (by omega), hprev j (by omega), if_pos (by omega)]
            by_cases hjr1 : j < r - 1
            · rw [if_pos hjr1, Nat.mod_eq_of_lt hjr]
              have hr_eq : r = (r - 1) + 1 := by omega
              have hj_eq : j = (j - 1) + 1 := by omega
              conv_rhs => rw [hr_eq, hj_eq, Nat.choose_succ_succ]
              rw [Nat.succ_eq_add_one, ← hj_eq]
            · have hjeq : j = r - 1 := by omega
              subst hjeq
              rw [if_neg (by omega), Nat.sub_self, Nat.choose_zero_right,
                Nat.mod_eq_of_lt (by omega)]
              by_cases hr1 : r = 1
              · omega
              · have hr_eq : r = (r - 2) + 1 + 1 := by omega
                conv_rhs => rw [hr_eq, show (r - 2) + 1 + 1 - 1 = (r - 2) + 1 by omega,
                  Nat.choose_succ_succ]
                simp [Nat.choose_self, show r - 2 + 1 = r - 1 by omega,
                  show r - 1 - 1 = r - 2 by omega]
          · simp only [if_neg hjr]
            by_cases hjr0 : j - r = 0
            · rw [if_pos hjr0, show j = r by omega, Nat.mod_self, Nat.choose_zero_right]
            · rw [if_neg hjr0, hprev (j - r - 1) (by omega), hprev (j - r) (by omega),
                if_pos (by omega), if_pos (by omega),
                show j % r = j - r by
                  conv_lhs => rw [show j = r + (j - r) by omega]
                  rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
              have hj_eq : j - r = (j - r - 1) + 1 := by omega
              conv_rhs => rw [show r = (r - 1) + 1 by omega,
                show j - ((r - 1) + 1) = (j - r - 1) + 1 by omega, Nat.choose_succ_succ]
              rw [Nat.succ_eq_add_one, ← hj_eq]
    · intro r j hm hj
      subst hm
      cases r with
      | zero =>
        have hj0 : j = 0 := by omega
        subst hj0; simp [table]
      | succ r =>
        have hprev : ∀ i, i < 2 * (r + 1) → table (2 * (r + 1)) i = (r + 1).choose (i % (r + 1)) := by
          intro i hi
          exact (ih (2 * (r + 1)) (by omega)).1 (r + 1) i rfl (by omega) hi
        have hstep : table (2 * (r + 1) + 1) j =
            if j = 0 then 1
            else if j + 1 = 2 * (r + 1) + 1 then (2 * (r + 1) + 2) / 2
            else if j ≤ r + 1 then table (2 * (r + 1)) j
            else table (2 * (r + 1)) (j - 1) + table (2 * (r + 1)) j := by
          rw [show 2 * (r + 1) + 1 = (2 * (r + 1)) + 1 by rfl, table]
          simp only [show (2 * (r + 1) + 1) % 2 = 1 by omega, ↓reduceIte,
            show (2 * (r + 1) + 1) / 2 = r + 1 by omega]
        rw [hstep]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [if_neg hj0]
          by_cases hjl : j + 1 = 2 * (r + 1) + 1
          · rw [if_pos hjl, if_neg (by omega),
              show (2 * (r + 1) + 2) / 2 = r + 2 by omega,
              show j - (r + 1) = r + 1 by omega]
            have hsym := Nat.choose_symm (show r + 1 ≤ r + 2 by omega)
            rw [show r + 2 - (r + 1) = 1 by omega, Nat.choose_one_right] at hsym
            exact hsym
          · rw [if_neg hjl]
            by_cases hle : j ≤ r + 1
            · rw [if_pos hle, hprev j (by omega)]
              by_cases hlt : j < r + 1
              · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
              · have hjeq : j = r + 1 := by omega
                subst hjeq; simp
            · rw [if_neg hle, if_neg (by omega), hprev (j - 1) (by omega), hprev j (by omega)]
              have hm1 : (j - 1) % (r + 1) = j - (r + 1) - 1 := by
                conv_lhs => rw [show j - 1 = (r + 1) + (j - (r + 1) - 1) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              have hm2 : j % (r + 1) = j - (r + 1) := by
                conv_lhs => rw [show j = (r + 1) + (j - (r + 1)) by omega]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, hm2]
              have hk : j - (r + 1) = (j - (r + 1) - 1) + 1 := by omega
              conv_rhs => rw [show r + 1 + 1 = (r + 1) + 1 by rfl, hk, Nat.choose_succ_succ]
              rw [Nat.succ_eq_add_one, ← hk]

private lemma table_even (r j : ℕ) (hr : 1 ≤ r) (hj : j < 2 * r) :
    table (2 * r) j = r.choose (j % r) :=
  (table_closed (2 * r)).1 r j rfl hr hj

private lemma table_odd (r j : ℕ) (hj : j < 2 * r + 1) :
    table (2 * r + 1) j = if j < r then r.choose j else (r + 1).choose (j - r) :=
  (table_closed (2 * r + 1)).2 r j rfl hj

private lemma range_choose_split (R : ℕ) (hR : 1 ≤ R) :
    (List.range R).map (fun j => R.choose j) =
      1 :: (List.range (R - 1)).map (fun j => R.choose (j + 1)) := by
  have : R = (R - 1) + 1 := by omega
  conv_lhs => rw [this, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp_def, Nat.choose_zero_right, ← this]

private lemma edgeChoose_split (R : ℕ) (hR : 1 ≤ R) :
    edgeChoose R = (List.range (R - 1)).map (fun j => R.choose (j + 1)) ++ [1] := by
  unfold edgeChoose
  conv_lhs => rw [show R = (R - 1) + 1 by omega, List.range_succ, List.map_append]
  simp [show (R - 1) + 1 = R by omega]

private lemma row_even_eq (R : ℕ) (hR : 1 ≤ R) :
    (List.range (2 * R)).map (table (2 * R)) =
      (1 :: (List.range (R - 1)).map (fun j => R.choose (j + 1))) ++
      (1 :: (List.range (R - 1)).map (fun j => R.choose (j + 1))) := by
  have h1 : (List.range (2 * R)).map (table (2 * R)) =
      (List.range (2 * R)).map (fun j => R.choose (j % R)) :=
    List.map_congr_left fun j hj => table_even R j hR (List.mem_range.mp hj)
  rw [h1, show 2 * R = R + R by omega, List.range_add, List.map_append, List.map_map]
  have ha : (List.range R).map (fun j => R.choose (j % R)) = (List.range R).map (fun j => R.choose j) :=
    List.map_congr_left fun j hj => by rw [Nat.mod_eq_of_lt (List.mem_range.mp hj)]
  have hb : (List.range R).map ((fun j => R.choose (j % R)) ∘ (R + ·)) =
      (List.range R).map (fun j => R.choose j) :=
    List.map_congr_left fun j hj => by
      simp [Nat.add_mod_left, Nat.mod_eq_of_lt (List.mem_range.mp hj)]
  rw [ha, hb, range_choose_split R hR]

private lemma row_odd_eq (R : ℕ) (hR : 1 ≤ R) :
    (List.range (2 * R + 1)).map (table (2 * R + 1)) =
      (1 :: (List.range (R - 1)).map (fun j => R.choose (j + 1))) ++
      (1 :: (List.range R).map (fun j => (R + 1).choose (j + 1))) := by
  have h1 : (List.range (2 * R + 1)).map (table (2 * R + 1)) =
      (List.range (2 * R + 1)).map (fun j => if j < R then R.choose j else (R + 1).choose (j - R)) :=
    List.map_congr_left fun j hj => table_odd R j (List.mem_range.mp hj)
  rw [h1, show 2 * R + 1 = R + (R + 1) by omega, List.range_add, List.map_append, List.map_map]
  have ha : (List.range R).map (fun j => if j < R then R.choose j else (R + 1).choose (j - R)) =
      (List.range R).map (fun j => R.choose j) :=
    List.map_congr_left fun j hj => if_pos (List.mem_range.mp hj)
  have hb : (List.range (R + 1)).map
      ((fun j => if j < R then R.choose j else (R + 1).choose (j - R)) ∘ (R + ·)) =
      (List.range (R + 1)).map (fun j => (R + 1).choose j) :=
    List.map_congr_left fun j _ => by simp
  rw [ha, hb, range_choose_split R hR, range_choose_split (R + 1) (by omega)]
  simp

private lemma rows_odd_eq (r : ℕ) :
    rows (2 * r + 1) = spiral r ++ (List.range r).map (fun j => (r + 1).choose (j + 1)) := by
  induction r with
  | zero => simp [rows, spiral, table]
  | succ r ih =>
    set R : ℕ := r + 1 with hRdef
    have hR : 1 ≤ R := by omega
    have hrw : rows (2 * R + 1) =
        rows (2 * r + 1) ++ (List.range (2 * R)).map (table (2 * R)) ++
          (List.range (2 * R + 1)).map (table (2 * R + 1)) := by
      rw [show 2 * R + 1 = (2 * R) + 1 by rfl, rows,
        show 2 * R = (2 * r + 1) + 1 by omega, rows]
    rw [hrw, ih, row_even_eq R hR, row_odd_eq R hR, spiral_succ_eq,
      edgeChoose_split R hR]
    simp only [hRdef, Nat.add_sub_cancel, List.append_assoc, List.cons_append, List.nil_append]

private lemma spiral_isPrefix_rows (r : ℕ) : (spiral r).IsPrefix (rows (2 * r + 1)) := by
  rw [rows_odd_eq]
  exact ⟨_, rfl⟩

private lemma rows_isPrefix_of_le {m n : ℕ} (h : m ≤ n) : (rows m).IsPrefix (rows n) := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih =>
    rcases ih with ⟨t, ht⟩
    exact ⟨t ++ _, by rw [rows, ← ht, List.append_assoc]⟩

/-! ### Part 2: Exact ring formula for the counterclockwise square spiral `spiralPos` -/

/-- Position `k ∈ [0, 8 * r)` on ring `r ≥ 1` (`max(|x|, |y|) = r`). -/
private def ringPos (r k : ℕ) : ℤ × ℤ :=
  if k < 2 * r then (r, -(r - 1 : ℤ) + k)
  else if k < 4 * r then ((r - 1 : ℤ) - (k - 2 * r : ℕ), r)
  else if k < 6 * r then (-r, (r - 1 : ℤ) - (k - 4 * r : ℕ))
  else (-(r - 1 : ℤ) + (k - 6 * r : ℕ), -r)

private lemma spiralStep_se (x y : ℤ) (h1 : y < 0) (h2 : y ≤ x) (h3 : x ≤ -y) :
    spiralStep (x, y) = (x + 1, y) := by
  unfold spiralStep; dsimp only
  rw [if_neg (by omega), if_pos ⟨h1, h2, h3⟩]

private lemma spiralStep_e (x y : ℤ) (h1 : 0 < x) (h2 : -x < y) (h3 : y < x) :
    spiralStep (x, y) = (x, y + 1) := by
  unfold spiralStep; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2, h3⟩]

private lemma spiralStep_n (x y : ℤ) (h1 : 0 < y) (h2 : -y < x) (h3 : x ≤ y) :
    spiralStep (x, y) = (x - 1, y) := by
  unfold spiralStep; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2, h3⟩]

private lemma spiralStep_w (x y : ℤ) (h1 : x < 0) (h2 : x < y) (h3 : y ≤ -x) :
    spiralStep (x, y) = (x, y - 1) := by
  unfold spiralStep; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma spiralStep_ringPos (r k : ℕ) (hr : 1 ≤ r) (hk : k < 8 * r) :
    spiralStep (ringPos r k) =
      if k + 1 < 8 * r then ringPos r (k + 1) else ringPos (r + 1) 0 := by
  by_cases h1 : k + 1 < 2 * r
  · rw [if_pos (by omega)]
    unfold ringPos
    rw [if_pos (by omega), if_pos h1, spiralStep_e _ _ (by omega) (by omega) (by omega)]
    exact Prod.ext rfl (by omega)
  · by_cases h1e : k < 2 * r
    · rw [if_pos (by omega)]
      unfold ringPos
      rw [if_pos h1e, if_neg h1, if_pos (by omega), spiralStep_n _ _ (by omega) (by omega) (by omega)]
      exact Prod.ext (by omega) (by omega)
    · by_cases h2 : k + 1 < 4 * r
      · rw [if_pos (by omega)]
        unfold ringPos
        rw [if_neg h1e, if_pos (by omega), if_neg h1, if_pos h2,
          spiralStep_n _ _ (by omega) (by omega) (by omega)]
        exact Prod.ext (by omega) rfl
      · by_cases h2e : k < 4 * r
        · rw [if_pos (by omega)]
          unfold ringPos
          rw [if_neg h1e, if_pos h2e, if_neg h1, if_neg h2, if_pos (by omega),
            spiralStep_w _ _ (by omega) (by omega) (by omega)]
          exact Prod.ext (by omega) (by omega)
        · by_cases h3 : k + 1 < 6 * r
          · rw [if_pos (by omega)]
            unfold ringPos
            rw [if_neg h1e, if_neg h2e, if_pos (by omega), if_neg h1, if_neg h2, if_pos h3,
              spiralStep_w _ _ (by omega) (by omega) (by omega)]
            exact Prod.ext rfl (by omega)
          · by_cases h3e : k < 6 * r
            · rw [if_pos (by omega)]
              unfold ringPos
              rw [if_neg h1e, if_neg h2e, if_pos h3e, if_neg h1, if_neg h2, if_neg h3,
                spiralStep_se _ _ (by omega) (by omega) (by omega)]
              exact Prod.ext (by omega) (by omega)
            · by_cases h4 : k + 1 < 8 * r
              · rw [if_pos h4]
                unfold ringPos
                rw [if_neg h1e, if_neg h2e, if_neg h3e, if_neg h1, if_neg h2, if_neg h3,
                  spiralStep_se _ _ (by omega) (by omega) (by omega)]
                exact Prod.ext (by omega) rfl
              · rw [if_neg h4]
                unfold ringPos
                rw [if_neg h1e, if_neg h2e, if_neg h3e, if_pos (by omega),
                  spiralStep_se _ _ (by omega) (by omega) (by omega)]
                exact Prod.ext (by omega) (by omega)

private lemma spiralPos_ring (r k : ℕ) (hr : 1 ≤ r) (hk : k < 8 * r) :
    spiralPos ((2 * r - 1) ^ 2 + k) = ringPos r k := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    induction k with
    | zero =>
      cases r with
      | zero => simp [spiralPos, spiralStep, ringPos]
      | succ r' =>
        have hprev := ih (8 * (r' + 1) - 1) (by omega) (by omega)
        have hidx : (2 * (r' + 2) - 1) ^ 2 = (2 * (r' + 1) - 1) ^ 2 + (8 * (r' + 1) - 1) + 1 := by
          zify [show 1 ≤ 2 * (r' + 2) by omega, show 1 ≤ 2 * (r' + 1) by omega,
            show 1 ≤ 8 * (r' + 1) by omega]; ring
        rw [Nat.add_zero, hidx, spiralPos, hprev,
          spiralStep_ringPos (r' + 1) (8 * (r' + 1) - 1) (by omega) (by omega),
          if_neg (by omega)]
    | succ k ihk =>
      have hprev := ihk (by omega)
      rw [show (2 * (r + 1) - 1) ^ 2 + (k + 1) = ((2 * (r + 1) - 1) ^ 2 + k) + 1 by omega,
        spiralPos, hprev, spiralStep_ringPos (r + 1) k (by omega) (by omega), if_pos hk]

private lemma ringPos_max_abs (r k : ℕ) (hr : 1 ≤ r) (hk : k < 8 * r) :
    max (ringPos r k).1.natAbs (ringPos r k).2.natAbs = r := by
  unfold ringPos; split_ifs <;> dsimp <;> omega

private lemma ringPos_parity (r k : ℕ) (_hr : 1 ≤ r) (_hk : k < 8 * r) :
    ((ringPos r k).1 + (ringPos r k).2) % 2 = ((k + 1) % 2 : ℕ) := by
  unfold ringPos; split_ifs <;> dsimp <;> omega

private lemma ring_span (r : ℕ) (hr : 1 ≤ r) :
    (2 * r + 1) ^ 2 - (2 * r - 1) ^ 2 = 8 * r := by
  have hle : (2 * r - 1) ^ 2 ≤ (2 * r + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : 1 ≤ 2 * r := by omega
  zify [hle, h1]
  ring

private lemma ring_decomp (n : ℕ) (hn : n ≠ 0) :
    ∃ r k, 1 ≤ r ∧ k < 8 * r ∧ n = (2 * r - 1) ^ 2 + k := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ n < (2 * r + 1) ^ 2 := ⟨n, by omega, by nlinarith⟩
  let r := Nat.find hex
  have hr : 1 ≤ r ∧ n < (2 * r + 1) ^ 2 := Nat.find_spec hex
  have hlo : (2 * r - 1) ^ 2 ≤ n := by
    cases hr1 : r with
    | zero => have := hr.1; omega
    | succ r' =>
      cases r' with
      | zero => omega
      | succ r'' =>
        have hnot := Nat.find_min hex (show r'' + 1 < r by omega)
        by_contra hc
        apply hnot
        refine ⟨by omega, ?_⟩
        have hlt : n < (2 * (r'' + 1 + 1) - 1) ^ 2 := by omega
        rwa [show 2 * (r'' + 1 + 1) - 1 = 2 * (r'' + 1) + 1 by omega] at hlt
  have hsp : (2 * r + 1) ^ 2 - (2 * r - 1) ^ 2 = 8 * r := ring_span r hr.1
  have hlt_n : n < (2 * r + 1) ^ 2 := hr.2
  exact ⟨r, n - (2 * r - 1) ^ 2, hr.1, by omega, by omega⟩

private lemma spiralPos_radius_mono {i j : ℕ} (h : max (spiralPos i).1.natAbs (spiralPos i).2.natAbs <
    max (spiralPos j).1.natAbs (spiralPos j).2.natAbs) : i < j := by
  by_contra hge
  push Not at hge
  by_cases hj : j = 0
  · subst hj; simp [spiralPos] at h
  · rcases ring_decomp j hj with ⟨rj, kj, hrj, hkj, rfl⟩
    have hi0 : i ≠ 0 := by
      intro hi; subst hi
      have h1 : 1 ≤ (2 * rj - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    rcases ring_decomp i hi0 with ⟨ri, ki, hri, hki, rfl⟩
    have hri_val : max (spiralPos ((2 * ri - 1) ^ 2 + ki)).1.natAbs
        (spiralPos ((2 * ri - 1) ^ 2 + ki)).2.natAbs = ri := by
      rw [spiralPos_ring ri ki hri hki, ringPos_max_abs ri ki hri hki]
    have hrj_val : max (spiralPos ((2 * rj - 1) ^ 2 + kj)).1.natAbs
        (spiralPos ((2 * rj - 1) ^ 2 + kj)).2.natAbs = rj := by
      rw [spiralPos_ring rj kj hrj hkj, ringPos_max_abs rj kj hrj hkj]
    rw [hri_val, hrj_val] at h
    have : (2 * ri - 1) ^ 2 + ki < (2 * rj - 1) ^ 2 := by
      calc (2 * ri - 1) ^ 2 + ki < (2 * ri - 1) ^ 2 + 8 * ri := by omega
        _ = (2 * ri + 1) ^ 2 := by
          zify [show 1 ≤ 2 * ri by omega]; ring
        _ ≤ (2 * rj - 1) ^ 2 := by
          apply Nat.pow_le_pow_left; omega
    omega

private lemma ringPos_injective (r : ℕ) (hr : 1 ≤ r) {k1 k2 : ℕ} (_h1 : k1 < 8 * r) (_h2 : k2 < 8 * r)
    (heq : ringPos r k1 = ringPos r k2) : k1 = k2 := by
  unfold ringPos at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> omega

private lemma spiralPos_injective : Function.Injective spiralPos := by
  have hrad : ∀ n : ℕ, n ≠ 0 →
      ∃ r k, 1 ≤ r ∧ k < 8 * r ∧ n = (2 * r - 1) ^ 2 + k ∧
        max (spiralPos n).1.natAbs (spiralPos n).2.natAbs = r := by
    intro n hn
    rcases ring_decomp n hn with ⟨r, k, hr, hk, heq⟩
    refine ⟨r, k, hr, hk, heq, ?_⟩
    rw [heq, spiralPos_ring r k hr hk, ringPos_max_abs r k hr hk]
  intro i j hij
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · exact hj.symm
    · rcases hrad j hj with ⟨r, _, hr, _, _, hrval⟩
      rw [← hij] at hrval; simp [spiralPos] at hrval; omega
  · by_cases hj : j = 0
    · subst hj
      rcases hrad i hi with ⟨r, _, hr, _, _, hrval⟩
      rw [hij] at hrval; simp [spiralPos] at hrval; omega
    · rcases hrad i hi with ⟨ri, ki, hri, hki, rfl, hrv⟩
      rcases hrad j hj with ⟨rj, kj, hrj, hkj, rfl, hjv⟩
      have hreq : ri = rj := by rw [← hrv, hij, hjv]
      subst hreq
      rw [spiralPos_ring ri ki hri hki, spiralPos_ring ri kj hri hkj] at hij
      rw [ringPos_injective ri hri hki hkj hij]

private lemma spiralPos_surj_even (x y : ℤ) (hpar : (x + y) % 2 = 0) :
    ∃ n : ℕ, spiralPos n = (x, y) ∧ n % 2 = 0 := by
  let r : ℕ := max x.natAbs y.natAbs
  by_cases hr0 : r = 0
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    exact ⟨0, by simp [spiralPos, hx, hy], by omega⟩
  · have hr : 1 ≤ r := by omega
    have hex : ∃ k : ℕ, k < 8 * r ∧ ringPos r k = (x, y) := by
      by_cases hxr : x = r ∧ -(r - 1 : ℤ) ≤ y
      · refine ⟨(y + (r - 1 : ℤ)).toNat, by omega, ?_⟩
        unfold ringPos; rw [if_pos (by omega)]; simp only [Prod.mk.injEq]; omega
      · by_cases hyr : y = r ∧ x < r
        · refine ⟨2 * r + ((r - 1 : ℤ) - x).toNat, by omega, ?_⟩
          unfold ringPos; rw [if_neg (by omega), if_pos (by omega)]; simp only [Prod.mk.injEq]; omega
        · by_cases hxl : x = -r ∧ y < r
          · refine ⟨4 * r + ((r - 1 : ℤ) - y).toNat, by omega, ?_⟩
            unfold ringPos; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            simp only [Prod.mk.injEq]; omega
          · refine ⟨6 * r + (x + (r - 1 : ℤ)).toNat, by omega, ?_⟩
            unfold ringPos; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            simp only [Prod.mk.injEq]; omega
    rcases hex with ⟨k, hk, hpos⟩
    have hp := ringPos_parity r k hr hk
    rw [hpos] at hp
    have hkod : k % 2 = 1 := by omega
    have hodd_sq : ((2 * r - 1) ^ 2) % 2 = 1 := by
      have : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
      rw [this]; ring_nf; omega
    exact ⟨(2 * r - 1) ^ 2 + k, by rw [spiralPos_ring r k hr hk, hpos], by omega⟩

/-! ### Part 3: Linking `a334745 (2 * m)` to `wave` and `spiral` -/

private lemma step_parity (u v du dv : ℤ) (hd1 : du.natAbs + dv.natAbs = 1) :
    (u + du).natAbs + (v + dv).natAbs = u.natAbs + v.natAbs - 1 ∨
    (u + du).natAbs + (v + dv).natAbs = u.natAbs + v.natAbs + 1 := by
  have hc : (du = 1 ∧ dv = 0) ∨ (du = -1 ∧ dv = 0) ∨ (du = 0 ∧ dv = 1) ∨ (du = 0 ∧ dv = -1) := by
    omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma a334745_even_eq_wave (m : ℕ) :
    let p := spiralPos (2 * m)
    let u := (p.1 + p.2) / 2
    let v := (p.1 - p.2) / 2
    a334745 (2 * m) = wave (u.natAbs + v.natAbs) u v := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [a334745, spiralPos, wave]
    | succ m' =>
      set n : ℕ := 2 * (m' + 1) with hndef
      set p := spiralPos n with hpdef
      have hp_par : (p.1 + p.2) % 2 = 0 := by
        rcases ring_decomp n (by omega) with ⟨r, k, hr, hk, heq⟩
        have hpos : p = ringPos r k := by rw [hpdef, heq, spiralPos_ring r k hr hk]
        rw [hpos, ringPos_parity r k hr hk]
        have : (2 * r - 1) ^ 2 % 2 = 1 := by
          rw [show 2 * r - 1 = 2 * (r - 1) + 1 by omega]; ring_nf; omega
        omega
      set u : ℤ := (p.1 + p.2) / 2 with hudef
      set v : ℤ := (p.1 - p.2) / 2 with hvdef
      have hp_eq : p = (u + v, u - v) := by apply Prod.ext <;> omega
      have hrad_eq : max p.1.natAbs p.2.natAbs = u.natAbs + v.natAbs := by omega
      set r : ℕ := u.natAbs + v.natAbs with hrdef
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        have hp0 : p = (0, 0) := by
          rw [hr0] at hrad_eq; apply Prod.ext <;> omega
        have : n = 0 := spiralPos_injective (by simpa [spiralPos] using hp0)
        omega
      rw [show a334745 n = ∑ j : Fin n, if diagAdj (spiralPos j.val) p then a334745 j.val else 0 by
        rw [hpdef, hndef]
        exact a334745.eq_3 (2 * m')]
      have hcoord : ∀ du dv : ℤ,
          let q : ℤ × ℤ := ((u + du) + (v + dv), (u + du) - (v + dv))
          (q.1 + q.2) % 2 = 0 ∧
          (q.1 + q.2) / 2 = u + du ∧ (q.1 - q.2) / 2 = v + dv ∧
          max q.1.natAbs q.2.natAbs = (u + du).natAbs + (v + dv).natAbs := by
        intro du dv; refine ⟨by omega, by omega, by omega, by omega⟩
      have hsum_step : ∀ (du dv : ℤ), du.natAbs + dv.natAbs = 1 →
          (∑ j : Fin n,
            if spiralPos j.val = ((u + du) + (v + dv), (u + du) - (v + dv)) then a334745 j.val else 0) =
            wave (r - 1) (u + du) (v + dv) := by
        intro du dv hd1
        set q : ℤ × ℤ := ((u + du) + (v + dv), (u + du) - (v + dv))
        have hcq := hcoord du dv
        dsimp only at hcq
        rcases spiralPos_surj_even q.1 q.2 hcq.1 with ⟨idx, hidx, hidx_ev⟩
        have hidx_rad : max (spiralPos idx).1.natAbs (spiralPos idx).2.natAbs =
            (u + du).natAbs + (v + dv).natAbs := by rw [hidx]; exact hcq.2.2.2
        by_cases hlt_r : (u + du).natAbs + (v + dv).natAbs = r - 1
        · have hidx_lt : idx < n := by
            apply spiralPos_radius_mono
            rw [hidx_rad, hrad_eq]; omega
          have heq_single : (∑ j : Fin n,
              if spiralPos j.val = q then a334745 j.val else 0) = a334745 idx := by
            rw [Finset.sum_eq_single ⟨idx, hidx_lt⟩]
            · rw [if_pos hidx]
            · intro j _ hjne
              rw [if_neg]
              intro heq
              exact hjne (Fin.ext (spiralPos_injective (heq.trans hidx.symm)))
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [heq_single]
          have hm' : idx = 2 * (idx / 2) := by omega
          have hih := ih (idx / 2) (by omega)
          rw [← hm', hidx] at hih
          dsimp only at hih
          rw [hcq.2.1, hcq.2.2.1, hlt_r] at hih
          exact hih
        · have hgt_r : r < (u + du).natAbs + (v + dv).natAbs := by
            rcases step_parity u v du dv hd1 with hp | hp <;> omega
          have hsum0 : (∑ j : Fin n, if spiralPos j.val = q then a334745 j.val else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [if_neg]
            intro heq
            have hidx_gt : n < idx := by
              apply spiralPos_radius_mono
              rw [hrad_eq, hidx_rad]; exact hgt_r
            have hj_lt : j.val < n := j.isLt
            have := spiralPos_injective (heq.trans hidx.symm)
            omega
          rw [hsum0]
          symm
          cases hrm : r - 1 with
          | zero => simp only [wave]; rw [if_neg (by omega)]
          | succ s => unfold wave; rw [if_neg (by omega)]
      have hpart : ∀ j : Fin n,
          (if diagAdj (spiralPos j.val) p then a334745 j.val else 0) =
            (if spiralPos j.val = ((u - 1) + v, (u - 1) - v) then a334745 j.val else 0) +
            (if spiralPos j.val = ((u + 1) + v, (u + 1) - v) then a334745 j.val else 0) +
            (if spiralPos j.val = (u + (v - 1), u - (v - 1)) then a334745 j.val else 0) +
            (if spiralPos j.val = (u + (v + 1), u - (v + 1)) then a334745 j.val else 0) := by
        intro j
        set q := spiralPos j.val
        by_cases hd : diagAdj q p
        · unfold diagAdj at hd
          have hcases :
              q = ((u - 1) + v, (u - 1) - v) ∨
              q = ((u + 1) + v, (u + 1) - v) ∨
              q = (u + (v - 1), u - (v - 1)) ∨
              q = (u + (v + 1), u - (v + 1)) := by
            rcases q with ⟨qx, qy⟩
            rw [hp_eq] at hd
            simp only [Prod.mk.injEq]
            dsimp at hd
            omega
          rw [if_pos (by unfold diagAdj; exact hd)]
          have hpair : ∀ a b c d : ℤ, a + b = c + d ∧ a - b = c - d ↔ a = c ∧ b = d :=
            fun a b c d => by omega
          rcases hcases with h | h | h | h <;> rw [h] <;>
            simp only [Prod.mk.injEq, hpair, and_true, ↓reduceIte,
              show ¬(u - 1 = u + 1) by omega, show ¬(u + 1 = u - 1) by omega,
              show ¬(v - 1 = v + 1) by omega, show ¬(v + 1 = v - 1) by omega,
              show ¬(u - 1 = u) by omega, show ¬(u + 1 = u) by omega,
              show ¬(u = u - 1) by omega, show ¬(u = u + 1) by omega,
              show ¬(v - 1 = v) by omega, show ¬(v + 1 = v) by omega,
              show ¬(v = v - 1) by omega, show ¬(v = v + 1) by omega,
              and_false, add_zero, zero_add]
        · rw [if_neg hd]
          have h1 : q ≠ ((u - 1) + v, (u - 1) - v) := fun h => hd (by unfold diagAdj; rw [h, hp_eq]; omega)
          have h2 : q ≠ ((u + 1) + v, (u + 1) - v) := fun h => hd (by unfold diagAdj; rw [h, hp_eq]; omega)
          have h3 : q ≠ (u + (v - 1), u - (v - 1)) := fun h => hd (by unfold diagAdj; rw [h, hp_eq]; omega)
          have h4 : q ≠ (u + (v + 1), u - (v + 1)) := fun h => hd (by unfold diagAdj; rw [h, hp_eq]; omega)
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      have hsum_split : (∑ j : Fin n, if diagAdj (spiralPos j.val) p then a334745 j.val else 0) =
          (∑ j : Fin n, if spiralPos j.val = ((u - 1) + v, (u - 1) - v) then a334745 j.val else 0) +
          (∑ j : Fin n, if spiralPos j.val = ((u + 1) + v, (u + 1) - v) then a334745 j.val else 0) +
          (∑ j : Fin n, if spiralPos j.val = (u + (v - 1), u - (v - 1)) then a334745 j.val else 0) +
          (∑ j : Fin n, if spiralPos j.val = (u + (v + 1), u - (v + 1)) then a334745 j.val else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => hpart j
      rw [hsum_split]
      have s1 := hsum_step (-1) 0 (by omega)
      have s2 := hsum_step 1 0 (by omega)
      have s3 := hsum_step 0 (-1) (by omega)
      have s4 := hsum_step 0 1 (by omega)
      simp only [show u + (-1) = u - 1 by omega, show v + 0 = v by omega,
        show u + 0 = u by omega, show v + (-1) = v - 1 by omega] at s1 s2 s3 s4
      rw [s1, s2, s3, s4]
      have hr_succ : r = (r - 1) + 1 := by omega
      dsimp only
      conv_rhs => rw [← hudef, ← hvdef, ← hrdef, hr_succ, wave, if_pos (by omega)]

private lemma even_spiral_eq (r : ℕ) :
    (List.range (1 + 2 * r * (r + 1))).map (fun n => a334745 (2 * n)) = spiral r := by
  induction r with
  | zero => simp [a334745, spiral]
  | succ r ih =>
    have hsplit : 1 + 2 * (r + 1) * (r + 2) = (1 + 2 * r * (r + 1)) + 4 * (r + 1) := by ring
    set base : ℕ := 1 + 2 * r * (r + 1)
    set R : ℕ := r + 1
    rw [hsplit, List.range_add, List.map_append, List.map_map, ih, spiral_succ_eq]
    have htail : (List.range (4 * R)).map ((fun n => a334745 (2 * n)) ∘ (base + ·)) =
        edgeChoose R ++ edgeChoose R ++ edgeChoose R ++ edgeChoose R := by
      have hterm : ∀ s : ℕ, s < 4 * R →
          a334745 (2 * (base + s)) = R.choose ((s % R) + 1) := by
        intro s hs
        have hidx : 2 * (base + s) = (2 * R - 1) ^ 2 + (2 * s + 1) := by
          simp only [base, R]
          zify [show 1 ≤ 2 * (r + 1) by omega]; ring
        have hpos : spiralPos (2 * (base + s)) = ringPos R (2 * s + 1) := by
          rw [hidx, spiralPos_ring R (2 * s + 1) (by omega) (by omega)]
        have hw := a334745_even_eq_wave (base + s)
        dsimp only at hw
        rw [hpos] at hw
        rw [hw, wave_eq_choose]
        have hside : s < R ∨ (R ≤ s ∧ s < 2 * R) ∨ (2 * R ≤ s ∧ s < 3 * R) ∨ 3 * R ≤ s := by omega
        rcases hside with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
        · have hrp : ringPos R (2 * s + 1) = ((R : ℤ), -(R - 1 : ℤ) + (2 * s + 1 : ℕ)) := by
            unfold ringPos; rw [if_pos (by omega)]
          rw [hrp]; dsimp only
          have hu : (((R : ℤ) + (-(R - 1 : ℤ) + (2 * s + 1 : ℕ))) / 2).natAbs = s + 1 := by omega
          have hv : (((R : ℤ) - (-(R - 1 : ℤ) + (2 * s + 1 : ℕ))) / 2).natAbs = R - (s + 1) := by omega
          rw [hu, hv, show s + 1 + (R - (s + 1)) = R by omega, if_pos rfl, Nat.mod_eq_of_lt h]
        · have hrp : ringPos R (2 * s + 1) =
              ((R - 1 : ℤ) - (2 * s + 1 - 2 * R : ℕ), (R : ℤ)) := by
            unfold ringPos; rw [if_neg (by omega), if_pos (by omega)]
          rw [hrp]; dsimp only
          have hu : (((R - 1 : ℤ) - (2 * s + 1 - 2 * R : ℕ) + R) / 2).natAbs = R - ((s - R) + 1) := by omega
          have hv : (((R - 1 : ℤ) - (2 * s + 1 - 2 * R : ℕ) - R) / 2).natAbs = (s - R) + 1 := by omega
          have hmod : s % R = s - R := by
            conv_lhs => rw [show s = R + (s - R) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hu, hv, show R - ((s - R) + 1) + ((s - R) + 1) = R by omega, if_pos rfl, hmod]
          exact Nat.choose_symm (n := R) (k := (s - R) + 1) (by omega)
        · have hrp : ringPos R (2 * s + 1) =
              (-(R : ℤ), (R - 1 : ℤ) - (2 * s + 1 - 4 * R : ℕ)) := by
            unfold ringPos; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [hrp]; dsimp only
          have hu : (((-R : ℤ) + ((R - 1 : ℤ) - (2 * s + 1 - 4 * R : ℕ))) / 2).natAbs = (s - 2 * R) + 1 := by omega
          have hv : (((-R : ℤ) - ((R - 1 : ℤ) - (2 * s + 1 - 4 * R : ℕ))) / 2).natAbs = R - ((s - 2 * R) + 1) := by omega
          have hmod : s % R = s - 2 * R := by
            conv_lhs => rw [show s = (s - 2 * R) + R * 2 by omega]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hu, hv, show (s - 2 * R) + 1 + (R - ((s - 2 * R) + 1)) = R by omega, if_pos rfl, hmod]
        · have hrp : ringPos R (2 * s + 1) =
              (-(R - 1 : ℤ) + (2 * s + 1 - 6 * R : ℕ), -(R : ℤ)) := by
            unfold ringPos; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hrp]; dsimp only
          have hu : (((-(R - 1 : ℤ) + (2 * s + 1 - 6 * R : ℕ)) + (-R : ℤ)) / 2).natAbs = R - ((s - 3 * R) + 1) := by omega
          have hv : (((-(R - 1 : ℤ) + (2 * s + 1 - 6 * R : ℕ)) - (-R : ℤ)) / 2).natAbs = (s - 3 * R) + 1 := by omega
          have hmod : s % R = s - 3 * R := by
            conv_lhs => rw [show s = (s - 3 * R) + R * 3 by omega]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hu, hv, show R - ((s - 3 * R) + 1) + ((s - 3 * R) + 1) = R by omega, if_pos rfl, hmod]
          exact Nat.choose_symm (n := R) (k := (s - 3 * R) + 1) (by omega)
      have hmap : (List.range (4 * R)).map ((fun n => a334745 (2 * n)) ∘ (base + ·)) =
          (List.range (4 * R)).map (fun s => R.choose ((s % R) + 1)) :=
        List.map_congr_left fun s hs => hterm s (List.mem_range.mp hs)
      rw [hmap, show 4 * R = R + R + R + R by omega,
        List.range_add, List.range_add, List.range_add,
        List.map_append, List.map_append, List.map_append,
        List.map_map, List.map_map, List.map_map]
      unfold edgeChoose
      congr 1
      · congr 1
        · congr 1
          · exact List.map_congr_left fun j hj => by rw [Nat.mod_eq_of_lt (List.mem_range.mp hj)]
          · exact List.map_congr_left fun j hj => by
              simp [Nat.add_mod_left, Nat.mod_eq_of_lt (List.mem_range.mp hj)]
        · exact List.map_congr_left fun j hj => by
            simp [show R + R + j = 2 * R + j by ring, Nat.mod_eq_of_lt (List.mem_range.mp hj)]
      · exact List.map_congr_left fun j hj => by
          simp [show R + R + R + j = 3 * R + j by ring, Nat.mod_eq_of_lt (List.mem_range.mp hj)]
    rw [htail]
    simp only [R, List.append_assoc]

private lemma a334745_eq_rows_get (n m : ℕ) (h : n < (rows m).length) :
    a334745 (2 * n) = (rows m)[n] := by
  have hsp_len : n < (spiral n).length := by rw [spiral_length]; nlinarith
  have hsp_pref : (spiral n).IsPrefix (rows (2 * n + 1)) := spiral_isPrefix_rows n
  have hget_sp : (spiral n)[n] = a334745 (2 * n) := by
    have hmap := even_spiral_eq n
    have hlen : n < (List.range (1 + 2 * n * (n + 1))).length := by
      simp; nlinarith
    have hlen' : n < ((List.range (1 + 2 * n * (n + 1))).map (fun k => a334745 (2 * k))).length := by
      rw [List.length_map]; exact hlen
    have hopt := congrArg (fun l : List ℕ => l[n]?) hmap
    rw [List.getElem?_eq_getElem hlen', List.getElem?_eq_getElem hsp_len,
      Option.some.injEq, List.getElem_map, List.getElem_range] at hopt
    exact hopt.symm
  have hget_of_pref : ∀ {l1 l2 : List ℕ}, l1.IsPrefix l2 → (h1 : n < l1.length) →
      (h2 : n < l2.length) → l1[n] = l2[n] := by
    intro l1 l2 ⟨t, ht⟩ h1 h2
    subst ht
    exact (List.getElem_append_left h1).symm
  rcases le_total m (2 * n + 1) with hle | hge
  · have h1 := hget_of_pref (rows_isPrefix_of_le hle) h (by
      have := hsp_pref.length_le; omega)
    have h2 := hget_of_pref hsp_pref hsp_len (by
      have := hsp_pref.length_le; omega)
    rw [h1, ← h2, hget_sp]
  · have h2 := hget_of_pref hsp_pref hsp_len (by
      have := hsp_pref.length_le; omega)
    have h3 := hget_of_pref (rows_isPrefix_of_le hge) (by
      have := hsp_pref.length_le; omega) h
    rw [← h3, ← h2, hget_sp]

end OMA.P_oeis_a334745_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a334745_c2.main :=
  ⟨OMA.P_oeis_a334745_c2.spiral_isPrefix_rows,
   OMA.P_oeis_a334745_c2.even_spiral_eq,
   OMA.P_oeis_a334745_c2.a334745_eq_rows_get,
   OMA.P_oeis_a334745_c2.wave_eq_choose,
   OMA.P_oeis_a334745_c2.table_even,
   OMA.P_oeis_a334745_c2.table_odd,
   OMA.P_oeis_a334745_c2.rows_odd_eq⟩
