import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (149 rows, 52 orbits). -/
-- Credit: @para1lel (shared-orbit certificate for a sibling step, PR #390873)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c25ab67410327219021602339776e81bc91c4f7/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392884
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H1.lean

namespace A249609OrbitProof

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def state (d n : ℕ) : ℕ × ℕ := (n % d, wt (n / d) % 2)
private def run (d a w : ℕ) : ℕ × ℕ := state d (a * 2 ^ w)

private theorem appendState {d n r p w c : ℕ} (hd : 0 < d) (hc : c < 2 ^ w)
    (hs : state d n = (r, p)) :
    state d (n * 2 ^ w + c) = ((r * 2 ^ w + c) % d, (p + wt ((r * 2 ^ w + c) / d)) % 2) := by
  have hr : n % d = r := congrArg Prod.fst hs
  have hp : wt (n / d) % 2 = p := congrArg Prod.snd hs
  subst r p
  have he : n * 2 ^ w + c = (n % d * 2 ^ w + c) + (n / d * 2 ^ w) * d := by
    calc
      _ = (n % d + d * (n / d)) * 2 ^ w + c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hv : (n % d * 2 ^ w + c) / d < 2 ^ w := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul] at h
    nlinarith only [h, hc]
  unfold state
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd, Nat.add_comm _ (n / d * 2 ^ w)]
  have h := count_ones_append (n / d) w _ hv
  change wt _ = wt _ + wt _ at h
  rw [h, Nat.mod_add_mod]

private theorem chain {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : run d a w = (b, p)) (k : run d b u = (c, q)) :
    run d a (w + u) = (c, (p + q) % 2) := by
  have hr : (b * 2 ^ u) % d = c := congrArg Prod.fst k
  have hp : wt ((b * 2 ^ u) / d) % 2 = q := congrArg Prod.snd k
  have hh := appendState (w := u) (c := 0) hd (by positivity) h
  simpa only [run, pow_add, ← Nat.mul_assoc, Nat.add_zero, hr, ← hp, Nat.add_mod_mod] using hh

private theorem interval {d a l pc u b p v c q e k out : ℕ} (hd : 0 < d)
    (cycle : run d a l = (a, pc)) (start : run d a u = (b, p)) (stop : run d a v = (c, q))
    (he : u + e = k * l + v) (ho : (k * pc + q + p) % 2 = out) :
    run d b e = (c, out) := by
  have rep (j : ℕ) : run d a (j * l + v) = (c, (j * pc + q) % 2) := by
    induction j with
    | zero =>
      have hq : wt ((a * 2 ^ v) / d) % 2 = q := congrArg Prod.snd stop
      simpa [← hq] using stop
    | succ j ih =>
      rw [Nat.succ_mul, show j * l + l + v = l + (j * l + v) by omega]
      rw [chain hd cycle ih, Nat.succ_mul]
      congr 1; omega
  obtain ⟨⟨x, y⟩, hxy⟩ := Exists.intro (run d b e) rfl
  have hj := chain hd start hxy
  rw [he, rep] at hj
  have hx := congrArg Prod.fst hj
  have hy := congrArg Prod.snd hj
  have hym : wt ((b * 2 ^ e) / d) % 2 = y := congrArg Prod.snd hxy
  dsimp only at hx hy
  rw [hxy, ← hx]; congr 1; omega

private theorem scaleRun {d a w r p : ℕ} (g : ℕ) (hg : 0 < g)
    (h : run d a w = (r, p)) : run (g * d) (g * a) w = (g * r, p) := by
  simpa only [run, state, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hg]
    using congrArg (fun s : ℕ × ℕ => (g * s.1, s.2)) h

private theorem zeroRun (d w : ℕ) : run d 0 w = (0, 0) := by simp [run, state, wt]

private def folded : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | j + 1, n => let k := 1 <<< j; folded j ((n >>> k) ^^^ (n &&& ((1 <<< k) - 1)))

private theorem folded_spec (j n : ℕ) : folded j n = wt n % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [folded, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, xorParity]
    have h := count_ones_append (n / 2 ^ (2 ^ j)) (2 ^ j) (n % 2 ^ (2 ^ j)) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private def blocks22 (d q m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, x => (a, folded 22 x)
  | j + 1, a, x => let v := a * m; blocks22 d q m j (v % d) (x ^^^ (a * q + v / d))

private theorem blocks22_spec (d w : ℕ) (hd : 0 < d) (j a x : ℕ) (ha : a < d) :
    blocks22 d (2 ^ w / d) (2 ^ w % d) j a x =
      ((a * 2 ^ (j * w)) % d, (wt x + wt ((a * 2 ^ (j * w)) / d)) % 2) := by
  induction j generalizing a x with
  | zero => simp [blocks22, folded_spec, ha, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, wt]
  | succ j ih =>
    let v := a * (2 ^ w % d)
    have hv : a * 2 ^ w = v + a * (2 ^ w / d) * d := by
      dsimp [v]; conv_lhs => rw [← Nat.mod_add_div (2 ^ w) d]
      ring
    have hr : (a * 2 ^ w) % d = v % d := by rw [hv, Nat.add_mul_mod_self_right]
    have hq : (a * 2 ^ w) / d = a * (2 ^ w / d) + v / d := by
      rw [hv, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
    have h1 : run d a w = (v % d, wt (a * (2 ^ w / d) + v / d) % 2) := by simp only [run, state, hr, hq]
    have hj := chain (c := (v % d * 2 ^ (j * w)) % d) (q := wt ((v % d * 2 ^ (j * w)) / d) % 2) hd h1 rfl
    rw [show w + j * w = (j + 1) * w by rw [Nat.succ_mul, Nat.add_comm]] at hj
    have he1 := congrArg Prod.fst hj; have he2 := congrArg Prod.snd hj
    change (a * 2 ^ ((j + 1) * w)) % d = _ at he1
    change wt ((a * 2 ^ ((j + 1) * w)) / d) % 2 = _ at he2
    simp only [blocks22, ih _ _ (Nat.mod_lt _ hd)]
    rw [he1]; congr 1
    have hxor := xorParity x (a * (2 ^ w / d) + v / d)
    change (wt (x ^^^ (a * (2 ^ w / d) + v / d)) + wt ((v % d * 2 ^ (j * w)) / d)) % 2 = _
    omega

private def exp22 : ℕ := 4194304
private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < exp22 then let n := a <<< e; (n % d, folded 22 (n / d))
  else let s := blocks22 d q m (e / exp22) a 0; let n := s.1 <<< (e % exp22); (n % d, (s.2 + folded 22 (n / d)) % 2)

private def twoPow22 : ℕ := (1 : ℕ) <<< exp22
private lemma twoPow22_eq : twoPow22 = 2 ^ exp22 := by unfold twoPow22; rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (twoPow22 / d) (twoPow22 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h, twoPow22_eq]; unfold checkSegQM
  by_cases hlt : e < exp22
  · rw [if_pos hlt]; simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d exp22 hd _ _ _ ha, folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e exp22]
    simpa only [Nat.add_mod_mod] using (chain (d := d) (a := a) (w := e / exp22 * exp22) (u := e % exp22) hd rfl rfl)

private abbrev Point := ℕ × ℕ × ℕ
private abbrev edge (d : ℕ) (s t : Point) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 < d ∧ t.2.2 < 2 ∧ checkSegQM d (twoPow22 / d) (twoPow22 % d) s.2.1 (t.1 - s.1) = (t.2.1, (s.2.2 + t.2.2) % 2)
private inductive Path (d : ℕ) : Point → List Point → Prop where
  | nil (s) : Path d s []
  | cons {s t ts} : edge d s t → Path d t ts → Path d s (t :: ts)
private def checkPathQM (d q m : ℕ) : Point → List Point → Bool
  | _, [] => true
  | s, t :: ts => decide (s.1 ≤ t.1) && decide (s.2.1 < d) && decide (t.2.2 < 2) &&
    (checkSegQM d q m s.2.1 (t.1 - s.1) == (t.2.1, (s.2.2 + t.2.2) % 2)) && checkPathQM d q m t ts
private theorem checkPathQM_sound {d : ℕ} : ∀ {s : Point} {ts : List Point},
    checkPathQM d (twoPow22 / d) (twoPow22 % d) s ts = true → Path d s ts
  | s, [], _ => Path.nil s
  | s, t :: ts, h => by
    simp only [checkPathQM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact Path.cons ⟨h1, h2, h3, h4⟩ (checkPathQM_sound h5)
private theorem locate {d a : ℕ} (hd : 0 < d) {s : Point} {ts : List Point} (h : Path d s ts)
    (hs : run d a s.1 = s.2) (z : Point) (hz : z ∈ s :: ts) : run d a z.1 = z.2 := by
  induction h with
  | nil s => obtain rfl := List.mem_singleton.mp hz; exact hs
  | @cons s t ts hh _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    rcases hh with ⟨hle, hlt, hpar, he⟩
    apply ih _ hz
    obtain ⟨u, b, p⟩ := s; obtain ⟨v, c, q⟩ := t; dsimp only at hs hle hlt hpar he ⊢
    have hj := chain hd hs (segmentQM hd hlt he); rw [Nat.add_sub_of_le hle] at hj; rw [hj]; congr 1; omega
private def pick (a : ℕ) (xs : List Point) (i : ℕ) : Point := ((0, a, 0) :: xs).getD i (0, a, 0)
private theorem pick_mem (a : ℕ) (xs : List Point) (i : ℕ) : pick a xs i ∈ (0, a, 0) :: xs := by
  unfold pick
  by_cases hi : i < ((0, a, 0) :: xs : List Point).length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ((0, a, 0) :: xs : List Point).length ≤ i)]
private theorem arc {d a : ℕ} {xs : List Point} (h : Path d (0, a, 0) xs) (i j k e p : ℕ)
    (hd : 0 < d) (ha : a < d) (endOk : (pick a xs xs.length).2.1 = a)
    (width : (pick a xs i).1 + e = k * (pick a xs xs.length).1 + (pick a xs j).1)
    (par : (k * (pick a xs xs.length).2.2 + (pick a xs j).2.2 + (pick a xs i).2.2) % 2 = p) :
    run d (pick a xs i).2.1 e = ((pick a xs j).2.1, p) := by
  have initial : run d a 0 = (a, 0) := by simp [run, state, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, wt]
  have atIndex (v : ℕ) := locate hd h initial _ (pick_mem a xs v)
  have cyc := atIndex xs.length
  rw [show (pick a xs xs.length).2 = (a, (pick a xs xs.length).2.2) from
    congrArg (fun n => (n, (pick a xs xs.length).2.2)) endOk] at cyc
  exact interval hd cyc (atIndex i) (atIndex j) width par
private def word (w : ℕ) (xs : List (Bool × ℕ)) : ℕ :=
  xs.foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0
private theorem readWord {d w c r p z v s t : ℕ} {xs : List (Bool × ℕ)} {b : Bool}
    (hd : 0 < d) (hc : c < 2 ^ 90) (prev : state d (word w xs) = (r, p))
    (bits : run d (r + b.toNat) w = (z, v)) (hz : b.toNat ≤ z)
    (last : state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t)) :
    state d (word w ((b, c) :: xs)) = (s, (p + v + t) % 2) := by
  let B := 2 ^ w; let pad := if b then B - 1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2 ^ w := by cases b <;> simp [pad, B]
  have he : r * B + pad = (r + b.toNat) * B - b.toNat := by cases b <;> simp [pad, Nat.add_mul]; omega
  let N := (r + b.toNat) * B
  have hr : N % d = z := congrArg Prod.fst bits
  have hp : wt (N / d) % 2 = v := congrArg Prod.snd bits
  have hh : N - b.toNat = (z - b.toNat) + (N / d) * d := by have h := Nat.div_add_mod' N d; rw [hr] at h; omega
  have hlt : z - b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := appendState hd hpad prev
  change state d (word w xs * B + pad) = ((r * B + pad) % d, (p + wt ((r * B + pad) / d)) % 2) at h1
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := appendState hd hc h1
  have hs : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst last
  have ht : wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2 = t := congrArg Prod.snd last
  change state d ((word w xs * B + pad) * 2 ^ 90 + c) = _
  rw [h2, hs]; congr 1; omega
private abbrev Orbit := ℕ × ℕ × List Point
private def OrbitValid (o : Orbit) : Prop :=
  0 < o.1 ∧ o.2.1 < o.1 ∧ Path o.1 (0, o.2.1, 0) o.2.2 ∧ (pick o.2.1 o.2.2 o.2.2.length).2.1 = o.2.1
private def checkOrbit (o : Orbit) : Bool :=
  decide (0 < o.1) && decide (o.2.1 < o.1) && ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (twoPow22 / o.1) (twoPow22 % o.1) (0, o.2.1, 0) o.2.2
private theorem checkOrbit_sound {o : Orbit} (h : checkOrbit o = true) : OrbitValid o := by
  unfold checkOrbit at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, checkPathQM_sound h4, h3⟩
private abbrev StepRef := ℕ × ℕ × ℕ
private def checkArc (orbs : List Orbit) (d w a : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  if a = 0 then some (0, 0)
  else
    let (oid, i, j) := ref
    if oid < orbs.length then
      let o := orbs.getD oid (0, 0, []); let d' := o.1; let a0 := o.2.1; let pts := o.2.2
      let g := d / d'; let pi := pick a0 pts i; let pj := pick a0 pts j; let pend := pick a0 pts pts.length
      if 0 < pend.1 then
        let k := (pi.1 + w) / pend.1
        if decide (0 < g) && (g * d' == d) && (g * pi.2.1 == a) && (pi.1 + w == k * pend.1 + pj.1) then
          some (g * pj.2.1, (k * pend.2.2 + pj.2.2 + pi.2.2) % 2)
        else none
      else none
    else none
private theorem checkArc_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w a z v : ℕ} {ref : StepRef} (h : checkArc orbs d w a ref = some (z, v)) : run d a w = (z, v) := by
  unfold checkArc at h
  by_cases ha0 : a = 0
  · subst ha0; rw [if_pos rfl] at h; injection h with hEq; rw [← hEq]; exact zeroRun d w
  · rw [if_neg ha0] at h; rcases ref with ⟨oid, i, j⟩; dsimp only at h
    by_cases hoid : oid < orbs.length
    · rw [if_pos hoid] at h
      have hmem : orbs.getD oid (0, 0, []) ∈ orbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoid]; exact List.getElem_mem hoid
      obtain ⟨hd', ha', hpath, hcyc⟩ := horbs _ hmem
      set o := orbs.getD oid (0, 0, []); set pend := pick o.2.1 o.2.2 o.2.2.length
      by_cases hpend : 0 < pend.1
      · rw [if_pos hpend] at h
        set pi := pick o.2.1 o.2.2 i; set pj := pick o.2.1 o.2.2 j; set g := d / o.1; set k := (pi.1 + w) / pend.1
        by_cases hcond : (decide (0 < g) && (g * o.1 == d) && (g * pi.2.1 == a) && (pi.1 + w == k * pend.1 + pj.1)) = true
        · rw [if_pos hcond] at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hg, hgd⟩, hga⟩, hwidth⟩; injection h with hEq
          have hz : g * pj.2.1 = z := congrArg Prod.fst hEq
          have hv : (k * pend.2.2 + pj.2.2 + pi.2.2) % 2 = v := congrArg Prod.snd hEq
          have harc := arc hpath i j k w v hd' ha' hcyc hwidth hv
          have hsc := scaleRun g hg harc; rw [hgd, hga, hz] at hsc; exact hsc
        · rw [if_neg hcond] at h; cases h
      · rw [if_neg hpend] at h; cases h
    · rw [if_neg hoid] at h; cases h
private def checkStep (orbs : List Orbit) (d w r : ℕ) (b : Bool) (c : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  match checkArc orbs d w (r + b.toNat) ref with
  | none => none
  | some (z, v) =>
    if decide (b.toNat ≤ z) && decide (c < 2 ^ 90) then
      let n := (z - b.toNat) * 2 ^ 90 + c; some (n % d, (v + folded 7 (n / d)) % 2)
    else none
private theorem checkStep_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w r c s vt : ℕ} {b : Bool} {ref : StepRef} (h : checkStep orbs d w r b c ref = some (s, vt)) :
    ∃ z v t, run d (r + b.toNat) w = (z, v) ∧ b.toNat ≤ z ∧ c < 2 ^ 90 ∧
      state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t) ∧ (v + t) % 2 = vt := by
  unfold checkStep at h
  cases harc : checkArc orbs d w (r + b.toNat) ref with
  | none => rw [harc] at h; cases h
  | some zv =>
    rcases zv with ⟨z, v⟩; rw [harc] at h; dsimp only at h
    by_cases hcond : (decide (b.toNat ≤ z) && decide (c < 2 ^ 90)) = true
    · rw [if_pos hcond] at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      have hs1 : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst hEq
      have hs2 : (v + folded 7 (((z - b.toNat) * 2 ^ 90 + c) / d)) % 2 = vt := congrArg Prod.snd hEq
      refine ⟨z, v, wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2, checkArc_sound horbs harc, hcond.1, hcond.2,
        Prod.ext hs1 rfl, ?_⟩
      rw [← folded_spec 7]; exact hs2
    · rw [if_neg hcond] at h; cases h
private def checkSteps (orbs : List Orbit) (d w : ℕ) : List (Bool × ℕ) → List StepRef → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | (b, c) :: xs, ref :: ws =>
    match checkSteps orbs d w xs ws with
    | none => none
    | some (r, p) => match checkStep orbs d w r b c ref with | none => none | some (s, vt) => some (s, (p + vt) % 2)
  | _, _ => none
private theorem checkSteps_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) {d w : ℕ} (hd : 0 < d) :
    ∀ {xs : List (Bool × ℕ)} {ws : List StepRef} {s p : ℕ}, checkSteps orbs d w xs ws = some (s, p) → state d (word w xs) = (s, p)
  | [], [], s, p, h => by simp only [checkSteps, Option.some.injEq] at h; rw [← h]; simp [word, state, wt]
  | (b, c) :: xs, ref :: ws, s, p, h => by
    unfold checkSteps at h
    cases hrec : checkSteps orbs d w xs ws with
    | none => rw [hrec] at h; cases h
    | some rp =>
      rcases rp with ⟨r, p0⟩; rw [hrec] at h; dsimp only at h
      cases hst : checkStep orbs d w r b c ref with
      | none => rw [hst] at h; cases h
      | some svt =>
        rcases svt with ⟨s1, vt⟩; rw [hst] at h; dsimp only at h; injection h with hEq
        have hs : s1 = s := congrArg Prod.fst hEq; have hp : (p0 + vt) % 2 = p := congrArg Prod.snd hEq; subst hs
        have hprev := checkSteps_sound horbs hd hrec
        obtain ⟨z, v, t, hbits, hbz, hc, hlast, hvt⟩ := checkStep_sound horbs hst
        have hrw := readWord hd hc hprev hbits hbz hlast; rw [hrw, ← hp, ← hvt]; congr 1; omega
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
private lemma valid_cons {o : Orbit} {os : List Orbit} (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) :
    ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ho; exact hos x hx'
private def checkOrbits : List Orbit → Bool
  | [] => true
  | o :: os => checkOrbit o && checkOrbits os
private theorem checkOrbits_sound : ∀ {os : List Orbit}, checkOrbits os = true → ∀ o ∈ os, OrbitValid o
  | [], _, _, h => by cases h
  | o :: os, h, x, hx => by
    simp only [checkOrbits, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact checkOrbit_sound h.1
    · exact checkOrbits_sound h.2 x hx'
private lemma forall_append {α : Type} {xs ys : List α} {P : α → Prop} (hx : ∀ j ∈ xs, P j) (hy : ∀ j ∈ ys, P j) :
    ∀ j ∈ xs ++ ys, P j := by
  intro j h; rcases List.mem_append.mp h with h | h; exact hx j h; exact hy j h

private def columnSpec : List (Bool × ℕ) :=
  [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma fallingCol (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    columnSpec.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 = (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c; let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]; cases x with | zero => omega | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide); have f2 := lift 1 _ f1 (by decide); have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide); have f5 := lift 4 _ f4 (by decide); have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide); have f8 := lift 7 _ f7 (by decide); have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide); have f11 := lift 10 _ f10 (by decide); have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide); have f14 := lift 13 _ f13 (by decide); have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide); have f17 := lift 16 _ f16 (by decide); have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide); have f20 := lift 19 _ f19 (by decide); have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]; simp only [Nat.succ_sub_one]; ring

private theorem expandCol (w : ℕ) : word w columnSpec = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]; exact fallingCol (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w columnSpec ws with | some (_, 0) => true | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 2143861251406875 w columnSpec ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs;
              have hpar : wt (word w columnSpec / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol] at hpar; exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 2705 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 2705 - 90 + 90 = 3240 * r + 2705 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (11, 8, [
  (5,3,0), (10,8,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (3556553, 318860, [
  (360,642183,0), (720,965506,0), (1080,1288829,0), (1440,1612152,1), (1800,1935475,0), (2160,2258798,0),
  (2255,35670,0), (2520,2582121,0), (2880,2905444,1), (3240,3228767,0), (3600,3552090,0), (3960,318860,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (10082827755, 649761176, [
  (3695,3307674493,0), (7560,1566381881,1), (11255,2391053788,0), (15120,2483002586,1), (18815,1474433083,1), (22680,3399623291,0),
  (26375,557812378,1), (30240,4316243996,0), (33935,9724019428,0), (37800,5232864701,1), (41495,8807398723,0), (45360,6149485406,1),
  (49055,7890778018,0), (52920,7066106111,1), (56615,6974157313,1), (60480,7982726816,0), (64175,6057536608,0), (68040,8899347521,0),
  (71735,5140915903,0), (75600,9815968226,1), (79295,4224295198,1), (83160,649761176,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (1058696914275, 1404320534, [
  (18815,364677087037,0), (22680,922608129059,0), (45360,785115023309,1), (68040,647621917559,0), (90720,510128811809,0), (113400,372635706059,0),
  (136080,235142600309,0), (158760,97649494559,1), (177575,268431913012,0), (181440,1018853303084,1), (204120,881360197334,1), (226800,743867091584,0),
  (249480,606373985834,1), (272160,468880880084,1), (294840,331387774334,1), (317520,193894668584,0), (336335,172186738987,1), (340200,56401562834,1),
  (362880,977605371359,0), (408240,702619159859,1), (430920,565126054109,0), (453600,427632948359,1), (495095,75941564962,1), (544320,936357439634,1),
  (567000,798864333884,1), (589680,661371228134,0), (612360,523878122384,1), (653855,1038393305212,0), (657720,248891910884,0), (680400,111398805134,0),
  (703080,1032602613659,0), (725760,895109507909,0), (748440,757616402159,1), (771120,620123296409,1), (793800,482630190659,1), (812615,942148131187,1),
  (816480,345137084909,1), (839160,207643979159,0), (861840,70150873409,0), (884520,991354681934,0), (929880,716368470434,1), (952560,578875364684,0),
  (971375,845902957162,1), (997920,303889153184,1), (1020600,166396047434,1), (1043280,28902941684,0), (1065960,950106750209,1), (1088640,812613644459,0),
  (1111320,675120538709,1), (1130135,749657783137,1), (1134000,537627432959,0), (1156680,400134327209,0), (1202040,125148115709,1), (1224720,1046351924234,1),
  (1247400,908858818484,1), (1270080,771365712734,1), (1288895,653412609112,0), (1292760,633872606984,0), (1315440,496379501234,0), (1338120,358886395484,0),
  (1360800,221393289734,1), (1383480,83900183984,0), (1406160,1005103992509,1), (1447655,557167435087,1), (1451520,730117781009,0), (1474200,592624675259,0),
  (1496880,455131569509,0), (1519560,317638463759,0), (1542240,180145358009,1), (1564920,42652252259,0), (1606415,460922261062,1), (1610280,826362955034,1),
  (1632960,688869849284,0), (1655640,551376743534,0), (1678320,413883637784,0), (1723680,138897426284,0), (1746360,1404320534,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 69293449, [
  (1538375,735436492907,0), (1701000,74726183449,0), (2558975,659846391782,1), (3069275,83121916532,1), (4089875,7531815407,1), (4252500,186711518449,0),
  (5103000,224039963449,1), (5953500,261368408449,0), (6641375,357485987282,0), (6804000,298696853449,0), (9355500,410682188449,0), (10213475,631850058032,0),
  (10723775,55125582782,0), (12757500,559995968449,0), (12764975,981804229907,1), (13608000,597324413449,0), (14295875,329489653532,0), (14458500,634652858449,0),
  (15826775,755033926532,0), (16847375,679443825407,1), (17010000,746638193449,1), (19561500,858623528449,1), (20412000,895951973449,1), (20419475,953807896157,1),
  (20929775,377083420907,0), (21950375,301493319782,1), (22113000,970608863449,0), (22963500,1007937308449,1), (22970975,225903218657,0), (24501875,651447491657,0),
  (27216000,116720684074,1), (28066500,154049129074,1), (28073975,925811562407,0), (28584275,349087087157,0), (28917000,191377574074,1), (29604875,273496986032,0),
  (30618000,266034464074,0), (31468500,303362909074,0), (32319000,340691354074,0), (34020000,415348244074,0), (34707875,973405329782,0), (34870500,452676689074,0),
  (37259375,245500652282,1), (37422000,564662024074,1), (38279975,169910551157,1), (38790275,671044925282,0), (39810875,595454824157,1), (39973500,676647359074,1),
  (40831475,519864723032,0), (42362375,945408996032,1), (42525000,788632694074,1), (44226000,863289584074,1), (44913875,217504318532,1), (45076500,900618029074,1),
  (45927000,937946474074,1), (46444775,643048591532,1), (47628000,1012603364074,1), (49329000,9401404699,1), (50179500,46729849699,0), (52568375,189507984782,1),
  (53581500,196043629699,1), (55119875,539462156657,1), (55282500,270700519699,0), (56133000,308028964699,1), (56650775,965006429657,0), (57671375,889416328532,0),
  (58684500,420014299699,0), (58691975,813826227407,1), (59202275,237101752157,1), (60385500,494671189699,1), (61753775,587055924032,0), (62086500,569328079699,0),
  (66339000,755970304699,1), (67189500,793298749699,0), (67877375,133515317282,0), (68897975,57925216157,1), (69408275,559059590282,0), (70428875,483469489157,1),
  (72292500,1017269419699,0), (73143000,1054597864699,0), (73993500,14067460324,1), (74000975,757833559907,1), (74511275,181109084657,1), (75531875,105518983532,0),
  (75694500,88724350324,1), (76545000,126052795324,0), (76552475,29928882407,1), (77395500,163381240324,1), (78083375,455473155407,1), (78246000,200709685324,1),
  (79614275,881017428407,0), (80634875,805427327282,0), (80797500,312695020324,0), (81655475,729837226157,0), (82165775,153112750907,0), (82498500,387351910324,1),
  (83186375,77522649782,1), (85050000,499337245324,0), (85737875,427476821657,0), (85900500,536665690324,1), (86758475,351886720532,0), (87601500,611322580324,0),
  (88452000,648651025324,0), (89820275,125116417157,0), (90153000,723307915324,1), (90840875,49526316032,1), (91003500,760636360324,0), (91854000,797964805324,1),
  (92371775,475070589032,1), (93392375,399480487907,1), (93555000,872621695324,1), (94412975,323890386782,1), (97807500,1059263920324,0), (98495375,21529982282,1),
  (99508500,56061960949,0), (99515975,1023798730532,0), (101046875,371484154157,0), (102067475,295894053032,0), (102910500,205375740949,1), (103598375,721438326032,1),
  (103761000,242704185949,0), (104618975,645848224907,0), (105129275,69123749657,1), (105462000,317361075949,1), (107680775,419077921532,0), (108701375,343487820407,1),
  (108864000,466674855949,1), (111252875,693441992282,1), (111415500,578660190949,1), (112273475,617851891157,1), (112783775,41127415907,1), (113804375,1043396164157,0),
  (113967000,690645525949,1), (115335275,391081587782,0), (116518500,802630860949,1), (118219500,877287750949,1), (118907375,665445658532,1), (119070000,914616195949,1),
  (120438275,13131082157,0), (120771000,989273085949,0), (121458875,1015399830407,1), (121621500,1026601530949,0), (122479475,939809729282,1), (122989775,363085254032,1),
  (124173000,60728016574,0), (125023500,98056461574,1), (125874000,135384906574,0), (127575000,210041796574,0), (129113375,987403496657,0), (130126500,322027131574,0),
  (130644275,335088920282,1), (130977000,359355576574,0), (131664875,259498819157,0), (131827500,396684021574,1), (133528500,471340911574,0), (134379000,508669356574,0),
  (135236975,533862889907,0), (136767875,959407162907,1), (136930500,620654691574,0), (138298775,307092586532,1), (138631500,695311581574,0), (139482000,732640026574,1),
  (140850275,657046758407,1), (143401775,1007000930282,0), (143734500,919282251574,1), (144585000,956610696574,0), (145435500,993939141574,1), (145953275,279096252782,1),
  (146973875,203506151657,1), (147136500,1068596031574,0), (147987000,28065627199,0), (148504775,629050424657,0), (148837500,65394072199,0), (149525375,553460323532,0),
  (149688000,102722517199,1), (152076875,903414495407,1), (152239500,214707852199,0), (153097475,827824394282,1), (153607775,251099919032,0), (153940500,289364742199,0),
  (154628375,175509817907,0), (156159275,601054090907,1), (156492000,401350077199,0), (157342500,438678522199,0), (158200475,449873888657,0), (158710775,951008262782,1),
  (159731375,875418161657,1), (159894000,550663857199,1), (161595000,625320747199,0), (162282875,147513484157,0), (163296000,699977637199,0), (163813775,573057757157,1),
  (164834375,497467656032,1), (164997000,774634527199,0), (165847500,811962972199,1), (170100000,998605197199,1), (170957975,43927049282,1), (171468275,545061423407,0),
  (172488875,469471322282,0), (173502000,70060127824,1), (173509475,393881221157,1), (174019775,895015595282,0), (174352500,107388572824,0), (175040375,819425494157,0),
  (175203000,144717017824,0), (176060975,743835393032,1), (176571275,167110917782,0), (178605000,294030797824,1), (179455500,331359242824,1), (180306000,368687687824,0),
  (182694875,791429160407,0), (182857500,480673022824,0), (184225775,139114584032,0), (185409000,592658357824,1), (187960500,704643692824,0), (188818475,337888553657,1),
  (189328775,839022927782,0), (190512000,816629027824,0), (191362500,853957472824,0), (192213000,891285917824,0), (192900875,35528149157,1), (193063500,928614362824,0),
  (195452375,385482321032,0), (195615000,1040599697824,1), (196465500,69293449,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 379653158, [
  (7475,188681358619,0), (5103000,378330158783,1), (5443200,44240576033,0), (6804000,863599943783,1), (10206000,756280664408,0), (11396700,664825974158,0),
  (12757500,406326492533,0), (13948200,314871802283,1), (15146375,643155176494,1), (17860500,784276998158,0), (18548375,442514784619,0), (20752200,100233243533,1),
  (22800875,461179007119,1), (22963500,84368654408,1), (25352375,41234000869,0), (25515000,812273331908,1), (25522475,300666693619,0), (27053375,479843229619,0),
  (29604875,59898223369,0), (30455375,279202837744,0), (30618000,112364988158,1), (30625475,538635530494,1), (31475975,757940144869,1), (31808700,20910297908,0),
  (35721000,490315493783,0), (38612700,884130588533,1), (42525000,275676935033,1), (44226000,760946720033,0), (48478500,896262333158,1), (50179500,303673268783,1),
  (55119875,171883558369,0), (61236000,224350323158,1), (62426700,132895632908,1), (63787500,952255000658,0), (65495975,907253924869,1), (67196975,268004304244,1),
  (68727875,447180840244,0), (69748475,925918147369,1), (76034700,781477364783,1), (76552475,524637363619,0), (76885200,1024112257283,1), (79947000,173023711283,0),
  (91691375,979111181494,1), (93895200,487515860408,0), (94242875,559166175244,1), (94405500,1064240335658,1), (94745700,730150752908,1), (95093375,778470789619,1),
  (101046875,157885391494,0), (101549700,515512194158,0), (101897375,377190005869,0), (102067475,636622698619,0), (104448875,1035103848994,1), (105469475,435982306744,0),
  (106319975,655286921119,1), (107850875,834463457119,0), (109551875,195213836494,0), (113967000,177689766908,0), (118219500,313005380033,1), (119920500,798275165033,0),
  (126724500,583636606283,1), (130814375,288534948994,0), (132515375,727144177744,1), (133528500,368998047533,1), (133868700,34908464783,0), (134216375,87894557119,0),
  (136767875,745808400244,1), (137618375,965113014619,1), (137781000,504313660658,0), (138971700,412858970408,1), (140169875,545168008369,0), (142891475,384655694869,1),
  (144585000,289675101908,0), (147824375,363191838994,1), (148674875,582496453369,1), (150538500,910260500033,0), (154798475,221343747994,0), (156499475,659952976744,0),
  (157342500,695621941283,1), (159383700,846802143533,0), (163636200,982117756658,1), (165337200,389528692283,1), (169249500,858933888158,1), (169937375,675817565869,0),
  (172141200,174890133533,1), (173339375,475177173994,0), (175203000,401660436908,0), (175890875,55232167744,0), (177761975,753274089244,1), (180143375,73896390244,0),
  (180993875,293201004619,0), (183197700,95567187908,1), (183708000,672291663158,1), (183715475,132688691119,0), (184395875,92560612744,0), (186096875,531169841494,0),
  (188811000,1050242168783,0), (189661500,215018211908,0), (190519475,809266756744,1), (190852200,123563521658,1), (191369975,1028571371119,0), (192220475,170017136119,1),
  (195622475,1047235593619,1), (196465500,379653158,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 4319877908, [
  (12424775,283039372369,0), (17860500,788217222908,0), (18378275,740312823619,1), (20079275,101063202994,1), (20929775,320367817369,0), (21780275,539672431744,0),
  (23814000,330943771658,1), (24331775,119727425494,1), (25515000,816213556658,0), (27733775,996945882994,1), (30618000,116305212908,1), (43375500,522252052283,1),
  (51880500,792883278533,0), (56650775,908290826119,1), (57501275,49736591119,0), (57834000,335609827283,1), (64305275,726314656744,1), (69741000,498921774158,0),
  (75694500,41648322908,0), (77395500,526918107908,1), (83349000,69644656658,0), (87601500,204960269783,1), (88452000,447595162283,1), (89820275,838299991744,0),
  (92371775,418354985494,1), (93222275,637659599869,1), (93555000,825545667908,0), (97474775,656323822369,1), (99175775,17074201744,0), (100026275,236378816119,0),
  (101209500,853542001658,0), (102060000,18318044783,0), (106312500,153633657908,0), (107163000,396268550408,0), (113116500,1016853948533,0), (114817500,424264884158,1),
  (119920500,802215389783,1), (127242275,786973379869,1), (128943275,147723759244,0), (132678000,130303379783,1), (137448275,185052204244,1), (143401775,642325655494,1),
  (145102775,3076034869,1), (159043500,106973101658,0), (159894000,349607994158,1), (165847500,970193392283,0), (167215775,315701761744,1), (168916775,754310990494,0),
  (170617775,115061369869,0), (171468275,334365984244,1), (176904000,890870446658,0), (178605000,298281382283,1), (179122775,152389814869,1), (181674275,810303657994,0),
  (182524775,1029608272369,1), (183708000,676231887908,0), (185076275,609663266119,1), (196465500,4319877908,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1077858849375, 15479080084, [
  (2218775,800086663337,0), (2551500,981352594459,1), (3069275,1042721555837,1), (5953500,472752531334,1), (9022775,585448104587,0), (14458500,818040647584,1),
  (20079275,506125158962,0), (21262500,878699370709,0), (21780275,991394943962,0), (26883275,291486600212,1), (27216000,258113972584,0), (32319000,34143302584,0),
  (34020000,318772695709,0), (35721000,603402088834,1), (36571500,206787360709,0), (39640775,697433439587,1), (45076500,552075476959,0), (57501275,403471935212,1),
  (63454775,1024057333337,1), (65155775,431468268962,1), (68040000,622066311334,1), (70258775,809418774587,1), (72292500,794710369459,1), (74844000,682725034459,1),
  (83016275,137506764587,0), (87601500,122798359459,0), (91521275,408137990837,0), (91854000,295442417584,1), (97474775,1028723388962,1), (98658000,356101140709,1),
  (104611500,813374591959,0), (107163000,701389256959,1), (109381775,114176486462,0), (110565000,192789193834,0), (113116500,80803858834,0), (115335275,734761884587,0),
  (117036275,142172820212,1), (121621500,426091975084,0), (122989775,762758218337,1), (127242275,898073831462,1), (128092775,62849874587,1), (128425500,486750698209,0),
  (133195775,440800380212,0), (140850275,468796713962,1), (141183000,1004682872584,1), (141700775,711431606462,1), (145953275,846747219587,0), (146803775,11523262712,0),
  (152757275,632108660837,1), (154458275,39519596462,1), (159561275,417470102087,1), (172318775,823416941462,0), (175203000,230117638834,1), (176904000,514747031959,1),
  (179455500,402761696959,0), (181156500,687391090084,0), (193914000,127464415084,0), (196465500,15479080084,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 16970073158, [
  (687875,679446720244,1), (1538375,898751334619,1), (2388875,40197099619,0), (3239375,259501713994,1), (6804000,880190363783,1), (7491875,278165936494,0),
  (9192875,716775165244,1), (17860500,800867418158,0), (25515000,828863751908,0), (36408875,189510879619,0), (38109875,628120108369,0), (38960375,847424722744,1),
  (39810875,1066729337119,0), (42362375,646784330869,0), (42525000,292267355033,1), (43212875,866088945244,0), (44226000,777537140033,0), (61236000,240940743158,0),
  (62937000,726210528158,0), (63787500,968845420658,1), (69741000,511571969408,0), (72129875,777433888369,1), (72980375,996738502744,1), (73830875,138184267744,0),
  (74681375,357488882119,0), (75531875,576793496494,0), (75694500,54298518158,1), (77232875,1015402725244,1), (78083375,156848490244,1), (80797500,432249023783,1),
  (81648000,674883916283,0), (84036875,614121941494,0), (87601500,217610465033,0), (93555000,838195863158,1), (95256000,245606798783,0), (99508500,380922411908,0),
  (105462000,1001507810033,1), (107163000,408918745658,0), (108013500,651553638158,0), (112953875,525466884619,0), (113804375,744771498994,1), (113967000,194280186908,0),
  (114654875,964076113369,1), (119757875,124186100869,0), (125711375,581459552119,0), (125874000,357592133783,0), (126561875,800764166494,0), (130977000,735542639408,0),
  (131827500,978177531908,0), (132678000,142953575033,1), (143734500,63630629408,1), (144585000,306265521908,0), (149525375,254835658369,0), (150375875,474140272744,1),
  (151389000,91626963158,0), (152076875,912749501494,1), (152239500,334261855658,0), (155478875,712109109619,1), (159043500,119623296908,1), (160581875,950077946494,0),
  (161432375,91523711494,1), (163133375,530132940244,0), (164834375,968742168994,1), (164997000,740208695033,0), (166535375,329492548369,0), (167385875,548797162744,1),
  (169249500,875524308158,1), (170100000,40300351283,0), (170950500,282935243783,1), (176904000,903520641908,0), (182857500,446247190658,0), (188811000,1066832588783,1),
  (191199875,222173268994,1), (196465500,16970073158,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (1077858849375, 21596797459, [
  (3061800,533929705084,1), (3239375,855871950587,1), (3579575,737354137712,0), (4940375,263282886212,1), (8342375,155963606837,0), (8505000,366884913709,0),
  (9355500,1048129034959,0), (9533075,280080686462,0), (10893875,883868284337,0), (11056500,254899578709,1), (12084575,1007985363962,1), (13608000,142914243709,1),
  (15309000,427543636834,1), (15996875,183959940587,1), (18888575,793346805212,1), (20922300,827891209459,0), (21099875,561910446212,1), (23651375,211956274337,1),
  (26365500,660846418084,1), (28754375,589906779962,0), (29427300,95320476334,1), (29945075,714023859587,1), (31128300,379949869459,1), (33857375,967857285587,0),
  (34020000,324890413084,1), (36749075,499385300837,0), (38272500,497534471209,1), (40661375,753218726837,1), (42362375,160629662462,0), (46437300,785896708834,1),
  (46614875,295945275587,0), (48315875,781215060587,0), (49329000,730837252459,0), (50689800,958540766959,0), (56133000,791495975584,0), (58344300,622584761959,0),
  (59372375,701892114962,0), (60563075,826009194587,1), (61923875,351937943087,0), (62086500,170910577459,1), (65148300,683243485084,1), (74171075,396732077087,1),
  (75021575,639366969587,1), (77395500,576857416834,0), (77905800,123316810084,1), (78083375,650565503087,1), (82158300,295960868209,0), (84709800,183975533209,1),
  (86410800,468604926334,1), (91854000,301560134959,1), (92031575,102770572712,0), (92541875,463923278087,0), (92882075,345405465212,1), (94915800,813893042584,1),
  (99686075,130766906462,0), (100359000,646848251209,1), (102910500,534862916209,0), (105462000,422877581209,0), (107163000,707506974334,0), (112103375,655231558712,1),
  (113116500,86921576209,0), (115668000,1052795090584,0), (116355875,790547171837,1), (118056875,197958107462,1), (118219500,940809755584,0), (118729800,487269148834,1),
  (120430800,771898541959,0), (122472000,35594964334,1), (124860875,1061178398087,0), (126724500,208239022459,1), (129786300,720571930084,0), (130977000,380883080584,0),
  (131487300,1005201323209,1), (131664875,846539839337,1), (132005075,728022026462,1), (134379000,950141866834,0), (135917375,981855452462,1), (137108075,28113682712,1),
  (142721375,767216893712,0), (148674875,309943442462,1), (152239500,166244521834,0), (155478875,95304883712,1), (157520075,462056855837,1), (158193000,623517973084,1),
  (161772575,597372468962,1), (162445500,796162031209,0), (163473575,4783404587,1), (165507300,230636089459,1), (167385875,258616830587,1), (169249500,856820754334,0),
  (170277575,868003695212,1), (172311300,291294812584,0), (173339375,879202228712,1), (181334075,788680749587,0), (181844375,71974605587,0), (186947375,449925111212,1),
  (187797875,692560003712,0), (187960500,754167530584,1), (188988575,816677083337,0), (192213000,926811588709,1), (193573800,76656253834,1), (194601875,477921444962,1),
  (194764500,814826253709,1), (196465500,21596797459,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 23398860908, [
  (850500,266033753408,0), (9362975,750785526244,1), (12764975,550145134369,1), (14465975,988754363119,1), (17017475,568809356869,1), (17867975,788113971244,0),
  (24671975,386833187494,0), (34020000,28064916533,1), (40824000,891285207158,0), (46777500,434011755908,0), (46784975,699458914369,0), (48485975,60209293744,0),
  (50186975,498818522494,1), (51880500,811962261533,0), (52731000,1054597154033,1), (53581500,219373197158,1), (60392975,974756196244,0), (62944475,554811189994,1),
  (64645475,993420418744,1), (69741000,518000757158,1), (70591500,760635649658,1), (71442000,1003270542158,1), (72292500,168046585283,0), (76545000,303362198408,1),
  (77395500,545997090908,1), (82498500,923947596533,0), (85907975,8882681869,0), (89302500,709309037783,1), (90153000,951943930283,1), (98665475,64875349369,1),
  (100366475,503484578119,0), (103768475,302844186244,0), (108013500,657982425908,1), (109714500,65393361533,1), (121621500,228705308408,1), (123322500,713975093408,0),
  (125881475,615469913119,0), (130984475,853438749994,1), (131834975,1072743364369,0), (134386475,652798358119,0), (136087475,13548737494,1), (137788475,452157966244,0),
  (139482000,1012602653408,1), (139489475,890767194994,1), (141183000,420013589033,0), (142033500,662648481533,1), (142891475,690126803119,1), (143741975,909431417494,1),
  (153940500,825960428408,0), (159043500,126052084658,0), (159894000,368686977158,0), (167555975,582807523744,1), (171801000,531998924033,1), (171808475,601471746244,0),
  (173509475,1040080974994,0), (175210475,400831354369,0), (177761975,1058745197494,1), (178605000,317360365283,0), (179462975,419495576869,1), (183708000,695310870908,1),
  (184558500,937945763408,0), (196465500,23398860908,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1077858849375, 40779470584, [
  (4252500,213423528709,0), (8342375,769809146837,1), (9355500,1067311708084,0), (10043375,177220082462,0), (15309000,446726309959,1), (19561500,619370368084,1),
  (21262500,903999761209,1), (22113000,507385033084,1), (25515000,1076643819334,0), (27053375,718482534962,0), (28754375,125893470587,1), (29604875,368528363087,0),
  (32319000,59443693084,1), (35558375,989113761212,0), (39123000,120102416209,1), (41511875,531840309962,1), (43375500,292746474334,1), (45076500,577375867459,1),
  (46614875,909790815587,1), (47465375,74566858712,0), (53418875,695152256837,0), (53581500,922663983709,1), (59372375,237878805587,1), (61073375,723148590587,1),
  (65325875,858464203712,1), (68890500,250751973709,1), (71279375,401190752462,0), (72980375,886460537462,0), (73830875,51236580587,1), (74844000,708025424959,0),
  (79096500,880669483084,1), (79784375,671821978712,1), (87601500,148098749959,0), (91691375,835133925587,1), (94405500,208757473084,1), (96794375,135225581837,1),
  (97644875,377860474337,1), (98495375,620495366837,0), (98658000,381401531209,1), (100359000,666030924334,1), (104611500,838674982459,1), (107163000,726689647459,0),
  (108864000,1011319040584,1), (109551875,541172421212,0), (110402375,783807313712,1), (117206375,569168754962,0), (118056875,811803647462,1), (118219500,959992428709,0),
  (124860875,597165088712,1), (126724500,227421695584,0), (128425500,512051088709,0), (130814375,139891637462,0), (134379000,969324539959,0), (135066875,275207250587,1),
  (135917375,517842143087,0), (136767875,760477035587,0), (139482000,745353869959,0), (141183000,1029983263084,0), (142721375,303203584337,1), (148674875,923788982462,0),
  (153940500,470056588084,1), (154628375,466515531212,1), (158193000,642700646209,1), (160744500,530715311209,0), (162282875,494511864962,1), (169086875,279873306212,0),
  (175203000,255418029334,1), (180143375,200550360587,1), (182007000,316076752459,0), (186259500,488720810584,0), (187797875,228546694337,1), (187960500,773350203709,0),
  (194764500,834008926834,1), (196465500,40779470584,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1077858849375, 137626047334, [
  (5953500,594899498584,1), (6804000,198284770459,1), (7661975,10071600962,1), (12764975,388022106587,1), (13615475,630656999087,1), (14458500,940187614834,0),
  (21262500,1000846337959,0), (23814000,888861002959,1), (25522475,793968945962,0), (29767500,268275604834,0), (32319000,156290269834,1), (32326475,579330387212,0),
  (37429475,957280892837,0), (38279975,122056935962,0), (45076500,674222444209,1), (50186975,285368882837,1), (51037475,528003775337,1), (53581500,1019510560459,0),
  (68040000,744213278584,1), (74844000,804872001709,1), (77395500,692886666709,0), (79096500,977516059834,1), (84206975,290034938462,0), (85900500,1038174782959,1),
  (89302500,529574719834,1), (91010975,75396379712,0), (96106500,590233442959,1), (96964475,695981777837,0), (102067475,1073932283462,0), (102917975,238708326587,0),
  (103768475,481343219087,1), (110565000,314936161084,0), (119927975,779970779087,0), (120778475,1022605671587,1), (121621500,548238942334,0), (121628975,187381714712,0),
  (122479475,430016607212,0), (126731975,565332220337,0), (127582475,807967112837,0), (128425500,608897665459,0), (132685475,108058769087,1), (136930500,954185781709,0),
  (138631500,160956325459,1), (139489475,971279059712,0), (140339975,136055102837,1), (142884000,333600383584,0), (149688000,394259106709,1), (158200475,919952447837,0),
  (159901475,327363383462,0), (171808475,490675330337,0), (172651500,464249941084,1), (173509475,975945115337,1), (175203000,352264606084,0), (182007000,412923329209,0),
  (185409000,982182115459,0), (186259500,585567387334,1), (187960500,870196780459,1), (189668975,196713825962,0), (190512000,758211445459,1), (191369975,681983610962,1),
  (192220475,924618503462,1), (196465500,137626047334,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3233576548125, 2684325211, [
  (17860500,1962427687711,0), (18378275,747336568598,0), (20929775,1391252244848,1), (23481275,2035167921098,0), (53581500,2648337864586,1), (71442000,1374504678961,1),
  (77062775,2623090929848,1), (87268775,1965177086723,0), (89302500,100671493336,0), (125541275,1923182586098,1), (130644275,3211013938598,1), (140850275,2553100095473,1),
  (160744500,1472491847086,1), (178605000,198658661461,0), (181674275,3155021271098,0), (184225775,565360399223,0), (196465500,2158402023961,0), (196983275,551362232348,0),
  (214326000,884568838336,1), (232186500,2844312200836,0), (248013275,495369564848,1), (250047000,1570479015211,0), (263322275,1125287074223,0), (268425275,2413118426723,1),
  (285768000,2256389192086,1), (303628500,982556006461,0), (304146275,1727208249848,0), (316903775,1713210082973,1), (321489000,2942299368961,1), (322006775,3001041435473,0),
  (327109775,1055296239848,0), (370485275,2301133091723,1), (375070500,2354376360211,0), (392931000,1080543174586,1), (410791500,3040286537086,0), (424066775,2889056100473,1),
  (428652000,1766453351461,1), (431721275,1587226581098,0), (434272775,2231142257348,1), (464373000,2452363528336,1), (482233500,1178530342711,1), (500611775,2805067099223,0),
  (503163275,215406227348,0), (535815000,590607333961,0), (536332775,2119156922348,0), (538884275,2763072598598,1), (541435775,173411726723,1), (553675500,2550350696461,0),
  (554193275,159413559848,1), (559296275,1447244912348,0), (571536000,1276517510836,0), (589396500,2684325211,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3233576548125, 3806346889, [
  (687875,1668474788702,0), (7654500,87795348139,1), (18548375,1472500452452,1), (38272500,423751353139,1), (54269375,1080551779952,1), (56133000,619725689389,1),
  (63787500,703714690639,1), (72129875,884577443702,0), (81648000,899689026889,0), (86751000,955681694389,0), (89990375,688603107452,1), (99508500,1095663363139,1),
  (107163000,1179652364389,1), (107850875,492628771202,0), (112266000,1235645031889,0), (117369000,1291637699389,0), (143571875,100680098702,0), (160744500,1767575373139,0),
  (161432375,3138282310577,1), (163296000,1795571706889,1), (168399000,1851564374389,1), (179292875,2942307974327,0), (197153375,2746333638077,0), (215013875,2550359301827,0),
  (216877500,2383494715639,0), (224532000,2467483716889,0), (242392500,2663458053139,1), (250047000,2747447054389,0), (250734875,2158410629327,1), (260253000,2859432389389,0),
  (267907500,2943421390639,0), (268595375,1962436293077,1), (273010500,2999414058139,0), (286455875,1766461956827,0), (303628500,101793515014,1), (304316375,1570487620577,0),
  (329143500,381756852514,1), (349555500,605727522514,0), (354658500,661720190014,0), (357897875,982564611827,1), (367416000,801701858764,1), (375758375,786590275577,1),
  (380173500,941683527514,0), (385276500,997676195014,0), (393618875,590615939327,0), (403137000,1193650531264,0), (411479375,394641603077,1), (429339875,198667266827,0),
  (447200375,2692930577,1), (465060875,3040295142452,1), (479682000,2033540543764,1), (489888000,2145525878764,1), (500781875,2648346469952,1), (515403000,2425489216264,0),
  (518642375,2452372133702,0), (528160500,2565470885014,1), (533263500,2621463552514,0), (536502875,2256397797452,0), (546021000,2761445221264,1), (554363375,2060423461202,1),
  (563881500,2957419557514,0), (571536000,3041408558764,1), (589396500,3806346889,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (3233576548125, 9716684014, [
  (4762800,708691816639,1), (8682575,2077843402202,1), (15826775,1352738358077,0), (17860500,205691020264,1), (33687275,1156764021827,1), (33849900,2321280640639,1),
  (36401400,2349276974389,0), (41504400,2405269641889,1), (43375500,485654357764,1), (44403575,1685894729702,1), (48138300,1184629490389,0), (48478500,541647025264,1),
  (51547775,960789685577,1), (62264075,1489920393452,0), (64645475,2326077561452,1), (79776900,2825214648139,0), (80124575,1293946057202,0), (82505975,2130103225202,0),
  (86751000,961592031514,0), (87268775,568841013077,0), (89982900,2937199983139,0), (91513800,1660567164139,0), (97985075,1097971720952,1), (100366475,1934128888952,0),
  (102740400,3077181651889,0), (104611500,1157566367764,0), (105129275,372866676827,0), (115845575,901997384702,0), (117028800,1940530501639,1), (122989775,176892340577,1),
  (133358400,179561108764,1), (133706075,706023048452,1), (136087475,1542180216452,0), (140332500,1549515040264,0), (140850275,3214494552452,0), (141012900,263550110014,0),
  (142543800,2220493839139,0), (153947975,1346205880202,1), (155301300,2360475507889,1), (158710775,3018520216202,0), (160744500,1773485710264,0), (169427075,314074375952,1),
  (171630900,599506115014,0), (171808475,1150231543952,0), (176733900,655498782514,0), (178264800,2612442511639,1), (178605000,1969460046514,0), (189668975,954257207702,0),
  (191022300,2752424180389,0), (197145900,879469452514,0), (198676800,2836413181639,1), (205148075,3155702251577,0), (207529475,758282871452,1), (209223000,2305416051514,0),
  (209903400,1019451121264,0), (212292275,2430597207452,1), (214326000,2361408719014,0), (215006400,1075443788764,0), (216877500,2389405052764,0), (229635000,2529386721514,0),
  (247495500,2725361057764,1), (250727400,1467392461264,1), (261110975,170359862702,1), (263484900,1607374130014,1), (265356000,2921335394014,1), (265873775,1842674198702,0),
  (270459000,2977328061514,1), (278971475,3207962074577,0), (296831975,3011987738327,0), (298185300,694693649764,1), (301594775,1450725526202,1), (303288300,750686317264,1),
  (309411900,2111308137514,1), (312311075,1979856234077,1), (314692475,2816013402077,1), (316386000,247685520889,0), (319455275,1254751189952,0), (321489000,303678188389,0),
  (337315775,1058776853702,0), (348032075,1587907561577,1), (355176275,862802517452,1), (359421300,1366605659764,1), (364864500,779615862139,1), (365892575,1391933225327,0),
  (368273975,2228090393327,0), (369967500,835608529639,1), (370647900,2783220147514,1), (373036775,666828181202,1), (375750900,2839212815014,0), (377622000,919597530889,1),
  (382725000,975590198389,1), (386134475,2032116057077,1), (390379500,1059579199639,0), (401265900,3119176152514,0), (403994975,1836141720827,0), (406368900,3175168820014,1),
  (419126400,81573940639,0), (421855475,1640167384577,0), (426100500,1451527872139,0), (426618275,78905172452,1), (433414800,2178499338514,1), (437334575,608035880327,0),
  (438517800,2234492006014,1), (439538400,305544610639,1), (439715975,1444193048327,1), (443961000,1647502208389,1), (444478775,3116507384327,1), (444641400,361537278139,1),
  (455195075,412061544077,1), (457576475,1248218712077,1), (462339275,2920533048077,1), (464032800,2514455343514,0), (473055575,216087207827,1), (475436975,1052244375827,0),
  (477130500,2011454547139,0), (480199775,2724558711827,1), (482233500,2067447214639,1), (482913900,781482284389,0), (484444800,2738426013514,1), (493119900,893467619389,1),
  (493297475,856270039577,1), (498060275,2528584375577,0), (512511300,3046385684764,1), (513531900,1117438289389,0), (523737900,1229423624389,0), (526289400,1257419958139,1),
  (526637075,2861740747202,1), (529018475,464321367077,1), (530712000,2599377555889,0), (531392400,1313412625639,0), (533781275,2136635703077,1), (538026300,92772474139,1),
  (538366500,2683366557139,1), (544497575,2665766410952,0), (545680800,176761475389,1), (562010400,1649368630639,0), (564739475,72372694577,1), (567113400,1705361298139,0),
  (568984500,3019322562139,1), (569664900,1733357631889,0), (571195800,456724812889,1), (582599975,3109974906452,1), (586845000,3215296898389,1), (587362775,1548712694327,1),
  (589396500,9716684014,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (3233576548125, 16560232264, [
  (5103000,72552899764,0), (17860500,212534568514,0), (30618000,352516237264,1), (53581500,604483241014,1), (54099275,782235290327,1), (71959775,586260954077,0),
  (73993500,828453911014,0), (89820275,390286617827,0), (104611500,1164409916014,1), (107680775,194312281577,0), (140332500,1556358588514,0), (142884000,1584354922264,1),
  (155641500,1724336591014,1), (165847500,1836321926014,1), (179122775,2643991484702,1), (191362500,2116285263514,0), (196465500,2172277931014,1), (209223000,2312259599764,1),
  (214843775,2252042812202,1), (247495500,2732204606014,1), (250564775,1860094139702,0), (268425275,1664119803452,0), (273010500,3012167943514,0), (286285775,1468145467202,1),
  (303628500,114547400389,1), (304146275,1272171130952,1), (322006775,1076196794702,0), (339349500,506496072889,0), (339867275,880222458452,0), (352107000,646477741639,1),
  (357727775,684248122202,0), (375588275,488273785952,0), (393448775,292299449702,1), (395482500,1122415415389,0), (426100500,1458371420389,1), (428652000,1486367754139,0),
  (429169775,3133927325327,0), (433755000,1542360421639,0), (459270000,1822323759139,1), (464373000,1878316426639,0), (464890775,2741978652827,0), (477130500,2018298095389,0),
  (482751275,2546004316577,1), (500611775,2350029980327,0), (502645500,2298261432889,1), (512851500,2410246767889,1), (515403000,2438243101639,0), (518472275,2154055644077,0),
  (536332775,1958081307827,0), (554193275,1762106971577,0), (572053775,1566132635327,1), (589396500,16560232264,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (3233576548125, 37524207211, [
  (16669800,2082189782086,1), (20241900,1827423144961,0), (22630775,564116117723,1), (30285275,2495863146473,0), (35388275,550117950848,1), (37939775,1194033627098,1),
  (38102400,553589959336,0), (44233475,1704500112473,1), (49336475,2992331464973,1), (51887975,402670593098,0), (52390800,2768099958961,1), (53581500,2683177746586,1),
  (55962900,2513333321836,0), (56990975,1690501945598,0), (67196975,1032588102473,1), (71442000,1409344560961,1), (73823400,1239500136211,1), (76212275,1152039126473,1),
  (81315275,2439870478973,1), (84377075,3212569290473,1), (89302500,135511375336,0), (91521275,1781956635848,1), (91683900,3199243498711,1), (94072775,2425872312098,1),
  (99175775,480127116473,1), (100366475,2936338797473,0), (102917975,346677925598,0), (104789075,1896741604223,0), (105469475,990593601848,1), (105972300,2180176950211,0),
  (107163000,2095254737836,0), (109544400,1925410313086,0), (112443575,594912084848,0), (120778475,1620511111223,1), (123832800,906343764586,1), (127404900,651577127461,1),
  (142884000,2781164914711,1), (145265400,2611320489961,0), (150716075,552917584223,1), (158370575,2484664612973,1), (159050975,1578516610598,0), (159553800,1592253941461,1),
  (160744500,1507331729086,1), (177414300,318420755836,0), (178605000,233498543461,1), (180986400,63654118711,0), (191029775,1026055624598,0), (195274800,2278164118336,1),
  (196132775,2313886977098,0), (196465500,2193241905961,1), (206338775,1655973133973,0), (213135300,1004330932711,1), (214326000,919408720336,0), (216707400,749564295586,1),
  (217055075,1126842426098,1), (227261075,468928582973,0), (227941475,2796357128723,1), (232186500,2879152082836,0), (234567900,2709307658086,1), (245801975,836613766223,0),
  (249714275,2901809985848,0), (252265775,312149113973,0), (254817275,956064790223,0), (259920275,2243896142723,1), (265533575,426934082348,1), (267907500,331485711586,1),
  (270636575,1714765434848,1), (275229275,2873813652098,0), (281522975,150703589348,0), (284577300,2376151286461,1), (285768000,2291229074086,0), (288149400,2121384649336,0),
  (296831975,780621098723,0), (299383475,1424536774973,1), (302437800,1102318100836,1), (306009900,847551463711,0), (308398775,1543987798973,0), (313501775,2831819151473,0),
  (321489000,2977139250961,0), (323707775,2173905308348,0), (323870400,2807294826211,1), (326769575,2946604119848,1), (338158800,1788228277711,1), (341730900,1533461640586,0),
  (344630075,986860757348,0), (347181575,1630776433598,0), (350413475,1368544107473,1), (357210000,429472879711,0), (359591400,259628454961,1), (375070500,2389216242211,0),
  (382392275,816083121473,0), (388005575,2232697609223,0), (392598275,158169278348,1), (392931000,1115383056586,1), (395312400,945538631836,0), (398211575,1574783766098,1),
  (400763075,2218699442348,1), (405866075,272954246723,0), (419303975,2586384625598,1), (421855475,3230300301848,1), (428652000,1801293233461,0), (430870775,116174777723,0),
  (445321800,612382260211,0), (448893900,357615623086,0), (451282775,2033923639598,1), (454344575,2806622451098,0), (464373000,2487203410336,0), (466754400,2317358985586,1),
  (472885475,3174307634348,0), (475436975,584646762473,0), (480539975,1872478114973,1), (481042800,1298292437086,0), (482233500,1213370224711,0), (489555275,1991929138973,0),
  (499761275,1334015295848,0), (500094000,3173113587211,1), (502475400,3003269162461,1), (504864275,2621846648348,1), (505374575,2750629783598,1), (507926075,160968911723,0),
  (509967275,676101452723,1), (512518775,1320017128973,0), (513709475,542652261848,1), (516763800,1984202613961,0), (521363975,2474399290598,1), (526466975,528654094973,1),
  (529018475,1172569771223,1), (531569975,1816485447473,1), (534121475,2460401123723,0), (538196400,455602791211,1), (539224475,514655928098,1), (552484800,2670112790836,1),
  (553342775,1921938304598,1), (553675500,2585190578461,0), (556056900,2415346153711,1), (558445775,3209769657098,1), (566610575,2036723272973,0), (570345300,1396279605211,0),
  (571203275,3195771490223,0), (571536000,1311357392836,0), (582599975,1760492779973,0), (585151475,2404408456223,1), (587702975,3048324132473,1), (588205800,122446419586,1),
  (589396500,37524207211,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (3233576548125, 85429044961, [
  (8342375,2371434996473,0), (17860500,2045172407461,1), (26202875,411691633973,0), (53581500,2731082584336,1), (61923875,2959358005223,0), (71442000,1457249398711,0),
  (79784375,999614642723,0), (82335875,1643530318973,0), (84887375,2287445995223,0), (87438875,2931361671473,0), (89302500,183416213086,0), (107163000,2143159575586,0),
  (125023500,869326389961,0), (133365875,1587537651473,0), (135917375,2231453327723,0), (142884000,2829069752461,0), (143571875,929623808348,0), (146123375,1573539484598,0),
  (160744500,1555236566836,1), (178605000,281403381211,0), (186947375,2175460660223,1), (189498875,2819376336473,0), (192050375,229715464598,0), (197153375,1517546817098,1),
  (214326000,967313558086,0), (240528875,2763383668973,1), (243080375,173722797098,0), (245631875,817638473348,0), (248183375,1461554149598,0), (250047000,1653223734961,1),
  (258389375,803640306473,1), (267907500,379390549336,0), (285768000,2339133911836,1), (301764875,2049477158348,1), (303628500,1065300726211,1), (304316375,2693392834598,0),
  (311970875,1391563315223,0), (321489000,3025044088711,1), (322176875,733649472098,1), (357210000,477377717461,0), (357897875,47739295223,1), (360449375,691654971473,1),
  (365552375,1979486323973,0), (373206875,677656804598,0), (375070500,2437121079961,0), (383412875,19742961473,0), (392931000,1163287894336,1), (410791500,3123031256836,0),
  (419133875,2567409332723,1), (428652000,1849198071211,0), (429339875,1909495489598,0), (431891375,2553411165848,1), (464373000,2535108248086,0), (485472875,3141334174598,1),
  (490575875,1195588978973,1), (500094000,3221018424961,1), (517954500,1947185239336,0), (536502875,3085341507098,1), (539054375,495680635223,1), (544157375,1783511987723,1),
  (553675500,2633095416211,1), (571536000,1359262230586,0), (589396500,85429044961,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (14012165041875, 22622937734, [
  (3402000,83281660859,1), (8172275,4105710367912,1), (11574275,6046789507912,0), (13275275,7017329077912,0), (13608000,265257830234,1), (14976275,7987868647912,0),
  (19561500,10880534377109,0), (20079275,10899487357912,0), (26365500,11001851823359,1), (26883275,769480596037,1), (27216000,507892722734,0), (29434775,2225289951037,1),
  (32836775,4166369091037,0), (43375500,11305145438984,0), (45076500,4329392279609,1), (48478500,4390051002734,0), (49846775,13871764791037,0), (53581500,11487121608359,0),
  (56133000,8029574390234,0), (61236000,1114479953984,1), (61753775,6653376739162,0), (62086500,4632685895234,0), (65155775,8594455879162,1), (66339000,8211550559609,1),
  (67189500,11729756500859,1), (79947000,8454185452109,0), (84717275,5743495892287,1), (86418275,6714035462287,1), (92704500,5178614403359,0), (98658000,1781725908359,0),
  (100026275,466186980412,0), (108864000,1963702077734,0), (109381775,5804154615412,0), (109714500,5481908018984,0), (112783775,7745233755412,1), (116185775,9686312895412,1),
  (117886775,10656852465412,1), (125023500,12760954793984,1), (132678000,2388313139609,1), (133195775,5379543553537,1), (138298775,8291162263537,0), (139999775,9261701833537,0),
  (145102775,12173320543537,1), (146286000,2630948032109,1), (151056275,1558043996662,1), (152239500,13246224578984,1), (156159275,4469662706662,1), (157860275,5440202276662,1),
  (166365275,10292900126662,0), (169767275,12233979266662,0), (170100000,3055559093984,0), (171468275,13204518836662,1), (178605000,10213288422734,1), (180306000,3237535263359,1),
  (186259500,13852811810234,1), (191362500,6937717373984,0), (192730775,11324098419787,1), (196465500,22622937734,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (14012165041875, 55064492878, [
  (5103000,12975372518503,1), (5620775,9240505985954,0), (5790875,4339281157454,0), (16677275,12940688096579,1), (16847375,8039463268079,1), (19561500,5211055958503,0),
  (24331775,2568046442204,0), (31468500,12004832948503,1), (32836775,9725775770954,1), (33006875,4824550942454,1), (34707875,11860962824954,1), (35388275,6268228552829,1),
  (35558375,1367003724329,1), (37422000,1389556401628,0), (37939775,2810681334704,1), (38109875,11921621548079,0), (39123000,10367047424128,0), (41674500,9821118916003,0),
  (47628000,13218007411003,1), (48315875,12103597717454,0), (48478500,3694587880378,0), (50697275,13547275327829,0), (50867375,8646050499329,0), (51030000,3148659372253,0),
  (53418875,5188503281204,1), (54269375,8706709222454,0), (55800275,6632180891579,1), (58684500,1510873847878,1), (59202275,6692839614704,0), (59372375,1791614786204,0),
  (60385500,10488364870378,0), (61073375,8828026668704,1), (61753775,3235292396579,0), (64475375,8888685391829,0), (64638000,4907762342878,1), (66339000,13885253365378,1),
  (68890500,13339324857253,0), (70591500,8304650837878,0), (73993500,12247467841003,1), (77062775,10514339171579,1), (79614275,7056791953454,1), (82335875,12710184948704,0),
  (84199500,10063753808503,0), (85737875,12770843671829,1), (86751000,9517825300378,0), (87601500,14006570811628,1), (88119275,202356240329,1), (94405500,7880039776003,1),
  (95773775,3841879627829,0), (99508500,6788182759753,0), (101727275,444991132829,0), (101897375,9555931346204,1), (102060000,6242254251628,1), (103598375,2580178186829,1),
  (104611500,5696325743503,1), (105462000,10185071254753,0), (106149875,13134796010579,0), (106312500,661651724128,0), (109551875,13195454733704,0), (109714500,4604468727253,0),
  (113967000,13036031241628,0), (114654875,6280360297454,0), (115335275,687626025329,1), (117369000,2966683202878,1), (119757875,13377430903079,0), (119920500,2420754694753,1),
  (124173000,10852317209128,1), (124690775,11363561295329,0), (124860875,6462336466829,0), (125023500,1328897678503,1), (125711375,9980542408079,0), (127412375,3004789248704,1),
  (130977000,4725786173503,1), (135229500,13157348687878,1), (135917375,10162518577454,1), (136080000,3633929157253,1), (141183000,2542072141003,0), (141870875,6765630082454,1),
  (143571875,13802041964954,1), (144585000,6484889144128,1), (145435500,10973634655378,0), (149355275,1294213256579,0), (153090000,9335849131003,1), (154791000,4301175111628,0),
  (159043500,12732737626003,1), (162445500,2663389587253,1), (166698000,11094952101628,1), (167215775,5115712813454,0), (168236375,3732693926204,0), (170950500,5514349574128,0),
  (173339375,10829764531829,1), (174352500,9457166577253,0), (175720775,12273442142204,0), (176904000,8911238069128,1), (178605000,3876564049753,0), (180993875,457122877454,0),
  (184558500,7273452544753,0), (190512000,10670341039753,1), (191199875,639099046829,0), (192213000,5635667020378,0), (193751375,11193716870579,1), (194764500,5089738512253,1),
  (196465500,55064492878,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (14012165041875, 64410058109, [
  (7654500,3703933445609,0), (8342375,2737519168537,0), (8505000,7222139386859,0), (10043375,3708058738537,0), (10206000,246386227484,0), (11056500,3764592168734,1),
  (11744375,4678598308537,0), (13608000,307044950609,1), (21950375,10501835728537,1), (26365500,11043638943734,0), (28917000,7586091725609,0), (29767500,11104297666859,1),
  (33857375,3283447676662,1), (35558375,4253987246662,1), (37422000,731656012484,0), (51717875,13474113161662,0), (52731000,8010702787484,1), (53581500,11528908728734,0),
  (55119875,1403027259787,1), (55282500,4553155569359,1), (56820875,2373566829787,0), (58521875,3344106399787,0), (61236000,1156267074359,1), (63624875,6255725109787,0),
  (65325875,7226264679787,1), (79947000,8495972572484,0), (81485375,2434225552912,1), (83186375,3404765122912,0), (85050000,1580878136234,0), (86588375,5345844262912,0),
  (87601500,12135495959984,1), (91003500,12196154683109,0), (93392375,9228002542912,1), (98658000,1823513028734,1), (103598375,1039074921037,0), (105299375,2009614491037,0),
  (106312500,5463036416234,1), (108701375,3950693631037,0), (108864000,2005489198109,1), (112103375,5891772771037,0), (114817500,12620765744984,1), (115505375,7832851911037,0),
  (116518500,5645012585609,1), (117206375,8803391481037,1), (117369000,9163218526859,0), (119070000,2187465367484,1), (123159875,12200279976037,1), (124860875,13170819546037,0),
  (125023500,12802741914359,0), (126561875,129194074162,0), (128262875,1099733644162,0), (129963875,2070273214162,1), (132678000,2430100259984,0), (133365875,4011352354162,1),
  (135066875,4981891924162,0), (136080000,2490758983109,0), (138631500,13045376806859,0), (146973875,11775668914162,1), (151389000,9769805758109,0), (153940500,6312258539984,0),
  (156492000,2854711321859,0), (159894000,2915370044984,0), (162445500,13469987868734,0), (164834375,7954169357287,1), (170100000,3097346214359,0), (176741375,735781305412,1),
  (178442375,1706320875412,0), (180143375,2676860445412,1), (181844375,3647400015412,0), (186259500,13894598930609,0), (188811000,10437051712484,1), (190349375,8500097865412,1),
  (193751375,10441177005412,0), (196465500,64410058109,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (14012165041875, 110241093359, [
  (517775,2542063282912,0), (1530900,12047877804359,0), (3402000,170899816484,0), (4770275,4968412207912,0), (5953500,10725517640234,1), (7484400,8650989309359,1),
  (8172275,6909491347912,1), (9185400,1675236149984,1), (11574275,8850570487912,0), (14125775,10306379842912,1), (16677275,11762189197912,0), (18378275,12732728767912,0),
  (20079275,13703268337912,1), (21262500,3992399373359,1), (23481275,1632182436037,1), (23814000,534852155234,0), (31986275,6484880286037,1), (32319000,7692581483984,0),
  (33849900,5618053153109,0), (38790275,10367038566037,0), (38952900,12715123758734,0), (39973500,11332104871484,0), (40491275,11337578136037,0), (45594275,237031804162,0),
  (45927000,7935216376484,0), (46607400,2342482104359,0), (47295275,1207571374162,0), (48996275,2178110944162,1), (49846775,2663380729162,0), (55800275,6060269224162,0),
  (56813400,2524458273734,1), (57501275,7030808794162,1), (59364900,13079076097484,1), (59535000,8177851268984,0), (65155775,11398236859162,1), (67869900,6224640384359,1),
  (68890500,4841621497109,1), (71959775,1268230097287,1), (73660775,2238769667287,0), (77062775,4179848807287,1), (78926400,9924822494984,0), (83016275,7576737302287,0),
  (89820275,11458895582287,0), (93555000,8784438500234,0), (94923275,358349250412,1), (95085900,6709910169359,1), (96786900,13746322051859,0), (97637400,3252362951234,0),
  (100188900,13806980774984,0), (103428275,5211047100412,1), (105129275,6181586670412,0), (108531275,8122665810412,1), (110394900,13988956944359,0), (111415500,12605938057109,0),
  (111933275,10063744950412,1), (112946400,10531409726234,0), (115335275,12004824090412,0), (115497900,7073862508109,0), (116348400,10592068449359,0), (118737275,13945903230412,0),
  (119920500,5751502343984,0), (120438275,904277758537,1), (121451400,3676974013109,0), (122989775,2360087113537,0), (123152400,10713385895609,0), (126554400,10774044618734,1),
  (128092775,5271705823537,1), (129793775,6242245393537,0), (141700775,13036022383537,1), (143401775,14006561953537,0), (144414900,583379133734,1), (146286000,2718566187734,0),
  (146803775,1935476051662,0), (147816900,644037856859,1), (148504775,2906015621662,0), (155308775,6788173901662,0), (157342500,6418748298359,0), (158710775,8729253041662,1),
  (163976400,11441290573109,0), (164997000,10058271685859,0), (165677400,4465537413734,1), (166365275,13096681106662,0), (168228900,1007990195609,1), (170617775,1510864989787,1),
  (171630900,1068648918734,1), (173169275,2966674344787,0), (173502000,3203835972734,0), (174019775,3451944129787,0), (176053500,13758453796484,0), (176733900,8165719524359,0),
  (178605000,10300906578359,0), (181674275,7819372194787,1), (181836900,1250625088109,0), (186777275,10730990904787,0), (186939900,8347695693734,0), (187790400,11865901634984,1),
  (188478275,11701530474787,1), (189491400,4890148475609,1), (190179275,12672070044787,1), (191362500,7025335529609,1), (191880275,13642609614787,1), (195282275,1571523712912,1),
  (196465500,110241093359,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (14012165041875, 126416752859, [
  (857975,11661091326037,0), (2551500,10681034576609,1), (18711000,7466122250984,1), (19561500,10984328192234,0), (26372975,12207019834162,0), (29774975,135933932287,1),
  (36578975,4018092212287,0), (37422000,793662707234,0), (38272500,4311868648484,0), (43375500,11408939254109,1), (44233475,8385520277287,1), (51037475,12267678557287,0),
  (53581500,11590915423484,1), (54439475,196592655412,0), (56133000,8133368205359,1), (59542475,3108211365412,0), (61236000,1218273769109,0), (61243475,4078750935412,1),
  (69741000,8376003097859,1), (72292500,4918455879734,1), (74851475,11843067495412,1), (80804975,1227790948537,1), (85050000,1642884830984,1), (90153000,8739955436609,1),
  (91003500,12258161377859,1), (91010975,7051028368537,0), (92711975,8021567938537,0), (97814975,10933186648537,0), (101216975,12874265788537,0), (104618975,803179886662,1),
  (107163000,9043249052234,1), (108020975,2744259026662,0), (109714500,5585701834109,1), (111415500,12622113716609,1), (114817500,12682772439734,1), (114824975,6626417306662,1),
  (116525975,7596956876662,1), (119077475,9052766231662,0), (119920500,5767678003484,0), (122479475,10993845371662,0), (125023500,12864748609109,1), (125874000,2370789508484,1),
  (125881475,12934924511662,1), (127575000,9407201390984,0), (132678000,2492106954734,1), (143734500,6192289065359,1), (146293475,10569234309787,0), (151396475,13480853019787,0),
  (154798475,1409767117912,0), (156492000,2916718016609,0), (162445500,13531994563484,0), (164153975,6747734752912,1), (164997000,10074447345359,1), (172658975,11600432602912,0),
  (176060975,13541511742912,0), (179462975,1470425841037,0), (181156500,6859535019734,1), (184565975,4382044551037,0), (187967975,6323123691037,1), (191362500,7041511189109,0),
  (192213000,10559717130359,1), (196465500,126416752859,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (14012165041875, 378577682878, [
  (1701000,9356068705378,1), (1708475,6211613744579,1), (5953500,3775466177878,0), (12764975,9911795855204,1), (16159500,1591752145378,0), (17860500,10569243167878,1),
  (25522475,6636224806454,0), (31475975,3239336311454,1), (34020000,11782417630378,1), (34027475,13793954135204,1), (35721000,6747743611003,0), (37422000,1713069591628,0),
  (39123000,10690560614128,1), (41674500,10144632106003,1), (47628000,13541520601003,0), (49329000,8506846581628,0), (50186975,10579041809579,0), (55282500,11903735076628,0),
  (59535000,6323132549128,0), (60392975,10761017978954,0), (61243475,267058878329,1), (65488500,9720021044128,1), (65495975,3845923542704,0), (67189500,4685347024753,0),
  (68047475,388376324579,1), (73143000,8082235519753,0), (74844000,3047561500378,1), (84206975,11185629040829,0), (85057475,691669940204,1), (91003500,4260735962878,0),
  (92704500,13238226985378,0), (102917975,4513169497079,1), (103768475,8031375438329,1), (108871475,1116281002079,0), (110565000,9416727428503,0), (113967000,13359544431628,0),
  (119077475,1298257171454,1), (121628975,11852874995204,1), (126731975,4937780558954,0), (135236975,12095509887704,0), (137781000,12934933369753,0), (137788475,8637962669579,0),
  (141183000,2865585331003,0), (150545975,5362391620829,1), (155648975,12459462226454,0), (156499475,1965503125829,1), (159043500,13056250816003,0), (172651500,803188744753,0),
  (172658975,12762755842079,1), (173502000,5291934256003,1), (175210475,9305208623954,1), (176904000,9234751259128,1), (176911475,2329455464579,1), (178605000,4200077239753,1),
  (180313475,2390114187704,0), (184558500,7596965734753,1), (185416475,9487184793329,0), (190519475,2572090357079,1), (191369975,6090296298329,1), (193070975,13126708180829,1),
  (194764500,5413251702253,0), (196465500,378577682878,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (14012165041875, 412276973503, [
  (1538375,12191215873079,0), (9192875,1818574218704,1), (10043375,5336780159954,0), (11744375,12373192042454,0), (11907000,7206053963503,1), (12594875,1879232941829,1),
  (15146375,12433850765579,0), (16159500,1625451436003,0), (27903875,9158279716829,0), (30455375,5700732498704,1), (31305875,9218938439954,1), (31468500,12362045429128,0),
  (35721000,6781442901628,0), (38960375,12858461827454,0), (45927000,4597728869128,0), (47628000,13575219891628,1), (49329000,8540545872253,0), (54269375,6125343560579,1),
  (55119875,9643549501829,1), (56820875,2667796342454,1), (62774375,13283072889329,0), (65488500,9753720334753,0), (68890500,13696537337878,1), (71442000,13150608829753,0),
  (73143000,8115934810378,0), (81485375,6610613345579,1), (86588375,13707683951204,0), (86751000,9875037781003,0), (88452000,4840363761628,1), (89139875,10250136733079,1),
  (92541875,10310795456204,1), (100196375,13950318843704,1), (102060000,6599466732253,1), (102910500,11088212243503,1), (106312500,1018864204753,1), (107850875,3577677189329,1),
  (108013500,9996355227253,0), (110402375,120129971204,0), (113967000,13393243722253,1), (116355875,10735406518079,0), (118056875,3759653358704,1), (118907375,7277859299954,0),
  (119920500,2777967175378,0), (120608375,302106140579,0), (122472000,2232038667253,1), (124173000,11209529689753,1), (125874000,6174855670378,1), (126561875,10917382687454,0),
  (131827500,9571744165378,0), (134216375,544741033079,1), (137618375,605399756204,0), (137781000,12968632660378,0), (140169875,11160017579954,1), (142033500,7388030132878,1),
  (143734500,2353356113503,1), (149688000,5750244608503,0), (152927375,7884446531204,1), (155478875,4426899313079,1), (155641500,9147133103503,0), (158030375,969352094954,1),
  (161432375,1030010818079,1), (161595000,12544021598503,0), (163983875,11584628641829,0), (167548500,1928745051628,0), (170950500,5871562054753,0), (171638375,1211986987454,1),
  (176904000,9268450549753,0), (179455500,8722522041628,1), (187797875,12009239703704,1), (190349375,8551692485579,0), (190512000,11027553520378,1), (191362500,1504133989753,0),
  (194764500,5446950992878,1), (196465500,412276973503,0)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (14012165041875, 850367751628, [
  (2218775,6605221459079,1), (3402000,4793184754753,0), (5953500,4247256246628,1), (12424775,6787197628454,0), (13608000,2609470722253,1), (17860500,11041033236628,0),
  (18378275,3390309133454,0), (21262500,971685197878,0), (25182275,3511626579704,1), (26032775,7029832520954,1), (31468500,12800136207253,1), (39123000,11162350682878,0),
  (42192275,3814920195329,0), (43893275,10851332077829,1), (47295275,10911990800954,0), (52398275,3996896364704,1), (54949775,539349146579,1), (56983500,7340851126003,0),
  (60052775,7636419752204,0), (60903275,11154625693454,0), (65155775,721325315954,0), (66006275,4239531257204,0), (73993500,13042771099753,0), (78763775,963960208454,1),
  (85900500,5824383047878,0), (91521275,11700554201579,0), (91854000,9221271542878,0), (93555000,4186597523503,0), (97474775,8303665706579,1), (105462000,10980374513503,1),
  (107680775,8485641875954,0), (108531275,12003847817204,0), (109714500,5399771986003,0), (121621500,12193548976003,0), (123840275,5270729550329,1), (125023500,2124200937253,1),
  (127575000,1578272429128,1), (130977000,5521089432253,1), (131494775,8910252937829,1), (136930500,8917977927253,0), (141183000,3337375399753,0), (145102775,9152887830329,1),
  (145435500,11768937914128,0), (147136500,6734263894753,0), (151056275,5755999335329,0), (157342500,4550549862253,0), (166698000,11890255360378,0), (168916775,9577498892204,1),
  (172651500,1274978813503,0), (174352500,10252469836003,0), (177421775,2723063179079,0), (179122775,9759475061579,0), (182857500,13103429822878,1), (184558500,8068755803503,1),
  (185076275,6362586566579,0), (190179275,13459657172204,0), (195282275,6544562735954,1), (196465500,850367751628,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (25221897075375, 35276972053, [
  (1701000,20040523858678,1), (3061800,15867203707678,1), (7832075,3303448773104,1), (10213475,21816491070854,0), (10893875,5487162805604,0), (13778100,8224204593928,0),
  (13955675,7670876838104,1), (16839900,24056131329553,0), (17867975,2053879076729,0), (18540900,18839481140803,1), (18548375,10946447886854,0), (20071800,14144495970928,1),
  (23133600,4754525631178,1), (26202875,16405732968104,0), (29264675,18589447000604,1), (33679800,22855088611678,1), (35210700,18160103441803,1), (39300575,17339877304229,0),
  (39980975,1010549038979,1), (42362375,19523591336729,1), (44573675,4286120087729,0), (48988800,1127133988303,0), (50016875,24982876417979,0), (55282500,7047425365303,0),
  (55289975,11929119201479,1), (61406100,13489381761178,1), (62264075,8495835472604,1), (65325875,10679549505104,1), (67359600,20453003175928,0), (73660775,25031403396479,1),
  (78253475,3085077369854,0), (79776900,7593353873428,1), (83696675,23781833700104,1), (88289375,1835507673479,0), (88792200,5167004948428,1), (88969775,10728076483604,0),
  (90323100,472019778553,1), (92024100,20477266665178,0), (93555000,15782281495303,1), (93562475,14003647532354,0), (104278775,21646646646104,0), (105632100,3965962230553,0),
  (106660175,14937791868479,0), (108693900,19797888966178,1), (111925800,9886253607553,0), (111933275,1884034651979,1), (113456700,5191268437678,0), (114314675,20397076949729,1),
  (114995075,4067748684479,1), (120438275,24764505014729,1), (120941100,7459904682553,1), (122472000,2764919512678,0), (122649575,9527033765729,1), (124002900,23291831418178,1),
  (125703900,18075181229428,0), (127234800,13380196059553,0), (130296600,3990225719803,0), (137781000,6258861964678,0), (137958575,20445603928229,0), (139311900,1563876794803,0),
  (142373700,17395803530428,0), (143401775,15920463183104,0), (144082175,24813031993229,0), (146463575,18104177215604,0), (147994475,19196034231854,0), (156151800,362834076928,0),
  (172991700,24383688434428,1), (174522600,19688703264553,1), (177754500,9777067905928,0), (179285400,5082082736053,1), (180143375,16903134497729,0), (180816300,387097566178,1),
  (181674275,17994991513979,0), (184736075,20178705546479,0), (185409000,11524039131928,0), (190009175,7124948329979,0), (194424300,9097690206928,0), (200725475,14767947443729,1),
  (203106875,8059092666104,0), (203787275,16951661476229,0), (206168675,10242806698604,1), (207699575,11334663714854,1), (211441775,22410946557479,1), (213823175,15702091779854,1),
  (217557900,13816938866053,1), (219096275,2648334563354,1), (220619700,4426968526303,0), (222158075,4832048595854,1), (226070375,24436947909854,0), (226573200,11390589941053,0),
  (228104100,6695604771178,1), (232193975,3582478899479,1), (234405275,13566904725854,0), (249536700,16631503619053,1), (249706800,16109838600178,1), (249714275,24485474888354,0),
  (252768600,6719868260428,1), (254299500,2024883090553,0), (255157475,19960334143229,1), (255830400,22551794996053,0), (258219275,22144048175729,0), (260253000,8988504505303,1),
  (266376600,15430460901178,1), (267907500,10735475731303,1), (268085075,12365862007979,0), (270466475,5657007230354,1), (271146875,14549576040479,0), (274201200,16655767108303,0),
  (275739575,17825147089229,1), (278120975,11116292311604,1), (281182775,13300006344104,0), (281685600,18924403353178,1), (281863175,22192575154229,0), (284747400,9534433013428,0),
  (286448400,4317782824678,0), (286455875,246249127604,1), (291041100,15454724390428,0), (296491775,24218576506604,1), (297172175,7889248241354,0), (298525500,17723360635303,1),
  (299553575,1180393463729,0), (301764875,11164819290104,0), (307881000,14253681672553,0), (309411900,9558696502678,0), (313834500,21217303087303,1), (315365400,16522317917428,0),
  (330851975,6688205523479,0), (332205300,15321275199553,0), (333913775,8871919555979,1), (335267100,5931304859803,0), (335444675,9963776572229,1), (336295175,2163064778354,1),
  (336968100,714654671053,0), (338328900,21763231595428,0), (338499000,21241566576553,1), (341560800,11851596236803,1), (349045200,14120232481678,1), (353637900,35276972053,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (25221897075375, 345849634453, [
  (1538375,10434488263679,1), (4600175,12618202296179,0), (9873275,24786342155054,0), (16839900,24366703991953,1), (19901700,14976733652203,0), (19909175,23536772458679,0),
  (26032775,2682303448304,0), (31978800,3160414387453,1), (33687275,8141588529554,0), (35218175,9233445545804,0), (35898575,18126014355929,0), (48818700,1959371669578,0),
  (48988800,1437706650703,1), (50349600,22486283575078,0), (56650775,24519443773304,0), (61923875,11465686556804,0), (75021575,12399830892929,1), (75701975,21292399703054,1),
  (80967600,4252271403703,1), (87268775,21134687022929,1), (88792200,5477577610828,1), (90323100,782592440953,0), (91010975,6989072790179,0), (91854000,21309504346453,0),
  (95603675,10264643838929,0), (101046875,5739503093804,1), (108701375,11198788175054,0), (110912675,21183214001429,1), (116355875,16658073256304,1), (119417675,18841787288804,1),
  (120941100,7770477344953,0), (124002900,23602404080578,1), (127752575,7971744104804,0), (139141800,2396114476078,1), (139999775,16706600234804,0), (143904600,13011391022953,0),
  (152919900,10585042097953,0), (154620900,5368391909203,1), (155308775,2403273321929,0), (156151800,673406739328,1), (158370575,4586987354429,1), (163813775,61846609304,0),
  (165344675,1153703625554,1), (171468275,5521131690554,1), (176053500,15304290757078,0), (177584400,10609305587203,1), (185068800,12877941832078,0), (186599700,8182956662203,1),
  (186777275,16439701853054,1), (194431775,21898986934304,0), (197493575,24082700966804,0), (202766675,11028943750304,1), (203439600,6981913944328,1), (208202400,17597190491203,0),
  (209563200,13423870340203,0), (209733300,12902205321328,0), (212795100,3512234981578,0), (212802575,9779374053929,0), (215864375,11963088086429,1), (217395275,13054945102679,0),
  (221810400,1085886056578,1), (224872200,16917812792203,1), (225042300,16396147773328,1), (229635000,2311192263703,0), (235766075,935332222304,0), (236446475,9827901032429,1),
  (239508275,12011615064929,1), (241712100,15716770074328,0), (244944000,5805134715703,1), (249536700,16942076281453,0), (251067600,12247091111578,1), (257021100,19210712526328,0),
  (261783900,4604091997828,1), (261791375,19496901498554,0), (269445875,24956186579804,0), (275391900,13314684638578,1), (281685600,19234976015578,0), (290878475,15020287731929,0),
  (299213375,4150244547929,1), (300056400,13338948127828,0), (303806075,7425815596679,1), (307540800,15607584372703,1), (309249275,2900674851554,0), (311460575,12885100677929,0),
  (313664400,22049540768578,1), (321489000,23274846975703,1), (324558275,13819245014054,1), (325238675,22711813824179,0), (327442500,5016571315078,0), (332205300,15631847861953,0),
  (332893175,2949201830054,1), (336798000,1546892352328,0), (338328900,22073804257828,0), (347344200,19647455332828,1), (347521775,4975203182429,1), (348202175,13867771992554,0),
  (350406000,10257484993078,0), (353637900,345849634453,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (25221897075375, 416213753278, [
  (1530900,20943125658778,0), (12084575,16844902123529,0), (16677275,20120473172279,1), (16839900,24437068110778,1), (18370800,19742082940903,0), (22963500,5657127431278,1),
  (45764375,15643859405654,0), (48826175,17827573438154,0), (55112400,7950027165403,1), (68727875,6799817574029,1), (76545000,17885926013278,1), (79444175,14442816687779,0),
  (91854000,21379868465278,0), (100876775,4506917839904,0), (105469475,7782488888654,1), (108531275,9966202921154,0), (113123975,13241773969904,1), (113286600,6093870237778,1),
  (116185775,15425488002404,1), (128595600,9587812689778,0), (140842800,22471725481528,1), (142211075,8765160203279,0), (145272875,10948874235779,0), (145435500,8386769971903,0),
  (146966400,3691784802028,1), (148497300,24218696707528,0), (162275400,7185727254028,0), (172829075,5380403452904,0), (175890875,7564117485404,1), (179115300,5984684536153,1),
  (180646200,1289699366278,0), (183708000,17121626101903,0), (186607175,15207116599154,1), (194424300,9478626988153,1), (197323475,22850115712904,1), (204977975,3087503718779,1),
  (206508875,4179360735029,1), (209570675,6363074767529,0), (211264200,8277584270278,0), (227941475,19465358962529,0), (237289500,4128527608528,1), (238657775,1886461000904,0),
  (248005800,21707425570153,0), (250904975,10621317130904,0), (252598500,7622470060528,0), (272337575,685418283029,0), (283053875,8328417396779,1), (289340100,21052311360403,1),
  (306017375,24706272640529,1), (306180000,19851268642528,0), (307710900,15156283472653,0), (309079175,1668089597654,0), (319958100,2818299189028,0), (321489000,23345211094528,0),
  (323019900,18650225924653,1), (324388175,12586659760154,0), (335104475,20229658873904,1), (336635375,21321515890154,1), (338328900,22144168376653,1), (339859800,17449183206778,1),
  (347351675,3742617928529,1), (353637900,416213753278,0)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (42036495125625, 34004046728, [
  (3409475,8384806870129,1), (5443200,23678774320853,1), (5960975,26764399977004,1), (8512475,3107497958254,1), (11063975,21487091065129,1), (11226600,35664938010353,0),
  (13615475,39866684172004,1), (15479100,37060088642228,1), (18881100,4547013047228,1), (20752200,3479419520228,0), (23133600,5942163679103,1), (23821475,29312066348254,0),
  (25004700,4874570152103,0), (26372975,5655164329504,0), (26535600,15465583209728,0), (31475975,377855417629,1), (36578975,37137041631379,1), (38272500,12590359733603,0),
  (38442600,27779304004103,0), (40313700,26711710477103,0), (41681975,31859732719504,1), (41844600,37302723534728,0), (45927000,23508929896103,1), (46097100,38697874166603,0),
  (47968200,37630280639603,0), (51370200,5117205044603,0), (51887975,21305114895754,1), (53581500,34427500058603,1), (59024700,16035775207103,1), (59542475,34407399090754,0),
  (62093975,10750497072004,0), (64645475,29130090178879,1), (67196975,5473188160129,1), (74333700,37872915532103,1), (77402975,36955065462004,0), (79954475,13298163443254,1),
  (82505975,31677756550129,1), (84199500,36065285582978,1), (87608975,26400447638254,0), (90160475,2743545619504,1), (92024100,20136304890353,0), (93895200,19068711363353,1),
  (95263475,39502731833254,1), (97297200,28592130893978,1), (97814975,15845829814504,1), (99508500,15865930782353,1), (99678600,31054875052853,1), (102917975,10568520902629,1),
  (103080600,40578294583478,0), (104951700,39510701056478,1), (105469475,28948114009504,1), (113123975,13903078879,0), (114987600,10855520252228,0), (116858700,9787926725228,1),
  (118226975,36773089292629,0), (118389600,20378939782853,1), (120260700,19311346255853,0), (122472000,6585146144228,0), (123329975,31495780380754,1), (124513200,20706496887728,0),
  (127915200,30229916418353,0), (136087475,39320755663879,1), (141190475,34043446752004,0), (143741975,10386544733254,1), (145605600,12493305776603,0), (147476700,11425712249603,0),
  (149007600,22016725307228,0), (150878700,20949131780228,0), (151396475,23488828928254,1), (153090000,8222931668603,1), (156662100,32935295469728,0), (166705475,7656902192629,1),
  (171808475,2379593280754,0), (173842200,11668347142103,0), (174359975,20759186387629,0), (178094700,13063497773978,1), (181496700,22586917304603,1), (182014475,33861470582629,0),
  (184565975,10204568563879,1), (194934600,3455156030978,0), (197323475,18029543847004,0), (199017000,31697857517978,1), (199187100,4850306662853,0), (202589100,14373726193478,0),
  (212632475,2197617111379,0), (214326000,11498502717353,0), (219769200,35143272991478,0), (220286975,15299901306379,0), (225389975,10022592394504,0), (225552600,5092941555353,1),
  (227941475,28402185501379,1), (229635000,33335643042353,0), (229805100,6488092187228,0), (233207100,16011511717853,1), (239330700,16339068822728,0), (240861600,26930081880353,0),
  (243250475,12570258765754,0), (248516100,37848652042853,0), (250904975,25672542960754,0), (252598500,24054858404228,1), (252768600,39243802674728,1), (253456475,2015640942004,0),
  (254639700,38176209147728,0), (256007975,20395234048879,1), (256170600,6730727079728,1), (258559475,38774827155754,1), (260253000,34973428566728,0), (266213975,9840616225129,0),
  (267907500,3855503603603,1), (268077600,19044447874103,0), (271316975,4563307313254,0), (273350700,27500273877728,0), (273868475,22942900420129,0), (275732100,29963018036603,0),
  (276419975,41322493527004,1), (278971475,17665591508254,1), (279134100,39486437567228,1), (281005200,38418844040228,1), (281522975,36045184615129,0), (283216500,25692643928603,0),
  (283386600,40881588199103,1), (285257700,39813994672103,1), (286788600,8368512604103,0), (288659700,7300919077103,0), (291041100,9763663235978,1), (291728975,25490566791379,0),
  (292912200,8696069708978,0), (294443100,19287082766603,1), (296831975,20213257879504,1), (302097600,30205652929103,0), (304486475,33315542074504,0), (306350100,31600803560978,1),
  (307037975,9658640055754,0), (319277700,8938704601478,1), (319795475,17483615338879,0), (321489000,38248999615478,1), (324898475,12206306427004,0), (326932200,19857274763978,0),
  (329313600,22320018922853,0), (330001475,6928997515129,1), (332552975,25308590622004,1), (334586700,30775844926478,1), (335104475,1651688603254,1), (337655975,20031281710129,1),
  (342241200,41694415088978,0), (344622600,2120664122228,1), (345310475,33133565905129,0), (347861975,9476663886379,1), (348024600,11644083652853,0), (350413475,27856256993254,0),
  (352107000,39886785139853,0), (352964975,4199354974504,0), (355516475,22578948081379,1), (359761500,8768860176728,1), (359931600,23957804447228,0), (361802700,22890210920228,0),
  (365204700,32413630450853,1), (367416000,19687430339228,1), (367586100,34876374609728,0), (369457200,33808781082728,1), (373376975,25126614452629,0), (380513700,12214275650228,0),
  (381031475,38228898647629,1), (383582975,14571996628879,1), (384766200,13609426282103,0), (386134475,32951589735754,1), (390549600,25595589971603,0), (391237475,27674280823879,1),
  (392420700,24527996444603,0), (393951600,35119009502228,0), (395822700,34051415975228,1), (396340475,22396971912004,0), (398891975,40776565018879,1), (403994975,35499256107004,0),
  (405688500,32243786026103,0), (411649475,6565045176379,0), (413513100,16314805333478,0), (418786200,24770631337103,1), (419303975,19667329371379,0), (420997500,12044431225478,1),
  (421167600,27233375495978,0), (423038700,26165781968978,1), (424406975,14390020459504,0), (434612975,3835402635754,1), (436476600,7034020695353,0), (439715975,40594588849504,1),
  (439878600,16557440225978,0), (442267475,16937686830754,1), (444131100,17952590857853,1), (449921975,30039971025754,0), (451785600,28871161020353,1), (452473475,6383069007004,0),
  (455187600,38394580550978,0), (457576475,1105760095129,1), (459270000,24600786912353,0), (462679475,37864946308879,1), (465230975,14208044290129,0), (467094600,8671806219728,1),
  (472885475,27310328485129,0), (474579000,4401432111728,1), (477988475,22033019573254,1), (482403600,30508946544728,1), (487676700,38964772548353,1), (488194475,11478401749504,0),
  (490745975,29857994856379,1), (493297475,6201092837629,1), (495848975,24580685944504,1), (497712600,10309591744103,0), (498400475,923783925754,1), (503503475,37682970139504,1),
  (508606475,32405661227629,0), (511157975,8748759208879,1), (516260975,3471450297004,0), (520506000,27876357961103,0), (520676100,1028807105978,1), (521363975,40230636510754,1),
  (523915475,16573734492004,0), (524078100,10552226636603,0), (531732600,21470796799103,1), (534121475,6019116668254,1), (535815000,7677003160478,0), (535985100,22865947430978,1),
  (539224475,741807756379,0), (541775975,19121400863254,0), (544327475,37500993970129,1), (546878975,13844091951379,0), (547041600,1271441998478,0), (548912700,203848471478,0),
  (549430475,32223685058254,1), (551981975,8566783039504,0), (560819700,12517569265853,0), (562350600,23108582323478,0), (564739475,16391758322629,0), (567290975,34771351429504,0),
  (569842475,11114449410754,1), (572393975,29494042517629,1), (574087500,20233358847353,0), (574257600,35422303117853,1), (574945475,5837140498879,0), (580048475,559831587004,1),
  (581742000,31151929009853,1), (587702975,13662115782004,1), (589396500,34004046728,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (54970801318125, 35344479256, [
  (10206000,29543480251756,0), (10886400,31510689303256,1), (11744375,28912040729783,0), (15146375,13840681061033,1), (16847375,6305001226658,0), (21432600,7031628283381,0),
  (25352375,23597403372908,0), (30455375,990363869783,0), (35721000,48343018364881,0), (41844600,11077098510256,1), (45764375,43110847996658,1), (45927000,22880352819256,0),
  (56813400,54355697643256,0), (62774375,22724850971033,0), (78083375,9874533779783,0), (96794375,36923658237908,0), (102740400,22229904665131,1), (107000375,46680380549783,1),
  (112266000,49770831386131,1), (128595600,42013047304006,1), (139319375,13444066332908,0), (142884000,28353636067381,0), (149525375,23200788644783,1), (158193000,17645038408006,1),
  (159731375,32957510956658,1), (168399000,47153174180506,1), (169937375,42714233268533,0), (173339375,27642873599783,0), (178442375,5035834096658,0), (183545375,37399595911658,1),
  (198854375,24549278720408,0), (199697400,27703187913256,0), (203957375,1942239217283,1), (224532000,44535516974881,0), (225212400,46502726026381,0), (229472375,53819445656033,1),
  (230655600,7269597120256,1), (231173375,46283765821658,0), (235418400,21040060480756,0), (244781375,40969128464783,0), (249884375,18362088961658,1), (254987375,50725850776658,1),
  (255830400,25085530707631,1), (260090375,28118811273533,1), (275562000,27163791883006,1), (292409375,49853298374783,1), (297512375,27246258871658,0), (311283000,20500664450506,0),
  (321326375,31688343826658,1), (321489000,50008800223006,0), (326429375,9081304323533,1), (331532375,41445066138533,0), (332375400,26513343728881,1), (337818600,42251016140881,0),
  (363333600,6079752935881,1), (363851375,8208751921658,0), (367416000,17883007244881,0), (374057375,17965474233533,0), (378302400,49358352068881,0), (384263375,27722196545408,0),
  (387828000,21928477471756,1), (388508400,23895686523256,1), (418283375,41921003812283,0), (418446000,511282153006,1), (433755000,44773485811756,1), (460808375,18441411907283,0),
  (470496600,41061171956506,0), (474416375,13126774550408,0), (474579000,52864426265506,1), (480702600,15598506410881,0), (485465400,29368969771381,0), (494991000,1939095174256,0),
  (495671400,3906304225756,1), (521186400,22705842338881,0), (531392400,52213978111381,0), (540918000,24784103514256,0), (545858375,26453029415408,1), (561167375,13602712224158,0),
  (566270375,45966474039158,1), (576639000,18120976081756,1), (577319400,20088185133256,1), (578177375,48187516516658,0), (588383375,2973437510408,1), (597731400,24133655360131,0),
  (598589375,12730159822283,1), (612197375,7415522465408,0), (622403375,17172244777283,0), (627506375,49536006592283,1), (628349400,2716460041381,1), (642815375,36685689401033,0),
  (653184000,19548789103006,0), (653864400,21515998154506,1), (659307600,37253670566506,0), (659825375,16299692375408,1), (669513600,11791005020881,0), (683802000,53102395102381,1),
  (685340375,13206097496033,1), (688742375,53105539145408,1), (694008000,27639729556756,1), (704214000,2177064011131,0), (709154375,17648182451033,0), (709317000,16931131897381,1),
  (709997400,18898340948881,0), (714257375,50011944266033,1), (719360375,27404904762908,0), (725646600,9173347815256,0), (726164375,52232986743533,1), (731267375,29625947240408,1),
  (739935000,50484737896756,0), (755081375,34068032195408,0), (756264600,42726953814631,0), (760184375,11460992692283,0), (760347000,54530208123631,0), (761027400,1526615857006,0),
  (765287375,43824754507283,1), (771233400,31034751629506,1), (775493375,53581476819158,1), (780596375,30974437316033,0), (785862000,18358944918631,1), (791985600,36063826382131,1),
  (812915375,52708924417283,0), (817160400,53879759969506,0), (821420375,15030525245408,1), (832809600,44154766835881,1), (843015600,18692101290256,0), (867347375,31450374989783,0),
  (874151375,1307655652283,0), (889460375,43428139779158,0), (892862375,28356780110408,1), (919220400,19136309785756,1), (945593375,14633910517283,0), (949838400,52689915785131,1),
  (969407375,19075995472283,1), (969570000,54768176960506,0), (974510375,51439757287283,0), (979613375,28832717784158,1), (985559400,46026788352631,0), (994922375,15982400592908,1),
  (1000025375,48346162407908,0), (1005971400,50072258579506,1), (1010231375,3132083401658,0), (1015497000,22642383982381,0), (1027241375,37716887694158,0), (1052756375,34623292814783,1),
  (1056158375,19551933146033,1), (1057341600,33684138013381,0), (1061261375,51915694961033,1), (1061424000,45487392322381,1), (1081673375,16458338266658,1), (1082516400,51500071600756,1),
  (1098165600,41775078467131,1), (1103786375,28436103056033,1), (1112291375,45728505202283,0), (1113134400,30082876282006,0), (1113992375,38192825367908,1), (1123680600,5603815262131,0),
  (1124198375,47949547679783,1), (1128443400,19374278622631,0), (1138649400,48882414395131,0), (1142909375,20027870819783,0), (1154298600,39157421261506,1), (1164504600,13694755715881,0),
  (1168587000,25498010024881,0), (1169267400,27465219076381,0), (1178793000,35344479256,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (54970801318125, 11563612576756, [
  (8342375,28092370291658,1), (13445375,5485330788533,0), (18548375,37849092603533,1), (23651375,15242053100408,0), (30618000,45117218576131,1), (33857375,24998775412283,1),
  (38960375,2391735909158,0), (51030000,49162688803006,1), (66339000,38454091143631,0), (96957000,17036895824881,0), (107163000,46545031597381,1), (110402375,15717990774158,0),
  (163296000,43927374391756,1), (173502000,18464708846131,1), (181844375,29044245639158,1), (229635000,15847051640506,0), (248183375,10006738689158,1), (253286375,42370500504158,1),
  (258389375,19763461001033,0), (316386000,46783000434256,1), (324728375,725954051033,0), (329831375,33089715866033,0), (352107000,40119873001756,1), (375758375,49509565610408,1),
  (396170375,14052208916033,0), (418446000,12039550250506,0), (452303375,40228780972283,1), (459270000,20130490704256,1), (467612375,27378463781033,1), (472715375,4771424277908,0),
  (533951375,8340956831033,0), (535815000,21558303725506,1), (539054375,40704718646033,0), (549260375,50461440957908,1), (561330000,40357841838631,0), (591948000,18940646519881,1),
  (602154000,48448782292381,1), (610496375,54030973511033,0), (637875000,41785654859881,1), (658287000,45831125086756,1), (668493000,20368459541131,0), (681938375,12386427057908,1),
  (694008000,39167997654256,0), (697247375,54506911184783,1), (714420000,43213467881131,0), (724626000,17750802335506,1), (745038000,21796272562381,0), (753380375,25712681922908,0),
  (758483375,3105642419783,0), (763586375,35469404234783,0), (768689375,12862364731658,1), (780759000,15133145129881,1), (824822375,39038936787908,0), (887922000,50114564150506,1),
  (891161375,20001429837908,0), (901367375,29758152149783,0), (913437000,13943300945506,1), (923643000,43451436718006,1), (954261000,22034241399256,1), (967706375,10720645199783,0),
  (977912375,20477367511658,1), (983015375,52841129326658,1), (988118375,30234089823533,1), (989982000,15371113966756,0), (1020600000,48924719966131,1), (1030806000,23462054420506,0),
  (1046115000,12753456761131,1), (1066527000,16798926988006,1), (1086939000,20844397214881,0), (1097145000,50352532987381,0), (1110590375,37373154929783,0), (1115693375,14766115426658,0),
  (1153278000,47734875781756,1), (1178793000,11563612576756,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (54970801318125, 11923209930256, [
  (20412000,15968680157131,0), (92371775,8155869957908,0), (107680775,50276354084783,0), (112783775,27669314581658,0), (127575000,50950099177756,1), (219429000,41669314539631,1),
  (235255775,34808379687908,0), (245461775,44565101999783,1), (255667775,54321824311658,0), (270459000,24297589447756,1), (285768000,13588991788381,1), (306180000,17634462015256,0),
  (306697775,48134634552908,0), (316903775,2920555546658,0), (322006775,35284317361658,0), (326592000,21679932242131,0), (327109775,12677277858533,1), (392931000,48570410809006,1),
  (403137000,23107745263381,1), (449064000,45952753603381,0), (449581775,19816342964783,1), (475096775,16722748085408,1), (484785000,39289626170881,1), (494991000,13826960625256,1),
  (535815000,21917901079006,0), (536332775,20292280638533,1), (541435775,52656042453533,0), (556744775,39805725262283,1), (581742000,44762909419006,0), (602154000,48808379645881,1),
  (628186775,53131980127283,0), (648081000,16682586667756,0), (684319775,24337750865408,1), (688905000,24773527121506,0), (699628775,11487433674158,1), (714420000,43573065234631,0),
  (724626000,18110399689006,0), (745555775,27907283418533,0), (750658775,5300243915408,1), (755761775,37664005730408,0), (770553000,40955408029006,1), (821583000,23583682937131,0),
  (852718775,47896665716033,0), (857304000,16920555504631,0), (903231000,39765563844631,1), (903748775,41709475957283,0), (913437000,14302898299006,1), (923643000,43811034071506,0),
  (970087775,22671969007283,0), (995602775,19578374127908,1), (1056838775,23147906681033,1), (1076733000,46666660114006,1), (1112971775,49324478737283,0), (1118074775,26717439234158,0),
  (1128280775,36474161546033,0), (1143072000,18586337362756,1), (1163484000,22631807589631,0), (1178793000,11923209930256,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (79402268570625, 70598325514, [
  (857975,38093624253452,1), (1020600,73904396113264,0), (1701000,70192082258014,0), (2041200,68335925330389,0), (2558975,58717590115952,0), (2721600,64623611475139,1),
  (3742200,59055140692264,0), (4259975,79341555978452,0), (5443200,49774356054139,0), (5960975,20563253270327,1), (6123600,46062042198889,0), (7661975,41187219132827,0),
  (7824600,36781257560764,0), (8845200,31212786777889,1), (9525600,27500472922639,1), (11063975,3032882287202,0), (11226600,18219688284514,0), (11907000,14507374429264,0),
  (12764975,23656848149702,1), (12927600,8938903646389,0), (13608000,5226589791139,0), (13948200,3370432863514,1), (14465975,44280814012202,0), (16166975,64904779874702,1),
  (16329600,69779602940764,1), (17867975,6126477166577,1), (19731600,51218033664514,0), (20752200,45649562881639,1), (21269975,47374408891577,1), (21432600,41937249026389,0),
  (22970975,67998374754077,0), (23133600,32656464388264,1), (23814000,28944150533014,1), (24154200,27087993605389,0), (24671975,9220072045952,1), (26372975,29844037908452,1),
  (27556200,8526424329139,0), (28073975,50468003770952,0), (28917000,1101796618639,0), (29774975,71091969633452,1), (29937600,74935594406389,0), (30618000,71223280551139,1),
  (30958200,69367123623514,1), (31475975,12313666925327,1), (31638600,65654809768264,1), (33176975,32937632787827,1), (34360200,50805554347264,1), (34877975,53561598650327,1),
  (35040600,47093240492014,0), (36061200,41524769709139,1), (37762200,32243985071014,1), (38279975,15407261804702,1), (38442600,28531671215764,1), (39463200,22963200432889,0),
  (39980975,36031227667202,1), (40143600,19250886577639,0), (40824000,15538572722389,1), (41681975,56655193529702,1), (42525000,6257788084264,0), (42865200,4401631156639,1),
  (43382975,77279159392202,0), (43545600,689317301389,0), (45083975,18500856684077,1), (46267200,65242330451014,0), (46784975,39124822546577,1), (47628000,57817702740514,0),
  (48485975,59748788409077,1), (48648600,52249231957639,1), (49329000,48536918102389,0), (49669200,46680761174764,1), (50186975,970485700952,0), (50349600,42968447319514,0),
  (51887975,21594451563452,0), (52050600,33687662681389,1), (53751600,24406878043264,1), (54432000,20694564188014,1), (55452600,15126093405139,0), (56473200,9557622622264,1),
  (56990975,4064080580327,1), (57153600,5845308767014,1), (58854600,75966792699514,0), (59535000,72254478844264,0), (60392975,45312012305327,0), (61236000,62973694206139,0),
  (61576200,61117537278514,1), (62093975,65935978167827,0), (62256600,57405223423264,0), (62937000,53692909568014,1), (63277200,51836752640389,0), (63794975,7157675459702,1),
  (65495975,27781641322202,0), (67196975,48405607184702,0), (67359600,29562869508889,1), (68897975,69029573047202,1), (69060600,20282084870764,0), (70598975,10251270339077,0),
  (70761600,11001300232639,0), (71782200,5432829449764,0), (72299975,30875236201577,0), (73483200,75554313382264,0), (74000975,51499202064077,1), (75184200,66273528744139,1),
  (75701975,72123167926577,0), (75864600,62561214888889,1), (77402975,13344865218452,1), (77565600,53280430250764,0), (78246000,49568116395514,1), (79266600,43999645612639,0),
  (80804975,54592796943452,0), (82505975,75216762805952,1), (84206975,16438460097827,1), (85390200,10588820915389,1), (85907975,37062425960327,1), (86070600,6876507060139,1),
  (87091200,1308036277264,0), (87608975,57686391822827,1), (88452000,73285677137389,0), (88792200,71429520209764,0), (89309975,78310357685327,0), (89472600,67717206354514,0),
  (90153000,64004892499264,0), (91010975,19532054977202,0), (91173600,58436421716389,0), (92194200,52867950933514,1), (92711975,40156020839702,1), (93895200,43587166295389,0),
  (96113975,2001683994077,0), (96957000,26881753946764,1), (97814975,22625649856577,0), (97977600,21313283163889,1), (98658000,17600969308639,0), (99515975,43249615719077,0),
  (99678600,12032498525764,1), (101216975,63873581581577,0), (101379600,2751713887639,1), (102060000,78441668603014,1), (102917975,5095278873452,1), (103080600,72873197820139,0),
  (104101200,67304727037264,1), (104781600,63592413182014,0), (105802200,58023942399139,0), (106319975,46343210598452,0), (107163000,50599314688639,0), (108020975,66967176460952,0),
  (108864000,41318530050514,1), (109721975,8188873752827,0), (111422975,28812839615327,0), (111585600,26469274629514,0), (113123975,49436805477827,0), (113286600,17188489991389,1),
  (113967000,13476176136139,1), (114987600,7907705353264,0), (116008200,2339234570389,1), (116525975,11282468632202,1), (116688600,78029189285764,1), (118226975,31906434494702,0),
  (119410200,63179933864764,1), (120090600,59467620009514,0), (121111200,53899149226639,0), (121628975,73154366219702,0), (122472000,46474521516139,0), (122812200,44618364588514,1),
  (123329975,14376063511577,1), (123492600,40906050733264,0), (124173000,37193736878014,0), (124513200,35337579950389,1), (125030975,35000029374077,1), (125874000,27912952239889,1),
  (126214200,26056795312264,1), (126731975,55623995236577,0), (126894600,22344481457014,1), (127915200,16776010674139,1), (128432975,76247961099077,0), (128595600,13063696818889,0),
  (129616200,7495226036014,0), (130133975,17469658390952,1), (130296600,3782912180764,1), (130977000,70598325514,1)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (79402268570625, 308166284116, [
  (1701000,20932132146616,1), (4259975,52542528865763,0), (6804000,3401761163491,1), (14465975,42230545934513,1), (22970975,7169803968263,0), (23814000,50836882647241,1),
  (26372975,56667322038263,0), (28073975,2013812502638,0), (30618000,53930477526616,0), (32319000,74554443389116,1), (36578975,46355339107013,1), (39980975,16450588606388,0),
  (47628000,21963330439741,0), (50186975,6138605675138,1), (56133000,45680891181616,0), (58691975,50480132279513,0), (59535000,7526554335991,0), (63794975,45324140813888,1),
  (72299975,10263398847638,1), (75701975,59760916917638,0), (78246000,75585641682241,0), (79947000,16807338974116,1), (83349000,58055270699116,1), (99515975,9232200554513,1),
  (102060000,46712089474741,1), (107163000,29181718491616,1), (108864000,49805684354116,0), (118226975,43261744227638,0), (121628975,13356993727013,0), (127575000,38462503129741,0),
  (130133975,57698520331388,0), (130977000,308166284116,0)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (79402268570625, 468574907491, [
  (4600175,30864449192513,1), (6301175,55613208227513,1), (14806175,20552466261263,0), (14968800,70796298498616,1), (18208175,70049984331263,1), (18370800,32641961652991,1),
  (19909175,15396474795638,1), (20071800,53265927515491,1), (20929775,62006637644888,0), (23814000,50997291270616,0), (25174800,35735556532366,1), (25515000,71621257133116,1),
  (28414175,59738001400013,1), (29434775,26945895678638,0), (31816175,29833250899388,0), (33517175,54582009934388,0), (42184800,3768409445491,1), (43885800,24392375307991,0),
  (47287800,65640307032991,1), (49329000,42747704925616,0), (50689800,27485970187366,1), (56650775,25914697385513,0), (64135175,23646061140638,0), (67699800,74921091671116,1),
  (72802800,57390720687991,0), (74503800,78014686550491,0), (77743175,62831596279388,0), (77905800,39860349704866,1), (80464775,54788249593013,0), (81145175,32926845778763,0),
  (83349000,58215679322491,0), (91351175,22614862847513,0), (99856175,66956389451888,0), (103420800,31610763359866,0), (104959175,61800397986263,0), (107163000,29342127114991,0),
  (110062175,56644406520638,0), (116185775,18696309333638,0), (118729800,58421918981116,1), (120430800,79045884843616,0), (121969175,71081182624388,1), (123670175,16427673088763,0),
  (124690775,63037835938013,0), (125533800,61515513860491,0), (127072175,65925191158763,1), (127234800,2737211152366,0), (130636800,43985142877366,1), (130977000,468574907491,0)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (79402268570625, 995631812866, [
  (3402000,42243563537866,0), (5960975,19887916250138,1), (6804000,4089226692241,1), (7661975,44636675285138,0), (11907000,65961124279741,1), (19568975,59073451388888,0),
  (24671975,53917459923263,1), (29774975,48761468457638,0), (30618000,54617943055366,1), (35721000,37087572072241,0), (65495975,12669528198263,0), (78246000,76273107210991,0),
  (89309975,41543080405763,1), (90153000,61836331107241,0), (102917975,1326346973888,0), (113967000,32962778899741,0), (125030975,5451140146388,1), (130977000,995631812866,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (79402268570625, 1156040436241, [
  (1360800,65296574268616,1), (3061800,6518271560491,1), (8002175,22958595611888,1), (19228775,59256775529888,0), (20071800,53953393044241,0), (24331775,54100784064263,0),
  (27216000,13530419953741,1), (30115175,27083388784388,0), (32319000,75402317541241,0), (35721000,37247980695616,0), (36238775,68537560168013,1), (49846775,28320826736138,0),
  (50689800,28173435716116,0), (52731000,5280833608741,1), (53929175,55956940991888,0), (54949775,23164835270513,1), (56133000,46528765333741,0), (72802800,58078186216741,0),
  (74503800,78702152079241,1), (77062775,27289628443013,1), (79444175,30176983663763,1), (86751000,20748808005616,1), (93052175,69362518802513,0), (96616800,29204634009241,1),
  (100876775,56163180650513,1), (103420800,32298228888616,0), (103761000,68183929489366,0), (116866175,18833802439388,0), (125371175,63175329043763,1), (126391775,30383223322388,0),
  (128773175,33270578543138,0), (130977000,1156040436241,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (79402268570625, 3905902551241, [
  (9703175,56300673756263,1), (11566800,32985694417366,1), (14125775,73006086104888,0), (20071800,56703255159241,1), (32836775,27633361207388,0), (35380800,4112142209866,0),
  (44226000,63715403552491,0), (47287800,69077634676741,1), (50527175,15052742031263,1), (56650775,56506913414888,1), (62434175,29489518135013,0), (71101800,40204082469241,1),
  (71442000,76089783069991,1), (73660775,65787698053013,1), (86248175,58363070342513,1), (91513800,49484867107366,1), (92371775,20414973155513,0), (97474775,15258981689888,0),
  (98155175,72799846446263,1), (103761000,70933791604366,1), (116866175,27427121548763,0), (119070000,18342678654991,1), (127575000,42060239396866,0), (130977000,3905902551241,0)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (79402268570625, 4073949680491, [
  (1701000,24697915542991,0), (20249375,8674589625638,0), (23814000,54602666043616,0), (25515000,75226631906116,1), (27216000,16448329197991,1), (28754375,53016116230013,1),
  (32156375,23111365729388,1), (37259375,17955374263763,1), (51030000,66977045561116,0), (55970375,51984917936888,1), (59535000,11292337732366,1), (61073375,46828926471263,0),
  (64475375,16924175970638,0), (72980375,61265702575013,0), (83349000,61821054095491,0), (86751000,23666717249866,0), (91691375,15892977677513,0), (100196375,60234504281888,1),
  (107163000,32947501887991,1), (108864000,53571467750491,1), (127412375,59203305988763,1), (130977000,4073949680491,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (79402268570625, 8542475617366, [
  (1701000,29166441479866,0), (3402000,49790407342366,0), (18548375,47516392000013,1), (27216000,20916855134866,0), (30455375,61953168103763,0), (32156375,7299658568138,0),
  (35558375,56797176638138,0), (35721000,44634415876741,0), (44063375,21736434671888,1), (51030000,71445571497991,0), (52731000,12667268789866,0), (59372375,6268460275013,1),
  (61236000,36384829531741,1), (62774375,55765978345013,1), (62937000,57008795394241,1), (71279375,20705236378763,1), (83349000,66289580032366,0), (88452000,48759209049241,0),
  (89990375,54734780051888,0), (98495375,19674038085638,0), (107000375,64015564690013,0), (108864000,58039993687366,1), (110565000,78663959549866,0), (122309375,48547590293138,1),
  (130814375,13486848326888,1), (130977000,8542475617366,0)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (79402268570625, 9443819310616, [
  (10206000,53785345914991,1), (11907000,74409311777491,0), (12424775,66666126228638,0), (15826775,36761375728013,0), (24331775,1700633761763,1), (34020000,24911793707491,0),
  (35721000,45535759569991,1), (39640775,65634927935513,0), (51547775,669435468638,0), (57834000,75440510070616,1), (75361775,29542987676138,0), (81648000,46566957863116,0),
  (105462000,17693405655616,1), (107680775,23355797917388,0), (111082775,72853315987388,1), (130977000,9443819310616,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (79402268570625, 13026278565991, [
  (3402000,54274210290991,0), (19568975,47042804635763,1), (23814000,63554994929116,0), (24671975,41886813170138,1), (55289975,10950864376388,1), (83349000,70773382980991,1),
  (86751000,32619046135366,0), (91010975,54261192687638,0), (96113975,49105201222013,0), (107163000,41899830773491,0), (126731975,18169252428263,1), (130977000,13026278565991,0)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (79402268570625, 13224879718741, [
  (3402000,54472811443741,0), (5103000,75096777306241,1), (7321775,34011513613013,1), (34020000,28692854115616,1), (34537775,32980315319888,0), (43042775,77321841924263,1),
  (48145775,72165850458638,0), (51030000,76127975599366,1), (52731000,17349672891241,0), (56650775,37105108492388,1), (57834000,79221570478741,0), (59535000,20443267770616,1),
  (66856775,26793125561138,1), (80464775,65978660699888,0), (81648000,50348018271241,1), (83349000,70971984133741,1), (94072775,25761927268013,0), (102577775,70103453872388,0),
  (105979775,40198703371763,1), (107163000,42098431926241,0), (112266000,24568060943116,1), (116185775,29886720440513,0), (119587775,79384238510513,0), (129276000,72003182426866,0),
  (129793775,69072255579263,0), (130977000,13224879718741,0)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (79402268570625, 15974741833741, [
  (17010000,63409863317491,1), (20929775,2388099290513,1), (31135775,71478384929888,0), (42525000,55160276972491,1), (44743775,31261651498013,1), (47628000,37629905989366,1),
  (52731000,20099535006241,1), (58351775,70447186636763,1), (100359000,41754699161866,1), (102577775,78696772981763,0), (104278775,24043263446138,1), (117886775,63228798584888,0),
  (119070000,30411517937491,1), (125874000,33505112816866,0), (129793775,77665574688638,0), (130977000,15974741833741,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (79402268570625, 16104596433616, [
  (8342375,61609435339388,1), (20412000,25385381071741,1), (21950375,21392701907513,0), (23814000,66633312796741,1), (27216000,28478975951116,1), (28917000,49102941813616,1),
  (32156375,11080718976263,0), (45764375,50266254115013,0), (47628000,37759760589241,1), (52731000,20229389606116,1), (56133000,61477321331116,1), (62774375,59547038753138,1),
  (67877375,54391047287513,1), (76545000,70758105969241,1), (79947000,32603769123616,0), (81485375,14174313855638,1), (86588375,9018322390013,0), (98495375,23455098493763,0),
  (100359000,41884553761741,0), (103598375,18299107028138,0), (107163000,44978148641116,0), (108701375,13143115562513,0), (117206375,57484642166888,1), (122309375,52328650701263,1),
  (127575000,54258933279241,0), (130977000,16104596433616,0)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (126109485376875, 14793403517, [
  (4252500,70560888397892,1), (11744375,109416514383031,1), (11907000,121878168161642,1), (19561500,47085962548517,0), (30618000,79174427081642,0), (34707875,117605442004906,1),
  (35728475,59118301167781,1), (37422000,40716796620392,1), (52731000,17241870771017,1), (58691975,67307228789656,1), (62086500,121999485607892,1), (69408275,20684934195781,1),
  (76545000,8749649533517,0), (80634875,7873811871781,1), (80797500,79295744527892,1), (81655475,75496156411531,1), (88452000,4503538914767,0), (98658000,72926578599767,0),
  (107163000,87909283211642,1), (108013500,51574708059767,1), (122472000,64434357362267,1), (126561875,24251667115531,1), (129113375,67198043088031,0), (140850275,88198093033906,1),
  (150545975,100062939277156,0), (161262275,53440644683281,1), (164997000,13238395044767,0), (195452375,48818449981156,0), (196472975,116440794520906,1), (221130000,11236657181642,1),
  (230152775,78007427548906,0), (241379375,65196305224906,1), (242399975,6709164387781,1), (245794500,92519346169142,1), (253116275,86196355170781,1), (255667775,3033245766406,1),
  (261103500,69044420319767,0), (264342875,73385232846781,1), (266894375,116331608819281,0), (276412500,45569494470392,0), (278631275,11222173388281,1), (287306375,81574160468656,0),
  (310269875,89763088090531,0), (312984000,122606072839142,1), (318087000,30708107304767,0), (322006775,110763138036406,1), (333396000,7233181455392,0), (336798000,114113851601642,0),
  (343602000,75656221140392,1), (347521775,35788956253906,1), (352107000,90638925752267,0), (352957500,54304350600392,1), (356196875,106140943334281,1), (358911000,52181295291017,1),
  (364014000,86392815133517,0), (374220000,28706369441642,1), (379323000,62917889284142,1), (380180975,55842730119031,1), (398034000,20214148204142,0), (398884500,109989058429142,1),
  (404675375,39355689173656,1), (409941000,15968037585392,1), (414193500,86514132579767,0), (416412275,60355739119531,0), (420147000,84391077270392,1), (425087375,4598240823031,1),
  (425250000,118602597112892,1), (427638875,47544616795531,1), (428652000,99373781882267,0), (439375775,68544666741406,1), (443961000,75898856032892,0), (450602375,55733544417406,1),
  (455868000,71652745414142,1), (459787775,33787218390781,0), (472034975,88598440606531,0), (473565875,63922472039281,0), (482751275,41976146012656,0), (485302775,84922521985156,0),
  (490738500,95248988709767,0), (508266275,93111449607031,0), (516941375,37353951310531,1), (519655500,120968287314767,0), (528678275,58354001256406,1), (534964500,97493361465392,0),
  (540925475,113165223472156,1), (542456375,88489254904906,1), (563031000,33437749845392,0), (565419875,96678182526781,0), (577156775,117678232472656,0), (580891500,27068583917267,0),
  (586852475,3433593339031,1), (588383375,104867110148656,0), (593649000,112597383523517,1), (597051000,93368568292892,1), (608958000,89122457674142,1), (611346875,113056037770531,1),
  (623083775,7946602339531,1), (634310375,121244965392406,0), (639576000,42172605975392,1), (642978000,22943790744767,1), (646047275,16135529961406,1), (651483000,37926495356642,0),
  (658287000,125578350272267,1), (670194000,121332239653517,0), (677685875,94676444663656,1), (678706475,36189303826531,1), (688054500,114963073725392,0), (689422775,115676494609531,0),
  (700812000,74382387954767,1), (701669975,44378231448406,0), (703200875,19702262881156,1), (703363500,91488147876017,1), (724633475,52567159070281,1), (726164375,27891190503031,0),
  (728028000,46661351486642,1), (731430000,27432536256017,0), (737901275,48891240448906,1), (746739000,3957610406642,1), (757795500,36046074939767,0), (758646000,125820985164767,0),
  (762048000,106592169934142,1), (769539875,1322669774281,0), (783828275,65269095692656,0), (795217500,76748078156642,1), (807975000,36167392386017,1), (815466875,17700525018031,0),
  (819031500,68255856919142,1), (823284000,12692466536642,1), (835191000,8446355917892,1), (838430375,25889452639906,0), (839450975,93511797179656,1), (840981875,68835828612406,1),
  (841144500,6323300608517,1), (862414475,101700724801531,0), (863945375,77024756234281,1), (865809000,87605989596017,0), (881118000,64131063746642,1), (885377975,109889652423406,0),
  (896427000,40656137897267,1), (910885500,53515787199767,0), (911736000,17181212047892,1), (915138000,124061882194142,0), (921609275,114402661423906,1), (926194500,30040861350392,0),
  (945756000,77112030495392,0), (955799375,109780466721781,0), (961065000,53637104646017,1), (972121500,85725569179142,1), (972972000,49390994027267,1), (976211375,75023018371156,1),
  (976374000,30162178796642,0), (988281000,25916068177892,0), (999174875,83211945993031,0), (1000195475,24724805155906,0), (1001726375,48836588656,1), (1006992000,109321812474767,0),
  (1009543500,318087019142,1), (1033357500,117935351158517,0), (1040161500,79477720697267,0), (1045101875,99589801236781,0), (1046122475,41102660399656,1), (1049517000,58125850157267,0),
  (1052919000,38897034926642,1), (1064826000,34650924307892,0), (1068065375,107778728858656,1), (1068228000,15422109077267,1), (1080135000,11175998458517,0), (1083537000,118056668604767,0),
  (1098846000,94581742755392,1), (1102765775,10858221049531,0), (1105317275,53804597022031,0), (1116706500,88212576827267,1), (1125211500,103195281439142,0), (1144773000,24156965207267,1),
  (1155829500,56245429740392,0), (1159919375,14424953969281,0), (1162633500,17787799279142,0), (1177942500,120422358806642,1), (1183903475,90236226130906,1), (1185434375,65560257563656,0),
  (1187298000,99070488266642,1), (1194619775,43613931537031,0), (1201756500,111930137569142,1), (1217583275,51802859158906,0), (1217916000,52120636567892,1), (1228972500,84209101101017,0),
  (1229830475,106614081374656,1), (1231361375,81938112807406,1), (1232374500,64980285870392,0), (1233225000,28645710718517,0), (1244281500,60734175251642,0), (1254324875,90127040429281,0),
  (1259590500,37259249402267,0), (1263510275,68180714402656,0), (1274736875,55369592078656,1), (1277288375,98315968051156,1), (1286473775,76369642024531,1), (1294461000,60855492697892,0),
  (1309770000,37380566848517,0), (1311988775,1395460242031,0), (1313172000,18151751617892,0), (1320663875,71747447322406,0), (1331032500,11782585689767,1), (1344647975,21449234107156,1),
  (1346341500,114417145217267,0), (1380879275,25962243107656,1), (1386315000,46115422978517,1), (1389554375,96314230188031,1), (1389717000,26886607747892,0), (1390574975,37827089350906,1),
  (1392105875,13151120783656,0), (1392268500,43992367669142,0), (1397371500,78203887511642,1), (1401624000,22640497129142,1), (1426806275,42340098351406,0), (1435481375,112692085431781,0),
  (1438032875,29528976027406,1), (1443298500,7779109963517,0), (1466262000,35621463877892,1), (1468813500,52727223799142,0), (1472733275,58717953595156,1), (1477318500,67709928411017,0),
  (1478169000,31375353259142,1), (1481408375,2960455298656,1), (1483959875,45906831271156,1), (1484122500,29252297949767,1), (1489225500,63463817792267,0), (1493145275,23960505244531,0),
  (1499431500,5777372100392,1), (1504534500,39988891942892,0), (1505392475,78771727460281,1), (1506923375,54095758893031,0), (1508787000,110534986937267,1), (1516108775,32149432866406,0),
  (1527335375,19338310542406,0), (1528355975,86960655082156,0), (1535152500,119148525621017,1), (1541623775,83284736460781,1), (1550298875,27527238164281,1), (1550461500,95673599771642,1),
  (1551319475,95149582704031,1), (1553863500,76444784541017,0), (1554714000,40110209389142,0), (1564587275,91473664082656,0), (1565770500,72198673922267,1), (1569172500,52969858691642,1),
  (1573262375,35716165786156,1), (1587550775,99662591704531,0), (1607962775,64905143353906,1), (1610514275,107851519326406,1), (1615099500,108654566520392,1), (1615950000,72319991368517,0),
  (1619189375,52094021029906,1), (1631259000,48845065519142,1), (1634661000,29616250288517,1), (1642152875,60282948651781,0), (1643173475,1795807814656,0), (1646568000,25370139669767,0),
  (1652521500,23247084360392,1), (1653889775,81282998597656,0), (1665279000,108775883966642,1), (1667830500,125881643887892,1), (1676335500,14754863122892,1), (1692495000,81054847498517,1),
  (1702368275,14497744437031,1), (1711043375,84849731517406,0), (1713594875,1686622113031,1), (1713757500,55456866339767,1), (1722262500,70439570951642,1), (1723113000,34104995799767,0),
  (1725331775,22686672058906,1), (1748295275,30875599680781,0), (1749478500,42718534483517,1), (1757990975,42740445924031,1), (1759521875,18064477356781,1), (1759684500,111141574168517,1),
  (1764787500,19243608634142,1), (1768189500,14793403517,1)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (126109485376875, 823103982637, [
  (15146375,20613007979441,0), (22963500,82712380201387,1), (23303700,2654997421012,1), (34537775,106396574222816,1), (51540300,41694951624262,1), (77402975,3980386098566,1),
  (80464775,50711866394066,1), (82158300,24771167872387,1), (96106500,21265093675762,0), (99848700,23400280729762,1), (100366475,102247517561066,0), (102917975,57117427556066,0),
  (107000375,35353077698816,0), (107503200,50696706136012,0), (109551875,116332473070691,0), (114817500,31941028945762,0), (122812200,105289556948512,0), (129963875,7510723784441,1),
  (130466700,6476496977887,1), (137781000,113830305164512,0), (148844975,1432719727316,1), (149355275,93294290027816,0), (153430200,88365773196637,0), (155478875,60647765241941,1),
  (160744500,69610096006387,0), (175890875,77935501332566,1), (178442375,32805411327566,0), (181666800,1296242023012,0), (192220475,116987587280441,0), (195282275,37609582199066,0),
  (195955200,43842270422887,0), (198854375,50093147418191,1), (201405875,4963057413191,1), (217735475,44015143361066,0), (226233000,106975869451387,1), (238147475,61302879451691,1),
  (240698975,16172789446691,1), (245284200,37594421941012,1), (247332875,75387834961316,1), (256851000,90052085699512,0), (260593200,92187272753512,1), (283556700,47967063595387,0),
  (291211200,75263489001637,0), (298525500,56507811811387,0), (306180000,83804237217637,1), (309589475,58755213080441,0), (311793300,87007017798637,0), (313671875,36990863223191,0),
  (326081700,3443560821637,1), (336635375,9148509308816,1), (341390700,58036411634137,0), (342411300,70083234046762,0), (359598875,107415640771316,1), (364014000,93873585256387,1),
  (371668500,121170010662637,1), (375928475,20358241342316,0), (378990275,67089721637816,1), (386977500,49653376098262,0), (390719700,51788563152262,1), (398374200,79084988558512,1),
  (401953775,39247367723441,0), (406028700,106381413964762,0), (408077375,6600842937566,1), (428489375,23888579028191,0), (436306500,43405527616387,1), (449574300,73904733603637,0),
  (451452875,122155710490691,0), (470333975,116077706433566,1), (470844275,81829791357191,0), (471177000,97695084813262,0), (472537800,29684524445512,1), (474416375,94313356576316,0),
  (476967875,49183266571316,0), (486826200,72230552845387,0), (497379875,66471002661941,0), (499931375,21340912656941,1), (505537200,82906488115387,1), (513709475,105523088609816,1),
  (516260975,60392998604816,0), (516771275,26145083528441,1), (517104000,9254666497012,1), (520343375,38628648747566,0), (520506000,91447236331387,1), (524758500,36551091903262,1),
  (539224475,32550644690441,1), (543469500,47227027173262,1), (551464200,120575555176012,1), (558778500,101819877985762,0), (559118700,21762495205387,1), (562187975,4708290776066,1),
  (566270375,109053426295691,0), (566433000,3006818015137,1), (568821875,63923336290691,1), (572046300,6209598596137,0), (582599975,21996026866691,1), (585151475,102975422238566,1),
  (587355300,60802449408637,1), (608625275,40885153247816,1), (610318800,16582240250512,0), (616612500,111889226024512,0), (631078475,47290714409816,1), (631921500,40372591460137,1),
  (633282300,98471516469262,0), (639916200,113721119462887,0), (647230500,94965442272637,0), (658124375,123793496015066,0), (660675875,78663406010066,1), (681250500,34124742978262,1),
  (699968975,89873138043566,1), (704214000,116014019197012,0), (717481800,20403739807387,1), (720380975,107160874134191,1), (723442775,27782869052816,0), (725136300,47700165213637,1),
  (731770200,62949768207262,0), (732790800,74996590619887,1), (745895975,34188430214816,0), (746739000,71490516423262,0), (762388200,46025984455387,1), (772941875,110691211820066,1),
  (775493375,65561121815066,1), (788413500,37946242535137,1), (791822975,104613207762941,1), (792333275,70365292686566,1), (792666000,109159583483887,1), (798456875,37718767900691,1),
  (818868875,55006503991316,0), (821420375,9876413986316,1), (826686000,48318884189512,0), (835198475,94058589939191,0), (838260275,14680584857816,1), (844383875,108143545448816,1),
  (849649500,4098675031387,0), (855262800,7301455612387,0), (861223775,112947716320316,1), (884520000,58388232228262,1), (890310875,52458837620066,1), (899829000,112981083040762,0),
  (904088975,10531528196066,0), (907823700,60220125666637,0), (915478200,87516551072887,0), (927052475,108798659658566,1), (934189200,98192486342887,1), (936237875,122883615168191,0),
  (938101500,123353724695137,1), (941503500,79436809152637,0), (953077775,1578300662816,0), (956649875,14061865881941,1), (979613375,112328997344441,1), (982164875,67198907339441,0),
  (999004775,72003078210941,1), (1002576875,84486643430066,1), (1016007300,76088447636137,0), (1021457975,78408639372941,0), (1021968275,44160724296566,0), (1029955500,72582373439512,1),
  (1038970800,31868238478012,1), (1045264500,1065738875137,0), (1053259200,74414266877887,0), (1060573500,55658589687637,1), (1068228000,82955015093887,1), (1068568200,2897632313512,0),
  (1071970200,85090202147887,0), (1074018875,81938977058816,1), (1079284500,66334524957637,0), (1090858775,86743147930316,0), (1094430875,99226713149441,0), (1102248000,22114315799512,0),
  (1109902500,49410741205762,0), (1115515800,52613521786762,1), (1117394375,71384359235066,0), (1140357875,43542005320691,0), (1142909375,124521400692566,1), (1146133800,35689738034887,1),
  (1156687475,82594091268566,0), (1159749275,3216086187191,1), (1160082000,32183663838262,1), (1160422200,78235766434762,1), (1167736500,59480089244512,1), (1175391000,86776514650762,0),
  (1176751800,18765954283012,0), (1179650975,54751737354191,0), (1182202475,9621647349191,0), (1190700000,15259880086387,1), (1194442200,17395067140387,1), (1201756500,124748875327012,1),
  (1206009000,69852730898887,1), (1209248375,86124428954441,0), (1209411000,25935815356387,0), (1209751200,71987917952887,0), (1225577975,125176514902316,0), (1232714700,27767708794762,0),
  (1234763375,13151985035066,1), (1248541475,97334160987941,0), (1253296800,39511237591762,1), (1274056475,24361717068566,1), (1274566775,116223287369066,0), (1276260300,121400513810512,1),
  (1278138875,2597367211316,0), (1280690375,83576762583191,0), (1282894200,10540631427262,0), (1290208500,117894439613887,0), (1290548700,37837056833512,0), (1301102375,100864498673816,1),
  (1305857700,92429907646012,1), (1306878300,104476730058637,0), (1319983475,94786494616691,1), (1320493775,60538579540316,1), (1320826500,100970655862012,1), (1321166700,20913273081637,0),
  (1326617375,27892054754441,0), (1328481000,2157595891387,1), (1331883000,84350165725762,1), (1336135500,29454021297637,0), (1342946975,66944140702316,1), (1355186700,86182059164137,1),
  (1365910475,39101786787941,1), (1366420775,4853871711566,1), (1370495700,14665424599762,1), (1372544375,98316832302566,1), (1385804700,69258275412262,1), (1386322475,56389522878566,0),
  (1412347775,75278649259691,1), (1418471375,42632124473816,1), (1429350300,36781595051137,1), (1437004800,64078020457387,0), (1451293200,106624048857262,1), (1461846875,32077506650066,0),
  (1466602200,35107414292887,0), (1469664000,71247881530762,1), (1470004200,117299984127262,0), (1481238275,117861072893441,0), (1492627500,27027672372637,1), (1501139975,43287238683566,0),
  (1515931200,28859565811012,1), (1521204300,112119729172387,0), (1524103475,15444884769191,0), (1527165275,62176365064691,1), (1528858800,13306669201762,0), (1530737375,74659930283816,1),
  (1530900000,37400314027012,0), (1549618475,68581926226691,0), (1550801700,83149123007887,1), (1551822300,95195945420512,0), (1553700875,46817576369441,1), (1574785800,50975736262387,1),
  (1581079500,20173236659512,0), (1595545475,12897218397941,0), (1596055775,104758788698441,1), (1596388500,74766087472012,1), (1607445000,58145597335762,0), (1611697500,3249452907637,0),
  (1622591375,89400000003191,1), (1630408500,13925388177637,1), (1641472475,83321995946066,0), (1645717500,68518238990137,1), (1658985300,99017444977387,0), (1664435975,55479642031691,1),
  (1687399475,27637288117316,0), (1687909775,119498858417816,1), (1689603300,82093661225512,0), (1694033375,86852333631941,1), (1703551500,78587587028887,0), (1710362975,125904419579816,1),
  (1714445375,104140069722566,1), (1718860500,7070952464512,1), (1726855200,80419480467262,0), (1730257200,36502564924762,1), (1733836775,63814150589066,0), (1737911700,63798990331012,1),
  (1739960375,31167625803191,1), (1741824000,88960228683262,0), (1745226000,45043313140762,0), (1752880500,72339738547012,0), (1757133000,17443594118887,1), (1760372375,48455361893816,1),
  (1760875200,19578781172887,1), (1762923875,3325271888816,0), (1768189500,823103982637,1)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (126109485376875, 1901686984129, [
  (3919775,33879620364647,1), (12247200,81934806275254,1), (26535600,112252036093129,1), (36238775,24356200834022,1), (41171675,30203701743272,0), (52738475,61309494961772,1),
  (59705100,124080487102504,1), (69748475,3198438208022,1), (72462600,2520405960004,0), (75701975,71136208108022,1), (77402975,90546999508022,1), (79096500,30107993237254,1),
  (81137700,106501589140879,0), (88119275,111947397026522,0), (89820275,5248703049647,1), (91854000,34657397471629,1), (125023500,46485848481004,0), (125371175,108271478405147,1),
  (127064700,122879444384629,1), (141353100,27087188825629,1), (146293475,120027138946772,1), (152246975,61855423469897,1), (159901475,23094499393022,1), (160744500,59224180337254,0),
  (164664275,102666612388397,1), (166365275,122077403788397,1), (172991700,13147814251504,1), (174019775,83316479711522,0), (183708000,67413107959129,0), (187280100,43465044069379,0),
  (197486100,47104567456879,1), (201916175,98990693767022,1), (209570675,60229769690147,0), (217225175,21468845613272,0), (222838475,110746354308647,1), (233207100,59842899313129,0),
  (252598500,91979890824754,1), (262804500,95619414212254,1), (270806675,2361347828897,1), (279134100,76220754556879,1), (282373475,33467141047397,0), (286115675,50948985052022,0),
  (302097600,84409682178754,0), (307037975,62704645593647,0), (310772700,62281379982754,1), (312991475,4532930116772,0), (325061100,92598609800629,0), (327109775,64754910435272,1),
  (335267100,96238133188129,0), (358230600,104427060810004,1), (358918475,24186356409272,1), (362660675,41668200413897,0), (366572975,111534917709272,1), (370988100,108976465044379,0),
  (374227475,72773993632397,1), (375928475,92184785032397,1), (377969675,90255837637022,1), (381194100,112615988431879,1), (390379500,15003971179129,0), (393951600,117165392666254,0),
  (396000275,94235049874022,1), (402626700,95037090470254,1), (404157600,120804916053754,0), (409608275,123411895697147,1), (413343000,23192898801004,1), (426618275,65300838943397,0),
  (431551175,71148339852647,0), (446512500,35021349810379,0), (446860175,119735977075772,1), (459270000,39570754044754,0), (462842100,15622690155004,1), (467782475,5382152240522,1),
  (471517200,119603873335879,1), (473048100,19262213542504,1), (487854275,7432417082147,0), (495508775,94780978382147,1), (496011600,27451141164379,1), (517444200,9872243202754,1),
  (518975100,35640068786254,0), (523405175,110455192437647,0), (527317475,54212424356147,0), (531732600,40189473020629,1), (541938600,43828996408129,1), (544327475,122210852979272,0),
  (549090275,75673480597772,0), (551981975,83449928902397,0), (554696100,48378400642504,0), (556744775,36912556520897,0), (559636475,44689004825522,0), (564902100,52017924030004,1),
  (596207975,83692563794897,1), (600623100,64756255886254,1), (605563475,64342431118022,1), (607604675,62413483722647,1), (609298200,42627953690254,0), (620014500,96893247397879,0),
  (625635275,66392695959647,1), (628526975,74169144264272,0), (631588775,8220980482772,1), (632261700,50816881312129,1), (633792600,76584706895629,0), (646550100,81134111130004,1),
  (648598775,76219409105897,0), (653184000,108721698407254,1), (655225200,59005808934004,1), (656756100,84773634517504,0), (685170275,115222968075272,1), (688061975,122999416379897,1),
  (695716475,84238492303022,1), (697417475,103649283703022,1), (705071975,64888359626147,0), (709834775,18350987244647,0), (715440600,105700893995629,1), (722074500,7178995896004,0),
  (732798275,28177700390897,0), (741643475,103891918595522,0), (756952475,26370070441772,1), (758653475,45780861841772,0), (761367600,122078749239379,1), (768001500,23556851139754,1),
  (768349175,5090990369522,1), (770042700,99950447043379,1), (771573600,125718272626879,1), (773962475,94368499064897,0), (784331100,4158191484379,0), (786379775,9070202606522,1),
  (789271475,16846650911147,0), (793006200,108139374665254,1), (794537100,7797714871879,0), (807294600,12347119106254,1), (813928500,39934706383504,0), (815969700,116328302287129,1),
  (830258100,20536046728129,0), (835198475,36500077203647,0), (838260275,96661398799022,0), (841151975,104437847103647,0), (842852975,123848638503647,0), (844894175,121919691108272,1),
  (845914775,57900474722147,0), (848806475,65676923026772,0), (861223775,106488111945272,0), (870579275,87137979268397,1), (876185100,36913901971879,1), (878233775,48377055191522,1),
  (882819000,64501489249129,0), (886391100,40553425359379,1), (905782500,72690416871004,1), (917696975,95157062465522,1), (919397975,114567853865522,1), (925351475,56396138388647,0),
  (927052475,75806929788647,1), (928746000,80879344492879,0), (930787200,31163455019629,0), (932318100,56931280603129,1), (945075600,61480684837504,1), (947124275,77857194630272,0),
  (951709500,89068272114754,1), (976714200,47541310263379,0), (1001896475,47115353750522,0), (1018906475,115113782373647,1), (1031323775,29815485915272,0), (1033357500,118184459214754,1),
  (1036929600,94236395325004,1), (1043563500,121823982602254,1), (1043911175,123011548124522,0), (1063132475,115356417266147,0), (1066527000,3903424847254,0), (1074529175,94077337193897,1),
  (1078441475,37834569112397,0), (1087796975,18484436435522,1), (1089490500,12092352469129,0), (1095451475,105832997735522,0), (1114495200,96674875994629,0), (1116026100,122442701578129,1),
  (1125211500,24830684325379,0), (1128110675,74969839409522,1), (1139677475,106075632628022,0), (1148175000,33019611947254,1), (1156687475,47964575874272,1), (1160422200,113052731238379,0),
  (1161953100,12711071445004,0), (1167403775,69364973392772,1), (1176759275,50014840715897,1), (1184916600,20899999066879,0), (1192068275,98602477939022,0), (1194102000,49397467191004,1),
  (1197674100,25449403301254,1), (1204655675,65689054771397,0), (1207880100,29088926688754,1), (1216222475,96794847989897,1), (1217065500,57586394812879,1), (1223876975,58033923913022,1),
  (1228639775,11496551531522,0), (1248541475,87271428459272,1), (1250235000,69414845822254,1), (1268613275,89321693300897,1), (1275239700,27887883970879,0), (1285112975,165502051772,0),
  (1288855175,17647346056397,0), (1289528100,58205113788754,0), (1300421975,48753139274897,1), (1312839275,89564328193397,0), (1320493775,50803404116522,1), (1321166700,44265739214629,0),
  (1322697600,70033564798129,1), (1325086475,77990643821147,1), (1335455100,74582969032504,0), (1358418600,82771896654379,1), (1361657975,116994202790522,0), (1365052500,110359483931629,0),
  (1365400175,8366561418272,1), (1368624600,86411420041879,0), (1374075275,31695906332147,0), (1384621475,711430559897,0), (1388016000,118548411553504,1), (1389384275,80283543555272,0),
  (1391085275,99694334955272,0), (1401631475,68709859183022,1), (1414551600,102789275285629,0), (1423737000,5177258032879,0), (1434290675,37846700857022,0), (1435984200,85210377324004,1),
  (1437515100,110978202907504,0), (1438202975,107713418152397,0), (1445857475,68952494075522,1), (1446700500,13366185654754,1), (1449599675,86434338080147,1), (1450620275,22415121694022,0),
  (1456906500,17005709042254,0), (1458947700,93399304945879,1), (1461166475,117540131298647,1), (1473583775,32241834840272,1), (1481911200,101588232567754,1), (1482939275,12891702163397,0),
  (1485830975,20668150468022,0), (1496199600,5795977008754,1), (1498248275,61479339386522,0), (1503181175,67326840295772,1), (1519163100,13984904630629,0), (1525797000,41572491907879,0),
  (1538554500,46121896142254,0), (1545365975,69498422583647,0), (1548760500,49761419529754,0), (1562375975,11387365829897,0), (1565090100,30362759874379,1), (1573765200,8234457678379,0),
  (1584481500,62499751386004,0), (1588053600,38551687496254,0), (1594687500,66139274773504,0), (1595035175,106633692880772,0), (1598947475,50390924799272,1), (1602689675,67872768803897,0),
  (1610344175,29111844727022,1), (1611364775,91202113717772,1), (1617651000,74328202395379,1), (1620720275,71851981040897,0), (1638920975,2106581191772,0), (1644186600,58569066127504,1),
  (1656271175,48765271019522,1), (1663925675,10004346942647,0), (1679907600,71307397983754,0), (1683146975,2349216084272,1), (1684847975,21760007484272,0), (1686541500,98894985261004,1),
  (1686889175,19831060088897,0), (1688582700,49179095787754,0), (1690113600,74946921371254,0), (1697265275,62571196402772,0), (1710873275,91748042225897,1), (1712574275,111158833625897,1),
  (1732468500,115272840504754,1), (1732816175,39484486381397,1), (1734509700,65556951031504,1), (1755432000,123461768126629,0), (1756800275,111401468518397,1), (1757473200,73745878653379,0),
  (1759691975,119177916823022,0), (1767346475,80416992746147,1), (1768189500,1901686984129,0)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (2143861251406875, 1, [
  (157009775,1561309506119318,0), (159050975,307784860996568,1), (163133375,2088458073564818,1), (163813775,955996108054943,1), (186947375,1041791806042943,1), (189668975,799666446817193,0),
  (193751375,436478407978568,1), (224369375,928359993799193,0), (281522975,131449952872193,0), (286285775,779661199930568,0), (340037375,1357338483739193,1), (401273375,197240403973568,1),
  (469993775,1587089463447443,1), (495848975,1430759802209693,1), (499931375,1067571763371068,1), (500611775,2078971049268068,0), (526466975,1922641388030318,1), (554363375,512787081669818,0),
  (591785375,399355269426068,0), (592465775,1410754555323068,1), (615599375,1496550253311068,1), (646217375,1988431839131693,1), (676835375,336452173545443,1), (677515775,1347851459442443,0),
  (683639375,1875000026887943,1), (707453375,828333759366068,1), (710174975,586208400140318,0), (714257375,223020361301693,1), (714937775,1234419647198693,1), (775493375,1206783532942943,1),
  (802028975,2061853157602193,0), (806111375,1698665118763568,0), (829925375,651998851241693,0), (836729375,46685453177318,0), (860543375,1143880437062318,0), (898645775,2041847910715568,0),
  (953077775,1487063229014318,1), (959881775,881749830949943,1), (983015375,967545528937943,0), (1013633375,1459427114758568,0), (1044251375,1951308700579193,1), (1044931775,818846735069318,0),
  (1051735775,213533337004943,1), (1112971775,1197296508646193,1), (1138826975,1040966847408443,0), (1167403775,642511826944943,1), (1200062975,2024730019049693,1), (1204145375,1661541980211068,1),
  (1228639775,1626274998586193,0), (1234763375,9562314624818,1), (1258577375,1106757298509818,0), (1265381375,501443900445443,1), (1289875775,466176918820568,0), (1319813375,2090520470151068,1),
  (1350431375,438540804564818,0), (1353152975,196415445339068,1), (1418471375,816990578141693,0), (1442965775,781723596516818,0), (1445006975,1672060202800943,1), (1472903375,262205896440443,1),
  (1473583775,1273605182337443,1), (1475624975,20080537214693,0), (1503521375,754087482261068,0), (1602859775,491956876148693,0), (1656611375,1069634159957318,0), (1687229375,1561515745777943,0),
  (1755949775,807503553844943,1), (1781804975,651173892607193,0), (1786567775,1299385139665568,0), (1812422975,1143055478427818,1), (1840319375,1877062423474193,0), (1877741375,1763630611230443,1),
  (1878421775,631168645720568,1), (1901555375,716964343708568,1), (1904276975,474838984482818,0), (1908359375,111650945644193,1), (1932853775,76383964019318,1), (1963471775,568265549839943,0),
  (1969595375,1095414117285443,1), (1993409375,48747849763568,1), (2000213375,1587295703106068,1), (2000893775,454833737596193,1), (2057366975,790385662179068,0), (2061449375,427197623340443,0),
  (2087984975,1282267247999693,0), (2092747775,1930478495058068,0), (2115881375,2016274193046068,0), (2116561775,883812227536193,0), (2118602975,1774148833820318,1), (2146499375,364294527459818,0),
  (2153303375,1902842380802318,0), (2177117375,856176113280443,0), (2184601775,1262262001113068,1), (2245837775,102163921347443,1), (2268971375,187959619335443,1), (2330207375,1171722790976693,1),
  (2337691775,1577808678809318,0), (2398927775,417710599043693,0), (2424782975,261380937805943,1), (2428865375,2042054150374193,1), (2429545775,909592184864318,0), (2453359775,2006787168749318,0),
  (2455400975,753262523626568,0), (2520719375,1373837656429193,0), (2544533375,327171388907318,0), (2547254975,85046029681568,1), (2606449775,178472595038693,0), (2636387375,1802816146369193,0),
  (2639108975,1560690787143443,1), (2730962975,892474293198443,1), (2735045375,529286254359818,1), (2759539775,494019272734943,0), (2761580975,1384355879019068,0), (2765663375,1021167840180443,0),
  (2853434975,716139385074068,1), (2858197775,1364350632132443,1), (2888815775,1856232217953068,1), (2911949375,1942027915941068,0), (2942567375,290048250354818,0), (2973185375,781929836175443,0),
  (2980669775,1188015724008068,1), (3041905775,27917644242443,1), (3071843375,1652261195572943,1), (3072523775,519799230063068,1), (3096337775,1616994213948068,1), (3098378975,363469568825318,0),
  (3126275375,1097476513871693,1), (3133079375,492163115807318,1), (3157573775,456896134182443,1), (3163697375,984044701627943,1), (3194315375,1475926287448568,1), (3218129375,429260019926693,0),
  (3248747375,921141605747318,1), (3255551375,315828207682943,0), (3282086975,1170897832342193,0), (3343322975,10799752576568,0), (3347405375,1791472965144818,1), (3371899775,1756205983519943,1),
  (3373940975,502681338397193,0), (3378703775,1150892585455568,0), (3401837375,1236688283443568,0), (3402517775,104226317933693,0), (3404558975,994562924217818,1), (3408641375,631374885379193,0),
  (3439259375,1123256471199818,1), (3470557775,482676091510568,1), (3496412975,326346430272818,1), (3501175775,974557677331193,1), (3524989775,2071752661216193,1), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (2143861251406875, 9328233239126, [
  (18548375,1960404399325318,0), (19909175,325542625404943,1), (21950375,1089041841634693,1), (61236000,993091404880376,0), (79784375,1282907120742193,1), (83186375,411544563051568,0),
  (88111800,114716698796501,0), (90493200,986697975463001,1), (98495375,1850066181960943,1), (114144575,1271976418835068,1), (121111200,1478579561283626,0), (141020375,605409842159068,1),
  (144422375,1877908535875318,1), (159731375,1172568903377818,1), (175380575,594479140251943,1), (179965800,1590361456258376,0), (187287575,760502065445068,1), (195615000,888940377274751,0),
  (203617175,436912041062443,1), (210583800,2082243042079001,0), (212965200,810363067338626,1), (213985800,1184069328767126,0), (221307575,622321494166318,0), (244603800,1675950914587751,1),
  (248183375,2099616168897193,1), (249544175,464754394976818,0), (263832575,1521526405771318,1), (275562000,148540002811001,1), (282203375,1961435597618443,0), (282543575,2088685466990068,0),
  (287469000,220723883329751,1), (310780175,1931118367800568,1), (367416000,1624184760272876,1), (370655375,744621611730943,1), (370995575,871871481102568,0), (379323000,1696368640791626,1),
  (397693800,1991497592284001,1), (409600800,2063681472802751,1), (409941000,44388975205376,0), (427291200,2109672916676126,0), (431891375,67124333147818,0), (447200375,1505645952057193,1),
  (457909200,457693251089876,1), (465911375,2072805013275943,0), (466251575,56193631240693,1), (471177000,1028152146846626,0), (494488175,2042487783458068,0), (501795000,1520033732667251,1),
  (509797175,1337148150960568,1), (532072800,1887346564678376,0), (532413000,2011915318487876,1), (571033175,659650872377443,0), (573414575,1550399957978818,1), (615939575,305743618176943,0),
  (630908375,1617015367714693,0), (632269175,2126014845201193,1), (641617200,1265121514606751,1), (642978000,1763396529844751,0), (673596000,111416864258501,0), (676835375,1644857721629068,0),
  (692144375,939518089131568,1), (695546375,68155531440943,0), (704214000,603298450079126,1), (711195575,1633927019721943,1), (715780800,550913576788376,0), (733471200,596905020661751,1),
  (734491800,970611282090251,0), (738071375,967360443045943,1), (738411575,1094610312417568,0), (746398800,1042795162609001,0), (818358575,984272095053193,1), (838252800,374578668664001,1),
  (857304000,918845127775376,0), (860883575,1883477006658193,0), (879254375,179524947098443,0), (887581800,1286157959786501,1), (894903575,1745296435379443,1), (899829000,1482910594114751,1),
  (923140175,1587729336189943,1), (930447000,1974792179935376,1), (937428575,500640095577568,0), (949158000,250628633830376,1), (960724800,198243760539626,0), (961065000,322812514349126,1),
  (979776000,742510219651001,1), (984376175,910232057606818,0), (998324375,1839754199029693,0), (1017035375,263052008841568,1), (1040671800,1601704637482751,0), (1044251375,1867596552944068,1),
  (1059900575,1289506789818193,1), (1062962375,290894362755943,0), (1070269200,1719879961874876,0), (1078611575,1856665851036943,1), (1105487375,1190099274360943,0), (1114155000,638359192045376,1),
  (1124198375,1757258335579693,0), (1131505200,559781882109251,0), (1132866000,1058056897347251,1), (1144432800,1005672024056501,0), (1167063575,639851865149443,0), (1185774575,1207010926368193,1),
  (1200743375,374421424499068,0), (1201083575,501671293870693,1), (1205668800,1989435195697751,0), (1228299575,2106215837973193,1), (1244629175,1782625813590568,0), (1246670375,402263778413443,0),
  (1247010575,529513647785068,0), (1284595200,875328559805501,1), (1297522800,1321218701752751,0), (1305865175,1105128535007443,1), (1307906375,1868627751237193,1), (1351792175,1132970888921818,1),
  (1358758800,161120621987126,1), (1369142375,1191130472654068,1), (1376449200,207112065860501,1), (1377469800,580818327289001,0), (1384791575,613040709528193,1), (1407067200,698993651681126,1),
  (1411667375,2090335384259068,0), (1430718575,640883063442568,0), (1438705800,1564581498930251,0), (1454355000,863160419946626,1), (1488552575,834748342550068,0), (1489573175,1216497950664943,0),
  (1507263575,1401907403768818,0), (1534139375,735340827092818,1), (1535500175,1244340304579318,0), (1549788575,157251063966943,0), (1568499575,724410125185693,1), (1573425000,1584999225134126,1),
  (1604043000,2076880810954751,0), (1607445000,1178707097642876,0), (1629395375,2063524228637818,1), (1641302375,85685902424068,1), (1653031800,720030096860876,1), (1665279000,916782731189126,0),
  (1668681000,18609017877251,0), (1673281175,1327867366322443,0), (1675662575,74755200516943,0), (1683649800,1211911682681501,1), (1690631375,1386026950054693,0), (1695897000,1408664317009751,0),
  (1713247200,1330087007073626,1), (1717847375,846710242750318,1), (1743865200,1821968592894251,1), (1757133000,248566237244126,1), (1794732575,1734984452448193,1), (1806121800,1035576774557126,1),
  (1821771000,334155695573501,0), (1835719200,1153752098949251,1), (1848646800,1599642240896501,1), (1848987000,1724210994706001,0), (1856989175,1439236781979943,0), (1883007000,1317918867214751,0),
  (1913625000,1809800453035376,0), (1918225175,761739503396818,0), (1944243000,157820787449126,0), (1947482375,985922012322193,1), (1962791375,280582379824693,0), (1974520800,525133619460251,1),
  (1974861000,649702373269751,0), (1988809200,1469298776645501,0), (2001736800,1915188918592751,0), (2019427200,1961180362466126,1), (2024027375,1746946352648443,0), (2032354800,263209253006501,0),
  (2043078575,297494031831943,0), (2050045200,309200696879876,0), (2069954375,1774788706562818,0), (2085263375,1069449074065318,1), (2097333000,473367465145376,1), (2101933175,873108919054318,1),
  (2103974375,1636608135284068,0), (2124208800,1738854010468376,0), (2124549000,1863422764277876,0), (2127951000,965249050966001,1), (2131530575,1224541297351318,0), (2146839575,519201664853818,1),
  (2165210375,959110856700943,0), (2165550575,1086360726072568,0), (2208075575,1985565637677568,1), (2209096175,223453994385568,0), (2216403000,1195206270332876,0), (2226446375,281613578117818,0),
  (2246680800,1562519102344001,0), (2250423000,788914142841626,1), (2268971375,1180818489722818,0), (2281041000,1280795728662251,0), (2302991375,1042637918444068,1), (2311659000,1772677314482876,1),
  (2331568175,1012320688626193,0), (2338534800,894302608399001,1), (2349258575,1197730141730068,0), (2356225200,940294052272376,1), (2376134375,531163565054068,1), (2386843200,1432175638093001,1),
  (2391443375,1969685183963443,1), (2425463375,1831504612684693,1), (2425803575,1958754482056318,1), (2430388800,226086114454001,1), (2430729000,350654868263501,1), (2461347000,842536454084126,0),
  (2471730575,1986596835970693,1), (2478697200,763959144148001,1), (2486699375,1154007334101568,0), (2487039575,1281257203473193,0), (2491624800,1209849286095251,1), (2495026800,311675572783376,0),
  (2498606375,1320030259294693,0), (2514255575,741940496168818,1), (2525985000,928125912413501,1), (2532626375,1181849688015943,0), (2547935375,476510055518443,0), (2559842375,642532980711568,1),
  (2570551200,95742650203001,0), (2583478800,541632792150251,1), (2587221000,1911889084054751,1), (2591821175,1884714444609943,1), (2617839000,259909418468501,1), (2621078375,2108896953535318,1),
  (2637748175,1912556798524318,0), (2644714800,1525395963791501,1), (2662405200,1571387407664876,0), (2670407375,1265376749759068,0), (2670747575,1392626619130693,1), (2675332800,2017277549612126,1),
  (2682314375,1431399674952193,0), (2693023200,2063268993485501,0), (2740311000,83574510344126,1), (2767527000,1473629809476626,0), (2770588800,450887342355251,1), (2770929000,575456096164751,0),
  (2784877200,1395052499540501,1), (2793219575,37632061964443,1), (2820095375,1514926736695318,1), (2821456175,2023926214181818,1), (2828763000,313531729711001,0), (2854115375,1376746165416568,0),
  (2854455575,1503996034788193,1), (2859381000,805413315531626,1), (2862442800,1926532099817126,1), (2882692175,1346428935598693,1), (2889999000,1297294901352251,0), (2924019000,891002773861001,1),
  (2927258375,865271812026568,0), (2951235000,137196821586626,0), (2954637000,1382884359681626,1), (2959237175,2107453275924943,1), (2976587375,21751608250318,1), (2984914800,1750197191692751,0),
  (2988494375,187774533443443,0), (3003803375,1626296152352818,1), (3029821200,1042382683291751,0), (3037823375,1488115581074068,0), (3043089000,1612841579048501,1), (3046150800,590099111927126,0),
  (3081709175,752458718758693,0), (3103984800,328174745473376,0), (3104325000,452743499282876,0), (3107386800,1573862283568376,0), (3107727000,1698431037377876,1), (3134602800,820056331294001,0),
  (3134943000,944625085103501,0), (3142945175,74961440175568,1), (3168963000,538332957612251,1), (3172542575,426393818472568,0), (3187851575,1864915437381943,0), (3204181175,1541325412999318,1),
  (3213529200,1849810946808626,0), (3226456800,151839837349001,1), (3233438375,1765507921924693,0), (3260476800,1889408961264626,0), (3260817000,2013977715074126,0), (3274765200,689712867043001,1),
  (3287692800,1135603008990251,1), (3291094800,237429295678376,1), (3294674375,1088010643341568,0), (3305383200,1181594452863626,1), (3318310800,1627484594810876,1), (3336001200,1673476038684251,1),
  (3355910375,410513364758443,0), (3383289000,1837642806949751,1), (3387889175,1652694828656818,1), (3395196000,1909826687468501,0), (3413907000,185663141363501,0), (3425814000,257847021882251,1),
  (3427855200,1005259544739251,0), (3444525000,677544727184126,1), (3451166375,1738696766303443,0), (3451506575,1865946635675068,0), (3456432000,749728607702876,1), (3466815575,1160607003177568,1),
  (3494031575,621290295873193,1), (3495052175,1003039903988068,0), (3512402375,1061199487720318,0), (3536379000,9328233239126,1)
])

private def orbList_0 : List Orbit := [orb0, orb1]
private lemma orbList_0_ok : ∀ o ∈ orbList_0, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_1 : List Orbit := [orb2, orb3]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_2 : List Orbit := [orb4, orb5]
private lemma orbList_2_ok : ∀ o ∈ orbList_2, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_3 : List Orbit := [orb6, orb7]
private lemma orbList_3_ok : ∀ o ∈ orbList_3, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_4 : List Orbit := [orb8, orb9]
private lemma orbList_4_ok : ∀ o ∈ orbList_4, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_5 : List Orbit := [orb10, orb11]
private lemma orbList_5_ok : ∀ o ∈ orbList_5, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_6 : List Orbit := [orb12, orb13]
private lemma orbList_6_ok : ∀ o ∈ orbList_6, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_7 : List Orbit := [orb14, orb15]
private lemma orbList_7_ok : ∀ o ∈ orbList_7, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_8 : List Orbit := [orb16, orb17]
private lemma orbList_8_ok : ∀ o ∈ orbList_8, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_9 : List Orbit := [orb18, orb19]
private lemma orbList_9_ok : ∀ o ∈ orbList_9, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_10 : List Orbit := [orb20, orb21]
private lemma orbList_10_ok : ∀ o ∈ orbList_10, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_11 : List Orbit := [orb22, orb23]
private lemma orbList_11_ok : ∀ o ∈ orbList_11, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_12 : List Orbit := [orb24, orb25]
private lemma orbList_12_ok : ∀ o ∈ orbList_12, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_13 : List Orbit := [orb26, orb27]
private lemma orbList_13_ok : ∀ o ∈ orbList_13, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_14 : List Orbit := [orb28, orb29]
private lemma orbList_14_ok : ∀ o ∈ orbList_14, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_15 : List Orbit := [orb30, orb31]
private lemma orbList_15_ok : ∀ o ∈ orbList_15, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_16 : List Orbit := [orb32, orb33]
private lemma orbList_16_ok : ∀ o ∈ orbList_16, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_17 : List Orbit := [orb34, orb35]
private lemma orbList_17_ok : ∀ o ∈ orbList_17, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_18 : List Orbit := [orb36, orb37]
private lemma orbList_18_ok : ∀ o ∈ orbList_18, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_19 : List Orbit := [orb38, orb39]
private lemma orbList_19_ok : ∀ o ∈ orbList_19, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_20 : List Orbit := [orb40, orb41]
private lemma orbList_20_ok : ∀ o ∈ orbList_20, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_21 : List Orbit := [orb42, orb43]
private lemma orbList_21_ok : ∀ o ∈ orbList_21, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_22 : List Orbit := [orb44, orb45]
private lemma orbList_22_ok : ∀ o ∈ orbList_22, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_23 : List Orbit := [orb46, orb47]
private lemma orbList_23_ok : ∀ o ∈ orbList_23, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_24 : List Orbit := [orb48, orb49]
private lemma orbList_24_ok : ∀ o ∈ orbList_24, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_25 : List Orbit := [orb50, orb51]
private lemma orbList_25_ok : ∀ o ∈ orbList_25, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25)))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (orbList_25_ok)))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [1139934, 1140564, 1141824, 1142034, 1149174, 1150014, 1151274, 1160724, 1178364, 1179834, 1196424] [
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,58,50),(34,175,35),(4,215,172),(30,42,99),(48,162,191),(28,82,28),(5,12,89),(9,36,15),(17,124,20),(15,123,17),(49,37,64),(47,27,46),(22,34,13),(20,84,63),(31,125,139),(39,22,3),(51,162,179),(50,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,52,57),(34,3,40),(4,175,130),(30,28,85),(48,103,124),(29,39,3),(10,36,27),(12,6,52),(17,0,41),(15,129,24),(49,95,121),(47,82,106),(23,9,1),(24,43,33),(31,2,27),(35,13,20),(51,8,26),(50,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,40,71),(34,13,55),(4,80,47),(30,232,62),(48,241,262),(27,10,73),(5,4,84),(9,27,4),(17,38,77),(15,138,35),(49,205,235),(47,186,211),(22,59,42),(20,46,26),(31,100,126),(38,24,31),(51,286,3),(50,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,38,23),(34,14,58),(4,219,186),(30,228,59),(48,221,242),(28,63,10),(6,45,38),(7,14,3),(13,1,15),(16,11,26),(49,38,66),(47,119,143),(19,22,12),(26,28,20),(33,34,43),(45,13,2),(51,38,53),(50,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,46,50),(34,62,132),(4,98,84),(30,41,116),(48,275,26),(27,102,40),(8,59,53),(11,53,49),(18,53,5),(14,61,19),(49,208,242),(47,102,130),(21,32,27),(25,33,31),(32,66,7),(41,10,21),(51,124,136),(50,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,39,9),(34,66,142),(4,194,185),(30,18,91),(48,181,218),(29,4,37),(10,16,11),(12,32,31),(17,116,26),(15,57,95),(49,105,138),(47,84,113),(23,42,38),(24,1,59),(31,73,97),(37,12,2),(51,11,32),(50,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,26,23),(34,75,154),(4,103,99),(30,227,69),(48,45,76),(27,69,9),(5,64,62),(9,76,74),(17,13,61),(15,62,107),(49,212,244),(47,191,217),(22,6,4),(20,80,78),(31,1,33),(39,6,19),(51,288,6),(50,0,7),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,15,50),(34,133,86),(4,121,153),(30,219,72),(48,133,164),(27,133,82),(5,34,43),(9,25,39),(17,135,47),(15,125,40),(49,219,257),(47,193,225),(22,46,64),(20,1,10),(31,72,105),(36,39,30),(51,293,13),(50,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,76,17),(34,76,101),(4,18,116),(30,241,113),(48,157,208),(29,21,10),(10,9,37),(12,1,26),(17,58,123),(15,106,33),(49,128,168),(47,90,134),(23,61,22),(24,48,21),(31,116,144),(37,0,6),(51,21,47),(50,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,63,57),(34,85,113),(4,64,168),(30,203,79),(48,3,46),(28,38,20),(6,20,47),(7,11,37),(13,22,45),(16,4,29),(49,68,115),(47,127,171),(19,7,33),(26,36,7),(33,10,28),(42,0,5),(51,50,71),(50,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,59,36),(34,17,119),(4,189,126),(30,8,153),(48,145,199),(27,137,131),(8,5,54),(11,9,66),(18,2,41),(14,18,53),(49,248,23),(47,115,165),(21,56,28),(25,71,51),(32,70,19),(46,2,18),(51,134,160),(50,0,11),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [1215324, 1236534, 1244514, 1245774, 1245984, 1253964, 1262574, 1274124, 1274334, 1281474, 1290924] [
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,32,17),(34,138,147),(4,220,5),(30,238,166),(48,40,106),(27,125,3),(8,20,22),(11,7,12),(18,50,26),(14,16,55),(49,261,46),(47,120,176),(21,41,47),(25,37,40),(32,54,12),(40,3,7),(51,139,171),(50,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,71),(34,102,29),(4,171,34),(30,171,115),(48,235,34),(28,13,43),(6,13,39),(7,6,27),(13,26,16),(16,46,33),(49,114,185),(47,140,206),(19,46,13),(26,23,45),(33,42,4),(42,13,9),(51,65,102),(50,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,63,57),(34,151,113),(4,142,33),(30,200,163),(48,206,4),(29,34,58),(10,46,12),(12,25,61),(17,50,27),(15,143,121),(49,173,253),(47,107,179),(23,4,40),(24,54,29),(31,89,157),(43,3,11),(51,40,79),(50,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,51,71),(34,158,127),(4,54,176),(30,170,131),(48,65,144),(27,1,65),(5,16,63),(9,61,18),(17,84,62),(15,6,131),(49,7,89),(47,213,23),(22,48,7),(20,70,13),(31,22,90),(36,4,41),(51,18,62),(50,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,48,23),(34,159,129),(4,191,83),(30,162,126),(48,43,123),(28,54,1),(6,52,24),(7,34,9),(13,19,10),(16,17,10),(49,120,196),(47,144,215),(19,14,45),(26,38,13),(33,5,31),(44,24,19),(51,70,109),(50,0,16),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,49,9),(34,39,44),(4,159,82),(30,195,172),(48,8,98),(29,0,28),(10,23,2),(12,55,37),(17,31,8),(15,67,53),(49,180,265),(47,112,187),(23,31,11),(24,13,49),(31,154,66),(35,30,31),(51,43,86),(50,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,44,1),(34,97,134),(4,79,43),(30,208,196),(48,187,276),(27,22,96),(8,39,23),(11,43,29),(18,62,58),(14,35,32),(49,20,109),(47,129,208),(21,62,48),(25,0,61),(32,59,22),(41,0,5),(51,151,197),(50,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,13,1),(34,171,90),(4,107,110),(30,149,150),(48,44,137),(27,55,4),(5,7,9),(9,6,9),(17,17,18),(15,64,66),(49,31,127),(47,218,39),(22,79,82),(20,50,52),(31,64,141),(36,24,1),(51,31,75),(50,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,11,28),(34,172,91),(4,14,19),(30,142,144),(48,23,117),(28,90,60),(6,46,48),(7,4,5),(13,44,46),(16,35,37),(49,147,237),(47,148,244),(19,34,35),(26,30,32),(33,19,50),(44,8,23),(51,72,122),(50,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,20,57),(34,45,163),(4,119,149),(30,198,206),(48,84,172),(27,6,109),(8,64,73),(11,41,52),(18,47,49),(14,30,34),(49,36,140),(47,136,224),(21,57,64),(25,39,53),(32,47,15),(46,9,1),(51,156,211),(50,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,6,9),(34,106,94),(4,136,204),(30,191,211),(48,161,265),(27,67,46),(8,35,56),(11,1,24),(18,35,42),(14,57,1),(49,40,150),(47,137,235),(21,12,30),(25,65,11),(32,8,44),(41,11,9),(51,157,216),(50,0,22),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [1300374, 1300584, 1302474, 1309824, 1310664, 1311924, 1312134, 1330824, 1339014, 1340274, 1347624] [
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,70,36),(34,164,23),(4,155,30),(30,185,217),(48,252,82),(27,128,122),(8,9,40),(11,40,71),(18,25,34),(14,25,36),(49,47,159),(47,139,247),(21,45,2),(25,12,42),(32,32,6),(40,9,14),(51,159,222),(50,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,68,64),(34,166,24),(4,63,164),(30,182,212),(48,229,56),(28,47,39),(5,8,52),(9,67,11),(17,44,65),(15,103,127),(49,162,269),(47,67,170),(22,87,35),(20,77,9),(31,124,52),(38,27,30),(51,210,268),(50,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,49,9),(34,6,44),(4,159,41),(30,130,172),(48,25,132),(27,95,89),(5,0,45),(9,56,102),(17,95,114),(15,120,144),(49,49,160),(47,227,61),(22,19,67),(20,39,89),(31,99,31),(36,40,5),(51,36,92),(50,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,56,64),(34,53,122),(4,173,78),(30,181,223),(48,58,167),(27,58,59),(8,57,24),(11,0,47),(18,13,27),(14,52,3),(49,54,169),(47,141,253),(21,3,50),(25,29,3),(32,65,34),(46,19,3),(51,163,229),(50,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,48,23),(34,59,129),(4,39,178),(30,158,204),(48,246,80),(29,43,44),(10,10,52),(12,51,28),(17,43,69),(15,34,63),(49,222,57),(47,124,231),(23,10,52),(24,56,34),(31,71,5),(35,25,7),(51,57,114),(50,0,27),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,37,36),(34,68,144),(4,177,92),(30,123,176),(48,110,224),(27,24,27),(5,61,31),(9,0,69),(17,76,102),(15,45,71),(49,58,172),(47,230,72),(22,63,29),(20,73,30),(31,0,104),(38,5,21),(51,39,97),(50,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,34,64),(34,70,146),(4,81,4),(30,112,173),(48,89,196),(28,73,75),(6,21,1),(7,57,39),(13,14,27),(16,28,41),(49,171,4),(47,158,272),(19,25,57),(26,40,22),(33,57,35),(45,4,10),(51,83,141),(50,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,12,17),(34,15,176),(4,212,199),(30,105,188),(48,2,126),(27,12,34),(5,93,86),(9,100,95),(17,36,78),(15,31,77),(49,74,194),(47,237,86),(22,49,43),(20,21,16),(31,134,79),(36,17,15),(51,46,108),(50,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,11,28),(34,69,91),(4,90,112),(30,136,220),(48,226,69),(29,5,17),(10,8,13),(12,19,23),(17,113,29),(15,86,142),(49,246,94),(47,133,257),(23,33,43),(24,47,51),(31,114,60),(35,6,12),(51,66,129),(50,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,75,43),(34,77,103),(4,2,26),(30,96,194),(48,92,220),(27,70,110),(5,58,66),(9,50,60),(17,7,63),(15,96,5),(49,79,206),(47,240,92),(22,96,9),(20,56,71),(31,45,149),(38,18,23),(51,48,113),(50,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,5,23),(34,123,8),(4,16,66),(30,155,5),(48,125,253),(27,29,76),(8,21,41),(11,72,14),(18,40,1),(14,46,5),(49,87,214),(47,149,6),(21,63,4),(25,43,63),(32,37,18),(41,4,16),(51,173,247),(50,0,33),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1349724, 1357074, 1368834, 1385634, 1387734, 1394874, 1404324, 1413774, 1413984, 1416084, 1434984] [
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,71),(34,135,29),(4,21,75),(30,90,199),(48,169,27),(27,135,48),(5,28,48),(9,98,29),(17,130,49),(15,21,79),(49,90,218),(47,245,98),(22,41,68),(20,86,5),(31,113,63),(39,2,11),(51,51,116),(50,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,69,50),(34,11,109),(4,35,120),(30,146,14),(48,214,64),(27,90,14),(8,0,25),(11,33,65),(18,32,59),(14,10,40),(49,92,231),(47,152,14),(21,18,51),(25,67,19),(32,69,51),(40,4,18),(51,178,253),(50,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,33,1),(34,89,63),(4,195,95),(30,77,205),(48,42,183),(28,40,95),(6,16,49),(7,56,29),(13,20,47),(16,18,48),(49,210,76),(47,173,36),(19,1,36),(26,25,1),(33,25,9),(45,1,15),(51,100,169),(50,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,27,9),(34,22,71),(4,222,192),(30,122,30),(48,159,36),(28,53,25),(5,85,72),(9,1,91),(17,132,82),(15,132,74),(49,226,99),(47,87,234),(22,89,73),(20,35,12),(31,70,42),(38,0,11),(51,233,17),(50,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,8,57),(34,34,92),(4,0,202),(30,68,216),(48,219,90),(28,31,6),(6,36,25),(7,54,50),(13,5,36),(16,14,49),(49,229,103),(47,175,50),(19,53,47),(26,2,51),(33,16,3),(44,0,6),(51,105,182),(50,0,38),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,19,9),(34,81,167),(4,105,106),(30,121,39),(48,272,148),(27,66,31),(8,42,43),(11,31,32),(18,56,36),(14,0,45),(49,125,278),(47,162,38),(21,6,7),(25,5,6),(32,41,30),(46,25,12),(51,188,273),(50,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,4,36),(34,140,96),(4,124,158),(30,110,48),(48,81,240),(27,126,105),(8,17,26),(11,67,4),(18,48,28),(14,33,14),(49,133,10),(47,164,43),(21,34,52),(25,23,32),(32,73,63),(41,1,20),(51,190,279),(50,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,68,64),(34,27,24),(4,140,211),(30,101,55),(48,160,50),(27,51,41),(8,69,10),(11,30,56),(18,38,21),(14,59,47),(49,143,22),(47,167,53),(21,70,16),(25,47,69),(32,28,21),(40,0,21),(51,192,283),(50,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,66,17),(34,28,26),(4,51,123),(30,95,51),(48,141,29),(28,89,84),(5,80,17),(9,54,83),(17,70,39),(15,46,10),(49,247,141),(47,95,260),(22,25,52),(20,17,51),(31,111,87),(38,14,12),(51,243,35),(50,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,45,64),(34,43,48),(4,55,134),(30,50,234),(48,192,79),(28,69,65),(6,32,50),(7,23,46),(13,33,21),(16,34,22),(49,249,144),(47,183,78),(19,16,37),(26,50,15),(33,30,22),(44,9,10),(51,111,195),(50,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,21,43),(34,162,79),(4,86,13),(30,34,4),(48,87,258),(28,56,74),(6,44,26),(7,21,1),(13,17,11),(16,30,24),(49,264,161),(47,189,89),(19,11,48),(26,27,10),(33,18,17),(42,12,4),(51,115,205),(50,0,44),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1442964, 1451784, 1461864, 1463124, 1470684, 1472574, 1479924, 1482024, 1489584, 1498824, 1508274] [
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,22,28),(34,42,160),(4,59,12),(30,70,52),(48,52,232),(29,1,12),(10,15,3),(12,46,30),(17,21,9),(15,99,92),(49,45,227),(47,157,58),(23,25,12),(24,0,46),(31,32,25),(43,0,8),(51,93,184),(50,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,15,50),(34,100,86),(4,121,109),(30,76,72),(48,210,112),(28,72,3),(5,41,35),(9,49,43),(17,124,119),(15,22,17),(49,0,182),(47,104,12),(22,3,97),(20,38,29),(31,54,51),(39,7,5),(51,252,54),(50,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,72,9),(34,161,19),(4,93,118),(30,58,64),(48,225,135),(29,53,15),(10,34,38),(12,43,49),(17,116,125),(15,91,95),(49,62,252),(47,159,75),(23,19,26),(24,36,40),(31,164,3),(37,1,7),(51,98,193),(50,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,60,23),(34,174,31),(4,6,36),(30,22,33),(48,88,278),(27,56,106),(5,98,11),(9,86,97),(17,13,19),(15,97,107),(49,174,86),(47,273,180),(22,74,86),(20,31,44),(31,96,101),(39,16,21),(51,78,175),(50,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,65,28),(34,47,111),(4,156,213),(30,66,81),(48,104,11),(28,61,11),(5,65,94),(9,47,75),(17,83,92),(15,11,23),(49,16,203),(47,109,26),(22,91,17),(20,97,15),(31,20,29),(38,7,20),(51,258,69),(50,0,49),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,46,50),(34,62,132),(4,22,84),(30,15,37),(48,168,93),(27,115,43),(5,60,88),(9,40,64),(17,135,3),(15,25,40),(49,181,98),(47,277,188),(22,21,45),(20,64,91),(31,163,11),(36,18,33),(51,80,181),(50,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,53,28),(34,108,38),(4,38,128),(30,65,89),(48,212,127),(27,68,11),(8,27,58),(11,63,16),(18,33,43),(14,12,22),(49,187,108),(47,181,105),(21,8,33),(25,49,7),(32,20,25),(46,4,20),(51,213,25),(50,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,33,1),(34,120,63),(4,42,141),(30,6,45),(48,256,173),(27,38,118),(5,30,67),(9,84,32),(17,108,133),(15,89,111),(49,189,111),(47,3,196),(22,66,11),(20,92,34),(31,69,78),(38,19,8),(51,84,186),(50,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,39,9),(34,169,142),(4,194,91),(30,54,91),(48,267,194),(28,48,16),(5,100,54),(9,45,99),(17,42,67),(15,1,28),(49,29,232),(47,116,35),(22,77,38),(20,53,4),(31,151,8),(36,20,14),(51,262,74),(50,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,27,9),(34,56,71),(4,72,9),(30,53,104),(48,105,32),(27,60,21),(8,50,28),(11,61,38),(18,12,29),(14,6,23),(49,200,136),(47,185,122),(21,71,54),(25,17,70),(32,11,17),(40,5,8),(51,219,34),(50,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,16,36),(34,114,170),(4,88,60),(30,47,111),(48,184,120),(27,120,93),(8,19,11),(11,22,11),(18,2,22),(14,37,53),(49,207,148),(47,190,126),(21,26,19),(25,35,26),(32,36,50),(46,14,23),(51,221,41),(50,0,55),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1509114, 1529274, 1536834, 1537464, 1546074, 1546284, 1546914, 1555524, 1586184, 1602774, 1612224] [
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,7,71),(34,121,5),(4,184,157),(30,23,88),(48,99,30),(29,9,61),(10,49,39),(12,10,3),(17,12,57),(15,139,38),(49,100,34),(47,172,110),(23,35,27),(24,3,55),(31,13,38),(35,21,29),(51,110,223),(50,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,45,64),(34,80,48),(4,129,181),(30,218,75),(48,129,73),(27,72,74),(5,46,68),(9,33,52),(17,2,64),(15,136,56),(49,223,170),(47,17,232),(22,85,12),(20,36,59),(31,76,118),(36,6,45),(51,96,214),(50,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,51,71),(34,126,127),(4,54,131),(30,20,131),(48,140,95),(28,76,81),(5,26,55),(9,88,26),(17,75,137),(15,49,109),(49,65,14),(47,125,77),(22,5,39),(20,98,33),(31,162,41),(39,13,14),(51,274,101),(50,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,44,1),(34,128,134),(4,10,87),(30,0,108),(48,71,22),(29,30,38),(10,45,4),(12,35,60),(17,90,10),(15,54,114),(49,122,69),(47,177,131),(23,57,14),(24,52,17),(31,53,85),(35,0,2),(51,117,238),(50,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,40,71),(34,13,55),(4,161,47),(30,19,141),(48,250,204),(27,91,116),(8,70,29),(11,18,59),(18,30,60),(14,27,58),(49,239,192),(47,198,153),(21,15,55),(25,52,14),(32,14,29),(41,2,7),(51,231,60),(50,0,60),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,38,23),(34,14,58),(4,70,186),(30,13,135),(48,227,175),(28,19,35),(5,82,36),(9,41,87),(17,52,120),(15,112,42),(49,70,25),(47,128,83),(22,44,101),(20,24,82),(31,67,115),(36,10,22),(51,278,106),(50,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,31,28),(34,18,65),(4,27,143),(30,237,119),(48,153,113),(29,59,7),(10,22,54),(12,7,36),(17,71,141),(15,117,48),(49,132,80),(47,178,138),(23,20,54),(24,12,42),(31,122,155),(37,9,11),(51,120,244),(50,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,26,23),(34,75,154),(4,180,99),(30,11,148),(48,55,13),(27,16,53),(8,38,12),(11,58,28),(18,19,54),(14,54,29),(49,245,201),(47,199,160),(21,49,21),(25,73,48),(32,40,62),(40,1,13),(51,234,68),(50,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,42,28),(34,98,137),(4,146,182),(30,178,102),(48,62,37),(28,77,29),(6,9,14),(7,13,20),(13,44,32),(16,1,37),(49,104,75),(47,222,200),(19,18,27),(26,8,16),(33,52,15),(44,20,3),(51,153,292),(50,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,39,9),(34,30,142),(4,40,137),(30,222,183),(48,209,188),(27,52,5),(8,55,13),(11,13,46),(18,35,23),(14,15,1),(49,3,262),(47,207,195),(21,65,22),(25,28,66),(32,46,4),(41,22,14),(51,246,90),(50,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,25,36),(34,93,73),(4,58,193),(30,215,186),(48,9,1),(27,112,78),(8,31,1),(11,51,20),(18,25,14),(14,44,36),(49,9,277),(47,214,202),(21,23,66),(25,55,21),(32,5,33),(40,19,17),(51,249,95),(50,0,66),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [1633434, 1641414, 1642884, 1650864, 1659474, 1671024, 1671234, 1678374, 1679214, 1680474, 1688034] [
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,54,17),(34,54,125),(4,7,217),(30,145,140),(48,216,215),(28,4,2),(6,18,15),(7,38,33),(13,9,7),(16,16,15),(49,145,142),(47,242,238),(19,30,28),(26,33,29),(33,56,27),(42,10,15),(51,165,23),(50,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,55,1),(34,107,36),(4,205,216),(30,180,184),(48,174,176),(29,27,29),(10,51,55),(12,0,5),(17,140,142),(15,65,68),(49,197,199),(47,203,204),(23,51,55),(24,6,8),(31,132,58),(43,10,5),(51,145,296),(50,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,41,43),(34,112,52),(4,23,46),(30,138,147),(48,19,21),(28,45,50),(6,0,3),(7,8,16),(13,0,2),(16,40,43),(49,152,156),(47,246,248),(19,55,2),(26,47,55),(33,20,51),(44,15,5),(51,168,30),(50,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,42,28),(34,165,137),(4,218,45),(30,175,190),(48,261,269),(29,54,2),(10,29,40),(12,27,45),(17,113,126),(15,133,142),(49,204,211),(47,205,210),(23,13,28),(24,27,37),(31,43,128),(35,22,16),(51,147,2),(50,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,38,23),(34,49,58),(4,147,1),(30,189,213),(48,158,171),(27,8,36),(8,46,2),(11,6,34),(18,40,51),(14,62,5),(49,43,55),(47,223,239),(21,37,67),(25,13,36),(32,10,49),(41,17,19),(51,263,121),(50,0,71),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,5,23),(34,123,8),(4,166,66),(30,128,174),(48,20,39),(27,39,79),(5,21,71),(9,62,20),(17,104,136),(15,130,13),(49,50,72),(47,45,68),(22,53,15),(20,74,20),(31,109,44),(36,8,23),(51,132,291),(50,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,50),(34,124,10),(4,73,207),(30,118,168),(48,277,12),(28,80,15),(6,56,28),(7,35,10),(13,29,38),(16,9,19),(49,167,183),(47,251,271),(19,19,49),(26,41,17),(33,37,8),(44,1,7),(51,176,45),(50,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,13,1),(34,171,90),(4,183,110),(30,177,226),(48,54,75),(27,130,49),(8,71,44),(11,5,60),(18,20,37),(14,56,8),(49,60,81),(47,233,256),(21,29,9),(25,56,27),(32,68,38),(46,0,13),(51,267,128),(50,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,4,36),(34,0,96),(4,48,206),(30,154,207),(48,244,260),(29,13,40),(10,25,5),(12,57,39),(17,53,87),(15,47,75),(49,230,250),(47,212,236),(23,39,16),(24,16,57),(31,75,15),(35,1,19),(51,152,19),(50,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,69,50),(34,11,109),(4,188,120),(30,117,179),(48,108,128),(27,97,18),(5,79,49),(9,13,82),(17,89,115),(15,58,81),(49,63,84),(47,47,76),(22,2,69),(20,100,75),(31,12,117),(38,13,29),(51,133,297),(50,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,74,57),(34,60,16),(4,111,71),(30,165,229),(48,119,142),(28,94,41),(5,50,38),(9,73,55),(17,11,55),(15,101,2),(49,178,202),(47,163,184),(22,18,1),(20,66,47),(31,95,40),(36,12,43),(51,22,180),(50,0,77),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [1697484, 1699374, 1706724, 1708824, 1709034, 1726464, 1727724, 1735914, 1737384, 1744524, 1744734] [
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,61,9),(34,118,116),(4,127,125),(30,160,233),(48,205,234),(28,37,96),(5,24,22),(9,23,22),(17,132,40),(15,29,74),(49,186,216),(47,166,194),(22,61,60),(20,94,93),(31,161,112),(38,17,16),(51,24,183),(50,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,42,28),(34,130,137),(4,218,223),(30,98,190),(48,0,33),(27,85,28),(5,10,13),(9,10,14),(17,46,91),(15,43,88),(49,77,110),(47,55,88),(22,90,92),(20,60,62),(31,142,88),(36,25,27),(51,138,9),(50,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,49,9),(34,6,44),(4,8,41),(30,159,1),(48,35,67),(27,42,127),(8,68,3),(11,42,55),(18,56,15),(14,21,45),(49,82,117),(47,243,2),(21,59,68),(25,46,57),(32,13,61),(46,10,16),(51,275,146),(50,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,29,57),(34,20,67),(4,11,53),(30,94,197),(48,86,121),(27,13,99),(5,73,90),(9,59,79),(17,23,80),(15,108,20),(49,83,124),(47,57,96),(22,36,50),(20,87,3),(31,50,160),(38,26,3),(51,144,14),(50,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,27,9),(34,22,71),(4,148,192),(30,87,192),(48,60,101),(28,64,27),(6,31,41),(7,31,44),(13,48,18),(16,2,21),(49,195,234),(47,263,24),(19,5,17),(26,49,4),(33,12,55),(45,14,3),(51,187,64),(50,0,82),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,18,23),(34,131,83),(4,135,15),(30,120,236),(48,116,155),(29,31,19),(10,35,6),(12,22,50),(17,88,14),(15,83,15),(49,266,33),(47,220,274),(23,53,18),(24,41,10),(31,84,47),(43,1,9),(51,164,49),(50,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,4,36),(34,140,96),(4,48,158),(30,84,207),(48,254,24),(27,136,111),(5,2,51),(9,57,2),(17,117,51),(15,94,27),(49,101,151),(47,62,111),(22,26,70),(20,43,96),(31,19,138),(36,44,32),(51,148,29),(50,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,50),(34,21,10),(4,154,68),(30,109,242),(48,198,249),(29,60,49),(10,14,56),(12,53,29),(17,66,143),(15,12,85),(49,273,42),(47,226,7),(23,15,56),(24,61,38),(31,150,121),(35,26,24),(51,166,52),(50,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,66,17),(34,28,26),(4,200,123),(30,74,209),(48,41,96),(28,0,87),(6,23,4),(7,0,41),(13,25,3),(16,20,51),(49,215,270),(47,269,41),(19,26,3),(26,44,24),(33,29,14),(45,6,5),(51,194,77),(50,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,75,43),(34,77,103),(4,74,26),(30,132,32),(48,102,149),(27,17,15),(8,33,14),(11,39,21),(18,16,55),(14,9,48),(49,113,166),(47,252,28),(21,39,24),(25,59,38),(32,58,42),(41,23,25),(51,284,161),(50,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,73,71),(34,78,105),(4,214,163),(30,127,27),(48,74,130),(28,68,66),(5,39,23),(9,66,42),(17,30,106),(15,72,14),(49,220,1),(47,174,228),(22,80,62),(20,37,7),(31,10,136),(36,0,9),(51,37,212),(50,0,88),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [1745364, 1753974, 1756074, 1763424, 1765734, 1784634, 1791774, 1810674, 1812984, 1831884, 1839864] [
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,67,1),(34,82,110),(4,170,122),(30,100,7),(48,5,61),(29,24,22),(10,58,41),(12,20,12),(17,45,127),(15,78,18),(49,2,52),(47,229,16),(23,46,29),(24,18,4),(31,62,23),(37,3,8),(51,170,56),(50,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,71),(34,135,29),(4,96,75),(30,125,36),(48,180,245),(27,77,86),(8,8,4),(11,73,68),(18,4,52),(14,39,17),(49,119,177),(47,254,32),(21,0,69),(25,8,1),(32,16,3),(40,20,6),(51,287,167),(50,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,41,43),(34,148,52),(4,100,89),(30,71,224),(48,233,15),(27,45,62),(5,97,91),(9,103,96),(17,59,4),(15,8,100),(49,123,179),(47,73,132),(22,56,51),(20,28,23),(31,61,30),(36,19,35),(51,154,44),(50,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,48,23),(34,25,129),(4,113,132),(30,114,43),(48,266,53),(27,0,25),(8,52,60),(11,35,45),(18,61,44),(14,4,49),(49,130,190),(47,258,42),(21,31,35),(25,25,30),(32,45,31),(46,5,22),(51,290,172),(50,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,26,23),(34,37,154),(4,28,56),(30,61,225),(48,17,85),(28,32,49),(6,19,29),(7,28,36),(13,1,39),(16,42,26),(49,240,28),(47,0,64),(19,44,50),(26,34,42),(33,44,33),(45,9,8),(51,202,94),(50,0,93),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(34,157,12),(4,61,160),(30,44,239),(48,190,259),(28,21,58),(6,40,5),(7,26,52),(13,37,28),(16,38,27),(49,255,48),(47,5,80),(19,38,4),(26,12,35),(33,32,26),(44,16,18),(51,209,104),(50,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,11,28),(34,32,91),(4,165,62),(30,93,63),(48,247,48),(27,54,107),(8,49,16),(11,70,37),(18,33,24),(14,31,22),(49,155,225),(47,264,66),(21,60,25),(25,16,58),(32,64,56),(46,15,24),(51,0,189),(50,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,61,9),(34,152,116),(4,203,169),(30,83,73),(48,138,228),(27,35,119),(8,72,61),(11,69,62),(18,12,7),(14,26,23),(49,163,251),(47,270,81),(21,53,36),(25,62,50),(32,52,48),(40,15,10),(51,4,199),(50,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,39,9),(34,169,142),(4,115,91),(30,26,16),(48,163,255),(28,57,17),(6,37,30),(7,55,51),(13,13,12),(16,7,5),(49,274,88),(47,13,101),(19,56,52),(26,5,56),(33,48,46),(44,2,22),(51,218,119),(50,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,14,64),(34,115,173),(4,150,198),(30,10,31),(48,59,154),(28,46,26),(6,51,6),(7,53,7),(13,51,4),(16,3,6),(49,12,112),(47,19,117),(19,51,6),(26,37,48),(33,36,40),(42,6,11),(51,224,127),(50,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,15,50),(34,168,86),(4,121,197),(30,46,72),(48,28,131),(29,55,46),(10,21,42),(12,18,34),(17,107,128),(15,26,44),(49,73,176),(47,259,85),(23,8,30),(24,11,32),(31,74,83),(43,6,2),(51,196,107),(50,0,99),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [1841124, 1841334, 1848684, 1849314, 1869474, 1876824, 1877664, 1895934, 1905174, 1906014, 1934364] [
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,64),(34,2,99),(4,31,114),(30,9,40),(48,165,271),(27,57,33),(5,76,15),(9,44,80),(17,2,22),(15,36,56),(49,184,11),(47,93,192),(22,58,94),(20,95,25),(31,9,18),(36,26,3),(51,177,88),(50,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,76,17),(34,4,101),(4,167,25),(30,2,35),(48,143,248),(28,92,78),(6,34,53),(7,24,48),(13,41,49),(16,25,32),(49,17,126),(47,21,123),(19,20,40),(26,54,19),(33,1,2),(44,11,25),(51,228,131),(50,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,7,71),(34,51,5),(4,184,65),(30,60,88),(48,178,6),(28,62,52),(5,47,99),(9,101,53),(17,75,96),(15,82,109),(49,24,139),(47,201,31),(22,72,24),(20,58,2),(31,93,110),(39,23,17),(51,67,269),(50,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(34,57,12),(4,138,24),(30,38,78),(48,114,223),(29,20,16),(10,1,30),(12,47,17),(17,90,109),(15,90,114),(49,78,188),(47,262,91),(23,41,5),(24,31,58),(31,140,152),(35,15,5),(51,198,112),(50,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,40,71),(34,13,55),(4,80,47),(30,232,62),(48,146,262),(27,98,121),(5,69,53),(9,90,77),(17,84,118),(15,87,131),(49,205,44),(47,99,211),(22,93,75),(20,83,65),(31,48,68),(36,46,13),(51,185,103),(50,0,104),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,46,50),(34,62,132),(4,98,84),(30,41,116),(48,179,26),(27,61,83),(8,34,32),(11,26,23),(18,6,31),(14,41,60),(49,208,53),(47,11,130),(21,61,58),(25,64,60),(32,39,53),(46,21,7),(51,28,237),(50,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,39,9),(34,66,142),(4,194,185),(30,18,91),(48,97,218),(29,45,56),(10,61,57),(12,15,14),(17,31,73),(15,4,53),(49,105,221),(47,268,113),(23,60,58),(24,24,20),(31,17,46),(35,27,11),(51,206,126),(50,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,20,57),(34,9,163),(4,44,104),(30,25,129),(48,51,182),(28,85,23),(5,70,101),(9,48,78),(17,103,28),(15,135,52),(49,59,193),(47,209,74),(22,100,27),(20,102,22),(31,106,135),(38,9,4),(51,76,295),(50,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,8,57),(34,72,92),(4,152,20),(30,24,137),(48,156,18),(27,103,30),(8,30,62),(11,64,19),(18,47,8),(14,2,34),(49,236,91),(47,20,150),(21,10,38),(25,54,9),(32,57,2),(46,6,8),(51,33,254),(50,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,76,17),(34,76,101),(4,18,116),(30,241,113),(48,66,208),(29,6,33),(10,53,17),(12,42,9),(17,101,34),(15,61,128),(49,128,260),(47,276,134),(23,17,47),(24,14,39),(31,59,94),(35,9,14),(51,217,140),(50,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,38,23),(34,84,58),(4,70,49),(30,221,135),(48,47,197),(29,25,8),(10,50,44),(12,11,4),(17,43,129),(15,115,63),(49,153,18),(47,8,154),(23,44,32),(24,5,60),(31,92,143),(35,23,18),(51,225,155),(50,0,110),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [1935624, 1943184, 1943814, 1945074, 1972164, 1973634, 1983084, 1990224, 1999674, 2009124, 2011434] [
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,25,36),(34,93,73),(4,210,193),(30,193,97),(48,189,63),(27,123,84),(5,27,18),(9,35,28),(17,76,24),(15,124,71),(49,258,137),(47,118,267),(22,8,99),(20,85,79),(31,26,77),(38,1,28),(51,203,135),(50,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,30,43),(34,139,149),(4,133,144),(30,231,161),(48,203,78),(28,12,91),(5,92,102),(9,92,94),(17,144,97),(15,37,134),(49,96,254),(47,219,108),(22,22,28),(20,45,49),(31,120,4),(36,36,38),(51,89,27),(50,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,24,50),(34,143,156),(4,85,101),(30,214,143),(48,134,7),(29,50,42),(10,28,31),(12,40,44),(17,16,110),(15,41,137),(49,158,32),(47,9,161),(23,3,6),(24,26,28),(31,159,56),(37,16,17),(51,230,158),(50,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,14,64),(34,150,173),(4,224,17),(30,187,106),(48,274,150),(27,47,23),(5,83,95),(9,81,89),(17,54,5),(15,50,3),(49,267,149),(47,121,275),(22,47,55),(20,6,11),(31,91,147),(39,12,15),(51,204,143),(50,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,63,57),(34,151,113),(4,142,33),(30,200,163),(48,111,4),(29,11,14),(10,24,59),(12,8,38),(17,94,74),(15,93,69),(49,173,67),(47,18,179),(23,23,59),(24,15,44),(31,39,108),(37,10,4),(51,235,174),(50,0,115),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,48,23),(34,159,129),(4,191,83),(30,162,126),(48,231,123),(28,22,30),(6,35,8),(7,17,49),(13,35,30),(16,0,44),(49,120,15),(47,48,215),(19,32,8),(26,0,31),(33,47,7),(42,7,3),(51,260,201),(50,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,35,50),(34,50,61),(4,208,139),(30,157,133),(48,38,217),(28,70,83),(6,12,54),(7,45,25),(13,29,23),(16,23,19),(49,131,26),(47,51,221),(19,0,41),(26,18,57),(33,6,39),(44,12,13),(51,264,208),(50,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,44,1),(34,97,134),(4,79,43),(30,208,196),(48,100,276),(27,114,7),(8,15,6),(11,17,2),(18,20,17),(14,13,8),(49,20,198),(47,34,208),(21,11,72),(25,22,10),(32,35,72),(46,11,17),(51,58,1),(50,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,31,28),(34,155,65),(4,102,97),(30,202,201),(48,177,91),(27,37,80),(8,67,63),(11,57,54),(18,11,9),(14,43,42),(49,30,209),(47,37,216),(21,43,40),(25,45,41),(32,67,27),(41,13,24),(51,59,5),(50,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,20,57),(34,45,163),(4,119,149),(30,198,206),(48,263,172),(27,94,19),(8,36,45),(11,15,25),(18,0,3),(14,7,11),(49,36,224),(47,40,224),(21,1,13),(25,68,2),(32,23,60),(40,11,2),(51,63,12),(50,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,74,57),(34,60,16),(4,32,71),(30,134,152),(48,14,207),(28,5,44),(6,11,17),(7,15,22),(13,5,8),(16,45,49),(49,157,61),(47,59,250),(19,24,31),(26,11,21),(33,24,54),(44,21,14),(51,272,227),(50,0,121),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_11 : checkRows orbitTable [2030334, 2039574, 2039784, 2047134, 2047764, 2056374, 2058474, 2066034, 2067924, 2077374, 2084724] [
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,47,36),(34,7,46),(4,67,179),(30,124,164),(48,185,109),(28,93,51),(6,22,55),(7,12,40),(13,40,50),(16,39,50),(49,164,85),(47,69,265),(19,15,42),(26,43,14),(33,11,49),(42,1,8),(51,277,236),(50,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,37,36),(34,68,144),(4,177,92),(30,123,176),(48,16,224),(27,117,71),(5,32,96),(9,72,37),(17,117,6),(15,140,27),(49,58,263),(47,142,72),(22,95,57),(20,0,69),(31,119,49),(36,21,37),(51,232,191),(50,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,34,64),(34,70,146),(4,81,4),(30,112,173),(48,270,196),(28,36,9),(6,2,42),(7,42,18),(13,33,42),(16,12,22),(49,171,97),(47,71,272),(19,39,21),(26,3,39),(33,41,13),(44,4,17),(51,281,241),(50,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,41,43),(34,112,52),(4,100,46),(30,169,224),(48,31,237),(28,8,79),(5,3,77),(9,34,3),(17,48,85),(15,51,80),(49,175,107),(47,255,182),(22,14,84),(20,67,40),(31,37,133),(39,20,10),(51,118,81),(50,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,35,50),(34,117,61),(4,57,3),(30,151,210),(48,239,166),(29,48,36),(10,33,18),(12,2,48),(17,66,99),(15,59,85),(49,233,165),(47,30,241),(23,0,48),(24,35,23),(31,81,21),(35,10,28),(51,255,220),(50,0,126),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,30,43),(34,177,149),(4,209,190),(30,167,235),(48,136,72),(27,134,113),(8,51,47),(11,50,44),(18,16,39),(14,28,48),(49,71,6),(47,52,266),(21,17,14),(25,24,18),(32,26,1),(41,8,3),(51,73,42),(50,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,12,17),(34,15,176),(4,212,199),(30,105,188),(48,186,126),(27,100,81),(5,59,56),(9,70,63),(17,81,121),(15,126,30),(49,74,8),(47,145,86),(22,81,76),(20,61,54),(31,80,28),(39,4,1),(51,239,200),(50,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,18,23),(34,64,83),(4,135,151),(30,156,236),(48,201,139),(28,97,88),(5,33,40),(9,30,38),(17,1,56),(15,39,84),(49,191,135),(47,261,197),(22,0,10),(20,18,27),(31,6,123),(38,22,25),(51,123,91),(50,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,75,43),(34,77,103),(4,2,26),(30,96,194),(48,273,220),(27,26,20),(5,29,37),(9,19,31),(17,59,105),(15,55,100),(49,79,21),(47,147,92),(22,31,40),(20,90,99),(31,148,98),(36,34,42),(51,242,207),(50,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,62,71),(34,135,29),(4,21,75),(30,90,199),(48,83,27),(27,87,92),(5,87,19),(9,68,93),(17,38,93),(15,118,35),(49,90,35),(47,151,98),(22,71,102),(20,8,42),(31,57,7),(38,2,15),(51,245,215),(50,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,69,50),(34,11,109),(4,35,120),(30,146,14),(48,118,64),(27,44,63),(8,48,7),(11,8,36),(18,53,18),(14,51,19),(49,92,41),(47,60,14),(21,46,73),(25,15,44),(32,43,24),(41,18,6),(51,82,55),(50,0,132),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_12 : checkRows orbitTable [2094174, 2096274, 2104464, 2123364, 2124624, 2132184, 2132814, 2134284, 2141424, 2141634, 2142264] [
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,55,1),(34,74,36),(4,52,174),(30,139,21),(48,202,152),(27,104,129),(8,18,65),(11,48,10),(18,45,10),(14,20,50),(49,102,51),(47,63,22),(21,5,42),(25,34,4),(32,0,55),(40,16,12),(51,85,61),(50,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,35,50),(34,87,61),(4,57,187),(30,80,210),(48,251,211),(27,75,101),(5,25,74),(9,65,24),(17,135,68),(15,104,40),(49,106,56),(47,156,114),(22,65,20),(20,81,32),(31,24,145),(36,11,2),(51,248,226),(50,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,34,64),(34,136,146),(4,162,94),(30,107,3),(48,195,151),(29,32,47),(10,26,7),(12,59,41),(17,79,15),(15,19,98),(49,276,238),(47,44,10),(23,45,21),(24,19,2),(31,158,127),(35,3,4),(51,271,250),(50,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,10,43),(34,88,1),(4,196,201),(30,92,17),(48,94,57),(29,26,52),(10,43,47),(12,56,58),(17,37,131),(15,9,105),(49,13,259),(47,49,25),(23,34,36),(24,50,53),(31,130,107),(43,7,4),(51,276,259),(50,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,74,57),(34,95,16),(4,111,117),(30,67,229),(48,230,200),(27,124,50),(5,14,20),(9,12,17),(17,72,25),(15,16,116),(49,129,93),(47,163,135),(22,98,1),(20,66,72),(31,65,40),(36,28,7),(51,257,240),(50,0,137),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,64),(34,141,99),(4,31,69),(30,103,40),(48,243,222),(28,14,67),(5,81,103),(9,71,85),(17,138,98),(15,70,32),(49,241,213),(47,1,249),(22,16,30),(20,19,41),(31,146,129),(39,0,18),(51,137,125),(50,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,73,71),(34,145,105),(4,214,29),(30,86,27),(48,170,147),(29,51,23),(10,20,32),(12,24,33),(17,12,111),(15,76,38),(49,19,272),(47,54,29),(23,2,7),(24,9,25),(31,35,14),(35,17,8),(51,280,266),(50,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,59,36),(34,153,119),(4,37,77),(30,57,230),(48,10,264),(28,86,42),(6,33,43),(7,32,47),(13,6,43),(16,47,31),(49,243,217),(47,94,70),(19,9,23),(26,53,9),(33,45,38),(45,0,11),(51,7,294),(50,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,68,64),(34,27,24),(4,140,211),(30,101,55),(48,70,50),(27,2,88),(8,37,66),(11,3,27),(18,57,46),(14,38,24),(49,143,116),(47,79,53),(21,20,44),(25,72,20),(32,9,71),(41,15,12),(51,99,87),(50,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,66,17),(34,28,26),(4,51,123),(30,95,51),(48,49,29),(28,55,18),(5,44,78),(9,21,51),(17,112,86),(15,141,102),(49,247,228),(47,4,260),(22,54,88),(20,55,88),(31,55,36),(36,31,29),(51,142,130),(50,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,60,23),(34,33,31),(4,6,76),(30,82,33),(48,257,238),(29,18,57),(10,0,19),(12,54,16),(17,134,100),(15,0,110),(49,27,5),(47,56,33),(23,24,49),(24,30,45),(31,103,82),(37,14,13),(51,282,270),(50,0,143),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_13 : checkRows orbitTable [2143524, 2152974, 2162634, 2170614, 2172084, 2179434] [
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,47,36),(34,41,46),(4,145,221),(30,56,240),(48,122,107),(27,108,64),(5,42,75),(9,7,46),(17,32,139),(15,7,122),(49,146,118),(47,168,146),(22,83,23),(20,14,57),(31,34,16),(39,8,9),(51,261,251),(50,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,34,64),(34,104,146),(4,162,50),(30,49,3),(48,213,193),(27,32,132),(5,5,57),(9,58,5),(17,2,122),(15,73,56),(49,154,134),(47,169,155),(22,33,78),(20,48,101),(31,102,86),(36,47,16),(51,265,256),(50,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,21,43),(34,162,79),(4,86,13),(30,34,4),(48,268,258),(28,24,7),(6,27,10),(7,2,43),(13,34,31),(16,13,8),(49,264,256),(47,100,89),(19,29,10),(26,46,26),(33,0,53),(45,7,12),(51,16,10),(50,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,22,28),(34,42,160),(4,59,12),(30,70,52),(48,236,232),(29,41,35),(10,60,48),(12,21,13),(17,71,60),(15,60,48),(49,45,39),(47,65,58),(23,50,37),(24,22,7),(31,137,131),(37,5,15),(51,289,285),(50,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,7,71),(34,51,5),(4,108,65),(30,29,12),(48,77,68),(28,71,59),(6,7,57),(7,30,19),(13,26,24),(16,36,33),(49,271,268),(47,103,97),(19,54,43),(26,6,52),(33,23,21),(42,2,14),(51,20,15),(50,0,148),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,15,50),(34,100,86),(4,121,109),(30,76,72),(48,115,112),(28,34,33),(5,6,1),(9,16,8),(17,35,33),(15,119,113),(49,0,275),(47,15,12),(22,37,32),(20,76,68),(31,156,153),(38,10,6),(51,150,149),(50,0,149),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (forall_append (checkRows_sound orbitTable_ok rowChunk_10) (forall_append (checkRows_sound orbitTable_ok rowChunk_11) (forall_append (checkRows_sound orbitTable_ok rowChunk_12) (checkRows_sound orbitTable_ok rowChunk_13)))))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 :=
  A249609OrbitProof.all_rows
