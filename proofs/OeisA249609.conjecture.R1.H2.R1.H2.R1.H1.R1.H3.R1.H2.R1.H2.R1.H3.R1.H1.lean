import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificate for column 22 (148 rows, 52 orbits). -/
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
  (136080,235142600309,0), (177575,268431913012,0), (181440,1018853303084,1), (204120,881360197334,1), (226800,743867091584,0), (249480,606373985834,1),
  (272160,468880880084,1), (294840,331387774334,1), (317520,193894668584,0), (336335,172186738987,1), (340200,56401562834,1), (362880,977605371359,0),
  (385560,840112265609,0), (408240,702619159859,1), (430920,565126054109,0), (453600,427632948359,1), (476280,290139842609,1), (495095,75941564962,1),
  (498960,152646736859,1), (521640,15153631109,0), (544320,936357439634,1), (567000,798864333884,1), (589680,661371228134,0), (612360,523878122384,1),
  (635040,386385016634,0), (653855,1038393305212,0), (657720,248891910884,0), (703080,1032602613659,0), (725760,895109507909,0), (748440,757616402159,1),
  (771120,620123296409,1), (793800,482630190659,1), (812615,942148131187,1), (839160,207643979159,0), (884520,991354681934,0), (907200,853861576184,0),
  (929880,716368470434,1), (971375,845902957162,1), (975240,441382258934,1), (1020600,166396047434,1), (1043280,28902941684,0), (1065960,950106750209,1),
  (1088640,812613644459,0), (1130135,749657783137,1), (1134000,537627432959,0), (1156680,400134327209,0), (1179360,262641221459,1), (1202040,125148115709,1),
  (1224720,1046351924234,1), (1247400,908858818484,1), (1270080,771365712734,1), (1288895,653412609112,0), (1292760,633872606984,0), (1315440,496379501234,0),
  (1338120,358886395484,0), (1360800,221393289734,1), (1383480,83900183984,0), (1406160,1005103992509,1), (1428840,867610886759,1), (1447655,557167435087,1),
  (1451520,730117781009,0), (1474200,592624675259,0), (1496880,455131569509,0), (1519560,317638463759,0), (1542240,180145358009,1), (1564920,42652252259,0),
  (1587600,963856060784,0), (1606415,460922261062,1), (1610280,826362955034,1), (1632960,688869849284,0), (1678320,413883637784,0), (1701000,276390532034,0),
  (1723680,138897426284,0), (1746360,1404320534,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (1077858849375, 1999363834, [
  (177575,1983771212,1), (1368275,126100850837,1), (2551500,967872878209,1), (5280575,379934276837,0), (9695700,7598630584,1), (10383575,757884782462,1),
  (12084575,165295718087,1), (12757500,519931538209,1), (14125775,532047690212,1), (16499700,68257353709,0), (18038075,785881116212,0), (18711000,977204989459,0),
  (19228775,909998195837,0), (19739075,193292051837,0), (20752200,240901411834,1), (22453200,525530804959,1), (23141075,85972772462,1), (24842075,571242557462,0),
  (26032775,695359637087,0), (29767500,132648921334,1), (30958200,870818921209,0), (31646075,356603998712,0), (31986275,238086185837,0), (35721000,589922372584,0),
  (35898575,491919611837,0), (37089275,616036691462,0), (37599575,977189396837,1), (38272500,477937037584,1), (39973500,762566430709,1), (43893275,401398132712,1),
  (46444775,51443960837,1), (48656075,897866451212,0), (49329000,711239818834,1), (49506575,62642494337,0), (52220700,656180362459,0), (55460075,683227892462,1),
  (56473200,828824420584,1), (57501275,1049979864587,0), (57834000,1056527935084,0), (59024700,716839085584,0), (60725700,1001468478709,1), (63787500,435942536959,1),
  (64305275,835341305837,0), (66339000,323957201959,1), (69230700,268897745584,0), (69918575,496585667462,1), (71782200,156912410584,0), (74333700,44927075584,0),
  (76722575,281947108712,0), (81825575,659897614337,0), (82165775,541379801462,1), (83349000,1014533434459,1), (86928575,1037848119962,0), (87091200,562859249959,1),
  (89302500,393948036334,0), (91854000,281962701334,0), (93555000,566592094459,0), (98998200,399547303084,1), (99686075,365936109962,1), (102237575,15981938087,0),
  (103428275,140099017712,1), (105639575,986521508087,1), (107503200,744835419334,0), (108531275,518049523337,1), (110054700,632850084334,0), (111755700,917479477459,1),
  (112443575,771882949337,1), (112606200,520864749334,0), (114144575,179293884962,1), (114307200,805494142459,0), (115335275,303410964587,1), (116008200,12264686209,0),
  (120098075,799879283087,0), (120260700,184908744334,0), (125363700,1038796923709,0), (125874000,585256316959,0), (126391775,224088018962,1), (126902075,585240724337,0),
  (129616200,133582132459,0), (133195775,9449460212,1), (134896775,494719245212,0), (136930500,818559098209,1), (137958575,505917778712,1), (138121200,478870248709,1),
  (145435500,85988365084,0), (147136500,370617758209,0), (152757275,200757740837,1), (153607775,443392633337,1), (156669575,454591166837,1), (159221075,104636994962,0),
  (159383700,264231689959,1), (159561275,1063978031462,0), (161084700,548861083084,1), (162623075,1075176564962,0), (163636200,436875748084,0), (164664275,364069687712,1),
  (165337200,721505141209,0), (169589700,894149199334,0), (170950500,43993864459,0), (171128075,267948941837,0), (172651500,328623257584,0), (176231075,645899447462,0),
  (176393700,954807922459,1), (177421775,770016527087,1), (178945200,842822587459,1), (181156500,673911373834,0), (183197700,1015466645584,1), (183885575,673895781212,0),
  (187450200,110251854334,1), (188988575,1051846286837,0), (190689575,459257222462,0), (191702700,282895912459,0), (196132775,718689915212,1), (196465500,1999363834,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (1077858849375, 2246075408, [
  (5613300,956921056283,1), (5953500,622831473533,1), (9865800,14377820033,1), (11056500,1000781979158,0), (11566800,499647605033,0), (17860500,786143420408,0),
  (19909175,853127679619,1), (20412000,436189248533,1), (22623300,420324659408,0), (23473800,662959551908,1), (26713175,451846895869,1), (26883275,711279588619,1),
  (27563675,671151510244,1), (28584275,72029967994,1), (29427300,205686100658,1), (30115175,251206503994,0), (31468500,356866302908,1), (31986275,949248425494,1),
  (32836775,90694190494,0), (35218175,489175340869,1), (37769675,69230334619,0), (37939775,328663027369,0), (38272500,142227744158,0), (40491275,986576870494,1),
  (43885800,19043875658,1), (45594275,146686857994,0), (50689800,882264166283,1), (55792800,182355822533,1), (56133000,926125089158,0), (58181675,1021105682119,0),
  (59882675,381856061494,1), (60895800,560306328158,1), (62434175,1039769904619,1), (63284675,181215669619,1), (70939175,1077098349619,1), (73490675,657153343369,0),
  (73653300,966253167533,0), (74341175,876457957744,0), (76042175,237208337119,0), (76204800,616298995658,1), (76212275,496641029869,0), (77395500,524844305408,0),
  (79606800,508979716283,1), (80464775,515305252369,1), (81315275,734609866744,1), (82498500,902794811033,0), (86410800,294341157533,1), (88111800,779610942533,0),
  (89302500,688156252283,1), (94065300,322337491283,0), (98155175,549834063994,1), (100359000,608833306658,1), (100869300,107698932533,1), (101557175,349193672119,0),
  (105809675,367857894619,1), (107163000,394194747908,1), (108864000,879464532908,0), (109211675,167217502744,1), (109381775,426650195494,1), (110062175,386522117119,1),
  (111763175,825131345869,0), (111925800,28375986908,0), (116015675,843795568369,1), (116866175,1063100182744,0), (117036275,244674026119,0), (120438275,44033634244,1),
  (121288775,263338248619,0), (126724500,585503028533,1), (127575000,828137921033,1), (130636800,1054908224408,0), (133188300,704954052533,0), (133528500,370864469783,0),
  (136590300,597634773158,0), (138631500,748814975408,0), (140680175,736476288994,0), (141530675,955780903369,0), (145095300,868265999408,1), (145102775,1014573204244,1),
  (150198300,168357655658,0), (151389000,76902965408,0), (151736675,353859727744,1), (151906775,613292420494,1), (152587175,573164342119,1), (152757275,832597034869,0),
  (153607775,1051901649244,0), (155138675,153219335869,1), (157009775,851261257369,0), (157852800,196353989408,1), (157860275,1070565871744,0), (162955800,574304495033,0),
  (164656800,1059574280033,1), (170100000,25576353533,1), (170610300,602300828783,1), (171801000,510846138533,0), (175713300,980251334408,1), (176401175,246540448369,1),
  (180653675,265204670869,0), (180816300,280342990658,1), (181504175,484509285244,0), (182517300,765612775658,0), (183205175,923118513994,0), (184558500,916792977908,0),
  (184906175,283868893369,0), (187627775,123356579869,1), (188308175,83228501494,1), (188470800,308339324408,1), (188478275,342661194244,0), (189661500,216884634158,0),
  (190171800,793609109408,0), (192730775,361325416744,1), (193573800,686289830033,1), (194261675,540501952744,1), (195274800,93700765658,1), (196465500,2246075408,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (1077858849375, 4735349074, [
  (2388875,1001401663532,0), (2551500,116720684074,1), (3409475,925811562407,0), (4940375,273496986032,0), (5103000,228706019074,1), (5953500,266034464074,0),
  (5960975,197906884907,1), (6804000,303362909074,0), (7491875,623451157907,1), (8512475,547861056782,1), (9022775,1048995430907,0), (10206000,452676689074,0),
  (11056500,490005134074,0), (11574275,321090753407,1), (11907000,527333579074,1), (12757500,564662024074,1), (13608000,601990469074,1), (14125775,671044925282,0),
  (15146375,595454824157,1), (15309000,676647359074,1), (17010000,751304249074,1), (17697875,945408996032,1), (17860500,788632694074,1), (19228775,293094419657,0),
  (20412000,900618029074,1), (21780275,643048591532,1), (22113000,975274919074,1), (22800875,567458490407,1), (24664500,9401404699,1), (25352375,917412662282,0),
  (25515000,46729849699,0), (26365500,84058294699,0), (26372975,841822561157,0), (26883275,265098085907,0), (27903875,189507984782,1), (28066500,158715184699,1),
  (29767500,233372074699,0), (30455375,539462156657,1), (30618000,270700519699,0), (31986275,965006429657,0), (33006875,889416328532,0), (33169500,382685854699,1),
  (34020000,420014299699,0), (34537775,237101752157,1), (35721000,494671189699,1), (37422000,569328079699,0), (38109875,511465822907,1), (38272500,606656524699,1),
  (39123000,643984969699,0), (39130475,435875721782,0), (39973500,681313414699,0), (40661375,861419994782,1), (41681975,785829893657,0), (42192275,209105418407,0),
  (43212875,133515317282,0), (43375500,830627194699,0), (44226000,867955639699,1), (44743775,559059590282,0), (45076500,905284084699,0), (45764375,483469489157,1),
  (45927000,942612529699,1), (48478500,1054597864699,0), (49846775,181109084657,1), (50867375,105518983532,0), (51030000,88724350324,1), (56133000,312695020324,0),
  (56990975,729837226157,0), (57501275,153112750907,0), (57834000,387351910324,1), (58684500,424680355324,0), (59535000,462008800324,1), (59542475,1932548657,1),
  (60052775,503066922782,1), (60385500,499337245324,0), (61236000,536665690324,1), (62093975,351886720532,0), (62604275,853021094657,0), (63624875,777430993532,1),
  (65488500,723307915324,1), (66176375,49526316032,1), (66339000,760636360324,0), (67196975,1051795064282,1), (67707275,475070589032,1), (68727875,399480487907,1),
  (70258775,825024760907,0), (70591500,947278585324,1), (73993500,18733515949,1), (76545000,130718850949,1), (78246000,205375740949,1), (78933875,721438326032,1),
  (79096500,242704185949,0), (80464775,69123749657,1), (81485375,1071392497907,0), (84036875,343487820407,1), (84199500,466674855949,1), (85050000,504003300949,1),
  (85567775,769032093407,1), (86588375,693441992282,1), (86751000,578660190949,1), (87601500,615988635949,0), (88119275,41127415907,1), (88452000,653317080949,0),
  (91854000,802630860949,1), (92711975,239901385532,1), (93222275,741035759657,1), (96794375,1015399830407,1), (96957000,1026601530949,0), (97807500,1063929975949,0),
  (97814975,939809729282,1), (98658000,23399571574,1), (99345875,287495152907,1), (101209500,135384906574,0), (101897375,637449324782,0), (102060000,172713351574,0),
  (102910500,210041796574,0), (102917975,561859223657,1), (104448875,987403496657,0), (104611500,284698686574,1), (105462000,322027131574,0), (105979775,335088920282,1),
  (107000375,259498819157,0), (107163000,396684021574,1), (108531275,685043092157,1), (109714500,508669356574,0), (110565000,545997801574,1), (110572475,533862889907,0),
  (111082775,1034997264032,1), (112103375,959407162907,1), (113123975,883817061782,1), (113967000,695311581574,0), (114654875,231502485407,0), (114817500,732640026574,1),
  (116518500,807296916574,0), (117206375,581456657282,0), (117369000,844625361574,0), (119070000,919282251574,1), (119920500,956610696574,0), (120778475,855820728032,1),
  (121288775,279096252782,1), (122309375,203506151657,1), (122472000,1068596031574,0), (123840275,629050424657,0), (124860875,553460323532,0), (127412375,903414495407,1),
  (128425500,252036297199,0), (128943275,251099919032,0), (129963875,175509817907,0), (130126500,326693187199,0), (130977000,364021632199,0), (130984475,99919716782,1),
  (132515375,525463989782,0), (132678000,438678522199,0), (134046275,951008262782,1), (135066875,875418161657,1), (135229500,550663857199,1), (136080000,587992302199,1),
  (136597775,223103585282,0), (136930500,625320747199,0), (137781000,662649192199,1), (138631500,699977637199,0), (138638975,71923383032,1), (139149275,573057757157,1),
  (140169875,497467656032,1), (141183000,811962972199,1), (141190475,421877554907,0), (141700775,923011929032,1), (142033500,849291417199,1), (142721375,847421827907,1),
  (142884000,886619862199,1), (144252275,195107251532,1), (144585000,961276752199,1), (145272875,119517150407,1), (145435500,998605197199,1), (146293475,43927049282,1),
  (146803775,545061423407,0), (147136500,1073262087199,0), (147987000,32731682824,1), (148837500,70060127824,1), (148844975,393881221157,1), (149688000,107388572824,0),
  (150375875,819425494157,0), (150538500,144717017824,0), (151389000,182045462824,1), (151906775,167110917782,0), (152927375,91520816657,1), (153090000,256702352824,1),
  (154458275,517065089657,1), (155478875,441474988532,1), (157009775,867019261532,1), (158030375,791429160407,0), (158193000,480673022824,0), (159043500,518001467824,1),
  (159050975,715839059282,0), (159561275,139114584032,0), (159894000,555329912824,0), (160581875,63524482907,1), (162112775,489068755907,0), (162445500,667315247824,1),
  (163133375,413478654782,1), (163296000,704643692824,0), (164153975,337888553657,1), (165684875,763432826657,0), (167548500,891285917824,0), (170100000,1003271252824,0),
  (170950500,1040599697824,1), (172318775,811026594032,1), (172651500,37397738449,1), (173339375,735436492907,1), (173502000,74726183449,1), (174352500,112054628449,0),
  (174870275,83121916532,0), (175890875,7531815407,0), (176053500,186711518449,1), (177421775,433076088407,0), (178442375,357485987282,1), (180306000,373353743449,1),
  (181156500,410682188449,1), (182014475,631850058032,1), (182857500,485339078449,0), (183545375,1057394331032,1), (183708000,522667523449,0), (184565975,981804229907,0),
  (185409000,597324413449,1), (186096875,329489653532,1), (186259500,634652858449,1), (187117475,253899552407,0), (190179275,27129249032,1), (191199875,1029397997282,1),
  (191362500,858623528449,0), (192213000,895951973449,0), (192730775,377083420907,1), (193914000,970608863449,1), (194764500,1007937308449,0), (195282275,727037592782,1),
  (196465500,4735349074,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (1077858849375, 9400694033, [
  (11914475,960758029369,0), (13615475,321508408744,0), (19568975,778781859994,0), (22120475,358836853744,0), (23814000,336024587783,0), (29774975,176860684369,1),
  (30618000,121386029033,1), (30625475,396165298744,1), (31468500,364020921533,0), (35721000,499336534658,1), (49329000,70059417158,1), (51030000,555329202158,0),
  (54432000,448009922783,0), (54439475,69541404994,1), (57841475,946759862494,0), (59542475,307510241869,0), (61243475,746119470619,0), (62937000,718641149033,1),
  (65495975,764783693119,0), (66346475,984088307494,1), (67189500,853956762158,0), (67196975,125534072494,1), (86751000,1045265042783,1), (90160475,657464413744,0),
  (91010975,876769028119,0), (93562475,456824021869,0), (95256000,238037419658,0), (95263475,895433250619,0), (98658000,130718140283,0), (98665475,694792858744,0),
  (100359000,615987925283,1), (102917975,713457081244,0), (107163000,401349366533,1), (108013500,643984259033,1), (108020975,951425918119,1), (113116500,1021934764658,0),
  (119070000,564661313408,0), (119920500,807296205908,0), (125023500,107387862158,1), (125874000,350022754658,0), (130977000,727973260283,0), (134386475,204857018119,0),
  (136937975,862770861244,0), (138631500,755969594033,1), (143734500,56061250283,0), (143741975,461490077494,1), (144592475,680794691869,0), (147143975,260849685619,1),
  (158193000,947277874658,0), (168406475,354170798119,0), (173509475,592139634994,0), (174359975,811444249369,1), (176053500,653316370283,1), (179462975,1049413086244,0),
  (180313475,190858851244,1), (187960500,816628317158,0), (189661500,224039252783,0), (190512000,466674145283,1), (193914000,359354865908,1), (196465500,9400694033,0)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (1077858849375, 10813024459, [
  (5103000,864701203834,1), (9022775,436134324587,1), (10723775,921404109587,1), (15309000,416759863834,0), (15826775,221495765837,0), (17860500,304774528834,0),
  (19561500,589403921959,0), (20929775,599446271462,0), (26365500,650062645084,1), (28066500,934692038209,0), (40824000,374765363209,0), (45927000,150794693209,0),
  (49329000,720053479459,1), (54949775,604112327087,0), (60903275,146838875837,1), (62086500,160126804459,0), (67189500,1014014983834,0), (70591500,505414920709,1),
  (71959775,67515930212,0), (72810275,310150822712,0), (73143000,393429585709,1), (73660775,552785715212,1), (78763775,930736220837,1), (80464775,338147156462,1),
  (85900500,911361760084,0), (87268775,123508597712,1), (90670775,16189318337,1), (97474775,879409608962,0), (117886775,235493932712,1), (122989775,613444438337,0),
  (124173000,309440584459,0), (126724500,197455249459,0), (135229500,542743365709,1), (143401775,1047387611462,1), (144252275,212163654587,0), (145435500,94802025709,1),
  (147987000,1060675540084,0), (156492000,328104806959,0), (158193000,612734200084,1), (160744500,500748865084,1), (161262275,753426107087,1), (162963275,160837042712,1),
  (163296000,388763530084,1), (168066275,538787548337,1), (168916775,781422440837,0), (175203000,225451583209,0), (175720775,566783882087,0), (179122775,459464602712,0),
  (181674275,109510430837,1), (186777275,487460936462,0), (188811000,346769029459,1), (192213000,916027815709,0), (193581275,272822377712,0), (196465500,10813024459,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (1077858849375, 20974656709, [
  (2551500,986848171084,1), (4252500,193618714834,0), (13615475,131389047212,1), (21262500,884194947334,1), (22113000,487580219209,1), (28066500,944853670459,1),
  (31475975,915286392212,1), (32319000,39638879209,1), (38272500,496912330459,0), (39123000,100297602334,1), (43382975,739489712,0), (45083975,486009274712,0),
  (45934475,728644167212,0), (49336475,621324887837,0), (51887975,271370715962,0), (53581500,902859169834,0), (56133000,790873834834,0), (59535000,282273771709,0),
  (62086500,170288436709,1), (63787500,454917829834,1), (68040000,627561887959,0), (74844000,688220611084,1), (75701975,597994609712,1), (77395500,576235276084,1),
  (81648000,748879334209,0), (82505975,383356050962,1), (83356475,625990943462,1), (87608975,761306556587,1), (91854000,300937994209,0), (100359000,646226110459,1),
  (101216975,332029439087,0), (102917975,817299224087,0), (106319975,709979944712,0), (114824975,980611170962,1), (115668000,1052172949834,0), (117369000,258943493584,0),
  (119077475,38067934712,1), (128425500,492246274834,1), (130977000,380260939834,0), (135229500,552904997959,0), (138638975,229376215337,1), (147143975,500007441587,1),
  (150545975,392688162212,0), (151389000,562237109209,1), (152246975,877957947212,1), (153940500,450251774209,1), (159050975,663319388462,0), (159901475,905954280962,0),
  (164997000,683554555459,1), (165004475,206045937212,1), (166698000,968183948584,1), (169249500,856198613584,0), (170957975,826631335337,0), (171808475,1069266227837,1),
  (176911475,369357884087,1), (177761975,611992776587,1), (182864975,989943282212,0), (190519475,1017939615962,0), (195622475,318031272212,0), (196465500,20974656709,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 21636128783, [
  (11907000,184948075658,0), (21950375,922081612744,0), (23651375,282831992119,1), (25515000,833529807533,1), (26202875,940745835244,1), (26365500,1076164700033,1),
  (32156375,320160437119,0), (37422000,996841754408,1), (38272500,161617797533,0), (43375500,539568303158,1), (57671375,432145772119,1), (59372375,870755000869,1),
  (61923875,450809994619,1), (62086500,488241691283,1), (62774375,670114608994,1), (63787500,973511476283,1), (64475375,30864988369,0), (64638000,138287519408,1),
  (72980375,68193433369,1), (74681375,506802662119,1), (74844000,894188530658,1), (81648000,679549971908,1), (82498500,922184864408,0), (89302500,707546305658,1),
  (95256000,250272854408,0), (96794375,819428388994,1), (97644875,1038733003369,0), (98495375,180178768369,0), (100196375,618787997119,0), (100359000,628223360033,1),
  (101209500,870858252533,1), (103598375,418147605244,1), (107163000,413584801283,1), (108701375,656116442119,1), (109551875,875421056494,0), (111252875,236171435869,1),
  (112103375,455476050244,1), (113116500,1034170199408,0), (114817500,441581135033,1), (115668000,684216027533,0), (133528500,390254523158,1), (134216375,768101777119,0),
  (134379000,632889415658,0), (144585000,310931577533,0), (145272875,385485215869,1), (145435500,553566470033,0), (146123375,604789830244,0), (146286000,796201362533,1),
  (146973875,824094444619,0), (147824375,1043399058994,1), (148674875,184844823994,1), (152076875,1062063281494,0), (153090000,581562803783,0), (163296000,259604965658,1),
  (164146500,502239858158,1), (170950500,287601299408,1), (171801000,530236191908,1), (178605000,315597633158,1), (180143375,754103610244,0), (180993875,973408224619,0),
  (181844375,114853989619,0), (182694875,334158603994,0), (184395875,772767832744,0), (186947375,352822826494,1), (189498875,1010736669619,0), (189661500,236274687533,0),
  (190512000,478909580033,1), (196465500,21636128783,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1077858849375, 60312545408, [
  (1701000,545582330408,0), (6804000,923532836033,1), (7654500,88308879158,1), (13275275,138391647994,1), (14458500,951529169783,1), (14976275,577000876744,0),
  (17860500,844209890408,0), (20412000,494255718533,0), (24331775,833633936119,0), (25515000,872206224158,0), (26032775,194384315494,0), (26883275,413688929869,1),
  (28584275,852298158619,1), (32319000,657567665408,1), (44226000,820879612283,1), (45927000,228290547908,0), (51030000,606241053533,1), (56133000,984191559158,1),
  (56650775,544338487369,1), (58351775,982947716119,1), (59202275,124393481119,1), (64305275,362362317994,1), (66006275,800971546744,0), (66856775,1020276161119,0),
  (90153000,988857614783,1), (94072775,493011875494,0), (94923275,712316489869,1), (95773775,931621104244,0), (96106500,531584163533,1), (97474775,292371483619,0),
  (101727275,311035706119,1), (102577775,530340320494,0), (107163000,452261217908,0), (108013500,694896110408,1), (108864000,937531002908,1), (110232275,348364151119,1),
  (113967000,237622659158,1), (115668000,722892444158,1), (122472000,508253885408,1), (125874000,400934606033,1), (131494775,441685263619,1), (132678000,186296047283,0),
  (134046275,21740257369,0), (135747275,460349486119,1), (137448275,898958714869,0), (139999775,479013708619,1), (149355275,735646767994,1), (151056275,96397147369,1),
  (153090000,620239220408,0), (158193000,998189726033,1), (178605000,354274049783,0), (179455500,596908942283,0), (186777275,684320156119,0), (196465500,60312545408,0)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (1077858849375, 96772138084, [
  (3239375,27906302462,0), (4089875,270541194962,1), (6804000,157430861209,0), (10043375,891126593087,0), (13608000,218089584334,0), (15309000,502718977459,1),
  (15996875,433853141837,1), (17697875,919122926837,1), (18548375,83898969962,1), (19561500,675363035584,1), (26365500,736021758709,1), (28066500,1020651151834,0),
  (32319000,115436360584,0), (36408875,867796314962,1), (37259375,32572358087,0), (47465375,788473369337,0), (47628000,521383199959,0), (48315875,1031108261837,1),
  (49166375,195884304962,1), (53581500,978656651209,0), (55970375,1059104595587,0), (60385500,1039315374334,0), (66176375,737146757462,0), (67026875,979781649962,1),
  (71442000,194759306209,1), (73143000,479388699334,0), (73830875,765143091212,1), (74681375,1007777983712,0), (74844000,764018092459,1), (79947000,540047422459,1),
  (81485375,793139424962,0), (81648000,824676815584,0), (85900500,997320873709,1), (92541875,713816479337,1), (93392375,956451371837,1), (96957000,152764805584,0),
  (99345875,499177920587,0), (102910500,610038256834,0), (107163000,782682314959,1), (111252875,662489867462,1), (113967000,843341038084,0), (122472000,110770304959,1),
  (124860875,233212749962,1), (125711375,475847642462,0), (126724500,283414363084,0), (135229500,628702479334,1), (136767875,396524696837,1), (137618375,639159589337,0),
  (142721375,1017110094962,1), (149688000,353405197459,1), (154791000,129434527459,0), (156492000,414063920584,1), (161432375,965783483087,1), (162445500,871337371834,0),
  (163133375,373194418712,0), (163983875,615829311212,1), (170950500,138766638709,1), (174189875,293871473087,1), (176053500,992654818084,0), (180993875,79232914337,1),
  (181844375,321867806837,0), (186259500,544713478084,0), (188648375,107229248087,1), (188811000,432728143084,0), (190512000,717357536209,0), (193063500,605372201209,0),
  (194601875,727814646212,1), (196465500,96772138084,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (3233576548125, 2684325211, [
  (17860500,1962427687711,0), (33687275,1377254077973,1), (35721000,688594502086,0), (36238775,2021169754223,0), (54099275,61426391723,0), (56650775,705342067973,0),
  (71442000,1374504678961,1), (102577775,2595094596098,0), (107163000,2060414855836,1), (110232275,1293265076723,1), (112783775,1937180752973,0), (156159275,3183017604848,1),
  (160744500,1472491847086,1), (166365275,2525103761723,0), (178605000,198658661461,0), (179122775,2511105594848,1), (196465500,2158402023961,0), (214326000,884568838336,1),
  (214843775,1825195417973,0), (217395275,2469111094223,0), (219946775,3113026770473,0), (232186500,2844312200836,0), (237807275,1153283407973,1), (240358775,1797199084223,1),
  (250047000,1570479015211,0), (267907500,296645829586,1), (293940275,2385122092973,1), (321489000,2942299368961,1), (344970275,2329129425473,0), (347521775,2973045101723,0),
  (357210000,394632997711,0), (393448775,1629221081723,0), (396000275,2273136757973,0), (408757775,2259138591098,0), (410791500,3040286537086,0), (446512500,492620165836,1),
  (449581775,2861059766723,1), (452133275,271398894848,1), (454684775,915314571098,1), (462339275,2847061599848,1), (464373000,2452363528336,1), (482233500,1178530342711,1),
  (505714775,859321903598,0), (518472275,845323736723,0), (535815000,590607333961,0), (553675500,2550350696461,0), (589396500,2684325211,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (3233576548125, 11583106264, [
  (15656675,706023048452,1), (18038075,1542180216452,0), (22800875,3214494552452,0), (33169500,375535445014,0), (33517175,510048712202,0), (35898575,1346205880202,1),
  (38272500,431528112514,0), (40661375,3018520216202,0), (43375500,487520780014,0), (44906400,2444464509139,1), (45246600,1801482044014,0), (50349600,1857474711514,0),
  (52560900,2528453510389,0), (58004100,1941463712764,1), (68890500,767484117514,1), (69238175,118100039702,1), (73993500,823476785014,1), (75864600,2137438049014,0),
  (76382375,2626571543702,0), (76545000,851473118764,0), (86751000,963458453764,1), (94242875,2430597207452,1), (107163000,1187429123764,1), (107340575,562308535202,1),
  (112266000,1243421791264,0), (113796900,3200365520389,0), (114137100,2557383055264,1), (122819675,2763753579077,0), (125201075,366334198952,1), (126554400,106770641014,1),
  (129963875,2038648534952,1), (137781000,1523385128764,0), (139652100,2837346392764,0), (140680175,2567779242827,1), (147824375,1842674198702,0), (149858100,2949331727764,1),
  (150538500,1663366797514,1), (157512600,3033320729014,0), (160744500,1775352132514,1), (165684875,1646699862452,1), (167718600,3145306064014,0), (176053500,1943330135014,1),
  (176401175,2175830570327,1), (186259500,2055315470014,1), (187790400,778682651014,0), (193233600,191692853389,0), (196643075,2816013402077,1), (201405875,1254751189952,0),
  (204120000,2251289806264,0), (205991100,331674522139,0), (211094100,387667189639,0), (212122175,1783881897827,0), (213305400,1058645988514,1), (229635000,2531253143764,0),
  (232364075,2424064729577,0), (237289500,2615242145014,0), (247495500,2727227480014,1), (247843175,1391933225327,0), (250224575,2228090393327,0), (254469600,863604863389,0),
  (254987375,666828181202,1), (267907500,2951198150014,0), (268085075,2032116057077,1), (273010500,3007190817514,1), (283564175,999984552827,1), (287298900,1870539667264,1),
  (290708375,274879508702,1), (290871000,3203165153764,1), (292401900,1926532334764,1), (293422500,3231161487514,1), (300396600,1367538870889,0), (303806075,1640167384577,0),
  (305159400,2066514003514,0), (305499600,1423531538389,0), (306180000,137566608139,0), (308568875,78905172452,1), (312813900,2150503004764,0), (313154100,1507520539639,0),
  (318257100,1563513207139,1), (319285175,608035880327,0), (336798000,473522613139,0), (339527075,1248218712077,1), (341901000,529515280639,1), (343772100,1843476544639,1),
  (344289875,2920533048077,1), (348534900,2542451677264,0), (355006175,216087207827,1), (357387575,1052244375827,0), (359761500,725489616889,1), (361632600,2039450880889,0),
  (366735600,2095443548389,0), (368946900,2766422347264,0), (374049900,2822415014764,1), (375248075,856270039577,1), (379493100,2235425217139,0), (380010875,2528584375577,0),
  (390727175,3057715083452,0), (397353600,2431399553389,0), (397871375,2332610039327,0), (408587675,2861740747202,1), (410969075,464321367077,1), (415731875,2136635703077,1),
  (428829575,268347030827,1), (433592375,1940661366827,1), (435626100,2851344559639,0), (446690075,72372694577,1), (448043400,400732145389,0), (454167000,1761353965639,1),
  (455697900,484721146639,0), (464550575,3109974906452,1), (465903900,596706481639,1), (466244100,3187300564639,1), (469313375,1548712694327,1), (472027500,1957328301889,1),
  (481212900,764684484139,1), (486656100,177694686514,0), (487173875,1352738358077,1), (497542500,2237291639389,1), (497890175,1881869065952,1), (500271575,2718026233952,1),
  (504516600,373669022764,1), (505034375,1156764021827,0), (509279400,1072644155389,0), (515750675,1685894729702,0), (518132075,2522051897702,0), (522894875,960789685577,0),
  (534794400,1352607492889,1), (535815000,2657236645639,1), (540237600,765617695264,0), (540755375,764815349327,0), (542448900,1436596494139,0), (542789100,793614029014,1),
  (553853075,2130103225202,1), (555206400,1576578162889,0), (558615875,568841013077,1), (558778500,2909203649389,0), (560309400,1632570830389,0), (566433000,2993192650639,1),
  (571713575,1934128888952,1), (573066900,1772552499139,1), (576476375,372866676827,1), (578510100,1185562701514,1), (579190500,3133174319389,1), (586164600,1269551702764,0),
  (587192675,901997384702,1), (589396500,11583106264,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (3233576548125, 17804513764, [
  (17860500,213778850014,0), (25515000,297767851264,0), (30618000,353760518764,0), (44063375,1178538948077,1), (61236000,689716523764,1), (61923875,982564611827,0),
  (79096500,885690860014,0), (79784375,786590275577,0), (86751000,969679861264,1), (97644875,590615939327,1), (112266000,1249643198764,0), (133365875,198667266827,1),
  (142884000,1585599203764,1), (151226375,2692930577,0), (160744500,1781573540014,1), (168399000,1865562541264,1), (186947375,2844320806202,0), (191362500,2117529545014,1),
  (204807875,2648346469952,0), (239841000,2649459886264,1), (240528875,2256397797452,1), (247495500,2733448887514,1), (258389375,2060423461202,0), (273010500,3013412225014,1),
  (276249875,1864449124952,1), (278113500,3069404892514,1), (285768000,3153393893764,0), (290871000,3209386561264,1), (294110375,1668474788702,0), (295974000,31802680639,1),
  (303628500,115791681889,1), (311970875,1472500452452,1), (321489000,311766018139,1), (347691875,1080551779952,1), (352107000,647722023139,0), (365552375,884577443702,0),
  (383412875,688603107452,1), (385276500,1011674361889,1), (401273375,492628771202,0), (408240000,1263641365639,1), (419133875,296654434952,0), (436994375,100680098702,0),
  (451615500,1739579039389,1), (454854875,3138282310577,1), (459270000,1823568040639,0), (464373000,1879560708139,0), (482233500,2075535044389,1), (489888000,2159524045639,0),
  (507748500,2355498381889,0), (508436375,2550359301827,0), (515403000,2439487383139,1), (526296875,2354384965577,1), (544157375,2158410629327,1), (546021000,2775443388139,1),
  (558778500,2915425056889,1), (568984500,3027410391889,0), (579878375,1766461956827,0), (589396500,17804513764,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (3233576548125, 24459251461, [
  (3572100,3003269162461,1), (12254675,3132313133723,1), (19051200,1899280401586,0), (21432600,1729435976836,0), (28924475,1949934638348,1), (34537775,132972577973,1),
  (36911700,625447215961,1), (44233475,2579852147723,0), (54772200,2585190578461,0), (57153600,2415346153711,1), (65836175,486659594348,0), (68387675,1130575270598,1),
  (71442000,1396279605211,0), (74851475,606110618348,0), (77402975,1250026294598,1), (82505975,2537857647098,0), (90493200,37524207211,0), (95773775,2652642615473,0),
  (97814975,3167775156473,1), (103428275,1350813096098,0), (104108675,444665093723,0), (107163000,2082189782086,1), (110735100,1827423144961,0), (121969175,1718498279348,1),
  (125023500,808356596461,1), (128595600,553589959336,0), (129623675,416668759973,1), (144074700,2683177746586,1), (146293475,2467866812723,1), (151396475,522121617098,1),
  (161602475,3097784322098,0), (161935200,1409344560961,1), (164316600,1239500136211,1), (167215775,1280822261723,1), (172999175,1662505611848,0), (178605000,220433587711,0),
  (179795700,135511375336,0), (182177100,3199243498711,1), (183205175,1004591768723,1), (188308175,2292423121223,0), (199874975,3055789821473,1), (200037600,1925410313086,0),
  (210591275,2526659113598,0), (214326000,906343764586,1), (215183975,452130782723,1), (215516700,821421552211,0), (217898100,651577127461,1), (220286975,1739962135223,1),
  (228451775,566915751098,1), (229132175,2894344296848,0), (232186500,2866087127086,0), (235758600,2611320489961,0), (236786675,1592514777473,0), (250047000,1592253941461,1),
  (253619100,1337487304336,0), (258559475,1697967634598,0), (264172775,3114582122348,0), (267907500,318420755836,0), (269098200,233498543461,1), (271479600,63654118711,0),
  (274378775,2456668279223,0), (276930275,3100583955473,1), (278971475,382139948348,1), (280162175,2838351629348,0), (282033275,1154838759848,1), (282713675,248690757473,0),
  (286958700,2193241905961,1), (289340100,2023397481211,1), (295471175,234692590598,0), (304819200,919408720336,0), (307200600,749564295586,1), (308228675,220694423723,1),
  (312140975,2285890643348,1), (322346975,1627976800223,0), (322679700,2879152082836,0), (325061100,2709307658086,1), (327449975,2915808152723,1), (327960275,3044591287973,0),
  (335104475,1613978633348,0), (335614775,1742761768598,1), (339349500,1690241109586,0), (340540200,1605318897211,1), (342921600,1435474472461,0), (343949675,2768360794973,0),
  (349052675,822615599348,0), (351604175,1466531275598,1), (354155675,2110446951848,0), (358400700,331485711586,1), (360782100,161641286836,1), (361810175,808617432473,1),
  (375070500,2376151286461,1), (375928475,2215899808973,1), (381541775,398937748598,1), (384093275,1042853424848,1), (388685975,2201901642098,1), (389196275,2330684777348,0),
  (393788975,256156446473,1), (396340475,900072122723,0), (397531175,122707255598,0), (401953775,2316686610473,0), (402634175,1410538608098,1), (405185675,2054454284348,0),
  (409608275,1014857091098,1), (410288675,108709088723,1), (411982200,2977139250961,0), (429509975,2803822817723,0), (429842700,1703306065336,0), (432224100,1533461640586,0),
  (434612975,858077622098,0), (446512500,514395092086,1), (447370475,844079455223,0), (449921975,1487995131473,0), (455535275,2904609619223,1), (457576475,186165612098,0),
  (463189775,1602780099848,0), (463870175,696632097473,0), (464373000,2474138454586,0), (465563700,2389216242211,0), (479179175,1326549606848,1), (482233500,1200305268961,1),
  (485805600,945538631836,0), (493297475,2733831983348,0), (503666100,2905281994336,1), (511157975,774088620848,1), (514900175,640639429973,1), (516771275,2190703108598,0),
  (519145200,1801293233461,0), (521874275,244957912973,0), (522554675,2572386458723,0), (532760675,1914472615598,1), (537005700,527460047836,0), (539387100,357615623086,0),
  (546878975,88178443973,0), (553675500,2572125622711,1), (554533475,2019925472723,0), (557084975,2663841148973,0), (557247600,2317358985586,1), (559636475,74180277098,0),
  (564739475,1362011629598,0), (570352775,2778626117348,1), (571536000,1298292437086,0), (572726700,1213370224711,0), (575108100,1043525799961,0), (578007275,1476796597973,0),
  (586342175,2502395624348,0), (589396500,24459251461,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (3233576548125, 58554732889, [
  (5620775,1272171130952,1), (20412000,282525402889,0), (41341775,880222458452,0), (43375500,534492406639,1), (56133000,674474075389,1), (58684500,702470409139,1),
  (59202275,684248122202,0), (76545000,898444745389,1), (77062775,488273785952,0), (81648000,954437412889,0), (94405500,1094419081639,0), (107163000,1234400750389,0),
  (112266000,1290393417889,1), (125023500,1430375086639,0), (130644275,3133927325327,0), (148504775,2937952989077,1), (150538500,1710338424139,1), (158193000,1794327425389,1),
  (166365275,2741978652827,0), (184225775,2546004316577,1), (202086275,2350029980327,0), (211774500,2382250434139,1), (219946775,2154055644077,0), (242392500,2718206439139,1),
  (255667775,1762106971577,0), (291388775,1370158299077,1), (318937500,324519903514,1), (341901000,576486907264,0), (344970275,782235290327,0), (375070500,940439246014,0),
  (392931000,1136413582264,1), (398551775,194312281577,1), (415894500,1388380586014,1), (416412275,3231914493452,1), (428652000,1528362254764,1), (434272775,3035940157202,1),
  (449064000,1752332924764,0), (452133275,2839965820952,1), (479682000,2088288929764,1), (484785000,2144281597264,0), (505714775,2252042812202,0), (541435775,1860094139702,1),
  (553675500,2900182608514,1), (558778500,2956175276014,1), (577156775,1468145467202,0), (579190500,3180145946014,1), (589396500,58554732889,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (3233576548125, 85429044961, [
  (687875,439687967723,0), (17860500,2045172407461,1), (33857375,2343438662723,0), (36408875,2987354338973,0), (38960375,397693467098,0), (44063375,1685524819598,1),
  (51717875,383695300223,1), (53581500,2731082584336,1), (56820875,1671526652723,1), (71442000,1457249398711,0), (89302500,183416213086,0), (89990375,341700799598,1),
  (107850875,1615533985223,1), (110402375,2259449661473,0), (125023500,869326389961,0), (142884000,2829069752461,0), (158880875,1559541317723,1), (160744500,1555236566836,1),
  (161432375,2203456993973,0), (169086875,901627474598,0), (178605000,281403381211,0), (196465500,2241146743711,0), (222668375,1489550483348,0), (232186500,2927056920586,1),
  (250047000,1653223734961,1), (267907500,379390549336,0), (276249875,2077473492098,0), (303628500,1065300726211,1), (329831375,2665396500848,1), (339349500,1751210903086,1),
  (347691875,705653138348,0), (350243375,1349568814598,1), (357210000,477377717461,0), (392931000,1163287894336,1), (401273375,1293576147098,0), (403824875,1937491823348,0),
  (406376375,2581407499598,0), (410791500,3123031256836,0), (411479375,635662303973,0), (446512500,575364885586,0), (454854875,1881499155848,0), (457406375,2525414832098,0),
  (459957875,3169330508348,0), (464373000,2535108248086,0), (467612375,1867500988973,0), (482233500,1261275062461,1), (500094000,3221018424961,1), (510987875,3113337840848,0),
  (513539375,523676968973,0), (517954500,1947185239336,0), (526296875,509678802098,0), (553675500,2633095416211,1), (564569375,467684301473,0), (567120875,1111599977723,0),
  (572223875,2399431330223,1), (574775375,3043347006473,0), (587532875,3029348839598,0), (589396500,85429044961,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (14012165041875, 115723216003, [
  (4252500,8547285730378,1), (9192875,6341019020579,0), (10206000,11944174225378,0), (11907000,6909500206003,0), (13608000,1874826186628,0), (14458500,6363571697878,0),
  (17860500,10306388701003,1), (18378275,7906014077204,0), (22963500,9214531684753,0), (23651375,10101859854329,0), (28066500,8122674668503,0), (28754375,3186765418079,0),
  (29767500,3088000649128,0), (30455375,10223177300579,0), (31135775,4630443028454,0), (33169500,7030817652253,1), (33857375,10283836023704,0), (36238775,11727513634079,1),
  (36408875,6826288805579,0), (39640775,11788172357204,1), (40824000,5393032127878,1), (41511875,13923359411204,0), (44913875,13984018134329,0), (46777500,8789920622878,1),
  (48996275,8451942585329,1), (49166375,3550717756829,1), (49329000,8243992114753,1), (51030000,3209318095378,1), (51717875,93170538704,0), (54269375,10647788362454,1),
  (54432000,7152135098503,0), (55282500,11640880609753,0), (56983500,6606206590378,1), (57671375,10708447085579,0), (60052775,12152124695954,0), (62937000,10003095085378,0),
  (64638000,4968421066003,1), (66176375,3854011372454,0), (68890500,13399983580378,1), (72292500,3330635541628,0), (73143000,7819381052878,0), (74844000,2784707033503,1),
  (76212275,8937212370329,1), (82498500,1146921509128,1), (85900500,5089738512253,1), (86418275,9119188539704,1), (86588375,4217963711204,1), (87438875,7736169652454,1),
  (89820275,9179847262829,1), (95093375,11375693039954,1), (97807500,11883515502253,1), (98658000,2360095971628,0), (100026275,9361823432204,1), (100359000,11337586994128,0),
  (102577775,5904276214079,1), (104611500,5756984466628,1), (105129275,2446728995954,0), (105462000,10245729977878,0), (107850875,8100121991204,1), (108013500,9699801469753,1),
  (111082775,13062005542829,1), (112266000,4119198942253,0), (112953875,1185027554954,1), (113634275,9604458324704,1), (116355875,1245686278079,1), (118056875,8282098160579,0),
  (118219500,7516087437253,0), (121621500,11458904440378,0), (124010375,4885209665579,0), (125874000,5878301912878,1), (128943275,2871340057829,1), (129276000,9821118916003,0),
  (129793775,6389545999079,1), (131494775,13425957881579,0), (133528500,4240516388503,0), (134216375,5067185834954,0), (136080000,3694587880378,0), (136930500,8183333391628,1),
  (137618375,5127844558079,0), (139482000,7637404883503,0), (140169875,1670297339954,0), (141183000,2602730864128,1), (143734500,2056802356003,0), (147136500,5999619359128,0),
  (154791000,4361833834753,1), (156159275,3356609842829,1), (157342500,3815905326628,0), (158030375,5491796896829,0), (158710775,13911227666579,1), (160744500,7758722329753,0),
  (161432375,5552455619954,1), (164997000,2178119802253,0), (169249500,10609682316628,1), (170950500,5575008297253,0), (171468275,10635656617829,1), (171638375,5734431789329,1),
  (172651500,540334277878,1), (174019775,7178109399704,1), (174189875,2276884571204,1), (175203000,14006570811628,1), (176741375,12831502394954,0), (176904000,8971896792253,0),
  (177591875,2337543294329,1), (179292875,9373955176829,1), (182524775,323673686579,1), (182694875,9434613899954,0), (184395875,2458860740579,0), (185076275,10878291510329,1),
  (187797875,2519519463704,1), (188811000,1753508740378,0), (193063500,10185071254753,0), (194764500,5150397235378,1), (196465500,115723216003,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (14012165041875, 196601513503, [
  (857975,10882335425204,1), (3402000,4139418516628,0), (5103000,13116909539128,0), (6811475,7485446930204,1), (11056500,2501632992253,1), (11907000,6990378503503,1),
  (17010000,5898521487253,0), (17017475,7667423099579,0), (17860500,10387266998503,1), (19568975,4209875881454,1), (21262500,317918959753,0), (24671975,11306946487079,0),
  (29774975,4391852050829,0), (30625475,7910057992079,0), (33176975,4452510773954,1), (34870500,2077021930378,0), (34877975,11488922656454,1), (35728475,994963555829,0),
  (36571500,11054512952878,1), (46777500,8870798920378,0), (48485975,11731557548954,1), (51037475,8274010330829,1), (56990975,4877121835829,1), (58684500,1652410868503,0),
  (60385500,10629901891003,1), (64638000,5049299363503,1), (70591500,8446187858503,1), (72292500,3411513839128,1), (74851475,8698621392704,0), (78246000,6808402334128,0),
  (79947000,1773728314753,1), (82498500,1227799806628,0), (83356475,1844185679579,0), (88452000,4624688301628,0), (88459475,8941256285204,1), (96113975,12580779672704,1),
  (97807500,11964393799753,0), (101216975,5665685236454,0), (102067475,9183891177704,0), (107170475,2268796741454,0), (108013500,9780679767253,0), (115668000,8142894242878,1),
  (119070000,12085711246003,0), (119927975,13005390734579,1), (122479475,9547843516454,0), (125874000,5959180210378,0), (136930500,8264211689128,1), (136937975,13308684350204,0),
  (142040975,6393589913954,1), (142884000,11661100184128,0), (144592475,2936042695829,0), (146293475,9972454578329,0), (149695475,10033113301454,0), (151389000,499895129128,0),
  (158200475,3178677588329,0), (172651500,621212575378,0), (176060975,7000177145204,0), (179462975,7060835868329,0), (190512000,10811878060378,1), (196465500,196601513503,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (14012165041875, 230300804128, [
  (687875,2849772511829,0), (5790875,9946843117454,0), (5953500,3627189299128,1), (8342375,6489295899329,0), (11907000,7024077794128,0), (15309000,10966894797253,0),
  (15996875,10128819286829,0), (16847375,13647025228079,0), (17010000,5932220777878,1), (18548375,6671272068704,1), (23651375,13768342674329,1), (32156375,6913906961204,1),
  (33169500,7145395240378,0), (34870500,2110721221003,0), (35558375,6974565684329,1), (42362375,7095883130579,0), (50867375,241447417454,1), (52731000,12301386706003,0),
  (54432000,7266712686628,0), (56983500,6720784178503,0), (58521875,3880970804954,1), (58684500,1686110159128,1), (61923875,3941629528079,0), (68890500,13514561168503,1),
  (69578375,7581152915579,0), (72129875,4123605697454,1), (74844000,2899284621628,1), (76545000,11876775644128,1), (77232875,11220676303079,1), (78246000,6842101624753,1),
  (79784375,7763129084954,0), (91854000,8601204595378,1), (103598375,8187740146829,0), (104448875,11705946088079,0), (106312500,836888035378,1), (107000375,8248398869954,1),
  (109714500,4779705038503,1), (111415500,13757196061003,1), (112103375,1333304433704,0), (112266000,4233776530378,0), (113967000,13211267552878,1), (122309375,1515280603079,0),
  (127412375,8612351208704,0), (127575000,958205481628,0), (129276000,9935696504128,1), (129963875,5154803990579,0), (131827500,9389767996003,1), (133365875,5215462713704,0),
  (141020375,8854986101204,0), (142884000,11694799474753,1), (145435500,11148870966628,1), (147136500,6114196947253,1), (157179875,5640073775579,0), (160744500,7873299917878,0),
  (164997000,2292697390378,0), (166698000,11270188412878,0), (167385875,5822049944954,1), (172651500,654911866003,1), (175890875,12979779273704,0), (178442375,9522232055579,1),
  (178605000,4051800361003,0), (180993875,6064684837454,0), (182857500,12483362875378,0), (184558500,7448688856003,1), (193751375,2789113788704,1), (194601875,6307319729954,0),
  (196302875,13343731612454,0), (196465500,230300804128,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (14012165041875, 490369091609, [
  (5103000,7587439697234,0), (6811475,12692289619162,1), (10206000,672345260984,0), (11056500,4190551202234,0), (13608000,733003984109,0), (15309000,7769415866609,0),
  (16159500,11287621807859,0), (17017475,4503361997287,0), (21269975,6929710922287,1), (24671975,8870790062287,1), (28917000,8012050759109,1), (31468500,4554503540984,1),
  (36578975,1652402010412,1), (37422000,1157615045984,0), (41681975,4564020720412,0), (55282500,4979114602859,1), (56990975,13298876850412,1), (58691975,257251378537,1),
  (63787500,12136843931609,0), (68890500,5221749495359,0), (69748475,6565758583537,1), (74851475,9477377293537,1), (76545000,8861272882859,0), (81648000,1946178446609,0),
  (82498500,5464384387859,1), (87601500,12561454993484,0), (88459475,3229528811662,1), (90160475,4200068381662,0), (95263475,7111687091662,0), (100359000,9285883944734,0),
  (102910500,5828336726609,1), (106319975,13420194296662,0), (113123975,3290187534787,1), (116525975,5231266674787,1), (117369000,9589177560359,1), (119927975,7172345814787,0),
  (122472000,2674083124109,0), (125023500,13228700947859,0), (126724500,6252947788484,0), (128432975,12025043664787,1), (130126500,6313606511609,1), (130133975,12995583234787,1),
  (131834975,13966122804787,1), (137788475,3350846257912,1), (138631500,13471335840359,0), (147994475,9174083677912,0), (149695475,10144623247912,1), (156492000,3280670355359,0),
  (159894000,3341329078484,0), (159901475,1955695626037,0), (161602475,2926235196037,1), (177754500,7162828635359,1), (177761975,12146361111037,1), (179462975,13116900681037,0),
  (183708000,3765940140359,0), (184565975,2016354349162,1), (187967975,3957433489162,0), (193914000,3947916309734,0), (194771975,7839591769162,1), (196465500,490369091609,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (14012165041875, 568551445859, [
  (850500,4086757387109,1), (1368275,3681099306037,0), (8505000,7726280774609,0), (20079275,344869534162,1), (23481275,2285948674162,1), (24664500,4511368448984,1),
  (25182275,3256488244162,1), (28584275,5197567384162,0), (37939775,10535535019162,1), (42525000,8332868005859,1), (43042775,13447153729162,1), (46444775,1376067827287,0),
  (48478500,4935979510859,0), (49846775,3317146967287,1), (50179500,11972391393359,0), (51030000,1478432292734,0), (54949775,6228765677287,1), (61236000,1660408462109,1),
  (67189500,12275685008984,1), (68890500,5299931849609,0), (73660775,2892535905412,1), (77062775,4833615045412,1), (79947000,9000113960234,1), (84717275,9201043110412,0),
  (85900500,5603225465234,1), (88119275,11142122250412,1), (89820275,12112661820412,0), (100026275,3923734198537,0), (103428275,5864813338537,1), (103761000,9424725022109,0),
  (105129275,6835352908537,0), (107163000,9485383745234,1), (112266000,2570289308984,0), (114817500,13124907132734,1), (125023500,13306883302109,0), (132678000,2934241647734,0),
  (137781000,10031312253359,1), (138631500,13549518194609,0), (140332500,6573765035234,1), (143734500,6634423758359,1), (148504775,3559781859787,1), (151389000,10273947145859,0),
  (157342500,6877058650859,0), (159561275,9868289064787,0), (161262275,10838828634787,0), (162963275,11809368204787,1), (166365275,13750447344787,0), (174870275,4590980152912,0),
  (176571275,5561519722912,0), (183708000,3844122494609,0), (191880275,284210811037,0), (193914000,4026098663984,0), (194431775,1740020166037,0), (196465500,568551445859,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (14012165041875, 656169601484, [
  (1530900,12593806312484,0), (3919775,7940689641037,1), (5620775,8911229211037,0), (7321775,9881768781037,0), (8505000,7813898930234,1), (10035900,5739370599359,1),
  (10723775,11822847921037,0), (11056500,4356351712109,0), (13275275,13278657276037,1), (16677275,1207571374162,1), (21780275,4119190084162,1), (23481275,5089729654162,0),
  (30447900,6103322938109,1), (31298400,9621528879359,1), (37089275,12854046214162,1), (38790275,13824585784162,0), (38952900,13261052266859,1), (40824000,1384074278984,1),
  (43893275,2724039452287,1), (45594275,3694579022287,0), (48996275,5635658162287,1), (51710400,9985481218109,0), (52398275,7576737302287,1), (53248775,8062007087287,0),
  (53581500,12120668272109,0), (56813400,3070386781859,0), (58684500,5205573835859,0), (59202275,11458895582287,1), (60215400,3131045504984,0), (60903275,12429435152287,1),
  (61753775,12914704937287,0), (61916400,10167457387484,1), (62086500,5266232558984,0), (63454775,13885244507287,0), (66856775,1814158605412,0), (67869900,6770568892484,1),
  (68557775,2784698175412,0), (70258775,3755237745412,1), (71442000,1930002787109,1), (71959775,4725777315412,0), (77062775,7637396025412,1), (78075900,6952545061859,0),
  (78763775,8607935595412,0), (80464775,9578475165412,0), (81477900,7013203784984,0), (82498500,5630184897734,0), (84029400,3555656566859,0), (88969775,419007973537,0),
  (90670775,1389547543537,0), (93222275,2845356898537,0), (95773775,4301166253537,0), (98658000,2415272572109,0), (100026275,6727515178537,0), (101889900,7377156123734,1),
  (105291900,7437814846859,0), (105979775,10124403673537,1), (108531275,11580213028537,1), (108864000,2597248741484,0), (112266000,2657907464609,0), (115335275,1450206266662,1),
  (115497900,7619791016234,0), (117036275,2420745836662,1), (118049400,4162243798109,1), (120438275,4361824976662,0), (120600900,704696579984,1), (121451400,4222902521234,0),
  (122139275,5332364546662,1), (122472000,2839883633984,0), (123152400,11259314403734,0), (123840275,6302904116662,0), (125023500,13394501457734,0), (125541275,7273443686662,0),
  (126554400,11319973126859,0), (127575000,9936954239609,1), (128255400,4344219967484,0), (128943275,9214522826662,0), (130644275,10185062396662,0), (131657400,4404878690609,1),
  (132345275,11155601966662,0), (133195775,11640871751662,0), (133528500,6540065744609,1), (134046275,12126141536662,1), (136080000,3082518526484,1), (146803775,5393023269787,1),
  (148504775,6363562839787,0), (149517900,8226378247484,0), (151389000,10361565301484,1), (152239500,13879771242734,1), (153607775,9275181549787,1), (153940500,6904018083359,0),
  (163813775,1086253927912,0), (163976400,11987219081234,0), (167215775,3027333067912,0), (168916775,3997872637912,1), (169079400,5072124644984,1), (170780400,12108536527484,1),
  (174182400,12169195250609,0), (175720775,7880030917912,0), (176733900,8711648032484,1), (177421775,8850570487912,1), (178272275,9335840272912,0), (178605000,10846835086484,0),
  (179973275,10306379842912,0), (181156500,7389287868359,1), (181836900,1796553596234,0), (185238900,1857212319359,1), (189491400,5436076983734,1), (192042900,1978529765609,1),
  (193581275,4058531361037,0), (193914000,4113716819609,1), (194594400,12533147589359,1), (195282275,5029070931037,1), (196465500,656169601484,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (14012165041875, 852973458734, [
  (1538375,10077224666662,0), (2551500,11407591282484,0), (3239375,11047764236662,0), (5103000,7950044064359,1), (6641375,12988843376662,1), (13445375,2858836614787,0),
  (17860500,4674473015609,0), (18711000,8192678956859,0), (20412000,1216925797484,1), (21262500,4735131738734,1), (23651375,8682074034787,0), (25352375,9652613604787,1),
  (26365500,11832202344359,1), (28754375,11593692744787,0), (28917000,8374655126234,1), (30455375,12564232314787,1), (36571500,12014178513734,0), (37422000,1520219413109,1),
  (39123000,8556631295609,0), (44226000,1641536859359,1), (46614875,7772193187912,0), (50016875,9713272327912,1), (52731000,8799266188109,1), (55119875,12624891037912,1),
  (56133000,8859924911234,0), (62937000,8981242357484,0), (67026875,5406502986037,0), (71442000,2126806644359,1), (74681375,9773931051037,0), (79096500,5766330031859,0),
  (82498500,5826988754984,0), (90153000,9466512142484,1), (92704500,6008964924359,1), (96794375,8378780419162,1), (97807500,13106035529984,1), (98495375,9349319989162,1),
  (100196375,10319859559162,1), (100359000,9648488311859,0), (101897375,11290399129162,0), (103598375,12260938699162,0), (110402375,2130931937287,0), (118056875,6498360002287,1),
  (121458875,8439439142287,1), (124173000,10073099373734,1), (125023500,13591305314984,1), (126561875,11351057852287,1), (127575000,10133758096859,1), (128262875,12321597422287,1),
  (131664875,250511520412,0), (132678000,3218663660609,0), (142884000,3400639829984,0), (147987000,10497710435609,0), (148674875,9955907220412,0), (150538500,7040163217484,1),
  (152076875,11896986360412,0), (153940500,7100821940609,0), (161595000,10740345328109,1), (166535375,6134407663537,0), (168236375,7104947233537,1), (169937375,8075486803537,1),
  (171638375,9046026373537,1), (175040375,10987105513537,1), (177754500,7525433002484,0), (180143375,13898724223537,0), (185246375,2798177891662,1), (187960500,7707409171859,1),
  (196302875,9106685096662,1), (196465500,852973458734,0)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (14012165041875, 1517613706003, [
  (1701000,10495104728503,1), (3402000,5460430709128,0), (8172275,10548038462204,1), (10723775,7090491244079,0), (11056500,3822645184753,1), (11574275,10608697185329,1),
  (13608000,3276716676628,1), (17010000,7219533679753,0), (17860500,11708279191003,1), (19228775,236055530954,0), (22963500,10616422174753,1), (30618000,8978636650378,0),
  (33169500,8432708142253,1), (35388275,11033308247204,0), (37422000,2852105614753,1), (46777500,10191811112878,1), (51030000,4611208585378,0), (53248775,842642762204,0),
  (59202275,11457919309079,1), (60903275,4482166149704,0), (61753775,8000372090954,0), (70591500,9767200051003,1), (71959775,8182348260329,1), (73993500,13710017054128,0),
  (77913275,4785459765329,0), (79614275,11821871647829,0), (84199500,11526303021628,1), (90670775,1509888716579,0), (91854000,9888517497253,0), (94405500,9342588989128,1),
  (96624275,12125165263454,0), (102060000,7704803464753,0), (114484775,1934499778454,1), (117886775,1995158501579,1), (122989775,9092229107204,1), (125541275,5634681889079,1),
  (135747275,5816658058454,1), (142884000,12982112376628,0), (143401775,9456181445954,1), (144585000,7947438357253,1), (148504775,2541087009704,0), (149355275,6059292950954,1),
  (151056275,13095704833454,0), (154458275,13156363556579,0), (162112775,2783721902204,1), (162445500,4125938800378,0), (168066275,13398998449079,0), (174352500,10919715790378,0),
  (178605000,5339113262878,1), (182007000,9281930266003,0), (192213000,7098216233503,0), (193914000,2063542214128,0), (194431775,10366062292829,0), (196465500,1517613706003,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (25221897075375, 103214741953, [
  (4762800,10718491288828,0), (9355500,21855432854578,1), (16166975,4696173056054,1), (19228775,6879887088554,0), (21432600,10039113589828,0), (21602700,9517448570953,1),
  (23133600,4822463401078,0), (31475975,15614743218554,1), (38442600,8316405853078,1), (39803400,4143085702078,0), (41511875,14365173522179,0), (50519700,21721983663703,0),
  (52908575,5678844370679,1), (53581500,12332013323953,0), (57501275,8954415419429,0), (59882675,2245560641804,0), (65155775,14413700500679,1), (68217575,16597414533179,0),
  (71952300,6435985436203,1), (73653300,1219335247453,0), (79776900,7661291643328,0), (85730400,14624913058078,0), (91854000,21066869453953,0), (92031575,25174557983054,1),
  (96616800,6460248925453,0), (96624275,3228231956429,0), (110224800,15170841566203,1), (110394900,14649176547328,1), (111933275,14146802118929,0), (112613675,23039370929054,0),
  (113456700,5259206207578,1), (119587775,19606087200179,0), (122649575,21789801232679,0), (127922675,8736044016179,0), (128765700,8753148659578,1), (130304075,2027189238554,0),
  (134889300,15195105055453,1), (137958575,7486474319804,0), (141020375,9670188352304,0), (142373700,17463741300328,1), (151729200,13994062337578,0), (151736675,17313187466054,1),
  (153267575,18405044482304,1), (160922075,23864329563554,1), (164664275,9718715330804,0), (167038200,17488004789578,0), (172318775,15178000412054,0), (174700175,8469145634429,1),
  (179115300,5671685524828,1), (182347200,20981947241578,0), (186947375,17204001764429,0), (193070975,21571429829429,1), (199187100,19780904523703,0), (202248900,10390934183953,0),
  (205318175,5084388884054,0), (208379975,7268102916554,1), (209060375,16160671726679,0), (211264200,7964585258953,0), (213653075,19436242775429,0), (219088800,9189891466078,1),
  (231165900,22595469276703,0), (232696800,17900484106828,0), (246474900,867514653328,1), (249714275,11526345279929,1), (250394675,20418914090054,0), (251237700,11482791200203,0),
  (252776075,13710059312429,0), (257361300,17924747596078,0), (258049175,656302095929,1), (261110975,2840016128429,1), (263314800,24888369010828,0), (264845700,20193383840953,0),
  (268765475,8299301209679,1), (270969300,1413443161453,1), (271139400,891778142578,0), (271146875,1590446432054,1), (273358175,11574872258429,0), (274201200,16723704878203,1),
  (283394075,10325302562054,0), (284747400,9602370783328,0), (288667175,22493442420929,1), (291048575,15784587643304,1), (294102900,6132691820578,0), (303118200,3706342895578,1),
  (304649100,24233254801078,1), (304819200,23711589782203,1), (304826675,389403714179,0), (305507075,9281972524304,1), (306350100,19016604612328,1), (312473700,236663932828,0),
  (314692475,15833114621804,0), (315542975,8032402827929,1), (320816075,20200542686804,1), (321489000,23032212083203,0), (325408775,23476113735554,1), (335267100,5999242629703,1),
  (335444675,22226544039179,0), (344622600,2529563666953,1), (349222775,6831360110054,0), (353637900,103214741953,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (25221897075375, 168726162928, [
  (857975,11007106609979,0), (1538375,19899675420104,0), (4592700,11305667728678,1), (6123600,6610682558803,1), (6131075,23175246468854,0), (12077100,13574303973553,1),
  (16166975,21925676772479,0), (16847375,5596348507229,0), (19909175,7780062539729,0), (24501875,11055633588479,1), (26883275,4346778810854,1), (33006875,8714206875854,1),
  (33509700,23510202821428,0), (33679800,22988537802553,1), (36741600,13598567462803,0), (38272500,8903582292928,1), (42192275,15265348973354,1), (48315875,19632777038354,1),
  (50349600,22309160103553,0), (50527175,4395305789354,1), (55970375,25092062119604,0), (56643300,3007554405178,0), (58174200,23534466310678,1), (64305275,14222018935604,1),
  (65658600,581205480178,0), (67189500,21108117385678,0), (68890500,15891467196928,1), (70421400,11196482027053,1), (71279375,10788735206729,1), (74341175,12972449239229,0),
  (75014100,22333423592803,0), (82498500,24602059837678,0), (84206975,3194263071479,0), (86588375,21707305369229,0), (87091200,10517104328053,1), (92711975,852836358854,1),
  (93384900,16437395705053,1), (94242875,1944693375104,0), (97304675,4128407407604,1), (99338400,23401017119803,0), (100869300,18706031949928,0), (102577775,16296547266479,0),
  (104101200,8794396591303,1), (105462000,4621076440303,1), (107163000,24626323326928,1), (112613675,15046977570104,1), (113294075,23939546380229,1), (115675475,17230691602604,0),
  (116178300,22199974401928,1), (117709200,17504989232053,0), (117886775,1993220353604,0), (118737275,19414405635104,1), (119240100,12810004062178,1), (120948575,4176934386104,1),
  (124010375,6360648418604,1), (125533800,18730295439178,0), (128603075,9636219467354,0), (130126500,4645339929553,0), (131664875,11819933499854,0), (133018200,20998931684053,0),
  (138638975,8386649770979,1), (139141800,2218991004553,1), (139311900,1697325985678,0), (144762575,12754077835979,0), (146973875,22738503662354,0), (151566575,792177635729,0),
  (152417075,18213362917229,0), (154450800,5712933456553,1), (157009775,21488933965979,1), (160744500,11633224833553,0), (162275400,6938239663678,1), (165337200,22770166399303,1),
  (170787875,6093750036854,0), (172821600,25038802644178,1), (180653675,21537460944479,0), (193751375,22471605280604,1), (194424300,9231139397803,1), (194431775,6142277015354,0),
  (199024475,9417848064104,1), (200547900,15673095793678,1), (204970500,2109805302928,1), (209060375,8168278367729,1), (209740775,17060847177854,0), (211094100,8551761698803,0),
  (217387800,14472053075803,0), (219776675,15811277481479,0), (226403100,12045704150803,1), (227934000,7350718980928,1), (228111575,4941234297479,1), (229464900,2655733811053,1),
  (229635000,2134068792178,1), (235758600,8576025188053,0), (243243000,10844661432928,1), (243420575,15859804459979,1), (246304800,1454691093178,0), (248013275,19135375508729,1),
  (251067600,12069967640053,1), (254129400,2679997300303,1), (258729575,1556477547104,0), (260082900,9643618715053,1), (264845700,20258895261928,1), (275391900,13137561167053,1),
  (276419975,5766192931979,1), (277100375,14658761742104,1), (278453700,3747590827303,0), (280162175,16842475774604,0), (283046400,14884532393053,0), (283216500,14362867374178,0),
  (284747400,9667882204303,0), (284754875,20118046823354,1), (286278300,4972897034428,0), (287136275,13409192045729,0), (290198075,15592906078229,1), (293762700,7241533279303,0),
  (295471175,2539148861729,0), (298355400,18378474845053,1), (299886300,13683489675178,1), (307718375,11274004991729,1), (308568875,3473293197854,0), (313841975,15641433056729,0),
  (315195300,17177432127178,1), (316223375,8932578279104,1), (316896300,11960781938428,1), (317754275,10024435295354,0), (318427200,7265796768553,1), (321496475,21100718137979,0),
  (323019900,18402738334303,0), (328470575,17667434409104,1), (330504300,20671374579178,0), (331532375,19851148441604,0), (333566100,11281404239428,0), (339867275,8981105257604,0),
  (343779575,3364107496229,1), (344459975,12256676306354,0), (349903175,7731535561229,1), (353637900,168726162928,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (25221897075375, 307028051653, [
  (7491875,10075388622779,1), (10553675,12259102655279,1), (15146375,15534673704029,0), (15309000,3800970503653,1), (16839900,24327882409153,1), (18208175,17718387736529,1),
  (45764375,12149916953654,0), (50519700,21925796973403,1), (53581500,12535826633653,0), (71789675,5489589154529,1), (74851475,7673303187029,0), (82505975,13132588268279,0),
  (90323100,743770858153,1), (97814975,24051158430779,1), (103938575,3196689420404,0), (107163000,24764625215653,1), (108531275,6472260469154,1), (114654875,10839688534154,1),
  (122472000,3036670592278,1), (125533800,18868597327903,1), (127064700,14173612158028,0), (129963875,21758258696654,1), (139311900,1835627874403,0), (152927375,12914216865029,0),
  (154620900,5329570326403,0), (159213600,16466511892153,1), (163643675,20557215978779,0), (168236375,23832787027529,0), (171298175,794603984654,0), (176053500,15265469174278,1),
  (179115300,5875498834528,1), (189831600,23454396796153,0), (191362500,18759411626278,0), (200385275,21539887293404,1), (204977975,24815458342154,1), (209733300,12863383738528,0),
  (214326000,24000325304278,0), (225042300,16357326190528,0), (226410575,14879559494279,1), (227941475,15971416510529,0), (246474900,1071327963028,0), (249374075,6035517662654,0),
  (251067600,12208269528778,1), (260090375,13678516776404,1), (267907500,11007226810903,1), (272337575,22413372906404,1), (278623800,3364227697153,0), (286278300,5111198923153,1),
  (290708375,10293760026029,1), (313671875,1449718194404,0), (318427200,7404098657278,1), (324388175,9092717308154,1), (332042675,14552002389404,0), (332205300,15593026279153,1),
  (335104475,16735716421904,1), (339859800,17339997505153,1), (345820775,24378715535654,0), (350576100,9696998391403,0), (352107000,5002013221528,0), (353637900,307028051653,0)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (42036495125625, 179584982228, [
  (2388875,39320755663879,0), (7491875,34043446752004,1), (7654500,11098155144728,0), (10043375,10386544733254,0), (11736900,39340856631728,0), (11907000,12493305776603,1),
  (13778100,11425712249603,1), (19391400,8222931668603,0), (21432600,22344282412103,1), (27045900,19141501831103,0), (30455375,31313804211379,0), (33006875,7656902192629,0),
  (34870500,3212521138478,0), (38109875,2379593280754,1), (38272500,12735940669103,1), (40143600,11668347142103,1), (40661375,20759186387629,1), (42354900,40978642156103,1),
  (42525000,14131091300978,1), (47798100,22586917304603,0), (53581500,34573080994103,0), (55970375,4927259652004,1), (57663900,20779287355478,0), (58521875,23306852758879,0),
  (61073375,41686445865754,0), (63624875,18029543847004,1), (65488500,4850306662853,1), (67359600,3782713135853,1), (68727875,12752234935129,1), (68890500,14373726193478,1),
  (71279375,31131828042004,0), (73143000,15768876825353,0), (75014100,14701283298353,0), (78416100,24224702828978,1), (86070600,35143272991478,1), (86588375,15299901306379,1),
  (91691375,10022592394504,1), (95936400,33335643042353,1), (96106500,6488092187228,1), (101379600,14943918190853,0), (101897375,41504469696379,0), (104448875,17847567677629,1),
  (107000375,36227160784504,1), (111245400,13136288241728,0), (114654875,7292949853879,1), (117206375,25672542960754,1), (120941100,38176209147728,1), (122309375,20395234048879,0),
  (124860875,38774827155754,0), (126554400,34973428566728,1), (126724500,8125877711603,0), (128595600,7058284184603,1), (129963875,33497518243879,0), (130126500,17649297242228,0),
  (140169875,22942900420129,1), (145272875,17665591508254,0), (145435500,39486437567228,0), (147824375,36045184615129,1), (149517900,25692643928603,1), (149688000,40881588199103,0),
  (150375875,12388282596379,0), (154961100,7300919077103,1), (155478875,7110973684504,1), (157342500,9763663235978,0), (158030375,25490566791379,1), (162615600,18219489239603,1),
  (163133375,20213257879504,0), (164826900,5493289127978,0), (170787875,33315542074504,1), (174522600,30533210033978,0), (176053500,41124223091603,0), (177924600,40056629564603,1),
  (178442375,4381331143879,1), (180135900,27330429452978,0), (183545375,41140517357629,1), (186096875,17483615338879,1), (193233600,19857274763978,1), (193751375,30585899533879,0),
  (198854375,25308590622004,0), (201405875,1651688603254,0), (203269500,33238589085353,0), (205140600,32170995558353,1), (209060375,14753972798254,0), (211611875,33133565905129,1),
  (212795100,1053070595228,0), (214326000,11644083652853,1), (216714875,27856256993254,1), (221817875,22578948081379,0), (221980500,22562653815353,0), (224369375,40958541188254,1),
  (226233000,23957804447228,1), (226920875,17301639169504,1), (229472375,35681232276379,0), (229635000,33481223977853,1), (241542000,3758449646603,1), (242229875,1469712433879,1),
  (244781375,19849305540754,0), (246815100,12214275650228,1), (247332875,38228898647629,0), (249196500,14677019809103,1), (249884375,14571996628879,0), (252435875,32951589735754,0),
  (252598500,24200439339728,0), (254469600,23132845812728,0), (254987375,9294687717004,1), (256680900,10406645701103,0), (260253000,35119009502228,1), (264505500,36514160134103,0),
  (267744875,17119663000129,1), (267907500,4001084539103,1), (270296375,35499256107004,1), (279644400,1125861062978,1), (281685600,15247211806478,1), (285605375,19667329371379,1),
  (287298900,12044431225478,0), (293259875,32769613566379,0), (294953400,22963001387978,1), (295123500,38151945658478,1), (298362875,27492304654504,0), (300396600,4571276536478,0),
  (300914375,3835402635754,0), (303465875,22214995742629,0), (306017375,40594588849504,0), (306180000,16557440225978,1), (308568875,16937686830754,0), (310432500,17952590857853,0),
  (313834500,27476010388478,1), (318774875,6383069007004,1), (319958100,27803567493353,1), (321326375,24762662113879,1), (323877875,1105760095129,0), (326429375,19485353202004,0),
  (329143500,7276655587853,0), (331532375,14208044290129,1), (333225900,35519357074853,1), (333396000,8671806219728,0), (335267100,7604212692728,1), (340880400,4401432111728,0),
  (341050500,19590376382228,0), (342921600,18522782855228,1), (346323600,28046202385853,1), (346841375,40412612680129,0), (351944375,35135303768254,1), (357047375,29857994856379,0),
  (358230600,40359923180228,1), (359598875,6201092837629,0), (359761500,8914441112228,1), (362150375,24580685944504,0), (363843900,37157142599228,1), (364701875,923783925754,0),
  (367416000,19833011274728,1), (371668500,21228161906603,0), (373539600,20160568379603,1), (377459375,8748759208879,0), (382562375,3471450297004,1), (385113875,21851043403879,1),
  (386807400,27876357961103,1), (386977500,1028807105978,0), (390379500,10552226636603,1), (392768375,34953327598879,1), (394461900,38794928123603,1), (394632000,11947377268478,0),
  (396503100,10879783741478,0), (397871375,29676018687004,0), (407559600,31321773434603,0), (408077375,19121400863254,1), (410628875,37500993970129,0), (418283375,8566783039504,1),
  (419466600,1598999103353,0), (420997500,12190012160978,1), (422868600,11122418633978,1), (423386375,3289474127629,0), (425250000,13585162792853,1), (425937875,21669067234504,0),
  (428489375,40048660341379,0), (430523100,22040988796478,1), (431040875,16391758322629,1), (432734400,9314788684853,1), (438695375,29494042517629,0), (440388900,20233358847353,1),
  (440559000,35422303117853,0), (443798375,24216733605754,0), (443961000,2909227522853,0), (445832100,1841633995853,1), (448213500,4304378154728,0), (451452875,37319017800754,0),
  (451615500,13827797685353,0), (453486600,12760204158353,0), (454004375,13662115782004,0), (456555875,32041708888879,0), (461658875,26764399977004,1), (463522500,26141518479728,1),
  (466761875,21487091065129,1), (466924500,35664938010353,0), (469313375,39866684172004,1), (471006900,21871144371728,1), (471177000,37060088642228,1), (471864875,16209782153254,0),
  (473048100,35992495115228,1), (476450100,3479419520228,0), (476967875,10932473241379,0), (480702600,4874570152103,0), (484104600,14397989682728,1), (484622375,24034757436379,1),
  (489725375,18757448524504,1), (489888000,26384153372228,1), (492276875,37137041631379,1), (494140500,27779304004103,0), (496011600,26711710477103,0), (497542500,37302723534728,0),
  (499931375,8202830700754,0), (501624900,23508929896103,1), (509449500,7579949203478,0), (510137375,39684708002629,0), (517791875,10750497072004,0), (520506000,28021938896603,0),
  (522377100,26954345369603,0), (522894875,5473188160129,1), (524588400,14228145257978,1), (526629600,28349496001478,1), (530549375,18575472355129,1), (535652375,13298163443254,1),
  (535815000,7822584095978,0), (537686100,6754990568978,1), (538203875,31677756550129,1), (540755375,8020854531379,1), (543306875,26400447638254,0), (543469500,18741154258478,1),
  (545858375,2743545619504,1), (547722000,20136304890353,0), (548409875,21123138726379,1), (551124000,29659724420978,1), (553512875,15845829814504,1), (555206400,15865930782353,1),
  (561167375,28948114009504,1), (563031000,41973445215353,0), (563718875,5291211990754,1), (566270375,23670805097629,1), (568304100,8392776093353,1), (568821875,13903078879,0),
  (570685500,10855520252228,0), (571373375,18393496185754,1), (575958600,19311346255853,0), (576476375,13116187273879,1), (578340000,21774090414728,1), (580211100,20706496887728,0),
  (581742000,31297509945353,1), (583613100,30229916418353,0), (585994500,32692660577228,1), (586682375,2561569450129,0), (589396500,179584982228,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (54970801318125, 141108406756, [
  (8342375,47367846078533,1), (13445375,24760806575408,1), (20412000,4186578633631,0), (74681375,28330339128533,0), (79784375,5723299625408,0), (84887375,38087061440408,1),
  (89990375,15480021937283,1), (132678000,53922065540506,1), (142884000,28459399994881,1), (183708000,36550340448631,0), (199017000,25841742789256,1), (222668375,32375809355408,0),
  (237977375,19525492164158,0), (239841000,33932683243006,1), (250047000,8470017697381,1), (289007375,13338302405408,0), (294110375,45702064220408,1), (299213375,23095024717283,0),
  (304316375,487985214158,1), (314522375,10244707526033,0), (316386000,35360496264256,1), (341901000,54160034377381,1), (365552375,4057517767283,1), (372519000,32742839058631,1),
  (428652000,30125181853006,0), (449064000,34170652079881,1), (452303375,4533455441033,0), (494991000,2044859101756,0), (518642375,40466749809158,1), (528848375,50223472121033,0),
  (539054375,5009393114783,0), (561330000,28935337668631,1), (571536000,3472672123006,1), (627669000,855014917381,0), (656423375,34755497724158,1), (668493000,8945955371131,1),
  (683802000,53208159029881,1), (694008000,27745493484256,0), (714420000,31790963711131,1), (727865375,48081752589158,0), (732968375,25474713086033,1), (738071375,2867673582908,1),
  (743174375,35231435397908,1), (745038000,10373768392381,1), (758483375,22381118206658,1), (763586375,54744880021658,0), (790965000,33218776732381,0), (801171000,7756111186756,1),
  (816480000,52018314845506,0), (824822375,3343611256658,1), (857304000,5138453981131,1), (880955375,29520183312908,0), (923643000,32028932548006,0), (952397375,42846438177908,1),
  (957500375,20239398674783,1), (959364000,25365805115506,1), (972809375,7389081483533,0), (977912375,39752843298533,0), (989982000,3948609796756,0), (1000188000,33456745569256,1),
  (1035909000,26793618136756,0), (1044251375,20715336348533,0), (1054457375,30472058660408,0), (1066527000,5376422818006,0), (1112454000,28221431158006,0), (1115693375,34041591213533,0),
  (1122660000,2758765612381,1), (1178793000,141108406756,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (54970801318125, 606469687756, [
  (14125775,47632255897283,0), (24331775,2418176891033,1), (39640775,44538661017908,0), (60215400,9792066791131,0), (66856775,33909386304158,1), (71959775,11302346801033,1),
  (76545000,2034282709006,0), (85567775,5987709444158,0), (90670775,38351471259158,0), (90833400,43345672790506,1), (95773775,15744431756033,1), (95936400,3128939358631,1),
  (96616800,5096148410131,1), (100876775,48108193571033,0), (106142400,32637075131131,0), (121288775,12650836876658,1), (133195775,14871879354158,0), (157852800,17232559090756,0),
  (162112775,51677726124158,1), (167215775,29070686621033,1), (172318775,6463647117908,0), (172481400,4556752379881,1), (177421775,38827408932908,0), (178605000,22261633843381,1),
  (183367800,36032097203881,0), (187627775,48584131244783,0), (203779800,40077567430756,1), (213305400,12647692833631,1), (214843775,37954856531033,1), (223511400,42155828606131,1),
  (225049775,47711578842908,1), (233554775,10033179671033,1), (238657775,42396941486033,1), (244944000,49152112410256,0), (255150000,23689446864631,0), (259069775,6939584791658,1),
  (259232400,35492701173631,1), (259912800,37459910225131,0), (269275775,16696307103533,0), (269438400,10030035628006,1), (279644400,39538171400506,1), (280324800,41505380452006,0),
  (281182775,18917349581033,1), (285768000,2272251545881,1), (286285775,51281111396033,1), (290530800,16042714906381,1), (299893775,45966474039158,0), (301594775,38430794204783,0),
  (304996775,23359434536033,1), (305159400,3366908195506,1), (315365400,32875043968006,0), (321489000,50579925431506,1), (326251800,9379587473881,0), (335614775,52629601471658,1),
  (336457800,38887723246381,0), (347521775,54850643949158,1), (352107000,29162730112756,0), (352624775,32243604446033,1), (357727775,9636564942908,1), (367075800,17470527927631,1),
  (372178800,32224595813881,0), (381704400,4794721216756,1), (386644775,46442411712908,1), (398034000,52007738452756,0), (401953775,33592094521658,1), (407056775,10985055018533,1),
  (412322400,38348327216131,1), (422528400,12885661670506,1), (433414800,44361006494506,0), (438517800,4144273062631,1), (439375775,32719542119783,1), (454684775,19869224928533,1),
  (468292775,14554587571658,0), (469135800,37697879062006,0), (479341800,12235213516381,0), (488867400,39776140237381,1), (495508775,3925312857908,1), (500611775,36289074672908,0),
  (505197000,32018356155256,1), (515920775,23438757481658,1), (519322775,8367397812908,1), (524425775,40731159627908,1), (529528775,18124120124783,1), (534794400,7650347259256,1),
  (545000400,37158483031756,0), (555043775,15030525245408,0), (566950775,17251567722908,0), (572053775,49615329537908,1), (576298800,17708496764506,1), (580721400,30495355599256,1),
  (581401800,32462564650756,0), (595867775,54057414492908,1), (597051000,22737571517131,0), (600970775,31450374989783,1), (601133400,34540825826131,0), (602671775,23914695155408,0),
  (606073775,8843335486658,1), (621382775,50963819613533,1), (631751400,13123630507381,0), (632431800,15090839558881,0), (641957400,42631766279881,1), (657266400,31923168620506,0),
  (673596000,24165384538381,1), (677515775,22169590351658,1), (682618775,54533352166658,1), (683802000,53673520310881,0), (687721775,31926312663533,1), (697927775,41683034975408,0),
  (698090400,40014109074256,0), (708133775,51439757287283,1), (714420000,32256324992131,0), (730246775,8446720758533,0), (733811400,33350981641756,0), (740452775,18203443070408,1),
  (750658775,27960165382283,1), (754903800,39363660920131,1), (765109800,13900995374506,1), (769369775,38488522283,0), (800830800,7237867942006,0), (810356400,34778794663006,0),
  (815296775,16458338266658,0), (816997775,8922658432283,1), (822100775,41286420247283,0), (830605775,3608021075408,1), (835708775,35971782890408,0), (847098000,31066480807756,0),
  (851017775,23121465699158,1), (851180400,42869735116756,1), (856283400,2653001684881,1), (867169800,34128346508881,0), (883336775,44855952800408,0), (888439775,22248913297283,1),
  (891841775,7177553628533,0), (893542775,54612675112283,1), (896944775,39541315443533,1), (902047775,16934275940408,1), (917356775,4083958749158,1), (933508800,6048023757631,1),
  (938952000,21785696169631,1), (953920800,10093493984506,0), (954778775,3211406347283,0), (974332800,14138964211381,0), (983695775,40017253117283,0), (995085000,19168038964006,0),
  (1004107775,4559896422908,0), (1005291000,48676174736506,0), (1010053800,7475836778881,1), (1025703000,52721644963381,1), (1029622775,1466301543533,0), (1030465800,11521307005756,0),
  (1035909000,27258979417756,1), (1040671800,41029442778256,1), (1044931775,43586785670408,1), (1050034775,20979746167283,1), (1055137775,53343507982283,1), (1060403400,43107703953631,0),
  (1065506400,2890970521756,0), (1076392800,34366315345756,0), (1085918400,6936440748631,1), (1102248000,54149457984631,1), (1107868775,39620638389158,0), (1112454000,28686792439006,1),
  (1116536400,40490046748006,0), (1117216800,42457255799506,0), (1126579775,11698961529158,0), (1131682775,44062723344158,1), (1131845400,29781449088631,1), (1136785775,21455683841033,1),
  (1152094775,8605366649783,1), (1158898775,33433448630408,0), (1168587000,26069135233381,1), (1172669400,37872389542381,0), (1178793000,606469687756,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (54970801318125, 1928518781506, [
  (5620775,17674623432908,1), (15826775,27431345744783,0), (20929775,4824306241658,1), (66339000,28818997348381,1), (92371775,18150561106658,1), (96957000,7401802029631,1),
  (148504775,44327133162908,1), (153607775,21720093659783,0), (285768000,3594300639631,0), (316903775,12915246695408,1), (367933775,6728056936658,1), (378139775,16484779248533,0),
  (392931000,38575719660256,0), (418446000,2404456455256,0), (428652000,31912592227756,0), (434272775,42661351304783,1), (444478775,52418073616658,1), (449064000,35958062454631,0),
  (459787775,39567756425408,0), (484785000,29294935022131,1), (494991000,3832269476506,1), (531229775,52894011290408,1), (536332775,30286971787283,0), (541435775,7679932284158,1),
  (581742000,34768218270256,0), (591948000,9305552724631,0), (602154000,38813688497131,0), (607257000,53567756383381,0), (617463000,28105090837756,1), (648081000,6687895519006,1),
  (658804775,37426036893533,0), (663907775,14818997390408,1), (689422775,11725402511033,0), (724626000,8115708540256,0), (734832000,37623844312756,1), (739935000,52377912199006,0),
  (750658775,15294935064158,1), (755761775,47658696879158,0), (857304000,6925864355881,1), (873130775,22434000170408,1), (888439775,9583682979158,0), (898645775,19340405291033,1),
  (949675775,13153215532283,0), (1010394000,9781490398381,0), (1046115000,3118362965881,0), (1056321000,32626498738381,0), (1076733000,36671968965256,1), (1092042000,25963371305881,1),
  (1102765775,49562447574158,0), (1112971775,4348368567908,1), (1128280775,46468852694783,1), (1143072000,8591646214006,1), (1168587000,27391184327131,0), (1178793000,1928518781506,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (79402268570625, 674814566116, [
  (1701000,21298780428616,1), (3402000,41922746291116,1), (4940375,74174777503763,1), (8342375,44270027003138,0), (9362975,11477921281763,0), (16847375,9209285036888,0),
  (18548375,33958044071888,1), (20412000,9955599204241,1), (24154200,7686962959366,1), (25515000,71827496791741,1), (27053375,78299570676263,0), (27216000,13049194083616,1),
  (30455375,48394820175638,0), (30618000,54297125808616,0), (32156375,73143579210638,1), (38960375,13334078209388,1), (44063375,8178086743763,1), (54269375,77268372383138,0),
  (54432000,25423573601116,0), (56133000,46047539463616,0), (66176375,12302879916263,0), (67877375,37051638951263,1), (68897975,4259533229888,1), (73143000,14080392376741,0),
  (74844000,34704358239241,0), (76382375,1990896985013,1), (78246000,75952289964241,0), (81485375,76237174090013,0), (85390200,35529316873741,1), (89990375,41176432123763,0),
  (96957000,64609108739866,1), (98495375,6115690157513,0), (101216975,77474612041763,0), (102060000,47078737756741,0), (103598375,959698691888,1), (103761000,67702703619241,1),
  (107163000,29548366773616,0), (107503200,65434067374366,1), (108864000,50172332636116,1), (117206375,40145233830638,1), (122309375,34989242365013,1), (122472000,56359522394866,0),
  (125874000,18205185549241,1), (130977000,674814566116,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (79402268570625, 689317301389, [
  (1538375,18500856684077,1), (1701000,70810801233889,0), (2721600,65242330451014,0), (3239375,39124822546577,1), (4422600,55961545812889,0), (4940375,59748788409077,1),
  (6123600,46680761174764,1), (6641375,970485700952,0), (7484400,39256133464264,1), (7824600,37399976536639,0), (8342375,21594451563452,0), (8505000,33687662681389,1),
  (9185400,29975348826139,0), (10043375,42218417425952,0), (11744375,62842383288452,1), (13445375,4064080580327,1), (13608000,5845308767014,1), (15146375,24688046442827,1),
  (15309000,75966792699514,0), (16847375,45312012305327,0), (17010000,66686008061389,0), (18030600,61117537278514,1), (18548375,65935978167827,0), (18711000,57405223423264,0),
  (19391400,53692909568014,1), (19731600,51836752640389,0), (20249375,7157675459702,1), (21432600,42555968002264,1), (21950375,27781641322202,0), (22113000,38843654147014,1),
  (23814000,29562869508889,1), (24834600,23994398726014,0), (25352375,69029573047202,1), (26535600,14713614087889,1), (27053375,10251270339077,0), (27896400,7288986377389,0),
  (28754375,30875236201577,0), (28917000,1720515594514,1), (29597400,77410470309889,1), (29937600,75554313382264,0), (30455375,51499202064077,1), (30618000,71841999527014,1),
  (32156375,72123167926577,0), (32319000,62561214888889,1), (33339600,56992744106014,0), (33857375,13344865218452,1), (34020000,53280430250764,0), (34700400,49568116395514,1),
  (35558375,33968831080952,1), (35721000,43999645612639,0), (36741600,38431174829764,1), (37259375,54592796943452,0), (37422000,34718860974514,0), (38442600,29150390191639,0),
  (38960375,75216762805952,1), (39123000,25438076336389,0), (40661375,16438460097827,1), (41844600,10588820915389,1), (42362375,37062425960327,1), (42525000,6876507060139,1),
  (43205400,3164193204889,0), (43545600,1308036277264,0), (44063375,57686391822827,1), (44226000,76997990992639,0), (45764375,78310357685327,0), (45927000,67717206354514,0),
  (46607400,64004892499264,0), (46947600,62148735571639,1), (47465375,19532054977202,0), (47628000,58436421716389,0), (48648600,52867950933514,1), (49166375,40156020839702,1),
  (49329000,49155637078264,1), (50349600,43587166295389,0), (50867375,60779986702202,0), (51030000,39874852440139,1), (52568375,2001683994077,0), (52731000,30594067802014,0),
  (53751600,25025597019139,1), (54269375,22625649856577,0), (55112400,17600969308639,0), (55452600,15744812381014,0), (55970375,43249615719077,0), (56133000,12032498525764,1),
  (56813400,8320184670514,0), (57834000,2751713887639,1), (58514400,78441668603014,1), (58854600,76585511675389,0), (59535000,72873197820139,0), (61073375,25719244735952,1),
  (61236000,63592413182014,0), (62256600,58023942399139,0), (63617400,50599314688639,0), (66176375,8188873752827,0), (66339000,35750059267639,1), (67019400,32037745412389,1),
  (67877375,28812839615327,0), (68720400,22756960774264,0), (69060600,20900803846639,1), (69741000,17188489991389,1), (70421400,13476176136139,1), (70761600,11620019208514,1),
  (71279375,70060771340327,0), (71442000,7907705353264,0), (72462600,2339234570389,1), (72980375,11282468632202,1), (74163600,72460718502889,0), (74681375,31906434494702,0),
  (74844000,68748404647639,1), (75524400,65036090792389,0), (76382375,52530400357202,1), (76545000,59467620009514,0), (77225400,55755306154264,1), (77565600,53899149226639,0),
  (78083375,73154366219702,0), (78246000,50186835371389,1), (79784375,14376063511577,1), (81485375,35000029374077,1), (81648000,31625266095139,1), (82328400,27912952239889,1),
  (83186375,55623995236577,0), (83349000,22344481457014,1), (84887375,76247961099077,0), (85050000,13063696818889,0), (86070600,7495226036014,0), (86588375,17469658390952,1),
  (87771600,77616709968514,0), (88289375,38093624253452,0), (89472600,68335925330389,1), (89990375,58717590115952,1), (91173600,59055140692264,1), (91691375,79341555978452,1),
  (91854000,55342826837014,0), (93392375,20563253270327,0), (93555000,46062042198889,1), (94235400,42349728343639,0), (95093375,41187219132827,1), (95256000,36781257560764,1),
  (96276600,31212786777889,0), (96794375,61811184995327,1), (97977600,21932002139764,0), (98658000,18219688284514,1), (99338400,14507374429264,1), (100196375,23656848149702,0),
  (101379600,3370432863514,0), (101897375,44280814012202,1), (102060000,79060387578889,1), (103598375,64904779874702,0), (104441400,66067289085514,0), (104781600,64211132157889,0),
  (105299375,6126477166577,0), (105462000,60498818302639,0), (106142400,56786504447389,1), (106482600,54930347519764,0), (107000375,26750443029077,0), (107163000,51218033664514,1),
  (108183600,45649562881639,0), (108701375,47374408891577,0), (110402375,67998374754077,1), (110565000,32656464388264,0), (112103375,9220072045952,0), (112266000,23375679750139,1),
  (113286600,17807208967264,1), (113804375,29844037908452,0), (113967000,14094895112014,0), (114647400,10382581256764,1), (114987600,8526424329139,1), (115505375,50468003770952,1),
  (116688600,78647908261639,1), (117206375,71091969633452,0), (118049400,71223280551139,0), (119070000,65654809768264,0), (120090600,60086338985389,0), (120608375,32937632787827,0),
  (120771000,56374025130139,0), (121791600,50805554347264,0), (122309375,53561598650327,0), (122472000,47093240492014,1), (123152400,43380926636764,1), (124010375,74185564512827,1),
  (125193600,32243985071014,0), (125711375,15407261804702,0), (125874000,28531671215764,0), (126554400,24819357360514,1), (127412375,36031227667202,0), (127575000,19250886577639,1),
  (129113375,56655193529702,0), (129276000,9970101939514,1), (130814375,77279159392202,1), (130977000,689317301389,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (79402268570625, 1324087565491, [
  (1701000,21948053427991,1), (3239375,70202754448763,1), (11744375,35142012482513,1), (20249375,81270516263,1), (23814000,51852803928616,1), (25515000,72476769791116,0),
  (27216000,13698467082991,1), (28917000,34322432945491,1), (38960375,34110814189388,1), (44063375,28954822723763,0), (47465375,78452340793763,1), (49329000,43603217583616,0),
  (51030000,64227183446116,0), (66176375,33079615896263,0), (73143000,14729665376116,0), (74681375,77421142500638,1), (74844000,35353631238616,0), (76545000,55977597101116,0),
  (83186375,42360400534388,1), (83349000,59071191980491,1), (98658000,6480079031116,0), (100359000,27104044893616,1), (101897375,76389944207513,0), (107000375,71233952741888,0),
  (110402375,41329202241263,1), (115505375,36173210775638,1), (125711375,25861227844388,1), (130977000,1324087565491,0)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (79402268570625, 1667820329866, [
  (3239375,1799934338138,0), (3402000,42915752054866,1), (5103000,63539717917366,1), (8342375,76046211443138,0), (13445375,70890219977513,0), (20412000,10948604967991,0),
  (21950375,35829478011263,1), (28917000,34666165709866,0), (32319000,75914097434866,0), (38960375,45110262649388,0), (51030000,64570916210491,1), (52731000,5792613502366,1),
  (57671375,79139806322513,0), (67877375,68827823391263,0), (76545000,56321329865491,0), (81485375,28611089959388,0), (83349000,59414924744866,1), (84887375,78108608029388,1),
  (93392375,43047866063138,0), (98495375,37891874597513,1), (100359000,27447777657991,1), (103761000,68695709382991,1), (108701375,27579891666263,0), (110565000,71789304262366,0),
  (117206375,71921418270638,1), (122309375,66765426805013,1), (127575000,39822157175491,1), (130977000,1667820329866,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (79402268570625, 2370562870366, [
  (4259975,39136951055138,1), (5103000,64242460457866,1), (5960975,63885710090138,1), (14465975,28824968123888,0), (17867975,78322486193888,0), (22113000,32275313370991,1),
  (23814000,52899279233491,1), (27216000,14744942387866,1), (41681975,27793769830763,1), (50186975,72135296435138,0), (51030000,65273658750991,1), (52731000,6495356042866,1),
  (57834000,68367253630366,1), (59535000,9588950922241,0), (63794975,31918563003263,1), (74000975,21606580072013,0), (77402975,71104098142013,0), (81648000,39493701422866,0),
  (85907975,36043356175763,1), (87608975,60792115210763,0), (91010975,30887364710138,0), (100359000,28150520198491,1), (105462000,10620149215366,1), (107163000,31244115077866,0),
  (112266000,13713744094741,1), (123329975,24700174951388,0), (126731975,74197693021388,1), (130977000,2370562870366,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (79402268570625, 3218437022491, [
  (9703175,34301776836263,0), (10723775,1509671114888,0), (13105175,4397026335638,0), (18370800,35391823767991,0), (21610175,48738552940013,1), (23473800,17861452784866,1),
  (27216000,15592816539991,0), (30277800,20955047664241,1), (30618000,56840748264991,1), (32319000,77464714127491,1), (35218175,8521819508138,0), (35721000,39310377281866,0),
  (45424175,77612105147513,1), (46444775,44819999426138,1), (47287800,68390169147991,1), (51547775,39664007960513,0), (54091800,71483764027366,1), (56133000,48591161919991,1),
  (57331175,12646612680638,0), (59535000,10436825074366,0), (65155775,78849543099263,0), (68557775,48944792598638,0), (70258775,73693551633638,1), (76204800,21986245957366,1),
  (78246000,78495912420616,0), (82165775,8728059166763,1), (83349000,60965541437491,1), (84547175,11615414387513,1), (100876775,42757602839888,1), (101719800,13736659612366,1),
  (102060000,49622360213116,1), (104278775,12852852339263,1), (105979775,37601611374263,0), (107163000,32091989229991,1), (110565000,73339920954991,1), (116866175,5428224628763,1),
  (122989775,46882396012388,1), (123832800,43641410112991,1), (125533800,64265375975491,1), (128092775,41726404546763,1), (130474175,44613759767513,0), (130977000,3218437022491,0)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (79402268570625, 3256629551866, [
  (1701000,23880595414366,1), (11907000,68222122018741,0), (17527775,22324599624263,0), (41341775,51198151831763,0), (59535000,10475017603741,0), (61236000,31098983466241,0),
  (85567775,59447738176763,0), (100876775,43979763779888,0), (107163000,32130181759366,1), (109381775,8919021813638,1), (112783775,58416539883638,1), (130977000,3256629551866,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (79402268570625, 6151623278491, [
  (9362975,75572624078888,1), (14465975,70416632613263,0), (20412000,15432407916616,1), (33176975,25043907715763,0), (45083975,39480683819513,1), (47628000,27806787434116,0),
  (50186975,34324692353888,0), (51030000,69054719159116,0), (56133000,51524348175991,1), (63794975,73510227492638,0), (68897975,68354236027013,0), (71442000,78335503797241,1),
  (74844000,40181166951616,1), (79947000,22650795968491,1), (83349000,63898727693491,0), (87608975,22981511129513,0), (99515975,37418287233263,0), (107163000,35025175485991,1),
  (123329975,66291839440763,1), (127575000,44305960124116,1), (128432975,61135847975138,0), (130977000,6151623278491,0)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (79402268570625, 6174538796116, [
  (3402000,47422470521116,0), (6641375,36707906186888,0), (11907000,71140031262991,0), (12764975,78162077570513,1), (15649200,68871395018116,1), (24671975,13196585103638,1),
  (29774975,8040593638013,1), (36061200,78152179656241,0), (39463200,39997842810616,1), (42362375,615965927513,0), (53588975,36914145845513,1), (59875200,49278627448741,0),
  (61073375,34645509600638,0), (62937000,54640858572991,0), (63277200,11124290603116,1), (72980375,49082285704388,1), (83689200,20405075241241,0), (84206975,5978197051763,0),
  (86751000,25767306365491,0), (87091200,61653006966241,1), (89309975,822205586138,0), (107163000,35048091003616,0), (108701375,12990345445013,0), (113804375,7834353979388,1),
  (119410200,56497015500616,0), (119927975,49288525363013,0), (125030975,44132533897388,1), (130977000,6174538796116,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (79402268570625, 7037689959991, [
  (1701000,27661655822491,0), (5103000,68909587547491,1), (5620775,49479488009888,0), (6804000,10131284839366,0), (9022775,19574737509263,1), (24331775,4106763112388,1),
  (25515000,78190372185616,0), (27216000,19412069477491,0), (30618000,60660001202491,1), (35721000,43129630219366,0), (36238775,18543539216138,0), (46444775,8231556284888,0),
  (49846775,57729074354888,0), (52731000,11162483132491,0), (58351775,22668332388638,1), (62937000,55504009736866,0), (65155775,42261099958013,1), (73660775,7200357991763,0),
  (77062775,56697876061763,1), (82165775,51541884596138,0), (86751000,26630457529366,1), (100876775,6169159698638,0), (102060000,53441613150616,0), (104278775,55666677768638,0),
  (109381775,50510686303013,0), (110565000,77159173892491,0), (112266000,18380871184366,1), (130977000,7037689959991,0)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (79402268570625, 10963881979741, [
  (33176975,20231649014513,0), (35721000,47055822239116,0), (39980975,39824416583888,0), (45083975,34668425118263,0), (56133000,56336606877241,1), (59535000,18182270031616,1),
  (63794975,68697968791388,1), (68897975,63541977325763,0), (127575000,49118218825366,0), (130977000,10963881979741,0)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (79402268570625, 17479527491116, [
  (3239375,31360952074388,0), (22113000,47384277991741,1), (23814000,68008243854241,0), (30455375,30329753781263,0), (45927000,18510725784241,0), (66176375,73640082092513,1),
  (83186375,3518598160013,0), (98495375,67452892333763,1), (101897375,37548141833138,1), (120771000,52540269457366,0), (129276000,76257830199241,1), (130977000,17479527491116,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (79402268570625, 19068336713116, [
  (3919775,12700082221763,1), (26032775,16824875394263,1), (39640775,56010410533013,0), (47628000,40723500868741,0), (48145775,20949668566763,0), (61753775,60135203705513,0),
  (76545000,73721846248741,0), (81648000,56191475265616,0), (99175775,48792022481138,0), (100359000,44848294041241,1), (105462000,27317923058116,1), (107680775,13731280514888,1),
  (129276000,77846639421241,0), (130977000,19068336713116,0)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (126109485376875, 257428296017, [
  (3239375,16062739493656,1), (3402000,107138098442267,1), (4259975,83685084033406,0), (5790875,59009115466156,1), (5953500,124243858363517,0), (11056500,32345892829142,0),
  (15309000,102891987823517,0), (28754375,67198043088031,0), (37939775,45251717061406,1), (40491275,88198093033906,1), (50186975,100062939277156,0), (51717875,75386970709906,0),
  (51880500,53819080815392,1), (60385500,68801785427267,0), (60903275,53440644683281,1), (63454775,96387020655781,1), (72292500,64555674808517,1), (75694500,45326859577892,0),
  (82498500,6869229116642,1), (87601500,41080748959142,0), (118219500,120240382637267,0), (120608375,99953753575531,1), (122472000,64676992254767,1), (129793775,78007427548906,0),
  (136930500,77536641557267,0), (137781000,41202066405392,0), (141020375,65196305224906,1), (143571875,108142681197406,0), (148837500,73290530938517,0), (155308775,3033245766406,1),
  (159043500,15604085246642,0), (163983875,73385232846781,1), (164146500,49815605089142,1), (165004475,14898092009656,1), (166535375,116331608819281,0), (168399000,120361700083517,0),
  (178272275,11222173388281,1), (210931475,31275947253406,0), (228784500,62796571837892,0), (232874375,97952015712406,0), (240691500,58550461219142,0), (244944000,2987070836642,1),
  (256858475,47653802497156,1), (260253000,105621630364142,0), (279821975,55842730119031,1), (281352875,31166761551781,1), (281515500,80023649205392,0), (290538275,9220435525156,1),
  (296824500,56548723356017,0), (302785475,64031657740906,1), (306180000,35196852816017,0), (316053275,60355739119531,0), (320638500,48056502118517,0), (324728375,4598240823031,1),
  (327442500,9598871657267,0), (339016775,68544666741406,1), (361980275,76733594363281,1), (373206875,63922472039281,0), (378472500,99495099328517,0), (382392275,41976146012656,0),
  (393618875,29165023688656,1), (403987500,18333727787267,0), (409090500,52545247629767,0), (413343000,123091342624142,0), (416582375,37353951310531,1), (419133875,80300327283031,0),
  (424399500,29070321780392,0), (426951000,46176081701642,0), (428319275,58354001256406,1), (439708500,5595395931017,0), (440566475,113165223472156,1), (451282775,66542928878281,0),
  (453834275,109489304850781,1), (457569000,125335715379767,0), (466924500,103983844839767,0), (470326500,84755029609142,0), (485472875,61920734176156,0), (485635500,61280103759767,1),
  (488187000,78385863681017,0), (489037500,42051288529142,0), (499761275,125867160094531,0), (500944500,37805177910392,0), (504346500,18576362679767,0), (508436375,70109661798031,0),
  (516253500,14330252061017,1), (532420475,19811448582781,1), (534114000,7961086132892,1), (546871500,93489885739142,1), (577326875,94676444663656,1), (601310975,44378231448406,0),
  (602841875,19702262881156,1), (612027275,123865422231406,0), (614578775,40702312827031,0), (619164000,31678646874767,1), (623253875,111054299907406,0), (623416500,102224741869142,0),
  (635323500,97978631250392,1), (637542275,48891240448906,1), (641277000,95855575941017,0), (642127500,59521000789142,1), (646217375,119243227529281,0), (648768875,36080118124906,0),
  (649782000,110838280552892,0), (650632500,74503705401017,1), (654034500,55274890170392,1), (669180875,1322669774281,0), (680917775,22322719720156,1), (692144375,9511597396156,0),
  (693164975,77133941935906,1), (694695875,52457973368656,1), (706432775,73458023314531,0), (711868500,106713487380392,1), (715270500,87484672149767,1), (729396275,81646950936406,1),
  (730579500,64009746300392,1), (738071375,25889452639906,0), (745888500,40534820451017,1), (749808275,46889502585781,0), (763749000,34165654522892,1), (772254000,49148359134767,0),
  (775323275,98024806180156,0), (779058000,10690728673517,0), (785018975,109889652423406,0), (786549875,85213683856156,0), (788413500,115448343510392,1), (791815500,96219528279767,0),
  (795735275,63267357829531,0), (798286775,106213733802031,0), (803722500,91973417661017,1), (807124500,72744602430392,0), (807982475,118078580045281,0), (809513375,93402611478031,0),
  (818181000,104833066963517,1), (822433500,49269676581017,0), (832476875,101591539099906,1), (837742500,25794750731642,0), (841662275,79645213073281,1), (844213775,122591589045781,1),
  (852888875,66834090749281,1), (864625775,87834140695156,0), (868360500,104954384409767,0), (879417000,10933363566017,0), (883669500,81479458560392,1), (886221000,98585218481642,0),
  (894726000,113567923093517,1), (898815875,83211945993031,0), (901530000,75110292632267,0), (910552775,104211995938906,0), (916839000,51635366782892,1), (922799975,32913732777781,0),
  (924330875,8237764210531,1), (941503500,6808570393517,0), (945763475,41102660399656,1), (947294375,16426691832406,1), (962766000,107320074611642,1), (967706375,107778728858656,1),
  (970257875,24615619454281,1), (971271000,122302779223517,1), (972121500,85968204071642,1), (975523500,66739388841017,0), (986580000,98827853374142,0), (990669875,115967656480531,1),
  (990832500,43264462991642,1), (1006141500,19789537142267,1), (1014653975,65669443265281,0), (1016184875,40993474698031,0), (1021450500,122424096669767,0), (1025370275,19047148671406,0),
  (1027921775,61993524643906,0), (1032507000,28403075826017,1), (1033357500,118177986051017,0), (1036596875,6236026347406,0), (1036759500,98949170820392,1), (1059560375,14424953969281,0),
  (1063975500,71228134352267,0), (1067377500,51999319121642,1), (1082686500,28524393272267,0), (1083544475,90236226130906,1), (1085075375,65560257563656,0), (1085238000,45630153193517,0),
  (1105487375,30802809213031,0), (1106507975,98425153752781,0), (1108038875,73749185185531,0), (1109902500,803356804142,1), (1113304500,107684026950392,0), (1124361000,13663006106642,0),
  (1125211500,103437916331642,1), (1128613500,84209101101017,0), (1131165000,101314861022267,1), (1136268000,9416895487892,0), (1139670000,116297565634142,1), (1140520500,79962990482267,1),
  (1165702775,111127090375156,0), (1166886000,88576529166017,1), (1176929375,98315968051156,1), (1177092000,30890083474142,1), (1185597000,45872788086017,1), (1189849500,116418883080392,1),
  (1197341375,63558519700531,0), (1197504000,41626677467267,0), (1216215000,125032421764142,0), (1217065500,88697846612267,1), (1220304875,71747447322406,0), (1221325475,13260306485281,1),
  (1222856375,114693823294906,1), (1223019000,86574791302892,0), (1228122000,120786311145392,0), (1232041775,92747497268281,1), (1238328000,63099865453517,0), (1244288975,21449234107156,1),
  (1245819875,122882750916781,0), (1247683500,41747994913517,0), (1255005275,100936424890156,1), (1262992500,18273069064142,0), (1266231875,88125302566156,1), (1266394500,125153739210392,1),
  (1267252475,29638161729031,1), (1289358000,26886607747892,0), (1293610500,97432702742267,0), (1303483775,34151170729531,1), (1312321500,54728961662267,1), (1314710375,21340048405531,1),
  (1326447275,42340098351406,0), (1336142975,54204944594656,0), (1346859275,7582650000781,1), (1354846500,3532999344767,1), (1358085875,120881013053656,1), (1373557500,86938743641642,1),
  (1381049375,2960455298656,1), (1391418000,80569577713517,0), (1406564375,54095758893031,0), (1406727000,57094651864142,0), (1415232000,72077356476017,1), (1422036000,33619726014767,1),
  (1434793500,119148525621017,1), (1446700500,114902415002267,1), (1449939875,27527238164281,1), (1450102500,95673599771642,1), (1462009500,91427489152892,1), (1475454875,78662541758656,1),
  (1484640275,56716215732031,1), (1487191775,99662591704531,0), (1488375000,100041027836642,0), (1495866875,43905093408031,1), (1498418375,86851469380531,0), (1498581000,42354582144767,1),
  (1503684000,76566101987267,1), (1507086000,57337286756642,0), (1507603775,64905143353906,1), (1511338500,1773896374142,1), (1518993000,53091176137892,0), (1533118775,116040446948281,1),
  (1538554500,100162345282892,0), (1549611000,6141324439142,1), (1564920000,108775883966642,1), (1565777975,9984735436531,1), (1579045775,6308816815156,1), (1583631000,66072142886642,0),
  (1587720875,76660803895531,1), (1590272375,119607179868031,0), (1595538000,61826032267892,1), (1602009275,14497744437031,1), (1605744000,4139586576017,1), (1611704975,26362590680281,1),
  (1614249000,19122291187892,1), (1615099500,108897201412892,1), (1626156000,14876180569142,0), (1633647875,93038659139281,1), (1636199375,9875549734906,1), (1645384775,114038709085156,1),
  (1656611375,101227586761156,0), (1657631975,42740445924031,1), (1659162875,18064477356781,1), (1668348275,122227636707031,1), (1675485000,51332073167267,0), (1676335500,14997498015392,1),
  (1691644500,117632057542892,1), (1702538375,117605442004906,0), (1706953500,94157131693517,0), (1726522475,67307228789656,0), (1743525000,45084224685392,0), (1762753775,71820237790156,0),
  (1767339000,36592003447892,0), (1768189500,257428296017,1)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (126109485376875, 263901459754, [
  (13275275,88229836284647,0), (49499100,118803178190629,0), (56480675,26382202186397,0), (57501275,88472471177147,0), (58174200,96674875994629,0), (59705100,122442701578129,1),
  (68047475,57487995404897,0), (72462600,882620435629,1), (81137700,104863803616504,0), (82165775,117709975723397,1), (82668600,4522143823129,0), (113974475,77141421697397,0),
  (121628975,38380497620522,1), (123329975,57791289020522,1), (130984475,19030364943647,1), (141353100,25449403301254,1), (146293475,67618002166772,0), (147987000,53036990578504,0),
  (151559100,29088926688754,1), (174019775,30907342931522,1), (178952675,36754843840772,1), (187280100,41827258545004,0), (190519475,67860637059272,0), (193914000,69414845822254,1),
  (194261675,85342481063897,1), (195955200,19698956349004,1), (197486100,45466781932504,1), (206671500,73964250056629,1), (210243600,50016186166879,1), (215183975,97098141605522,0),
  (216877500,77603773444129,0), (218918700,27887883970879,0), (220449600,53655709554379,0), (229635000,82153177678504,1), (233207100,58205113788754,0), (233554775,79737615047147,1),
  (241882200,36076811592754,0), (242910275,60387482370272,1), (256170600,66394041410629,0), (270806675,76061696425772,0), (278461175,37300772348897,0), (282373475,107167489644272,1),
  (284074475,468795667397,0), (286115675,124649333648897,1), (287136275,60630117262772,1), (289340100,78222492420004,0), (296491775,41279984585897,0), (302097600,82771896654379,1),
  (304146275,2519060509022,0), (308731500,110359483931629,0), (310772700,60643594458379,0), (321489000,114908888166004,1), (331695000,118548411553504,1), (339697175,105541835864522,1),
  (343609475,49299067783022,1), (352964975,29948935106147,1), (355006175,28019987710772,1), (373036775,31999199947772,0), (378990275,99936969847772,0), (381194100,110978202907504,0),
  (396000275,41825913094022,1), (416915100,123716534763754,1), (431551175,18739203072647,1), (435463475,88605920368022,1), (444818975,69255787691147,1), (447880775,3307623909647,0),
  (450084600,9435500396254,1), (452473475,30494863614272,0), (459270000,37932968520379,0), (460127975,117843424914272,0), (462842100,13984904630629,0), (464890775,71306052532772,1),
  (467782475,79082500837397,0), (469476000,41572491907879,0), (473048100,17624428018129,0), (480199775,119893689755897,0), (482233500,46121896142254,0), (492439500,49761419529754,0),
  (504353975,118086059806772,1), (512008475,79325135729897,0), (513709475,98735927129897,1), (515403000,57950347151629,1), (531732600,38551687496254,0), (536672975,108562640276147,1),
  (540407700,16423385300254,1), (554696100,46740615118129,1), (556744775,110612905117772,0), (564902100,50380138505629,1), (586334700,32801240544004,1), (593316275,23506978710272,0),
  (600623100,63118470361879,1), (607257000,90706057639129,1), (610829100,66757993749379,1), (613217975,99281855638022,1), (617980775,52744483256522,1), (620014500,95255461873504,1),
  (620872475,60520931561147,0), (623586600,71307397983754,0), (632261700,49179095787754,0), (633792600,74946921371254,0), (642978000,103444389495379,0), (653184000,107083912882879,0),
  (661186175,117006334535147,1), (665098475,60763566453647,1), (666799475,80174357853647,1), (669513600,87685253227504,0), (672752975,22002642376772,1), (674453975,41413433776772,0),
  (682108475,2652509699897,0), (701152200,73745878653379,0), (726334475,2895144592397,1), (743344475,70893573215522,0), (747079200,90123733897129,1), (748610100,115891559480629,1),
  (761367600,120440963715004,1), (763416275,72943838057147,0), (766307975,80720286361772,1), (768001500,21919065615379,0), (771573600,124080487102504,1), (773962475,41959362284897,1),
  (780759000,26468469849754,0), (784331100,2520405960004,0), (790965000,30107993237254,1), (791312675,88618052112647,0), (793006200,106501589140879,0), (794537100,6159929347504,1),
  (802879475,119723845331147,0), (803722500,34657397471629,1), (810533975,80962921254272,0), (815296775,34425548872772,1), (821930675,59683841182022,1), (825842975,3441073100522,0),
  (827543975,22851864500522,1), (830258100,18898261203754,0), (835198475,110200425800522,0), (842852975,71439501723647,1), (859855500,54674776102879,0), (863427600,30726712213129,0),
  (867857675,79337267474522,1), (872613000,59224180337254,0), (882819000,62863703724754,1), (886391100,38915639835004,0), (887078975,71682136616147,1), (899496275,112493325534647,0),
  (904088975,13571079862397,0), (907150775,73732401457772,1), (907823700,21336741873379,0), (909354600,47104567456879,1), (910042475,81508849762397,0), (911743475,100919641162397,1),
  (914805275,34971477380897,1), (922112100,51653971691254,1), (924160775,15621344704022,0), (927052475,23397793008647,1), (928746000,79241558968504,1), (939469775,64208981927147,1),
  (945075600,59842899313129,0), (947124275,25448057850272,0), (951709500,87430486590379,0), (953750700,37714597117129,1), (963623975,62401351978022,0), (971278475,23640427901147,0),
  (976041275,103212540896522,1), (986587475,72228065124272,1), (995942975,52877932447397,1), (997636500,103808341834129,0), (999677700,54092452360879,1), (1013966100,84409682178754,0),
  (1016014775,54928197289022,0), (1020947675,60775698198272,1), (1022641200,62281379982754,1), (1024172100,88049205566254,0), (1028602175,22014774121397,1), (1032514475,91881491416772,1),
  (1033357500,116546673690379,0), (1036256675,109363335421397,0), (1045604700,70470307604629,1), (1059893100,100787537422504,1), (1061941775,74581623581522,1), (1075549775,103758469404647,1),
  (1100214275,6886488574022,1), (1112801675,100082550783272,0), (1116026100,120804916053754,0), (1125211500,23192898801004,1), (1132022975,92427419924897,0), (1136785775,45890047543397,1),
  (1149032975,34316363171147,1), (1151747100,7433762533129,0), (1161953100,11073285920629,0), (1171138500,39570754044754,0), (1181344500,43210277432254,1), (1181692175,3453204845147,0),
  (1183385700,119603873335879,1), (1189346675,90801766145147,1), (1194102000,47759681666629,0), (1197674100,23811617776879,0), (1220637600,32000545398754,1), (1222686275,17259130228397,1),
  (1228639775,85196900128397,0), (1233232475,112384139833022,0), (1236294275,46435976051522,0), (1245649775,27085843374647,0), (1266564600,48378400642504,0), (1269803975,25278213425522,0),
  (1273546175,42760057430147,0), (1275239700,26250098446504,1), (1282221275,66089402344022,0), (1285112975,73865850648647,0), (1292767475,35104926571772,0), (1297530275,114677039567147,1),
  (1319125500,92343843163504,1), (1335455100,72945183508129,1), (1344130200,50816881312129,1), (1345661100,76584706895629,0), (1346348975,15997428787397,1), (1354846500,105082175019754,1),
  (1383430775,86046122252147,1), (1389384275,27874406775272,1), (1391085275,47285198175272,0), (1391588100,92962562139379,0), (1403672675,14371775007647,1), (1411327175,101720336307647,0),
  (1423737000,3539472508504,0), (1430548475,94065205449272,0), (1432249475,113475996849272,0), (1434290675,111547049453897,1), (1435984200,83572591799629,0), (1437515100,109340417383129,0),
  (1442965775,8766908990897,1), (1456906500,15367923517879,0), (1458274775,57354546214022,0), (1473236100,122078749239379,1), (1479870000,23556851139754,1), (1492627500,28106255374129,1),
  (1496199600,4158191484379,0), (1503181175,14917703515772,0), (1507093475,84784420811147,0), (1510835675,102266264815772,0), (1514747975,46023496734272,1), (1518490175,63505340738897,1),
  (1527838200,116328302287129,1), (1529369100,15986642493754,1), (1538554500,44484110617879,0), (1550801700,124517229909004,1), (1552332600,24175570115629,1), (1564417175,83158767031397,0),
  (1565090100,28724974350004,1), (1568329475,26915998949897,1), (1572071675,44397842954522,0), (1575296100,32364497737504,1), (1584481500,60861965861629,1), (1585339475,94914427573022,0),
  (1591292975,36742712096147,1), (1592993975,56153503496147,0), (1603710275,77553901014647,1), (1607445000,69050893483504,0), (1640614500,80879344492879,0), (1653372000,85428748727254,0),
  (1656944100,61480684837504,1), (1661884475,85633642934897,0), (1665619200,39352382641504,1), (1667150100,65120208225004,1), (1667837975,27461927458022,1), (1671580175,44943771462647,1),
  (1675492475,114810488758022,0), (1680255275,68273116376522,1), (1686541500,97257199736629,0), (1688582700,47541310263379,0), (1689610775,48922983699647,1), (1690113600,73309135846879,0),
  (1704919775,97510620922772,0), (1712574275,58749696845897,0), (1713077100,81498063468754,1), (1725834600,86047467703129,0), (1732468500,113635054980379,0), (1732816175,113184834978272,1),
  (1738429475,76352858296772,0), (1748798100,94236395325004,1), (1752037475,105529704119897,1), (1755432000,121823982602254,1), (1757473200,72108093129004,0), (1759004100,97875918712504,1),
  (1764454775,20231407661522,0), (1766155775,39642199061522,1), (1768189500,263901459754,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (126109485376875, 1369032490762, [
  (7994700,74717560493512,0), (15309000,55961883303262,1), (15649200,102013985899762,1), (20922300,59164663884262,0), (22800875,28801935601316,1), (22963500,83258308709512,1),
  (28576800,86461089290512,0), (41681975,22723931544191,0), (45764375,959581686941,1), (58174200,57490483126012,1), (71279375,54096623144441,0), (82158300,25317096380512,1),
  (87608975,93148709092316,1), (88452000,120624082154512,1), (91691375,71384359235066,0), (94242875,26254269230066,0), (96446700,67863124780387,0), (99508500,104003592018262,0),
  (104101200,95159550186637,1), (114654875,43542005320691,0), (117206375,124521400692566,1), (122472000,59783382860137,0), (130984475,82594091268566,0), (134046275,3216086187191,1),
  (137781000,114376233672637,1), (138121200,34318850892262,1), (140169875,96679046778191,1), (156499475,9621647349191,0), (174012300,100655230501762,0), (176911475,26909383439816,1),
  (179973275,73640863735316,0), (181666800,1842170531137,0), (186096875,40994338949441,1), (203269500,25632521740762,1), (203609700,71684624337262,0), (206508875,58282075040066,0),
  (210924000,52928947147012,0), (211264200,98981049743512,1), (229472375,30439721125691,1), (229975200,109656985013512,1), (232023875,111419116497566,1), (233887500,8708737988887,1),
  (237289500,90901307823262,1), (244944000,118197733229512,1), (249196500,63301588801387,1), (252435875,2597367211316,0), (252938700,65436775855387,1), (260253000,46681098665137,1),
  (271316975,122628848531066,1), (275399375,100864498673816,1), (277950875,55734408668816,0), (283216500,2460889507012,0), (283556700,48512992103512,1), (298525500,57053740319512,1),
  (314692475,112074230707316,0), (317754275,32696225625941,0), (334756800,43332737148637,0), (342411300,70629162554887,1), (344289875,17337436930691,0), (356359500,67123088358262,0),
  (360619475,56389522878566,0), (363170975,11259432873566,0), (364014000,94419513764512,1), (364354200,14362130984137,1), (367253375,115604568393191,1), (369804875,70474478388191,0),
  (371668500,121715939170762,0), (375070500,77799023628262,1), (383065200,25038066254137,1), (394632000,77495730012637,1), (398034000,33578814470137,0), (409097975,81684210421691,1),
  (413180375,59919860564441,1), (413683200,8114282502262,1), (415731875,14789770559441,1), (420997500,115468090688887,0), (436143875,32077506650066,0), (452473475,71129592597941,0),
  (455024975,25999502592941,0), (455535275,117861072893441,0), (461658875,85214548107566,0), (471177000,98241013321387,1), (472537800,30230452953637,1), (478498775,90018718979066,0),
  (486486000,26724378757012,1), (501795000,81317229569512,1), (507585875,29529840278816,1), (521363975,113712016231691,0), (527997875,46817576369441,1), (528500700,39232207465387,1),
  (543809700,93825058277887,0), (547389275,6491657235941,1), (551464200,121121483684137,1), (553512875,99954617826941,1), (558778500,102365806493887,0), (564391800,105568587074887,0),
  (573924875,117242353917566,1), (592805975,111164349860441,0), (596888375,89400000003191,1), (599439875,44269909998191,1), (601643700,103894406316637,1), (613217975,2342600574191,1),
  (616279775,49074080869691,0), (616612500,112435154532637,0), (619851875,61557646088816,1), (636181475,100609732036691,1), (647230500,95511370780762,1), (659144975,72767378122316,1),
  (665778875,5872938260066,0), (681590700,80722774082887,1), (684659975,125904419579816,1), (691293875,59009979717566,1), (709827300,119762728286137,0), (711705875,76297715808191,0),
  (725136300,48246093721762,0), (731097275,35971796674691,0), (732790800,75542519128012,0), (737220875,3325271888816,0), (757632875,20613007979441,1), (760184375,101592403351316,0),
  (762388200,46571912963512,1), (763408800,58618735376137,1), (776513975,14535003922316,0), (777024275,106396574222816,0), (777357000,55112661179512,1), (777697200,101164763776012,0),
  (780759000,11195745637012,1), (781099200,57247848233512,0), (783147875,73750049436941,0), (788413500,38492171043262,0), (799477475,112802135384816,0), (799987775,78554220308441,0),
  (819889475,3980386098566,0), (822951275,50711866394066,0), (827026200,94916915294137,1), (829074875,18065341608191,1), (832299300,52067593278637,0), (842852975,102247517561066,1),
  (847608300,106660444091137,0), (868878275,121136643942191,0), (870571800,62440234933012,1), (876865500,31637735330137,1), (885880800,117033085745512,1), (891331475,1432719727316,0),
  (892174500,86230586142637,0), (897965375,60647765241941,0), (918377375,77935501332566,0), (926194500,25389886848262,0), (926534700,71441989444762,1), (937768775,37609582199066,1),
  (941340875,50093147418191,0), (957670475,89145233366066,1), (960732275,9767228284691,1), (964467000,35762528502637,0), (972461700,109111056505387,0), (977734800,66261734489887,0),
  (979776000,90355379315137,1), (1003597475,33460525537316,1), (1007332200,37291128325387,1), (1008352800,49337950738012,1), (1014646500,18535451135137,1), (1014986700,64587553731637,0),
  (1031316300,5117741579887,1), (1033194875,64833217137566,1), (1052586275,24507298004066,1), (1052919000,28908092789512,1), (1056158375,36990863223191,1), (1056661200,31043279843512,1),
  (1058709875,117970258595066,0), (1060913700,102256620792262,0), (1063975500,12287602653262,0), (1068228000,83500943602012,1), (1081673375,90127904680691,1), (1086939000,94176878872012,0),
  (1102248000,22660244307637,1), (1120966475,101337636714191,0), (1121476775,67089721637816,0), (1143929975,73495282799816,1), (1144773000,104246226910762,0), (1146133800,36235666543012,0),
  (1152767700,51485269536637,1), (1153788300,63532091949262,1), (1160082000,32729592346387,1), (1164341975,90783018890441,0), (1168076700,106078120349137,0), (1169097300,118124942761762,0),
  (1187305475,62940664976066,0), (1190367275,109672145271566,0), (1196490875,77025620485691,1), (1198354500,43102234000762,0), (1209411000,26481743864512,0), (1219454375,49183266571316,1),
  (1235783975,88235352519191,0), (1276260300,121946442318637,1), (1281710975,32550644690441,0), (1282221275,124412214990941,1), (1290208500,118440368122012,0), (1299223800,77726233160512,0),
  (1302122975,49838380781066,1), (1305184775,96569861076566,0), (1305517500,46923733557637,0), (1313512200,120272261560387,1), (1320826500,101516584370137,0), (1325086475,21996026866691,0),
  (1327637975,102975422238566,0), (1328481000,2703524399512,0), (1331720375,81211072381316,1), (1332223200,4838711453512,1), (1339537500,112192519640137,0), (1347532200,59431562266012,1),
  (1354683875,53368718466941,1), (1370155500,95268735888262,0), (1373564975,47290714409816,0), (1380198875,106505759924441,1), (1385464500,23752101323887,0), (1400610875,123793496015066,1),
  (1405366200,69500910304762,1), (1406386800,81547732717387,0), (1420002275,83467576881566,0), (1420675200,124093761117262,1), (1423574375,95951142100691,1), (1426125875,50821052095691,0),
  (1427989500,105338083927012,1), (1435644000,6525023956387,1), (1439903975,8893742671691,0), (1442455475,89873138043566,0), (1450953000,61117874768887,0), (1454695200,63253061822887,1),
  (1462009500,44497384632637,1), (1465418975,62030784129191,0), (1465929275,27782869052816,1), (1469501375,40266434271941,0), (1472052875,121245829643816,1), (1485830975,79318520219816,0),
  (1500282000,54870026287012,0), (1528858800,13852597709887,0), (1534309475,104613207762941,0), (1538391875,82848857905691,1), (1561355375,55006503991316,1), (1563906875,9876413986316,0),
  (1566110700,12178416951637,0), (1580746775,14680584857816,0), (1581079500,20719165167637,0), (1581419700,66771267764137,1), (1584318875,27164150076941,0), (1584821700,22854352221637,0),
  (1588734000,48015590573887,0), (1611697500,3795381415762,1), (1615439700,5930568469762,1), (1623094200,33226993876012,0), (1623611975,38373882110441,0), (1626673775,85105362405941,1),
  (1630408500,14471316685762,0), (1630748700,60523419282262,0), (1632797375,52458837620066,0), (1646057700,115116270094762,1), (1651330800,72266948079262,1), (1653712200,16303210124137,1),
  (1661026500,123657018310762,0), (1672600775,29420654577191,0), (1674294300,28046738921137,0), (1676172875,41904219796316,1), (1678724375,122883615168191,1), (1695053975,35826215739191,1),
  (1697257800,109936015139887,1), (1699136375,14061865881941,0), (1703891700,125185618133512,1), (1711546200,26372558162887,0), (1718017475,7983861824816,0), (1724651375,67198907339441,1),
  (1726855200,80965408975387,1), (1729917000,117105876213262,0), (1738429475,25271597915441,0), (1740980975,106250993287316,1), (1741491275,72003078210941,0), (1741824000,89506157191387,0),
  (1742164200,9448774411012,1), (1745226000,45589241648887,0), (1745566200,91641344245387,0), (1747614875,39356553425066,1), (1752880500,72885667055137,1), (1761392975,123538729377941,0),
  (1763944475,78408639372941,1), (1764454775,44160724296566,1), (1768189500,1369032490762,1)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (2143861251406875, 1, [
  (18548375,1552234961139818,1), (34537775,1737644414243693,0), (40661375,120931730282318,1), (87268775,798222769206818,1), (128432975,1959764526582818,0), (132515375,1596576487744193,1),
  (133195775,464114522234318,0), (148504775,1781985940848068,0), (174359975,1625656279610318,1), (178442375,1262468240771693,0), (202936775,1227201259146818,1), (235595975,465558199844693,1),
  (239678375,102370161006068,0), (264172775,67103179381193,0), (296831975,1449321371485943,0), (300914375,1086133332647318,0), (355346375,531348650946068,0), (362150375,2069896504288568,0),
  (385964375,1023230236766693,0), (388685975,781104877540943,0), (393448775,1429316124599318,0), (484622375,1893561596164193,0), (485302775,761099630654318,0), (508436375,846895328642318,0),
  (509116775,1858294614539318,0), (603011975,2080414726878443,0), (607774775,584764722529943,0), (638392775,1076646308350568,1), (661526375,1162442006338568,0), (692144375,1654323592159193,1),
  (791482775,1392192986046818,1), (822100775,1884074571867443,1), (845914775,837408304345568,1), (847955975,1727744910629693,1), (878573975,75765245043443,0), (882656375,1856438457611693,1),
  (907150775,1821171475986818,0), (913274375,204458792025443,1), (913954775,1215858077922443,1), (943892375,696340377846068,1), (967706375,1793535361731068,1), (999004775,1152954982041818,1),
  (1005128375,1680103549487318,1), (1028942375,633437281965443,1), (1035746375,28123883901068,1), (1092899975,1375075094380943,0), (1096982375,1011887055542318,0), (1097662775,2023286341439318,1),
  (1121476775,976620073917443,0), (1123517975,1866956680201568,1), (1128280775,371306675853068,1), (1151414375,457102373841068,0), (1154135975,214977014615318,0), (1158218375,1995650227183568,1),
  (1212650375,1440865545482318,0), (1220134775,1846951433314943,0), (1245989975,1690621772077193,0), (1274566775,1292166751613693,0), (1281370775,686853353549318,1), (1304504375,772649051537318,1),
  (1335122375,1264530637357943,1), (1365740375,1756412223178568,1), (1464398375,482882331169193,0), (1488892775,447615349544318,0), (1490933975,1337951955828443,0), (1518830375,2071958900874818,1),
  (1580066375,911860821109193,1), (1582787975,669735461883443,0), (1586870375,306547423044818,0), (1610684375,1403742406929818,0), (1641982775,763162027240568,1), (1671920375,243644327164193,0),
  (1674641975,1518967938443,0), (1678724375,1782192180506693,1), (1679404775,649730214996818,0), (1739960375,622094100741068,1), (1764454775,586827119116193,0), (1766495975,1477163725400318,0),
  (1770578375,1113975686561693,1), (1794392375,67309419039818,0), (1795072775,1078708704936818,1), (1797113975,1969045311220943,1), (1863112775,1457158478513693,0), (1978100375,874737682556693,0),
  (2008718375,1366619268377318,1), (2009398775,234157302867443,1), (2016202775,1772705156209943,1), (2077438775,612607076444318,1), (2103293975,456277415206568,1), (2133911975,948159001027193,1),
  (2161808375,1682165946073568,0), (2164529975,1440040586847818,0), (2193106775,1041585566384318,1), (2199230375,1568734133829818,1), (2199910775,436272168319943,1), (2284960775,373369072439318,0),
  (2291084375,900517639884818,1), (2314898375,1997712623769818,0), (2317619975,1755587264544068,0), (2382938375,232301145939818,0), (2383618775,1243700431836818,1), (2407432775,197034164314943,1),
  (2437370375,1821377715645443,1), (2444174375,1216064317581068,1), (2467988375,169398050059193,1), (2474792375,1707945903401693,0), (2498606375,661279635879818,1), (2506090775,1067365523712443,1),
  (2531945975,911035862474693,0), (2536708775,1559247109533068,1), (2560522775,512580842011193,1), (2621078375,484944727755443,0), (2651696375,976826313576068,0), (2652376775,1988225599473068,0),
  (2659180775,1382912201408693,1), (2750354375,1847157672973568,0), (2774848775,1811890691348693,1), (2807507975,1050247632046568,1), (2842888775,46479213518693,0), (2866022375,132274911506693,0),
  (2868743975,2034010803687818,1), (2872826375,1670822764849193,0), (2896640375,624156497327318,0), (2897320775,1635555783224318,1), (2927938775,2127437369044943,1), (2934062375,510724685083568,1),
  (2957876375,1607919668968568,0), (2960597975,1365794309742818,0), (3021833975,205696229977193,1), (3025916375,1986369442545443,1), (3026596775,853907477035568,1), (3050410775,1951102460920568,0),
  (3087152375,826271362779818,1), (3110966375,1923466346664818,1), (3117770375,1318152948600443,0), (3141584375,271486681078568,0), (3174923975,521242907673443,1), (3233438375,1747131438540443,1),
  (3363394775,1976882418248693,0), (3393332375,1457364718172318,1), (3394012775,324902752662443,1), (3419867975,168573091424693,0), (3447764375,902580036471068,0), (3450485975,660454677245318,1),
  (3454568375,297266638406693,0), (3485186375,789148224227318,0), (3511721975,1644217848886568,0), (3515804375,1281029810047943,0), (3536379000,1,1)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (2143861251406875, 5409679725251, [
  (3579575,94966687062193,1), (37939775,84035985155068,0), (49846775,250058910348193,1), (50867375,631808518463068,0), (60215400,615466589938001,1), (65155775,1688580529257568,0),
  (68557775,817217971566943,0), (83526575,2128489721104693,0), (91854000,1481054437187126,1), (104101200,1677807071515376,0), (122812200,2097504776817251,1), (126391775,1011083250674443,0),
  (127412375,1392832858789318,0), (134719200,25827405929126,1), (153430200,445525111231001,0), (164997000,393140237940251,1), (165337200,517708991749751,0), (187287575,206336102719693,0),
  (188648375,715335580206193,0), (190689575,1478834796435943,1), (214326000,1304719529062751,0), (214666200,1429288282872251,1), (226573200,1501472163391001,1), (234575375,743177934120568,1),
  (249884375,37838301623068,0), (256851000,1868784995402126,0), (257191200,1993353749211626,0), (267234575,95997885355318,0), (267574775,223247754726943,1), (294450575,1700542429457818,1),
  (305159400,262796773689251,1), (318427200,833255669446001,1), (335777400,754678359509876,0), (356026775,1150295020246318,0), (367416000,1620266206759001,0), (367756200,1744834960568501,0),
  (371335775,444955387748818,1), (379323000,1692450087277751,1), (379663200,1817018841087251,0), (390046775,1012114448967568,0), (398374200,92855294982251,0), (409941000,40470421691501,1),
  (416922575,345547872291568,1), (450942575,207367301012818,1), (459270000,952049712814001,0), (478158575,1811911845115318,0), (490228200,1568500052444126,0), (550103400,2053988208847376,0),
  (556064375,938074411521193,1), (558445775,1828823497122568,1), (563031000,356017099387751,1), (573414575,996233995253443,1), (580721400,402008543261126,1), (581742000,775714804689626,1),
  (593649000,847898685208376,1), (600630575,456917287949068,0), (611339400,893890129081751,0), (615939575,1895438906858443,0), (634650575,318736716670318,0), (634990775,445986586041943,0),
  (663227375,288419486852443,1), (685503000,179682191263376,1), (685843200,304250945072876,0), (703193400,225673635136751,0), (704214000,599379896565251,1), (704554200,723948650374751,1),
  (734832000,1091261482385876,0), (742153775,1940192912780068,0), (784678775,695536572978193,1), (808315200,127916036948501,1), (811717200,1373603575043501,0), (830265575,596129057520943,0),
  (845574575,2034650676430318,0), (857304000,914926574261501,1), (869211000,987110454780251,0), (899829000,1478992040600876,1), (900169200,1603560794410376,0), (948137400,2016865070294876,1),
  (961405200,443462714644751,1), (984716375,483315964253068,0), (986757575,1246815180482818,0), (987097775,1374065049854443,0), (991683000,810775546655876,1), (992023200,935344300465376,1),
  (1002406775,668725417356943,0), (1039991400,1348648576349876,0), (1047993575,569317901899693,1), (1048333775,696567771271318,1), (1052919000,1794538718297126,1), (1090858775,1595772682876318,1),
  (1109229575,2035681874723443,1), (1131845400,680432082404876,1), (1148515200,352717264849751,0), (1153115375,1300025012408068,1), (1179133200,844598850670376,1), (1185774575,652844963642818,1),
  (1212990575,113528256338443,0), (1214351375,622527733824943,1), (1223699400,12215588459876,1), (1231701575,680687317557193,1), (1247350775,102597554431318,0), (1254317400,504097174280501,0),
  (1274226575,1579892229162193,0), (1292937575,3190038974068,0), (1301605200,668263942546001,1), (1308586775,1568961527255068,0), (1335802775,1029644819950693,0), (1354513775,1596803881169443,1),
  (1377810000,701468527584626,0), (1397038775,352147541367568,1), (1412347775,1790669160276943,1), (1415409575,792056733214693,0), (1415749775,919306602586318,1), (1420675200,1390102747733501,0),
  (1430718575,86717100717193,1), (1450953000,1757415579744626,1), (1454695200,983810620242251,1), (1485313200,1475692206062876,1), (1503861575,1719103998734068,1), (1512529200,721886253788501,1),
  (1535840375,817424211225568,0), (1537881575,1580923427455318,0), (1546209000,191025372487751,0), (1553190575,875583794957818,0), (1553530775,1002833664329443,1), (1560497400,1135190529673001,0),
  (1565097575,1041606720150943,1), (1580406575,336267087653443,0), (1591115400,1627072115493626,0), (1599457775,1030676018243818,0), (1604383200,53669759843501,0), (1607445000,1174788544129001,1),
  (1621733400,2118953701314251,1), (1634661000,420982591854626,1), (1643003375,167769286556818,1), (1658312375,1606290905466193,0), (1665619200,1037432931484751,1), (1696237200,1529314517305376,0),
  (1704239375,1634133259380568,1), (1736898575,986953210615318,0), (1749145775,1280226005180068,0), (1760875200,1614903975634751,1), (1765475375,956635980797443,1), (1774823400,290639127603626,1),
  (1787751000,736529269550876,1), (1810041575,475478857225318,1), (1822111200,454805895869126,0), (1825690775,2041250345506318,1), (1842020375,1717660321123693,1), (1848987000,1720292441192126,0),
  (1852389000,822118727880251,0), (1859370575,1775819904855943,1), (1871617775,2069092699420693,0), (1886586575,1236503197551568,0), (1920606575,1098322626272818,0), (1920946775,1225572495644443,1),
  (1944583200,278470987744751,0), (1949183375,1068005396454943,0), (1964492375,362665763957443,1), (1966873775,1253414849558818,0), (1971459000,1543957533067751,0), (1971799200,1668526286877251,0),
  (1989149400,1589948976941126,0), (2005819200,1262234159386001,1), (2028109775,575917570975693,1), (2094271200,1492191378752876,1), (2097673200,594017665441001,1), (2116221575,1375714967123443,0),
  (2128291200,1085899251261626,1), (2131530575,670375334625943,0), (2150241575,1237534395844693,1), (2155167000,207524545177751,0), (2155507200,332093298987251,0), (2158909200,1577780837082251,0),
  (2177457575,698217688540318,0), (2189187000,1945093669093376,1), (2192766575,2136739307449693,1), (2193106775,120127925414443,1), (2211817775,687286986633193,0), (2247361200,1807738056449126,0),
  (2250423000,784995589327751,1), (2254002575,1459242028866568,1), (2264711400,1729160746513001,0), (2270672375,1262901873855568,0), (2277639000,31189637053376,1), (2288362775,1448311326959443,0),
  (2308257000,523071222874001,1), (2308597200,647639976683501,0), (2311999200,1893327514778501,1), (2325947400,569062666747376,0), (2334289775,1476153680873818,0), (2339215200,1139521562504126,1),
  (2342277000,116779095382751,0), (2361505775,936836973569443,1), (2373235200,733229435012876,1), (2376814775,231497341071943,0), (2395185575,671406532919068,1), (2403853200,1225111020833501,1),
  (2417801400,2044707424209251,1), (2430729000,346736314749626,0), (2439071375,2079610922010568,1), (2464749000,2084305438665251,1), (2465089200,65012941067876,1), (2471730575,1432430873245318,1),
  (2479037400,884609344443626,1), (2498946575,893114165940943,1), (2560182575,215616887357818,1), (2578893575,782775948576568,1), (2587561200,2032539284350376,1), (2594202575,77436316079068,1),
  (2614437000,1154164578266501,0), (2614777200,1278733332076001,0), (2617839000,255990864954626,0), (2621758775,1809230729553193,0), (2622779375,47119086261193,1), (2632127400,1200156022139876,1),
  (2655438575,1543800288902818,1), (2676013200,118635252310376,1), (2701365575,1571642642817193,0), (2706631200,610516838131001,1), (2716674575,866303010319693,0), (2728581575,1032325935512818,1),
  (2737249200,1102398423951626,0), (2760560375,130646148004318,0), (2762601575,894145364234068,1), (2771269200,696106296460376,1), (2798145000,1961592841783376,0), (2798485200,2086161595592876,0),
  (2801887200,1187987882281001,1), (2806487375,158488501918693,0), (2821796375,1597010120828068,1), (2832165000,1555300714292126,0), (2839146575,1655169704560318,0), (2851053575,1821192629753443,1),
  (2877071400,847486205891126,0), (2890339200,1417945101647876,1), (2907689400,1339367791711751,1), (2927938775,565605588044443,1), (2936266200,1083836854675376,0), (2944268375,242015563661818,1),
  (2954977200,1503534559977251,0), (2961958775,427425016765693,1), (2968925400,179269711946126,0), (2985255000,1870847391988376,0), (2988834575,1904719691496568,0), (2990195375,269857917576193,0),
  (2997502200,2067600026316626,0), (3022854575,1766539120217818,0), (3023194775,1893788989589443,0), (3035101775,2059811914782568,1), (3050070575,1227222412913443,0), (3051431375,1736221890399943,0),
  (3058738200,907501946551001,1), (3095997575,1255064766827818,1), (3107727000,1694512483864001,0), (3108067200,1819081237673501,0), (3111646775,676975003701943,0), (3114708575,1822223828046568,0),
  (3119974200,1891265118192251,1), (3122015400,494816389642376,0), (3130357775,1244134064920693,1), (3134943000,940706531589626,1), (3138345000,42532818277751,0), (3157573775,704817357616318,0),
  (3165561000,1432588117410251,0), (3167942400,160708142669876,0), (3172542575,2016089107154068,1), (3218469575,2043931461068443,0), (3229178400,1144471314311126,0), (3230539200,1642746329549126,0),
  (3237180575,467229270880318,1), (3242446200,1714930210067876,0), (3250448375,1142251673559943,0), (3261157200,2134627915369751,0), (3290414400,2128234485952376,1), (3291775200,482648249783501,0),
  (3341281775,816186773273818,1), (3342302375,1197936381388693,1), (3352671000,1341842667615251,0), (3356590775,110847140776318,1), (3359652575,1256095965120943,0), (3382268400,1460017992007376,0),
  (3395196000,1905908133954626,1), (3402177575,11439625319068,1), (3414247200,306313341659126,0), (3441123000,1571799886982126,0), (3444865200,798194927479751,0), (3456432000,745810054189001,1),
  (3463413575,1477803598142818,1), (3464774375,1986803075629318,1), (3478722575,772463965645318,1), (3482124575,2044962659361568,1), (3482464775,28351277326318,1), (3497773775,1466872896235693,1),
  (3524649575,800306319559693,0), (3536379000,5409679725251,1)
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

private lemma rowChunk_0 : checkRows orbitTable [5724, 26934, 45834, 53814, 55074, 62634, 72714, 73974, 81534, 91614, 92874] [
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,50),(35,109,134),(6,207,228),(30,19,25),(49,70,73),(28,60,66),(10,40,42),(12,0,9),(18,10,12),(15,20,23),(48,2,7),(47,75,77),(25,25,29),(21,9,15),(31,44,46),(37,6,10),(51,71,72),(50,0,1),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,34,32),(35,68,4),(6,145,24),(30,188,226),(49,258,274),(27,20,44),(11,39,4),(8,0,26),(13,45,2),(17,4,15),(48,137,158),(47,94,111),(23,32,53),(26,12,34),(33,27,33),(43,23,15),(51,283,293),(50,0,4),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,6,8),(35,10,33),(6,192,127),(30,171,242),(49,155,176),(27,9,51),(11,52,41),(8,52,35),(13,31,43),(17,0,16),(48,159,181),(47,103,128),(23,25,9),(26,40,31),(33,13,24),(40,0,3),(51,288,7),(50,0,8),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,7,74),(35,67,130),(6,152,126),(30,212,36),(49,122,150),(29,38,7),(7,58,50),(9,21,13),(16,82,125),(14,60,103),(48,213,240),(47,68,90),(22,49,44),(20,3,58),(32,89,115),(44,9,3),(51,266,278),(50,0,9),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,75,8),(35,78,144),(6,66,47),(30,170,4),(49,259,11),(28,63,124),(5,40,30),(4,74,60),(16,121,14),(14,68,113),(48,46,73),(47,190,222),(24,14,9),(19,58,48),(32,10,39),(34,42,16),(51,239,258),(50,0,10),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,79,16),(35,129,41),(6,225,231),(30,220,55),(49,277,30),(27,22,81),(5,8,12),(4,29,31),(16,36,93),(14,123,28),(48,175,201),(47,20,48),(24,33,37),(19,16,20),(32,111,137),(42,17,6),(51,123,141),(50,0,11),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,59,50),(35,9,161),(6,200,7),(30,196,46),(49,12,56),(29,32,10),(7,12,24),(9,20,32),(16,32,99),(14,51,106),(48,227,264),(47,74,109),(22,45,53),(20,43,55),(32,60,96),(41,12,5),(51,269,290),(50,0,12),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,46,66),(35,17,177),(6,99,147),(30,159,17),(49,157,192),(28,43,133),(5,71,96),(4,72,90),(16,71,133),(14,57,117),(48,60,97),(47,194,231),(24,6,24),(19,9,38),(32,156,16),(42,0,23),(51,247,271),(50,0,13),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,51,74),(35,74,77),(6,25,101),(30,209,69),(49,170,204),(27,12,91),(5,42,78),(4,24,61),(16,0,57),(14,111,34),(48,184,218),(47,21,60),(24,18,57),(19,84,8),(32,79,118),(39,31,32),(51,132,153),(50,0,14),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,34,32),(35,143,4),(6,232,109),(30,180,58),(49,186,231),(29,25,14),(7,34,1),(9,18,48),(16,142,64),(14,41,110),(48,241,3),(47,79,123),(22,35,9),(20,19,48),(32,18,72),(38,22,1),(51,275,4),(50,0,15),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,21,44),(35,152,16),(6,135,30),(30,147,31),(49,54,100),(28,27,7),(5,109,51),(4,66,14),(16,26,106),(14,49,122),(48,75,120),(47,200,245),(24,106,50),(19,78,23),(32,128,169),(39,4,19),(51,253,281),(50,0,16),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [109674, 111774, 119124, 119964, 121434, 149574, 149784, 156924, 157134, 186114, 187584] [
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,14,50),(35,84,23),(6,171,121),(30,192,93),(49,172,221),(28,49,51),(10,43,26),(12,29,15),(18,26,3),(15,30,6),(48,86,149),(47,97,162),(25,18,67),(21,19,8),(31,10,31),(45,10,7),(51,93,119),(50,0,17),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,73,24),(35,95,49),(6,177,134),(30,133,41),(49,215,280),(28,14,17),(5,27,7),(4,63,49),(16,132,73),(14,39,126),(48,88,154),(47,207,260),(24,92,80),(19,31,10),(32,101,145),(34,31,21),(51,259,292),(50,0,18),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,0,1),(35,147,137),(6,195,185),(30,185,97),(49,248,39),(28,102,118),(10,18,11),(12,57,56),(18,21,53),(15,56,36),(48,91,164),(47,104,172),(25,45,42),(21,38,34),(31,36,63),(37,21,19),(51,95,127),(50,0,19),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,72,39),(35,153,146),(6,56,50),(30,161,78),(49,163,219),(29,47,50),(7,27,25),(9,44,42),(16,70,21),(14,98,47),(48,261,44),(47,87,150),(22,55,54),(20,5,4),(32,69,123),(38,6,5),(51,282,24),(50,0,20),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,56,1),(35,163,164),(6,96,97),(30,120,42),(49,3,72),(27,66,82),(11,5,6),(8,46,47),(13,22,4),(17,33,23),(48,211,272),(47,120,193),(23,1,2),(26,5,6),(33,35,51),(46,4,5),(51,16,50),(50,0,21),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,20,58),(35,172,117),(6,16,117),(30,110,67),(49,6,87),(28,123,38),(5,91,31),(4,58,111),(16,38,15),(14,17,135),(48,114,200),(47,218,4),(24,66,10),(19,45,103),(32,30,110),(39,38,28),(51,272,20),(50,0,22),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,18,8),(35,173,118),(6,149,34),(30,104,61),(49,256,62),(27,6,43),(11,1,26),(8,18,42),(13,46,37),(17,5,42),(48,230,20),(47,133,220),(23,19,44),(26,50,25),(33,44,10),(46,10,6),(51,26,68),(50,0,23),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,28,39),(35,31,11),(6,29,163),(30,158,123),(49,45,119),(28,81,5),(10,58,27),(12,54,31),(18,38,29),(15,47,39),(48,122,209),(47,112,203),(25,31,1),(21,50,23),(31,15,45),(36,21,19),(51,105,146),(50,0,24),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,26,66),(35,32,14),(6,169,77),(30,153,116),(49,19,102),(27,71,17),(5,57,14),(4,12,81),(16,117,94),(14,69,52),(48,234,36),(47,41,118),(24,88,40),(19,5,73),(32,126,23),(34,9,5),(51,151,194),(50,0,25),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,56,1),(35,48,164),(6,182,201),(30,115,121),(49,198,24),(29,54,40),(7,0,2),(9,9,15),(16,59,66),(14,129,133),(48,32,131),(47,99,210),(22,4,10),(20,7,14),(32,46,134),(41,3,17),(51,5,61),(50,0,26),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,43,44),(35,58,182),(6,230,18),(30,77,84),(49,53,144),(27,86,55),(11,38,43),(8,16,24),(13,17,19),(17,44,45),(48,257,76),(47,142,242),(23,6,11),(26,8,14),(33,26,3),(40,1,7),(51,38,82),(50,0,27),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [197034, 204174, 213624, 244284, 253734, 261084, 261714, 271164, 272424, 279984, 281874] [
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,31,74),(35,127,103),(6,13,73),(30,72,92),(49,135,230),(27,28,11),(11,16,27),(8,39,3),(13,9,12),(17,24,26),(48,267,87),(47,145,252),(23,33,45),(26,24,35),(33,47,23),(43,7,5),(51,42,88),(50,0,28),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,40,24),(35,178,187),(6,112,208),(30,126,155),(49,190,15),(28,114,96),(10,6,28),(12,20,44),(18,52,4),(15,7,14),(48,168,265),(47,125,237),(25,47,3),(21,14,36),(31,21,58),(37,27,1),(51,117,168),(50,0,29),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,27,50),(35,53,108),(6,133,28),(30,118,164),(49,276,109),(28,40,33),(10,53,12),(12,50,21),(18,44,54),(15,35,44),(48,178,279),(47,129,244),(25,8,43),(21,32,66),(31,48,20),(36,15,25),(51,118,175),(50,0,30),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,42,58),(35,82,90),(6,100,105),(30,40,122),(49,1,131),(27,53,79),(11,25,28),(8,13,14),(13,25,38),(17,35,3),(48,18,156),(47,158,282),(23,43,46),(26,46,47),(33,52,38),(40,9,11),(51,51,108),(50,0,31),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,30,8),(35,145,8),(6,115,162),(30,35,128),(49,93,213),(27,1,32),(11,8,19),(8,36,49),(13,13,32),(17,13,29),(48,24,169),(47,161,10),(23,13,24),(26,11,19),(33,18,5),(43,0,11),(51,55,113),(50,0,32),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,37,66),(35,7,94),(6,132,211),(30,82,191),(49,126,251),(27,63,8),(5,69,104),(4,57,88),(16,13,78),(14,86,1),(48,34,180),(47,63,213),(24,81,109),(19,28,61),(32,44,166),(42,12,26),(51,176,250),(50,0,33),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,31,74),(35,13,103),(6,88,161),(30,68,172),(49,58,188),(29,33,53),(7,9,26),(9,4,27),(16,28,101),(14,91,6),(48,89,226),(47,119,264),(22,37,56),(20,31,49),(32,100,48),(38,7,19),(51,31,94),(50,0,34),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,17,24),(35,81,20),(6,103,222),(30,59,179),(49,143,284),(29,58,28),(7,49,14),(9,36,3),(16,9,84),(14,12,82),(48,99,238),(47,122,272),(22,5,32),(20,47,15),(32,164,122),(41,6,1),(51,33,98),(50,0,35),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,4,39),(35,91,35),(6,20,128),(30,30,148),(49,2,146),(28,101,34),(5,25,75),(4,98,46),(16,42,122),(14,21,96),(48,214,70),(47,243,91),(24,45,101),(19,21,79),(32,99,54),(42,22,16),(51,10,81),(50,0,36),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,9,44),(35,141,128),(6,173,85),(30,70,207),(49,17,158),(27,58,15),(5,102,59),(4,55,9),(16,120,43),(14,73,5),(48,52,199),(47,70,225),(24,59,15),(19,92,49),(32,7,143),(39,25,22),(51,181,264),(50,0,37),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,70,66),(35,156,148),(6,39,190),(30,21,154),(49,95,233),(28,28,103),(5,93,54),(4,45,1),(16,23,109),(14,89,22),(48,220,84),(47,247,102),(24,95,53),(19,51,12),(32,163,127),(34,8,6),(51,14,87),(50,0,38),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [282084, 291324, 298674, 308334, 310224, 317574, 319674, 337314, 338574, 338784, 346134] [
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,68,16),(35,157,151),(6,178,92),(30,16,150),(49,74,205),(27,35,97),(11,3,44),(8,11,45),(13,42,20),(17,28,9),(48,53,202),(47,170,37),(23,34,12),(26,52,36),(33,34,19),(43,14,13),(51,62,130),(50,0,39),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,55,16),(35,30,72),(6,61,9),(30,15,160),(49,175,51),(28,91,46),(5,53,33),(4,97,78),(16,4,92),(14,9,99),(48,228,94),(47,251,110),(24,29,11),(19,85,65),(32,68,26),(39,39,5),(51,17,91),(50,0,40),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,63,74),(35,86,158),(6,69,55),(30,64,222),(49,206,89),(28,50,10),(10,39,29),(12,13,8),(18,25,5),(15,43,21),(48,232,107),(47,152,27),(25,10,5),(21,6,1),(31,26,13),(36,22,4),(51,142,222),(50,0,41),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,47,50),(35,150,83),(6,229,14),(30,52,225),(49,271,152),(27,96,77),(5,94,107),(4,106,2),(16,44,6),(14,127,87),(48,69,231),(47,78,241),(24,102,112),(19,80,86),(32,57,21),(39,0,26),(51,193,277),(50,0,42),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,31,74),(35,165,103),(6,88,111),(30,3,172),(49,76,222),(28,77,61),(5,88,97),(4,93,108),(16,108,56),(14,0,102),(48,242,117),(47,254,124),(24,17,31),(19,40,50),(32,28,3),(34,24,13),(51,23,100),(50,0,43),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,38,50),(35,24,189),(6,102,154),(30,51,238),(49,107,262),(28,32,20),(10,57,2),(12,12,28),(18,10,48),(15,40,23),(48,247,132),(47,159,40),(25,0,21),(21,45,59),(31,14,7),(37,15,13),(51,147,234),(50,0,44),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,17,24),(35,38,20),(6,103,172),(30,247,179),(49,154,41),(28,0,128),(5,48,76),(4,41,69),(16,83,41),(14,64,31),(48,250,136),(47,255,135),(24,73,103),(19,72,106),(32,109,86),(39,15,11),(51,27,104),(50,0,45),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,66),(35,166,37),(6,2,129),(30,18,229),(49,182,84),(29,8,12),(7,18,51),(9,2,34),(16,3,129),(14,46,24),(48,160,41),(47,144,38),(22,14,46),(20,50,23),(32,142,132),(44,0,4),(51,48,135),(50,0,46),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,69,1),(35,175,55),(6,141,52),(30,232,195),(49,52,214),(28,125,1),(5,77,34),(4,37,100),(16,33,16),(14,54,35),(48,262,165),(47,261,151),(24,55,12),(19,24,91),(32,76,66),(34,43,17),(51,32,112),(50,0,47),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,67,32),(35,176,57),(6,57,194),(30,224,190),(49,26,193),(27,7,16),(11,51,30),(8,10,34),(13,45,39),(17,22,15),(48,92,271),(47,186,73),(23,16,47),(26,38,21),(33,6,2),(43,8,19),(51,75,160),(50,0,48),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,75,8),(35,34,144),(6,66,234),(30,28,4),(49,64,234),(27,72,95),(5,49,18),(4,101,71),(16,110,96),(14,107,97),(48,101,283),(47,88,274),(24,83,43),(19,94,64),(32,162,155),(42,20,7),(51,202,3),(50,0,49),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [346764, 348234, 355374, 356214, 357474, 374274, 376584, 384564, 393384, 395484, 402624] [
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,68,16),(35,39,151),(6,23,193),(30,10,235),(49,265,165),(29,36,46),(7,57,42),(9,30,12),(16,127,116),(14,112,101),(48,167,57),(47,147,43),(22,38,21),(20,2,51),(32,42,31),(38,11,27),(51,53,139),(50,0,50),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,52,58),(35,51,170),(6,71,11),(30,217,198),(49,110,8),(27,50,64),(11,35,20),(8,31,22),(13,36,33),(17,40,36),(48,102,1),(47,191,81),(23,38,26),(26,2,42),(33,25,22),(46,7,2),(51,76,165),(50,0,51),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,62,8),(35,104,63),(6,180,140),(30,27,14),(49,166,77),(28,6,42),(10,24,13),(12,10,63),(18,28,27),(15,33,29),(48,278,185),(47,171,65),(25,56,46),(21,54,48),(31,60,57),(36,17,11),(51,157,254),(50,0,52),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,53,44),(35,110,75),(6,42,10),(30,5,244),(49,83,252),(29,4,17),(7,38,28),(9,0,54),(16,107,102),(14,36,29),(48,177,63),(47,149,50),(22,7,57),(20,25,18),(32,117,114),(41,13,7),(51,57,143),(50,0,53),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,42,58),(35,119,90),(6,186,151),(30,216,211),(49,212,120),(28,108,11),(5,1,99),(4,35,22),(16,143,135),(14,44,40),(48,282,187),(47,267,166),(24,47,34),(19,90,81),(32,41,36),(42,1,24),(51,39,122),(50,0,54),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,37,66),(35,44,94),(6,216,22),(30,13,29),(49,67,245),(28,129,57),(10,48,59),(12,6,19),(18,15,17),(15,26,32),(48,8,208),(47,175,84),(25,50,58),(21,30,39),(31,47,50),(37,11,18),(51,164,268),(50,0,55),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,13,66),(35,62,123),(6,119,175),(30,200,215),(49,91,283),(27,89,29),(11,29,45),(8,7,15),(13,15,21),(17,14,19),(48,123,38),(47,197,98),(23,3,14),(26,48,10),(33,39,42),(46,13,3),(51,83,179),(50,0,56),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,14,50),(35,120,23),(6,91,174),(30,234,12),(49,57,242),(29,23,52),(7,33,52),(9,29,47),(16,32,50),(14,95,106),(48,193,103),(47,155,71),(22,25,47),(20,16,39),(32,152,161),(41,20,10),(51,64,158),(50,0,57),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,7,74),(35,181,130),(6,152,40),(30,246,36),(49,202,133),(27,0,59),(5,72,19),(4,42,92),(16,0,18),(14,10,34),(48,140,59),(47,96,24),(24,104,44),(19,36,89),(32,0,11),(39,7,37),(51,213,34),(50,0,58),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,65,44),(35,5,155),(6,156,54),(30,184,231),(49,254,178),(27,75,38),(11,49,21),(8,4,29),(13,0,8),(17,10,20),(48,141,61),(47,201,114),(23,50,27),(26,29,53),(33,30,37),(43,1,24),(51,89,191),(50,0,59),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,76,74),(35,56,46),(6,37,188),(30,245,45),(49,42,238),(28,41,134),(10,41,15),(12,39,14),(18,40,55),(15,49,4),(48,29,239),(47,184,101),(25,2,48),(21,18,60),(31,64,2),(37,22,20),(51,167,284),(50,0,60),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [412074, 421524, 451974, 459534, 460164, 468774, 487674, 488514, 489774, 497124, 506784] [
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,61,24),(35,124,159),(6,59,4),(30,236,53),(49,125,59),(28,100,75),(10,16,3),(12,3,55),(18,33,49),(15,18,34),(48,39,253),(47,187,108),(25,32,22),(21,37,25),(31,24,30),(36,12,16),(51,169,289),(50,0,61),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,47,50),(35,0,83),(6,74,64),(30,230,56),(49,203,147),(28,25,8),(10,67,60),(12,38,35),(18,26,41),(15,46,6),(48,48,263),(47,192,116),(25,63,59),(21,56,53),(31,51,62),(45,5,9),(51,174,295),(50,0,62),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,67,32),(35,21,57),(6,124,1),(30,151,26),(49,235,189),(28,45,69),(5,50,101),(4,21,73),(16,60,136),(14,136,61),(48,67,17),(47,6,240),(24,97,35),(19,82,17),(32,67,108),(34,25,32),(51,63,171),(50,0,63),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,72,39),(35,79,146),(6,56,189),(30,199,78),(49,244,199),(27,14,34),(5,23,82),(4,86,43),(16,134,61),(14,45,119),(48,195,151),(47,115,72),(24,5,67),(19,39,105),(32,151,20),(42,8,18),(51,232,69),(50,0,64),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,65,44),(35,85,155),(6,5,138),(30,178,63),(49,180,140),(29,59,11),(7,44,15),(9,22,58),(16,7,85),(14,50,125),(48,244,205),(47,180,131),(22,58,33),(20,37,8),(32,27,80),(38,0,10),(51,78,201),(50,0,65),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,60,39),(35,142,65),(6,158,94),(30,197,88),(49,86,46),(28,68,99),(10,9,61),(12,65,48),(18,38,19),(15,5,39),(48,83,42),(47,202,156),(25,13,60),(21,22,2),(31,53,6),(36,5,23),(51,189,30),(50,0,66),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,35,16),(35,89,97),(6,203,212),(30,181,102),(49,247,216),(28,53,110),(10,25,32),(12,62,67),(18,24,6),(15,1,41),(48,98,64),(47,212,174),(25,4,6),(21,58,62),(31,39,66),(37,0,4),(51,195,43),(50,0,67),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,27,50),(35,93,108),(6,65,76),(30,157,80),(49,160,134),(29,19,49),(7,40,43),(9,51,56),(16,88,35),(14,105,59),(48,268,236),(47,189,153),(22,19,22),(20,28,33),(32,75,131),(38,12,15),(51,86,215),(50,0,68),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,13,66),(35,100,123),(6,205,224),(30,124,49),(49,25,270),(28,15,82),(5,5,11),(4,16,27),(16,123,74),(14,114,67),(48,100,68),(47,17,273),(24,78,84),(19,97,109),(32,172,65),(39,30,36),(51,70,197),(50,0,69),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,21,44),(35,152,16),(6,219,30),(30,173,109),(49,63,36),(28,105,54),(10,4,17),(12,33,43),(18,16,56),(15,28,12),(48,106,80),(47,214,181),(25,33,49),(21,13,26),(31,3,27),(36,18,26),(51,198,46),(50,0,70),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,5,24),(35,28,132),(6,137,227),(30,163,111),(49,121,106),(27,40,3),(5,46,84),(4,28,64),(16,22,140),(14,93,58),(48,223,210),(47,130,107),(24,25,70),(19,87,15),(32,160,63),(39,34,14),(51,244,90),(50,0,71),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [516024, 516864, 518124, 518334, 537024, 544584, 545214, 546474, 553824, 554034, 554664] [
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,73,24),(35,95,49),(6,21,134),(30,162,119),(49,227,211),(28,93,65),(10,23,62),(12,32,61),(18,52,42),(15,22,14),(48,115,104),(47,219,199),(25,28,61),(21,52,17),(31,59,19),(37,12,7),(51,203,56),(50,0,72),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,64,58),(35,101,59),(6,107,3),(30,138,99),(49,141,124),(29,41,24),(7,36,3),(9,19,50),(16,17,145),(14,18,139),(48,5,276),(47,196,178),(22,41,13),(20,20,53),(32,116,6),(38,23,17),(51,92,230),(50,0,73),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,51,74),(35,112,77),(6,25,144),(30,107,69),(49,0,263),(28,70,29),(5,113,55),(4,70,18),(16,52,29),(14,25,3),(48,119,109),(47,21,8),(24,1,57),(19,84,34),(32,40,118),(39,6,41),(51,77,208),(50,0,74),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,49,24),(35,114,80),(6,160,63),(30,98,65),(49,250,237),(27,60,36),(11,14,46),(8,25,53),(13,1,44),(17,11,1),(48,233,219),(47,233,223),(23,40,17),(26,16,44),(33,46,12),(46,0,12),(51,116,261),(50,0,75),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,27,50),(35,53,108),(6,65,28),(30,94,80),(49,174,169),(28,56,39),(5,28,13),(4,65,50),(16,10,5),(14,15,8),(48,138,135),(47,29,22),(24,99,85),(19,37,19),(32,4,98),(34,34,4),(51,79,219),(50,0,76),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,33,58),(35,107,6),(6,217,214),(30,137,134),(49,185,184),(27,19,18),(5,0,110),(4,20,19),(16,81,80),(14,66,65),(48,256,255),(47,141,140),(24,8,4),(19,110,108),(32,106,9),(42,15,27),(51,255,107),(50,0,77),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,26,66),(35,113,14),(6,169,165),(30,117,116),(49,117,116),(29,5,3),(7,31,30),(9,46,45),(16,105,104),(14,74,72),(48,26,25),(47,206,204),(22,0,59),(20,11,10),(32,150,71),(38,8,21),(51,99,246),(50,0,78),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,12,1),(35,122,27),(6,81,84),(30,86,87),(49,253,255),(28,109,112),(5,100,103),(4,5,7),(16,137,138),(14,83,85),(48,148,150),(47,33,35),(24,36,38),(19,68,69),(32,85,168),(39,24,3),(51,84,225),(50,0,79),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,20,58),(35,172,117),(6,89,117),(30,136,146),(49,14,20),(28,74,79),(10,0,5),(12,26,37),(18,22,23),(15,15,17),(48,157,162),(47,226,229),(25,15,24),(21,61,4),(31,33,1),(36,13,3),(51,209,73),(50,0,80),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,18,8),(35,173,118),(6,0,34),(30,129,142),(49,268,273),(27,61,69),(5,68,85),(4,76,87),(16,54,62),(14,137,145),(48,258,266),(47,143,148),(24,52,72),(19,27,43),(32,171,97),(34,38,23),(51,263,110),(50,0,81),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,11,16),(35,179,126),(6,191,226),(30,112,125),(49,194,200),(29,30,35),(7,7,16),(9,16,26),(16,75,86),(14,142,2),(48,37,40),(47,209,217),(22,26,34),(20,30,40),(32,55,141),(41,8,2),(51,102,252),(50,0,82),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [575034, 610524, 619974, 620184, 622284, 641184, 649164, 658614, 667224, 668064, 676884] [
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,48,39),(35,131,174),(6,43,146),(30,62,101),(49,210,226),(27,31,56),(11,2,31),(8,21,44),(13,7,14),(17,43,7),(48,280,10),(47,248,262),(23,23,48),(26,51,28),(33,15,50),(46,11,1),(51,134,294),(50,0,83),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,19,74),(35,2,18),(6,204,220),(30,95,186),(49,243,5),(28,26,104),(10,56,63),(12,22,27),(18,25,43),(15,3,21),(48,197,224),(47,236,271),(25,57,62),(21,44,49),(31,67,43),(36,6,9),(51,226,97),(50,0,84),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,5,24),(35,70,132),(6,223,41),(30,91,193),(49,60,99),(28,87,47),(10,31,45),(12,52,2),(18,18,35),(15,31,53),(48,203,237),(47,239,278),(25,23,34),(21,64,12),(31,25,5),(45,2,6),(51,229,103),(50,0,85),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,3,50),(35,71,134),(6,122,184),(30,85,189),(49,38,78),(27,80,47),(5,17,41),(4,8,38),(16,44,113),(14,26,87),(48,28,66),(47,163,208),(24,68,93),(19,32,53),(32,148,104),(39,18,29),(51,279,148),(50,0,86),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,61,24),(35,88,159),(6,125,197),(30,34,132),(49,90,123),(27,54,26),(11,17,32),(8,40,5),(13,18,40),(17,17,32),(48,31,72),(47,258,16),(23,35,49),(26,27,37),(33,21,8),(43,9,20),(51,145,29),(50,0,87),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,36,1),(35,26,1),(6,164,68),(30,20,144),(49,249,28),(27,46,33),(11,34,9),(8,38,20),(13,3,29),(17,12,34),(48,50,95),(47,265,30),(23,30,4),(26,1,33),(33,9,1),(40,5,4),(51,150,40),(50,0,88),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,37,66),(35,87,94),(6,132,67),(30,50,191),(49,218,275),(29,0,55),(7,37,17),(9,8,53),(16,3,87),(14,90,24),(48,110,176),(47,230,280),(22,52,36),(20,24,1),(32,74,29),(44,5,7),(51,126,13),(50,0,89),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,23,16),(35,149,15),(6,148,116),(30,44,201),(49,32,92),(29,26,29),(7,11,4),(9,38,31),(16,127,69),(14,11,101),(48,113,182),(47,232,3),(22,20,15),(20,42,35),(32,140,112),(38,24,4),(51,129,19),(50,0,90),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,18,8),(35,19,118),(6,79,80),(30,60,227),(49,201,266),(28,121,2),(10,46,47),(12,17,18),(18,28,13),(15,48,29),(48,235,13),(47,253,32),(25,35,36),(21,28,29),(31,28,18),(36,0,14),(51,241,128),(50,0,91),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,9,44),(35,25,128),(6,173,179),(30,38,207),(49,115,177),(29,51,1),(7,53,54),(9,6,7),(16,107,53),(14,79,29),(48,125,194),(47,234,11),(22,48,50),(20,56,57),(32,38,5),(41,0,11),(51,133,25),(50,0,92),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,66),(35,92,37),(6,2,44),(30,47,229),(49,267,61),(27,49,65),(5,2,22),(4,0,23),(16,58,20),(14,140,100),(48,77,146),(47,177,249),(24,27,49),(19,1,18),(32,64,32),(39,9,40),(51,0,178),(50,0,93),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [678774, 678984, 705234, 707124, 714474, 715314, 735474, 735684, 743034, 752274, 754374] [
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,62,8),(35,104,63),(6,95,140),(30,0,177),(49,71,136),(28,16,48),(5,106,16),(4,103,11),(16,121,77),(14,7,113),(48,245,30),(47,59,132),(24,61,89),(19,75,96),(32,37,14),(34,36,26),(51,114,8),(50,0,94),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,60,39),(35,105,65),(6,6,58),(30,243,168),(49,47,111),(27,25,48),(11,10,22),(8,37,50),(13,26,10),(17,2,38),(48,78,153),(47,275,56),(23,18,28),(26,13,23),(33,45,41),(43,2,25),(51,161,60),(50,0,95),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,41,74),(35,99,185),(6,62,206),(30,33,1),(49,241,55),(27,84,30),(5,108,65),(4,56,13),(16,0,126),(14,53,34),(48,96,186),(47,188,270),(24,71,23),(19,100,55),(32,103,94),(39,27,2),(51,9,196),(50,0,96),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,23,16),(35,116,15),(6,148,78),(30,228,201),(49,48,129),(28,71,130),(5,95,58),(4,47,4),(16,47,30),(14,62,48),(48,270,65),(47,67,154),(24,105,60),(19,60,22),(32,84,73),(34,10,30),(51,120,28),(50,0,97),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,31,74),(35,165,103),(6,167,111),(30,32,11),(49,85,164),(28,19,94),(10,66,49),(12,46,34),(18,40,36),(15,9,4),(48,274,79),(47,266,61),(25,51,37),(21,55,42),(31,32,29),(37,8,25),(51,256,154),(50,0,98),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,22,32),(35,171,115),(6,31,218),(30,8,240),(49,261,80),(29,9,42),(7,5,55),(9,35,23),(16,142,130),(14,121,110),(48,171,249),(47,246,45),(22,1,51),(20,26,12),(32,53,45),(38,18,9),(51,144,49),(50,0,99),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,61,24),(35,124,159),(6,213,4),(30,210,218),(49,22,118),(28,111,76),(5,90,105),(4,95,110),(16,132,139),(14,118,126),(48,6,108),(47,76,179),(24,22,41),(19,44,59),(32,120,125),(34,27,35),(51,131,44),(50,0,100),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,59,50),(35,125,161),(6,108,142),(30,203,214),(49,279,98),(27,98,67),(11,0,11),(8,33,41),(13,28,30),(17,39,41),(48,118,217),(47,283,93),(23,52,5),(26,49,3),(33,14,17),(43,26,3),(51,172,85),(50,0,101),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,67,32),(35,176,57),(6,124,194),(30,7,26),(49,35,138),(27,62,45),(5,56,87),(4,52,80),(16,51,65),(14,30,43),(48,128,229),(47,198,15),(24,46,79),(19,3,35),(32,35,49),(42,9,21),(51,21,214),(50,0,102),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,54,32),(35,50,168),(6,8,98),(30,6,37),(49,145,239),(28,131,115),(10,33,64),(12,45,4),(18,11,20),(15,0,8),(48,16,129),(47,276,89),(25,38,64),(21,0,31),(31,9,12),(36,7,24),(51,270,170),(50,0,103),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,36,1),(35,66,1),(6,12,106),(30,194,233),(49,191,21),(28,97,86),(5,10,60),(4,91,34),(16,89,111),(14,108,130),(48,19,133),(47,82,195),(24,13,62),(19,0,47),(32,95,107),(42,19,10),(51,137,52),(50,0,104),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [761724, 763824, 771174, 773484, 781464, 782934, 790284, 808974, 818424, 818634, 820734] [
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,42,58),(35,119,90),(6,27,151),(30,249,43),(49,224,65),(28,62,59),(10,8,50),(12,11,47),(18,0,14),(15,24,37),(48,22,143),(47,277,95),(25,66,39),(21,20,57),(31,34,42),(45,3,1),(51,274,177),(50,0,105),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,22,32),(35,133,115),(6,31,168),(30,187,240),(49,281,112),(28,22,21),(5,79,35),(4,40,102),(16,60,95),(14,32,61),(48,27,145),(47,85,205),(24,63,16),(19,33,99),(32,159,2),(34,0,40),(51,138,59),(50,0,106),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,30,8),(35,186,8),(6,46,215),(30,241,48),(49,37,151),(28,116,126),(10,55,34),(12,42,24),(18,47,7),(15,54,10),(48,35,161),(47,279,106),(25,30,11),(21,41,21),(31,65,4),(37,2,5),(51,276,182),(50,0,107),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,6,8),(35,10,33),(6,192,127),(30,171,242),(49,69,176),(27,78,87),(11,37,23),(8,32,23),(13,46,11),(17,31,42),(48,159,269),(47,14,128),(23,42,29),(26,7,45),(33,0,7),(46,8,9),(51,185,101),(50,0,108),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,7,74),(35,67,130),(6,152,126),(30,212,36),(49,29,150),(29,16,27),(7,39,32),(9,1,55),(16,131,24),(14,14,55),(48,213,54),(47,263,90),(22,11,2),(20,27,21),(32,25,59),(41,14,19),(51,163,80),(50,0,109),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,72,39),(35,79,146),(6,210,189),(30,165,250),(49,149,264),(27,21,39),(11,15,12),(8,9,2),(13,41,5),(17,8,25),(48,166,284),(47,18,138),(23,10,7),(26,22,18),(33,20,32),(40,6,10),(51,187,106),(50,0,110),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,79,16),(35,129,41),(6,225,231),(30,220,55),(49,181,30),(27,94,13),(5,80,89),(4,99,104),(16,91,144),(14,77,124),(48,175,4),(47,216,48),(24,74,82),(19,52,57),(32,52,82),(39,35,16),(51,35,238),(50,0,111),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,53,44),(35,73,75),(6,110,202),(30,213,75),(49,104,232),(28,88,9),(10,22,51),(12,41,60),(18,16,37),(15,45,12),(48,62,204),(47,0,139),(25,17,40),(21,51,7),(31,38,55),(36,1,2),(51,285,206),(50,0,112),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,41,74),(35,138,185),(6,130,19),(30,208,79),(49,183,50),(28,13,83),(10,1,35),(12,5,40),(18,8,31),(15,13,42),(48,71,215),(47,7,146),(25,44,12),(21,3,33),(31,0,17),(45,11,4),(51,287,207),(50,0,113),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,40,24),(35,139,187),(6,45,153),(30,202,76),(49,162,23),(27,23,73),(5,74,24),(4,44,96),(16,22,100),(14,131,58),(48,190,45),(47,221,69),(24,110,51),(19,41,95),(32,93,133),(39,10,21),(51,45,257),(50,0,114),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,19,74),(35,154,18),(6,49,170),(30,141,24),(49,208,79),(27,2,52),(11,50,24),(8,6,30),(13,9,34),(17,46,26),(48,191,49),(47,25,169),(23,0,31),(26,32,4),(33,4,11),(43,4,12),(51,200,125),(50,0,115),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [848874, 856434, 866514, 877434, 884574, 885414, 886674, 894024, 894234, 903684, 905574] [
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,59,50),(35,162,161),(6,200,199),(30,127,46),(49,209,94),(28,31,135),(5,62,61),(4,84,83),(16,10,112),(14,56,8),(48,93,254),(47,105,269),(24,65,64),(19,102,101),(32,113,165),(34,12,11),(51,162,96),(50,0,116),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,64,58),(35,22,59),(6,107,139),(30,169,99),(49,220,108),(27,5,93),(5,29,44),(4,39,51),(16,81,34),(14,109,65),(48,216,90),(47,228,92),(24,87,98),(19,56,71),(32,24,92),(42,25,4),(51,54,280),(50,0,117),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,45,16),(35,96,180),(6,87,150),(30,149,90),(49,236,132),(29,20,15),(7,23,46),(9,25,41),(16,75,39),(14,38,2),(48,281,173),(47,281,165),(22,12,27),(20,59,22),(32,147,43),(41,18,4),(51,183,121),(50,0,118),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,18,8),(35,173,118),(6,149,34),(30,104,61),(49,168,62),(27,68,76),(11,42,13),(8,1,28),(13,13,6),(17,37,29),(48,230,116),(47,39,220),(23,36,8),(26,17,39),(33,29,49),(43,27,18),(51,211,156),(50,0,119),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,28,39),(35,31,11),(6,29,163),(30,158,123),(49,223,119),(28,35,55),(10,38,7),(12,36,7),(18,2,51),(15,27,19),(48,122,12),(47,23,203),(25,52,27),(21,5,43),(31,61,23),(37,17,14),(51,11,245),(50,0,120),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,19,74),(35,36,18),(6,118,33),(30,135,105),(49,139,31),(29,13,22),(7,45,19),(9,24,59),(16,28,11),(14,27,6),(48,9,192),(47,5,182),(22,3,40),(20,41,13),(32,119,17),(38,2,26),(51,190,136),(50,0,121),(0,0,0)],
  [(0,0,0),(0,0,1),(1,4,7),(2,18,13),(3,6,8),(35,47,33),(6,36,181),(30,103,73),(49,278,173),(28,3,18),(5,15,81),(4,79,36),(16,68,45),(14,37,19),(48,126,15),(47,113,12),(24,42,2),(19,4,76),(32,51,124),(39,17,13),(51,166,115),(50,0,122),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,13,66),(35,100,123),(6,51,224),(30,152,130),(49,34,207),(28,95,120),(10,10,65),(12,66,49),(18,50,45),(15,55,50),(48,134,23),(47,26,215),(25,19,65),(21,24,10),(31,22,52),(36,8,10),(51,15,251),(50,0,123),(0,0,0)],
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,11,16),(35,102,126),(6,191,123),(30,145,125),(49,10,187),(27,85,4),(5,92,66),(4,33,113),(16,141,128),(14,92,80),(48,243,144),(47,235,127),(24,58,28),(19,77,46),(32,139,47),(34,29,33),(51,65,6),(50,0,124),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,77,44),(35,169,43),(6,209,187),(30,140,131),(49,101,282),(27,27,57),(5,52,45),(4,85,77),(16,120,115),(14,13,5),(48,251,163),(47,238,137),(24,0,100),(19,111,98),(32,34,121),(39,20,33),(51,67,12),(50,0,125),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,57,66),(35,183,69),(6,70,60),(30,89,83),(49,171,81),(28,127,30),(5,47,36),(4,75,67),(16,23,19),(14,23,22),(48,142,43),(47,117,28),(24,26,19),(19,70,63),(32,15,105),(34,1,18),(51,173,124),(50,0,126),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_11 : checkRows orbitTable [912924, 913764, 932664, 933924, 934134, 941484, 952824, 960174, 962274, 969624, 979914] [
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,65,44),(35,42,155),(6,86,93),(30,139,143),(49,197,114),(28,84,132),(10,30,36),(12,64,1),(18,30,32),(15,51,52),(48,152,55),(47,36,227),(25,7,14),(21,63,65),(31,8,41),(37,3,16),(51,22,267),(50,0,127),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,56,1),(35,48,164),(6,182,201),(30,115,121),(49,113,24),(29,37,57),(7,41,47),(9,52,57),(16,118,119),(14,84,88),(48,32,222),(47,13,210),(22,23,28),(20,32,36),(32,158,78),(38,13,3),(51,199,149),(50,0,128),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,33,58),(35,184,6),(6,217,72),(30,106,134),(49,7,196),(29,31,6),(7,56,20),(9,49,11),(16,67,90),(14,71,94),(48,51,246),(47,19,224),(22,16,42),(20,0,29),(32,130,58),(44,6,8),(51,205,159),(50,0,129),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,19,74),(35,2,18),(6,118,220),(30,71,105),(49,148,75),(28,37,113),(5,37,83),(4,15,59),(16,108,124),(14,81,102),(48,172,81),(47,126,46),(24,69,3),(19,54,104),(32,62,154),(34,19,22),(51,180,140),(50,0,130),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,17,24),(35,3,20),(6,32,120),(30,66,96),(49,128,49),(27,41,99),(11,33,53),(8,51,19),(13,18,27),(17,27,32),(48,275,198),(47,53,257),(23,20,41),(26,0,26),(33,53,31),(43,21,22),(51,227,186),(50,0,131),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,25,1),(35,54,111),(6,48,166),(30,113,156),(49,159,88),(27,10,70),(5,6,67),(4,82,30),(16,25,49),(14,134,16),(48,0,207),(47,250,168),(24,90,30),(19,11,74),(32,146,81),(42,5,11),(51,74,37),(50,0,132),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,71,50),(35,135,52),(6,155,90),(30,57,114),(49,44,240),(28,23,122),(5,70,38),(4,10,89),(16,55,97),(14,70,104),(48,183,105),(47,134,58),(24,54,20),(19,7,88),(32,22,136),(42,14,2),(51,188,152),(50,0,133),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,78,32),(35,188,140),(6,176,131),(30,108,175),(49,82,9),(28,117,89),(10,44,37),(12,30,16),(18,46,9),(15,11,25),(48,188,111),(47,42,259),(25,26,16),(21,27,16),(31,11,54),(45,0,8),(51,36,291),(50,0,134),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,56,1),(35,12,164),(6,182,143),(30,54,121),(49,130,66),(28,85,67),(5,32,20),(4,68,53),(16,33,79),(14,138,35),(48,189,112),(47,136,66),(24,107,91),(19,42,26),(32,102,33),(34,37,28),(51,192,155),(50,0,135),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,64,58),(35,64,59),(6,198,196),(30,100,182),(49,161,105),(28,44,24),(10,21,19),(12,59,58),(18,34,57),(15,38,57),(48,196,127),(47,44,268),(25,54,53),(21,47,46),(31,37,16),(37,24,23),(51,41,1),(50,0,136),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,43,44),(35,136,182),(6,75,104),(30,74,166),(49,156,103),(29,45,44),(7,10,22),(9,17,28),(16,107,12),(14,116,29),(48,85,21),(47,31,256),(22,30,43),(20,34,44),(32,138,88),(41,9,16),(51,216,184),(50,0,137),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_12 : checkRows orbitTable [997974, 1038084, 1047324, 1047534, 1055514, 1064124, 1064964, 1066224, 1075674, 1083864, 1085124] [
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,26,66),(35,76,14),(6,15,113),(30,81,205),(49,142,97),(28,90,106),(10,14,52),(12,25,53),(18,15,39),(15,2,32),(48,212,174),(47,51,1),(25,9,41),(21,35,67),(31,56,35),(37,9,26),(51,47,18),(50,0,138),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,29,24),(35,167,106),(6,233,26),(30,248,167),(49,228,195),(27,37,92),(11,40,47),(8,17,27),(13,35,23),(17,30,21),(48,74,47),(47,80,52),(23,15,21),(26,15,20),(33,28,16),(40,2,8),(51,262,242),(50,0,139),(0,0,0)],
  [(0,0,0),(0,0,1),(1,5,7),(2,14,11),(3,17,24),(35,38,20),(6,103,172),(30,247,179),(49,68,41),(28,92,36),(5,9,39),(4,112,32),(16,132,98),(14,20,126),(48,250,225),(47,160,135),(24,108,21),(19,112,29),(32,50,19),(34,2,41),(51,212,204),(50,0,140),(0,0,0)],
  [(0,0,0),(0,0,1),(1,8,7),(2,6,7),(3,14,50),(35,40,23),(6,17,83),(30,239,174),(49,40,13),(27,83,42),(11,18,36),(8,43,8),(13,28,16),(17,6,41),(48,82,58),(47,83,57),(23,37,51),(26,30,41),(33,48,43),(43,10,6),(51,265,249),(50,0,141),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,15,39),(35,98,121),(6,221,82),(30,23,221),(49,4,260),(29,21,2),(7,21,48),(9,10,37),(16,70,40),(14,78,47),(48,147,124),(47,47,34),(22,6,29),(20,54,17),(32,13,170),(38,14,16),(51,235,224),(50,0,142),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,10,32),(35,160,29),(6,136,38),(30,39,2),(49,179,167),(28,107,78),(10,54,20),(12,51,23),(18,11,1),(15,16,8),(48,259,248),(47,64,54),(25,20,55),(21,40,11),(31,49,40),(36,20,27),(51,66,58),(50,0,143),(0,0,0)],
  [(0,0,0),(0,0,1),(1,9,7),(2,2,5),(3,2,66),(35,166,37),(6,2,129),(30,18,229),(49,96,84),(29,48,34),(7,59,35),(9,40,14),(16,46,27),(14,144,120),(48,160,139),(47,49,38),(22,31,8),(20,6,45),(32,91,77),(41,15,21),(51,237,231),(50,0,144),(0,0,0)],
  [(0,0,0),(0,0,1),(1,10,7),(2,20,3),(3,69,1),(35,175,55),(6,141,52),(30,232,195),(49,229,214),(28,80,52),(5,43,112),(4,109,62),(16,89,63),(14,4,130),(48,262,252),(47,164,151),(24,96,48),(19,62,14),(32,12,1),(42,3,13),(51,218,210),(50,0,145),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,54,32),(35,50,168),(6,159,98),(30,223,204),(49,43,33),(28,4,119),(5,3,86),(4,54,25),(16,60,48),(14,75,61),(48,273,260),(47,167,157),(24,32,7),(19,93,66),(32,90,83),(34,20,3),(51,220,217),(50,0,146),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,53,44),(35,110,75),(6,42,10),(30,5,244),(49,257,252),(29,43,39),(7,13,6),(9,39,33),(16,7,2),(14,132,125),(48,177,170),(47,55,50),(22,24,17),(20,46,38),(32,61,56),(38,25,20),(51,243,240),(50,0,147),(0,0,0)],
  [(0,0,0),(0,0,1),(1,2,7),(2,4,17),(3,42,58),(35,119,90),(6,186,151),(30,216,211),(49,127,120),(28,72,64),(5,73,63),(4,107,94),(16,38,31),(14,143,135),(48,282,277),(47,173,166),(24,86,76),(19,13,2),(32,157,153),(39,8,1),(51,223,221),(50,0,148),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_13 : checkRows orbitTable [1102134, 1104024, 1131114, 1132374, 1132584] [
  [(0,0,0),(0,0,1),(1,11,7),(2,16,1),(3,35,16),(35,45,97),(6,114,157),(30,9,22),(49,217,225),(27,74,88),(5,4,26),(4,3,26),(16,91,103),(14,115,124),(48,121,130),(47,2,9),(24,39,56),(19,6,25),(32,144,149),(39,12,23),(51,109,111),(50,0,2),(0,0,0)],
  [(0,0,0),(0,0,1),(1,6,7),(2,10,9),(3,15,39),(35,60,121),(6,221,35),(30,206,221),(49,18,27),(28,58,73),(5,111,21),(4,105,17),(16,1,8),(14,128,141),(48,11,14),(47,176,183),(24,75,94),(19,83,107),(32,129,135),(34,39,7),(51,228,233),(50,0,3),(0,0,0)],
  [(0,0,0),(0,0,1),(1,0,7),(2,12,21),(3,67,32),(35,61,57),(6,124,53),(30,219,26),(49,137,153),(29,56,18),(7,29,8),(9,5,43),(16,37,72),(14,33,63),(48,206,221),(47,62,86),(22,39,18),(20,9,52),(32,70,87),(44,2,1),(51,260,273),(50,0,5),(0,0,0)],
  [(0,0,0),(0,0,1),(1,1,7),(2,8,19),(3,53,44),(35,73,75),(6,42,202),(30,183,244),(49,272,16),(28,98,12),(5,98,64),(4,48,6),(16,76,114),(14,42,76),(48,33,56),(47,185,211),(24,111,77),(19,67,30),(32,167,8),(34,14,15),(51,236,248),(50,0,6),(0,0,0)],
  [(0,0,0),(0,0,1),(1,3,7),(2,0,15),(3,51,74),(35,74,77),(6,183,101),(30,176,237),(49,246,269),(27,90,24),(11,7,48),(8,12,48),(13,9,24),(17,18,26),(48,155,179),(47,100,121),(23,39,22),(26,9,43),(33,36,40),(43,16,17),(51,286,2),(50,0,7),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (forall_append (checkRows_sound orbitTable_ok rowChunk_10) (forall_append (checkRows_sound orbitTable_ok rowChunk_11) (forall_append (checkRows_sound orbitTable_ok rowChunk_12) (checkRows_sound orbitTable_ok rowChunk_13)))))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 :=
  A249609OrbitProof.all_rows
