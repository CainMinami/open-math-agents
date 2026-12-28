import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、141行の商のパリティを確かめる (261周期)。 -/
-- Credit: @para1lel (shared-orbit certificate for the sibling step, PR #390873)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fca6ba2ca185e2bc2c5d1bf159ade2ff9100b0fb/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean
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
  [(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma fallingCol (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    columnSpec.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 = (x * B).descFactorial 23 := by
  let low (n c : ℕ) := (n * x + 0) * B + c; let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123971) 30106) 1237940039285380274896883909) 116896625) 1237940039285380270353077026) 136717357941) 1237940039285377018808020794) 62382416421940) 1237940039284409024438184311) 12363045847086206) 1237940039156373615080792929) 1103230881185949735) 1237940031577979173601763156) 43714229649594412831) 1237939839963402053832986864) 720308216440924653695) 1237938017598003364216382656) 4280722865357147142911) 1237933490600527571830426624) 6756146673770930687999) 1237935890808600939444404224) 1124000727777607680000) 0) := rfl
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
        have f23 := lift 22 _ f22 (by decide)
        rw [f23]; simp only [Nat.succ_sub_one]; ring

private theorem expandCol (w : ℕ) : word w columnSpec = (2 ^ (w + 90)).descFactorial 23 := by
  rw [pow_add]; exact fallingCol (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 49308808782358125 w columnSpec ws with | some (_, 0) => true | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 49308808782358125 w columnSpec ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 49308808782358125) hcs;
              have hpar : wt (word w columnSpec / 49308808782358125) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol] at hpar; exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 209 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 209)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 209 - 90 + 90 = 3240 * r + 209 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (23, 5, [
  (1,10,0), (2,20,0), (3,17,1), (4,11,0), (5,22,0), (6,21,1),
  (7,19,0), (8,15,1), (9,7,0), (10,14,0), (11,5,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (7436429, 118763, [
  (119,340162,0), (360,3351993,1), (479,4866684,1), (720,5615254,0), (839,3573392,0), (1080,4968608,0),
  (1199,7129945,0), (1440,3028670,0), (1559,2926746,0), (1800,4645285,0), (1919,5190007,1), (2160,2058701,1),
  (2279,4543361,1), (2520,1735378,1), (2639,2603423,0), (2880,765409,1), (2999,4220038,0), (3240,5291931,1),
  (3359,1633454,1), (3600,3998639,0), (3719,1310131,1), (3960,118763,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (231905038365, 16021211653, [
  (23879,64584175379,1), (83160,16021211653,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (231905038365, 18771073768, [
  (54119,84749830889,1), (83160,18771073768,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (231905038365, 71018453953, [
  (46559,125081141909,0), (83160,71018453953,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (231905038365, 115016247793, [
  (31439,4087208849,0), (83160,115016247793,0)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (231905038365, 132432041188, [
  (1199,205743763949,0), (83160,132432041188,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (231905038365, 138848386123, [
  (16319,225909419459,0), (83160,138848386123,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (231905038365, 168180248683, [
  (61679,185578108439,1), (83160,168180248683,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (231905038365, 173679972913, [
  (38999,155329625174,0), (83160,173679972913,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (231905038365, 196595490538, [
  (69239,165412452929,1), (83160,196595490538,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (231905038365, 201178594063, [
  (8759,114998314154,1), (83160,201178594063,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (231905038365, 204845076883, [
  (76799,215826591704,0), (83160,204845076883,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (550905634125, 4417402289, [
  (696719,262135147732,1), (4365900,4417402289,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (550905634125, 8127204539, [
  (1207019,390699381607,0), (4365900,8127204539,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (550905634125, 10724066114, [
  (1377119,496776683707,1), (4365900,10724066114,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (550905634125, 11837006789, [
  (469919,522685389607,0), (4365900,11837006789,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (550905634125, 15175828814, [
  (1490519,87145388557,0), (4365900,15175828814,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (550905634125, 17772690389, [
  (2908019,357467848657,0), (4365900,17772690389,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (550905634125, 21111512414, [
  (2057519,58798812607,0), (2619540,351654892889,0), (2681219,452302836982,1), (2805959,420822515032,1), (4365900,21111512414,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (550905634125, 21853472864, [
  (787439,435585684607,0), (873180,132034599689,1), (1910099,152262787057,1), (2908019,451325845582,0), (3492720,462577980164,0), (4365900,21853472864,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (550905634125, 24079354214, [
  (469919,253353746257,1), (3588419,17251331632,1), (4365900,24079354214,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (550905634125, 24821314664, [
  (696719,180519498232,1), (4365900,24821314664,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (550905634125, 25563275114, [
  (2170919,295882827082,0), (3418319,531985241707,0), (4365900,25563275114,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (550905634125, 32982879614, [
  (3191519,289534687207,0), (4365900,32982879614,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (550905634125, 34466800514, [
  (3021419,13838774407,0), (4365900,34466800514,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (550905634125, 37805622539, [
  (3418319,262653598357,0), (4365900,37805622539,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (550905634125, 39660523664, [
  (873180,149841650489,1), (2363699,429931116457,1), (3361619,178088540857,1), (4365900,39660523664,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (550905634125, 51160910639, [
  (3758519,15808886782,1), (4365900,51160910639,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (550905634125, 58209534914, [
  (2170919,495841168357,1), (2794619,338439558607,1), (4365900,58209534914,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (550905634125, 58951495364, [
  (3645119,419585146207,0), (4365900,58951495364,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (550905634125, 60806396489, [
  (2964719,468469279582,1), (4365900,60806396489,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (550905634125, 61919337164, [
  (2057519,446473147732,1), (4365900,61919337164,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (550905634125, 65258159189, [
  (4325519,366797655682,1), (4365900,65258159189,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (550905634125, 71193842789, [
  (27659,512277205282,0), (2619540,401737223264,1), (3645119,150253502857,0), (4365900,71193842789,1)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (550905634125, 71935803239, [
  (129719,15827320582,1), (4365900,71935803239,0)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (550905634125, 73048743914, [
  (469919,277838441107,0), (719399,214877797207,0), (873180,183229870739,0), (1093619,120436831357,1), (4365900,73048743914,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (550905634125, 74161684589, [
  (2057519,177141504382,0), (4365900,74161684589,1)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (550905634125, 74903645039, [
  (1660619,333566122732,1), (4365900,74903645039,1)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (550905634125, 88629913364, [
  (243119,438675650332,1), (866819,281274040582,1), (4365900,88629913364,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (550905634125, 91597755164, [
  (3021419,226039463107,0), (4365900,91597755164,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (550905634125, 94194616739, [
  (696719,123388543582,1), (3815219,438191763082,1), (4365900,94194616739,0)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (550905634125, 95307557414, [
  (1660619,251950473232,1), (4365900,95307557414,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (550905634125, 101243241014, [
  (231779,415907603107,0), (1746360,321605494664,1), (2851319,305726476282,0), (4365900,101243241014,0)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (550905634125, 108291865289, [
  (16319,70607965732,0), (3134819,385411185232,0), (4365900,108291865289,0)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (550905634125, 109033825739, [
  (866819,199658391082,0), (4365900,109033825739,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (550905634125, 112001667539, [
  (401879,254604940432,0), (1746360,332363921189,1), (3645119,537927837982,0), (4365900,112001667539,1)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (550905634125, 124244014964, [
  (2397719,32493780007,0), (4365900,124244014964,1)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (550905634125, 139825184414, [
  (4042019,248079375232,0), (4365900,139825184414,1)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (550905634125, 144276947114, [
  (1036919,433836777832,1), (4365900,144276947114,0)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (550905634125, 151325571389, [
  (73019,492990842032,1), (1746360,371687825039,1), (1819379,52266334732,1), (4365900,151325571389,0)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (550905634125, 154664393414, [
  (1093619,344879867482,0), (2341019,30076647982,1), (4365900,154664393414,0)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (550905634125, 158374195664, [
  (1603919,281824750357,1), (4365900,158374195664,1)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (550905634125, 162083997914, [
  (3361619,239300277982,1), (4365900,162083997914,1)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (550905634125, 165422819939, [
  (1887419,361509459307,1), (3134819,46706239807,1), (3758519,440210264182,0), (4365900,165422819939,1)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (550905634125, 166535760614, [
  (2227619,312139134457,0), (4365900,166535760614,1)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (550905634125, 171358503539, [
  (3078119,367380624607,1), (4365900,171358503539,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (550905634125, 175810266239, [
  (2567819,426532384582,1), (4365900,175810266239,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (550905634125, 189907514789, [
  (873180,300088641614,0), (1263719,531153416482,0), (2760599,153389553082,0), (4365900,189907514789,1)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (550905634125, 194359277489, [
  (254459,45558735757,0), (1501859,281661150382,1), (2619540,524902657964,0), (2624519,549243886957,1), (4365900,194359277489,0)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (550905634125, 201407901764, [
  (1660619,488635856782,1), (1746360,421770155414,0), (2159579,362714568982,1), (4155419,409935051907,0), (4365900,201407901764,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (550905634125, 204746723789, [
  (2681219,268667625607,0), (4365900,204746723789,0)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (550905634125, 208456526039, [
  (1944119,232986701482,0), (3191519,469089116107,0), (4365900,208456526039,0)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (550905634125, 212166328289, [
  (583319,282850130482,1), (4365900,212166328289,0)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (550905634125, 216618090989, [
  (3815219,499403500207,0), (4365900,216618090989,0)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (550905634125, 225150636164, [
  (2681219,187051976107,0), (4365900,225150636164,1)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (550905634125, 241844746289, [
  (3418319,548308371607,0), (4365900,241844746289,1)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (550905634125, 268184342264, [
  (1746360,488546595914,0), (1989479,271363568857,0), (2114219,239883246907,0), (4365900,268184342264,0)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (550905634125, 274491006089, [
  (4042019,39959469007,0), (4365900,274491006089,1)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (550905634125, 275232966539, [
  (526619,121105056607,1), (1150319,514609080982,0), (4365900,275232966539,0)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (550905634125, 288959234864, [
  (2227619,373350871582,0), (4365900,288959234864,1)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (550905634125, 292669037114, [
  (1490519,409527204082,1), (3361619,488228008957,1), (4365900,292669037114,0)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (550905634125, 301572562514, [
  (469919,24829927657,1), (4365900,301572562514,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (550905634125, 304911384539, [
  (1490519,140195560732,1), (2737919,376297975357,1), (4365900,304911384539,0)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (550905634125, 311218048364, [
  (2794619,97673392582,1), (4365900,311218048364,1)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (550905634125, 323460395789, [
  (299819,457948188232,1), (873180,433641522614,0), (4291499,1483519957,1), (4365900,323460395789,1)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (550905634125, 325315296914, [
  (866819,215981520982,1), (2114219,452083935607,0), (4365900,325315296914,0)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (550905634125, 326057257364, [
  (2964719,509277104332,0), (4365900,326057257364,0)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (550905634125, 329025099164, [
  (2000819,498525590482,0), (4365900,329025099164,0)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (550905634125, 338299604789, [
  (4212119,476047875607,1), (4365900,338299604789,0)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (550905634125, 342751367489, [
  (3701819,295675446832,0), (4365900,342751367489,1)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (550905634125, 361300378739, [
  (3758519,538149043582,0), (4365900,361300378739,1)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (550905634125, 365752141439, [
  (753419,5333879932,0), (1377119,398837904307,1), (4365900,365752141439,0)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (550905634125, 373542726164, [
  (1263719,347518205107,1), (1887419,190116595357,1), (4365900,373542726164,1)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (550905634125, 383559192239, [
  (1830719,53743342957,1), (4365900,383559192239,0)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (550905634125, 390236836289, [
  (873180,500417963114,0), (1377119,411080251732,1), (1626599,348119607832,0), (3248219,489781056607,0), (4365900,390236836289,0)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (550905634125, 392091737414, [
  (3815219,128052294982,1), (4365900,392091737414,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (550905634125, 392833697864, [
  (299819,400817233582,0), (4365900,392833697864,1)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (550905634125, 394688598989, [
  (243119,316252176082,0), (4365900,394688598989,1)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (550905634125, 400253302364, [
  (696719,965069332,1), (4365900,400253302364,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (550905634125, 408785847539, [
  (3928619,239519179357,0), (4365900,408785847539,1)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (550905634125, 412495649789, [
  (2567819,361239864982,1), (4365900,412495649789,0)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (550905634125, 425479957664, [
  (4042019,207271550482,0), (4365900,425479957664,1)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (550905634125, 426221918114, [
  (3021419,209716333207,1), (4365900,426221918114,1)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (550905634125, 435125443514, [
  (2624519,26903730157,1), (4365900,435125443514,0)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (550905634125, 442174067789, [
  (1660619,517201334107,1), (4365900,442174067789,1)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (550905634125, 458868177914, [
  (1774019,173572259857,0), (4365900,458868177914,0)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (550905634125, 459610138364, [
  (3248219,432650101957,1), (4365900,459610138364,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (550905634125, 465916802189, [
  (2681219,215617453432,1), (4365900,465916802189,1)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (550905634125, 468513663764, [
  (356519,17156858407,1), (4365900,468513663764,0)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (550905634125, 472594446239, [
  (980219,504518879707,1), (4365900,472594446239,1)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (550905634125, 475562288039, [
  (2511119,175542372232,1), (4365900,475562288039,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (550905634125, 479272090289, [
  (2397719,485460634732,0), (4365900,479272090289,1)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (550905634125, 489288556364, [
  (469919,485958347332,1), (4365900,489288556364,1)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (550905634125, 492256398164, [
  (2624519,239104418857,0), (4365900,492256398164,0)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (550905634125, 508950508289, [
  (2737919,111047114482,1), (3985319,347149529107,0), (4365900,508950508289,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (550905634125, 509692468739, [
  (469919,404342697832,0), (4365900,509692468739,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (550905634125, 515999132564, [
  (1774019,385772948557,0), (4365900,515999132564,1)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (550905634125, 517112073239, [
  (243119,377463913207,0), (4365900,517112073239,1)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (550905634125, 518595994139, [
  (1320419,361822833907,0), (2567819,47019614407,1), (4365900,518595994139,0)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (550905634125, 523789717289, [
  (1660619,190738736107,0), (4365900,523789717289,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (550905634125, 525644618414, [
  (356519,229357547107,0), (4365900,525644618414,1)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (550905634125, 539370886739, [
  (2057519,409746105457,0), (4365900,539370886739,1)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (550905634125, 540483827414, [
  (1774019,398015295982,1), (4365900,540483827414,1)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (550905634125, 542338728539, [
  (469919,53395404982,1), (4365900,542338728539,1)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (550905634125, 543080688989, [
  (2567819,59261961832,0), (4365900,543080688989,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (8263584511875, 209691247, [
  (3588419,209357815511,1), (4438919,6209905349261,0), (9541919,2691699408011,0), (11907000,5618140663747,0), (12943919,7292430254261,0), (15495419,3018323301761,1),
  (16345919,5426008004261,1), (23814000,816769425622,0), (24664500,242844583747,1), (30804419,1445862556136,1), (31468500,5711461776247,0), (34206419,657299155511,0),
  (35721000,6793986681247,0), (37422000,7083282129997,1), (46113419,2388405792386,1), (47628000,196184027497,1), (51216419,307344983636,0), (54432000,2071938388747,1),
  (55282500,3653731245622,1), (57169919,4226831708636,0), (59535000,6891973849372,0), (61236000,7899841864372,1), (63123419,7787032150511,0), (65488500,209691247,1)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (8263584511875, 70165962247, [
  (11753219,6280034437136,0), (11907000,5688096934747,1), (47474219,3569056119011,1), (53427719,7488542844011,0), (59535000,6961930120372,0), (65488500,70165962247,1)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (8263584511875, 125951249497, [
  (6310019,6635484185636,1), (7654500,5020643600122,0), (8861519,7750671480011,1), (13114019,1106208270011,1), (17860500,6037843726372,0), (23814000,7768950363247,0),
  (26722019,466958649386,1), (28917000,732538480747,0), (30974519,4601083933136,0), (31468500,2962913069497,0), (36077519,7550031088136,0), (37422000,7209023688247,1),
  (42881519,6332190570011,1), (46607400,3094495838122,0), (46777500,4847999541997,0), (50536019,4647744489386,0), (56999819,5628549381761,1), (59891519,3467232416261,1),
  (64638000,2496307506997,1), (65488500,125951249497,1)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (8263584511875, 297523842997, [
  (2567819,3840136669136,1), (14815019,4450456744886,1), (15325319,4745351460386,0), (17876819,6579111321011,0), (21278819,1479112522886,0), (25515000,7151959556122,0),
  (26722019,7259422231136,0), (30618000,1193406522997,0), (31468500,6008775927997,1), (31638600,3810130517497,1), (37422000,7380596281747,1), (37592100,6619096003747,1),
  (44582519,6442862496761,1), (51046319,4190090841011,0), (61406100,6717083171872,1), (65488500,297523842997,1)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (8263584511875, 318918572122, [
  (1701000,5638221984622,1), (4422600,3514233464122,0), (10376100,2371049835997,1), (16329600,3742870189747,0), (17536619,4417137651386,1), (23490119,1869471280136,0),
  (25515000,4658350303372,1), (28082819,8116386550886,1), (29443619,3273954023261,1), (30294119,8196642707636,0), (37422000,7401991010872,0), (41674500,6688084500247,0),
  (42201119,7772031645761,1), (44396100,4923382262872,1), (45092819,7766432379011,0), (48154619,912929877011,0), (51896819,440725047761,0), (53581500,5838862376497,0),
  (57850319,408062658386,1), (58004100,2207737889122,1), (59211119,8140650040136,0), (59535000,384243350872,0), (63803819,5405408232761,1), (65488500,318918572122,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (8263584511875, 330808373122, [
  (850500,7301895476872,0), (5289419,2974427815511,0), (5783400,2823415287997,1), (6804000,4002994149997,0), (11242919,6893914540511,1), (12757500,4656241937497,0),
  (14304719,4351847436011,1), (15138900,462391141747,0), (18046919,3879642606761,0), (18711000,3872344592497,0), (19747919,6539294313011,0), (23643900,8016735198622,1),
  (26365500,5892746678122,0), (27045900,691027867372,1), (29767500,3956333593747,1), (32165219,301711153511,0), (35550900,7886085641122,0), (37608419,333440331761,1),
  (38952900,6308958839872,1), (39819719,6521563301636,0), (41010419,5293457461136,1), (41504400,3868611747997,0), (46963919,7416512770511,0), (51726719,7893383655386,0),
  (55979219,3404638144136,1), (56813400,4675839371122,1), (57680219,4627144717886,0), (61932719,5527693453511,0), (63633719,283046931011,1), (65488500,330808373122,1)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (8263584511875, 339967667497, [
  (1360800,3589408804747,1), (2551500,2929628539372,0), (2737919,3959656819886,1), (3061800,3519417970372,1), (8691419,4286280713636,0), (9031619,4602639285011,1),
  (10376100,7422106895122,1), (10392419,119493040511,0), (14968800,4825913545372,1), (17860500,5533287578122,0), (24170519,536638413386,0), (25021019,5818613380886,1),
  (29767500,5402638020622,0), (30974519,5785950991511,1), (32845619,5549848576886,1), (41674500,4553415896872,1), (44412419,1575302395511,0), (50179500,3125602875622,1),
  (52066919,7435868260511,1), (58004100,2228786984497,0), (58020419,1295339058011,0), (62086500,1557808185622,1), (63973919,7011257198636,1), (65488500,339967667497,1)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (8263584511875, 423265401247, [
  (1701000,6461141379997,1), (7654500,5317957751872,0), (8691419,6603409373636,1), (11242919,7000024101761,0), (12093419,425551726136,0), (12757500,7982275513747,0),
  (25701419,3019878653636,0), (28917000,1029852632497,1), (29103419,2231315253011,1), (34870500,1683100419997,1), (35056919,1839366580511,1), (35721000,6498469824997,1),
  (35907419,5324910132386,1), (47628000,4571388851872,0), (47814419,8133875618636,1), (49329000,5219970583747,1), (50365919,2781909816761,1), (60385500,3148241886247,1),
  (61422419,4620335733011,1), (65488500,423265401247,1)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (8263584511875, 624389680372, [
  (5953500,3792641449747,0), (13454219,6881437162136,1), (16856219,5015014912136,0), (17860500,6536282157247,1), (52577219,7693330840886,0), (58530719,834229072136,0),
  (58684500,3060070716622,0), (65488500,624389680372,1)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (8263584511875, 857174010997, [
  (5443200,2717063783122,1), (10902719,8218002873386,0), (11056500,1300449295372,1), (17010000,4109414781622,0), (18387119,7273593214886,1), (27742619,6093081141761,0),
  (28917000,5775196639747,1), (29257200,6767200065622,0), (38118719,5143072216511,1), (39649619,7464901495511,0), (46267200,4270860306247,1), (46623719,6225597121511,0),
  (48154619,4595277286136,1), (52220700,7439112075622,1), (52577219,444354202136,1), (54108119,5281187463011,0), (57510119,3414765213011,1), (58174200,1984493049997,0),
  (64978200,7812396525622,0), (65488500,857174010997,1)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (8263584511875, 1344171964747, [
  (4252500,3504555719122,0), (5953500,4153137450997,0), (16005719,3745674965261,1), (16856219,7231218517136,0), (34020000,5333649524122,0), (35721000,5622944972872,1),
  (46623719,960039757136,1), (63633719,1328658151511,1), (64484219,7329205685261,1), (65488500,1344171964747,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (8263584511875, 1496596448497, [
  (5953500,2868416802247,1), (11753219,1843479622136,0), (15155219,6444210468386,0), (25515000,1883879065372,1), (27062219,989591442761,1), (32319000,3759633426622,0),
  (34716719,1820149344011,1), (56133000,3857620594747,0), (64484219,4531127662136,0), (65488500,1496596448497,1)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (8263584511875, 1598247334372, [
  (3061800,8011274185372,1), (15495419,7829372284886,0), (15665519,5652190730261,1), (21772800,3289225892872,1), (26875800,5953543654747,0), (30124019,5624194396511,0),
  (33355919,545659454261,1), (35721000,3362016360622,0), (38782800,5104321530997,1), (39479519,4443682323386,1), (39633300,2015392707247,0), (42031019,7355301033386,0),
  (47984519,4807634662136,1), (65488500,1598247334372,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (8263584511875, 1737675989122, [
  (9201719,1747047805886,0), (11907000,4481316696622,1), (15155219,3151530549011,1), (29767500,4644628643497,0), (41674500,2717547670372,0), (56829719,2563607540261,1),
  (62783219,2171658867761,0), (65488500,1737675989122,1)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (8263584511875, 2236114419997, [
  (10035900,5451959956747,1), (12943919,5655854448011,0), (13794419,4111390036136,1), (25361219,3011134119761,0), (25701419,5842496673011,1), (28066500,3416626493122,0),
  (29767500,5143067074372,0), (31654919,3294830301761,0), (35721000,6514887428122,0), (39803400,3688190930497,1), (43221719,3991005801011,0), (49515419,1400411718011,1),
  (53581500,3085336543747,1), (57834000,6323579147497,1), (60571919,6472414182386,0), (65488500,2236114419997,1)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (8263584511875, 2633385852247, [
  (4592700,5067200466247,1), (5953500,4005206205997,0), (6650219,3175552094636,1), (7994700,2771501098747,0), (10206000,3650585978497,0), (13948200,2706176319997,0),
  (18557219,2391654749636,0), (22453200,5230512413122,1), (29767500,4821765940372,0), (30294119,1988507543636,0), (34360200,3303431439997,1), (34546619,6122632827386,0),
  (36417719,5886530412761,1), (40500119,5730684154886,0), (41520719,571893055886,0), (54108119,6169293383636,0), (58360619,6710555836136,1), (60061619,6855203560511,0),
  (61576200,5057868354997,1), (65488500,2633385852247,1)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (8263584511875, 3706613209372, [
  (850500,6006978632497,1), (6804000,5941653853747,0), (10392419,3180079896761,0), (13794419,2032230213011,0), (25701419,6996913398011,0), (30618000,7476786154372,1),
  (36571500,4177884827497,0), (41674500,7920061438747,1), (43561919,6898926229886,1), (61422419,1052358531761,0), (63973919,1808259543011,1), (65488500,3706613209372,1)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (14874452121375, 37519142383, [
  (13011959,5813184814529,0), (26109659,9118618619279,0), (36587819,8788075238804,1), (39293100,4995669849508,0), (49397040,3295732464208,1), (51268140,8489985585958,0),
  (65488500,3342952947133,0), (93180780,5845638542158,1), (102076319,10440792141179,0), (107315399,2838294390254,0), (115174019,13746225945929,0), (117879300,37519142383,1)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (14874452121375, 207674637508, [
  (5613300,915981881383,0), (11226600,1624289125258,0), (11753219,3729759870929,1), (28066500,3749210856883,1), (51046319,13646061285179,0), (90339419,8687910578054,0),
  (117879300,207674637508,1)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (14874452121375, 226961000758, [
  (16091460,274181483683,0), (16839900,2351882732383,1), (35397119,11492521079054,0), (49771260,4524024946933,1), (51114359,3559479947654,1), (64212059,6864913752404,0),
  (72070679,2898393186704,0), (77309759,10170347557154,1), (77463540,7026710541958,1), (91683900,1879677903133,1), (100885619,13145237981429,0), (107401140,888047761708,0),
  (109272240,6082300883458,0), (117879300,226961000758,0)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (14874452121375, 300124752958, [
  (32557140,1433416343158,0), (60249420,3936101938183,1), (78024179,12844743999179,0), (93741419,4911702867779,1), (102162060,1291754894383,0), (109458659,11853113857754,1),
  (114697739,4250616106829,1), (117879300,300124752958,1)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (14874452121375, 305350735258, [
  (10478160,14518716095683,1), (25871519,73749753554,1), (38170440,2146949569333,0), (67784159,13626028353029,1), (75642779,9659507787329,1), (80881859,2057010036404,0),
  (86819040,3327461642458,0), (95426100,12346573881133,0), (104457719,5031900460679,1), (117879300,305350735258,0)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (14874452121375, 384051540133, [
  (5613300,1092358784008,1), (22453200,3217280515633,1), (29613719,2828277924179,0), (68906819,12744579338429,0), (95426100,12425274686008,1), (108199919,7786428631304,1),
  (117879300,384051540133,0)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (14874452121375, 389650806883, [
  (11226600,1806265294633,0), (32675519,5081982791054,0), (84199500,11014259465008,0), (95426100,12430873952758,0), (111261719,10040133498179,0), (117879300,389650806883,0)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (14874452121375, 598752312958, [
  (2993760,8909557307758,0), (8181119,7766395699154,1), (18659279,7435852318679,1), (21278819,11071829503904,0), (22453200,3431981288458,1), (60571919,6113678796779,1),
  (65488500,3904186117708,1), (99168300,8154029580958,0), (99865019,1155528089654,0), (112266000,14764897190458,0), (117879300,598752312958,1)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (14874452121375, 856567439758, [
  (8232840,8836829054083,1), (12943919,5432559103679,1), (19459440,10253443541833,1), (20802539,1466038537979,1), (24698520,9922900161358,0), (52237019,474408396554,1),
  (54856559,4110385581779,0), (72972900,10064561610133,1), (94149659,14026686996029,0), (106652700,14314405073383,1), (117879300,856567439758,0)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (14874452121375, 1129438372708, [
  (2993760,9440243367508,1), (22453200,3962667348208,1), (33798179,4531077156929,0), (36417719,8167054342154,1), (41656799,564556591229,1), (50519700,7504203567583,0),
  (75966660,3773785416508,0), (100665180,12840118138108,1), (109646460,8023628879758,1), (112384379,9489227864054,0), (115003919,13125205049279,1), (117879300,1129438372708,0)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (14874452121375, 1226430115633, [
  (16839900,3351351847258,0), (21346859,103799151779,0), (22078980,3020808466783,0), (23966399,3739776337004,1), (32557140,2359721705833,1), (39293100,6184580822758,0),
  (55758780,7270651930033,0), (58020419,6384123380804,1), (72598680,9395573661658,1), (73737659,13325534370779,0), (97313519,1425972673679,1), (109272240,7081769998333,1),
  (117879300,1226430115633,1)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (14874452121375, 1882477536508, [
  (254459,7165407734654,1), (4490640,14348685028708,0), (6361740,4668486029083,0), (9355500,12979291023883,1), (10732619,6834864354179,1), (11975040,5376793272958,1),
  (13352159,10470841539404,1), (36673560,14443125994558,1), (52645259,5512690832279,1), (55264799,9148668017504,1), (59875200,4479604097383,1), (60503879,1546170266579,1),
  (63123419,5182147451804,0), (70353360,3818517336433,1), (76340880,5565675204658,1), (86819040,4904588443708,0), (93180780,7690596936283,1), (105036059,3859973929904,1),
  (117879300,1882477536508,0)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (14874452121375, 2134320112108, [
  (50893920,9547935931333,0), (54142139,2758162661654,1), (98674319,5071966324979,0), (117879300,2134320112108,0)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (14874452121375, 2323575328258, [
  (19459440,11720451430333,1), (31893059,14477427969404,0), (107859719,925149369929,1), (117879300,2323575328258,1)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (14874452121375, 2377390503133, [
  (5613300,3085697747008,0), (11226600,3794004990883,0), (19407719,6884946684554,0), (33679800,6627233966383,1), (58700819,1926795977429,1), (97993919,11843097391679,1),
  (117879300,2377390503133,1)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (14874452121375, 2540453593708, [
  (2993760,10851258588508,1), (11226600,3957068081458,1), (22129319,5913349475279,1), (44906400,8206911544708,1), (58802879,12193673704304,1), (61422419,955198768154,0),
  (117879300,2540453593708,0)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (14874452121375, 2786634688483, [
  (15291299,6334041050429,1), (17910839,9970018235654,1), (28440720,7367021532208,0), (33679800,7036478151733,0), (44906400,8453092639483,1), (57203939,5011867528529,1),
  (62443019,12283821898979,1), (67733820,12325172239333,0), (93180780,8594754088258,1), (93877499,11292191757554,1), (101736119,7325671191854,1), (115633980,11427983063758,0),
  (117879300,2786634688483,1)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (14874452121375, 2960211957733, [
  (3367980,12309867576883,1), (20207880,14434789308508,0), (31620899,11742932730929,0), (78772619,2818261458104,1), (98794080,9476638601383,1), (110207099,1826631316679,1),
  (117879300,2960211957733,1)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (14874452121375, 3126821250583, [
  (2227619,13025040388529,1), (52390800,14695839567208,0), (80813819,3108738974279,0), (97297200,5487845396833,0), (107009219,9719606583779,0), (117879300,3126821250583,0)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (14874452121375, 3259275016258, [
  (5613300,3967582260133,0), (69417119,7335687657929,0), (108710219,2377536950804,1), (117879300,3259275016258,1)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (14874452121375, 3339966671533, [
  (13998539,10891533114554,0), (19085220,11697992149258,0), (24698520,12406299393133,1), (27096239,14196966919304,0), (34054020,8628660759133,0), (58530719,13205336777879,1),
  (61372080,10092495729808,1), (63769799,5602839026954,0), (66389339,9238816212179,1), (72972900,12547960841908,1), (97823819,8247186070754,1), (117879300,3339966671533,1)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (14874452121375, 4088588636008, [
  (4234799,14557559698004,1), (49397040,7346801957833,0), (54006059,9268865610404,0), (62494740,13957669567333,1), (65488500,7394022440758,1), (66236940,9471723689458,0),
  (77581919,12243756034679,0), (80201459,1005281098529,1), (90679619,674737718054,0), (93299159,4310714903279,1), (98794080,10605015279658,0), (106396859,7616148708029,0),
  (109272240,9943928518708,1), (114885540,10652235762583,1), (117879300,4088588636008,0)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (14874452121375, 4547604081358, [
  (3758519,9579376058729,0), (117879300,4547604081358,1)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (14874452121375, 4558304902258, [
  (72478919,9589392524804,1), (117879300,4558304902258,0)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (14874452121375, 4846667139883, [
  (22453200,7679896115383,1), (33679800,9096510603133,0), (33696119,9138651551429,0), (112282319,14096802258554,1), (117879300,4846667139883,1)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (14874452121375, 5197305666583, [
  (18489179,13095155651054,1), (21108719,1856680714904,1), (22453200,8030534642083,0), (26347799,9128635085354,1), (65640899,4170484378229,1), (66985380,12658141968733,1),
  (72598680,13366449212608,1), (75966660,7841652710383,1), (99694919,6814831422029,0), (117879300,5197305666583,1)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (14874452121375, 5546575483633, [
  (23490119,13195320311804,1), (39293100,10504726190758,1), (62783219,8237169604679,0), (117879300,5546575483633,1)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (14874452121375, 6664126912858, [
  (5613300,7372434156733,1), (21619019,8677894111979,1), (50519700,13038892107733,1), (53053499,7686263970554,0), (87567480,11763939068758,1), (100205219,13636044819104,1),
  (117879300,6664126912858,1)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (14874452121375, 7388734244383, [
  (87787919,10941615444929,0), (117879300,7388734244383,0)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (14874452121375, 7439625357733, [
  (13454219,10931598978854,0), (28066500,10981161577108,0), (52747319,5973448271729,1), (84181799,4981818130304,1), (98794080,13956052001383,0), (117879300,7439625357733,0)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (14874452121375, 8446497947533, [
  (21704760,9202025674333,0), (21789119,1035330496754,1), (32267279,704787116279,0), (103284720,12554679962008,1), (108233939,2026960638179,1), (117879300,8446497947533,1)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (14874452121375, 9155302904008, [
  (5613300,9863610147883,1), (32165219,10490874471554,1), (110751419,574573057304,1), (117879300,9155302904008,0)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (14874452121375, 10272356620633, [
  (14304719,11392356418304,1), (117879300,10272356620633,1)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (24350029028325, 43019366452, [
  (249480,17435897243827,1), (498960,10478746092877,1), (1247400,13957321668352,1), (1496880,7000170517402,0), (1603919,5903392765301,0), (1746360,43019366452,0)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (24350029028325, 565493168302, [
  (152399,8983238334101,1), (498960,11001219894727,1), (748440,4044068743777,0), (997920,21436946621152,1), (1247400,14479795470202,0), (1496880,7522644319252,1),
  (1746360,565493168302,1)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (24350029028325, 661738342327, [
  (249480,18054616219702,0), (498960,11097465068752,1), (748440,4140313917802,1), (997920,21533191795177,0), (1247400,14576040644227,0), (1263719,12448064599001,1),
  (1746360,661738342327,0)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (24350029028325, 1582942150852, [
  (175079,5229676547126,1), (249480,18975820028227,0), (498960,12018668877277,1), (748440,5061517726327,1), (1496880,8540093301802,1), (1746360,1582942150852,1)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (24350029028325, 2366652853627, [
  (249480,19759530731002,1), (498960,12802379580052,0), (748440,5845228429102,0), (997920,23238106306477,1), (1247400,16280955155527,1), (1490519,11966838728876,1),
  (1496880,9323804004577,0), (1746360,2366652853627,1)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (24350029028325, 2407900785352, [
  (249480,19800778662727,0), (498960,12843627511777,1), (748440,5886476360827,0), (997920,23279354238202,1), (1247400,16322203087252,0), (1467839,23131278915776,1),
  (1746360,2407900785352,1)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (24350029028325, 3054118382377, [
  (249480,20446996259752,0), (498960,13489845108802,0), (748440,6532693957852,1), (997920,23925571835227,0), (1247400,16968420684277,0), (1496880,10011269533327,1),
  (1694639,17356568474276,0), (1746360,3054118382377,0)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (24350029028325, 3109115624677, [
  (249480,20501993502052,1), (498960,13544842351102,1), (748440,6587691200152,0), (997920,23980569077527,0), (1082279,12833045295101,1), (1496880,10066266775627,1),
  (1746360,3109115624677,0)
])

set_option maxRecDepth 4096 in
private def orb174 : Orbit := (24350029028325, 3177862177552, [
  (249480,20570740054927,0), (498960,13613588903977,1), (748440,6656437753027,1), (997920,24049315630402,1), (1496880,10135013328502,1), (1626599,9560709378251,1),
  (1746360,3177862177552,1)
])

set_option maxRecDepth 4096 in
private def orb175 : Orbit := (24350029028325, 4401550818727, [
  (249480,21794428696102,0), (498960,14837277545152,1), (748440,7880126394202,1), (1247400,18315853120627,1), (1535879,3401018240651,1), (1746360,4401550818727,1)
])

set_option maxRecDepth 4096 in
private def orb176 : Orbit := (24350029028325, 7082666380852, [
  (61679,17645303996351,1), (498960,17518393107277,0), (748440,10561241956327,0), (1496880,14039817531802,1), (1746360,7082666380852,0)
])

set_option maxRecDepth 4096 in
private def orb177 : Orbit := (193367877577875, 2512820579957, [
  (866819,51748336036741,1), (3112139,127253888233816,0), (8725439,25965952359691,0), (9729720,141246599413607,1), (14338739,118045894063441,0), (25565339,108837899893066,0),
  (30311820,107483954122232,0), (33679800,140632733135582,1), (34546619,24124353525616,0), (37047780,173781512148932,1), (39667320,92137297171607,1), (40159919,116204295229366,0),
  (41282579,57273132538966,0), (44906400,122216744794832,0), (60249420,58374651880232,1), (60367799,22282754691541,0), (68226419,189868248592366,0), (71101800,79246105333082,0),
  (72972900,76176773942957,1), (77089320,30750669369107,0), (87941700,51622122821957,1), (90187020,9265349638232,0), (90679619,171452260251616,0), (92924939,53589934870816,1),
  (98538239,145669876574566,1), (100290960,108711686678282,0), (104781600,23998140310832,1), (107026920,175009244704982,0), (107519519,60956330207116,1), (108898020,171939913314857,1),
  (109764839,136461882404191,0), (110769120,168870581924732,1), (112266000,11720814750332,0), (115378139,35173946530066,0), (117879300,2512820579957,0)
])

set_option maxRecDepth 4096 in
private def orb178 : Orbit := (193367877577875, 3362042703707, [
  (4116420,151303815707732,0), (5987520,148234484317607,0), (6514139,65272804944691,0), (7636799,6341642254291,1), (9729720,142095821537357,1), (23354039,148144752478066,0),
  (24476699,89213589787666,0), (28967339,46856816603941,0), (32335319,63431206110616,0), (33679800,141481955259332,1), (39071279,96579985123966,1), (40193939,37648822433566,0),
  (46029060,5203641537782,1), (51420539,28440828263191,1), (55911179,179451932657341,0), (56507220,65362536784232,0), (60249420,59223874003982,1), (66985380,125521432030682,1),
  (68260439,111312775796566,0), (73873739,10024839922441,1), (86444820,16253234542232,1), (90187020,10114571761982,0), (96174540,154987013375882,1), (96548760,115699571582282,0),
  (98572259,67114403778766,1), (99694919,8183241088366,1), (101940239,83688793285441,1), (107026920,175858466828732,1), (117505080,42649484497307,1), (117879300,3362042703707,0)
])

set_option maxRecDepth 4096 in
private def orb179 : Orbit := (193367877577875, 4958580296357, [
  (3928619,40524045909691,0), (23013839,5533668062266,0), (26195400,155355818412482,0), (29937600,149217155632232,1), (46589699,121554394608991,0), (54448319,95772010931941,0),
  (64552259,145495179451966,0), (66797579,27632854071166,1), (70727580,120979306843082,1), (82514819,169435964294941,0), (86444820,17849772134882,0), (93741419,160227970124566,1),
  (97297200,38721225587732,1), (99354719,58940034250441,1), (103658940,144306225408032,1), (107775360,98880120834182,1), (110394900,17235905856857,1), (117879300,4958580296357,0)
])

set_option maxRecDepth 4096 in
private def orb180 : Orbit := (193367877577875, 6732241360532, [
  (11515079,122012974555816,1), (14220360,60752473826732,0), (14883059,138587364062491,0), (16839900,172476136427282,1), (17588340,93901252840082,1), (27318060,39267154095857,0),
  (40041540,57069276158582,0), (50808179,186468933748441,1), (66525419,134904166394341,0), (67359600,89604188893907,1), (71476020,44178084320057,0), (73261379,168052945407691,1),
  (83365319,24408236349841,1), (85610639,99913788546916,1), (92806560,125208433019357,1), (99082559,166211346573616,1), (100205219,107280183883216,0), (107775360,100653781898357,0),
  (117879300,6732241360532,1)
])

set_option maxRecDepth 4096 in
private def orb181 : Orbit := (193367877577875, 7244200983707, [
  (9355500,185265421610957,1), (11481059,70935903335641,1), (12603719,12004740645241,1), (13471920,139839317037107,0), (14849039,87510292842316,0), (18217019,104084682348991,1),
  (19085220,130631322866732,0), (28320959,153807850869016,1), (30311820,112215334525982,1), (38170440,60650567171882,0), (38424899,10163141811166,0), (44906400,126948125198582,0),
  (68736719,159332647371241,1), (70982039,41470321990441,0), (72972900,80908154346707,0), (76340880,114056933360057,0), (82208639,32262327820066,0), (85576619,48836717326741,1),
  (86699279,183273432214216,0), (88944599,65411106833416,1), (95426100,44076177665207,0), (99048539,115134275353441,0), (102416519,131708664860116,1), (105530040,143522514705257,0),
  (105904260,104235072911657,1), (110020680,58808968337807,0), (116382420,164393968158107,0), (117879300,7244200983707,1)
])

set_option maxRecDepth 4096 in
private def orb182 : Orbit := (193367877577875, 13067438403707, [
  (7704839,122267741192941,1), (13318139,20979805318816,0), (15563459,96485357515891,1), (17214120,139523891676857,1), (23422079,70702973838841,1), (24698520,127246566116357,0),
  (27318060,45602351139032,0), (33526019,120426142358866,1), (35771339,2563816978066,0), (37796220,105761246385482,0), (39139319,19138206484741,1), (60623640,29641827910382,1),
  (65488500,99008717327207,0), (67733820,56651944143482,1), (69604920,53582612753357,0), (72819119,184882101551491,0), (82328400,71384734816082,0), (84573720,29027961632357,0),
  (86291039,57811782000316,1), (89659019,74386171506991,1), (89812800,59107409255582,0), (95426100,49899415085207,1), (97517639,48603787829941,1), (103284720,191702525308982,0),
  (111143340,140137757954882,1), (114357539,131475735363316,1), (116602859,13613409982516,1), (117725519,148050124869991,1), (117879300,13067438403707,1)
])

set_option maxRecDepth 4096 in
private def orb183 : Orbit := (193367877577875, 17228626810082, [
  (4116420,165170399814107,0), (5987520,162101068423982,0), (10902719,60810749271616,1), (13148039,136316301468691,0), (18711000,179903190486707,1), (18761339,35028365594566,0),
  (19085220,140615748693107,0), (24324300,170695196316332,1), (27742619,143682696804991,0), (35601239,117900313127941,0), (37796220,109922434791857,1), (39667320,106853103401732,0),
  (44582519,33186766760491,1), (45654840,58357667437757,1), (50519700,127724556854582,0), (63667739,191564266490941,0), (67035719,14770778419741,1), (73347120,51605138379482,0),
  (74894339,182356272320566,1), (86120939,173148278150191,1), (90187020,23981155868357,0), (101039400,44852609321207,0), (102960839,62652348105691,0), (110819459,36869964428641,1),
  (117555419,70018743441991,1), (117879300,17228626810082,1)
])

set_option maxRecDepth 4096 in
private def orb184 : Orbit := (193367877577875, 19618580501207, [
  (374220,173699016285482,1), (4116420,167560353505232,1), (4438919,115840342890616,0), (11174879,148989121903966,1), (14968800,188431806958082,0), (17910839,182137900917316,0),
  (20956320,139936370994107,0), (27318060,52153493236532,0), (28014779,38493191859466,0), (29137439,172929906746941,0), (39293100,148530498886457,0), (45977339,62433976702441,1),
  (50519700,130114510545707,0), (54636120,84688405971857,1), (60571919,69800372038741,0), (62817239,145305924235816,0), (71476020,57064423460732,1), (72972900,93282533864207,1),
  (75218220,50925760680482,1), (77411819,152672319572116,0), (77837760,162649423281032,1), (79657139,34809994191316,0), (84573720,35579103729857,1), (85270439,126889935895066,0),
  (89812800,65658551353082,0), (90883739,25602000020941,1), (94677660,135025440769907,0), (111091619,125048337060991,0), (112214279,66117174370591,0), (117879300,19618580501207,0)
])

set_option maxRecDepth 4096 in
private def orb185 : Orbit := (193367877577875, 21401946961082, [
  (1479179,173883461874466,0), (16091460,72352848037157,1), (25055039,96536310843316,1), (32931360,44728865526032,1), (39667320,111026423552732,0), (43409520,104887760772482,1),
  (50876219,94694712009241,0), (67359600,104273894494457,0), (67716119,177566659542616,1), (69961439,59704334161816,0), (78586200,85857906153707,1), (85678679,8139566807716,0),
  (86801339,142576281695191,1), (93929220,22015813239107,1), (117879300,21401946961082,0)
])

set_option maxRecDepth 4096 in
private def orb186 : Orbit := (193367877577875, 24386356138832, [
  (7500719,177239102437741,0), (8981280,48327140981807,0), (10868699,445614366541,0), (20972639,50168782886566,1), (26585939,142248724590316,0), (32182920,126288158290982,0),
  (41180519,149615119926616,0), (42661080,186447053537432,1), (43425839,31752794545816,0), (47151720,101733507169982,0), (65862720,71040193268732,0), (77105639,4128812034691,1),
  (78228299,138565526922166,1), (80831520,46485542147732,0), (82702620,43416210757607,0), (88332239,188288695442191,0), (95426100,61218332820332,0), (105904260,121377228066782,1),
  (109662779,35435992213966,0), (110020680,75951123492932,1), (111908099,110941544411041,0), (117879300,24386356138832,1)
])

set_option maxRecDepth 4096 in
private def orb187 : Orbit := (193367877577875, 44287270021682, [
  (21789119,81461404972291,0), (24698520,158466397734332,1), (35261039,147758962998991,0), (40041540,94624304819732,0), (54346259,112768585151566,1), (59959559,11480649277441,0),
  (60623640,60861659528357,0), (65572859,103560590981191,0), (67733820,87871775761457,0), (69979140,45515002577732,1), (80167439,110926986317491,1), (117879300,44287270021682,1)
])

set_option maxRecDepth 4096 in
private def orb188 : Orbit := (223116781820625, 876544230764, [
  (12943919,220875693690907,1), (22299419,44979394795282,1), (97143419,199626476374657,1), (100885619,173891313180532,0), (162631919,83936293208407,0), (196465500,199202572515764,1),
  (392931000,174411818980139,0), (415230419,20188641259657,1), (439554719,187585253228782,0), (480718919,127615239914032,1), (606082619,46396009283032,1), (785862000,124830311908889,1),
  (860552219,81339166647532,0), (1094439719,146267330669407,1), (1178793000,75248804837639,1), (1292776319,121004372304532,0), (1318971719,163975011766282,0), (1360135919,104004998451532,0),
  (1375104719,1064345675032,1), (1375258500,50458051302014,0), (1768189500,876544230764,1)
])

set_option maxRecDepth 4096 in
private def orb189 : Orbit := (223116781820625, 4698043787639, [
  (196465500,203024072072639,1), (357056219,44276686818157,1), (557263919,117704537766532,0), (589396500,153442565001389,1), (641463419,96455320450282,1), (684498719,135176116448782,1),
  (763084919,40971253013407,1), (768698219,113926899132532,1), (785862000,128651811465764,0), (809862419,53956885817782,0), (851026619,217103654323657,1), (912772919,127148634351532,0),
  (982327500,103861057930139,1), (1189695719,7680812551282,1), (1483458419,107079929108407,0), (1591982219,30110541940657,0), (1754767919,137773243009657,1), (1768189500,4698043787639,1)
])

set_option maxRecDepth 4096 in
private def orb190 : Orbit := (223116781820625, 13908837591389, [
  (18217019,56200325362282,1), (29443619,202111617600532,1), (152936219,22201577656282,1), (392931000,187444112340764,0), (534640619,74616313703032,1), (661875419,92087892385282,1),
  (785862000,137862605269514,0), (789110219,109559471067532,1), (882665219,135530736676282,1), (884536319,11104764168907,0), (933184919,122781206286532,1), (982327500,113071851733889,1),
  (1022997719,174487635089407,0), (1045450919,20076655924657,0), (1375258500,63490344662639,0), (1533808019,119947977311032,1), (1571724000,38699591127014,1), (1690980419,154655032260907,1),
  (1696593719,4493896559407,1), (1768189500,13908837591389,1)
])

set_option maxRecDepth 4096 in
private def orb191 : Orbit := (223116781820625, 14006824759514, [
  (55298819,78589926673282,0), (122658419,61590552820282,0), (196465500,212332853044514,0), (337834919,32077750992157,0), (367772519,49313227259782,0), (446358719,178225145645032,0),
  (468811919,23814166480282,1), (589396500,162751345973264,1), (670890719,195932826741907,1), (728894819,131712969963907,0), (861742919,222140194765282,1), (927231419,106450011599032,1),
  (1178793000,88379085366389,1), (1571724000,38797578295139,1), (1647604919,172558687694032,1), (1739288819,99839143989532,1), (1768189500,14006824759514,1)
])

set_option maxRecDepth 4096 in
private def orb192 : Orbit := (223116781820625, 21649823873264, [
  (38118719,2576147697532,0), (178451219,41533046110657,1), (275748419,41769148525282,0), (392931000,195185098622639,0), (490924919,12256346697157,1), (589396500,170394345087014,1),
  (618159719,29727925379407,1), (911922419,129127041936532,0), (958699919,142112674740907,1), (964313219,215068320860032,0), (982327500,120812838015764,1), (1050383819,69393131036407,1),
  (1117743419,52393757183407,1), (1178793000,96022084480139,0), (1207556219,104100185986282,1), (1375258500,71231330944514,0), (1441443719,169028350008157,1), (1471381319,186263826275782,0),
  (1555580819,165014608959532,1), (1585518419,182250085227157,0), (1637909219,45074582330032,1), (1753917419,139751650594657,1), (1768189500,21649823873264,0)
])

set_option maxRecDepth 4096 in
private def orb193 : Orbit := (223116781820625, 22825669890764, [
  (107009219,175383517769407,1), (196465500,221151698175764,1), (223017419,46943804213407,1), (260439419,12708954092782,0), (445678319,189077457817657,1), (589396500,171570191104514,0),
  (614077319,146579023185157,0), (808671719,147051228014407,0), (892871219,125802010698157,1), (896613419,100066847504032,1), (1571724000,47616423426389,1), (1768189500,22825669890764,0)
])

set_option maxRecDepth 4096 in
private def orb194 : Orbit := (223116781820625, 28704899978264, [
  (176410019,103192171561657,0), (260609519,81942954245407,0), (273707219,103428273976282,0), (333582419,137899226511532,1), (361648919,56443893465907,1), (392931000,202240174727639,0),
  (399070919,22209043345282,0), (589396500,177449421192014,1), (621731819,164342696949532,1), (945432119,57860507953657,1), (982327500,127867914120764,0), (1072666919,75332086635907,1),
  (1178793000,103077160585139,1), (1199901719,92803665318157,0), (1241065919,32833652003407,0), (1278487919,221715583703407,1), (1295327819,217465740240157,0), (1375258500,78286407049514,1),
  (1456242419,3320850175282,1), (1493664419,192202781875282,1), (1768189500,28704899978264,0)
])

set_option maxRecDepth 4096 in
private def orb195 : Orbit := (223116781820625, 35074065906389, [
  (2737919,145453570568407,0), (19577819,141203727105157,0), (101906219,21263700475657,1), (214172219,141675931934407,0), (217914419,115940768740282,0), (302113919,94691551424032,0),
  (392931000,208609340655764,0), (405024419,167883299957782,0), (410637719,17722164256282,0), (423735419,39207483987157,0), (429348719,112163130106282,1), (507934919,17958266670907,1),
  (723111419,211562246663407,0), (785862000,159027833584514,0), (982327500,134237080048889,0), (1005647519,165050070982282,1), (1190886419,118301792886532,0), (1196499719,191257439005657,1),
  (1271343719,122787738764407,0), (1375258500,84655572977639,1), (1439742719,80289304131907,1), (1565106419,222186855321532,0), (1571724000,59864819442014,1), (1729763219,205423583883157,0),
  (1768189500,35074065906389,0)
])

set_option maxRecDepth 4096 in
private def orb196 : Orbit := (223116781820625, 39287514135764, [
  (382911419,170818248945907,1), (392931000,212822788885139,0), (476466419,196789514554657,0), (982327500,138450528278264,0), (1071476219,121000639460032,1), (1178793000,113659774742639,1),
  (1230519719,31281721902532,0), (1271683919,194428490408407,1), (1375258500,88869021207014,1), (1554220019,147916314727282,0), (1768189500,39287514135764,1)
])

set_option maxRecDepth 4096 in
private def orb197 : Orbit := (223116781820625, 40169398648889, [
  (58020419,22246371790282,1), (147833219,73952800593157,1), (207708419,108423753128407,0), (512697719,130617380103157,1), (589396500,188913919862639,1), (628705919,2177666547157,1),
  (658643519,19413142814782,1), (911242019,178782272686657,1), (982327500,139332412791389,0), (984214919,11621763132157,1), (1103965319,80563668202657,0), (1133902919,97799144470282,0),
  (1178793000,114541659255764,1), (1236813419,170990893004032,0), (1375258500,89750905720139,0), (1416439019,51286968789157,0), (1768189500,40169398648889,0)
])

set_option maxRecDepth 4096 in
private def orb198 : Orbit := (223116781820625, 52515781832639, [
  (211620719,116353248057532,0), (299562419,69368867547157,1), (589396500,201260303046389,1), (683137919,220474412907157,0), (757981919,152004712665907,1), (761724119,126269549471782,1),
  (943220819,105256434570157,1), (973158419,122491910837782,1), (982327500,151678795975139,1), (1255694519,75979735156657,0), (1347378419,3260191452157,1), (1375258500,102097288903889,1),
  (1599976919,162629321324032,0), (1768189500,52515781832639,0)
])

set_option maxRecDepth 4096 in
private def orb199 : Orbit := (322279795963125, 419106230258, [
  (510300,184287827766758,0), (2908019,294505741476304,0), (10902719,240179789045554,1), (13284119,309561236555929,0), (17860500,116337926122133,0), (24324300,282797594121758,1),
  (28423019,71039005483804,0), (29427300,285891189001133,0), (30447900,135178525524758,1), (33849900,53167931859758,1), (37268219,132571214221804,0), (39123000,108209657223383,1),
  (48478500,92863000272758,1), (59041019,248465770624429,0), (59211119,120306020405929,1), (59381219,272389571024929,0), (60045300,10197292398008,1), (63447300,68308349151758,0),
  (65148300,209461197863633,0), (73993500,24257984418383,1), (76391219,25326591736804,0), (76901519,257382602923804,0), (77241719,197233413073054,1), (82344719,149737632866179,1),
  (83008800,59148881959883,1), (84726119,191094750292804,0), (95085900,160351895621633,1), (102060000,300497809529633,0), (103267019,9652377681304,0), (111942119,157307841512179,1),
  (112792619,6934866885304,1), (112962719,116981922378679,0), (117725519,227720487315679,1), (118065719,223619957632429,0), (123152400,114311924769758,1), (125023500,111242593379633,0),
  (127575000,105783308298383,1), (127931519,104704596818179,1), (131487300,291714426421133,0), (144431219,298169528353054,1), (145435500,95592642813383,1), (145792019,43560603908179,0),
  (147663119,203165836194679,0), (148343519,138916116660679,0), (148667400,171816394292258,0), (153786719,129356301896179,0), (155641500,59743337446508,1), (156848519,120475864830679,1),
  (158022900,156469737341633,0), (170610300,35188686325508,0), (171307019,156385828920679,1), (174028619,235678911789679,0), (180832619,181692648208429,0), (182007000,208842478887758,1),
  (185068800,191081604756758,0), (191192400,1426041034133,0), (194594400,3488437620383,1), (196465500,419106230258,0)
])

set_option maxRecDepth 4096 in
private def orb200 : Orbit := (322279795963125, 1085004213008, [
  (186419,210874885918054,1), (1036919,270684386919304,0), (6804000,313477428306758,0), (8691419,192434634088054,1), (10392419,101871160462429,0), (13608000,79395415767383,0),
  (17196419,145970052174304,1), (19747919,255337729968679,1), (37608419,180181572016804,0), (42525000,110937951792383,0), (49329000,73026249839258,0), (50179500,248693912009258,1),
  (52917419,303925367191804,0), (56319419,164834915066179,0), (56983500,182757879972383,0), (63787500,88797517851758,1), (70591500,64897980940508,0), (71442000,86431827649883,1),
  (72478919,54132745363054,1), (74179919,299861232742429,1), (75694500,152064566071133,0), (80133419,101992477908679,0), (80983919,119765483784304,0), (85050000,136717909120508,1),
  (88452000,278901956125508,1), (88638419,13491400869304,1), (89302500,34204667039258,0), (90339419,273232053290554,1), (96106500,318572761049258,0), (100359000,160010858800508,1),
  (107349419,320424539881804,1), (115003919,186126126883054,0), (118219500,9698542896758,1), (120771000,144360908234258,1), (124359419,17312900426179,0), (127761419,242538739389304,0),
  (129276000,303650715160508,0), (132864419,96957803889304,0), (144771419,289731225980554,0), (147136500,83277574047383,1), (153276419,145181488773679,1), (156492000,67930917096758,1),
  (160080419,301377700820554,1), (160930919,235077716444929,0), (162631919,298648058279929,1), (164146500,233711207397383,0), (170286419,66264489988054,1), (171801000,49187371651133,0),
  (174352500,239898397156133,1), (177940919,226221542868679,0), (178605000,305531135577383,0), (179641919,219731059494304,1), (188811000,129560179791758,0), (189661500,165106191543008,1),
  (193063500,209205083254883,0), (196465500,1085004213008,0)
])

set_option maxRecDepth 4096 in
private def orb201 : Orbit := (322279795963125, 3035519154383, [
  (5289419,105970342174054,1), (14644919,259436911680304,1), (17350200,61195102886633,1), (17860500,132966504088133,1), (31995119,176419383211429,1), (35721000,150800168686883,0),
  (41010419,291949987275304,1), (58870919,34635683779054,1), (65164619,56861039932054,0), (68890500,275999773216883,0), (83025119,275960347859554,0), (83535419,199748728125304,1),
  (86240700,67928221153508,0), (100885619,242840685033304,0), (107503200,185909437631633,1), (121297619,10821069080179,0), (121961700,201680705644133,0), (125363700,119670111979133,0),
  (136606619,316723009799554,0), (139668419,153708757273429,0), (139822200,303587360494133,1), (140332500,95115460858133,1), (157018619,196800714181429,0), (157528919,78552599321554,0),
  (157682700,153275044590383,1), (160744500,275635820878133,1), (161084700,267434761511633,0), (171290700,203561126061008,1), (175389419,213578916997804,1), (176053500,242880110390633,0),
  (191548919,186949737545929,0), (196465500,3035519154383,0)
])

set_option maxRecDepth 4096 in
private def orb202 : Orbit := (322279795963125, 3376555975508, [
  (5629619,155753630228554,0), (9015300,52279618558883,1), (10732619,80233519937929,0), (11056500,199243572946133,1), (11242919,312289531124929,1), (30277800,30139184618258,0),
  (33169500,156600490589258,1), (39123000,153203602094258,0), (39309419,128129647717429,1), (39633300,14792527667633,1), (41010419,23554009049929,1), (41334300,141933211337633,0),
  (41350619,61489974492304,0), (42525000,141253833638633,1), (44736300,143995607923883,1), (48138300,132045839468258,1), (49855619,281256528374179,0), (50706119,214956543998554,0),
  (51030000,6288174685508,0), (57169919,123034314974929,1), (62086500,300240346949258,1), (62596800,259914427815758,0), (65998800,304013319527633,0), (67716119,206100370422304,1),
  (73329419,40356475355554,1), (75030419,33865991981179,1), (75354300,288666662577008,0), (76731419,97436333816179,1), (82174619,312071159721679,0), (85576619,18846892135429,0),
  (89302500,64520548885508,1), (92040419,25009818404929,0), (92890919,84819319406179,0), (94932119,172313461641679,1), (104611500,45777003439883,0), (111075300,128163681188258,0),
  (118405919,113571554167429,0), (122131800,211933377823883,1), (128425500,18177284418008,0), (129786300,97470367287008,1), (130312919,54126005504929,1), (130636800,175052874163883,0),
  (135756119,58578355782304,1), (140008619,49358229867304,1), (140332500,95456497679258,1), (144771419,118060299678679,1), (148173419,301249643516179,0), (149688000,80109840728633,1),
  (151899300,152912440223258,1), (153940500,159754744191758,0), (162631919,84940636852429,1), (164656800,55555189607633,1), (167548500,210040825662383,0), (171477119,20363360213554,1),
  (171801000,107527583581133,1), (181342919,69593979901804,1), (182533619,181351611387304,1), (184234619,146836797929179,1), (184744919,98649508278679,1), (189661500,321531558766133,1),
  (190188119,5016703262929,1), (196465500,3376555975508,0)
])

set_option maxRecDepth 4096 in
private def orb203 : Orbit := (322279795963125, 25642351277258, [
  (4098719,283424066747179,1), (4949219,301197072622804,1), (17860500,197609831336633,0), (18711000,317228833339133,0), (22809719,268077409796554,0), (23660219,285850415672179,1),
  (38118719,293736049678429,0), (40824000,232549255856633,1), (46623719,191222807597179,1), (50179500,217202598906008,1), (54432000,114689356824758,1), (64484219,116066649645304,0),
  (75540719,263042735777179,0), (83349000,90183232682258,0), (104611500,194152284118508,0), (111261719,238839905250304,0), (112112219,298649406251554,0), (112266000,163762263832883,0),
  (125874000,256084840429133,1), (145281719,24957247511554,0), (148683719,208146591349054,0), (156338219,312054984062179,1), (157342500,268155926331008,0), (161595000,81569693998508,0),
  (164843219,97444421645929,0), (172651500,179351555676008,1), (190512000,309282540609758,1), (196465500,25642351277258,0)
])

set_option maxRecDepth 4096 in
private def orb204 : Orbit := (322279795963125, 27003802618508, [
  (10052219,305759956573429,0), (15309000,204430567759133,1), (18727319,257245109818054,1), (19391400,148054350486758,1), (23830319,321846649946179,1), (34716719,148593204956554,0),
  (36417719,156114886624054,0), (41690819,218666161910554,1), (42354900,281078930299883,1), (53597819,61135457954929,1), (54448319,233042279291179,0), (55112400,211746009768008,0),
  (60231719,177345439717804,1), (72138719,117899891055304,1), (72292500,231969628057883,0), (72972900,229579674366758,0), (77411819,250511991551179,1), (78075900,78539453785508,0),
  (79112819,187972848009304,0), (81494219,271366460561554,1), (84879900,40627751832383,1), (86751000,37558420442258,0), (89999219,42743733103429,0), (90153000,81657312154133,1),
  (95952719,13020958772179,0), (96803219,100854789857179,0), (96973319,154853185183054,1), (99354719,196210302609679,0), (102740400,296668222143008,1), (108029819,91646795686804,0),
  (112946400,316867576943633,1), (113813219,302181091909054,1), (113967000,278252233802258,0), (114833819,219818677649929,0), (125039819,292973097738679,1), (125874000,243434126728508,0),
  (130806900,250628251291133,0), (131827500,85903422772883,0), (142900319,35658794242429,1), (148667400,58279440261758,0), (167548500,93546421886633,1), (174182400,255905560203008,1),
  (185238900,45419790959258,1), (193063500,235123881660383,0), (193914000,32463087699758,1), (196465500,27003802618508,0)
])

set_option maxRecDepth 4096 in
private def orb205 : Orbit := (580103632733625, 1615414333303, [
  (696719,319288169203889,0), (5901779,401876233913039,0), (6123600,292376937760678,1), (8385239,316160605439564,0), (8607060,490866837919228,0), (9099659,422449246448114,1),
  (9797760,365946263515603,0), (10120259,469799445719489,0), (11344979,208823781695414,0), (11668860,396639577416853,0), (13726379,201605393643539,0), (16907940,366560129793628,1),
  (17570639,162208766148314,0), (19679879,297057960353039,0), (20990340,291367576607878,0), (21210779,456359899023914,1), (22963500,568616762871928,1), (23898359,238871686782614,0),
  (23916060,398058991537978,0), (25327199,451448968799714,0), (25446960,187003030296853,0), (29869560,328337855178103,0), (29919899,147475975475714,0), (30992220,114712390425403,0),
  (33679800,554095064555803,0), (38969219,89779824388139,1), (39225060,481804424684353,1), (39921779,223090713374414,0), (40432079,486373835226164,1), (40534139,332210903578439,1),
  (40755960,94195183915603,1), (41946660,171049786114978,0), (42286860,463242855408103,1), (43239420,444016466526403,0), (43477560,338322281004478,1), (48070260,209592338788603,0),
  (49056840,171663652393003,1), (49583459,22295781737114,1), (50485680,369821142748828,1), (50944259,497387032996739,0), (52985459,415534152011864,1), (53003160,574830642468853,0),
  (54890579,152496091401539,0), (55112400,449385976697428,1), (56064960,177940617061978,0), (56557559,543427003848614,0), (58122479,205754450305289,1), (58768859,95341016124239,0),
  (59653379,465943977277664,1), (61184279,272139356893289,1), (61830659,262613511013739,1), (62018460,360438451455853,1), (62715179,456663192639539,1), (67427640,35072339660128,0),
  (68294459,369130228821239,0), (69843060,270966834846478,0), (70421400,432243821542303,1), (71203860,481307023154728,1), (72683039,196929819265064,1), (72904860,454180442173228,0),
  (75422340,507858559441003,1), (75626460,143425803603853,1), (79384979,305246887974914,1), (79555079,14679472461539,1), (81716040,24117374263753,0), (85134359,507250141376864,0),
  (85288140,128571695485003,1), (85508579,84910142095664,1), (87023160,234074199441853,0), (87227280,449745076338328,0), (88740479,188612295150164,0), (89166420,543921383513278,1),
  (91411740,116670454007878,0), (92448659,371580841235489,0), (94864079,548379182004539,1), (96208560,481052256517603,1), (97025040,208750395711628,0), (101736119,567904011804014,0),
  (101991960,479620710651853,0), (102978540,38141671050253,1), (103658940,193755559355128,1), (105053760,486281038450978,1), (106244460,8253904992103,0), (106566959,492728443060739,0),
  (106720740,99528298852753,0), (107791679,458749852715039,0), (108115560,38947218893353,1), (109272240,285835501058878,0), (113898960,87959467178353,0), (114783480,181803364550578,1),
  (114935879,210097614881039,0), (117641160,149346094980853,1), (118507979,287546672567039,1), (119188379,361149967206914,1), (120889379,179440696213664,1), (121773899,550043657367089,0),
  (123560640,375768123964003,1), (123951179,346713191103164,1), (125482079,178130467794164,1), (125601840,489503229823378,1), (126366599,119961178666214,0), (127761419,173743628937764,1),
  (128595600,306571078971928,0), (129190259,234989528502614,0), (129292319,560042641287014,1), (132081959,289279085699489,1), (132592259,275121339722114,0), (134719200,471223117022428,1),
  (135415919,264040204181639,1), (138563460,426059058132478,0), (138715859,105228387993614,0), (139686120,212433593379778,0), (140791079,484833103658789,1), (141455160,349677593973478,0),
  (144516960,255450333471103,0), (146013840,163984258045378,0), (147663119,302582756855264,1), (148275479,159483976305539,1), (149125979,219960723261164,1), (153004259,137583750908489,1),
  (153208379,459805314497414,0), (156066059,506631422400989,0), (156746459,555012819965489,1), (156934260,213802054173478,1), (157630979,42849383480789,1), (159161879,454370292905414,0),
  (161322840,272951588267128,0), (167276340,77120966530378,1), (169027679,121802777500289,0), (171018540,138507594332878,0), (175100940,441643497277753,1), (175815360,402001808541103,1),
  (176427720,342801321120028,1), (176665860,60553856070478,1), (176750219,327913839632264,0), (177362579,235258853233289,0), (177702779,108118169563289,0), (178315139,343347845144189,1),
  (181274879,109901536023164,1), (182907839,190706234272439,0), (183129660,63404816057353,1), (183265740,493033567509253,0), (183673980,66830820739453,1), (186071699,430812871192589,0),
  (186718079,118624260408539,1), (187178040,259133531139253,0), (187858440,414747419444128,1), (188248979,151816713702539,1), (189083160,94571267998978,0), (191736720,552656239643278,1),
  (192059219,54512842763264,0), (192655260,98138000918728,0), (193488059,40093051101989,1), (194492340,97089818183128,0), (198438660,248037837505228,1), (199713719,296140800459389,1),
  (199799460,382712334587353,1), (200666279,202454615767289,1), (201482759,507686884183364,1), (202861260,490260250687978,1), (203557979,256744172964164,1), (205088879,289936626258164,1),
  (205735259,532629751132364,1), (205752960,312991198227478,1), (206619779,575348050305914,0), (207964260,434102404818853,0), (208150679,457209121147664,0), (208814760,294429628951228,1),
  (208899119,192632755318889,0), (209511479,175643460146039,1), (209851679,527718820908164,0), (210157859,544446070397114,0), (210311640,202963553525503,1), (211230180,101551873856203,0),
  (212795100,527562939060928,0), (213883740,458749257199003,0), (215618760,261588996251353,0), (215822880,98931417017203,1), (215856900,130672913654053,0), (216265140,536792770371628,1),
  (217506179,340574528322914,0), (218340360,102165740134228,0), (218866979,59008867321289,1), (219326940,64237053738628,1), (221044259,7009783509614,0), (222813299,218555867233589,1),
  (225042300,402872867805178,1), (228528659,261764288889989,0), (230587560,507135507461353,0), (231862619,413078686899764,1), (232118460,220413854994103,1), (232696800,406912738765303,1),
  (232815179,16729737303164,0), (234141959,307804259741864,1), (235180260,378405565245478,1), (235706879,197128779876914,1), (240725520,129561645846403,0), (241048019,6907876854764,1),
  (242306759,56058427028489,1), (242612939,249338956045064,1), (244722179,207634870722164,1), (245572679,570774382582289,1), (247103579,402191659273289,1), (248414040,316674395895628,1),
  (249910920,225208320469903,1), (251662259,519527466937364,1), (251679960,34567659083728,0), (252546779,335248692432539,0), (253006740,36613071227503,1), (253380960,158772460554478,1),
  (254043659,386199593508614,0), (254537640,203885566117003,0), (254724059,283249608620864,0), (254911860,326044955443978,1), (255608579,124192731191414,1), (257887919,145027789410389,0),
  (260321040,379007299778878,1), (264097260,194694556389103,1), (264267360,479511524950228,1), (264845700,439013335043053,0), (267159060,327464369565103,1), (270050760,74529625878478,1),
  (272874420,388659315802528,0), (273809279,207744056423789,1), (274099140,320702135111128,0), (274625759,361644942387614,0), (276871079,148019477634914,1), (279576360,8375222438353,1),
  (279916560,300568291731478,1), (279932879,517067149127414,0), (281599859,378338222991614,0), (282059820,257308916747653,1), (283828860,16224461210728,1), (285155640,270488844108253,0),
  (289918440,502241561679628,1), (291601739,252177784287314,0), (292826459,470418164695364,0), (293336759,128375756738114,1), (294885360,546114802941478,1), (295241879,41890975655414,1),
  (297112979,250605510183914,0), (297623279,236447764206539,1), (299478060,165165889971853,0), (299614140,443463258971503,1), (301008960,256772693635228,0), (305345819,240783649735514,0),
  (306298379,348872641646414,0), (306758340,198377754057253,1), (308135459,222239064901739,0), (310176659,266495669293739,0), (311401379,81185696495789,0), (311503439,481904500506314,1),
  (313748759,268279035753614,0), (313782779,23523514293164,0), (315773640,261426430873378,1), (317304540,453920822838253,0), (319021859,491903484426239,1), (319906379,307624709921414,0),
  (321250860,49987106502103,1), (321489000,347843274186178,0), (323087940,502933071123253,1), (323750639,66452905823189,1), (327034260,149443148937853,1), (330588659,406398948309239,1),
  (331626960,424263559927978,0), (332579520,505924759347778,0), (332833979,192773483556539,1), (334348560,264840303810853,1), (338107079,416397932229164,0), (339825780,532617023871703,0),
  (342343260,233188582084228,1), (343652339,497954798645189,1), (344452500,82522019237428,1), (344877059,489198105374864,1), (347462579,299763339404414,1), (347922540,293527027151128,1),
  (350984340,426296840327128,1), (351170759,381844297188239,0), (351408899,484532236392089,1), (352055279,147121728532664,1), (353399760,536081850136603,1), (353637900,1615414333303,1)
])

set_option maxRecDepth 4096 in
private def orb206 : Orbit := (580103632733625, 1761073862803, [
  (680400,469791649750678,1), (2449440,415487534460253,0), (4320540,271228959124378,0), (7398659,485483577440489,1), (7670819,542097576907514,1), (10154279,153864764465039,1),
  (10716300,468748319712928,1), (11481059,351039583506239,1), (13488239,223144305320564,1), (15019139,179033281864064,1), (18046919,156247439109389,0), (19543799,253238311037339,0),
  (19918019,567537845386139,0), (23507820,334127202307153,1), (24170519,433797492640139,0), (25939559,511736672808989,0), (26041619,264984266183264,1), (26569620,157683108481153,0),
  (28372680,191096359527328,1), (30328139,444136165409564,0), (30872459,305145193589864,1), (31298400,42111256485553,0), (32148900,141627957644428,1), (32557140,160138573593253,0),
  (32659200,44962216472428,1), (34852799,13903253075339,1), (35056919,428386734537389,0), (35755020,284120150962903,0), (36129240,139247709349003,0), (36741600,78736993508428,1),
  (37948619,162907766908514,1), (39123000,140475441905053,0), (39701340,244466330481628,0), (39819719,574198173185264,0), (41742540,286575616075003,1), (43629959,534471562236239,0),
  (44038199,430228333371464,1), (44294040,559903822476253,0), (46845540,227906499068503,0), (47372159,196845109322489,1), (48274380,456635985879328,1), (50229839,501240287359439,1),
  (51370200,342687361314553,0), (53291639,286908755069564,0), (53683560,380322459490228,0), (54448319,382492344621014,0), (55928880,91191442540453,0), (57187620,57887377195903,0),
  (57323700,232203563014678,1), (58190519,44865891707264,0), (60963840,8418975313003,0), (63447300,5424860739553,0), (64212059,417836969411489,1), (71696459,322687696317614,1),
  (75014100,244044145768678,1), (76442940,497995529654878,1), (76459259,14504987608739,1), (77395500,356226388316053,0), (78586200,324040869825928,1), (79453019,208486731464639,0),
  (80779799,556992932958089,0), (83519100,532998039246928,0), (83943659,499459347248489,1), (84045719,252706940622764,0), (84215819,455185758414014,1), (88468319,245779714441889,0),
  (91003500,536067370637053,1), (91087859,125461923948989,0), (91581840,387839288459878,1), (92108459,533234124284489,1), (92534400,69516867593428,1), (92670480,67279773884578,1),
  (93112740,72620167868503,0), (95017860,167410341321478,1), (95460120,122306941154653,1), (96360959,197718594935489,1), (98385840,23765632263628,0), (98896140,507203523825253,0),
  (99150599,380767210535339,0), (99236340,249391818799378,1), (99354719,391700338791389,0), (100273259,163458548114489,0), (100767240,362944948489378,0), (102978540,540978300861253,1),
  (103114620,311744133474028,1), (103420800,294099724091428,0), (103811339,369780702602939,1), (105308219,466771574530889,1), (106600979,199722759147539,1), (106907159,443119525209989,1),
  (107927759,346453784037989,1), (108608159,223158863414114,0), (109934939,168114711701564,1), (110735100,463907753607553,1), (110989559,258231737124989,0), (111669959,8827331124239,0),
  (112572180,80600429482828,1), (112606200,319649178271678,1), (120617219,555321178548764,1), (121485420,514174424286778,1), (122199840,464596836702253,0), (123338819,188250981430139,1),
  (125533800,409788040835428,0), (128271719,486097443718514,1), (128595600,82012564557178,1), (130142819,317284217261639,0), (132575940,230963698714003,1), (133188300,473115747777928,1),
  (135569700,232191431270053,1), (135994259,134669918119364,0), (139209840,58850637719128,1), (142884000,528108946163053,1), (143190180,233023668951328,0), (143292240,42181620604378,1),
  (143750819,398797409397014,0), (145077599,15868595704589,0), (148411559,362589004389239,1), (148513619,14949009462014,1), (150282659,193775777932364,0), (150895019,352684648077389,0),
  (151286940,528688843556128,1), (152103420,565710075453778,1), (154467119,443126804256764,1), (156968280,422679232673953,1), (159894000,97140850104553,1), (160760819,292608248694389,1),
  (163652519,153238766442389,0), (164656800,69286364445553,1), (170848440,194495674371253,1), (171204959,406433129463989,1), (171460800,133984958530678,1), (172667819,190531749419639,0),
  (173842200,195723406927303,1), (174777059,522097182718739,0), (175287359,70213958926739,0), (176563800,251869121051803,0), (177226499,199300574434589,0), (178825439,528755084168939,0),
  (179965800,347273160782803,0), (180288299,85856630446214,0), (182857500,539342941685803,0), (183435840,138895888754878,0), (184676879,119143711348289,0), (185919300,110679877106053,1),
  (186513959,217541865652739,1), (186616019,96898944403889,0), (187314120,201248203429528,1), (187636619,233203231889,0), (189831600,109418175665053,1), (192042900,287451528036928,0),
  (192569519,323301562595639,0), (192807659,167910898391864,1), (192909719,72489874218389,1), (193301640,203703668541628,0), (193760219,378670845064139,1), (194832540,544253871910003,0),
  (195597299,98740543237964,0), (196465500,517408747403803,1), (196873740,308922289674253,1), (204782699,363734241081839,1), (204816719,500073213526514,1), (205038540,502581329123128,0),
  (206381639,365304088836314,1), (207590040,145362108640003,0), (210583800,146589841196053,1), (210940319,222741531399014,1), (210974339,333858606768314,0), (212641319,2780869603139,1),
  (215006400,502656545939803,0), (217063919,71519334648389,1), (217932120,51008677993528,0), (218254619,76444822966139,1), (219599100,414543684728428,0), (220125719,487735229242889,1),
  (220704059,384195641566364,0), (221708340,304203041015128,0), (221894759,212567850356489,1), (222660900,238099590902428,0), (224191800,175099441064803,1), (224956559,149567700518864,0),
  (225450540,15685890343378,1), (225552600,152728503976303,1), (227831940,127868132890753,0), (229635000,413500354690678,0), (230842019,128514270896639,1), (232440959,54418427424989,0),
  (232713119,539804677173389,1), (235196579,202015658881664,0), (236677140,310341703795378,1), (236931599,345391043208839,0), (236965619,128623456598264,1), (238140000,349347689113678,0),
  (238530539,397404685114064,1), (239636880,349961555391703,0), (243089219,406173510129014,0), (243123239,567734379649064,1), (244093500,566748552793678,0), (244790219,564541304463764,1),
  (244858259,484112690297864,0), (246151019,292729566140639,0), (246576960,84538393788103,1), (248686200,226416720828553,1), (249212819,532392181207514,0), (250403519,58101625093139,0),
  (250795440,166519871266003,0), (250913819,60212548657889,0), (253278900,138303859617178,1), (254809800,377966474684053,0), (254894159,349074240876989,1), (255762360,463194407023603,1),
  (255914759,302852293855739,0), (257207519,414131934603014,0), (257871600,478963248687178,1), (259130340,319549697965753,0), (261017759,424849117804739,0), (263859120,481418713799278,0),
  (264165300,236777230738303,0), (269114519,110280258725264,0), (271785780,288053262570328,1), (272176319,223833388415264,0), (276242400,176955597992428,0), (278333939,57618781657064,1),
  (278725860,148739586343603,1), (279304200,76177195392553,0), (279490619,380199444886889,1), (281123579,89336014804664,1), (282366000,530280528450928,1), (283760820,292964192794528,1),
  (284423519,375383142270764,0), (286006140,3833175844753,1), (287911260,224732834674603,0), (289016219,444825248504264,0), (289748340,295419657906628,0), (289850400,533349859841053,0),
  (295139819,167493566376764,1), (296008020,268179038525653,1), (298201619,432378078519014,1), (299494379,543657719266289,0), (299800559,358282235047364,1), (303628500,521230246960678,1),
  (303882959,476057211866864,1), (304325219,432487264220639,1), (304495319,483634699559639,0), (305159400,483451994198428,0), (309139740,354962260526128,0), (309258119,49342505473889,1),
  (311453100,14268902571178,1), (311639519,185302967486264,1), (312984000,380041003014928,0), (313120080,478691497607578,0), (313272479,70992816931664,1), (314514900,342262750252678,0),
  (315279659,170094612424364,0), (317576700,14487273974428,1), (318443519,87339129639389,1), (323938440,452173930206253,1), (325315559,186387545455739,1), (327288719,350925545106764,1),
  (328156920,408045922307278,0), (329041440,166507739521378,0), (329159819,182112318649889,0), (332103240,494501587202878,0), (334586700,365397987252553,1), (336508139,197376479737064,0),
  (337648500,315063378803428,1), (339179400,100731846513553,1), (340540200,431467468480303,1), (342597719,489918943275389,1), (342631739,474926533267814,0), (343176059,411601252674239,1),
  (345268980,315895616484703,0), (345659519,250365513910139,0), (346527720,433922933592403,1), (347242140,560898625535503,1), (347428559,202195208702114,1), (348381119,286845669997514,1),
  (350576100,178205167688803,1), (350592419,346436799595514,0), (352209060,353135219785603,1), (352361459,525263568065864,0), (352787400,204907137608428,1), (353637900,1761073862803,1)
])

set_option maxRecDepth 4096 in
private def orb207 : Orbit := (580103632733625, 2899759405051, [
  (900839,128936153004413,1), (14372759,23965019462138,0), (18863399,375710396770463,0), (25821180,277297985682226,0), (46029060,542488217789026,1), (53513460,554765543349526,0),
  (69383099,127094554170338,0), (82855019,22123420628063,1), (83451060,23771212857901,0), (95204279,554345483675738,0), (100290960,51395195369026,1), (107401140,295100107744951,1),
  (110020680,415417898237851,0), (117657479,572761472016488,1), (128884079,1865833453238,0), (137712960,112781823171526,1), (141080940,350348072767201,0), (145723979,305729641075613,0),
  (167650560,161891125413526,1), (168177179,324145629416363,1), (218696879,75529786816238,0), (234414119,436483158294938,1), (266818860,324565689090151,1), (317490959,272580862062263,0),
  (319736279,158401734349613,1), (336798000,555379409627551,0), (342189479,176817722690363,0), (352141020,348506473933126,1), (352889460,465754933035901,0), (353637900,2899759405051,0)
])

set_option maxRecDepth 4096 in
private def orb208 : Orbit := (580103632733625, 6413112648451, [
  (4132739,207862857185738,1), (6378059,93683729473088,0), (15359339,217070851356113,1), (34802460,527585582691676,1), (43409520,425683780539526,0), (50519700,89285060181826,1),
  (52407119,73426142298263,0), (58378320,450238431660526,0), (75218220,477862414171651,0), (75982979,34752566782688,0), (102926819,404913932431763,1), (105172139,290734804719113,1),
  (194968620,94195990406026,0), (210702179,145248496827188,1), (211808520,121819972917151,1), (217438139,382814746422863,0), (238378140,513466658297101,0), (252598500,420772850315326,1),
  (298627560,380257675965676,1), (305005619,570657827498513,0), (307250939,456478699785863,1), (310976820,284494536593776,0), (353637900,6413112648451,0)
])

set_option maxRecDepth 4096 in
private def orb209 : Orbit := (580103632733625, 6740669753326, [
  (24442679,318235043435063,0), (31178639,555801293030738,0), (39667320,419872674864151,1), (75218220,478189971276526,1), (77837760,18404129035801,0), (81698339,307185450430613,0),
  (87311639,21737631148988,1), (103658940,292802355312976,0), (114255479,391898996798063,0), (125482079,401106990968438,1), (128357460,101276076569176,1), (144448920,11651599977526,1),
  (145197360,128900059080301,1), (160284539,371641409623238,1), (161288820,39275582488651,0), (162529859,257462281910588,1), (175134960,178009361322301,0), (191226420,88384884730651,0),
  (198454979,170907136709063,1), (210804239,123025567023113,1), (224906220,143632849752901,1), (232134779,198531119220188,0), (253721160,306921279707551,0), (259078619,568692484869263,0),
  (261323939,454513357156613,0), (276174360,343753256389051,0), (277041179,235363095901688,1), (282654479,530018909353688,1), (311843639,205897514556488,1), (312847920,287891425088776,0),
  (323070239,215105508726863,1), (332307360,435833198092801,1), (334296839,224313502897238,0), (337920660,445041192263176,0), (346527720,343139390111026,0), (350014079,5163241642313,1),
  (350269920,349278052891276,1), (353637900,6740669753326,0)
])

set_option maxRecDepth 4096 in
private def orb210 : Orbit := (580103632733625, 8487640979326, [
  (30311820,406272989139526,1), (35465159,373089939931463,1), (37710479,258910812218813,1), (43409520,427758308870401,1), (55673039,505685055984863,0), (62868960,575700081874426,1),
  (85984859,124474097331338,0), (90187020,504491593623526,0), (90935460,41636419992676,1), (132013919,104216510156513,1), (136504559,455961887464838,0), (145485839,579349009347863,0),
  (161288820,41022553714651,0), (172429679,369406742263313,0), (184778939,321525172577363,1), (187858440,432669239094601,1), (221538240,487917204116851,1), (263365139,385981131769988,1),
  (266070420,212905111561651,0), (272057940,570789151650226,1), (344656620,341817029946901,1), (353637900,8487640979326,1)
])

set_option maxRecDepth 4096 in
private def orb211 : Orbit := (580103632733625, 15431851602676, [
  (31790999,47498177685713,1), (44906400,89095804965676,1), (53513460,567297635547151,0), (80065379,493165095531863,0), (102518579,511581083872613,0), (130585079,244549252931738,0),
  (137712960,125313915369151,1), (151915619,320054805128813,0), (219275219,375302770151063,0), (269794919,126686927550938,0), (282161880,130224845593351,1), (284389499,544729862885963,1),
  (319958100,540287519314051,0), (349521480,240720775637851,0), (352889460,478287025233526,1), (353637900,15431851602676,0)
])

set_option maxRecDepth 4096 in
private def orb212 : Orbit := (580103632733625, 17438442163651, [
  (424559,450859275675563,1), (16839900,45062424674776,1), (19459440,165380215167676,0), (31808700,69617075795776,0), (32931360,535541580816751,0), (41912640,202212191849176,1),
  (48648600,97241058306901,0), (68906819,449017676841488,0), (96973319,181985845900613,1), (112690559,542939217379313,1), (147493019,513473636034113,1), (152307540,383302743866551,1),
  (158719619,522681630204488,0), (163210259,294323374779188,1), (185987340,438550708888801,1), (213729959,45707532179063,1), (248856300,425659517050276,1), (269438400,459422162341651,1),
  (299052119,347729740967363,1), (310278719,356937735137738,1), (320382659,423235293164438,1), (333854579,318264159622163,1), (336798000,569918092386151,1), (337546440,107062918755301,0),
  (349571819,99113898367238,0), (353637900,17438442163651,1)
])

set_option maxRecDepth 4096 in
private def orb213 : Orbit := (580103632733625, 43448902639651, [
  (32557140,212875995374551,1), (56507220,484204890261601,0), (68736719,343799055708863,0), (73227359,115440800283563,1), (87567480,419135064790951,1), (114137100,230678117437276,0),
  (116756640,350995907930176,1), (123747059,446928590417063,0), (144823140,397035878782051,1), (147068460,168677623356751,1), (162785700,310480733580526,1), (167530799,540850130954888,1),
  (204578579,397205421897038,1), (213305400,393352681113901,0), (231522419,187263154812488,1), (255098279,148589579296913,0), (258466259,557424520461563,0), (273060839,395363823062963,1),
  (283284540,44062768917676,1), (286532759,290392689520688,1), (298627560,417293465956876,0), (298882019,242511119834738,0), (319089899,375106235888138,1), (324448740,111588059500426,1),
  (332561819,270135102345863,1), (340165980,253391169724201,1), (342665759,336432660372563,0), (353637900,43448902639651,1)
])

set_option maxRecDepth 4096 in
private def orb214 : Orbit := (580103632733625, 48337995723526, [
  (36299340,223903751238676,0), (40738259,249448051411313,0), (46351559,544103864863313,0), (46777500,125071280476651,1), (47474219,487014301006988,1), (63617400,152695262987776,0),
  (75540719,219982470066113,1), (103607219,533054271858863,1), (109272240,343607675453551,1), (126060419,551470260199613,0), (126112140,371231657964676,0), (128305739,437291132486963,1),
  (130551059,323112004774313,1), (161288820,80872908458851,0), (169147440,441826279937551,1), (176580119,302854417599488,0), (178825439,188675289886838,0), (181070759,74496162174188,1),
  (185238900,352201803345901,1), (187858440,472519593838801,1), (193471740,481727588009176,0), (199033319,321270405940238,1), (202078800,379825785857026,0), (205821000,385964448637276,1),
  (227099819,54238574999363,0), (229345139,520163080020338,1), (248430359,129744127196438,0), (269438400,490321715901526,1), (287026740,55090524781801,0), (298950059,461231917329938,0),
  (312847920,329488751058976,1), (346527720,384736716081226,1), (353637900,48337995723526,1)
])

set_option maxRecDepth 4096 in
private def orb215 : Orbit := (580103632733625, 58577188187026, [
  (3554399,116991237246638,0), (16839900,86201170698151,0), (84385919,67268068726613,0), (84947940,313945559845426,0), (108523800,236598408814276,0), (117879300,251945065764901,1),
  (129292319,104100045408113,0), (162411480,557036605943326,0), (171392760,223707216975751,1), (207878519,168556004600738,1), (222660900,423827623611901,1), (258398219,500043794734238,0),
  (280851419,518459783074988,1), (296568659,299309521820063,1), (306860400,561947536167526,0), (311163239,137248824421463,1), (343720379,221962370788913,1), (350269920,401114571324976,1),
  (353637900,58577188187026,0)
])

set_option maxRecDepth 4096 in
private def orb216 : Orbit := (580103632733625, 131949979679026, [
  (33679800,187197944701276,1), (46623719,391695183488363,1), (52237019,106247364206738,1), (56881440,341278380485551,0), (69230700,245515241113651,0), (84947940,387318351337426,0),
  (90407459,485616724026188,1), (97143419,143079340888238,0), (108523800,309971200306276,1), (122369940,448704979139926,1), (129700559,227792887255688,1), (136436519,465359136851363,1),
  (147663119,474567131021738,1), (170270100,411259136180401,1), (171392760,297080008467751,0), (177974939,93356172368213,1), (180374040,543854252233801,1), (202078800,463437769812526,1),
  (239500800,524824397615026,1), (261051779,509557508869163,1), (264419759,338288817300188,1), (287995619,299615241784613,1), (298099559,365912799811313,0), (299750220,391615415283601,1),
  (307608840,172465154028676,1), (311571479,260941666269038,1), (322951860,545695851067876,1), (327288719,41791405014113,1), (343005959,402744776492813,0), (353637900,131949979679026,0)
])

set_option maxRecDepth 4096 in
private def orb217 : Orbit := (580103632733625, 344978562596176, [
  (13556279,285821448145988,1), (34886819,361327000343063,1), (79708860,359711353268776,1), (112350359,482872523392013,1), (117130860,421097981071276,1), (120873060,427236643851526,0),
  (130312919,149543134424438,0), (142203600,578247748245676,0), (187568579,138493541419988,1), (243701579,184533512271863,1), (326319840,416187050847076,1), (353637900,344978562596176,0)
])

set_option maxRecDepth 4096 in
private def orb218 : Orbit := (1826252177124375, 767003733512, [
  (6139919,194929856194081,0), (11226600,1722661913593637,0), (18711000,1044339676376012,1), (22453200,1618304646329387,0), (37422000,261660171894137,1), (43561919,1238502528836581,0),
  (52390800,731267874583262,0), (56133000,1305232844536637,0), (62272919,1760288865157831,0), (63617400,626910607319012,1), (67359600,1200875577272387,1), (74844000,522553340054762,0),
  (80983919,455823024354706,1), (93555000,1566126012697262,0), (99694919,977609360675956,1), (116008200,1357411478168762,1), (118405919,1499395696997206,0), (119750400,105124270997762,0),
  (130977000,767003733512,1)
])

set_option maxRecDepth 4096 in
private def orb219 : Orbit := (1826252177124375, 28609357647887, [
  (3742200,602574327601262,0), (18046919,1576735568981581,1), (18711000,1072182030290387,1), (22453200,1646147000243762,0), (36757919,272269728178456,1), (37422000,289502525808512,0),
  (55468919,794056064499706,1), (74179919,1315842400820956,1), (111601919,533162896339081,0), (119750400,132966624912137,1), (130312919,1054949232660331,0), (130977000,28609357647887,1)
])

set_option maxRecDepth 4096 in
private def orb220 : Orbit := (1826252177124375, 45727249313762, [
  (696719,1243658520302206,0), (7484400,1193657189220512,1), (14968800,515334952002887,1), (18711000,1089299921956262,0), (19407719,1765444856623456,1), (33679800,1558907624645387,0),
  (38118719,460979015820331,0), (52390800,776228120163512,1), (56133000,1350193090116887,1), (56829719,982765352141581,1), (63617400,671870852899262,1), (71101800,1819800792806012,1),
  (75540719,1504551688462831,1), (94251719,200085847659706,1), (108523800,254441783842262,1), (112266000,828406753795637,0), (112962719,721872183980956,1), (119750400,150084516578012,0),
  (127234800,1298014456484762,0), (130977000,45727249313762,1)
])

set_option maxRecDepth 4096 in
private def orb221 : Orbit := (1826252177124375, 47377166582762, [
  (3758519,190805063021581,1), (11226600,1769272076442887,0), (18711000,1090949839225262,1), (22469519,712591399342831,0), (29937600,986592571961012,1), (41180519,1234377735664081,1),
  (52390800,777878037432512,1), (59891519,1756164071985331,1), (67359600,1247485740121637,0), (71101800,1821450710075012,0), (78586200,1143128472857387,0), (78602519,451698231182206,1),
  (86070600,464806235639762,1), (93555000,1612736175546512,1), (116024519,1495270903824706,0), (123492600,725699403800387,1), (130977000,47377166582762,0)
])

set_option maxRecDepth 4096 in
private def orb222 : Orbit := (1826252177124375, 53358116682887, [
  (7840919,813648832069081,1), (41164200,888216254796887,1), (56133000,1357823957486012,0), (63973919,552755663908456,0), (82684919,1074542000229706,1), (86070600,470787185739887,1),
  (97297200,366429918475637,1), (101395919,1596328336550956,0), (104781600,1514359858382387,1), (112266000,836037621164762,1), (120106919,291862495747831,1), (130977000,53358116682887,1)
])

set_option maxRecDepth 4096 in
private def orb223 : Orbit := (1826252177124375, 89450056942262, [
  (7484400,1237379996849012,1), (16345919,1014732499228456,0), (18711000,1133022729584762,0), (22453200,1706987699538137,1), (35056919,1536518835549706,0), (41164200,924308195056262,0),
  (44906400,1498273165009637,0), (52390800,819950927792012,0), (53767919,232052994746581,1), (56133000,1393915897745387,1), (59875200,141628690574387,0), (67359600,1289558630481137,1),
  (72478919,753839331067831,1), (78586200,1185201363216887,1), (91189919,1275625667389081,1), (93555000,1654809065906012,0), (97297200,402521858735012,1), (108523800,298164591470762,0),
  (109900919,1797412003710331,0), (130977000,89450056942262,0)
])

set_option maxRecDepth 4096 in
private def orb224 : Orbit := (1826252177124375, 102030676118387, [
  (11226600,1823925585978512,0), (13964519,80466845657206,1), (14968800,571638378807512,1), (29937600,1041246081496637,1), (32675519,602253181978456,1), (33679800,1615211051450012,0),
  (48648600,258566577014762,0), (51386519,1124039518299706,1), (52390800,832531546968137,0), (67359600,1302139249657262,1), (70097519,1645825854620956,0), (86070600,519459745175387,1),
  (88808519,341360013817831,1), (104781600,1563032417817887,1), (107519519,863146350139081,1), (108523800,310745210646887,0), (116008200,1458675150553637,0), (123492600,780352913336012,0),
  (126230519,1384932686460331,0), (130977000,102030676118387,0)
])

set_option maxRecDepth 4096 in
private def orb225 : Orbit := (1826252177124375, 130904228325887, [
  (14968800,600511931015012,1), (20768519,400138316525956,0), (39479519,921924652847206,0), (48648600,287440129222262,1), (59875200,183082861958012,0), (67359600,1331012801864762,1),
  (76901519,139245148365331,1), (95612519,661031484686581,0), (104781600,1591905970025387,1), (119750400,235261495590137,1), (130977000,130904228325887,1)
])

set_option maxRecDepth 4096 in
private def orb226 : Orbit := (1826252177124375, 154415549409137, [
  (12943919,1569517180929706,0), (31654919,265051340126581,0), (37422000,415308717569762,1), (41164200,989273687523137,0), (52390800,884916420258887,1), (69076919,1308624012769081,1),
  (78586200,1250166855683762,1), (87787919,4158171965956,0), (93555000,1719774558372887,1), (97297200,467487351201887,1), (104781600,1615417291108637,1), (106498919,525944508287206,0),
  (108523800,363130083937637,0), (112266000,937095053891012,0), (125209919,1047730844608456,0), (130977000,154415549409137,1)
])

set_option maxRecDepth 4096 in
private def orb227 : Orbit := (1826252177124375, 226393190269262, [
  (7484400,1374323130176012,0), (8521319,1446804584047831,1), (29937600,1165608595647512,1), (45943319,664125079565956,0), (48648600,382929091165637,0), (56133000,1530859031072387,1),
  (63617400,852536793854762,1), (83365319,1707697752208456,0), (102076319,403231911405331,0), (112266000,1009072694751137,0), (120787319,925018247726581,1), (127234800,1478680397440262,1),
  (130977000,226393190269262,1)
])

set_option maxRecDepth 4096 in
private def orb228 : Orbit := (1826252177124375, 241036206031637, [
  (3742200,815001175985012,0), (18711000,1284608878674137,0), (33355919,225865804987831,0), (37422000,501929374192262,1), (41164200,1075894344145637,0), (52066919,747652141309081,1),
  (52390800,971537076881387,0), (56133000,1545502046834762,1), (70777919,1269438477630331,1), (89488919,1791224813951581,1), (93555000,1806395214995387,0), (97297200,554108007824387,0),
  (108199919,486758973148456,0), (116008200,1597680680466887,1), (130977000,241036206031637,1)
])

set_option maxRecDepth 4096 in
private def orb229 : Orbit := (2900518163668125, 29889088839728, [
  (3078119,382812277452664,0), (7314300,2418338443631228,0), (18387119,1002441134174539,0), (42371219,1800843379690414,0), (44396100,2059978839153353,0), (47798100,2279320781973353,0),
  (51200100,1994224783285853,1), (55452600,250650445780853,0), (63107100,1753045700140853,0), (73499519,988356178664914,1), (82668600,2635933415225228,0), (84199500,1549208126951603,0),
  (87787919,919314420004039,1), (91019819,2175301809285664,0), (95596200,1502124826061978,1), (95936400,742180211007353,1), (97313519,1587906998032414,1), (99678600,1841000848672103,0),
  (103590900,2875122892251728,1), (104968019,825790800689914,0), (112792619,2406387280902664,0), (120941100,2076902622905228,1), (125703900,769779930029228,0), (130126500,348711337584728,1),
  (130296600,1923436053398978,1), (134208900,2327010670094228,0), (136250100,1676737026449603,0), (137457119,1351896038097664,1), (151065119,2631309826250164,1), (152255819,2005518043258789,0),
  (161271119,2329775313595789,1), (168925619,1945987572383914,0), (187790400,1493923766695478,1), (188981100,410486181215228,0), (202605419,1089644114539039,0), (211944600,2899920178265228,1),
  (223851600,388770358336478,0), (235094519,606873468931789,1), (236949300,1334124426494978,1), (250727400,1137917720674853,0), (251764319,42905056549414,0), (257207519,2496756646614289,1),
  (264335400,880300123562978,1), (268587900,397820639826728,0), (273537119,1408975896558289,0), (279320519,1233902689874914,1), (294629519,1222984119712414,1), (296994600,816899626152728,1),
  (316912619,1041747986759539,1), (317933219,1352090146011664,1), (325587719,2229397258568539,0), (336798000,306128913950978,0), (336968100,2763620027403353,1), (338669100,855539232783353,1),
  (340029900,1851264304624853,1), (343958519,2392848253901164,1), (345132900,2432496189608603,1), (348194700,259045613061353,1), (352633619,553869876665164,1), (359267519,1373053800723664,0),
  (365221019,2784036359334289,1), (380530019,2647008303794914,0), (394988519,380737749121789,1), (395839019,1374994879863664,1), (411471900,2169722601031103,0), (417085200,917435393860103,0),
  (420163319,1562224094661289,0), (420673619,2537106829237039,0), (426627119,2560885048702039,0), (440065019,236491305530539,0), (449744400,97377984188603,1), (450084600,1481294620540853,1),
  (459270000,1140307674365978,0), (466600619,1747694206488289,0), (482760119,2100485340183289,1), (489053819,2143637955814414,1), (490414619,1338369142840789,0), (531902700,1131985297553228,0),
  (544149900,2526941821514228,0), (545340600,308518867642103,1), (547211700,857929186474478,1), (547568219,557764166689789,1), (548929019,1265809178238664,1), (555733019,2662172984576164,1),
  (556583519,1008130922403664,0), (558454619,799416387875164,0), (564238019,2894313917975539,0), (570021419,953707916015914,1), (572062619,2078830176027664,0), (573593519,1850741245333039,1),
  (578696519,2645795129332414,0), (581248019,2601938872513039,1), (581742000,2857252832419103,1), (585500519,511093345117414,1), (587201519,1364622238209289,1), (603174600,1641251673421478,0),
  (609314519,2371739018253664,0), (612530100,1487785103915228,1), (614231100,2101894016832728,0), (616118519,1372022602430539,0), (623246400,2708372062381103,0), (649798319,515679144585664,1),
  (660158100,1784163625103978,0), (661365119,922189643480164,1), (661518900,2653779211568603,1), (671214600,479273173238978,0), (686710019,2554746385921789,1), (687374100,260052547865228,0),
  (690776100,1362160888323353,1), (692136900,466243679511728,1), (698430600,720694891276478,1), (702019019,21638108221789,1), (704894400,1667104421217353,0), (708312719,1325885577621664,1),
  (717328019,2785128216350539,1), (719182800,898473477011228,1), (724982519,2527449960515539,0), (725306400,2604827622006728,1), (725646600,709897638560228,1), (732637019,1513114792419289,1),
  (732960900,1206704712698603,1), (741992519,469542119776789,0), (742656600,797731469645228,1), (747946019,2763291076025539,1), (755770619,1821697848700789,1), (768528119,467431196212039,1),
  (772270319,50002127155039,0), (776863019,374611218086164,1), (780759000,1690603610555978,0), (783990900,1091877749822978,1), (788089619,2022842174583289,1), (803722500,901190987807228,0),
  (819031500,374915905974728,1), (830428200,2471693856491978,0), (830768400,324544902291728,1), (850176119,2468987083167664,1), (851520600,123995031895853,1), (853391700,673405350728228,0),
  (861913019,299940329919289,0), (862763519,411431063023039,0), (863427600,891691831765853,1), (868700700,1408225122664478,1), (876371519,2447501763436789,1), (889793100,69402181083353,0),
  (891510419,1354965369487789,1), (895252619,937536300430789,0), (897447600,941250008558978,0), (900185519,2038176699789289,1), (906989519,2425664623111789,0), (907313400,2737548908204228,0),
  (910051319,1591158305591914,0), (910561619,674398759514539,0), (916345019,1382091950469289,1), (926364600,1796780639513978,0), (930803519,2772996471725539,0), (931977900,544493432342978,0),
  (932318100,2685066980956478,0), (935720100,1643314070007728,1), (939972600,1917491498532728,0), (964467000,1554667412032853,0), (971781300,2555912427678728,0), (982854119,1071228126198289,0),
  (991172700,1611856456195103,0), (1006838219,1743520886337289,0), (1012265100,1408018883005853,0), (1015667100,1753470311202728,0), (1022657519,1068061740851164,1), (1037116019,819542952208039,0),
  (1040688119,2851561649917039,1), (1053939600,690001577375228,0), (1055827019,1632915770591164,0), (1055997119,2714533594377664,1), (1064145600,2735231744980853,0), (1069248600,415945466296478,1),
  (1069605119,336772306600789,1), (1071306119,1442520170446414,1), (1090170900,2420667738599228,0), (1090697519,2168532295784914,1), (1094763600,1934900552069603,0), (1102248000,1232023663730978,1),
  (1104119100,1781433982563353,0), (1125211500,1199267953243478,1), (1125738119,2776890761750164,1), (1129310219,773405927399164,1), (1132031819,2189495950496914,1), (1132525800,561089658989978,1),
  (1134737100,2242197643420853,1), (1147681019,1189075893485539,1), (1174880700,88715918526353,0), (1180664100,1546138795561478,0), (1182551519,2355239845563664,0), (1184252519,434360060364289,1),
  (1197860519,2722649731531789,0), (1212999419,1504003852205914,0), (1215194400,2662696043867978,0), (1216741619,1086574783148914,1), (1221147900,272135765511728,1), (1223885819,736780190376289,1),
  (1228478519,1313608252061164,1), (1228802400,1774531019871728,1), (1230179519,1284370747514914,1), (1231540319,1866306273686914,1), (1237834019,270035579418664,0), (1243107119,2146707287204539,0),
  (1247853600,1212091207312103,1), (1251442019,2684434735963039,0), (1253466900,2860322163809228,1), (1264863600,164939670005228,0), (1266224400,1160664741846728,0), (1294137119,1395691636193914,1),
  (1295481600,1886798184631478,0), (1301265000,1830907237144103,1), (1309599900,1939522746771728,0), (1327816919,539348178349039,1), (1341408600,2577943675917728,1), (1347872400,2767696293597353,0),
  (1351274400,969286470387353,0), (1352651519,1953679098476164,0), (1372026600,1273174541498978,1), (1375615019,297877933333039,1), (1383269519,2814608355789289,1), (1384630319,117697262162539,1),
  (1390924019,160849877793664,0), (1397201400,1912650932427353,0), (1411506119,765508161648289,1), (1414551600,609992721573353,1), (1420164900,2258223678070478,1), (1457586900,1644357400045478,1),
  (1462179600,2671904038038353,1), (1469170019,1464223861580539,0), (1473746400,1929574716179228,0), (1488561419,1307469589280914,0), (1489071719,2282352323856664,1), (1494498600,1476805875029603,0),
  (1512035219,500441673336664,1), (1522905300,760899492963728,0), (1536359519,687670888134289,1), (1536529619,2652055109558914,1), (1538060519,406214412834289,1), (1540425600,1411294454054603,1),
  (1545374819,759709187717539,1), (1549967519,2723741588548039,1), (1553029319,1637016300274414,0), (1553539619,1224694695704539,0), (1557945900,548375590622978,1), (1564596119,2421855255299539,1),
  (1572404400,1985016789115478,1), (1573781519,2314416524900539,1), (1578698100,95606749473353,0), (1582950600,748112634128978,0), (1584481500,544153743493478,1), (1586352600,1093564062325853,1),
  (1603889219,939368193869164,0), (1607971619,2054627345500789,1), (1614265319,1845560990378164,0), (1622924100,2316504579248978,0), (1625985900,1782477312601103,0), (1635681600,364628186532728,0),
  (1651177019,731891097292414,1), (1655243100,112530533225228,1), (1658645100,2349624242075228,1), (1665635519,2753343045433039,0), (1680094019,234853520006164,0), (1683649800,657719004928103,1),
  (1696917600,2547250362016478,0), (1698805019,1048226338389289,0), (1699979400,121580814715478,0), (1703041200,2740290682489478,1), (1706953500,1000004047777853,1), (1712413019,435997845888664,0),
  (1714284119,227283311360164,1), (1715288400,2495823896551103,1), (1725340619,2811648210100789,0), (1728386100,540659801041478,1), (1730087100,1785316140843353,0), (1732995119,1040656129743289,1),
  (1736040600,1538617113893978,1), (1744902119,1718759995557664,0), (1747097100,233726662028978,0), (1764633719,1329161148670414,0), (1766318400,2380996933675478,0), (1768189500,29889088839728,0)
])

set_option maxRecDepth 4096 in
private def orb230 : Orbit := (2900518163668125, 54121567508453, [
  (83535419,395909007360589,1), (93555000,499174619076578,1), (476466419,1040468599286839,1), (690435900,2236416185887328,1), (869397419,1685028191213089,1), (972972000,621947874681578,1),
  (1014136200,2442061389025703,1), (1065862919,2007307987176214,0), (1173179700,1168288862123828,1), (1262328419,2329587783139339,1), (1768189500,54121567508453,0)
])

set_option maxRecDepth 4096 in
private def orb231 : Orbit := (2900518163668125, 62359022108828, [
  (28763219,895251616125589,0), (89812800,605630678160953,1), (157172400,1738213961117078,0), (225228719,1217531412088714,0), (243243000,2379704221653203,1), (248856300,2232376314927203,1),
  (295633800,1004643758877203,1), (589396500,1996037797887578,0), (618159719,1862091004014964,0), (716631300,1557123409099703,0), (814625219,2184370799978089,0), (931807800,1710589978605953,1),
  (1029105000,2057424425690078,0), (1169437500,1274744921208203,1), (1207556219,2828930391904339,0), (1221828300,2800202622100328,1), (1337836500,2655944046764453,0), (1390227300,1280883583988453,1),
  (1420164900,495134748116453,0), (1504364400,1185734310894578,1), (1534302000,399985475022578,1), (1600487219,572971820162464,1), (1768189500,62359022108828,0)
])

set_option maxRecDepth 4096 in
private def orb232 : Orbit := (2900518163668125, 76613822043203, [
  (84199500,767213384821328,0), (278793900,1460882278989578,1), (303474719,2129595972996214,1), (447192900,2842081404545828,0), (632431800,880778646255953,0), (669853800,2799110765084078,1),
  (696405719,2774155564922464,0), (785862000,2654852189748203,1), (892871219,195917197217464,1), (1089336719,518196993180589,0), (1764447300,174832426527203,0), (1768189500,76613822043203,0)
])

set_option maxRecDepth 4096 in
private def orb233 : Orbit := (2900518163668125, 96267248335703, [
  (158039219,2821287392790589,1), (164656800,1575684978375953,1), (290020500,1185879891830078,0), (354504719,243049025085589,1), (458419500,2567079017386328,1), (533263500,602706927706328,1),
  (538876800,455379020980328,0), (724115700,1394594426358578,0), (747435719,887608617011839,1), (943901219,1209888412974964,1), (1006651800,2680644278820953,1), (1221828300,2834110848327203,0),
  (1300414500,771520154163203,0), (1306027800,624192247437203,0), (1319125500,280427131743203,1), (1324738800,133099225017203,1), (1336832219,1854448004901214,0), (1427649300,332605765375328,0),
  (1511848800,1023205328153453,1), (1515591000,924986723669453,1), (1627857000,878946752817578,1), (1710185400,1618655617837703,0), (1727025300,1176671897659703,1), (1729763219,2499007596827464,1),
  (1768189500,96267248335703,1)
])

set_option maxRecDepth 4096 in
private def orb234 : Orbit := (2900518163668125, 112062779837453, [
  (41164200,1932176294181578,1), (65164619,1067219096184964,1), (82328400,851771644857578,0), (87941700,704443738131578,0), (166527900,1542371207635703,1), (209563200,412857256069703,0),
  (261630119,1389498892148089,0), (293762700,1103456818847828,0), (493970400,1649797806290078,0), (654561119,2034058484074339,0), (851026619,2356338280037464,0), (864448200,627710453378453,0),
  (1027233900,2156237485660703,0), (1135757700,2208416119292828,0), (1429520400,299291994635078,0), (1636888619,744939300221839,0), (1706443200,1732669753823453,1), (1768189500,112062779837453,1)
])

set_option maxRecDepth 4096 in
private def orb235 : Orbit := (2900518163668125, 188541297953453, [
  (12943919,36688049014339,1), (405874919,681247640940589,1), (406028700,1133895366111953,0), (420997500,741020948175953,1), (462161700,2561134462520078,1), (488357100,1873604231132078,0),
  (602340419,1003527436903714,0), (686693700,2469054520816328,1), (920581200,2131428067902578,0), (995271419,1648087028829964,1), (1175050800,1253599290326828,1), (1300414500,863794203780953,0),
  (1341578700,2683907718125078,1), (1365903000,2045486788979078,0), (1388202419,2292646620756214,1), (1584667919,2614926416719339,1), (1618501500,1216767313645328,1), (1680247800,2496678503327453,0),
  (1683990000,2398459898843453,1), (1758834000,434087809163453,0), (1768189500,188541297953453,0)
])

set_option maxRecDepth 4096 in
private def orb236 : Orbit := (2900518163668125, 267652404653078, [
  (141709619,2840394890574964,0), (381704400,1851427401957578,0), (505197000,1510731617653703,0), (516423600,1216075804201703,0), (534640619,584436318833089,1), (606236400,1759347460253828,0),
  (611849700,1612019553527828,0), (731106119,906716114796214,1), (769022100,387356328867953,1), (927571619,1228995910759339,1), (1257379200,2072419262046578,1), (1279832400,1483107635142578,0),
  (1320502619,1873555502685589,0), (1369645200,2026379291194703,0), (1418293800,749537432902703,1), (1420164900,700428130660703,0), (1513719900,1145481182228828,1), (1516968119,2195835298648714,1),
  (1640954700,706566793440953,0), (1768189500,267652404653078,1)
])

set_option maxRecDepth 4096 in
private def orb237 : Orbit := (2900518163668125, 269763328217828, [
  (75880919,1412427889489339,1), (468811919,2056987481415589,0), (720373500,1666309110724703,0), (785862000,2848001695922828,0), (918710100,2261759400408953,0), (976714200,739371030906953,0),
  (1058208419,123308705636839,1), (1178793000,1236602716107203,1), (1201246200,647291089203203,0), (1279832400,1485218558707328,1), (1309770000,699469722835328,1), (1451139419,767868297563089,0),
  (1524946500,852936292341578,0), (1592306100,1985519575297703,1), (1647604919,1090148093526214,0), (1676505600,2676119138075828,1), (1768189500,269763328217828,1)
])

set_option maxRecDepth 4096 in
private def orb238 : Orbit := (2900518163668125, 282137707735328, [
  (59875200,1611158199659453,1), (72972900,1267393083965453,0), (157172400,1957992646743578,0), (333582419,1533442042123714,0), (608107500,1724723461094078,1), (645529500,742537416254078,1),
  (726513419,2178001634049964,0), (806444100,2320173750778328,1), (823284000,1878190030600328,1), (860706000,896003985760328,0), (901870200,2716117500104453,1), (922978919,2500281430013089,0),
  (1029105000,2277203111316578,1), (1119444419,2822561225976214,0), (1156339800,1838288722528703,0), (1480040100,2043933925667078,0), (1512375419,566602654234339,1), (1702701000,2000963286205328,0),
  (1708840919,888882450197464,0), (1740123000,1018777241365328,1), (1768189500,282137707735328,1)
])

set_option maxRecDepth 4096 in
private def orb239 : Orbit := (2900518163668125, 316931551319828, [
  (41180519,435397836114964,1), (179625600,1403474863424078,0), (237646019,757677632078089,0), (282536100,1602981403782203,1), (312473700,817232567910203,1), (432224100,574755388090328,1),
  (434111519,1079957428041214,1), (505197000,1560010764320453,0), (757795500,731291288986703,0), (787733100,2846060616782828,1), (827042519,1724517019967464,1), (903741300,2701802041446953,1),
  (1208730600,498022103337203,0), (1268605800,1827042595261328,1), (1358418600,2370314251313453,1), (1416439019,2691356407856839,0), (1768189500,316931551319828,1)
])

set_option maxRecDepth 4096 in
private def orb240 : Orbit := (2900518163668125, 411158811822203, [
  (93741419,1632801030602464,1), (383575500,1945824506884703,1), (471517200,2538205465178828,0), (683137919,2599640418491839,1), (851350500,1270571601057203,0), (1076068919,343681846749964,0),
  (1103949000,441852125723453,1), (1195632900,936014479533578,0), (1468999919,988241438676214,0), (1478169000,2222064331995953,1), (1508106600,1436315496123953,1), (1689603300,2473749505986203,0),
  (1693345500,2375530901502203,0), (1768189500,411158811822203,1)
])

set_option maxRecDepth 4096 in
private def orb241 : Orbit := (3287253918823875, 14224563389651, [
  (16319,3114614527455238,1), (1036919,2974784038907488,0), (9185400,2642542772906651,0), (11226600,796904067871526,0), (11242919,1862327320284238,0), (19407719,743683411902238,0),
  (21448919,2322035519359363,1), (22469519,610040113113238,1), (24494400,1877806118725151,1), (28576800,3045947545177151,0), (30618000,1772005173850526,1), (36741600,2380824646111526,0),
  (40840319,522800737514863,1), (41860919,1526362916384113,1), (42865200,1703327367528401,1), (47968200,3163504150593401,0), (51046319,2983446104569738,1), (54108119,3278575056062113,0),
  (56133000,640368166975151,1), (62272919,1731158897398738,1), (65334719,2026287848891113,1), (69400800,1721270217828776,0), (71442000,304403763075026,1), (74520119,53193034825738,1),
  (75524400,1615469272954151,1), (81648000,2224288745215151,1), (85746719,2088159746478613,0), (86767319,3091721925347863,1), (90833400,136112201637026,0), (94932119,829685349548863,0),
  (109220519,587147511005863,1), (112266000,1266511770560651,0), (115344119,3178342581970363,0), (116364719,1037574925442863,0), (120430800,1458933372057776,1), (124513200,2484150715082651,1),
  (130653119,366264836618488,1), (131657400,2241612876539651,1), (133698600,110126004650276,1), (148003319,2562717200974738,0), (149023919,2708734879281238,0), (150028200,2495906375624276,0),
  (155131200,2955614574699401,0), (160250519,1456447672110238,0), (169435919,626745525461863,1), (171477119,204160464939238,0), (173518319,1925436655823488,1), (180646200,3110294318668151,1),
  (184728600,1848726326859026,0), (186769800,2004024789803651,1), (188811000,2016399169321151,1), (190868519,1549255518491488,0), (191889119,1409425029943738,1), (227593800,2537360547007901,1),
  (231676200,1847488888907276,0), (235758600,14224563389651,1)
])

set_option maxRecDepth 4096 in
private def orb242 : Orbit := (3287253918823875, 38574592417976, [
  (2533799,3148712817681238,1), (3350279,2808169893359638,1), (4030679,2762590928803513,0), (4558680,2572146302762651,0), (5171040,1775483749426001,0), (6259680,1057934729137901,1),
  (7432679,1105455271751638,1), (7620480,732694787486276,0), (11583119,2328126463944088,0), (14220360,2564020460212826,0), (16754159,1124181832754788,1), (16822199,2620326812283988,1),
  (20224199,105646654669363,1), (25939559,1723720520377663,1), (27692280,2188334298061526,0), (28508760,78007615147076,0), (28644840,2489485447585751,0), (30021959,2736563483885038,0),
  (31706640,1078806182590751,1), (33815880,367444352061401,0), (35652960,1407634694302451,0), (36689879,2432813714662138,0), (39071279,57964045595263,0), (45398999,3278643802614988,1),
  (46215479,3081024961720513,1), (46895879,2892521913737263,0), (47440199,1426817907821113,0), (47780399,2047186800965113,1), (49941360,1923027601206326,1), (50485680,1278404924208026,1),
  (53343360,2896478789916326,0), (58122479,1640234706566263,0), (59330880,3094757597718401,0), (59619359,1254112817688538,1), (60707999,3039199558951363,0), (61864679,2318556943783888,0),
  (62392680,1684078332723401,0), (69212999,2255076376859113,1), (71510040,2320575167171876,0), (72070679,2492416976004763,1), (73415160,3208725633074576,1), (76681080,913154488783151,0),
  (77513879,3128253843545638,0), (78942719,1388911058565838,0), (79418999,3143556826215613,0), (80235479,945000817341388,1), (80695440,2947956208709126,1), (80763480,2224219998662276,0),
  (81119999,957210205131988,1), (83280960,600618910102826,1), (83825280,2814477901647026,1), (84113759,184966427376538,1), (84521999,2587328466903988,0), (84641760,704151218732576,1),
  (85730400,1558767116142851,1), (90289080,2806022075643401,1), (90645599,1891269619044613,1), (90901440,151346437754126,1), (93503279,270597133637638,1), (96208560,2727568509502451,1),
  (96548760,2824913628373451,0), (97977600,3205178310946226,0), (100375319,1025104300751338,0), (100987679,1627241608072888,0), (102332160,1192526730356576,1), (102672360,1004023682373326,0),
  (107163000,1974546267930851,1), (109696799,3044768029734238,0), (111721680,2364256726868651,0), (116280360,181333684118201,1), (117437040,3027770956597001,0), (117641160,3143347661290451,1),
  (118746119,794940841725838,1), (121383360,1212738216901826,0), (122760479,1597955576548138,0), (124104960,276410166744326,1), (126366599,3142938107239738,1), (127183079,3088243349772388,1),
  (128595600,1246932752301851,1), (129071880,182653617933401,1), (132966479,2057663775623263,0), (134855280,837052054750526,0), (135671760,3157371958076951,1), (140178719,3003767585599588,0),
  (140842800,1035330862552601,1), (140978880,588327026448776,0), (145061280,2614012953463526,1), (146438399,1869820694547613,1), (148411559,2523724156184038,1), (154603199,1322873119874113,1),
  (155607480,3059078136776276,0), (157460879,988517385311263,1), (162275400,307717346923601,1), (165149399,1974177961811863,0), (165285479,2965530752890513,1), (166425840,609198479901626,1),
  (167666879,3163314585511888,1), (169011360,119874265847951,1), (169027679,356599071284263,0), (169844159,301904313816913,1), (170048279,788464916445013,0), (174811079,1041108498260638,1),
  (175491479,1138453617131638,1), (175967759,2893099384781413,1), (178196760,1747723891375076,1), (178893479,1911027378340888,0), (179233679,1816775854349263,0), (180578160,3000836057180576,0),
  (181734840,130309992574376,0), (183043919,561065068845088,1), (183980160,2259198244765076,0), (186105719,3142979355171463,0), (188062560,2426871087227201,0), (189303599,1856827596054238,1),
  (190443960,1393197918198701,1), (197808599,2930717498514613,0), (200105640,2957236993347251,1), (200513880,2902542235879901,1), (205088879,84775201216513,0), (205412760,245267978291951,0),
  (209291040,583212282914876,1), (209835360,1224906356760701,1), (211876560,808508485996826,1), (212420880,735582142707026,1), (213117599,1119108337152613,0), (214598160,2444813937527576,0),
  (218832959,1593789535443913,1), (218900999,3089934514973113,1), (219905280,161617172753651,1), (221946480,316915635698276,0), (222915359,2892480665805538,0), (231080159,3060153508267663,1),
  (231148199,2412437236389988,1), (231964679,2357742478922638,1), (232628760,172052899480076,0), (235758600,38574592417976,1)
])

set_option maxRecDepth 4096 in
private def orb243 : Orbit := (3287253918823875, 46631688414926, [
  (764759,1175026783261138,1), (11923319,1428000348530563,1), (14032559,1501091683547263,1), (15053159,3076350196125013,0), (17350200,1438130665157801,1), (22741679,2061073604645863,0),
  (23149919,175713141359563,1), (25583040,478043806326701,0), (27147960,2698089987629651,0), (29273519,1051819211198563,0), (33423959,2989110820526638,1), (35312760,2032967088564026,1),
  (40091879,1541968383886738,1), (40824000,1866284196463301,0), (42133079,2548624157635363,1), (42933240,583226032225451,1), (44174279,3126507681102613,1), (47559960,1678441115387651,0),
  (50621760,2125774934945276,0), (51726719,1834498715680438,0), (52662960,2138149314462776,1), (54159840,1365905536707326,0), (56201040,2807520750496076,0), (56745360,590733155799401,1),
  (56897759,1488098585053888,1), (62545079,2324647888368613,1), (64297800,436424643216176,0), (64365840,2999942351993201,1), (65318400,2729397167808926,1), (66015119,19795959439063,1),
  (66407040,868455480103826,0), (77241719,2054762671091938,1), (86342760,1198933909084526,1), (89880840,1868305345117826,0), (94183679,562536245076613,1), (100783559,2049895415148388,0),
  (101804159,3053457594017638,0), (105121800,1541456734128926,1), (106430879,2743520635035988,0), (107231040,830094903599576,0), (108183600,3275107304530676,0), (108880319,2007740028925438,1),
  (116960760,2385018185836901,1), (119086319,895283310302188,0), (119154359,1105111538987263,0), (120498840,338832036754826,1), (123236759,2832574919630263,1), (124513200,1230241089263801,0),
  (128663640,102481387970576,1), (129207960,1030023628670651,0), (129616200,2690417872328801,0), (129904679,1385432482990363,1), (130925279,1960222411578238,0), (136436519,1233722590105813,0),
  (139822200,465504435082301,0), (142628159,3034277305765513,0), (150640560,1445802780458651,1), (151048800,1248183939564176,1), (155743560,762118312116776,1), (157869119,1584536249426938,1),
  (162972119,885383806688188,1), (163908360,954539913613901,1), (164060759,2670470547951013,1), (165081359,529702891423513,1), (170728679,2366720778728113,1), (172225559,1980598889850388,0),
  (173178119,1059243838909063,0), (179301719,1792425825320938,0), (179693640,1555233543325076,0), (179914079,965322298371238,1), (182755440,1573795112601326,1), (183384119,89711203712938,0),
  (185340960,1656167232256151,1), (190120079,3283043581998988,0), (190852200,203167589311301,0), (192569519,1546794391898563,0), (196719959,2054845166955388,1), (197043840,517023101806826,0),
  (198608760,2451221116255526,0), (211552679,3062160907611613,1), (212284800,904794907953551,1), (212573279,778469167656988,0), (213593879,495714595682113,1), (214938360,1406823484978526,0),
  (215635079,644825868867988,1), (219429000,2377346070536051,1), (222082560,2736450564133901,0), (222558840,3244336347463826,0), (231676200,2022820097359676,1), (235758600,46631688414926,1)
])

set_option maxRecDepth 4096 in
private def orb244 : Orbit := (3792985290950625, 44067646242568, [
  (4438919,2951700024411959,0), (36401400,3439756031735818,0), (47304119,3067638441737459,1), (85050000,493670102045068,1), (87771600,2199398995586818,1), (90169319,2853752051154209,1),
  (111601919,2252071643999459,0), (172481400,2312101036730818,1), (204800400,1994809254230818,1), (218764919,2706830091267584,1), (240197519,1940237280158459,1), (243923400,994467586953943,1),
  (268758000,1840811687594443,0), (271479600,248292502048693,0), (274541400,3445308637929568,0), (279304200,1895243092882318,1), (297675000,1287851433642568,0), (325927919,1842289306900709,0),
  (345303000,464399935109443,1), (366395400,2552211593137693,0), (403817400,3495440739564568,0), (409260600,2289351215925568,1), (411658319,1249604121779834,0), (413343000,3198820516694443,0),
  (422528400,2070562667302693,0), (472537800,636990800200318,1), (475956119,928774535904959,0), (496692000,3283220130839443,0), (500094000,2529414178565068,1), (526289400,3568973110158943,0),
  (540253919,2257068989573834,1), (554866200,1194900805959193,0), (555206400,1037064008754568,1), (561686519,830826562647209,0), (570175200,2172952725515443,1), (585824400,1344043808323318,0),
  (590247000,3744800351431318,1), (592968600,1657543954022443,0), (600793200,2479932525084193,1), (607257000,3274018669146943,1), (631411200,2127262708835443,0), (647416919,238141377526334,1),
  (690282119,683904602760584,0), (728028000,2652523390175068,1), (744017400,2820164503458943,0), (749120400,452612545389568,0), (754579919,33250208976959,1), (756945000,3253949963903818,0),
  (763408800,1079612836787818,0), (786542400,1395841691816443,1), (789264000,1452446545814443,1), (797445119,3612349109344334,1), (821583000,3114103610766943,1), (861742919,2631869907651959,0),
  (867510000,1760536866621943,1), (876355200,625203410480443,1), (876695400,962103825138943,1), (881118000,1713736328703193,0), (883175519,3019663924223459,0), (903231000,1843825959528193,0),
  (907313400,2753295260297068,1), (914457600,1747496174361193,0), (968905919,942767103513209,0), (973652400,2319002133000193,0), (1001889000,2741365089275068,0), (1004270400,976857893025193,1),
  (1011771119,234143501066834,1), (1038970800,1698569781499693,0), (1046795400,2356045948607068,0), (1076068919,902788338918209,1), (1118934119,2008201179969959,1), (1139670000,1649088128018818,1),
  (1142051400,874055355495193,0), (1143072000,730369771790068,1), (1169267400,1769928703383943,0), (1173690000,542612359495693,0), (1178793000,1308396076559443,1), (1188999000,3664525530458818,1),
  (1197844200,2364279670362943,1), (1204664519,3724289650210334,1), (1268605800,537757795223443,1), (1290394919,987743213682584,1), (1333260119,608944419144959,0), (1353996000,2643559897319443,1),
  (1366243200,919332892857943,0), (1376125319,65233220652959,0), (1397557919,1442501660950709,0), (1401624000,665721571105693,0), (1440423119,2712826905956834,0), (1458437400,1352610686450818,0),
  (1461159000,3058339579992568,1), (1462860000,3258630017695693,1), (1490756400,1859880923722693,1), (1500282000,408873873171943,0), (1504720919,577960876583834,1), (1524096000,1728728365426318,0),
  (1560497400,1826168671832068,1), (1565260200,111190722830443,0), (1569018719,3390466965842084,1), (1583631000,2142397526860693,1), (1585332000,3332162388290068,0), (1611883919,2846755767350084,0),
  (1631259000,1813683240190693,0), (1697614319,3573369813864209,1), (1706103000,3700141533044443,1), (1719046919,992740559256959,1), (1727875800,2833681133393443,0), (1751009400,3314822392376443,0),
  (1753731000,1887215610785068,0), (1761912119,2757803016126209,0), (1785029400,3692558259442693,0), (1786050000,745361808513193,0), (1814967000,2171350402013818,1), (1815647400,2680238827376443,1),
  (1826209919,2766798238160084,0), (1847642519,1835293023096584,0), (1851368400,1774053496556443,1), (1905120000,88488495792568,0), (1911583800,387837427992193,0), (1928934000,1573255392001318,1),
  (1933372919,2561907069610709,1), (1965335400,2660170122133318,1), (1966356000,2516484538428193,0), (2003437800,3782462886014068,0), (2013984000,3507069483393193,0), (2019103319,649922652854834,1),
  (2020788000,1669632770935693,1), (2024870400,1589627647978318,0), (2029973400,706287325498318,0), (2040535919,1367541477335084,1), (2083401119,823830278843084,1), (2137136400,626329796308318,1),
  (2138157000,2626505464010068,0), (2147698919,3471423964146959,1), (2211996719,1336557934773959,0), (2238856200,1917374194711693,1), (2254861919,3431445199551959,1), (2256206400,2772967350812068,1),
  (2274237000,674288449233193,1), (2318463000,2913416558335693,1), (2340592319,1189635974887334,0), (2342277000,770110567548193,1), (2349081000,2560746742086943,0), (2362024919,423043163778209,0),
  (2370853800,1199549130572818,0), (2404890119,538981581103709,0), (2425626000,2503634221236943,1), (2427327000,3693399082666318,0), (2469187919,3516400074316334,0), (2490620519,2419982455298459,0),
  (2519181000,2965214441828818,1), (2521902600,3021819295826818,0), (2529727200,2359996231299193,1), (2560345200,1347676799232943,0), (2571912000,1588247428724443,1), (2576350919,178173230633834,1),
  (2619216119,1448498475639959,0), (2656962000,2532587096390068,0), (2683513919,3106617737217584,0), (2687580000,1520267664323818,0), (2718198000,178123424348818,0), (2722960800,2421043170252193,0),
  (2726379119,1408519711044959,1), (2746094400,2077622409463318,1), (2749496400,1653641265097693,0), (2779434000,132433407668818,0), (2790676919,1582427337033209,1), (2812109519,2959695777330959,0),
  (2840670000,911305410760693,1), (2854974719,437035731386459,0), (2897839919,3521397419890709,1), (2940705119,1493474585809334,0), (2981172600,205458111411193,0), (2983570319,1114675791271709,1),
  (3047868119,1948233033077459,0), (3065542200,805821757668568,0), (3100923000,1706597263596943,1), (3112165919,1297578639293834,1), (3117933000,2884939620856318,1), (3133598519,2509934675637209,1),
  (3137324400,1639125166048318,0), (3142087200,89059621001068,0), (3153654000,1978754290036318,1), (3162159000,1990732054825693,1), (3176463719,482011841555834,1), (3219328919,103213047018209,0),
  (3220673400,3207736415782693,0), (3262194119,3352487139476834,1), (3289393800,2163322919916568,0), (3313548000,2335866191240068,1), (3326491919,2207095533830084,1), (3358454400,1950547050572068,0),
  (3361176000,3326451136205068,1), (3369357119,1498471931383709,0), (3423092400,3459824736978943,1), (3429216000,2927536042656943,0), (3433654919,2167116769235084,0), (3448267200,1179908769236068,1),
  (3455087519,2884735593715334,0), (3458813400,1564164982432693,1), (3475143000,3552918145964443,1), (3479225400,2978175811143943,0), (3483648000,1091209851438193,1), (3489431400,3355356417590818,1),
  (3497952719,2341024395223334,0), (3512565000,703162001440693,1), (3514266000,2717488882641943,0), (3519028800,2156897761320943,0), (3536379000,44067646242568,1)
])

set_option maxRecDepth 4096 in
private def orb245 : Orbit := (5478756531373125, 11609648029999, [
  (2397719,5196401131499087,1), (52390800,5125115743978249,1), (56133000,2359648161475624,0), (58530719,3631042122535337,1), (69757319,2222219014467962,0), (71101800,2255290894211374,1),
  (80983919,813395906400587,0), (82328400,4916401209449749,1), (104781600,4759865308553374,1), (108523800,1994397726050749,0), (114663719,2065683113571587,0), (137116919,4726793428809962,1),
  (145945800,1733504557890124,1), (159570119,1909147212675212,1), (160914600,1629147290625874,1), (170796719,500324104607837,1), (202078800,4081543071335749,1), (220789800,1211718221568874,1),
  (226929719,4413721627017212,0), (283062719,2848362618053462,0), (303118200,637753251615499,1), (306860400,3351042200485999,1), (314344800,3298863566853874,0), (316742519,4100649825224462,0),
  (327969119,2691826717157087,1), (372875519,2535290816260712,0), (389188800,2777077230532624,1), (392931000,11609648029999,1)
])

set_option maxRecDepth 4096 in
private def orb246 : Orbit := (5478756531373125, 17796837788749, [
  (12603719,4373504893585337,1), (23830319,2964681785517962,1), (33679800,2522371252130749,0), (44906400,5183481567369124,1), (57510119,4216968992688962,1), (68736719,2808145884621587,0),
  (79963319,1399322776554212,1), (91189919,5469256199859962,1), (134719200,4557337963783624,0), (138461400,1791870381280999,1), (145945800,1739691747648874,1), (157172400,4400802062887249,1),
  (169776119,1086250974761462,0), (181002719,5156184398067212,0), (190852200,1426619945856124,1), (214682519,929715073865087,0), (224532000,3931194360198124,1), (225909119,4999648497170837,0),
  (237135719,3590825389103462,0), (282042119,3434289488207087,0), (325571400,487404540477874,0), (333055800,435225906845749,0), (338175119,1868930479243337,0), (370477800,174332738685124,0),
  (381704400,2835443053923499,0), (383081519,1712394578346962,1), (385446600,69975471420874,0), (392931000,17796837788749,0)
])

set_option maxRecDepth 4096 in
private def orb247 : Orbit := (5478756531373125, 29964977647624, [
  (10222319,2920752738230837,1), (18711000,2638896659253874,0), (21448919,1511929630163462,0), (29937600,5300006974492249,0), (37422000,5247828340860124,1), (55128719,2764216837334462,1),
  (56133000,2378003491093249,0), (74844000,4986935172699499,1), (77581919,5425327152572837,0), (112266000,4726042004538874,0), (122488319,5268791251676462,0), (133714919,3859968143609087,1),
  (142203600,4517327470010374,0), (160914600,1647502620243499,1), (164656800,4360791569113999,1), (189847919,2294609134645337,0), (228274200,1177894917554374,1), (245980919,729250125681587,0),
  (254469600,3734647965528499,0), (290887319,572714224785212,1), (302113919,4642647648090962,1), (329313600,3212861629207249,1), (336798000,3160682995575124,1), (347020319,4486111747194587,1),
  (355509000,290858145808249,1), (358246919,3077288639127212,1), (380700119,259642422992462,0), (385446600,82143611279749,1), (392931000,29964977647624,0)
])

set_option maxRecDepth 4096 in
private def orb248 : Orbit := (5478756531373125, 69150512786374, [
  (29953919,2947357654193462,0), (63633719,4199644861364462,0), (71101800,2312831758967749,1), (74860319,2790821753297087,1), (78586200,2260653125335624,1), (86086919,1381998645229712,0),
  (119766719,2634285852400712,0), (123492600,1947581323542874,1), (134719200,4608691638781249,1), (142219919,5295396167639087,0), (168399000,1634509521750124,1), (187110000,4243441203356374,1),
  (198352919,3730037158675337,1), (232032719,4982324365846337,1), (235758600,1164901819060999,0), (243243000,1112723185428874,1), (355509000,330043680946999,0), (355525319,442783239851462,0),
  (359251200,3043332629817499,0), (366751919,4512716663157212,1), (389205119,1695070447022462,0), (392931000,69150512786374,1)
])

set_option maxRecDepth 4096 in
private def orb249 : Orbit := (5478756531373125, 230636165489749, [
  (3742200,2943925114360249,0), (37422000,5448499528702249,0), (38118719,3486880601156462,1), (49345319,2078057493089087,1), (59875200,5291963627805874,1), (82328400,5135427726909499,1),
  (105478319,512698484125337,0), (116008200,2161245609878374,1), (119750400,4874534558748874,0), (150384719,356162583228962,1), (175883400,1743816540821374,0), (184064519,1608449790399962,1),
  (206517719,4269560105638337,1), (217744319,2860736997570962,1), (224532000,4144033687899124,0), (232016400,4091855054266999,1), (240197519,43090781436212,1), (262650719,2704201096674587,1),
  (273877319,1295377988607212,0), (280665000,1013315669971624,1), (288149400,961137036339499,0), (296330519,3956488303845587,0), (306860400,3570068717945749,1), (325571400,700243868178874,1),
  (330010319,5208775511016587,1), (386143319,3643416502052837,1), (392931000,230636165489749,0)
])

set_option maxRecDepth 4096 in
private def orb250 : Orbit := (5478756531373125, 342418060464499, [
  (18711000,2951349742070749,1), (26195400,2899171108438624,1), (52390800,5455924156412749,1), (76561319,1757561063585837,0), (86070600,2481742039381624,1), (87787919,348737955518462,0),
  (93555000,2429563405749499,0), (104781600,5090673720987874,1), (132694319,192202054622087,1), (166374119,1444489261793087,1), (200053919,2696776468964087,1), (217047600,4307994216505999,1),
  (244960319,2540240568067712,1), (256186919,1131417460000337,0), (261954000,3994922414713249,0), (273180600,1177276198578499,1), (299376000,3734029246552624,0), (312319919,5044814982409712,1),
  (323546519,3635991874342337,0), (355509000,603311228625124,1), (362993400,551132594992999,1), (366735600,3264421543863499,0), (379679519,2070632865378587,1), (392931000,342418060464499,1)
])

set_option maxRecDepth 4096 in
private def orb251 : Orbit := (5478756531373125, 558969702020749, [
  (26195400,3115722749994874,1), (40840319,826389004893962,0), (48648600,2959186849098499,1), (52066919,4896322428199712,0), (86070600,2698293680937874,0), (93555000,2646115047305749,0),
  (96973319,4739786527303337,0), (108199919,3330963419235962,1), (112266000,5255046728911999,0), (142203600,5046332194383499,1), (168399000,2124328710984499,1), (198336600,1915614176455999,0),
  (220465919,200245401308462,0), (261954000,4211474056269499,1), (265372319,43709500412087,1), (273180600,1393827840134749,0), (276598919,4113642923717837,1), (287825519,2704819815650462,1),
  (299376000,3950580888108874,0), (332731919,2548283914754087,1), (336798000,3689687719948249,0), (377638319,2391748013857712,0), (392931000,558969702020749,0)
])

set_option maxRecDepth 4096 in
private def orb252 : Orbit := (5478756531373125, 560413379631124, [
  (78586200,2751915992180374,1), (99354719,3340862922849962,1), (104781600,5308669040154499,0), (133034519,4593150130020962,1), (138461400,2334486923123374,0), (145945800,2282308289491249,0),
  (198336600,1917057854066374,0), (222847319,4280078328228212,1), (235758600,1656164685905749,1), (245300519,1462432112093462,0), (254469600,4265096367511999,0), (290206919,1305896211197087,0),
  (301433519,5375829634502837,0), (329313600,3743310031190749,0), (368793119,2401647517471712,1), (392931000,560413379631124,0)
])

set_option maxRecDepth 4096 in
private def orb253 : Orbit := (5478756531373125, 561650817582874, [
  (22809719,365443367867087,0), (34036319,4435376791172837,1), (56133000,2909689331028499,0), (56489519,1617730575038087,1), (63617400,2857510697396374,0), (90169319,2870017782209087,0),
  (116008200,2492260261971499,0), (119750400,5205549210841999,0), (168755519,3965769088483712,1), (228274200,1709580757489624,1), (306860400,3901083370038874,1), (359607719,1930802376830837,0),
  (370834319,521979268763462,0), (392931000,561650817582874,0)
])

set_option maxRecDepth 4096 in
private def orb254 : Orbit := (5478756531373125, 811613283836374, [
  (11226600,3472723599074749,0), (42201119,135898627817462,0), (64654319,2797008943055837,0), (75880919,1388185834988462,1), (98334119,4049296150226837,1), (130977000,2637865460960749,0),
  (132013919,5301583357397837,1), (154467119,2483937141263087,0), (176920319,5145047456501462,1), (183367800,2272615025535874,0), (205821000,2116079124639499,0), (221826719,4988511555605087,0),
  (239500800,4620653538981499,1), (246985200,4568474905349374,1), (291891600,4255403103556624,1), (295633800,1489935521053999,1), (392931000,811613283836374,1)
])

set_option maxRecDepth 4096 in
private def orb255 : Orbit := (5478756531373125, 1974392479164124, [
  (6820319,3136066941835337,1), (51726719,2979531040938962,0), (119086319,5348923907837,0), (198336600,3331036953599374,1), (231352319,2353387437353462,0), (243243000,3017965151806624,1),
  (306860400,5313825031620124,0), (325571400,2444000181853249,1), (332391719,631492527493337,0), (344282400,5052931863459499,0), (377298119,474956626596962,1), (392931000,1974392479164124,0)
])

set_option maxRecDepth 4096 in
private def orb256 : Orbit := (9861761756471625, 11361409829918, [
  (5119319,548114493111259,1), (8573040,4296485292944993,0), (9882119,8813168812508134,0), (16413959,4320279097294234,1), (19475759,6233976889675609,1), (21432600,3649428987974918,1),
  (22537559,4288724429524609,1), (23490119,4741172992616134,1), (26551919,4511009533590634,0), (27300359,9123600746670484,1), (34292160,7718867436099968,0), (42865200,3857318563868918,1),
  (47712359,5588240518520734,1), (53835959,8129319352439359,0), (56897759,181255388349109,0), (57918359,9823371908385109,1), (58938959,5744776419417109,0), (60231719,4980617236279759,0),
  (67103759,4845159028494859,1), (71118119,8926394385093259,1), (72870840,4062609520064243,0), (74179919,6981141924942259,1), (77241719,9752384217886384,1), (81392159,6057848221209859,1),
  (83773559,5259494502672484,1), (84045719,9002703058784509,0), (84590039,3197180412285934,0), (85730400,842919713405918,1), (90016920,3199867780104143,1), (96837239,3134071076746684,0),
  (98589960,3626041410686843,0), (100035119,702175518104134,1), (107163000,8768709794364668,1), (111601919,928420423615759,0), (115736040,2334527420445368,1), (119154359,1789924725624109,1),
  (126638759,8468789830536109,1), (128595600,6403965868570418,0), (133714919,1171783220793259,1), (137168640,2542416996339368,0), (141539519,7920357330320509,1), (145826039,9741989739091684,1),
  (150028200,2324132941650668,0), (152085719,7508702971705009,0), (154314720,8111259010599893,1), (155147519,3419589260147134,1), (162887760,1677076636680593,1), (164332919,4872960134477509,0),
  (165285479,1466458445036659,0), (171460800,1245705766700543,1), (174470879,3777373819929784,1), (178349159,8345252275019734,0), (179505839,349835685309184,1), (180033840,9389779902347993,1),
  (188606880,7243320031242443,0), (190188119,2024171729890384,1), (192893400,2311139843157293,0), (199713719,6548657360805634,0), (201466440,7453808226835118,1), (210123839,620834596742434,0),
  (212641319,2337243531683134,0), (214326000,2090257168769918,1), (215430959,4795455270766234,0), (218612520,588254982935768,1), (218764919,1019372113069384,1), (219445319,8447918377083259,0),
  (220193759,3198747833691484,0), (222643199,13211314501459,0), (229583279,2207065059159034,0), (231828599,6183076941926959,1), (235758600,6585869247477668,0), (237135719,495935859479134,1),
  (242646959,3511819635484234,0), (244331640,1009231374121118,1), (252904680,7438216508643068,0), (254894159,876076798256734,1), (255234359,9521230808499484,1), (257191200,362175069151043,1),
  (259248719,8028426911440009,0), (265764240,9792565955642618,1), (268570199,6851293435871959,0), (270135119,9830342808846634,0), (272856719,3098886590985259,0), (276326759,3981427338173359,1),
  (278623800,570064645045043,0), (279728759,5536061884888609,1), (282910320,5928418463712893,1), (284491559,1366720946125609,1), (285852359,8077140718807234,1), (286668839,6014826628420684,1),
  (289730639,4069574168269684,0), (289866719,5298020070903634,1), (300056400,6780765724878293,1), (301433519,1236542473601509,1), (303066479,5687359298455909,1), (304903559,3405399971633734,1),
  (308629440,775355601240368,0), (319123919,2288777211906259,0), (320620799,1652197881594334,0), (321489000,7417427551053668,1), (322185719,2058613752880759,1), (328309319,7172326088487634,1),
  (330062040,5270967679948118,1), (332867999,7591900049994334,0), (341236919,4247229010209259,1), (344979119,7586661562665259,0), (347208120,6123314941113518,1), (348040919,9500359355046634,1),
  (350150159,6673886081522734,1), (351238799,8783552797529584,0), (354028439,6954042033798934,0), (354164519,464587431368134,1), (355781160,117904817475593,1), (357226319,6237235476281884,0),
  (360424199,375161915388334,1), (364354200,3116711949746543,0), (371242559,4564260613447609,0), (374644559,9120300912132484,0), (381500280,9543098464569818,1), (381720719,108205301264134,0),
  (383081519,2530902571132009,0), (385786800,8898640779298418,0), (394359840,5465864157348743,1), (402881159,1614208536475609,0), (404922359,5033868316136734,0), (407219400,7820213604348293,1),
  (411505920,2459261165981768,0), (415400519,577813003953259,1), (415536599,3950120157994084,0), (416761319,3000510273821134,1), (421524119,1403802836746384,1), (428652000,8885647680805043,0),
  (431662079,5024711275293784,1), (433499159,6172929950722609,1), (436697039,7599984644612434,0), (442820639,2851935223747684,1), (445798080,7594133690563568,1), (450084600,8664765006417668,0),
  (452142119,8963930002963009,1), (456904919,3937044563637259,0), (458657640,1801810382216993,0), (468811919,7663176476015134,0), (471517200,3298615328653793,0), (475803720,8228196897040268,1),
  (475956119,6125659820965759,0), (479698319,9465092373421759,1), (481059119,3741116887943509,1), (492949800,6936682906798793,1), (493646519,2890172056456759,0), (500994839,8769363509016184,0),
  (501522840,6505312036818743,1), (504941159,1088297406981859,1), (508002959,2144450698800484,0), (510095880,4787624415994568,0), (513378119,72938319639259,0), (515079119,5995522596373384,0),
  (522955440,7570746113275493,0), (530047919,9491491049725759,1), (530796359,4242320506333984,1), (531476759,4810510765845859,0), (534674639,9238971211705309,1), (535815000,3493511806054418,1),
  (539641559,6912299126893234,1), (540101520,6279232123034018,1), (543996119,8061837736137259,0), (550119719,2456243814709759,1), (553317599,1739437257192709,0), (557247600,4130173632229793,1),
  (557944319,5345867671704634,1), (562094759,7225370928685984,0), (565292639,6508564371168934,1), (574393680,6268837644239318,0), (576383159,5436654369431359,0), (577675919,8531445438826384,0),
  (578680200,2194201956716918,0), (579376919,4163495708807509,0), (600112800,9691219787394293,0), (604399320,3472722848465018,1), (604551719,5463011797803634,1), (608293919,8802444350259634,1),
  (611219639,5199973737193309,0), (611355719,9001053141515509,0), (614417519,1481761427706634,1), (621545400,5611386860474543,1), (624555479,1672491864003034,0), (625984319,9854679088564384,1),
  (630118440,2178610238524868,1), (640272719,9781051530435259,1), (642978000,4532959685524418,0), (643674719,7047963574336759,1), (651551040,2815272064700243,0), (654356999,3148260365260084,1),
  (658643519,682170271217509,0), (662113559,3279800019531109,0), (662453759,3349509024146359,1), (663270239,2144739434322559,1), (664410600,5598393761981168,1), (665515559,6120751317090484,1),
  (677270160,1521159454760093,1), (679667879,959727603795034,0), (685843200,5377511087593793,1), (687220319,1821231905803384,0), (690282119,7593879950717134,0), (694416240,8376318219864743,0),
  (702989280,4514769347633693,0), (704570519,1088668638367384,0), (704978759,7346639847957484,0), (706407599,3094431814358959,0), (707275800,11361409829918,0)
])

set_option maxRecDepth 4096 in
private def orb257 : Orbit := (16436269594119375, 19207359083102, [
  (356519,13945436444595751,1), (1717319,10906701314415001,1), (10222319,5849704884930001,0), (16686119,8923913236394251,0), (23830319,4761790685683126,0), (28593119,557801484271126,1),
  (39463200,283812841098977,1), (61236000,5235008325709352,1), (61252319,16241090084750626,0), (85066319,12372034088945626,1), (91854000,2840565889073102,0), (93571319,12317380579410001,1),
  (101379600,8177842014629477,1), (103420800,11210183715392852,0), (114987600,999670696186352,0), (131317200,246689702546477,0), (151405319,7515090128326876,0), (168755519,16293474958041376,0),
  (198336600,13220401668010727,1), (204136319,1602199115548126,1), (209239319,12717485517142501,0), (210600119,3247166632741126,0), (212301119,11954605019888626,1), (214326000,1123620731019977,0),
  (216043319,3240773203323751,1), (217404119,1631278907414251,1), (222150600,11913873430621352,1), (224548319,3186119693788126,1), (238480200,1156206597082727,0), (242919119,38077544536126,1),
  (275578319,714337385167501,1), (278640119,7097661059269876,1), (291227519,7931487999090751,0), (298015200,8966502469211477,1), (298695600,10215489841844477,1), (302794319,8543194826572501,1),
  (307557119,10770789379381126,1), (308901600,11084790002948852,1), (317746800,8026874584515977,1), (317763119,6560406748551751,1), (331695000,43956118118102,0), (333736200,13080983658780227,0),
  (336814319,4751478702751876,1), (338175119,12432049829605501,0), (348024600,6437179295834477,0), (354828600,11780848850808227,1), (378982800,6811091796921602,1), (381364200,7609445515458977,0),
  (385803119,3979317420859876,0), (390565919,5492291556532876,1), (405178200,16307603117968352,1), (411982200,8073484747365227,0), (420487200,8678798145429602,1), (424569600,11884999878413852,1),
  (424909800,13224113981865977,1), (430369319,577188012181876,0), (431730119,8257759139035501,0), (486145800,12722951611407227,1), (505553519,4553282390813251,0), (512341200,5783193338334602,0),
  (519145200,8983001641901477,1), (520506000,12195596804303102,0), (522547200,15227938505066477,1), (527650200,8159074205694602,1), (536171519,1212199921088251,0), (552144600,12389255843751977,0),
  (562350600,7541592667771352,1), (569154600,15743743891287602,0), (579360600,1606015292543852,1), (592304519,1994879425570126,0), (593308800,1483921414637852,1), (595690200,9428479304531477,0),
  (597051000,492527375627477,1), (600129119,10605797652481126,0), (604891919,6401808451069126,0), (612716519,5697918132001,1), (626988600,8997644657663852,0), (640953119,3768952969062376,0),
  (643334519,4525440036898876,1), (646056119,9167276033571751,0), (650802600,1974153083189477,0), (659307600,9011050235474477,0), (659664119,9508602668596126,1), (669513600,13453452482256977,0),
  (671911319,13603284850936876,0), (686523600,8232495524165102,1), (704230319,7535714094189376,0), (726667200,7602227127407102,1), (727363919,10188368583424126,1), (728044319,14385964355418751,0),
  (734151600,5619439049386352,1), (736209119,8302100665639876,0), (739951319,16024538443194376,1), (744357600,10061841296168852,1), (748116119,7082193084873001,0), (751858319,14804630862427501,1),
  (760347000,15115950370433102,1), (773971319,1513516062339376,0), (778734119,9458073952233001,1), (789604200,4506569851445852,0), (802548119,3445156705021126,1), (811733519,6873478550344501,1),
  (819217919,5882084511334126,0), (838609319,1526921640150001,0), (841314600,14389780532414477,0), (844036200,805599177420227,0), (851520600,15259080693518852,1), (853221600,4089140782388852,1),
  (857304000,5151481263966227,0), (881458200,7327928381435852,1), (882138600,11435397422611352,0), (890643600,10611469986404477,1), (896767200,14706152168745227,1), (901546319,11413019676339376,0),
  (917179200,5725446233919602,1), (949158000,826635622599977,1), (950535119,5638515474498001,1), (954277319,13360953252052501,0), (1009713600,2649587965186352,0), (1025703000,9847558290857477,0),
  (1026059519,14214579199101376,1), (1042032600,12667679382895727,0), (1048852919,7264921422414751,1), (1052935319,8153401871771251,1), (1054960200,9957484028904602,1), (1081852319,10397289357611251,0),
  (1088316119,9183775206261751,1), (1095460319,10023995575500001,1), (1098862319,6714880252861876,1), (1115175600,436636428140102,1), (1128119519,1410189993368251,0), (1129123800,11748469224404102,1),
  (1140706919,2244016933189126,1), (1156015919,10578161538225376,0), (1170628200,9328453070098352,1), (1178793000,19207359083102,1)
])

set_option maxRecDepth 4096 in
private def orb258 : Orbit := (16436269594119375, 110227795089602, [
  (6139919,9532663962102376,1), (31654919,1507878845003626,0), (45927000,15813315402797102,0), (56133000,1675586804053352,0), (57169919,5631640819210501,1), (66339000,2544886965157727,1),
  (86751000,2854246453095227,1), (107163000,6736708026710852,0), (138817919,4821118960814251,1), (143920919,3073237853967376,0), (164332919,1084056346529251,0), (179641919,13705923454379251,0),
  (193914000,13053828770394602,0), (214326000,4073122835568977,0), (220465919,1866735851011126,1), (266392919,13291381740543001,0), (280665000,7937022839908352,1), (312319919,5421276367413001,1),
  (321489000,4982639730105227,1), (331695000,12998144062565852,0), (358246919,13272820171266751,1), (367416000,10681041497913977,0), (378658919,14856740749506751,1), (393967919,10327717846101751,1),
  (399070919,15011420493475501,0), (428652000,15896842464540227,0), (454167000,6993476401698977,0), (485821919,13167637945368001,1), (501130919,5780133373420501,1), (535815000,15377118524805227,0),
  (541954919,13950317449849876,0), (581742000,11785454869850852,1), (602154000,12809434774923977,0), (632772000,16131955675372727,0), (654220919,15515676458813626,1), (715456919,3116548182278626,1),
  (720559919,2083287492567376,1), (761383919,11682712403268001,1), (806274000,1610621311586477,0), (807310919,3097986613002376,1), (826686000,2634601216659602,0), (847098000,1514719870325852,1),
  (867510000,15401867283840227,0), (882819000,4199960225623352,1), (909370919,7444487418524251,0), (914473919,3552745060270501,0), (923643000,530956698684602,0), (944055000,7986520357978352,1),
  (955297919,1718243296801126,0), (996121919,7029945704688001,1), (1010394000,11850420362317727,0), (1062460919,13606928418239251,1), (1097145000,14594439020323352,1), (1103284919,5340842900549251,0),
  (1148175000,6792392734539602,1), (1178793000,110227795089602,1)
])

set_option maxRecDepth 4096 in
private def orb259 : Orbit := (16436269594119375, 182686661819852, [
  (45262919,2838262136240626,1), (51726719,910127567755501,0), (62953319,7641171306299626,1), (67035719,13531994675605501,1), (80287200,6782974456795727,0), (94915800,6480627117251477,0),
  (105121800,11637649781169602,0), (113983319,1596286912000876,1), (122472000,12758149846479227,0), (130636800,12024349141091477,1), (147322919,12187105861711876,1), (158889719,12084192272058001,0),
  (190528319,5392127828994001,0), (199713719,5247347588639251,0), (210940319,11978391327183376,1), (214326000,2001720450892352,1), (219429000,8510644077097352,0), (221146319,4194906610675876,0),
  (229635000,3662980901116727,1), (238480200,14897473825396352,1), (239841000,8820003565034852,0), (254485919,15500345977522501,1), (277279319,4977586115157751,1), (284407200,7018087667628227,0),
  (297691319,5132265859126501,1), (318103319,15291631442994001,1), (321489000,10772061933920477,0), (332391719,4823525090164876,1), (336133919,12545962867719376,0), (352803719,13553649839761126,1),
  (355849200,10959327543951977,1), (388524719,5606204594646751,0), (404854319,2013922220716501,0), (411982200,12524686552915727,1), (414039719,15446929905938626,1), (426610800,2217653373472727,1),
  (428652000,962272571422352,1), (439554719,15997589794467376,1), (459966719,2574481612859251,0), (478321200,9957002803034477,0), (484785000,2527631580386102,0), (492949800,13227757549168352,0),
  (495687719,343999704829876,1), (519145200,6287999276095727,0), (537532319,7307063059327126,0), (551124000,11393874504674852,1), (600112800,4132588603805852,1), (601489919,7410595367956876,1),
  (602850719,2942619403504876,0), (605896200,1171193345609477,0), (628365719,4922520126304876,0), (649798319,8872422068290876,0), (653880719,470837094884251,0), (657622919,8193274872438751,1),
  (666451800,10854970276687727,0), (692647200,3915212003615102,1), (708652919,3577631312411251,1), (723961919,11197155500311876,0), (733471200,3104690145218852,1), (753202800,7167405180472727,1),
  (775656000,1219040946410477,1), (831124919,13795775198986876,0), (834850800,15551047303578977,1), (840634200,8301929542568852,0), (872613000,7690841434062977,0), (880777800,11959383648624602,1),
  (882819000,9989382429438602,1), (897463919,3936488318418751,1), (917875919,12666613068015001,0), (927385200,6043605280625102,1), (938287919,12106672394848126,1), (940669319,5716955291328376,1),
  (952219800,5895937685049602,1), (971287319,14524419912909001,0), (987940800,1434973868990852,1), (998827200,12128706408355727,0), (1004626919,15110553022721251,0), (1009729919,5501847327382501,1),
  (1027420319,15307099417390876,1), (1028764800,4197554096272727,1), (1051218000,14685459456329852,0), (1069588800,1243170986469602,0), (1072326719,9358735183328626,1), (1076733000,6496713810624227,1),
  (1095784200,10739682307516352,0), (1119274319,281509088266501,0), (1135927800,10824034327893977,0), (1156339800,6131050895882102,1), (1164180719,10769414448323626,0), (1178793000,182686661819852,1)
])

set_option maxRecDepth 4096 in
private def orb260 : Orbit := (49308808782358125, 1, [
  (12943919,902563463088788,1), (26551919,38021577222416288,1), (68056319,24746755355359538,1), (87787919,42123684032467538,1), (118405919,33455431180458788,0), (126910919,1986352869163163,1),
  (135415919,2675193328970663,1), (210259919,43896313898349413,1), (211620719,11162574000365288,1), (218764919,40297431855343163,1), (225228719,22555252742810288,0), (251764319,13470602020037663,0),
  (260609519,3296180941090538,1), (298371719,45201398458128413,0), (302113919,2884526582475038,0), (303474719,13028011712628413,0), (313000319,2565680070240788,0), (319123919,40707848776006913,1),
  (361648919,44152051075044413,0), (365050919,1979134481111288,0), (378658919,13371813223556288,0), (395668919,29756522903019413,1), (456904919,3844572193374413,0), (485481719,327773534500913,1),
  (501130919,10856720586624413,0), (533109719,35914426630244663,0), (573253319,31790870895696413,0), (601489919,19842582512915663,1), (612716519,40818393233029913,0), (647416919,4696341983495663,1),
  (652519919,23975625271760663,1), (653880719,19112081642065913,0), (654561119,1673281067370413,1), (658643519,25672152703609913,1), (683137919,4588066162717538,0), (684498719,8299967538650288,1),
  (700147919,14541192087960038,1), (730765919,20879967995799413,1), (792001919,9975046046002538,1), (806970719,37942793672821538,1), (837588719,12123650809557788,0), (861742919,19053715818675038,1),
  (883855919,20415928763893163,1), (900865919,36800638443356288,1), (922978919,8148793868878163,1), (925360319,39299025667939538,1), (958699919,12328240550913788,1), (968905919,46599084624630038,0),
  (1004626919,29339918792596913,0), (1021636919,13566709700956913,1), (1079130719,32115492118372163,1), (1189695719,15344083078987163,1), (1196499719,46766757467092163,1), (1255694519,38869428459023663,0),
  (1277467319,8217677914858913,1), (1292776319,25322164002923288,0), (1339383719,48477515435386538,1), (1343125919,6160643559733163,0), (1360135919,3250601976534413,1), (1393475519,27732486893273663,0),
  (1395516719,5430142688883413,1), (1449948719,23130661390374038,0), (1465597919,35803469693904413,1), (1487370719,43741221675063413,0), (1526833919,20610825241293788,1), (1528194719,32898171622854038,0),
  (1543843919,34851673669350038,0), (1546565519,16549141404333038,1), (1553709719,39252415505090288,0), (1589430719,41288000935719038,1), (1633996919,5278969019111288,0), (1647604919,8096202755928788,0),
  (1648965719,33246716645930288,1), (1660872719,21776698031500913,1), (1664614919,28768634938205663,0), (1734355919,12120969693995663,0), (1771437719,43594791517439663,0), (1808859719,14896543019770913,0),
  (1826209919,37568881171734413,0), (1849683719,40499134241478413,0), (1865332919,10294717516871288,1), (1875198719,40421794369494038,1), (1887445919,13800791713496288,0), (1889827319,8505382238640788,0),
  (1909558919,4443698401680038,0), (1935754319,4078447966255163,0), (1940517119,36364854044681663,0), (1941877919,40076755420614413,1), (1944599519,43212835669666163,0), (1986103919,42801181311050663,1),
  (1987464719,3635857658845913,1), (2064349919,20410772772427538,0), (2124225119,33664145714987288,0), (2180698319,11911430200832663,1), (2227305719,15772030370634038,1), (2244655919,27725062265563163,0),
  (2257243319,22398716841913913,1), (2262006119,11807897892202913,1), (2368828919,15914748214402538,0), (2385838919,30155596642458788,0), (2395704719,34556338478199038,1), (2410333319,4783787598752663,0),
  (2430064919,41455467538522538,1), (2460682919,22067908429479413,0), (2482455719,40724966667672788,1), (2491300919,536488069029413,0), (2536887719,17692121592432788,1), (2566144919,41757608638408163,1),
  (2578732319,23568095706317663,0), (2582814719,38991522336929663,0), (2583495119,32272028019268538,1), (2584855919,27408484389573788,0), (2620236719,10293273839260913,1), (2679431519,4539806082599288,1),
  (2767203119,18852013432539788,0), (2797140719,25478699903819663,1), (2803944719,48325929286297163,1), (2826397919,40968741944167538,0), (2829799919,7371270355861913,0), (2870283719,15966926848034663,0),
  (2897839919,27889022794170038,0), (2909066519,48864833514284288,1), (2936962919,39204361664630663,1), (2946828719,9303323477860913,0), (3073042919,18067890250447538,1), (3088692119,39316143559605413,1),
  (3094815719,41012670991454663,0), (3105021719,13111538774371538,1), (3125433719,17337389379597788,0), (3134278919,47896332077381288,1), (3161154719,19372974810226538,0), (3175783319,26046065204697038,1),
  (3179865719,5023850561392163,0), (3184628519,11583921622936163,0), (3195514919,15552797613515663,1), (3224431919,18323627427142538,0), (3322409519,19741731319848038,0), (3333295919,45149219824496288,0),
  (3341800919,9392419010386913,1), (3363913919,34337105721080663,0), (3497272319,35790889074728288,1), (3536379000,1,0)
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

private def orbList_26 : List Orbit := [orb52, orb53]
private lemma orbList_26_ok : ∀ o ∈ orbList_26, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_27 : List Orbit := [orb54, orb55]
private lemma orbList_27_ok : ∀ o ∈ orbList_27, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_28 : List Orbit := [orb56, orb57]
private lemma orbList_28_ok : ∀ o ∈ orbList_28, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_29 : List Orbit := [orb58, orb59]
private lemma orbList_29_ok : ∀ o ∈ orbList_29, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_30 : List Orbit := [orb60, orb61]
private lemma orbList_30_ok : ∀ o ∈ orbList_30, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_31 : List Orbit := [orb62, orb63]
private lemma orbList_31_ok : ∀ o ∈ orbList_31, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_32 : List Orbit := [orb64, orb65]
private lemma orbList_32_ok : ∀ o ∈ orbList_32, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_33 : List Orbit := [orb66, orb67]
private lemma orbList_33_ok : ∀ o ∈ orbList_33, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_34 : List Orbit := [orb68, orb69]
private lemma orbList_34_ok : ∀ o ∈ orbList_34, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_35 : List Orbit := [orb70, orb71]
private lemma orbList_35_ok : ∀ o ∈ orbList_35, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_36 : List Orbit := [orb72, orb73]
private lemma orbList_36_ok : ∀ o ∈ orbList_36, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_37 : List Orbit := [orb74, orb75]
private lemma orbList_37_ok : ∀ o ∈ orbList_37, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_38 : List Orbit := [orb76, orb77]
private lemma orbList_38_ok : ∀ o ∈ orbList_38, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_39 : List Orbit := [orb78, orb79]
private lemma orbList_39_ok : ∀ o ∈ orbList_39, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_40 : List Orbit := [orb80, orb81]
private lemma orbList_40_ok : ∀ o ∈ orbList_40, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_41 : List Orbit := [orb82, orb83]
private lemma orbList_41_ok : ∀ o ∈ orbList_41, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_42 : List Orbit := [orb84, orb85]
private lemma orbList_42_ok : ∀ o ∈ orbList_42, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_43 : List Orbit := [orb86, orb87]
private lemma orbList_43_ok : ∀ o ∈ orbList_43, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_44 : List Orbit := [orb88, orb89]
private lemma orbList_44_ok : ∀ o ∈ orbList_44, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_45 : List Orbit := [orb90, orb91]
private lemma orbList_45_ok : ∀ o ∈ orbList_45, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_46 : List Orbit := [orb92, orb93]
private lemma orbList_46_ok : ∀ o ∈ orbList_46, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_47 : List Orbit := [orb94, orb95]
private lemma orbList_47_ok : ∀ o ∈ orbList_47, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_48 : List Orbit := [orb96, orb97]
private lemma orbList_48_ok : ∀ o ∈ orbList_48, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_49 : List Orbit := [orb98, orb99]
private lemma orbList_49_ok : ∀ o ∈ orbList_49, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_50 : List Orbit := [orb100, orb101]
private lemma orbList_50_ok : ∀ o ∈ orbList_50, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_51 : List Orbit := [orb102, orb103]
private lemma orbList_51_ok : ∀ o ∈ orbList_51, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_52 : List Orbit := [orb104, orb105]
private lemma orbList_52_ok : ∀ o ∈ orbList_52, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_53 : List Orbit := [orb106, orb107]
private lemma orbList_53_ok : ∀ o ∈ orbList_53, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_54 : List Orbit := [orb108, orb109]
private lemma orbList_54_ok : ∀ o ∈ orbList_54, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_55 : List Orbit := [orb110, orb111]
private lemma orbList_55_ok : ∀ o ∈ orbList_55, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_56 : List Orbit := [orb112, orb113]
private lemma orbList_56_ok : ∀ o ∈ orbList_56, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_57 : List Orbit := [orb114, orb115]
private lemma orbList_57_ok : ∀ o ∈ orbList_57, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_58 : List Orbit := [orb116, orb117]
private lemma orbList_58_ok : ∀ o ∈ orbList_58, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_59 : List Orbit := [orb118, orb119]
private lemma orbList_59_ok : ∀ o ∈ orbList_59, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_60 : List Orbit := [orb120, orb121]
private lemma orbList_60_ok : ∀ o ∈ orbList_60, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_61 : List Orbit := [orb122, orb123]
private lemma orbList_61_ok : ∀ o ∈ orbList_61, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_62 : List Orbit := [orb124, orb125]
private lemma orbList_62_ok : ∀ o ∈ orbList_62, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_63 : List Orbit := [orb126, orb127]
private lemma orbList_63_ok : ∀ o ∈ orbList_63, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_64 : List Orbit := [orb128, orb129]
private lemma orbList_64_ok : ∀ o ∈ orbList_64, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_65 : List Orbit := [orb130, orb131]
private lemma orbList_65_ok : ∀ o ∈ orbList_65, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_66 : List Orbit := [orb132, orb133]
private lemma orbList_66_ok : ∀ o ∈ orbList_66, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_67 : List Orbit := [orb134, orb135]
private lemma orbList_67_ok : ∀ o ∈ orbList_67, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_68 : List Orbit := [orb136, orb137]
private lemma orbList_68_ok : ∀ o ∈ orbList_68, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_69 : List Orbit := [orb138, orb139]
private lemma orbList_69_ok : ∀ o ∈ orbList_69, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_70 : List Orbit := [orb140, orb141]
private lemma orbList_70_ok : ∀ o ∈ orbList_70, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_71 : List Orbit := [orb142, orb143]
private lemma orbList_71_ok : ∀ o ∈ orbList_71, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_72 : List Orbit := [orb144, orb145]
private lemma orbList_72_ok : ∀ o ∈ orbList_72, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_73 : List Orbit := [orb146, orb147]
private lemma orbList_73_ok : ∀ o ∈ orbList_73, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_74 : List Orbit := [orb148, orb149]
private lemma orbList_74_ok : ∀ o ∈ orbList_74, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_75 : List Orbit := [orb150, orb151]
private lemma orbList_75_ok : ∀ o ∈ orbList_75, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_76 : List Orbit := [orb152, orb153]
private lemma orbList_76_ok : ∀ o ∈ orbList_76, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_77 : List Orbit := [orb154, orb155]
private lemma orbList_77_ok : ∀ o ∈ orbList_77, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_78 : List Orbit := [orb156, orb157]
private lemma orbList_78_ok : ∀ o ∈ orbList_78, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_79 : List Orbit := [orb158, orb159]
private lemma orbList_79_ok : ∀ o ∈ orbList_79, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_80 : List Orbit := [orb160, orb161]
private lemma orbList_80_ok : ∀ o ∈ orbList_80, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_81 : List Orbit := [orb162, orb163]
private lemma orbList_81_ok : ∀ o ∈ orbList_81, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_82 : List Orbit := [orb164, orb165]
private lemma orbList_82_ok : ∀ o ∈ orbList_82, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_83 : List Orbit := [orb166, orb167]
private lemma orbList_83_ok : ∀ o ∈ orbList_83, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_84 : List Orbit := [orb168, orb169]
private lemma orbList_84_ok : ∀ o ∈ orbList_84, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_85 : List Orbit := [orb170, orb171]
private lemma orbList_85_ok : ∀ o ∈ orbList_85, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_86 : List Orbit := [orb172, orb173]
private lemma orbList_86_ok : ∀ o ∈ orbList_86, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_87 : List Orbit := [orb174, orb175]
private lemma orbList_87_ok : ∀ o ∈ orbList_87, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_88 : List Orbit := [orb176, orb177]
private lemma orbList_88_ok : ∀ o ∈ orbList_88, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_89 : List Orbit := [orb178, orb179]
private lemma orbList_89_ok : ∀ o ∈ orbList_89, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_90 : List Orbit := [orb180, orb181]
private lemma orbList_90_ok : ∀ o ∈ orbList_90, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_91 : List Orbit := [orb182, orb183]
private lemma orbList_91_ok : ∀ o ∈ orbList_91, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_92 : List Orbit := [orb184, orb185]
private lemma orbList_92_ok : ∀ o ∈ orbList_92, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_93 : List Orbit := [orb186, orb187]
private lemma orbList_93_ok : ∀ o ∈ orbList_93, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_94 : List Orbit := [orb188, orb189]
private lemma orbList_94_ok : ∀ o ∈ orbList_94, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_95 : List Orbit := [orb190, orb191]
private lemma orbList_95_ok : ∀ o ∈ orbList_95, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_96 : List Orbit := [orb192, orb193]
private lemma orbList_96_ok : ∀ o ∈ orbList_96, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_97 : List Orbit := [orb194, orb195]
private lemma orbList_97_ok : ∀ o ∈ orbList_97, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_98 : List Orbit := [orb196, orb197]
private lemma orbList_98_ok : ∀ o ∈ orbList_98, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_99 : List Orbit := [orb198, orb199]
private lemma orbList_99_ok : ∀ o ∈ orbList_99, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_100 : List Orbit := [orb200, orb201]
private lemma orbList_100_ok : ∀ o ∈ orbList_100, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_101 : List Orbit := [orb202, orb203]
private lemma orbList_101_ok : ∀ o ∈ orbList_101, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_102 : List Orbit := [orb204, orb205]
private lemma orbList_102_ok : ∀ o ∈ orbList_102, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_103 : List Orbit := [orb206, orb207]
private lemma orbList_103_ok : ∀ o ∈ orbList_103, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_104 : List Orbit := [orb208, orb209]
private lemma orbList_104_ok : ∀ o ∈ orbList_104, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_105 : List Orbit := [orb210, orb211]
private lemma orbList_105_ok : ∀ o ∈ orbList_105, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_106 : List Orbit := [orb212, orb213]
private lemma orbList_106_ok : ∀ o ∈ orbList_106, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_107 : List Orbit := [orb214, orb215]
private lemma orbList_107_ok : ∀ o ∈ orbList_107, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_108 : List Orbit := [orb216, orb217]
private lemma orbList_108_ok : ∀ o ∈ orbList_108, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_109 : List Orbit := [orb218, orb219]
private lemma orbList_109_ok : ∀ o ∈ orbList_109, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_110 : List Orbit := [orb220, orb221]
private lemma orbList_110_ok : ∀ o ∈ orbList_110, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_111 : List Orbit := [orb222, orb223]
private lemma orbList_111_ok : ∀ o ∈ orbList_111, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_112 : List Orbit := [orb224, orb225]
private lemma orbList_112_ok : ∀ o ∈ orbList_112, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_113 : List Orbit := [orb226, orb227]
private lemma orbList_113_ok : ∀ o ∈ orbList_113, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_114 : List Orbit := [orb228, orb229]
private lemma orbList_114_ok : ∀ o ∈ orbList_114, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_115 : List Orbit := [orb230, orb231]
private lemma orbList_115_ok : ∀ o ∈ orbList_115, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_116 : List Orbit := [orb232, orb233]
private lemma orbList_116_ok : ∀ o ∈ orbList_116, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_117 : List Orbit := [orb234, orb235]
private lemma orbList_117_ok : ∀ o ∈ orbList_117, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_118 : List Orbit := [orb236, orb237]
private lemma orbList_118_ok : ∀ o ∈ orbList_118, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_119 : List Orbit := [orb238, orb239]
private lemma orbList_119_ok : ∀ o ∈ orbList_119, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_120 : List Orbit := [orb240, orb241]
private lemma orbList_120_ok : ∀ o ∈ orbList_120, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_121 : List Orbit := [orb242, orb243]
private lemma orbList_121_ok : ∀ o ∈ orbList_121, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_122 : List Orbit := [orb244, orb245]
private lemma orbList_122_ok : ∀ o ∈ orbList_122, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_123 : List Orbit := [orb246, orb247]
private lemma orbList_123_ok : ∀ o ∈ orbList_123, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_124 : List Orbit := [orb248, orb249]
private lemma orbList_124_ok : ∀ o ∈ orbList_124, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_125 : List Orbit := [orb250, orb251]
private lemma orbList_125_ok : ∀ o ∈ orbList_125, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_126 : List Orbit := [orb252, orb253]
private lemma orbList_126_ok : ∀ o ∈ orbList_126, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_127 : List Orbit := [orb254, orb255]
private lemma orbList_127_ok : ∀ o ∈ orbList_127, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_128 : List Orbit := [orb256, orb257]
private lemma orbList_128_ok : ∀ o ∈ orbList_128, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_129 : List Orbit := [orb258, orb259]
private lemma orbList_129_ok : ∀ o ∈ orbList_129, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_130 : List Orbit := [orb260]
private lemma orbList_130_ok : ∀ o ∈ orbList_130, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73 ++ (orbList_74 ++ (orbList_75 ++ (orbList_76 ++ (orbList_77 ++ (orbList_78 ++ (orbList_79 ++ (orbList_80 ++ (orbList_81 ++ (orbList_82 ++ (orbList_83 ++ (orbList_84 ++ (orbList_85 ++ (orbList_86 ++ (orbList_87 ++ (orbList_88 ++ (orbList_89 ++ (orbList_90 ++ (orbList_91 ++ (orbList_92 ++ (orbList_93 ++ (orbList_94 ++ (orbList_95 ++ (orbList_96 ++ (orbList_97 ++ (orbList_98 ++ (orbList_99 ++ (orbList_100 ++ (orbList_101 ++ (orbList_102 ++ (orbList_103 ++ (orbList_104 ++ (orbList_105 ++ (orbList_106 ++ (orbList_107 ++ (orbList_108 ++ (orbList_109 ++ (orbList_110 ++ (orbList_111 ++ (orbList_112 ++ (orbList_113 ++ (orbList_114 ++ (orbList_115 ++ (orbList_116 ++ (orbList_117 ++ (orbList_118 ++ (orbList_119 ++ (orbList_120 ++ (orbList_121 ++ (orbList_122 ++ (orbList_123 ++ (orbList_124 ++ (orbList_125 ++ (orbList_126 ++ (orbList_127 ++ (orbList_128 ++ (orbList_129 ++ (orbList_130))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (forall_append orbList_25_ok (forall_append orbList_26_ok (forall_append orbList_27_ok (forall_append orbList_28_ok (forall_append orbList_29_ok (forall_append orbList_30_ok (forall_append orbList_31_ok (forall_append orbList_32_ok (forall_append orbList_33_ok (forall_append orbList_34_ok (forall_append orbList_35_ok (forall_append orbList_36_ok (forall_append orbList_37_ok (forall_append orbList_38_ok (forall_append orbList_39_ok (forall_append orbList_40_ok (forall_append orbList_41_ok (forall_append orbList_42_ok (forall_append orbList_43_ok (forall_append orbList_44_ok (forall_append orbList_45_ok (forall_append orbList_46_ok (forall_append orbList_47_ok (forall_append orbList_48_ok (forall_append orbList_49_ok (forall_append orbList_50_ok (forall_append orbList_51_ok (forall_append orbList_52_ok (forall_append orbList_53_ok (forall_append orbList_54_ok (forall_append orbList_55_ok (forall_append orbList_56_ok (forall_append orbList_57_ok (forall_append orbList_58_ok (forall_append orbList_59_ok (forall_append orbList_60_ok (forall_append orbList_61_ok (forall_append orbList_62_ok (forall_append orbList_63_ok (forall_append orbList_64_ok (forall_append orbList_65_ok (forall_append orbList_66_ok (forall_append orbList_67_ok (forall_append orbList_68_ok (forall_append orbList_69_ok (forall_append orbList_70_ok (forall_append orbList_71_ok (forall_append orbList_72_ok (forall_append orbList_73_ok (forall_append orbList_74_ok (forall_append orbList_75_ok (forall_append orbList_76_ok (forall_append orbList_77_ok (forall_append orbList_78_ok (forall_append orbList_79_ok (forall_append orbList_80_ok (forall_append orbList_81_ok (forall_append orbList_82_ok (forall_append orbList_83_ok (forall_append orbList_84_ok (forall_append orbList_85_ok (forall_append orbList_86_ok (forall_append orbList_87_ok (forall_append orbList_88_ok (forall_append orbList_89_ok (forall_append orbList_90_ok (forall_append orbList_91_ok (forall_append orbList_92_ok (forall_append orbList_93_ok (forall_append orbList_94_ok (forall_append orbList_95_ok (forall_append orbList_96_ok (forall_append orbList_97_ok (forall_append orbList_98_ok (forall_append orbList_99_ok (forall_append orbList_100_ok (forall_append orbList_101_ok (forall_append orbList_102_ok (forall_append orbList_103_ok (forall_append orbList_104_ok (forall_append orbList_105_ok (forall_append orbList_106_ok (forall_append orbList_107_ok (forall_append orbList_108_ok (forall_append orbList_109_ok (forall_append orbList_110_ok (forall_append orbList_111_ok (forall_append orbList_112_ok (forall_append orbList_113_ok (forall_append orbList_114_ok (forall_append orbList_115_ok (forall_append orbList_116_ok (forall_append orbList_117_ok (forall_append orbList_118_ok (forall_append orbList_119_ok (forall_append orbList_120_ok (forall_append orbList_121_ok (forall_append orbList_122_ok (forall_append orbList_123_ok (forall_append orbList_124_ok (forall_append orbList_125_ok (forall_append orbList_126_ok (forall_append orbList_127_ok (forall_append orbList_128_ok (forall_append orbList_129_ok (orbList_130_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [3995, 8195, 21005, 27095, 36545, 39170, 41795, 64895, 65315] [
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,3,6),(226,9,12),(250,17,18),(182,18,23),(216,1,2),(188,0,1),(235,0,1),(79,0,1),(141,0,2),(119,10,13),(229,96,100),(205,32,43),(206,139,153),(202,48,51),(259,36,38),(243,9,13),(256,38,41),(244,190,191),(260,0,1),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(2,0,1),(166,3,5),(222,10,1),(253,5,6),(185,6,10),(211,3,4),(193,2,3),(232,6,7),(111,0,1),(164,1,2),(123,10,19),(229,144,153),(205,42,64),(206,213,229),(200,25,32),(258,20,21),(241,9,17),(256,33,39),(244,207,1),(260,0,2),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,0,7),(220,2,13),(249,8,12),(184,21,9),(214,14,26),(192,11,12),(231,3,4),(109,0,2),(149,4,11),(119,0,1),(229,12,30),(205,25,78),(206,28,87),(202,38,61),(259,81,86),(243,86,20),(256,64,90),(244,176,180),(260,0,3),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,4,6),(226,0,8),(250,0,6),(182,10,1),(216,19,28),(188,7,10),(235,12,15),(114,0,1),(161,0,1),(132,8,11),(229,211,221),(205,228,11),(206,208,268),(200,53,22),(258,34,37),(241,10,34),(256,116,139),(244,58,63),(260,0,4),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,2,1),(218,3,1),(245,27,11),(178,2,3),(207,29,14),(194,18,20),(238,5,7),(69,0,1),(134,2,3),(123,14,11),(229,99,120),(205,27,125),(206,207,11),(200,10,44),(258,13,18),(241,11,41),(256,148,182),(244,177,186),(260,0,5),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,4,1),(228,4,3),(251,6,13),(183,1,4),(212,4,13),(189,9,12),(234,17,2),(75,0,1),(137,8,9),(125,18,16),(229,25,42),(205,221,29),(206,30,127),(204,40,19),(257,61,80),(242,15,90),(256,62,105),(244,142,149),(260,0,6),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,3,7),(220,3,5),(249,6,14),(184,1,6),(214,6,22),(192,11,13),(231,2,4),(50,2,3),(149,12,1),(121,1,2),(229,226,242),(205,114,227),(206,133,246),(202,50,33),(259,80,89),(243,12,65),(256,189,20),(244,100,106),(260,0,7),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,4,7),(220,8,1),(249,11,26),(184,17,12),(214,28,10),(192,16,20),(231,18,22),(22,0,1),(147,1,6),(123,18,3),(229,54,83),(205,21,196),(206,202,88),(200,55,5),(258,4,16),(241,12,5),(256,50,120),(244,160,171),(260,0,8),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,4,1),(225,1,8),(252,1,12),(179,9,5),(215,4,14),(198,0,1),(240,3,4),(112,0,1),(136,0,4),(128,5,12),(229,79,125),(205,225,106),(206,38,211),(199,57,4),(257,67,98),(242,60,40),(256,157,10),(244,36,52),(260,0,9),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [67520, 69515, 77705, 80435, 92090, 93245, 93665, 96605, 98495] [
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,4,6),(226,0,8),(250,15,6),(182,24,19),(216,5,22),(188,6,8),(235,14,16),(36,0,1),(135,0,11),(125,1,6),(229,256,10),(205,210,93),(206,23,206),(204,29,35),(257,48,74),(242,20,12),(256,177,34),(244,120,134),(260,0,10),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,0,7),(220,16,13),(249,2,18),(184,5,3),(214,15,2),(192,4,7),(231,8,11),(57,0,1),(149,3,2),(126,6,9),(229,135,172),(205,234,123),(206,101,275),(203,14,17),(259,50,62),(243,8,4),(256,151,5),(244,50,67),(260,0,11),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,4,5),(227,6,4),(254,13,5),(180,10,13),(210,16,7),(191,14,1),(237,14,1),(18,0,1),(160,1,2),(119,6,3),(229,212,243),(205,3,216),(206,18,222),(202,6,30),(259,61,79),(243,89,2),(256,87,161),(244,136,150),(260,0,12),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,6,1),(218,10,9),(245,3,24),(178,29,7),(207,12,2),(194,0,2),(238,2,4),(46,2,1),(153,10,11),(122,7,6),(229,142,184),(205,24,236),(206,97,12),(199,12,29),(257,41,70),(242,5,18),(256,137,208),(244,162,174),(260,0,13),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,0,6),(224,9,13),(247,28,20),(177,14,29),(209,34,28),(195,23,3),(233,21,1),(27,1,2),(154,13,3),(131,0,13),(229,209,246),(205,97,55),(206,78,36),(204,45,28),(257,112,3),(242,108,7),(256,191,73),(244,165,175),(260,0,14),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,7,6),(224,10,15),(247,7,26),(177,15,3),(209,30,25),(195,0,6),(233,18,24),(76,0,1),(139,3,2),(123,2,15),(229,9,61),(205,10,254),(206,197,151),(200,40,14),(258,53,15),(241,15,31),(256,168,44),(244,139,156),(260,0,15),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(2,0,1),(166,1,5),(222,2,5),(253,3,12),(185,0,9),(211,13,10),(193,6,9),(232,0,3),(70,0,1),(151,2,1),(128,11,3),(229,44,89),(205,217,172),(206,33,270),(199,45,15),(257,54,90),(242,65,101),(256,59,152),(244,8,27),(260,0,16),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,6,1),(218,2,9),(245,15,7),(178,24,15),(207,13,7),(194,11,17),(238,8,14),(25,0,1),(158,6,4),(130,10,4),(229,269,41),(205,192,151),(206,14,264),(202,42,18),(259,84,15),(243,0,32),(256,164,42),(244,182,199),(260,0,17),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,1,5),(227,7,11),(254,11,7),(180,18,12),(210,8,5),(191,14,2),(237,13,1),(60,2,3),(160,5,4),(121,13,9),(229,141,191),(205,89,63),(206,128,106),(202,21,59),(259,60,83),(243,18,53),(256,0,98),(244,48,70),(260,0,18),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [199820, 201395, 201815, 202025, 203285, 210845, 211265, 216095, 225545] [
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,0,6),(221,13,12),(248,11,1),(186,14,4),(208,9,3),(197,13,1),(239,15,3),(58,0,2),(143,6,11),(131,19,16),(229,154,248),(205,58,9),(206,7,243),(204,4,17),(257,16,99),(242,37,1),(256,85,65),(244,77,115),(260,0,30),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,2,6),(223,10,9),(246,24,19),(181,7,17),(213,0,22),(190,4,14),(236,11,1),(78,0,1),(144,0,13),(128,8,7),(229,265,92),(205,166,121),(206,244,204),(199,50,11),(257,106,40),(242,129,94),(256,162,147),(244,133,167),(260,0,31),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,3,6),(224,6,5),(247,13,1),(177,21,9),(209,5,1),(195,14,21),(233,3,10),(71,0,2),(142,6,11),(127,0,9),(229,26,131),(205,80,38),(206,83,40),(203,0,12),(259,31,78),(243,22,1),(256,54,37),(244,2,43),(260,0,32),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,3,1),(228,7,6),(251,1,18),(183,14,24),(212,5,22),(189,1,11),(234,0,10),(68,0,1),(137,1,5),(120,22,21),(229,39,145),(205,39,279),(206,279,238),(201,4,11),(257,132,75),(242,0,110),(256,113,95),(244,152,185),(260,0,33),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,4,6),(221,0,1),(248,19,14),(186,2,13),(208,0,20),(197,0,7),(239,9,16),(54,0,3),(143,9,4),(118,15,16),(229,138,235),(205,72,30),(206,72,37),(199,28,51),(257,62,1),(242,19,127),(256,205,192),(244,189,23),(260,0,34),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,4,1),(225,6,8),(252,9,4),(179,0,12),(215,5,3),(198,0,4),(240,0,4),(32,0,1),(136,5,3),(122,13,21),(229,166,266),(205,259,241),(206,240,225),(199,6,34),(257,51,127),(242,130,116),(256,197,188),(244,53,95),(260,0,35),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,2,1),(228,5,9),(251,10,2),(183,15,9),(212,15,14),(189,0,6),(234,5,11),(23,0,2),(148,4,3),(126,5,8),(229,197,28),(205,180,153),(206,80,57),(203,10,20),(259,85,48),(243,23,11),(256,97,89),(244,138,172),(260,0,36),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(2,0,1),(166,0,5),(222,3,8),(253,8,2),(185,14,13),(211,7,6),(193,2,10),(232,11,7),(52,0,1),(164,0,3),(116,4,20),(229,6,124),(205,56,53),(206,179,170),(200,6,35),(258,8,40),(241,22,20),(256,33,32),(244,169,1),(260,0,37),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,3,5),(227,1,8),(254,6,4),(180,6,8),(210,13,15),(191,3,12),(237,3,12),(95,0,1),(159,2,3),(132,0,3),(229,187,17),(205,141,165),(206,178,200),(200,16,4),(258,42,25),(241,23,30),(256,71,79),(244,96,137),(260,0,38),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [244445, 249065, 258515, 265970, 272795, 278045, 284870, 285605, 295895] [
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,4,1),(218,14,15),(245,2,4),(178,16,6),(207,9,20),(194,18,7),(238,18,7),(96,0,1),(134,1,6),(116,9,10),(229,240,87),(205,45,113),(206,173,242),(200,46,47),(258,55,38),(241,25,44),(256,148,174),(244,148,186),(260,0,39),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,0,1),(218,4,6),(245,22,25),(178,0,26),(207,26,8),(194,6,14),(238,11,19),(30,0,1),(158,0,9),(129,5,7),(229,43,176),(205,255,51),(206,73,152),(203,11,13),(259,44,11),(243,28,63),(256,35,63),(244,30,83),(260,0,40),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(6,0,1),(173,0,5),(219,1,7),(255,0,2),(187,9,11),(217,0,7),(196,2,7),(230,7,1),(80,0,1),(146,1,2),(127,4,2),(229,217,68),(205,61,163),(206,69,177),(203,15,22),(259,5,69),(243,31,77),(256,74,118),(244,164,3),(260,0,41),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,3,5),(227,1,8),(254,0,4),(180,15,1),(210,21,12),(191,0,11),(237,4,15),(110,0,1),(133,7,9),(125,8,10),(229,229,84),(205,124,251),(206,0,123),(204,42,10),(257,72,32),(242,42,133),(256,143,186),(244,155,197),(260,0,42),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,6,7),(220,19,14),(249,16,25),(184,2,16),(214,0,16),(192,16,5),(231,10,22),(62,0,1),(147,0,5),(116,14,2),(229,208,62),(205,33,183),(206,169,31),(200,33,8),(258,51,36),(241,26,8),(256,50,108),(244,125,171),(260,0,43),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,0,6),(224,14,13),(247,2,12),(177,11,34),(209,18,2),(195,20,12),(233,12,4),(73,0,1),(142,7,3),(130,7,3),(229,48,193),(205,115,269),(206,109,261),(202,7,47),(259,55,32),(243,33,17),(256,100,156),(244,28,87),(260,0,44),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,4,1),(218,14,15),(245,23,4),(178,1,27),(207,23,15),(194,13,4),(238,0,12),(113,0,1),(153,5,1),(131,11,14),(229,18,167),(205,22,202),(206,277,168),(204,18,3),(257,113,78),(242,48,35),(256,6,72),(244,201,54),(260,0,45),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,0,5),(227,0,2),(254,16,2),(180,0,17),(210,20,11),(191,14,10),(237,5,1),(60,0,4),(160,0,6),(121,3,7),(229,73,222),(205,17,198),(206,273,167),(202,49,34),(259,46,25),(243,14,7),(256,87,150),(244,98,150),(260,0,46),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,0,7),(220,6,13),(249,24,7),(184,19,26),(214,24,8),(192,0,9),(231,6,15),(91,0,1),(140,1,3),(122,2,17),(229,34,188),(205,229,137),(206,234,148),(199,25,16),(257,135,117),(242,4,13),(256,126,193),(244,179,31),(260,0,47),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [399005, 413390, 414545, 419795, 430085, 430715, 447515, 452345, 459065] [
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,4,6),(226,11,8),(250,3,10),(182,7,5),(216,24,16),(188,0,16),(235,6,1),(72,0,1),(141,5,4),(121,26,20),(229,182,102),(205,260,156),(206,259,163),(202,52,29),(259,0,8),(243,29,68),(256,127,91),(244,198,80),(260,0,56),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,2,1),(228,5,9),(251,16,2),(183,8,17),(212,6,21),(189,9,2),(234,9,2),(75,2,3),(137,3,6),(125,4,12),(229,177,104),(205,67,8),(206,39,257),(204,38,25),(257,15,31),(242,10,102),(256,21,207),(244,25,110),(260,0,57),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,0,1),(228,8,10),(251,21,8),(183,12,20),(212,2,19),(189,13,3),(234,8,16),(29,0,2),(138,2,4),(116,13,1),(229,260,201),(205,263,215),(206,150,99),(200,24,13),(258,19,28),(241,32,13),(256,201,183),(244,203,82),(260,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,0,6),(226,14,2),(250,1,11),(182,14,2),(216,18,13),(188,0,18),(235,4,1),(51,0,2),(141,10,6),(130,6,2),(229,108,46),(205,62,16),(206,98,50),(202,0,56),(259,88,12),(243,43,26),(256,38,22),(244,123,191),(260,0,59),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,0,6),(223,1,15),(246,0,16),(181,26,20),(213,26,23),(190,4,1),(236,4,1),(82,0,1),(144,15,10),(118,5,11),(229,66,4),(205,266,252),(206,47,26),(199,37,42),(257,73,102),(242,47,34),(256,75,70),(244,208,86),(260,0,60),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,0,1),(228,1,10),(251,3,15),(183,5,25),(212,3,1),(189,1,16),(234,13,10),(74,0,1),(137,7,4),(124,7,2),(229,118,59),(205,131,122),(206,84,63),(201,28,31),(257,111,129),(242,61,43),(256,21,14),(244,20,110),(260,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,4,6),(226,7,8),(250,22,13),(182,17,28),(216,25,29),(188,15,13),(235,9,7),(106,0,1),(141,3,7),(129,0,1),(229,19,244),(205,184,213),(206,51,76),(203,19,1),(259,59,77),(243,40,56),(256,204,7),(244,75,157),(260,0,62),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,6,1),(218,5,9),(245,10,1),(178,28,12),(207,19,21),(194,18,12),(238,13,7),(40,0,1),(134,0,5),(132,7,10),(229,111,64),(205,60,98),(206,144,191),(200,27,52),(258,47,2),(241,35,46),(256,148,165),(244,109,186),(260,0,63),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,1,6),(226,10,1),(250,12,9),(182,0,16),(216,4,11),(188,20,14),(235,8,2),(31,0,1),(135,13,6),(124,1,5),(229,71,32),(205,127,194),(206,77,130),(201,18,7),(257,94,124),(242,66,103),(256,141,160),(244,204,89),(260,0,64),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [471245, 471665, 476495, 477335, 479540, 490565, 597455, 598925, 599345] [
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,3,6),(221,9,4),(248,12,10),(186,6,5),(208,13,21),(197,15,12),(239,4,1),(44,0,2),(157,0,4),(116,22,7),(229,181,140),(205,243,47),(206,141,235),(200,54,39),(258,3,24),(241,36,2),(256,12,46),(244,158,42),(260,0,65),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,5,6),(223,4,19),(246,21,20),(181,15,13),(213,9,17),(190,4,3),(236,2,1),(35,0,1),(144,2,1),(122,4,12),(229,213,175),(205,154,249),(206,262,70),(199,56,43),(257,66,114),(242,111,36),(256,123,153),(244,33,131),(260,0,66),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,0,1),(225,9,7),(252,14,13),(179,17,1),(215,0,7),(198,9,5),(240,13,9),(61,0,1),(150,5,6),(130,13,5),(229,27,263),(205,36,136),(206,86,187),(202,35,28),(259,66,4),(243,50,6),(256,57,101),(244,72,159),(260,0,67),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,2,5),(227,12,9),(254,14,12),(180,11,14),(210,0,10),(191,8,5),(237,10,7),(20,2,3),(133,8,10),(122,20,15),(229,81,51),(205,150,262),(206,41,140),(199,54,48),(257,97,131),(242,58,131),(256,55,99),(244,26,126),(260,0,68),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,2,7),(220,9,7),(249,15,13),(184,11,15),(214,9,27),(192,14,10),(231,5,1),(64,0,1),(140,0,4),(117,0,3),(229,257,225),(205,130,250),(206,29,135),(204,24,14),(257,69,118),(242,16,97),(256,80,125),(244,114,194),(260,0,69),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,5,6),(224,16,19),(247,22,24),(177,8,23),(209,17,36),(195,7,4),(233,20,17),(39,0,1),(154,2,12),(128,4,10),(229,272,238),(205,54,199),(206,260,119),(199,27,31),(257,108,10),(242,113,78),(256,191,36),(244,90,175),(260,0,70),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,3,5),(227,10,8),(254,10,8),(180,4,9),(210,17,2),(191,14,16),(237,16,1),(60,0,1),(160,3,6),(121,8,24),(229,160,185),(205,187,26),(206,236,93),(202,10,3),(259,16,74),(243,41,60),(256,87,30),(244,32,150),(260,0,86),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,4,1),(225,10,8),(252,0,15),(179,11,2),(215,9,17),(198,3,6),(240,12,1),(37,0,1),(136,2,7),(120,12,5),(229,264,13),(205,174,23),(206,231,89),(201,26,19),(257,47,133),(242,55,84),(256,31,185),(244,14,135),(260,0,87),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,2,1),(228,11,9),(251,19,17),(183,7,19),(212,17,8),(189,4,7),(234,4,7),(26,0,1),(148,1,5),(119,12,2),(229,22,47),(205,83,230),(206,62,212),(202,53,46),(259,82,53),(243,59,80),(256,138,82),(244,105,7),(260,0,88),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [600185, 612995, 613415, 637145, 655625, 673055, 687440, 692795, 795905] [
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,4,1),(218,18,15),(245,0,26),(178,18,4),(207,17,24),(194,0,1),(238,3,4),(107,0,1),(153,0,6),(118,8,3),(229,78,114),(205,205,59),(206,19,160),(199,13,7),(257,116,65),(242,71,104),(256,137,81),(244,68,174),(260,0,89),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,4,6),(224,18,2),(247,0,3),(177,4,31),(209,35,20),(195,0,5),(233,19,24),(105,0,2),(139,1,5),(116,21,6),(229,234,270),(205,189,75),(206,125,15),(200,42,50),(258,30,11),(241,43,6),(256,168,131),(244,37,156),(260,0,90),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(2,0,1),(166,4,5),(222,7,11),(253,0,1),(185,8,7),(211,0,9),(193,6,8),(232,1,3),(100,0,1),(151,4,3),(122,1,11),(229,267,29),(205,100,274),(206,245,134),(199,49,53),(257,122,85),(242,126,46),(256,59,19),(244,128,27),(260,0,91),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,0,1),(218,12,6),(245,6,16),(178,21,8),(207,5,27),(194,11,16),(238,9,14),(34,0,3),(158,8,1),(121,4,21),(229,157,199),(205,164,118),(206,58,13),(202,55,26),(259,42,14),(243,62,39),(256,78,58),(244,206,130),(260,0,92),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,5,1),(218,7,13),(245,21,5),(178,23,25),(207,28,1),(194,8,10),(238,15,17),(47,0,1),(153,7,8),(120,1,10),(229,186,232),(205,143,144),(206,223,226),(201,10,5),(257,14,123),(242,62,63),(256,47,49),(244,173,99),(260,0,93),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,1,6),(224,17,11),(247,15,27),(177,26,13),(209,8,16),(195,20,2),(233,22,4),(67,0,3),(142,8,5),(119,9,14),(229,133,202),(205,57,105),(206,228,269),(202,16,24),(259,21,3),(243,48,72),(256,178,196),(244,41,168),(260,0,94),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,4,7),(220,0,1),(249,20,10),(184,25,20),(214,21,30),(192,14,21),(231,17,1),(89,0,1),(140,10,9),(131,2,3),(229,130,204),(205,147,238),(206,2,91),(204,2,20),(257,46,28),(242,41,106),(256,80,117),(244,73,194),(260,0,95),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(6,0,1),(173,2,5),(219,0,2),(255,10,5),(187,7,8),(217,6,10),(196,0,3),(230,0,3),(63,0,1),(163,4,5),(122,18,3),(229,258,56),(205,69,171),(206,182,276),(199,8,32),(257,53,37),(242,56,125),(256,43,83),(244,55,178),(260,0,96),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(2,0,1),(166,2,5),(222,9,4),(253,10,4),(185,2,1),(211,11,1),(193,11,7),(232,2,10),(43,0,3),(162,2,1),(121,19,29),(229,132,255),(205,103,190),(206,216,9),(202,36,43),(259,37,52),(243,58,54),(256,45,181),(244,79,11),(260,0,109),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [797165, 797375, 797795, 808715, 826985, 854075, 863315, 865415, 872345] [
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,0,7),(220,16,13),(249,2,18),(184,5,3),(214,29,2),(192,4,15),(231,0,11),(115,0,1),(149,8,6),(127,1,7),(229,227,74),(205,128,226),(206,3,96),(203,3,9),(259,76,1),(243,71,66),(256,151,77),(244,122,67),(260,0,110),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,4,6),(223,8,2),(246,15,2),(181,10,8),(213,10,16),(190,12,2),(236,3,13),(59,3,2),(144,14,12),(120,0,9),(229,236,88),(205,90,186),(206,210,6),(201,6,9),(257,71,103),(242,79,73),(256,199,133),(244,62,205),(260,0,111),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,5,6),(224,4,19),(247,25,16),(177,28,25),(209,21,33),(195,20,10),(233,14,4),(67,1,2),(142,1,10),(119,15,7),(229,274,128),(205,7,94),(206,43,126),(202,14,25),(259,7,28),(243,79,74),(256,100,23),(244,143,87),(260,0,112),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,4,7),(220,0,1),(249,20,10),(184,13,20),(214,1,18),(192,6,17),(231,21,9),(41,0,1),(140,8,2),(120,14,15),(229,281,136),(205,88,211),(206,35,145),(201,3,12),(257,119,12),(242,105,119),(256,80,15),(244,46,194),(260,0,113),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,3,6),(221,14,4),(248,9,2),(186,8,3),(208,18,11),(197,0,8),(239,8,16),(54,0,2),(143,7,4),(118,0,18),(229,15,164),(205,112,272),(206,271,157),(199,20,2),(257,120,18),(242,96,11),(256,205,167),(244,81,23),(260,0,114),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,2,6),(226,13,15),(250,21,23),(182,12,27),(216,27,20),(188,20,11),(235,11,2),(21,0,2),(135,1,7),(120,7,13),(229,161,35),(205,70,20),(206,201,143),(201,22,23),(257,39,89),(242,85,44),(256,11,200),(244,5,170),(260,0,115),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,1,6),(226,10,1),(250,5,9),(182,13,8),(216,10,7),(188,15,9),(235,13,7),(77,0,1),(141,1,9),(126,0,7),(229,33,196),(205,209,185),(206,274,253),(203,26,5),(259,24,58),(243,78,64),(256,204,195),(244,192,157),(260,0,116),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,2,5),(227,5,9),(254,1,3),(180,7,3),(210,6,3),(191,13,6),(237,9,2),(49,0,1),(133,6,2),(120,2,19),(229,195,75),(205,65,46),(206,24,4),(201,17,29),(257,91,2),(242,115,95),(256,103,96),(244,200,163),(260,0,117),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,3,5),(227,1,8),(254,0,4),(180,2,1),(210,19,18),(191,8,15),(237,0,7),(42,0,1),(133,0,11),(118,14,17),(229,174,60),(205,92,91),(206,158,155),(199,1,21),(257,42,101),(242,80,77),(256,143,142),(244,40,197),(260,0,118),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [873395, 885890, 995195, 1025435, 1028795, 1031420, 1038245, 1079405, 1203095] [
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,4,7),(220,8,1),(249,23,26),(184,23,24),(214,4,5),(192,11,3),(231,12,4),(13,0,1),(149,9,10),(130,9,12),(229,250,143),(205,168,170),(206,32,34),(202,19,41),(259,10,49),(243,84,85),(256,189,190),(244,147,106),(260,0,119),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,1,6),(221,10,8),(248,15,18),(186,0,7),(208,4,10),(197,13,4),(239,12,3),(58,1,3),(143,5,10),(131,9,7),(229,101,273),(205,73,107),(206,256,8),(204,22,1),(257,68,126),(242,70,92),(256,40,52),(244,111,71),(260,0,120),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,5,1),(218,0,13),(245,13,19),(178,5,14),(207,6,10),(194,0,19),(238,6,4),(102,0,1),(153,3,9),(128,0,2),(229,170,122),(205,132,181),(206,136,172),(199,18,40),(257,63,22),(242,91,45),(256,6,130),(244,76,54),(260,0,136),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(6,0,1),(173,1,5),(219,10,5),(255,4,11),(187,0,1),(217,11,4),(196,0,10),(230,4,3),(33,0,1),(163,0,2),(118,6,1),(229,268,233),(205,34,140),(206,250,79),(199,41,38),(257,8,121),(242,121,132),(256,172,115),(244,119,104),(260,0,137),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,1,6),(224,1,11),(247,10,21),(177,32,6),(209,15,29),(195,0,22),(233,2,24),(76,0,2),(139,0,2),(123,12,9),(229,249,220),(205,219,50),(206,71,195),(200,3,1),(258,7,52),(241,3,14),(256,168,112),(244,166,156),(260,0,138),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,1,6),(221,16,8),(248,0,13),(186,10,16),(208,8,16),(197,13,10),(239,6,3),(83,0,2),(143,1,8),(125,11,13),(229,179,148),(205,110,242),(206,184,27),(204,31,34),(257,52,26),(242,6,27),(256,85,26),(244,127,115),(260,0,139),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,5,1),(228,2,13),(251,9,20),(183,18,6),(212,18,9),(189,13,10),(234,1,16),(29,0,1),(138,1,4),(116,18,5),(229,147,117),(205,19,162),(206,67,220),(200,15,23),(258,41,35),(241,4,24),(256,201,155),(244,92,82),(260,0,140),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,3,1),(225,5,2),(252,5,2),(179,15,7),(215,18,16),(198,9,7),(240,11,9),(19,2,4),(150,0,4),(121,17,28),(229,251,241),(205,273,246),(206,171,138),(202,15,1),(259,19,13),(243,81,67),(256,144,135),(244,39,34),(260,0,141),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,0,1),(218,12,6),(245,17,16),(178,17,19),(207,16,18),(194,0,5),(238,20,4),(46,0,3),(153,2,4),(122,10,19),(229,36,90),(205,152,158),(206,112,120),(199,55,46),(257,34,83),(242,118,57),(256,6,121),(244,29,54),(260,0,19),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [1204145, 1208345, 1213595, 1232495, 1241315, 1246145, 1256015, 1268405, 1277120] [
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,0,1),(225,9,7),(252,14,13),(179,17,1),(215,6,7),(198,9,11),(240,7,9),(19,0,3),(150,2,3),(121,0,18),(229,119,178),(205,233,240),(206,266,278),(202,8,5),(259,6,39),(243,19,70),(256,57,169),(244,140,159),(260,0,20),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,1,7),(220,12,10),(249,21,19),(184,14,22),(214,23,25),(192,16,22),(231,16,22),(62,0,2),(147,4,5),(116,0,17),(229,165,223),(205,239,258),(206,52,66),(200,49,43),(258,0,23),(241,16,52),(256,50,166),(244,151,171),(260,0,21),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,2,6),(224,7,8),(247,8,9),(177,22,5),(209,3,6),(195,20,1),(233,23,4),(73,0,2),(142,9,3),(130,14,15),(229,5,70),(205,35,68),(206,265,17),(202,31,32),(259,63,2),(243,21,82),(256,100,3),(244,65,87),(260,0,22),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(2,0,1),(166,2,5),(222,0,4),(253,11,13),(185,5,3),(211,15,5),(193,11,4),(232,5,10),(43,2,1),(162,5,4),(121,6,5),(229,72,149),(205,222,14),(206,263,65),(202,60,20),(259,87,35),(243,24,15),(256,175,102),(244,118,144),(260,0,23),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,7,6),(224,3,15),(247,4,11),(177,27,1),(209,13,27),(195,14,19),(233,5,10),(45,0,1),(142,2,4),(129,4,6),(229,200,271),(205,146,257),(206,230,53),(203,4,16),(259,34,68),(243,16,25),(256,54,198),(244,9,43),(260,0,24),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,2,1),(228,11,9),(251,11,17),(183,2,10),(212,0,11),(189,13,15),(234,14,16),(66,0,1),(138,0,3),(132,1,9),(229,8,85),(205,31,148),(206,49,161),(200,51,28),(258,33,54),(241,19,27),(256,201,146),(244,51,82),(260,0,25),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,4,6),(226,7,8),(250,8,13),(182,22,11),(216,6,21),(188,12,17),(235,5,10),(103,0,1),(135,12,5),(128,9,13),(229,216,21),(205,37,188),(206,162,21),(199,10,52),(257,84,5),(242,72,107),(256,141,88),(244,61,89),(260,0,26),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,5,7),(220,11,17),(249,5,17),(184,8,4),(214,31,17),(192,11,19),(231,19,4),(109,0,1),(149,0,11),(119,11,5),(229,52,151),(205,108,1),(206,147,44),(202,23,17),(259,67,23),(243,5,44),(256,64,27),(244,154,180),(260,0,27),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,3,6),(224,12,5),(247,5,18),(177,30,2),(209,4,31),(195,23,8),(233,16,1),(27,0,3),(154,5,7),(131,8,12),(229,173,262),(205,214,119),(206,149,64),(204,9,11),(257,100,23),(242,33,114),(256,28,202),(244,183,10),(260,0,28),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [1280585, 1390520, 1401545, 1406795, 1424540, 1458665, 1460765, 1479035, 1485755] [
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,0,6),(224,0,13),(247,17,6),(177,10,16),(209,0,24),(195,7,16),(233,8,17),(17,0,1),(154,11,1),(118,2,9),(229,163,253),(205,223,138),(206,219,137),(199,36,44),(257,0,76),(242,17,100),(256,154,129),(244,107,141),(260,0,29),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,3,1),(228,0,6),(251,14,4),(183,11,16),(212,7,20),(189,9,17),(234,12,2),(48,0,1),(137,0,2),(131,4,18),(229,275,155),(205,157,86),(206,131,60),(204,12,8),(257,29,6),(242,51,68),(256,62,145),(244,94,149),(260,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,4,6),(226,0,8),(250,15,6),(182,6,19),(216,9,3),(188,12,2),(235,20,10),(16,0,1),(135,10,3),(122,16,23),(229,7,171),(205,76,28),(206,94,46),(199,17,24),(257,60,44),(242,8,38),(256,177,56),(244,74,134),(260,0,49),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,5,6),(221,2,15),(248,16,6),(186,15,9),(208,5,1),(197,15,6),(239,10,1),(44,0,1),(157,2,4),(116,8,23),(229,137,20),(205,155,126),(206,22,272),(200,11,26),(258,14,5),(241,29,45),(256,12,114),(244,184,42),(260,0,50),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,0,6),(223,11,15),(246,12,5),(181,0,6),(213,24,27),(190,17,9),(236,16,8),(85,1,3),(144,16,18),(131,5,15),(229,110,1),(205,142,159),(206,189,209),(204,0,26),(257,38,21),(242,135,81),(256,123,17),(244,66,131),(260,0,51),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,5,1),(228,12,13),(251,5,7),(183,0,3),(212,24,10),(189,0,14),(234,15,11),(23,0,1),(148,2,3),(126,2,4),(229,231,146),(205,256,74),(206,205,16),(203,27,2),(259,70,71),(243,34,36),(256,97,25),(244,108,172),(260,0,52),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,5,6),(224,16,19),(247,22,24),(177,19,23),(209,32,9),(195,15,9),(233,15,9),(88,0,1),(154,4,8),(120,3,8),(229,121,31),(205,116,231),(206,233,54),(201,21,24),(257,19,25),(242,50,64),(256,191,134),(244,117,175),(260,0,53),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,0,1),(225,0,7),(252,6,8),(179,16,8),(215,8,1),(198,0,10),(240,8,4),(98,0,1),(136,1,6),(118,10,13),(229,134,50),(205,133,13),(206,194,61),(199,0,22),(257,24,33),(242,39,89),(256,119,68),(244,145,6),(260,0,54),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,3,6),(223,12,5),(246,27,8),(181,25,19),(213,2,18),(190,15,10),(236,15,10),(94,0,1),(145,0,3),(130,1,11),(229,93,14),(205,220,102),(206,122,10),(202,12,44),(259,17,26),(243,27,61),(256,107,60),(244,35,116),(260,0,55),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_11 : checkRows orbitTable [1595795, 1599995, 1600415, 1604090, 1605245, 1626770, 1638215, 1649765, 1655120] [
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,3,1),(218,8,17),(245,18,20),(178,22,20),(207,11,25),(194,18,15),(238,10,7),(69,0,2),(134,4,3),(123,8,7),(229,219,203),(205,271,167),(206,1,174),(200,17,38),(258,43,10),(241,38,33),(256,148,1),(244,101,186),(260,0,71),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,3,5),(227,1,8),(254,0,4),(180,2,1),(210,1,18),(191,8,7),(237,8,7),(20,5,1),(133,4,3),(122,0,8),(229,261,239),(205,281,193),(206,59,248),(199,39,3),(257,88,4),(242,30,28),(256,143,206),(244,112,197),(260,0,72),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,6,1),(218,16,9),(245,8,14),(178,10,9),(207,0,22),(194,6,3),(238,1,19),(93,0,1),(158,3,2),(126,1,3),(229,16,278),(205,204,104),(206,183,92),(203,23,7),(259,20,57),(243,46,45),(256,35,109),(244,187,83),(260,0,73),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(6,0,1),(173,4,5),(219,4,9),(255,6,9),(187,2,3),(217,8,2),(196,6,5),(230,9,8),(84,0,1),(163,1,3),(125,7,15),(229,23,3),(205,176,84),(206,164,82),(204,41,13),(257,27,87),(242,21,25),(256,2,76),(244,45,146),(260,0,74),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(6,0,1),(173,3,5),(219,6,11),(255,7,1),(187,4,5),(217,5,1),(196,9,8),(230,6,5),(14,0,1),(165,0,1),(116,16,3),(229,109,95),(205,79,280),(206,281,203),(200,34,7),(258,26,46),(241,39,40),(256,184,48),(244,13,121),(260,0,75),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,5,6),(226,3,6),(250,7,14),(182,15,9),(216,14,12),(188,6,5),(235,17,16),(36,0,4),(135,2,11),(125,14,5),(229,98,91),(205,160,129),(206,108,81),(204,37,27),(257,125,57),(242,82,128),(256,177,61),(244,24,134),(260,0,76),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,4,6),(223,14,2),(246,10,23),(181,1,3),(213,19,20),(190,7,8),(236,17,18),(97,0,1),(145,1,2),(129,2,3),(229,150,152),(205,276,278),(206,176,180),(203,24,25),(259,64,22),(243,49,3),(256,187,86),(244,93,188),(260,0,77),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,1,6),(223,17,13),(246,25,18),(181,12,18),(213,1,4),(190,12,13),(236,12,13),(15,0,1),(144,6,9),(124,4,6),(229,207,210),(205,235,264),(206,214,239),(201,27,1),(257,107,36),(242,76,26),(256,123,24),(244,15,131),(260,0,78),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,0,6),(221,13,12),(248,11,1),(186,14,4),(208,22,3),(197,13,14),(239,2,3),(83,0,1),(143,0,8),(125,19,17),(229,53,63),(205,149,203),(206,105,146),(204,21,39),(257,115,49),(242,86,49),(256,85,203),(244,0,115),(260,0,79),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_12 : checkRows orbitTable [1662365, 1667195, 1670240, 1674020, 1674755, 1680845, 1788155, 1789625, 1822595] [
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,4,5),(227,3,4),(254,15,9),(180,5,16),(210,9,14),(191,8,9),(237,6,7),(20,0,4),(133,5,1),(122,9,14),(229,57,69),(205,261,40),(206,111,175),(199,9,30),(257,82,17),(242,120,99),(256,103,16),(244,57,163),(260,0,80),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,5,6),(226,3,6),(250,20,14),(182,4,26),(216,0,8),(188,0,3),(235,19,1),(51,0,1),(141,8,6),(130,0,8),(229,159,168),(205,134,224),(206,217,5),(202,45,11),(259,75,43),(243,57,52),(256,38,176),(244,91,191),(260,0,81),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(2,0,1),(166,1,5),(222,2,5),(253,3,12),(185,11,9),(211,2,8),(193,0,1),(232,8,9),(55,0,1),(151,0,5),(117,2,4),(229,105,126),(205,244,41),(206,159,241),(204,36,7),(257,86,20),(242,29,23),(256,59,194),(244,132,27),(260,0,82),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,1,6),(223,3,13),(246,11,6),(181,4,5),(213,14,25),(190,17,18),(236,7,8),(85,0,2),(144,4,5),(131,1,17),(229,123,139),(205,52,139),(206,103,198),(204,43,30),(257,7,95),(242,87,88),(256,162,94),(244,60,167),(260,0,83),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,4,6),(221,11,1),(248,3,21),(186,18,19),(208,17,2),(197,9,11),(239,5,7),(28,0,1),(155,0,1),(121,22,16),(229,180,198),(205,44,135),(206,100,196),(202,22,58),(259,65,33),(243,38,42),(256,29,171),(244,153,59),(260,0,84),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(9,0,1),(175,3,5),(227,1,8),(254,6,4),(180,6,8),(210,4,15),(191,3,4),(237,11,12),(38,0,1),(159,0,1),(123,1,5),(229,80,107),(205,245,71),(206,267,104),(200,37,20),(258,27,1),(241,42,47),(256,71,8),(244,19,137),(260,0,85),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,3,7),(220,18,5),(249,1,22),(184,27,29),(214,32,12),(192,11,18),(231,20,4),(50,0,1),(149,5,7),(121,14,27),(229,0,76),(205,0,109),(206,85,193),(202,27,54),(259,27,18),(243,51,10),(256,64,111),(244,56,180),(260,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,4,6),(226,5,8),(250,2,19),(182,25,3),(216,15,26),(188,20,4),(235,18,2),(21,0,1),(135,4,7),(120,18,6),(229,116,194),(205,270,101),(206,74,188),(201,0,14),(257,58,50),(242,67,9),(256,11,51),(244,38,170),(260,0,98),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,2,6),(221,5,6),(248,17,20),(186,11,12),(208,15,12),(197,15,3),(239,13,1),(101,0,1),(157,1,3),(123,0,4),(229,158,237),(205,191,99),(206,254,166),(200,29,31),(258,48,49),(241,48,53),(256,12,92),(244,113,42),(260,0,99),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_13 : checkRows orbitTable [1827845, 1830890, 1835405, 1841495, 1850945, 1857665, 1860395, 1874465, 1883495] [
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,4,1),(225,6,8),(252,3,4),(179,3,6),(215,2,13),(198,9,13),(240,5,9),(19,0,1),(150,1,3),(121,10,23),(229,277,94),(205,268,201),(206,192,118),(202,4,9),(259,47,51),(243,73,83),(256,57,140),(244,17,159),(260,0,100),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,1,7),(220,4,10),(249,0,3),(184,18,28),(214,11,3),(192,14,1),(231,14,1),(24,0,1),(140,5,6),(125,0,9),(229,228,49),(205,81,18),(206,129,68),(204,44,6),(257,35,43),(242,54,75),(256,80,163),(244,64,194),(260,0,101),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(2,0,1),(166,3,5),(222,6,1),(253,7,9),(185,4,12),(211,14,12),(193,11,5),(232,4,10),(99,0,1),(162,0,3),(119,8,4),(229,24,127),(205,175,117),(206,75,20),(202,40,57),(259,41,45),(243,55,76),(256,45,136),(244,85,11),(260,0,102),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,3,6),(223,16,5),(246,22,1),(181,27,14),(213,6,3),(190,0,6),(236,19,5),(104,0,1),(156,0,1),(132,2,4),(229,215,38),(205,82,49),(206,252,218),(200,0,19),(258,6,9),(241,49,7),(256,93,180),(244,161,102),(260,0,103),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,0,1),(225,9,7),(252,7,13),(179,13,10),(215,11,10),(198,12,2),(240,2,6),(65,0,1),(152,1,3),(123,6,17),(229,103,218),(205,182,161),(206,249,237),(200,12,41),(258,39,45),(241,50,18),(256,132,18),(244,88,18),(260,0,104),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,3,6),(223,6,5),(246,4,13),(181,21,23),(213,7,8),(190,12,19),(236,6,13),(59,0,4),(144,3,7),(120,20,17),(229,65,183),(205,248,253),(206,181,186),(201,13,2),(257,77,96),(242,98,32),(256,123,13),(244,181,131),(260,0,105),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,2,6),(224,7,8),(247,23,9),(177,20,24),(209,12,14),(195,0,13),(233,11,24),(105,0,1),(139,4,5),(116,11,12),(229,279,112),(205,265,275),(206,247,258),(200,30,9),(258,22,29),(241,51,28),(256,168,66),(244,4,156),(260,0,106),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,4,1),(228,14,3),(251,12,22),(183,22,13),(212,12,16),(189,0,8),(234,3,11),(87,0,1),(148,0,6),(127,6,3),(229,245,86),(205,277,48),(206,142,199),(203,8,6),(259,40,54),(243,69,47),(256,97,4),(244,21,172),(260,0,107),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,3,6),(224,12,5),(247,5,18),(177,7,2),(209,37,7),(195,7,17),(233,7,17),(53,0,1),(154,0,9),(122,22,5),(229,106,230),(205,177,247),(206,25,102),(199,19,23),(257,64,92),(242,69,53),(256,28,158),(244,78,10),(260,0,108),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_14 : checkRows orbitTable [1985870, 1989335, 1997945, 2000990, 2039945, 2044775, 2046665, 2049815, 2056115] [
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,4,6),(223,0,2),(246,3,14),(181,9,22),(213,11,15),(190,17,11),(236,14,8),(85,0,4),(144,11,5),(131,6,10),(229,205,97),(205,218,267),(206,55,115),(204,16,5),(257,110,30),(242,124,24),(256,162,179),(244,196,167),(260,0,121),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,1,6),(223,7,13),(246,17,26),(181,16,11),(213,5,12),(190,4,16),(236,9,1),(82,0,2),(144,17,10),(118,19,7),(229,189,82),(205,232,4),(206,124,190),(199,47,33),(257,11,79),(242,109,14),(256,75,104),(244,124,86),(260,0,122),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(6,0,1),(173,6,5),(219,3,8),(255,8,3),(187,10,6),(217,3,9),(196,4,1),(230,2,10),(56,0,1),(146,0,3),(121,15,11),(229,11,206),(205,207,2),(206,165,255),(202,39,37),(259,73,30),(243,87,35),(256,122,149),(244,84,47),(260,0,123),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(3,0,1),(171,3,6),(226,4,12),(250,16,4),(182,21,20),(216,17,23),(188,6,19),(235,3,16),(36,3,2),(135,9,8),(125,3,2),(229,247,162),(205,15,111),(206,114,215),(204,33,32),(257,81,9),(242,74,2),(256,141,173),(244,129,89),(260,0,124),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,2,7),(220,15,7),(249,9,4),(184,7,10),(214,19,7),(192,16,8),(231,7,22),(86,0,1),(147,2,3),(132,6,5),(229,190,115),(205,5,208),(206,227,132),(200,18,2),(258,17,50),(241,54,1),(256,50,128),(244,193,171),(260,0,125),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(4,0,1),(174,2,6),(223,18,9),(246,9,7),(181,24,2),(213,21,13),(190,12,5),(236,0,13),(59,3,1),(144,8,12),(120,11,16),(229,2,214),(205,178,96),(206,45,251),(201,30,16),(257,55,134),(242,93,112),(256,199,69),(244,22,205),(260,0,126),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,4,6),(221,7,1),(248,8,4),(186,17,1),(208,19,14),(197,5,2),(239,14,11),(81,0,1),(143,12,2),(124,0,3),(229,156,77),(205,77,6),(206,156,90),(201,15,8),(257,13,104),(242,122,3),(256,40,124),(244,97,71),(260,0,127),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,7,6),(224,3,15),(247,14,11),(177,0,12),(209,26,19),(195,7,24),(233,0,17),(39,0,2),(154,6,12),(128,1,6),(229,113,45),(205,12,237),(206,56,280),(199,35,26),(257,45,128),(242,31,59),(256,191,67),(244,202,175),(260,0,128),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(5,0,1),(172,2,7),(220,9,7),(249,15,13),(184,0,15),(214,20,13),(192,6,2),(231,13,9),(41,0,2),(140,7,2),(120,4,23),(229,40,254),(205,173,120),(206,154,110),(201,25,20),(257,105,56),(242,123,22),(256,80,170),(244,12,194),(260,0,129),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_15 : checkRows orbitTable [2058845, 2067140, 2071655, 2072915, 2074385, 2077745] [
  [(0,0,0),(0,9,0),(1,4,17),(8,0,1),(176,2,1),(225,4,3),(252,11,10),(179,4,14),(215,15,12),(198,12,8),(240,10,6),(90,0,1),(152,0,2),(116,19,15),(229,252,192),(205,195,145),(206,224,185),(200,48,45),(258,32,12),(241,55,21),(256,132,9),(244,44,18),(260,0,130),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,5,6),(224,16,19),(247,22,24),(177,33,23),(209,23,22),(195,23,18),(233,6,1),(108,0,1),(154,14,10),(117,5,1),(229,55,276),(205,85,66),(206,107,95),(204,15,23),(257,130,93),(242,83,134),(256,191,84),(244,195,175),(260,0,131),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(10,0,1),(167,4,1),(218,11,15),(245,9,12),(178,13,11),(207,4,3),(194,11,9),(238,16,14),(34,2,1),(158,7,5),(121,12,25),(229,129,67),(205,179,169),(206,48,42),(202,2,13),(259,9,72),(243,75,30),(256,164,53),(244,16,199),(260,0,132),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(12,0,1),(170,0,6),(224,9,13),(247,19,20),(177,18,17),(209,11,10),(195,14,11),(233,13,10),(71,0,1),(142,0,11),(127,8,5),(229,224,169),(205,212,206),(206,121,117),(203,18,21),(259,56,29),(243,88,37),(256,54,159),(244,69,43),(260,0,133),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(7,0,1),(168,1,6),(221,3,8),(248,5,7),(186,20,21),(208,6,7),(197,0,16),(239,0,16),(54,0,1),(143,3,4),(118,12,4),(229,58,280),(205,197,200),(206,113,116),(199,5,14),(257,109,59),(242,117,52),(256,205,110),(244,49,23),(260,0,134),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(11,0,1),(169,3,1),(228,0,6),(251,0,4),(183,21,23),(212,23,25),(189,13,5),(234,6,16),(92,0,1),(138,5,6),(123,16,13),(229,37,259),(205,87,95),(206,221,232),(200,21,36),(258,44,31),(241,0,37),(256,201,106),(244,103,82),(260,0,135),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (forall_append (checkRows_sound orbitTable_ok rowChunk_10) (forall_append (checkRows_sound orbitTable_ok rowChunk_11) (forall_append (checkRows_sound orbitTable_ok rowChunk_12) (forall_append (checkRows_sound orbitTable_ok rowChunk_13) (forall_append (checkRows_sound orbitTable_ok rowChunk_14) (checkRows_sound orbitTable_ok rowChunk_15)))))))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  A249609OrbitProof.all_rows
