import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、129行の商のパリティを確かめる (148周期)。 -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393585 (column 23 adaptation)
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
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 545 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 545)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 545 - 90 + 90 = 3240 * r + 545 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (23, 5, [
  (10,14,0), (20,7,1), (30,15,1), (40,19,1), (50,21,1), (55,5,1),
  (60,22,1), (70,11,0), (80,17,0), (90,20,0), (100,10,1), (110,5,0)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (7436429, 244070, [
  (95,7129945,0), (360,7357176,0), (455,2926746,0), (720,6387207,1), (815,5190007,1), (1080,3477300,0),
  (1175,4543361,1), (1440,2184008,1), (1535,2603423,0), (1800,5740561,1), (1895,4220038,0), (2160,1537362,0),
  (2255,1633454,1), (2520,3800623,0), (2615,1310131,1), (2880,3153977,0), (2975,340162,0), (3240,1214039,1),
  (3335,4866684,1), (3600,2830654,0), (3695,3573392,0), (3960,244070,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (231905038365, 41213627083, [
  (44735,7994907644,0), (83160,41213627083,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (231905038365, 45796730608, [
  (82535,128988840704,1), (83160,45796730608,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (231905038365, 54046316953, [
  (67415,68491874174,0), (83160,54046316953,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (231905038365, 65045765413, [
  (74975,28160563154,0), (83160,65045765413,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (231905038365, 93461007268, [
  (59855,98740357439,1), (83160,93461007268,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (231905038365, 99877352203, [
  (29615,58409046419,0), (83160,99877352203,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (231905038365, 100793972908, [
  (37175,169320151724,1), (83160,100793972908,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (231905038365, 137458801108, [
  (6935,108823185194,1), (83160,137458801108,0)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (231905038365, 199789009048, [
  (22055,149154496214,0), (83160,199789009048,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (231905038365, 203455491868, [
  (52295,179402979479,1), (83160,203455491868,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (231905038365, 208955216098, [
  (14495,159237323969,1), (83160,208955216098,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (4958150707125, 28279053122, [
  (2619540,2672626096922,0), (13097700,3333712857872,0), (20956320,1350452575022,0), (29071355,4220996857846,1), (31434480,2011539335972,0), (33936215,2426618506696,1),
  (34054020,4655886379772,1), (60505835,254476292146,0), (70235555,1623870296971,0), (75474635,4268217340771,1), (195973475,632240155546,1), (196465500,28279053122,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (4958150707125, 41634341222, [
  (2619540,2685981385022,0), (13097700,3347068145972,0), (15717240,1033264482647,1), (18336780,3677611526447,1), (24104435,650302975321,1), (31434480,2024894624072,0),
  (36673560,2355438004547,1), (88470275,555862009471,1), (98199995,1925256014296,0), (103439075,4569603058096,0), (124769615,4711264506871,1), (179405735,3247429536196,0),
  (194000315,2822445189871,1), (196465500,41634341222,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (4958150707125, 118427247797, [
  (596615,2370439196971,0), (5239080,448970628272,0), (18336780,3754404433022,1), (26195400,1771144150172,1), (28814940,4415491193972,1), (34054020,4746034574447,1),
  (36673560,2432230911122,0), (91157855,623281328746,0), (125960315,1898234367721,1), (150658835,2323218714046,0), (152529935,4684242860296,0), (155523695,528840362896,1),
  (186958175,1520470504321,1), (196465500,118427247797,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (4958150707125, 131782535897, [
  (1991435,4412823589096,1), (2619540,2776129579697,0), (7858620,3106672960172,0), (15717240,1123412677322,0), (23575860,4098303101597,1), (26195400,1784499438272,1),
  (58124435,871287369721,1), (77958095,3090650067196,1), (84694055,3657295862296,1), (109392575,4082280208621,0), (114257435,2287901857471,0), (144195035,399082540471,1),
  (180494375,4554485037871,0), (196465500,131782535897,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (4958150707125, 148476646022, [
  (5239080,479020026497,0), (7858620,3123367070297,1), (23575860,4114997211722,1), (26195400,1801193548397,1), (34054020,4776083972672,1), (79420955,4847554807171,1),
  (110855435,881034241471,0), (130689095,3100396938946,1), (140793035,3950365631596,1), (157258715,928254724396,1), (165491555,4375349977921,1), (195054935,3005955973096,1),
  (196465500,148476646022,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (4958150707125, 208575442472, [
  (5053235,1805099897446,1), (7858620,3183465866747,1), (10478160,869662203422,0), (23575860,4175096008172,1), (28814940,4505639388647,0), (29751755,2230084243771,0),
  (51082295,2371745692546,1), (85884755,3646698731521,1), (150250595,3552257765671,0), (179813975,2182863760846,0), (196465500,208575442472,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (4958150707125, 251980128797, [
  (2619540,2896327172597,1), (5239080,582523509272,1), (13047935,2021376760171,1), (13097700,3557413933547,0), (20956320,1574153650697,0), (26195400,1904697031172,1),
  (31434480,2235240411647,0), (49347275,1218628550446,1), (54212135,4382400906421,0), (57580115,4665723803971,1), (123442835,2493581589421,1), (163110155,1974156277246,1),
  (167975015,179777926096,1), (196465500,251980128797,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (4958150707125, 268674238922, [
  (2619540,2913021282722,0), (9645935,2985798612796,1), (13097700,3574108043672,0), (23575860,4235194804622,1), (31434480,2251934521772,1), (80373515,3977428754221,1),
  (102078275,3599664890821,0), (135009635,2513593783546,0), (196007495,2135829920146,1), (196465500,268674238922,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (4958150707125, 328773035372, [
  (13097700,3634206840122,1), (15717240,1320403176797,0), (28814940,4625836981547,0), (55402835,707083687771,1), (70371635,4720824736396,0), (104799875,1557052380421,1),
  (119768675,612642721921,0), (182637635,2595903004771,0), (196465500,328773035372,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (4958150707125, 569168221172, [
  (4542935,4300693087921,1), (10478160,1230254982122,1), (15717240,1560798362597,1), (26195400,2221885123547,1), (58804835,3356283429421,1), (60675935,759156868546,0),
  (110072975,1609125561196,1), (114937835,4772897917171,0), (121673795,381393005146,0), (196465500,569168221172,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (4958150707125, 642622305722, [
  (2297615,843104393746,0), (7162475,4006876749721,1), (10478160,1303709066672,1), (18336780,4278599490947,0), (23575860,4609142871422,0), (28814940,4939686251897,0),
  (28867235,3629112886321,1), (31860995,4431861096046,0), (33732095,1834734535171,1), (36673560,2956425969047,1), (102962795,4904065925296,1), (142630115,4384640613121,1),
  (196465500,642622305722,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (4958150707125, 672671703947, [
  (7858620,3647562128222,0), (18336780,4308648889172,0), (23575860,4639192269647,0), (31434480,2655931986797,0), (73263335,414747871,1), (97961855,425399094196,0),
  (102826715,3589171450171,0), (119292395,567060542971,0), (129396335,1417029235621,1), (143990915,992044889296,0), (196465500,672671703947,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (4958150707125, 719415212297, [
  (2619540,3363762256097,0), (4985195,2203954332271,1), (10478160,1380501973247,1), (13097700,4024849017047,1), (34922795,315135015271,1), (36673560,3033218875622,0),
  (91055795,1731749503021,0), (99288635,220694049421,0), (150556775,3431686888321,1), (155421635,1637308537171,1), (170390435,692898878671,1), (196465500,719415212297,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (4958150707125, 943116287972, [
  (13097700,4248550092722,0), (15717240,1934746429397,0), (17028275,3730646256721,0), (23764235,4297292051821,1), (31434480,2926376570822,0), (66425315,4580614949371,1),
  (149127935,3825087222571,1), (196465500,943116287972,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (4958150707125, 1153462075547, [
  (2619540,3797809119347,1), (5239080,1484005456022,1), (7468655,2808447022996,1), (20956320,2475635597447,1), (42271115,4083400061971,0), (138071435,22438530421,0),
  (147801155,1391832535246,0), (174370775,4177841027821,0), (196465500,1153462075547,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (4958150707125, 1170156185672, [
  (2619540,3814503229472,1), (8931515,2409634064221,0), (13097700,4475589990422,1), (31434480,3153416468522,0), (58702775,2740177444696,0), (119700635,2362413581296,1),
  (190802435,2834618410546,0), (196465500,1170156185672,1)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (4958150707125, 1183511473772, [
  (2619540,3827858517572,0), (20956320,2505684995672,1), (22301375,3351575897746,1), (42135035,612787888096,0), (78434375,4768190385496,1), (192197255,565567405171,1),
  (196465500,1183511473772,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (4958150707125, 1393857261347, [
  (2619540,4038204305147,1), (15717240,2385487402772,0), (26195400,3046574163722,1), (36673560,3707660924672,0), (37440275,2207645700721,1), (52409075,1263236042221,1),
  (72242735,3482598739696,1), (93573275,3624260188471,0), (126504635,2538189081196,1), (187502495,2160425217796,1), (192741575,4804772261596,1), (196465500,1393857261347,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (4958150707125, 1410551371472, [
  (2619540,4054898415272,1), (7858620,4385441795747,0), (15717240,2402181512897,0), (20956320,2732724893372,0), (34038275,4896641712346,0), (36673560,3724355034797,1),
  (65472755,930121146646,0), (78570455,2582838049021,0), (105140075,410695834471,1), (124973735,2630058531946,0), (134703455,3999452536771,0), (149672255,3055042878271,1),
  (184100495,4849421229421,0), (196465500,1410551371472,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (4958150707125, 1620897159047, [
  (2619540,4265244202847,0), (10478160,2281983919997,0), (22981775,2171851869571,1), (26195400,3273614061422,1), (69010835,2738497664671,1), (98948435,849678347671,1),
  (125143835,4155112152421,0), (155081435,2266292835421,0), (159946295,471914484271,1), (191380775,1463544625696,1), (196465500,1620897159047,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (4958150707125, 3196821154847, [
  (10478160,3857907915797,0), (15717240,4188451296272,0), (41624735,162233556946,1), (74556095,4034313156796,1), (91021775,1012202249596,1), (125824235,2287155288571,0),
  (196465500,3196821154847,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (4958150707125, 3407166942422, [
  (20956320,4729340464322,1), (155931935,1707817822171,0), (165661655,3077211826996,0), (196465500,3407166942422,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (14874452121375, 83198129737, [
  (34684655,14466901232666,0), (75218220,6599624773387,0), (144705335,584079252716,0), (353637900,83198129737,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (14874452121375, 184855928287, [
  (24698520,326517377062,0), (37047780,7834574162137,1), (42661080,8542881406012,1), (84199500,10809464586412,1), (90273335,12623871474866,0), (106652700,13642693561912,0),
  (116756640,8967865752337,0), (129566435,7665720767741,1), (278880215,3699200202041,1), (318173315,13615501616291,0), (326031935,12623871474866,0), (333890555,11632241333441,1),
  (341749175,10640611192016,0), (353637900,184855928287,0)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (14874452121375, 259575032362, [
  (25821180,6492678778462,1), (26943840,12584121075787,0), (38170440,14000735563537,1), (53887680,10034214997837,0), (69604920,6067694432137,1), (91838255,11311714419041,0),
  (95426100,12300798178237,0), (194000315,13294974701891,0), (201858935,12303344560466,1), (217576175,10320084277616,0), (241152035,7345193853341,0), (296162375,403782863366,0),
  (351172715,8336823994766,0), (353637900,259575032362,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (14874452121375, 267725076187, [
  (1122660,6359167373512,1), (1991435,4420385759441,1), (12349260,7775781861262,0), (16839900,2392646807812,0), (17962560,8484089105137,1), (41284535,14336687173691,1),
  (97671420,9617380695337,0), (112266000,14433869953687,1), (143446595,1445495335166,1), (222032795,6403646042291,1), (261325895,1445495335166,0), (277043135,14336687173691,1),
  (324194855,8386906325141,1), (353637900,267725076187,1)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (14874452121375, 411315161287, [
  (4490640,9902632229212,1), (9782015,8156527605416,0), (25821180,6644418907387,1), (48274380,9477647882887,1), (53887680,10185955126762,0), (72650975,223486474016,1),
  (80509595,14106308453966,1), (96548760,3669528483112,1), (113388660,5794450214737,1), (166954415,3198376898291,0), (198388895,14106308453966,1), (206247515,13114678312541,1),
  (253399235,7164897463991,1), (353637900,411315161287,0)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (14874452121375, 687670082437, [
  (11226600,2104284570187,1), (16839900,2812591814062,1), (27302315,4510533954116,0), (42661080,9045695560162,0), (43019555,2527273671266,0), (48274380,9754002804037,0),
  (58736795,544013388416,0), (66595415,14426835368366,0), (75218220,7204096726087,0), (95426100,12728893228312,1), (107775360,5362497892012,0), (113747135,8477054519816,1),
  (153040235,3518903812691,1), (231626435,8477054519816,1), (270919535,3518903812691,1), (353637900,687670082437,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (14874452121375, 755670066412, [
  (16839900,2880591798037,0), (22453200,3588899041912,1), (33679800,5005513529662,1), (42661080,9113695544137,1), (49397040,1038992963962,1), (88062035,12573789144491,0),
  (90935460,3305576144362,1), (96548760,4013883388237,1), (205941335,12573789144491,1), (221658575,10590528861641,1), (229517195,9598898720216,0), (245234435,7615638437366,1),
  (268810295,4640748013091,1), (315962015,13565419285916,0), (323820635,12573789144491,0), (353637900,755670066412,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (14874452121375, 1097785264837, [
  (38170440,14838945796012,0), (74095560,1522769611162,1), (84199500,11722393922962,1), (86531135,7886083021391,1), (204410435,7886083021391,1), (227986295,4911192597116,1),
  (259420775,944672031416,0), (353637900,1097785264837,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (14874452121375, 1301909644912, [
  (1685255,4871126732816,1), (4490640,10793226712837,0), (25261115,1896236308541,1), (41538420,3568492825312,1), (42661080,9659935122637,0), (58378320,5693414556937,1),
  (115633980,3993477171637,0), (119564555,4871126732816,0), (166716275,13795798005641,1), (221726615,6854387015666,0), (347464535,5862756874241,0), (353637900,1301909644912,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (14874452121375, 1455578410162, [
  (16839900,3580500141787,0), (28066500,4997114629537,0), (44906400,7122036361162,0), (54280175,7435342048016,1), (60623640,3155515795462,0), (71850240,4572130283212,1),
  (76340880,14063447351137,0), (77856035,4460451623741,1), (117149135,14376753037991,0), (227169815,493931058041,0), (235028435,14376753037991,1), (313614635,4460451623741,1),
  (329331875,2477191340891,1), (353637900,1455578410162,1)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (14874452121375, 1513561928062, [
  (37047780,9163280161912,0), (41538420,3780145108462,1), (85986815,13976094394991,1), (107775360,6188389737637,0), (113388660,6896696981512,0), (156714395,5051423122166,1),
  (196007495,93272415041,0), (251017835,8026313546441,1), (258876455,7034683405016,1), (353637900,1513561928062,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (14874452121375, 1675940663812, [
  (9747995,8206609935791,1), (12349260,9183997448887,0), (22453200,4509169639312,0), (23575860,10600611936637,0), (33679800,5925784127062,1), (143344535,6223349652941,1),
  (221930735,11181500360066,0), (284799695,3248459228666,0), (339810035,11181500360066,1), (353637900,1675940663812,1)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (14874452121375, 1883922316537, [
  (21314795,8697416773466,1), (48274380,10950255038137,0), (74095560,2308906662862,1), (90935460,4433828394487,0), (116756640,10666932140587,1), (139194095,8697416773466,1),
  (249214775,9689046914891,1), (264932015,7705786632041,1), (351376835,11672307197741,1), (353637900,1883922316537,0)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (14874452121375, 1896551773762, [
  (4490640,11387868841687,0), (20362235,14066242589666,0), (43938095,11091352165391,0), (51642360,14362759265962,1), (78586200,11812853188012,0), (95426100,13937774919637,0),
  (101039400,14646082163512,0), (102162060,5863072339462,0), (138241535,14066242589666,0), (177534635,9108091882541,1), (350424275,2166680892566,1), (353637900,1896551773762,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (14874452121375, 2426491264612, [
  (10103940,12626115576412,1), (11517035,3288525092966,1), (16839900,4551412996237,0), (19375655,2296894951541,0), (63991620,7526303420512,1), (70727580,14326052961712,0),
  (82244615,9238305941516,1), (92058120,11067839639887,1), (129396335,3288525092966,1), (176548055,12213196365791,1), (223699775,6263415517241,1), (353637900,2426491264612,0)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (14874452121375, 2428482115012, [
  (4490640,11919799182937,0), (4747055,11271648554741,0), (12605675,10280018413316,1), (15717240,13336413670687,1), (47151720,5403372539287,0), (75218220,8944908758662,0),
  (96548760,5686695436837,0), (114767735,12263278696166,0), (161919455,6313497847616,1), (287657375,5321867706191,0), (295515995,4330237564766,0), (353637900,2428482115012,1)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (14874452121375, 2473276249012, [
  (4490640,11964593316937,0), (11226600,3889890736762,1), (16839900,4598197980637,0), (28066500,6014812468387,1), (44958695,2978014644641,1), (107775360,7148104058587,1),
  (139262135,5952905068916,1), (217848335,10911055776041,1), (257141435,5952905068916,1), (312151775,13885946200316,0), (335727635,10911055776041,1), (353637900,2473276249012,0)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (14874452121375, 3460426977037, [
  (5613300,4168734220912,1), (10103940,13660051288837,0), (31434480,10401837967012,0), (42509255,2617421865941,1), (59500980,13943374186387,0), (79708860,4593718567237,0),
  (80831520,10685160864562,0), (105378215,9558832855916,0), (113236835,8567202714491,1), (152529935,3609052007366,0), (176105795,634161583091,0), (262550615,4600682148791,1),
  (325419575,11542093138766,0), (353637900,3460426977037,1)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (14874452121375, 4006044414787, [
  (5613300,4714351658662,1), (8981280,8114226429262,1), (31434480,10947455404762,0), (37047780,11655762648637,1), (89388815,43190084666,0), (96548760,7264257736612,0),
  (97247435,13926012064616,0), (105530040,11372439751087,0), (136540535,8967861357491,0), (246561215,9959491498916,0), (270137075,6984601074641,0), (277995695,5992970933216,1),
  (285854315,5001340791791,1), (353637900,4006044414787,0)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (14874452121375, 4651391014762, [
  (1122660,10742833312087,0), (5613300,5359698258637,1), (63991620,9751203170662,0), (80781755,1806088113866,1), (135792095,9739129245266,1), (269388635,7755868962416,1),
  (308681735,2797718255291,1), (353637900,4651391014762,0)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (14874452121375, 4764745059412, [
  (17028275,1124968420766,0), (56321375,11041269835016,0), (64179995,10049639693591,1), (107775360,9439572868987,1), (111143340,12839447639587,1), (116756640,13547754883462,0),
  (158483435,13024530117866,0), (353637900,4764745059412,1)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (14874452121375, 7489908186637, [
  (8981280,11598090201112,0), (25821180,13723011932737,0), (58378320,11881413098662,1), (84796115,12754085533841,0), (92654735,11762455392416,1), (202675415,12754085533841,1),
  (218392655,10770825250991,1), (353637900,7489908186637,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (24350029028325, 91017655882, [
  (249480,17483895533257,1), (498960,10526744382307,1), (748440,3569593231357,1), (778055,23370353185301,1), (1247400,14005319957782,0), (1496880,7048168806832,1),
  (1746360,91017655882,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (24350029028325, 379753177957, [
  (143015,23755333881401,1), (249480,17772631055332,1), (498960,10815479904382,1), (997920,21251206630807,0), (1247400,14294055479857,1), (1496880,7336904328907,0),
  (1746360,379753177957,0)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (24350029028325, 599742147157, [
  (74975,8067370515326,0), (249480,17992620024532,1), (498960,11035468873582,0), (748440,4078317722632,0), (997920,21471195600007,1), (1496880,7556893298107,0),
  (1746360,599742147157,0)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (24350029028325, 764733874057, [
  (249480,18157611751432,0), (460535,12975874390601,0), (498960,11200460600482,0), (748440,4243309449532,1), (997920,21636187326907,0), (1247400,14679036175957,0),
  (1746360,764733874057,0)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (24350029028325, 970973532682, [
  (249480,18363851410057,1), (505895,7201163949101,0), (748440,4449549108157,0), (997920,21842426985532,1), (1496880,7928124683632,1), (1746360,970973532682,0)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (24350029028325, 1163463880732, [
  (249480,18556341758107,1), (498960,11599190607157,1), (664655,9222312603626,0), (748440,4642039456207,0), (997920,22034917333582,0), (1496880,8120615031682,0),
  (1746360,1163463880732,0)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (24350029028325, 2002171825807, [
  (249480,19395049703182,0), (498960,12437898552232,1), (732695,12205912998401,0), (748440,5480747401282,0), (997920,22873625278657,1), (1247400,15916474127707,1),
  (1496880,8959322976757,1), (1746360,2002171825807,1)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (24350029028325, 2015921136382, [
  (249480,19408799013757,0), (498960,12451647862807,1), (619295,12879629216576,0), (748440,5494496711857,1), (997920,22887374589232,1), (1247400,15930223438282,1),
  (1496880,8973072287332,1), (1746360,2015921136382,0)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (24350029028325, 2139664931557, [
  (249480,19532542808932,1), (748440,5618240507032,1), (997920,23011118384407,0), (1247400,16053967233457,1), (1345055,16825681351601,1), (1496880,9096816082507,1),
  (1746360,2139664931557,0)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (24350029028325, 2249659416157, [
  (249480,19642537293532,0), (437855,24332804925551,1), (498960,12685386142582,0), (997920,23121112869007,1), (1247400,16163961718057,0), (1496880,9206810567107,0),
  (1746360,2249659416157,0)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (24350029028325, 3143364603532, [
  (52295,6719938078976,1), (498960,13579091329957,1), (748440,6621940179007,1), (997920,24014818056382,0), (1247400,17057666905432,0), (1496880,10100515754482,0),
  (1746360,3143364603532,0)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (24790753535625, 239875667026, [
  (3742200,5670231203401,0), (4883135,3364378014068,0), (7264535,20427210223568,0), (7484400,11100586739776,1), (8845200,24539760150901,0), (11176835,9964047090068,0),
  (12757500,24778662198901,1), (12927600,17431491011776,0), (13558235,18404008504568,1), (16109735,23905288086443,0), (16329600,10609717688026,1), (17130335,883902843818,0),
  (17350200,11796762239026,0), (18491135,16177366760318,1), (18661235,15394402626443,1), (20362235,23732644028318,1), (21942900,6359874224776,0), (25125035,14743954472318,0),
  (25975535,21607722296693,0), (32439335,23112991841318,1), (36351635,10494111009068,1), (39073235,122402565818,1), (40604135,4932172704068,1), (42985535,14449992967943,1),
  (43205400,22467098242276,0), (43836035,15924466545443,1), (47457900,3700222518526,1), (47968200,15072333287776,1), (48648600,21252990568651,0), (54212135,10200149504693,0),
  (54382235,794314575818,0), (56083235,17755426772693,1), (57323700,16252845360901,1), (57444035,23348161044818,1), (58464635,1404634651568,0), (61236000,1401723517651,1),
  (64248035,2808184183568,1), (65608835,21335224648193,1), (66509100,6456928181776,0), (68160335,14980056886943,0), (68840735,8614623803318,0), (69691235,21945544723943,1),
  (75524400,7241758737901,0), (76325135,14044979339693,0), (79096500,14629991214526,0), (79557035,22881555482318,0), (80287200,16014876524026,0), (83178900,3210286677901,0),
  (84199500,10864484325151,0), (86020835,14686095382568,1), (87771600,2084834061151,1), (88792200,23751196750276,1), (89082635,21072059110943,1), (89472600,24542559784276,0),
  (89933135,20390814989693,1), (90103235,22841427403943,0), (93044700,10373615273401,0), (93165035,7670214144818,1), (95886635,3765658797818,1), (96446700,318265401526,1),
  (96957000,10612517321401,0), (97417535,1030416990443,1), (101209500,19869971681401,1), (102060000,20859175473901,0), (103881335,21937145823818,0), (106432835,24204848857568,0),
  (106482600,4445858207401,0), (106943135,16466662209068,0), (107113235,24306568870193,0), (107333100,16213650493651,0), (114647400,4241484971026,0), (119190335,24764775532568,1),
  (119920500,22230995827651,0), (120090600,18117401188651,0), (121741835,86007331943,0), (123492600,5906333618026,0), (124293335,18521593106318,0), (124973735,12156160022693,1),
  (125654135,17647174282193,0), (128886035,15705161931068,1), (132167700,906188410276,0), (136200335,7906316559443,1), (137270700,10074987713401,0), (138121200,20764921150276,0),
  (141353100,15901024766776,1), (142203600,8267357764276,1), (142373700,5231621974651,0), (143684735,13336672095818,0), (146746535,10021906179818,1), (146966400,11651181303526,1),
  (147767135,16102709870318,1), (150148535,24542671284818,0), (150999035,4459967874818,0), (151729200,6412134047776,1), (154791000,13206844248901,0), (154911335,9086828632568,0),
  (155641500,7728894945151,1), (155811600,14393888799901,1), (160744500,21209129645776,0), (163246235,3057351553943,0), (164826900,13023001657276,1), (168228900,7279087182901,0),
  (169589700,5628236702776,1), (171411035,6433709404193,0), (172771835,19571455621943,0), (175323335,3515558216318,1), (177244200,20998223931526,0), (177924600,19633869266776,0),
  (178555235,14507852057693,0), (178605000,5335208409526,1), (180256235,211057622693,1), (181106735,15697696242068,0), (182687400,12239104312276,0), (183197700,4209755792776,0),
  (186089400,16195919482276,0), (186259500,6693030596401,0), (191362500,4005382556401,1), (192042900,13419616385401,0), (192163235,21931546557068,1), (195785100,18849971921776,1),
  (195955200,23359248077776,0), (196465500,239875667026,0)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (24790753535625, 486347094151, [
  (630635,6681528802943,0), (850500,6864845133526,0), (4032635,3956552317943,0), (4252500,9743801454151,0), (4883135,5431025895443,1), (5443200,1427957119276,0),
  (7434635,6620870079818,0), (9816035,17216549193068,1), (10546200,15986050669276,1), (14798700,2608469192401,1), (17690400,18906068279401,0), (18540900,8038824728776,1),
  (19051200,9710205853651,0), (21723035,23847014236193,0), (23594135,6611537968568,0), (23643900,22596918278776,1), (25125035,13577025805568,1), (25975535,18285075931193,0),
  (26705700,17535181136776,0), (28406700,10890717926776,0), (31588835,16160154199568,0), (36401400,21267092425651,0), (36571500,19309215485401,1), (37372235,3551538689693,1),
  (41164200,10638750923026,0), (42985535,1426616958068,1), (45416700,19896205283026,0), (45537035,14472908485568,0), (45756900,22447604498776,1), (46267200,20885409075526,1),
  (50009400,1525011076276,0), (58004100,22679974068901,1), (60165635,7498088537318,1), (61016135,8972562114818,0), (62547035,15938049951818,1), (64297800,18143634790276,1),
  (68380200,3490353705526,0), (70711835,19314407802068,1), (71952300,10878586182151,1), (72072635,7661400484193,0), (72412835,16874060710193,1), (72632700,20292820011151,0),
  (73143000,12263471491651,0), (75304535,8952964681193,1), (76885200,17693827028026,1), (77175635,16508241949193,0), (79557035,13091756020568,1), (81988200,21473332084276,1),
  (85170335,10966834288943,0), (85850735,12146413150943,0), (85900500,6622210241026,0), (89812800,6861112289026,0), (90953735,5903230724693,1), (96737135,15929651051693,0),
  (99848700,7755128546776,0), (102740400,18663433386901,0), (103030835,8517155085818,1), (103250700,20334814511776,0), (103590900,13185484083151,0), (103881335,12147346362068,0),
  (106992900,974416512526,0), (107673300,23322956534026,1), (107843400,8430773401276,1), (108133835,21675431948318,0), (111876035,11995232948693,1), (112606200,21515326584901,1),
  (112946400,14365996156276,1), (113747135,19550510216693,0), (114427535,3484347488693,0), (115107935,7897502898818,1), (116008200,20082847508026,1), (117709200,15594101996776,0),
  (125533800,13916188394026,1), (125654135,24025257561068,1), (125824235,14619422632193,0), (125994335,17070035046443,0), (126214200,2851104084901,1), (126384300,893227144651,1),
  (129226235,15128022695318,1), (132458135,20731022289818,0), (135739800,2073739217776,1), (138971700,6910572478651,1), (139141800,2796977839651,1), (139822200,7899776271151,0),
  (143684735,16481178826568,0), (144585000,2660729015401,1), (146746535,8854977513068,1), (147767135,3079333860443,0), (148617635,16410254781068,1), (148667400,10642483767526,1),
  (149468135,21118304906693,1), (150148535,13675012973693,0), (150318635,16125625387943,1), (150999035,11915910003068,1), (156321900,19545317900026,0), (157172400,5444497801276,0),
  (157682700,9271596624901,0), (158143235,8133605313443,1), (160574400,11557030670026,0), (161424900,14701952161276,1), (163926635,3070001749193,0), (164607035,21495322201193,1),
  (164777135,9933769573568,0), (164947235,9150805439693,1), (165627635,13563960849818,0), (168179135,22298816979818,0), (169589700,11264002376776,1), (170440200,4708194223651,0),
  (171290700,16475986509901,0), (171460800,1583803377151,1), (174472835,12730603315193,0), (174862800,23864218986526,0), (175203000,7014158913526,1), (175323335,10971500344568,0),
  (179115300,2941625564026,0), (179285400,13918054816276,1), (180256235,13056293997818,1), (180306000,12949381668526,0), (181787135,2776040244818,0), (182807735,16401855880943,0),
  (182857500,8371981100401,0), (183318035,22675834274318,0), (183488135,11114281646693,1), (185189135,5440358006693,1), (185869535,10931372266193,0), (186039635,18771278927318,1),
  (187570535,16036037119943,0), (188421035,14276934149318,0), (188640900,15098566889401,1), (192333335,14592359509568,0), (192723300,19846745093401,0), (193013735,23316950317193,1),
  (193063500,1918826171026,1), (193183835,13911115388318,1), (196295400,5677800582526,1), (196465500,486347094151,0)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (193367877577875, 1167128394119, [
  (10103940,61939889918594,1), (15343020,14672186510669,0), (20804495,52308640680367,1), (30311820,183485412967544,1), (32182920,180416081577419,0), (43783740,6691924896344,1),
  (45654840,3622593506219,0), (52390800,108593727048494,1), (59126760,20196983012894,1), (61220255,173854163729317,0), (67956215,129655791711517,1), (102910500,25721779515119,0),
  (106278480,174891285075194,1), (119598575,48625443012217,1), (122966555,26526257003317,1), (142051775,30209454671467,1), (160014335,170170966061167,1), (186958175,186745355567842,1),
  (199307435,41259047675917,0), (216147335,124130995209292,0), (263299055,8110268662567,0), (353637900,1167128394119,0)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (193367877577875, 1198670930144, [
  (5053235,24429891532117,0), (8232840,65040763844744,0), (8421215,2330705523217,1), (17402495,72311461218067,0), (21893135,107301839065492,0), (52016580,70565560346969,1),
  (57255660,23297856939044,0), (65488500,87139949853644,0), (74658155,83361054222517,1), (80831520,100645007970194,1), (104969975,77836257720292,1), (107775360,133793786983544,0),
  (111143340,89595414965744,1), (114511320,45397042947944,1), (116008200,4268002320269,1), (142017755,28113089200267,0), (162225635,88885850724742,1), (166716275,123876228572167,1),
  (236321195,182807391262567,0), (353637900,1198670930144,0)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (193367877577875, 2783076778169, [
  (10103940,63555838302644,0), (13471920,19357466284844,1), (18711000,165457640454794,1), (20207880,124328599827119,0), (33051695,40014330677392,1), (40910315,52905522515917,1),
  (42286860,49436913908069,1), (52390800,110209675432544,0), (53887680,69080634804869,1), (69230700,82585692921419,0), (75966660,187556826463694,1), (79334640,143358454445894,0),
  (80831520,102229413818219,1), (87567480,13832669782619,0), (100411295,178134243233017,1), (104407380,179576564849369,0), (109646460,132308861441444,0), (141949715,163401452560417,1),
  (152053655,97103894533717,1), (182365475,91579098031492,1), (194714735,139460667717442,1), (209309315,108153487538167,0), (253093055,14231947000342,0), (262074335,84212702695192,1),
  (273300935,75004708524817,0), (278914235,167084650228567,1), (285650195,122886278210767,0), (305858075,183659039735242,0), (310348715,25281540004792,0), (353637900,2783076778169,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (193367877577875, 5381696476844, [
  (5239080,151481870646794,0), (32182920,184630649660144,1), (43461815,69691004379067,0), (53887680,71679254503544,0), (54688415,60483010208692,1), (67037675,108364579894642,0),
  (70727580,44055271992419,1), (72598680,40985940602294,0), (84199500,60629661499094,1), (89438580,13361958091169,1), (90935460,165600795041369,1), (97671420,77204051005769,0),
  (104407380,182175184548044,0), (106278480,179105853157919,1), (113014440,90709109122319,1), (165831755,104681382226492,0), (169199735,82582196217592,1), (206247515,32859027697567,0),
  (211860815,124938969401317,1), (223087415,115730975230942,1), (245540615,97314986890192,0), (312900215,42067021867942,0), (323004155,169137341419117,0), (337598735,137830161239842,1),
  (344334695,93631789222042,1), (353637900,5381696476844,0)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (193367877577875, 7902673009919, [
  (10103940,68675434534394,0), (11600820,27546393906719,1), (32711495,38267359451392,1), (33679800,146022585565544,0), (40415760,57625841529944,0), (42815435,165337679002567,0),
  (52016580,77269562426744,1), (67359600,90774620543294,0), (68856480,49645579915619,0), (80985875,172704074338867,1), (92432340,126992730946769,0), (95800320,82794358928969,0),
  (103439075,154288085998117,1), (109272240,99368748435644,1), (111143340,96299417045519,1), (116008200,10972004400044,0), (138241535,183753667343317,1), (143854835,82465731469192,0),
  (202233155,150604888329967,1), (211214435,27217766446942,1), (232544975,145080091827742,1), (242648915,78782533801042,1), (252752855,12484975774342,0), (305517875,181912068509242,0),
  (326848415,106406516312167,1), (329093735,27217766446942,1), (353637900,7902673009919,0)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (193367877577875, 9683613120869, [
  (6735960,114654746663144,0), (8251115,71678184148642,0), (13471920,26258002627544,0), (16839900,175427508187619,1), (18355055,5380626121942,0), (22078980,128159804779694,0),
  (22845695,40371003969367,1), (55758780,72911839757444,0), (72598680,45287857246319,0), (84199500,64931578143119,0), (99542520,78436636259669,0), (101039400,37307595631994,0),
  (102554555,33004608633067,0), (107775360,142278729174269,0), (116382420,50812653748544,0), (117149135,1697428453792,1), (133989035,84569375987167,1), (164300855,79044579484942,0),
  (176650115,126926149170892,0), (260849615,154550131682017,1), (285548135,56945393476042,0), (319227935,29321410964917,0), (342803795,67994986480492,1), (353637900,9683613120869,1)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (193367877577875, 16986923385119, [
  (2705855,172434749608192,0), (4864860,125027388317519,0), (7196495,14057249877742,0), (37047780,110908463922944,1), (48648600,130552184819744,1), (55384560,42155440784144,0),
  (57255660,39086109394019,0), (63991620,144057242936294,1), (67359600,99858870918494,1), (90273335,177959546110417,1), (101039400,44610905896244,0), (112640220,64254626793044,1),
  (114511320,61185295402919,0), (123953135,150335563599292,0), (202539335,85879604406667,0), (259794995,96929197411117,0), (282248195,78513209070367,0), (309192035,95087598577042,0),
  (333890555,190850737948942,1), (339503855,89562802074817,0), (346239815,45364430057017,0), (353637900,16986923385119,0)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (193367877577875, 20929740388244, [
  (47151720,175624042450544,1), (49022820,172554711060419,0), (50519700,131425670432744,1), (63991620,148000059939419,1), (65812955,6472483138192,1), (77463540,164574449446094,0),
  (86070600,73108374020369,1), (90935460,181148838952769,0), (97671420,92752094917169,1), (102860735,150117192196042,1), (109646460,150455525051519,0), (116382420,62058781015919,1),
  (130927235,30413267981167,1), (144399155,135384401523442,1), (147767135,113285215514542,1), (244315895,188790767711617,1), (255542495,179582773541242,0), (258910475,157483587532342,0),
  (295958255,107760419012317,0), (312798155,190632366545692,1), (318411455,89344430671567,1), (353637900,20929740388244,0)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (193367877577875, 25712074119419, [
  (10103940,86484835643894,0), (18711000,188386637796044,1), (21620975,148901591384617,0), (22078980,144188265778244,1), (25446960,99989893760444,0), (28356935,104703219366817,1),
  (28814940,55791521742644,1), (37047780,119633614657244,0), (47151720,180406376181719,1), (69230700,105514690262669,0), (71018015,147059992550542,1), (80831520,125158411159469,0),
  (92348555,71554440353467,0), (101039400,53336056630544,1), (101329835,141535196048317,0), (112556435,132327201877942,0), (118169735,31039266003817,1), (159708155,16306475331217,0),
  (246152975,158109585554992,0), (250643615,193099963402417,1), (276464795,152584789052767,0), (353637900,25712074119419,0)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (193367877577875, 29839293640844, [
  (13456175,152693974754392,0), (23560115,86396416727692,0), (28814940,59918741264069,1), (33679800,167959206196469,0), (38154695,55089236548417,1), (40415760,79562462160869,0),
  (42286860,76493130770744,0), (45654840,32294758752944,1), (48258635,182159556099592,1), (50503955,102970806234367,0), (53887680,96136851667544,0), (60607895,36673248207667,0),
  (72598680,65443537766294,0), (77447795,119545195741042,0), (82702620,126216299290769,0), (92806560,186989060815244,0), (97671420,101661648169769,1), (113014440,115166706286319,1),
  (131335475,152693974754392,1), (181855175,14574062198767,0), (230129555,149010777086242,1), (266054675,42198044709892,1), (270545315,77188422557317,1), (334536935,44039643543967,1),
  (353637900,29839293640844,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (193367877577875, 41303792311469, [
  (13354115,143682514846942,1), (25446960,115581611952494,1), (25703375,191564084532892,0), (42286860,87957629441369,1), (53887680,107601350338169,1), (89438580,49284053925794,0),
  (96174540,154255187468069,1), (109902875,25820189466142,0), (113014440,126631204956944,1), (116382420,82432832939144,0), (144705335,55285770811342,1), (157054595,103167340497292,0),
  (204206315,180514491528442,0), (308613695,75543357986167,1), (315349655,31344985968367,1), (353637900,41303792311469,1)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (223116781820625, 16928748316514, [
  (11006735,213467197200652,1), (42815435,31904440354027,1), (61526435,200717666810902,0), (179405735,170968762568152,1), (295413935,191273570225902,1), (297285035,141219858325402,0),
  (345933635,178524039836152,1), (392931000,190464023065889,1), (499363835,90221736766402,1), (884810435,42529049012152,0), (1002689735,12780144769402,0), (1137408935,201898178884027,0),
  (1341358835,100846345424527,1), (1644477035,24349163086027,1), (1760485235,44653970743777,1), (1768189500,16928748316514,1)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (223116781820625, 23101939908389, [
  (24444635,144130543824277,1), (142323935,114381639581527,0), (177874835,55828240754527,1), (228394535,43078710364777,0), (277043135,80382891875527,1), (392931000,196637214657764,1),
  (480993035,202447840236652,0), (563321435,8135553000277,1), (666231935,155699562140902,1), (933799235,137755778629402,1), (950639135,133505935166152,0), (1272468335,2705197463902,0),
  (1322988035,213072448894777,1), (1626106235,136575266556277,1), (1657914935,178129291530277,1), (1743985535,106826362313527,1), (1768189500,23101939908389,0)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (223116781820625, 28393246987139, [
  (18321035,23093994122902,1), (37032035,191907220579777,1), (171751235,157908472873777,0), (254079635,186712967458027,1), (321439235,169713593605027,1), (392931000,201928521736514,1),
  (506678135,122965315509277,0), (691917035,76217037413527,0), (927675635,16719228928027,0), (1316864435,92035899193402,0), (1432872635,112340706851152,1), (1502103335,45287621097652,1),
  (1719150935,40093367975902,1), (1754701835,204656750969527,0), (1768189500,28393246987139,1)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (223116781820625, 45149052736514, [
  (23253935,9306732962152,0), (124293335,206924454003277,0), (191652935,189925080150277,1), (290821235,214479731271277,1), (307661135,210229887808027,1), (376891835,143176802054527,0),
  (392931000,218684327485889,0), (593939435,137982548932777,1), (814729235,32680872010027,1), (846537935,74234896984027,0), (865248935,19931341620277,1), (1014936935,31736462351527,0),
  (1267535435,191105592223402,0), (1353606035,119802663006652,1), (1768189500,45149052736514,1)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (223116781820625, 81110343438389, [
  (57103835,150488511218902,0), (75814835,96184955855152,0), (107623535,137738980829152,1), (545460935,27243050784652,1), (713859935,207861397972777,1), (781219535,190862024119777,0),
  (1153568435,47311756027777,0), (1220928035,30312382174777,1), (1336936235,50617189832527,0), (1375258500,130691850509639,0), (1591405835,159932607803902,0), (1690574135,184487258924902,1),
  (1768189500,81110343438389,1)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (223116781820625, 104039340779639, [
  (144705335,48815159150152,0), (243873635,73369810271152,0), (429112535,26621532175402,1), (597511535,207239879363527,1), (664871135,190240505510527,0), (782750435,160491601267777,0),
  (1375258500,153620847850889,1), (1574225735,183865740315652,1), (1727655935,95563437245902,0), (1768189500,104039340779639,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (223116781820625, 107566878832139, [
  (9645935,73395006971527,1), (112556435,220959016112152,0), (280955435,178460581479652,1), (466194335,131712303383902,1), (565362635,156266954504902,1), (718792835,67964651435152,1),
  (885320735,75519928703152,1), (1072430735,201834720527527,0), (1104239435,20271963680902,0), (1274509535,150836598968527,0), (1375258500,157148385903389,0), (1424197535,162641719699777,0),
  (1768189500,107566878832139,1)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (223116781820625, 125204569094639, [
  (337258535,63912648730402,1), (758256035,180783343969777,0), (861166535,105230571289777,1), (892975235,146784596263777,0), (911686235,92481040900027,0), (943494935,134035065874027,1),
  (1263453035,53288040072277,0), (1330812635,36288666219277,0), (1375258500,174786076165889,1), (1416883235,188102518823152,1), (1617090935,187158109164652,0), (1635801935,132854553800902,0),
  (1768189500,125204569094639,0)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (223116781820625, 155188642540889, [
  (21893135,14745487398652,1), (139772435,208113364976527,1), (223971935,186864147660277,0), (274491635,174114617270527,1), (613160735,39064036105027,0), (1017318335,160184574807652,0),
  (1183846235,167739852075652,1), (1375258500,204770149612139,0), (1573035035,19939740520402,1), (1707754235,209057774635027,0), (1722723035,31744861251652,0), (1768189500,155188642540889,1)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (223116781820625, 156952411567139, [
  (150828935,14640034541527,0), (218188535,220757442509152,0), (268708235,208007912119402,0), (300516935,26445155272777,0), (386587535,178259007876652,1), (435236135,215563189387402,0),
  (470787035,157009790560402,1), (639186035,114511355927902,1), (689705735,101761825538152,1), (856233635,109317102806152,0), (1361430635,204938580729277,1), (1375258500,206533918638389,0),
  (1647708935,132691241854027,1), (1768189500,156952411567139,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (223116781820625, 159598065106514, [
  (434045435,187447404613402,0), (449014235,10134491230027,0), (535084835,161948343833902,1), (583733435,199252525344652,0), (602444435,144948969980902,0), (838203035,85451161495402,0),
  (1225520735,210821543661277,1), (1276040435,198072013271527,0), (1375258500,209179572177764,1), (1511799035,138574204786027,0), (1678326935,146129482054027,0), (1745686535,129130108201027,0),
  (1768189500,159598065106514,1)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (322279795963125, 879523197268, [
  (120335,230793297796874,1), (510300,114687419524393,0), (680400,213342766814893,0), (2211300,218474494791268,0), (2381400,219044686788643,1), (2501735,46257330305999,1),
  (5903735,144949072830374,1), (6924335,246018637301249,1), (8455235,152410095774749,1), (9015300,45111864100018,1), (9305735,75494834852249,0), (9355500,200386063555393,0),
  (9695700,313623767885143,1), (9865800,314193959882518,1), (10716300,134886774325018,1), (16669800,98794834065643,1), (16839900,295535336649268,0), (16960235,55841408559749,1),
  (18200700,230036047418893,0), (18370800,244618404458143,0), (18491135,18281527200749,0), (20071800,12113518720018,1), (20241900,26695875759268,1), (20362235,70460160832874,0),
  (20412000,307509368594143,1), (20532335,66286840681874,0), (21382835,185541890345624,1), (27166235,29636840169749,0), (27896400,80378845724893,1), (32949635,139962925789499,1),
  (34360200,158094801792643,1), (34820735,192141559421624,0), (35331035,165609433926749,0), (35841335,12967823054999,1), (40604135,218394654790124,0), (42645335,14180997517499,0),
  (44176235,130754931619124,0), (45076500,320126383004143,0), (46437300,198578433606268,0), (48939035,55938462516749,0), (51830735,209186660619749,1), (52390800,22364842928143,1),
  (53581500,12344021867893,0), (53921700,293727706700143,0), (54942300,16905557846893,0), (56253335,184753326944999,1), (57103835,219935386357499,0), (58464635,214573155233249,1),
  (68160335,200888547296249,0), (70081200,291847286283268,0), (70711835,152300910073124,1), (71442000,212335832011018,1), (71782200,311561371298893,0), (78926400,307485105104893,1),
  (79897235,25026777212249,0), (81258035,243859186757999,0), (81477900,175916334646768,0), (82108535,180956090877374,1), (84660035,300514434156749,1), (89642700,301370705813893,0),
  (90493200,66014860088893,1), (90663300,150658042337518,0), (91003500,165810591374143,0), (91513800,83448177115018,0), (91854000,28539900942268,0), (91974335,289207648166249,0),
  (98317800,148292352135643,0), (99168300,53058156829393,1), (99848700,265521400447018,0), (99969035,121085931152999,1), (104391635,124676927561999,0), (105802200,243441625229518,0),
  (106262735,176855561194124,1), (106432835,214718736168749,0), (107163000,262015326250393,1), (107503200,123034059826393,1), (107843400,138186608863018,1), (109374300,227391327090643,0),
  (109714500,242543876127268,1), (116468735,220711818013499,1), (116979035,278252682769874,0), (117028800,225025636888768,0), (117709200,255330734962018,1), (120381035,110713289498624,0),
  (124123235,215070556762874,1), (124803635,310474596493874,1), (125654135,261583665655124,0), (126214200,199767344579518,0), (126384300,102252381283768,1), (127404900,77649203184268,0),
  (129906635,311384477340749,1), (130927235,244308061309124,0), (132507900,164815788314893,0), (132848100,320089987770268,0), (134329235,314975473749749,1), (134719200,102167459071393,1),
  (138241535,134916120025499,0), (139602335,213626879152499,1), (141983735,239273387289749,0), (142884000,87500179819768,1), (145095300,178985666036893,1), (145385735,239879974520999,1),
  (145555835,305767479579374,1), (149808335,215446640846249,0), (150878700,282445184198893,0), (152239500,287006720177893,1), (152919900,9044187329893,0), (157462835,181781049511874,0),
  (158993735,60148177901624,1), (159844235,179403227565374,1), (162955800,126758505426268,0), (166648235,40494751609124,1), (167668835,29466995744999,0), (170440200,221907778520143,1),
  (170560535,224751688973624,1), (171411035,133824263009249,1), (171460800,141255940253143,0), (173452235,55720091113499,0), (174983135,284391345550124,0), (175833635,207476084627624,0),
  (177244200,76569477912643,0), (177414300,91151834951893,1), (177704735,259654718259749,0), (178385135,116851952278874,1), (180816300,18482684648143,1), (181106735,8042334737249,0),
  (182127335,221209219543124,1), (185529335,319900962067499,1), (186599700,276076018270768,1), (188470800,58153489571893,1), (189151200,298641063273268,0), (189321300,18967954433143,1),
  (189951935,57260822680874,0), (191312735,51898591556624,0), (191823035,109439456312999,0), (196465500,879523197268,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (322279795963125, 1430843591893, [
  (2841935,44343210598499,1), (6243935,297168768583499,0), (7144200,81427567649143,0), (7314300,306192400316518,0), (7824600,55684005554893,0), (9135635,156161500807124,0),
  (10156235,173158075026749,0), (11176835,162130319162624,1), (16159500,97635578468143,1), (16790135,318666220058999,0), (17810735,139492483692374,1), (19851935,89412641880374,1),
  (21212735,70038245714249,0), (22743635,88527024522749,1), (25174800,253965239705893,1), (25465235,245948542776749,1), (25515000,297142118826268,0), (26485835,192884291786999,0),
  (28867235,50384819421749,1), (32829300,69441403959643,1), (34020000,227566563401893,1), (35210700,35387596797268,1), (35380800,260152429464643,1), (35671235,65610158926124,0),
  (37202135,294281413362749,1), (37712435,183676297616624,0), (38222735,311277987582374,1), (38562935,288919182238499,0), (41334300,308133479456518,0), (41964935,93355458883499,1),
  (42865200,33021906595393,1), (43715700,260067507252268,0), (44346335,231099287355749,1), (49669200,41817421448518,1), (50349600,128171179689268,1), (50689800,185360223851518,0),
  (55572935,221891293185374,1), (56933735,188504731977374,1), (59875200,118065436416643,1), (60895800,23401433107768,1), (61236000,122626972395643,0), (61406100,207270154644268,0),
  (62206835,255302117882624,1), (62717135,102660507010874,1), (64077935,307480751514749,0), (70371635,209116566095249,0), (71392235,156052315105499,1), (74283935,99118037580374,0),
  (76715100,90441453905518,1), (77055300,49545342774643,1), (79216835,76176908494499,1), (80117100,284003439397393,1), (80577635,28778182244624,0), (82448735,80956815876749,1),
  (85850735,39526907982374,0), (85900500,177280481931268,0), (86240700,234469526093518,0), (87601500,56872916528143,1), (90783635,240780419566499,1), (95546435,123927455338499,0),
  (100309235,77135316319874,1), (104271300,266885547731518,1), (109154435,266475454682249,1), (110004935,63450708382874,1), (113406935,120105955781624,0), (114307200,188429555241643,0),
  (114477300,203011912280893,1), (117659435,282004087802249,1), (118169735,171398972056124,1), (118339835,209262147030749,0), (123322500,8467255474393,1), (123662700,65656299636643,0),
  (124683300,27040956495268,1), (127865435,143702199077249,0), (132337800,220845576879643,1), (132678000,207973795832518,0), (132798335,8663749656374,0), (132848100,320641308164893,0),
  (133648835,71870139152624,1), (134159135,157435333992749,0), (135179735,34310257793624,1), (139482000,216769310685643,1), (139652100,217339502683018,1), (142373700,142389584389768,0),
  (142884000,312246140884393,0), (144365135,257340250979624,1), (145385735,148227339822374,1), (146236235,309518884611749,0), (150538500,155746635221893,1), (150658835,299097715978874,0),
  (150708600,198353322344893,0), (156832200,50734253747893,0), (157342500,10408334614393,0), (157512600,24990691653643,1), (157852800,180264891109018,0), (159383700,129347958917893,1),
  (159674135,63899582933999,0), (160234200,76150258737268,1), (162225635,295555246548374,0), (168519335,225215391212624,1), (168569100,314272142236768,1), (169589700,275656799095393,1),
  (169880135,121768004795249,1), (174302735,125359001204249,1), (175203000,266448804925018,1), (175373100,42824356252393,1), (177244200,147181623516643,0), (178094700,206081243671018,1),
  (178264800,164614940542768,0), (180426335,87216796103249,1), (183488135,320364664306499,0), (183878100,155406946372393,0), (184898700,4694282896018,1), (185919300,134224920257143,1),
  (186259500,247462624586893,0), (186379835,221393891655749,1), (187230335,102442135607624,1), (187740635,202019495489624,0), (193233600,32633690767393,1), (195104700,136990958031643,0),
  (196415735,171338313332999,1), (196465500,1430843591893,0)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (580103632733625, 428132496664, [
  (15565415,482839310776577,0), (37047780,177221620567864,1), (46999895,276580241360177,0), (84199500,138548045052289,1), (90935460,381639091150189,1), (106500875,383392973736527,0),
  (107623535,210282683333477,1), (122744160,240449847204439,1), (144823140,5952928998889,1), (146916635,532562479296602,1), (177228455,499413700283252,1), (186735780,229400254199989,0),
  (187332395,101628352123052,1), (197436335,283946636696477,1), (198558995,110836346293427,1), (215550720,237994382092339,0), (223783560,406193742271189,0), (268163915,399967363243202,1),
  (279390515,409175357413577,1), (301247100,301222608728914,0), (323326080,66725690523364,1), (353637900,428132496664,1)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (580103632733625, 1702374778177, [
  (68040,115075954647727,1), (5579280,294118668172402,1), (5885460,476415115605502,0), (7042140,234682824905602,0), (7060415,510799095399311,1), (7366595,407050841715236,1),
  (7654500,422722440244177,0), (10171980,380266186754527,0), (10784340,139533551811727,0), (13539960,468662930790127,1), (15497375,196567498820411,1), (17776715,133234939180061,1),
  (21450875,124128851664536,1), (21927155,136493525786336,0), (23594135,431988855966386,1), (24512675,221631683215661,1), (27744575,510913133798786,1), (31112555,555111505816586,0),
  (31298400,120775448272552,1), (31604580,277849998630277,0), (31842720,346772866193827,1), (32148900,24631372119427,1), (32829300,23381802423052,1), (33135480,3903073253152,1),
  (36011435,534562756770761,0), (36503460,92299817288752,0), (36623795,125291072799611,1), (37660140,481114953473227,0), (38290775,345120711753536,0), (38884860,201424860190627,1),
  (40483800,15629617607677,1), (41946660,31859465567002,0), (41964935,310792727162636,1), (42747395,42855868072736,0), (44464140,443397359434102,1), (49925615,261637324291061,1),
  (50537975,205472199375161,0), (53599775,378640722152411,0), (57444035,460425665367386,0), (59723375,245761723274786,0), (59893475,134877577402286,1), (62785175,40601789921411,0),
  (62955275,308046100179536,1), (65234615,118604055162311,1), (65522520,70533041082577,1), (66441060,491312898005002,1), (68160335,461189965278761,1), (68296415,216106886713436,1),
  (70489440,225353513288977,1), (71052035,190360898270261,1), (71358215,86612644586186,0), (71407980,570467678985277,1), (72140675,550110800682161,1), (72632700,63780512024302,1),
  (72938880,321742650683527,1), (75014100,450346422755302,1), (75082140,109725855268102,1), (77039555,75567904279586,1), (77225400,402147001360177,1), (79795175,529037960268536,0),
  (82550795,351960589373111,0), (83469335,444266181526886,1), (85442495,383794287269111,1), (85748675,305267930660411,1), (94321715,199947402872936,1), (94934075,396001248710786,1),
  (95104175,234673308687536,1), (95834340,286000104669352,0), (96820920,542712673632202,0), (97859795,410702496847361,1), (98589960,489019998270877,0), (100309235,85154408882261,1),
  (100801260,440820576875752,1), (100921595,281208254720111,0), (101957940,577416742306477,0), (102025980,236796174819277,1), (102264120,103943865779827,1), (103200935,570982254135011,0),
  (103250700,537209714270302,1), (103556880,139402528969777,1), (104169240,529217320911352,1), (104781600,238040891817802,0), (105700140,482267469212602,1), (106618680,45502825572277,1),
  (107045195,173551152917861,1), (107231040,208320543835477,1), (109374300,97191336721552,0), (110106995,346719675695111,0), (111944075,455665168776536,1), (114699695,51590724202736,0),
  (117285215,565501131913436,1), (117591395,58202525023361,0), (118373855,42484636687211,0), (124021175,73794243215411,1), (127064700,342143392444927,0), (127082975,549625530897161,0),
  (127983240,460260484462852,1), (128595600,547412511499927,1), (129396335,141275859517511,1), (129820320,267722418217327,1), (130008695,539104881958361,0), (134106840,348126768893977,0),
  (134737475,150224234352911,0), (135331560,144102366837502,1), (136250100,186553767629302,0), (136862460,46708720988002,1), (140230440,135105465023602,0), (140910840,512184351457852,0),
  (146372315,520734994247186,0), (152802095,107554462157861,1), (153108275,29028105549161,0), (158619515,179311305265811,0), (159231875,249255665726786,0), (159401975,541921873060286,1),
  (160200180,41681326015402,1), (160812540,481939912107727,0), (161545235,496675318306886,1), (161969220,240207621407827,1), (164607035,64518311275136,1), (165405240,88871386257727,1),
  (165949560,516643980782002,1), (166323780,333097963652527,0), (166629960,439728719859502,1), (167786640,71886943782727,1), (170424455,489381713438336,0), (171154620,160283687818327,1),
  (171222660,147547782311002,1), (173059740,509891451723727,0), (173486255,385109368386461,0), (179916035,224147807050886,0), (182671655,223623715683086,0), (184338635,140790589732511,1),
  (191380775,377658050837786,1), (191550875,418105287417536,0), (191857055,314357033733461,1), (192281040,455674684994602,1), (192349080,215941705808902,0), (192587220,486639749975452,1),
  (192961440,303093732845977,1), (193217855,57831293637836,0), (193505760,529091150767252,0), (193830215,26888065797311,0), (193879980,345545133637777,1), (194118120,389246104125952,1),
  (194136395,24027400414736,0), (197368295,262865056847111,0), (198710820,576281211009577,0), (199935540,347034911877727,0), (200615940,522338621708977,0), (202691160,171726349348627,0),
  (202709435,70038255079511,0), (204528240,54853974329227,0), (211894835,135549676054511,0), (214820555,427691792020211,0), (220331795,174424638530861,0), (222592860,91038115847752,1),
  (222917315,335228487186311,0), (224497980,238870703150152,0), (225042300,414424326920677,0), (226455395,218098919180861,0), (228904835,220435493195636,1), (230859720,19106575617202,1),
  (231846300,578481909484552,1), (232696800,356228347954552,0), (232764840,116495368768852,0), (232885175,385022019825161,0), (233683380,360721946163652,1), (235452420,105254094199327,0),
  (237357540,555749446406227,1), (237784055,213141888327086,1), (238582260,175171764822127,0), (242819015,124063340243561,0), (244213835,153067915293011,0), (246186995,168261712261361,1),
  (246969455,530872280055836,0), (249554975,212460084279161,1), (252616775,536959989508661,1), (252786875,123413078731661,1), (255660300,55530925679302,1), (261545760,51027622074502,1),
  (262702440,515508449485102,0), (262770480,48778396621027,0), (263008620,571695411541327,0), (263333075,285505318666286,0), (264301380,102716133223777,1), (264557795,374950245437486,1),
  (266444640,420359176391227,0), (266988960,268028138181877,1), (267975540,549962604220102,0), (269506440,225571884692227,1), (269932955,291100479287336,0), (276192635,266244960899636,0),
  (276362735,432801682856261,0), (278335895,548883068126111,0), (279118355,407055694413086,0), (281397695,15838472792861,0), (281567795,207617091824861,1), (287215115,188482904202311,1),
  (287827475,56652088060286,0), (287997575,147543118790786,0), (289340100,359394733301677,0), (293338715,206935287776936,0), (293694660,23512825265002,0), (294000840,54477890245852,0),
  (294545160,280475308167127,0), (294919380,96929291037652,1), (295157520,140630261525827,0), (295225560,354891429696877,0), (296076060,536188221372877,0), (296382240,239268624373852,0),
  (296876795,64583822696111,0), (296994600,326420651410927,1), (298593540,443288173732477,0), (299020055,372443826997961,1), (299137860,38738164769377,0), (299156135,51695057206511,1),
  (299750220,327665368409452,1), (299938595,162086654247236,1), (301655340,273722779108852,1), (304667375,277643948149286,0), (304837475,368534978879786,0), (308341535,369425448935261,0),
  (308511635,561204067967261,0), (313546595,472125519883736,0), (316778495,383078514336236,0), (319364015,316885289313311,1), (320638500,150583144816177,0), (322425815,212612944261436,1),
  (325843560,172551307983127,0), (325963895,145927170406736,1), (326694060,454735687960627,1), (327306420,541887714997702,0), (327680640,358341697868227,1), (328224960,4235483055877,0),
  (328531140,262197621715102,1), (328549415,54512048308436,1), (328855595,51651382925861,1), (329143500,425015339978302,0), (329211540,260948052018727,1), (331660980,130340115734902,0),
  (332087495,290489039358236,0), (332817660,342601972391752,0), (333804240,447983158902352,1), (334416600,535135185939427,0), (335028960,218736859770502,1), (336816275,481712024486411,0),
  (339878075,74776914530036,0), (342327515,228444870997061,1), (342633695,477803176368236,1), (342939875,46170260704286,1), (348144935,350645508255761,0), (349063475,316841615032661,1),
  (349233575,4182292557161,0), (351188460,157532208137377,0), (352125275,363900652433036,1), (352601555,48380664574961,1), (353025540,292878803871727,1), (353637900,1702374778177,1)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (580103632733625, 2514550708531, [
  (3674160,465418251317881,0), (3998615,102704441398808,0), (5205060,511167060298756,0), (5953500,214055781734656,0), (8523275,577300717477733,1), (9816035,172430430456533,0),
  (10734575,506014586061233,1), (12247200,166729845952531,1), (12877835,225057938639783,0), (13728335,298527784088783,0), (13778100,515141419837906,0), (17164355,167582585304383,1),
  (18676980,384096740747581,0), (19119240,456164156517931,1), (19425420,86985462183481,0), (19731600,96135223979656,0), (20158115,540199416065558,0), (20514060,161554443695506,1),
  (21757055,120414362202383,0), (22981775,539971339266608,1), (23900315,570892729966808,1), (24750815,493031192963558,1), (25106760,399688458939631,0), (25855200,102577180375531,1),
  (29087100,442969671063781,0), (30568235,436647696644408,1), (30924180,396980653539331,0), (31180595,280708677583583,1), (32455080,266176182992581,0), (34616615,401982449552933,0),
  (36998015,98215695887558,0), (38102400,140682990242656,0), (39209315,480923711827808,0), (40721940,261000780735556,1), (41470380,543993134905081,0), (42815435,470604449849783,0),
  (44396100,269910333988156,0), (47101955,413129096514383,1), (49313255,215733479721008,1), (50519700,251130393308656,0), (50825880,310723949255581,0), (51268140,534122747478181,1),
  (51574320,13612670691481,0), (52307015,8246677748558,1), (52919375,205414217742983,0), (53905955,471228021523508,1), (54193860,133930461184381,0), (54518315,517064179065683,0),
  (54636120,357329259406981,0), (55368815,262649362534808,1), (57512075,309577377093233,1), (59655335,28620729671783,0), (60623640,300853561828681,0), (61186235,155822072064908,1),
  (61866635,184331671933658,1), (62717135,459576693985658,0), (63515340,118234409988556,1), (64622255,251873946958883,1), (65352420,72245392464106,0), (67665780,6860141633206,0),
  (67684055,1838690237633,0), (67971960,192563182957006,1), (69146915,146366590304183,0), (71358215,75080458887683,1), (72870840,465068857072681,0), (74113835,520951190043533,1),
  (75032375,501428786592983,1), (76545000,146093748345406,0), (77175635,144806447945408,0), (78638495,238890553861208,1), (81462155,389993859514508,1), (85068275,26568038481233,0),
  (85136315,236238554486183,1), (87279575,459719848572233,0), (88179840,292009519997056,1), (88742435,553803954488033,1), (89048615,538889187646058,0), (92416595,450492443610458,0),
  (93384900,422333573456656,0), (94015535,282926360501033,0), (94866035,432061897176158,1), (98914415,372174753009308,1), (99814680,210928217970331,0), (99832955,49989584654258,1),
  (102094020,262228513291606,1), (102588575,319307036282483,0), (105038015,351320283998933,1), (105768180,271138066544206,1), (107113235,390352959155408,1), (107181275,70363636577483,1),
  (108693900,526715104210156,1), (108712175,197564978970608,1), (110175035,442980467338658,1), (115565940,135158193740431,1), (118491660,441179025557131,0), (118816115,512478379597433,1),
  (119428475,457426948838108,0), (121553460,78682496162131,0), (124138980,416573421108706,0), (126282240,505843650757306,0), (127813140,97598312381431,1), (129158195,73146658794458,0),
  (133444715,343555967438933,0), (133800660,41122614803131,0), (134549100,324114968972656,0), (136386180,555566819277331,1), (136862460,6510747388006,1), (139330175,471621090049358,1),
  (139874495,30345863757458,1), (140180675,166762479367733,1), (140793035,86489151533033,0), (140842800,302010930265906,1), (141473435,493327207532408,0), (142323935,264134288076908,0),
  (142373700,499091121699031,1), (148021020,197044649421481,0), (149109660,145504145556631,0), (151577375,228136975425608,0), (157632935,224609064088658,0), (157682700,578250755377156,1),
  (158313335,51343487354408,0), (159163835,402254200632533,0), (159962040,478219668246181,0), (161068955,396326630208758,1), (164112480,190292120363206,1), (164130755,247178961789008,0),
  (164554740,35362462455181,0), (166886375,365165030964983,1), (167804915,219533142137558,1), (168535080,330862645333081,1), (169335815,346734484530683,0), (172023395,204606243550958,0),
  (179115300,159414403943656,0), (179863740,442406758113181,0), (180476100,385040590479406,0), (182789460,117880163045506,0), (183537900,400872517215031,1), (184626540,324110116274806,1),
  (185189135,269484387456533,0), (186905880,224079029143831,0), (188250935,296889998564408,1), (188863295,342726156106583,0), (191312735,500848889199908,1), (191362500,550626772866031,1),
  (191925095,92690899385333,1), (192110940,253515494301931,0), (196703640,138542950490806,0), (198404640,508852323424306,1), (198540720,445660492021606,0), (201484715,495772967248808,0),
  (202214880,303238662821956,0), (202709435,108229237901033,0), (204478475,288286165276358,0), (205090835,435009911120033,1), (207234095,2721881246333,0), (210057755,355600363502633,1),
  (213051515,148113561530183,1), (214938360,473279621834881,0), (215262815,1161738887558,1), (215992980,487980869971456,1), (217523880,180623119897081,0), (217644215,454051897483433,0),
  (218256575,373778569648733,0), (218748600,545106829061656,1), (219054780,579478487933206,0), (220585680,196455046632706,1), (221368140,85320986820931,0), (223461635,498555989465783,1),
  (223511400,124147422318781,1), (226096920,537704038491481,0), (228428555,368702647697633,0), (230247360,350664078910006,1), (232832880,184117062349081,1), (236321195,200020444082708,1),
  (237289500,283667732392906,1), (238956480,64449533368081,0), (239382995,176982261039833,1), (240913895,278961706357583,1), (240981935,160747560382658,0), (243719280,223593759358831,0),
  (244467720,506586113528356,1), (248024075,221258276223233,1), (250149060,62632198023256,1), (250405475,371485669914608,1), (254760035,44464788152033,1), (255660300,403881189882031,0),
  (257753795,417081618913208,0), (258245820,86002790868856,0), (260559180,499833584470081,1), (260577455,189856468435883,1), (262652675,556773805572233,1), (262702440,135109666761931,0),
  (262838520,21474041208481,0), (263144700,333286567909156,0), (264251615,136988751709058,1), (265458060,141791831701381,0), (267925775,33677240831483,0), (269388635,379980317501033,0),
  (269574480,247990697799706,0), (270919535,406294071592658,1), (270969300,256043749881781,1), (271105380,445070889232831,0), (272500200,100017382259656,1), (273130835,410673631402283,1),
  (278029715,348590641458308,0), (279678420,297713866319731,1), (279984600,29422760286781,0), (281073240,305766918401806,1), (282297960,418031656812631,1), (283046400,120920378248531,1),
  (286278300,57762515730781,1), (287759435,544413984148283,1), (287809200,532283574993031,0), (288115380,163104880658581,0), (288371795,338031170936708,1), (292708080,199463719299706,0),
  (292726355,288451157003258,1), (294851340,389621537249806,0), (294987420,175098323394856,1), (295293600,461688953020156,0), (297130680,390478038420331,0), (297863375,279223752041483,1),
  (300974940,118622625816556,0), (301587300,36034561107406,1), (303680795,172396461571583,1), (304342920,521932770478981,0), (307710900,345139282407781,1), (308765520,334618633468981,0),
  (309498215,15125376950933,1), (312133500,157825145397781,1), (315501480,561135290060206,0), (318377435,566251124473283,1), (319057835,241654165286783,0), (320706540,313130887389181,1),
  (321489000,504659592481906,0), (322051595,34167363314333,0), (325163160,538791042809881,0), (330080315,183938603407808,0), (330810480,362854055909206,1), (331305035,73835741889158,1),
  (332767895,268807436106458,0), (333074075,556555434168983,1), (333686435,22287958977533,0), (334366835,76019455921658,1), (335829695,321434944289708,0), (336798000,306378358330906,1),
  (337360595,448636286682833,0), (340608240,327761771406931,1), (340914420,412577224429231,0), (341647115,290273345045933,0), (343246055,122707261936508,0), (343533960,532895014922131,0),
  (344282400,235783736358031,1), (345933635,56244712182908,1), (346920215,322058515963433,1), (347344200,554278427998156,0), (352413180,293800165503706,0), (353637900,2514550708531,1)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (580103632733625, 13726950954589, [
  (1496880,518938897769164,1), (16839900,41350933465714,1), (17606615,77294498754227,0), (36691835,34937725570502,0), (37814495,441931067901077,1), (78230255,10996940727527,1),
  (95800320,441591746738014,1), (118646015,160166446287602,0), (127627295,515595021264077,0), (137731235,117809673103877,1), (141455160,477809857141489,0), (179269655,93868888260902,1),
  (186735780,242699072657914,1), (202078800,345214741088089,0), (219685415,243038393820977,0), (228666695,18363336063827,0), (240623460,447116543240239,1), (254095380,353195002702414,1),
  (264199320,137727939115639,0), (287775180,408442967724664,0), (309854160,173946049519114,1), (320724815,325910341354352,0), (339810035,283553568170627,1), (353637900,13726950954589,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (580103632733625, 15811184681164, [
  (19783895,29602184284427,0), (20207880,164980690241239,1), (37047780,192604672752364,1), (45654840,52029295084639,0), (84199500,153931097236789,1), (100615415,327941195404577,1),
  (127983240,573815631405889,1), (130927235,294792416391227,1), (139908515,70117358634077,0), (180324275,219286864194152,0), (181446935,46176573791102,1), (190428215,401605148767577,0),
  (190477980,57554091586864,0), (191974860,562766038401439,1), (201654815,410813142937952,0), (252174515,162197300337827,1), (274677480,195674004142489,0), (292590275,311366805897902,1),
  (304989300,129376446115789,0), (306486180,54484760196739,0), (321779435,451328317287602,0), (353637900,15811184681164,1)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (580103632733625, 16204253207014, [
  (13471920,502386345402814,0), (23575860,286919281816039,0), (27846635,359481305080652,1), (28969295,186371014677602,1), (30311820,530010327913939,0), (35550900,267889427197264,0),
  (39073235,368689299251027,0), (67359600,126700183251514,0), (98574215,475502031627377,0), (106278480,499930880290714,1), (119904755,86924677637552,1), (138989975,44567904453827,0),
  (140112635,451561246784402,1), (191974860,563159106927289,1), (197213940,301038206210614,1), (214053840,328662188721739,0), (271463855,501284415304427,0), (280445135,276609357547277,0),
  (281567795,103499067144227,1), (290549075,458927642120702,0), (298253340,466782101277364,0), (315093240,494406083788489,0), (330062040,325592857331614,1), (338669100,185017479663889,0),
  (341068775,210311799520577,1), (352295375,219519793690952,1), (353637900,16204253207014,1)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (580103632733625, 20790052675264, [
  (10394375,528369748354202,0), (11517035,355259457951152,1), (22078980,366396767203339,0), (30311820,534596127382189,1), (35550900,272475226665514,0), (72140675,288961899924452,1),
  (142868255,404982626471177,1), (173180075,371833847457827,0), (203491895,338685068444477,1), (230893740,360871970701114,0), (244365660,266950430163289,0), (245862540,192058744244239,0),
  (252888935,263179516247402,1), (273096815,47712452660627,1), (282910320,368852232315439,0), (293304695,412349021807477,1), (294427355,239238731404427,0), (313222140,302554674288739,1),
  (313512575,196881958220702,1), (315093240,498991883256739,1), (343533960,236257116262039,0), (353637900,20790052675264,1)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (580103632733625, 27593535060964, [
  (1481135,471571346368877,1), (2603795,298461055965827,1), (52000835,222955503768752,0), (53887680,232011005643289,1), (72208715,7488440181977,0), (83435315,16696434352352,1),
  (85696380,90821761697539,0), (93539255,199014718925777,0), (101039400,193337430127714,0), (122728415,338976230315477,0), (123851075,165865939912427,1), (138087180,370130918198914,1),
  (139584060,295239232279864,0), (153040235,305827451302127,1), (176631840,472032720351064,1), (183352055,272678672288777,1), (185238900,331457342683339,0), (215550720,265159784656639,0),
  (243975695,206381114262077,1), (277671240,57672982684189,1), (293014260,160188651114364,0), (314719020,234466470755389,1), (325929875,331609834979177,0), (336798000,580073185283464,1),
  (353637900,27593535060964,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (580103632733625, 27668751877639, [
  (5239080,345651483894589,0), (13471920,513850844073439,1), (23575860,298383780486664,0), (61118195,46504130895977,0), (89438580,483771396450214,1), (101533955,195673636456052,0),
  (106278480,511395378961339,0), (110515235,551102211432527,1), (111637895,377991921029477,1), (120619175,153316863272327,0), (129854340,202006774836739,1), (130723115,335635147845752,0),
  (152053655,527161426589552,0), (171138875,484804653405827,0), (172261535,311694363002777,0), (175134960,546999623086789,0), (191974860,574623605597914,0), (230893740,367750669903489,1),
  (232885175,245396804976077,1), (237629700,30738083267764,1), (263196995,212248025962727,0), (272178275,567676600939202,1), (276174360,132639885419914,1), (282282215,169891252779002,1),
  (282910320,375730931517814,1), (313222140,309433373491114,0), (313716695,543735816096227,1), (315093240,505870582459114,0), (332801915,501379042912502,0), (353637900,27668751877639,0)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (580103632733625, 41622684545314, [
  (62494740,105464777459914,1), (129854340,215960707504414,1), (144705335,63340566086552,0), (153686615,418769141063027,1), (173894495,203302077476252,0), (175017155,30191787073202,1),
  (177006060,177287131988839,1), (200581920,448002160597864,1), (215550720,279188934140989,1), (244622075,319322804022977,0), (274933895,286174025009627,0), (308357280,276733469028889,1),
  (315349655,435343530569702,0), (345405060,453526957100089,1), (345661475,402194751556352,1), (353637900,41622684545314,1)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (580103632733625, 79434906192514, [
  (25072740,275258248882489,0), (31808700,518349294980389,0), (37047780,256228394263714,0), (122744160,319456620900289,1), (124615260,515893829868289,1), (164368895,405470322605102,0),
  (183367800,186861504846889,1), (184576775,190003259018327,1), (185699435,16892968615277,1), (214888595,156854480004977,1), (224992535,339172764578402,0), (235096475,521491049151827,1),
  (236219135,348380758748777,1), (246323075,530699043322202,1), (262702440,278327580272614,0), (276174360,184406039734789,0), (276634895,497550264308852,1), (293014260,212030022245914,1),
  (315927995,239726427538352,1), (346239815,206577648525002,1), (346901940,416447492828239,1), (353637900,79434906192514,1)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (580103632733625, 84916028414089, [
  (562595,562763244366077,0), (25072740,280739371104064,1), (45280620,429908876664139,0), (85696380,148144255050664,0), (90935460,466126987067614,0), (101039400,250659923480839,0),
  (124615260,521374952089864,1), (131351220,184362365454139,0), (162225635,579337633872752,1), (244179815,124462721856227,1), (254283755,306781006429652,0), (293576855,48957169659152,1),
  (303680795,231275454232577,0), (304803455,58165163829527,0), (313784735,413593738806002,0), (314719020,291788964108514,1), (333992615,198126675219227,1), (335115275,25016384816177,0),
  (340165980,178837568951914,0), (353637900,84916028414089,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (580103632733625, 105365297153989, [
  (16839900,132989279665114,1), (23253935,414052318752827,0), (54688415,207793249336427,1), (70727580,337406750247439,0), (83877575,347754760726127,1), (85000235,174644470323077,1),
  (86070600,439922418677614,0), (107775360,514200238318639,1), (124293335,496924266286202,0), (129854340,279703320113089,0), (135519935,506132260456577,1), (170270100,578042331233239,0),
  (171766980,503150645314189,1), (175935695,75198133283027,1), (215228795,397477929246152,0), (216351455,224367638843102,1), (225332735,579796213819577,0), (256767215,373537144403177,0),
  (271309500,163682593566364,0), (278045460,406773639664264,1), (286278300,574972999843114,0), (316590120,508675441816414,0), (326372135,82564528619327,1), (337598735,91772522789702,0),
  (338669100,274178523610864,0), (353637900,105365297153989,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (1826252177124375, 9403640567792, [
  (1140935,277107037837456,1), (7484400,1157333580474542,1), (19851935,798893374158706,0), (26195400,374654075992667,0), (33679800,1522584015899417,1), (37422000,270296808728417,1),
  (38562935,1320679710479956,1), (44906400,1418226748635167,0), (57273935,16213869676831,0), (63617400,635547244153292,0), (75984935,538000205998081,0), (97297200,322475442360542,0),
  (108523800,218118175096292,0), (112266000,792083145049667,0), (113406935,1581572878640581,0), (116008200,1366048115003042,0), (127234800,1261690847738792,0), (130977000,9403640567792,0)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (1826252177124375, 105511321487042, [
  (3742200,679476291440417,1), (3862535,728771890226206,1), (7484400,1253441261393792,1), (14968800,575119024176167,0), (22573535,1250558226547456,0), (29937600,1044726726865292,1),
  (33679800,1618691696818667,1), (37422000,366404489647667,0), (41284535,1772344562868706,0), (44906400,1514334429554417,0), (59875200,157689955119167,0), (59995535,467878722065581,0),
  (74844000,627297657808292,0), (78706535,989665058386831,0), (82328400,1775227597715042,0), (97417535,1511451394708081,1), (104781600,1566513063186542,1), (112266000,888190825968917,0),
  (116128535,206985553904956,1), (123492600,783833558704667,0), (130977000,105511321487042,1)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (1826252177124375, 108398676707792, [
  (9645935,1697067087470581,1), (18711000,1151971349350292,0), (26195400,473649112132667,0), (37422000,369291844868417,0), (47067935,914387582988706,0), (56133000,1412864517510917,1),
  (59875200,160577310339917,0), (65778935,1436173919309956,0), (82328400,1778114952935792,1), (84489935,131708078506831,0), (86070600,525827745764792,1), (97297200,421470478500542,1),
  (103200935,653494414828081,0), (121911935,1175280751149331,1), (123492600,786720913925417,1), (127234800,1360685883878792,1), (130977000,108398676707792,1)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (1826252177124375, 146553013553417, [
  (4542935,1425861936378706,0), (23253935,121396095575581,0), (26195400,511803448978292,0), (33679800,1659733388885042,0), (37422000,407446181714042,0), (48648600,303088914449792,0),
  (60675935,1164968768218081,0), (74844000,668339349874667,1), (79386935,1686755104539331,0), (86070600,563982082610417,1), (93555000,1711912022517167,1), (97297200,459624815346167,0),
  (98097935,382289263736206,1), (112266000,929232518035292,0), (116808935,904075600057456,1), (130977000,146553013553417,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (1826252177124375, 158927393070917, [
  (7944935,1043287369629331,1), (26195400,524177828495792,0), (26655935,1565073705950581,0), (33679800,1672107768402542,0), (45366935,260607865147456,0), (56133000,1463393233874042,0),
  (59875200,211106026703042,0), (64077935,782394201468706,0), (74844000,680713729392167,1), (82788935,1304180537789956,0), (101039400,1045964164817042,1), (116008200,1515571867506167,1),
  (119750400,263284660335167,0), (120210935,521501033308081,0), (130977000,158927393070917,0)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (1826252177124375, 188832143571542, [
  (3742200,762797113524917,1), (13047935,1348522064394331,1), (26195400,554082578996417,1), (31758935,44056223591206,1), (41164200,1023690281685542,1), (50469935,565842559912456,1),
  (56133000,1493297984374667,1), (69180935,1087628896233706,0), (74844000,710618479892792,1), (87891935,1609415232554956,0), (101039400,1075868915317667,0), (106602935,304949391751831,0),
  (112266000,971511648053417,1), (119750400,293189410835792,0), (123492600,867154380789167,0), (130977000,188832143571542,0)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (1826252177124375, 200587804113167, [
  (3182135,1687786302832456,1), (21893135,383320462029331,1), (29937600,1139803209491417,0), (37422000,461480972273792,1), (40604135,905106798350581,1), (44906400,1609410912180542,1),
  (59315135,1426893134671831,0), (59875200,252766437745292,0), (78026135,122427293868706,0), (86070600,618016873170167,0), (89812800,1191981843123542,0), (101039400,1087624575859292,0),
  (115448135,1165999966511206,0), (116008200,1557232278548417,0), (130977000,200587804113167,1)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (1826252177124375, 251735239452167, [
  (3742200,825700209405542,1), (14748935,550374585515581,0), (18711000,1295307912094667,0), (29937600,1190950644830417,0), (37422000,512628407612792,1), (44906400,1660558347519542,1),
  (52170935,1593947258158081,1), (63617400,877878843037667,0), (67359600,1451843812991042,1), (70881935,289481417354956,0), (74844000,773521575773417,1), (78586200,1347486545726792,0),
  (89592935,811267753676206,0), (97297200,564807041244917,1), (108303935,1333054089997456,0), (108523800,460449773980667,1), (116008200,1608379713887417,0), (127014935,28588249194331,0),
  (130977000,251735239452167,0)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (1826252177124375, 278752634732042, [
  (32779535,1282525373634331,0), (48648600,435288535628417,1), (51490535,1804311709955581,0), (56133000,1583218475535167,0), (59875200,330931268364167,0), (70201535,499845869152456,1),
  (88912535,1021632205473706,0), (97297200,591824436524792,0), (101039400,1165789406478167,1), (104781600,1739754376431542,1), (107623535,1543418541794956,0), (116008200,1635397109167292,1),
  (123492600,957074871949667,1), (126334535,238952700991831,0), (127234800,1531039841903042,1), (130977000,278752634732042,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (1826252177124375, 338768375391917, [
  (9986135,661744001173081,1), (14968800,808376078081042,0), (18711000,1382341048034417,1), (28697135,1183530337494331,0), (59875200,390947009024042,0), (66119135,400850833012456,0),
  (78586200,1434519681666542,1), (84830135,922637169333706,1), (101039400,1225805147138042,1), (103541135,1444423505654956,0), (104781600,1799770117091417,1), (123492600,1017090612609542,0),
  (130977000,338768375391917,1)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (1826252177124375, 389503331413667, [
  (7484400,1537433271320417,1), (12707735,58492999694956,0), (31418735,580279336016206,0), (41164200,1224361469527667,0), (50129735,1102065672337456,0), (52390800,1120004202263417,0),
  (56133000,1693969172216792,0), (67359600,1589611904952542,1), (68840735,1623852008658706,0), (86070600,806932400470667,0), (87551735,319386167855581,1), (89812800,1380897370424042,0),
  (97297200,702575133206417,1), (101039400,1276540103159792,1), (106262735,841172504176831,1), (123492600,1067825568631292,1), (124973735,1362958840498081,0), (130977000,389503331413667,0)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (2900518163668125, 11389519765523, [
  (88062035,158830967718964,0), (203949900,1426351290613148,1), (252598500,2083188208099898,0), (303118200,757237047565898,0), (338669100,790999692857273,0), (456548400,597631815279398,0),
  (480993035,803390559645214,1), (505197000,1254468732766148,1), (591267600,2862798381191648,1), (623076300,1061100855188273,1), (926194500,1806948382988648,0), (976714200,480997222454648,0),
  (1298543400,1702591115724398,0), (1315383300,1260607395546398,1), (1582950600,1972692278055398,1), (1685861100,238520042634773,0), (1768189500,11389519765523,0)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (2900518163668125, 15113625724133, [
  (7654500,2732745739170383,0), (15309000,279888952164758,0), (15939635,1701657828687694,0), (22793400,1510690839604883,0), (24444635,439592435348944,1), (27506435,2310707804096569,1),
  (45927000,1061658575799758,0), (56643300,1410943635298133,1), (57273935,1928982459470944,0), (82618835,301800079898194,0), (87891935,1345384884285319,1), (90153000,985835171893508,0),
  (90273335,2646563022295069,1), (90323100,2598774883276508,0), (90953735,1072639001626069,1), (95546435,2176834002159694,0), (96446700,1393146365933258,0), (98608235,1147431207239194,0),
  (103931100,2623948253373383,0), (113236835,1483735299988819,1), (117829535,2840149271276194,1), (121571735,489041426440444,1), (128595600,2062673088297758,0), (134719200,1865920453969508,1),
  (136080000,392956812069758,0), (139262135,804818607284569,0), (142203600,196204177741508,1), (160744500,1723323927647258,0), (165337200,1260485738458883,1), (176053500,2870865651726008,1),
  (176684135,497885468272069,0), (188250935,854716472927194,1), (191993135,1404126791759569,1), (206671500,499898140939133,1), (211094100,946309947905258,0), (211214435,1583531031274069,0),
  (214956635,2132941350106444,0), (215686800,735690729470633,1), (218748600,385095441552758,1), (222611135,820529216573944,1), (244944000,342124802091008,0), (248636435,1276597892261569,0),
  (249536700,2779804776570758,1), (251067600,2793671360677133,0), (255610535,2042547720905569,0), (257021100,1110088500342758,0), (257191200,831385931072633,0), (259352735,2591958039737944,1),
  (266206500,1067178519604133,1), (279254435,2836861568482819,1), (282316235,420254434416694,0), (290871000,2019217179051008,0), (298355400,349500902823008,0), (302948100,1904414479664633,1),
  (306009900,1049381250239258,1), (319958100,1147696908680258,1), (323650535,1152017006707444,0), (345813300,2797116776150633,1), (364354200,1675937333142008,1), (370428035,768350582941819,0),
  (378132300,1296298648591883,1), (378762935,1160861048539069,1), (404157600,2667015946792133,1), (409380935,703372958730319,1), (411642000,997299670564133,1), (413172900,2272261108439258,1),
  (417035435,2795916930373444,0), (417935700,17406525458258,0), (419296500,814413620342258,0), (434725835,1850599257448819,1), (438468035,2400009576281194,1), (439318535,2198137345721194,0),
  (442380335,1799281977685069,0), (443961000,2018671250542883,0), (448553700,294738207585758,0), (450034835,1621855212544444,1), (459099900,2436039660876758,0), (460751135,1928339477005819,0),
  (471467435,1099838373075319,1), (482233500,1482569455564133,0), (489888000,2560778259111008,0), (517394435,2809686460522819,1), (521136635,458578615687069,0), (525048935,992836385482819,1),
  (525098700,609738956773883,1), (537175800,621045742764383,1), (537345900,2738423395654883,1), (559409135,958649129129569,0), (564852335,2743738296741319,0), (569494800,1011869895858758,0),
  (572556600,2805135859347758,0), (577779935,2222691996842194,1), (580841735,1823836628806069,1), (599212535,1952894128126819,0), (603805235,2804870157906694,0), (606867035,1018810450724944,1),
  (618313500,1482084185779133,0), (619844400,487074886870508,0), (621495635,1102895572720819,0), (642978000,416371079196008,1), (655055100,427677865186508,0), (667302300,790829508791258,1),
  (670364100,818562677004008,0), (688905000,832368602387258,1), (693447935,2512155423594694,1), (697190135,161047578758944,1), (697920300,942051705541883,0), (730189535,878628141583069,1),
  (731770200,716195015858258,0), (734661900,265973841079883,0), (737844035,2845062627849319,1), (739254600,1946996903298383,1), (740785500,2843629885042883,1), (756214835,578039905009444,1),
  (765450000,1904026263836633,0), (771573600,2337821056392758,1), (774465300,1130942969353133,0), (779058000,668104780164758,1), (780588900,681971364271133,1), (787513235,2077693385084194,0),
  (789894635,2622214610832694,0), (802191600,2615152738520258,1), (803722500,232939100466008,1), (846537935,224714974550944,1), (854192435,47288209410319,0), (857934635,596698528242694,0),
  (858664800,2650262007465008,0), (861726600,1795228778039633,0), (865589135,1680366616870819,1), (873243635,1755158822483944,1), (880898135,316637203574569,0), (883329300,1710658386258758,0),
  (890934035,53184237298069,0), (891614435,2640873234065944,0), (894045600,2312162416510883,0), (901530000,642446140282883,1), (926194500,2225032226614133,0), (928356035,2646769261953694,1),
  (929256300,361123114173758,0), (933849000,2042146176392258,0), (938441700,2083745928711383,0), (939802500,1619658169826633,0), (939922835,607520044448194,0), (941333400,372429900164258,0),
  (948257735,1504468451552944,0), (950518800,2599490656209383,1), (950639135,1544551735793944,1), (953700935,515148940873444,0), (962936100,1548954362152133,1), (964467000,2571696829273508,0),
  (966628535,2011854407004319,0), (969059700,1226092242447008,0), (976544100,2456894129887133,0), (976664435,2757277323742819,0), (979776000,692610904307258,1), (987380735,2559323646696694,1),
  (988791300,45637095200633,0), (1003370135,378327124992694,1), (1007332200,1951085301237008,0), (1014936935,1744034012662819,1), (1021060535,1702980188851819,0), (1022471100,1233468343179008,0),
  (1047085835,771844525393819,1), (1048666500,1190497703717258,0), (1049297135,1835956241686444,1), (1053259200,2745411280558883,1), (1056150900,2421299591157383,0), (1059382800,2296439675476883,1),
  (1063075235,2121913594242319,1), (1069929000,780566052838508,1), (1077703835,188246950208194,1), (1085358335,1019696068082569,0), (1086038735,580757415805444,0), (1090000800,177691135443758,0),
  (1093012835,716159817565069,0), (1093062600,583752759787133,1), (1109732400,510549812719883,1), (1127373035,2447505356488069,0), (1134347135,2204579302117069,0), (1137288600,255710385127133,0),
  (1137408935,2688490331719069,0), (1145063435,1376078198186569,0), (1148004900,1739980813017383,0), (1149535800,2132175853254383,1), (1160372435,1903991065543444,1), (1168026935,1348235844272194,0),
  (1175681435,414152166870319,0), (1202387135,1818486529426444,0), (1207830335,1207495474877569,0), (1209411000,376518298102883,1), (1212472800,2169784261591883,1), (1215484835,2291163563505694,1),
  (1216165235,212801601329194,0), (1220757935,55901748094069,1), (1221658200,2883531193114508,0), (1243721435,1036935277194694,0), (1249845035,2256976307152444,0), (1250745300,2516448864251258,1),
  (1252276200,1521439565342633,0), (1261411835,2235478855676944,0), (1264473635,71090692364569,0), (1285956000,2709270813321008,0), (1288117535,1243732996072444,0), (1310400635,2789814662827069,1),
  (1313342100,2733133954998383,1), (1331883000,350859658221008,1), (1334895035,860066572306819,1), (1336425935,2867554882384069,1), (1343229935,1000358067150319,0), (1347822635,2482881523814569,1),
  (1363131635,2254137478910194,1), (1365562800,1538690906199383,0), (1410589535,2188189315128694,1), (1413020700,1716336042743258,0), (1420505100,46619766515258,0), (1422156335,1157815980638194,1),
  (1425218135,128413185717694,0), (1464171035,2585625269043694,0), (1466552435,734066272631569,0), (1469493900,364240972542383,1), (1471145135,2342699214672694,0), (1474206935,2826610244274694,1),
  (1501642800,1159877180283758,1), (1503974435,427133133619069,1), (1526307300,598602015208133,0), (1535492700,1438458432107633,1), (1541566535,1113923328584944,1), (1542977100,2669260319547758,1),
  (1544508000,791484623001008,0), (1552162500,1491364970417258,0), (1568272235,878834381241694,0), (1571334035,1614964381597444,0), (1584311400,2160891692781758,0), (1593496800,100229946013133,1),
  (1593617135,1647732223829569,0), (1596678935,2762190680315944,1), (1609606535,2367253865793694,0), (1619522100,966509302705883,0), (1630238400,1315794362204258,0), (1631769300,68566092541883,0),
  (1634951435,2253385310743444,0), (1642605935,1445411118718444,1), (1650260435,132998985185944,1), (1657914935,964448103060319,1), (1669311635,1210322171375194,0), (1696237200,1255026453377633,0),
  (1697768100,1647221493614633,0), (1702991435,353978713530319,1), (1703721600,2485828340817758,0), (1712907000,929604535556633,0), (1720681835,1048084350505069,0), (1725274535,2152279351038694,0),
  (1728336335,1122876556118194,0), (1729016735,2701689669871069,1), (1729917000,2442857701356008,1), (1743525000,1333045703061008,1), (1751980235,908314520680444,1), (1768189500,15113625724133,0)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (2900518163668125, 66552562575398, [
  (9645935,1649215794900214,0), (353637900,2386967093509898,1), (402576935,2293775386826464,1), (503325900,391901689928648,1), (673596000,2690830901132273,0), (705404700,889133375128898,0),
  (892514700,2746078866154523,1), (1059042600,309029742395273,1), (1212472800,149424510108773,0), (1311641100,2380828430729648,1), (1496880000,419525672439773,0), (1665279000,1800724797996023,1),
  (1768189500,66552562575398,0)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (2900518163668125, 73540447479398, [
  (67359600,1206123730435523,1), (387317700,1509987538057898,1), (419126400,2608808175722648,0), (437837400,184036377523898,0), (469646100,1282857015188648,1), (572556600,2449202943436148,0),
  (993554100,101164429990523,0), (1330812635,2761272165950839,0), (1463200200,1310480997699773,1), (1481911200,1786227363169148,1), (1682118900,1365728962722023,0), (1723743635,505313594208964,1),
  (1768189500,73540447479398,1)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (2900518163668125, 78017061246023, [
  (385446600,596734066177148,0), (491879435,204688962401464,0), (538876800,437128833890648,0), (587525400,1093965751377398,1), (589396500,2011695837024773,1), (705404700,900597873799523,0),
  (823284000,707229996221648,0), (841995000,1182976361691023,0), (873803700,2281796999355773,1), (884810435,849248554327714,0), (892514700,2757543364825148,0), (1008522900,1646445401599898,1),
  (1311641100,2392292929400273,0), (1515591000,906736536579773,1), (1650310200,271384938823898,1), (1768189500,78017061246023,0)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (2900518163668125, 107363751493898, [
  (50519700,1681930754628023,0), (218918700,162611716516148,1), (254469600,196374361807523,0), (303118200,853211279294273,0), (389188800,2461540927719773,1), (420997500,659843401716398,0),
  (471517200,2234410404850523,1), (538876800,466475524138523,0), (689705735,1282351837440214,0), (810186300,113502414274148,1), (1082636735,1926911429366464,1), (1096464600,1301333662252523,1),
  (1601661600,2544412875253148,1), (1768189500,107363751493898,0)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (2900518163668125, 205218403639148, [
  (201008435,823771890615214,0), (217047600,2243254446682148,1), (286278300,1393049651617523,0), (303118200,951065931439523,1), (402286500,281951688392273,1), (469646100,1414534971348398,1),
  (570685500,1663150813948523,1), (593939435,1468331482541464,0), (1008522900,1773646743993023,1), (1094593500,481458228750398,0), (1347192000,2553256917084773,0), (1496880000,558191513503523,1),
  (1515591000,1033937878972898,1), (1547399700,2132758516637648,1), (1768189500,205218403639148,0)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (2900518163668125, 211769545736648, [
  (84199500,902369108514773,0), (202078800,709001230936898,0), (223971935,881094383968339,1), (269438400,1841584513893023,0), (284407200,481870708067648,0), (419126400,2747037273979898,1),
  (616902935,1525653975894589,1), (808315200,2200696286537648,1), (974843100,2664165326446523,0), (1379000700,758110533178898,0), (1717669800,1537720706270648,1), (1768189500,211769545736648,1)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (2900518163668125, 256620605615273, [
  (86070600,1864950254040773,0), (101039400,505236448215398,0), (535084835,433978935813964,1), (557587800,1091478743729273,0), (624947400,2224062026685398,1), (791475300,2687531066594273,0),
  (928015835,1078538527740214,1), (1027233900,2300795311438523,0), (1077753600,974844150904523,1), (1465071300,2411291241483023,0), (1700829900,2024555486327273,1), (1719540900,2500301851796648,0),
  (1768189500,256620605615273,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (2900518163668125, 344320987509398, [
  (99168300,2575724908130273,1), (315315635,2075949912084589,1), (353637900,2664735518443898,1), (469646100,1553637555218648,0), (537005700,2686220838174773,0), (909354600,2581863570910523,1),
  (976714200,813928690198523,0), (1145113200,2195127815754773,0), (1582950600,2305623745799273,0), (1614759300,503926219795898,0), (1633470300,979672585265273,0), (1690574135,1431390320158339,0),
  (1768189500,344320987509398,0)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (2900518163668125, 665545321690148, [
  (67359600,1798128604646273,1), (149688000,1570998081777023,1), (284407200,935646484021148,1), (303118200,1411392849490523,1), (321439235,2007162920060839,0), (334926900,2510213487155273,0),
  (370477800,2543976132446648,1), (587525400,1681494011821523,1), (656756100,831289216756898,0), (772764300,2620709417199773,0), (1161953100,2074368429757523,0), (1397711700,1687632674601773,0),
  (1582950600,2626848079980023,1), (1696697735,1362603328134589,1), (1768189500,665545321690148,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (2900518163668125, 1136244881395523, [
  (185238900,2075460286773773,0), (284407200,1406346043726523,0), (429112535,846700887956464,0), (469646100,2345561449104773,1), (623076300,2185956216818273,1), (822043535,1491260479882714,1),
  (1414551600,1716348514129148,1), (1532430900,1522980636551273,0), (1599790500,2655563919507398,0), (1768189500,1136244881395523,1)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (3287253918823875, 34738610026007, [
  (1685255,2927610640901026,0), (6327720,119874341106407,0), (7400615,2547345958328251,0), (7604735,1752787049509576,0), (10614240,283587382122932,0), (12043080,2815509175198607,0),
  (16737840,2048792620294307,1), (18166680,435915993983357,1), (19391400,931881125044757,0), (20207880,786110934328607,1), (21432600,710379731681507,1), (30005640,2752894814840057,0),
  (36129240,373301633624807,1), (40824000,2036294496981632,0), (41488655,2060785355700151,0), (42865200,2815261687608257,0), (44550455,2719721065007026,1), (47151720,692189393790782,0),
  (49192920,2042852918125907,0), (50009400,1754158643982632,0), (51438240,2856839602787057,1), (54908280,2737550584238357,0), (56133000,660882213611507,1), (61031880,2787666821284232,1),
  (70625520,1860949539218657,0), (71290175,2395388577853351,1), (75780815,3209375262514501,0), (77565600,1336523335267007,0), (78994440,2725052460925682,0), (84505680,1526717548450982,1),
  (85730400,1879758596085257,0), (89200440,2475089994672182,1), (92058120,535653492894407,0), (92874600,2533744553585132,0), (96344640,2700303701890682,0), (103897080,1566315562906982,0),
  (103949375,324536165599726,0), (108440015,1138522850260876,0), (110633040,721021698066557,1), (114103080,3031442097778982,1), (115736040,2025281299211057,0), (116144280,2381168454134357,0),
  (122676120,2215475512395032,1), (123084360,3000134917599707,1), (125942040,60229831832057,0), (132065640,2968827737420432,0), (137168640,842909336313932,0), (141863400,2505902199670757,0),
  (143292240,464253323078432,0), (145333440,3101233598257682,1), (156355920,1276260107016782,0), (157172400,1130489916300632,0), (158601240,2090246791677932,0), (161254800,401638962719882,0),
  (163296000,3038619237899132,1), (166205975,1097934885443476,0), (180033840,3194660163614807,1), (182687400,2220672751792382,1), (183503880,502737643377857,1), (184116240,1036568375762807,1),
  (184728600,1284550941293507,0), (186973920,2098537625954657,0), (190239840,2944697697361307,0), (194578655,848714881961026,1), (197179920,276410242002782,0), (198865175,599247390888226,0),
  (201874680,1510630855078232,1), (202078800,973954015404257,1), (203507640,1933710890781557,0), (204120000,2324617539739382,1), (205548840,1712209497418307,1), (207590040,2205328521190682,1),
  (212488920,1902403710602282,1), (218612520,2095444031075282,1), (221318375,1381926895370101,0), (222899040,1973308905237557,1), (223511400,1649595137059757,1), (224940240,3038124262718432,1),
  (226981440,529837534521182,0), (229839120,2878123535557157,1), (230095535,88433004405826,1), (231524375,2959041564875476,1), (262754735,2162379011538826,1), (301333415,1489336509582001,0),
  (306028175,794143868288851,0), (307457015,2521359761341501,0), (316234175,2657106704648476,0), (317867135,2446371021465451,0), (350526335,1518911276628826,0), (384614375,1889895174563476,1),
  (404005775,298549968612976,0), (405434615,1882841778238501,0), (464833535,2631986714227951,0), (498921575,1144957527609976,1), (534438455,2099764651180276,1), (540357935,1067865143215951,1),
  (562811135,1850544647697826,0), (573017135,1426722149223451,1), (616290575,1058955589963351,1), (654869255,2101002089132026,0), (659155775,1851534598059226,0), (684466655,371682551561401,1),
  (687528455,2459859095139526,1), (697734455,892643929248151,0), (714268175,1706754357704476,1), (724474175,1568780026084351,0), (727535975,941398984547101,0), (755704535,2915978724154576,1),
  (781015415,1436126677656751,0), (800406815,1559870472831751,0), (809183975,2410237833274351,0), (822451775,2359502877252601,1), (843476135,128649737837701,0), (883279535,2692002454887826,1),
  (898384415,2207669240572876,0), (905732735,187428040545826,0), (931043615,2852374413434626,0), (942678455,1154362056043276,0), (959212175,2397244734780976,1), (972479975,2489433862186351,0),
  (1000648535,2320152350386951,0), (1030450055,2083059238831651,0), (1034736575,1404819497477476,0), (1036369535,1194083814294451,1), (1040656055,2373857157492901,1), (1065966935,1894473694984951,1),
  (1067395775,3192917337756226,0), (1070457575,2708460379646101,0), (1091277815,1129242065622751,0), (1098626135,3110875201555201,1), (1100054975,1550837175783976,0), (1150676735,2593007418747826,0),
  (1152105575,2176362060393601,1), (1153738535,3251943128054701,0), (1162515695,2958917821080301,0), (1178793000,34738610026007,1)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (3287253918823875, 35536070039357, [
  (2653560,1205409909623807,0), (15717240,2446188943843532,1), (15921360,194423103044057,0), (21228480,1676626281650207,0), (22044960,387463423517057,0), (25515000,554022571822607,0),
  (26943840,3228868448325407,1), (28765175,2743301132643151,0), (30413880,2109110845786832,1), (31826975,3116388675095776,0), (32250960,2995982625806057,1), (35721000,2876693607257357,1),
  (36537480,1730454832551332,0), (43477560,491408211464057,1), (52647215,1680094444499551,1), (53683560,2814079246898807,1), (57153600,1551397560933107,1), (57970080,262234702799957,1),
  (58582440,2511154436310407,0), (61424375,2244613638087901,1), (64910160,309504832556807,0), (77958095,629014648283101,1), (79402680,366179490746957,0), (82448735,1443001332944251,0),
  (86138640,2808139544730407,0), (86342760,2271462705056432,0), (89812800,3009718187070482,0), (91241640,1110993393905282,0), (95324040,2240155524877157,0), (100018800,1044666719691482,1),
  (101651760,2325291255957557,0), (106958880,234392348885582,0), (109816560,152968931660432,1), (112674240,1643710432133657,1), (116144280,3239510414710457,0), (117981360,982052359332932,0),
  (122267880,2146233984339332,0), (124921440,171777988527032,0), (125313935,520491339914626,0), (129207960,1764731863814807,1), (132678000,3074683679537357,0), (147563015,96792585235426,0),
  (150436440,1976581241154407,0), (151865280,77856447989207,0), (152681760,2790567925815557,1), (154110600,891843132650357,0), (160846560,46549267809932,1), (161663040,2759260745636282,0),
  (164316600,641880666396857,0), (165133080,1639503143097707,0), (166357800,2135468274159107,1), (171256680,1260847129862207,1), (173297880,610573486217582,0), (174114360,1608195962918432,1),
  (174930840,747805355066657,0), (175543200,1424560170878732,1), (181054440,797921592112532,1), (181855175,3103395576602401,0), (183095640,1576888782739157,1), (185749200,2175066288615107,1),
  (200445840,1980912273985532,0), (201874680,653883814528832,1), (202487040,1330638630340907,1), (202675415,1952949512860426,1), (211452575,2803316873303026,0), (214121880,3183825706881707,0),
  (219837240,591269454170282,1), (223919640,2863824252559157,1), (225960840,641385691216157,0), (229430880,1236717089803082,0), (230655600,2018530387718732,0), (233905775,298742458961026,1),
  (260645495,2689967556922726,0), (263503175,2714221340777026,0), (303510695,3053774314737226,0), (328821575,2431466768802151,0), (343518215,2821630954988926,0), (413531375,3272924575992151,0),
  (420879695,2681924210236351,0), (423737375,848164909538026,0), (425370335,208656976073626,1), (434147495,773176169661976,1), (454967735,1766591357326876,1), (472930295,1735284177147601,1),
  (521714975,209646926435026,1), (526205615,1023633611096176,0), (545597015,3984738854176,0), (554374175,2569441100422276,1), (570907895,2954779278597226,0), (588462215,2940424998356926,1),
  (606424775,2909117818177651,1), (646432295,2819898541856476,0), (665823695,1943173753041601,0), (689705735,737042981470876,0), (734203895,1318886306383726,0), (738490415,3070355983290676,1),
  (793602815,1210486741810426,1), (796460495,2663981359935976,0), (797889335,961019250737626,1), (802379975,1775005935398776,0), (831977375,2475395816089276,1), (836468015,2128581926551,1),
  (843816335,2555458051567501,1), (864636575,404543403835651,1), (869127215,1218530088496801,0), (913829495,1005814504590976,0), (919748975,545611330335151,0), (927097295,1098003631996351,0),
  (940569215,252709767155926,1), (947917535,1519722485952751,1), (961185335,1468987529931001,1), (986496215,2275920818267176,0), (993844535,827375951948626,1), (1038546815,471736284615676,0),
  (1077125495,942086450075851,0), (1097945735,1506729387459376,0), (1106722895,784931830203601,0), (1111213535,1598918514864751,0), (1133462615,2461536511029676,0), (1140810935,1155915728138251,1),
  (1142239775,2883131621190901,0), (1178793000,35536070039357,1)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (3792985290950625, 20821818471283, [
  (3742200,3781697181032908,1), (30618000,1362252151935658,1), (47408135,1707538031954519,1), (52050600,3637043857391158,0), (94915800,1755043514081533,0), (95596200,2198966446977283,1),
  (107843400,2933433465108283,1), (111705935,2765975824607144,1), (176003735,1680552365852894,1), (178264800,2044334296775908,0), (187450200,1770622540602283,1), (238820400,1809585971493283,1),
  (260253000,786129597861283,0), (260933400,3703738590072658,1), (278623800,1722917721103408,0), (304599335,1488654295796894,0), (312303600,1433928365602408,0), (321489000,1325129013383158,1),
  (368897135,1722530068677644,0), (382725000,1204478813087533,0), (404157600,345934843409908,1), (433194935,966931417832144,0), (481383000,3236415388217533,0), (497492735,1365719594667269,1),
  (499753800,2524079471915908,0), (511320600,2979535961105533,1), (560989800,3063078887437783,1), (561790535,3578544215000519,0), (582422400,2369447321714533,0), (591607800,2095735565540908,1),
  (612360000,2112567894602533,0), (616102200,2080457966213533,1), (626088335,514171908793769,0), (642978000,2134698996431908,0), (652163400,2685549260030158,1), (690386135,1077872489583269,0),
  (698090400,822253267298908,1), (704214000,3168435623816908,1), (720203400,1726931462152033,1), (729388800,1618132109932783,1), (737893800,2879446268315908,1), (738574200,25121122124158,1),
  (754683935,2466135090144644,0), (768511800,3561226985962783,1), (818981735,3524572882797269,0), (821242800,859963395649033,0), (863427600,2327025410394283,0), (881798400,3593638341545158,0),
  (883279535,2439149424043019,1), (903911400,2849192496854533,1), (921601800,373634416022158,0), (937591200,2560203141353533,0), (947577335,694076349471269,1), (965147400,3388191912376408,0),
  (1011875135,2247251353987019,1), (1020259800,2405570991152158,1), (1059382800,1874979807866533,0), (1060063200,2978552356579783,0), (1072310400,1404245719349533,0), (1076172935,2481127126867769,0),
  (1090000800,2721672929467783,0), (1102248000,1147366292237533,1), (1140470735,1725528476022269,1), (1151917200,1560734026478533,1), (1184916600,992734142036158,0), (1204768535,2124316652857394,0),
  (1269066335,544155982240019,1), (1280512800,2016491942861533,1), (1289698200,93656147144158,1), (1295141400,3645039610310158,1), (1307388600,2730382588897408,0), (1333364135,1272768966983894,1),
  (1372366800,1753060440440908,1), (1380871800,3344199406732783,0), (1381552200,1149523876358533,0), (1393799400,3533114934033283,1), (1397661935,1836469547773394,1), (1423737000,3276235506921283,1),
  (1461959735,3224732148334769,1), (1503343800,629212946825908,0), (1524776400,2409267440418283,1), (1525456800,1863715949587783,0), (1568322000,1301014837913158,1), (1576827000,418467744889408,1),
  (1590555335,3197746482233144,1), (1598940000,2147707959514408,0), (1628877600,1890828532402408,0), (1638063000,3266240815772533,0), (1654853135,1452673407661394,1), (1668681000,1144510666195033,0),
  (1719150935,3005848412177144,1), (1745226000,2766506258335033,0), (1816327800,2156417618944033,0), (1846945800,2343461124727783,0), (1847746535,2484125534212394,0), (1867698000,2525205857743783,0),
  (1879945200,1610548836331033,1), (1912044335,2882913711047519,1), (1919748600,2513355009667408,0), (1920429000,318679479293158,1), (1950366600,61800052181158,0), (1959552000,1931949547414408,0),
  (1976342135,1302753040430144,0), (1984046400,3565795987630783,1), (1990170000,1954080649243783,0), (2012283000,55247976872533,0), (2014664400,454591414327033,0), (2024530200,1614277014775408,0),
  (2040639935,2031366025174019,0), (2054467800,1357397587663408,0), (2076580800,1437513762744658,1), (2088828000,2666717992738783,1), (2104937735,2595066605963519,0), (2158569000,509133871738783,0),
  (2169235535,190343915574269,1), (2189867400,1799749926235783,0), (2211300000,281556340740658,1), (2233533335,1248781708226894,1), (2241237600,24676913628658,0), (2241918000,3107198309794408,0),
  (2244979800,3785552276190283,1), (2254165200,2192541288381658,0), (2281041000,2411694722554408,1), (2297831135,163358249472644,1), (2311659000,1279438996703158,1), (2333091600,3059493490295533,0),
  (2345338800,990449641202158,1), (2362128935,2211270465851519,1), (2398069800,2247083745793408,0), (2410317000,1662251532289408,1), (2426426735,3764445470367269,1), (2428687800,1939390039714033,0),
  (2437873200,2160415495403533,0), (2458625400,1682510612602033,0), (2490724535,205335952297394,0), (2532789000,1091126323789408,0), (2541294000,538404038674408,1), (2555022335,3242722592402519,0),
  (2563407000,783432617710033,0), (2619320135,3641510769237644,1), (2633148000,3738133019295658,0), (2667508200,3728154192736033,0), (2679755400,3143321979232033,1), (2683617935,2061350098620269,0),
  (2747915735,2789963083364144,0), (2761743600,2874591704043658,0), (2812213535,3353663664153644,1), (2850535800,448594599637783,0), (2876511335,948940973764394,0), (2897143200,3316944042616033,1),
  (2940809135,2007378766417019,1), (2976069600,1710210185214283,1), (3001244400,819556287147658,0), (3005106935,921955307662769,1), (3041047800,238150824894658,1), (3069404735,2969867524041644,0),
  (3083232600,385913608004908,0), (3123036000,2772931416930658,0), (3133702535,730057237606769,1), (3154334400,3568810259564533,1), (3198000335,963933010487519,0), (3205704600,2618299266729283,0),
  (3206385000,2897309795670658,0), (3224075400,1905963350427658,1), (3262298135,208334359642019,0), (3266940600,2332736662479283,1), (3276126000,2553762118168783,0), (3292115400,452608340686408,0),
  (3298239000,819841849751908,0), (3326595935,607122536477144,1), (3374784000,1452363018165658,0), (3390893735,2819947156810394,1), (3404721600,1195483591053658,0), (3423092400,3121746138022033,0),
  (3454390800,289552093659658,1), (3455191535,3548560141554269,1), (3497256000,3354923868981283,1), (3505761000,328515524550658,1), (3519489335,319275431393144,1), (3527193600,3098044441869283,0),
  (3536379000,20821818471283,0)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (5478756531373125, 135524278902304, [
  (6584135,5295575618331872,0), (17810735,3886752510264497,0), (33679800,2640098693244304,0), (40263935,1069106294129747,1), (101039400,2170490990555179,1), (141303335,4825967915642747,0),
  (172141200,4414172236736554,1), (179625600,4361993603104429,0), (183367800,1596526020601804,1), (205821000,1439990119705429,0), (219889535,442962690544247,1), (231116135,4512896113849997,0),
  (280665000,918203783384179,0), (287249135,2947537104886247,1), (303118200,761667882487804,0), (320928935,4199824312057247,0), (351766800,3161885029565554,0), (354608735,5452111519228247,0),
  (359251200,3109706395933429,0), (377061935,2634465303093497,1), (392931000,135524278902304,1)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (5478756531373125, 140680270367929, [
  (11226600,2801790585606304,1), (18711000,2749611951974179,1), (41624735,1900664597705747,1), (52851335,491841489638372,1), (64077935,4561774912944122,0), (67359600,5149829099051929,0),
  (74844000,5097650465419804,1), (75304535,3152951804876747,0), (119750400,4784578663627054,0), (120210935,2996415903980372,1), (142203600,4628042762730679,0), (153430200,1810396546595929,1),
  (176343935,1431056895016622,0), (190852200,1549503378435304,0), (209563200,4158435060041554,0), (266156735,1117985093223872,0), (321829200,3375755555559679,0), (378422735,3466023606669497,1),
  (389649335,2057200498602122,0), (392931000,140680270367929,0)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (5478756531373125, 166460227696054, [
  (3522335,1450855902244622,1), (48428735,1294320001348247,1), (56133000,2514498741141679,1), (59875200,5227787690012179,1), (67359600,5175609056380054,0), (93335135,1137784100451872,0),
  (101039400,2201426939348929,1), (104781600,4914715888219429,0), (115788335,3798894415690247,0), (127014935,2390071307622872,1), (127234800,4758179987323054,1), (160694735,3642358514793872,0),
  (171921335,2233535406726497,0), (172141200,4445108185530304,0), (179625600,4392929551898179,0), (217047600,4132036383737554,1), (224532000,4079857750105429,1), (239280935,4738109821068497,0),
  (250507535,3329286713001122,1), (261734135,1920463604933747,1), (284187335,4581573920172122,1), (295413935,3172750812104747,1), (351546935,1607391803140997,1), (351766800,3192820978359304,0),
  (374220000,3036285077462929,1), (392931000,166460227696054,1)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (5478756531373125, 172647417454804, [
  (11226600,2833757732693179,0), (32099135,1830749353431872,1), (37422000,5390510780667304,1), (43325735,421926245364497,0), (48648600,2572864564532554,0), (56133000,2520685930900429,0),
  (65778935,3083036560602872,0), (110685335,2926500659706497,1), (121911935,1517677551639122,0), (127234800,4764367177081804,1), (134719200,4712188543449679,1), (149688000,4607831276185429,1),
  (234177935,3865716065084747,1), (245404535,2456892957017372,0), (256631135,1048069848949997,1), (269438400,3772973138071429,1), (335217335,2143821155224622,0), (340540200,537897852879679,1),
  (346443935,734998047157247,0), (351766800,3199008168118054,1), (380123735,1987285254328247,1), (392931000,172647417454804,1)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (5478756531373125, 212864150886679, [
  (4542935,3912119988275372,0), (26996135,1094473772140622,0), (37422000,5430727514099179,0), (44906400,5378548880467054,1), (49449335,3755584087378997,1), (56133000,2560902664332304,1),
  (71101800,2456545397068054,1), (93555000,2300009496171679,1), (116808935,781401970347872,1), (168399000,1778223159850429,1), (172941935,4694799492757247,0), (195395135,1877153276622497,1),
  (217047600,4178440306928179,0), (229074935,3129440483793497,1), (239500800,4021904406031804,1), (280665000,995543655368554,0), (318087000,734650487207929,1), (318887735,2816368682000747,0),
  (340540200,578114586311554,1), (341340935,5477478997239122,1), (348024600,525935952679429,0), (352567535,4068655889171747,1), (392931000,212864150886679,0)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (5478756531373125, 396004967745679, [
  (78026135,174438655014497,0), (89812800,5248617895533304,1), (111705935,1426725862185497,1), (116008200,2326614412134304,1), (123492600,2274435778502179,1), (134159135,4087836177423872,1),
  (145385735,2679013069356497,1), (201518735,1113654060392747,1), (212745335,5183587483698497,0), (258211800,1335220373123929,0), (261954000,4048509321994429,1), (268878335,3618228474734747,1),
  (318087000,917791304066929,0), (325571400,865612670434804,0), (329313600,3578901619305304,1), (336237935,644046357703622,0), (347464535,4713979781009372,0), (381704400,3213651183880429,1),
  (392931000,396004967745679,0)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (5478756531373125, 441171452984554, [
  (1481135,1952636991679247,1), (56133000,2789209966430179,1), (57614135,387277982715497,0), (80067335,3048388297953872,0), (91293935,1639565189886497,0), (102520535,230742081819122,0),
  (124973735,2891852397057497,0), (136200335,1483029288990122,1), (147426935,74206180922747,0), (168399000,2006530461948304,0), (172141200,4719819410818804,0), (194594400,4563283509922429,1),
  (239500800,4250211708129679,1), (282146135,5083355009606747,0), (314344800,3728425371808429,1), (327052535,4926819108710372,1), (348024600,754243254777304,0), (349505735,2109172892575622,1),
  (359251200,3415353570015679,1), (362993400,649885987513054,1), (370477800,597707353880929,0), (385446600,493350086616679,1), (392931000,441171452984554,1)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (5478756531373125, 518717564627554, [
  (11226600,3179827879865929,1), (27336335,233835676698497,0), (38562935,4303769100004247,1), (61016135,1486122883869497,1), (63617400,2814577444441054,0), (112266000,5214794591518804,1),
  (123492600,2397148375384054,1), (150828935,1173051082076747,0), (173282135,3834161397315122,0), (175883400,2031897939959179,1), (184508735,2425338289247747,0), (206961935,5086448604486122,1),
  (220789800,1718826138166429,0), (235758600,1614468870902179,0), (251868335,4929912703589747,1), (269438400,4119043285244179,0), (276922800,4066864651612054,0), (285548135,703443379387622,0),
  (296774735,4773376802693372,1), (341681135,4616840901796997,1), (348024600,831789366420304,0), (364134335,1799194685662247,0), (389188800,3284185147130179,1), (392931000,518717564627554,0)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (5478756531373125, 549447273762679, [
  (7604735,2461842708824372,1), (11226600,3210557589001054,0), (26195400,3106200321736804,0), (63737735,896483699860622,0), (71101800,2793128519944054,1), (127234800,5141167033389679,0),
  (131097335,3401058114202622,0), (142323935,1992235006135247,0), (153550535,583411898067872,0), (164777135,4653345321373622,0), (168399000,2114806282726429,0), (187230335,1835699105238872,0),
  (220910135,3087986312409872,0), (235758600,1645198580037304,1), (239500800,4358487528907804,0), (254589935,4340273519580872,1), (265816535,2931450411513497,0), (273180600,1384305411876679,1),
  (284407200,4045415727115054,1), (291891600,3993237093482929,1), (295633800,1227769510980304,1), (299496335,4183737618684497,0), (303118200,1175590877348179,1), (321949535,1366091402549747,1),
  (336798000,3680165291690179,0), (355629335,2618378609720747,0), (362993400,758161808291179,1), (389309135,3870665816891747,1), (392931000,549447273762679,1)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (5478756531373125, 1018436257475929, [
  (2501735,5393951935495997,1), (78586200,3209938870025179,1), (101039400,3053402969128804,0), (103541135,3672057025635872,0), (114767735,2263233917568497,0), (125994335,854410809501122,0),
  (160914600,2635973900071804,0), (202078800,5088369680781679,1), (204580535,1950162115775747,0), (238260335,3202449322946747,0), (280665000,1801115761957804,1), (305619935,228267205915622,0),
  (316846535,4298200629221372,0), (351766800,4044797008139179,0), (359251200,3992618374507054,1), (392931000,1018436257475929,1)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (5478756531373125, 1168991208272179, [
  (46727735,4957755057504122,0), (56133000,3517029721717804,0), (63617400,3464851088085679,1), (80407535,731285733301997,1), (101039400,3203957919925054,0), (147767135,3235860147643997,1),
  (192673535,3079324246747622,0), (202078800,5238924631577929,1), (248806535,1513965237783872,0), (271259735,4175075553022247,0), (293712935,1357429336887497,0), (299376000,4560602394360304,1),
  (314344800,4456245127096054,1), (316166135,4018539652125872,0), (327392735,2609716544058497,0), (333055800,1586420277329179,1), (348024600,1482063010064929,0), (370477800,1325527109168554,0),
  (383525735,1044357535094747,1), (389188800,3934458790774804,1), (392931000,1168991208272179,0)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (9861761756471625, 169887128495687, [
  (12859560,2726928911991887,0), (25719120,1853792693237087,1), (38578680,9127329229828412,0), (51438240,5681559509385362,0), (64297800,1807017538660937,0), (76189055,350574524048641,1),
  (77157360,2648970321031637,1), (90016920,918289601714087,1), (93267095,6583714478740291,1), (102876480,7763053888024037,1), (108031775,9736417644277216,0), (115736040,9033778920676112,0),
  (128595600,2586603448263437,0), (141455160,2142239479790012,1), (153346415,615633733313491,1), (154314720,4699281263286212,0), (156952535,4774332705691441,0), (167174280,3826145044531412,0),
  (180033840,1237919824651112,0), (180902615,7080628312231366,1), (192893400,7653911860679687,1), (205752960,3779369889955262,0), (231472080,2890641953008412,1), (244331640,9735406239318362,0),
  (257191200,1144369515498812,1), (270050760,4558955799557762,1), (273981335,6250183702811941,0), (282910320,4114591831084337,1), (295769880,6671633614580537,0), (308629440,5798497395825737,0),
  (311879615,8906880489355741,0), (321489000,3210272175945437,1), (322902095,8148454768728166,1), (333380255,2377497889015141,1), (334348560,9626264211974012,0), (347208120,5751722241249587,1),
  (350458295,3465370840330291,1), (360067680,6593675023620287,0), (372927240,4862994304302737,0), (382301015,8563491457745116,1), (385786800,1845996834141062,1), (386587535,8482934247086191,1),
  (398646360,3116721866793137,1), (411505920,6531308150852087,1), (424365480,6086944182378662,0), (437225040,8643985965874862,0), (450084600,7770849747120062,1), (462944160,5182624527239762,0),
  (475803720,1736854806796712,0), (488663280,7724074592543912,1), (501522840,8566027374914612,0), (514382400,6835346655597062,1), (540101520,5089074218087462,1), (540357935,7859471759062816,1),
  (552961080,8503660502146412,0), (565820640,8059296533672987,1), (578680200,754576560697562,1), (591539760,9743202098414387,0), (604399320,7154976878534087,0), (607649495,8922472207547791,1),
  (617258880,3709207158091037,0), (624251255,9161751459484516,1), (629150135,249228355800316,0), (630118440,9696426943838237,0), (639492215,728653066239991,1), (642978000,676617969737312,1),
  (656093975,6541971571834591,1), (660992855,6204893473777891,1), (664598975,5647097693060716,0), (668697120,5790701536729712,1), (681556680,7061426569381787,1), (694416240,614251096969112,0),
  (732570935,1613297457946066,0), (826942415,146026030624366,0), (881442455,3042002069104891,0), (886341335,6992646473861941,0), (890627855,909277759263766,0), (900969935,3961335971391691,1),
  (918184055,2229005334805141,0), (924920015,6267631577931616,1), (976970615,8045829914596366,0), (1013712215,5946516429452491,1), (1054740335,9340684987307566,1), (1062632975,2270748241710841,0),
  (1115976335,8128614513568441,0), (1118425775,4101125212007716,0), (1122031895,8688596434667041,1), (1182111215,8294554942898116,0), (1234161815,9643981029281491,1), (1246953335,93104934221191,0),
  (1274509535,4414238261732191,0), (1302746135,9641382409582816,0), (1342481495,5525705029994041,1), (1351666895,3392980720152916,0), (1405010255,2390490987508516,0), (1439302415,4747439054206741,1),
  (1491353015,4381776139464616,1), (1555038455,2572394366415766,0), (1638251375,5541296748186091,0), (1659752015,6729814652910241,1), (1672543535,6183155813758816,1), (1696493615,8489451420298741,1),
  (1727043575,3505092598581466,1), (1738678415,8921729744776741,0), (1817128535,2118378381918691,1), (1818965615,62498968881241,0), (1844072375,8411121597952966,0), (1929734735,9496395929569441,1),
  (1984234775,2959382461859716,0), (1990970735,6998008704986191,0), (2014920815,9304304311526116,1), (2016077495,5056097327304916,1), (2112898415,4277831351517616,1), (2114055095,5174891370672916,0),
  (2118341615,4236789659451241,0), (2176583855,7613716581845266,0), (2177740535,3365509597624066,0), (2216319215,7785761705070241,1), (2272112015,5328416172553366,0), (2273268695,8369337443115541,0),
  (2305111415,1033062802370491,1), (2343690095,6739631660660791,0), (2365190735,2354110311727066,1), (2367640175,9045927267200716,1), (2370089615,8019843717609616,0), (2380431695,781367922984541,1),
  (2397033455,4450825177172266,1), (2409824975,1331532836332591,0), (2431325615,9380406745558741,1), (2473510415,3381101315816116,0), (2488275095,530992977413791,1), (2492561615,9454653022663741,1),
  (2495011055,4569619220540266,1), (2498617175,1010417687853466,0), (2526853775,663522582046216,0), (2529303215,7355339537519866,1), (2562302615,1344897166211491,0), (2597275175,7180489554937591,0),
  (2628437495,7513649099480416,1), (2654224655,7764065292982891,0), (2730701615,3692935679657116,1), (2752202255,1451275582130266,1), (2753358935,204474349878691,0), (2781595535,2430212745759691,0),
  (2850179855,7144108879156141,1), (2882022575,9240823744601341,0), (2911415855,9362216407668016,1), (2918151815,3539080894322866,0), (2921757935,2552512863324316,0), (2924207375,9673102069079341,0),
  (2987892815,3147225542935366,0), (3009393455,6908376949347766,1), (3019735535,5243940408380566,0), (3038786735,1884502609037941,1), (3104921615,8910799042869616,0), (3107371055,3168220740183391,1),
  (3111657575,3087663529524466,0), (3115263695,386006497400416,1), (3117713135,5362734451748566,0), (3142819895,7279773326599666,0), (3178949135,4579436228290816,1), (3181398575,3553352678699716,1),
  (3202899215,6885731834830741,0), (3249370535,8952541949775316,1), (3270190775,4518554281064716,1), (3276926735,8557180524191191,0), (3298427375,5029203675820216,1), (3305163335,9067829918946691,0),
  (3333876215,8711984011955116,0), (3334556615,1471322076948616,0), (3355376855,4326462663021391,0), (3396404975,4290453218625466,1), (3404297615,3223327976967991,1), (3429404375,6855455852944591,0),
  (3432534215,5020294122567616,1), (3438589775,6866592794510341,0), (3474719015,2451166695075991,1), (3502275215,1198260768929116,0), (3527381975,6116705395749841,0), (3534117935,293569882404691,0),
  (3536379000,169887128495687,0)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (16436269594119375, 16197776328287, [
  (28576800,11805269142650537,1), (35501135,10587807330621616,1), (36741600,9252434648190287,0), (38782800,1825332061786787,0), (42645335,15001129785537991,1), (42865200,5551257734506037,0),
  (55913135,2881662486098491,0), (63277200,14890820675339162,0), (98998200,7116616743469787,1), (117149135,4774942552275991,1), (129396335,4581902231802991,1), (143904600,11656157869464662,1),
  (145725935,7421203612093366,1), (145945800,10660639037281787,0), (150828935,8531804173788991,1), (153890735,12056646179348866,1), (164316600,4559451216178412,1), (174522600,6013440809484662,1),
  (176563800,10734885314386787,0), (202078800,12225998046245537,0), (206161200,3088756210523537,0), (214326000,14113709641640162,1), (220449600,6124810225142162,0), (221250335,3134099828255491,1),
  (242902800,176445991079912,1), (244944000,1324788410303912,0), (251067600,7628297336518412,1), (253108800,1630435584386162,1), (261053735,14655265878023866,0), (266156735,13622005188312616,0),
  (275562000,12118340944443287,1), (282486335,10744343231517991,0), (309241800,3195794593349912,1), (317406600,642960098889662,1), (328413335,5732719526930491,1), (343722335,1203696623525491,1),
  (350065800,10440993800846162,1), (360271800,8321881308474287,0), (365154935,14443663988274616,0), (373319735,16220624886987616,1), (377402135,4960558245038491,0), (393731735,16375304630956366,0),
  (404157600,7999528722043412,0), (418446000,6747860233848287,0), (423329135,9238999963214116,1), (434775600,8073774999148412,1), (438638135,10426940396894116,1), (450885335,13092381744963616,1),
  (459270000,14707679858480162,1), (471517200,6590705613976037,0), (472317935,14183802018407116,0), (485805600,5339037125780912,0), (487626935,13227881200680241,1), (496812335,8080758040376116,1),
  (499874135,13034840880207241,1), (525609000,9151583455122662,0), (550904135,11992299405857866,1), (566433000,9965198908398287,0), (574597800,266160242581787,1), (579480935,11065458379997116,0),
  (582762600,14864215759376537,1), (587645735,10698558027303241,1), (592968600,7742760347055287,0), (594789935,13682639647948366,1), (597051000,10754065602638912,0), (603975335,6391655236237366,0),
  (605215800,8915851525314287,0), (607037135,12774978910339741,0), (630730800,1831519251545537,1), (633572735,2113832237037616,0), (634813200,15562130764163537,1), (642978000,13009296269703287,0),
  (658067135,8873955767447866,0), (669513600,2211412702732787,1), (671554800,3359755121956787,1), (673596000,2364236289773912,0), (681540935,16126579602654616,1), (694808735,14011798143113866,0),
  (711138335,2558691180691741,0), (715220735,3447171630048241,0), (719303135,14340337919303491,1), (725646600,3776771711696537,0), (741976200,5817306894132287,1), (752982935,1660929946697116,1),
  (776676600,12475960512499037,1), (786882600,10356848020127162,0), (788703935,2288929707210241,1), (792786335,7465132659380491,0), (793006200,2367948603629162,1), (806054135,12496555371195991,0),
  (818301335,5871931296502366,0), (822383735,6045791328723241,1), (826466135,11221994280893491,1), (838933200,16057105944863537,1), (845056800,8782826945501162,0), (864228335,10864993431813616,0),
  (872393135,15500435999069116,0), (887922000,25478560966412,1), (895866935,599826903071491,0), (904031735,8808371556005116,1), (929546735,4356688524584491,0), (956302200,14197855422359162,1),
  (964467000,12359641345034537,1), (986700335,8219969809947991,1), (991002600,2990998612335287,0), (994865135,13570032794339116,0), (1007332200,4316913377635412,1), (1008132935,2165185912035241,1),
  (1016297735,10373730564968866,1), (1020380135,11976831431460991,1), (1025703000,16081235984922662,0), (1086719135,16409952893605366,1), (1102248000,8406027089193287,0), (1110192935,80102963336491,1),
  (1114495200,3147534513231662,0), (1118357735,5430165947727616,0), (1128783600,16188274367749037,0), (1139790335,2233863718357366,0), (1147955135,4010824617070366,0), (1160422200,13263589768787912,1),
  (1169387735,99901970564491,0), (1178793000,16197776328287,1)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (16436269594119375, 246017502589412, [
  (12707735,11123342977517866,0), (32659200,12187912455952787,0), (40824000,9635077961492537,1), (42865200,2207975375089037,0), (55112400,6239548221890537,0), (61236000,6826093811020037,1),
  (77005535,5822158792220866,1), (82108535,11935102273865866,0), (85730400,14174619087487412,1), (93335135,2229876418290616,0), (102520535,15662884103512741,0), (105121800,6503741224589162,0),
  (107163000,10510565312355662,1), (115327800,8672351235031037,0), (118850135,636675055412491,1), (119870735,11578101424785991,1), (128035535,16213543992041491,1), (136200335,2983476130906366,0),
  (139822200,2443088585921537,0), (147987000,12038801182766912,0), (164777135,5629737190723741,0), (168399000,4942094529480662,1), (177024335,4722076453115116,1), (180646200,11117528627689037,0),
  (204580535,3573115314915241,1), (217848335,4316815523916991,1), (242342735,8933077802920366,0), (243363335,3438234578174491,1), (249026400,1707431723606162,0), (255150000,8010940649820662,0),
  (263314800,2599624486817912,1), (263775335,2878293905007616,1), (285768000,13087529846875037,0), (299496335,4220914082656366,0), (300056400,12550481775815537,1), (312764135,15683920548692491,0),
  (321489000,1025603412191912,0), (333176135,7977775704169366,0), (342361535,686791292458366,1), (349505735,15819420004409116,0), (350526335,8895335945391991,1), (364354200,8704524621776537,1),
  (376601400,4875272880086162,0), (386807400,2756160387714287,1), (394412135,9871055770346866,1), (397013400,11356354152376787,1), (399515135,4550072577821866,1), (402576935,3787192080567991,0),
  (403597535,4723932610042741,1), (414824135,11454976348586866,1), (432174335,5226332418453241,1), (436256735,7544053702080991,1), (438858000,8456418312450662,1), (449524535,13290096831032116,0),
  (457689335,8635473975524491,0), (461311200,2508054078388412,0), (473558400,7968867759461162,0), (493970400,872161106174912,1), (514382400,8782483212736787,1), (518464800,12508408885456037,1),
  (541938600,10707317946683912,1), (546021000,7287039448046912,1), (547502135,13175015101519366,0), (563831735,5295010224775366,1), (564852335,5517130337114491,0), (584803800,2664589979284787,1),
  (585264335,9244912166761366,1), (586845000,15246859072678787,1), (590927400,11826580574041787,0), (601133400,11136708915941162,0), (605676335,10828832745001366,0), (621545400,1181520594112412,1),
  (629710200,7204131105279662,0), (654665135,10056671463109366,1), (694008000,10504378122596912,0), (702172800,805339456780412,1), (728148335,1752225368915116,0), (733251335,7865168850560116,0),
  (736313135,9246149604713116,0), (741416135,7498268497866241,0), (754223400,15795662804279912,0), (774075335,13176871258446991,0), (790965000,10739491333429412,0), (799590335,15156771981246991,1),
  (801171000,2903415503972537,0), (823064135,12404709976554991,0), (828167135,652143029809366,0), (839953800,4712549789431037,1), (840414335,3317584377878866,1), (847558535,7730906832795241,1),
  (855262800,5464293345119162,1), (861386400,11767802271333662,0), (864908735,15794671245374116,0), (881238335,11487768454308241,1), (885320735,13805489737935991,1), (886341335,14742230267410741,0),
  (889963200,689020289315912,0), (898128000,8855492051890037,0), (910835735,7209945455108491,0), (912416400,11176925649373037,0), (916498800,7756647150736037,1), (927165335,8620006001127616,0),
  (928746000,10358979163266287,0), (932828400,9082561916036162,0), (939412535,9856206514925866,1), (943034400,13395033177884912,0), (947577335,14491649082181366,0), (951199200,4410614929204037,1),
  (968549400,12742284658336787,0), (972071735,2671641767065366,0), (977174735,923760660218491,1), (992483735,8543284848119116,0), (1009373400,16414381780154912,1), (1013916335,11778566372969491,1),
  (1022081135,11411666020275616,1), (1039991400,7913183051632412,1), (1049637335,13835806967753866,1), (1050197400,7223311393531787,1), (1054279800,4517653312030412,0), (1054740335,653999186736991,0),
  (1071630000,2130016784128787,0), (1083317135,1156398995147491,0), (1100667335,9220163407726366,0), (1104289200,4781846314729037,1), (1106330400,8788670402495537,1), (1114495200,6950456325170912,1),
  (1129244135,14724906136086241,0), (1130824800,6132509839064162,0), (1143072000,6590980600187537,1), (1147154400,10316906272906787,0), (1157360400,15343997951891162,1), (1164965135,5348220056700616,0),
  (1165525200,642616366125287,1), (1170068135,7173441035531866,1), (1174150535,8776541902023991,0), (1178793000,246017502589412,1)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (49308808782358125, 1, [
  (142323935,41385866114630993,0), (144705335,17055567346981118,0), (150828935,28302022171460993,0), (218188535,6230460145072118,0), (273300935,6687074749267868,0), (277043135,46551550844211368,0),
  (295413935,33125967786699743,1), (307661135,36324126172997618,1), (347464535,14024256844510868,0), (386587535,25014768252637118,1), (402576935,8049287694485993,0), (414824135,41261503600480118,0),
  (466194335,44730867137869868,0), (472317935,15243958185619118,1), (500554535,27202971030648368,0), (506678135,19154674592466368,1), (613160735,33799958991086243,0), (616902935,24355626303671618,0),
  (689705735,48964761089782493,0), (693447935,39520428402367868,0), (730189535,46971042309854618,0), (822043535,33439658307468368,0), (828167135,44686113131948243,1), (846537935,7678056308960993,1),
  (861166535,12272250944491493,0), (879537335,5278251641200493,0), (938391935,7009839815015993,1), (950639135,23071165709755118,1), (990442535,2915157632675243,0), (1002689735,23264206030228118,1),
  (1014936935,26462364416525993,1), (1017318335,49297013179827368,1), (1057802135,30152404388644493,1), (1072430735,43322044029802493,0), (1106790935,25794147922580993,1), (1109172335,27190184171813618,0),
  (1137408935,28429890759808493,1), (1174150535,3722585896192118,1), (1225520735,17911255690616243,1), (1274509535,26416166732993993,0), (1278251735,16971834045579368,0), (1336425935,45562219201787243,1),
  (1351054535,48012552585910868,1), (1412290535,1831368226600868,1), (1436784935,12515407502010368,0), (1547009735,6997052956181243,1), (1553133335,31106675289102368,0), (1635801935,29647735943989118,0),
  (1657914935,13209403953283493,0), (1672543535,9228153583186493,0), (1719150935,16337028376331618,1), (1727655935,16116351941602868,1), (1752150335,39663558725453618,0), (1786510535,43574275132300868,1),
  (1792634135,18375088682863868,0), (1811004935,4949505625352243,0), (1817128535,37634572963900868,0), (1844004335,38995342231508618,1), (1856251535,5747859343889618,0), (1874622335,41631085068736118,1),
  (1880745935,25007343624926618,1), (1967156735,3384765335364368,1), (2010021935,22081834067330993,0), (2022269135,40287021213476993,0), (2036897735,2003990820869993,0), (2040639935,41868466915813493,0),
  (2049144935,43791651732491618,0), (2059010735,4860410092826243,0), (2071257935,3770845976310368,0), (2083505135,26263755625270118,0), (2089628735,18215459187088118,1), (2114123135,28899498462497618,0),
  (2138617535,31008092732279618,1), (2189987735,19470427509821243,0), (2202234935,18380863393305368,1), (2218224335,31429440354850493,1), (2238976535,34406922306419618,0), (2300892935,14963472249889118,0),
  (2303274335,9927924744901118,1), (2331510935,39037827601185368,0), (2362128935,28810402929971618,0), (2370633935,37165171500870368,0), (2404994135,32500442902090118,1), (2407375535,3882421631626493,0),
  (2435612135,20129156979469493,0), (2460106535,20093889997844618,1), (2486982335,23598520516859243,0), (2606392535,33877917582046493,0), (2610134735,24433584894631868,1), (2652999935,253428598460993,0),
  (2679875735,8045781620289368,0), (2692122935,26250968766435368,0), (2695865135,16806636079020743,0), (2698246535,1051782316998368,1), (2701988735,40916258411941868,0), (2716617335,36935008041844868,0),
  (2726483135,10866933910620743,1), (2728864535,40133166428142743,0), (2744853935,29599269624212243,1), (2919376535,44623003796408993,0), (2921757935,31012011285793493,1), (2943870935,3854373038053493,1),
  (2989117535,8940449259404618,0), (3001364735,25001775154143743,0), (3017354135,42338074618502618,1), (3019735535,11576192096632118,0), (3035724935,5330017795515368,0), (3044229935,13684786366414118,1),
  (3054095735,479879743631243,0), (3129960335,6057837550802993,0), (3154454735,16741876826212493,0), (3166701935,19940035212510368,0), (3185072735,15089897160626243,0), (3201062135,23850751619357618,1),
  (3265359935,31529672828942243,0), (3267741335,11487096564106118,0), (3279988535,10397532447590243,0), (3322853735,35526184933777493,1), (3335100935,38724343320075368,1), (3341224535,2805850613603993,1),
  (3344966735,42670326708547493,1), (3359595335,10818880070161118,1), (3371842535,26880205964900243,1), (3424573535,2358310554387743,1), (3475943735,7971535343184368,0), (3491933135,29595557310356993,1),
  (3498056735,6540232112326868,0), (3522551135,73381376481368,0), (3528674735,9175974949554368,1), (3536379000,1,0)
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

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (forall_append orbList_25_ok (forall_append orbList_26_ok (forall_append orbList_27_ok (forall_append orbList_28_ok (forall_append orbList_29_ok (forall_append orbList_30_ok (forall_append orbList_31_ok (forall_append orbList_32_ok (forall_append orbList_33_ok (forall_append orbList_34_ok (forall_append orbList_35_ok (forall_append orbList_36_ok (forall_append orbList_37_ok (forall_append orbList_38_ok (forall_append orbList_39_ok (forall_append orbList_40_ok (forall_append orbList_41_ok (forall_append orbList_42_ok (forall_append orbList_43_ok (forall_append orbList_44_ok (forall_append orbList_45_ok (forall_append orbList_46_ok (forall_append orbList_47_ok (forall_append orbList_48_ok (forall_append orbList_49_ok (forall_append orbList_50_ok (forall_append orbList_51_ok (forall_append orbList_52_ok (forall_append orbList_53_ok (forall_append orbList_54_ok (forall_append orbList_55_ok (forall_append orbList_56_ok (forall_append orbList_57_ok (forall_append orbList_58_ok (forall_append orbList_59_ok (forall_append orbList_60_ok (forall_append orbList_61_ok (forall_append orbList_62_ok (forall_append orbList_63_ok (forall_append orbList_64_ok (forall_append orbList_65_ok (forall_append orbList_66_ok (forall_append orbList_67_ok (forall_append orbList_68_ok (forall_append orbList_69_ok (forall_append orbList_70_ok (forall_append orbList_71_ok (forall_append orbList_72_ok (orbList_73_ok)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [107242, 119317, 124252, 128032, 143887, 145777, 154492, 156382, 189247] [
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,3,2),(113,3,13),(138,5,1),(71,13,11),(105,19,17),(89,8,11),(125,4,7),(18,5,10),(43,0,11),(69,110,76),(119,149,204),(96,27,22),(95,10,6),(92,25,116),(146,108,16),(130,62,95),(144,21,54),(132,15,33),(147,0,9),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,5,1),(107,10,9),(140,21,20),(75,10,16),(97,20,22),(90,0,5),(123,4,9),(30,1,11),(44,3,8),(68,103,100),(119,153,211),(96,106,131),(95,188,218),(93,22,19),(145,17,57),(131,7,78),(144,52,78),(132,27,53),(147,0,10),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,6,3),(109,0,1),(136,6,7),(78,10,17),(100,20,1),(87,11,1),(120,0,3),(20,0,2),(45,4,6),(69,84,91),(119,74,124),(96,79,114),(95,9,40),(92,132,6),(146,46,84),(130,35,94),(144,45,74),(132,2,22),(147,0,11),(0,0,0)],
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,5,2),(113,4,7),(138,2,3),(71,10,16),(105,6,9),(89,8,1),(125,2,7),(18,2,6),(43,6,8),(69,16,28),(119,85,143),(96,62,102),(95,8,51),(92,83,98),(146,103,21),(130,20,93),(144,49,77),(132,126,145),(147,0,12),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,4,3),(109,15,8),(136,20,2),(78,9,18),(100,4,7),(87,0,4),(120,10,1),(24,0,5),(49,3,9),(68,64,106),(119,98,173),(96,116,190),(95,183,14),(93,40,80),(145,76,118),(131,23,87),(144,14,60),(132,75,95),(147,0,13),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,4,1),(110,5,15),(137,8,11),(73,13,20),(106,1,11),(84,7,11),(124,12,1),(23,5,11),(39,4,10),(68,86,18),(119,229,42),(96,230,69),(95,181,17),(93,71,2),(145,37,92),(131,54,92),(144,18,65),(132,136,154),(147,0,14),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,1,5),(115,4,1),(133,15,2),(70,8,19),(94,0,10),(85,10,3),(127,9,2),(15,3,9),(52,1,10),(69,131,60),(119,176,235),(96,180,31),(95,3,110),(92,12,81),(146,126,52),(130,65,104),(144,13,63),(132,44,67),(147,0,15),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,2,3),(117,10,9),(139,10,14),(79,3,20),(101,0,14),(83,0,7),(128,13,5),(31,4,11),(40,0,13),(69,22,92),(119,43,114),(96,47,155),(95,2,112),(92,53,128),(146,83,15),(130,23,97),(144,16,68),(132,99,131),(147,0,16),(0,0,0)],
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,1,2),(113,6,1),(138,13,7),(71,15,5),(105,3,14),(89,0,5),(125,10,3),(26,0,4),(55,5,1),(68,48,68),(119,234,71),(96,147,86),(95,179,117),(93,112,8),(145,120,64),(131,71,103),(144,4,69),(132,39,72),(147,0,17),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [190402, 305692, 309472, 313252, 313987, 326482, 330997, 341602, 342337] [
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,0,2),(113,8,2),(138,18,9),(71,12,4),(105,5,1),(89,8,3),(125,0,7),(18,4,7),(43,7,3),(69,107,1),(119,155,236),(96,133,76),(95,1,184),(92,16,37),(146,92,34),(130,39,107),(144,61,89),(132,78,109),(147,0,18),(0,0,0)],
  [(0,0,0),(0,5,6),(1,18,13),(9,0,1),(61,1,2),(116,12,6),(142,0,9),(80,2,14),(103,1,15),(86,7,4),(129,9,6),(13,3,4),(50,6,2),(69,36,41),(119,122,5),(96,214,162),(95,245,186),(92,65,70),(146,133,111),(130,80,15),(144,5,83),(132,51,98),(147,0,29),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,2,4),(114,17,10),(135,5,21),(74,1,24),(99,24,18),(81,0,11),(122,15,10),(32,1,3),(48,8,3),(69,86,104),(119,132,21),(96,192,153),(95,244,192),(92,23,35),(146,60,39),(130,59,3),(144,12,86),(132,164,36),(147,0,30),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,6,1),(110,14,9),(137,16,9),(73,10,3),(106,19,17),(84,0,12),(124,11,8),(22,4,5),(51,4,11),(69,20,34),(119,150,36),(96,175,143),(95,243,199),(92,101,123),(146,118,96),(130,47,133),(144,18,88),(132,105,154),(147,0,31),(0,0,0)],
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,5,2),(113,11,7),(138,4,17),(71,6,3),(105,2,18),(89,0,6),(125,9,3),(26,5,6),(55,4,3),(68,110,12),(119,110,257),(96,59,19),(95,168,135),(93,109,10),(145,111,96),(131,35,119),(144,35,94),(132,133,176),(147,0,32),(0,0,0)],
  [(0,0,0),(0,5,6),(1,18,13),(9,0,1),(61,4,2),(116,0,1),(142,15,10),(80,9,8),(103,7,5),(86,7,5),(129,8,6),(13,0,10),(50,4,3),(69,67,128),(119,59,216),(96,237,236),(95,240,236),(92,131,49),(146,129,115),(130,34,132),(144,36,95),(132,152,24),(147,0,33),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,2,3),(109,7,10),(136,5,17),(78,1,3),(100,0,2),(87,0,8),(120,6,1),(24,1,6),(49,6,7),(68,90,23),(119,38,203),(96,101,108),(95,164,173),(93,91,33),(145,50,39),(131,6,116),(144,56,99),(132,116,165),(147,0,34),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,0,5),(115,13,3),(133,0,16),(70,2,10),(94,21,1),(85,10,5),(127,7,2),(15,4,10),(52,5,8),(69,25,105),(119,104,6),(96,169,198),(95,239,13),(92,68,28),(146,100,89),(130,49,26),(144,55,100),(132,84,144),(147,0,35),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,2,3),(117,1,9),(139,12,7),(79,0,9),(101,20,23),(83,6,12),(128,8,14),(27,4,7),(47,4,6),(68,117,75),(119,77,231),(96,43,84),(95,162,195),(93,75,44),(145,98,91),(131,37,15),(144,1,87),(132,108,159),(147,0,36),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [351052, 362392, 378247, 393367, 394522, 504877, 511702, 516217, 530602] [
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,1,4),(114,0,13),(135,0,23),(74,8,18),(99,16,20),(81,0,12),(122,14,10),(32,0,8),(48,7,10),(69,27,3),(119,1,182),(96,246,52),(95,233,37),(92,20,118),(146,57,51),(130,50,37),(144,71,106),(132,13,77),(147,0,37),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,2,5),(115,0,14),(133,19,18),(70,12,20),(94,4,14),(85,10,6),(127,6,2),(15,2,1),(52,0,9),(69,52,49),(119,44,217),(96,189,17),(95,229,63),(92,0,135),(146,97,95),(130,2,1),(144,13,92),(132,5,67),(147,0,38),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,3,1),(112,1,6),(143,5,6),(77,8,17),(98,7,18),(91,0,7),(126,9,3),(19,1,8),(53,8,11),(68,102,14),(119,58,232),(96,248,118),(95,159,25),(93,83,116),(145,71,77),(131,12,24),(144,51,103),(132,143,19),(147,0,39),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,5,3),(109,9,5),(136,18,4),(78,8,20),(100,21,9),(87,0,10),(120,4,1),(24,3,8),(49,1,11),(68,60,119),(119,103,31),(96,176,82),(95,156,61),(93,34,87),(145,43,55),(131,25,58),(144,0,91),(132,68,138),(147,0,40),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,4,3),(109,12,8),(136,1,8),(78,7,19),(100,5,13),(87,11,7),(120,7,3),(20,1,7),(45,2,9),(69,121,50),(119,8,207),(96,167,72),(95,227,132),(92,54,124),(146,12,25),(130,67,84),(144,56,107),(132,104,165),(147,0,41),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,5,2),(111,9,1),(134,0,5),(76,12,19),(104,1,14),(88,0,12),(121,9,8),(33,1,4),(42,1,7),(68,70,104),(119,65,50),(96,16,179),(95,152,53),(93,0,45),(145,19,70),(131,3,84),(144,10,104),(132,106,8),(147,0,48),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,0,3),(108,6,19),(141,14,24),(72,3,24),(102,18,10),(82,0,15),(118,9,7),(25,4,8),(38,5,11),(69,72,7),(119,123,105),(96,112,26),(95,219,133),(92,22,73),(146,9,65),(130,57,101),(144,3,102),(132,141,43),(147,0,49),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,5,4),(114,6,2),(135,4,12),(74,9,25),(99,2,19),(81,8,6),(122,4,2),(14,1,10),(37,3,12),(68,94,32),(119,101,88),(96,221,150),(95,150,85),(93,108,54),(145,63,112),(131,34,91),(144,25,108),(132,94,179),(147,0,50),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,0,3),(117,12,15),(139,17,6),(79,13,2),(101,21,19),(83,0,13),(128,7,5),(31,6,13),(40,11,7),(69,77,46),(119,190,185),(96,11,232),(95,213,176),(92,45,7),(146,44,102),(130,60,106),(144,29,111),(132,0,91),(147,0,51),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [533227, 540787, 551392, 553282, 558952, 560842, 569137, 572917, 578587] [
  [(0,0,0),(0,5,6),(1,18,13),(9,0,1),(61,0,2),(116,5,8),(142,14,5),(80,5,1),(103,9,6),(86,0,9),(129,4,3),(34,0,2),(35,2,1),(68,74,46),(119,25,16),(96,4,233),(95,148,114),(93,89,64),(145,4,62),(131,5,89),(144,50,118),(132,86,170),(147,0,52),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,5,1),(110,6,13),(137,15,2),(73,0,24),(106,4,3),(84,7,6),(124,2,1),(23,4,1),(39,8,7),(68,49,40),(119,53,51),(96,228,217),(95,147,131),(93,4,118),(145,113,54),(131,50,96),(144,58,122),(132,142,49),(147,0,53),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,4,3),(117,13,5),(139,15,8),(79,7,12),(101,4,5),(83,0,1),(128,4,5),(31,3,5),(40,6,8),(69,112,134),(119,116,121),(96,41,63),(95,208,224),(92,106,115),(146,42,110),(130,18,100),(144,57,123),(132,110,16),(147,0,54),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,7,3),(108,10,2),(141,11,28),(72,11,15),(102,7,12),(82,0,1),(118,6,7),(25,3,5),(38,4,6),(69,12,26),(119,246,251),(96,158,177),(95,206,226),(92,19,36),(146,3,74),(130,48,108),(144,59,127),(132,162,79),(147,0,55),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,3,4),(114,11,7),(135,3,22),(74,0,6),(99,21,25),(81,0,2),(122,8,10),(32,4,5),(48,6,9),(69,82,119),(119,140,154),(96,0,36),(95,204,246),(92,10,41),(146,29,94),(130,63,112),(144,71,132),(132,158,77),(147,0,56),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,6,3),(109,3,1),(136,11,21),(78,4,11),(100,11,16),(87,11,12),(120,2,3),(20,5,6),(45,1,3),(69,115,21),(119,14,26),(96,125,157),(95,203,249),(92,52,84),(146,124,64),(130,19,103),(144,0,105),(132,41,138),(147,0,57),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,6,5),(115,5,6),(133,17,12),(70,6,14),(94,8,15),(85,0,2),(127,10,12),(29,1,5),(56,1,4),(68,61,105),(119,4,18),(96,219,12),(95,144,191),(93,95,25),(145,103,48),(131,52,102),(144,26,114),(132,122,28),(147,0,58),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,4,3),(108,8,12),(141,5,26),(72,9,18),(102,16,21),(82,6,7),(118,0,1),(16,6,11),(41,0,6),(68,107,41),(119,19,33),(96,199,2),(95,141,197),(93,57,104),(145,34,106),(131,38,100),(144,32,117),(132,56,149),(147,0,59),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,0,4),(114,9,15),(135,24,20),(74,12,19),(99,1,11),(81,8,9),(122,1,2),(14,4,11),(37,7,9),(68,63,6),(119,177,193),(96,49,124),(95,138,214),(93,50,111),(145,56,5),(131,53,105),(144,43,120),(132,52,147),(147,0,60),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [580477, 710152, 710887, 719602, 729052, 731677, 742282, 743017, 751732] [
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,4,3),(109,2,8),(136,3,19),(78,0,16),(100,18,6),(87,0,2),(120,12,1),(24,4,10),(49,5,10),(68,85,34),(119,49,62),(96,164,240),(95,136,221),(93,82,37),(145,20,100),(131,11,95),(144,45,121),(132,112,22),(147,0,61),(0,0,0)],
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,5,2),(113,14,7),(138,14,12),(71,7,19),(105,7,13),(89,8,2),(125,1,7),(18,3,9),(43,5,10),(69,9,93),(119,100,187),(96,37,168),(95,190,66),(92,64,32),(146,35,28),(130,76,56),(144,61,148),(132,167,109),(147,0,78),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,2,1),(112,15,8),(143,17,11),(77,6,18),(98,14,1),(91,0,3),(126,0,3),(19,5,12),(53,6,12),(68,99,66),(119,66,145),(96,170,46),(95,126,256),(93,73,46),(145,31,24),(131,62,42),(144,7,126),(132,11,135),(147,0,79),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,2,3),(108,17,14),(141,20,17),(72,10,26),(102,28,14),(82,0,8),(118,16,7),(25,0,11),(38,3,10),(69,10,124),(119,255,84),(96,120,10),(95,189,94),(92,15,126),(146,116,114),(130,78,66),(144,3,125),(132,102,43),(147,0,80),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,3,1),(110,0,1),(137,0,1),(73,8,22),(106,7,23),(84,0,8),(124,0,8),(22,0,1),(51,3,9),(69,13,15),(119,164,242),(96,201,119),(95,187,111),(92,89,92),(146,70,71),(130,79,82),(144,18,136),(132,34,154),(147,0,81),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,5,1),(112,0,2),(143,13,15),(77,1,19),(98,20,15),(91,0,5),(126,11,3),(19,0,3),(53,4,13),(68,8,19),(119,256,92),(96,194,121),(95,124,43),(93,17,28),(145,28,30),(131,21,22),(144,38,141),(132,120,60),(147,0,82),(0,0,0)],
  [(0,0,0),(0,5,6),(1,18,13),(9,0,1),(61,1,2),(116,3,6),(142,2,6),(80,7,3),(103,14,11),(86,7,2),(129,1,6),(13,2,8),(50,1,10),(69,59,94),(119,75,172),(96,3,215),(95,185,142),(92,114,27),(146,75,80),(130,58,81),(144,36,142),(132,87,24),(147,0,83),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,4,1),(107,4,11),(140,7,9),(75,0,21),(97,13,8),(90,0,8),(123,1,9),(30,1,6),(44,2,12),(68,33,69),(119,39,126),(96,140,96),(95,121,70),(93,3,38),(145,74,81),(131,48,65),(144,52,149),(132,111,53),(147,0,84),(0,0,0)],
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,4,2),(113,0,9),(138,10,16),(71,14,9),(105,0,15),(89,8,4),(125,11,7),(18,2,8),(43,4,1),(69,63,125),(119,226,70),(96,95,70),(95,182,157),(92,60,113),(146,30,38),(130,61,83),(144,49,147),(132,17,145),(147,0,85),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [759292, 767587, 901042, 901777, 908602, 922567, 926347, 931282, 932017] [
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,6,3),(117,4,2),(139,21,4),(79,16,14),(101,12,10),(83,0,8),(128,12,5),(31,1,9),(40,4,3),(69,39,111),(119,247,99),(96,60,44),(95,180,174),(92,100,40),(146,19,27),(130,33,64),(144,57,154),(132,74,16),(147,0,86),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,2,3),(109,11,10),(136,10,15),(78,12,13),(100,15,17),(87,0,6),(120,8,1),(24,0,9),(49,0,2),(68,116,72),(119,239,93),(96,149,156),(95,118,129),(93,20,99),(145,0,11),(131,66,77),(144,14,139),(132,150,95),(147,0,87),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,5,2),(111,11,1),(134,15,18),(76,0,10),(104,5,10),(88,9,2),(121,6,12),(17,4,12),(36,0,5),(69,81,64),(119,56,221),(96,257,77),(95,171,237),(92,79,58),(146,73,1),(130,43,102),(144,41,168),(132,148,118),(147,0,100),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,4,5),(115,2,7),(133,10,20),(70,4,15),(94,12,19),(85,0,7),(127,5,12),(29,2,6),(56,0,5),(68,54,37),(119,12,196),(96,135,204),(95,107,166),(93,85,68),(145,67,121),(131,31,93),(144,55,177),(132,169,144),(147,0,101),(0,0,0)],
  [(0,0,0),(0,5,6),(1,18,13),(9,0,1),(61,4,2),(116,7,1),(142,8,1),(80,6,13),(103,8,13),(86,7,6),(129,7,6),(13,1,11),(50,0,8),(69,55,54),(119,80,244),(96,224,56),(95,169,255),(92,111,110),(146,59,123),(130,12,99),(144,50,175),(132,20,170),(147,0,102),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,1,5),(115,4,1),(133,7,2),(70,0,17),(94,20,7),(85,0,8),(127,4,12),(29,0,4),(56,3,7),(68,84,111),(119,215,130),(96,161,21),(95,106,211),(93,32,55),(145,61,2),(131,61,101),(144,13,159),(132,93,67),(147,0,103),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,6,3),(108,7,5),(141,19,8),(72,1,20),(102,0,15),(82,6,14),(118,10,1),(16,5,8),(41,5,10),(68,17,44),(119,223,151),(96,146,7),(95,105,223),(93,101,18),(145,115,60),(131,46,99),(144,19,162),(132,29,3),(147,0,104),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,3,1),(107,13,15),(140,17,8),(75,9,20),(97,14,4),(90,12,10),(123,13,11),(21,0,5),(46,5,7),(69,129,35),(119,152,76),(96,117,247),(95,167,48),(92,88,1),(146,22,87),(130,77,114),(144,8,156),(132,4,156),(147,0,105),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,2,4),(114,8,10),(135,14,2),(74,7,22),(99,14,4),(81,8,14),(122,12,2),(14,3,8),(37,2,10),(68,87,15),(119,112,40),(96,239,129),(95,104,230),(93,96,24),(145,12,90),(131,63,104),(144,25,166),(132,25,179),(147,0,106),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [936952, 939577, 942622, 966037, 973597, 977377, 983047, 987982, 1135402] [
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,5,1),(110,8,13),(137,6,20),(73,1,19),(106,12,2),(84,0,13),(124,10,8),(22,4,8),(51,2,8),(69,66,5),(119,34,222),(96,213,111),(95,165,64),(92,82,11),(146,43,120),(130,13,105),(144,18,163),(132,178,154),(147,0,107),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,6,1),(112,9,12),(143,18,10),(77,9,20),(98,3,16),(91,0,8),(126,8,3),(19,6,11),(53,3,10),(68,67,3),(119,136,64),(96,207,113),(95,102,253),(93,9,65),(145,1,80),(131,33,98),(144,38,173),(132,83,60),(147,0,108),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,4,2),(111,12,3),(134,11,4),(76,7,17),(104,0,11),(88,9,4),(121,4,12),(17,3,8),(36,7,13),(69,23,85),(119,191,108),(96,65,222),(95,163,78),(92,77,21),(146,66,11),(130,30,109),(144,24,167),(132,174,151),(147,0,109),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,1,3),(117,14,11),(139,20,18),(79,4,24),(101,15,11),(83,6,14),(128,6,14),(27,4,3),(47,3,1),(68,45,38),(119,220,169),(96,85,39),(95,100,58),(93,62,59),(145,22,104),(131,4,97),(144,1,160),(132,1,159),(147,0,110),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,1,4),(114,12,13),(135,8,9),(74,14,10),(99,8,7),(81,8,1),(122,9,2),(14,2,5),(37,1,13),(68,25,30),(119,240,197),(96,42,20),(95,98,72),(93,94,100),(145,9,99),(131,49,111),(144,12,165),(132,59,36),(147,0,111),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,5,1),(110,8,13),(137,17,20),(73,7,5),(106,0,24),(84,7,1),(124,7,1),(23,3,9),(39,3,2),(68,76,89),(119,250,209),(96,24,6),(95,97,89),(93,56,63),(145,69,29),(131,36,108),(144,18,169),(132,171,154),(147,0,112),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,4,2),(111,12,3),(134,1,4),(76,2,3),(104,7,9),(88,0,10),(121,11,8),(33,0,3),(42,3,4),(68,27,53),(119,146,94),(96,127,128),(95,95,99),(93,49,70),(145,94,53),(131,51,113),(144,24,174),(132,168,151),(147,0,113),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,4,3),(117,16,5),(139,0,3),(79,18,19),(101,24,1),(83,0,11),(128,9,5),(31,2,7),(40,10,12),(69,11,44),(119,68,10),(96,98,109),(95,158,172),(92,31,66),(146,121,79),(130,0,113),(144,16,171),(132,146,131),(147,0,114),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,7,3),(108,20,2),(141,2,9),(72,8,21),(102,11,22),(82,0,2),(118,5,7),(25,4,10),(38,1,9),(69,6,88),(119,7,32),(96,144,243),(95,149,250),(92,130,95),(146,69,78),(130,29,75),(144,3,20),(132,31,43),(147,0,1),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [1136137, 1138027, 1158817, 1175827, 1176982, 1182652, 1186432, 1304347, 1305502] [
  [(0,0,0),(0,5,6),(1,18,13),(9,0,1),(61,3,2),(116,2,4),(142,7,12),(80,0,11),(103,0,3),(86,0,1),(129,2,3),(34,1,3),(35,0,3),(68,97,65),(119,233,254),(96,15,126),(95,77,175),(93,15,103),(145,58,79),(131,18,64),(144,22,37),(132,58,66),(147,0,2),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,5,1),(107,6,9),(140,16,2),(75,3,18),(97,17,5),(90,0,1),(123,8,9),(30,4,10),(44,7,10),(68,120,92),(119,113,134),(96,137,244),(95,75,178),(93,58,30),(145,25,42),(131,45,75),(144,23,40),(132,117,128),(147,0,3),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,2,1),(107,8,1),(140,14,4),(75,12,22),(97,1,15),(90,0,2),(123,7,9),(30,2,5),(44,1,11),(68,28,42),(119,54,83),(96,166,73),(95,71,225),(93,113,7),(145,23,47),(131,2,72),(144,52,73),(132,40,53),(147,0,4),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,7,3),(108,20,2),(141,18,9),(72,0,25),(102,26,19),(82,6,9),(118,15,1),(16,3,9),(41,4,14),(68,11,58),(119,230,9),(96,210,152),(95,68,11),(93,93,26),(145,95,116),(131,47,82),(144,3,31),(132,23,43),(147,0,5),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,6,3),(108,3,5),(141,25,13),(72,17,5),(102,1,24),(82,0,5),(118,2,7),(25,3,7),(38,0,12),(69,56,122),(119,141,192),(96,196,142),(95,143,91),(92,129,51),(146,62,86),(130,14,88),(144,59,75),(132,65,79),(147,0,6),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,2,4),(114,5,10),(135,17,10),(74,4,26),(99,15,12),(81,0,5),(122,5,10),(32,4,7),(48,5,2),(69,19,74),(119,30,79),(96,40,254),(95,139,103),(92,122,55),(146,81,117),(130,32,90),(144,71,81),(132,62,77),(147,0,7),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,6,1),(110,4,9),(137,4,22),(73,15,6),(106,10,5),(84,0,5),(124,3,8),(22,2,9),(51,1,10),(69,61,14),(119,47,89),(96,23,241),(95,137,109),(92,72,26),(146,13,50),(130,16,89),(144,2,34),(132,173,9),(147,0,8),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,2,1),(107,12,1),(140,0,19),(75,1,23),(97,7,6),(90,0,9),(123,0,9),(30,3,9),(44,6,4),(68,118,59),(119,117,218),(96,100,92),(95,56,39),(93,52,110),(145,8,84),(131,0,94),(144,39,84),(132,54,89),(147,0,19),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,0,1),(107,14,3),(140,5,22),(75,15,13),(97,11,9),(90,12,4),(123,5,11),(21,2,7),(46,4,1),(69,48,126),(119,28,125),(96,91,81),(95,128,113),(92,78,18),(146,106,55),(130,41,111),(144,23,80),(132,90,128),(147,0,20),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [1316842, 1345192, 1347082, 1352752, 1357267, 1362937, 1381102, 1384882, 1503952] [
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,1,2),(111,13,8),(134,17,16),(76,11,14),(104,18,19),(88,9,1),(121,7,12),(17,0,9),(36,6,8),(69,78,38),(119,63,179),(96,29,50),(95,127,145),(92,63,33),(146,24,99),(130,73,118),(144,41,85),(132,80,118),(147,0,21),(0,0,0)],
  [(0,0,0),(0,5,6),(1,18,13),(9,0,1),(61,4,2),(116,11,1),(142,11,13),(80,4,12),(103,2,10),(86,7,3),(129,0,6),(13,7,9),(50,5,9),(69,83,114),(119,23,147),(96,13,103),(95,123,196),(92,38,56),(146,4,93),(130,74,125),(144,5,76),(132,61,98),(147,0,22),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,6,1),(107,17,7),(140,23,3),(75,8,19),(97,2,10),(90,12,6),(123,3,11),(21,1,4),(46,3,6),(69,116,17),(119,166,20),(96,136,225),(95,122,198),(92,76,104),(146,98,63),(130,28,116),(144,8,79),(132,119,156),(147,0,23),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,2,1),(110,11,2),(137,10,14),(73,14,21),(106,25,9),(84,0,10),(124,13,8),(22,0,6),(51,0,7),(69,58,101),(119,52,181),(96,235,89),(95,120,220),(92,67,109),(146,125,82),(130,45,120),(144,18,82),(132,114,154),(147,0,24),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,1,2),(111,13,8),(134,14,16),(76,5,15),(104,4,17),(88,0,3),(121,5,8),(33,2,5),(42,2,6),(68,83,10),(119,27,158),(96,99,205),(95,46,155),(93,39,81),(145,46,10),(131,19,107),(144,41,90),(132,73,118),(147,0,25),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,6,3),(108,11,5),(141,27,4),(72,13,23),(102,25,6),(82,6,12),(118,12,1),(16,4,10),(41,8,13),(68,36,96),(119,183,48),(96,193,71),(95,45,170),(93,36,86),(145,72,36),(131,32,112),(144,48,93),(132,69,115),(147,0,26),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,2,5),(115,10,14),(133,13,4),(70,5,21),(94,2,18),(85,10,4),(127,8,2),(15,0,11),(52,3,12),(69,71,40),(119,2,148),(96,227,139),(95,116,29),(92,42,9),(146,109,77),(130,46,128),(144,55,97),(132,92,144),(147,0,27),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,0,3),(108,15,19),(141,0,10),(72,7,27),(102,5,29),(82,0,11),(118,13,7),(25,6,2),(38,8,2),(69,135,102),(119,17,163),(96,209,132),(95,115,36),(92,121,103),(146,37,10),(130,31,124),(144,59,98),(132,26,79),(147,0,28),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,0,2),(111,6,10),(134,2,13),(76,8,20),(104,15,8),(88,9,6),(121,2,12),(17,2,11),(36,3,10),(69,109,80),(119,0,208),(96,8,212),(95,108,42),(92,125,99),(146,131,18),(130,53,87),(144,10,96),(132,125,8),(147,0,42),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [1508467, 1527367, 1534927, 1568947, 1570837, 1698622, 1711852, 1715632, 1720147] [
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,6,3),(108,18,5),(141,6,22),(72,16,6),(102,3,27),(82,6,16),(118,8,1),(16,6,1),(41,3,15),(68,5,112),(119,238,188),(96,130,87),(95,32,241),(93,84,69),(145,52,73),(131,28,74),(144,32,101),(132,82,149),(147,0,43),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,6,3),(117,4,2),(139,13,4),(79,6,5),(101,7,6),(83,6,2),(128,3,14),(27,2,5),(47,0,9),(68,13,31),(119,46,245),(96,35,33),(95,30,27),(93,107,11),(145,86,110),(131,29,76),(144,57,110),(132,132,16),(147,0,44),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,5,4),(114,3,2),(135,25,18),(74,16,17),(99,23,26),(81,8,3),(122,7,2),(14,7,9),(37,5,6),(68,108,24),(119,69,11),(96,253,9),(95,28,41),(93,21,60),(145,75,101),(131,1,73),(144,71,115),(132,177,77),(147,0,45),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,5,3),(117,7,3),(139,11,9),(79,17,21),(101,22,8),(83,6,3),(128,2,14),(27,1,8),(47,5,7),(68,71,55),(119,184,138),(96,94,182),(95,22,119),(93,106,90),(145,83,114),(131,17,81),(144,46,109),(132,153,55),(147,0,46),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,0,3),(108,1,19),(141,3,1),(72,2,19),(102,2,13),(82,6,3),(118,4,1),(16,2,13),(41,7,11),(68,95,82),(119,55,15),(96,206,58),(95,21,125),(93,29,14),(145,44,88),(131,44,86),(144,48,112),(132,32,115),(147,0,47),(0,0,0)],
  [(0,0,0),(0,5,6),(1,18,13),(9,0,1),(61,5,2),(116,9,10),(142,3,4),(80,10,15),(103,12,4),(86,7,8),(129,5,6),(13,5,6),(50,7,11),(69,118,120),(119,225,252),(96,218,110),(95,87,222),(92,90,91),(146,88,54),(130,6,110),(144,64,138),(132,35,140),(147,0,62),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,3,2),(111,0,5),(134,7,10),(76,13,1),(104,21,12),(88,9,11),(121,10,12),(17,5,6),(36,2,9),(69,37,68),(119,137,186),(96,25,200),(95,86,252),(92,117,24),(146,104,67),(130,69,123),(144,10,113),(132,88,8),(147,0,63),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,4,3),(117,16,5),(139,0,3),(79,18,1),(101,9,1),(83,0,4),(128,1,5),(31,4,8),(40,2,15),(69,90,8),(119,159,200),(96,1,187),(95,84,5),(92,69,108),(146,33,127),(130,52,121),(144,16,116),(132,21,131),(147,0,64),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,5,1),(107,16,9),(140,6,11),(75,14,7),(97,19,12),(90,0,3),(123,6,9),(30,0,7),(44,5,13),(68,113,35),(119,127,178),(96,123,67),(95,7,193),(93,42,79),(145,89,51),(131,27,110),(144,39,128),(132,160,89),(147,0,65),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [1721302, 1723927, 1726972, 1730752, 1734532, 1736422, 1743982, 1751542, 1767397] [
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,4,1),(107,0,11),(140,10,15),(75,11,5),(97,21,16),(90,12,13),(123,10,11),(21,3,6),(46,2,8),(69,42,89),(119,41,82),(96,115,54),(95,83,16),(92,62,112),(146,58,23),(130,71,127),(144,23,119),(132,18,128),(147,0,66),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,0,3),(109,4,14),(136,12,13),(78,14,6),(100,12,8),(87,0,3),(120,11,1),(24,2,7),(49,8,4),(68,39,93),(119,142,194),(96,105,55),(95,4,200),(93,115,48),(145,14,109),(131,14,106),(144,45,130),(132,100,22),(147,0,67),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,0,1),(110,12,7),(137,21,5),(73,2,23),(106,20,15),(84,0,4),(124,4,8),(22,3,7),(51,6,5),(69,133,53),(119,198,227),(96,208,163),(95,82,33),(92,57,120),(146,76,49),(130,8,115),(144,30,124),(132,12,124),(147,0,68),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,0,1),(112,13,10),(143,16,1),(77,12,5),(98,13,9),(91,9,11),(126,5,7),(28,3,6),(54,2,7),(69,45,123),(119,206,241),(96,186,154),(95,81,38),(92,14,80),(146,5,107),(130,72,131),(144,38,129),(132,137,60),(147,0,69),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,4,5),(115,9,7),(133,5,11),(70,13,11),(94,16,11),(85,10,12),(127,0,2),(15,7,12),(52,7,4),(69,96,47),(119,214,253),(96,172,145),(95,80,44),(92,96,47),(146,68,36),(130,54,126),(144,44,133),(132,71,172),(147,0,70),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,7,3),(117,0,17),(139,19,5),(79,15,10),(101,18,16),(83,0,5),(128,0,5),(31,0,10),(40,9,5),(69,2,75),(119,90,133),(96,34,5),(95,79,50),(92,3,87),(146,31,135),(130,10,117),(144,46,135),(132,134,55),(147,0,71),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,6,4),(114,16,18),(135,7,19),(74,5,3),(99,10,9),(81,0,7),(122,3,10),(32,2,9),(48,1,11),(69,100,69),(119,109,171),(96,252,245),(95,76,65),(92,44,8),(146,20,122),(130,55,130),(144,53,140),(132,180,113),(147,0,72),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,4,1),(112,14,4),(143,12,4),(77,7,10),(98,19,21),(91,9,12),(126,4,7),(28,4,2),(54,3,4),(69,73,57),(119,135,201),(96,216,229),(95,73,92),(92,75,59),(146,2,112),(130,25,122),(144,66,144),(132,57,161),(147,0,73),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,0,1),(110,12,7),(137,13,5),(73,12,16),(106,8,14),(84,7,9),(124,14,1),(23,0,7),(39,1,6),(68,4,21),(119,157,213),(96,14,74),(95,0,47),(93,35,51),(145,102,87),(131,30,118),(144,30,134),(132,7,124),(147,0,74),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_11 : checkRows orbitTable [1771177, 1776112, 1782517, 1895917, 1897072, 1910302, 1918597, 1922377, 1923532] [
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,0,1),(112,13,10),(143,8,1),(77,4,14),(98,2,6),(91,0,1),(126,2,3),(19,4,9),(53,2,5),(68,51,80),(119,170,224),(96,256,66),(95,257,60),(93,105,12),(145,33,16),(131,16,115),(144,38,137),(132,130,60),(147,0,75),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,3,5),(115,12,11),(133,3,14),(70,7,16),(94,5,13),(85,10,1),(127,11,2),(15,6,8),(52,6,11),(69,32,70),(119,87,156),(96,226,38),(95,69,140),(92,94,133),(146,61,48),(130,44,135),(144,26,131),(132,97,28),(147,0,76),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,0,1),(107,2,3),(140,1,18),(75,4,17),(97,18,3),(90,0,7),(123,2,9),(30,2,8),(44,0,9),(68,81,9),(119,205,3),(96,202,30),(95,254,90),(93,92,27),(145,82,68),(131,43,10),(144,52,143),(132,121,53),(147,0,77),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,5,1),(112,3,2),(143,0,9),(77,0,13),(98,0,8),(91,0,6),(126,10,3),(19,2,10),(53,1,9),(68,114,22),(119,35,165),(96,160,255),(95,242,88),(93,102,16),(145,18,45),(131,55,80),(144,66,164),(132,30,161),(147,0,88),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,4,1),(112,5,4),(143,3,14),(77,11,16),(98,4,10),(91,9,2),(126,1,7),(28,1,5),(54,1,5),(69,43,79),(119,212,72),(96,148,242),(95,59,153),(92,5,48),(146,119,17),(130,22,86),(144,51,157),(132,70,19),(147,0,89),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,2,4),(114,5,10),(135,17,10),(74,4,20),(99,22,12),(81,0,10),(122,0,10),(32,0,6),(48,0,10),(69,97,33),(119,115,243),(96,211,93),(95,57,177),(92,39,102),(146,130,32),(130,5,85),(144,71,170),(132,123,77),(147,0,90),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,6,2),(111,7,14),(134,6,19),(76,6,16),(104,2,13),(88,0,5),(121,3,8),(33,0,6),(42,0,5),(68,43,2),(119,107,237),(96,57,197),(95,238,130),(93,78,43),(145,107,15),(131,41,83),(144,24,150),(132,14,151),(147,0,91),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,7,3),(117,6,17),(139,22,16),(79,11,23),(101,13,2),(83,6,10),(128,10,14),(27,0,6),(47,2,8),(68,98,62),(119,118,248),(96,32,185),(95,235,134),(93,41,1),(145,38,78),(131,26,79),(144,29,151),(132,139,91),(147,0,92),(0,0,0)],
  [(0,0,0),(0,8,6),(1,6,7),(4,0,1),(63,6,3),(117,8,2),(139,2,1),(79,8,22),(101,17,3),(83,0,9),(128,11,5),(31,2,12),(40,1,14),(69,29,127),(119,29,175),(96,18,178),(95,55,202),(92,61,34),(146,6,47),(130,68,96),(144,16,145),(132,166,131),(147,0,93),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_12 : checkRows orbitTable [1924267, 1925422, 1929937, 1932982, 1933717, 1938652, 2099302, 2100037, 2103817] [
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,2,3),(108,0,14),(141,15,12),(72,14,29),(102,17,4),(82,6,13),(118,11,1),(16,0,12),(41,2,12),(68,121,88),(119,249,129),(96,151,64),(95,234,146),(93,72,47),(145,3,41),(131,57,85),(144,32,153),(132,10,149),(147,0,94),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,1,3),(108,4,16),(141,23,16),(72,12,28),(102,20,8),(82,0,10),(118,14,7),(25,1,9),(38,7,13),(69,51,24),(119,174,45),(96,138,51),(95,54,216),(92,107,71),(146,101,8),(130,24,92),(144,19,146),(132,48,3),(147,0,95),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,6,4),(114,4,18),(135,11,6),(74,2,23),(99,5,17),(81,8,13),(122,13,2),(14,6,13),(37,0,11),(68,73,50),(119,144,22),(96,249,171),(95,232,154),(93,67,53),(145,26,66),(131,70,90),(144,43,158),(132,6,147),(147,0,96),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,1,3),(109,16,13),(136,16,14),(78,5,21),(100,3,14),(87,11,5),(120,9,3),(20,4,9),(45,0,8),(69,31,18),(119,199,73),(96,104,28),(95,52,228),(92,13,127),(146,85,134),(130,70,98),(144,28,152),(132,101,63),(147,0,97),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,3,1),(110,3,1),(137,19,18),(73,11,25),(106,22,16),(84,7,14),(124,9,1),(23,6,2),(39,0,13),(68,1,109),(119,162,37),(96,231,159),(95,231,160),(93,31,13),(145,85,119),(131,59,88),(144,47,161),(132,129,85),(147,0,98),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,3,1),(112,7,6),(143,20,19),(77,2,21),(98,17,12),(91,9,4),(126,12,7),(28,0,7),(54,0,6),(69,108,103),(119,81,219),(96,203,141),(95,49,247),(92,2,134),(146,113,26),(130,7,91),(144,38,155),(132,96,60),(147,0,99),(0,0,0)],
  [(0,0,0),(0,2,6),(1,14,11),(3,0,1),(62,5,3),(109,6,5),(136,0,9),(78,2,15),(100,10,19),(87,11,9),(120,5,3),(20,3,8),(45,5,7),(69,30,106),(119,202,160),(96,68,122),(95,35,96),(92,4,85),(146,72,41),(130,21,119),(144,45,15),(132,38,22),(147,0,115),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,6,1),(110,10,9),(137,7,12),(73,9,17),(106,13,18),(84,7,2),(124,6,1),(23,4,12),(39,9,11),(68,0,77),(119,167,120),(96,188,251),(95,217,18),(93,23,97),(145,65,35),(131,9,109),(144,58,33),(132,64,49),(147,0,116),(0,0,0)],
  [(0,0,0),(0,11,6),(1,10,9),(5,0,1),(59,6,1),(112,11,12),(143,2,7),(77,3,15),(98,5,11),(91,0,10),(126,6,3),(19,7,13),(53,0,7),(68,47,16),(119,180,131),(96,173,238),(95,215,34),(93,98,61),(145,117,97),(131,67,121),(144,66,42),(132,175,161),(147,0,117),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_13 : checkRows orbitTable [2117047, 2120827, 2122717, 2123872, 2128387, 2132167, 2148442, 2164297, 2169232] [
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,5,4),(114,14,2),(135,16,1),(74,11,21),(99,0,13),(81,8,4),(122,6,2),(14,0,12),(37,4,8),(68,101,91),(119,86,57),(96,234,90),(95,212,62),(93,5,117),(145,6,108),(131,56,120),(144,12,176),(132,50,36),(147,0,118),(0,0,0)],
  [(0,0,0),(0,1,6),(1,20,3),(11,0,1),(67,2,1),(110,11,2),(137,3,14),(73,4,18),(106,21,6),(84,7,3),(124,5,1),(23,10,8),(39,5,12),(68,29,26),(119,97,67),(96,220,80),(95,210,67),(93,76,74),(145,59,40),(131,40,117),(144,18,178),(132,163,154),(147,0,119),(0,0,0)],
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,0,2),(113,10,2),(138,15,6),(71,2,18),(105,4,10),(89,0,9),(125,6,3),(26,2,3),(55,0,7),(68,52,56),(119,228,210),(96,88,195),(95,209,74),(93,120,121),(145,27,7),(131,68,8),(144,21,180),(132,46,33),(147,0,120),(0,0,0)],
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,6,2),(113,12,5),(138,0,8),(71,0,17),(105,8,12),(89,8,7),(125,8,7),(18,0,1),(43,2,9),(69,113,117),(119,139,111),(96,75,184),(95,31,151),(92,29,30),(146,128,105),(130,36,129),(144,4,172),(132,81,72),(147,0,121),(0,0,0)],
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,0,5),(115,8,3),(133,9,1),(70,1,18),(94,17,3),(85,0,11),(127,1,12),(29,1,3),(56,2,6),(68,7,20),(119,119,95),(96,181,61),(95,207,93),(93,114,6),(145,49,32),(131,13,114),(144,26,9),(132,42,28),(147,0,122),(0,0,0)],
  [(0,0,0),(0,7,6),(1,12,21),(8,0,1),(64,5,3),(108,13,9),(141,21,7),(72,4,22),(102,23,9),(82,6,4),(118,3,1),(16,6,7),(41,1,9),(68,57,78),(119,128,106),(96,165,48),(95,205,101),(93,66,88),(145,105,93),(131,69,20),(144,32,17),(132,155,149),(147,0,123),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,3,2),(111,2,5),(134,12,3),(76,9,18),(104,16,6),(88,9,7),(121,1,12),(17,4,7),(36,4,11),(69,62,130),(119,91,78),(96,83,250),(95,26,194),(92,43,97),(146,56,40),(130,51,17),(144,41,27),(132,127,118),(147,0,124),(0,0,0)],
  [(0,0,0),(0,0,6),(1,4,17),(10,0,1),(66,6,2),(113,12,5),(138,11,8),(71,8,1),(105,16,11),(89,0,10),(125,5,3),(26,1,7),(55,6,2),(68,115,79),(119,102,96),(96,134,97),(95,201,161),(93,119,77),(145,21,13),(131,60,39),(144,4,179),(132,76,72),(147,0,125),(0,0,0)],
  [(0,0,0),(0,10,6),(1,16,1),(2,0,1),(60,6,2),(111,4,14),(134,9,8),(76,4,21),(104,3,20),(88,9,8),(121,0,12),(17,1,10),(36,1,12),(69,95,65),(119,24,13),(96,107,78),(95,24,248),(92,105,74),(146,53,45),(130,9,134),(144,70,62),(132,47,45),(147,0,126),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_14 : checkRows orbitTable [2171122, 2178682, 2180572] [
  [(0,0,0),(0,9,6),(1,0,15),(12,0,1),(65,4,5),(115,15,7),(133,8,6),(70,9,3),(94,9,6),(85,10,9),(127,3,2),(15,5,13),(52,2,13),(69,0,98),(119,168,161),(96,223,191),(95,23,251),(92,17,119),(146,14,7),(130,40,27),(144,72,67),(132,107,103),(147,0,127),(0,0,0)],
  [(0,0,0),(0,4,6),(1,2,5),(6,0,1),(58,0,1),(107,5,3),(140,13,12),(75,6,2),(97,0,23),(90,12,11),(123,12,11),(21,0,8),(46,0,9),(69,99,87),(119,195,189),(96,183,174),(95,20,12),(92,50,46),(146,0,132),(130,11,4),(144,8,6),(132,157,156),(147,0,128),(0,0,0)],
  [(0,0,0),(0,3,6),(1,8,19),(7,0,1),(57,6,4),(114,1,18),(135,15,13),(74,15,13),(99,6,3),(81,0,15),(122,11,10),(32,1,10),(48,4,3),(69,4,132),(119,61,60),(96,53,45),(95,19,15),(92,93,86),(146,91,90),(130,42,38),(144,12,11),(132,37,36),(147,0,129),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (forall_append (checkRows_sound orbitTable_ok rowChunk_10) (forall_append (checkRows_sound orbitTable_ok rowChunk_11) (forall_append (checkRows_sound orbitTable_ok rowChunk_12) (forall_append (checkRows_sound orbitTable_ok rowChunk_13) (checkRows_sound orbitTable_ok rowChunk_14))))))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  A249609OrbitProof.all_rows
