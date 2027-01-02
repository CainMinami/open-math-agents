import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、620 < jを満たす84行の商のパリティを確かめる (270周期)。 -/
-- Credit: @huurou (column 23 certificate, PR #393585)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60452058dc9998f372991c0e9524382f45e044da/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.lean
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
private def pathEnd : Point → List Point → Point
  | s, [] => s
  | _, t :: ts => pathEnd t ts
private theorem Path.trans {d : ℕ} {s : Point} {xs ys : List Point}
    (hx : Path d s xs) (hy : Path d (pathEnd s xs) ys) : Path d s (xs ++ ys) := by
  induction hx with
  | nil _ => exact hy
  | cons he _ ih => exact Path.cons he (ih hy)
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
  | r :: rs, ws :: wss => checkRow orbs (5918945 + 6123600 * r - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (5918945 + 6123600 * r)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 5918945 + 6123600 * r - 90 + 90 = 5918945 + 6123600 * r by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
private def orb0 : Orbit := (23,5,[(10,14,0),(20,7,1),(30,15,1),(40,19,1),(50,21,1),(55,5,1),(60,22,1),(70,11,0),(80,17,0),(90,20,0),(100,10,1),(110,5,0)])
private def orb1 : Orbit := (7436429,244070,[(95,7129945,0),(360,7357176,0),(455,2926746,0),(720,6387207,1),(815,5190007,1),(1080,3477300,0),(1175,4543361,1),(1440,2184008,1),(1535,2603423,0),(1800,5740561,1),(1895,4220038,0),(2160,1537362,0),(2255,1633454,1),(2520,3800623,0),(2615,1310131,1),(2880,3153977,0),(2975,340162,0),(3240,1214039,1),(3335,4866684,1),(3600,2830654,0),(3695,3573392,0),(3960,244070,0)])
private def orb2 : Orbit := (231905038365,41213627083,[(44735,7994907644,0),(83160,41213627083,1)])
private def orb3 : Orbit := (231905038365,45796730608,[(82535,128988840704,1),(83160,45796730608,1)])
private def orb4 : Orbit := (231905038365,54046316953,[(67415,68491874174,0),(83160,54046316953,0)])
private def orb5 : Orbit := (231905038365,65045765413,[(74975,28160563154,0),(83160,65045765413,1)])
private def orb6 : Orbit := (231905038365,93461007268,[(59855,98740357439,1),(83160,93461007268,1)])
private def orb7 : Orbit := (231905038365,99877352203,[(29615,58409046419,0),(83160,99877352203,1)])
private def orb8 : Orbit := (231905038365,100793972908,[(37175,169320151724,1),(83160,100793972908,0)])
private def orb9 : Orbit := (231905038365,137458801108,[(6935,108823185194,1),(83160,137458801108,0)])
private def orb10 : Orbit := (231905038365,199789009048,[(22055,149154496214,0),(83160,199789009048,0)])
private def orb11 : Orbit := (231905038365,203455491868,[(52295,179402979479,1),(83160,203455491868,1)])
private def orb12 : Orbit := (231905038365,208955216098,[(14495,159237323969,1),(83160,208955216098,1)])
private def orb13 : Orbit := (4958150707125,4610514767,[(69196055,722716932706,1),(125329055,2139331420456,1),(196465500,4610514767,0)])
private def orb14 : Orbit := (4958150707125,34659912992,[(26195400,1687376815367,1),(141658655,3191620285006,0),(195920555,2247210626506,1),(196465500,34659912992,0)])
private def orb15 : Orbit := (4958150707125,245005700567,[(13097700,3550439505317,0),(16465055,1093015107106,1),(31433855,148605448606,0),(196465500,245005700567,0)])
private def orb16 : Orbit := (4958150707125,305104497017,[(7960055,4716860547706,0),(36026555,467017084456,1),(64093055,1175324328331,0),(196465500,305104497017,1)])
private def orb17 : Orbit := (4958150707125,395252691692,[(815855,1067818406731,1),(196465500,395252691692,1)])
private def orb18 : Orbit := (4958150707125,455351488142,[(26195400,2108068390517,1),(33475055,4465826755081,0),(87736955,3521417096581,1),(143869955,4938031584331,1),(196465500,455351488142,0)])
private def orb19 : Orbit := (4958150707125,575549081042,[(13097700,3880982885792,1),(26195400,2228265983417,0),(68855855,431928346156,0),(168024155,1612440419281,1),(182992955,668030760781,1),(196465500,575549081042,0)])
private def orb20 : Orbit := (4958150707125,725796072167,[(13097700,4031229876917,1),(109339655,1823346133531,1),(124308455,878936475031,0),(196465500,725796072167,1)])
private def orb21 : Orbit := (4958150707125,755845470392,[(13097700,4061279275142,1),(97602755,4538617222831,0),(112571555,3594207564331,1),(140638055,4302514808206,0),(168704555,52671344956,0),(196465500,755845470392,1)])
private def orb22 : Orbit := (4958150707125,785894868617,[(14764055,3332535164881,1),(26195400,2438611770992,0),(42830555,4040842408756,0),(70897055,4749149652631,0),(156967655,4276944823381,1),(196465500,785894868617,0)])
private def orb23 : Orbit := (4958150707125,845993665067,[(26195400,2498710567442,1),(75489755,1187269430731,0),(161560355,715064601481,1),(196465500,845993665067,0)])
private def orb24 : Orbit := (4958150707125,876043063292,[(13097700,4181476868042,1),(106788155,1510720406656,0),(149823455,1274617992031,0),(196465500,876043063292,0)])
private def orb25 : Orbit := (4958150707125,906092461517,[(13097700,4211526266267,1),(26195400,2558809363892,0),(38918255,6943999831,0),(52015955,1659660902206,1),(110020055,479148829081,1),(138086555,1187456072956,1),(192348455,243046414456,0),(196465500,906092461517,0)])
private def orb26 : Orbit := (4958150707125,1056339452642,[(13097700,4361773257392,0),(26195400,2709056355017,1),(64433255,2342771445706,0),(107468555,2106669031081,1),(189796955,1870566616456,0),(196465500,1056339452642,1)])
private def orb27 : Orbit := (4958150707125,1086388850867,[(13097700,4391822655617,1),(80762855,808199071756,1),(95731655,4821940120381,0),(196465500,1086388850867,1)])
private def orb28 : Orbit := (4958150707125,1116438249092,[(55928255,3379755647806,0),(196465500,1116438249092,0)])
private def orb29 : Orbit := (4958150707125,1206586443767,[(26195400,2859303346142,1),(76850555,1085736060331,1),(187245455,1557940889581,1),(196465500,1206586443767,0)])
private def orb30 : Orbit := (4958150707125,1356833434892,[(13097700,4662267239642,1),(74299055,3144399802081,0),(171596255,1963887728956,0),(196465500,1356833434892,0)])
private def orb31 : Orbit := (4958150707125,1477031027792,[(26195400,3129747930167,1),(109679855,1697362631656,1),(167683955,516850558531,1),(196465500,1477031027792,0)])
private def orb32 : Orbit := (4958150707125,1507080426017,[(43681055,1045607981956,1),(196465500,1507080426017,0)])
private def orb33 : Orbit := (4958150707125,1537129824242,[(3877655,896854128631,1),(13097700,4842563628992,1),(26195400,3189846726617,0),(58139555,4910595177256,0),(129241355,424649299381,1),(196465500,1537129824242,0)])
private def orb34 : Orbit := (4958150707125,1567179222467,[(13097700,4872613027217,1),(145570955,1045794624181,1),(160539755,101384965681,1),(173637455,1754101868056,0),(196465500,1567179222467,0)])
private def orb35 : Orbit := (4958150707125,1627278018917,[(137065955,4669640064781,1),(196465500,1627278018917,1)])
private def orb36 : Orbit := (4958150707125,1777525010042,[(162580955,4418606272156,1),(196465500,1777525010042,0)])
private def orb37 : Orbit := (4958150707125,1837623806492,[(111040655,4398262269631,0),(196465500,1837623806492,0)])
private def orb38 : Orbit := (4958150707125,1987870797617,[(80422655,1006039830256,0),(196465500,1987870797617,0)])
private def orb39 : Orbit := (4958150707125,2017920195842,[(10681655,2530533524056,1),(26195400,3670637098217,1),(38748155,3238840767931,1),(124818755,2766635938681,0),(196465500,2017920195842,0)])
private def orb40 : Orbit := (4958150707125,2168167186967,[(26195400,3820884089342,1),(94200755,667844118556,0),(148462655,4681585167181,0),(196465500,2168167186967,0)])
private def orb41 : Orbit := (4958150707125,2318414178092,[(7449755,817157898556,0),(26195400,3971131080467,1),(117844655,1289362727806,0),(196465500,2318414178092,0)])
private def orb42 : Orbit := (4958150707125,2348463576317,[(79912355,3286061250856,0),(196465500,2348463576317,0)])
private def orb43 : Orbit := (4958150707125,2588858762117,[(154416155,3820604583256,0),(196465500,2588858762117,0)])
private def orb44 : Orbit := (4958150707125,2618908160342,[(142679255,4811301513556,1),(196465500,2618908160342,1)])
private def orb45 : Orbit := (4958150707125,2919402142592,[(26195400,4572119044967,0),(51505655,562391261431,0),(81443255,3631722651556,1),(109509755,4340029895431,0),(196465500,2919402142592,0)])
private def orb46 : Orbit := (4958150707125,2979500939042,[(86035955,1147701279031,1),(196465500,2979500939042,0)])
private def orb47 : Orbit := (4958150707125,3039599735492,[(26195400,4692316637867,1),(118695155,2389991928631,1),(144890555,737275026256,0),(196465500,3039599735492,1)])
private def orb48 : Orbit := (4958150707125,3370143115967,[(17655755,1492802753056,1),(73788755,2909417240806,1),(196465500,3370143115967,1)])
private def orb49 : Orbit := (4958150707125,3460291310642,[(178910555,800173456081,1),(196465500,3460291310642,0)])
private def orb50 : Orbit := (4958150707125,3520390107092,[(43170755,1888484270056,0),(196465500,3520390107092,0)])
private def orb51 : Orbit := (4958150707125,3730735894667,[(129411455,4019191910656,1),(196465500,3730735894667,1)])
private def orb52 : Orbit := (4958150707125,3790834691117,[(134004155,1319598768256,1),(196465500,3790834691117,0)])
private def orb53 : Orbit := (4958150707125,4481970850292,[(32454455,762285084406,0),(196465500,4481970850292,0)])
private def orb54 : Orbit := (4958150707125,4722366036092,[(135024755,4160853359431,1),(196465500,4722366036092,1)])
private def orb55 : Orbit := (4958150707125,4752415434317,[(123287855,3426976130731,1),(196465500,4752415434317,0)])
private def orb56 : Orbit := (4958150707125,4902662425442,[(92669855,3915045549106,0),(196465500,4902662425442,0)])
private def orb57 : Orbit := (14874452121375,88144839967,[(11226600,1504759327717,0),(96241955,9662113750556,1),(174828155,14620264457681,1),(353637900,88144839967,1)])
private def orb58 : Orbit := (14874452121375,93184180042,[(5613300,801491423917,1),(67359600,8592871106542,1),(169725155,2630554565906,1),(209018255,12546855980156,0),(287604455,2630554565906,0),(353637900,93184180042,1)])
private def orb59 : Orbit := (14874452121375,205729441717,[(44906400,5872187392717,0),(56133000,7288801880467,1),(121246655,9211372777181,0),(160539755,4253222070056,1),(199832855,14169523484306,0),(353637900,205729441717,1)])
private def orb60 : Orbit := (14874452121375,452657105392,[(11226600,1869271593142,0),(224837555,1819220813831,1),(303423755,6777371520956,1),(353637900,452657105392,0)])
private def orb61 : Orbit := (14874452121375,518168526367,[(44906400,6184626477367,0),(79912355,4613814848756,1),(119205455,14530116263006,0),(353637900,518168526367,1)])
private def orb62 : Orbit := (14874452121375,718622276017,[(16635155,10834040281331,1),(50519700,7093387470892,0),(55928255,5875889574206,1),(56133000,7801694714767,1),(67359600,9218309202517,1),(134514455,10834040281331,0),(353637900,718622276017,1)])
private def orb63 : Orbit := (14874452121375,978988179892,[(159008855,9481817361206,0),(353637900,978988179892,0)])
private def orb64 : Orbit := (14874452121375,1297026531292,[(50519700,7671791726167,0),(81443255,5335000406156,1),(95426100,13338249677167,1),(120736355,376849699031,0),(353637900,1297026531292,1)])
private def orb65 : Orbit := (14874452121375,1585948695592,[(207997655,8760631803806,0),(353637900,1585948695592,0)])
private def orb66 : Orbit := (14874452121375,2188989724567,[(11226600,3605604212317,1),(42660455,5244852211481,0),(121246655,10203002918606,0),(353637900,2188989724567,1)])
private def orb67 : Orbit := (14874452121375,2253941218867,[(7449755,557146088381,1),(16839900,4378862950492,0),(125329055,557146088381,1),(353637900,2253941218867,0)])
private def orb68 : Orbit := (14874452121375,2351928386992,[(61031255,10924188476006,1),(353637900,2351928386992,0)])
private def orb69 : Orbit := (14874452121375,2685644685292,[(11226600,4102259173042,0),(172786955,12997596953531,1),(251373155,3081295539281,1),(353637900,2685644685292,0)])
private def orb70 : Orbit := (14874452121375,3126866905192,[(201874055,8850779998481,1),(353637900,3126866905192,1)])
private def orb71 : Orbit := (14874452121375,3204696713017,[(39293100,8162847420142,0),(236574455,12637004174831,1),(315160655,2720702760581,0),(353637900,3204696713017,1)])
private def orb72 : Orbit := (14874452121375,3771342508117,[(5613300,4479649751992,0),(61746300,11562722190742,1),(129921755,13628634316256,1),(169214855,8670483609131,1),(208507955,3712332902006,1),(353637900,3771342508117,1)])
private def orb73 : Orbit := (14874452121375,3988594058017,[(36536855,11284781254706,0),(353637900,3988594058017,1)])
private def orb74 : Orbit := (14874452121375,4172250007417,[(42660455,6236482352906,0),(67359600,12671936933917,0),(78586200,14088551421667,0),(121246655,11194633060031,1),(278419055,6236482352906,0),(353637900,4172250007417,1)])
private def orb75 : Orbit := (14874452121375,4196326854442,[(79402055,10653743891981,1),(353637900,4196326854442,1)])
private def orb76 : Orbit := (14874452121375,4484689092067,[(237084755,1638924424481,1),(353637900,4484689092067,1)])
private def orb77 : Orbit := (14874452121375,4560839119867,[(5613300,5269146363742,1),(16839900,6685760851492,0),(67359600,13060526046367,0),(207997655,2810850955256,0),(247290755,12727152369506,0),(325876955,2810850955256,0),(353637900,4560839119867,0)])
private def orb78 : Orbit := (14874452121375,4597234353742,[(5613300,5305541597617,1),(44906400,10263692304742,0),(50519700,10971999548617,1),(61746300,12388614036367,1),(188606255,8219742635756,0),(227899355,3261591928631,0),(267192455,13177893342881,1),(306485555,8219742635756,1),(353637900,4597234353742,1)])
private def orb79 : Orbit := (14874452121375,5467920333367,[(50519700,11842685528242,0),(67359600,13967607259867,1),(114612755,1458628035131,1),(350371355,1458628035131,1),(353637900,5467920333367,0)])
private def orb80 : Orbit := (14874452121375,5751803157592,[(10511555,1999517203181,1),(44906400,11418261108592,0),(324856355,6957667910306,1),(353637900,5751803157592,0)])
private def orb81 : Orbit := (14874452121375,6035126055142,[(94711055,16256920331,1),(353637900,6035126055142,0)])
private def orb82 : Orbit := (14874452121375,6101757329467,[(201874055,2900999149931,1),(353637900,6101757329467,1)])
private def orb83 : Orbit := (14874452121375,6368842353442,[(5613300,7077149597317,0),(206466755,2089665397856,0),(245759855,12005966812106,1),(353637900,6368842353442,0)])
private def orb84 : Orbit := (14874452121375,6406917367342,[(15104255,10112854723931,0),(61746300,14198297049967,0),(93690455,196553309681,1),(353637900,6406917367342,0)])
private def orb85 : Orbit := (14874452121375,7502133943642,[(189626855,9031076387831,1),(353637900,7502133943642,0)])
private def orb86 : Orbit := (14874452121375,7876164962542,[(181972355,14349819873656,0),(353637900,7876164962542,0)])
private def orb87 : Orbit := (14874452121375,8068779738742,[(4387955,5064555822131,1),(353637900,8068779738742,0)])
private def orb88 : Orbit := (14874452121375,8815161996517,[(5613300,9523469240392,0),(11226600,10231776484267,0),(200343155,8129594441081,1),(239636255,3171443733956,0),(278929355,13087745148206,0),(353637900,8815161996517,0)])
private def orb89 : Orbit := (14874452121375,9576102347842,[(333531455,2450258176556,1),(353637900,9576102347842,0)])
private def orb90 : Orbit := (14874452121375,9784954997617,[(5613300,10493262241492,1),(16839900,11909876729242,1),(235553855,6867519715631,1),(274846955,1909369008506,0),(353433155,6867519715631,0),(353637900,9784954997617,1)])
private def orb91 : Orbit := (14874452121375,10576131389392,[(11226600,11992745877142,1),(102365555,3622184707331,1),(180951755,8580335414456,0),(353637900,10576131389392,1)])
private def orb92 : Orbit := (14874452121375,10798422279367,[(5613300,11506729523242,0),(82463855,9121224582506,0),(121756955,4163073875381,1),(353637900,10798422279367,0)])
private def orb93 : Orbit := (14874452121375,11468654509342,[(307506155,11014336670681,0),(353637900,11468654509342,0)])
private def orb94 : Orbit := (14874452121375,11790052420792,[(200343155,2179813592531,0),(353637900,11790052420792,0)])
private def orb95 : Orbit := (14874452121375,11846045088292,[(16839900,13970966819917,1),(230961155,1729072619156,0),(348840455,1729072619156,1),(353637900,11846045088292,1)])
private def orb96 : Orbit := (14874452121375,12453565530667,[(5613300,13161872774542,1),(209528555,3532036512656,1),(248821655,13448337926906,1),(353637900,12453565530667,0)])
private def orb97 : Orbit := (14874452121375,12771603882067,[(171256055,9301520971856,1),(353637900,12771603882067,1)])
private def orb98 : Orbit := (14874452121375,13609814114542,[(134514455,9842410139906,0),(353637900,13609814114542,1)])
private def orb99 : Orbit := (14874452121375,14153502915967,[(7449755,6506926936931,1),(353637900,14153502915967,0)])
private def orb100 : Orbit := (14874452121375,14760463431667,[(56438555,5785741379531,1),(353637900,14760463431667,0)])
private def orb101 : Orbit := (24350029028325,3938688907,[(249480,17396816566282,1),(498960,10439665415332,1),(748440,3482514264382,1),(997920,20875392141757,0),(1247400,13918240990807,1),(1496255,9222312603626,1),(1496880,6961089839857,0),(1746360,3938688907,0)])
private def orb102 : Orbit := (24350029028325,842646633982,[(249480,18235524511357,1),(498960,11278373360407,1),(748440,4321222209457,1),(1247400,14756948935882,1),(1496880,7799797784932,0),(1564295,12205912998401,1),(1746360,842646633982,1)])
private def orb103 : Orbit := (24350029028325,980139739732,[(249480,18373017617107,0),(430295,16825681351601,1),(498960,11415866466157,1),(748440,4458715315207,1),(1247400,14894442041632,1),(1496880,7937290890682,0),(1746360,980139739732,0)])
private def orb104 : Orbit := (24350029028325,1090134224332,[(249480,18483012101707,1),(498960,11525860950757,0),(1247400,15004436526232,0),(1269455,24332804925551,0),(1746360,1090134224332,0)])
private def orb105 : Orbit := (24350029028325,1983839411707,[(498960,12419566138132,0),(883895,6719938078976,1),(1247400,15898141713607,0),(1496880,8940990562657,1),(1746360,1983839411707,0)])
private def orb106 : Orbit := (24350029028325,2410068039532,[(498960,12845794765957,0),(748440,5888643615007,0),(861215,23370353185301,1),(997920,23281521492382,0),(1496880,9367219190482,0),(1746360,2410068039532,0)])
private def orb107 : Orbit := (24350029028325,2698803561607,[(226175,23755333881401,0),(249480,20091681438982,1),(748440,6177379137082,1),(997920,23570257014457,0),(1746360,2698803561607,0)])
private def orb108 : Orbit := (24350029028325,6562359833182,[(249480,23955237710557,1),(498960,16998086559607,1),(748440,10040935408657,0),(1247400,20476662135082,0),(1496880,13519510984132,0),(1541615,12975874390601,0),(1746360,6562359833182,0)])
private def orb109 : Orbit := (24350029028325,7813547095507,[(498960,18249273821932,0),(748440,11292122670982,1),(1247400,21727849397407,1),(1496880,14770698246457,1),(1700375,12879629216576,0),(1746360,7813547095507,0)])
private def orb110 : Orbit := (24350029028325,9875943681757,[(407615,8067370515326,0),(498960,20311670408182,1),(748440,13354519257232,0),(1247400,23790245983657,0),(1746360,9875943681757,0)])
private def orb111 : Orbit := (24350029028325,10247175067282,[(748440,13725750642757,0),(838535,7201163949101,1),(1247400,24161477369182,1),(1496880,17204326218232,0),(1746360,10247175067282,0)])
set_option maxRecDepth 4096 in private def orb112 : Orbit := (24790753535625,208957575976,[(2721600,18464433603226,1),(4217855,22242275906768,0),(4592700,8784234603601,0),(5103000,9377756879101,0),(6939455,9714849764768,0),(6974100,24488311415101,0),(7789955,4722170246018,1),(8505000,10100995500976,0),(10341455,8067732129143,1),(10511555,18063356489018,0),(10886400,15026483818726,0),(11191955,1997193761018,1),(11396700,21009300341101,1),(13097700,6819825185476,0),(15614555,21520903707143,0),(15649200,3320283466726,1),(16975355,15257190636143,1),(17655755,1346745606893,0),(19391400,8750639003101,0),(19731600,1601308574476,0),(19901700,8266302429226,0),(21602700,16711863110476,1),(23779355,3340084569893,1),(23949455,17647144327268,0),(23984100,21637351428226,0),(25515000,4016458965976,0),(27896400,17564818078726,1),(29052455,9248244202268,0),(29222555,19243868562143,0),(31093655,2008392294518,0),(32454455,15146138512268,1),(32624555,12207456679643,0),(33134855,16325717374268,1),(33509700,13314974615476,0),(35176055,13397300864018,0),(37251900,18745330151851,1),(39088355,16946302772393,0),(39123000,9065131152226,1),(42660455,18827656400393,1),(42865200,14495486688601,0),(43340855,24318670659893,1),(43375500,24789738608476,1),(45211955,7083194392268,1),(46572755,22376658308768,0),(47423255,1216096049393,0),(51335555,13387968752768,0),(52015955,7022535669143,1),(55247855,15859111811768,0),(55622700,20710672781101,1),(55792800,5818489648351,0),(56133000,7292030014726,1),(57969455,17343850711643,0),(58819955,18818324289143,0),(60045300,17231661707101,1),(61881755,23048570318768,1),(63617400,18152741087476,0),(64093055,16103613126518,1),(66644555,21604892708393,0),(67529700,3301619244226,1),(67869900,15553748104351,0),(68040000,4973000369101,0),(73143000,23842529316601,1),(74163600,238820331976,1),(76545000,13787179444726,0),(76850555,9118527855893,1),(77360855,22937518194893,1),(79266600,21264066978226,1),(79776900,20779730404351,1),(82158300,9537335981476,0),(84845255,3577120195643,0),(85525655,4756699057643,1),(86035955,6719242053518,0),(86206055,22104160660268,1),(87261300,6849687941476,0),(88077155,4868684392643,1),(89132400,21960242477476,1),(89302500,20002365537226,1),(90153000,5901545438476,0),(91173600,10322166537601,1),(91513800,10717848054601,1),(92159555,5479004468393,1),(93690455,2743762661018,1),(93895200,11331900974851,1),(95561555,10299039929018,1),(99508500,7082057511601,0),(100018800,10909156335226,0),(100154255,23650491494393,1),(102365555,23172687398393,0),(104271300,16933034147101,0),(104406755,20244270888143,1),(105087155,944531612018,0),(105291900,20275796396851,0),(106312500,17151405550351,1),(109034100,915398397601,1),(109679855,21840995123018,1),(110054700,22581761086726,0),(110565000,3773824073476,1),(111550955,4605518855393,0),(112266000,14375102453476,0),(113081855,14804583240518,1),(114307200,9204179609851,1),(115157700,3726230306101,1),(119410200,23762273159851,0),(120226055,19645149345893,0),(120771000,24267140378476,1),(121076555,24353199471518,0),(122437355,2999462509268,1),(122947655,7117723203893,1),(123798155,2125043685143,0),(128425500,17002091770351,1),(132167700,22432447306726,1),(133834055,10900961104643,0),(135024755,22665953757518,0),(135875255,3661109196893,0),(137916455,17978434276643,0),(139652100,8502404843851,0),(139957655,15050017766393,0),(141828755,22605295034393,1),(142033500,22050763956601,0),(143564400,11974883439976,1),(144414900,22664816876851,0),(144925200,1701162164851,0),(145741055,1363543407143,1),(147306600,17405238976351,0),(149143055,13728590813393,1),(149823455,6285298880393,0),(149993555,8735911294643,1),(154586255,4841621270018,1),(155776955,14450896224143,0),(155947055,17979367487768,1),(157137755,21121489345643,1),(158498555,1923470082143,0),(158703300,18804122452726,1),(159213600,24786938975101,1),(163296000,17678669835976,0),(163941755,17827254074393,1),(165677400,15059146208101,1),(165982955,7353825618518,0),(167854055,14909102886518,1),(168569100,1176697512601,1),(169079400,2848078637476,1),(170950500,17958633173476,1),(172821600,8278434173851,1),(173842200,6231902176726,1),(174658055,19159879560893,0),(175203000,22904652135976,1),(176018855,12896166489893,0),(176223600,6845955096976,0),(176699255,23776474996268,0),(179455500,1982058713476,0),(182177100,9458946246976,0),(182347200,6423210457351,1),(182822855,979060423643,1),(183708000,17706666169726,1),(184013555,7354758829643,1),(184864055,22841397449018,0),(185579100,8026467170101,1),(186939900,12842769786226,0),(188776355,1599645821768,1),(188811000,3162570786601,1),(189967055,14442497324018,1),(192008255,7202645416268,1),(192213000,8197244805976,1),(192688655,15927236223893,0),(192858755,6521401295018,0),(194084100,23307799341976,0),(195410255,166233533768,0),(196465500,208957575976,0)])
private def orb113 : Orbit := (193367877577875,853374518684,[(16839900,166597269585434,0),(56438555,1439588441362,1),(84199500,56101339540934,0),(101039400,28477357029809,1),(224837555,56687553463612,0),(258517355,29063570952487,1),(325876955,167183483508112,1),(353637900,853374518684,0)])
private def orb114 : Orbit := (193367877577875,2316462920459,[(50519700,112812392964959,0),(243208355,184893404311687,0),(260048255,74397474267187,1),(353637900,2316462920459,1)])
private def orb115 : Orbit := (193367877577875,3168111393134,[(16839900,168912006459884,1),(33475055,60792935844712,0),(33679800,141288023948759,1),(67154855,33168953333587,1),(100834655,5544970822462,0),(101039400,30792093904259,0),(353433155,88416918355837,0),(353637900,3168111393134,0)])
private def orb116 : Orbit := (193367877577875,3954248444834,[(101039400,31578230955959,1),(240146555,159562321534687,0),(273826355,131938339023562,0),(353637900,3954248444834,1)])
private def orb117 : Orbit := (193367877577875,7994119404959,[(67359600,90866066938334,0),(101039400,35618101916084,0),(169725155,5719667945062,0),(270764555,116215597989562,0),(321284255,171463563011812,1),(353637900,7994119404959,1)])
private def orb118 : Orbit := (193367877577875,8823930737309,[(16839900,174567825804059,1),(33679800,146943843292934,1),(67359600,91695878270684,1),(194219555,190112480849362,1),(211059455,79616550804862,1),(227899355,162488498338237,1),(278419055,24368585782612,0),(328938755,79616550804862,0),(353637900,8823930737309,1)])
private def orb119 : Orbit := (193367877577875,9566393508359,[(50519700,120062323552859,0),(61031255,21900988925887,0),(279949955,132396918970387,0),(353637900,9566393508359,0)])
private def orb120 : Orbit := (193367877577875,10592739103634,[(50519700,121088669148134,1),(67359600,93464686637009,0),(234022955,68545120660087,0),(250862855,151417068193462,0),(335062355,179041050704587,0),(353637900,10592739103634,1)])
private def orb121 : Orbit := (193367877577875,12951150258734,[(101039400,40575132769859,0),(163601555,18952974982012,1),(197281355,184696870048762,1),(353637900,12951150258734,1)])
private def orb122 : Orbit := (193367877577875,14217704397584,[(134514455,176813662391437,0),(353637900,14217704397584,0)])
private def orb123 : Orbit := (193367877577875,16117535605859,[(31944155,140367475189012,1),(84199500,71365500628109,0),(99303755,85119510166762,0),(353637900,16117535605859,1)])
private def orb124 : Orbit := (193367877577875,19043712409409,[(237084755,149364377002912,0),(353637900,19043712409409,1)])
private def orb125 : Orbit := (193367877577875,25267297402034,[(201874055,127090493871412,0),(353637900,25267297402034,0)])
private def orb126 : Orbit := (193367877577875,42627823960409,[(50519700,153123754004909,1),(240146555,82215170503537,1),(256986455,165087118036912,0),(353637900,42627823960409,1)])
private def orb127 : Orbit := (193367877577875,46514834938259,[(159008855,179368607809462,1),(353637900,46514834938259,1)])
private def orb128 : Orbit := (193367877577875,47366483410934,[(16635155,20174320237,1),(33679800,185486395966559,1),(101039400,74990465922059,0),(269233655,82892121853612,0),(336593255,27644156831362,0),(353637900,47366483410934,0)])
private def orb129 : Orbit := (193367877577875,51624725774309,[(50519700,162120655818809,0),(84199500,106872690796559,0),(163601555,134973701528737,1),(180441455,24477771484237,1),(230961155,79725736506487,1),(353637900,51624725774309,1)])
private def orb130 : Orbit := (193367877577875,53022302755109,[(33679800,191142215310734,0),(101039400,80646285266234,0),(143699855,156963701836012,0),(177379655,129339719324887,0),(194219555,18843789280387,1),(353637900,53022302755109,1)])
private def orb131 : Orbit := (193367877577875,53677416964859,[(307506155,32492001983512,0),(353637900,53677416964859,1)])
private def orb132 : Orbit := (193367877577875,57149522276534,[(79402055,13428178479787,1),(353637900,57149522276534,1)])
private def orb133 : Orbit := (193367877577875,63940872917609,[(201874055,49743342840262,0),(353637900,63940872917609,0)])
private def orb134 : Orbit := (193367877577875,79663613951609,[(7449755,30199102249387,1),(353637900,79663613951609,1)])
private def orb135 : Orbit := (193367877577875,82415093632559,[(67359600,165287041165934,0),(82463855,35396341646737,1),(183503255,145892271691237,0),(353637900,82415093632559,1)])
private def orb136 : Orbit := (193367877577875,92241806778809,[(84199500,147489771801059,1),(97772855,192077823478612,0),(101039400,119865789289934,0),(131452655,164453840967487,1),(299851655,26333928411862,0),(353637900,92241806778809,1)])
private def orb137 : Orbit := (193367877577875,96390863440559,[(67359600,179262810973934,0),(102365555,105166004985112,0),(119205455,188037952518487,0),(353637900,96390863440559,1)])
private def orb138 : Orbit := (193367877577875,99054994560209,[(53376755,142092609274687,1),(67359600,181926942093584,0),(70216655,31596679230187,1),(101039400,126678977071334,1),(221775755,3972696719062,0),(353637900,99054994560209,0)])
private def orb139 : Orbit := (193367877577875,101347894294334,[(62562155,146023294533187,0),(84199500,156595859316584,0),(230961155,7903381977562,1),(353637900,101347894294334,1)])
private def orb140 : Orbit := (193367877577875,113795064279584,[(42660455,173538091342687,0),(76340255,145914108831562,0),(101039400,141419046790709,0),(278419055,173538091342687,0),(353637900,113795064279584,1)])
private def orb141 : Orbit := (193367877577875,114537527050634,[(94711055,143446511974837,0),(353637900,114537527050634,0)])
private def orb142 : Orbit := (193367877577875,118337189467184,[(7449755,146219828796112,1),(84199500,173585154489434,1),(192688655,90971863773862,1),(353637900,118337189467184,1)])
private def orb143 : Orbit := (193367877577875,119974974991559,[(4387955,120888746019112,0),(353637900,119974974991559,1)])
private def orb144 : Orbit := (193367877577875,122398897567634,[(101039400,150022880078759,1),(292197155,62212349965837,0),(325876955,34588367454712,1),(353637900,122398897567634,0)])
private def orb145 : Orbit := (193367877577875,124844657284034,[(101039400,152468639795159,1),(110020055,123814922822662,0),(143699855,96190940311537,1),(353637900,124844657284034,1)])
private def orb146 : Orbit := (193367877577875,127923694069859,[(207997655,134034704494762,0),(353637900,127923694069859,0)])
private def orb147 : Orbit := (193367877577875,131024567996009,[(189626855,71165577499087,0),(353637900,131024567996009,1)])
private def orb148 : Orbit := (193367877577875,136440178796609,[(333531455,20809131909637,0),(353637900,136440178796609,1)])
private def orb149 : Orbit := (193367877577875,159762244663709,[(200343155,74069917162312,0),(353637900,159762244663709,1)])
private def orb150 : Orbit := (193367877577875,161072473083209,[(56438555,178233076512562,1),(353637900,161072473083209,0)])
private def orb151 : Orbit := (193367877577875,162688421467259,[(101039400,190312403978384,0),(169725155,83066818976212,1),(203404955,55442836465087,0),(353637900,162688421467259,1)])
private def orb152 : Orbit := (193367877577875,169588957809959,[(181972355,65007503927437,1),(353637900,169588957809959,1)])
private def orb153 : Orbit := (193367877577875,170877349089134,[(36536855,191815777794712,0),(353637900,170877349089134,0)])
private def orb154 : Orbit := (193367877577875,173170248823259,[(197281355,168122480542087,1),(315160655,168122480542087,0),(353637900,173170248823259,1)])
private def orb155 : Orbit := (193367877577875,186359881579559,[(61031255,110297732961487,1),(353637900,186359881579559,0)])
private def orb156 : Orbit := (193367877577875,192976535098034,[(171256055,92369440754662,1),(353637900,192976535098034,0)])
private def q157_0 : { xs : List Point // Path 223116781820625 (0,17227064806139,0) xs } := ⟨[(16635155,83677044194677,1),(353433155,221796956750302,1),(555511955,170798835191302,0),(622871555,153799461338302,0),(774430655,115550870169052,1),(841790255,98551496316052,1),(909149855,81552122463052,1)], checkPathQM_sound (by decide +kernel)⟩
private def q157_1 : { xs : List Point // Path 223116781820625 (909149855,81552122463052,1) xs } := ⟨[(1027029155,51803218220302,0),(1043869055,47553374757052,1),(1296467555,206922504628927,0),(1768189500,17227064806139,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb157 : Orbit := (223116781820625,17227064806139,q157_0.1 ++ (q157_1.1))
private lemma orb157_ok : OrbitValid orb157 := ⟨by decide, by decide, Path.trans (q157_0.2) (q157_1.2), by decide +kernel⟩
private def q158_0 : { xs : List Point // Path 223116781820625 (0,47211138252389,0) xs } := ⟨[(880062755,183254404076677,0),(896902655,179004560613427,1),(947422355,166255030223677,1),(1014781955,149255656370677,0)], checkPathQM_sound (by decide +kernel)⟩
private def q158_1 : { xs : List Point // Path 223116781820625 (1014781955,149255656370677,0) xs } := ⟨[(1301060255,77008317495427,0),(1418939555,47259413252677,0),(1621018355,219378073514302,0),(1768189500,47211138252389,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb158 : Orbit := (223116781820625,47211138252389,q158_0.1 ++ (q158_1.1))
private lemma orb158_ok : OrbitValid orb158 := ⟨by decide, by decide, Path.trans (q158_0.2) (q158_1.2), by decide +kernel⟩
private def q159_0 : { xs : List Point // Path 223116781820625 (0,48974907278639,0) xs } := ⟨[(333531455,180079619829427,0),(400891055,163080245976427,1),(535610255,129081498270427,1),(653489555,99332594027677,0)], checkPathQM_sound (by decide +kernel)⟩
private def q159_1 : { xs : List Point // Path 223116781820625 (653489555,99332594027677,0) xs } := ⟨[(1411285055,131206420002052,1)], checkPathQM_sound (by decide +kernel)⟩
private def q159_2 : { xs : List Point // Path 223116781820625 (1411285055,131206420002052,1) xs } := ⟨[(1768189500,48974907278639,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb159 : Orbit := (223116781820625,48974907278639,q159_0.1 ++ (q159_1.1 ++ (q159_2.1)))
private lemma orb159_ok : OrbitValid orb159 := ⟨by decide, by decide, Path.trans (q159_0.2) (Path.trans (q159_1.2) (q159_2.2)), by decide +kernel⟩
private def q160_0 : { xs : List Point // Path 223116781820625 (0,51620560818014,0) xs } := ⟨[(279949955,214767077345677,0),(364149455,193517860029427,1),(768307055,91521616911427,0)], checkPathQM_sound (by decide +kernel)⟩
private def q160_1 : { xs : List Point // Path 223116781820625 (768307055,91521616911427,0) xs } := ⟨[(1509262655,127645286349052,1),(1768189500,51620560818014,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb160 : Orbit := (223116781820625,51620560818014,q160_0.1 ++ (q160_1.1))
private lemma orb160_ok : OrbitValid orb160 := ⟨by decide, by decide, Path.trans (q160_0.2) (q160_1.2), by decide +kernel⟩
private def q161_0 : { xs : List Point // Path 223116781820625 (0,82486518777389,0) xs } := ⟨[(474374255,208913043958552,1),(743812655,140915548546552,0),(878531855,106916800840552,0)], checkPathQM_sound (by decide +kernel)⟩
private def q161_1 : { xs : List Point // Path 223116781820625 (878531855,106916800840552,0) xs } := ⟨[(1400568755,198288435300427,0),(1484768255,177039217984177,1),(1768189500,82486518777389,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb161 : Orbit := (223116781820625,82486518777389,q161_0.1 ++ (q161_1.1))
private lemma orb161_ok : OrbitValid orb161 := ⟨by decide, by decide, Path.trans (q161_0.2) (q161_1.2), by decide +kernel⟩
private def q162_0 : { xs : List Point // Path 223116781820625 (0,88659710369264,0) xs } := ⟨[(169725155,170269704483427,1),(573882755,68273461365427,1),(910680755,206393373921052,0)], checkPathQM_sound (by decide +kernel)⟩
private def q162_1 : { xs : List Point // Path 223116781820625 (910680755,206393373921052,0) xs } := ⟨[(1449557555,70398383097052,0),(1516917155,53399009244052,1),(1533757055,49149165780802,0),(1584276755,36399635391052,1),(1651636355,19400261538052,0),(1768189500,88659710369264,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb162 : Orbit := (223116781820625,88659710369264,q162_0.1 ++ (q162_1.1))
private lemma orb162_ok : OrbitValid orb162 := ⟨by decide, by decide, Path.trans (q162_0.2) (q162_1.2), by decide +kernel⟩
private def q163_0 : { xs : List Point // Path 223116781820625 (0,93951017448014,0) xs } := ⟨[(96241955,66232528635052,0),(163601555,49233154782052,0),(315160655,10984563612802,1),(500399555,187353067337677,1),(517239455,183103223874427,1),(786677855,115105728462427,0),(837197555,102356198072677,1),(904557155,85356824219677,1)], checkPathQM_sound (by decide +kernel)⟩
private def q163_1 : { xs : List Point // Path 223116781820625 (904557155,85356824219677,1) xs } := ⟨[(1392914255,185228145606052,0),(1645512755,121480493657302,1),(1768189500,93951017448014,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb163 : Orbit := (223116781820625,93951017448014,q163_0.1 ++ (q163_1.1))
private lemma orb163_ok : OrbitValid orb163 := ⟨by decide, by decide, Path.trans (q163_0.2) (q163_1.2), by decide +kernel⟩
private def q164_0 : { xs : List Point // Path 223116781820625 (0,110706823197389,0) xs } := ⟨[(200343155,76999918595302,0),(469781555,9002423183302,1),(621340655,193870613834677,0),(739219955,164121709591927,0)], checkPathQM_sound (by decide +kernel)⟩
private def q164_1 : { xs : List Point // Path 223116781820625 (739219955,164121709591927,0) xs } := ⟨[(1076017955,79124840326927,0),(1143377555,62125466473927,1),(1294936655,23876875304677,0),(1614894755,166246631323552,0),(1768189500,110706823197389,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb164 : Orbit := (223116781820625,110706823197389,q164_0.1 ++ (q164_1.1))
private lemma orb164_ok : OrbitValid orb164 := ⟨by decide, by decide, Path.trans (q164_0.2) (q164_1.2), by decide +kernel⟩
private def q165_0 : { xs : List Point // Path 223116781820625 (0,196249620970514,0) xs } := ⟨[(292197155,30008072395927,0),(309037055,25758228932677,0),(561635555,185127358804552,1),(915273455,95880646076302,1)], checkPathQM_sound (by decide +kernel)⟩
private def q165_1 : { xs : List Point // Path 223116781820625 (915273455,95880646076302,1) xs } := ⟨[(1117352255,44882524517302,0),(1319431055,217001184778927,0),(1639389155,136254158977177,0),(1656229055,132004315513927,1),(1768189500,196249620970514,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb165 : Orbit := (223116781820625,196249620970514,q165_0.1 ++ (q165_1.1))
private lemma orb165_ok : OrbitValid orb165 := ⟨by decide, by decide, Path.trans (q165_0.2) (q165_1.2), by decide +kernel⟩
private def q166_0 : { xs : List Point // Path 223116781820625 (0,219178618311764,0) xs } := ⟨[(462127055,180255996732052,1),(596846255,146257249026052,0),(714725555,116508344783302,0),(866284655,78259753614052,1)], checkPathQM_sound (by decide +kernel)⟩
private def q166_1 : { xs : List Point // Path 223116781820625 (866284655,78259753614052,1) xs } := ⟨[(1068363455,27261632055052,0),(1270442255,199380292316677,1),(1768189500,219178618311764,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb166 : Orbit := (223116781820625,219178618311764,q166_0.1 ++ (q166_1.1))
private lemma orb166_ok : OrbitValid orb166 := ⟨by decide, by decide, Path.trans (q166_0.2) (q166_1.2), by decide +kernel⟩
private def q167_0 : { xs : List Point // Path 223116781820625 (0,222706156364264,0) xs } := ⟨[(328938755,154782132652927,1),(396298355,137782758799927,1),(531017555,103784011093927,0),(615217055,82534793777677,0),(749936255,48536046071677,1),(817295855,31536672218677,0),(952015055,220654706333302,1)], checkPathQM_sound (by decide +kernel)⟩
private def q167_1 : { xs : List Point // Path 223116781820625 (952015055,220654706333302,1) xs } := ⟨[(1137253955,173906428237552,0),(1204613555,156907054384552,0),(1221453455,152657210921302,0),(1288813055,135657837068302,0),(1339332755,122908306678552,0),(1558251455,67660341656302,0),(1768189500,222706156364264,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb167 : Orbit := (223116781820625,222706156364264,q167_0.1 ++ (q167_1.1))
private lemma orb167_ok : OrbitValid orb167 := ⟨by decide, by decide, Path.trans (q167_0.2) (q167_1.2), by decide +kernel⟩
set_option maxRecDepth 4096 in private def orb168 : Orbit := (322279795963125,1715684973718,[(135455,34915437143399,1),(1496255,239735681647274,1),(1871100,106072952237968,0),(2551500,24280729976218,1),(4252500,58006980033718,1),(4422600,128637997240468,0),(5578655,111551667939524,0),(7789955,141371496227774,0),(9320855,215908935203774,1),(9355500,201222225331843,0),(9831155,301474130043899,1),(10001255,241252149725399,1),(12552755,192664512502274,0),(12927600,143135432067343,0),(14253755,178955641076024,0),(15479100,39590991692968,0),(16669800,29570170632718,1),(17010000,310953855464968,1),(19186655,240087502241399,1),(19867055,13211746009274,1),(20377355,112789105891274,0),(21057755,292266135873524,0),(22283100,20362176462343,1),(22588655,16499448802649,1),(23984100,12051931394218,0),(26025300,229076710990843,0),(29052455,82107923734649,0),(29597400,2843937223843,1),(30923555,134286557366774,1),(33304955,159933065504024,1),(33339600,211558471752343,1),(34665755,238643824631024,0),(34870500,6507724100593,0),(37081800,97993210317718,1),(38237855,66931111208774,1),(40108955,119109744840899,1),(40959455,42194483918399,1),(40994100,97095461215468,0),(42865200,201452728479718,1),(43851155,223467012105149,1),(44361455,112861896359024,0),(44736300,305809995743968,1),(46097100,310371531722968,0),(46437300,297499750675843,1),(53751600,167884191102343,0),(54397355,258976628622524,1),(55452600,187598276117968,0),(55758155,141517077163274,0),(55792800,174726495070843,1),(56608655,316820786994524,0),(56983500,192730004094343,1),(58854600,297087271358593,1),(60010655,93232733555774,0),(61371455,298052978059649,1),(62766900,184092201921343,1),(62937000,282747549211843,1),(65623955,249768634452149,1),(68210100,174314015753593,0),(68720400,35902941326968,0),(70081200,278671283017843,1),(70251300,279241475015218,1),(73448555,141868897757399,0),(73618655,81646917438899,0),(76170155,33059280215774,0),(77905800,150766299436468,0),(79231955,238182818335274,0),(80592755,22638111582899,0),(81273155,300200296858274,1),(82668600,54634355027968,0),(83178900,42332765978218,1),(83484455,175886309685899,0),(84675155,132660903587024,0),(84845255,72438923268524,1),(85525655,293952448376399,1),(86886455,134456401791524,0),(86921100,251047300506718,1),(87566855,61714461020024,1),(87736955,57541140869024,1),(88281900,45426360857593,0),(88792200,33124771807843,1),(89778155,203631609643274,0),(90153000,149783628121843,1),(91138955,128208553309649,0),(91854000,295607198514343,0),(94030655,71274275784524,0),(94235400,303589886477593,0),(96752255,284744454206024,1),(97297200,271816847304718,0),(97432655,169966018308899,1),(99168300,53894318605843,0),(99678600,223750875100468,0),(101174855,274323285573149,1),(101685155,219766829994524,0),(102535655,156863734113899,1),(105257255,62066281614149,1),(105291900,214542880930093,0),(108659255,160758024138524,0),(108864000,226516912874968,0),(110190155,39125152528274,0),(110360255,133036987670399,0),(112266000,139835597529343,1),(114477300,217308918704593,1),(115668000,291361087895593,1),(116483855,52858287443774,1),(117164255,148262327174774,0),(117879300,130627603358968,1),(120226055,157215554708024,0),(120736355,60622604003774,1),(121451400,72540810094468,0),(123152400,64230565026343,1),(123492600,121419609188593,1),(123662700,136001966227843,0),(125533800,240359233492093,0),(125839355,313751455604399,1),(126349655,217158504900149,1),(126519755,86875699372274,0),(128050655,315546953808899,0),(128935800,167690083188343,0),(129276000,126793972057468,1),(130602155,294983646669524,1),(134174255,39197942996024,1),(137951100,29764278546718,0),(139277255,306338959638524,1),(142033500,253631362111843,1),(143394300,258192898090843,1),(145570955,67853123800274,1),(146251355,135232833447524,1),(149007600,248984903920468,1),(152034755,77412938564774,1),(152545055,303099783823649,1),(154620900,239776909750093,0),(155606855,73846205645024,0),(156117155,131387070401399,1),(158022900,26986109027593,0),(158838755,106650443111024,0),(161220155,230382106541399,0),(162580955,211007710375274,0),(163261355,68204944394399,1),(164146500,201646836393718,1),(166017600,306004103657968,1),(166153055,319538297790524,0),(168909300,217612212320218,0),(169249500,8570120686843,0),(169589700,107795659974718,1),(170405555,271253954183024,0),(172821600,174677968092343,1),(173331900,316510194503218,0),(173977655,295711551347024,0),(176733900,103719393780718,0),(177209555,272467128645524,0),(178094700,220378250094718,0),(178775100,208646853042343,1),(179420855,36055821138149,0),(180271355,155310870801899,0),(180476100,312433928309218,1),(182992955,144586408553399,0),(183878100,85630962544843,0),(184353755,223297167680399,0),(184388400,199438858871968,1),(185034155,192591722034524,1),(187450200,97604994489718,1),(187620300,294345497073343,1),(187960500,85303405439968,0),(189661500,147053985581218,0),(189831600,189660672704218,1),(193233600,285137502902968,0),(195274800,137845991410843,1),(196465500,1715684973718,0)])
private def orb169 : Orbit := (580103632733625,5043834679957,[(27556200,471485152021957,0),(70216655,19954423271501,1),(90323100,236408336423332,0),(91854000,441677455478332,0),(94915800,499109134533082,0),(96446700,250384106231332,1),(172786955,474057756329876,0),(175848755,41900749298126,1),(201874055,151850750834501,0),(204935855,47578405782626,1),(240146555,197817931218626,1),(263110055,311152689505376,0),(292197155,367274140140626,1),(318427200,25570746585457,0),(319958100,281283659791207,0),(353637900,5043834679957,0)])
set_option maxRecDepth 4096 in private def orb170 : Orbit := (580103632733625,6257813992291,[(9185400,507747741555916,0),(33475055,82826550871313,0),(33679800,558737464214791,0),(36741600,574569390950416,1),(39803400,262516655706166,0),(44191355,342688520738813,1),(50519700,254873656592416,0),(53376755,197908280384063,0),(64297800,414393966666541,1),(71952300,138700070063416,1),(81137700,110530159044166,0),(88792200,414939895174666,0),(97772855,53018854327688,1),(106958255,362232761329688,0),(114612755,191138766883313,0),(139107155,410383655746313,0),(148292555,467378591994563,0),(153090000,570857077095166,0),(155947055,548503568301938,0),(163601555,427853368006313,0),(175848755,360922532910188,1),(177584400,369627829000291,0),(180441455,565973280561938,0),(185034155,165698498404688,1),(188095955,142660315361813,0),(188300700,160209653283541,0),(192688655,499042445465813,1),(202078800,420617551659166,1),(212795100,387752655470041,0),(226368455,195178637843438,0),(243413100,546071922826291,1),(257191200,276819982619041,0),(258517355,445104708863063,1),(263314800,56264865336541,0),(270764555,579949050369938,1),(275357255,3120988685063,0),(277092900,518447940315166,1),(284747400,368863529088916,1),(287809200,460361147050666,1),(290871000,249196000107916,0),(293932800,214584132692791,1),(307710900,525435825219166,0),(309037055,279360813796313,1),(316691555,108266819349938,1),(321284255,414205155303188,0),(324346055,189391795657313,0),(333531455,246386731905563,0),(336593255,248570445938063,1),(339859800,325953548350291,0),(345778655,2902617281813,1),(345983400,231507916444666,1),(353637900,6257813992291,1)])
private def orb171 : Orbit := (580103632733625,7402245835057,[(7654500,478866105451807,1),(10716300,460632093280432,1),(13778100,391954286958307,1),(33475055,327727079012051,1),(38067755,108263818745801,0),(39598655,472288947963551,0),(42660455,368016602911676,1),(68685755,427522810297301,0),(77871155,518256128347676,0),(97772855,307090981404926,1),(106958255,196049122852301,0),(129921755,107608704536051,0),(134514455,493470974078801,1),(140638055,57929210296676,0),(160539755,174648725333801,1),(183503255,237539689469801,1),(192688655,454382492897051,1),(212590355,545880110858801,0),(218713955,438223009056551,1),(220449600,283532885244682,0),(221980500,564467695525807,0),(223511400,113967490621057,0),(232696800,336706321936057,0),(235758600,394138000990807,1),(250862855,541403497092176,0),(257191200,417831298243432,0),(258722100,93440578715557,1),(261579155,340392620400551,1),(274031100,279711385687807,0),(286278300,559881896057557,1),(299851655,58475138804801,0),(316896300,226210391891557,0),(321489000,34917042644557,1),(326081700,121064561226682,0),(327612600,175002297829432,0),(335267100,570800466220057,0),(349045200,324805080458932,1),(353637900,7402245835057,0)])
private def orb172 : Orbit := (580103632733625,13737411214399,[(110020055,153215603643857,1),(168399000,289977236325649,0),(211059455,236087551177232,1),(353637900,13737411214399,0)])
private def orb173 : Orbit := (580103632733625,15091313914549,[(1326155,175948066722182,1),(102365555,258820014255557,1),(185238900,318955121536924,1),(353637900,15091313914549,1)])
private def orb174 : Orbit := (580103632733625,20965504661974,[(200343155,237790848122582,1),(353637900,20965504661974,0)])
set_option maxRecDepth 4096 in private def orb175 : Orbit := (580103632733625,23037638307757,[(15309000,184086548204632,1),(19696955,533061709488026,0),(21432600,324171803389507,1),(22758755,428789364436151,0),(24494400,305937791218132,0),(26025300,31990865841007,0),(28882355,270688468483151,1),(29087100,139866339046507,0),(30618000,294691663950757,1),(32148900,45966635649007,0),(33679800,326901445930132,0),(48988800,487950355827007,0),(62766900,443730146668882,0),(68890500,180265048647757,1),(71747555,349411359354776,1),(75014100,471681686284882,0),(76340255,306501378616151,0),(79606800,305610234113257,1),(81137700,460435559017507,1),(82463855,350175659266151,0),(85525655,472900387892651,1),(93384900,59614848352132,0),(97977600,322315646461882,1),(107163000,242391712872382,1),(114817500,184195733906257,1),(122472000,75555960789382,0),(125533800,57321948618007,1),(130126500,471354129180007,0),(140638055,235421486858276,1),(145230755,91623917818151,0),(149823455,73935834154901,0),(168194255,230180573180276,1),(172786955,515155254421526,1),(178910555,533607637996151,1),(188095955,422565779443526,0),(207997655,539285294480651,1),(212590355,395487725440526,0),(227899355,555117221216276,0),(230961155,22072625883026,0),(237084755,141412597759151,1),(295258955,278877396105026,0),(304444355,445276405381526,1),(309037055,124925556813776,1),(324346055,183667464288026,1),(338124155,307156492825901,1),(338328900,290760978692257,1),(339859800,546473891898007,1),(342716855,566909276991776,1),(344247755,275165082249776,1),(345983400,308230690952257,0),(350576100,570931489062007,0),(353637900,23037638307757,0)])
private def orb176 : Orbit := (580103632733625,23867449640107,[(7654500,192668544352357,1),(9185400,145718692653607,1),(18166055,412498857753701,1),(28882355,135822289835951,0),(91649255,3380033764826,1),(111550955,19211960500451,1),(125329055,445363753942826,0),(163601555,163446272347076,0),(188095955,489474777399326,0),(194219555,457483366823201,0),(203404955,522994787798201,1),(234227700,79224600363982,0),(237289500,111434382343357,0),(240351300,496750723377982,0),(252393755,90510223661576,0),(254129400,553418102521357,0),(263314800,120387609876607,1),(277092900,303164474396857,1),(286073555,532493943839576,0),(286278300,576347099862607,1),(301587300,106848582875107,0),(310567955,555859683987326,0),(318427200,548832303053107,1),(326081700,440192529936232,0),(333531455,38647015389701,1),(333736200,255887065593232,1),(342716855,255489818816951,0),(353637900,23867449640107,0)])
private def orb177 : Orbit := (580103632733625,25704164112499,[(50519700,108576111645874,0),(97772855,488503056193907,0),(249331955,322759161127157,0),(303118200,522935849312749,1),(350371355,405631108660532,1),(353637900,25704164112499,1)])
private def orb178 : Orbit := (580103632733625,26490301164199,[(15104255,88621342562507,1),(134719200,247482161253199,0),(166663355,502981080229382,1),(353637900,26490301164199,0)])
private def orb179 : Orbit := (580103632733625,28979735161249,[(56438555,290003450639657,0),(106958255,41387608039532,1),(168399000,305219560272499,1),(207997655,124259555572907,1),(252598500,443339472828124,1),(303118200,526211420361499,1),(309037055,207131503106282,0),(353637900,28979735161249,1)])
private def orb180 : Orbit := (580103632733625,36120480047524,[(84199500,174240392603149,1),(240146555,436224942255857,0),(290666255,187609099655732,0),(353637900,36120480047524,1)])
private def orb181 : Orbit := (580103632733625,36164154328174,[(50519700,119036101861549,1),(67154855,295506410001557,1),(101039400,201908049394924,1),(168194255,378378357534932,1),(269233655,461250305068307,0),(269438400,478147874506174,1),(319753355,212634462468182,1),(353637900,36164154328174,0)])
private def orb182 : Orbit := (580103632733625,36753757116949,[(333531455,107292097540382,0),(353637900,36753757116949,1)])
private def orb183 : Orbit := (580103632733625,37790644621591,[(16635155,217277823852338,0),(28882355,579119239037588,1),(38272500,122191191977716,1),(41334300,440685883617841,0),(74809355,309212184620588,0),(87056555,116171864147588,1),(102570300,303330270973591,0),(136045355,25001803290713,0),(137781000,321455097443341,0),(151559100,203534539688341,1),(168194255,300149771385713,0),(172786955,505200519037463,0),(181972355,183866999155088,1),(185034155,438269683941338,1),(185238900,175910557177216,1),(189626855,63216798859463,1),(202078800,452150382288466,1),(206466755,201336711415088,0),(212795100,394063589023966,0),(217183055,108092122227338,1),(218713955,134405876318963,1),(220449600,496698148551466,0),(246474900,366439606512841,0),(250862855,384331947338588,0),(251067600,251467062701716,0),(292401900,99480566039716,0),(296789855,215312481223088,0),(299851655,570602754310838,1),(309241800,375720391150966,1),(312303600,492439906188091,0),(326081700,71856583528591,0),(345983400,464815923676966,0),(348840455,302879413926338,0),(353637900,37790644621591,1)])
private def orb184 : Orbit := (580103632733625,38367310815907,[(6123600,128008771850032,1),(21432600,289057681746907,0),(36536855,371925451029851,1),(56438555,185982201162476,0),(65623955,428046901665101,0),(91649255,235334138296976,1),(100834655,351289353422726,0),(110020055,240247494870101,0),(139107155,195481357203851,1),(152885255,419857974043226,1),(181972355,148094762698601,1),(206466755,499345164826226,1),(217183055,96559111531601,0),(220449600,465829332677782,0),(226368455,262958120808101,0),(226573200,202364234656657,1),(251067600,81714034361032,1),(257191200,95689804169032,0),(273826355,223105339714976,1),(284542655,400422919153976,1),(284747400,385577841983407,0),(287809200,493453315188907,1),(292401900,100384789338907,1),(293932800,229988217167782,0),(301587300,247457929427782,0),(315365400,430234793948032,1),(318222455,262303006598351,0),(326081700,404248596961282,0),(328938755,212623512358976,1),(336593255,544657231000601,0),(345983400,71341392706657,0),(347514300,125279129309407,0),(352107000,413201824494532,1),(353637900,38367310815907,0)])
private def orb185 : Orbit := (580103632733625,39253733023366,[(7449755,267634269441788,1),(10716300,435161087115616,1),(21227855,201795291361913,1),(33475055,84420662115038,1),(36536855,338823346901288,1),(73278455,541581194818913,0),(119410200,328814213732866,0),(136045355,561125435409788,1),(140842800,288306318429991,1),(148292555,115866144183038,1),(155947055,146547326339663,0),(160539755,528151353519038,0),(160744500,176827717070866,1),(185238900,177373645578991,0),(188300700,142761778163866,0),(192688655,46642409352788,1),(218918700,149749663067866,1),(223511400,463549369538116,1),(229635000,545657017160116,1),(230961155,502711085040413,0),(251067600,530371018932616,0),(257191200,435925387026991,0),(281685600,486915109685866,1),(295258955,472903388496788,1),(328938755,169039580874413,1),(345983400,314947629626491,1),(353433155,388284469737413,1),(353637900,39253733023366,1)])
private def orb186 : Orbit := (580103632733625,39570748218874,[(12042455,13545254125157,1),(84199500,177690660774499,1),(163601555,427904991792032,1),(214121255,179289149191907,0),(218918700,398682520863499,1),(353637900,39570748218874,0)])
private def orb187 : Orbit := (580103632733625,45095544721099,[(129921755,112991591165207,0),(252598500,459455282387974,1),(332000555,278735486231957,1),(353637900,45095544721099,0)])
private def orb188 : Orbit := (580103632733625,56145137725549,[(117879300,249513015303424,0),(315160655,560500107845432,0),(353637900,56145137725549,0)])
private def orb189 : Orbit := (580103632733625,56669229093349,[(159008855,93338164872707,1),(209528555,424825955006207,1),(269438400,498652949271349,1),(353637900,56669229093349,0)])
private def orb190 : Orbit := (580103632733625,77927308538941,[(10511555,49546749016013,0),(42660455,450804202487888,1),(47457900,537708298081816,1),(76340255,146940394865513,1),(140638055,243242183698763,1),(154416155,454844073448013,1),(157477955,381362096254388,1),(192893400,293459883546691,1),(206671500,225983119942441,0),(270969300,533231684315191,1),(284542655,43213978321763,1),(286073555,145193423639513,0),(287809200,229367876692816,0),(306180000,374803231257316,0),(319958100,105551291050066,0),(353637900,77927308538941,1)])
private def orb191 : Orbit := (580103632733625,86913668443474,[(50519700,169785615976849,1),(119205455,308543182775582,1),(169725155,59927340175457,0),(269438400,528897388621474,0),(270764555,142799287708832,1),(353637900,86913668443474,1)])
private def orb192 : Orbit := (580103632733625,95277293187949,[(207997655,157408334586257,1),(353637900,95277293187949,1)])
private def orb193 : Orbit := (580103632733625,98312655693124,[(31944155,138344511082532,0),(82463855,469832301216032,1),(269438400,540296375871124,1),(353637900,98312655693124,0)])
private def orb194 : Orbit := (580103632733625,107942834576449,[(307506155,237332268175757,0),(353637900,107942834576449,1)])
private def orb195 : Orbit := (580103632733625,113511305359324,[(201874055,444675915561632,1),(353637900,113511305359324,0)])
private def orb196 : Orbit := (580103632733625,114887045199799,[(84199500,253006957755424,1),(183503255,270939627135932,0),(234022955,22323784535807,0),(269438400,556870765377799,0),(284542655,353811574669307,1),(353637900,114887045199799,0)])
private def orb197 : Orbit := (580103632733625,116600884054516,[(7654500,194013546506641,1),(15104255,463098512490863,0),(21432600,126536782902391,0),(31944155,21114792312863,1),(32148900,497222239919266,1),(35210700,185169504675016,1),(62766900,453766330672516,1),(68890500,157545522163891,1),(71952300,375152625502516,1),(77871155,331311370629488,1),(104101200,579220701839641,0),(117879300,309968761632391,1),(119205455,461679098369738,0),(126859955,290585103923363,1),(131452655,16419807142988,0),(148292555,154539719698613,0),(151559100,282344779121266,1),(159008855,389179792490738,1),(159213600,359757441573391,0),(160539755,566824929034613,0),(182177100,465885943552891,0),(199017000,162022135930516,0),(212590355,276063405607238,1),(214121255,403264748000363,0),(217183055,380226564957488,1),(226573200,304509476551141,1),(238615655,294624974883488,1),(241677455,221142997689863,0),(258722100,559021347039016,0),(275357255,497382822801113,0),(275562000,255157539416641,1),(278419055,373457051456738,1),(279949955,248439423096113,1),(302913455,12598307586113,0),(312303600,419918763168766,1),(350576100,327766030997266,0),(353433155,426958045252988,1),(353637900,116600884054516,1)])
private def orb198 : Orbit := (580103632733625,135282934263349,[(25820555,434980225257332,0),(50519700,218154881796724,1),(235758600,522018689419099,0),(278419055,352108277723957,0),(353637900,135282934263349,0)])
private def orb199 : Orbit := (580103632733625,141746727799549,[(36536855,150071055437057,1),(353637900,141746727799549,1)])
private def orb200 : Orbit := (580103632733625,156050054712424,[(39598655,339726619159682,1),(168399000,432289879823674,1),(292197155,256854671626307,1),(353637900,156050054712424,1)])
private def orb201 : Orbit := (580103632733625,157382120272249,[(42660455,169789993150532,0),(93180155,501277783284032,0),(134719200,378373980361249,0),(168399000,433621945383499,1),(218918700,516493892916874,1),(244739255,335533888217282,0),(252598500,571741857939124,1),(345778655,418405835750657,1),(353637900,157382120272249,0)])
private def orb202 : Orbit := (580103632733625,158736022972399,[(237084755,441138298828982,1),(353637900,158736022972399,1)])
private def orb203 : Orbit := (580103632733625,185333659888249,[(84199500,323453572443874,0),(168194255,162911293948157,1),(185238900,489197467510624,0),(269233655,245783241481532,1),(319753355,577271031615032,0),(353637900,185333659888249,0)])
private def orb204 : Orbit := (580103632733625,189264345146749,[(7449755,325379617966157,1),(101039400,355008240213499,1),(209528555,491123513032907,0),(353637900,189264345146749,0)])
private def orb205 : Orbit := (580103632733625,205838734653424,[(159008855,457974734019557,0),(353637900,205838734653424,0)])
private def orb206 : Orbit := (580103632733625,223679678298949,[(134719200,444671538387949,0),(143699855,285810719697257,1),(168399000,499919503410199,0),(244739255,368682667230632,0),(295258955,120066824630507,0),(353637900,223679678298949,0)])
private def orb207 : Orbit := (580103632733625,252220820703724,[(181972355,90717708033707,1),(353637900,252220820703724,1)])
private def orb208 : Orbit := (580103632733625,268161933140974,[(168399000,544401758252224,1),(240146555,552245668802582,0),(341185955,55013983602332,0),(353637900,268161933140974,1)])
private def orb209 : Orbit := (580103632733625,271612201312324,[(163601555,543925718338757,1),(168399000,547852026423574,1),(264640955,46694033138507,1),(353637900,271612201312324,0)])
private def orb210 : Orbit := (580103632733625,273730403923849,[(134514455,179485683454832,0),(353637900,273730403923849,0)])
private def orb211 : Orbit := (580103632733625,285391436857399,[(171256055,332389340010482,1),(353637900,285391436857399,1)])
private def orb212 : Orbit := (580103632733625,310744356774724,[(56438555,140833945079582,1),(353637900,310744356774724,1)])
private def orb213 : Orbit := (580103632733625,345552758452774,[(201874055,560696642108357,0),(353637900,345552758452774,0)])
private def orb214 : Orbit := (580103632733625,351295926358249,[(61031255,125897341097282,1),(353637900,351295926358249,1)])
private def orb215 : Orbit := (580103632733625,351688994884099,[(19696955,531282014090582,0),(33679800,406936959906349,1),(50519700,434560942417474,1),(70216655,282666171490457,1),(171256055,365538119023832,1),(353637900,351688994884099,1)])
private def orb216 : Orbit := (580103632733625,417331438701049,[(189626855,5290815082307,1),(353637900,417331438701049,1)])
private def orb217 : Orbit := (580103632733625,421305798240199,[(7449755,441400344512882,0),(353637900,421305798240199,0)])
private def orb218 : Orbit := (580103632733625,468124627096999,[(33679800,523372592119249,1),(68685755,457712688335657,0),(119205455,209096845735532,0),(353637900,468124627096999,1)])
private def orb219 : Orbit := (580103632733625,500465431918324,[(10511555,159046120110632,1),(33679800,555713396940574,0),(313629755,407661962710757,1),(353637900,500465431918324,1)])
private def orb220 : Orbit := (580103632733625,538876961749999,[(4387955,204183489162407,1),(353637900,538876961749999,1)])
private def orb221 : Orbit := (580103632733625,558901619428024,[(79402055,328458654751982,0),(353637900,558901619428024,0)])
private def orb222 : Orbit := (580103632733625,561238193442799,[(94711055,258492457150682,1),(353637900,561238193442799,1)])
private def orb223 : Orbit := (1826252177124375,22483818028142,[(7484400,1170413757934892,0),(26195400,387734253453017,0),(30073055,34431706188706,1),(52390800,752984688877892,1),(56133000,1326949658831267,1),(67495055,1078004378831206,1),(82328400,1692200094256142,1),(86070600,439912887085142,1),(86206055,1599790715152456,1),(104917055,295324874349331,1),(123492600,700806055245767,1),(130977000,22483818028142,0)])
private def orb224 : Orbit := (1826252177124375,162520546234517,[(1836455,313886443625581,0),(20547455,835672779946831,0),(22453200,1780058188830392,0),(26195400,527770981659392,0),(57969455,52993275464956,1),(63617400,788664149820017,0),(78586200,1258271852509142,0),(108523800,371235080763017,1),(114102455,1618352284428706,0),(130977000,162520546234517,1)])
private def orb225 : Orbit := (1826252177124375,169120215310517,[(3742200,743085185263892,1),(12382655,739771338686206,0),(31093655,1261557675007456,1),(48648600,325656116206892,1),(59875200,221298848942642,0),(68515655,478878170525581,0),(105937655,1522450843168081,1),(130977000,169120215310517,0)])
private def orb226 : Orbit := (1826252177124375,193044015711017,[(1496255,566530025441206,0),(7484400,1340973955617767,1),(18711000,1236616688353517,1),(20207255,1088316361762456,0),(22453200,1810581658306892,1),(26195400,558294451135892,1),(38918255,1610102698083706,0),(41164200,1027902153825017,1),(52390800,923544886560767,1),(57629255,305636857280581,1),(59875200,245222649343142,0),(76340255,827423193601831,0),(89812800,1184438054721392,0),(95051255,1349209529923081,0),(108523800,401758550239517,1),(113762255,44743689119956,1),(116008200,1549688490146267,0),(130977000,193044015711017,1)])
private def orb227 : Orbit := (1826252177124375,285233143116392,[(13743455,1079035577124331,1),(32454455,1600821913445581,1),(44906400,1694056251183767,1),(51165455,296356072642456,1),(52390800,1015734013966142,1),(67359600,1485341716655267,0),(88587455,1339928745284956,0),(97297200,598304944909142,1),(116008200,1641877617551642,1),(123492600,963555380334017,1),(130977000,285233143116392,1)])
private def orb228 : Orbit := (1826252177124375,336380578455392,[(6599255,1246089700610581,0),(18711000,1379953251097892,0),(25310255,1767876036931831,1),(44021255,463410196128706,0),(48648600,492916479351767,0),(56133000,1640846419258517,0),(63617400,962524182040892,0),(81443255,1506982868771206,0),(100154255,202517027968081,0),(130977000,336380578455392,0)])
private def orb229 : Orbit := (1826252177124375,346692561386642,[(3197255,1163593837160581,0),(7484400,1494622501293392,0),(18711000,1390265234029142,1),(21908255,1685380173481831,0),(56133000,1651158402189767,0),(59330255,902700668999956,1),(59875200,398871195018767,1),(78041255,1424487005321206,0),(104781600,1807694303086142,1),(115463255,641807500839331,0),(116008200,1703337035821892,0),(123492600,1025014798604267,0),(130977000,346692561386642,1)])
private def orb230 : Orbit := (1826252177124375,400108632970517,[(18711000,1443681305613017,0),(25990655,173643475760581,1),(29937600,1339324038348767,1),(37422000,661001801131142,1),(44701655,695429812081831,1),(44906400,1808931741037892,0),(52390800,1130609503820267,0),(56133000,1704574473773642,1),(63412655,1217216148403081,1),(67359600,1600217206509392,0),(78586200,1495859939245142,0),(82123655,1739002484724331,1),(86070600,817537702027517,0),(100834655,434536643921206,0),(119545655,956322980242456,1),(130977000,400108632970517,0)])
private def orb231 : Orbit := (1826252177124375,415576607367392,[(2176655,1195560984247456,1),(3742200,989541577320767,1),(18711000,1459149280009892,1),(20887655,1717347320568706,0),(26195400,780827042792267,1),(29937600,1354792012745642,0),(39598655,412881479765581,1),(48648600,572112508263767,0),(58309655,934667816086831,1),(67359600,1615685180906267,1),(86070600,833005676424392,0),(95731655,151988311604956,0),(114442655,673774647926206,0),(130977000,415576607367392,0)])
private def orb232 : Orbit := (1826252177124375,630684571313267,[(18711000,1674257243955767,0),(26195400,995935006738142,0),(29937600,1569899976691517,0),(30753455,1015101282950581,0),(49464455,1536887619271831,0),(59875200,682863204945392,1),(63617400,1256828174898767,1),(68175455,232421778468706,0),(86886455,754208114789956,0),(97297200,943756373106017,0),(101039400,1517721343059392,0),(105597455,1275994451111206,1),(108523800,839399105841767,0),(124308455,1797780787432456,0),(130977000,630684571313267,0)])
private def orb233 : Orbit := (1826252177124375,668013949524392,[(18711000,1711586622166892,1),(29937600,1607229354902642,1),(37422000,928907117685017,0),(45382055,711928984771831,1),(52390800,1398514820374142,1),(64093055,1233715321093081,1),(101515055,451035816611206,0),(120226055,972822152932456,1),(130977000,668013949524392,0)])
private def q234_0 : { xs : List Point // Path 2900518163668125 (0,16351942505798,0) xs } := ⟨[(134719200,2281518508418048,0),(218918700,71599907528048,1),(353637900,2336766473440298,0),(420997500,568831592728298,1),(749936255,2372554892506339,0),(959874300,927943365372923,0)], checkPathQM_sound (by decide +kernel)⟩
private def q234_1 : { xs : List Point // Path 2900518163668125 (959874300,927943365372923,0) xs } := ⟨[(1178793000,983191330395173,0),(1229312700,2557758333529298,0),(1296672300,789823452817298,1),(1313512200,347839732639298,0),(1380871800,1480423015595423,1),(1566110700,2419638420973673,1),(1700829900,1784286823217798,0),(1768189500,16351942505798,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb234 : Orbit := (2900518163668125,16351942505798,q234_0.1 ++ (q234_1.1))
private lemma orb234_ok : OrbitValid orb234 := ⟨by decide, by decide, Path.trans (q234_0.2) (q234_1.2), by decide +kernel⟩
private def q235_0 : { xs : List Point // Path 2900518163668125 (0,35241068886923,0) xs } := ⟨[(151559100,1858423914621173,1),(218918700,90489033909173,1),(315160655,2085942425740714,1),(437837400,145736998931423,1),(690435900,2217535687265798,0)], checkPathQM_sound (by decide +kernel)⟩
private def q235_1 : { xs : List Point // Path 2900518163668125 (690435900,2217535687265798,0) xs } := ⟨[(1178793000,1002080456776298,1),(1246152600,2134663739732423,0),(1296672300,808712579198423,1),(1566110700,2438527547354798,1),(1582950600,1996543827176798,1)], checkPathQM_sound (by decide +kernel)⟩
private def q235_2 : { xs : List Point // Path 2900518163668125 (1582950600,1996543827176798,1) xs } := ⟨[(1768189500,35241068886923,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb235 : Orbit := (2900518163668125,35241068886923,q235_0.1 ++ (q235_1.1 ++ (q235_2.1)))
private lemma orb235_ok : OrbitValid orb235 := ⟨by decide, by decide, Path.trans (q235_0.2) (Path.trans (q235_1.2) (q235_2.2)), by decide +kernel⟩
set_option maxRecDepth 4096 in private def q236_0 : { xs : List Point // Path 2900518163668125 (0,44136263593358,0) xs } := ⟨[(5918855,430270672373419,1),(12042455,1019764275446794,0),(16839900,2088310969416608,1),(30413255,644383833260044,0),(33475055,876075892108294,0),(57969455,81313169979919,1),(84199500,1563455301705233,0),(85525655,2292651184991044,0),(111550955,2370391404548044,0),(132983555,1343936623571419,0),(134719200,1894943091838733,0),(145230755,1514047946703169,1),(148292555,1997958976305169,0),(160744500,239032740993983,1),(172786955,1707634195684294,0),(175848755,1434888313025044,1),(198812255,2163702871371919,1),(211264200,570520531127483,0),(212795100,2349919910510108,1),(217183055,653337060793294,0),(229430255,823448383925044,1),(232696800,2530185503892983,1),(244944000,1758351779105858,1),(246474900,637232994820358,1),(247801055,826396397868919,1),(253924655,911452059434794,1),(263110055,2867623089748294,1),(272295455,1544947500263044,1),(286073555,1704795367442044,1),(289135355,2567034853174669,0),(290871000,1165473419282108,0),(295258955,3791321826169,1),(298320755,992140292935669,1),(323019900,826124258631608,0),(341390700,1496961209415608,0),(342921600,2015265735029483,0),(344452500,2407460775266483,1),(350371355,2660934556572169,1),(372008700,260979067020608,0),(388848600,2305153772843858,1),(390379500,301268590920233,1),(391705655,492178965194794,0),(394972200,2738948565399983,0),(420997500,1839695126816483,1),(427121100,634066609473233,0),(431509055,1486423964192044,1),(434570855,1970334993794044,0),(446818055,501023007026419,1),(469781555,1482056536127044,1),(482028755,1652167859258794,1),(503666100,1453505300168858,0),(512646755,1573008225580669,1),(518975100,2474937538870733,0),(540407700,399098979576233,1),(546326555,716664767735794,1),(551124000,1000603009828358,0),(575413655,2539410870663544,1),(593784455,1155154545461794,1),(600112800,57129362086733,1),(604705500,2116480880435858,1),(615217055,2020342045138294,0),(624402455,193228514145544,0),(636854400,2281569661292858,1),(656551355,986571822152794,0),(665941500,653392478660858,0),(671860355,2145032116394044,0),(717992100,2764279648176983,1),(734832000,1907936190332108,1),(752998055,2483835348536419,1),(765450000,1302501474821483,0),(768307055,1624543876747669,0),(777492455,301868287262419,0),(777697200,908996206164983,0),(780554255,1037998287618169,0),(801986855,768200418902794,0),(811172255,2346042993085669,0),(817295855,2683317625405294,0),(831278700,385450766873108,1),(846382955,1983874020795544,1),(864958500,1573282014851483,1)], checkPathQM_sound (by decide +kernel)⟩
set_option maxRecDepth 4096 in private def q236_1 : { xs : List Point // Path 2900518163668125 (864958500,1573282014851483,1) xs } := ⟨[(867815555,2849061520472044,1),(875674800,1922567074349858,1),(877205700,675338804687483,1),(895576500,715628328587108,0),(922927955,2605686591549919,1),(952015055,2158461957693919,0),(955076855,246292765135294,0),(959874300,541367948793608,1),(961200455,331348426701169,1),(967324055,164185117513294,1),(1010394000,872855738927108,0),(1036214555,1467862394915794,1),(1037950200,996344767464983,1),(1039481100,2271306205340108,1),(1042542900,155178122145983,0),(1073160900,558619289650358,0),(1074691800,320266903002983,0),(1076222700,1343009370124358,1),(1085408100,2435084757777608,0),(1109697755,2614639819083169,1),(1132661255,1956250038284419,1),(1152767700,1910229090066233,0),(1154093855,2821437537960919,1),(1154298600,1924095674172608,1),(1171138500,1067752216327733,0),(1181650055,1627819447796419,1),(1183385700,2187560772193733,1),(1186447500,197542174376483,0),(1196959055,137980549123294,0),(1200225600,1331217314348858,1),(1201756500,1849521839962733,0),(1203082655,2871335403603544,0),(1238293355,2130837975182794,0),(1238498100,542896548616358,1),(1252276200,2181009630096233,1),(1265849555,937219885018294,0),(1281363300,426722962087358,1),(1301265000,1994192894615858,1),(1313307455,240724294352419,0),(1313512200,2861782479728108,1),(1319431055,1839093780440794,1),(1319635800,1656153962384858,1),(1328616455,1399184588593669,0),(1345661100,2144104862946983,1),(1347192000,1149095564038358,1),(1350049055,246620322240169,1),(1353110855,982750322595919,1),(1356172655,583894954559794,0),(1364031900,292752106193483,1),(1397711700,1480583354171858,1),(1400568755,412364217306919,1),(1409958900,834859114761608,0),(1415877755,1823043482301919,0),(1428329700,2640681433937483,1),(1429860600,762905737390733,0),(1446495755,2752759731638794,1),(1446700500,2807080443213983,0),(1448231400,1812071144305358,1),(1463540400,1950736985369108,0),(1474051955,1937470097604919,0),(1475787600,1935560172843233,1),(1492627500,1079216714998358,1),(1509262655,188096786169169,1),(1512529200,1259482308381233,1),(1524776400,487648583594108,0),(1540085400,2517956705310983,1),(1546209000,2447313556359608,0),(1549066055,47356416774544,0),(1556925300,1661613247466108,0),(1559987100,554361047286983,0),(1573560455,2153111858314294,0),(1576827000,2598535753110233,0),(1611832955,2400963401003044,1),(1624284900,1136757579754733,1),(1630203755,2025582958816294,0),(1651636355,1629675604724044,1),(1653372000,2787427016921483,1),(1654902900,1414089261882233,1),(1674804600,1468245369888233,1),(1692970655,722014867115419,1),(1720526855,2428914940619044,1),(1726650455,2766189572938669,1),(1732774055,2725135749127669,1)], checkPathQM_sound (by decide +kernel)⟩
private def q236_2 : { xs : List Point // Path 2900518163668125 (1732774055,2725135749127669,1) xs } := ⟨[(1741959455,771912732758044,0),(1745021255,2895247072259419,1),(1748083055,478639938193294,0),(1757473200,2595369367763108,1),(1768189500,44136263593358,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb236 : Orbit := (2900518163668125,44136263593358,q236_0.1 ++ (q236_1.1 ++ (q236_2.1)))
private lemma orb236_ok : OrbitValid orb236 := ⟨by decide, by decide, Path.trans (q236_0.2) (Path.trans (q236_1.2) (q236_2.2)), by decide +kernel⟩
private def q237_0 : { xs : List Point // Path 2900518163668125 (0,50199510009548,0) xs } := ⟨[(404157600,1044662880410048,0),(573882755,882170065325089,0),(690435900,2232494128388423,0),(757795500,464559247676423,0),(808315200,2039126250810548,0),(825155100,1597142530632548,0),(892514700,2729725813588673,1)], checkPathQM_sound (by decide +kernel)⟩
private def q237_1 : { xs : List Point // Path 2900518163668125 (892514700,2729725813588673,1) xs } := ⟨[(1431391500,188319422565173,1),(1768189500,50199510009548,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb237 : Orbit := (2900518163668125,50199510009548,q237_0.1 ++ (q237_1.1))
private lemma orb237_ok : OrbitValid orb237 := ⟨by decide, by decide, Path.trans (q237_0.2) (q237_1.2), by decide +kernel⟩
private def q238_0 : { xs : List Point // Path 2900518163668125 (0,118549759226798,0) xs } := ⟨[(67359600,1251133042182923,1),(400891055,2005690935046339,0),(757795500,532909496893673,0)], checkPathQM_sound (by decide +kernel)⟩
private def q238_1 : { xs : List Point // Path 2900518163668125 (757795500,532909496893673,0) xs } := ⟨[(1515591000,947269234560548,1),(1633470300,753901356982673,0),(1768189500,118549759226798,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb238 : Orbit := (2900518163668125,118549759226798,q238_0.1 ++ (q238_1.1))
private lemma orb238_ok : OrbitValid orb238 := ⟨by decide, by decide, Path.trans (q238_0.2) (q238_1.2), by decide +kernel⟩
private def q239_0 : { xs : List Point // Path 2900518163668125 (0,128376472373048,0) xs } := ⟨[(202078800,625608157573298,1),(404157600,1122839842773548,0),(757795500,542736210039923,1),(1010394000,2614534898374298,0),(1027233900,2172551178196298,1)], checkPathQM_sound (by decide +kernel)⟩
private def q239_1 : { xs : List Point // Path 2900518163668125 (1027233900,2172551178196298,1) xs } := ⟨[(1319431055,2154729417764464,0),(1431391500,266496384928673,0),(1448231400,2725030828418798,0),(1768189500,128376472373048,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb239 : Orbit := (2900518163668125,128376472373048,q239_0.1 ++ (q239_1.1))
private lemma orb239_ok : OrbitValid orb239 := ⟨by decide, by decide, Path.trans (q239_0.2) (q239_1.2), by decide +kernel⟩
private def q240_0 : { xs : List Point // Path 2900518163668125 (0,299688838222673,0) xs } := ⟨[(286278300,1487520086201048,1),(353637900,2620103369157173,0),(404157600,1294152208623173,0),(420997500,852168488445173,0)], checkPathQM_sound (by decide +kernel)⟩
private def q240_1 : { xs : List Point // Path 2900518163668125 (420997500,852168488445173,0) xs } := ⟨[(1301060255,1604433481574464,0),(1448231400,2896343194268423,1)], checkPathQM_sound (by decide +kernel)⟩
private def q240_2 : { xs : List Point // Path 2900518163668125 (1448231400,2896343194268423,1) xs } := ⟨[(1650310200,493056715800548,1),(1768189500,299688838222673,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb240 : Orbit := (2900518163668125,299688838222673,q240_0.1 ++ (q240_1.1 ++ (q240_2.1)))
private lemma orb240_ok : OrbitValid orb240 := ⟨by decide, by decide, Path.trans (q240_0.2) (Path.trans (q240_1.2) (q240_2.2)), by decide +kernel⟩
private def q241_0 : { xs : List Point // Path 2900518163668125 (0,431257608680798,0) xs } := ⟨[(319958100,735121416303173,0),(471517200,2558304262037423,1),(538876800,790369381325423,0),(875674800,652249468769798,0),(993554100,458881591191923,0)], checkPathQM_sound (by decide +kernel)⟩
private def q241_1 : { xs : List Point // Path 2900518163668125 (993554100,458881591191923,0) xs } := ⟨[(1145113200,2282064436926173,1),(1414551600,1011361241414423,0),(1614894755,1547110988221339,1),(1768189500,431257608680798,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb241 : Orbit := (2900518163668125,431257608680798,q241_0.1 ++ (q241_1.1))
private lemma orb241_ok : OrbitValid orb241 := ⟨by decide, by decide, Path.trans (q241_0.2) (q241_1.2), by decide +kernel⟩
private def q242_0 : { xs : List Point // Path 2900518163668125 (0,442176178843298,0) xs } := ⟨[(474374255,928028060007589,1),(757795500,856535916510173,1),(841995000,1547135479288298,0)], checkPathQM_sound (by decide +kernel)⟩
private def q242_1 : { xs : List Point // Path 2900518163668125 (841995000,1547135479288298,0) xs } := ⟨[(1364031900,2348230972110923,1),(1498751100,1712879374355048,0),(1768189500,442176178843298,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb242 : Orbit := (2900518163668125,442176178843298,q242_0.1 ++ (q242_1.1))
private lemma orb242_ok : OrbitValid orb242 := ⟨by decide, by decide, Path.trans (q242_0.2) (q242_1.2), by decide +kernel⟩
private def q243_0 : { xs : List Point // Path 2900518163668125 (0,461174490926048,0) xs } := ⟨[(84199500,1151774053704173,0),(364149455,1157318033420089,0),(623076300,1510885826348798,1)], checkPathQM_sound (by decide +kernel)⟩
private def q243_1 : { xs : List Point // Path 2900518163668125 (623076300,1510885826348798,1) xs } := ⟨[(1364031900,2367229284193673,1)], checkPathQM_sound (by decide +kernel)⟩
private def q243_2 : { xs : List Point // Path 2900518163668125 (1364031900,2367229284193673,1) xs } := ⟨[(1768189500,461174490926048,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb243 : Orbit := (2900518163668125,461174490926048,q243_0.1 ++ (q243_1.1 ++ (q243_2.1)))
private lemma orb243_ok : OrbitValid orb243 := ⟨by decide, by decide, Path.trans (q243_0.2) (Path.trans (q243_1.2) (q243_2.2)), by decide +kernel⟩
private def q244_0 : { xs : List Point // Path 2900518163668125 (0,561188593614548,0) xs } := ⟨[(134719200,2826355159526798,0),(596846255,1570039985562589,1)], checkPathQM_sound (by decide +kernel)⟩
private def q244_1 : { xs : List Point // Path 2900518163668125 (596846255,1570039985562589,1) xs } := ⟨[(1094593500,837428418725798,0),(1296672300,1334660103926048,0),(1498751100,1831891789126298,0)], checkPathQM_sound (by decide +kernel)⟩
private def q244_2 : { xs : List Point // Path 2900518163668125 (1498751100,1831891789126298,0) xs } := ⟨[(1650310200,754556471192423,0),(1768189500,561188593614548,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb244 : Orbit := (2900518163668125,561188593614548,q244_0.1 ++ (q244_1.1 ++ (q244_2.1)))
private lemma orb244_ok : OrbitValid orb244 := ⟨by decide, by decide, Path.trans (q244_0.2) (Path.trans (q244_1.2) (q244_2.2)), by decide +kernel⟩
private def q245_0 : { xs : List Point // Path 2900518163668125 (0,796811337721298,0) xs } := ⟨[(151559100,2619994183455548,1),(218918700,852059302743548,0),(420997500,1349290987943798,0),(757795500,1211171075388173,0),(774430655,584093099888839,0)], checkPathQM_sound (by decide +kernel)⟩
private def q245_1 : { xs : List Point // Path 2900518163668125 (774430655,584093099888839,0) xs } := ⟨[(1246152600,2896234008566798,0),(1498751100,2067514533233048,1),(1515591000,1625530813055048,1),(1633470300,1432162935477173,0),(1700829900,2564746218433298,1),(1768189500,796811337721298,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb245 : Orbit := (2900518163668125,796811337721298,q245_0.1 ++ (q245_1.1))
private lemma orb245_ok : OrbitValid orb245 := ⟨by decide, by decide, Path.trans (q245_0.2) (q245_1.2), by decide +kernel⟩
private def q246_0 : { xs : List Point // Path 3287253918823875 (0,89649384439502,0) xs } := ⟨[(10206000,1126003669030127,1),(12247200,189881858531252,0),(18370800,2383859346984002,1),(24494400,1004734749758627,0),(30413255,2429688830174686,1),(65318400,290733051598877,0),(66134255,1303620294082186,0),(81648000,2663520324079502,0),(101855255,1606792592260936,0),(102060000,3164063975562377,1),(104101200,941625414219377,1),(132678000,1699556159666252,0),(134514455,393484680570061,1),(136760400,2257021956929627,1),(149007600,785089513323002,0),(151048800,1564056703949627,1),(153090000,1914251644294877,0),(192893400,2883165560515127,1),(196975800,867997856090252,0),(201058200,1282539569926502,0),(211264200,603804853391627,1),(217387800,2654858258417252,0),(232492055,2899296532863811,0),(330469655,402765465208186,0),(392726255,1176164185051936,1),(425385455,677476690496686,0),(667267655,2281196275964686,1),(732586055,140428619437186,1),(797904455,2859079799431936,1),(882614255,127435520943811,0),(947932655,559301366104561,1),(961200455,1223186827218436,0),(983653655,2005866331700311,0)], checkPathQM_sound (by decide +kernel)⟩
private def q246_1 : { xs : List Point // Path 3287253918823875 (983653655,2005866331700311,0) xs } := ⟨[(1059178055,1013441094396811,1),(1117352255,3099761481047311,0),(1143887855,2712443402149561,0),(1176547055,1784983657312936,0),(1178793000,89649384439502,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb246 : Orbit := (3287253918823875,89649384439502,q246_0.1 ++ (q246_1.1))
private lemma orb246_ok : OrbitValid orb246 := ⟨by decide, by decide, Path.trans (q246_0.2) (q246_1.2), by decide +kernel⟩
set_option maxRecDepth 4096 in private def q247_0 : { xs : List Point // Path 3287253918823875 (0,221560270096052,0) xs } := ⟨[(8164800,621871447487177,0),(25310255,2817996859433836,1),(26535600,2916081410031677,0),(46947600,843991559826302,0),(48988800,1194186500171552,1),(51030000,2544850024506677,1),(53071200,465335546590802,1),(57153600,1308649510708427,1),(59194800,1087148117345177,0),(63277200,1501689831181427,1),(68175455,2610107283539836,1),(71442000,2759545509135302,0),(90628655,105532869197836,1),(91854000,687455658929927,0),(95936400,2388314123610302,0),(102060000,1152113609812052,0),(110224800,409032119786177,0),(112266000,1473847477267052,0),(123287855,1893630709476586,0),(154110600,934943249279927,0),(160234200,1556755820034302,0),(164316600,1971297533870552,1),(174522600,1292562817335677,0),(184728600,327979933946552,0),(188606255,1325027970647461,1),(196975800,2857921826299427,0),(203099400,1621721312501177,1),(219429000,1136026916439302,1),(221470200,2343766357347302,1),(227593800,2965578928101677,0),(319243055,2617531911250336,0),(329449055,2193709412775961,1),(354964055,1491463375157836,0),(362108255,1409173751366461,1),(460085855,484807601409211,1),(463147655,350643299086,0),(485600855,783030147780961,1),(561125255,2363238412165711,0),(626443655,1794635673336586,0),(645835055,1346683134803086,0),(711153455,2350245313672336,1),(779533655,582565199597461,0),(789739655,158742701123086,1),(809131055,2140499580850711,1),(939767855,2146686770609461,1),(953035655,95014646607961,1)], checkPathQM_sound (by decide +kernel)⟩
private def q247_1 : { xs : List Point // Path 3287253918823875 (953035655,95014646607961,1) xs } := ⟨[(972427055,1647999276054211,0),(1106125655,2598970341974086,1),(1138784855,3243675514835836,0),(1148990855,2819853016361461,0),(1171444055,315278602019461,1),(1178793000,221560270096052,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb247 : Orbit := (3287253918823875,221560270096052,q247_0.1 ++ (q247_1.1))
private lemma orb247_ok : OrbitValid orb247 := ⟨by decide, by decide, Path.trans (q247_0.2) (q247_1.2), by decide +kernel⟩
private def q248_0 : { xs : List Point // Path 3287253918823875 (0,259425871419602,0) xs } := ⟨[(4082400,816891668682977,1),(6123600,2310479276445227,0),(24289655,456099040928611,1),(56948855,3244665465197236,0),(89812800,3233607988450727,1),(126554400,2819684993590352,1),(171460800,2663149092693977,1),(173502000,440710531350977,1),(233717400,2196016265908352,1),(484580255,1708386248099611,1),(817295855,1755408890266111,0),(882614255,2187274735426861,0),(915273455,1545663157444486,0),(1020395255,1396551884258611,0)], checkPathQM_sound (by decide +kernel)⟩
private def q248_1 : { xs : List Point // Path 3287253918823875 (1020395255,1396551884258611,0) xs } := ⟨[(1075507655,2538088394747986,1),(1178793000,259425871419602,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb248 : Orbit := (3287253918823875,259425871419602,q248_0.1 ++ (q248_1.1))
private lemma orb248_ok : OrbitValid orb248 := ⟨by decide, by decide, Path.trans (q248_0.2) (q248_1.2), by decide +kernel⟩
private def q249_0 : { xs : List Point // Path 3287253918823875 (0,286278274972577,0) xs } := ⟨[(26535600,1122786330355577,0),(36741600,2159140614946202,0),(46947600,1480405898411327,1),(69400800,3045764907375077,0),(86546255,2860564724974036,1),(89608055,1661487349728286,1),(89812800,3260460392003702,1),(102060000,359287114125827,0),(120430800,1653028492680452,1),(132678000,2753729550762077,1),(151048800,2475306011618327,1),(155131200,1031834640901952,0),(159213600,2732693105582327,0),(223511400,1901134802006327,0),(225552600,2394253825778702,0),(282501455,1440604675340911,0),(448859255,1035343746142786,1),(517239455,2554917550891786,0),(557042855,1831016349118036,1),(576434255,2240608311147286,0),(589702055,188936187145786,1),(641752655,814461071755411,1),(707071055,1818023250624661,0),(775451255,50343136549786,0),(941809055,1503095291904286,0),(971406455,345472088042161,0)], checkPathQM_sound (by decide +kernel)⟩
private def q249_1 : { xs : List Point // Path 3287253918823875 (971406455,345472088042161,0) xs } := ⟨[(1105105055,10126403117911,1),(1178793000,286278274972577,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb249 : Orbit := (3287253918823875,286278274972577,q249_0.1 ++ (q249_1.1))
private lemma orb249_ok : OrbitValid orb249 := ⟨by decide, by decide, Path.trans (q249_0.2) (q249_1.2), by decide +kernel⟩
private def q250_0 : { xs : List Point // Path 3287253918823875 (0,1120806429632777,0) xs } := ⟨[(10206000,1442540297087777,0),(12247200,2221507487714402,1),(18370800,1842851474478902,0),(22453200,2686165438596527,0),(59194800,2415166527163277,1),(67359600,2529629537700152,1),(100018800,1129468495295027,0),(108183600,1529779672686152,0),(137781000,1319415220888652,1),(158193000,2534579289507152,1),(166357800,1505649632627027,1),(168399000,2999237240389277,0),(174522600,3192277560862277,0),(176563800,2256155750363402,1),(203099400,2378043388610777,1),(217387800,3114318969902027,0),(319243055,1722369296954386,1),(374355455,3149753974298011,1),(452941655,958251361748761,0),(504992255,11611328660011,0),(547857455,2662203421308511,1),(606031655,1890042139416511,0),(769327655,1397541834620011,1),(779533655,2974656504125386,0),(801986855,470082089783386,1),(899964455,689108607243136,0),(910170455,1122830609331511,1),(942829655,481219031349136,1),(965282855,1263898535831011,1)], checkPathQM_sound (by decide +kernel)⟩
private def q250_1 : { xs : List Point // Path 3287253918823875 (965282855,1263898535831011,1) xs } := ⟨[(1027539455,2180221339101886,1),(1040807255,1700714132798761,0),(1073466455,487406221107886,1),(1158176255,1471788111725011,1),(1178793000,1120806429632777,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb250 : Orbit := (3287253918823875,1120806429632777,q250_0.1 ++ (q250_1.1))
private lemma orb250_ok : OrbitValid orb250 := ⟨by decide, by decide, Path.trans (q250_0.2) (q250_1.2), by decide +kernel⟩
private def q251_0 : { xs : List Point // Path 3792985290950625 (0,22623683249458,0) xs } := ⟨[(15104255,70474253063594,1),(79402055,3107860893168719,0),(82668600,857465956774333,0),(140842800,58461790082833,1),(143699855,3506649070003844,1),(165337200,2846695057979833,1),(171460800,1399892123547208,0),(207997655,1926488399386469,1),(254129400,3554033628707083,0),(260253000,3096705118000708,1),(272295455,2655101384130344,0),(293932800,2807715762499708,0),(330674400,558481910124583,0),(336593255,3218801964919844,0),(342921600,2117510948027458,0),(400891055,814079274530594,1),(447022800,1269247232102833,1),(453146400,1471568337213958,0),(465188855,1872517067183219,0),(465393600,3195509779071208,0),(489888000,1531108140200083,0),(517444200,380148063770458,1),(529486655,787093608428969,1),(578680200,94585459520458,1),(593784455,2835005824807844,0),(642978000,1147026437483833,0),(649101600,3328296390047458,1),(658082255,595195538372969,0),(661348800,2743464176543458,0),(682781400,3039307034546458,1),(707275800,1539817799629708,0),(744017400,280058370980833,0),(786677855,73472660408219,1),(796068000,1587506754539458,1),(802191600,305616224061208,0),(850975655,472260837243344,1),(915273455,2685085457576594,0),(936910800,2942644093007833,0),(973652400,3496921107857083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q251_1 : { xs : List Point // Path 3792985290950625 (973652400,3496921107857083,1) xs } := ⟨[(979571255,3413698442320469,0),(979776000,2050118173424458,1),(1025703000,351734584647583,1),(1043869055,184413732159344,0),(1108166855,1572676332720719,1),(1120618800,3075430703984083,0),(1172464655,2631114125373344,0),(1197163800,3048302256580333,0),(1236762455,1545690666619094,0),(1292079600,1319363469148708,1),(1304326800,1724005679370958,1),(1322697600,1341494570978083,1),(1350253800,2664220553864083,1),(1365358055,1353792596563094,0),(1380871800,3346001271510958,0),(1386995400,744811509397708,0),(1399242600,1314366123574333,1),(1426798800,163406047144708,0),(1429655855,1587668369443844,1),(1451293200,1797252487361083,0),(1493953655,832069718598344,0),(1521714600,3381839378344333,0),(1558251455,1230857895433469,0),(1610506800,955842273938458,1),(1622549255,3443682515766719,0),(1622754000,2514871311841333,0),(1686847055,379310209559969,1),(1717669800,456107716500958,1),(1751349600,167118360999958,0),(1800338400,1290949990025833,1),(1812585600,3014891431883083,1),(1815442655,2331273390910844,1),(1834018200,1001960634524833,0),(1879740455,3389711183563469,0),(1922810400,1544386801297708,0),(1928934000,3725656753861333,0),(1944038255,2304287724809219,0)], checkPathQM_sound (by decide +kernel)⟩
private def q251_2 : { xs : List Point // Path 3792985290950625 (1944038255,2304287724809219,0) xs } := ⟨[(1984046400,2413211024728333,0),(1999355400,2836557585528958,1),(2023849800,677418734794708,0),(2042220600,2273856473854333,1),(2072633855,2112389654753219,1),(2201229455,1590666776788469,1),(2265527255,1989454953623594,0),(2265732000,835763198851333,0),(2314720800,640295596242208,1),(2385142200,1895057679316708,0),(2394122855,1137907267750094,0),(2458420655,1701607848539594,0),(2480058000,2309980143291958,0),(2507614200,2808144106406083,0),(2587016255,355322950802969,1),(2627024400,239365699875208,1),(2672951400,849755766459583,0),(2715611855,1317811708427594,0),(2728063800,3165382924322833,1),(2743372800,785218617899083,1),(2779909655,2870986712943344,1),(2798485200,1616634140172958,1),(2826041400,2774447719104583,0),(2832165000,1327644784671958,0),(2844207455,3104862485824094,1),(2887277400,3313447134626458,1),(2902586400,2912231675655208,0),(2933204400,460676718168958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q251_3 : { xs : List Point // Path 3792985290950625 (2933204400,460676718168958,1) xs } := ⟨[(2957698800,775223926750333,1),(2969946000,2334252964653208,0),(3003625800,2045263609152208,0),(3009749400,1752847502400208,0),(3034243800,3386693942616583,0),(3037100855,1167891341196344,0),(3092418000,3412251795696958,0),(3098541600,3779485304762458,1),(3101398655,1896504325940219,0),(3110788800,885879435897208,1),(3116912400,1747850156825833,1),(3129159600,173543519595583,0),(3217951800,880882090322833,0),(3229994255,55482216340469,1),(3294292055,1113920008993094,0),(3328176600,1389326307189958,1),(3340423800,2948355345092833,0),(3358589855,28496550238844,0),(3371041800,496800387606583,0),(3422887655,2076408766617719,1),(3481266600,1499981816336833,0),(3487185455,3629583771133469,0),(3511884600,1522112918166208,1),(3536379000,22623683249458,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb251 : Orbit := (3792985290950625,22623683249458,q251_0.1 ++ (q251_1.1 ++ (q251_2.1 ++ (q251_3.1))))
private lemma orb251_ok : OrbitValid orb251 := ⟨by decide, by decide, Path.trans (q251_0.2) (Path.trans (q251_1.2) (Path.trans (q251_2.2) (q251_3.2))), by decide +kernel⟩
private def orb252 : Orbit := (5478756531373125,40443213172654,[(11226600,2701553528411029,0),(17145455,1041277689525947,0),(33679800,2545017627514654,1),(39598655,3702388004764322,0),(101039400,2075409924825529,0),(123492600,1918874023929154,0),(151864655,571669986836822,1),(179625600,4266912537374779,0),(207997655,4485067509246197,0),(230450855,1667421293111447,1),(291891600,3484233032892904,0),(297810455,4171995707453447,0),(314344800,3327697131996529,0),(320263655,1354349491318697,0),(331490255,5424282914624447,0),(392931000,40443213172654,1)])
private def orb253 : Orbit := (5478756531373125,58386063473029,[(41639855,5371691801675072,0),(86546255,5215155900778697,1),(134719200,4597927189467904,1),(198812255,2084437882851197,0),(246985200,3815247684986029,0),(291891600,3502175883193279,0),(333531455,1614830180162072,1),(359251200,3032568180504154,0),(367211255,2867117387333072,0),(392931000,58386063473029,0)])
private def orb254 : Orbit := (5478756531373125,77566351725154,[(11226600,2738676666963529,1),(44906400,5243251081305529,0),(87566855,2898672055102697,1),(121246655,4150959262273697,0),(132473255,2742136154206322,0),(143699855,1333313046138947,0),(166153055,3994423361377322,1),(177379655,2585600253309947,0),(179625600,4304035675927279,1),(233512655,1020241244346197,0),(244739255,5090174667651947,0),(246985200,3834427973238154,1),(255965855,3681351559584572,0),(269438400,3677892072341779,1),(278419055,863705343449822,1),(280665000,860245856207029,0),(291891600,3521356171445404,1),(345778655,3368279757791822,1),(348024600,390638153517904,0),(359251200,3051748468756279,0),(381704400,2895212567859904,1),(392931000,77566351725154,1)])
private def orb255 : Orbit := (5478756531373125,453747489057154,[(80422655,670046304000947,1),(102875855,3331156619239322,1),(134719200,4993288615052029,1),(181462055,4426907925513947,1),(190852200,1862570597124529,0),(202078800,4523680912362904,1),(271274855,4113836123721197,0),(282501455,2705013015653822,1),(291891600,3897537308777404,0),(338634455,1139654006690072,1),(370477800,610283389953529,1),(392931000,453747489057154,1)])
private def orb256 : Orbit := (5478756531373125,587390787846154,[(15104255,2632004176500572,1),(134719200,5126931913841029,0),(149823455,2162396473811447,0),(157172400,4970396012944654,0),(190852200,1996213895913529,1),(194729855,2005860572915072,0),(213305400,1839677995017154,0),(224532000,4500788310255529,1),(269438400,4187716508462779,1),(273316055,3101611879189697,1),(318222455,2945075978293322,0),(329449055,1536252870225947,0),(348024600,900462589638904,1),(351902255,4197363185464322,0),(385582055,5449650392635322,0),(392931000,587390787846154,0)])
private def orb257 : Orbit := (5478756531373125,865195608014029,[(123492600,2743626418770529,1),(150844055,1642672534076447,1),(179625600,5091664932216154,1),(206977055,77313525112697,0),(330469655,1016528930490947,1),(352922855,3677639245729322,1),(370477800,1021731508910404,0),(392931000,865195608014029,0)])
private def orb258 : Orbit := (5478756531373125,972233990840404,[(34495655,672521179904447,1),(79402055,515985279008072,0),(123492600,2850664801596904,0),(124308455,359449378111697,0),(168399000,2537592999804154,1),(213305400,2224521198011404,1),(247801055,1298664783489947,0),(258211800,1911449396218654,0),(259027655,5368598206795697,0),(270254255,3959775098728322,1),(281480855,2550951990660947,0),(303934055,5212062305899322,0),(336798000,4102952008767904,0),(359251200,3946416107871529,0),(370477800,1128769891736779,0),(381704400,3789880206975154,1),(382520255,829057080800822,0),(392931000,972233990840404,1)])
private def orb259 : Orbit := (5478756531373125,1080509811618529,[(18166055,3999373113184322,0),(51845855,5251660320355322,0),(85525655,1025190996153197,0),(119205455,2277478203324197,0),(141658655,4938588518562572,0),(164111855,2120942302427822,1),(190852200,2489332919685904,0),(213305400,2332797018789529,1),(235758600,2176261117893154,1),(269438400,4680835532235154,0),(303118200,1706653415204029,0),(336798000,4211227829546029,0),(354964055,85975590774947,1),(366190655,4155909014080697,1),(381704400,3898156027753279,1),(392931000,1080509811618529,1)])
private def orb260 : Orbit := (5478756531373125,1083603406497904,[(43681055,4686151176405572,0),(77360855,459681852203447,0),(144720455,2964256266545447,1),(157172400,5466608631596404,1),(167173655,146610050410697,1),(200853455,1398897257581697,0),(202078800,5153536829803654,0),(234533255,2651184464752697,1),(235758600,2179354712772529,1),(269438400,4683929127114529,1),(279439655,2494648563856322,1),(291891600,4527393226218154,0),(359251200,4057785523529029,0),(392931000,1083603406497904,0)])
private def orb261 : Orbit := (5478756531373125,1245707778177154,[(11021855,2498979596687447,0),(56133000,3593746291622779,0),(100834655,2185907794894697,1),(145945800,2967602688037279,0),(156967655,620548785930947,1),(168399000,2811066787140904,1),(213305400,2497994985348154,1),(235553855,1716300092205572,1),(246985200,5002569399690154,0),(258007055,4377410407443947,0),(258211800,2184923183555404,1),(269233655,2968587299376572,0),(280665000,2028387282659029,0),(291686855,150941083241822,0),(291891600,4689497597897404,0),(302913455,4220874506547572,0),(314344800,4532961697001029,1),(336593255,5473161713718572,0),(381499655,5316625812822197,1),(392931000,1245707778177154,0)])
private def orb262 : Orbit := (5478756531373125,1636738170930154,[(25310255,2049170901226322,0),(33679800,4141312585272154,0),(56133000,3984776684375779,1),(58990055,3301458108397322,1),(168399000,3202097179893904,1),(249842255,1266491396744447,0),(359251200,4610920287961279,1),(362108255,3614529910190072,1),(384561455,796883694055322,1),(392931000,1636738170930154,1)])
private def q263_0 : { xs : List Point // Path 9861761756471625 (0,9465672430817,0) xs } := ⟨[(128595600,9286537996700567,0),(174317855,5301791090935231,0),(321489000,6908800972412942,1),(333531455,9782553914221981,0),(385786800,399258627232067,1),(450084600,2465161287678692,0),(514382400,1100885945874317,1),(786677855,2614075859734231,0),(945891455,2378343929925856,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_1 : { xs : List Point // Path 9861761756471625 (945891455,2378343929925856,0) xs } := ⟨[(1264318655,2764424570871856,1),(1423532255,5101326142751731,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_2 : { xs : List Point // Path 9861761756471625 (1423532255,5101326142751731,0) xs } := ⟨[(2293083455,1439128524547606,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_3 : { xs : List Point // Path 9861761756471625 (2293083455,1439128524547606,0) xs } := ⟨[(3037100855,5771398793624356,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_4 : { xs : List Point // Path 9861761756471625 (3037100855,5771398793624356,0) xs } := ⟨[(3536379000,9465672430817,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb263 : Orbit := (9861761756471625,9465672430817,q263_0.1 ++ (q263_1.1 ++ (q263_2.1 ++ (q263_3.1 ++ (q263_4.1)))))
private lemma orb263_ok : OrbitValid orb263 := ⟨by decide, by decide, Path.trans (q263_0.2) (Path.trans (q263_1.2) (Path.trans (q263_2.2) (Path.trans (q263_3.2) (q263_4.2)))), by decide +kernel⟩
private def q264_0 : { xs : List Point // Path 9861761756471625 (0,173178713447342,0) xs } := ⟨[(64297800,3954170375019467,1),(128595600,3876211784059217,0),(192893400,3369480942817592,0),(257191200,5006611352982842,0),(321489000,5786197262585342,1),(333531455,9533086423149181,0),(385786800,991743918529967,1),(492745055,3723315239682931,0),(578680200,5045590648462967,0),(581537255,829566589515556,1),(642978000,1108681804970342,1)], checkPathQM_sound (by decide +kernel)⟩
private def q264_1 : { xs : List Point // Path 9861761756471625 (642978000,1108681804970342,1) xs } := ⟨[(1236762455,2481546255101806,0),(1325554655,6876925859717806,1),(1414346855,124226957018056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q264_2 : { xs : List Point // Path 9861761756471625 (1414346855,124226957018056,0) xs } := ⟨[(1751144855,4820303983909306,0),(1928729255,9752112940608931,1),(2176735055,7480176861195931,0)], checkPathQM_sound (by decide +kernel)⟩
private def q264_3 : { xs : List Point // Path 9861761756471625 (2176735055,7480176861195931,0) xs } := ⟨[(2902381655,7073678494046056,1),(3098336855,3881088578531056,1),(3150387455,7803148166602681,1),(3168758255,8682966550296931,0)], checkPathQM_sound (by decide +kernel)⟩
private def q264_4 : { xs : List Point // Path 9861761756471625 (3168758255,8682966550296931,0) xs } := ⟨[(3487185455,2637463437022306,1),(3536379000,173178713447342,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb264 : Orbit := (9861761756471625,173178713447342,q264_0.1 ++ (q264_1.1 ++ (q264_2.1 ++ (q264_3.1 ++ (q264_4.1)))))
private lemma orb264_ok : OrbitValid orb264 := ⟨by decide, by decide, Path.trans (q264_0.2) (Path.trans (q264_1.2) (Path.trans (q264_2.2) (Path.trans (q264_3.2) (q264_4.2)))), by decide +kernel⟩
private def q265_0 : { xs : List Point // Path 9861761756471625 (0,492808936384367,0) xs } := ⟨[(64297800,8990295351051617,0),(128595600,5053386507558992,0),(192893400,4117883416035992,1),(229430255,6428849577389131,0),(257191200,7898875077608117,0),(321489000,7820916486647867,0),(385786800,7314185645406242,0),(450084600,8951316055571492,0),(514382400,9730901965173992,1),(578680200,4936448621118617,1),(593784455,2582892423350131,1),(823419455,5862721714463506,0),(912211655,396339562607881,0),(1001003855,3505402416379756,0)], checkPathQM_sound (by decide +kernel)⟩
private def q265_1 : { xs : List Point // Path 9861761756471625 (1001003855,3505402416379756,0) xs } := ⟨[(1089796055,1469198266775131,0),(1108166855,1062699899625256,1),(1337801855,8201479443271006,0),(1533757055,7152750779162881,0),(1604178455,6809361747552256,1),(1674599855,3035794713690631,0),(1833813455,227429282194006,1)], checkPathQM_sound (by decide +kernel)⟩
private def q265_2 : { xs : List Point // Path 9861761756471625 (1833813455,227429282194006,1) xs } := ⟨[(2170611455,4923506309085256,1),(2188982255,2801918940809881,0),(2366566655,6018638896384006,0),(2455358855,123484494247006,0),(2525780255,7497995967701131,0),(2614572455,1174069315282756,0),(2684993855,7262264037892756,1),(2844207455,4453898606396131,0),(2862578255,2332311238120756,1)], checkPathQM_sound (by decide +kernel)⟩
private def q265_3 : { xs : List Point // Path 9861761756471625 (2862578255,2332311238120756,1) xs } := ⟨[(2932999655,8849278211012131,1),(3040162655,5549031193694881,0),(3128954855,9515638548029506,1),(3217747055,1047850644204256,1),(3358589855,6792656335203631,1),(3536379000,492808936384367,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb265 : Orbit := (9861761756471625,492808936384367,q265_0.1 ++ (q265_1.1 ++ (q265_2.1 ++ (q265_3.1))))
private lemma orb265_ok : OrbitValid orb265 := ⟨by decide, by decide, Path.trans (q265_0.2) (Path.trans (q265_1.2) (Path.trans (q265_2.2) (q265_3.2))), by decide +kernel⟩
private def q266_0 : { xs : List Point // Path 9861761756471625 (0,1903859432764892,0) xs } := ⟨[(64093055,1730173930799206,1),(128595600,3034259001688517,0),(134514455,3959418400876831,1),(192893400,3813844911291017,1),(257191200,8881153323707267,0),(321489000,2371610978526392,1),(385786800,4437513638973017,0),(450084600,3073238297168642,0),(514382400,8998091210147642,1),(642978000,1981818023725142,1),(958138655,1956625075969456,0),(994880255,8003984346171706,0)], checkPathQM_sound (by decide +kernel)⟩
private def q266_1 : { xs : List Point // Path 9861761756471625 (994880255,8003984346171706,0) xs } := ⟨[(1065301655,6803050813998331,0),(1135723055,5173345031543581,0),(1154093855,6053163415237831,0),(1224515255,9139952385878206,0),(1509262655,3911158320758581,1),(1809319055,4703737328854456,1)], checkPathQM_sound (by decide +kernel)⟩
private def q266_2 : { xs : List Point // Path 9861761756471625 (1809319055,4703737328854456,1) xs } := ⟨[(2234909255,3504659953608706,1),(2253280055,2669389336177456,0),(2323701455,4898633806255081,1),(2482915055,4234129626165331,1),(2571707255,8200736980499956,0)], checkPathQM_sound (by decide +kernel)⟩
private def q266_3 : { xs : List Point // Path 9861761756471625 (2571707255,8200736980499956,0) xs } := ⟨[(3245303255,7731129277810831,0),(3315724655,5243878994793331,0),(3536379000,1903859432764892,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb266 : Orbit := (9861761756471625,1903859432764892,q266_0.1 ++ (q266_1.1 ++ (q266_2.1 ++ (q266_3.1))))
private lemma orb266_ok : OrbitValid orb266 := ⟨by decide, by decide, Path.trans (q266_0.2) (Path.trans (q266_1.2) (Path.trans (q266_2.2) (q266_3.2))), by decide +kernel⟩
private def q267_0 : { xs : List Point // Path 9861761756471625 (0,2145531064741667,0) xs } := ⟨[(64297800,5926522726313792,1),(82463855,3140110733023156,1),(192893400,5341833294111917,0),(257191200,6978963704277167,1),(321489000,7758549613879667,0),(330469655,6870986157549406,1),(385786800,2964096269824292,1),(450084600,6316315681115042,1),(489683255,6206481977459656,0),(514382400,8382218341561667,0),(535610255,8406027936695281,1),(578680200,7017942999757292,0),(642978000,3081034156264667,1),(854037455,6219475075953031,1),(924458855,5018541543779656,0),(942829655,9328537929724906,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_1 : { xs : List Point // Path 9861761756471625 (942829655,9328537929724906,0) xs } := ⟨[(1420470455,2189758386079156,0),(1438841255,1354487768647906,0),(1457212055,9094662156844156,0),(1527633455,5749867373263906,1),(1686847055,3799046442330031,1),(1934852855,9245010867981781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_2 : { xs : List Point // Path 9861761756471625 (1934852855,9245010867981781,0) xs } := ⟨[(2290021655,8389322524346656,1),(2856454655,2644516833347281,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_3 : { xs : List Point // Path 9861761756471625 (2856454655,2644516833347281,0) xs } := ⟨[(3034039055,2859831036951781,1),(3193252655,7340593860238531,0),(3300415655,2754030092077156,0),(3478000055,7685839048776781,0),(3536379000,2145531064741667,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb267 : Orbit := (9861761756471625,2145531064741667,q267_0.1 ++ (q267_1.1 ++ (q267_2.1 ++ (q267_3.1))))
private lemma orb267_ok : OrbitValid orb267 := ⟨by decide, by decide, Path.trans (q267_0.2) (Path.trans (q267_1.2) (Path.trans (q267_2.2) (q267_3.2))), by decide +kernel⟩
set_option maxRecDepth 4096 in private def q268_0 : { xs : List Point // Path 16436269594119375 (0,8504273210987,0) xs } := ⟨[(815855,4002912652685041,1),(3877655,2525411738295541,1),(18370800,11772826880498237,1),(37762200,3387328600464362,1),(45722255,14490818012742166,1),(47968200,11987522365126862,0),(51845855,2960371178335666,0),(76545000,7340324137329737,0),(79402055,1811410040135791,0),(92874600,90793897002362,1),(93690455,7064952864290416,1),(94915800,4097617984768862,1),(96752255,13448276538392791,1),(115327800,10578699257059487,1),(131452655,13139535769431166,1),(139617455,4197190411109791,1),(142679255,3434309913855916,0),(150028200,6518046618391862,1),(160234200,15118240383054362,1),(172481400,569682384329612,0),(173297255,7954052032622791,0),(177379655,8127912064843666,0),(186565055,1551548070268291,1),(191872800,7191212864143862,0),(201058200,3068688327888737,1),(218203655,2005687798560541,0),(225347855,7133630670612541,1),(252088200,11767877128691237,1),(260048255,11112612404464666,1),(265151255,15796315051838416,0),(269233655,8109350495567416,0),(274541400,5819512894628987,0),(304954655,5164248170402416,1),(309037055,1050385699809541,1),(311078255,5782348427301541,1),(316181255,11895291908946541,0),(320263655,7781429438353666,1),(323530200,7653395939122487,0),(329653800,8239941528251987,1),(338839200,5546657826268112,1),(349861055,15652153530459541,1),(353943455,11538291059866666,1),(357005255,770724722714041,0),(386807400,8950230912556487,0),(393951600,2964743539941737,0),(394767455,9703789296397291,1),(398849855,5589926825804416,0),(407014655,10225369393059916,1),(415384200,5017653101894987,0),(428652000,14625740078257862,0),(438858000,7504284665936612,0),(441715055,2055804035606416,1),(458044655,12041309587253041,0),(458249400,4835749722987737,1),(459065255,10119568448185291,1),(467434800,7859429358088862,1),(476620200,1593043570426862,0),(493765655,11240068513494916,1),(497848055,2838483540088291,0),(502135200,2369535885149987,0),(505197000,14096735353884737,0),(508258800,5099942725686362,1),(511320600,6822456354522362,1),(528670800,147097323806987,0),(531732600,4013472204049862,1),(533773800,874092120460112,1),(536630855,9849806974703791,0),(537856200,12460842381671237,0),(543775055,16406990681027041,1),(546836855,15644110183773166,0),(548878055,14659109574180166,1),(553165200,9639483851681237,0),(556227000,11361997480517237,1),(563371200,11808093862123112,1),(566433000,10672125822416612,1),(575618400,3691119617618987,0),(578680200,5413633246454987,0),(584599055,8855525580472666,0),(585619655,9077645692811791,1),(589702055,4963783222218916,0),(602154000,5041783141954112,1),(621545400,13092554456039612,1),(627464255,12467606961630916,1),(628484855,9831245405427541,0),(629505455,2907161346410416,1),(639916200,11279089137749987,1),(662369400,5330724903687737,0),(668288255,2772280609669666,0),(673391255,3882881171365291,1),(675637200,14938811880050612,0),(681556055,14235287075705791,0),(688905000,11683731347972237,0),(712174055,2318759600353291,0),(719318255,7446702472405291,0),(728503655,7301922232050541,0),(729729000,3921901795620362,1),(742996800,13529988771983237,1),(758305800,7135528156315112,0),(761162855,12980524992631291,0),(766265855,11947264302920041,1),(770348255,6404160998055916,0),(774430655,15153466035904291,1),(775451255,8229381976887166,1),(777697200,15900919887536237,0),(790965000,497292264152237,1),(803007455,1363457501602291,1),(806069255,7032160758569041,0),(809335800,7973892368625737,0),(810356400,12121165663915862,0),(816275255,12826463967638416,1),(819337055,9205101801842041,1),(822398855,12729943807401916,0),(822603600,4004191419411737,1)], checkPathQM_sound (by decide +kernel)⟩
set_option maxRecDepth 4096 in private def q268_1 : { xs : List Point // Path 16436269594119375 (822603600,4004191419411737,1) xs } := ⟨[(829747800,877185715339487,1),(834850800,5891903014806362,1),(841995000,7052619813547862,1),(845056800,14492096779468862,0),(855058055,6259999476677041,1),(858119855,7640980230830041,1),(863222855,5893099123983166,1),(864243455,3256737567779791,1),(865264055,12768923102882041,1),(870571800,10266246174242612,1),(874654200,5416726841334362,1),(897107400,15904632201391487,1),(903026255,1692615996767791,0),(906292800,10352866830865112,1),(907108655,1866476028988666,1),(910170455,6820558868819791,0),(942829655,1065234955230541,0),(950178600,11459755078705487,0),(954056255,7796278693774666,1),(973652400,8944043722797737,0),(997942055,4484276015915791,0),(999983255,11360099994814666,0),(1003045055,9882599080425166,1),(1004065655,12963200861306791,0),(1005291000,7448599958107862,0),(1012435200,7894696339713737,0),(1015497000,6758728300007237,0),(1017538200,10050931970638112,0),(1024682400,16213991689328987,1),(1029580655,9226138247021791,1),(1040807255,15957181985565916,1),(1041012000,7535220614730362,0),(1075712400,5618429227469612,0),(1079590055,9390717494604541,1),(1081836000,6204974816599112,1),(1088980200,7365691615340612,0),(1091837255,9912297591267166,1),(1104289200,256610582536862,0),(1114495200,8856804347199362,1),(1120414055,14702419902491416,1),(1122455255,10144317207220291,0),(1123475855,3220233148203166,1),(1127558255,4823334014695291,0),(1130824800,178033272600737,1),(1133886600,11905232741335487,0),(1136948400,2908440113137112,0),(1138784855,11554377753239416,0),(1140010200,4630953741973112,1),(1152257400,7233285754503362,1),(1156339800,5956868507273237,1),(1158381000,2102868006547862,1),(1168382255,13708138508260291,1),(1174710600,1284921520441112,0),(1175731200,4717574398595612,1),(1178793000,8504273210987,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb268 : Orbit := (16436269594119375,8504273210987,q268_0.1 ++ (q268_1.1))
private lemma orb268_ok : OrbitValid orb268 := ⟨by decide, by decide, Path.trans (q268_0.2) (q268_1.2), by decide +kernel⟩
private def q269_0 : { xs : List Point // Path 49308808782358125 (0,1,0) xs } := ⟨[(309037055,34986863643369593,0),(315160655,26938567205187593,1),(333531455,28520012907524093,0),(364149455,39731200750379093,1),(400891055,6448450881135218,1),(462127055,22439242812624593,0),(474374255,42788291210177468,0),(517239455,10032689908379093,1),(535610255,11614135610715593,1),(596846255,27604927542204968,1),(615217055,31330234495948343,1),(621340655,1843325543697593,1),(743812655,3810851886980093,1),(749936255,36495919225528718,1),(768307055,5919446156762093,1),(774430655,2158872221393843,1),(786677855,20364059367539843,1),(817295855,14424357199139843,0),(841790255,29396118977363093,1),(866284655,37936297001365718,1),(878531855,8976536616560468,0),(896902655,25565011078745093,0),(909149855,7324556950974218,0),(915273455,33578040535302218,1),(952015055,19590041928720218,0)], checkPathQM_sound (by decide +kernel)⟩
private def q269_1 : { xs : List Point // Path 49308808782358125 (952015055,19590041928720218,0) xs } := ⟨[(1043869055,12490241680554593,1),(1068363455,21030419704557218,0),(1117352255,16672163238493718,0),(1221453455,29921411387880968,1),(1270442255,4124542407748718,1),(1288813055,7849849361492093,0),(1294936655,27671749191599468,0),(1301060255,41062065267486218,1),(1319431055,49075094724043343,1),(1392914255,18955236259472468,1),(1411285055,20536681961808968,1),(1484768255,7567713508493093,1),(1509262655,9676307778275093,1),(1533757055,48230543321973968,0),(1558251455,18181218820652843,1),(1656229055,37334902156815218,0),(1784824655,16247103302067593,0),(1864431455,12380728421824718,0),(1931791055,39617975177793968,1),(1937914655,14418788728356968,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_2 : { xs : List Point // Path 49308808782358125 (1937914655,14418788728356968,1) xs } := ⟨[(1968532655,4191364057143218,1),(2048139455,30339046696596593,0),(2060386655,3523147563198218,1),(2097128255,38843957738974343,1),(2121622655,4506910734839468,1),(2164487855,16772395712585468,1),(2237971055,14522733516303968,0),(2268589055,27877782610565843,1),(2299207055,21938080442165843,1),(2323701455,36909842220389093,1),(2329825055,13854517022358968,0),(2342072255,29915842917098093,1),(2391061055,14838280194000218,0),(2421679055,34624913042482718,0),(2482915055,1306896191613968,1),(2507409455,24854102975464718,0),(2605387055,16137590043337718,1),(2648252255,43410103780931843,0),(2672746655,43374836799306968,0),(2678870255,18175650349869968,0),(2715611855,21338541754542968,1),(2782971455,48575788510512218,0),(2795218655,30335334382741343,1),(2844207455,13113910408236593,0),(2905443455,20529257334098468,1),(2911567055,40351157164205843,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_3 : { xs : List Point // Path 49308808782358125 (2911567055,40351157164205843,1) xs } := ⟨[(2972803055,47766504090067718,1),(3064657055,40666703841902093,1),(3107522255,3623380037289968,0),(3168758255,47484368237068718,0),(3187129055,14764033916895218,0),(3217747055,38838389268191468,0),(3285106655,16766827241802593,0),(3352466255,44004073997771843,0),(3383084255,33776649326558093,1),(3389207855,47166965402444843,1),(3407578655,5871186076643843,0),(3413702255,47131698420819968,0),(3419825855,21932511971382968,1),(3536379000,1,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb269 : Orbit := (49308808782358125,1,q269_0.1 ++ (q269_1.1 ++ (q269_2.1 ++ (q269_3.1))))
private lemma orb269_ok : OrbitValid orb269 := ⟨by decide, by decide, Path.trans (q269_0.2) (Path.trans (q269_1.2) (Path.trans (q269_2.2) (q269_3.2))), by decide +kernel⟩
private def orbList_0 : List Orbit := [orb0,orb1,orb2,orb3,orb4,orb5,orb6,orb7,orb8,orb9,orb10,orb11,orb12,orb13,orb14,orb15,orb16]
private def orbList_0_ok_box : PLift (∀ o ∈ orbList_0, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_1 : List Orbit := [orb17,orb18,orb19,orb20,orb21]
private def orbList_1_ok_box : PLift (∀ o ∈ orbList_1, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_2 : List Orbit := [orb22,orb23,orb24,orb25,orb26]
private def orbList_2_ok_box : PLift (∀ o ∈ orbList_2, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_3 : List Orbit := [orb27,orb28,orb29,orb30,orb31]
private def orbList_3_ok_box : PLift (∀ o ∈ orbList_3, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_4 : List Orbit := [orb32,orb33,orb34,orb35,orb36]
private def orbList_4_ok_box : PLift (∀ o ∈ orbList_4, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_5 : List Orbit := [orb37,orb38,orb39,orb40,orb41]
private def orbList_5_ok_box : PLift (∀ o ∈ orbList_5, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_6 : List Orbit := [orb42,orb43,orb44,orb45,orb46]
private def orbList_6_ok_box : PLift (∀ o ∈ orbList_6, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_7 : List Orbit := [orb47,orb48,orb49,orb50,orb51]
private def orbList_7_ok_box : PLift (∀ o ∈ orbList_7, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_8 : List Orbit := [orb52,orb53,orb54,orb55,orb56]
private def orbList_8_ok_box : PLift (∀ o ∈ orbList_8, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_9 : List Orbit := [orb57,orb58]
private def orbList_9_ok_box : PLift (∀ o ∈ orbList_9, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_10 : List Orbit := [orb59,orb60]
private def orbList_10_ok_box : PLift (∀ o ∈ orbList_10, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_11 : List Orbit := [orb61,orb62]
private def orbList_11_ok_box : PLift (∀ o ∈ orbList_11, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_12 : List Orbit := [orb63,orb64]
private def orbList_12_ok_box : PLift (∀ o ∈ orbList_12, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_13 : List Orbit := [orb65,orb66]
private def orbList_13_ok_box : PLift (∀ o ∈ orbList_13, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_14 : List Orbit := [orb67,orb68]
private def orbList_14_ok_box : PLift (∀ o ∈ orbList_14, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_15 : List Orbit := [orb69,orb70]
private def orbList_15_ok_box : PLift (∀ o ∈ orbList_15, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_16 : List Orbit := [orb71,orb72]
private def orbList_16_ok_box : PLift (∀ o ∈ orbList_16, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_17 : List Orbit := [orb73,orb74]
private def orbList_17_ok_box : PLift (∀ o ∈ orbList_17, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_18 : List Orbit := [orb75,orb76]
private def orbList_18_ok_box : PLift (∀ o ∈ orbList_18, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_19 : List Orbit := [orb77,orb78]
private def orbList_19_ok_box : PLift (∀ o ∈ orbList_19, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_20 : List Orbit := [orb79,orb80]
private def orbList_20_ok_box : PLift (∀ o ∈ orbList_20, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_21 : List Orbit := [orb81,orb82]
private def orbList_21_ok_box : PLift (∀ o ∈ orbList_21, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_22 : List Orbit := [orb83,orb84]
private def orbList_22_ok_box : PLift (∀ o ∈ orbList_22, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_23 : List Orbit := [orb85,orb86]
private def orbList_23_ok_box : PLift (∀ o ∈ orbList_23, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_24 : List Orbit := [orb87,orb88]
private def orbList_24_ok_box : PLift (∀ o ∈ orbList_24, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_25 : List Orbit := [orb89,orb90]
private def orbList_25_ok_box : PLift (∀ o ∈ orbList_25, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_26 : List Orbit := [orb91,orb92]
private def orbList_26_ok_box : PLift (∀ o ∈ orbList_26, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_27 : List Orbit := [orb93,orb94]
private def orbList_27_ok_box : PLift (∀ o ∈ orbList_27, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_28 : List Orbit := [orb95,orb96]
private def orbList_28_ok_box : PLift (∀ o ∈ orbList_28, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_29 : List Orbit := [orb97,orb98]
private def orbList_29_ok_box : PLift (∀ o ∈ orbList_29, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_30 : List Orbit := [orb99,orb100,orb101,orb102,orb103,orb104,orb105,orb106,orb107,orb108,orb109,orb110,orb111]
private def orbList_30_ok_box : PLift (∀ o ∈ orbList_30, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_31 : List Orbit := [orb112]
private def orbList_31_ok_box : PLift (∀ o ∈ orbList_31, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_32 : List Orbit := [orb113,orb114]
private def orbList_32_ok_box : PLift (∀ o ∈ orbList_32, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_33 : List Orbit := [orb115,orb116]
private def orbList_33_ok_box : PLift (∀ o ∈ orbList_33, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_34 : List Orbit := [orb117,orb118]
private def orbList_34_ok_box : PLift (∀ o ∈ orbList_34, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_35 : List Orbit := [orb119,orb120]
private def orbList_35_ok_box : PLift (∀ o ∈ orbList_35, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_36 : List Orbit := [orb121,orb122]
private def orbList_36_ok_box : PLift (∀ o ∈ orbList_36, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_37 : List Orbit := [orb123,orb124]
private def orbList_37_ok_box : PLift (∀ o ∈ orbList_37, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_38 : List Orbit := [orb125,orb126]
private def orbList_38_ok_box : PLift (∀ o ∈ orbList_38, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_39 : List Orbit := [orb127,orb128]
private def orbList_39_ok_box : PLift (∀ o ∈ orbList_39, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_40 : List Orbit := [orb129,orb130]
private def orbList_40_ok_box : PLift (∀ o ∈ orbList_40, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_41 : List Orbit := [orb131,orb132]
private def orbList_41_ok_box : PLift (∀ o ∈ orbList_41, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_42 : List Orbit := [orb133,orb134]
private def orbList_42_ok_box : PLift (∀ o ∈ orbList_42, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_43 : List Orbit := [orb135,orb136]
private def orbList_43_ok_box : PLift (∀ o ∈ orbList_43, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_44 : List Orbit := [orb137,orb138]
private def orbList_44_ok_box : PLift (∀ o ∈ orbList_44, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_45 : List Orbit := [orb139,orb140]
private def orbList_45_ok_box : PLift (∀ o ∈ orbList_45, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_46 : List Orbit := [orb141,orb142]
private def orbList_46_ok_box : PLift (∀ o ∈ orbList_46, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_47 : List Orbit := [orb143,orb144]
private def orbList_47_ok_box : PLift (∀ o ∈ orbList_47, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_48 : List Orbit := [orb145,orb146]
private def orbList_48_ok_box : PLift (∀ o ∈ orbList_48, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_49 : List Orbit := [orb147,orb148]
private def orbList_49_ok_box : PLift (∀ o ∈ orbList_49, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_50 : List Orbit := [orb149,orb150]
private def orbList_50_ok_box : PLift (∀ o ∈ orbList_50, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_51 : List Orbit := [orb151,orb152]
private def orbList_51_ok_box : PLift (∀ o ∈ orbList_51, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_52 : List Orbit := [orb153,orb154]
private def orbList_52_ok_box : PLift (∀ o ∈ orbList_52, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_53 : List Orbit := [orb155,orb156]
private def orbList_53_ok_box : PLift (∀ o ∈ orbList_53, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_54 : List Orbit := [orb157,orb158,orb159,orb160,orb161,orb162,orb163,orb164,orb165,orb166,orb167]
private lemma orbList_54_ok : ∀ o ∈ orbList_54, OrbitValid o := List.forall_mem_cons.mpr ⟨orb157_ok, List.forall_mem_cons.mpr ⟨orb158_ok, List.forall_mem_cons.mpr ⟨orb159_ok, List.forall_mem_cons.mpr ⟨orb160_ok, List.forall_mem_cons.mpr ⟨orb161_ok, List.forall_mem_cons.mpr ⟨orb162_ok, List.forall_mem_cons.mpr ⟨orb163_ok, List.forall_mem_cons.mpr ⟨orb164_ok, List.forall_mem_cons.mpr ⟨orb165_ok, List.forall_mem_cons.mpr ⟨orb166_ok, List.forall_mem_cons.mpr ⟨orb167_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbList_55 : List Orbit := [orb168]
private def orbList_55_ok_box : PLift (∀ o ∈ orbList_55, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_56 : List Orbit := [orb169,orb170]
private def orbList_56_ok_box : PLift (∀ o ∈ orbList_56, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_57 : List Orbit := [orb171,orb172]
private def orbList_57_ok_box : PLift (∀ o ∈ orbList_57, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_58 : List Orbit := [orb173,orb174]
private def orbList_58_ok_box : PLift (∀ o ∈ orbList_58, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_59 : List Orbit := [orb175,orb176]
private def orbList_59_ok_box : PLift (∀ o ∈ orbList_59, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_60 : List Orbit := [orb177,orb178]
private def orbList_60_ok_box : PLift (∀ o ∈ orbList_60, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_61 : List Orbit := [orb179,orb180]
private def orbList_61_ok_box : PLift (∀ o ∈ orbList_61, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_62 : List Orbit := [orb181,orb182]
private def orbList_62_ok_box : PLift (∀ o ∈ orbList_62, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_63 : List Orbit := [orb183,orb184]
private def orbList_63_ok_box : PLift (∀ o ∈ orbList_63, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_64 : List Orbit := [orb185,orb186]
private def orbList_64_ok_box : PLift (∀ o ∈ orbList_64, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_65 : List Orbit := [orb187,orb188]
private def orbList_65_ok_box : PLift (∀ o ∈ orbList_65, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_66 : List Orbit := [orb189,orb190]
private def orbList_66_ok_box : PLift (∀ o ∈ orbList_66, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_67 : List Orbit := [orb191,orb192]
private def orbList_67_ok_box : PLift (∀ o ∈ orbList_67, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_68 : List Orbit := [orb193,orb194]
private def orbList_68_ok_box : PLift (∀ o ∈ orbList_68, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_69 : List Orbit := [orb195,orb196]
private def orbList_69_ok_box : PLift (∀ o ∈ orbList_69, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_70 : List Orbit := [orb197,orb198]
private def orbList_70_ok_box : PLift (∀ o ∈ orbList_70, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_71 : List Orbit := [orb199,orb200]
private def orbList_71_ok_box : PLift (∀ o ∈ orbList_71, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_72 : List Orbit := [orb201,orb202]
private def orbList_72_ok_box : PLift (∀ o ∈ orbList_72, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_73 : List Orbit := [orb203,orb204]
private def orbList_73_ok_box : PLift (∀ o ∈ orbList_73, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_74 : List Orbit := [orb205,orb206]
private def orbList_74_ok_box : PLift (∀ o ∈ orbList_74, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_75 : List Orbit := [orb207,orb208]
private def orbList_75_ok_box : PLift (∀ o ∈ orbList_75, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_76 : List Orbit := [orb209,orb210]
private def orbList_76_ok_box : PLift (∀ o ∈ orbList_76, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_77 : List Orbit := [orb211,orb212]
private def orbList_77_ok_box : PLift (∀ o ∈ orbList_77, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_78 : List Orbit := [orb213,orb214]
private def orbList_78_ok_box : PLift (∀ o ∈ orbList_78, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_79 : List Orbit := [orb215,orb216]
private def orbList_79_ok_box : PLift (∀ o ∈ orbList_79, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_80 : List Orbit := [orb217,orb218]
private def orbList_80_ok_box : PLift (∀ o ∈ orbList_80, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_81 : List Orbit := [orb219,orb220]
private def orbList_81_ok_box : PLift (∀ o ∈ orbList_81, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_82 : List Orbit := [orb221,orb222,orb223,orb224]
private def orbList_82_ok_box : PLift (∀ o ∈ orbList_82, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_83 : List Orbit := [orb225,orb226,orb227,orb228,orb229,orb230]
private def orbList_83_ok_box : PLift (∀ o ∈ orbList_83, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_84 : List Orbit := [orb231,orb232,orb233]
private def orbList_84_ok_box : PLift (∀ o ∈ orbList_84, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_85 : List Orbit := [orb234,orb235,orb236,orb237,orb238,orb239,orb240,orb241,orb242,orb243,orb244,orb245,orb246,orb247,orb248,orb249,orb250,orb251]
private lemma orbList_85_ok : ∀ o ∈ orbList_85, OrbitValid o := List.forall_mem_cons.mpr ⟨orb234_ok, List.forall_mem_cons.mpr ⟨orb235_ok, List.forall_mem_cons.mpr ⟨orb236_ok, List.forall_mem_cons.mpr ⟨orb237_ok, List.forall_mem_cons.mpr ⟨orb238_ok, List.forall_mem_cons.mpr ⟨orb239_ok, List.forall_mem_cons.mpr ⟨orb240_ok, List.forall_mem_cons.mpr ⟨orb241_ok, List.forall_mem_cons.mpr ⟨orb242_ok, List.forall_mem_cons.mpr ⟨orb243_ok, List.forall_mem_cons.mpr ⟨orb244_ok, List.forall_mem_cons.mpr ⟨orb245_ok, List.forall_mem_cons.mpr ⟨orb246_ok, List.forall_mem_cons.mpr ⟨orb247_ok, List.forall_mem_cons.mpr ⟨orb248_ok, List.forall_mem_cons.mpr ⟨orb249_ok, List.forall_mem_cons.mpr ⟨orb250_ok, List.forall_mem_cons.mpr ⟨orb251_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbList_86 : List Orbit := [orb252,orb253]
private def orbList_86_ok_box : PLift (∀ o ∈ orbList_86, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_87 : List Orbit := [orb254,orb255]
private def orbList_87_ok_box : PLift (∀ o ∈ orbList_87, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_88 : List Orbit := [orb256,orb257]
private def orbList_88_ok_box : PLift (∀ o ∈ orbList_88, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_89 : List Orbit := [orb258,orb259]
private def orbList_89_ok_box : PLift (∀ o ∈ orbList_89, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_90 : List Orbit := [orb260,orb261]
private def orbList_90_ok_box : PLift (∀ o ∈ orbList_90, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_91 : List Orbit := [orb262]
private def orbList_91_ok_box : PLift (∀ o ∈ orbList_91, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_92 : List Orbit := [orb263,orb264,orb265,orb266,orb267,orb268,orb269]
private lemma orbList_92_ok : ∀ o ∈ orbList_92, OrbitValid o := List.forall_mem_cons.mpr ⟨orb263_ok, List.forall_mem_cons.mpr ⟨orb264_ok, List.forall_mem_cons.mpr ⟨orb265_ok, List.forall_mem_cons.mpr ⟨orb266_ok, List.forall_mem_cons.mpr ⟨orb267_ok, List.forall_mem_cons.mpr ⟨orb268_ok, List.forall_mem_cons.mpr ⟨orb269_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73 ++ (orbList_74 ++ (orbList_75 ++ (orbList_76 ++ (orbList_77 ++ (orbList_78 ++ (orbList_79 ++ (orbList_80 ++ (orbList_81 ++ (orbList_82 ++ (orbList_83 ++ (orbList_84 ++ (orbList_85 ++ (orbList_86 ++ (orbList_87 ++ (orbList_88 ++ (orbList_89 ++ (orbList_90 ++ (orbList_91 ++ (orbList_92))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o := forall_append orbList_0_ok_box.down (forall_append orbList_1_ok_box.down (forall_append orbList_2_ok_box.down (forall_append orbList_3_ok_box.down (forall_append orbList_4_ok_box.down (forall_append orbList_5_ok_box.down (forall_append orbList_6_ok_box.down (forall_append orbList_7_ok_box.down (forall_append orbList_8_ok_box.down (forall_append orbList_9_ok_box.down (forall_append orbList_10_ok_box.down (forall_append orbList_11_ok_box.down (forall_append orbList_12_ok_box.down (forall_append orbList_13_ok_box.down (forall_append orbList_14_ok_box.down (forall_append orbList_15_ok_box.down (forall_append orbList_16_ok_box.down (forall_append orbList_17_ok_box.down (forall_append orbList_18_ok_box.down (forall_append orbList_19_ok_box.down (forall_append orbList_20_ok_box.down (forall_append orbList_21_ok_box.down (forall_append orbList_22_ok_box.down (forall_append orbList_23_ok_box.down (forall_append orbList_24_ok_box.down (forall_append orbList_25_ok_box.down (forall_append orbList_26_ok_box.down (forall_append orbList_27_ok_box.down (forall_append orbList_28_ok_box.down (forall_append orbList_29_ok_box.down (forall_append orbList_30_ok_box.down (forall_append orbList_31_ok_box.down (forall_append orbList_32_ok_box.down (forall_append orbList_33_ok_box.down (forall_append orbList_34_ok_box.down (forall_append orbList_35_ok_box.down (forall_append orbList_36_ok_box.down (forall_append orbList_37_ok_box.down (forall_append orbList_38_ok_box.down (forall_append orbList_39_ok_box.down (forall_append orbList_40_ok_box.down (forall_append orbList_41_ok_box.down (forall_append orbList_42_ok_box.down (forall_append orbList_43_ok_box.down (forall_append orbList_44_ok_box.down (forall_append orbList_45_ok_box.down (forall_append orbList_46_ok_box.down (forall_append orbList_47_ok_box.down (forall_append orbList_48_ok_box.down (forall_append orbList_49_ok_box.down (forall_append orbList_50_ok_box.down (forall_append orbList_51_ok_box.down (forall_append orbList_52_ok_box.down (forall_append orbList_53_ok_box.down (forall_append orbList_54_ok (forall_append orbList_55_ok_box.down (forall_append orbList_56_ok_box.down (forall_append orbList_57_ok_box.down (forall_append orbList_58_ok_box.down (forall_append orbList_59_ok_box.down (forall_append orbList_60_ok_box.down (forall_append orbList_61_ok_box.down (forall_append orbList_62_ok_box.down (forall_append orbList_63_ok_box.down (forall_append orbList_64_ok_box.down (forall_append orbList_65_ok_box.down (forall_append orbList_66_ok_box.down (forall_append orbList_67_ok_box.down (forall_append orbList_68_ok_box.down (forall_append orbList_69_ok_box.down (forall_append orbList_70_ok_box.down (forall_append orbList_71_ok_box.down (forall_append orbList_72_ok_box.down (forall_append orbList_73_ok_box.down (forall_append orbList_74_ok_box.down (forall_append orbList_75_ok_box.down (forall_append orbList_76_ok_box.down (forall_append orbList_77_ok_box.down (forall_append orbList_78_ok_box.down (forall_append orbList_79_ok_box.down (forall_append orbList_80_ok_box.down (forall_append orbList_81_ok_box.down (forall_append orbList_82_ok_box.down (forall_append orbList_83_ok_box.down (forall_append orbList_84_ok_box.down (forall_append orbList_85_ok (forall_append orbList_86_ok_box.down (forall_append orbList_87_ok_box.down (forall_append orbList_88_ok_box.down (forall_append orbList_89_ok_box.down (forall_append orbList_90_ok_box.down (forall_append orbList_91_ok_box.down (orbList_92_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private def rowChunk_0_box : PLift (checkRows orbitTable [627,628,631,636,642,652,654,661,664,674] [[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(103,3,2),(231,10,13),(252,1,14),(113,4,2),(179,0,7),(165,0,2),(239,4,6),(21,0,3),(77,2,6),(112,85,15),(236,14,49),(170,0,43),(175,28,21),(168,16,117),(268,139,17),(247,20,36),(265,9,12),(251,95,110),(269,0,1),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,3,6),(232,13,4),(258,14,11),(154,0,2),(188,0,2),(163,0,3),(235,0,3),(47,1,3),(71,0,3),(112,116,55),(236,99,131),(183,22,13),(184,2,30),(168,65,1),(268,92,137),(250,9,19),(266,10,11),(251,15,28),(269,0,2),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(107,2,1),(233,2,7),(253,0,7),(148,0,1),(182,0,1),(159,0,1),(238,1,2),(35,0,1),(89,0,1),(112,56,2),(236,34,64),(185,21,20),(176,2,27),(168,59,9),(268,125,7),(249,14,19),(264,0,6),(251,10,25),(269,0,3),(0,0,0)],[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(110,4,1),(225,1,7),(257,3,2),(119,1,2),(219,0,1),(160,0,2),(243,0,2),(31,0,3),(80,0,1),(112,60,37),(236,132,1),(185,2,3),(176,1,3),(168,159,132),(268,54,112),(249,15,21),(264,2,8),(251,89,101),(269,0,4),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(107,4,1),(233,3,4),(253,8,9),(136,1,4),(177,1,2),(159,0,2),(238,0,2),(16,0,1),(79,2,3),(112,99,104),(236,157,29),(170,49,2),(175,27,33),(168,140,148),(268,124,13),(247,21,38),(265,3,11),(251,85,94),(269,0,5),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,4,2),(224,6,1),(255,6,7),(142,2,3),(204,2,3),(166,0,1),(244,1,2),(13,0,1),(67,2,3),(112,105,161),(236,31,69),(170,29,45),(175,26,39),(168,6,63),(268,167,55),(247,22,39),(265,8,13),(251,117,5),(269,0,6),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(106,5,3),(228,2,9),(262,5,6),(138,4,5),(215,3,5),(161,0,1),(242,0,1),(45,0,3),(64,0,4),(112,3,72),(236,39,79),(197,19,33),(171,3,13),(168,119,15),(268,64,136),(246,18,27),(267,8,15),(251,77,88),(269,0,7),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,4,6),(232,0,14),(258,8,17),(121,0,2),(209,0,1),(163,0,5),(235,9,3),(20,0,3),(57,1,3),(112,76,17),(236,146,30),(185,18,4),(176,0,8),(168,147,92),(268,82,160),(249,0,18),(264,1,10),(251,106,126),(269,0,8),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(107,3,1),(233,5,6),(253,6,1),(152,0,1),(207,0,1),(159,0,3),(238,5,2),(44,0,1),(86,0,1),(112,14,129),(236,73,119),(197,5,24),(171,2,17),(168,139,100),(268,114,23),(246,19,28),(267,0,11),(251,102,124),(269,0,9),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,3,2),(224,7,2),(255,3,10),(114,0,2),(189,3,1),(166,0,2),(244,0,2),(41,0,1),(96,1,3),(112,22,28),(236,107,2),(197,29,16),(171,1,25),(168,4,12),(268,157,71),(246,20,29),(267,4,14),(251,9,36),(269,0,10),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_1_box : PLift (checkRows orbitTable [677,678,698,699,702,703,705,710,714,718] [[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,4,6),(226,17,12),(254,19,8),(118,3,8),(201,3,1),(167,0,4),(234,1,5),(25,1,3),(78,1,7),(112,119,139),(236,44,92),(170,10,47),(175,25,4),(168,165,19),(268,19,103),(247,23,43),(265,7,14),(251,7,33),(269,0,11),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(105,3,2),(223,1,10),(256,4,15),(120,2,5),(196,4,2),(164,0,3),(241,5,8),(33,3,4),(88,2,5),(112,151,18),(236,124,17),(183,26,18),(184,1,19),(168,49,78),(268,140,53),(250,10,24),(266,9,14),(251,51,76),(269,0,12),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(106,4,3),(228,5,1),(262,2,9),(153,0,1),(199,0,1),(161,0,2),(242,5,1),(43,0,1),(73,0,1),(112,1,131),(236,40,101),(183,3,5),(184,0,3),(168,113,71),(268,51,2),(250,11,27),(266,6,13),(251,116,14),(269,0,13),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,3,6),(226,0,14),(254,16,11),(140,0,1),(198,3,4),(167,0,5),(234,0,5),(34,0,3),(74,3,4),(112,40,5),(236,120,32),(197,12,20),(171,0,7),(168,163,129),(268,14,122),(246,21,32),(267,3,16),(251,32,60),(269,0,14),(0,0,0)],[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(110,2,1),(225,4,3),(257,7,6),(155,0,1),(214,0,1),(160,0,3),(243,4,2),(49,0,1),(68,0,1),(112,135,123),(236,56,121),(170,38,50),(175,24,32),(168,152,136),(268,38,150),(247,24,46),(265,6,15),(251,29,58),(269,0,15),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,3,6),(230,4,2),(261,13,12),(115,0,4),(181,3,4),(157,0,5),(245,0,5),(22,2,1),(62,5,6),(112,6,162),(236,141,50),(183,10,21),(184,33,5),(168,42,30),(268,0,102),(250,12,28),(266,8,16),(251,70,91),(269,0,16),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,3,6),(232,3,4),(258,3,4),(132,0,1),(221,0,1),(163,0,6),(235,8,3),(17,0,1),(75,0,1),(112,74,75),(236,149,57),(190,9,12),(169,6,8),(168,144,145),(268,65,16),(248,9,14),(263,0,8),(251,24,53),(269,0,17),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,7,6),(226,2,7),(254,12,15),(145,0,2),(172,0,1),(167,0,6),(234,13,5),(15,0,3),(66,1,3),(112,80,108),(236,82,160),(190,15,4),(169,5,10),(168,80,107),(268,10,129),(248,0,11),(263,1,9),(251,98,2),(269,0,18),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,5,6),(230,6,14),(261,9,16),(122,0,1),(210,0,1),(157,0,6),(245,10,5),(28,0,1),(98,0,1),(112,49,98),(236,93,9),(197,11,27),(171,37,12),(168,124,2),(268,163,111),(246,22,34),(267,12,17),(251,13,46),(269,0,19),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,1,2),(224,8,5),(255,0,1),(127,0,1),(205,0,1),(166,0,4),(244,5,2),(38,0,1),(63,0,1),(112,20,87),(236,110,33),(183,9,27),(184,32,10),(168,167,66),(268,145,95),(250,13,31),(266,2,12),(251,56,83),(269,0,20),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_2_box : PLift (checkRows orbitTable [720,723,725,726,732,747,751,759,776,784] [[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(106,2,3),(228,7,3),(262,7,4),(156,0,1),(211,0,1),(161,0,3),(242,4,1),(56,0,1),(97,0,1),(112,86,164),(236,117,42),(190,8,1),(169,4,12),(168,112,20),(268,45,11),(248,1,12),(263,5,10),(251,6,43),(269,0,21),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(104,1,4),(227,5,2),(260,13,2),(147,0,1),(216,0,1),(158,0,2),(240,3,5),(37,0,1),(85,0,1),(112,25,113),(236,53,133),(183,25,6),(184,31,11),(168,102,27),(268,81,37),(250,14,32),(266,5,15),(251,3,40),(269,0,22),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,2,6),(230,7,5),(261,7,18),(125,0,1),(213,0,1),(157,0,7),(245,9,5),(55,0,1),(70,0,1),(112,89,30),(236,59,143),(190,14,6),(169,3,13),(168,39,141),(268,158,121),(248,2,13),(263,7,11),(251,86,119),(269,0,23),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(103,1,2),(231,2,1),(252,5,10),(146,0,1),(192,0,1),(165,0,4),(239,2,6),(51,0,1),(65,0,1),(112,121,66),(236,145,66),(185,23,8),(176,26,9),(168,96,35),(268,109,70),(249,1,25),(264,5,12),(251,0,37),(269,0,24),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,5,6),(226,5,10),(254,9,18),(118,2,7),(201,0,6),(167,0,7),(234,12,5),(25,2,7),(78,4,8),(112,160,132),(236,0,86),(170,32,17),(175,23,48),(168,76,50),(268,6,135),(247,26,50),(265,7,17),(251,123,33),(269,0,25),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,1,6),(230,10,9),(261,4,1),(128,0,5),(203,3,2),(157,0,9),(245,7,5),(18,1,3),(90,2,5),(112,4,58),(236,142,71),(170,31,30),(175,22,17),(168,38,94),(268,149,132),(247,27,11),(265,1,16),(251,105,19),(269,0,26),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,3,2),(224,0,2),(255,9,4),(134,0,1),(217,0,1),(166,0,5),(244,4,2),(46,0,1),(99,0,1),(112,137,48),(236,158,87),(185,9,10),(176,24,25),(168,86,154),(268,133,120),(249,2,27),(264,4,13),(251,21,62),(269,0,27),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(103,4,2),(231,5,12),(252,0,15),(150,0,1),(212,0,1),(165,0,5),(239,1,6),(54,0,1),(100,0,1),(112,83,31),(236,18,123),(197,7,13),(171,36,5),(168,5,123),(268,97,91),(246,0,35),(267,5,18),(251,92,8),(269,0,28),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,3,6),(226,9,14),(254,2,3),(130,1,5),(206,1,5),(167,0,10),(234,9,5),(19,2,3),(59,0,4),(112,158,33),(236,3,113),(185,0,12),(176,23,7),(168,70,114),(268,159,1),(249,3,6),(264,3,14),(251,41,82),(269,0,29),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,0,2),(224,3,9),(255,5,8),(114,1,3),(189,0,2),(166,0,6),(244,3,2),(41,2,3),(96,0,2),(112,102,9),(236,35,153),(197,31,15),(171,35,16),(168,164,73),(268,127,134),(246,1,9),(267,4,20),(251,115,36),(269,0,30),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_3_box : PLift (checkRows orbitTable [787,788,789,792,804,807,819,823,827,831] [[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,7,6),(226,11,7),(254,1,4),(118,0,6),(201,5,2),(167,0,11),(234,8,5),(25,0,5),(78,0,6),(112,38,125),(236,125,81),(170,12,44),(175,19,43),(168,155,85),(268,152,5),(247,28,32),(265,7,20),(251,109,33),(269,0,31),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(105,0,2),(223,7,6),(256,7,12),(120,0,3),(196,0,3),(164,0,7),(241,1,8),(33,2,5),(88,1,4),(112,67,167),(236,51,4),(183,29,16),(184,28,12),(168,44,137),(268,105,128),(250,15,17),(266,9,18),(251,27,76),(269,0,32),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(104,3,4),(227,8,7),(260,4,11),(116,0,2),(208,0,2),(158,0,5),(240,0,5),(40,1,3),(69,1,3),(112,103,43),(236,134,89),(197,6,30),(171,34,18),(168,98,32),(268,56,80),(246,2,13),(267,7,21),(251,69,113),(269,0,33),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(103,5,2),(231,8,9),(252,11,4),(113,0,6),(179,6,4),(165,0,6),(239,0,6),(21,0,4),(77,3,6),(112,42,155),(236,65,20),(170,28,14),(175,18,45),(168,91,40),(268,90,110),(247,29,34),(265,9,21),(251,67,110),(269,0,34),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,2,6),(232,10,5),(258,6,1),(139,2,1),(187,0,3),(163,0,9),(235,5,3),(48,0,1),(95,1,3),(112,111,126),(236,102,72),(197,3,37),(171,33,31),(168,56,67),(268,39,69),(246,3,23),(267,1,19),(251,55,97),(269,0,35),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(107,0,1),(233,1,8),(253,5,2),(136,3,2),(177,0,5),(159,0,5),(238,3,2),(16,0,2),(79,0,4),(112,51,81),(236,41,5),(170,26,24),(175,16,15),(168,45,81),(268,68,101),(247,30,35),(265,3,19),(251,50,94),(269,0,36),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(106,1,3),(228,0,4),(262,3,8),(138,0,3),(215,0,4),(161,0,5),(242,2,1),(45,0,4),(64,1,4),(112,122,52),(236,83,58),(197,1,10),(171,32,4),(168,18,116),(268,24,59),(246,4,24),(267,8,22),(251,39,88),(269,0,37),(0,0,0)],[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(110,0,1),(225,0,6),(257,0,5),(141,0,1),(222,0,1),(160,0,4),(243,3,2),(52,0,1),(81,0,1),(112,94,44),(236,94,74),(183,4,8),(184,26,4),(168,61,8),(268,8,48),(250,16,21),(266,0,17),(251,80,1),(269,0,38),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(109,3,5),(229,7,4),(259,0,13),(137,0,3),(218,0,3),(162,0,6),(237,5,2),(30,1,3),(61,0,3),(112,62,35),(236,111,90),(170,39,8),(175,14,35),(168,111,74),(268,161,36),(247,0,33),(265,0,18),(251,114,44),(269,0,39),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,4,6),(226,13,12),(254,14,13),(130,0,3),(206,0,2),(167,0,13),(234,6,5),(19,0,5),(59,2,5),(112,36,23),(236,129,103),(185,14,25),(176,21,5),(168,149,138),(268,142,27),(249,4,17),(264,3,15),(251,26,82),(269,0,40),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_4_box : PLift (checkRows orbitTable [847,868,881,892,893,898,911,913,919,923] [[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(103,6,2),(231,11,7),(252,6,9),(113,3,7),(179,3,1),(165,0,8),(239,7,6),(21,1,2),(77,1,5),(112,78,145),(236,23,10),(170,3,36),(175,13,42),(168,166,68),(268,74,144),(247,1,37),(265,9,22),(251,54,110),(269,0,41),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,5,6),(230,1,14),(261,6,19),(115,1,2),(181,1,2),(157,0,1),(245,4,5),(22,2,3),(62,0,1),(112,124,136),(236,19,21),(183,0,1),(184,25,27),(168,118,126),(268,116,31),(250,0,22),(266,8,19),(251,35,91),(269,0,42),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,2,6),(232,1,5),(258,15,10),(121,1,3),(209,2,3),(163,0,1),(235,2,3),(20,1,2),(57,0,2),(112,68,147),(236,154,161),(185,22,27),(176,20,4),(168,131,46),(268,20,119),(249,7,24),(264,1,16),(251,65,126),(269,0,43),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,4,6),(232,2,14),(258,13,12),(129,0,3),(186,0,3),(163,0,2),(235,1,3),(26,2,5),(72,1,4),(112,110,84),(236,108,126),(170,51,19),(175,12,37),(168,47,24),(268,18,126),(247,3,42),(265,5,23),(251,4,81),(269,0,44),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(109,1,5),(229,9,8),(259,7,6),(151,0,2),(173,3,1),(162,0,1),(237,1,2),(14,1,3),(91,1,3),(112,140,118),(236,36,52),(183,19,2),(184,24,8),(168,106,83),(268,138,79),(250,1,23),(266,7,21),(251,49,118),(269,0,45),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(105,1,2),(223,2,3),(256,9,10),(120,1,4),(196,1,5),(164,0,1),(241,7,8),(33,0,1),(88,0,3),(112,143,149),(236,135,155),(183,31,12),(184,23,9),(168,34,37),(268,75,22),(250,2,25),(266,9,22),(251,127,76),(269,0,46),(0,0,0)],[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(110,3,1),(225,5,2),(257,1,4),(119,0,3),(219,2,3),(160,0,1),(243,1,2),(31,1,2),(80,2,3),(112,92,159),(236,96,127),(185,19,11),(176,18,11),(168,55,127),(268,146,100),(249,8,26),(264,2,17),(251,34,101),(269,0,47),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(103,4,2),(231,0,12),(252,13,2),(144,0,2),(200,0,3),(165,0,1),(239,5,6),(27,0,3),(60,1,3),(112,157,70),(236,104,136),(183,30,24),(184,22,15),(168,162,75),(268,50,15),(250,3,26),(266,4,20),(251,112,64),(269,0,48),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,0,6),(226,3,4),(254,0,5),(140,3,2),(198,2,1),(167,0,1),(234,4,5),(34,1,2),(74,2,1),(112,34,138),(236,130,162),(197,17,14),(171,30,28),(168,143,95),(268,117,78),(246,6,33),(267,3,23),(251,104,60),(269,0,49),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,0,6),(230,8,12),(261,0,5),(115,6,5),(181,6,5),(157,0,2),(245,3,5),(22,0,5),(62,4,3),(112,166,128),(236,150,12),(183,15,14),(184,21,20),(168,26,156),(268,96,58),(250,4,29),(266,8,23),(251,20,91),(269,0,50),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_5_box : PLift (checkRows orbitTable [930,942,947,952,956,957,959,967,972,982] [[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,3,6),(226,6,14),(254,20,7),(145,1,3),(172,2,3),(167,0,2),(234,3,5),(15,1,2),(66,0,2),(112,69,71),(236,88,128),(190,0,2),(169,1,2),(168,60,62),(268,113,85),(248,5,15),(263,1,12),(251,59,2),(269,0,51),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(105,0,2),(223,5,6),(256,2,1),(135,1,3),(193,3,1),(164,0,2),(241,6,8),(29,0,2),(92,1,3),(112,142,46),(236,137,13),(170,9,23),(175,11,31),(168,31,99),(268,57,43),(247,4,48),(265,2,24),(251,45,122),(269,0,52),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,5,6),(232,7,12),(258,5,2),(129,2,5),(186,5,1),(163,0,4),(235,10,3),(26,0,4),(72,2,5),(112,146,73),(236,70,116),(170,22,46),(175,10,34),(168,128,53),(268,4,156),(247,5,49),(265,5,26),(251,121,81),(269,0,53),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,2,6),(226,8,16),(254,17,10),(118,1,4),(201,4,8),(167,0,3),(234,2,5),(25,0,6),(78,3,6),(112,150,106),(236,7,61),(170,40,15),(175,9,36),(168,58,11),(268,104,94),(247,6,51),(265,7,28),(251,79,33),(269,0,54),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,2,6),(230,11,5),(261,15,10),(133,0,1),(195,0,1),(157,0,3),(245,2,5),(36,0,1),(82,0,1),(112,120,95),(236,24,75),(185,15,5),(176,17,6),(168,109,77),(268,87,84),(249,9,5),(264,9,18),(251,111,73),(269,0,55),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(103,1,2),(231,6,1),(252,8,7),(113,1,5),(179,5,2),(165,0,3),(239,3,6),(21,0,5),(77,0,4),(112,154,130),(236,105,163),(170,7,33),(175,8,40),(168,157,133),(268,40,35),(247,7,2),(265,9,29),(251,31,110),(269,0,56),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(109,4,5),(229,3,1),(259,15,14),(117,2,5),(191,1,5),(162,0,2),(237,0,2),(39,2,1),(58,2,5),(112,59,47),(236,115,6),(197,36,25),(171,29,14),(168,101,87),(268,123,118),(246,8,7),(267,10,24),(251,108,71),(269,0,57),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,4,6),(230,13,15),(261,11,14),(128,3,1),(203,0,4),(157,0,4),(245,1,5),(18,0,2),(90,1,4),(112,163,29),(236,152,46),(170,37,27),(175,6,41),(168,23,48),(268,86,89),(247,8,13),(265,1,25),(251,63,19),(269,0,58),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(107,3,1),(233,0,6),(253,3,4),(136,0,5),(177,4,3),(159,0,4),(238,4,2),(16,0,3),(79,1,4),(112,0,57),(236,84,148),(170,4,48),(175,5,44),(168,122,7),(268,25,30),(247,9,19),(265,3,27),(251,12,94),(269,0,59),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,3,2),(224,4,2),(255,11,2),(142,0,1),(204,0,1),(166,0,3),(244,6,2),(13,0,2),(67,0,1),(112,8,112),(236,118,25),(170,34,35),(175,3,7),(168,146,93),(268,60,83),(247,10,25),(265,8,31),(251,47,5),(269,0,60),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_6_box : PLift (checkRows orbitTable [986,1002,1009,1013,1014,1020,1031,1033,1041,1051] [[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(105,3,2),(223,8,10),(256,0,3),(123,0,1),(178,2,3),(164,0,4),(241,4,8),(24,0,3),(84,2,3),(112,141,107),(236,139,47),(185,13,16),(176,16,19),(168,28,153),(268,44,67),(249,10,16),(264,11,20),(251,84,48),(269,0,61),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,0,6),(232,11,9),(258,0,7),(129,1,4),(186,2,4),(163,0,7),(235,7,3),(26,1,3),(72,0,3),(112,26,65),(236,37,106),(170,1,16),(175,1,30),(168,43,89),(268,151,21),(247,12,31),(265,5,30),(251,107,81),(269,0,62),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(104,2,4),(227,9,1),(260,10,5),(116,1,3),(208,1,3),(158,0,1),(240,4,5),(40,0,2),(69,0,2),(112,96,7),(236,144,62),(197,8,28),(171,27,9),(168,82,158),(268,3,34),(246,10,25),(267,7,25),(251,18,113),(269,0,63),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,3,6),(232,13,4),(258,14,11),(154,0,1),(188,1,2),(163,0,8),(235,6,3),(47,0,2),(71,1,2),(112,63,165),(236,159,76),(183,7,28),(184,18,7),(168,125,57),(268,148,26),(250,5,18),(266,10,25),(251,61,28),(269,0,64),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(109,0,5),(229,5,10),(259,8,5),(117,1,4),(191,4,2),(162,0,3),(237,8,2),(39,0,4),(58,1,4),(112,101,39),(236,78,164),(197,21,4),(171,26,11),(168,10,121),(268,98,147),(246,11,26),(267,10,26),(251,93,71),(269,0,65),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(104,3,4),(227,10,7),(260,9,6),(126,0,2),(180,0,2),(158,0,3),(240,2,5),(23,0,3),(83,1,3),(112,133,109),(236,97,26),(190,10,7),(169,0,11),(168,161,130),(268,166,42),(248,6,10),(263,3,13),(251,90,66),(269,0,66),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(104,1,4),(227,0,2),(260,7,8),(131,0,1),(194,0,1),(158,0,4),(240,1,5),(53,0,1),(93,0,1),(112,11,41),(236,63,156),(185,7,6),(176,14,10),(168,79,108),(268,162,47),(249,11,20),(264,7,21),(251,42,11),(269,0,67),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,2,6),(230,0,5),(261,2,3),(115,3,7),(181,0,7),(157,0,8),(245,8,5),(22,2,4),(62,2,1),(112,79,114),(236,67,165),(183,17,11),(184,17,13),(168,17,54),(268,61,130),(250,6,20),(266,8,24),(251,120,91),(269,0,68),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(105,4,2),(223,11,9),(256,8,11),(123,2,3),(178,0,1),(164,0,5),(241,3,8),(24,1,2),(84,0,1),(112,19,100),(236,95,38),(185,26,1),(176,13,15),(168,110,21),(268,32,99),(249,12,22),(264,11,22),(251,75,48),(269,0,69),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,1,6),(226,15,1),(254,21,6),(130,2,4),(206,3,4),(167,0,8),(234,11,5),(19,1,4),(59,1,3),(112,27,153),(236,138,77),(185,17,24),(176,12,22),(168,134,104),(268,76,155),(249,13,23),(264,3,19),(251,100,82),(269,0,70),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_7_box : PLift (checkRows orbitTable [1052,1062,1077,1084,1094,1097,1102,1113,1124,1129] [[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(105,1,2),(223,0,3),(256,5,14),(135,0,2),(193,0,2),(164,0,6),(241,2,8),(29,1,3),(92,0,2),(112,61,32),(236,60,166),(170,11,20),(175,0,20),(168,25,160),(268,28,107),(247,14,40),(265,2,32),(251,17,122),(269,0,71),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,4,6),(226,17,12),(254,19,8),(118,3,5),(201,7,1),(167,0,9),(234,10,5),(25,2,4),(78,2,5),(112,64,88),(236,91,48),(170,42,13),(175,51,29),(168,52,72),(268,72,165),(247,15,41),(265,7,35),(251,52,33),(269,0,72),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(108,0,6),(230,3,12),(261,17,8),(128,2,4),(203,1,5),(157,0,10),(245,6,5),(18,1,4),(90,0,3),(112,77,10),(236,68,27),(170,41,21),(175,50,38),(168,14,120),(268,49,154),(247,16,44),(265,1,33),(251,38,19),(269,0,73),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(101,3,6),(226,0,14),(254,16,11),(140,0,4),(198,0,4),(167,0,12),(234,7,5),(34,1,4),(74,0,5),(112,144,115),(236,11,140),(197,0,32),(171,24,15),(168,51,22),(268,62,9),(246,12,30),(267,3,27),(251,74,60),(269,0,74),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(106,0,3),(228,6,8),(262,0,1),(138,2,1),(215,2,1),(161,0,4),(242,3,1),(45,1,2),(64,3,2),(112,152,12),(236,54,15),(197,26,23),(171,23,19),(168,84,105),(268,108,52),(246,14,31),(267,8,2),(251,99,88),(269,0,75),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(104,3,4),(227,3,7),(260,0,1),(143,0,1),(220,0,1),(158,0,6),(240,7,5),(32,0,1),(87,0,1),(112,93,127),(236,147,109),(170,5,6),(175,47,49),(168,69,115),(268,141,88),(247,17,45),(265,10,4),(251,96,87),(269,0,76),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(109,2,5),(229,11,6),(259,12,1),(137,1,2),(218,1,2),(162,0,4),(237,7,2),(30,0,2),(61,1,2),(112,97,156),(236,80,55),(170,18,25),(175,46,2),(168,3,64),(268,77,29),(247,18,47),(265,0,34),(251,57,44),(269,0,77),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(109,4,5),(229,12,1),(259,11,2),(151,1,3),(173,0,2),(162,0,5),(237,6,2),(14,0,2),(91,0,2),(112,134,90),(236,45,16),(183,23,33),(184,16,29),(168,90,41),(268,73,33),(250,7,30),(266,7,3),(251,125,118),(269,0,78),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(109,1,5),(229,0,8),(259,10,3),(117,0,3),(191,0,3),(162,0,7),(237,4,2),(39,2,3),(58,0,3),(112,13,24),(236,167,151),(197,22,2),(171,22,6),(168,0,13),(268,66,41),(246,15,36),(267,10,6),(251,78,71),(269,0,79),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(105,1,2),(223,4,3),(256,13,6),(149,0,1),(174,0,1),(164,0,8),(241,0,8),(50,0,1),(94,0,1),(112,16,53),(236,98,85),(197,35,18),(171,21,8),(168,103,135),(268,12,153),(246,16,37),(267,13,9),(251,30,23),(269,0,80),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_8_box : PLift (checkRows orbitTable [1130,1133,1134,1135] [[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(104,0,4),(227,6,4),(260,12,3),(126,1,3),(180,1,3),(158,0,7),(240,6,5),(23,1,2),(83,0,2),(112,50,91),(236,22,8),(190,13,5),(169,15,7),(168,151,29),(268,131,106),(248,7,3),(263,3,2),(251,72,66),(269,0,81),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(103,0,2),(231,3,4),(252,3,12),(144,1,3),(200,2,1),(165,0,7),(239,8,6),(27,1,2),(60,0,2),(112,148,45),(236,114,100),(183,32,20),(184,14,6),(168,142,36),(268,164,143),(250,8,33),(266,4,1),(251,68,64),(269,0,82),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(102,1,6),(232,6,8),(258,16,9),(139,0,3),(187,2,1),(163,0,10),(235,4,3),(48,0,2),(95,0,2),(112,21,82),(236,43,28),(197,9,34),(171,20,10),(168,33,97),(268,115,93),(246,17,5),(267,1,28),(251,103,97),(269,0,83),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(109,3,5),(229,2,4),(259,9,4),(124,0,1),(202,0,1),(162,0,8),(237,3,2),(42,0,1),(76,0,1),(112,54,117),(236,122,112),(190,3,11),(169,14,9),(168,88,150),(268,63,46),(248,8,4),(263,6,4),(251,22,16),(269,0,84),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private theorem checked_rows : ∀ j ∈ ([627, 628, 631, 636, 642, 652, 654, 661, 664, 674, 677, 678, 698, 699, 702, 703, 705, 710, 714, 718, 720, 723, 725, 726, 732, 747, 751, 759, 776, 784, 787, 788, 789, 792, 804, 807, 819, 823, 827, 831, 847, 868, 881, 892, 893, 898, 911, 913, 919, 923, 930, 942, 947, 952, 956, 957, 959, 967, 972, 982, 986, 1002, 1009, 1013, 1014, 1020, 1031, 1033, 1041, 1051, 1052, 1062, 1077, 1084, 1094, 1097, 1102, 1113, 1124, 1129, 1130, 1133, 1134, 1135] : List ℕ), (Nat.digits 2 ((2 ^ (5918945 + 6123600 * j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_1_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_2_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_3_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_4_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_5_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_6_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_7_box.down) (checkRows_sound orbitTable_ok rowChunk_8_box.down))))))))

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro j hmem hgt
  have hfilter : j ∈ ([14, 27, 44, 48, 49, 53, 54, 69, 71, 72, 74, 84, 88, 93, 96, 111, 127, 133, 136, 142, 148, 153, 163, 190, 191, 195, 198, 200, 211, 226, 238, 244, 254, 258, 260, 263, 290, 293, 296, 302, 303, 305, 327, 343, 358, 363, 368, 373, 378, 379, 383, 388, 390, 395, 407, 421, 431, 436, 442, 451, 461, 468, 472, 477, 488, 498, 512, 515, 526, 531, 536, 541, 544, 566, 573, 578, 579, 594, 596, 604, 611, 613, 617, 620, 627, 628, 631, 636, 642, 652, 654, 661, 664, 674, 677, 678, 698, 699, 702, 703, 705, 710, 714, 718, 720, 723, 725, 726, 732, 747, 751, 759, 776, 784, 787, 788, 789, 792, 804, 807, 819, 823, 827, 831, 847, 868, 881, 892, 893, 898, 911, 913, 919, 923, 930, 942, 947, 952, 956, 957, 959, 967, 972, 982, 986, 1002, 1009, 1013, 1014, 1020, 1031, 1033, 1041, 1051, 1052, 1062, 1077, 1084, 1094, 1097, 1102, 1113, 1124, 1129, 1130, 1133, 1134, 1135] : List ℕ).filter (fun n => decide (620 < n)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hgt⟩
  change j ∈ ([627, 628, 631, 636, 642, 652, 654, 661, 664, 674, 677, 678, 698, 699, 702, 703, 705, 710, 714, 718, 720, 723, 725, 726, 732, 747, 751, 759, 776, 784, 787, 788, 789, 792, 804, 807, 819, 823, 827, 831, 847, 868, 881, 892, 893, 898, 911, 913, 919, 923, 930, 942, 947, 952, 956, 957, 959, 967, 972, 982, 986, 1002, 1009, 1013, 1014, 1020, 1031, 1033, 1041, 1051, 1052, 1062, 1077, 1084, 1094, 1097, 1102, 1113, 1124, 1129, 1130, 1133, 1134, 1135] : List ℕ) at hfilter
  exact checked_rows j hfilter

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 :=
  A249609OrbitProof.all_rows
