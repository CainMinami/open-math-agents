import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、j ≤ 620を満たす84行の商のパリティを確かめる (278周期)。 -/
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
private def orb13 : Orbit := (4958150707125,64709311217,[(186054755,4089929313931,0),(196465500,64709311217,1)])
private def orb14 : Orbit := (4958150707125,184906904117,[(26841155,3926057440381,1),(196465500,184906904117,0)])
private def orb15 : Orbit := (4958150707125,214956302342,[(15104255,4485610830931,0),(127370255,2360689099306,0),(196465500,214956302342,0)])
private def orb16 : Orbit := (4958150707125,305104497017,[(176359055,4008553303831,0),(196465500,305104497017,1)])
private def orb17 : Orbit := (4958150707125,365203293467,[(124818755,4419352841056,1),(196465500,365203293467,0)])
private def orb18 : Orbit := (4958150707125,455351488142,[(89608055,924290535706,1),(145741055,2340905023456,1),(196465500,455351488142,0)])
private def orb19 : Orbit := (4958150707125,515450284592,[(66134255,1612253777056,1),(196465500,515450284592,0)])
private def orb20 : Orbit := (4958150707125,605598479267,[(13097700,3911032284017,1),(87056555,2120667197956,0),(184353755,940155124831,1),(196465500,605598479267,0)])
private def orb21 : Orbit := (4958150707125,665697275717,[(26195400,2318414178092,0),(35516255,3178182044806,0),(117844655,2942079630181,0),(196465500,665697275717,0)])
private def orb22 : Orbit := (4958150707125,695746673942,[(51845855,4230470909356,0),(196465500,695746673942,0)])
private def orb23 : Orbit := (4958150707125,785894868617,[(13097700,4091328673367,0),(26195400,2438611770992,0),(44701655,1443715847881,1),(155096555,1915920677131,1),(170065355,971511018631,0),(196465500,785894868617,0)])
private def orb24 : Orbit := (4958150707125,845993665067,[(21227855,2131679089231,0),(26195400,2498710567442,1),(131622755,2603883918481,1),(196465500,845993665067,0)])
private def orb25 : Orbit := (4958150707125,906092461517,[(10851755,4256787463081,0),(13097700,4211526266267,1),(26195400,2558809363892,0),(80082455,2367968146081,1),(194219555,2604070560706,1),(196465500,906092461517,0)])
private def orb26 : Orbit := (4958150707125,936141859742,[(13097700,4241575664492,1),(14083655,1931785266256,1),(26195400,2588858762117,1),(124478555,2403990095506,1),(139447355,1459580437006,1),(182482655,1223478022381,0),(196465500,936141859742,0)])
private def orb27 : Orbit := (4958150707125,996240656192,[(187075355,3697607356981,0),(196465500,996240656192,0)])
private def orb28 : Orbit := (4958150707125,1056339452642,[(51335555,690054543331,1),(196465500,1056339452642,1)])
private def orb29 : Orbit := (4958150707125,1086388850867,[(26195400,2739105753242,1),(65794055,1752608730256,0),(93860555,2460915974131,1),(151864655,1280403901006,0),(196465500,1086388850867,1)])
private def orb30 : Orbit := (4958150707125,1116438249092,[(13097700,4421872053842,1),(140127755,546526672306,0),(181291955,2907550818556,1),(196465500,1116438249092,0)])
private def orb31 : Orbit := (4958150707125,1146487647317,[(16124855,4955575953481,1),(196465500,1146487647317,0)])
private def orb32 : Orbit := (4958150707125,1236635841992,[(8980655,4540110360631,0),(13097700,4542069646742,1),(26195400,2889352744367,0),(63242555,3595700702131,1),(106277855,3359598287506,0),(134344355,4067905531381,0),(196465500,1236635841992,0)])
private def orb33 : Orbit := (4958150707125,1266685240217,[(109509755,1034596090681,1),(165642755,2451210578431,1),(193709255,3159517822306,1),(196465500,1266685240217,0)])
private def orb34 : Orbit := (4958150707125,1356833434892,[(158498555,311170826581,1),(196465500,1356833434892,0)])
private def orb35 : Orbit := (4958150707125,1386882833117,[(13097700,4692316637867,0),(47593355,3570504001756,1),(174828155,501172611631,0),(196465500,1386882833117,1)])
private def orb36 : Orbit := (4958150707125,1416932231342,[(13097700,4722366036092,1),(78891755,1091521969306,1),(120055955,3452546115556,1),(196465500,1416932231342,1)])
private def orb37 : Orbit := (4958150707125,1537129824242,[(13097700,4842563628992,1),(45041855,3257878274881,0),(88077155,3021775860256,1),(196465500,1537129824242,0)])
private def orb38 : Orbit := (4958150707125,1627278018917,[(9831155,2780820747781,1),(13097700,4932711823667,1),(52866455,2544718333156,0),(196465500,1627278018917,1)])
private def orb39 : Orbit := (4958150707125,1777525010042,[(50314955,1585377296656,0),(78381455,2293684540531,1),(196465500,1777525010042,0)])
private def orb40 : Orbit := (4958150707125,1987870797617,[(24289655,4547576049631,1),(26195400,3640587699992,1),(134684555,61630171756,0),(196465500,1987870797617,0)])
private def orb41 : Orbit := (4958150707125,2078018992292,[(17145455,2838679837531,0),(196465500,2078018992292,1)])
private def orb42 : Orbit := (4958150707125,2138117788742,[(26195400,3790834691117,0),(47933555,3444520499881,1),(134004155,2972315670631,1),(190137155,4388930158381,0),(196465500,2138117788742,0)])
private def orb43 : Orbit := (4958150707125,2228265983417,[(14593955,4681771809406,1),(26195400,3880982885792,1),(40789355,3029054907031,0),(196465500,2228265983417,0)])
private def orb44 : Orbit := (4958150707125,2288364779867,[(26195400,3941081682242,0),(73448555,4055773786756,1),(103386155,2166954469756,1),(159519155,3583568957506,0),(196465500,2288364779867,1)])
private def orb45 : Orbit := (4958150707125,2378512974542,[(96241955,3476063035906,1),(196465500,2378512974542,1)])
private def orb46 : Orbit := (4958150707125,2408562372767,[(140638055,2649797905831,0),(196465500,2408562372767,1)])
private def orb47 : Orbit := (4958150707125,2528759965667,[(121756955,3871744552906,0),(196465500,2528759965667,0)])
private def orb48 : Orbit := (4958150707125,2679006956792,[(5068355,736155172906,0),(26195400,4331723859167,0),(91138955,263950343656,0),(119205455,972257587531,1),(145400855,4277691392281,1),(196465500,2679006956792,0)])
private def orb49 : Orbit := (4958150707125,2829253947917,[(4387955,1706694742906,1),(26195400,4481970850292,1),(170915855,3595514059906,1),(196465500,2829253947917,0)])
private def orb50 : Orbit := (4958150707125,2949451540817,[(13573355,3205805094106,0),(69706355,4622419581856,0),(196465500,2949451540817,1)])
private def orb51 : Orbit := (4958150707125,2979500939042,[(26195400,4632217841417,1),(29902955,4689237498406,0),(140297855,203291620531,1),(196465500,2979500939042,0)])
private def orb52 : Orbit := (4958150707125,3340093717742,[(141658655,4844337187381,1),(196465500,3340093717742,0)])
private def orb53 : Orbit := (4958150707125,3580488903542,[(47763455,1129037056531,1),(131962955,3253958788156,0),(196465500,3580488903542,0)])
private def orb54 : Orbit := (4958150707125,3850933487567,[(26330855,3116216826106,1),(196465500,3850933487567,0)])
private def orb55 : Orbit := (4958150707125,4752415434317,[(67154855,2010361642981,0),(196465500,4752415434317,0)])
private def orb56 : Orbit := (4958150707125,4782464832542,[(83484455,44645729281,1),(196465500,4782464832542,0)])
private def orb57 : Orbit := (4958150707125,4812514230767,[(43681055,2698324884331,0),(196465500,4812514230767,0)])
private def orb58 : Orbit := (4958150707125,4902662425442,[(36536855,2498431061356,1),(196465500,4902662425442,0)])
private def orb59 : Orbit := (14874452121375,22073492317,[(272295455,9301520971856,1),(353637900,22073492317,1)])
private def orb60 : Orbit := (14874452121375,447057838642,[(44906400,6113515789642,1),(50519700,6821823033517,0),(56133000,7530130277392,0),(182482655,11284781254706,1),(221775755,6326630547581,0),(261068855,1368479840456,1),(353637900,447057838642,1)])
private def orb61 : Orbit := (14874452121375,457136518792,[(15104255,7137964299656,1),(84199500,11081745176917,0),(250862855,7137964299656,1),(353637900,457136518792,0)])
private def orb62 : Orbit := (14874452121375,659829975142,[(338124155,13538486121581,0),(353637900,659829975142,1)])
private def orb63 : Orbit := (14874452121375,695665282342,[(5613300,1403972526217,0),(74809355,11465077644056,0),(114102455,6506926936931,1),(353637900,695665282342,0)])
private def orb64 : Orbit := (14874452121375,1269030197542,[(105427355,8039446246406,0),(353637900,1269030197542,0)])
private def orb65 : Orbit := (14874452121375,1764005378242,[(53887055,13177893342881,0),(56133000,8847077816992,0),(93180155,8219742635756,0),(95426100,13805228524117,0),(132473255,3261591928631,0),(353637900,1764005378242,1)])
private def orb66 : Orbit := (14874452121375,1851913866217,[(67359600,10351600792717,1),(117674555,2900999149931,1),(353433155,2900999149931,1),(353637900,1851913866217,1)])
private def orb67 : Orbit := (14874452121375,2005333775167,[(36536855,10293151113281,1),(67359600,10505020701667,1),(84199500,12629942433292,1),(154416155,10293151113281,0),(272295455,10293151113281,1),(353637900,2005333775167,1)])
private def orb68 : Orbit := (14874452121375,2068605489442,[(330469655,12907448758856,1),(353637900,2068605489442,0)])
private def orb69 : Orbit := (14874452121375,2395602667642,[(5613300,3103909911517,0),(226368455,14439968068331,0),(265661555,9481817361206,0),(353637900,2395602667642,0)])
private def orb70 : Orbit := (14874452121375,2537264116417,[(56133000,9620336555167,0),(91649255,13448337926906,1),(130942355,8490187219781,0),(353637900,2537264116417,0)])
private def orb71 : Orbit := (14874452121375,2638050917917,[(146761655,6687223326281,0),(353637900,2638050917917,1)])
private def orb72 : Orbit := (14874452121375,2865381147967,[(200343155,5154704016806,0),(353637900,2865381147967,0)])
private def orb73 : Orbit := (14874452121375,2985205456417,[(89812800,14318121358417,0),(258007055,4884259432781,1),(336593255,9842410139906,1),(353637900,2985205456417,1)])
private def orb74 : Orbit := (14874452121375,3068074604317,[(169725155,11555225838731,0),(353637900,3068074604317,1)])
private def orb75 : Orbit := (14874452121375,3747265661092,[(39293100,8705416368217,0),(250352555,4253222070056,0),(328938755,9211372777181,0),(353637900,3747265661092,1)])
private def orb76 : Orbit := (14874452121375,3846932609242,[(44906400,9513390560242,0),(131962955,2360109981881,1),(171256055,12276411396131,0),(353637900,3846932609242,1)])
private def orb77 : Orbit := (14874452121375,4243920621817,[(5613300,4952227865692,0),(105427355,2089665397856,1),(144720455,12005966812106,0),(353637900,4243920621817,0)])
private def orb78 : Orbit := (14874452121375,4738895802517,[(44906400,10405353753517,0),(50519700,11113660997392,0),(53887055,7228112494331,0),(56133000,11821968241267,0),(93180155,2269961787206,0),(132473255,12186263201456,1),(353637900,4738895802517,1)])
private def orb79 : Orbit := (14874452121375,5046295547092,[(332000555,4703963043431,0),(353637900,5046295547092,1)])
private def orb80 : Orbit := (14874452121375,5184597435817,[(16839900,7309519167442,1),(30413255,3441888317981,0),(266171855,3441888317981,0),(353637900,5184597435817,0)])
private def orb81 : Orbit := (14874452121375,5251788636817,[(302913455,8850779998481,0),(353637900,5251788636817,1)])
private def orb82 : Orbit := (14874452121375,5273625777142,[(31944155,3171443733956,0),(61746300,13065005459767,1),(110530355,8129594441081,1),(353637900,5273625777142,0)])
private def orb83 : Orbit := (14874452121375,5326258884592,[(56133000,12409331323342,0),(131452655,2450258176556,1),(170745755,12366559590806,1),(353637900,5326258884592,0)])
private def orb84 : Orbit := (14874452121375,5334657784717,[(5613300,6042965028592,0),(16839900,7459579516342,1),(56133000,12417730223467,1),(136045355,10563595697306,0),(175338455,5605444990181,1),(253924655,10563595697306,1),(353637900,5334657784717,1)])
private def orb85 : Orbit := (14874452121375,5410807812517,[(67359600,13910494739017,0),(72972900,14618801982892,0),(106958255,11735522228081,0),(224837555,11735522228081,0),(264130655,6777371520956,0),(353637900,5410807812517,0)])
private def orb86 : Orbit := (14874452121375,5759642131042,[(85525655,7588705273031,1),(353637900,5759642131042,1)])
private def orb87 : Orbit := (14874452121375,6243418778242,[(16839900,8368340509867,1),(67154855,1909369008506,1),(185034155,1909369008506,0),(353637900,6243418778242,1)])
private def orb88 : Orbit := (14874452121375,6460110401467,[(44191355,11915818617431,1),(353637900,6460110401467,0)])
private def orb89 : Orbit := (14874452121375,6538500135967,[(33679800,10788343599217,0),(87056555,8309890830431,1),(322815155,8309890830431,1),(353637900,6538500135967,1)])
private def orb90 : Orbit := (14874452121375,6973563162442,[(183503255,6146334158231,0),(353637900,6973563162442,0)])
private def orb91 : Orbit := (14874452121375,7218811046092,[(22453200,10052040021592,1),(105427355,11014336670681,0),(262599755,6056185963556,1),(353637900,7218811046092,0)])
private def orb92 : Orbit := (14874452121375,7592842064992,[(97772855,1458628035131,0),(353637900,7592842064992,0)])
private def orb93 : Orbit := (14874452121375,8102375339242,[(22758755,7769001662381,0),(353637900,8102375339242,0)])
private def orb94 : Orbit := (14874452121375,8210441187517,[(223306655,4072925680706,0),(353637900,8210441187517,0)])
private def orb95 : Orbit := (14874452121375,8385698236792,[(28066500,11927234456167,0),(106958255,5785741379531,0),(303423755,10743892086656,1),(353637900,8385698236792,0)])
private def orb96 : Orbit := (14874452121375,8868355030642,[(11226600,10284969518392,1),(16839900,10993276762267,1),(229430255,9932558334581,1),(308016455,16256920331,1),(347309555,9932558334581,1),(353637900,8868355030642,0)])
private def orb97 : Orbit := (14874452121375,10434469940617,[(237084755,4613814848756,0),(353637900,10434469940617,1)])
private def orb98 : Orbit := (14874452121375,10793942865967,[(292197155,3802481096681,1),(353637900,10793942865967,0)])
private def orb99 : Orbit := (14874452121375,10996076395642,[(22453200,13829305371142,1),(135535055,2720702760581,1),(332000555,7678853467706,1),(353637900,10996076395642,1)])
private def orb100 : Orbit := (14874452121375,11343230934142,[(5613300,12051538178017,1),(11226600,12759845421892,1),(168194255,10834040281331,1),(207487355,5875889574206,1),(246780455,917738867081,0),(353637900,11343230934142,1)])
private def orb101 : Orbit := (14874452121375,11984346977017,[(5613300,12692654220892,1),(22453200,14817575952517,1),(165132455,466997893706,0),(204425555,10383299307956,0),(322304855,10383299307956,0),(353637900,11984346977017,0)])
private def orb102 : Orbit := (14874452121375,13026930445867,[(240146555,106405115006,0),(353637900,13026930445867,0)])
private def orb103 : Orbit := (14874452121375,13303534223317,[(108489155,12456707785481,0),(353637900,13303534223317,0)])
private def orb104 : Orbit := (14874452121375,13687643922367,[(247801055,3712332902006,0),(353637900,13687643922367,1)])
private def orb105 : Orbit := (24350029028325,3938688907,[(249480,17396816566282,1),(748440,3482514264382,1),(1247400,13918240990807,1),(1496255,9222312603626,1),(1746360,3938688907,0)])
private def orb106 : Orbit := (24350029028325,842646633982,[(249480,18235524511357,1),(498960,11278373360407,1),(1496880,7799797784932,0),(1564295,12205912998401,1),(1746360,842646633982,1)])
private def orb107 : Orbit := (24350029028325,980139739732,[(430295,16825681351601,1),(498960,11415866466157,1),(748440,4458715315207,1),(997920,21851593192582,0),(1247400,14894442041632,1),(1746360,980139739732,0)])
private def orb108 : Orbit := (24350029028325,2410068039532,[(249480,19802945916907,0),(498960,12845794765957,0),(748440,5888643615007,0),(861215,23370353185301,1),(997920,23281521492382,0),(1247400,16324370341432,0),(1746360,2410068039532,0)])
private def orb109 : Orbit := (24350029028325,2698803561607,[(226175,23755333881401,0),(249480,20091681438982,1),(498960,13134530288032,1),(748440,6177379137082,1),(997920,23570257014457,0),(1247400,16613105863507,1),(1496880,9655954712557,1),(1746360,2698803561607,0)])
private def orb110 : Orbit := (24350029028325,3083784257707,[(543695,12975874390601,1),(748440,6562359833182,1),(997920,23955237710557,0),(1247400,16998086559607,0),(1496880,10040935408657,1),(1746360,3083784257707,0)])
private def orb111 : Orbit := (24350029028325,3290023916332,[(589055,7201163949101,0),(748440,6768599491807,0),(1247400,17204326218232,1),(1496880,10247175067282,1),(1746360,3290023916332,0)])
private def orb112 : Orbit := (24350029028325,4334971520032,[(249480,21727849397407,0),(498960,14770698246457,0),(702455,12879629216576,1),(748440,7813547095507,1),(1247400,18249273821932,1),(1746360,4334971520032,0)])
private def orb113 : Orbit := (24350029028325,5462414987182,[(135455,6719938078976,0),(249480,22855292864557,0),(498960,15898141713607,1),(748440,8940990562657,0),(1496880,12419566138132,1),(1746360,5462414987182,0)])
private def orb114 : Orbit := (24350029028325,8047285375282,[(1247400,21961587677182,1),(1496880,15004436526232,1),(1518935,24332804925551,1),(1746360,8047285375282,0)])
private def orb115 : Orbit := (24350029028325,9875943681757,[(407615,8067370515326,0),(498960,20311670408182,1),(748440,13354519257232,0),(1496880,16833094832707,0),(1746360,9875943681757,0)])
set_option maxRecDepth 4096 in private def orb116 : Orbit := (24790753535625,284547677101,[(985955,24663025565018,1),(3707555,8902022874893,0),(3742200,5714903213476,0),(4252500,6308425488976,1),(4592700,6704107005976,1),(4762800,17680536258226,0),(5613300,20825457749476,1),(6259055,10091867059268,0),(9661055,4133314026143,0),(9865800,2058582025726,1),(11532155,11688591294143,0),(12212555,20413182101768,1),(12892955,35583976268,1),(13267800,2781820647601,0),(16975355,24358798738268,1),(18030600,4009926488101,0),(19696955,1052784102518,0),(19731600,14611204868101,1),(23098955,3717101864393,0),(23473800,20041560404476,0),(24289655,17637812216018,1),(25004700,8887821038476,1),(26365500,9392688257101,1),(27726300,17442567421351,1),(30618000,4637977575226,0),(30788100,19925842224976,0),(31093655,12187859246018,1),(32999400,940595097976,0),(33134855,22193748928268,0),(33849900,20253399329851,1),(34870500,16051149633976,0),(35380800,17722530758851,1),(35856455,10744181635643,0),(36536855,19468772443268,0),(37217255,23881927853393,1),(38407955,2233296175643,0),(41504400,12988350721726,0),(41980055,18126814845518,1),(43885800,1745956298851,1),(44701655,4521529854143,1),(45382055,5701108716143,0),(47763455,15218928980018,1),(49124255,20811663252143,1),(51370200,12606667371601,0),(51845855,23374261001393,1),(52015955,6423414126893,0),(54567455,11924693708768,1),(55417955,11243449587518,0),(57493800,18651075828226,1),(58479755,9006542520893,0),(59364900,8970876828601,0),(61746300,3117776652601,1),(63242555,2173570663643,0),(63617400,18228331188601,1),(64127700,18821853464101,0),(65658600,4434537549976,1),(66509100,20513765233726,1),(67324955,17873914630643,0),(67869900,24252209000476,0),(68685755,16999495806518,0),(68855855,48648932018,1),(70726955,7603926200018,1),(71407355,5549928513893,1),(72598055,15159203468018,0),(73278455,13105205781893,0),(74163600,11092998926851,0),(75184200,12280043477851,1),(76680455,6068793899393,0),(76850555,18220135958018,0),(77055300,2599844478226,1),(77905800,16523354463226,1),(78416100,18194735588101,1),(80627400,1365206159851,1),(81307800,6468004591351,1),(83519100,12273510999976,0),(84845255,5133716352143,0),(84879900,21401249013601,1),(85900500,4264693125226,0),(86716355,12688993620143,1),(88927655,7899754126643,0),(90288455,13492488398768,0),(90663300,7648516664476,0),(90798755,15455031394643,1),(91173600,17942768584351,1),(91683900,21769867407976,0),(93044700,8262569584726,1),(93384900,15125404197976,0),(94711055,21159751001768,1),(94915800,23373124120726,1),(95561555,19400648031143,0),(95766300,4960868624476,0),(96276600,3398673201226,0),(97602755,12160796123393,1),(99168300,7839824945101,1),(99678600,8433347220601,0),(103420800,13863702756976,1),(105597455,2307953065643,0),(106312500,7526266007101,0),(107673300,5875415526976,1),(108319055,13493421609893,0),(108523800,9020337018226,0),(108999455,14673000471893,1),(110870555,22228277739893,0),(111075300,9832230696976,1),(111415500,11305771063351,0),(111721055,17235598221143,0),(111925800,3276422543851,1),(112231355,874540777643,1),(112776300,15044214830101,0),(114442655,5786030928518,1),(116143655,3345683836643,1),(116178300,15767453451976,0),(116994155,22065899004143,0),(121281300,4456934616976,1),(121451400,18666940417351,1),(121756955,1220762105018,0),(122437355,20723941406393,1),(122812200,7315360292851,0),(124173000,16443098306476,1),(124478555,2705501004893,0),(124988855,3590185151393,1),(125499155,16331316641018,0),(126519755,854943344018,1),(126859955,11145462419393,1),(127710455,15853512545018,1),(130261955,15965497880018,0),(132473255,9020540687768,0),(134208900,18414973413601,0),(136555655,24720884654768,0),(137065955,4048391813768,0),(137236055,18355451571143,1),(137576255,6010934809643,1),(137916455,23846465830643,1),(138256655,10424090219768,0),(140467955,2401274178143,0),(142713900,8905552049851,1),(143019455,4668977211893,0),(146591555,6550330839893,1),(147816900,4062186311101,0),(148327200,4655708586601,1),(151014155,2361146099768,0),(151048800,5665443023851,0),(152579700,21458174892226,0),(153735755,15702332342768,0),(154961100,3748627373101,1),(155811600,15516419659351,0),(157818155,2300487376643,1),(159213600,16239658281226,1),(160914600,10673053920601,0),(161730455,5849489285018,1),(162580955,9479680561268,1),(162785700,992854920976,1),(163466100,11484947599351,0),(165302555,7730842913018,1),(167718600,22898119658101,0),(173127155,816681687893,0),(178060055,14757922684268,0),(180101255,4284494228393,1),(182177100,13845971745601,0),(182347200,4343082859726,0),(184218300,19453637395726,0),(185068800,11819970393226,0),(186565055,21957646513643,1),(188981100,14214590139976,0),(190647455,23645825438768,1),(194934600,12516145892476,1),(195615000,21930379721476,0),(196465500,284547677101,0)])
private def orb117 : Orbit := (193367877577875,853374518684,[(22758755,29063570952487,1),(353637900,853374518684,0)])
private def orb118 : Orbit := (193367877577875,2469322902734,[(67359600,85341270436109,0),(84199500,57717287924984,1),(136045355,127265190994012,1),(203404955,72017225971762,0),(237084755,44393243460637,0),(321284255,72017225971762,1),(353637900,2469322902734,1)])
private def orb119 : Orbit := (193367877577875,5133454022384,[(33679800,143253366578009,1),(50519700,115629384066884,1),(101039400,32757436533509,0),(204935855,164191795283587,1),(221775755,53695865239087,0),(238615655,136567812772462,0),(255455555,26071882727962,1),(353637900,5133454022384,0)])
private def orb120 : Orbit := (193367877577875,9566393508359,[(44191355,132396918970387,0),(353637900,9566393508359,0)])
private def orb121 : Orbit := (193367877577875,16183047026834,[(19696955,31596679230187,0),(67359600,99054994560209,1),(101039400,43807029537959,0),(154416155,114468626763562,0),(305975255,86844644252437,1),(353637900,16183047026834,0)])
private def orb122 : Orbit := (193367877577875,18890852427134,[(67359600,101762799960509,0),(226368455,13624712742712,0),(327407855,124120642787212,0),(353637900,18890852427134,1)])
private def orb123 : Orbit := (193367877577875,19742500899809,[(33679800,157862413455434,0),(100834655,110516104364737,1),(168194255,55268139342487,1),(353637900,19742500899809,0)])
private def orb124 : Orbit := (193367877577875,20528637951509,[(223306655,181661507543587,1),(353637900,20528637951509,1)])
private def orb125 : Orbit := (193367877577875,22952560527584,[(16839900,188696455594334,1),(123798155,150609094001437,0),(275357255,122985111490312,0),(353637900,22952560527584,0)])
private def orb126 : Orbit := (193367877577875,25398320243984,[(211059455,184587684347137,0),(328938755,184587684347137,1),(353637900,25398320243984,1)])
private def orb127 : Orbit := (193367877577875,25944248752109,[(84199500,81192213774359,0),(131452655,131305061954137,0),(198812255,76057096931887,1),(353637900,25944248752109,1)])
private def orb128 : Orbit := (193367877577875,30792093904259,[(50519700,141288023948759,1),(101039400,58416076415384,0),(235553855,5544970822462,0),(252393755,88416918355837,0),(269233655,171288865889212,0),(353637900,30792093904259,0)])
private def orb129 : Orbit := (193367877577875,31665579517259,[(44191355,143446511974837,0),(67359600,114537527050634,0),(101039400,59289562028384,1),(296789855,32950581930337,1),(330469655,5326599419212,0),(353637900,31665579517259,0)])
private def orb130 : Orbit := (193367877577875,38216721614759,[(48784055,40921138148962,0),(84199500,93464686637009,1),(116143655,179041050704587,1),(353637900,38216721614759,1)])
private def orb131 : Orbit := (193367877577875,38282233035734,[(67359600,121154180569109,0),(154416155,125518219768012,1),(289135355,15022289723512,0),(353637900,38282233035734,0)])
private def orb132 : Orbit := (193367877577875,40575132769859,[(332000555,184696870048762,1),(353637900,40575132769859,1)])
private def orb133 : Orbit := (193367877577875,43741518116984,[(200343155,112743492677887,1),(353637900,43741518116984,1)])
private def orb134 : Orbit := (193367877577875,45051746536484,[(292197155,23538774450262,0),(353637900,45051746536484,0)])
private def orb135 : Orbit := (193367877577875,46667694920534,[(169725155,121740394491787,1),(353637900,46667694920534,1)])
private def orb136 : Orbit := (193367877577875,52039631440484,[(67359600,134911578973859,0),(74809355,57823084760512,1),(175848755,168319014805012,0),(353637900,52039631440484,1)])
private def orb137 : Orbit := (193367877577875,54856622542409,[(272295455,37121475732412,1),(353637900,54856622542409,0)])
private def orb138 : Orbit := (193367877577875,59202213467084,[(105427355,104314356512437,1),(353637900,59202213467084,1)])
private def orb139 : Orbit := (193367877577875,60315907623659,[(183503255,134842678686787,0),(353637900,60315907623659,1)])
private def orb140 : Orbit := (193367877577875,62674318778759,[(62562155,30002567986462,0),(84199500,117922283801009,1),(113081855,85250533008712,0),(353637900,62674318778759,1)])
private def orb141 : Orbit := (193367877577875,64071895759559,[(42660455,51992568293737,0),(84199500,119319860781809,0),(93180155,107240533315987,0),(160539755,51992568293737,1),(353637900,64071895759559,1)])
private def orb142 : Orbit := (193367877577875,67150932545384,[(50519700,177646862589884,0),(67359600,150022880078759,1),(174317855,34588367454712,1),(191157755,117460314988087,0),(207997655,6964384943587,1),(353637900,67150932545384,0)])
private def orb143 : Orbit := (193367877577875,75121488764009,[(42660455,57517364795962,1),(50519700,185617418808509,0),(59500355,140389312329337,1),(67359600,157993436297384,1),(101039400,102745471275134,1),(143699855,168013294840462,0),(194219555,29893382284837,1),(353637900,75121488764009,1)])
private def orb144 : Orbit := (193367877577875,75667417272134,[(30413255,142354654958587,0),(50519700,186163347316634,0),(84199500,130915382294384,1),(198812255,4234742402962,1),(215652155,87106689936337,0),(353637900,75667417272134,1)])
private def orb145 : Orbit := (193367877577875,76890297130334,[(50519700,187386227174834,1),(65623955,46445934651187,0),(166663355,156941864695687,1),(353637900,76890297130334,1)])
private def orb146 : Orbit := (193367877577875,76955808551309,[(67359600,159827756084684,0),(154416155,48171068736862,1),(171256055,131043016270237,1),(353637900,76955808551309,0)])
private def orb147 : Orbit := (193367877577875,80515262424284,[(302913455,71842528849162,0),(353637900,80515262424284,0)])
private def orb148 : Orbit := (193367877577875,81301399475984,[(84199500,136549364498234,0),(189626855,142987932028012,1),(240146555,4868019472387,0),(353637900,81301399475984,1)])
private def orb149 : Orbit := (193367877577875,90866066938334,[(85525655,116215597989562,1),(353637900,90866066938334,1)])
private def orb150 : Orbit := (193367877577875,96238003458284,[(108489155,52298288258287,1),(353637900,96238003458284,1)])
private def orb151 : Orbit := (193367877577875,96390863440559,[(237084755,188037952518487,1),(353637900,96390863440559,1)])
private def orb152 : Orbit := (193367877577875,97089651930959,[(83994755,66317732346937,0),(101039400,124713634442084,1),(168194255,93941714858062,1),(353637900,97089651930959,0)])
private def orb153 : Orbit := (193367877577875,97875788982659,[(67359600,180747736516034,1),(105427355,26967205481287,0),(206466755,137463135525787,1),(353637900,97875788982659,1)])
private def orb154 : Orbit := (193367877577875,112812392964959,[(84199500,168060357987209,1),(91649255,74397474267187,0),(159008855,19149509244937,1),(353637900,112812392964959,1)])
private def orb155 : Orbit := (193367877577875,119974974991559,[(240146555,120888746019112,0),(353637900,119974974991559,1)])
private def orb156 : Orbit := (193367877577875,125390585792159,[(84199500,180638550814409,1),(97772855,15284335407412,0),(266171855,70532300429662,0),(353637900,125390585792159,1)])
private def orb157 : Orbit := (193367877577875,146812820450984,[(101039400,174436802962109,1),(151354355,132615290373637,1),(353433155,160239272884762,0),(353637900,146812820450984,0)])
private def orb158 : Orbit := (193367877577875,162120655818809,[(247801055,24477771484237,0),(353637900,162120655818809,1)])
private def orb159 : Orbit := (193367877577875,175113754312184,[(97772855,136829858456362,1),(353637900,175113754312184,1)])
private def orb160 : Orbit := (193367877577875,184219841827709,[(146761655,118399312022062,1),(353637900,184219841827709,1)])
private def orb161 : Orbit := (193367877577875,190312403978384,[(338124155,55442836465087,0),(353637900,190312403978384,1)])
private def orb162 : Orbit := (193367877577875,191884678081784,[(330469655,182120087490412,1),(353637900,191884678081784,0)])
private def q163_0 : { xs : List Point // Path 223116781820625 (0,17227064806139,0) xs } := ⟨[(50314955,75177357268177,1),(168194255,45428453025427,1),(336593255,2930018392927,0),(521832155,179298522117802,0),(656551355,145299774411802,0),(875470055,90051809389552,1),(942829655,73052435536552,0)], checkPathQM_sound (by decide +kernel)⟩
private def q163_1 : { xs : List Point // Path 223116781820625 (942829655,73052435536552,0) xs } := ⟨[(1060708955,43303531293802,1),(1128068555,26304157440802,1),(1616425655,126175478827177,1),(1768189500,17227064806139,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb163 : Orbit := (223116781820625,17227064806139,q163_0.1 ++ (q163_1.1))
private lemma orb163_ok : OrbitValid orb163 := ⟨by decide, by decide, Path.trans (q163_0.2) (q163_1.2), by decide +kernel⟩
private def q164_0 : { xs : List Point // Path 223116781820625 (0,47211138252389,0) xs } := ⟨[(105427355,155630421565552,0),(223306655,125881517322802,1),(240146555,121631673859552,1),(459065255,66383708837302,1),(593784455,32384961131302,1)], checkPathQM_sound (by decide +kernel)⟩
private def q164_1 : { xs : List Point // Path 223116781820625 (593784455,32384961131302,1) xs } := ⟨[(1200020855,102507378274927,0),(1519978955,21760352473177,1)], checkPathQM_sound (by decide +kernel)⟩
private def q164_2 : { xs : List Point // Path 223116781820625 (1519978955,21760352473177,1) xs } := ⟨[(1768189500,47211138252389,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb164 : Orbit := (223116781820625,47211138252389,q164_0.1 ++ (q164_1.1 ++ (q164_2.1)))
private lemma orb164_ok : OrbitValid orb164 := ⟨by decide, by decide, Path.trans (q164_0.2) (Path.trans (q164_1.2) (q164_2.2)), by decide +kernel⟩
private def q165_0 : { xs : List Point // Path 223116781820625 (0,48974907278639,0) xs } := ⟨[(13573355,37709863810552,0),(266171855,197078993682427,1),(299851655,188579306755927,0),(552450155,124831654807177,1),(838728455,52584315931927,0)], checkPathQM_sound (by decide +kernel)⟩
private def q165_1 : { xs : List Point // Path 223116781820625 (838728455,52584315931927,0) xs } := ⟨[(1158686555,194954071950802,1),(1175526455,190704228487552,1),(1226046155,177954698097802,0),(1768189500,48974907278639,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb165 : Orbit := (223116781820625,48974907278639,q165_0.1 ++ (q165_1.1))
private lemma orb165_ok : OrbitValid orb165 := ⟨by decide, by decide, Path.trans (q165_0.2) (q165_1.2), by decide +kernel⟩
private def q166_0 : { xs : List Point // Path 223116781820625 (0,51620560818014,0) xs } := ⟨[(330469655,202017546955927,1),(583068155,138269895007177,0),(1004065655,32023808425927,1)], checkPathQM_sound (by decide +kernel)⟩
private def q166_1 : { xs : List Point // Path 223116781820625 (1004065655,32023808425927,1) xs } := ⟨[(1391383355,157394190591802,1),(1458742955,140394816738802,1),(1768189500,51620560818014,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb166 : Orbit := (223116781820625,51620560818014,q166_0.1 ++ (q166_1.1))
private lemma orb166_ok : OrbitValid orb166 := ⟨by decide, by decide, Path.trans (q166_0.2) (q166_1.2), by decide +kernel⟩
private def q167_0 : { xs : List Point // Path 223116781820625 (0,82486518777389,0) xs } := ⟨[(87056555,83542661792677,1),(171256055,62293444476427,1),(305975255,28294696770427,1),(440694455,217412730885052,0),(491214155,204663200495302,0),(558573755,187663826642302,0),(575413655,183413983179052,0),(625933355,170664452789302,0),(912211655,98417113914052,0)], checkPathQM_sound (by decide +kernel)⟩
private def q167_1 : { xs : List Point // Path 223116781820625 (912211655,98417113914052,0) xs } := ⟨[(1568967755,155790000667927,1),(1585807655,151540157204677,0),(1703686955,121791252961927,0),(1768189500,82486518777389,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb167 : Orbit := (223116781820625,82486518777389,q167_0.1 ++ (q167_1.1))
private lemma orb167_ok : OrbitValid orb167 := ⟨by decide, by decide, Path.trans (q167_0.2) (q167_1.2), by decide +kernel⟩
private def q168_0 : { xs : List Point // Path 223116781820625 (0,88659710369264,0) xs } := ⟨[(119205455,183019234873177,0),(338124155,127771269850927,0),(877000955,214893060847552,0),(944360555,197893686994552,0)], checkPathQM_sound (by decide +kernel)⟩
private def q168_1 : { xs : List Point // Path 223116781820625 (944360555,197893686994552,0) xs } := ⟨[(1230638855,125646348119302,1),(1297998455,108646974266302,0),(1500077255,57648852707302,1),(1550596955,44899322317552,0),(1768189500,88659710369264,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb168 : Orbit := (223116781820625,88659710369264,q168_0.1 ++ (q168_1.1))
private lemma orb168_ok : OrbitValid orb168 := ⟨by decide, by decide, Path.trans (q168_0.2) (q168_1.2), by decide +kernel⟩
private def q169_0 : { xs : List Point // Path 223116781820625 (0,93951017448014,0) xs } := ⟨[(247801055,27983937465802,1),(685638455,140604789241927,1),(820357655,106606041535927,0)], checkPathQM_sound (by decide +kernel)⟩
private def q169_1 : { xs : List Point // Path 223116781820625 (820357655,106606041535927,0) xs } := ⟨[(1561313255,142729710973552,0),(1746552155,95981432877802,0),(1768189500,93951017448014,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb169 : Orbit := (223116781820625,93951017448014,q169_0.1 ++ (q169_1.1))
private lemma orb169_ok : OrbitValid orb169 := ⟨by decide, by decide, Path.trans (q169_0.2) (q169_1.2), by decide +kernel⟩
private def q170_0 : { xs : List Point // Path 223116781820625 (0,110706823197389,0) xs } := ⟨[(15104255,123748196691052,0),(31944155,119498353227802,0),(520301255,219369674614177,0),(907618955,121623274959427,1)], checkPathQM_sound (by decide +kernel)⟩
private def q170_1 : { xs : List Point // Path 223116781820625 (907618955,121623274959427,1) xs } := ⟨[(1463335655,204495222492802,1),(1598054855,170496474786802,1),(1768189500,110706823197389,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb170 : Orbit := (223116781820625,110706823197389,q170_0.1 ++ (q170_1.1))
private lemma orb170_ok : OrbitValid orb170 := ⟨by decide, by decide, Path.trans (q170_0.2) (q170_1.2), by decide +kernel⟩
private def q171_0 : { xs : List Point // Path 223116781820625 (0,196249620970514,0) xs } := ⟨[(106958255,76756350491677,0),(275357255,34257915859177,0),(460596155,210626419584052,1),(544795655,189377202267802,0),(730034555,142628924172052,1),(999472955,74631428760052,0)], checkPathQM_sound (by decide +kernel)⟩
private def q171_1 : { xs : List Point // Path 223116781820625 (999472955,74631428760052,0) xs } := ⟨[(1218391655,19383463737802,0),(1768189500,196249620970514,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb171 : Orbit := (223116781820625,196249620970514,q171_0.1 ++ (q171_1.1))
private lemma orb171_ok : OrbitValid orb171 := ⟨by decide, by decide, Path.trans (q171_0.2) (q171_1.2), by decide +kernel⟩
private def q172_0 : { xs : List Point // Path 223116781820625 (0,219178618311764,0) xs } := ⟨[(91649255,50635771102927,1),(428447255,188755683658552,1),(613686155,142007405562802,1),(815764955,91009284003802,1)], checkPathQM_sound (by decide +kernel)⟩
private def q172_1 : { xs : List Point // Path 223116781820625 (815764955,91009284003802,1) xs } := ⟨[(1169402855,1762571275552,0),(1287282155,195130448853427,1),(1489360955,144132327294427,0),(1768189500,219178618311764,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb172 : Orbit := (223116781820625,219178618311764,q172_0.1 ++ (q172_1.1))
private lemma orb172_ok : OrbitValid orb172 := ⟨by decide, by decide, Path.trans (q172_0.2) (q172_1.2), by decide +kernel⟩
private def q173_0 : { xs : List Point // Path 223116781820625 (0,222706156364264,0) xs } := ⟨[(8980655,12412376634052,0),(93180155,214279941138427,1),(211059455,184531036895677,1),(429978155,129283071873427,1),(446818055,125033228410177,1),(783616055,40036359145177,0)], checkPathQM_sound (by decide +kernel)⟩
private def q173_1 : { xs : List Point // Path 223116781820625 (783616055,40036359145177,0) xs } := ⟨[(1103574155,182406115164052,0),(1373012555,114408619752052,0),(1389852455,110158776288802,0),(1768189500,222706156364264,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb173 : Orbit := (223116781820625,222706156364264,q173_0.1 ++ (q173_1.1))
private lemma orb173_ok : OrbitValid orb173 := ⟨by decide, by decide, Path.trans (q173_0.2) (q173_1.2), by decide +kernel⟩
set_option maxRecDepth 4096 in private def orb174 : Orbit := (322279795963125,2759015011468,[(2211300,220353986605468,1),(3197255,136106319060524,0),(5783400,64182038047843,0),(6974100,250331527573843,1),(7789955,275645645737274,1),(9661055,5544483406274,1),(11872355,203510292197024,0),(13233155,100062905779649,1),(13913555,321576430887524,0),(14083655,37159809899024,1),(16499700,142140629008093,0),(17485655,37766397130274,1),(18336155,311155262254649,0),(20071800,13993010534218,1),(20752200,254480584235593,0),(21057755,272406469922399,0),(21227855,142123664394524,0),(23779355,65511697087649,1),(26841155,298659565290899,0),(27386100,164620751798218,0),(27521555,169868964351899,1),(31638600,290972872067593,0),(32999400,155412757627843,0),(33509700,73050343368718,1),(34325555,185094303856274,1),(34870500,259770024892093,1),(35346155,33944897573399,1),(36026555,45275947053149,0),(36911700,308648823986218,1),(38442600,33537251125093,0),(40653900,195083562551593,1),(40824000,209665919590843,0),(42695100,314023186855093,1),(42830555,242659432101899,0),(43885800,121844220250468,1),(44226000,136996769287093,1),(44566200,96100658156218,0),(45892355,279636989718899,0),(46437300,200457925420468,0),(53411400,223835797312843,0),(53581500,14223513682093,1),(55282500,5913268613968,0),(58514400,128844236899093,0),(60691055,14643291875024,0),(61371455,222144651941024,0),(62086500,14708783467093,0),(63412655,172064810129024,1),(64263155,53113054080899,1),(64943555,246602249105024,0),(65453855,9887647982024,1),(67665155,11683146186524,0),(67699800,5500789296718,0),(68210100,189369510833218,0),(68380200,91854547537468,1),(69741000,110428248558343,1),(71067155,166423548878399,0),(71442000,214215323825218,0),(71782200,313440863113093,0),(71917655,5435297704649,1),(73958855,95477106311399,1),(74639255,162856815958649,1),(75014100,58043375267593,1),(77020655,272576314347149,0),(78586200,196126892589343,0),(79742255,247839687056774,0),(80422655,105036921075899,1),(80797500,91442068220218,0),(81953555,151550029968149,1),(84369600,257549915625718,0),(85185455,86269112141024,0),(85525655,176007627132149,0),(85900500,94535663099593,0),(88077155,253529475285899,0),(88452000,187161533311468,1),(88757555,152763204430649,1),(88927655,190626379405274,1),(90458555,139054333004399,0),(92024100,73026079879468,0),(92499755,257120471694899,0),(97807500,64388277706468,1),(97942955,25489071569774,0),(98828100,221943245151343,0),(99643955,207950510729774,1),(100154255,181418385234899,1),(100699200,4020716452468,0),(103896455,285775652499149,1),(105121800,158967358802968,1),(105767555,15674490168149,1),(106618055,190978199999399,1),(109884600,188944899771343,1),(110190155,187411467079649,1),(110224800,162060953682343,1),(112095900,266418220946593,1),(112266000,140878927567093,0),(112401455,287292120577274,0),(112741655,250921150191524,0),(113456700,130858106506843,0),(113592155,314127539687774,0),(113796900,89961995375968,1),(114272555,17190958246274,1),(114307200,315867212038093,1),(115668000,194319262640218,0),(117844655,181770205829024,0),(119240100,66171644166343,0),(121246655,280461948353399,0),(121281300,185111268469843,0),(121451400,143644965341593,0),(121621500,18105671962093,0),(124513200,322054401796843,0),(124683300,112442118166093,1),(125023500,71546007035218,0),(125363700,226820206490593,1),(126179555,229496489183774,1),(126724500,161320917260218,0),(129956400,88081574959093,0),(134379000,271052547393343,0),(136895855,8613814796399,0),(137951100,142904928919468,1),(138937055,14582633151899,1),(139107155,206579623587149,1),(139141800,202944933068593,0),(139617455,306156983469149,1),(139652100,302740664353843,0),(141183000,69665586618343,1),(142679255,118939900416149,1),(142884000,89379671633968,0),(143359655,88234454770274,1),(148837500,67299896416468,0),(149823455,41745609367274,1),(150333755,197371629416774,1),(150538500,269172126976468,1),(151864655,103763087890274,0),(152749800,66402147314218,1),(153905855,109731906245774,0),(154075955,301728896681024,0),(155811600,76665603266968,1),(157512600,180452678533843,1),(158022900,42041604107218,1),(159008855,40580961883274,1),(160199555,235562361496274,1),(160234200,161551420408093,0),(161730455,254051140304774,1),(163771655,21813152948399,0),(171120600,127982883030718,1),(171596255,320266202468024,1),(172106555,83551601345024,0),(176053500,214579276163968,0),(178570355,79099251067649,0),(178605000,223132156124593,0),(180306000,242846241140218,1),(180781655,164967739523399,1),(182142455,117569013273524,0),(182177100,24923712441343,0),(183708000,30055440417718,1),(185409000,91806020558968,1),(185544455,76139105379149,1),(188436155,145314313230899,1),(188981100,229889537880718,0),(189116555,170657527752524,1),(189967055,107754431871899,1),(190477355,277392616963274,1),(190682100,137506302561343,1),(192688655,12956979372149,1),(192723300,116324276446093,0),(192858755,275014795016774,0),(195750455,260117012617274,0),(196430855,117314246636399,1),(196465500,2759015011468,0)])
private def orb175 : Orbit := (580103632733625,645668928766,[(5918855,403155562298738,1),(12042455,432744887439113,0),(47457900,485648555547016,1),(50519700,249261511528891,0),(53376755,386559335651738,0),(77871155,378807150836363,0),(85730400,116054955546391,1),(96241955,543240817483613,0),(99508500,199909574394391,1),(113286600,81989016639391,0),(162070655,489303080880863,1),(174317855,44043789654113,0),(174522600,272518065975016,1),(194219555,537453975297488,1),(197486100,302980876728391,1),(212795100,129921539652766,1),(240351300,398518365650266,0),(252393755,251059879935113,1),(252598500,83517616462141,1),(255455555,303687388118363,0),(260048255,407850547468613,0),(267907500,61789661838766,1),(305975255,137943493051613,0),(318222455,525006805312238,0),(324550800,39406593005641,0),(338328900,198926903079766,0),(353433155,499675722535238,1),(353637900,645668928766,1)])
private def orb176 : Orbit := (580103632733625,4391115155299,[(48784055,105195732069182,0),(218918700,363502887799924,1),(250862855,270939627135932,1),(353637900,4391115155299,0)])
private def orb177 : Orbit := (580103632733625,4825463276707,[(36741600,567896126556832,0),(38272500,193061612878207,1),(64297800,529899502391332,0),(68890500,565603226822707,0),(78075900,6463248801082,0),(82463855,327312173345876,0),(96446700,578050396807957,0),(97977600,253659677280082,1),(99508500,307597413882832,1),(169725155,142569966196376,1),(207997655,138093352429751,0),(234022955,575928015946001,1),(237084755,446433773818751,0),(261579155,217580543212751,1),(266171855,124226768323376,1),(310567955,62536846905251,0),(321489000,234115436689207,1),(330469655,456697229771501,0),(339655055,118658297540501,0),(353637900,4825463276707,0)])
private def orb178 : Orbit := (580103632733625,5515351221241,[(9185400,254786308031116,0),(15104255,530225881849913,1),(36741600,245942266199491,0),(61031255,58543650829913,0),(85730400,398365505667991,1),(93180155,157138339397288,0),(99508500,305666844988366,1),(100834655,313929006930788,1),(105427355,90207504301163,1),(105632100,59889830630491,0),(110224800,171914360497741,0),(114612755,475087102529288,1),(133188300,278042862477241,0),(142168955,292965352218788,1),(150028200,554282687588491,0),(163806300,158921262004366,1),(168399000,447499071399241,1),(171256055,36269767698413,1),(178910555,445279405985663,0),(197281355,458381690180663,1),(207997655,339915203917538,1),(209528555,265341369707663,0),(232696800,376419179641366,1),(246474900,535939489715491,1),(257191200,225633725697241,1),(260253000,39690475829866,1),(277092900,315930300941116,1),(286073555,92937146841788,1),(287604455,194916592159538,1),(298320755,126893900047163,1),(299851655,254095242440288,1),(302913455,231057059397413,0),(307506155,7335556767788,1),(309241800,242557509449116,1),(321489000,204997628090116,1),(323019900,301190231221741,1),(335267100,112298967410491,0),(336593255,507296884508663,0),(351902255,392105969294288,0),(353637900,5515351221241,1)])
private def orb179 : Orbit := (580103632733625,6946060573324,[(84199500,145065973128949,1),(108489155,27040606846007,0),(159008855,358528396979507,1),(353637900,6946060573324,0)])
private def orb180 : Orbit := (580103632733625,8496497536399,[(54907655,270481047189107,0),(105427355,21865204588982,1),(269438400,450480217714399,1),(353637900,8496497536399,1)])
private def orb181 : Orbit := (580103632733625,8758543220299,[(77871155,258492457150682,1),(101039400,174502438287049,0),(128390855,9876614550557,0),(185238900,312622350842674,1),(229430255,92748562083932,0),(353637900,8758543220299,1)])
set_option maxRecDepth 4096 in private def orb182 : Orbit := (580103632733625,8996357078782,[(4387955,135975149818226,1),(12247200,289166867448532,1),(15309000,321376649427907,0),(24494400,468449789516782,1),(26025300,93615275838157,1),(32148900,183256736872282,0),(36536855,415708917381476,0),(44396100,438205350166657,1),(47253155,416473217292851,0),(55112400,513106741481407,0),(58174200,192209964405532,0),(59705100,397479083460532,1),(64297800,206185734213532,0),(65623955,572717956318226,0),(71747555,439838957440601,1),(76545000,259359170904907,0),(78075900,161965525055407,0),(80932955,278353304737226,1),(88792200,236866916370157,1),(90323100,189917064671407,0),(100834655,41966260719101,1),(105427355,301719044884976,0),(120736355,360460952359226,0),(129921755,123309608429726,1),(140638055,451958570320976,0),(159008855,179431059064976,0),(177379655,461785283467226,1),(178910555,447481956554351,1),(188095955,84221127247976,1),(197281355,427173416052101,1),(201874055,207710155785851,0),(217183055,241230166184726,1),(226368455,483294866687351,0),(246270155,171242131443101,0),(261579155,406537318444976,1),(264640955,150933590940851,1),(269233655,511573963408226,0),(270969300,375205200329032,1),(281685600,399662797493032,0),(283216500,150937769191282,1),(290666255,412214974929476,1),(293728055,207055041576101,0),(298320755,12813678385226,0),(306180000,152903111820532,1),(309241800,134669099649157,0),(315365400,123422972381782,1),(338124155,19255634781101,1),(339859800,456766919442907,1),(341390700,485482758970282,0),(342921600,438532907271532,1),(344452500,164585981894407,1),(345983400,369855100949407,0),(347514300,272461455099907,0),(349045200,427286780004157,1),(351902255,268854148695851,1),(353637900,8996357078782,0)])
set_option maxRecDepth 4096 in private def orb183 : Orbit := (580103632733625,11040147723466,[(10716300,154728531061966,0),(13778100,271448046099091,0),(16839900,287279972834716,1),(19901700,555330870324091,1),(22758755,273617645890838,1),(39598655,411737558446463,1),(54907655,548765613985838,0),(59500355,173712728903963,1),(62766900,247318006039966,1),(68890500,127650477058966,1),(71747555,106781893807838,0),(79606800,523557831151216,1),(88587455,244901806363463,1),(93384900,481302964622341,0),(107163000,413826201018091,1),(110224800,177439156999966,1),(113286600,495933848640091,1),(116143655,491552306334338,0),(120736355,494827877383088,0),(127064700,453678982111216,1),(129921755,198716254576088,1),(132983555,49568586156338,1),(148497300,160952116054591,1),(152885255,542978771799713,0),(162070655,19870075314338,0),(165337200,437191941165841,0),(174522600,358578235995841,0),(181972355,160173701902463,0),(195955200,292848443617591,0),(198812255,298293614458088,1),(206671500,562646312332966,1),(220244855,515354789288588,0),(223511400,258782504710591,1),(226573200,72839254843216,0),(227899355,394704588992963,0),(240351300,535022329821841,1),(243208355,254291776703213,1),(243413100,349079079954466,1),(249331955,132549719391338,0),(252393755,109511536348463,1),(254129400,265770389614591,0),(261783900,343183052066716,1),(264640955,143468289553838,1),(267907500,173071728934966,1),(270969300,542010214725841,1),(281480855,281588202109463,1),(287809200,238146407103466,1),(296789855,544725743025713,0),(298320755,419708114665088,0),(303118200,342527937856966,0),(313629755,102742022847713,1),(322815155,411955929849713,0),(330469655,240861935403338,0),(339655055,550075842405338,1),(342716855,577481453513213,1),(353637900,11040147723466,1)])
private def orb184 : Orbit := (580103632733625,19589764821499,[(168194255,80039346414782,1),(252598500,433949502488374,0),(319753355,494399084081657,1),(353637900,19589764821499,0)])
private def orb185 : Orbit := (580103632733625,25114561323724,[(67359600,135610491368224,1),(235553855,428101526054957,0),(336593255,510973473588332,0),(353637900,25114561323724,0)])
private def orb186 : Orbit := (580103632733625,29045246582224,[(74809355,10466217339332,1),(134719200,250037106671224,0),(226368455,424825955006207,1),(353637900,29045246582224,0)])
private def orb187 : Orbit := (580103632733625,31250797755049,[(2857055,67199107903682,1),(84199500,169370710310674,0),(134719200,252242657844049,0),(168399000,307490622866299,0),(204935855,232943002970432,0),(255455555,564430793103932,0),(305975255,315814950503807,0),(353637900,31250797755049,1)])
private def orb188 : Orbit := (580103632733625,32842514313682,[(1530900,515552501197807,0),(2857055,217231148967551,1),(10716300,561738052985182,1),(25820555,2681245274426,1),(68685755,182291724447551,0),(83994755,417586911449426,1),(97772855,490632145836551,1),(102365555,44171811891926,1),(103896455,382975044034301,1),(155947055,123659002674926,0),(183708000,48565255347682,1),(186769800,156440728553182,0),(191362500,343475835436807,0),(202078800,115714461847057,1),(206466755,206530950208301,0),(252598500,281458356913807,1),(276888155,53015853723551,0),(290871000,394028815289182,1),(293728055,274007713812551,1),(293932800,224463420665557,1),(305975255,134359201434176,1),(335062355,190480652069426,0),(342921600,260603887903432,1),(345983400,65816596204432,1),(347514300,119754332807182,0),(351902255,411472512158426,1),(352107000,407677027992307,0),(353637900,32842514313682,0)])
private def orb189 : Orbit := (580103632733625,33881796503416,[(7654500,186960150181666,0),(21432600,497811842708041,1),(22758755,555600638907563,1),(48784055,397608928656188,0),(54907655,23647900590563,1),(58174200,435575992781791,1),(85730400,73625391894916,1),(96446700,519976540137916,1),(97772855,356882661950063,0),(125329055,250426602865688,0),(160744500,121011986400166,1),(171460800,491697443417041,0),(175848755,84682707798938,1),(183503255,342360963633938,1),(189831600,359691930152416,0),(195750455,149320643160938,1),(215652155,163514784372188,1),(231165900,409480610093416,0),(257191200,304443965130166,0),(269233655,580058236071563,0),(283011755,135890801861063,1),(309241800,69148778128291,1),(322815155,391276157961938,1),(353637900,33881796503416,1)])
private def orb190 : Orbit := (580103632733625,35836597223299,[(76340255,136641214137182,1),(84199500,173956509778924,0),(126859955,468129004270682,0),(134719200,256828457312299,0),(168399000,312076422334549,1),(177379655,219513161670557,0),(227899355,551000951804057,1),(353637900,35836597223299,0)])
private def orb191 : Orbit := (580103632733625,37515662343232,[(3061800,145391135548732,1),(7654500,332426242432357,0),(9185400,462029670261232,1),(12247200,191576687336107,0),(24289655,136259032642451,0),(47253155,224371893853826,0),(50519700,203259557409982,1),(53376755,66270997900826,0),(71952300,327840442964107,1),(76545000,489653652772357,0),(77871155,190524326350076,0),(82463855,374611419289826,1),(82668600,200966657675857,0),(85525655,522558044991701,0),(99508500,62846745120232,1),(100834655,102083908033826,1),(107163000,382979222284732,0),(111550955,52404413794451,1),(111755700,469126740866857,0),(119410200,436152658976107,1),(120736355,370134805523201,0),(165132455,31004016275951,1),(178910555,356268221416826,1),(197281355,310737783839201,1),(206466755,73586439909701,1),(207997655,311502083750576,1),(230961155,172617871283576,1),(256986455,156458387443076,1),(295258955,378978847354826,0),(307710900,134472565386232,0),(312303600,296285775194482,1),(313629755,383892203927951,0),(321489000,519024606509482,1),(329143500,158165862638857,0),(330674400,413878775844607,0),(332205300,467816512447357,0),(333736200,496532351974732,1),(351902255,429859384312076,1),(353433155,516443645700701,0),(353637900,37515662343232,0)])
private def orb192 : Orbit := (580103632733625,40029328165699,[(292197155,488896124719757,1),(353637900,40029328165699,1)])
private def orb193 : Orbit := (580103632733625,44844040946566,[(3061800,363338732586691,1),(62562155,289100178381263,0),(65828700,271731928923316,0),(67154855,494150926033013,1),(108489155,347077785944138,0),(113286600,126187388657191,1),(172786955,342491986475888,1),(174317855,66142975663013,0),(179115300,201743894181691,0),(195955200,477983719292941,0),(209733300,486172646914816,1),(223306655,176748091409138,0),(237289500,325997222630941,0),(260253000,154684856781316,1),(272295455,463906486682888,1),(292401900,510084315570691,0),(301382555,408986078765513,1),(318222455,547105991321138,1),(333531455,179696105353013,0),(353637900,44844040946566,1)])
private def orb194 : Orbit := (580103632733625,45554124667924,[(50519700,128426072201299,0),(106958255,339726619159682,0),(157477955,91110776559557,0),(207997655,422598566693057,1),(319958100,570409792379299,1),(353637900,45554124667924,1)])
private def orb195 : Orbit := (580103632733625,64377739628074,[(114612755,521651835207257,1),(134719200,285369599717074,0),(266171855,355907940140507,1),(353637900,64377739628074,1)])
private def orb196 : Orbit := (580103632733625,91412119350424,[(84199500,229532031906049,0),(168399000,367651944461674,0),(235553855,461250305068307,0),(286073555,212634462468182,1),(336593255,544122252601682,1),(353637900,91412119350424,0)])
private def orb197 : Orbit := (580103632733625,108597948786199,[(87056555,464984456063882,1),(137576255,216368613463757,1),(202078800,440085738919699,0),(353637900,108597948786199,1)])
private def orb198 : Orbit := (580103632733625,120062447456824,[(50519700,202934394990199,0),(119205455,325117572282257,0),(134719200,341054307545824,0),(220244855,407989519815632,1),(235758600,506798202612574,1),(270764555,159373677215507,0),(353637900,120062447456824,1)])
private def orb199 : Orbit := (580103632733625,125150501152549,[(47253155,206738434580432,1),(84199500,263270413708174,1),(101039400,290894396219299,1),(198812255,40994539513682,0),(249331955,372482329647182,1),(353637900,125150501152549,1)])
private def orb200 : Orbit := (580103632733625,130675297654774,[(13573355,471928666687232,0),(165132455,306184771620482,1),(252598500,545035035321649,1),(353637900,130675297654774,1)])
private def orb201 : Orbit := (580103632733625,136986231208699,[(200343155,5749395029132,0),(353637900,136986231208699,0)])
private def orb202 : Orbit := (580103632733625,142161633465724,[(85525655,308543182775582,1),(353637900,142161633465724,1)])
private def orb203 : Orbit := (580103632733625,148035824213149,[(183503255,287514016642607,1),(353637900,148035824213149,0)])
private def orb204 : Orbit := (580103632733625,152141206594249,[(240146555,204183489162407,1),(353637900,152141206594249,1)])
private def orb205 : Orbit := (580103632733625,159085417217599,[(166663355,569278638256082,1),(202078800,490573207351099,1),(217183055,320662795655957,1),(353637900,159085417217599,0)])
private def orb206 : Orbit := (580103632733625,161116271267824,[(332000555,46694033138507,0),(353637900,161116271267824,0)])
private def orb207 : Orbit := (580103632733625,191448059179249,[(97772855,571375003727282,1),(353637900,191448059179249,1)])
private def orb208 : Orbit := (580103632733625,208459191492424,[(338124155,258820014255557,1),(353637900,208459191492424,1)])
private def orb209 : Orbit := (580103632733625,209636002384882,[(2857055,305627893003151,1),(45722255,207797504347151,1),(67154855,284991795396026,1),(79402055,69677591791526,0),(110020055,35830024287776,1),(132983555,527493238705151,1),(148292555,81797204671901,0),(163601555,14429626769276,0),(171256055,195131962958651,0),(172991700,377454425782507,1),(205140600,349939628973007,1),(215856900,223065843684757,0),(217387800,529222551041257,0),(226573200,373632926225632,0),(237289500,498978111691132,0),(260048255,500524370403776,1),(261783900,353106014320132,0),(269438400,320131932429382,1),(284542655,196005448571651,0),(313629755,100795516754651,0),(318427200,280606708441132,1),(323019900,543307506550882,1),(339859800,405187593995257,0),(353637900,209636002384882,0)])
private def orb210 : Orbit := (580103632733625,238987513666774,[(108489155,143061333392732,1),(353637900,238987513666774,0)])
private def orb211 : Orbit := (580103632733625,240537950629849,[(105427355,137885931135707,1),(353637900,240537950629849,1)])
private def orb212 : Orbit := (580103632733625,267878050316749,[(76340255,252661940683907,1),(117879300,461245927894624,0),(134719200,488869910405749,1),(227899355,86918045617157,1),(353637900,267878050316749,0)])
private def orb213 : Orbit := (580103632733625,274756749519124,[(237084755,209096845735532,0),(353637900,274756749519124,1)])
private def orb214 : Orbit := (580103632733625,277136997814549,[(16839900,304760980325674,1),(129921755,229012317711932,1),(332000555,394756212778682,0),(353637900,277136997814549,0)])
private def orb215 : Orbit := (580103632733625,279211526145424,[(223306655,253906657682432,1),(353637900,279211526145424,1)])
private def orb216 : Orbit := (580103632733625,283120374263599,[(67359600,393616304308099,0),(174317855,223705892612957,0),(275357255,306577840146332,1),(353637900,283120374263599,1)])
private def orb217 : Orbit := (580103632733625,290523164833774,[(330469655,26451004057232,0),(353637900,290523164833774,1)])
private def orb218 : Orbit := (580103632733625,296441029861849,[(50519700,379312977395224,1),(103896455,282666171490457,0),(151559100,545056872461974,1),(154416155,34050328890332,1),(255455555,116922276423707,0),(353637900,296441029861849,1)])
private def orb219 : Orbit := (580103632733625,332843542783624,[(22758755,124259555572907,1),(353637900,332843542783624,1)])
private def orb220 : Orbit := (580103632733625,334175608343449,[(117879300,527543485921324,1),(328938755,202938772163882,0),(353637900,334175608343449,0)])
private def orb221 : Orbit := (580103632733625,356558677176574,[(16839900,384182659687699,1),(105427355,485948110775882,0),(256986455,320204215709132,0),(353637900,356558677176574,1)])
private def orb222 : Orbit := (580103632733625,362127147959449,[(50519700,444999095492824,1),(100834655,196060072961507,1),(353433155,113188125428132,0),(353637900,362127147959449,0)])
private def orb223 : Orbit := (580103632733625,362345519362699,[(44191355,407661962710757,0),(353637900,362345519362699,1)])
private def orb224 : Orbit := (580103632733625,371582629720174,[(84199500,509702542275799,1),(260048255,43614996352682,0),(310567955,375102786486182,0),(353637900,371582629720174,0)])
private def orb225 : Orbit := (580103632733625,401412163404124,[(33679800,456660128426374,0),(120736355,348963729517157,1),(171256055,100347886917032,0),(353637900,401412163404124,1)])
private def orb226 : Orbit := (580103632733625,434975848083649,[(169725155,524010246362357,0),(353637900,434975848083649,1)])
private def orb227 : Orbit := (580103632733625,451135331924149,[(272295455,498133235077232,0),(353637900,451135331924149,1)])
private def orb228 : Orbit := (580103632733625,511296653519524,[(302913455,146336904441482,0),(353637900,511296653519524,0)])
private def orb229 : Orbit := (580103632733625,514703247410224,[(146761655,361607433765332,0),(353637900,514703247410224,0)])
private def orb230 : Orbit := (580103632733625,564426415930249,[(247801055,179289149191907,0),(353637900,564426415930249,0)])
private def orb231 : Orbit := (1826252177124375,33620759593892,[(6939455,380914332678706,1),(18711000,1077193432236392,1),(22453200,1651158402189767,1),(26195400,398871195018767,0),(44361455,1424487005321206,1),(81783455,641807500839331,1),(89812800,1025014798604267,1),(93555000,1598979768557642,1),(100494455,1163593837160581,0),(119205455,1685380173481831,0),(123492600,711942996811517,1),(130977000,33620759593892,1)])
private def orb232 : Orbit := (1826252177124375,58163278970267,[(3742200,632128248923642,1),(11226600,1780058188830392,1),(26195400,423413714395142,1),(28031855,1357459116268081,1),(48648600,214699179866642,1),(78586200,1153914585244892,0),(84164855,1096565948107456,0),(101039400,945200050716392,0),(102875855,1618352284428706,1),(121586855,313886443625581,0),(130977000,58163278970267,1)])
private def orb233 : Orbit := (1826252177124375,75487410294767,[(7484400,1223417350201517,0),(22453200,1693025052890642,1),(25310255,724303364289331,1),(37422000,336380578455392,0),(44021255,1246089700610581,0),(48648600,232023311191142,1),(52390800,805988281144517,1),(62732255,1767876036931831,1),(67359600,1275595983833642,1),(78586200,1171238716569392,0),(81443255,463410196128706,0),(100154255,985196532449956,1),(104781600,1536489151994267,0),(112266000,858166914776642,1),(118865255,1506982868771206,0),(123492600,753809647512392,1),(127234800,1327774617465767,1),(130977000,75487410294767,0)])
private def orb234 : Orbit := (1826252177124375,140865382078892,[(23949455,1349209529923081,1),(26195400,506115817503767,1),(33679800,1654045757410517,1),(52390800,871366252928642,0),(61371455,566530025441206,0),(63617400,767008985664392,1),(80082455,1088316361762456,0),(89812800,1132259421089267,1),(108523800,349579916607392,0),(117504455,305636857280581,1),(130977000,140865382078892,1)])
private def orb235 : Orbit := (1826252177124375,146227613203142,[(3742200,720192583156517,0),(7484400,1294157553109892,0),(7960055,1233715321093081,0),(26671055,1755501657414331,1),(29937600,1085443018581392,0),(45382055,451035816611206,1),(63617400,772371216788642,0),(64093055,972822152932456,0),(67359600,1346336186742017,0),(82804055,1494608489253706,0),(97297200,459299414995892,1),(101039400,1033264384949267,1),(101515055,190142648450581,0),(120226055,711928984771831,0),(130977000,146227613203142,0)])
private def orb236 : Orbit := (1826252177124375,154683439206767,[(2176655,151988311604956,1),(20887655,673774647926206,1),(56133000,1459149280009892,0),(58309655,1717347320568706,1),(74844000,676469775528017,0),(82328400,1824399715434767,1),(86070600,572112508263767,1),(95731655,934667816086831,0),(101039400,1041720210952892,0),(114442655,1456454152408081,1),(116008200,1511327913642017,0),(130977000,154683439206767,0)])
private def orb237 : Orbit := (1826252177124375,161076868624142,[(33679800,1674257243955767,1),(48648600,317612769520517,1),(64433255,1536887619271831,1),(83144255,232421778468706,1),(86070600,578505937681142,0),(101855255,754208114789956,1),(116008200,1517721343059392,1),(120566255,1275994451111206,0),(130977000,161076868624142,0)])
private def orb238 : Orbit := (1826252177124375,169120215310517,[(12382655,739771338686206,0),(31093655,1261557675007456,1),(52390800,899621086160267,0),(59875200,221298848942642,0),(68515655,478878170525581,0),(74844000,690906551631767,1),(87226655,1000664506846831,0),(93555000,1734479224274267,0),(130977000,169120215310517,0)])
private def orb239 : Orbit := (1826252177124375,191394098442017,[(3537455,173643475760581,1),(22248455,695429812081831,1),(26195400,556644533866892,0),(33679800,1704574473773642,1),(40959455,1217216148403081,1),(52390800,921894969291767,0),(59670455,1739002484724331,1),(67359600,1391502671980892,1),(78586200,1287145404716642,1),(97297200,504465900234767,1),(108523800,400108632970517,0),(112266000,974073602923892,0),(115803455,1478109316563706,0),(119750400,295751365706267,0),(130977000,191394098442017,0)])
private def orb240 : Orbit := (1826252177124375,493947677644892,[(26195400,859198113069767,0),(41164200,1328805815758892,1),(52390800,1224448548494642,1),(67359600,1694056251183767,1),(78586200,1589698983919517,1),(92329655,818142408963706,0),(108523800,702662212173392,0),(111040655,1339928745284956,0),(129751655,35462904481831,1),(130977000,493947677644892,1)])
private def orb241 : Orbit := (1826252177124375,909520589774267,[(3742200,1483485559727642,1),(3877655,295324874349331,0),(14968800,1379128292463392,0),(22588655,817111210670581,0),(26195400,1274771025199142,1),(37422000,1170413757934892,1),(41299655,1338897546991831,0),(60010655,34431706188706,0),(101039400,1796557361520392,1),(116143655,1599790715152456,0),(130977000,909520589774267,0)])
set_option maxRecDepth 4096 in private def q242_0 : { xs : List Point // Path 2900518163668125 (0,5266153814858,0) xs } := ⟨[(4387955,2324205852760669,0),(16635155,602674895239294,0),(18370800,2567745385251983,1),(24289655,1434124013113669,1),(28882355,268348276863544,0),(33475055,1624762248150919,1),(52050600,855058469562233,0),(64297800,2857633423066358,0),(94711055,1592552466171544,0),(96446700,2392174777038983,1),(117879300,2712416439905108,1),(123798155,2784751142214919,0),(132983555,1462075552729669,1),(148497300,1476434297510108,1),(150028200,2373067279254608,1),(154416155,2705591508536794,0),(157477955,1928407684370044,1),(163806300,1867319109327608,1),(172786955,943006727204419,1),(179115300,2005984950391358,0),(191157755,1072064226525169,1),(215856900,951578629798733,1),(244944000,458386815558608,0),(256986455,252407164426294,1),(269233655,1431394370573044,1),(278419055,865375693349044,1),(281685600,1673951231749733,0),(290666255,2296581870249544,0),(293728055,384412677690919,1),(309241800,1797440260287608,1),(316691555,1491555692168419,0),(324550800,2062215586728233,0),(325876955,547208558813794,0),(332000555,1262811647264044,1),(339859800,1192005544776983,1),(350371355,635212234323544,1),(356494955,468048925135669,0),(359761500,2128928050421108,1),(362823300,265018937980733,1),(405688500,274954836828608,1),(416200055,572212084485919,1),(422528400,2319129542651858,0),(456003455,1314238112729419,1),(462127055,1903731715802794,1),(468455400,2609017580466233,1),(476109900,156160793460608,0),(485295300,1752674122621358,0),(486621455,2622282818196919,0),(492745055,59039286848419,1),(508258800,1330125457332608,0),(517444200,1287215476593983,1),(518770355,2154531272435419,0),(520506000,936620188676108,0),(525098700,473781999487733,1),(534079355,1925787227531044,1),(554185800,2124451436654483,0),(557247600,1269418207229108,1),(558573755,1131024505402669,1),(561635555,353840681235919,1),(572556600,2795288387438483,1),(583068155,2227904063927419,0),(586129955,441844356745669,0),(598581900,2778801346493108,0),(621340655,2097427150485544,1),(630730800,1304466817450733,0),(639711455,713170825283794,0),(669003300,2281678846994483,1),(676453055,2484599648447794,1),(685843200,1425335389149608,0),(696354755,2729503177192669,0),(751671900,1895489020346858,0),(760652555,1794000085669669,0),(763919100,1880312207820983,0),(766776155,1500727291104919,1),(772899755,2594658835685794,0),(774430655,188315157572419,0),(792801455,1452358025285044,1),(808110455,2232489863395669,1),(814234055,1182560156569669,1),(828216900,2462708740288733,1),(829747800,2476575324395108,1),(831278700,1355456540109608,1),(846587700,1620231866550233,1),(863427600,763888408705358,1)], checkPathQM_sound (by decide +kernel)⟩
set_option maxRecDepth 4096 in private def q242_1 : { xs : List Point // Path 2900518163668125 (863427600,763888408705358,1) xs } := ⟨[(880062755,362903094470794,1),(881798400,1686944330243108,1),(901495355,975871623393544,0),(924663600,688004346075983,1),(929051555,412800960113419,1),(938236955,351220224396919,0),(944360555,1949589710485294,0),(959874300,502497839015108,1),(961200455,71158899728794,0),(964262255,2572821695360794,0),(976509455,851290737839419,1),(978245100,164458906784108,1),(990492300,2167033860288233,0),(1004270400,652409807346233,1),(1007332200,1310690402443358,1),(1016312855,1845535736836669,1),(1041012000,2498521650421733,1),(1043869055,2039121985817794,1),(1049992655,989192278991794,1),(1057647155,55108601589919,0),(1060708955,160691175061294,1),(1071630000,127554139634858,1),(1082141555,1025878674737794,1),(1086939000,1148986378336733,1),(1094388755,2204865880884544,1),(1106635955,1870539262508794,1),(1108371600,1973665982710358,1),(1137458700,1480474168470233,0),(1138989600,2503216635591608,1),(1149705900,708640443683108,1),(1151236800,2488039823065733,1),(1160217455,2898522643308169,1),(1166545800,2752815149506358,0),(1169402855,1323628083069169,0),(1215534600,169918191865358,0),(1235436300,1106840697509483,0),(1253807100,1525458677539733,1),(1265849555,550920872669044,0),(1269116100,2294671945487858,1),(1279832400,1635081121971233,0),(1290343955,1647800431193794,1),(1308714755,2533514842775794,0),(1311981300,1295731961320733,1),(1314838355,1231366165196044,1),(1344130200,1586930227554608,0),(1345661100,2483563209299108,0),(1360970100,730586769709733,1),(1377605255,2071659324902044,1),(1382402700,2816361227852108,1),(1405161455,1130260205491294,0),(1411285055,1215315867057169,1),(1414551600,585369786548483,1),(1425063155,1122944763482419,0),(1460478600,2640790619639108,1),(1478849400,537218892131858,1),(1480380300,1433851873876358,1),(1491096600,900370535736608,1),(1510998300,71760246104483,0),(1515386255,1652386230662044,0),(1524571655,1086367553438044,1),(1526307300,210426087168233,0),(1530900000,1765339664009858,1),(1542942455,2476519906527544,1),(1555394400,2239423980465608,1),(1556925300,613867254672608,1),(1558251455,230024095593169,0),(1573560455,2649579243603169,1),(1576622255,1620176448682669,1),(1589074200,526737064775858,1),(1595197800,1591079284216358,0),(1604178455,804886814648794,1),(1611832955,627460049508169,0),(1636327355,2733215491047919,0),(1641124800,2133186292784483,1),(1642450955,2439942696483169,0),(1659495600,1038490448292233,0),(1666945355,2149617915862294,0),(1691644500,2464674082917983,0),(1700829900,530121821526233,0),(1708279655,2124723575891794,1),(1711341455,1095320780971294,0),(1736040600,2236257595118483,1),(1757268455,409088646258169,1)], checkPathQM_sound (by decide +kernel)⟩
private def q242_2 : { xs : List Point // Path 2900518163668125 (1757268455,409088646258169,1) xs } := ⟨[(1768189500,5266153814858,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb242 : Orbit := (2900518163668125,5266153814858,q242_0.1 ++ (q242_1.1 ++ (q242_2.1)))
private lemma orb242_ok : OrbitValid orb242 := ⟨by decide, by decide, Path.trans (q242_0.2) (Path.trans (q242_1.2) (q242_2.2)), by decide +kernel⟩
private def q243_0 : { xs : List Point // Path 2900518163668125 (0,8053829182298,0) xs } := ⟨[(286278300,1195885077160673,1),(538876800,367165601826923,0),(572556600,2383716325139048,0),(825155100,1554996849805298,0),(838728455,2005690935046339,1)], checkPathQM_sound (by decide +kernel)⟩
private def q243_1 : { xs : List Point // Path 2900518163668125 (838728455,2005690935046339,1) xs } := ⟨[(1380871800,1472124902271923,1),(1431391500,146173741737923,0),(1448231400,2604708185228048,1),(1768189500,8053829182298,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb243 : Orbit := (2900518163668125,8053829182298,q243_0.1 ++ (q243_1.1))
private lemma orb243_ok : OrbitValid orb243 := ⟨by decide, by decide, Path.trans (q243_0.2) (q243_1.2), by decide +kernel⟩
private def q244_0 : { xs : List Point // Path 2900518163668125 (0,100752489861923,0) xs } := ⟨[(84199500,791352052640048,1),(269438400,1730567458018298,1),(437837400,211248419906423,0),(544795655,2154729417764464,0)], checkPathQM_sound (by decide +kernel)⟩
private def q244_1 : { xs : List Point // Path 2900518163668125 (544795655,2154729417764464,0) xs } := ⟨[(1094593500,376992314973173,0),(1313512200,432240279995423,0),(1582950600,2062055248151798,1)], checkPathQM_sound (by decide +kernel)⟩
private def q244_2 : { xs : List Point // Path 2900518163668125 (1582950600,2062055248151798,1) xs } := ⟨[(1768189500,100752489861923,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb244 : Orbit := (2900518163668125,100752489861923,q244_0.1 ++ (q244_1.1 ++ (q244_2.1)))
private lemma orb244_ok : OrbitValid orb244 := ⟨by decide, by decide, Path.trans (q244_0.2) (Path.trans (q244_1.2) (q244_2.2)), by decide +kernel⟩
private def q245_0 : { xs : List Point // Path 2900518163668125 (0,165936353732048,0) xs } := ⟨[(656756100,331680248798798,0),(943034400,1519511496777173,0),(993554100,193560336243173,1),(1010394000,2652094779733298,1)], checkPathQM_sound (by decide +kernel)⟩
private def q245_1 : { xs : List Point // Path 2900518163668125 (1010394000,2652094779733298,1) xs } := ⟨[(1077753600,884159899021298,1),(1128273300,2458726902155423,1),(1262992500,1823375304399548,1),(1397711700,1188023706643673,0),(1481911200,1878623269421798,1),(1568967755,928028060007589,0),(1633470300,801287951487923,1),(1751349600,607920073910048,0),(1768189500,165936353732048,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb245 : Orbit := (2900518163668125,165936353732048,q245_0.1 ++ (q245_1.1))
private lemma orb245_ok : OrbitValid orb245 := ⟨by decide, by decide, Path.trans (q245_0.2) (q245_1.2), by decide +kernel⟩
private def q246_0 : { xs : List Point // Path 2900518163668125 (0,182095837572548,0) xs } := ⟨[(84199500,872695400350673,1),(93180155,2372554892506339,1),(471517200,2309142490929173,0),(488357100,1867158770751173,0),(757795500,596455575239423,0)], checkPathQM_sound (by decide +kernel)⟩
private def q246_1 : { xs : List Point // Path 2900518163668125 (757795500,596455575239423,0) xs } := ⟨[(1077753600,900319382861798,0),(1414551600,762199470306173,0),(1431391500,320215750128173,0),(1650310200,375463715150423,1),(1768189500,182095837572548,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb246 : Orbit := (2900518163668125,182095837572548,q246_0.1 ++ (q246_1.1))
private lemma orb246_ok : OrbitValid orb246 := ⟨by decide, by decide, Path.trans (q246_0.2) (q246_1.2), by decide +kernel⟩
private def q247_0 : { xs : List Point // Path 2900518163668125 (0,184934665814798,0) xs } := ⟨[(67359600,1317517948770923,1),(454677300,2753965039349423,0),(875674800,405926525903798,0)], checkPathQM_sound (by decide +kernel)⟩
private def q247_1 : { xs : List Point // Path 2900518163668125 (875674800,405926525903798,0) xs } := ⟨[(1128273300,2477725214238173,0),(1458742955,1157318033420089,1),(1768189500,184934665814798,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb247 : Orbit := (2900518163668125,184934665814798,q247_0.1 ++ (q247_1.1))
private lemma orb247_ok : OrbitValid orb247 := ⟨by decide, by decide, Path.trans (q247_0.2) (q247_1.2), by decide +kernel⟩
private def q248_0 : { xs : List Point // Path 2900518163668125 (0,244440873200423,0) xs } := ⟨[(319958100,548304680822798,0),(926194500,2039999736423548,0)], checkPathQM_sound (by decide +kernel)⟩
private def q248_1 : { xs : List Point // Path 2900518163668125 (926194500,2039999736423548,0) xs } := ⟨[(1060913700,1404648138667673,0),(1279832400,1459896103689923,1),(1296672300,1017912383511923,1),(1414551600,824544505934048,1),(1519978955,1604433481574464,0),(1768189500,244440873200423,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb248 : Orbit := (2900518163668125,244440873200423,q248_0.1 ++ (q248_1.1))
private lemma orb248_ok : OrbitValid orb248 := ⟨by decide, by decide, Path.trans (q248_0.2) (q248_1.2), by decide +kernel⟩
private def q249_0 : { xs : List Point // Path 2900518163668125 (0,505940628592298,0) xs } := ⟨[(202078800,1003172313792548,1),(387317700,1942387719170798,0),(724115700,1804267806615173,0),(815764955,1570039985562589,0)], checkPathQM_sound (by decide +kernel)⟩
private def q249_1 : { xs : List Point // Path 2900518163668125 (815764955,1570039985562589,0) xs } := ⟨[(1094593500,782180453703548,0),(1296672300,1279412138903798,1),(1414551600,1086044261325923,1),(1768189500,505940628592298,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb249 : Orbit := (2900518163668125,505940628592298,q249_0.1 ++ (q249_1.1))
private lemma orb249_ok : OrbitValid orb249 := ⟨by decide, by decide, Path.trans (q249_0.2) (q249_1.2), by decide +kernel⟩
private def q250_0 : { xs : List Point // Path 2900518163668125 (0,548195495121173,0) xs } := ⟨[(218918700,603443460143423,1),(353637900,2868610026055673,1),(538876800,907307267765798,0),(707275800,2288506393322048,0),(825155100,2095138515744173,0),(875470055,584093099888839,1),(1027233900,2592370200944423,0)], checkPathQM_sound (by decide +kernel)⟩
private def q250_1 : { xs : List Point // Path 2900518163668125 (1027233900,2592370200944423,0) xs } := ⟨[(1515591000,1376914970454923,1),(1582950600,2509498253411048,0),(1700829900,2316130375833173,1),(1768189500,548195495121173,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb250 : Orbit := (2900518163668125,548195495121173,q250_0.1 ++ (q250_1.1))
private lemma orb250_ok : OrbitValid orb250 := ⟨by decide, by decide, Path.trans (q250_0.2) (q250_1.2), by decide +kernel⟩
private def q251_0 : { xs : List Point // Path 2900518163668125 (0,707497433792048,0) xs } := ⟨[(488357100,2392560366970673,0),(505197000,1950576646792673,0),(520301255,1547110988221339,0),(690435900,2889792052170923,0),(825155100,2254440454415048,0)], checkPathQM_sound (by decide +kernel)⟩
private def q251_1 : { xs : List Point // Path 2900518163668125 (825155100,2254440454415048,0) xs } := ⟨[(1380871800,2171568506881673,1),(1768189500,707497433792048,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb251 : Orbit := (2900518163668125,707497433792048,q251_0.1 ++ (q251_1.1))
private lemma orb251_ok : OrbitValid orb251 := ⟨by decide, by decide, Path.trans (q251_0.2) (q251_1.2), by decide +kernel⟩
private def q252_0 : { xs : List Point // Path 2900518163668125 (0,836336561709548,0) xs } := ⟨[(740955600,1692680019554423,0),(875674800,1057328421798548,1)], checkPathQM_sound (by decide +kernel)⟩
private def q252_1 : { xs : List Point // Path 2900518163668125 (875674800,1057328421798548,1) xs } := ⟨[(1313512200,1167824351843048,0),(1561313255,2085942425740714,1),(1582950600,2797639319999423,0),(1768189500,836336561709548,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb252 : Orbit := (2900518163668125,836336561709548,q252_0.1 ++ (q252_1.1))
private lemma orb252_ok : OrbitValid orb252 := ⟨by decide, by decide, Path.trans (q252_0.2) (q252_1.2), by decide +kernel⟩
private def q253_0 : { xs : List Point // Path 2900518163668125 (0,1072286862921173,0) xs } := ⟨[(67359600,2204870145877298,1),(606236400,2563981918521923,1),(825155100,2619229883544173,1),(944360555,882170065325089,1)], checkPathQM_sound (by decide +kernel)⟩
private def q253_1 : { xs : List Point // Path 2900518163668125 (944360555,882170065325089,1) xs } := ⟨[(1161953100,2481109970988548,1),(1212472800,1155158810454548,0),(1414551600,1652390495654798,0),(1481911200,2784973778610923,0),(1768189500,1072286862921173,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb253 : Orbit := (2900518163668125,1072286862921173,q253_0.1 ++ (q253_1.1))
private lemma orb253_ok : OrbitValid orb253 := ⟨by decide, by decide, Path.trans (q253_0.2) (q253_1.2), by decide +kernel⟩
private def q254_0 : { xs : List Point // Path 3287253918823875 (0,71582790343952,0) xs } := ⟨[(15309000,1411728092089202,1),(25515000,2162234209825577,1),(31638600,1068957779454452,0),(41844600,961919396628077,0),(61031255,265657340154286,0),(64297800,2527278405591827,1),(72462600,3070513666410077,0),(78586200,2263085402893202,1),(107163000,2592243898058702,0),(152885255,1310673690407161,0),(158193000,2628748317635327,0),(162275400,2757441864617327,1),(164316600,249155136420077,0),(170440200,3157753042008452,1),(174522600,713813087302202,1),(191668055,1272313113902911,1),(201058200,2550789726675077,0),(203099400,2472212416738952,1),(205140600,1536090606240077,1),(207181800,2600905963720952,0),(211059455,252664241660911,1),(217387800,2350943497467452,0),(229635000,879011053860827,1),(289645655,1348415547935536,0),(348840455,176561807628286,1),(384561455,479734105807036,1),(449879855,2054992618384786,1),(456003455,371458285028911,0),(482539055,1127532873548161,1),(580516655,1346559391007911,1),(619299455,3023287815629161,1),(645835055,1921349319595786,1),(717277055,2241845749099036,1),(746874455,512526211528411,0),(880573055,891800943739786,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_1 : { xs : List Point // Path 3287253918823875 (880573055,891800943739786,0) xs } := ⟨[(1070404655,1441223394316786,0),(1103063855,2514700817459911,0),(1135723055,1301392905769036,1),(1168382255,802705411213786,1),(1178793000,71582790343952,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb254 : Orbit := (3287253918823875,71582790343952,q254_0.1 ++ (q254_1.1))
private lemma orb254_ok : OrbitValid orb254 := ⟨by decide, by decide, Path.trans (q254_0.2) (q254_1.2), by decide +kernel⟩
private def q255_0 : { xs : List Point // Path 3287253918823875 (0,127638729558227,0) xs } := ⟨[(24494400,2471964929148602,1),(36741600,2715121486667477,0),(42865200,2193541390004852,0),(51845855,740091050855236,0),(77565600,1286499371372102,0),(79606800,2780086979134352,0),(114102455,2656882438115986,1),(128595600,2895168708647102,0),(146761655,2015270860133611,1),(171460800,2245513783978352,0),(222286055,2452086457101361,0),(231676200,3286199101400102,1),(233717400,2350077290901227,0),(254945255,1238778545410486,0),(437632655,1298794286070361,0),(443756255,2473741621256986,0),(639711455,1768401988759486,0),(737689055,3273745257063361,1),(930582455,909001331269111,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_1 : { xs : List Point // Path 3287253918823875 (930582455,909001331269111,1) xs } := ⟨[(1178793000,127638729558227,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb255 : Orbit := (3287253918823875,127638729558227,q255_0.1 ++ (q255_1.1))
private lemma orb255_ok : OrbitValid orb255 := ⟨by decide, by decide, Path.trans (q255_0.2) (q255_1.2), by decide +kernel⟩
private def q256_0 : { xs : List Point // Path 3287253918823875 (0,147932711966927,0) xs } := ⟨[(14288400,3170993628092177,0),(52050600,2789244019977302,1),(57153600,1663794202860677,0),(70421400,509883312853802,0),(92874600,2075242321817552,1),(98998200,839041808019302,0),(164316600,754277308324427,1),(174522600,1504783426060802,1),(207181800,1248015051072677,1),(221470200,2413062882645302,0),(223306655,1529823951662086,0),(233717400,369434105330177,0),(304954655,426029298701086,0),(347819855,2504925057641086,0),(517239455,471814502915836,0),(569290055,954415304098336,0),(576434255,2587214681432461,0),(772389455,2453571382643461,1),(797904455,2037173511879586,1),(840769655,1686359852558461,1),(876490655,3132924818154211,0),(974468255,2923179085332586,0)], checkPathQM_sound (by decide +kernel)⟩
private def q256_1 : { xs : List Point // Path 3287253918823875 (974468255,2923179085332586,0) xs } := ⟨[(1004065655,1050935464334836,0),(1178793000,147932711966927,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb256 : Orbit := (3287253918823875,147932711966927,q256_0.1 ++ (q256_1.1))
private lemma orb256_ok : OrbitValid orb256 := ⟨by decide, by decide, Path.trans (q256_0.2) (q256_1.2), by decide +kernel⟩
set_option maxRecDepth 4096 in private def q257_0 : { xs : List Point // Path 3287253918823875 (0,181591024254527,0) xs } := ⟨[(2041200,3247343549715152,1),(4082400,453208654663652,0),(6123600,374631344727527,1),(30413255,2170321835487886,0),(38782800,1261255637156402,0),(46947600,3090807648818777,1),(51030000,218095443831152,0),(60010655,1584394965334261,1),(70216655,1160572466859886,1),(81648000,3041310130748777,1),(83689200,1104719736260027,1),(92669855,1943251971341761,1),(97977600,2412691651259777,1),(102875855,376036805450386,1),(103080600,429697333580402,0),(105121800,922816357352777,1),(119410200,1373243771789777,1),(121451400,722970128145152,1),(135535055,1592438312020636,1),(137781000,380199815510402,0),(143904600,2288329137108902,1),(145945800,494662826047277,0),(150028200,766280456456402,0),(164316600,1216707870893402,0),(180646200,3160722893092652,0),(188811000,2131793236212527,1),(190852200,338126925150902,1),(203099400,1438827983232527,1),(203915255,2254467616206886,0),(207181800,3139686447912902,1),(223511400,2225219801569652,0),(229635000,1417791538052777,0),(231676200,2625530978960777,1),(233717400,1975257335316152,1),(321284255,1739693428278886,0),(402932255,3208532277006136,1),(435591455,1566452115033886,1),(465188855,1409297495161636,0),(552960455,3195539178512761,1),(595825655,2844725519191636,1),(628484855,2203113941209261,1),(664205855,219500904554011,0),(683597255,1486637367146011,1),(696865055,1435902411124261,0),(748915655,918034628316886,1),(824440055,783153891576136,0),(889758455,1786716070445386,0)], checkPathQM_sound (by decide +kernel)⟩
private def q257_1 : { xs : List Point // Path 3287253918823875 (889758455,1786716070445386,0) xs } := ⟨[(958138655,19035956370511,0),(1056116255,809758807538761,0),(1088775455,168147229556386,1),(1111228655,950826734038261,1),(1143887855,2738924574317011,0),(1151032055,1084470032827261,0),(1154093855,314164907862886,0),(1176547055,1096844412344761,0),(1178793000,181591024254527,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb257 : Orbit := (3287253918823875,181591024254527,q257_0.1 ++ (q257_1.1))
private lemma orb257_ok : OrbitValid orb257 := ⟨by decide, by decide, Path.trans (q257_0.2) (q257_1.2), by decide +kernel⟩
private def q258_0 : { xs : List Point // Path 3287253918823875 (0,306819744971627,0) xs } := ⟨[(815855,246229564311811,1),(6123600,499860065444627,0),(8164800,2850992173769627,0),(12247200,1407520803053252,0),(77565600,2037376720494002,1),(81648000,3166538851465877,1),(101855255,2124660375068311,1),(132678000,1630878353344127,0),(200037600,3039701461411502,1),(214326000,2346736208431502,0),(219429000,2221754975304752,1),(220449600,1968080195196002,0),(224532000,2811394159313627,0),(229430255,1471911855520186,0),(231676200,2750759699677877,1),(233717400,2100486056033252,1),(311078255,511041285986311,0),(327407855,1690938372979936,0),(336593255,1952656499775061,1),(392726255,2265728301567811,0),(398849855,2868979303045936,1),(434570855,3172151601224686,1),(464168255,2586224731071061,0),(467230055,1958843689533811,0),(507033455,1377866571187186,1),(532548455,532696450141936,1),(539692655,2594268077757436,0)], checkPathQM_sound (by decide +kernel)⟩
private def q258_1 : { xs : List Point // Path 3287253918823875 (539692655,2594268077757436,0) xs } := ⟨[(1178793000,306819744971627,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb258 : Orbit := (3287253918823875,306819744971627,q258_0.1 ++ (q258_1.1))
private lemma orb258_ok : OrbitValid orb258 := ⟨by decide, by decide, Path.trans (q258_0.2) (q258_1.2), by decide +kernel⟩
private def q259_0 : { xs : List Point // Path 3792985290950625 (0,16626868560208,0) xs } := ⟨[(15104255,472260837243344,1),(33679800,3520622804009833,0),(79402055,2685085457576594,0),(134719200,2653654737506833,1),(143699855,3413698442320469,0),(165337200,531924587929333,0),(168399000,2364665382005833,1),(207997655,184413732159344,0),(211264200,1472139462422458,0),(217387800,3653409414986083,1),(241882200,2153920180069333,1),(263314800,2779587845981083,0),(269438400,1497697315502833,1),(272295455,1572676332720719,1),(287809200,2764310246653708,1),(336593255,2631114125373344,0),(345983400,316182040418458,1),(364354200,1912619779478083,0),(382725000,2189758286902708,1),(388848600,1897342180150708,1),(400891055,1545690666619094,0),(465188855,3593602882997969,0),(722380055,1230857895433469,0),(744017400,2088097999789708,1),(777697200,1799108644288708,1),(786677855,3443682515766719,0),(808315200,666852918437458,0),(848118600,745097072001958,1),(850975655,379310209559969,1),(906292800,1760129348808583,0),(915273455,943010790349469,0),(967528800,1639479148512958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_1 : { xs : List Point // Path 3792985290950625 (967528800,1639479148512958,1) xs } := ⟨[(979571255,2331273390910844,1),(988961400,780935178835333,1),(1001208600,1350489793011958,0),(1007332200,893161282305583,0),(1043869055,3389711183563469,0),(1096124400,3414536296530958,1),(1108166855,2304287724809219,0),(1154298600,966408090295708,0),(1172464655,559214650237469,0),(1236762455,2112389654753219,1),(1261461600,2280709976356333,0),(1316574000,968264247223333,0),(1350253800,679274891722333,0),(1365358055,1590666776788469,1),(1429655855,1989454953623594,0),(1451293200,3605292116169958,0),(1558251455,1137907267750094,0),(1567641600,3161670610467583,0),(1622549255,1701607848539594,0),(1674804600,3156673264893208,1),(1680928200,2699344754186833,0),(1686847055,3089870449100969,1),(1711546200,1732001432289958,1),(1751144855,355322950802969,1),(1751349600,161121546310708,1),(1806462000,1652186684402083,0),(1815442655,3062884782999344,1),(1821771000,426409205658958,1),(1870759800,560766410958583,1),(1879740455,1317811708427594,0),(1889130600,3641415785607583,1),(1904439600,271777055457583,1),(1910563200,1133747776386208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_2 : { xs : List Point // Path 3792985290950625 (1910563200,1133747776386208,1) xs } := ⟨[(1944038255,2870986712943344,1),(1965675600,3779199742158208,0),(2008336055,3104862485824094,1),(2063653200,749666073669958,0),(2072633855,2349263834978594,1),(2094271200,1431446791316833,0),(2118765600,2735468423624458,0),(2124889200,1618490297100583,0),(2136931655,2748052011813719,1),(2201229455,1167891341196344,0),(2265527255,1896504325940219,0),(2290226400,3123262440195958,0),(2317782600,323178324222583,1),(2329825055,2460204906729719,0),(2379018600,532352931835708,0),(2385142200,3538184904171208,0),(2394122855,55482216340469,1),(2394327600,3099560744043208,1),(2455563600,3638560159565083,1),(2458420655,1113920008993094,0),(2461687200,2521582033041208,1),(2489243400,3349570804064083,0),(2513737800,3169380800782333,0),(2538232200,2659365989591833,0),(2578035600,2077960527338833,0),(2584159200,2939931248267458,1),(2596406400,1365624611037208,0),(2633148000,600602394251458,0),(2651314055,3629583771133469,0),(2703569400,2844838901052208,1),(2709693000,1233123562665208,1),(2715611855,70474253063594,1),(2737249200,2555849545551208,1),(2761743600,2870396754132583,0),(2801547000,2948640907697083,1),(2832165000,3135684413480833,0),(2844412200,77166140661208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_3 : { xs : List Point // Path 3792985290950625 (2844412200,77166140661208,1) xs } := ⟨[(2908505255,1926488399386469,1),(2927080800,3385694473501708,1),(2972803055,2655101384130344,0),(2997502200,847471265625583,1),(3015873000,2114084196776458,1),(3037100855,3218801964919844,0),(3040367400,3747930636992833,1),(3086294400,2049547048215958,1),(3101398655,814079274530594,1),(3104665200,347736708188083,0),(3123036000,2109086851202083,1),(3165696455,1872517067183219,0),(3181210200,980257876601833,0),(3187333800,1182578981712958,1),(3214890000,691268521100833,1),(3221013600,893589626211958,1),(3229994255,787093608428969,1),(3239384400,2984764577134708,1),(3294292055,2835005824807844,0),(3358589855,595195538372969,0),(3380227200,3020602683968083,1),(3410845200,569047726481833,1),(3422887655,829071311253719,0),(3456772200,2663649428655583,0),(3459834000,3012178587142708,0),(3487185455,73472660408219,1),(3511884600,3495064950929458,0),(3536379000,16626868560208,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb259 : Orbit := (3792985290950625,16626868560208,q259_0.1 ++ (q259_1.1 ++ (q259_2.1 ++ (q259_3.1))))
private lemma orb259_ok : OrbitValid orb259 := ⟨by decide, by decide, Path.trans (q259_0.2) (Path.trans (q259_1.2) (Path.trans (q259_2.2) (q259_3.2))), by decide +kernel⟩
private def orb260 : Orbit := (5478756531373125,33018585462154,[(113081855,1298664783489947,0),(135535055,3959775098728322,1),(168399000,1598377594425904,1),(180441455,3803239197831947,0),(190852200,1441841693529529,1),(202894655,985592981697197,1),(235758600,1128769891736779,0),(258211800,972233990840404,1),(371293655,1768272486179072,1),(392931000,33018585462154,1)])
private def orb261 : Orbit := (5478756531373125,71379161966404,[(2857055,4084137612879197,0),(33679800,2575953576308404,1),(47763455,3927601711982822,1),(70216655,1109955495848072,0),(81443255,5179888919153822,0),(89812800,4923992089754029,0),(126349655,5023353018257447,0),(137576255,3614529910190072,0),(148802855,2205706802122697,1),(157172400,4454384387064904,0),(204935855,640347793158947,0),(213305400,1323666369137404,0),(224532000,3984776684375779,1),(235758600,1167130468241029,0),(272295455,3144922207500947,0),(280665000,854058666448279,1),(291891600,3515168981686654,0),(314344800,3358633080790279,1),(328428455,1579563198537197,1),(359251200,3045561278997529,0),(362108255,2831850405708197,0),(370477800,227915062862779,0),(384561455,14204189573447,1),(392931000,71379161966404,1)])
private def orb262 : Orbit := (5478756531373125,117783085157029,[(15104255,5136578590842572,0),(44906400,5283467814737404,1),(71237255,3571219581878822,1),(89812800,4970396012944654,0),(149823455,4666970888153447,1),(190852200,1526606193224404,1),(217183055,1692788771122322,1),(258211800,1056998490535279,1),(318222455,5449650392635322,0),(336798000,3248501103084529,0),(363128855,5293114491738947,0),(392931000,117783085157029,0)])
private def orb263 : Orbit := (5478756531373125,140675687264404,[(13063055,3487692520135697,0),(78586200,2332178299813654,1),(134719200,4680216813259279,0),(145945800,1862570597124529,1),(147782255,3018084817446572,1),(179625600,4367145011466529,0),(203915255,1452725808482822,0),(235758600,1236426993539029,1),(237595055,2705013015653822,0),(248821655,1296189907586447,1),(304954655,5209587429995822,1),(370477800,297211588160779,1),(383540855,826582204897322,1),(392931000,140675687264404,1)])
private def orb264 : Orbit := (5478756531373125,454366208033029,[(51845855,4938588518562572,0),(123492600,2332797018789529,1),(175338455,399047392567697,1),(213305400,1706653415204029,0),(224532000,4367763730442404,1),(231471455,4312444914977072,1),(258211800,1393581613411279,0),(265151255,85975590774947,1),(303118200,1080509811618529,1),(310057655,5408196221251697,1),(336798000,3585084225960529,0),(343737455,1181726897049572,1),(354964055,5251660320355322,1),(392931000,454366208033029,1)])
private def orb265 : Orbit := (5478756531373125,463028273695279,[(11021855,4847018110133072,0),(44701655,620548785930947,1),(78586200,2654530886244529,0),(89608055,464012885034572,0),(89812800,5315641201482904,0),(123492600,2341459084451779,0),(134514455,307476984138197,0),(190852200,1871851381762654,0),(201874055,2812051398480197,0),(235553855,4064338605651197,1),(235758600,1558779579969904,1),(246780455,2655515497583822,1),(280665000,1245707778177154,0),(314344800,3750282192519154,1),(325366655,3751266803858447,1),(325571400,932635976384404,1),(336798000,3593746291622779,0),(381499655,2185907794894697,1),(392726255,777084686827322,0),(392931000,463028273695279,0)])
private def orb266 : Orbit := (5478756531373125,613995703808779,[(54907655,303145951307072,0),(66134255,4373079374612822,0),(78586200,2805498316358029,0),(223306655,1085825455788947,0),(235758600,1709747010083404,0),(246985200,4370857325321779,1),(301892855,2181576762063572,0),(314344800,3901249622632654,1),(325571400,1083603406497904,0),(336798000,3744713721736279,0),(358025855,616217753099822,1),(369252455,4686151176405572,0),(380479055,3277328068338197,0),(392931000,613995703808779,0)])
private def orb267 : Orbit := (5478756531373125,865195608014029,[(56133000,3213234121459654,1),(123492600,2743626418770529,1),(157172400,5248200833112529,0),(162070655,233849426009072,0),(168399000,2430554616977779,1),(173297255,4303782849314822,0),(206977055,77313525112697,0),(274336655,2581887939454697,1),(330469655,1016528930490947,1),(392931000,865195608014029,0)])
private def orb268 : Orbit := (5478756531373125,997601468851279,[(30413255,1771366081058447,0),(41639855,362542972991072,1),(78586200,3189104081400529,0),(86546255,206007072094697,1),(123492600,2876032279607779,0),(131452655,49471171198322,0),(168399000,2562960477815029,1),(179625600,5224070793053404,0),(210038855,1145222477472947,1),(213305400,2249888676022279,0),(254945255,988686576576572,0),(299851655,832150675680197,0),(303118200,1623745072436779,0),(348024600,1310673270644029,0),(389664455,519078873887447,0),(392931000,997601468851279,0)])
private def orb269 : Orbit := (5478756531373125,1016781757103404,[(8980655,2272528451517197,1),(31433855,4933638766755572,0),(56133000,3364820270549029,0),(65113655,707169442553447,0),(110020055,550633541657072,0),(121246655,4620566964962822,0),(199832855,237561739864322,1),(202078800,5086715180409154,1),(280665000,1799461261585279,1),(291891600,4460571576823654,0),(336798000,4147499775030904,0),(345778655,3837887460480947,1),(370477800,1173317657999779,1),(392931000,1016781757103404,1)])
private def orb270 : Orbit := (5478756531373125,1762338123032779,[(11226600,4423448438271154,0),(28372055,3232780302075197,0),(39598655,1823957194007822,1),(73278455,3076244401178822,0),(78586200,3953840735582029,0),(95731655,258598185044072,0),(145945800,3484233032892904,1),(151864655,4171995707453447,1),(280665000,2545017627514654,1),(286583855,3702388004764322,0),(336798000,4893056140960279,1),(353943455,728205887733197,0),(359251200,4736520240063904,1),(392931000,1762338123032779,1)])
private def q271_0 : { xs : List Point // Path 9861761756471625 (0,173178713447342,0) xs } := ⟨[(64297800,3954170375019467,1),(128595600,3876211784059217,0),(137576255,5865320334162181,0),(192893400,3369480942817592,0),(257191200,5006611352982842,0),(296789855,484321400977306,0),(321489000,5786197262585342,1),(385582055,1449523003342306,1),(385786800,991743918529967,1),(403952855,5759519389287556,0),(450084600,4343963329820717,1),(514382400,6409865990267342,0),(578680200,5045590648462967,0),(633587855,5180398427868556,1),(642978000,1108681804970342,1),(749936255,3177605102961181,1),(838728455,6715440207014431,0),(890779055,8493638543679181,1),(979571255,7743751144918681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q271_1 : { xs : List Point // Path 9861761756471625 (979571255,7743751144918681,1) xs } := ⟨[(1175526455,1549755477434056,1),(1582745855,2472265470463681,0),(1812380855,1893144509044681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q271_2 : { xs : List Point // Path 9861761756471625 (1812380855,1893144509044681,1) xs } := ⟨[(2397184655,29562953709181,1),(2841145655,8285748967785181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q271_3 : { xs : List Point // Path 9861761756471625 (2841145655,8285748967785181,1) xs } := ⟨[(3089151455,8586446390060431,0),(3159572855,953929103666431,0),(3318786455,289424923576681,0),(3355528055,4192922942372056,1),(3407578655,4256032277911306,0),(3514741655,7816141265096056,0),(3536379000,173178713447342,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb271 : Orbit := (9861761756471625,173178713447342,q271_0.1 ++ (q271_1.1 ++ (q271_2.1 ++ (q271_3.1))))
private lemma orb271_ok : OrbitValid orb271 := ⟨by decide, by decide, Path.trans (q271_0.2) (Path.trans (q271_1.2) (Path.trans (q271_2.2) (q271_3.2))), by decide +kernel⟩
private def q272_0 : { xs : List Point // Path 9861761756471625 (0,399258627232067,0) xs } := ⟨[(8980655,1281355185699481,1),(64297800,2465161287678692,1),(128595600,1100885945874317,0),(192893400,7025738858853317,1),(257191200,6090235767330317,0),(385786800,9793268837942192,0),(514382400,1061906650394192,1),(523363055,6621518666476606,1),(642978000,6908800972412942,0)], checkPathQM_sound (by decide +kernel)⟩
private def q272_1 : { xs : List Point // Path 9861761756471625 (642978000,6908800972412942,0) xs } := ⟨[(1294936655,8843338508843731,1),(1683785255,6313396616490856,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_2 : { xs : List Point // Path 9861761756471625 (1683785255,6313396616490856,1) xs } := ⟨[(1790948255,3013149599173606,0),(1842998855,4362575685556981,0),(2038954055,8030341774543981,1),(2394122855,4173247678939231,1),(2516594855,3892967982867856,1),(2553336455,6510149250819106,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_3 : { xs : List Point // Path 9861761756471625 (2553336455,6510149250819106,1) xs } := ⟨[(3536379000,399258627232067,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb272 : Orbit := (9861761756471625,399258627232067,q272_0.1 ++ (q272_1.1 ++ (q272_2.1 ++ (q272_3.1))))
private lemma orb272_ok : OrbitValid orb272 := ⟨by decide, by decide, Path.trans (q272_0.2) (Path.trans (q272_1.2) (Path.trans (q272_2.2) (q272_3.2))), by decide +kernel⟩
private def q273_0 : { xs : List Point // Path 9861761756471625 (0,492808936384367,0) xs } := ⟨[(64297800,8990295351051617,0),(192893400,4117883416035992,1),(257191200,7898875077608117,0),(385786800,7314185645406242,0),(504992255,8906819075768506,0),(514382400,9730901965173992,1),(578680200,4936448621118617,1),(642978000,8288668032409367,1),(814234055,6709129273460506,1),(832604855,1157363902934131,1),(939767855,8576423142651256,0)], checkPathQM_sound (by decide +kernel)⟩
private def q273_1 : { xs : List Point // Path 9861761756471625 (939767855,8576423142651256,0) xs } := ⟨[(1169402855,5853440929825381,1)], checkPathQM_sound (by decide +kernel)⟩
private def q273_2 : { xs : List Point // Path 9861761756471625 (1169402855,5853440929825381,1) xs } := ⟨[(2498224055,604229138501881,1)], checkPathQM_sound (by decide +kernel)⟩
private def q273_3 : { xs : List Point // Path 9861761756471625 (2498224055,604229138501881,1) xs } := ⟨[(2587016255,9716103496213006,0),(2712550055,3865496860339006,1),(2960555855,7167600034583881,0),(3012606455,6801937119841756,1),(3119769455,8218184855619631,0),(3526988855,9140694848649256,0)], checkPathQM_sound (by decide +kernel)⟩
private def q273_4 : { xs : List Point // Path 9861761756471625 (3526988855,9140694848649256,0) xs } := ⟨[(3536379000,492808936384367,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb273 : Orbit := (9861761756471625,492808936384367,q273_0.1 ++ (q273_1.1 ++ (q273_2.1 ++ (q273_3.1 ++ (q273_4.1)))))
private lemma orb273_ok : OrbitValid orb273 := ⟨by decide, by decide, Path.trans (q273_0.2) (Path.trans (q273_1.2) (Path.trans (q273_2.2) (Path.trans (q273_3.2) (q273_4.2)))), by decide +kernel⟩
private def q274_0 : { xs : List Point // Path 9861761756471625 (0,1397128591523267,0) xs } := ⟨[(8980655,6886577875741456,1),(64297800,3034259001688517,1),(128595600,3813844911291017,0),(192893400,8881153323707267,1),(257191200,2371610978526392,0),(321489000,4437513638973017,1),(385786800,3073238297168642,1),(416200055,6522771117926956,1),(450084600,8998091210147642,0),(514382400,8062588118624642,1),(557042855,7122309805549831,1),(578680200,1981818023725142,0),(642978000,1903859432764892,1),(673391255,1260566228110081,0),(814234055,3146421666577081,1),(832604855,4455012300552706,0),(973447655,7198412239582456,1)], checkPathQM_sound (by decide +kernel)⟩
private def q274_1 : { xs : List Point // Path 9861761756471625 (973447655,7198412239582456,1) xs } := ⟨[(1169402855,9151089327443956,1),(1328616455,1626229142852206,1),(1346987255,790958525420956,0),(1399037855,9000740616306331,1),(1647043655,6728804536893331,1),(1842998855,8681481624754831,0),(1861369655,3129716254228456,0),(1913420255,7051775842300081,1),(2002212455,1156621440163081,0)], checkPathQM_sound (by decide +kernel)⟩
private def q274_2 : { xs : List Point // Path 9861761756471625 (2002212455,1156621440163081,0) xs } := ⟨[(2198167655,7825793281119706,1),(2250218255,1886091112719706,0),(2357381255,5017427849623081,0),(2427802655,7246672319700706,0),(2446173455,9412807454239081,0),(2516594855,8211873922065706,1),(2675808455,687013737473956,0),(2835022055,1737598558509706,0),(2871763655,7356185578430581,0),(2994235655,5789589131515081,1)], checkPathQM_sound (by decide +kernel)⟩
private def q274_3 : { xs : List Point // Path 9861761756471625 (2994235655,5789589131515081,1) xs } := ⟨[(3119769455,8943199751549956,1),(3508618055,1267990855820581,0),(3536379000,1397128591523267,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb274 : Orbit := (9861761756471625,1397128591523267,q274_0.1 ++ (q274_1.1 ++ (q274_2.1 ++ (q274_3.1))))
private lemma orb274_ok : OrbitValid orb274 := ⟨by decide, by decide, Path.trans (q274_0.2) (Path.trans (q274_1.2) (Path.trans (q274_2.2) (q274_3.2))), by decide +kernel⟩
private def q275_0 : { xs : List Point // Path 9861761756471625 (0,2964096269824292,0) xs } := ⟨[(64297800,6316315681115042,0),(128595600,8382218341561667,1),(192893400,7017942999757292,1),(257191200,3081034156264667,0),(272295455,8554520490905281,1),(361087655,2659366088768281,1),(370273055,2670503030334031,1),(385786800,5926522726313792,0),(459065255,1920615631573531,1),(529486655,5007404602213906,0),(578680200,6978963704277167,0),(642978000,7758549613879667,1),(670329455,9037121292087781,1),(749936255,6989780200917406,0),(777492455,5736874274770531,0),(918335255,9337818714363031,0),(1007127455,3871436562507406,0)], checkPathQM_sound (by decide +kernel)⟩
private def q275_1 : { xs : List Point // Path 9861761756471625 (1007127455,3871436562507406,0) xs } := ⟨[(1628672855,766086022590781,0),(1947100055,1580938913818156,0)], checkPathQM_sound (by decide +kernel)⟩
private def q275_2 : { xs : List Point // Path 9861761756471625 (1947100055,1580938913818156,0) xs } := ⟨[(2391061055,1261679922266656,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_3 : { xs : List Point // Path 9861761756471625 (2391061055,1261679922266656,1) xs } := ⟨[(3401455055,5488149246468781,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_4 : { xs : List Point // Path 9861761756471625 (3401455055,5488149246468781,1) xs } := ⟨[(3536379000,2964096269824292,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb275 : Orbit := (9861761756471625,2964096269824292,q275_0.1 ++ (q275_1.1 ++ (q275_2.1 ++ (q275_3.1 ++ (q275_4.1)))))
private lemma orb275_ok : OrbitValid orb275 := ⟨by decide, by decide, Path.trans (q275_0.2) (Path.trans (q275_1.2) (Path.trans (q275_2.2) (Path.trans (q275_3.2) (q275_4.2)))), by decide +kernel⟩
set_option maxRecDepth 4096 in private def q276_0 : { xs : List Point // Path 16436269594119375 (0,247329797898737,0) xs } := ⟨[(15309000,4572175439264987,0),(18370800,10582411570914737,0),(27351455,14704894778394916,0),(27556200,5030646200388362,1),(28576800,12036401164220987,1),(57153600,6674582519288237,0),(60215400,9111716565259862,1),(66339000,3981298817304362,1),(75319655,5135168378536291,1),(77360855,14869474025977666,1),(78586200,12300594166919612,1),(83484455,15487574282876791,0),(94915800,3621823092320987,0),(111040655,2190066053371291,1),(112061255,12416872005609166,1),(114307200,7384871903592737,0),(145945800,10891771058852237,0),(153905855,2943665765987041,1),(154926455,12455851301089291,0),(156151800,13060381069294112,1),(156967655,6468507771546916,1),(166357800,5938925656972862,1),(172276655,7656448205226916,0),(174317855,4527586344227041,1),(197996400,12304306480774862,1),(206977055,7347707436265291,0),(211059455,13238530805571166,1),(216367200,11205461579620862,1),(220244855,13093750565216416,0),(252088200,11292082236243362,1),(253108800,1861567605956612,0),(255150000,6583012110858737,1),(266171855,4509024774950791,0),(277603200,634647876796487,0),(278623800,9069643674900362,1),(280665000,8074124842717487,1),(284747400,15373152601114862,1),(289645655,11047028193021916,0),(304138800,6987654321080987,1),(305975255,13886329573312291,1),(319447800,9883259128175987,0),(323530200,13609184800895237,0),(328633200,14336179597548362,0),(335572655,5320784071298791,1),(337613855,3621163044570166,0),(343737455,4953883718604916,0),(348840455,10352206783114291,1),(349045200,11527195447075862,1),(368436600,1712456332770737,1),(370477800,716937500587862,0),(385582055,4056122484610291,1),(386602655,16426789688255041,0),(389664455,12805427522458666,0),(396808655,10787166223154416,1),(400075200,8077837156572737,0),(406198800,12237484831380362,1),(412322400,14253271254781112,0),(413343000,6251997458765612,1),(427426655,8160704170565041,0),(430488455,14544027844667416,0),(432529655,11415165983667541,0),(435591455,16369248823498666,0),(439673855,1536080095871416,1),(446818055,6664022967923416,1),(457228800,2356542786656612,1),(466414200,11097185758842737,0),(473558400,10828661723312987,1),(478456655,3545060610537541,0),(479477255,908699054334166,0),(481518455,10643004701775541,1),(486826200,11146683276912737,0),(488867400,5148821524780487,0),(491929200,1868992233667112,0),(492949800,6016265528957237,1),(494991000,5735367113909987,0),(512341200,11208555174500237,1),(518464800,15368202849307862,1),(519280655,10286003852695666,0),(528466055,2995019440984666,1),(530712000,10109710273346237,0),(531732600,15686224402907612,0),(532548455,5312740724612416,0),(536835600,6408533359661987,0),(553165200,4161346039283987,0),(563166455,9832482843379291,1),(583578455,15704125924433041,1),(584599055,3777698945466541,1),(584803800,14814449365899737,0),(595009800,6978373536442862,0),(610318800,11303219177809112,1),(614401200,10026801930578987,0),(625423055,6230919684810916,0),(670329455,282555450748666,0),(671350055,9794740985850916,1),(674411855,8317240071461416,0),(681760800,8617978822511612,0),(691966800,12930450084360362,0),(703193400,9956267967329237,1),(707275800,10109091554370362,1),(714215255,13406822367009166,0),(717481800,12277701564812237,0),(723605400,1430320479771737,0),(732790800,5883240949144112,1),(742792055,2475295501249666,0),(748915655,14527322432318791,0),(751977455,1615894843759291,1),(755039255,3711496015047916,0),(758305800,15949798686630362,0),(764224655,12856781197456291,0),(767491200,2537208727612112,1),(792801455,11215319754459916,1),(793822055,8578958198256541,0),(797904455,177373224849916,0),(800966255,6560696898952291,0),(803007455,3431835037952416,0)], checkPathQM_sound (by decide +kernel)⟩
set_option maxRecDepth 4096 in private def q276_1 : { xs : List Point // Path 16436269594119375 (803007455,3431835037952416,0) xs } := ⟨[(807294600,4920514222682612,1),(832809600,14272451543033237,0),(833625455,1519993402498666,1),(840769655,12364899611635666,1),(842810855,10665278584907041,0),(844852055,8251037141042791,0),(851180400,5312782053387362,0),(854037455,960052729331791,0),(863427600,6485873231646362,0),(864448200,1343081104173362,0),(873633600,15800687413444487,1),(884655455,6194415265234291,1),(885676055,6416535377573416,1),(887717255,4716914350844791,0),(892820255,7971376163947291,1),(896086800,9852323179382237,0),(906292800,14879414858366612,1),(927520655,9806496646392541,1),(928746000,8931050624304362,1),(934869600,1656771624941987,1),(969365255,8908735412397916,1),(970385855,4843133021923291,1),(970590600,1743392281564487,1),(972631800,4320975535059737,1),(990797855,13573257771519541,0),(991818455,5934553295366791,0),(995085000,14808880895116862,1),(1001208600,2532258975805112,0),(1002229200,247948516874612,0),(1016312855,16267778911455166,1),(1024682400,10735853876931737,0),(1027539455,6562553055879916,1),(1030806000,7034676963247487,1),(1032642455,5529292366168666,1),(1034683655,13119736762203166,1),(1064281055,15273497517224041,0),(1066527000,13552881374090612,1),(1075507655,5568271661648791,1),(1076528255,5790391773987916,0),(1078569455,4090770747259291,0),(1080610655,1676529303395041,0),(1082651855,6408492030887041,0),(1082856600,4874110299491987,0),(1108371600,10652945534164487,0),(1119393455,6543991486603666,0),(1120618800,16113759215237237,1),(1121434655,16278297134045041,1),(1124496455,1223008294078666,0),(1155319200,11338486159433987,0),(1160217455,8282591808812416,1),(1164504600,12218304543128237,1),(1174505855,9963032547288916,0),(1178793000,247329797898737,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb276 : Orbit := (16436269594119375,247329797898737,q276_0.1 ++ (q276_1.1))
private lemma orb276_ok : OrbitValid orb276 := ⟨by decide, by decide, Path.trans (q276_0.2) (q276_1.2), by decide +kernel⟩
private def q277_0 : { xs : List Point // Path 49308808782358125 (0,1,0) xs } := ⟨[(8980655,32739057604015718,0),(15104255,3252148651764968,0),(91649255,20560812001868093,1),(106958255,2583932157819968,1),(119205455,18645258052559093,1),(168194255,3567695329461218,0),(171256055,18838298373032093,1),(211059455,15833180307207218,0),(223306655,49045396213201343,1),(247801055,49010129231576468,0),(266171855,1282766151554843,1),(275357255,21368240265384968,0),(299851655,14901389529539468,1),(305975255,24003983102612468,0),(330469655,26112577372394468,0),(336593255,22352003437026218,0),(428447255,8820619434639968,0),(440694455,29169667832192843,1),(446818055,12545926388383343,0),(459065255,45758142294377468,0),(520301255,10296264192101843,1),(544795655,31699609724545718,0),(575413655,34335352561773218,1),(593784455,1615018241599718,1),(685638455,28816998015944093,0),(783616055,805733821155218,0),(820357655,33982682745524468,1),(838728455,35564128447860968,1),(875470055,43014742355347718,0),(912211655,22595159994545093,0),(942829655,20943180328958843,0)], checkPathQM_sound (by decide +kernel)⟩
private def q277_1 : { xs : List Point // Path 49308808782358125 (942829655,20943180328958843,0) xs } := ⟨[(1004065655,2632192237938218,0),(1169402855,12577481056152968,1),(1175526455,23823935880632843,0),(1200020855,206195133532343,1),(1218391655,8219224590089468,0),(1230638855,24280550484828593,0),(1297998455,2208988458439718,0),(1389852455,48705719495445968,0),(1463335655,46456057299164468,1),(1500077255,34611919943989343,1),(1561313255,37739544367037468,0),(1585807655,48423583642446968,0),(1598054855,2312933246386718,1),(1616425655,46771603976860718,0),(1781762855,22415112772565468,1),(1800133655,34715864731936343,0),(1818504455,29865726680052218,0),(1855246055,9446144319249593,0),(1861369655,42131211657798218,1),(1873616855,26034618781434218,0)], checkPathQM_sound (by decide +kernel)⟩
private def q277_2 : { xs : List Point // Path 49308808782358125 (1873616855,26034618781434218,0) xs } := ⟨[(2008336055,31200303511014593,0),(2106313655,33203096835921968,0),(2198167655,30391019090570093,1),(2228785655,22307455670763218,0),(2259403655,24943198507990718,1),(2290021655,23291218842404468,1),(2320639655,43077851690886968,1),(2326763255,2871636481601843,1),(2351257655,4980230751383843,0),(2381875655,9759834840018218,1),(2394122855,30108883237571093,1),(2424740855,28456903571984843,1),(2498224055,32638825129923968,0),(2583954455,42162766325567843,0),(2645190455,4557026971885343,0),(2675808455,43638411083029718,0),(2712550055,31794273727854593,1),(2767662455,42970194589084718,0),(2828898455,43953957760725968,0),(2871763655,6910633956113843,1)], checkPathQM_sound (by decide +kernel)⟩
private def q277_3 : { xs : List Point // Path 49308808782358125 (2871763655,6910633956113843,1) xs } := ⟨[(2896258055,21882395734337093,0),(2926876055,41669028582819593,1),(2994235655,19597466556430718,1),(3055471655,35588258487920093,0),(3141202055,17242003415274593,0),(3159572855,35974339128866093,0),(3226932455,13902777102477218,1),(3257550455,18682381191111593,0),(3288168455,6311095268490968,1),(3318786455,30385450619787218,0),(3337157255,16959867562275593,1),(3471876455,22125552291855968,1),(3514741655,38678759772415718,1),(3536379000,1,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb277 : Orbit := (49308808782358125,1,q277_0.1 ++ (q277_1.1 ++ (q277_2.1 ++ (q277_3.1))))
private lemma orb277_ok : OrbitValid orb277 := ⟨by decide, by decide, Path.trans (q277_0.2) (Path.trans (q277_1.2) (Path.trans (q277_2.2) (q277_3.2))), by decide +kernel⟩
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
private def orbList_9 : List Orbit := [orb57,orb58,orb59]
private def orbList_9_ok_box : PLift (∀ o ∈ orbList_9, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_10 : List Orbit := [orb60,orb61]
private def orbList_10_ok_box : PLift (∀ o ∈ orbList_10, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_11 : List Orbit := [orb62,orb63]
private def orbList_11_ok_box : PLift (∀ o ∈ orbList_11, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_12 : List Orbit := [orb64,orb65]
private def orbList_12_ok_box : PLift (∀ o ∈ orbList_12, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_13 : List Orbit := [orb66,orb67]
private def orbList_13_ok_box : PLift (∀ o ∈ orbList_13, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_14 : List Orbit := [orb68,orb69]
private def orbList_14_ok_box : PLift (∀ o ∈ orbList_14, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_15 : List Orbit := [orb70,orb71]
private def orbList_15_ok_box : PLift (∀ o ∈ orbList_15, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_16 : List Orbit := [orb72,orb73]
private def orbList_16_ok_box : PLift (∀ o ∈ orbList_16, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_17 : List Orbit := [orb74,orb75]
private def orbList_17_ok_box : PLift (∀ o ∈ orbList_17, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_18 : List Orbit := [orb76,orb77]
private def orbList_18_ok_box : PLift (∀ o ∈ orbList_18, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_19 : List Orbit := [orb78,orb79]
private def orbList_19_ok_box : PLift (∀ o ∈ orbList_19, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_20 : List Orbit := [orb80,orb81]
private def orbList_20_ok_box : PLift (∀ o ∈ orbList_20, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_21 : List Orbit := [orb82,orb83]
private def orbList_21_ok_box : PLift (∀ o ∈ orbList_21, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_22 : List Orbit := [orb84,orb85]
private def orbList_22_ok_box : PLift (∀ o ∈ orbList_22, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_23 : List Orbit := [orb86,orb87]
private def orbList_23_ok_box : PLift (∀ o ∈ orbList_23, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_24 : List Orbit := [orb88,orb89]
private def orbList_24_ok_box : PLift (∀ o ∈ orbList_24, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_25 : List Orbit := [orb90,orb91]
private def orbList_25_ok_box : PLift (∀ o ∈ orbList_25, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_26 : List Orbit := [orb92,orb93]
private def orbList_26_ok_box : PLift (∀ o ∈ orbList_26, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_27 : List Orbit := [orb94,orb95]
private def orbList_27_ok_box : PLift (∀ o ∈ orbList_27, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_28 : List Orbit := [orb96,orb97]
private def orbList_28_ok_box : PLift (∀ o ∈ orbList_28, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_29 : List Orbit := [orb98,orb99]
private def orbList_29_ok_box : PLift (∀ o ∈ orbList_29, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_30 : List Orbit := [orb100,orb101]
private def orbList_30_ok_box : PLift (∀ o ∈ orbList_30, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_31 : List Orbit := [orb102,orb103]
private def orbList_31_ok_box : PLift (∀ o ∈ orbList_31, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_32 : List Orbit := [orb104,orb105,orb106,orb107,orb108,orb109,orb110,orb111,orb112,orb113,orb114,orb115]
private def orbList_32_ok_box : PLift (∀ o ∈ orbList_32, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_33 : List Orbit := [orb116]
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
private def orbList_54 : List Orbit := [orb157,orb158]
private def orbList_54_ok_box : PLift (∀ o ∈ orbList_54, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_55 : List Orbit := [orb159,orb160]
private def orbList_55_ok_box : PLift (∀ o ∈ orbList_55, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_56 : List Orbit := [orb161,orb162]
private def orbList_56_ok_box : PLift (∀ o ∈ orbList_56, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_57 : List Orbit := [orb163,orb164,orb165,orb166,orb167,orb168,orb169,orb170,orb171,orb172,orb173]
private lemma orbList_57_ok : ∀ o ∈ orbList_57, OrbitValid o := List.forall_mem_cons.mpr ⟨orb163_ok, List.forall_mem_cons.mpr ⟨orb164_ok, List.forall_mem_cons.mpr ⟨orb165_ok, List.forall_mem_cons.mpr ⟨orb166_ok, List.forall_mem_cons.mpr ⟨orb167_ok, List.forall_mem_cons.mpr ⟨orb168_ok, List.forall_mem_cons.mpr ⟨orb169_ok, List.forall_mem_cons.mpr ⟨orb170_ok, List.forall_mem_cons.mpr ⟨orb171_ok, List.forall_mem_cons.mpr ⟨orb172_ok, List.forall_mem_cons.mpr ⟨orb173_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbList_58 : List Orbit := [orb174]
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
private def orbList_82 : List Orbit := [orb221,orb222]
private def orbList_82_ok_box : PLift (∀ o ∈ orbList_82, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_83 : List Orbit := [orb223,orb224]
private def orbList_83_ok_box : PLift (∀ o ∈ orbList_83, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_84 : List Orbit := [orb225,orb226]
private def orbList_84_ok_box : PLift (∀ o ∈ orbList_84, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_85 : List Orbit := [orb227,orb228]
private def orbList_85_ok_box : PLift (∀ o ∈ orbList_85, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_86 : List Orbit := [orb229,orb230,orb231,orb232]
private def orbList_86_ok_box : PLift (∀ o ∈ orbList_86, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_87 : List Orbit := [orb233,orb234,orb235,orb236,orb237,orb238]
private def orbList_87_ok_box : PLift (∀ o ∈ orbList_87, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_88 : List Orbit := [orb239,orb240,orb241]
private def orbList_88_ok_box : PLift (∀ o ∈ orbList_88, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_89 : List Orbit := [orb242,orb243,orb244,orb245,orb246,orb247,orb248,orb249,orb250,orb251,orb252,orb253,orb254,orb255,orb256,orb257,orb258,orb259]
private lemma orbList_89_ok : ∀ o ∈ orbList_89, OrbitValid o := List.forall_mem_cons.mpr ⟨orb242_ok, List.forall_mem_cons.mpr ⟨orb243_ok, List.forall_mem_cons.mpr ⟨orb244_ok, List.forall_mem_cons.mpr ⟨orb245_ok, List.forall_mem_cons.mpr ⟨orb246_ok, List.forall_mem_cons.mpr ⟨orb247_ok, List.forall_mem_cons.mpr ⟨orb248_ok, List.forall_mem_cons.mpr ⟨orb249_ok, List.forall_mem_cons.mpr ⟨orb250_ok, List.forall_mem_cons.mpr ⟨orb251_ok, List.forall_mem_cons.mpr ⟨orb252_ok, List.forall_mem_cons.mpr ⟨orb253_ok, List.forall_mem_cons.mpr ⟨orb254_ok, List.forall_mem_cons.mpr ⟨orb255_ok, List.forall_mem_cons.mpr ⟨orb256_ok, List.forall_mem_cons.mpr ⟨orb257_ok, List.forall_mem_cons.mpr ⟨orb258_ok, List.forall_mem_cons.mpr ⟨orb259_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbList_90 : List Orbit := [orb260,orb261]
private def orbList_90_ok_box : PLift (∀ o ∈ orbList_90, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_91 : List Orbit := [orb262,orb263]
private def orbList_91_ok_box : PLift (∀ o ∈ orbList_91, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_92 : List Orbit := [orb264,orb265]
private def orbList_92_ok_box : PLift (∀ o ∈ orbList_92, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_93 : List Orbit := [orb266,orb267]
private def orbList_93_ok_box : PLift (∀ o ∈ orbList_93, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_94 : List Orbit := [orb268,orb269]
private def orbList_94_ok_box : PLift (∀ o ∈ orbList_94, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_95 : List Orbit := [orb270]
private def orbList_95_ok_box : PLift (∀ o ∈ orbList_95, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_96 : List Orbit := [orb271,orb272,orb273,orb274,orb275,orb276,orb277]
private lemma orbList_96_ok : ∀ o ∈ orbList_96, OrbitValid o := List.forall_mem_cons.mpr ⟨orb271_ok, List.forall_mem_cons.mpr ⟨orb272_ok, List.forall_mem_cons.mpr ⟨orb273_ok, List.forall_mem_cons.mpr ⟨orb274_ok, List.forall_mem_cons.mpr ⟨orb275_ok, List.forall_mem_cons.mpr ⟨orb276_ok, List.forall_mem_cons.mpr ⟨orb277_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73 ++ (orbList_74 ++ (orbList_75 ++ (orbList_76 ++ (orbList_77 ++ (orbList_78 ++ (orbList_79 ++ (orbList_80 ++ (orbList_81 ++ (orbList_82 ++ (orbList_83 ++ (orbList_84 ++ (orbList_85 ++ (orbList_86 ++ (orbList_87 ++ (orbList_88 ++ (orbList_89 ++ (orbList_90 ++ (orbList_91 ++ (orbList_92 ++ (orbList_93 ++ (orbList_94 ++ (orbList_95 ++ (orbList_96))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o := forall_append orbList_0_ok_box.down (forall_append orbList_1_ok_box.down (forall_append orbList_2_ok_box.down (forall_append orbList_3_ok_box.down (forall_append orbList_4_ok_box.down (forall_append orbList_5_ok_box.down (forall_append orbList_6_ok_box.down (forall_append orbList_7_ok_box.down (forall_append orbList_8_ok_box.down (forall_append orbList_9_ok_box.down (forall_append orbList_10_ok_box.down (forall_append orbList_11_ok_box.down (forall_append orbList_12_ok_box.down (forall_append orbList_13_ok_box.down (forall_append orbList_14_ok_box.down (forall_append orbList_15_ok_box.down (forall_append orbList_16_ok_box.down (forall_append orbList_17_ok_box.down (forall_append orbList_18_ok_box.down (forall_append orbList_19_ok_box.down (forall_append orbList_20_ok_box.down (forall_append orbList_21_ok_box.down (forall_append orbList_22_ok_box.down (forall_append orbList_23_ok_box.down (forall_append orbList_24_ok_box.down (forall_append orbList_25_ok_box.down (forall_append orbList_26_ok_box.down (forall_append orbList_27_ok_box.down (forall_append orbList_28_ok_box.down (forall_append orbList_29_ok_box.down (forall_append orbList_30_ok_box.down (forall_append orbList_31_ok_box.down (forall_append orbList_32_ok_box.down (forall_append orbList_33_ok_box.down (forall_append orbList_34_ok_box.down (forall_append orbList_35_ok_box.down (forall_append orbList_36_ok_box.down (forall_append orbList_37_ok_box.down (forall_append orbList_38_ok_box.down (forall_append orbList_39_ok_box.down (forall_append orbList_40_ok_box.down (forall_append orbList_41_ok_box.down (forall_append orbList_42_ok_box.down (forall_append orbList_43_ok_box.down (forall_append orbList_44_ok_box.down (forall_append orbList_45_ok_box.down (forall_append orbList_46_ok_box.down (forall_append orbList_47_ok_box.down (forall_append orbList_48_ok_box.down (forall_append orbList_49_ok_box.down (forall_append orbList_50_ok_box.down (forall_append orbList_51_ok_box.down (forall_append orbList_52_ok_box.down (forall_append orbList_53_ok_box.down (forall_append orbList_54_ok_box.down (forall_append orbList_55_ok_box.down (forall_append orbList_56_ok_box.down (forall_append orbList_57_ok (forall_append orbList_58_ok_box.down (forall_append orbList_59_ok_box.down (forall_append orbList_60_ok_box.down (forall_append orbList_61_ok_box.down (forall_append orbList_62_ok_box.down (forall_append orbList_63_ok_box.down (forall_append orbList_64_ok_box.down (forall_append orbList_65_ok_box.down (forall_append orbList_66_ok_box.down (forall_append orbList_67_ok_box.down (forall_append orbList_68_ok_box.down (forall_append orbList_69_ok_box.down (forall_append orbList_70_ok_box.down (forall_append orbList_71_ok_box.down (forall_append orbList_72_ok_box.down (forall_append orbList_73_ok_box.down (forall_append orbList_74_ok_box.down (forall_append orbList_75_ok_box.down (forall_append orbList_76_ok_box.down (forall_append orbList_77_ok_box.down (forall_append orbList_78_ok_box.down (forall_append orbList_79_ok_box.down (forall_append orbList_80_ok_box.down (forall_append orbList_81_ok_box.down (forall_append orbList_82_ok_box.down (forall_append orbList_83_ok_box.down (forall_append orbList_84_ok_box.down (forall_append orbList_85_ok_box.down (forall_append orbList_86_ok_box.down (forall_append orbList_87_ok_box.down (forall_append orbList_88_ok_box.down (forall_append orbList_89_ok (forall_append orbList_90_ok_box.down (forall_append orbList_91_ok_box.down (forall_append orbList_92_ok_box.down (forall_append orbList_93_ok_box.down (forall_append orbList_94_ok_box.down (forall_append orbList_95_ok_box.down (orbList_96_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private def rowChunk_0_box : PLift (checkRows orbitTable [14,27,44,48,49,53,54,69,71,72] [[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,4,1),(232,2,9),(263,4,9),(154,0,2),(186,2,3),(172,0,1),(249,3,4),(21,1,3),(70,0,2),(116,30,122),(242,163,4),(175,22,1),(188,3,8),(174,15,95),(276,158,167),(258,11,17),(275,11,13),(259,127,1),(277,0,3),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,3,4),(233,2,8),(261,17,4),(146,0,3),(225,0,3),(167,0,2),(245,8,10),(20,1,3),(76,0,3),(116,152,132),(242,129,143),(189,18,4),(209,0,9),(174,39,17),(276,58,87),(256,2,11),(273,8,9),(259,24,31),(277,0,7),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(107,4,1),(236,9,10),(270,5,12),(125,0,3),(216,0,3),(171,0,2),(244,2,4),(36,0,2),(95,1,3),(116,51,134),(242,114,137),(175,17,11),(188,1,17),(174,112,5),(276,116,157),(258,15,25),(275,12,16),(259,93,103),(277,0,12),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(109,4,1),(235,12,3),(268,14,11),(144,3,1),(199,3,1),(165,0,3),(243,2,5),(44,0,3),(101,2,5),(116,20,124),(242,127,156),(183,50,39),(182,20,7),(174,149,71),(276,97,141),(257,15,36),(274,10,15),(259,6,22),(277,0,13),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,2,4),(233,4,11),(261,13,8),(121,2,1),(218,3,2),(167,0,3),(245,7,10),(33,0,1),(67,3,1),(116,54,156),(242,45,76),(175,0,23),(188,0,21),(174,37,135),(276,49,95),(258,16,27),(275,1,7),(259,44,51),(277,0,14),(0,0,0)],[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(115,0,1),(238,0,5),(267,0,9),(129,2,1),(181,2,1),(166,0,1),(247,4,5),(42,0,3),(96,2,5),(116,24,150),(242,65,93),(183,9,6),(182,19,14),(174,80,27),(276,31,86),(257,16,37),(274,13,17),(259,81,97),(277,0,15),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,3,1),(239,10,5),(265,8,7),(152,2,1),(185,0,3),(163,0,3),(250,3,6),(30,0,2),(73,0,3),(116,59,11),(242,148,12),(175,10,8),(188,27,22),(174,141,86),(276,159,33),(258,0,19),(275,3,10),(259,0,16),(277,0,16),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,0,1),(232,5,7),(263,12,1),(154,1,3),(186,0,1),(172,0,2),(249,2,4),(21,0,2),(70,1,3),(116,73,111),(242,124,164),(175,9,12),(188,25,5),(174,101,129),(276,138,29),(258,2,22),(275,11,17),(259,113,1),(277,0,17),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,1,4),(233,7,12),(261,10,11),(131,1,2),(197,0,1),(167,0,4),(245,6,10),(53,0,1),(89,0,2),(116,149,12),(242,131,6),(178,11,20),(191,20,25),(174,33,77),(276,42,109),(254,1,28),(271,11,18),(259,63,79),(277,0,18),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,0,4),(234,2,7),(269,13,2),(141,0,3),(212,3,4),(173,0,5),(246,7,2),(25,3,4),(65,0,3),(116,5,50),(242,51,94),(189,15,21),(209,23,4),(174,87,139),(276,0,64),(256,4,15),(273,4,10),(259,109,128),(277,0,19),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_1_box : PLift (checkRows orbitTable [74,84,88,93,96,111,127,133,136,142] [[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(114,0,3),(240,1,6),(266,8,13),(138,0,1),(211,0,1),(164,0,4),(248,3,7),(19,0,1),(64,0,1),(116,77,141),(242,63,104),(175,16,24),(188,24,7),(174,24,83),(276,81,140),(258,3,24),(275,0,9),(259,58,76),(277,0,20),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(113,2,1),(241,5,4),(262,10,3),(145,0,3),(205,0,1),(170,0,3),(251,0,3),(15,0,2),(61,2,3),(116,87,21),(242,98,144),(175,7,18),(188,23,10),(174,54,166),(276,117,24),(258,4,26),(275,4,15),(259,96,119),(277,0,21),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(107,2,1),(236,0,2),(270,11,6),(142,0,4),(194,5,3),(171,0,4),(244,0,4),(29,0,4),(85,2,5),(116,49,13),(242,117,165),(183,23,54),(182,17,37),(174,108,63),(276,101,12),(257,17,42),(274,3,14),(259,11,26),(277,0,22),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,0,4),(233,9,15),(261,6,15),(119,1,7),(187,3,1),(167,0,7),(245,3,10),(26,0,6),(60,0,5),(116,52,42),(242,47,105),(183,42,21),(182,16,43),(174,32,19),(276,35,123),(257,18,44),(274,5,16),(259,86,108),(277,0,23),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(114,2,3),(240,2,8),(266,6,1),(148,0,3),(221,1,3),(164,0,5),(248,2,7),(49,0,1),(91,1,3),(116,159,163),(242,141,31),(178,36,22),(191,19,38),(174,22,28),(276,71,156),(254,2,31),(271,9,19),(259,80,105),(277,0,24),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(106,2,4),(237,1,3),(260,7,2),(132,0,1),(206,0,1),(169,0,2),(252,2,4),(45,0,1),(79,0,1),(116,166,88),(242,119,13),(178,34,29),(191,17,14),(174,153,68),(276,48,150),(254,3,33),(271,1,16),(259,67,94),(277,0,25),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,1,4),(234,6,5),(269,8,7),(141,2,4),(212,0,1),(173,0,6),(246,6,2),(25,0,5),(65,2,5),(116,44,43),(242,10,85),(189,2,9),(209,22,2),(174,1,167),(276,152,94),(256,5,21),(273,4,12),(259,95,128),(277,0,26),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(106,1,4),(237,2,4),(260,3,6),(140,0,3),(214,1,2),(169,0,3),(252,1,4),(35,1,2),(99,1,2),(116,91,126),(242,35,116),(183,15,32),(182,13,27),(174,150,13),(276,39,163),(257,20,48),(274,12,21),(259,89,122),(277,0,27),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(109,7,1),(235,5,10),(268,3,6),(127,0,2),(195,2,3),(165,0,5),(243,0,5),(38,0,3),(83,0,2),(116,18,64),(242,130,41),(178,17,31),(191,15,27),(174,144,21),(276,76,23),(254,4,35),(271,0,17),(259,84,121),(277,0,28),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,0,1),(239,3,13),(265,14,1),(123,0,3),(184,0,1),(163,0,6),(250,0,6),(18,0,1),(87,1,3),(116,55,144),(242,153,70),(189,1,13),(209,21,6),(174,133,38),(276,134,92),(256,6,22),(273,1,11),(259,77,114),(277,0,29),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_2_box : PLift (checkRows orbitTable [148,153,163,190,191,195,198,200,211,226] [[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,1,4),(233,13,12),(261,18,3),(119,0,4),(187,0,5),(167,0,9),(245,1,10),(26,1,5),(60,3,6),(116,101,36),(242,8,95),(183,14,49),(182,12,36),(174,116,48),(276,22,155),(257,21,49),(274,5,18),(259,73,108),(277,0,30),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,2,1),(239,4,7),(265,13,2),(128,0,3),(196,0,3),(163,0,7),(250,10,6),(23,1,5),(100,2,5),(116,109,65),(242,115,33),(183,31,13),(182,11,42),(174,41,10),(276,132,93),(257,22,50),(274,7,19),(259,27,56),(277,0,31),(0,0,0)],[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(115,2,1),(238,6,2),(267,1,8),(129,0,4),(181,4,3),(166,0,3),(247,2,5),(42,1,2),(96,1,4),(116,114,137),(242,149,77),(183,12,5),(182,10,55),(174,74,91),(276,5,149),(257,23,54),(274,13,22),(259,55,97),(277,0,32),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,3,1),(232,0,10),(263,0,13),(150,0,1),(210,0,1),(172,0,5),(249,7,4),(27,0,1),(103,0,1),(116,23,15),(242,0,118),(193,3,8),(177,9,11),(174,3,165),(276,102,100),(255,12,11),(272,7,11),(259,32,74),(277,0,33),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(109,0,1),(235,9,8),(268,13,12),(127,1,3),(195,0,1),(165,0,7),(243,7,5),(38,2,1),(83,1,3),(116,57,53),(242,88,34),(178,0,12),(191,13,24),(174,53,49),(276,55,54),(254,6,5),(271,0,20),(259,72,121),(277,0,34),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(114,1,3),(240,7,9),(266,10,11),(153,1,3),(180,3,1),(164,0,6),(248,1,7),(24,0,1),(77,1,3),(116,25,45),(242,108,52),(193,9,18),(177,8,13),(174,107,125),(276,37,40),(255,13,14),(272,9,13),(259,116,29),(277,0,35),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(107,4,1),(236,5,10),(270,0,3),(142,1,5),(194,1,4),(171,0,7),(244,5,4),(29,1,2),(85,1,4),(116,142,165),(242,32,147),(183,26,52),(182,8,31),(174,94,132),(276,74,82),(257,24,29),(274,3,20),(259,112,26),(277,0,36),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(112,5,3),(231,11,5),(264,7,10),(135,0,1),(226,0,1),(168,0,5),(253,8,4),(22,0,1),(74,0,1),(116,31,79),(242,40,157),(193,16,5),(177,7,15),(174,31,79),(276,146,154),(255,0,4),(272,2,10),(259,61,111),(277,0,37),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(112,1,3),(231,0,10),(264,5,12),(118,2,6),(198,5,2),(168,0,6),(253,7,4),(48,2,5),(84,2,6),(116,75,8),(242,166,122),(178,7,38),(191,10,32),(174,118,44),(276,144,162),(254,7,16),(271,12,22),(259,20,54),(277,0,38),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,0,4),(234,0,7),(269,10,5),(126,0,2),(220,0,2),(173,0,9),(246,3,2),(43,2,3),(75,0,3),(116,92,103),(242,138,107),(178,5,4),(191,9,6),(174,78,89),(276,125,153),(254,8,24),(271,4,21),(259,129,46),(277,0,39),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_3_box : PLift (checkRows orbitTable [238,244,254,258,260,263,290,293,296,302] [[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(113,2,1),(241,0,4),(262,8,5),(130,0,1),(176,0,1),(170,0,5),(251,5,3),(37,0,3),(82,2,3),(116,162,68),(242,20,159),(183,1,8),(182,6,18),(174,42,127),(276,77,115),(257,25,38),(274,9,25),(259,115,39),(277,0,40),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(112,4,3),(231,3,6),(264,2,1),(149,0,1),(202,0,1),(168,0,7),(253,6,4),(17,0,1),(86,0,1),(116,28,147),(242,42,16),(175,13,21),(188,20,4),(174,29,142),(276,135,10),(258,5,21),(275,2,18),(259,107,33),(277,0,41),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(106,3,4),(237,0,8),(260,5,4),(160,0,1),(229,0,1),(169,0,4),(252,0,4),(13,0,1),(71,0,1),(116,37,27),(242,80,64),(175,3,14),(188,18,6),(174,58,45),(276,6,63),(258,6,23),(275,8,19),(259,19,66),(277,0,42),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,3,4),(233,6,8),(261,22,23),(119,2,5),(187,2,6),(167,0,11),(245,12,10),(26,0,2),(60,2,5),(116,7,17),(242,97,78),(183,16,46),(182,5,30),(174,111,120),(276,161,47),(257,26,40),(274,5,23),(259,48,108),(277,0,43),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(113,0,1),(241,3,7),(262,6,7),(139,0,1),(203,0,1),(170,0,6),(251,4,3),(54,0,1),(90,0,1),(116,78,108),(242,106,87),(193,13,4),(177,5,14),(174,40,65),(276,67,130),(255,1,16),(272,4,12),(259,10,59),(277,0,44),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,4,1),(239,11,2),(265,17,18),(128,1,4),(196,1,4),(163,0,10),(250,7,6),(23,0,3),(100,1,4),(116,10,47),(242,30,17),(183,33,11),(182,4,33),(174,36,76),(276,96,160),(257,27,41),(274,7,26),(259,4,56),(277,0,45),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(109,7,1),(235,1,10),(268,0,9),(156,1,2),(200,0,1),(165,0,1),(243,4,5),(50,0,1),(80,1,2),(116,105,121),(242,53,55),(193,11,12),(177,4,6),(174,138,145),(276,25,114),(255,2,17),(272,5,14),(259,104,41),(277,0,46),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(113,3,1),(241,6,2),(262,4,9),(130,2,3),(176,2,3),(170,0,2),(251,1,3),(37,1,2),(82,0,1),(116,32,58),(242,145,150),(183,29,35),(182,3,9),(174,128,151),(276,56,147),(257,28,46),(274,9,28),(259,102,39),(277,0,47),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,0,1),(239,0,13),(265,11,4),(157,1,2),(222,1,2),(163,0,1),(250,5,6),(39,0,1),(66,1,2),(116,146,9),(242,73,79),(178,25,33),(191,7,16),(174,123,160),(276,91,9),(254,9,34),(271,13,23),(259,99,37),(277,0,48),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,1,4),(233,10,12),(261,14,7),(146,1,2),(225,1,2),(167,0,1),(245,9,10),(20,0,2),(76,1,2),(116,3,83),(242,99,109),(189,8,14),(209,18,1),(174,106,7),(276,148,79),(256,7,20),(273,8,13),(259,92,31),(277,0,49),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_4_box : PLift (checkRows orbitTable [303,305,327,343,358,363,368,373,378,379] [[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,0,4),(234,4,7),(269,3,12),(143,5,7),(190,4,7),(173,0,2),(246,0,2),(32,2,5),(78,0,5),(116,39,130),(242,18,24),(183,10,25),(182,2,22),(174,154,66),(276,99,27),(257,30,47),(274,0,24),(259,9,70),(277,0,50),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(114,0,3),(240,3,6),(266,0,7),(153,0,2),(180,0,2),(164,0,1),(248,6,7),(24,2,3),(77,0,2),(116,119,29),(242,23,36),(193,10,17),(177,3,10),(174,93,16),(276,7,107),(255,3,18),(272,9,16),(259,88,29),(277,0,51),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(114,2,3),(240,4,8),(266,9,12),(155,0,1),(204,0,1),(164,0,3),(248,4,7),(57,0,1),(102,0,1),(116,22,60),(242,112,132),(189,22,16),(209,17,7),(174,92,134),(276,1,121),(256,8,23),(273,7,14),(259,110,49),(277,0,52),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(112,2,3),(231,7,9),(264,4,13),(161,0,1),(208,0,1),(168,0,2),(253,2,4),(52,0,1),(62,0,1),(116,71,19),(242,3,37),(183,44,40),(182,0,47),(174,114,59),(276,103,70),(257,31,53),(274,6,30),(259,15,82),(277,0,53),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,1,4),(234,8,5),(269,9,6),(143,4,6),(190,0,1),(173,0,4),(246,8,2),(32,3,4),(78,4,6),(116,82,125),(242,142,19),(183,41,53),(182,54,15),(174,67,103),(276,89,62),(257,32,9),(274,0,27),(259,124,70),(277,0,54),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(107,0,1),(236,3,4),(270,9,8),(142,2,3),(194,0,2),(171,0,3),(244,1,4),(29,1,3),(85,0,3),(116,89,151),(242,81,125),(183,2,19),(182,53,21),(174,0,51),(276,20,3),(257,33,14),(274,3,29),(259,71,26),(277,0,55),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,6,4),(233,16,3),(261,2,19),(119,3,6),(187,4,7),(167,0,5),(245,5,10),(26,3,4),(60,1,4),(116,94,1),(242,14,66),(183,20,43),(182,52,24),(174,102,12),(276,131,113),(257,34,19),(274,5,32),(259,25,108),(277,0,56),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,0,1),(239,6,13),(265,0,15),(128,2,5),(196,2,5),(163,0,4),(250,2,6),(23,2,4),(100,0,3),(116,96,33),(242,120,167),(183,36,7),(182,51,26),(174,26,143),(276,65,53),(257,0,51),(274,7,33),(259,106,56),(277,0,57),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(109,3,1),(235,7,4),(268,5,4),(144,0,4),(199,0,4),(165,0,4),(243,1,5),(44,0,4),(101,1,4),(116,99,62),(242,56,110),(183,0,30),(182,50,29),(174,131,98),(276,2,165),(257,1,52),(274,10,34),(259,53,22),(277,0,58),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,1,4),(233,0,12),(261,0,21),(121,3,5),(218,1,5),(167,0,6),(245,4,10),(33,0,2),(67,2,5),(116,139,113),(242,139,25),(175,4,20),(188,16,9),(174,11,152),(276,126,120),(258,8,7),(275,1,20),(259,101,51),(277,0,59),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_5_box : PLift (checkRows orbitTable [383,388,390,395,407,421,431,436,442,451] [[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(115,4,1),(238,8,7),(267,5,4),(129,3,5),(181,0,5),(166,0,2),(247,3,5),(42,0,4),(96,0,3),(116,107,97),(242,158,43),(183,17,55),(182,49,32),(174,55,47),(276,108,106),(257,2,55),(274,13,36),(259,18,97),(277,0,60),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,2,1),(232,1,4),(263,6,7),(122,1,3),(224,0,2),(172,0,3),(249,1,4),(40,0,1),(69,1,3),(116,112,135),(242,92,151),(183,34,22),(182,48,34),(174,155,8),(276,41,46),(257,3,4),(274,2,31),(259,91,47),(277,0,61),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,5,4),(233,1,5),(261,20,1),(137,0,1),(227,0,1),(167,0,8),(245,2,10),(58,0,1),(59,0,1),(116,0,34),(242,101,161),(193,0,15),(177,2,16),(174,99,130),(276,122,129),(255,5,7),(272,0,15),(259,45,8),(277,0,62),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,5,1),(239,8,1),(265,16,19),(147,0,1),(228,0,1),(163,0,5),(250,1,6),(55,0,1),(81,0,1),(116,4,63),(242,38,100),(193,6,2),(177,1,19),(174,23,84),(276,57,69),(255,6,9),(272,3,17),(259,2,85),(277,0,63),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(107,5,1),(236,7,8),(270,7,10),(117,0,1),(219,0,1),(171,0,5),(244,7,4),(46,0,1),(93,0,1),(116,86,35),(242,83,152),(189,0,3),(209,15,16),(174,164,117),(276,8,26),(256,9,14),(273,6,17),(259,120,75),(277,0,64),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,3,1),(232,3,10),(263,2,11),(136,1,3),(179,0,2),(172,0,4),(249,0,4),(51,0,2),(63,1,3),(116,56,90),(242,136,44),(178,26,2),(191,4,21),(174,69,100),(276,30,68),(254,11,26),(271,5,24),(259,52,23),(277,0,65),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(112,5,3),(231,2,5),(264,11,6),(118,1,5),(198,1,4),(168,0,3),(253,1,4),(48,0,3),(84,1,5),(116,66,154),(242,7,89),(178,13,32),(191,3,23),(174,104,9),(276,84,119),(254,12,27),(271,12,26),(259,90,54),(277,0,66),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(113,5,1),(241,1,8),(262,2,11),(133,0,1),(201,0,1),(170,0,4),(251,6,3),(47,0,1),(72,0,1),(116,72,2),(242,113,26),(178,24,6),(191,2,26),(174,30,140),(276,16,61),(254,13,29),(271,15,27),(259,43,21),(277,0,67),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(112,1,3),(231,4,10),(264,9,8),(151,0,1),(213,0,1),(168,0,4),(253,0,4),(34,0,1),(97,0,1),(116,118,76),(242,133,58),(189,7,23),(209,14,5),(174,14,148),(276,80,128),(256,10,17),(273,0,15),(259,38,14),(277,0,68),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(107,3,1),(236,11,1),(270,1,2),(134,0,1),(192,0,1),(171,0,6),(244,6,4),(41,0,1),(98,0,1),(116,84,100),(242,84,9),(178,23,18),(191,1,29),(174,158,6),(276,164,52),(254,14,30),(271,7,25),(259,28,3),(277,0,69),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_6_box : PLift (checkRows orbitTable [461,468,472,477,488,498,512,515,526,531] [[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,2,1),(239,12,7),(265,6,9),(157,0,3),(222,0,3),(163,0,8),(250,9,6),(39,0,2),(66,0,3),(116,95,157),(242,123,59),(178,10,9),(191,0,39),(174,20,88),(276,34,105),(254,15,32),(271,13,29),(259,57,37),(277,0,70),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,2,4),(234,3,1),(269,11,4),(143,0,1),(190,2,3),(173,0,7),(246,5,2),(32,2,6),(78,2,5),(116,161,102),(242,67,1),(183,45,51),(182,46,1),(174,57,163),(276,50,127),(257,5,39),(274,0,35),(259,98,70),(277,0,71),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,5,1),(239,14,1),(265,5,10),(123,1,2),(184,2,3),(163,0,9),(250,8,6),(18,0,2),(87,0,2),(116,140,93),(242,82,21),(189,6,10),(209,13,19),(174,110,60),(276,32,112),(256,12,18),(273,1,16),(259,13,114),(277,0,72),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(109,2,1),(235,0,6),(268,10,15),(159,0,1),(207,0,1),(165,0,6),(243,8,5),(16,0,1),(92,0,1),(116,143,127),(242,15,126),(189,12,20),(209,12,20),(174,35,18),(276,142,51),(256,0,16),(273,2,18),(259,87,62),(277,0,73),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(109,5,1),(235,2,14),(268,8,1),(144,2,5),(199,2,5),(165,0,8),(243,6,5),(44,1,2),(101,0,3),(116,6,46),(242,140,90),(183,3,28),(182,45,23),(174,124,157),(276,139,60),(257,6,43),(274,10,38),(259,36,22),(277,0,74),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,3,1),(232,6,10),(263,8,5),(122,0,2),(224,1,3),(172,0,6),(249,6,4),(40,2,3),(69,0,2),(116,14,116),(242,11,134),(183,38,18),(182,44,28),(174,147,73),(276,13,111),(257,7,45),(274,2,37),(259,65,47),(277,0,75),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,1,4),(234,6,5),(269,8,7),(141,2,1),(212,2,1),(173,0,8),(246,4,2),(25,2,1),(65,4,1),(116,160,158),(242,69,28),(189,19,17),(209,11,8),(174,52,50),(276,36,151),(256,1,19),(273,4,19),(259,17,128),(277,0,76),(0,0,0)],[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(115,0,1),(238,3,5),(267,3,6),(162,0,1),(217,0,1),(166,0,4),(247,1,5),(31,0,1),(68,0,1),(116,98,117),(242,162,128),(193,1,19),(177,0,18),(174,43,61),(276,72,15),(255,8,19),(272,6,1),(259,12,125),(277,0,77),(0,0,0)],[(0,0,0),(0,11,6),(1,10,9),(5,0,1),(115,3,1),(238,4,1),(267,2,7),(120,0,1),(223,0,1),(166,0,5),(247,0,5),(56,0,1),(88,0,1),(116,145,38),(242,121,91),(178,16,21),(191,37,5),(174,136,34),(276,66,21),(254,17,36),(271,2,28),(259,78,68),(277,0,78),(0,0,0)],[(0,0,0),(0,5,6),(1,18,13),(9,0,1),(111,0,1),(232,8,7),(263,3,10),(136,0,2),(179,1,3),(172,0,7),(249,5,4),(51,1,3),(63,0,2),(116,148,69),(242,60,29),(178,27,39),(191,36,8),(174,62,159),(276,4,133),(254,18,37),(271,5,30),(259,35,23),(277,0,79),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_7_box : PLift (checkRows orbitTable [536,541,544,566,573,578,579,594,596,604] [[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(114,0,3),(240,5,6),(266,3,4),(148,1,2),(221,0,2),(164,0,7),(248,0,7),(49,2,3),(91,0,2),(116,153,106),(242,160,135),(178,3,14),(191,35,12),(174,162,119),(276,110,78),(254,19,38),(271,9,3),(259,118,105),(277,0,80),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(112,0,3),(231,8,1),(264,0,3),(118,0,3),(198,3,6),(168,0,8),(253,5,4),(48,2,1),(84,0,4),(116,155,138),(242,96,72),(178,15,28),(191,34,18),(174,90,75),(276,43,14),(254,20,39),(271,12,6),(259,64,54),(277,0,81),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,5,4),(233,14,5),(261,16,5),(121,0,4),(218,0,4),(167,0,10),(245,0,10),(33,0,3),(67,0,4),(116,85,80),(242,22,2),(175,19,5),(188,14,2),(174,85,81),(276,83,45),(258,9,1),(275,1,21),(259,60,51),(277,0,82),(0,0,0)],[(0,0,0),(0,3,6),(1,8,19),(7,0,1),(108,3,4),(233,17,8),(261,12,9),(131,0,3),(197,3,2),(167,0,12),(245,11,10),(53,0,2),(89,1,3),(116,164,120),(242,111,102),(178,1,30),(191,33,28),(174,82,25),(276,73,59),(254,22,10),(271,11,8),(259,83,79),(277,0,83),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(106,2,4),(237,5,3),(260,0,9),(140,2,1),(214,0,3),(169,0,5),(252,5,4),(35,0,3),(99,0,3),(116,70,48),(242,50,48),(183,27,24),(182,40,35),(174,126,105),(276,88,85),(257,10,8),(274,12,11),(259,123,122),(277,0,84),(0,0,0)],[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,3,4),(234,9,10),(269,0,1),(143,2,3),(190,5,6),(173,0,1),(246,1,2),(32,0,1),(78,1,3),(116,74,81),(242,154,155),(183,47,48),(182,39,41),(174,46,56),(276,17,19),(257,11,12),(274,0,1),(259,69,70),(277,0,1),(0,0,0)],[(0,0,0),(0,1,6),(1,20,3),(11,0,1),(113,4,1),(241,9,10),(262,0,1),(145,1,2),(205,2,3),(170,0,1),(251,2,3),(15,0,1),(61,0,1),(116,115,129),(242,71,74),(175,26,27),(188,13,15),(174,109,122),(276,143,145),(258,10,14),(275,4,5),(259,117,119),(277,0,2),(0,0,0)],[(0,0,0),(0,9,6),(1,0,15),(12,0,1),(107,0,1),(236,6,4),(270,13,4),(125,1,2),(216,1,2),(171,0,1),(244,3,4),(36,1,3),(95,0,2),(116,128,40),(242,46,61),(175,25,6),(188,12,19),(174,64,156),(276,124,137),(258,12,18),(275,12,14),(259,100,103),(277,0,4),(0,0,0)],[(0,0,0),(0,7,6),(1,12,21),(8,0,1),(112,1,3),(231,0,10),(264,5,12),(118,2,4),(198,0,2),(168,0,1),(253,3,4),(48,0,4),(84,3,5),(116,16,131),(242,57,68),(178,37,8),(191,31,11),(174,4,113),(276,28,44),(254,23,25),(271,12,14),(259,50,54),(277,0,5),(0,0,0)],[(0,0,0),(0,10,6),(1,16,1),(2,0,1),(110,0,1),(239,9,13),(265,3,12),(152,0,3),(185,1,2),(163,0,2),(250,4,6),(30,1,3),(73,1,2),(116,136,110),(242,86,103),(175,15,2),(188,11,26),(174,97,70),(276,166,18),(258,13,20),(275,3,6),(259,7,16),(277,0,6),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_8_box : PLift (checkRows orbitTable [611,613,617,620] [[(0,0,0),(0,2,6),(1,14,11),(3,0,1),(105,0,4),(234,0,7),(269,10,5),(126,0,1),(220,1,2),(173,0,3),(246,9,2),(43,0,1),(75,1,2),(116,26,41),(242,27,49),(178,35,19),(191,30,22),(174,137,146),(276,11,38),(254,0,21),(271,4,10),(259,40,46),(277,0,8),(0,0,0)],[(0,0,0),(0,0,6),(1,4,17),(10,0,1),(114,0,3),(240,0,6),(266,5,2),(124,0,1),(215,0,1),(164,0,2),(248,5,7),(14,0,1),(94,0,1),(116,104,133),(242,39,62),(183,4,37),(182,38,25),(174,72,96),(276,90,118),(257,13,35),(274,4,8),(259,126,5),(277,0,9),(0,0,0)],[(0,0,0),(0,8,6),(1,6,7),(4,0,1),(106,0,4),(237,7,6),(260,8,1),(158,0,1),(230,0,1),(169,0,1),(252,3,4),(28,0,1),(104,0,1),(116,67,123),(242,54,75),(189,11,5),(209,10,3),(174,121,161),(276,75,104),(256,3,13),(273,3,5),(259,34,42),(277,0,10),(0,0,0)],[(0,0,0),(0,4,6),(1,2,5),(6,0,1),(109,6,1),(235,11,13),(268,7,2),(156,0,3),(200,3,2),(165,0,2),(243,3,5),(50,0,2),(80,0,3),(116,167,61),(242,146,5),(193,14,7),(177,17,12),(174,115,2),(276,98,136),(255,10,15),(272,5,8),(259,30,41),(277,0,11),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private theorem checked_rows : ∀ j ∈ ([14, 27, 44, 48, 49, 53, 54, 69, 71, 72, 74, 84, 88, 93, 96, 111, 127, 133, 136, 142, 148, 153, 163, 190, 191, 195, 198, 200, 211, 226, 238, 244, 254, 258, 260, 263, 290, 293, 296, 302, 303, 305, 327, 343, 358, 363, 368, 373, 378, 379, 383, 388, 390, 395, 407, 421, 431, 436, 442, 451, 461, 468, 472, 477, 488, 498, 512, 515, 526, 531, 536, 541, 544, 566, 573, 578, 579, 594, 596, 604, 611, 613, 617, 620] : List ℕ), (Nat.digits 2 ((2 ^ (5918945 + 6123600 * j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_1_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_2_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_3_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_4_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_5_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_6_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_7_box.down) (checkRows_sound orbitTable_ok rowChunk_8_box.down))))))))

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro j hmem hle
  have hfilter : j ∈ ([14, 27, 44, 48, 49, 53, 54, 69, 71, 72, 74, 84, 88, 93, 96, 111, 127, 133, 136, 142, 148, 153, 163, 190, 191, 195, 198, 200, 211, 226, 238, 244, 254, 258, 260, 263, 290, 293, 296, 302, 303, 305, 327, 343, 358, 363, 368, 373, 378, 379, 383, 388, 390, 395, 407, 421, 431, 436, 442, 451, 461, 468, 472, 477, 488, 498, 512, 515, 526, 531, 536, 541, 544, 566, 573, 578, 579, 594, 596, 604, 611, 613, 617, 620, 627, 628, 631, 636, 642, 652, 654, 661, 664, 674, 677, 678, 698, 699, 702, 703, 705, 710, 714, 718, 720, 723, 725, 726, 732, 747, 751, 759, 776, 784, 787, 788, 789, 792, 804, 807, 819, 823, 827, 831, 847, 868, 881, 892, 893, 898, 911, 913, 919, 923, 930, 942, 947, 952, 956, 957, 959, 967, 972, 982, 986, 1002, 1009, 1013, 1014, 1020, 1031, 1033, 1041, 1051, 1052, 1062, 1077, 1084, 1094, 1097, 1102, 1113, 1124, 1129, 1130, 1133, 1134, 1135] : List ℕ).filter (fun n => decide (n ≤ 620)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hle⟩
  change j ∈ ([14, 27, 44, 48, 49, 53, 54, 69, 71, 72, 74, 84, 88, 93, 96, 111, 127, 133, 136, 142, 148, 153, 163, 190, 191, 195, 198, 200, 211, 226, 238, 244, 254, 258, 260, 263, 290, 293, 296, 302, 303, 305, 327, 343, 358, 363, 368, 373, 378, 379, 383, 388, 390, 395, 407, 421, 431, 436, 442, 451, 461, 468, 472, 477, 488, 498, 512, 515, 526, 531, 536, 541, 544, 566, 573, 578, 579, 594, 596, 604, 611, 613, 617, 620] : List ℕ) at hfilter
  exact checked_rows j hfilter

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 :=
  A249609OrbitProof.all_rows
