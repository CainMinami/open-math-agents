import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、62行の商のパリティを確かめる (122周期)。 -/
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
  | r :: rs, ws :: wss => checkRow orbs (3240 * r + 2705 - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (3240 * r + 2705)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 3240 * r + 2705 - 90 + 90 = 3240 * r + 2705 by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
private def orb0 : Orbit := (23,5,[(1,10,0),(2,20,0),(3,17,1),(4,11,0),(5,22,0),(6,21,1),(7,19,0),(8,15,1),(9,7,0),(10,14,0),(11,5,1)])
private def orb1 : Orbit := (7436429,244070,[(95,7129945,0),(360,7357176,0),(455,2926746,0),(720,6387207,1),(815,5190007,1),(1080,3477300,0),(1175,4543361,1),(1440,2184008,1),(1535,2603423,0),(1800,5740561,1),(1895,4220038,0),(2160,1537362,0),(2255,1633454,1),(2520,3800623,0),(2615,1310131,1),(2880,3153977,0),(2975,340162,0),(3240,1214039,1),(3335,4866684,1),(3600,2830654,0),(3695,3573392,0),(3960,244070,0)])
private def orb2 : Orbit := (231905038365,4941636328,[(18815,108823185194,1),(83160,4941636328,0)])
private def orb3 : Orbit := (231905038365,67271844268,[(33935,149154496214,1),(83160,67271844268,0)])
private def orb4 : Orbit := (231905038365,70938327088,[(64175,179402979479,0),(83160,70938327088,1)])
private def orb5 : Orbit := (231905038365,76438051318,[(26375,159237323969,0),(83160,76438051318,1)])
private def orb6 : Orbit := (231905038365,140601500668,[(56615,7994907644,1),(83160,140601500668,1)])
private def orb7 : Orbit := (231905038365,145184604193,[(11255,128988840704,0),(83160,145184604193,1)])
private def orb8 : Orbit := (231905038365,153434190538,[(79295,68491874174,0),(83160,153434190538,0)])
private def orb9 : Orbit := (231905038365,164433638998,[(3695,28160563154,0),(83160,164433638998,1)])
private def orb10 : Orbit := (231905038365,192848880853,[(71735,98740357439,0),(83160,192848880853,1)])
private def orb11 : Orbit := (231905038365,199265225788,[(41495,58409046419,0),(83160,199265225788,1)])
private def orb12 : Orbit := (231905038365,200181846493,[(49055,169320151724,0),(83160,200181846493,0)])
private def orb13 : Orbit := (4958150707125,14181804572,[(11166035,2280539200246,1),(13097700,3319615609322,1),(15717240,1005811945997,1),(18650435,1808334370996,0),(26134835,1336129541746,0),(26195400,1666898706947,0),(30625475,61176502771,0),(31748135,3461051273371,1),(36238775,2186098234396,0),(39293100,14181804572,0)])
private def orb14 : Orbit := (4958150707125,164428795697,[(4872335,4575305356621,0),(11234075,703225756771,1),(13097700,3469862600447,1),(13105175,3064249903021,0),(15717240,1156058937122,1),(16847375,2828147488396,0),(17970035,1269871551871,1),(24331775,2355942659146,0),(26195400,1817145698072,0),(28814940,4461492741872,1),(36681035,89359478746,0),(39293100,164428795697,1)])
private def orb15 : Orbit := (4958150707125,254576990372,[(10478160,915663751322,0),(13819595,4244015407246,1),(14568035,3205164782896,0),(15690695,1646888846371,1),(22052435,2732959953646,0),(23575860,4221097556072,1),(26195400,1907293892747,0),(34401695,466376773246,1),(36673560,2568380653697,0),(39293100,254576990372,1)])
private def orb16 : Orbit := (4958150707125,314675786822,[(2320835,3184820780371,0),(2619540,2959022830622,0),(3069275,2145970156021,0),(13547435,2476513536496,0),(15717240,1306305928247,0),(26195400,1967392689197,1),(29264675,493253253646,1),(37871735,3420923194996,0),(39293100,314675786822,1)])
private def orb17 : Orbit := (4958150707125,404823981497,[(13097700,3710257786247,1),(15758735,4165439030521,1),(23575860,4371344547197,1),(30727535,3221029372021,0),(31850195,1662753435496,0),(39293100,404823981497,0)])
private def orb18 : Orbit := (4958150707125,615169769072,[(1708475,4733764605646,0),(2619540,3259516812872,0),(4702235,578362108246,1),(8444435,342259693621,0),(13097700,3920603573822,0),(15717240,1606799910497,0),(16677275,3789354947146,1),(17799935,2231079010621,0),(23413235,4356000742246,0),(26195400,2267886671447,1),(28814940,4912233715247,1),(30897635,3883795912996,0),(31646075,2844945288646,0),(33517175,247818727771,1),(34639835,3647693498371,0),(39293100,615169769072,1)])
private def orb19 : Orbit := (4958150707125,705317963747,[(551795,965644725121,0),(8036195,493439895871,0),(8784635,4412739978646,1),(10478160,1366404724697,1),(11778395,257337481246,1),(13097700,4010751768497,1),(19262795,4743283359121,0),(21882335,1107306173896,1),(23575860,4671838529447,0),(24876095,1910054383621,0),(26195400,2358034866122,0),(29366735,635101344646,1),(31237835,2996125490896,0),(32360495,1437849554371,0),(36673560,3019121627072,1),(36851135,162896515396,1),(39293100,705317963747,0)])
private def orb20 : Orbit := (4958150707125,855564954872,[(11846435,3207031205146,1),(26195400,2508281857247,0),(26815235,2262621546646,1),(39293100,855564954872,0)])
private def orb21 : Orbit := (4958150707125,1216157733572,[(1980635,1011372070246,0),(13097700,4521591538322,0),(13207235,303064826371,1),(15717240,2207787874997,1),(20691635,4789010704246,1),(21440075,3750160079896,0),(22562735,2191884143371,1),(26195400,2868874635947,0),(26304935,1955781728746,1),(39293100,1216157733572,0)])
private def orb22 : Orbit := (4958150707125,1757046901622,[(10478160,2418133662572,0),(13377335,2747891331646,0),(27597695,2842332297496,1),(29468795,245205736621,0),(36673560,4070850564947,1),(39293100,1757046901622,0)])
private def orb23 : Orbit := (4958150707125,3770356582697,[(517775,1114771862896,1),(7253735,1681417657996,1),(15717240,4761986724122,0),(17357675,2531386350646,0),(29706935,264803170246,1),(39293100,3770356582697,1)])
private def orb24 : Orbit := (14874452121375,23307701062,[(30625475,2965772297216,0),(32557140,13056160988362,0),(33679800,4273151164312,1),(38170440,13764468232237,1),(43783740,14472775476112,1),(69918575,12882073711466,0),(77463540,3848166817987,0),(93494435,9907183287191,0),(109211675,7923923004341,1),(117879300,23307701062,0)])
private def orb25 : Orbit := (14874452121375,359823632737,[(5613300,1068130876612,1),(6735960,7159573173937,0),(10315535,4768736190716,1),(17962560,8576187661687,0),(33891395,1793845766441,1),(44906400,6026281583737,0),(49608635,14685037604966,0),(67359600,8859510559237,1),(73184495,11710147180691,0),(84199500,10984432290862,0),(88901735,9726886897841,1),(106652700,13817661266362,1),(107775360,5034651442312,1),(112477595,6751996473566,0),(113388660,5742958686187,0),(117879300,359823632737,0)])
private def orb26 : Orbit := (14874452121375,410217033487,[(11226600,1826831521237,0),(22154495,10808665233941,1),(34802460,10751502794062,0),(61746300,8201596716112,1),(74095560,835201379812,1),(77164835,3867254243966,1),(100740695,892363819691,0),(116457935,13783555658216,1),(117879300,410217033487,1)])
private def orb27 : Orbit := (14874452121375,480207867862,[(12349260,7988264652937,1),(21133895,4047550633316,0),(29189160,10113186384562,0),(36851135,2064290350466,1),(51642360,12946415360062,1),(57255660,13654722603937,1),(60426995,13963852047566,0),(61746300,8271587550487,0),(62868960,14363029847812,0),(67359600,8979894794362,1),(76144235,11980591764716,0),(99720095,9005701340441,0),(101039400,13229738257612,1),(106652700,13938045501487,0),(112266000,14646352745362,0),(115437335,7022441057591,0),(117879300,480207867862,0)])
private def orb28 : Orbit := (14874452121375,863197713562,[(11226600,2279812201312,0),(18378275,11079109817966,1),(41954135,8104219393691,1),(81247235,3146068686566,0),(88690140,6104671318237,1),(117879300,863197713562,0)])
private def orb29 : Orbit := (14874452121375,868796980312,[(21330540,12485035779862,0),(21440075,6571700084216,0),(32557140,13901650267612,1),(60733175,1613549377091,1),(77463540,4693656097237,1),(84309035,13513111074191,0),(99916740,7526885072737,0),(100026275,11529850791341,0),(105530040,8235192316612,1),(117879300,868796980312,1)])
private def orb30 : Orbit := (14874452121375,970143708487,[(69000035,9276145924466,0),(90935460,3520049786437,1),(92575895,6301255500191,1),(101039400,13719674098237,0),(107775360,5644971518062,0),(117879300,970143708487,1)])
private def orb31 : Orbit := (14874452121375,1075969850062,[(1130135,5399773553441,0),(5613300,1784277093937,1),(16847375,3416513270591,1),(32557140,14108823137362,1),(38170440,14817130381237,0),(56133000,8159042288812,1),(56140475,13332814684841,1),(77463540,4900828966987,0),(79716335,10357924260566,1),(84199500,11700578508187,0),(95433575,8374663977716,1),(117879300,1075969850062,1)])
private def orb32 : Orbit := (14874452121375,3900799925437,[(29094575,5219477164091,1),(88690140,9142273530112,0),(91963535,12160888154066,0),(107680775,10177627871216,1),(116756640,12683809749487,1),(117879300,3900799925437,1)])
private def orb33 : Orbit := (14874452121375,4329143831812,[(11226600,5745758319562,1),(51139535,14414593020941,0),(90432635,9456442313816,0),(117879300,4329143831812,0)])
private def orb34 : Orbit := (14874452121375,4959621267862,[(10825835,10628368844591,1),(34401695,7653478420316,1),(44906400,10626079218862,1),(50118935,5670218137466,1),(72972900,14167615438237,1),(85322160,6801220101937,0),(89412035,712067430341,1),(90935460,7509527345812,1),(112987895,12611629127441,1),(117879300,4959621267862,0)])
private def orb35 : Orbit := (24350029028325,422310567832,[(249480,17815188445207,1),(1247400,14336612869732,1),(1288895,9456050883401,1),(1746360,422310567832,0)])
private def orb36 : Orbit := (24350029028325,711046089907,[(653855,9841031579501,1),(997920,21582499542757,0),(1247400,14625348391807,0),(1746360,711046089907,0)])
private def orb37 : Orbit := (24350029028325,931035059107,[(249480,18323912936482,0),(498960,11366761785532,1),(585815,18503097241751,0),(748440,4409610634582,1),(1247400,14845337361007,1),(1496880,7888186210057,0),(1746360,931035059107,0)])
private def orb38 : Orbit := (24350029028325,2347214048332,[(249480,19740091925707,0),(1130135,23315355943001,1),(1247400,16261516350232,1),(1496880,9304365199282,1),(1746360,2347214048332,0)])
private def orb39 : Orbit := (24350029028325,2470957843507,[(109535,2911379049701,0),(249480,19863835720882,1),(498960,12906684569932,1),(748440,5949533418982,0),(1247400,16385260145407,1),(1746360,2470957843507,0)])
private def orb40 : Orbit := (24350029028325,4574602361482,[(222935,23411601117026,1),(249480,21967480238857,0),(498960,15010329087907,1),(748440,8053177936957,1),(1247400,18488904663382,0),(1746360,4574602361482,0)])
private def orb41 : Orbit := (24350029028325,4780842020107,[(249480,22173719897482,0),(268295,17636890675526,0),(1247400,18695144322007,1),(1496880,11737993171057,1),(1746360,4780842020107,0)])
private def orb42 : Orbit := (24350029028325,4973332368157,[(249480,22366210245532,0),(427055,19658039330051,1),(748440,8451907943632,0),(1247400,18887634670057,0),(1496880,11930483519107,1),(1746360,4973332368157,0)])
private def orb43 : Orbit := (24350029028325,5812040313232,[(495095,22641639724826,0),(748440,9290615888707,1),(1746360,5812040313232,1)])
private def orb44 : Orbit := (24350029028325,6953233090957,[(249480,24346110968332,1),(748440,10431808666432,0),(1247400,20867535392857,0),(1496880,13910384241907,1),(1561055,17155664805401,1),(1746360,6953233090957,0)])
private def orb45 : Orbit := (24350029028325,9538103479057,[(748440,13016679054532,0),(1198175,10418502623651,1),(1496880,16495254630007,1),(1746360,9538103479057,0)])
set_option maxRecDepth 4096 in private def orb46 : Orbit := (24790753535625,340334939401,[(3681635,2076893941193,1),(3742200,5770690475776,0),(5382635,10415135343068,0),(5443200,5593380362026,0),(8614535,16018134937568,0),(9695700,17006552420776,0),(15418535,23502488160068,1),(16159500,7278759653776,0),(20691635,11087047353068,1),(20752200,3997589338276,0),(21372035,21967355859443,1),(22222535,4040370148193,0),(23303700,498047619526,0),(24664500,13937221030651,1),(26705700,23856322078276,1),(27495635,23960694822443,0),(29026535,14758299918818,1),(32659200,1678559692651,1),(35210700,14346900714526,1),(38612700,15070139336401,0),(40083035,23147867932568,0),(40933535,5220882221318,1),(41103635,4437918087443,1),(41164200,10492738768276,1),(42804635,12776159489318,0),(45076500,2108770021276,1),(45416700,1426592688901,1),(50289035,18206515025693,1),(50519700,11673250841401,1),(55392035,6574038352568,0),(57263135,14129315620568,1),(57834000,7246097264401,1),(58113635,13448071499318,1),(58794035,24328380005693,0),(60385500,23148014834401,0),(60725700,5220095912026,1),(62426700,6120644647651,0),(63216635,8282747922443,0),(68890500,13638593470651,1),(70020635,20078536542443,0),(73252535,1968641450693,0),(74844000,9784431524401,1),(75974135,15309827693693,0),(80056535,1907982727568,0),(80797500,21020293469401,1),(81137700,8481668793901,1),(82608035,14954274255068,1),(84479135,22509551523068,0),(86751000,4231825330651,1),(88561535,24197730448193,1),(90493200,9662180867026,0),(93555000,12145455670651,0),(94405500,4511788668151,1),(96106500,5412337403776,0),(96386135,14049992674943,0),(97917035,12392609716943,1),(102339635,3891989579318,1),(102910500,13325967743776,0),(103250700,4020919616401,1),(105462000,6592849476901,0),(106422035,21748051245068,0),(106652700,18756323280151,0),(109824035,9322345115693,0),(110674535,4329665596943,1),(118329035,17599927794443,1),(121050635,5072501652443,1),(122472000,8053324887526,1),(122812200,903994458901,1),(123322500,15509681776276,1),(126214200,13483680423901,0),(126724500,12999343850026,1),(126834035,17254639678193,0),(127915200,14384229159526,1),(128425500,21444904531276,0),(128535035,10502857188818,0),(133868700,21308655707026,0),(134719200,22297859499526,0),(135339035,14753633863193,0),(136080000,14179855923151,1),(139761635,6253013725568,1),(140672700,8742967908901,1),(142143035,15770833989443,1),(142373700,19344246288901,0),(144074700,23478371572651,1),(145545035,18435151751318,0),(145715135,6873599123693,1),(145775700,23301061458901,1),(146286000,4493124445651,1),(146626200,16745253305776,1),(147246035,11683369261943,1),(148327200,14412225493276,0),(149967635,14245967011193,1),(152519135,17591528894318,1),(156832200,4902804129526,0),(158193000,19419836390026,1),(158302535,671477986943,0),(159043500,20409040182526,0),(163405535,4129025205068,1),(164426135,8054111196818,1),(165957035,12863881335068,1),(166127135,2380187556818,0),(167548500,20600348463151,0),(167828135,20419158603068,0),(169359035,11216763699443,1),(171060035,6620698908818,1),(171801000,1833472739401,1),(171910535,13484466733193,0),(174352500,8034660665026,0),(175312535,1058760603818,1),(175482635,15365820361193,1),(176333135,3905987746193,0),(176393700,17953761712651,1),(180306000,16036946061901,1),(181266035,1679346001943,1),(182116535,5309537278193,0),(182286635,2370855445568,0),(183987635,12864814546193,0),(185749200,19134273785776,0),(192553200,4412868288901,0),(193403700,22647813671401,1),(194023535,2239272676943,1),(194193635,16546332434318,1),(194254200,9624852422026,0),(196465500,340334939401,0)])
private def orb47 : Orbit := (193367877577875,1118447361719,[(3171335,17914220345092,0),(20011235,100786167878467,0),(26943840,34267226375069,0),(36851135,183658115411842,0),(43783740,6643243863944,0),(50519700,111614377406219,1),(63794975,6864627340642,1),(67359600,83990394895094,1),(80634875,89736574874017,0),(94303440,117139173908444,1),(97474775,172608522407392,0),(101039400,28742429872844,0),(104210735,128410150389592,1),(111143340,89515191397319,0),(114314675,62112592362892,1),(117879300,1118447361719,0)])
private def orb48 : Orbit := (193367877577875,5813432531594,[(5620775,142910011565392,1),(10103940,66586194056069,1),(22460675,32414081520892,0),(26943840,38962211544944,0),(50519700,116309362576094,0),(60623640,177082124100569,0),(89820275,170533994076517,0),(96556235,126335622058717,1),(113396135,15839692014217,1),(117879300,5813432531594,0)])
private def orb49 : Orbit := (193367877577875,12910503137219,[(4702235,131467350035092,1),(14806175,65169792008392,1),(21542135,20971419990592,0),(33679800,151030415692844,0),(43783740,18435299639444,1),(48485975,37545809497267,1),(50519700,123406433181719,1),(55221935,186715315057342,1),(60623640,184179194706194,1),(77463540,156555212195069,1),(82165775,9921826986142,1),(94303440,128931229683944,1),(99005675,92793774519517,0),(117879300,12910503137219,0)])
private def orb50 : Orbit := (193367877577875,19461645234719,[(9294935,28941976209217,0),(36238775,45516365715892,1),(50519700,129957575279219,0),(53078675,128388313249267,0),(60623640,190730336803694,0),(67359600,102333592768094,0),(93494435,56565958720342,1),(110334335,139437906253717,0),(111143340,107858389270319,1),(117879300,19461645234719,0)])
private def orb51 : Orbit := (193367877577875,21820056389819,[(39912935,89845760575642,0),(73592735,62221778064517,0),(101039400,49444038900944,0),(117879300,21820056389819,1)])
private def orb52 : Orbit := (193367877577875,45185796537569,[(721895,131685721438342,1),(10825835,65388163411642,0),(17561795,21189791393842,1),(27665735,148260110945017,0),(40415760,94908965057594,0),(57255660,67284982546469,0),(67359600,128057744070944,1),(101761295,48813773904967,0),(107775360,177780912590969,1),(117879300,45185796537569,0)])
private def orb53 : Orbit := (193367877577875,62546323095944,[(5314595,114434380581592,0),(6735960,167517456638219,0),(23575860,139893474127094,0),(40415760,112269491615969,0),(55834295,169682345603842,1),(65938235,103384787577142,0),(89514095,142058363092717,1),(117879300,62546323095944,0)])
private def orb54 : Orbit := (193367877577875,76019838676469,[(10103940,136792600200944,0),(50519700,186515768720969,1),(50629235,105481153048342,1),(67359600,158891786209844,1),(67469135,188353100581717,1),(84309035,77857170537217,1),(94412975,11559612510517,1),(101039400,103643821187594,1),(101148935,160729118070592,1),(117879300,76019838676469,0)])
private def orb55 : Orbit := (193367877577875,83007723580469,[(10103940,143780485104944,0),(35320235,167389445869717,1),(43783740,88532520082694,1),(45424175,101091887843017,1),(84199500,138255688602719,1),(85839935,29269533314092,0),(112783775,45843922820767,1),(117879300,83007723580469,1)])
private def orb56 : Orbit := (193367877577875,102399104189069,[(30727535,30667110294892,1),(57255660,124498290197969,1),(64407335,3043127783767,1),(101039400,130023086700194,0),(104823095,124588650832717,1),(117879300,102399104189069,0)])
private def orb57 : Orbit := (193367877577875,139784288425469,[(17867975,91701917503267,1),(43783740,145309084927694,0),(58283735,19879562974342,1),(91963535,185623458041092,0),(101039400,167408270936594,0),(117879300,139784288425469,1)])
private def q58_0 : { xs : List Point // Path 223116781820625 (0,5517131609639,0) xs } := ⟨[(266486135,132465330697402,1)], checkPathQM_sound (by decide +kernel)⟩
private def q58_1 : { xs : List Point // Path 223116781820625 (266486135,132465330697402,1) xs } := ⟨[(1579998335,24094322384527,1)], checkPathQM_sound (by decide +kernel)⟩
private def q58_2 : { xs : List Point // Path 223116781820625 (1579998335,24094322384527,1) xs } := ⟨[(1613678135,15594635458027,1),(1768189500,5517131609639,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb58 : Orbit := (223116781820625,5517131609639,q58_0.1 ++ (q58_1.1 ++ (q58_2.1)))
private lemma orb58_ok : OrbitValid orb58 := ⟨by decide, by decide, Path.trans (q58_0.2) (Path.trans (q58_1.2) (q58_2.2)), by decide +kernel⟩
private def q59_0 : { xs : List Point // Path 223116781820625 (0,11690323201514,0) xs } := ⟨[(113396135,55573400053027,1),(332314835,325435030777,0),(702792635,129945660659902,1),(921711335,74697695637652,0),(1005910835,53448478321402,1)], checkPathQM_sound (by decide +kernel)⟩
private def q59_1 : { xs : List Point // Path 223116781820625 (1005910835,53448478321402,1) xs } := ⟨[(1376388635,183068703950527,0),(1713186635,98071834685527,0),(1768189500,11690323201514,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb59 : Orbit := (223116781820625,11690323201514,q59_0.1 ++ (q59_1.1))
private lemma orb59_ok : OrbitValid orb59 := ⟨by decide, by decide, Path.trans (q59_0.2) (q59_1.2), by decide +kernel⟩
private def q60_0 : { xs : List Point // Path 223116781820625 (0,16981630280264,0) xs } := ⟨[(679829135,13158954421777,0)], checkPathQM_sound (by decide +kernel)⟩
private def q60_1 : { xs : List Point // Path 223116781820625 (679829135,13158954421777,0) xs } := ⟨[(1100826635,130029649661152,1)], checkPathQM_sound (by decide +kernel)⟩
private def q60_2 : { xs : List Point // Path 223116781820625 (1100826635,130029649661152,1) xs } := ⟨[(1768189500,16981630280264,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb60 : Orbit := (223116781820625,16981630280264,q60_0.1 ++ (q60_1.1 ++ (q60_2.1)))
private lemma orb60_ok : OrbitValid orb60 := ⟨by decide, by decide, Path.trans (q60_0.2) (Path.trans (q60_1.2) (q60_2.2)), by decide +kernel⟩
private def q61_0 : { xs : List Point // Path 223116781820625 (0,33737436029639,0) xs } := ⟨[(110334335,193920082912027,1),(649211135,57925092088027,1),(699730835,45175561698277,0),(783930335,23926344382027,0)], checkPathQM_sound (by decide +kernel)⟩
private def q61_1 : { xs : List Point // Path 223116781820625 (783930335,23926344382027,0) xs } := ⟨[(1154408135,153546570011152,1),(1204927835,140797039621402,1),(1768189500,33737436029639,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb61 : Orbit := (223116781820625,33737436029639,q61_0.1 ++ (q61_1.1))
private lemma orb61_ok : OrbitValid orb61 := ⟨by decide, by decide, Path.trans (q61_0.2) (q61_1.2), by decide +kernel⟩
private def q62_0 : { xs : List Point // Path 223116781820625 (0,119280233802764,0) xs } := ⟨[(117988835,168177454028902,0),(454786835,83180584763902,1),(538986335,61931367447652,1),(623185835,40682150131402,0),(909464135,191551593076777,1)], checkPathQM_sound (by decide +kernel)⟩
private def q62_1 : { xs : List Point // Path 223116781820625 (909464135,191551593076777,1) xs } := ⟨[(1296781835,93805193422027,0),(1768189500,119280233802764,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb62 : Orbit := (223116781820625,119280233802764,q62_0.1 ++ (q62_1.1))
private lemma orb62_ok : OrbitValid orb62 := ⟨by decide, by decide, Path.trans (q62_0.2) (q62_1.2), by decide +kernel⟩
private def q63_0 : { xs : List Point // Path 223116781820625 (0,142209231144014,0) xs } := ⟨[(186879335,120807657323902,1),(439477835,57060005375152,1)], checkPathQM_sound (by decide +kernel)⟩
private def q63_1 : { xs : List Point // Path 223116781820625 (439477835,57060005375152,1) xs } := ⟨[(1399352135,37935709790527,1)], checkPathQM_sound (by decide +kernel)⟩
private def q63_2 : { xs : List Point // Path 223116781820625 (1399352135,37935709790527,1) xs } := ⟨[(1651950635,197304839662402,0),(1768189500,142209231144014,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb63 : Orbit := (223116781820625,142209231144014,q63_0.1 ++ (q63_1.1 ++ (q63_2.1)))
private lemma orb63_ok : OrbitValid orb63 := ⟨by decide, by decide, Path.trans (q63_0.2) (Path.trans (q63_1.2) (q63_2.2)), by decide +kernel⟩
private def q64_0 : { xs : List Point // Path 223116781820625 (0,145736769196514,0) xs } := ⟨[(121050635,78334419391777,0),(171570335,65584889002027,1),(205250135,57085202075527,1),(592567835,182455584241402,1),(676767335,161206366925152,0),(794646635,131457462682402,0)], checkPathQM_sound (by decide +kernel)⟩
private def q64_1 : { xs : List Point // Path 223116781820625 (794646635,131457462682402,0) xs } := ⟨[(1215644135,25211376101152,0),(1266163835,12461845711402,0),(1350363335,214329410215777,0),(1687161335,129332540950777,0),(1720841135,120832854024277,1),(1768189500,145736769196514,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb64 : Orbit := (223116781820625,145736769196514,q64_0.1 ++ (q64_1.1))
private lemma orb64_ok : OrbitValid orb64 := ⟨by decide, by decide, Path.trans (q64_0.2) (q64_1.2), by decide +kernel⟩
private def q65_0 : { xs : List Point // Path 223116781820625 (0,163374459459014,0) xs } := ⟨[(297104135,107100652319902,0),(516022835,51852687297652,1),(600222335,30603469981402,0),(684421835,9354252665152,0),(970700135,160223695610527,0)], checkPathQM_sound (by decide +kernel)⟩
private def q65_1 : { xs : List Point // Path 223116781820625 (970700135,160223695610527,0) xs } := ⟨[(1768189500,163374459459014,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb65 : Orbit := (223116781820625,163374459459014,q65_0.1 ++ (q65_1.1))
private lemma orb65_ok : OrbitValid orb65 := ⟨by decide, by decide, Path.trans (q65_0.2) (q65_1.2), by decide +kernel⟩
private def q66_0 : { xs : List Point // Path 223116781820625 (0,193358532905264,0) xs } := ⟨[(301696835,200303247007027,1),(1008972635,21809821550527,1)], checkPathQM_sound (by decide +kernel)⟩
private def q66_1 : { xs : List Point // Path 223116781820625 (1008972635,21809821550527,1) xs } := ⟨[(1312090835,168429421032652,0),(1598369135,96182082157402,0),(1648888835,83432551767652,1),(1768189500,193358532905264,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb66 : Orbit := (223116781820625,193358532905264,q66_0.1 ++ (q66_1.1))
private lemma orb66_ok : OrbitValid orb66 := ⟨by decide, by decide, Path.trans (q66_0.2) (q66_1.2), by decide +kernel⟩
private def q67_0 : { xs : List Point // Path 223116781820625 (0,195122301931514,0) xs } := ⟨[(1472835335,209877993149527,0)], checkPathQM_sound (by decide +kernel)⟩
private def q67_1 : { xs : List Point // Path 223116781820625 (1472835335,209877993149527,0) xs } := ⟨[(1506515135,201378306223027,0),(1641234335,167379558517027,0),(1768189500,195122301931514,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb67 : Orbit := (223116781820625,195122301931514,q67_0.1 ++ (q67_1.1))
private lemma orb67_ok : OrbitValid orb67 := ⟨by decide, by decide, Path.trans (q67_0.2) (q67_1.2), by decide +kernel⟩
private def q68_0 : { xs : List Point // Path 223116781820625 (0,197767955470889,0) xs } := ⟨[(105741635,129819677158027,0),(240460835,95820929452027,0),(358340135,66072025209277,1),(493059335,32073277503277,1),(526739135,23573590576777,0),(829857335,170193190058902,1),(914056835,148943972742652,0)], checkPathQM_sound (by decide +kernel)⟩
private def q68_1 : { xs : List Point // Path 223116781820625 (914056835,148943972742652,0) xs } := ⟨[(1419253835,21448668845152,1),(1452933635,12948981918652,0),(1671852335,180817798717027,0),(1768189500,197767955470889,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb68 : Orbit := (223116781820625,197767955470889,q68_0.1 ++ (q68_1.1))
private lemma orb68_ok : OrbitValid orb68 := ⟨by decide, by decide, Path.trans (q68_0.2) (q68_1.2), by decide +kernel⟩
set_option maxRecDepth 4096 in private def orb69 : Orbit := (322279795963125,4373743802143,[(2150735,66419177261249,1),(3402000,99850574000893,1),(3572100,170481591207643,1),(4702235,3819374996249,0),(6804000,153290909074018,1),(8104235,256644932981249,0),(8505000,243065819299018,1),(9355500,203880284160268,1),(12356735,110275434080624,0),(12526835,218199434264624,1),(13377335,57211183090874,1),(15078335,43502311664624,1),(18711000,81107028555268,1),(20011235,104634172829999,1),(20412000,142857608696518,1),(21262500,271818054060268,0),(21882335,156812806462124,0),(22732835,318104351251499,1),(24263735,112398489389999,0),(26365500,176826493646518,0),(28236600,281183760910768,1),(31638600,124441620355768,0),(32938835,39680812107749,0),(37191335,201578944128374,1),(37592100,158410505305768,1),(38272500,34581787918393,1),(38442600,301383115711393,1),(38722235,304140713188124,1),(38892335,243918732869624,1),(39293100,262197580572643,1),(39742835,181015636988999,1),(41674500,228143773410268,1),(43545600,10221244711393,0),(45076500,253559778399643,1),(48077735,242754085385624,0),(48478500,96817637844643,0),(49098335,119629009186499,1),(54432000,130786522794643,1),(55452600,288341490239518,1),(55732235,68966843632499,1),(56303100,235143790058893,0),(58453835,58242381383999,1),(61005335,177800724663374,1),(63957600,106668614480143,1),(64237235,210604962129374,0),(66108335,262783595761499,1),(66958835,59758849462124,1),(67359600,216157609720768,0),(67639235,281272374569999,1),(70591500,114893937335893,1),(72742235,226133595249374,0),(73993500,28212621990268,1),(74163600,42794979029518,0),(75014100,311877074812018,0),(78246000,84503917050268,0),(82668600,183401899233268,1),(83798735,207086756188124,0),(85220100,9796633649518,0),(87370835,49386207807749,1),(88622100,161322124015768,1),(89302500,191627222089018,0),(92473835,120356913863999,0),(94004735,82797032504999,1),(96726335,310279375968374,1),(97406735,83403619736249,0),(98427335,254534009416499,0),(102679835,94152345473999,1),(104781600,47344383263893,0),(110334335,256657064725874,1),(111184835,319863454222124,0),(113116500,19235130967768,1),(113566235,135327486731249,0),(114137100,246850923622018,0),(115267235,79582120179374,0),(115668000,237970486556518,0),(119920500,238213121449018,0),(121621500,19720400752768,1),(123492600,124077668017018,1),(125023500,115197230951518,0),(126493835,70374126008999,0),(128595600,127171262896393,1),(130977000,219226941110893,1),(131596835,155356997107124,1),(134148335,64732864758374,0),(140101835,170885630227124,1),(140952335,93970369304624,0),(141353100,239996487908893,1),(142483235,112459148113124,1),(142884000,287164711010893,1),(144184235,98750276686874,0),(144354335,164637781745249,0),(144755100,69242182312018,1),(145605600,296287782968893,1),(147756335,11110553515874,0),(149457335,109499002424624,0),(150708600,117223232303893,1),(152239500,164391455405893,0),(154390235,310752514008749,1),(155240735,219825088044374,0),(157342500,69399894992143,0),(158812835,48112374622124,0),(159894000,49928444869018,1),(160343735,150674143681874,1),(161595000,41618199800893,0),(162044735,94928777129999,0),(162214835,202852777313999,0),(163915835,147107410762124,1),(168848735,236263602011249,1),(173271335,85720782959624,1),(173502000,53507309533393,1),(174802235,160258221935624,0),(179905235,189192432866249,0),(180476100,231018996886393,1),(181156500,23117289247768,0),(185409000,23359924140268,0),(187110000,127146999407143,1),(187729835,109317026255249,0),(189831600,108245741281393,1),(190111235,233048689685624,1),(191362500,197450459509018,0),(194084100,234597861550768,0),(194533835,26457210466499,1),(195615000,43559278940893,0),(196465500,4373743802143,0)])
set_option maxRecDepth 4096 in private def orb70 : Orbit := (580103632733625,2551369590631,[(5205060,410316290879356,1),(6735960,229068026181856,0),(7764035,370592966077583,1),(8376395,517316711921258,0),(9797760,17902879239106,1),(10825835,221445297657833,1),(11328660,114095482370731,1),(12859560,563394644557606,1),(20514060,413810233331356,0),(25216295,75332991743258,1),(26637660,294142704350356,1),(29196635,32772405249833,0),(30618000,463533401851381,0),(32148900,156175651777006,1),(38884860,382692308368231,0),(38994395,186047293191008,0),(41443835,66729158455208,1),(43477560,570382529461606,0),(45008460,86471499859606,0),(55834295,324167205746633,1),(60317460,266518721839231,1),(61345535,55701402591083,1),(61957895,555531707490008,0),(64297800,435909419340256,0),(66550595,155256925332758,0),(69502860,238348810819981,0),(72061835,290341475383208,1),(76545000,95686773076756,1),(86452295,270338654845508,0),(97059060,204282871912981,1),(97977600,408285436829131,1),(103292195,408458567401133,0),(104101200,288617907848131,1),(105632100,384810510979756,0),(107272535,164122804304708,1),(110946695,111255087577883,0),(114008495,567432948967133,0),(114817500,104421629206756,0),(116960760,294579447156856,0),(119410200,392999438601631,1),(119519735,500742322414583,0),(120941100,564857732959381,0),(124615260,422435903759731,1),(124724795,322856977327133,1),(127064700,344302615676881,0),(128595600,62166762677881,0),(130126500,536687821940131,0),(130236035,281388247849958,1),(130848395,125449228789133,1),(132379295,431600428508,1),(136359635,58758602236583,1),(137781000,260993925337006,0),(138393360,27074478175606,1),(139924260,299820360834856,1),(141455160,118572096137356,0),(143095595,462068746899008,0),(147075935,419508160405583,0),(151559100,168295264657381,0),(155233260,303314303286856,1),(156764160,576060185946106,1),(156873695,572783048346758,1),(157792235,578482541971583,1),(161356860,183646774305856,0),(162275400,34542780166756,1),(167480460,543195289756981,1),(168399000,444535089768631,0),(168508535,333906570331583,1),(170039435,334998427347833,0),(170542260,155476863286606,0),(171570335,260424593137958,0),(178196760,459886599417106,1),(185348435,472026482887208,1),(187382160,431716688397856,1),(188913060,275690320775731,1),(190553495,268919240724383,0),(193505760,564268130170606,0),(203719235,31134619725458,1),(204222060,127852880775481,1),(205140600,205745960314756,1),(209733300,519545666785006,0),(210455195,434444764387883,0),(211373735,414922360937333,0),(213407460,528455220037606,1),(215966435,493863623212208,0),(221171495,215090689823258,1),(223511400,578178388557631,0),(224123760,520812220923856,0),(225151835,550858559460458,1),(231165900,453815874406756,0),(231778260,93786941868481,0),(231887795,374065071389258,1),(234337235,279968833728833,1),(241882200,143510110388506,0),(241991735,108874839282458,0),(243413100,491921684273881,0),(248727695,512184983944883,0),(249646235,189999815589833,1),(253320395,238019687164508,1),(255660300,454361802914881,0),(256272660,220442355753481,0),(258722100,419749935499756,1),(258831635,246994751838083,1),(259443995,267609012304883,1),(260974895,268700869321133,1),(265567595,70201263766883,1),(269438400,361663142235256,0),(277705260,205156357525981,1),(279345695,332246947666883,1),(280876595,30676039778633,1),(282407495,208321176322508,0),(289449635,67056715560083,0),(297716495,168795952334258,1),(298635035,502380107938958,0),(303840095,72275792097758,0),(306792360,469058198353606,1),(313025495,28383140044508,0),(314556395,306915864889883,1),(320570460,426803331824731,0),(324660335,41725632783083,0),(325272695,213671275702133,0),(328334495,241076886810008,0),(335988995,44760995288258,1),(343643495,378104942349383,0),(353637900,2551369590631,1)])
set_option maxRecDepth 4096 in private def orb71 : Orbit := (580103632733625,4956532334827,[(1530900,260669445540577,0),(4592700,343323021670702,0),(9294935,403302556274336,1),(10716300,130301717800327,0),(10825835,10670773230836,0),(11328660,520116509741902,1),(14499995,556446421373561,1),(18983160,461920530775777,0),(21432600,205203109115077,0),(22154495,358820301432311,1),(22963500,158253257416327,0),(25106760,299343021056152,1),(26025300,89575451094202,0),(29699460,335046745487527,1),(35932595,103980873839561,1),(42974735,265182643718711,0),(43587095,436014592481186,1),(46648895,180410864977061,0),(49098335,132303644841086,1),(52772495,324972733928561,0),(65828700,483080719750702,0),(71033760,378939397540777,1),(72564660,79770575088277,1),(75014100,50050227105952,1),(78075900,157925700311452,1),(78185435,314534580853211,1),(78688260,547740492253027,1),(84921395,402931324888811,1),(86452295,186852821372936,1),(91044995,370939914312686,0),(95025335,535526440942211,0),(96446700,174631112660077,0),(96556235,319447937426336,0),(99508500,206840894639452,1),(105741635,57074696421461,1),(107775360,513237810539527,1),(110837160,242784827614402,1),(116457935,436167452463461,0),(117070295,77339562643061,0),(121662995,362314243884311,0),(122472000,536690899248577,0),(123193895,524564196499061,1),(124615260,375117897983902,0),(127174235,209934678696461,0),(128595600,323669595378202,1),(128705135,397406528386586,1),(130126500,478494920282452,0),(133188300,510704702261827,0),(136359635,451999379199086,0),(138393360,406563380051902,0),(142483235,495673659849086,0),(142986060,492710898634027,1),(143095595,540396123234686,1),(150137735,298047539907836,0),(153199535,92887606554461,0),(153702360,517168495798027,1),(153811895,490716628995311,1),(158295060,98878072872652,0),(159213600,519657929795077,0),(162275400,47429770266952,1),(163806300,202255095171202,0),(168508535,227295205254836,1),(171460800,93615322054327,1),(177693935,292806626229836,0),(178306295,463638574992311,0),(181368095,208034847488186,1),(187382160,240928670686777,1),(191472035,340629963541586,1),(196677095,90223475434811,1),(197486100,506118902793577,1),(201160260,45377079076402,0),(202188335,89175292699211,0),(208202400,379245117505327,1),(208924295,177572036734811,0),(209842835,219433834737836,1),(210455195,264156298123436,1),(211876560,574272617747902,1),(214326000,367998990237952,1),(217497335,21807714796586,0),(221061960,544792478309152,1),(224123760,577002260288527,0),(233309160,143971767643777,1),(235758600,391692287490577,1),(236370960,251847240849277,0),(240351300,149955144092827,1),(241073195,331196318921186,1),(245053535,16566801118586,1),(248005800,91759165126702,1),(249646235,301541482359836,1),(251789495,104963545154186,1),(257191200,11835231537202,0),(257300735,305690539021586,1),(263424335,425030510897711,1),(263927160,188628719608402,1),(264955235,208952007381836,0),(266486135,522533342448836,0),(266988960,447835575266152,0),(268017035,104679662329961,0),(268519860,73001061587527,1),(268629395,325955405243186,0),(271581660,130432740642277,1),(272500200,425103112187827,0),(276174360,292245950450527,1),(277202435,523297642360211,0),(278733335,458550521296586,0),(287809200,233045463029452,1),(297606960,492492527230777,0),(303227735,254919187765961,1),(304649100,94925550473827,0),(308432795,54956493809936,1),(317618195,473574473840186,0),(319958100,281196357446077,0),(321598535,562495309243586,1),(324550800,39459214048327,0),(325272695,275948353898936,0),(327722135,26065957159961,0),(332314835,512815815004211,1),(335267100,13473017061577,0),(335376635,408543469952336,0),(335988995,49715580131936,0),(344452500,160546157150452,0),(347514300,268421630355952,0),(348236195,338839318034936,1),(353637900,4956532334827,1)])
private def orb72 : Orbit := (580103632733625,17019313878439,[(25216295,365245847964752,1),(40415760,315358324998589,1),(85839935,298948289938052,0),(101039400,182763208945189,0),(176775395,199501952898002,1),(287918735,464692185004802,1),(293014260,149614429931839,1),(353637900,17019313878439,1)])
private def orb73 : Orbit := (580103632733625,30274458055714,[(98087135,140214116915627,0),(108191075,322532401489052,1),(185238900,334138265678089,0),(199126535,223086064449002,0),(296382240,284415097158064,0),(353637900,30274458055714,1)])
private def orb74 : Orbit := (580103632733625,35144140348189,[(32258435,260624108667677,1),(90935460,416355099001714,1),(133297835,343496056201052,1),(134719200,256136000437189,0),(185238900,339007947970564,1),(234337235,426368003734427,1),(274752995,575537509294502,0),(326694060,222987221423839,0),(353637900,35144140348189,0)])
private def orb75 : Orbit := (580103632733625,35406186032089,[(4702235,497251361229377,1),(14806175,99466013069177,0),(60623640,482914702712314,1),(94303440,538162667734564,1),(101039400,201150081098839,1),(105741635,19676029127,0),(111143340,565786650245689,1),(206781035,82891623562502,1),(212182740,151426912578814,1),(216884975,265209908135927,0),(229022640,179050895089939,0),(267404675,16594065535802,0),(269438400,477389906210089,1),(286278300,505013888721214,0),(307820435,165763571095877,1),(330062040,344794790156689,1),(353637900,35406186032089,1)])
private def orb76 : Orbit := (580103632733625,36563554469314,[(32870795,509698531214627,1),(42974735,111913183054427,0),(90935460,417774513122839,1),(151559100,285179397069439,1),(235758600,423299309625064,1),(242494560,86286722989339,0),(295573235,29041235521052,1),(319958100,561419222180689,1),(335988995,178210741081127,1),(346092935,360529025654552,0),(353637900,36563554469314,0)])
private def orb77 : Orbit := (580103632733625,40385054026189,[(26747195,209656223149127,1),(50519700,123257001559564,0),(77266895,541144013282627,0),(84199500,178504966581814,0),(168399000,316624879137439,0),(175134960,559715925235339,1),(188410235,226230612655802,1),(225654660,62484240035089,0),(238929935,557718402789302,1),(259334460,117732205057339,0),(269438400,482368774204189,1),(279345695,126784275615752,0),(289449635,309102560189177,0),(319958100,565240721737564,0),(326694060,228228135101839,1),(329865395,458272065749252,0),(339969335,60486717589052,1),(343533960,255852117612964,0),(353637900,40385054026189,1)])
private def orb78 : Orbit := (580103632733625,50102581470814,[(33679800,105350546493064,1),(67359600,160598511515314,1),(84199500,188222494026439,1),(158404595,495613575705002,1),(168508535,97828227544802,0),(202078800,381590371604314,1),(219028235,429316017678302,0),(269547935,180700175078177,1),(309854160,210321680035339,0),(320067635,512187965211677,0),(353637900,50102581470814,1)])
private def orb79 : Orbit := (580103632733625,102074975444314,[(67359600,212570905488814,1),(124615260,538533899120089,0),(125643335,544943675699177,0),(216578795,445497338659127,1),(226682735,47711990498927,1),(353637900,102074975444314,0)])
private def orb80 : Orbit := (580103632733625,235106834304214,[(12356735,347233134002,0),(67359600,345602764348714,0),(113396135,83219180667377,1),(117879300,428474711882089,0),(163915835,414706970800877,1),(174019775,16921622640677,0),(195342840,323503578339814,0),(202078800,566594624437714,0),(224539475,348409412774177,1),(279542340,461623490895439,1),(313222140,516871455917689,0),(353637900,235106834304214,0)])
private def orb81 : Orbit := (580103632733625,276160658115214,[(185238900,580024465737589,0),(225151835,302027326723877,1),(326191235,384899274257252,0),(353637900,276160658115214,0)])
private def orb82 : Orbit := (580103632733625,372200401264564,[(33679800,427448366286814,1),(67359600,482696331309064,0),(169120895,368521419013502,0),(219640595,119905576413377,1),(225654660,394299587273464,0),(229744535,302223860986802,1),(280264235,53608018386677,0),(309854160,532419499829089,0),(330783935,385095808520177,1),(353637900,372200401264564,1)])
private def orb83 : Orbit := (1826252177124375,8575408287917,[(13377335,1084633510715581,1),(50799335,301954006233706,0),(69510335,823740342554956,0),(112266000,791254912769792,0),(116008200,1365219882723167,1),(130977000,8575408287917,0)])
private def orb84 : Orbit := (1826252177124375,43223670936917,[(26645135,1451740103068081,0),(33679800,1556404046268542,1),(52390800,773724541786667,0),(71101800,1817297214429167,1),(82778135,1190846934907456,0),(101489135,1712633271228706,0),(130977000,43223670936917,1)])
private def orb85 : Orbit := (1826252177124375,107570444427917,[(3171335,156555046903081,1),(3742200,681535414381292,1),(18711000,1151143117070417,1),(22453200,1725108087023792,0),(40593335,1200127719545581,0),(56133000,1412036285231042,1),(59304335,1721914055866831,0),(59875200,159749078060042,1),(74844000,629356780749167,0),(78015335,417448215063706,0),(78586200,1203321750702542,0),(96726335,939234551384956,1),(130977000,107570444427917,1)])
private def orb86 : Orbit := (1826252177124375,145724781273542,[(16779335,407136232132456,1),(35490335,928922568453706,1),(41164200,980582919387542,1),(56133000,1450190622076667,0),(72912335,146243063971831,0),(110334335,1189815736614331,0),(112266000,928404285755417,1),(116008200,1502369255708792,0),(129045335,1711602072935581,1),(130977000,145724781273542,0)])
private def orb87 : Orbit := (1826252177124375,181404242215667,[(52160135,947484137729956,1),(70871135,1469270474051206,0),(89582135,164804633248081,1),(89812800,1172798281226042,0),(93555000,1746763251179417,1),(108293135,686590969569331,1),(127234800,1433691449386667,1),(130977000,181404242215667,1)])
private def orb88 : Orbit := (1826252177124375,210277794423167,[(14968800,679885497112292,0),(33679800,1723458169754792,0),(35150135,285454833543706,1),(53861135,807241169864956,0),(56133000,1514743635226292,0),(72572135,1329027506186206,1),(89812800,1201671833433542,0),(91283135,24561665383081,0),(128705135,1068134338025581,1),(130977000,210277794423167,0)])
private def orb89 : Orbit := (1826252177124375,313397623735667,[(1130135,492725690461831,1),(14968800,783005326424792,1),(19841135,1014512026783081,1),(37422000,574290791896292,0),(38552135,1536298363104331,1),(56133000,1617863464538792,1),(89812800,1304791662746042,0),(113396135,1797191531264956,0),(130977000,313397623735667,1)])
private def orb90 : Orbit := (1826252177124375,388675099133792,[(18711000,1432247771776292,0),(43655135,1387805808894331,1),(118499135,1648698977054956,1),(130977000,388675099133792,0)])
private def orb91 : Orbit := (1826252177124375,434460303348542,[(33789335,1307372342030581,1),(56133000,1738926144151667,1),(71211335,524692837548706,1),(74844000,956246639669792,1),(89922335,1046479173869956,1),(97297200,747532105141292,0),(108633335,1568265510191206,0),(112266000,1217139807830417,1),(127344335,263799669388081,1),(130977000,434460303348542,0)])
private def orb92 : Orbit := (1826252177124375,501075713084417,[(2831135,590689528308706,0),(14968800,970683415773542,1),(18711000,1544648385726917,0),(21542135,1112475864629956,1),(37422000,761968881245042,1),(52390800,1231576583934167,0),(56133000,1805541553887542,0),(58964135,329796360148081,0),(77675135,851582696469331,0),(96386135,1373369032790581,1),(115097135,68903191987456,0),(127234800,1753362920255417,0),(130977000,501075713084417,0)])
private def orb93 : Orbit := (1826252177124375,563978808965042,[(4532135,1618794226554331,1),(41954135,836114722072456,0),(112266000,1346658313446917,1),(116798135,1097007890233081,0),(127234800,1816266016136042,1),(130977000,563978808965042,0)])
set_option maxRecDepth 4096 in private def q94_0 : { xs : List Point // Path 2900518163668125 (0,36017584549883,0) xs } := ⟨[(15309000,2318544677020508,1),(22963500,1757330170668008,1),(26134835,2363576021498569,0),(49098335,570200872307944,0),(53581500,395238542896133,1),(70530935,1939826313491944,1),(71952300,1192184979057008,0),(78185435,1131852121466944,0),(84199500,1555336622661758,1),(87261300,1583069790874508,1),(102679835,841527340846069,1),(125643335,813684986931694,1),(130126500,1971334145853008,1),(140952335,2728802193434194,1),(171460800,201870665318258,1),(183708000,2456664589576133,0),(232696800,1513190941834508,0),(237289500,672024296515508,1),(238929935,558627187935694,0),(244944000,1371904643931758,1),(254238935,1338759026046319,0),(290871000,1661792681746133,1),(292511435,325515714966319,0),(301696835,1398920347641694,0),(309351335,1347603067877944,0),(321489000,2191343334627383,1),(339859800,339990577873883,1),(344452500,1516575698584883,0),(385786800,882097586442008,0),(424168835,199515415291069,1),(430292435,789009018364444,0),(431713800,1045876138879508,1),(447022800,2697855804465758,0),(466924500,2247573970964258,1),(469986300,2401416624553883,1),(477750335,2866922105989819,1),(505197000,450377322216758,0),(515913300,2565195176991383,0),(520506000,2732904414687383,0),(531331835,1120496808497944,0),(535815000,601599518967383,1),(546531300,2842526859118883,0),(551124000,866374845408008,0),(554185800,1020217498997633,0),(558778500,809598280563008,1),(561949835,2176322543211694,0),(569604335,1998895778071069,0),(575727935,696747100491319,1),(584913335,256837908644194,0),(604705500,1351705289131133,1),(642978000,2328917318674883,1),(669112835,2466756509534194,1),(684421835,220260698599819,1),(696559500,2309809820890508,1),(707275800,1776328482750758,1),(730348835,795123417655444,0),(736472435,754069593844444,1),(773104500,1489825201686758,1),(803722500,2523813796075508,1),(829857335,1010765178364819,1),(835980935,717492383800069,1),(872613000,877839344078633,1),(897216935,2198596426343194,1),(912525935,834867013046944,0)], checkPathQM_sound (by decide +kernel)⟩
set_option maxRecDepth 4096 in private def q94_1 : { xs : List Point // Path 2900518163668125 (912525935,834867013046944,0) xs } := ⟨[(935489435,2446447969031944,1),(952219800,211697378464508,1),(966107435,601755540077569,1),(979776000,2605157143786133,1),(981416435,1507996863565069,0),(1005910835,2604876422089819,1),(1013455800,892470228096383,1),(1013565335,1166354803180444,1),(1051837835,1918644287376694,0),(1074691800,2203790504612633,1),(1086939000,2062504206709883,0),(1097764835,475755240402319,0),(1105419335,2568299212045444,0),(1126851935,2172391857953194,1),(1134506435,2121074578189444,1),(1149815435,126797738008819,1),(1163484000,2881942897405508,1),(1195742435,71113030180069,0),(1197163800,1169255981715758,1),(1203396935,2415875972576944,0),(1209411000,1154079169189883,0),(1250854835,458285528142319,0),(1258509335,533077733755444,1),(1273818335,1187100086489194,1),(1296672300,809489094861383,0),(1302905435,739875452633194,1),(1304326800,2013807383785133,0),(1310559935,562448687492569,1),(1350253800,1168710053207633,0),(1354846500,2345295173918633,1),(1362501000,522985813797383,0),(1371795935,1034676847020694,1),(1373217300,2007256241687633,0),(1419253835,1977604566254194,0),(1426908335,2052396771867319,1),(1434562835,613875152957944,0),(1442217335,2706419124601069,1),(1449762300,2826694932383258,1),(1472835335,1366164637154194,1),(1480380300,329617936219508,0),(1484973000,118998717784883,0),(1495798835,203336914847944,1),(1532540435,209232942735694,0),(1555503935,1568594927966944,1),(1569172500,1638317755896758,1),(1572234300,1287722467978883,1),(1595197800,2882925568720133,1),(1602961835,2133194191069819,0),(1625815800,764177028687008,1),(1676335500,1095664818820508,0),(1685630435,1200639113490694,1),(1687161335,1442594628291694,0),(1716248435,238713082174444,1),(1729917000,1833214233297383,0),(1733088335,1260800435086069,1),(1739211935,1093637125898194,1),(1740742835,1209483155322319,0),(1752880500,1915103509516133,1),(1755942300,2573384104613258,1),(1768189500,36017584549883,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb94 : Orbit := (2900518163668125,36017584549883,q94_0.1 ++ (q94_1.1))
private lemma orb94_ok : OrbitValid orb94 := ⟨by decide, by decide, Path.trans (q94_0.2) (q94_1.2), by decide +kernel⟩
private def q95_0 : { xs : List Point // Path 2900518163668125 (0,91555703112773,0) xs } := ⟨[(84199500,782155265890898,0),(134719200,2356722269025023,1),(673596000,2715834041669648,0),(783930335,2286819853241464,1)], checkPathQM_sound (by decide +kernel)⟩
private def q95_1 : { xs : List Point // Path 2900518163668125 (783930335,2286819853241464,1) xs } := ⟨[(1347192000,2439594216558398,1),(1397711700,1113643056024398,1),(1768189500,91555703112773,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb95 : Orbit := (2900518163668125,91555703112773,q95_0.1 ++ (q95_1.1))
private lemma orb95_ok : OrbitValid orb95 := ⟨by decide, by decide, Path.trans (q95_0.2) (q95_1.2), by decide +kernel⟩
private def q96_0 : { xs : List Point // Path 2900518163668125 (0,93848602846898,0) xs } := ⟨[(33679800,2110399326159023,1),(168399000,1475047728403148,0),(286278300,1281679850825273,0),(420997500,646328253069398,1),(526739135,1897026898440214,1),(623076300,1143559938269648,0),(841995000,1198807903291898,1),(875674800,314840462935898,0)], checkPathQM_sound (by decide +kernel)⟩
private def q96_1 : { xs : List Point // Path 2900518163668125 (875674800,314840462935898,0) xs } := ⟨[(1380871800,1557919675936523,1),(1465071300,2248519238714648,0),(1768189500,93848602846898,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb96 : Orbit := (2900518163668125,93848602846898,q96_0.1 ++ (q96_1.1))
private lemma orb96_ok : OrbitValid orb96 := ⟨by decide, by decide, Path.trans (q96_0.2) (q96_1.2), by decide +kernel⟩
private def q97_0 : { xs : List Point // Path 2900518163668125 (0,229129687160273,0) xs } := ⟨[(50519700,1803696690294398,0),(471517200,2356176340516898,1),(589396500,2162808462939023,0),(673596000,2853408025717148,0)], checkPathQM_sound (by decide +kernel)⟩
private def q97_1 : { xs : List Point // Path 2900518163668125 (673596000,2853408025717148,0) xs } := ⟨[(1060913700,1389336952627523,1),(1094593500,505369512271523,0),(1145113200,2079936515405648,0),(1266163835,211745593858339,0),(1313512200,560617477293773,1),(1347192000,2577168200605898,1),(1683990000,2439048288050273,0)], checkPathQM_sound (by decide +kernel)⟩
private def q97_2 : { xs : List Point // Path 2900518163668125 (1683990000,2439048288050273,0) xs } := ⟨[(1768189500,229129687160273,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb97 : Orbit := (2900518163668125,229129687160273,q97_0.1 ++ (q97_1.1 ++ (q97_2.1)))
private lemma orb97_ok : OrbitValid orb97 := ⟨by decide, by decide, Path.trans (q97_0.2) (Path.trans (q97_1.2) (q97_2.2)), by decide +kernel⟩
private def q98_0 : { xs : List Point // Path 2900518163668125 (0,291365537086523,0) xs } := ⟨[(84199500,981965099864648,0),(303118200,1037213064886898,1),(600222335,1323801964908964,1)], checkPathQM_sound (by decide +kernel)⟩
private def q98_1 : { xs : List Point // Path 2900518163668125 (600222335,1323801964908964,1) xs } := ⟨[(1397711700,1313452889998148,1)], checkPathQM_sound (by decide +kernel)⟩
private def q98_2 : { xs : List Point // Path 2900518163668125 (1397711700,1313452889998148,1) xs } := ⟨[(1683990000,2501284137976523,0),(1768189500,291365537086523,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb98 : Orbit := (2900518163668125,291365537086523,q98_0.1 ++ (q98_1.1 ++ (q98_2.1)))
private lemma orb98_ok : OrbitValid orb98 := ⟨by decide, by decide, Path.trans (q98_0.2) (Path.trans (q98_1.2) (q98_2.2)), by decide +kernel⟩
private def q99_0 : { xs : List Point // Path 2900518163668125 (0,414199451414648,0) xs } := ⟨[(1472835335,2745399800066464,0)], checkPathQM_sound (by decide +kernel)⟩
private def q99_1 : { xs : List Point // Path 2900518163668125 (1472835335,2745399800066464,0) xs } := ⟨[(1599790500,1933518489526523,1),(1734509700,1298166891770648,0),(1768189500,414199451414648,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb99 : Orbit := (2900518163668125,414199451414648,q99_0.1 ++ (q99_1.1))
private lemma orb99_ok : OrbitValid orb99 := ⟨by decide, by decide, Path.trans (q99_0.2) (q99_1.2), by decide +kernel⟩
private def q100_0 : { xs : List Point // Path 2900518163668125 (0,414854565624398,0) xs } := ⟨[(252598500,2486653253958773,1)], checkPathQM_sound (by decide +kernel)⟩
private def q100_1 : { xs : List Point // Path 2900518163668125 (252598500,2486653253958773,1) xs } := ⟨[(1212472800,497726513157773,1)], checkPathQM_sound (by decide +kernel)⟩
private def q100_2 : { xs : List Point // Path 2900518163668125 (1212472800,497726513157773,1) xs } := ⟨[(1465071300,2569525201492148,0),(1651950635,2309748850582714,0),(1768189500,414854565624398,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb100 : Orbit := (2900518163668125,414854565624398,q100_0.1 ++ (q100_1.1 ++ (q100_2.1)))
private lemma orb100_ok : OrbitValid orb100 := ⟨by decide, by decide, Path.trans (q100_0.2) (Path.trans (q100_1.2) (q100_2.2)), by decide +kernel⟩
private def q101_0 : { xs : List Point // Path 2900518163668125 (0,424026164560898,0) xs } := ⟨[(84199500,1114625727339023,1),(168399000,1805225290117148,0),(505197000,1667105377561523,1),(623185835,2894438282784589,0)], checkPathQM_sound (by decide +kernel)⟩
private def q101_1 : { xs : List Point // Path 2900518163668125 (623185835,2894438282784589,0) xs } := ⟨[(1094593500,700265989672148,1),(1481911200,2136713080250648,1)], checkPathQM_sound (by decide +kernel)⟩
private def q101_2 : { xs : List Point // Path 2900518163668125 (1481911200,2136713080250648,1) xs } := ⟨[(1768189500,424026164560898,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb101 : Orbit := (2900518163668125,424026164560898,q101_0.1 ++ (q101_1.1 ++ (q101_2.1)))
private lemma orb101_ok : OrbitValid orb101 := ⟨by decide, by decide, Path.trans (q101_0.2) (Path.trans (q101_1.2) (q101_2.2)), by decide +kernel⟩
private def q102_0 : { xs : List Point // Path 2900518163668125 (0,567714547899398,0) xs } := ⟨[(286278300,1755545795877773,0),(589396500,2501393323678148,1)], checkPathQM_sound (by decide +kernel)⟩
private def q102_1 : { xs : List Point // Path 2900518163668125 (589396500,2501393323678148,1) xs } := ⟨[(1296672300,1341186058210898,0),(1598369135,2344142346594589,0)], checkPathQM_sound (by decide +kernel)⟩
private def q102_2 : { xs : List Point // Path 2900518163668125 (1598369135,2344142346594589,0) xs } := ⟨[(1717669800,1893665708433398,0),(1768189500,567714547899398,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb102 : Orbit := (2900518163668125,567714547899398,q102_0.1 ++ (q102_1.1 ++ (q102_2.1)))
private lemma orb102_ok : OrbitValid orb102 := ⟨by decide, by decide, Path.trans (q102_0.2) (Path.trans (q102_1.2) (q102_2.2)), by decide +kernel⟩
private def q103_0 : { xs : List Point // Path 2900518163668125 (0,677336992330898,0) xs } := ⟨[(218918700,732584957353148,0),(332314835,1621878930345214,1),(387317700,2113784082909398,1),(724115700,1975664170353773,0)], checkPathQM_sound (by decide +kernel)⟩
private def q103_1 : { xs : List Point // Path 2900518163668125 (724115700,1975664170353773,0) xs } := ⟨[(1094593500,953576817442148,1),(1178793000,1644176380220273,1),(1397711700,1699424345242523,0)], checkPathQM_sound (by decide +kernel)⟩
private def q103_2 : { xs : List Point // Path 2900518163668125 (1397711700,1699424345242523,0) xs } := ⟨[(1768189500,677336992330898,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb103 : Orbit := (2900518163668125,677336992330898,q103_0.1 ++ (q103_1.1 ++ (q103_2.1)))
private lemma orb103_ok : OrbitValid orb103 := ⟨by decide, by decide, Path.trans (q103_0.2) (Path.trans (q103_1.2) (q103_2.2)), by decide +kernel⟩
private def q104_0 : { xs : List Point // Path 2900518163668125 (0,1518722009053148,0) xs } := ⟨[(420997500,2071201659275648,0)], checkPathQM_sound (by decide +kernel)⟩
private def q104_1 : { xs : List Point // Path 2900518163668125 (420997500,2071201659275648,0) xs } := ⟨[(1100826635,2825651290760839,1)], checkPathQM_sound (by decide +kernel)⟩
private def q104_2 : { xs : List Point // Path 2900518163668125 (1100826635,2825651290760839,1) xs } := ⟨[(1768189500,1518722009053148,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb104 : Orbit := (2900518163668125,1518722009053148,q104_0.1 ++ (q104_1.1 ++ (q104_2.1)))
private lemma orb104_ok : OrbitValid orb104 := ⟨by decide, by decide, Path.trans (q104_0.2) (Path.trans (q104_1.2) (q104_2.2)), by decide +kernel⟩
private def q105_0 : { xs : List Point // Path 2900518163668125 (0,1621793311387148,0) xs } := ⟨[(1313512200,1953281101520648,0)], checkPathQM_sound (by decide +kernel)⟩
private def q105_1 : { xs : List Point // Path 2900518163668125 (1313512200,1953281101520648,0) xs } := ⟨[(1579998335,1667736925027714,1),(1734509700,2505760751743148,0),(1768189500,1621793311387148,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb105 : Orbit := (2900518163668125,1621793311387148,q105_0.1 ++ (q105_1.1))
private lemma orb105_ok : OrbitValid orb105 := ⟨by decide, by decide, Path.trans (q105_0.2) (q105_1.2), by decide +kernel⟩
set_option maxRecDepth 4096 in private def orb106 : Orbit := (3287253918823875,9265938877082,[(517775,1255554144715951,0),(3579575,3057882521439826,0),(4191935,388357628129551,1),(7253735,2476534171707676,0),(7552440,1590835385008757,0),(8573040,50843854055882,0),(11744375,3266937544951,1),(13377335,221303504643301,0),(14288400,745541520168332,1),(15826775,1834675106134951,1),(17867975,1035290189304451,1),(18480335,1224246964536676,1),(20412000,795657757214207,1),(22970975,2038233649197826,0),(28686335,2944285717469176,0),(29094575,3070256900957326,1),(33679800,2357304452322707,1),(34809935,2547068134957426,0),(37762200,770908998179207,0),(39803400,1978648439087207,0),(39912935,1691998510298176,1),(40824000,1296201408697082,1),(47355840,701736216676382,1),(47968200,3093580033613957,0),(53479440,3181561871983382,1),(56242535,2586047430437551,0),(59712575,83700404408701,1),(63277200,2861560417660832,1),(67767840,1202279868159257,1),(67877375,316338739337701,0),(68489735,2077460432268301,1),(73891440,109003437788132,1),(75021575,2520834450380326,1),(78586200,2200768551426332,0),(82668600,614373097282832,0),(83689200,2075787318299582,1),(84819335,3257357519261926,1),(85839935,285031559158426,1),(91963535,1317054810917926,0),(92262240,545200315780007,1),(94004735,231821727233176,0),(97066535,2319998270811301,0),(97365240,1277763583216007,1),(101557175,3133984955472451,0),(103190135,64767603746926,0),(103598375,1191207371224951,1),(104101200,432469718375582,0),(106251935,2438792314179301,0),(107163000,100217628330707,0),(110334335,2412187398216676,0),(110633040,1981865777761757,0),(111245400,943531592448332,1),(111354935,2870039440364176,0),(113804375,1053233039604826,1),(114715440,2110559324743757,1),(116348400,2962411610728457,0),(123492600,2044232650529957,1),(125643335,847447108228801,1),(125942040,2893238829225632,0),(126554400,1997828727339332,1),(132065640,2085810565708757,0),(132678000,2047944964385207,0),(136148040,2643276362972132,0),(136257575,1835912544086701,0),(138189240,849610051910507,0),(142271640,1121227682319632,0),(145442975,1097162086891951,1),(150137735,544893529025926,0),(153498240,1903907186801507,1),(157281935,1177224322370176,1),(160751975,1962131215165201,1),(161254800,2805875709832082,1),(161663040,2732990614474007,1),(163704240,3083185554819257,1),(166875575,278596881809326,1),(169419600,1348173802670582,1),(170549735,2412806117192551,1),(170957975,251991965846701,1),(171570335,298024657651801,0),(171978575,709844007994201,1),(172999175,738923799860326,1),(174632135,3100821618365551,0),(176563800,858767092753457,1),(177693935,1472971992838426,0),(179013240,3137014105720382,0),(179735135,1959903826852051,1),(180646200,2130853307152457,0),(182687400,2623972330924832,1),(183095640,693074151014132,1),(183708000,1083980799971957,0),(188920535,220684785667426,0),(189328775,1061276386291201,0),(189941135,678536827814926,0),(195342840,1793775209095757,0),(196472975,2265303513343951,0),(196975800,3074399745361832,0),(197085335,596247204023551,1),(199425240,207379754952257,0),(199534775,2924239222650826,0),(200147135,2255651497320301,0),(201167735,2713503539467801,1),(204229535,1943198414503426,1),(205140600,902077421064707,1),(208720175,2757185099164576,1),(209223000,3174632219453582,0),(210761375,1671952015479826,1),(211264200,952193658110582,0),(211672440,2451473480450882,0),(218408400,1606179615610457,1),(218816640,2819611271096507,0),(219429000,1352504835501707,1),(220559135,1693854667225801,0),(223511400,2195818799619332,1),(224940240,2298031174433882,1),(225960840,2330204561179382,0),(227703335,611096459444551,0),(228614400,927444899075582,1),(230152775,1795695810654826,1),(230655600,2135184339983582,0),(231173375,252610684822576,0),(231785735,441567460054801,0),(233105040,2555418268397882,0),(234738000,2978498304101207,1),(235758600,9265938877082,1)])
private def q107_0 : { xs : List Point // Path 3792985290950625 (0,1675777586158,0) xs } := ⟨[(9294935,3336053970224894,0),(45927000,612065844170533,0),(52050600,1474036565099158,0),(76545000,634196945999908,1),(128595600,2271470137467283,0),(153090000,607068498596158,1),(266486135,2127695810341019,1),(296994600,826523359962283,1),(306180000,222986795879908,0),(330783935,2691396391130519,0),(358230600,1530435179438533,0),(450084600,937178869109158,0),(474579000,2571025309325533,0),(541938600,1993046598323533,0),(581742000,92341904435533,1),(587975135,2307600251018519,0),(612360000,3577633489306783,1),(863427600,988580137874158,1),(903231000,3210685542845533,1),(909464135,2157679883787269,1),(964467000,121612071371158,0),(973761935,2886292868531144,0),(979776000,2029170267761158,1)], checkPathQM_sound (by decide +kernel)⟩
private def q107_1 : { xs : List Point // Path 3792985290950625 (979776000,2029170267761158,1) xs } := ⟨[(1025703000,330786678984283,0),(1077753600,2132972274406033,0),(1093062600,3545793258932908,0),(1123680600,2743362340990408,1),(1154298600,2765493442819783,0),(1215534600,6244779254158,0),(1230953135,1018285092829769,1),(1295250935,3066197309208644,0),(1429860600,655899703922908,0),(1537023600,2794763609755408,1),(1546209000,2356139449627408,1),(1552332600,909336515194783,1),(1552442135,703452321644144,1),(1576827000,1223883723776158,0),(1616739935,2916276941977394,0),(1668681000,2774488664853658,1),(1827894600,778691623750408,0),(1873821600,3697855345696033,0),(1873931135,2862305609774144,1),(1938228935,1776882151019894,1),(1980984600,1548996748714783,1)], checkPathQM_sound (by decide +kernel)⟩
private def q107_2 : { xs : List Point // Path 3792985290950625 (1980984600,1548996748714783,1) xs } := ⟨[(1990170000,945460184632408,1),(2072838600,3099601689792283,1),(2088147600,1049262191277283,0),(2195420135,1063261202999144,1),(2204496000,1595115109301158,1),(2225928600,2715519987076033,1),(2259717935,1462049379834269,0),(2287164600,3584344210506658,1),(2302473600,214705480356658,1),(2311659000,3733979015133658,1),(2403513000,3140722704804283,0),(2440254600,3365174911744783,1),(2480058000,2289032237628658,1),(2501490600,2584875095631658,0),(2516909135,2562464875311644,1),(2571912000,1695775927299283,0),(2581206935,3620902667964269,1),(2617839000,1811428782020533,0),(2715816600,266106749121658,1),(2731125600,2173664945511658,0),(2761743600,2855445663158533,1),(2801547000,3758251836494908,1),(2838398135,2577456912034769,0),(2893401000,2175521102439283,1),(2902695935,1821858261189269,1),(2908710000,2598867663239908,1),(2930142600,1410498885653533,0)], checkPathQM_sound (by decide +kernel)⟩
private def q107_3 : { xs : List Point // Path 3792985290950625 (2930142600,1410498885653533,0) xs } := ⟨[(3006687600,2043020054067283,0),(3052614600,1169198485062283,1),(3153654000,302230418559283,1),(3159887135,1932799332940394,0),(3168963000,2209788614949283,1),(3190395600,691595029454158,0),(3224184935,3321061933501769,0),(3266940600,2313590621594158,1),(3358794600,3039633542899783,0),(3404721600,186863126442283,1),(3481376135,3102178197344144,0),(3536379000,1675777586158,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb107 : Orbit := (3792985290950625,1675777586158,q107_0.1 ++ (q107_1.1 ++ (q107_2.1 ++ (q107_3.1))))
private lemma orb107_ok : OrbitValid orb107 := ⟨by decide, by decide, Path.trans (q107_0.2) (Path.trans (q107_1.2) (Path.trans (q107_2.2) (q107_3.2))), by decide +kernel⟩
private def orb108 : Orbit := (5478756531373125,21035079202429,[(11226600,2682145394440804,1),(12356735,2615893912881122,1),(23583335,1207070804813747,1),(68489735,1050534903917372,0),(79716335,5120468327223122,1),(180755735,3398573417362997,0),(235758600,1116786385477054,0),(336798000,3151753097129929,0),(348024600,334106880995179,1),(392931000,21035079202429,1)])
private def orb109 : Orbit := (5478756531373125,24128674081804,[(105231335,328489859071247,1),(112266000,4720205700973054,0),(217497335,2676528372516872,1),(235758600,1119879980356429,1),(262403735,2519992471620497,1),(280665000,806808178563679,1),(385896335,3459207876998747,0),(392931000,24128674081804,0)])
private def orb110 : Orbit := (5478756531373125,76719787031179,[(22562735,1536229299979247,1),(33789335,127406191911872,1),(89922335,4040803714321247,0),(224532000,3990117309440554,0),(280665000,859399291513054,0),(291891600,3520509606751429,0),(314454335,3258124209839372,1),(336798000,3207437804958679,0),(370587335,1692765200875622,1),(392931000,76719787031179,1)])
private def orb111 : Orbit := (5478756531373125,113842925583679,[(3171335,3706695467348747,1),(56133000,2461881439029304,1),(59304335,2141336458384997,1),(112266000,4809919952474929,0),(115437335,575977449421247,1),(160343735,419441548524872,0),(168399000,1679201934547429,1),(179625600,4340312249785804,1),(216476735,4332839070934247,0),(235758600,1209594231858304,0),(272609735,2767480061970497,0),(291891600,3557632745303929,0),(328742735,1202121053006747,1),(339969335,5272054476312497,0),(348024600,426914727376429,0),(392931000,113842925583679,1)])
private def orb112 : Orbit := (5478756531373125,154059659015554,[(11226600,2815169974253929,0),(54201335,1405060877093747,1),(67359600,5163208487699554,1),(110334335,5318458399503122,0),(280665000,936739163497429,1),(323639735,465845471715497,1),(336798000,3284777676943054,1),(379772735,4379242994124872,1),(390999335,2970419886057497,0),(392931000,154059659015554,0)])
private def orb113 : Orbit := (5478756531373125,275328578287054,[(21542135,2294160045426122,0),(32768735,885336937358747,1),(44906400,5441013307867429,1),(88901735,4798734459768122,1),(101039400,2310295289939929,0),(112266000,4971405605178304,1),(133808135,4642198558871747,1),(213305400,1527615785458054,1),(224532000,4188726100696429,1),(246074135,1511480540944247,0),(280665000,1058008082768929,1),(302207135,5424878063353622,1),(313433735,4016054955286247,0),(392931000,275328578287054,0)])
private def orb114 : Orbit := (5478756531373125,420727537617679,[(41954135,509155800026747,0),(154220135,2857194313472372,1),(213305400,1673014744788679,1),(221579735,5361768727814372,0),(280665000,1203407042099554,1),(392931000,420727537617679,1)])
private def orb115 : Orbit := (5478756531373125,1116167666501179,[(11226600,3777277981739554,1),(18480335,4452251833278122,1),(63386735,4295715932381747,1),(179625600,5342636990703304,1),(224532000,5029565188910554,0),(231785735,5078395436863622,0),(243012335,3669572328796247,1),(392931000,1116167666501179,1)])
private def orb116 : Orbit := (5478756531373125,1125448451139304,[(95025335,1272036297280622,1),(139931735,1115500396384247,1),(151158335,5185433819689997,1),(196064735,5028897918793622,1),(207291335,3620074810726247,0),(280665000,1908127955621179,1),(291891600,4569238270859554,0),(336798000,4256166469066804,0),(348024600,1438520252932054,0),(392931000,1125448451139304,0)])
private def orb117 : Orbit := (5478756531373125,1503485745398929,[(2150735,3988212601371872,0),(114416735,857494583444372,1),(213305400,2755772952569929,0),(325571400,1973093448088054,0),(327722135,1483638187029872,1),(392931000,1503485745398929,0)])
private def orb118 : Orbit := (5478756531373125,2573869573662679,[(6233135,697865087668622,0),(280665000,3356549078144554,0),(286898135,3828583105596122,1),(392931000,2573869573662679,1)])
set_option maxRecDepth 4096 in private def orb119 : Orbit := (9861761756471625,14959896936587,[(12356735,2748166207535641,0),(30115175,3884505478627666,0),(51438240,2096454275575262,0),(63794975,4354113181316791,0),(64297800,3367179308227337,1),(73592735,9682768489142641,1),(88289375,5670128443002916,1),(94412975,6535097571276166,1),(101148935,711962057931016,0),(109721975,3981025638864166,1),(113396135,4156989315603016,0),(115736040,8021307188554262,1),(128595600,5433081968673962,1),(134828735,1181569760620141,1),(137890535,9331954829821516,1),(161772575,7474312976654416,1),(180033840,7085804097031262,0),(183817535,8958867287368891,1),(192390575,4510030363237291,0),(192893400,4068806626869587,1),(195452375,7943920679343541,0),(199126535,8548656606363766,0),(201575975,7522573056772666,0),(202188335,2120785165998391,0),(213823175,7537422312193666,0),(226070375,4979638065926416,1),(238317575,6709576322472916,1),(241991735,2169045246116641,0),(248115335,6035420126359516,0),(257191200,131897783376962,0),(259750175,5449245768615541,1),(263424335,2195031443103391,0),(265873775,7171759397451541,1),(269547935,3060000571376641,0),(281795135,6505027829048641,0),(308629440,927075411171512,0),(308738975,2936009288611291,1),(315474935,6974635531737766,0),(321489000,9058156448325587,0),(330783935,3134246848481641,0),(333233375,8110974802829791,1),(342418775,3405616991300416,1),(358340135,166251921209266,0),(372927240,420344569929887,0),(382222175,23699069167666,1),(385786800,2977386353426087,1),(406716575,9057614835918541,0),(413452535,3234479322573391,1),(425699735,1105467326587516,0),(431210975,1369412841695791,0),(437225040,2057474980095137,0),(444070535,4986691462251391,1),(446519975,8677102665755416,1),(450084600,2899427762465837,0),(456317735,5001540717672391,0),(461828975,8266891984750291,0),(462441335,7152826596789766,1),(477750335,5456299164940516,1),(489997535,5471148420361516,1),(501522840,2837060889697637,1),(513879575,9616318071133666,0),(514382400,2392696921224212,1),(523064975,4053415759041541,0),(544497575,6223263207435166,1),(563480735,8561649704857141,1),(565820640,7904369302113887,1),(565930175,3247843652452291,1),(578177375,6692870910124291,1),(578680200,4029827331389462,0),(602671775,2006074667871166,1),(611857175,7162478612813416,0),(624104375,5462238867108916,1),(630118440,1394826956933012,0),(639413375,3765711435259666,0),(642978000,4809413240991962,0),(645536975,7632086315502541,1),(651660575,3780560690680666,0),(655334735,5671613368545016,0),(666969575,4656666760519666,0),(673093175,4235319137948791,0),(694416240,3460729617379637,1),(704323535,5731010390229016,0),(707275800,14959896936587,0)])
set_option maxRecDepth 4096 in private def q120_0 : { xs : List Point // Path 16436269594119375 (0,377859205207037,0) xs } := ⟨[(9185400,14835465514478162,0),(19391400,3426287599343162,0),(20412000,11861283397447037,0),(25515000,12588278194100162,0),(50009400,15649080967753787,0),(71442000,6268063855537037,1),(71551535,7173042742011241,1),(91854000,13463765544963287,0),(100128335,4816960881879241,1),(135849335,7588821893799241,1),(156261335,5599640386361116,1),(157172400,8048118349129412,1),(163296000,9349284355394537,0),(168399000,5073936232098287,0),(171570335,1785237900091741,0),(178605000,7242546242540162,0),(194023535,15247325377179991,1),(207291335,15991025586181741,1),(209332535,7145200388096866,1),(212394335,6382319890842991,1),(228614400,13938322999459412,1),(229744535,13016843469150616,0),(234738000,8807905251503912,0),(255259535,12138262523408116,0),(260253000,1723572977735162,0),(264335400,15454184490353162,0),(275562000,12480002373322037,0),(294953400,6952985761830662,0),(296083535,10303760759938741,1),(304248335,9936860407244866,1),(306289535,376414792024366,0),(316495535,14031542589585616,0),(320468400,583273905197537,0),(321489000,12591371788979537,1),(336907535,15615463167825616,1),(339969335,4133276413537366,0),(347004000,11938623269431412,0),(351086400,8518344770794412,1),(362422535,1159094296506241,0),(366395400,694643320855037,0),(370587335,2936055195219241,0),(375690335,1902794505507991,1),(377622000,14156730797943287,0),(392931000,11335372267953287,0),(403246535,5756176287257491,1),(408349535,11869119768902491,1),(421617335,464272886598616,1),(426720335,3718734699701116,1),(427631400,7274719629285662,0),(444070535,13926360363686866,1),(454167000,7196142319349537,1),(457338335,1806893064247366,1),(458249400,10922067992068787,0),(462441335,2917493625942991,1),(463352400,11649062788721912,0),(479682000,12974977554022037,1),(510409535,493971397440616,1),(518574335,3700173130424866,1),(535815000,14540336562985787,0),(545000400,6844709941052537,0),(550103400,2569361817756287,1),(554295335,755070805259866,0),(556227000,3870527824021412,1),(574707335,4482852634906741,1),(586845000,11805598689618287,1),(600222335,5033512523435491,0),(617463000,1160538709688912,0),(620634335,8046673935946741,1),(648190535,1180749460661866,0),(661458335,12643755926697991,0),(671664335,7004132461597366,1),(672575400,7868689846125662,0),(673705535,3875270600597491,0),(676767335,8829353440428616,0),(678808535,2842009910886241,0),(681870335,4937611082174866,0),(687884400,1474229230457537,0),(694117535,4029950344566241,1),(698090400,784357572356912,1),(707385335,7632132222110491,1),(723605400,1560849887080037,0),(724626000,8566604850912662,1),(724735535,1403488291976866,0),(755353535,6637850827879366,1),(765559535,3856709031321241,0),(768621335,7381551036881116,0),(774635400,8830797853611287,0),(783930335,8569491470561116,0),(791074535,4407368919849991,1),(796068000,8025225747022037,0),(801171000,10181461377946412,0),(801280535,911606706156241,0),(811377000,1630765131353912,1),(821583000,940893473253287,1),(830768400,10396156862575037,1),(841995000,7421974745543912,1)], checkPathQM_sound (by decide +kernel)⟩
private def q120_1 : { xs : List Point // Path 16436269594119375 (841995000,7421974745543912,1) xs } := ⟨[(866489400,5480434599248162,0),(876695400,3361322106876287,0),(913437000,13312179395873912,0),(944164535,15572152839514366,1),(947226335,6233827336632991,0),(949158000,14828040886767662,1),(954261000,10552692763471412,0),(962535335,8851008604584241,1),(973652400,13601121157607537,1),(993153335,10512269054808616,1),(994064400,2931312418643162,0),(999167400,15092233889466287,0),(1003359335,7016506841114866,1),(1014476400,2980809936713162,0),(1036018535,10551248350288741,0),(1046115000,7202329509108287,1),(1049286335,11294948559290491,1),(1054389335,1686242863951741,1),(1061424000,1522489310575787,1),(1069698335,14308109971801741,1),(1097145000,13757657058503912,0),(1107460535,3231802865687491,1),(1112563535,1483921758840616,0),(1125831335,15090789476283616,0),(1127763000,9544180832795162,0),(1132866000,981110206685162,0),(1156449335,13893568257965491,0),(1178793000,377859205207037,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb120 : Orbit := (16436269594119375,377859205207037,q120_0.1 ++ (q120_1.1))
private lemma orb120_ok : OrbitValid orb120 := ⟨by decide, by decide, Path.trans (q120_0.2) (q120_1.2), by decide +kernel⟩
private def q121_0 : { xs : List Point // Path 49308808782358125 (0,1,0) xs } := ⟨[(110334335,42802559066179868,0),(113396135,17339798333020118,0),(171570335,909097209683618,0),(186879335,10802413633924868,0),(205250135,14527720587668243,1),(266486135,9079900005088868,0),(297104135,7427920339502618,1),(358340135,38425741030840118,1),(493059335,43591425760420493,1),(526739135,7901240356046993,0),(538986335,30394150005006743,1),(600222335,31377913176647993,0),(649211135,14156489202143243,0),(676767335,7953212750020493,1),(679829135,27511538296405118,1),(783930335,19322173931723618,1),(829857335,31851233193192368,1),(909464135,32272580815763243,1),(921711335,48333906710502368,1),(970700135,33256343987404493,0)], checkPathQM_sound (by decide +kernel)⟩
private def q121_1 : { xs : List Point // Path 49308808782358125 (970700135,33256343987404493,0) xs } := ⟨[(1154408135,21200604742480118,1),(1215644135,28615951668341993,1),(1350363335,33781636397922368,1),(1399352135,7984767417790118,0),(1472835335,46468468998239243,1),(1506515135,10778283593865743,1),(1579998335,47118123922907993,0),(1598369135,14397789602734493,1),(1613678135,11427938518534493,0),(1641234335,15943968323446118,1),(1671852335,27155156166301118,0),(1687161335,22041443830694243,0),(1720841135,35660067208678868,1),(1873931135,10249278869492618,0),(1886178335,32742188518452368,1),(1889240135,5135566533885743,0)], checkPathQM_sound (by decide +kernel)⟩
private def q121_2 : { xs : List Point // Path 49308808782358125 (1889240135,5135566533885743,0) xs } := ⟨[(2008650335,15414963599072993,0),(2069886335,7823281765086743,0),(2100504335,31897637116382993,1),(2207667335,38978875795272368,1),(2222976335,21001995951224243,0),(2284212335,21985759122865493,0),(2360757335,47869867478596118,0),(2391375335,39786304058789243,1),(2452611335,40770067230430493,1),(2467920335,9930019877941118,0),(2470982135,33776067927139493,0),(2562836135,30963990181787618,1),(2682246335,41243387246974868,0),(2774100335,8417251981926743,1),(2777162135,47270328790973243,1),(2869016135,25163499782959493,1)], checkPathQM_sound (by decide +kernel)⟩
private def q121_3 : { xs : List Point // Path 49308808782358125 (2869016135,25163499782959493,1) xs } := ⟨[(2973117335,16974135418277993,0),(3034353335,24389482344139868,0),(3064971335,16305918924332993,1),(3080280335,21911512845760493,1),(3144578135,10295682792683243,1),(3187443335,48287502787311743,0),(3221123135,12597317382938243,0),(3417078335,10171320278532368,1),(3420140135,36161229579137618,0),(3481376135,47864299007813243,0),(3536379000,1,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb121 : Orbit := (49308808782358125,1,q121_0.1 ++ (q121_1.1 ++ (q121_2.1 ++ (q121_3.1))))
private lemma orb121_ok : OrbitValid orb121 := ⟨by decide, by decide, Path.trans (q121_0.2) (Path.trans (q121_1.2) (Path.trans (q121_2.2) (q121_3.2))), by decide +kernel⟩
private def orbList_0 : List Orbit := [orb0,orb1,orb2,orb3,orb4,orb5,orb6,orb7,orb8,orb9,orb10,orb11,orb12,orb13,orb14,orb15,orb16,orb17,orb18,orb19,orb20,orb21,orb22,orb23]
private def orbList_0_ok_box : PLift (∀ o ∈ orbList_0, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_1 : List Orbit := [orb24,orb25,orb26,orb27,orb28,orb29,orb30]
private def orbList_1_ok_box : PLift (∀ o ∈ orbList_1, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_2 : List Orbit := [orb31,orb32,orb33,orb34,orb35,orb36,orb37,orb38,orb39,orb40,orb41,orb42,orb43,orb44,orb45]
private def orbList_2_ok_box : PLift (∀ o ∈ orbList_2, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_3 : List Orbit := [orb46,orb47,orb48,orb49]
private def orbList_3_ok_box : PLift (∀ o ∈ orbList_3, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_4 : List Orbit := [orb50,orb51,orb52,orb53,orb54,orb55,orb56]
private def orbList_4_ok_box : PLift (∀ o ∈ orbList_4, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_5 : List Orbit := [orb57]
private def orbList_5_ok_box : PLift (∀ o ∈ orbList_5, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_6 : List Orbit := [orb58,orb59,orb60,orb61,orb62,orb63,orb64,orb65,orb66,orb67,orb68]
private lemma orbList_6_ok : ∀ o ∈ orbList_6, OrbitValid o := List.forall_mem_cons.mpr ⟨orb58_ok, List.forall_mem_cons.mpr ⟨orb59_ok, List.forall_mem_cons.mpr ⟨orb60_ok, List.forall_mem_cons.mpr ⟨orb61_ok, List.forall_mem_cons.mpr ⟨orb62_ok, List.forall_mem_cons.mpr ⟨orb63_ok, List.forall_mem_cons.mpr ⟨orb64_ok, List.forall_mem_cons.mpr ⟨orb65_ok, List.forall_mem_cons.mpr ⟨orb66_ok, List.forall_mem_cons.mpr ⟨orb67_ok, List.forall_mem_cons.mpr ⟨orb68_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbList_7 : List Orbit := [orb69]
private def orbList_7_ok_box : PLift (∀ o ∈ orbList_7, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_8 : List Orbit := [orb70]
private def orbList_8_ok_box : PLift (∀ o ∈ orbList_8, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_9 : List Orbit := [orb71,orb72]
private def orbList_9_ok_box : PLift (∀ o ∈ orbList_9, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_10 : List Orbit := [orb73,orb74]
private def orbList_10_ok_box : PLift (∀ o ∈ orbList_10, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_11 : List Orbit := [orb75,orb76]
private def orbList_11_ok_box : PLift (∀ o ∈ orbList_11, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_12 : List Orbit := [orb77,orb78]
private def orbList_12_ok_box : PLift (∀ o ∈ orbList_12, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_13 : List Orbit := [orb79,orb80]
private def orbList_13_ok_box : PLift (∀ o ∈ orbList_13, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_14 : List Orbit := [orb81,orb82,orb83,orb84]
private def orbList_14_ok_box : PLift (∀ o ∈ orbList_14, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_15 : List Orbit := [orb85,orb86,orb87,orb88,orb89,orb90]
private def orbList_15_ok_box : PLift (∀ o ∈ orbList_15, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_16 : List Orbit := [orb91,orb92,orb93]
private def orbList_16_ok_box : PLift (∀ o ∈ orbList_16, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_17 : List Orbit := [orb94,orb95,orb96,orb97,orb98,orb99,orb100,orb101,orb102,orb103,orb104,orb105]
private lemma orbList_17_ok : ∀ o ∈ orbList_17, OrbitValid o := List.forall_mem_cons.mpr ⟨orb94_ok, List.forall_mem_cons.mpr ⟨orb95_ok, List.forall_mem_cons.mpr ⟨orb96_ok, List.forall_mem_cons.mpr ⟨orb97_ok, List.forall_mem_cons.mpr ⟨orb98_ok, List.forall_mem_cons.mpr ⟨orb99_ok, List.forall_mem_cons.mpr ⟨orb100_ok, List.forall_mem_cons.mpr ⟨orb101_ok, List.forall_mem_cons.mpr ⟨orb102_ok, List.forall_mem_cons.mpr ⟨orb103_ok, List.forall_mem_cons.mpr ⟨orb104_ok, List.forall_mem_cons.mpr ⟨orb105_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbList_18 : List Orbit := [orb106]
private def orbList_18_ok_box : PLift (∀ o ∈ orbList_18, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_19 : List Orbit := [orb107]
private lemma orbList_19_ok : ∀ o ∈ orbList_19, OrbitValid o := by intro o ho; rw [List.mem_singleton.mp ho]; exact orb107_ok
private def orbList_20 : List Orbit := [orb108,orb109]
private def orbList_20_ok_box : PLift (∀ o ∈ orbList_20, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_21 : List Orbit := [orb110,orb111]
private def orbList_21_ok_box : PLift (∀ o ∈ orbList_21, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_22 : List Orbit := [orb112,orb113]
private def orbList_22_ok_box : PLift (∀ o ∈ orbList_22, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_23 : List Orbit := [orb114,orb115]
private def orbList_23_ok_box : PLift (∀ o ∈ orbList_23, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_24 : List Orbit := [orb116,orb117]
private def orbList_24_ok_box : PLift (∀ o ∈ orbList_24, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_25 : List Orbit := [orb118]
private def orbList_25_ok_box : PLift (∀ o ∈ orbList_25, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_26 : List Orbit := [orb119]
private def orbList_26_ok_box : PLift (∀ o ∈ orbList_26, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_27 : List Orbit := [orb120,orb121]
private lemma orbList_27_ok : ∀ o ∈ orbList_27, OrbitValid o := List.forall_mem_cons.mpr ⟨orb120_ok, List.forall_mem_cons.mpr ⟨orb121_ok, fun _ h => nomatch h⟩⟩
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27)))))))))))))))))))))))))))
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o := forall_append orbList_0_ok_box.down (forall_append orbList_1_ok_box.down (forall_append orbList_2_ok_box.down (forall_append orbList_3_ok_box.down (forall_append orbList_4_ok_box.down (forall_append orbList_5_ok_box.down (forall_append orbList_6_ok (forall_append orbList_7_ok_box.down (forall_append orbList_8_ok_box.down (forall_append orbList_9_ok_box.down (forall_append orbList_10_ok_box.down (forall_append orbList_11_ok_box.down (forall_append orbList_12_ok_box.down (forall_append orbList_13_ok_box.down (forall_append orbList_14_ok_box.down (forall_append orbList_15_ok_box.down (forall_append orbList_16_ok_box.down (forall_append orbList_17_ok (forall_append orbList_18_ok_box.down (forall_append orbList_19_ok (forall_append orbList_20_ok_box.down (forall_append orbList_21_ok_box.down (forall_append orbList_22_ok_box.down (forall_append orbList_23_ok_box.down (forall_append orbList_24_ok_box.down (forall_append orbList_25_ok_box.down (forall_append orbList_26_ok_box.down (orbList_27_ok)))))))))))))))))))))))))))
private def rowChunk_0_box : PLift (checkRows orbitTable [34053,52953,162573,166353,185253,200373,209823,241953,464973,487653] [[(0,0,0),(0,10,0),(1,20,3),(4,0,1),(44,3,5),(86,4,2),(112,7,2),(50,0,8),(76,5,10),(61,0,1),(95,3,4),(13,6,4),(24,4,1),(46,70,21),(94,81,88),(70,73,112),(71,34,75),(69,97,46),(120,112,123),(106,34,91),(119,12,26),(107,40,43),(121,0,1),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,0,2),(85,3,7),(111,7,14),(47,12,4),(77,5,17),(64,0,2),(97,6,8),(19,4,10),(27,13,4),(46,77,63),(94,109,121),(70,21,91),(71,32,98),(69,116,106),(120,14,36),(106,35,12),(119,44,64),(107,64,69),(121,0,3),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,5,3),(92,3,4),(113,0,7),(49,10,2),(75,14,6),(68,0,5),(96,0,5),(18,6,13),(25,4,9),(46,60,25),(94,29,64),(70,13,77),(71,27,90),(69,54,9),(120,26,89),(106,69,104),(119,54,34),(107,54,67),(121,0,10),(0,0,0)],[(0,0,0),(0,3,0),(1,0,15),(5,0,1),(39,4,1),(91,2,3),(110,5,2),(54,0,5),(78,1,7),(62,0,3),(101,1,4),(21,2,1),(29,3,8),(46,118,78),(94,34,70),(70,1,75),(71,25,93),(69,2,95),(120,90,11),(106,49,82),(119,60,41),(107,25,38),(121,0,11),(0,0,0)],[(0,0,0),(0,2,0),(1,16,1),(6,0,1),(40,4,1),(88,7,3),(116,8,3),(52,9,1),(82,1,7),(65,0,3),(98,0,3),(15,6,8),(34,0,1),(46,123,5),(94,62,103),(70,90,44),(71,24,113),(69,26,37),(120,117,58),(106,52,3),(119,3,77),(107,44,61),(121,0,12),(0,0,0)],[(0,0,0),(0,10,0),(1,20,3),(4,0,1),(44,1,5),(86,8,6),(112,3,6),(50,9,4),(76,3,1),(61,0,2),(95,2,4),(13,3,9),(24,3,8),(46,67,116),(94,83,8),(70,47,27),(71,23,7),(69,92,6),(120,97,35),(106,73,46),(119,30,22),(107,15,30),(121,0,13),(0,0,0)],[(0,0,0),(0,4,0),(1,6,7),(8,0,1),(43,0,1),(90,1,2),(118,0,3),(51,3,2),(81,0,3),(60,0,1),(104,1,2),(20,0,1),(33,0,3),(46,71,9),(94,38,82),(70,95,84),(71,22,17),(69,44,98),(120,49,118),(106,74,64),(119,46,43),(107,66,82),(121,0,15),(0,0,0)],[(0,0,0),(0,10,0),(1,20,3),(4,0,1),(44,0,5),(86,0,9),(112,0,9),(50,3,1),(76,8,2),(61,0,4),(95,0,4),(13,2,1),(24,2,9),(46,13,11),(94,26,77),(70,78,109),(71,21,51),(69,89,86),(120,94,48),(106,57,100),(119,12,19),(107,28,43),(121,0,16),(0,0,0)],[(0,0,0),(0,7,0),(1,2,5),(10,0,1),(36,3,1),(83,5,2),(117,0,5),(57,2,1),(79,2,4),(67,0,2),(99,3,1),(22,0,2),(32,0,3),(46,26,111),(94,110,92),(70,40,82),(71,14,40),(69,33,111),(120,40,78),(106,110,33),(119,39,48),(107,62,16),(121,0,26),(0,0,0)],[(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,0,3),(93,5,1),(114,3,4),(56,2,5),(73,5,2),(58,0,2),(105,0,2),(17,3,5),(28,5,2),(46,76,82),(94,22,11),(70,118,50),(71,13,68),(69,5,12),(120,3,47),(106,83,48),(119,73,7),(107,52,10),(121,0,27),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_1_box : PLift (checkRows orbitTable [493323,506553,516003,531123,578373,582153,619953,638853,648303,686103] [[(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,1,2),(84,0,1),(109,4,5),(53,0,6),(74,2,7),(66,0,4),(102,0,4),(16,5,3),(26,5,2),(46,32,48),(94,89,78),(70,34,111),(71,12,74),(69,121,19),(120,21,69),(106,114,81),(119,0,18),(107,49,7),(121,0,28),(0,0,0)],[(0,0,0),(0,7,0),(1,2,5),(10,0,1),(36,2,1),(83,0,3),(117,4,1),(57,5,4),(79,0,5),(67,0,3),(99,2,1),(22,5,3),(32,5,4),(46,83,7),(94,54,47),(70,76,25),(71,11,89),(69,32,70),(120,34,88),(106,87,79),(119,17,47),(107,77,31),(121,0,30),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,0,3),(92,2,11),(113,8,13),(49,4,8),(75,7,2),(68,0,10),(96,6,5),(18,5,15),(25,8,11),(46,89,28),(94,1,116),(70,115,81),(71,9,105),(69,100,43),(120,115,42),(106,88,102),(119,36,67),(107,41,1),(121,0,31),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,5,2),(85,8,10),(111,8,13),(47,14,7),(77,15,12),(64,0,11),(97,9,8),(19,0,13),(27,3,12),(46,42,16),(94,27,23),(70,79,62),(71,8,115),(69,48,14),(120,95,17),(106,122,30),(119,62,11),(107,13,48),(121,0,33),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,2,3),(92,5,9),(113,6,1),(49,9,6),(75,5,8),(68,0,1),(96,4,5),(18,11,7),(25,2,14),(46,54,3),(94,35,48),(70,24,68),(71,6,39),(69,41,105),(120,107,57),(106,5,120),(119,54,24),(107,21,67),(121,0,34),(0,0,0)],[(0,0,0),(0,3,0),(1,0,15),(5,0,1),(39,0,1),(91,4,9),(110,0,7),(54,8,9),(78,6,10),(62,0,1),(101,3,4),(21,8,9),(29,1,2),(46,112,56),(94,43,52),(70,15,61),(71,4,46),(69,114,67),(120,37,114),(106,96,97),(119,60,33),(107,79,38),(121,0,35),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,1,3),(92,6,10),(113,3,4),(49,0,1),(75,16,10),(68,0,2),(96,3,5),(18,10,12),(25,1,3),(46,120,22),(94,95,112),(70,53,10),(71,2,87),(69,38,66),(120,102,66),(106,103,39),(119,36,21),(107,33,1),(121,0,37),(0,0,0)],[(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,1,2),(84,3,1),(109,0,1),(53,3,7),(74,5,3),(66,0,1),(102,3,4),(16,6,4),(26,1,6),(46,4,64),(94,0,24),(70,7,116),(71,1,108),(69,61,122),(120,6,104),(106,105,70),(119,66,61),(107,56,22),(121,0,38),(0,0,0)],[(0,0,0),(0,5,0),(1,12,21),(12,0,1),(38,4,2),(89,2,3),(108,8,5),(48,0,8),(80,7,6),(59,0,2),(103,0,2),(14,9,1),(31,5,3),(46,6,85),(94,75,98),(70,43,32),(71,0,117),(69,7,91),(120,93,62),(106,107,93),(119,81,80),(107,27,78),(121,0,39),(0,0,0)],[(0,0,0),(0,3,0),(1,0,15),(5,0,1),(39,2,1),(91,8,7),(110,4,3),(54,4,3),(78,2,5),(62,0,2),(101,2,4),(21,0,7),(29,5,4),(46,15,50),(94,13,49),(70,87,120),(71,122,31),(69,55,85),(120,23,9),(106,111,37),(119,60,70),(107,71,38),(121,0,41),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_2_box : PLift (checkRows orbitTable [705003,761703,827853,856203,950703,994173,1054653,1126473,1149153,1154823] [[(0,0,0),(0,2,0),(1,16,1),(6,0,1),(40,2,1),(88,1,6),(116,6,5),(52,6,8),(82,2,6),(65,0,2),(98,1,3),(15,1,4),(34,3,7),(46,19,96),(94,41,73),(70,30,103),(71,121,55),(69,71,31),(120,59,54),(106,113,68),(119,3,25),(107,8,61),(121,0,42),(0,0,0)],[(0,0,0),(0,10,0),(1,20,3),(4,0,1),(44,3,5),(86,4,2),(112,7,2),(50,0,8),(76,0,10),(61,0,3),(95,1,4),(13,0,8),(24,7,6),(46,36,105),(94,122,53),(70,26,23),(71,118,116),(69,16,83),(120,25,41),(106,0,50),(119,12,56),(107,72,43),(121,0,46),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,4,3),(92,12,8),(113,5,2),(49,7,3),(75,3,12),(68,0,7),(96,9,5),(18,5,9),(25,0,11),(46,51,12),(94,39,100),(70,59,4),(71,114,64),(69,34,109),(120,82,113),(106,9,45),(119,36,16),(107,18,1),(121,0,49),(0,0,0)],[(0,0,0),(0,5,0),(1,12,21),(12,0,1),(38,1,2),(89,7,8),(108,0,3),(48,5,9),(80,10,9),(59,0,5),(103,5,2),(14,3,11),(31,4,11),(46,59,72),(94,20,86),(70,55,29),(71,112,95),(69,123,18),(120,65,109),(106,13,101),(119,81,74),(107,12,78),(121,0,50),(0,0,0)],[(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,3,2),(84,2,6),(109,6,3),(53,4,5),(74,4,1),(66,0,3),(102,1,4),(16,6,1),(26,4,6),(46,87,47),(94,37,4),(70,83,36),(71,109,72),(69,110,69),(120,99,52),(106,22,26),(119,66,10),(107,32,22),(121,0,56),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,6,3),(92,7,1),(113,9,12),(49,5,11),(75,13,15),(68,0,9),(96,7,5),(18,2,1),(25,15,5),(46,49,99),(94,44,19),(70,31,51),(71,107,120),(69,25,74),(120,60,22),(106,43,11),(119,54,14),(107,74,67),(121,0,59),(0,0,0)],[(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,0,2),(84,4,5),(109,2,7),(53,2,1),(74,0,6),(66,0,5),(102,5,4),(16,0,8),(26,0,8),(46,119,41),(94,9,119),(70,19,108),(71,106,62),(69,50,94),(120,91,76),(106,28,86),(119,66,53),(107,26,22),(121,0,60),(0,0,0)],[(0,0,0),(0,5,0),(1,12,21),(12,0,1),(38,3,2),(89,6,5),(108,9,4),(48,2,1),(80,0,3),(59,0,1),(103,1,2),(14,5,2),(31,10,9),(46,88,38),(94,113,120),(70,106,12),(71,103,15),(69,58,1),(120,28,46),(106,59,2),(119,13,28),(107,55,59),(121,0,2),(0,0,0)],[(0,0,0),(0,6,0),(1,18,13),(2,0,1),(41,1,2),(87,7,1),(115,5,2),(55,5,2),(72,4,6),(63,0,1),(100,3,4),(23,0,5),(30,0,1),(46,20,17),(94,28,40),(70,39,114),(71,102,35),(69,36,29),(120,121,10),(106,36,18),(119,51,72),(107,46,51),(121,0,4),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,4,2),(85,4,12),(111,15,6),(47,3,15),(77,8,3),(64,0,3),(97,5,8),(19,0,3),(27,1,12),(46,97,103),(94,93,108),(70,99,35),(71,101,42),(69,30,35),(120,12,39),(106,61,44),(119,62,1),(107,45,48),(121,0,5),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_3_box : PLift (checkRows orbitTable [1173723,1183173,1202073,1243653,1300353,1347603,1372173,1375953,1391073,1447773] [[(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,1,3),(93,3,4),(114,5,2),(56,0,1),(73,3,1),(58,0,1),(105,1,2),(17,0,4),(28,1,3),(46,102,23),(94,123,21),(70,46,17),(71,99,66),(69,53,90),(120,53,83),(106,63,75),(119,5,40),(107,68,75),(121,0,6),(0,0,0)],[(0,0,0),(0,2,0),(1,16,1),(6,0,1),(40,0,1),(88,5,8),(116,7,4),(52,7,2),(82,5,3),(65,0,1),(98,2,3),(15,0,5),(34,8,2),(46,106,43),(94,74,96),(70,93,72),(71,97,76),(69,118,63),(120,2,32),(106,65,99),(119,20,59),(107,37,42),(121,0,7),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,1,3),(92,0,10),(113,11,10),(49,12,13),(75,0,1),(68,0,3),(96,2,5),(18,11,14),(25,13,14),(46,113,86),(94,104,6),(70,38,41),(71,94,100),(69,21,119),(120,33,75),(106,66,16),(119,54,9),(107,57,67),(121,0,8),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,0,3),(92,2,11),(113,8,13),(49,4,8),(75,11,2),(68,0,4),(96,1,5),(18,10,4),(25,12,3),(46,46,114),(94,50,76),(70,74,121),(71,91,16),(69,20,80),(120,27,86),(106,47,58),(119,36,8),(107,73,1),(121,0,9),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,4,2),(85,9,12),(111,4,1),(47,6,2),(77,14,13),(64,0,5),(97,3,8),(19,4,7),(27,10,4),(46,62,121),(94,5,56),(70,63,49),(71,88,79),(69,82,17),(120,0,74),(106,56,38),(119,44,42),(107,50,69),(121,0,14),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,1,3),(92,6,10),(113,3,4),(49,0,1),(75,4,10),(68,0,6),(96,10,5),(18,0,3),(25,6,7),(46,73,107),(94,16,72),(70,9,56),(71,85,3),(69,76,107),(120,13,106),(106,60,8),(119,36,50),(107,63,1),(121,0,17),(0,0,0)],[(0,0,0),(0,3,0),(1,0,15),(5,0,1),(39,3,1),(91,6,5),(110,6,1),(54,1,7),(78,9,4),(62,0,5),(101,6,4),(21,4,6),(29,0,6),(46,35,117),(94,111,57),(70,14,92),(71,84,28),(69,93,51),(120,72,45),(106,85,67),(119,75,15),(107,0,20),(121,0,18),(0,0,0)],[(0,0,0),(0,5,0),(1,12,21),(12,0,1),(38,4,2),(89,2,3),(108,8,5),(48,0,8),(80,11,6),(59,0,4),(103,6,2),(14,0,7),(31,8,7),(46,81,44),(94,114,60),(70,2,85),(71,83,33),(69,52,11),(120,4,101),(106,62,53),(119,81,23),(107,53,78),(121,0,19),(0,0,0)],[(0,0,0),(0,2,0),(1,16,1),(6,0,1),(40,3,1),(88,0,4),(116,9,2),(52,0,4),(82,8,4),(65,0,5),(98,4,3),(15,7,3),(34,6,9),(46,39,31),(94,17,84),(70,101,67),(71,82,53),(69,113,108),(120,105,85),(106,89,106),(119,20,55),(107,19,42),(121,0,20),(0,0,0)],[(0,0,0),(0,10,0),(1,20,3),(4,0,1),(44,4,5),(86,3,1),(112,1,8),(50,5,2),(76,6,9),(61,0,5),(95,6,4),(13,3,7),(24,0,8),(46,53,40),(94,102,61),(70,89,119),(71,81,111),(69,60,45),(120,79,73),(106,94,78),(119,30,82),(107,4,30),(121,0,21),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_4_box : PLift (checkRows orbitTable [1466673,1508253,1523373,1546053,1589523,1612203,1674573,1772853,1820103,1829553] [[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,1,2),(85,2,5),(111,10,11),(47,5,9),(77,6,16),(64,0,7),(97,1,8),(19,0,16),(27,9,12),(46,58,80),(94,10,90),(70,33,102),(71,80,10),(69,78,103),(120,108,111),(106,98,1),(119,62,38),(107,23,48),(121,0,22),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,0,2),(85,3,7),(111,7,14),(47,12,4),(77,2,17),(64,0,9),(97,11,8),(19,15,5),(27,8,16),(46,2,109),(94,68,46),(70,71,37),(71,78,54),(69,77,64),(120,103,120),(106,72,42),(119,44,37),(107,35,69),(121,0,23),(0,0,0)],[(0,0,0),(0,6,0),(1,18,13),(2,0,1),(41,4,2),(87,0,3),(115,1,6),(55,1,7),(72,2,1),(63,0,3),(100,1,4),(23,3,1),(30,5,3),(46,74,93),(94,91,65),(70,28,22),(71,77,69),(69,22,40),(120,81,100),(106,108,95),(119,69,65),(107,6,36),(121,0,24),(0,0,0)],[(0,0,0),(0,7,0),(1,2,5),(10,0,1),(36,0,1),(83,4,1),(117,3,2),(57,0,3),(79,1,3),(67,0,1),(99,0,1),(22,1,4),(32,2,1),(46,10,65),(94,2,106),(70,107,122),(71,73,96),(69,120,62),(120,43,71),(106,76,116),(119,17,27),(107,80,31),(121,0,25),(0,0,0)],[(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,2,3),(93,0,2),(114,0,1),(56,4,3),(73,0,4),(58,0,3),(105,3,2),(17,1,2),(28,0,4),(46,95,1),(94,7,115),(70,64,3),(71,71,18),(69,39,65),(120,1,50),(106,115,92),(119,5,32),(107,34,75),(121,0,29),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,1,2),(85,6,5),(111,0,5),(47,8,13),(77,11,7),(64,0,10),(97,10,8),(19,4,2),(27,0,4),(46,29,100),(94,45,36),(70,5,110),(71,70,38),(69,13,84),(120,96,15),(106,90,112),(119,44,76),(107,29,69),(121,0,32),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,3,2),(85,11,1),(111,12,9),(47,10,11),(77,10,1),(64,0,1),(97,7,8),(19,11,12),(27,6,7),(46,0,66),(94,71,79),(70,42,94),(71,67,110),(69,73,28),(120,87,31),(106,6,7),(119,62,35),(107,9,48),(121,0,36),(0,0,0)],[(0,0,0),(0,6,0),(1,18,13),(2,0,1),(41,0,2),(87,4,2),(115,0,7),(55,0,6),(72,0,3),(63,0,2),(100,2,4),(23,0,2),(30,4,1),(46,68,104),(94,94,3),(70,65,98),(71,63,92),(69,15,47),(120,51,30),(106,109,31),(119,51,63),(107,3,51),(121,0,40),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,3,2),(85,0,1),(111,2,3),(47,0,1),(77,0,9),(64,0,4),(97,4,8),(19,15,1),(27,15,16),(46,84,90),(94,105,25),(70,11,105),(71,61,19),(69,8,10),(120,67,68),(106,117,121),(119,44,71),(107,14,69),(121,0,43),(0,0,0)],[(0,0,0),(0,3,0),(1,0,15),(5,0,1),(39,5,1),(91,0,1),(110,8,9),(54,2,6),(78,0,8),(62,0,4),(101,0,4),(21,8,5),(29,9,2),(46,91,115),(94,59,99),(70,54,20),(71,60,26),(69,79,101),(120,16,20),(106,119,15),(119,60,4),(107,65,38),(121,0,44),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_5_box : PLift (checkRows orbitTable [1848453,1854123,1882473,1948623,1976973,2009103,2028003,2037453,2062023,2075253] [[(0,0,0),(0,2,0),(1,16,1),(6,0,1),(40,5,1),(88,2,9),(116,0,1),(52,5,3),(82,0,9),(65,0,4),(98,5,3),(15,9,2),(34,5,4),(46,94,30),(94,85,12),(70,8,123),(71,59,49),(69,102,42),(120,56,64),(106,123,41),(119,3,45),(107,5,61),(121,0,45),(0,0,0)],[(0,0,0),(0,5,0),(1,12,21),(12,0,1),(38,3,2),(89,6,5),(108,9,4),(48,2,1),(80,4,3),(59,0,3),(103,7,2),(14,10,8),(31,2,1),(46,45,122),(94,33,80),(70,58,57),(71,58,57),(69,96,49),(120,77,92),(106,23,71),(119,13,58),(107,2,59),(121,0,47),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,4,2),(85,4,12),(111,15,6),(47,3,15),(77,18,3),(64,0,6),(97,2,8),(19,6,8),(27,5,2),(46,52,57),(94,15,67),(70,52,88),(71,56,86),(69,68,72),(120,61,84),(106,25,14),(119,62,29),(107,76,48),(121,0,48),(0,0,0)],[(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,1,2),(84,0,1),(109,4,5),(53,0,6),(74,8,7),(66,0,2),(102,2,4),(16,2,7),(26,3,7),(46,69,92),(94,55,117),(70,86,70),(71,52,30),(69,81,99),(120,110,24),(106,29,10),(119,0,78),(107,24,7),(121,0,51),(0,0,0)],[(0,0,0),(0,4,0),(1,6,7),(8,0,1),(43,2,1),(90,0,3),(118,2,1),(51,0,1),(81,1,2),(60,0,2),(104,0,2),(20,2,3),(33,1,2),(46,79,33),(94,32,107),(70,80,97),(71,50,65),(69,56,4),(120,98,19),(106,32,54),(119,46,49),(107,17,82),(121,0,52),(0,0,0)],[(0,0,0),(0,10,0),(1,20,3),(4,0,1),(44,2,5),(86,7,5),(112,5,4),(50,6,7),(76,4,7),(61,0,6),(95,5,4),(13,0,5),(24,5,6),(46,18,34),(94,18,101),(70,69,117),(71,48,104),(69,104,117),(120,8,80),(106,17,84),(119,12,31),(107,58,43),(121,0,53),(0,0,0)],[(0,0,0),(0,9,0),(1,14,11),(7,0,1),(42,4,2),(85,9,12),(111,4,1),(47,6,2),(77,4,13),(64,0,8),(97,0,8),(19,9,14),(27,14,11),(46,24,75),(94,51,14),(70,18,96),(71,47,119),(69,0,59),(120,44,116),(106,19,4),(119,44,68),(107,81,69),(121,0,54),(0,0,0)],[(0,0,0),(0,3,0),(1,0,15),(5,0,1),(39,0,1),(91,4,9),(110,0,7),(54,8,9),(78,3,10),(62,0,6),(101,5,4),(21,2,3),(29,7,8),(46,27,98),(94,118,87),(70,60,16),(71,45,5),(69,75,24),(120,122,70),(106,20,21),(119,60,2),(107,47,38),(121,0,55),(0,0,0)],[(0,0,0),(0,5,0),(1,12,21),(12,0,1),(38,0,2),(89,0,1),(108,1,2),(48,6,3),(80,8,5),(59,0,6),(103,4,2),(14,5,6),(31,0,9),(46,108,110),(94,97,69),(70,66,48),(71,43,29),(69,87,88),(120,55,7),(106,40,80),(119,13,52),(107,70,59),(121,0,57),(0,0,0)],[(0,0,0),(0,1,0),(1,10,9),(9,0,1),(37,1,3),(92,6,10),(113,3,4),(49,0,1),(75,9,10),(68,0,8),(96,8,5),(18,5,8),(25,10,11),(46,37,61),(94,58,30),(70,100,104),(71,41,44),(69,115,23),(120,63,18),(106,24,77),(119,36,79),(107,11,1),(121,0,58),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_6_box : PLift (checkRows orbitTable [2147073,2165973] [[(0,0,0),(0,6,0),(1,18,13),(2,0,1),(41,3,2),(87,5,6),(115,4,3),(55,3,4),(72,7,5),(63,0,4),(100,0,4),(23,3,4),(30,2,3),(46,8,55),(94,42,31),(70,45,6),(71,37,123),(69,3,57),(120,5,119),(106,51,118),(119,69,57),(107,39,36),(121,0,61),(0,0,0)],[(0,0,0),(0,5,0),(1,12,21),(12,0,1),(38,1,2),(89,4,8),(108,7,6),(48,4,7),(80,2,1),(59,0,7),(103,3,2),(14,10,4),(31,6,1),(46,14,101),(94,66,63),(70,0,113),(71,36,20),(69,27,112),(120,38,29),(106,55,27),(119,13,6),(107,60,59),(121,0,62),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_1_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_2_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_3_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_4_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_5_box.down) (checkRows_sound orbitTable_ok rowChunk_6_box.down))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  A249609OrbitProof.all_rows
