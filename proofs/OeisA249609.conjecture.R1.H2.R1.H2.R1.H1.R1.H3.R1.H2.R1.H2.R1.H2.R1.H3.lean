import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、119行の商のパリティを確かめる (174周期)。 -/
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

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (23, 5, [
  (1,10,0), (2,20,0), (3,17,1), (4,11,0), (5,22,0), (6,21,1),
  (7,19,0), (8,15,1), (9,7,0), (10,14,0), (11,5,1)
])

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (7436429, 244070, [
  (95,7129945,0), (360,7357176,0), (455,2926746,0), (720,6387207,1), (815,5190007,1), (1080,3477300,0),
  (1175,4543361,1), (1440,2184008,1), (1535,2603423,0), (1800,5740561,1), (1895,4220038,0), (2160,1537362,0),
  (2255,1633454,1), (2520,3800623,0), (2615,1310131,1), (2880,3153977,0), (2975,340162,0), (3240,1214039,1),
  (3335,4866684,1), (3600,2830654,0), (3695,3573392,0), (3960,244070,0)
])

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (231905038365, 4941636328, [
  (18815,108823185194,1), (83160,4941636328,0)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (231905038365, 67271844268, [
  (33935,149154496214,1), (83160,67271844268,0)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (231905038365, 70938327088, [
  (64175,179402979479,0), (83160,70938327088,1)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (231905038365, 76438051318, [
  (26375,159237323969,0), (83160,76438051318,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (231905038365, 140601500668, [
  (56615,7994907644,1), (83160,140601500668,1)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (231905038365, 145184604193, [
  (11255,128988840704,0), (83160,145184604193,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (231905038365, 153434190538, [
  (79295,68491874174,0), (83160,153434190538,0)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (231905038365, 164433638998, [
  (3695,28160563154,0), (83160,164433638998,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (231905038365, 192848880853, [
  (71735,98740357439,0), (83160,192848880853,1)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (231905038365, 199265225788, [
  (41495,58409046419,0), (83160,199265225788,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (231905038365, 200181846493, [
  (49055,169320151724,0), (83160,200181846493,0)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (4958150707125, 59589784112, [
  (1912595,3213683963566,0), (5654795,2977581548941,0), (7525895,380454988066,1), (7858620,3034480208387,0), (11268095,144352573441,0), (15010295,4866400865941,0),
  (20956320,1381763306012,0), (24365795,1797069475816,1), (26195400,1712306686487,0), (29604875,4441416519616,1), (33721295,3685888792816,1), (34054020,4687197110762,0),
  (37089275,3969211690366,0), (39293100,59589784112,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (4958150707125, 72945072212, [
  (2558975,43337653666,0), (13097700,3378378876962,1), (15656675,1696054556041,0), (26195400,1725661974587,0), (34367675,515542482916,0), (39293100,72945072212,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (4958150707125, 196481487137, [
  (7321775,3178636701316,1), (13097700,3501915291887,1), (26195400,1849198389512,1), (27903875,4359148774441,1), (37259375,1289817384316,1), (39293100,196481487137,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (4958150707125, 209836775237, [
  (1232195,1381790525191,0), (6845495,3506712256816,1), (12084575,1192908593491,0), (13097700,3515270579987,1), (13955675,3553932739741,0), (17697875,3317830325116,1),
  (20956320,1532010297137,1), (21814295,2562302598316,0), (34054020,4837444101887,1), (34911995,4215019500691,0), (39293100,209836775237,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (4958150707125, 330034368137, [
  (313655,2462075723491,1), (2184755,4823099869741,1), (4430075,1706547996691,0), (18336780,3966011553362,1), (22766855,1045461235741,1), (31434480,2313294650987,0),
  (39293100,330034368137,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (4958150707125, 346728478262, [
  (8512475,2845480329691,1), (13097700,3652162283012,1), (29094575,4025992402816,1), (39293100,346728478262,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (4958150707125, 373439054462, [
  (3069275,2836438550791,1), (13097700,3678872859212,1), (18038075,1892028892291,1), (26195400,2026155956837,1), (33006875,947619233791,1), (36749075,711516819166,1),
  (39293100,373439054462,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (4958150707125, 480281359262, [
  (5620775,3529109323816,0), (8988755,3812432221366,1), (13097700,3785715164012,0), (13105175,3056904494566,1), (14976275,459777933691,0), (18336780,4116258544487,1),
  (22460675,4945723811566,0), (26195400,2132998261637,1), (37055255,4520739465241,0), (39293100,480281359262,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (4958150707125, 496975469387, [
  (9703175,1650036878566,0), (15316475,3774958610191,0), (37769675,2358344122441,1), (39293100,496975469387,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (4958150707125, 510330757487, [
  (1368275,2538599035741,0), (3613595,4380197869816,1), (7858620,3485221181762,0), (9226895,1546968894316,1), (16337075,1594189377241,0), (18208175,3955213523491,1),
  (26195400,2163047659862,0), (35048075,413677304116,1), (39293100,510330757487,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (4958150707125, 523686045587, [
  (517775,152523355291,1), (13097700,3829119850337,1), (37939775,2749649916166,0), (39293100,523686045587,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (4958150707125, 630528350387, [
  (12424775,4027444064566,0), (13097700,3935962155137,0), (16166975,3791341649941,0), (18336780,4266505535612,0), (23651375,3319136820691,0), (25148255,1241435571991,0),
  (31434480,2613788633237,0), (34503755,3130254888991,1), (39293100,630528350387,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (4958150707125, 673933036712, [
  (1708475,466082293291,1), (12935075,4715925756541,1), (22290575,1646594366416,0), (26195400,2326649939087,1), (39293100,673933036712,0)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (4958150707125, 780775341512, [
  (5239080,1111318721987,1), (8002175,3940655429941,0), (13097700,4086209146262,0), (13241255,1626851766616,1), (18336780,4416752526737,0), (20725655,1154646937366,1),
  (30081155,3043466254366,0), (37939775,2051836112941,1), (39293100,780775341512,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (4958150707125, 931022332637, [
  (16677275,3782009538691,0), (39293100,931022332637,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (4958150707125, 947716442762, [
  (3919775,2857612074316,1), (13097700,4253150247512,1), (13275275,4746431391316,0), (24501875,4038124147441,0), (39293100,947716442762,1)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (4958150707125, 974427018962, [
  (7832075,3659530763041,1), (35898575,4367838006916,1), (39293100,974427018962,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (4958150707125, 1081269323762, [
  (5239080,1411812704237,0), (6267155,4676585723116,0), (13097700,4386703128512,0), (18336780,4717246508987,1), (23107055,1135049503741,0), (27223475,379521776941,0),
  (30591455,662844674491,1), (30965675,143419362316,1), (31434480,3064529606612,0), (32462555,3023868820741,1), (38075855,190639845241,1), (39293100,1081269323762,1)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (4958150707125, 1124674010087, [
  (16507175,4147600181416,0), (25862675,1078268791291,1), (26195400,2777390912462,1), (39293100,1124674010087,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (4958150707125, 1231516314887, [
  (2218775,836795228191,0), (5239080,1562059695362,1), (11574275,2725614545191,1), (13097700,4536950119637,1), (14942255,3008937442741,0), (16813355,411810881866,1),
  (31434480,3214776597737,1), (39293100,1231516314887,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (4958150707125, 1248210425012, [
  (13097700,4553644229762,0), (21269975,2755892061691,1), (25012175,2519789647066,0), (39293100,1248210425012,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (4958150707125, 1274921001212, [
  (4600175,3024013986916,0), (13097700,4580354805962,0), (19568975,2079604328416,0), (26195400,2927637903587,0), (27053375,1607399499166,0), (34537775,1135194669916,1),
  (39293100,1274921001212,1)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (4958150707125, 1398457416137, [
  (16847375,2453531657191,1), (26195400,3051174318512,0), (31816175,1509121998691,1), (39293100,1398457416137,0)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (4958150707125, 1425167992337, [
  (2048675,4867105958791,1), (5790875,4631003544166,0), (7661975,2033876983291,0), (13097700,4730601797087,0), (13275275,4158798714916,1), (20759675,3686593885666,1),
  (26195400,3077884894712,0), (26372975,853364910166,1), (28244075,3214389056416,0), (39293100,1425167992337,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (4958150707125, 1575414983462, [
  (3239375,1300373039041,0), (13097700,4880848788212,1), (16337075,2953089941416,1), (33176975,4369704429166,1), (39293100,1575414983462,1)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (4958150707125, 1682257288262, [
  (7287755,1855488492241,1), (26372975,155551106941,1), (31434480,3665517571112,1), (39293100,1682257288262,1)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (4958150707125, 1698951398387, [
  (28584275,4753897080316,0), (34197575,1920668104816,0), (39293100,1698951398387,0)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (4958150707125, 1875908965712, [
  (14976275,4463025541666,0), (18718475,4226923127041,0), (26195400,3528625868087,0), (39293100,1875908965712,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (4958150707125, 2299939362887, [
  (10893875,957594223816,1), (18378275,485389394566,1), (26195400,3952656265262,1), (33347075,4499130443191,1), (38960375,1665901467691,0), (39293100,2299939362887,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (4958150707125, 2476896930212, [
  (8512475,605130750916,1), (15996875,132925921666,0), (26195400,4129613832587,0), (36578975,1313437994791,0), (38450075,3674462141041,1), (39293100,2476896930212,1)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (4958150707125, 2750680336262, [
  (3239375,235288813066,1), (16337075,1888005715441,0), (21950375,4012927447066,1), (26195400,4403397238637,0), (38790275,471391227691,1), (39293100,2750680336262,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (4958150707125, 4102903256387, [
  (32666675,1014520102441,1), (39293100,4102903256387,1)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (4958150707125, 4854138212012, [
  (31135775,4132378471066,1), (39293100,4854138212012,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (14874452121375, 374555925697, [
  (2245320,12557440520347,0), (11226600,1791170413447,0), (12084575,6725953661771,0), (19943195,5734323520346,1), (50519700,6749321120572,0), (51377675,1767802954646,0),
  (58378320,4766060837722,1), (59236295,776172813221,0), (84199500,10999164583822,1), (86444820,8307597057097,0), (117879300,374555925697,1)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (14874452121375, 552612608347, [
  (7287755,7176694635146,1), (20207880,6077409110572,0), (54439475,1226913786596,1), (117879300,552612608347,0)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (14874452121375, 615573252247, [
  (5613300,1323880496122,0), (33679800,4865416715497,1), (33857375,2438906181671,0), (44906400,6282031203247,0), (73150475,12355207595921,1), (78586200,10531874666497,1),
  (106652700,14073410885872,0), (112266000,14781718129747,0), (112443575,7397056888796,0), (117879300,615573252247,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (14874452121375, 979587805072, [
  (33679800,5229431268322,1), (107170475,7226776965521,1), (117879300,979587805072,0)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (14874452121375, 1042548448972, [
  (143555,4472248794896,0), (5613300,1750855692847,1), (8002175,3480618653471,1), (31434480,7983959438947,0), (39436655,14388550209146,1), (53887680,10817188414447,1),
  (86588375,8438769360596,1), (101039400,13792078838722,0), (117879300,1042548448972,0)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (14874452121375, 1155964707697, [
  (7151675,9029740859021,1), (33679800,5405808170947,0), (85737875,13987891566146,1), (101039400,13905495097447,0), (106652700,14613802341322,1), (117879300,1155964707697,0)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (14874452121375, 1427529145072, [
  (67359600,9927216071572,1), (101039400,14177059534822,1), (116355875,3620849178521,0), (117879300,1427529145072,0)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (14874452121375, 1486259231872, [
  (28066500,5027795451247,0), (38450075,635942288171,1), (95426100,13527482377747,1), (101039400,14235789621622,0), (117036275,5594092995296,1), (117879300,1486259231872,1)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (14874452121375, 1709981045572, [
  (3613595,6635805467096,1), (33679800,5959824508822,0), (47151720,4684871469847,1), (63991620,6809793201472,1), (74341175,12585586315646,1), (80831520,8934714933097,0),
  (82199795,11593956174221,1), (92058120,10351329420847,1), (117879300,1709981045572,0)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (14874452121375, 1785571146697, [
  (5654795,10241733254096,1), (33679800,6035414609947,0), (37089275,6275212688396,1), (41538420,4052154327097,0), (44947895,5283582546971,0), (47151720,4760461570972,0),
  (50519700,8160336341572,0), (56133000,8868643585447,0), (72972900,10993565317072,0), (76382375,1317061981271,1), (89812800,13118487048697,0), (95426100,13826794292572,0),
  (115675475,11233363395521,1), (117879300,1785571146697,0)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (14874452121375, 1788681850447, [
  (16839900,3913603582072,0), (38790275,465662364896,1), (61746300,9580061533072,0), (78083375,10381963779146,0), (101039400,14538212240197,1), (117879300,1788681850447,0)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (14874452121375, 1906266452197, [
  (24501875,4973072098646,1), (50519700,8281031647072,1), (63794975,14921391521,0), (72972900,11114260622572,1), (117879300,1906266452197,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (14874452121375, 1911803504872, [
  (22453200,4745032480372,0), (35388275,185201314796,0), (72972900,11119797675247,0), (74681375,10101502729046,1), (117879300,1911803504872,0)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (14874452121375, 1962196905622, [
  (23651375,9200020782296,0), (33679800,6212040368872,0), (44906400,7628654856622,1), (56133000,9045269344372,1), (62944475,4241870075171,1), (102237575,14158171489421,0),
  (117879300,1962196905622,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (14874452121375, 2057135584072, [
  (28414175,866321007896,1), (36272795,14749142987846,1), (63991620,7156947739972,0), (75565895,9790992280721,0), (92058120,10698483959347,1), (95426100,14098358729947,0),
  (107000375,5824471715021,0), (117879300,2057135584072,0)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (14874452121375, 2140004731972, [
  (10859855,13487068262396,0), (48274380,11206337453572,1), (50152955,8528917555271,0), (53887680,11914644697447,0), (67359600,10639691658472,0), (70727580,14039566429072,0),
  (76340880,14747873672947,1), (89446055,3570766848146,0), (97304675,2579136706721,1), (117879300,2140004731972,0)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (14874452121375, 2776952431822, [
  (29094575,3170108205146,1), (68387675,13086409619396,1), (72972900,11984946602197,1), (117879300,2776952431822,1)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (14874452121375, 3920571558472, [
  (10043375,12044697147596,1), (28066500,7462107777847,1), (37047780,11570289792322,1), (44906400,9587029509472,0), (80770955,3120025874771,1), (88629575,2128395733346,1),
  (117879300,3920571558472,1)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (14874452121375, 3983532202372, [
  (28754375,8298538835546,1), (68047475,3340388128421,1), (72972900,13191526372747,0), (78586200,13899833616622,0), (107340575,13256689542671,1), (117879300,3983532202372,1)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (14874452121375, 4565918158447, [
  (56133000,11648990597197,0), (64305275,5874554045396,0), (103598375,916403338271,0), (117879300,4565918158447,1)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (14874452121375, 4590803788447, [
  (7185695,12946179094346,0), (61746300,12382183471072,0), (67359600,13090490714947,1), (69604920,10398923188222,1), (77913275,4021507821521,1), (85771895,3029877680096,1),
  (92058120,13232152163722,0), (117206375,13937809235771,1), (117879300,4590803788447,1)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (14874452121375, 5036194351372, [
  (54269375,3791129101796,1), (61746300,12827574033997,1), (93562475,13707430516046,0), (117879300,5036194351372,0)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (14874452121375, 5094986652247, [
  (7832075,11002984675796,1), (50519700,11469751847122,1), (117879300,5094986652247,0)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (14874452121375, 6063659799997, [
  (26713175,9650761755671,1), (28066500,9605196019372,1), (66006275,4692611048546,0), (117879300,6063659799997,0)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (14874452121375, 6086119081072, [
  (70428875,1817885285021,1), (117879300,6086119081072,1)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (14874452121375, 6164446601497, [
  (3239375,12805948569296,0), (22453200,8997675576997,1), (39293100,11122597308622,0), (42532475,7847797862171,0), (117879300,6164446601497,0)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (14874452121375, 6948095090197, [
  (24698520,7089756538972,1), (30965675,415580034521,0), (38824295,14298402014471,1), (47151720,9922985514472,1), (52765020,10631292758347,0), (56133000,14031167528947,0),
  (58378320,11339600002222,0), (63991620,12047907246097,0), (78117395,9340251307346,1), (109551875,5373730741646,1), (117410495,4382100600221,0), (117879300,6948095090197,1)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (14874452121375, 8370557700997, [
  (11226600,9787172188747,1), (16839900,10495479432622,0), (22453200,11203786676497,1), (30795575,6946315915421,0), (70088675,1988165208296,1), (109381775,11904466622546,1),
  (117879300,8370557700997,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (14874452121375, 8868954655822, [
  (20419475,12635668646021,1), (22453200,11702183631322,1), (44906400,14535412606822,0), (59712575,7677517938896,1), (99005675,2719367231771,1), (117879300,8868954655822,0)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (14874452121375, 9868423770697, [
  (11226600,11285038258447,0), (16847375,6325295018771,1), (95433575,11283445725896,1), (117879300,9868423770697,0)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (14874452121375, 11906494653622, [
  (22453200,14739723629122,1), (78253475,1537424234921,1), (117546575,11453725649171,1), (117879300,11906494653622,0)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (14874452121375, 13202787120322, [
  (71959775,14438632539521,0), (117879300,13202787120322,1)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (14874452121375, 13748404558072, [
  (55970375,4922989768271,0), (117879300,13748404558072,0)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (24350029028325, 422310567832, [
  (249480,17815188445207,1), (498960,10858037294257,0), (748440,3900886143307,0), (1247400,14336612869732,1), (1288895,9456050883401,1), (1746360,422310567832,0)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (24350029028325, 711046089907, [
  (249480,18103923967282,0), (498960,11146772816332,0), (653855,9841031579501,1), (748440,4189621665382,1), (997920,21582499542757,0), (1247400,14625348391807,0),
  (1496880,7668197240857,1), (1746360,711046089907,0)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (24350029028325, 931035059107, [
  (249480,18323912936482,0), (498960,11366761785532,1), (585815,18503097241751,0), (748440,4409610634582,1), (997920,21802488511957,1), (1496880,7888186210057,0),
  (1746360,931035059107,0)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (24350029028325, 1096026786007, [
  (498960,11531753512432,0), (748440,4574602361482,0), (971375,23411601117026,1), (997920,21967480238857,0), (1746360,1096026786007,0)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (24350029028325, 1302266444632, [
  (498960,11737993171057,0), (1016735,17636890675526,1), (1247400,15216568746532,0), (1496880,8259417595582,1), (1746360,1302266444632,0)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (24350029028325, 1494756792682, [
  (249480,18887634670057,0), (498960,11930483519107,1), (748440,4973332368157,0), (997920,22366210245532,0), (1175495,19658039330051,1), (1496880,8451907943632,0),
  (1746360,1494756792682,0)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (24350029028325, 2333464737757, [
  (249480,19726342615132,0), (498960,12769191464182,1), (748440,5812040313232,1), (1243535,22641639724826,1), (1247400,16247767039657,1), (1496880,9290615888707,0),
  (1746360,2333464737757,1)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (24350029028325, 2347214048332, [
  (249480,19740091925707,0), (498960,12782940774757,1), (748440,5825789623807,0), (997920,23218667501182,0), (1130135,23315355943001,1), (1746360,2347214048332,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (24350029028325, 2580952328107, [
  (249480,19973830205482,0), (498960,13016679054532,1), (748440,6059527903582,0), (948695,10418502623651,0), (1247400,16495254630007,0), (1746360,2580952328107,0)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (24350029028325, 3474657515482, [
  (249480,20867535392857,1), (498960,13910384241907,0), (563135,17155664805401,0), (997920,24346110968332,0), (1496880,10431808666432,1), (1746360,3474657515482,0)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (24350029028325, 5949533418982, [
  (249480,23342411296357,0), (748440,9428108994457,0), (1107455,2911379049701,0), (1247400,19863835720882,1), (1496880,12906684569932,1), (1746360,5949533418982,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (24790753535625, 36025160551, [
  (2218775,3125221842968,1), (3919775,21164192889218,0), (4252500,15760632616801,1), (11574275,16110854647343,1), (13608000,16941144689926,0), (16159500,6974449874926,1),
  (17527775,1641416154218,0), (17860500,1407845514301,1), (23481275,17352025443593,1), (23814000,24500154802426,0), (28584275,22965290360468,1), (31135775,5831534105468,0),
  (32836775,5546904712343,0), (35721000,623948169301,0), (36571500,3768869660551,1), (40824000,9792747472426,0), (41341775,23525217035468,1), (42525000,2070425413051,0),
  (48478500,5761275412426,1), (50697275,11720096304218,1), (56650775,12340681702343,0), (62604275,26960907968,1), (66339000,665942669926,1), (69408275,12900608377343,1),
  (76545000,9302811631801,0), (82165775,24239123546093,0), (84199500,10660633818676,0), (85900500,10483323704926,0), (88119275,14081120450468,1), (91854000,7707020608051,1),
  (92371775,6363464446718,0), (93222275,7837938024218,0), (93555000,11841145891801,1), (95256000,11663835778051,1), (99175775,3069229175468,1), (103761000,5387990962426,1),
  (104278775,6526776393593,0), (105462000,6288539698051,1), (106830275,15261632523593,1), (107163000,3955511885551,0), (110565000,10068044754301,1), (118737275,3568497127343,1),
  (121621500,15382682111176,0), (124690775,11734094471093,1), (127242275,17235374052968,1), (130977000,16563194184301,1), (136930500,3008302593676,0), (137781000,22321106825551,1),
  (139999775,23184594974843,0), (141700775,8887800539843,1), (142884000,11010587990551,1), (145102775,12629977151093,0), (152757275,1109485812968,1), (153607775,5817535938593,0),
  (154791000,16236570290551,0), (158710775,24365107047968,0), (159043500,20104730403676,1), (160411775,10068312612968,0), (161595000,13371612136801,0), (169249500,13651575474301,1),
  (171468275,2289997886093,0), (175720775,5350930376093,0), (178272275,7618633409843,0), (179122775,11248824686093,1), (181156500,2709675033676,1), (182524775,14991001297343,0),
  (183708000,8910862959301,0), (184225775,20095666151093,1), (187110000,23646266623051,1), (191362500,14580120543676,1), (194764500,20692653412426,0), (196465500,36025160551,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (24790753535625, 201307219801, [
  (1028075,13032709596593,0), (1368275,22245369822593,0), (3069275,17649305031968,0), (4252500,7303043881051,0), (6471275,7379316601343,0), (8682575,15524383300343,0),
  (9533075,22388151124718,1), (9873275,12199352061968,0), (10376100,2568863843926,0), (13785575,4969765476593,1), (14125775,16338143401343,1), (14458500,15939912842926,1),
  (19731600,3749375917051,0), (23141075,17955398280968,0), (25182275,8559828674468,0), (26543075,15230421795968,0), (32489100,7808844310801,1), (33687275,8214540558218,1),
  (37592100,24522655559551,1), (38450075,15393733742843,0), (39973500,18669555383551,0), (40994100,5844434892676,0), (41852075,19135910354093,0), (44403575,22481472237218,1),
  (45254075,16410933869093,1), (45594275,9455711354468,0), (46097100,15013234195801,0), (49499100,15736472817676,1), (50349600,7024946965801,1), (54609575,4605813137843,1),
  (56650775,2755255476968,0), (57501275,996152506343,1), (58684500,21030579529801,0), (61406100,12339584322676,0), (61753775,22380685435718,0), (70591500,23022985281676,0),
  (71442000,16467177128551,1), (71612100,5886429393301,0), (72462600,13342786282051,1), (74844000,9645403804801,0), (75694500,4167454501051,0), (76212275,2176664579468,1),
  (76722575,8450642972843,0), (77395500,23391603676051,1), (77573075,21781563893468,1), (78246000,24380807468551,1), (80124575,2492089939718,1), (85227575,5949637157843,1),
  (86928575,9976443162218,1), (90330575,14796478622843,0), (90670775,296244162593,0), (91173600,15703810428301,1), (93222275,5797523744468,1), (93555000,12006427951051,0),
  (94405500,6528478647301,1), (94575600,13193472502051,1), (95256000,22607706331051,1), (95433575,9631155045968,1), (96106500,961874286676,0), (96624275,23551865397593,0),
  (101387075,19952470088468,0), (109034100,10608477685801,0), (112783775,6296791696343,0), (114484775,23257903893218,1), (115838100,15288531477676,0), (117036275,10435583035718,1),
  (119247575,2412766994093,0), (120941100,24457330780801,0), (124173000,4503410506051,1), (126391775,23421215840093,0), (129276000,21217221754801,0), (132848100,7048277243926,0),
  (133195775,24438415966343,0), (133698600,1570327940176,1), (134549100,17649555623926,1), (135399600,20794477115176,1), (139482000,3985478331676,1), (142033500,3719513161051,0),
  (142884000,6864434652301,0), (143904600,18830067697051,0), (143912075,18226029507218,0), (147136500,12888312464176,1), (151566575,13172691265343,1), (152409600,3931352086426,1),
  (152757275,2302648081343,0), (154968575,7214138232218,1), (157342500,24758757974176,0), (157520075,23494006307843,1), (159213600,15078558974551,1), (164146500,10037352477301,1),
  (165514775,5018292455093,1), (165847500,15249336610426,0), (166875575,11688885576593,1), (167215775,4733663061968,0), (167548500,7527014551051,0), (168916775,9838327915718,0),
  (169427075,23657318254718,1), (170277575,14353203338468,0), (170950500,10405970871676,0), (174530075,7713406184093,1), (176231075,24674518380968,0), (177754500,22631036609176,0),
  (178775100,23818081160176,0), (184225775,6198804528218,0), (185409000,3509540657926,0), (186777275,11700084110093,1), (187280100,18620095193926,1), (188981100,14131349682676,0),
  (193233600,21233086343926,1), (194431775,23892487458218,0), (194764500,4690052731051,0), (196465500,201307219801,0)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (24790753535625, 482307458551, [
  (1028075,2623257947843,0), (8505000,9296486534176,1), (17010000,9487794814801,0), (19561500,10299688493551,0), (22963500,7789350567301,1), (24664500,16234911248551,1),
  (25515000,7523385396676,1), (39300575,4303037972843,1), (45927000,14018534826676,0), (51030000,11330886786676,1), (52731000,19776447467926,1), (57161075,6164794167218,0),
  (58684500,20233720919176,1), (61236000,1644155309176,0), (62264075,9622341385343,1), (62937000,12245433689176,0), (68890500,7313412893551,0), (69068075,10639541511593,0),
  (70591500,2824667382301,0), (70769075,18977782913468,1), (73143000,16570867253551,1), (85227575,20330939044718,1), (86928575,17890591952843,0), (88452000,16052935079176,1),
  (92031575,3024538731593,0), (95433575,7844574192218,1), (97134575,14932853468,1), (104789075,20830206996593,0), (114817500,2526039822301,0), (115845575,1195444926593,1),
  (120948575,21898733734718,0), (126051575,15655551308468,1), (132678000,17910025217926,0), (135229500,21955495444801,1), (135407075,3850430577218,1), (138809075,18371195682218,0),
  (142884000,6067576041676,0), (145613075,23699831205968,0), (149015075,11274125076593,1), (149688000,19370500628551,0), (151389000,20271049364176,0), (151566575,11386110411593,1),
  (153267575,3556469072843,0), (156669575,6220786834718,0), (168576575,7461957630968,0), (170100000,22632073510426,1), (171128075,10807519514093,0), (176053500,4765746522301,0),
  (185409000,5946258595426,0), (186259500,6935462387926,0), (192390575,14255734620968,0), (194091575,8581810980968,0), (195792575,1830028491593,1), (196465500,482307458551,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (193367877577875, 54735992999, [
  (449735,9831566806132,1), (2695055,124010694518782,0), (4864860,108095200925399,0), (17289635,92703514339507,0), (20207880,121600259041949,0), (21704760,80471218414274,0),
  (33006875,118485898016557,1), (33679800,138174648548624,1), (34129535,175575461872882,0), (38544660,52847235903149,0), (49846775,7989967972057,1), (53214755,179258659541032,0),
  (55460075,100069909675807,0), (72224460,190967148458774,0), (84649235,37455549317257,1), (101039400,27678718504124,1), (102910500,24609387113999,0), (104407380,176848224064199,1),
  (117206375,146109880527682,1), (117879300,54735992999,0)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (193367877577875, 1639141841024, [
  (8240315,158011122004807,0), (28814940,31718589464249,1), (47533415,29099203619557,1), (58760015,19891209449182,1), (59882675,76980773305507,0), (62494740,169838502019874,0),
  (64365840,166769170629749,1), (75599915,102763156982557,0), (78967895,80663970973657,0), (81205740,139145188118624,0), (81213215,1475221108432,1), (82702620,98016147490949,0),
  (84199500,56887106863274,1), (96174540,114590536997624,1), (99542520,70392164979824,1), (109279715,75139174471432,1), (110402375,132228738327757,1), (112647695,53039988462532,1),
  (113014440,86966554486499,1), (117879300,1639141841024,0)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (193367877577875, 2478658569074, [
  (3103295,146364647164807,1), (16839900,168222553635824,0), (17697875,115057466985532,1), (32292455,83750286806257,1), (35176680,99469530497024,0), (47151720,157172960631374,0),
  (49022820,154103629241249,0), (49132355,166622234339632,1), (50519700,112974588613574,0), (51377675,87433484474407,1), (63991620,129548978120249,0), (64849595,192404618016682,1),
  (65972255,56126304295132,1), (68217575,170305432007782,1), (68856480,44221565474774,1), (81689495,81908687972182,0), (85696380,16597582963649,1), (98529395,164780635505557,1),
  (99652055,28502321784007,1), (102536280,182341478030399,1), (114511320,46677030586874,1), (117879300,2478658569074,1)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (193367877577875, 7862726833649, [
  (10077395,86014070353282,1), (12322715,6825320488057,0), (13846140,62496825577874,1), (29162615,89697268021432,0), (43757195,58390087842157,1), (45654840,10318191945749,1),
  (57229115,163361221384432,1), (75191675,109954855196257,1), (79334640,148438104501374,0), (81205740,145368773111249,0), (96522215,34449302999182,0), (98045640,117744790600124,1),
  (99542520,76615749972449,1), (101039400,35486709344774,1), (107748815,25241308828807,1), (108871475,82330872685132,0), (116382420,48991767461324,1), (117879300,7862726833649,1)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (193367877577875, 8122346168624, [
  (19833660,91608159980024,1), (20419475,135518867470057,0), (21542135,192608431326382,1), (36673560,63984177468899,1), (38382035,82112501281882,1), (42872675,117102879129307,0),
  (50519700,118618276213124,1), (72061835,54488518770757,1), (82328400,66439642580999,0), (84199500,63370311190874,0), (93392375,172350844151557,1), (104033160,146856125002274,1),
  (110232275,61854914107057,0), (117879300,8122346168624,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (193367877577875, 9214203184874, [
  (1496880,161453040135074,0), (12764975,18144238223182,0), (14968800,178027429641749,0), (16132955,189412929792157,0), (35218175,193096127460307,0), (36673560,65076034485149,1),
  (46444775,183888133289932,1), (47567435,47609819568382,0), (48648600,122779464619499,1), (50519700,119710133229374,1), (52016580,78581092601699,0), (52058075,82600197415807,0),
  (63284675,73392203245432,0), (65488500,95155482108374,1), (67359600,92086150718249,1), (68897975,165472144949182,0), (70353360,9828069462899,0), (85737875,54976214904682,0),
  (99168300,39907517086124,0), (101039400,36838185695999,0), (113804375,128640168267682,0), (114927035,185729732124007,1), (117172355,106540982258782,0), (117879300,9214203184874,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (193367877577875, 10995143295824, [
  (21984395,23931080409307,0), (23107055,81020644265632,0), (30311820,193313427869249,1), (35176680,107986015223774,0), (39946955,163892591799007,0), (42192275,84703841933782,1),
  (50519700,121491073340324,0), (52016580,80362032712649,0), (56786855,53396661754507,0), (59032175,167575789467157,0), (65862720,134996131456874,0), (67359600,93867090829199,0),
  (68856480,52738050201524,0), (75872075,57079859422657,0), (89343995,162050992964932,0), (92711975,139951806956032,0), (94957295,60763057090807,1), (101039400,38619125806949,0),
  (102536280,190857962757149,1), (107306555,108644626776757,0), (111797195,143635004624182,1), (114511320,55193515313624,0), (116382420,52124183923499,1), (117879300,10995143295824,1)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (193367877577875, 11507102918999, [
  (1496880,163745939869199,0), (8478455,110471667517282,1), (18336780,136121957358074,1), (25318355,193343615050657,0), (35176680,108497974846949,1), (36673560,67368934219274,0),
  (39912935,162036434871382,0), (42158255,82847685006157,0), (44403575,3658935140932,1), (48648600,125072364353624,0), (50519700,122003032963499,1), (68856480,53250009824699,0),
  (70353360,12120969197024,1), (72470075,77322888503932,0), (84199500,66755067941249,0), (89309975,160194836037307,0), (90432635,23916522315757,1), (92677955,138095650028407,1),
  (94923275,58906900163182,1), (111763175,141778847696557,0), (116008200,14576434309124,0), (117879300,11507102918999,0)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (193367877577875, 22971601589624, [
  (18336780,147586456028699,0), (34197575,60945033260182,1), (35320235,118034597116507,1), (37565555,38845847251282,1), (52016580,92338491006449,0), (56650775,42529044919432,1),
  (65488500,108912880513124,0), (67359600,105843549122999,0), (69000035,90410614605382,1), (70353360,23585467867649,0), (73490675,125400992452807,1), (84717275,116192998282432,1),
  (85696380,37090525984199,0), (87193260,189329362934399,0), (88085255,94093812273532,0), (99168300,53664915490874,0), (104925155,176965759806907,1), (117879300,22971601589624,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (193367877577875, 23954272904249, [
  (2993760,135064069226774,1), (16839900,189698167970999,1), (20011235,189551231680882,1), (24501875,31173731950432,0), (36851135,79055301636382,1), (41341775,114045679483807,0),
  (50519700,134450202948749,1), (52016580,93321162321074,1), (53513460,52192121693399,1), (53691035,161927249169757,1), (69408275,187709632846807,0), (70353360,24568139182274,0),
  (70530935,51431319125257,0), (82328400,82271569316624,0), (104033160,162688051737899,1), (106456055,137986464326782,0), (108701375,58797714461557,1), (117879300,23954272904249,0)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (193367877577875, 28792412660699, [
  (1496880,181031249610899,1), (10043375,149014220190907,0), (12288695,69825470325682,1), (40355195,143489423688682,1), (43723175,121390237679782,1), (58317755,90083057500507,0),
  (62808395,125073435347932,0), (67359600,111664360194074,1), (68856480,70535319566399,0), (75157655,172955005033882,0), (82702620,125169418310624,1), (101039400,56416395171824,1),
  (111082775,66142272657532,1), (114511320,72990784678499,0), (116382420,69921453288374,0), (117879300,28792412660699,0)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (223116781820625, 15433433023889, [
  (81995675,164150274740077,1), (98835575,159900431276827,0), (248523575,171705552008077,0), (332723075,150456334691827,1), (392931000,188968707773264,0), (688232075,11155910063077,0),
  (753720575,44210248110577,0), (772431575,213023474567452,0), (841662275,145970388813952,1), (1006319075,203579377982452,0), (1025030075,149275822618702,1), (1176589175,111027231449452,0),
  (1361828075,64278953353702,1), (1375258500,65014940095139,1), (1530227075,21780518721202,1), (1614426575,531301404952,1), (1767856775,135345780155827,1), (1768189500,15433433023889,1)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (223116781820625, 21606624615764, [
  (97304675,44759909463202,0), (392931000,195141899365139,1), (450942575,178629978555577,1), (703541075,114882326606827,1), (855100175,76633735437577,1), (856971275,26580023537077,0),
  (1193769275,164699936092702,0), (1274226575,20441360756827,0), (1375258500,71188131687014,0), (1377137075,168005369897452,0), (1545536075,125506935264952,0), (1695224075,137312055996202,0),
  (1768189500,21606624615764,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (223116781820625, 26897931694514, [
  (74341175,151089985045702,1), (392931000,200433206443889,0), (409268075,116146827681202,1), (427979075,61843272317452,0), (493467575,94897610364952,0), (746066075,31149958416202,1),
  (749808275,154159316435827,1), (998664575,190519088288077,1), (1337333675,55468507122577,1), (1339204775,5414795222077,0), (1375258500,76479438765764,0), (1589932175,214837636994452,0),
  (1591803275,164783925093952,1), (1690971575,189338576214952,1), (1758331175,172339202361952,1), (1768189500,26897931694514,1)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (223116781820625, 29739559570139, [
  (392931000,203274834319514,0), (461488775,194684009538952,1), (543817175,371722302577,0), (644856575,197989443343702,0), (785862000,153693327248264,1), (882486275,88437922957702,0),
  (966685775,67188705641452,1), (981654575,112992574078702,0), (1303483775,205308618197077,0), (1470011675,212863895465077,0), (1720739075,199169955416827,1), (1739450075,144866400053077,1),
  (1768189500,29739559570139,1)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (223116781820625, 31503328596389, [
  (132005075,186314972169952,0), (367763675,126817163684452,1), (392931000,205038603345764,1), (536162675,84318729051952,1), (618491075,113123223636202,1), (702690575,91874006319952,0),
  (706432775,214883364339577,1), (785862000,155457096274514,0), (874831775,172384929707077,1), (957160175,201189424291327,0), (959031275,151135712390827,1), (1209758675,137441772342577,1),
  (1563396575,48195059614327,1), (1630756175,31195685761327,1), (1632627275,204258755681452,1), (1768189500,31503328596389,0)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (223116781820625, 34148982135764, [
  (59712575,52189203229327,0), (231853775,132700126616452,1), (316053275,111450909300202,1), (331022075,157254777737452,0), (392931000,207684256885139,0), (785862000,158102749813889,0),
  (901707575,62813811887452,1), (1073848775,143324735274577,0), (1743702575,73438420545577,0), (1768189500,34148982135764,1)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (223116781820625, 43653737443889, [
  (126051575,1543835475577,0), (382392275,60805541546452,1), (392931000,217189012193264,1), (633119675,47111601498202,0), (717319175,25862384181952,1), (885718175,206480731370077,0),
  (971788775,135177802153327,1), (1055988275,113928584837077,0), (1375258500,93235244515139,1), (1557443075,86540704740577,1), (1576154075,32237149376827,1), (1768189500,43653737443889,1)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (223116781820625, 79615028145764, [
  (12084575,80866781100577,1), (79444175,63867407247577,1), (247843175,21368972615077,1), (249714275,194432042535202,0), (433082075,197737476339952,1), (502312775,130684390586452,0),
  (517281575,176488259023702,0), (582770075,209542597071202,0), (923310275,24438304005202,0), (982327500,178778042288264,1), (1022478575,48992955126202,0), (1344307775,141308999244577,0),
  (1375258500,129196535217014,1), (1510835675,148864276512577,0), (1768189500,79615028145764,1)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (223116781820625, 102544025487014, [
  (64135175,37746827858827,1), (417773075,171616896951202,0), (655402775,62065376565202,1), (820059575,119674365733702,1), (823801775,19566941932702,0), (906130175,48371436516952,0),
  (982327500,201707039629514,1), (1325256575,215295843656827,0), (1343967575,160992288293077,1), (1375258500,152125532558264,0), (1579726175,101494479807577,0), (1768189500,102544025487014,0)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (223116781820625, 106071563539514, [
  (471694775,49341042875827,0), (655062575,52646476680577,1), (720551075,85700814728077,0), (892692275,166211738115202,0), (976891775,144962520798952,0), (982327500,205234577682014,0),
  (1061091275,123713303482702,0), (1145290775,102464086166452,0), (1311818675,110019363434452,1), (1375258500,155653070610764,0), (1478346575,117574640702452,1), (1482088775,17467216901452,0),
  (1562546075,96325423386202,1), (1566288275,219334781405827,1), (1768189500,106071563539514,1)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (223116781820625, 123709253802014, [
  (54609575,103842438998077,0), (140680175,32539509781327,0), (479349275,120605710436452,0), (559806575,199463916921202,0), (578517575,145160361557452,0), (982327500,222872267944514,0),
  (1375258500,173290760873264,1), (1489743275,88731884462077,0), (1504712075,134535752899327,1), (1570200575,167590090946827,1), (1740470675,75037944413827,0), (1768189500,123709253802014,0)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (322279795963125, 1774045726168, [
  (177575,299551948182299,0), (1028075,82515036841049,1), (1538375,140055901597424,0), (2551500,220509401314918,0), (3402000,195336031218043,0), (5103000,215050116233668,1),
  (6293700,106944139880293,0), (7654500,41444850649918,0), (15146375,72421425313049,1), (18888575,176778692577299,0), (19398875,304380382543049,0), (19561500,263516436010543,0),
  (21099875,262647181033049,0), (26543075,101076606117299,1), (27556200,178218139552168,1), (30107700,4612873968418,1), (30455375,201260553230549,0), (32496575,25071226041674,1),
  (33006875,110636420881799,1), (35721000,317684675761168,0), (37422000,155240615232418,0), (38109875,181607126938049,0), (38960375,216789186350549,1), (43375500,105136509931168,1),
  (44403575,41206446392924,0), (44566200,235237339289668,1), (45076500,194911420156168,0), (45764375,147941535603674,1), (48656075,301189733706674,0), (49166375,78487297625549,0),
  (50357075,161371376903549,0), (55622700,132178168700293,1), (56473200,191077788854668,0), (57671375,94015930745549,0), (58011575,239803105904174,1), (58684500,128429459611168,1),
  (59372375,136355719486799,0), (62426700,14864198176543,1), (62937000,128672094503668,0), (63624875,74059210837424,0), (65828700,68304533249668,0), (69741000,235552764649918,1),
  (70769075,136986570207299,1), (71442000,59096539079293,0), (73830875,286061448159299,0), (74681375,195134022194924,1), (77395500,205162744364293,0), (79096500,112779509044918,0),
  (80797500,258603079437418,0), (81988200,66424112832793,1), (82838700,321494043573418,1), (83689200,86138197848418,1), (84887375,196953783888674,0), (86078075,55643222496674,0),
  (91343700,265930653190918,1), (92541875,163288192554299,0), (93732575,7965466120424,1), (96446700,72853937484043,0), (96957000,256722659020543,0), (98147700,134604517625293,0),
  (98998200,263564962989043,1), (99345875,164501367016799,0), (100699200,143157397585918,1), (101897375,101901564751799,0), (102400200,162871482601543,0), (108864000,212563108585543,0),
  (110054700,20384141980918,1), (112953875,12793900481174,0), (114307200,188772757375918,1), (116355875,27412652754299,0), (117546575,152333227157924,1), (120260700,152680817116543,0),
  (121799075,146085378676049,1), (123500075,132376507249799,1), (124350575,83485576411049,0), (125201075,314837946409799,0), (126214200,88564546773418,1), (126902075,90946599355424,0),
  (129453575,70383292216049,1), (130126500,17605972461793,1), (134216375,289822288993049,1), (135066875,226919193112424,1), (135569700,288071087131543,0), (136930500,166523137733668,0),
  (138468875,227525780343674,0), (142211075,9603251644799,1), (142884000,312589343018668,0), (144074700,302568521958418,0), (145435500,307130057937418,0), (145775700,294258276890293,1),
  (146286000,43749882128668,0), (147314075,10513132491674,1), (151566575,270496419805424,1), (155981700,76250825979043,0), (159731375,28140557431799,1), (160744500,162277027114918,1),
  (162282875,105662405585549,0), (162623075,69291435199799,1), (163296000,296939392452418,0), (165174575,90764623186049,1), (173842200,248218306038418,0), (177591875,164440708293674,1),
  (178605000,110049866504293,0), (179633075,86336536397924,0), (180483575,37445605559174,1), (183035075,44906628503549,0), (183708000,197216451634918,0), (190852200,10982039896543,1),
  (191540075,270617737251674,1), (194764500,164218106254918,1), (195792575,138260403392924,0), (196465500,1774045726168,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (322279795963125, 3964499616793, [
  (850500,202985770189918,0), (24842075,114819176834174,0), (27393575,94255869694799,1), (28917000,156945799338043,0), (31468500,53401358963668,1), (34870500,106841694036793,1),
  (35721000,53643993856168,0), (35898575,95772337772924,1), (48656075,91040957369174,1), (52731000,124675358635543,0), (53759075,176023828467299,0), (55460075,232375782250424,1),
  (58011575,29654329566674,1), (68040000,302102123776168,1), (69068075,122704810840424,1), (69741000,181694558373043,0), (73143000,207110563362418,1), (74844000,310897638629293,1),
  (75872075,123917985302924,0), (78423575,61318183037924,1), (85900500,249874963165543,1), (86928575,48822486074174,0), (91181075,252757113220424,0), (93732575,162132980871674,1),
  (96284075,309715654234799,1), (106490075,199438095593549,1), (111593075,186335811398549,1), (118219500,232101957289918,1), (122649575,139264642253549,1), (134556575,15278212186049,1),
  (135407075,246630582184799,0), (141183000,295065711893668,0), (142033500,157795021461793,1), (143061575,2782515222299,0), (144585000,166347901422418,1), (146286000,186061986438043,0),
  (147136500,244961606592418,0), (151566575,60347643467924,0), (156492000,122188350987418,0), (159043500,172777726073668,1), (161595000,41208955615543,0), (171128075,140902427777924,1),
  (173679575,64290460471049,0), (174352500,140022015586168,1), (175203000,198921635740543,1), (176231075,141812308624799,0), (176904000,288696545965543,1), (177932075,254212922575424,1),
  (182857500,252604605706168,1), (183035075,2903832668549,0), (187287575,192826294772924,1), (194764500,222457220313043,0), (195615000,43150034755543,1), (196465500,3964499616793,0)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (322279795963125, 6717057675043, [
  (850500,93641007913168,1), (10723775,53255964748799,0), (12757500,119542282687543,0), (15826775,54165845595674,0), (18711000,83450342428168,1), (21262500,176076212640043,0),
  (28584275,49434465191924,1), (30285275,203871574268174,0), (32319000,157090032301918,1), (34537775,253672385953799,0), (36238775,43793203941299,0), (38272500,247107577419418,1),
  (41341775,114763909997549,1), (41674500,34316776696918,0), (42192275,149945969410049,0), (43042775,73030708487549,0), (45594275,304686372101924,1), (49846775,312450688661924,0),
  (51030000,233823317055043,1), (52398275,11644080685049,1), (53581500,102254546596918,0), (58351775,19711690860674,0), (60052775,314270450355674,0), (60385500,111050061450043,1),
  (66339000,201067606567543,0), (69408275,252883822553174,1), (70258775,288065881965674,0), (70591500,187298076418168,1), (72810275,267502574826299,1), (83349000,258086806305043,0),
  (83866775,220431405681299,1), (92704500,135313550700043,1), (96106500,160729555689418,0), (96624275,5517549649424,1), (105979775,266410717810049,1), (106312500,180928910490043,0),
  (107163000,141743375351293,1), (113634275,22562650847549,1), (113967000,290660540623168,0), (117036275,303412538916299,0), (120438275,135873145645049,0), (120771000,89273579848168,1),
  (121288775,297164690434424,1), (121621500,22063714625668,1), (125874000,218476660104418,1), (131494775,18741151290674,1), (133528500,314196125195668,0), (140850275,279634319451299,1),
  (143401775,20864206600049,0), (144252275,84070596096299,0), (146286000,34680729035668,1), (151389000,121847314166293,0), (154791000,49178163862543,1), (157009775,37302720566924,0),
  (157342500,267913519451293,1), (161262275,311298172922549,0), (163813775,318759195866924,1), (167215775,151219802595674,1), (167548500,119966893749418,0), (174019775,180457307141924,0),
  (175203000,117601203547543,0), (176053500,22367008241293,0), (176571275,89833174793174,1), (177754500,252263568885043,0), (182007000,126396718400668,0), (184558500,317107743905668,1),
  (185409000,221873548599418,0), (185926775,28446546990674,1), (193063500,65374042936918,1), (194764500,99100292994418,0), (195282275,289339715151299,0), (196465500,6717057675043,0)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (580103632733625, 43495341751, [
  (4592700,11180436907501,1), (7654500,27012363643126,0), (9355500,346877942425876,0), (10349555,99041332359218,0), (10893875,414423018328568,0), (14397935,367038850172243,0),
  (14636075,445116332229818,0), (15486575,518586177678818,1), (17017475,40461990262943,0), (17282160,474460221600226,1), (17697875,295968663810068,0), (20079275,294864675049193,1),
  (21610175,295956532065443,0), (23405760,354792692619226,0), (23583335,424033786420493,1), (24936660,450985295750851,1), (27862380,126458700683176,1), (29529360,134237575336726,0),
  (31475975,3132612051818,0), (31782155,442211992566593,1), (35830535,180549671796743,0), (41640480,386866599058801,1), (43171380,205618334361301,1), (43723175,390195924312443,1),
  (44573675,110559210706193,1), (44702280,402698525794426,0), (45927000,136634808074626,0), (46097100,57645018821251,0), (46546835,541299229965743,1), (49166375,214722370056443,0),
  (49608635,291263973244493,0), (52220700,518081122573876,1), (54201335,244095750142493,1), (55732235,522628474987868,1), (55970375,575484059970068,1), (56813400,251777196310501,0),
  (57263135,120169978798118,0), (57807455,258998385239843,1), (60563075,528315836868068,1), (61542180,98834718172051,1), (61855835,426108314751368,1), (63931055,439919092832468,0),
  (70598975,129120779982443,0), (77164835,260473605386243,1), (78382080,375074543283301,0), (78933875,364864841535443,1), (79784375,514000378210568,0), (81315275,237651367397693,0),
  (81995675,417492349718693,0), (82838700,121518654271876,0), (83288435,567503798355743,0), (84369600,318598845705001,0), (87881135,520335575253743,0), (88119275,43531321653068,1),
  (88425455,179947937263343,0), (89650175,271620252347693,1), (90500675,193758715344443,0), (94004735,398593517941868,0), (94549055,209537262403718,0), (100128335,125520078177743,0),
  (101039400,497275180542001,0), (103190135,152925689285618,1), (105632100,508412122107751,0), (105938280,214899118999426,1), (107333100,500393038910626,1), (107605260,575784552708226,1),
  (108327155,93254490173093,1), (108871475,30307720011818,0), (111925800,158423421421126,1), (113456700,2397053799001,1), (113728860,355229435425726,1), (116518500,93894671760751,1),
  (116968235,263639990733368,1), (117206375,240829884489443,1), (117512555,150249426421343,0), (118499135,289953744824993,1), (120574355,152433140453843,0), (121383360,483085892028601,0),
  (121560935,216471767631368,1), (124445160,271920745085851,0), (125976060,368113348217476,1), (128595600,488431138710376,1), (129037860,5616818822476,1), (132515375,251748454651943,0),
  (134896775,427197745418693,0), (137951100,255161953060876,0), (138945155,14204042196593,0), (139754160,376302275839351,0), (141285060,548160570197101,0), (144082175,484192681666943,0),
  (144524435,232849622875118,1), (145435500,184567331088001,1), (145613075,359175053306318,0), (145741680,319826578261051,1), (146055335,536604244795868,1), (149355275,389868367207568,1),
  (155785055,152323954752218,1), (156457980,463514961599551,1), (157682700,575779700010376,1), (157852800,168905248777126,0), (158124960,244296762574726,1), (158302535,368785821398243,0),
  (158846855,507614227839968,1), (160071575,271401880944443,0), (160377755,155599525800968,1), (165337200,98310626804251,0), (168399000,442027215519751,0), (168841260,60100483933351,0),
  (171766980,265233727448551,0), (174522600,271915892388001,0), (175380575,408429936483818,0), (179557560,254232661422601,0), (180816300,527252721510376,1), (180952380,464060890107676,1),
  (184150260,492366676666726,0), (185238900,138163407897376,0), (185416475,261453850351943,1), (187212060,28982558970226,0), (187933955,124809157942718,1), (188606880,541473552559801,1),
  (190001700,372973325114251,0), (190995755,101770974899843,0), (192526655,203750420217593,0), (192893400,165132276198751,0), (194866560,182060912648476,1), (202384980,473996788955551,0),
  (203779800,103721384907001,0), (203787275,47559060868568,0), (204051960,305222384081476,1), (204467675,328287631491068,0), (204773855,262929070498343,1), (206671500,425540174574376,0),
  (207529475,78252374769818,1), (210039480,248746686503176,1), (211434300,181134047359126,0), (211441775,456568699155818,0), (212122175,31084151667818,0), (214503575,458752413188318,0),
  (214945835,182187457321118,0), (216714875,362244384696443,0), (220891860,1358576459101,1), (221307575,466407544046693,1), (221613755,401048983053968,0), (221980500,429034117026376,1),
  (223953660,17190503194726,0), (225042300,520531734988126,0), (228723935,343345552919618,1), (233139060,266461460004601,0), (235758600,386779250497501,1), (235936175,95709955285193,0),
  (236064780,446372806444426,1), (236200860,4852518911101,1), (238453655,539168895609593,1), (240521400,41485534980751,0), (240528875,351204497087693,0), (240657480,104403188954926,1),
  (241882200,216667927365751,0), (242324460,465288622663726,0), (242502035,479281751442743,1), (242740175,380805953972693,1), (243583200,435645917847001,1), (244577255,266095455845468,1),
  (245250180,39874439294551,1), (246917160,198984696400351,1), (248863775,183398205434693,0), (249706800,164647006413751,0), (250156535,560406727750118,1), (250700855,497459957588843,1),
  (254571660,553838226681601,0), (254749235,235797636818993,1), (259341935,37298031264743,0), (260872835,492384035637743,0), (261783900,281742605534251,1), (266376600,15438679270876,1),
  (266682780,201141720594676,1), (267907500,61187488251751,1), (268213680,70337250047926,0), (270058235,372825692358368,0), (270602555,108103745594093,0), (270969300,253572694515001,0),
  (271275480,464497632914176,1), (271827275,300663648979943,0), (272677775,46248832449068,1), (274473360,265806345794851,1), (274650935,577876440010118,1), (275732100,362273126355001,1),
  (276181835,175417943820368,0), (277270475,251299580100818,1), (280324800,20303508865501,1), (285605375,461821744578443,1), (286278300,55291460364001,1), (286584480,114885016310926,1),
  (287442455,246223658149718,0), (288115380,160633825291801,1), (288667175,438783561535568,0), (289782360,344965979472976,0), (291313260,542046170906101,1), (291490835,135892719832118,0),
  (293021735,313537856375993,0), (300498660,211213494982351,0), (302029560,105630921510976,0), (303118200,331531285475251,1), (303288300,429094775749501,0), (303976175,323592646321193,1),
  (306799835,575583540275993,1), (307888475,323580514576568,1), (308568875,326868217369943,0), (311078880,165874738969801,0), (311214960,506233260773101,0), (312473700,98262099825751,0),
  (317516135,532782745238993,1), (317754275,30756594562943,0), (318869460,381870746622226,1), (324550800,38804419418626,1), (328232435,464760053126618,1), (330674400,322687243643626,1),
  (332205300,191882773096876,0), (333913775,569139157531193,1), (334042380,145893755572426,1), (334900355,27852254899718,1), (335267100,5939523229501,1), (337104180,363500858911051,1),
  (338499000,573329087596126,0), (338635080,409249667891926,0), (340717775,375019111786568,0), (341560800,538717220181001,1), (342554855,184642922433218,1), (343363860,382416675130351,0),
  (344622600,352773970313626,0), (344894760,478609278261976,1), (345616655,514711298445593,1), (346153500,70638117314626,0), (346160975,401320734133568,0), (346425660,347804807715226,1),
  (347691875,276303105772943,1), (350209355,467543075343593,0), (352413180,291329110136926,0), (353637900,43495341751,1)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (580103632733625, 5885769201184, [
  (8607060,445414024267084,1), (34980035,102475171005962,1), (50519700,88757716734559,0), (67537175,303209443920137,0), (118056875,54593601320012,0), (134719200,226877629290184,0),
  (136019435,185347118539337,1), (168399000,282125594312434,0), (168576575,386081391453512,1), (177557855,161406333696362,1), (186539135,516834908672837,1), (202078800,337373559334684,1),
  (219096275,137465548853387,0), (235758600,392621524356934,0), (240997680,130500623640259,1), (296756460,531355303190584,1), (313596360,558979285701709,0), (319958100,530741436912559,0),
  (347276160,34123617990334,0), (349324835,360299007776462,1), (353637900,5885769201184,1)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (580103632733625, 6335183794012, [
  (850500,490294740374512,1), (3061800,63766862848762,1), (4464095,377206203046391,1), (4600175,409563992310191,0), (5858915,406210778095841,1), (6123600,95976644828137,1),
  (6131075,16932209266691,0), (7389815,114466583353841,1), (12118595,482242848009641,1), (16397640,392381855855062,0), (16575215,179978004328841,1), (17384220,94212689159662,1),
  (21167915,464952685570091,0), (22521240,381135728587687,1), (22963500,537960365006137,1), (23507820,385629326796787,0), (23814000,492260083003762,1), (24501875,21845565839816,0),
  (25344900,520975922531137,0), (25760615,422042704831466,1), (27291515,483405069144716,0), (27733775,386792707649066,1), (28644840,218558218868062,0), (28958495,123131075365016,1),
  (29087100,425826649437262,1), (29937600,405348264510262,1), (31162320,125658171227662,0), (31884215,465716985481466,0), (35218175,98275556977316,0), (39538715,268090865540216,0),
  (39674795,224782963577891,0), (40892040,574394420463937,1), (48860195,441625767005141,0), (50391095,23772086886266,0), (50519700,172079078860762,1), (51785915,229329941463341,0),
  (52050600,74685433011262,1), (54670140,530174211305812,0), (54983795,460078150579766,1), (56201040,104895903476437,1), (56378615,489082725629216,0), (56820875,442914158284316,1),
  (57909515,197338530887216,1), (60793740,266709113284687,0), (61243475,359556940965941,1), (61413575,248672795093441,0), (62086500,503942953077637,0), (62638295,565114795543016,0),
  (65148300,31714793549512,0), (66373020,130353156397537,1), (67903920,259956584226412,0), (75191675,145164749952941,1), (77633640,128589200729062,1), (78253475,469664655182441,0),
  (78620220,385301769691912,1), (80873015,310673289173966,1), (84199500,475942886483137,1), (87132695,260595873710891,1), (87805620,431487321479287,0), (88111800,210233415706387,1),
  (88349940,253934386194562,0), (88527515,188712860458841,0), (88799675,354316027287941,1), (92398320,139306383930787,1), (93256295,304270154360891,0), (96004440,246182201379187,1),
  (99686075,471193255005191,0), (102577775,402139364599691,1), (103114620,239429672320912,1), (103972595,481587733799891,1), (106898315,571954673162591,0), (107034395,528646771200266,0),
  (111933275,331544742626816,1), (113830920,263887269484912,1), (114688895,431908239560516,0), (116219795,165385941893891,0), (116355875,298631319459191,0), (120260700,384493795499887,0),
  (120498840,75088206932812,1), (121791600,514097223328762,1), (122029740,557798193816937,0), (125533800,418947950234887,1), (125711375,228036697486316,1), (128595600,148494967309762,1),
  (130977000,156732421910137,0), (132201720,457145961361162,0), (135985415,174081976441091,0), (139311900,450393432302887,0), (139489475,301081931873441,0), (140400540,574503606165562,0),
  (141931440,325778577863812,1), (145613075,193424830071191,1), (147816900,18612509354512,1), (148055040,465863833048687,1), (148504775,99149042590316,0), (151559100,503566868994262,0),
  (154356215,178995333014216,1), (158227020,440877291819037,1), (158533200,547508048026012,1), (159221075,49469548350941,1), (160302240,468593475589312,1), (163364040,273806183890312,1),
  (163806300,481074614459512,1), (163813775,233556641290691,0), (164656800,460596229532512,1), (166868100,160177837383637,1), (166875575,381503266992566,1), (167412420,461840946531037,0),
  (171468275,363815183329316,1), (173169275,162962019317816,0), (174257915,295714848051341,1), (177591875,3939110773316,1), (178850615,151917279011216,1), (180203940,135686271334687,1),
  (184796640,171389995766062,1), (184974215,69482074284341,0), (185416475,199866786467066,0), (188036015,40875420458591,0), (188845020,182871478879162,0), (189702995,487702133090891,1),
  (191233895,473398806178016,1), (191906820,164637466707787,1), (192628715,224962513398341,1), (192893400,446571932746012,1), (194968620,95959660385662,0), (199561320,484769943872287,0),
  (200283215,355221055436966,1), (202929300,573166687907887,0), (203167440,339426790566937,0), (205148075,225695270773691,1), (206542895,128590360446266,0), (211264200,564164933396137,1),
  (212114700,114914298187762,1), (215728295,17548501893641,1), (216707400,528946478749762,1), (216945540,522203655087187,0), (217565375,277825377427316,1), (221980500,8518897826512,1),
  (222158075,537578161593191,0), (222524820,486735286501537,1), (224600040,464007676121062,1), (224777615,378586795584716,0), (225586620,468501274330162,1), (228648420,399823468008037,1),
  (228954600,556898018365762,1), (229642475,249061010921441,0), (229812575,138176865048941,1), (235078200,545651891098387,0), (235316340,337133890832812,1), (237296975,429763347110816,0),
  (240351300,201777589702762,1), (240528875,466825826940191,1), (241617515,19475022940091,1), (244501740,358097545544812,0), (244815395,552885996961016,0), (248856300,350100299488012,0),
  (249544175,264892937657066,1), (251611920,351345016486537,1), (252776075,503730594089441,0), (253687140,505170685633687,0), (254000795,63515682277766,0), (255218040,130336171955062,1),
  (257191200,63657677147137,0), (258041700,244954468823137,1), (259266420,192261449218912,0), (259810740,519146455441687,1), (260797320,498418156575412,0), (261655295,193774224316391,1),
  (261961475,241357353084566,0), (263050115,96669313988966,0), (263859120,26189997047287,1), (264581015,82365987076091,0), (266376600,185508920160637,0), (267227100,114586741082887,1),
  (267642815,78981230325716,1), (267778895,414001784494016,0), (267907500,491665627517137,0), (268085075,360697324960691,0), (268996140,60894065721562,1), (269445875,532943835146441,1),
  (269615975,144618821444816,1), (270704615,201705958952216,1), (272500200,174262792893262,1), (273766415,299208790503341,0), (274038575,464811957332441,0), (274881600,106834556267512,1),
  (276964295,176850440564516,0), (278181540,81857720433562,1), (278359115,256298809764716,0), (280154700,65623019776387,0), (280699020,468173717225287,0), (281005200,448694988055387,0),
  (281420915,303357847165091,1), (281863175,458964456423191,0), (282536100,73860474376762,0), (283760820,374274013827787,0), (286013615,235225969351091,1), (287816675,512635294644191,1),
  (290606315,520200650592341,1), (291959640,491631658632187,0), (298525500,536322579481762,1), (299376000,515844194554762,1), (300063875,347764885190441,0), (301145040,411707725042687,1),
  (304826675,320080243956191,1), (307030500,154985450684137,1), (308561400,410698363889887,0), (308799540,353511746076562,1), (313841975,193813045899191,1), (314012075,82928900026691,1),
  (317073875,256097422803941,1), (318427200,77305889850262,1), (318434675,50015476859066,0), (318604775,443569272494066,0), (319965575,35712149946191,0), (322033320,184181707298662,0),
  (326259275,498162123306566,1), (327347915,252586495909466,1), (333293940,106752060404062,0), (334586700,142210723594012,0), (335138495,137761959382766,0), (336975575,448482629067191,1),
  (338064215,505569766574591,0), (338200295,8267717255516,0), (338506475,181960331400566,0), (340710300,458849258306512,1), (340948440,502550228794687,0), (341390700,533265379836262,0),
  (342479340,77271920965312,1), (344323895,480714248186891,1), (345990875,473546813462441,1), (346160975,186109388062316,1), (350311415,365921254196216,0), (350576100,75012990116137,1),
  (351664740,577451620109437,1), (351978395,358753819471766,1), (352114475,491999197037066,1), (353637900,6335183794012,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (580103632733625, 10757877842584, [
  (517775,515888632592087,0), (31808700,449672266630459,0), (39810875,258064795821587,0), (48648600,477296249141584,1), (78960420,410998691114884,0), (81349295,234124010978612,1),
  (152076875,350144737525337,1), (202078800,342245667976084,0), (208440540,314007819186934,0), (223927115,293055173669012,1), (232908395,68380115911862,1), (275800140,424503749231434,0),
  (283428095,399867906045362,0), (324966515,375927121202387,0), (331558920,245254796048134,1), (342929075,506680638421712,1), (348398820,272878778559259,1), (353637900,10757877842584,0)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (580103632733625, 12327725597059, [
  (5892935,421188234049337,1), (10478160,68189556897334,1), (16839900,39951708108184,0), (17119535,430396228219712,1), (38450075,41818874229887,0), (44157960,123437521919584,0),
  (47431355,397247449206362,0), (59126760,534727928196334,1), (88969775,373306664363387,1), (89438580,468430370169634,0), (97951055,148631606606237,1), (139489475,124690821763262,1),
  (168678635,264652333152962,0), (173638080,26446649991634,0), (257837580,164566562547259,1), (269438400,454311445775059,1), (278045460,313736068107334,1), (291048575,539050559430137,1),
  (300029855,314375501672987,0), (303118200,509559410797309,1), (309011135,89700443915837,1), (325197180,275062492591759,0), (342037080,302686475102884,1), (350549555,65759659072862,1),
  (353637900,12327725597059,1)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (580103632733625, 29688252155434, [
  (10478160,85550083455709,1), (33679800,84936217177684,0), (65802155,378576694228487,0), (145197360,306541943544709,1), (175822835,236773584004712,0), (177006060,165352699598959,0),
  (240997680,154303106594509,0), (258899675,188892014318762,0), (267880955,544320589295237,0), (269438400,471671972333434,0), (308357280,264799036639009,1), (309419375,520379804452262,0),
  (318400655,295704746695112,0), (327381935,71029688937962,0), (338608535,80237683108337,1), (342037080,320047001661259,0), (353637900,29688252155434,0)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (580103632733625, 29722221040384, [
  (25556495,9063163742387,1), (53887680,234139691622709,1), (54745655,149024675132087,0), (62120520,402339051801559,0), (85057475,115875896118737,0), (104407380,317011639156084,1),
  (105265355,480512465265587,0), (135577175,447363686252237,1), (144558455,222688628495087,0), (151559100,278338063640509,1), (155785055,231896622665462,0), (177115595,423422901409262,0),
  (190477980,71465127946084,1), (218918700,388833993685009,1), (227635295,174807058809137,1), (230519520,98475244179184,0), (247359420,126099226690309,0), (255966480,565627481756209,1),
  (278154995,506294848942637,1), (289646280,40771814044834,1), (331558920,264219139245934,0), (337655975,33003948585362,0), (353637900,29722221040384,1)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (580103632733625, 40313234098009, [
  (5239080,358295966114959,1), (31680095,64092757361387,1), (37047780,217106722169209,0), (40661375,419521332337862,1), (67359600,150809164142509,1), (91181075,170905489737737,0),
  (100162355,526334064714212,0), (111388955,535542058884587,1), (123118380,551663843692834,0), (150682055,277718222114087,1), (161908655,286926216284462,0), (168399000,316553059209259,1),
  (224157780,137304106025959,0), (230519520,109066257236809,1), (233758895,229836652428137,0), (239126580,548594512302709,0), (242740175,5161594670987,0), (247359420,136690239747934,1),
  (302241155,111974327047337,0), (319958100,565168901809384,1), (325197180,303048001092709,0), (343779575,88033542204362,1), (348398820,302434134814684,1), (353637900,40313234098009,1)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (580103632733625, 70011744940009, [
  (16166975,361543724774987,0), (16839900,97635727451134,1), (25148255,136868667017837,0), (28440720,387380610678934,0), (36374855,146076661188212,1), (53887680,274429215522334,1),
  (57705395,337602939932012,0), (62120520,442628575701184,1), (72598680,498490407001459,1), (86894555,477564451321712,1), (104407380,357301163055709,0), (158744795,420474887465387,1),
  (167726075,195799829708237,0), (188606880,495421075611334,1), (209264495,171859044865262,0), (230519520,138764768078809,1), (247359420,166388750589934,1), (259784195,503346834998762,0),
  (288973355,63204713654837,1), (353637900,70011744940009,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (580103632733625, 86848180130584, [
  (8232840,255047540309434,0), (25072740,282671522820559,1), (69230700,393781319143084,1), (78423575,390070309086212,0), (86070600,421405301654209,0), (102910500,449029284165334,0),
  (128943275,141454466486087,1), (161500415,342188739400262,0), (212020115,93572896800137,0), (280502375,555814204152962,0), (291728975,565022198323337,0), (313059515,176444844333512,1),
  (328190940,199799575287184,1), (353637900,86848180130584,1)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (580103632733625, 130828180745134, [
  (5239080,448810912762084,0), (20207880,279997686305209,1), (37047780,307621668816334,1), (45280620,475821028995184,1), (67359600,241324110789634,1), (69952595,379202692251137,0),
  (78933875,154527634493987,0), (149661455,270548361040712,0), (170991995,462074639784512,1), (179973275,237399582027362,0), (188954555,12724524270212,0), (207317880,200195070161959,1),
  (289993955,95596471803587,0), (301220555,104804465973962,1), (308357280,365938965228709,1), (340513655,427084261937087,0), (348398820,392949081461809,0), (353637900,130828180745134,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (580103632733625, 137379322842634, [
  (16473155,399605860361462,0), (50519700,220251270376009,0), (53887680,341796793424959,0), (55758780,538234002392959,1), (70727580,369420775936084,1), (95800320,565244118626059,0),
  (97304675,117841238747987,0), (117512555,482477807894837,1), (168032255,233861965294712,0), (189362795,425388244038512,1), (198344075,200713186281362,0), (207325355,556141761257837,0),
  (230519520,206132345981434,1), (240997680,261994177281709,0), (308364755,58910076057587,0), (319591355,68118070227962,1), (323326080,203676880869334,0), (340165980,231300863380459,0),
  (340921895,259644348971762,1), (353637900,137379322842634,1)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (580103632733625, 192212382198709, [
  (16839900,219836364709834,0), (25072740,388035724888684,0), (41912640,415659707399809,1), (69230700,499145521211209,0), (80831520,208786771705384,1), (101039400,357956277265459,0),
  (115675475,42241058942837,1), (117879300,385580259776584,0), (134719200,413204242287709,1), (137006015,233767337686637,0), (151559100,440828224798834,0), (154968575,364520854905962,1),
  (165031020,346906684261009,1), (166195175,373728849076337,0), (196506995,340580070062987,0), (205488275,115905012305837,1), (218918700,551324154843334,1), (237629700,195281713588834,0),
  (247026695,91964227462862,1), (256007975,447392802439337,0), (267234575,456600796609712,0), (271309500,250529678611084,1), (306527675,198776959839212,1), (317754275,207984954009587,1),
  (321829200,333401626144459,0), (339084815,399511232753387,1), (353637900,192212382198709,1)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (1826252177124375, 14432614592867, [
  (11226600,1736327524452992,0), (37422000,275325782753492,0), (44906400,1423255722660242,1), (45424175,164804633248081,1), (48648600,170968515489242,1), (63617400,640576218178367,0),
  (74844000,536218950914117,1), (82846175,1208377305890581,1), (101557175,1730163642211831,0), (104781600,1475434356292367,0), (120268175,425697801408706,1), (130977000,14432614592867,1)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (1826252177124375, 30931787282867, [
  (6301175,1189815736614331,1), (29937600,970147192661117,0), (43723175,407136232132456,0), (44906400,1439754895350242,0), (62434175,928922568453706,0), (67359600,1231040360821742,0),
  (74844000,552718123604117,1), (81145175,1450708904774956,1), (93555000,1596290796246617,0), (99856175,146243063971831,1), (104781600,1491933528982367,1), (119750400,135289054547117,0),
  (130977000,30931787282867,0)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (1826252177124375, 31756745917367, [
  (18711000,1075329418559867,0), (23991575,836114722072456,1), (37422000,292649914077992,0), (61413575,53435217590581,1), (63617400,657900349502867,0), (74844000,553543082238617,1),
  (80124575,575221553911831,0), (89812800,1023150784927742,0), (93555000,1597115754881117,0), (98835575,1097007890233081,1), (117546575,1618794226554331,0), (119750400,136114013181617,1),
  (127234800,1284043953088367,1), (130977000,31756745917367,0)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (1826252177124375, 32787944210492, [
  (8682575,1712633271228706,0), (46104575,929953766746831,0), (52390800,763288815060242,0), (56133000,1337253785013617,0), (63617400,658931547795992,1), (64815575,1451740103068081,1),
  (74844000,554574280531742,0), (83526575,147274262264956,0), (89812800,1024181983220867,1), (101039400,919824715956617,0), (102237575,669060598586206,0), (108523800,241502478738992,1),
  (112266000,815467448692367,0), (127234800,1285075151381492,0), (130977000,32787944210492,1)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (1826252177124375, 42068728848617, [
  (1878575,231832522301206,1), (7484400,1189998668755367,1), (14968800,511676431537742,0), (18711000,1085641401491117,0), (20589575,753618858622456,1), (39300575,1275405194943706,0),
  (52390800,772569599698367,1), (56133000,1346534569651742,1), (58011575,1797191531264956,0), (76722575,492725690461831,0), (93555000,1607427737812367,1), (112266000,824748233330492,0),
  (119750400,146425996112867,0), (130977000,42068728848617,1)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (1826252177124375, 50318315193617, [
  (7484400,1198248255100367,1), (10383575,1606419847036831,0), (18711000,1093890987836117,0), (29094575,301954006233706,0), (44906400,1459141423260992,1), (47805575,823740342554956,0),
  (52390800,780819186043367,1), (63617400,676461918779117,0), (66516575,1345526678876206,1), (74844000,572104651514867,1), (85227575,41060838073081,1), (89812800,1041712354203992,0),
  (103938575,562847174394331,0), (108523800,259032849722117,1), (112266000,832997819675492,1), (119750400,154675582457867,0), (122649575,1084633510715581,1), (127234800,1302605522364617,1),
  (130977000,50318315193617,0)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (1826252177124375, 58774141197242, [
  (4600175,524692837548706,0), (7484400,1206704081103992,1), (11226600,1780669051057367,0), (23311175,1046479173869956,0), (26195400,424024576622117,0), (29937600,997989546575492,1),
  (37422000,319667309357867,0), (42022175,1568265510191206,1), (56133000,1363239982000367,0), (63617400,684917744782742,1), (79444175,785586005709331,1), (86070600,476203210254242,1),
  (116866175,2906501227456,1), (119750400,163131408461492,1), (130977000,58774141197242,0)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (1826252177124375, 97134717701492, [
  (3919775,939234551384956,0), (22630775,1461020887706206,0), (41164200,931992855815492,0), (41341775,156555046903081,1), (56133000,1401600558504617,0), (74844000,618921054022742,0),
  (78586200,1192886023976117,1), (78763775,1200127719545581,0), (86070600,514563786758492,0), (97297200,410206519494242,0), (97474775,1721914055866831,0), (112266000,879814222183367,1),
  (116185775,417448215063706,0), (130977000,97134717701492,1)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (1826252177124375, 117346204246742, [
  (6981575,83339968091206,0), (7484400,1265276144153492,0), (18711000,1160918876889242,1), (25692575,605126304412456,1), (26195400,482596639671617,0), (33679800,1630526579578367,0),
  (44403575,1126912640733706,1), (56133000,1421812045049867,1), (63114575,1648698977054956,0), (81825575,344233136251831,0), (82328400,1787062480474742,1), (112266000,900025708728617,1),
  (119247575,1387805808894331,0), (119750400,221703471510992,0), (127234800,1369633411417742,0), (130977000,117346204246742,0)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (1826252177124375, 147663434064617, [
  (18711000,1191236106707117,0), (22453200,1765201076660492,0), (39640775,1329027506186206,1), (58351775,24561665383081,0), (59875200,199842067696742,0), (77062775,546348001704331,1),
  (78586200,1243414740339242,1), (86070600,565092503121617,1), (104781600,1608665175764117,1), (114484775,1589920674346831,0), (130977000,147663434064617,0)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (1826252177124375, 438461352725867, [
  (3742200,1012426322679242,0), (7321775,1634262200951206,0), (26032775,329796360148081,0), (37422000,699354520886492,0), (41164200,1273319490839867,1), (44743775,851582696469331,0),
  (59875200,490639986357992,0), (63454775,1373369032790581,1), (82165775,68903191987456,0), (97297200,751533154518617,0), (100876775,590689528308706,0), (112266000,1221140857207742,0),
  (130977000,438461352725867,0)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (2900518163668125, 3226896847073, [
  (78763775,405113471436214,0), (84199500,693826459625198,1), (168399000,1384426022403323,1), (340540200,1700567155586198,0), (406028700,1915420352894948,0), (589396500,1936905672625823,1),
  (1061091275,2016512451251839,1), (1262992500,1660665847514573,0), (1266734700,595607855141198,0), (1347192000,2351265410292698,0), (1350934200,1286207417919323,0), (1454022275,2661072043178089,1),
  (1517462100,1749676457828198,1), (1683990000,2213145497737073,1), (1768189500,3226896847073,0)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (2900518163668125, 28691428814948, [
  (132005075,38249513976214,1), (267567300,740776311323948,1), (269438400,1658506396971323,0), (336798000,2791089679927448,1), (690435900,2210986047193823,1), (941163300,464536486212698,1),
  (943034400,1382266571860073,0), (1025362800,1155136048990823,0), (1114332575,1649648493791839,1), (1193761800,2536335174547073,1), (1197504000,1471277182173698,0), (1281703500,2161876744951823,0),
  (1364031900,1934746222082573,1), (1507263575,2294208085718089,1), (1532430900,415427183970698,0), (1768189500,28691428814948,0)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (2900518163668125, 43977427042448, [
  (18711000,519723792511823,1), (99168300,2275381347663323,1), (437837400,154473357086948,1), (523908000,1762803005512448,0), (578517575,228050658634339,1), (606236400,1535672482643198,1),
  (776506500,934083530178698,0), (841995000,1148936727487448,1), (856963800,2689741085330198,1), (971448575,872610250560589,1), (1364379575,1517169842486839,0), (1768189500,43977427042448,1)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (2900518163668125, 52623516592583, [
  (7654500,1383051290893208,1), (38272500,777616575382583,1), (47465375,1302543341991769,1), (47635475,152405424563269,1), (49158900,1604855977872083,1), (55119875,1251226062228019,0),
  (59032175,524388978255019,1), (78083375,2232259591328644,0), (78253475,2595435498422644,0), (84199500,1571942554704458,0), (85730400,198604799665208,1), (88622100,252821566394333,1),
  (101046875,1573869810529894,1), (102740400,2090186421595208,0), (108020975,826505814651394,0), (108871475,1002962040222019,1), (118049400,2859399689543333,0), (124180475,2413641305217019,1),
  (125703900,2676513639321458,1), (130126500,348516767996333,0), (134549100,794928574962458,0), (142203600,233714068609958,1), (162275400,513605548853333,1), (169937375,103138409641144,1),
  (171630900,1326978367236458,0), (172821600,1772140604506208,0), (188130600,1910806445569958,1), (189158675,1165309046793769,0), (193070975,312362477443894,1), (195785100,2610686792986208,0),
  (200547900,481941695382083,1), (209903400,1295314513765208,0), (221980500,2567716153524458,0), (222838475,308965588948894,1), (223518875,2770545100339894,1), (227431175,2043708016366894,1),
  (231173375,2593118335199269,1), (254129400,336724712220833,1), (271139400,2228306334150833,0), (275562000,404747404333208,1), (278793900,1667091827798333,1), (284754875,720583552330519,1),
  (290871000,2435055526050083,0), (302948100,933048487518083,0), (314692475,2215347939321394,1), (319285175,2436776542216894,1), (352964975,1580433084372019,1), (353815475,2135217766073269,1),
  (365212175,2381091834388144,0), (372866675,1825336613116894,0), (383582975,996835509186394,0), (391910400,197512942648958,0), (391917875,1389345974783644,1), (395830175,662508890810644,0),
  (422535875,931857884974894,0), (425420100,529061391505583,0), (426448175,2474991537785644,1), (430190375,123883692949894,1), (439538400,2366426246706458,1), (453146400,2139380646049583,0),
  (479001600,509953893721208,1), (483771875,521319646864894,1), (489888000,2850507120733208,1), (499250975,2042955848200144,1), (501965100,2105156994462458,0), (509619600,2048380429617458,1),
  (514559975,2823087686310769,1), (516083400,2807536481271458,1), (517274100,1234946952511208,1), (520506000,1614524978338208,1), (521363975,199233958815769,0), (529698875,1852839278181769,0),
  (544327475,928048517162644,1), (551981975,2516154547298269,1), (552654900,1149066332310833,0), (560486975,1632417610090144,1), (564229175,2181827928922519,1), (571883675,364977853882519,1),
  (574945475,2488312193383894,0), (575618400,1987612520790833,1), (575625875,914388172714894,0), (583272900,2309164412076458,1), (586164600,723957868906208,1), (614068475,2660400990889519,1),
  (621545400,2277500558605208,1), (623246400,373241263542083,1), (629199900,2725161935267708,0), (636181475,1825554984520144,0), (639746100,1209288312629333,1), (640774175,1668655131285019,1),
  (644508900,1854951893316458,1), (652170875,2040638684976769,0), (659825375,223788609936769,0), (670364100,2243276907018083,1), (681250500,1935530941115708,0), (682108475,634884908299519,1),
  (694355675,2822747997461269,1), (696559500,2200306267556333,1), (704214000,2143529702711333,0), (705922475,1414046206840144,0), (713399400,1343962809711458,0), (717319175,1029372848270644,1),
  (736362900,1425852085930208,1), (738063900,1287125586143333,0), (739254600,597302455021208,0), (744017400,2125732433346458,0), (747937175,1959089097607519,1), (750998975,173029390425769,0),
  (766307975,2844803509189519,0), (767158475,751288997976394,1), (768681900,1564457268270833,1), (800490600,269199421638083,1), (803722500,900996418218833,1), (812915375,836866324561144,1),
  (820739975,644287010383894,1), (829917900,858025778757083,1), (832136675,1268489534829394,0), (835198475,2382947991315769,1), (837572400,1557906126173333,0), (847445675,1922511887563144,0),
  (851187875,2471922206395519,0), (862754675,1441548871905019,0), (865816475,412146076984519,1), (870409175,1138012621387519,1), (873470975,1874142621743269,0), (874143900,1034421345604583,0),
  (896434475,585205414060144,0), (898808400,2238678975805208,1), (921771900,176707000617083,1), (926194500,2262542117482583,0), (935379900,1967413165990208,0), (935557475,2270608036088269,0),
  (943034400,1406198659637708,0), (949158000,957227054555708,0), (958350875,996823377441769,0), (965997900,100883596710833,1), (966005375,441068156170519,1), (981484475,1079937959867644,0),
  (1003597475,1001748865759519,1), (1010394000,881342991926333,1), (1019586875,1090723080839269,1), (1026560975,1856672909483269,1), (1030125600,2601406008348083,1), (1042542900,1172541258160208,0),
  (1048666500,1606336050716333,0), (1057178975,1273075334297644,0), (1057859375,1716903079658644,0), (1072487975,1800988201654519,1), (1111610975,1720858028406394,1), (1118414975,1240865552318269,0),
  (1136097900,604714950987083,1), (1142228975,2776683763120144,1), (1153625675,248149153143769,0), (1157367875,797559471976144,1), (1157537975,782406922939519,1), (1159061400,182166285698333,0),
  (1172676875,1956019766217394,1), (1172846975,2319195673311394,1), (1178793000,1019462904481958,0), (1194959975,475473783927019,0), (1195640375,1297629985418644,0), (1210941900,1310661170715833,1),
  (1211119475,170966993839519,1), (1213833600,860439995937458,1), (1214861675,720377312671894,0), (1218596400,1758322547378333,0), (1218603875,1269787631504269,1), (1233912875,284386674338644,0),
  (1235606400,2514918800916458,1), (1236797100,2581752582055583,1), (1240029000,817469356475708,0), (1244451600,1011662192688083,1), (1250915400,2653584641980208,1), (1267415100,1219660954283708,1),
  (1272355475,2408727948643894,1), (1298033100,2379759034049333,1), (1331883000,640588519843208,0), (1348900475,130022355730144,0), (1351614600,2738979992395583,0), (1364031900,301239359192708,0),
  (1371686400,1631667133493333,1), (1371863975,2246041253222644,0), (1375606175,2795451572055019,1), (1379340900,1448781083271458,0), (1382232600,998559908493083,0), (1390915175,1305612673381894,0),
  (1394657375,1855022992214269,1), (1394827475,704885074785769,0), (1404005400,2653038713472083,0), (1405196100,2719872494611208,1), (1408428000,955589269031333,0), (1417613400,2678212083568958,1),
  (1417790975,1685918603886394,1), (1420505100,966896055021833,1), (1425267900,99245811186458,1), (1428159600,1414557431684333,1), (1433099975,2339940956620144,1), (1446700500,923925415560083,1),
  (1455212975,1378985464873894,1), (1455893375,57280414958644,1), (1463547875,2654262328109269,1), (1463717975,999686469173269,0), (1474086600,821679071860583,0), (1484973000,2153356415857583,1),
  (1495859400,458406110809583,1), (1500282000,778708432398833,0), (1509474875,2094139678773019,1), (1517129375,655618059863644,0), (1527668100,2063666427844958,1), (1528696175,886339579141894,1),
  (1540085400,1769787046048958,1), (1542977100,815127929763083,0), (1561518000,72276942885083,0), (1562375975,29996121297019,1), (1570710875,422506586894269,0), (1586012400,2816331996124583,1),
  (1588904100,1105015967577458,1), (1589932175,854129797162519,1), (1600648475,1917270973885144,1), (1604213100,1495900779394958,1), (1619522100,1634566620458708,1), (1633640400,1201960738875833,1),
  (1634831100,2655998859160583,1), (1641294900,1019074688653958,1), (1646575475,2239914722187019,0), (1654910375,2632425187784269,1), (1669538975,2212072368272644,1), (1677873875,712940553216769,0),
  (1689440675,817552587118144,1), (1696067100,2201786340400583,1), (1697095175,2405658617253769,1), (1710185400,1390852002687083,0), (1712404175,33053320942519,0), (1722262500,2158815700938833,1),
  (1730774975,1549315159408894,1), (1731455375,1993142904769894,0), (1748457900,2115845061477083,0), (1768189500,52623516592583,0)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (2900518163668125, 83502651030698, [
  (67359600,1216085933986823,0), (166527900,546971690939573,1), (168399000,1464701776586948,1), (383072675,118501004670589,1), (419126400,2618770379273948,1), (420997500,635982301253198,1),
  (759666600,1415592474344948,1), (1008522900,1651930991384573,0), (1012265100,586872999011198,1), (1264863600,2658671687345573,0), (1330352100,2873524884654323,1), (1349063100,448753086455573,0),
  (1365400175,1729899984486214,0), (1683990000,2293421251920698,1), (1758331175,2374459576412464,1), (1768189500,83502651030698,1)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (2900518163668125, 88937672622698, [
  (172141200,405078805805573,0), (231853775,2090394776018089,1), (256340700,1095678368583698,1), (926194500,1884496535845823,1), (1098335700,2200637669028698,1), (1214181275,801275592165589,0),
  (1607112275,1445835184091839,0), (1669021200,758051915669948,1), (1683990000,2298856273512698,0), (1768189500,88937672622698,1)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (2900518163668125, 99334577766323, [
  (166527900,562803617675198,1), (488357100,1784397510944948,1), (503325900,424683705119573,1), (587525400,1115283267897698,0), (684149675,1248391040319964,1), (825155100,1646277598389323,1),
  (926194500,1894893440989448,0), (1008522900,1667762918120198,1), (1077080675,1892950632246214,0), (1470011675,2537510224172464,0), (1498751100,1370037773278073,0), (1517462100,1845784138747448,0),
  (1768189500,99334577766323,1)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (2900518163668125, 131325988342448, [
  (295301075,571985618753089,0), (355509000,468952441256198,1), (439708500,1159552004034323,0), (589396500,2065004764121198,0), (606236400,1623021043943198,1), (688232075,1216545210679339,0),
  (688564800,1395890521073948,1), (841995000,1236285288787448,0), (926194500,1926884851565573,1), (1081163075,1861104802605589,0), (1094593500,407565813453698,1), (1279832400,1346781218831948,1),
  (1431391500,269445900898073,0), (1450102500,745192266367448,0), (1614759300,290931220628948,1), (1683990000,2341244589232448,1), (1702701000,2816990954701823,0), (1768189500,131325988342448,0)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (2900518163668125, 173605118360573, [
  (164656800,2619862236290198,0), (402286500,250338403113698,0), (755924400,2570752934048198,1), (820059575,1213997544308089,0), (1008522900,1742033458714448,1), (1212990575,1858557136234339,1),
  (1244281500,1355297703558698,0), (1262992500,1831044069028073,0), (1605921575,2503116728160589,0), (1682118900,1465793633603198,0), (1764447300,1238663110733948,1), (1768189500,173605118360573,1)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (2900518163668125, 429948882286823, [
  (252598500,2501747570621198,1), (310610075,526127624070589,0), (606236400,1921643937887573,0), (703541075,1170687215996839,0), (776506500,1320054985423073,0), (926194500,2225507745509948,1),
  (1094593500,706188707398073,1), (1096472075,1815246807923089,1), (1197504000,1872534635645573,1), (1277961300,727674027128948,0), (1614759300,589554114573323,0), (1616630400,1507284200220698,1),
  (1768189500,429948882286823,0)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (2900518163668125, 645263085891323, [
  (240188675,1191068546966839,0), (250727400,1799331688578323,0), (507068100,2806072384539323,0), (633119675,1835628138893089,0), (825155100,2192206106514323,0), (843866100,2667952471983698,1),
  (1026050675,2480187730819339,0), (1345320900,2075571513689573,1), (1429520400,2766171076467698,1), (1515591000,1473982561225073,1), (1683990000,2855181686781323,1), (1768189500,645263085891323,0)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (2900518163668125, 652384419986198, [
  (65488500,867237617294948,0), (80457300,2408041975137698,0), (149688000,1557837180073073,0), (333055800,1579322499803948,1), (334926900,2497052585451323,1), (503325900,977733547339448,1),
  (570685500,2110316830295573,1), (582770075,1798686976509964,0), (840123900,839613634783823,0), (975701075,2443246568436214,1), (1006651800,1303082674692698,1), (1328481000,2524676567962448,0),
  (1368632075,187287996694339,1), (1427649300,1855562324915198,1), (1768189500,652384419986198,0)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (3287253918823875, 6037600754072, [
  (3919775,2491666662926521,1), (4898880,2132822208426797,1), (5756855,2058068404633321,0), (6940080,2911789399053422,0), (6981575,292120703690896,1), (10043375,2951993580977521,0),
  (11063975,408439871155396,1), (17350200,2696846426834447,0), (18370800,442234478745947,0), (23311175,900321456976021,0), (24127655,2867352825077821,1), (25515000,1096220436245822,1),
  (26331480,2665539246655172,1), (26535600,842545656137072,1), (27189455,667806865842196,0), (27393575,1588336958149021,0), (28414175,1903264916869396,1), (30413880,650371542230297,0),
  (34496280,1064913256066547,0), (35354255,1615065617906821,1), (39803400,974951516974322,1), (45560255,190774535442571,0), (46784975,2855473420741021,1), (49846775,2371016462630896,0),
  (51683855,794025536920696,1), (53887680,3105448438502297,0), (55970375,1973798880119146,0), (61236000,2508137139192572,1), (62256600,2540310525938072,0), (63277200,285698577849572,0),
  (64093680,2998410055675922,0), (65114280,600874024160297,0), (71237880,2509003345758797,0), (71279375,1552451257548271,1), (72258480,254391397670297,0), (73483200,35736111596072,1),
  (74341175,2640159217136521,0), (74503800,1068378082331447,0), (75320280,493835641333922,1), (76545000,1847345272958072,0), (78219455,1978872375721321,1), (79402680,908377355170172,0),
  (87608975,731411176562146,1), (89446055,726585168550321,0), (92507855,242128210440196,1), (95936400,1601095120559822,1), (97977600,3094682728322072,1), (98835575,2766377888215021,0),
  (100672655,2761551880203196,1), (101693255,503846337235321,0), (106142400,2351601238296197,1), (107979480,94143182918672,1), (108837455,1136177130579571,0), (111082775,1543170472910146,1),
  (111899255,1509264673032196,1), (115981655,1339735673642446,0), (116185775,3117810266512021,0), (116348400,529473854344322,0), (117206375,1431801057252646,1), (119410200,911842181435072,0),
  (120226680,337299740437547,0), (120268175,3091205350549396,1), (122309375,290883265739146,0), (127412375,1865523059341021,0), (128595600,629706328436072,1), (132515375,2296770185525896,1),
  (137576880,598399148256797,1), (140842800,1444559219663447,0), (143741975,1044482978354896,1), (150028200,2877512367789947,1), (151702655,2214604305529696,1), (152723255,2672456347677196,0),
  (153743855,2701536139543321,1), (154110600,433572413083697,0), (154764455,157982429721196,1), (154927080,287802222367547,0), (156805655,3074623681995946,1), (159050975,194363105502646,1),
  (159213600,2452452431363822,0), (159867455,2590166723885821,1), (161092175,1395915356651896,0), (165991055,2192949141374071,1), (167378400,994750524202322,0), (173135255,824342766738571,0),
  (179421480,3203824755666422,0), (182524775,2006590985840521,1), (183708000,1938296962411697,1), (184565975,492585651874396,0), (185382455,1744996602840571,1), (188606880,2635840735813172,0),
  (189831600,2560109533166072,1), (192689280,1906989782232422,1), (193709880,1224542751842297,0), (194771975,926307653962771,0), (195588455,1607022271220446,1), (196975800,2070702823248947,1),
  (199670855,1723341438684946,0), (202078800,945253006132322,1), (203099400,548654142596447,0), (205140600,470076832660322,1), (205998575,2961274365615646,0), (207998280,245729332008047,0),
  (214121880,438769652481047,1), (215142480,185094872372297,1), (216000455,2903238525678571,0), (219224880,1028408836489922,1), (221266080,806907443126672,1), (226369080,967774376854172,1),
  (227431175,284696075980396,1), (229268255,1137414568531321,1), (231472080,2129109894571547,0), (235758600,6037600754072,0)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (3287253918823875, 23430478631447, [
  (517775,2760740670879271,0), (15309000,77259029532572,1), (15826775,1196000380891396,0), (17350200,2714239304711822,1), (18888575,282771172499896,0), (24494400,2939453011930322,1),
  (38782800,960171008106197,0), (44403575,2153158636570021,0), (45927000,2757549633023072,1), (54091800,299379141871697,0), (60733175,2761359389855146,1), (62774375,1676126306170396,1),
  (63277200,303091455726947,0), (76545000,1864738150835447,0), (78083375,1683550933880896,1), (80627400,278342696691947,1), (84206975,1429257434796271,1), (84709800,835808493955322,1),
  (86248175,2630809685945521,0), (87268775,944800476686146,0), (88792200,2107894708354322,0), (97977600,3112075606199447,1), (99515975,7441228235521,0), (101039400,493038181320572,0),
  (102060000,96439317784697,0), (104618975,2582549605827271,0), (105639575,1039464479995021,1), (108701375,126235271603521,0), (111763175,1213943231191771,0), (118389600,3183847007400947,1),
  (119927975,2161201983256396,1), (124010375,2134597067293771,1), (131657400,2172860200821197,0), (134719200,2841076694766197,0), (147484175,87874695099271,0), (149007600,3148580025776072,1),
  (153090000,3277273572758072,1), (158193000,722582921370197,1), (169937375,870554199581146,1), (171978575,1643334200449021,1), (182687400,2209364620397822,0), (189328775,3138159246163021,1),
  (190349375,2309694537466396,1), (192893400,1530629903862947,0), (197493575,3084949414237771,0), (199017000,294429390064697,0), (201058200,72927996701447,0), (208202400,2870775205608197,1),
  (213305400,1745325388491572,1), (227090975,1212705793240021,1), (230152775,1585793335692646,1), (231173375,2615341711548646,0), (234235175,1416264336302896,0), (235758600,23430478631447,0)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (3287253918823875, 136394814315647, [
  (7144200,1647925272378272,0), (10383575,434742302285371,0), (11404175,2607683345558371,0), (12424775,3065535387705871,0), (13267800,268800675152897,1), (14288400,1301442645888272,0),
  (15309000,1762388282915147,1), (16507175,180448803200746,1), (27556200,2863089340996772,1), (31816175,2045886515463871,1), (36741600,2866801654852022,0), (36919175,1333740974231746,0),
  (39803400,3106245898515647,0), (39980975,1992676683538621,1), (42865200,2059373391335147,1), (44906400,3267112832243147,0), (50186975,2998095019335496,0), (54091800,2842052895817022,1),
  (54269375,2828566019945746,0), (58351775,1372720269711871,0), (61413575,1745807812164496,0), (63277200,2274068875963772,0), (64297800,1877470012427897,0), (71619575,2608302064534246,0),
  (79606800,1645450396474772,1), (82668600,3171211390982522,0), (87771600,1902837490438772,0), (89990375,416180733009121,1), (93052175,1646812776024496,0), (95936400,445135583277272,0),
  (101216975,2451147444661996,0), (107163000,1227815087759147,1), (108361175,1225465153453621,0), (110402375,3141637821738496,1), (113286600,706234991096522,0), (120430800,2503613616013397,0),
  (120608375,1574422655847121,0), (121628975,1889350614567496,0), (124690775,404425072467496,0), (131834975,322135448676121,0), (132678000,1746301589542397,0), (132855575,637063407396496,1),
  (134719200,2954041030450397,1), (135739800,2271594000060272,1), (139822200,828122629343897,0), (141020375,583853575471246,0), (143061575,2357102160328996,1), (144082175,2672030119049371,1),
  (144925200,703141396217147,0), (153267575,2790824162417371,1), (156151800,1485820900699022,1), (164316600,2743676578652897,0), (165514775,3139781664810871,0), (166357800,807086184164147,1),
  (167555975,2626244914834621,1), (172658975,1199478956466871,0), (177584400,1589765688646022,0), (181844375,746576666126371,0), (187790400,625182805256897,1), (190852200,292930715212022,0),
  (192893400,2929910990391272,1), (196132775,3154630920231871,0), (200037600,3155124697609772,0), (200215175,2985101920842121,1), (201235775,2156637212145496,1), (204297575,1529256170608246,1),
  (217565375,2764837965430621,1), (218408400,3019625241893147,1), (225552600,1958522198267522,0), (226750775,2311935675090121,1), (230655600,3262781799412022,0), (235758600,136394814315647,0)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (3792985290950625, 87068515010383, [
  (52731000,2003352235419133,1), (59712575,1550802237235169,1), (61236000,3594491201711008,0), (101719800,3292096268399383,0), (117028800,3385618021291258,0), (124010375,2279415221979044,0),
  (142203600,2659876527179008,0), (183708000,879504741804133,1), (199017000,2457238130285383,1), (244944000,1583416561280383,1), (252605975,438393112379294,0), (264675600,604539683089633,0),
  (282366000,1262317277390383,0), (297675000,3169875473780383,0), (356529600,1330582604395258,1), (371838600,929367145424008,1), (381201575,411407446277669,1), (435456000,383498362811008,0),
  (445499375,2459319662656544,1), (448383600,572413890111508,1), (459270000,2727808697812258,0), (509619600,3585099364949008,1), (524928600,3678621117840883,1), (570855600,825850701383383,1),
  (573237000,3039230582336008,0), (586164600,3557970917545258,0), (622225800,2843762979726883,1), (695709000,1148806142201008,0), (702690575,96574675092044,1), (754563600,2113024140040258,0),
  (765450000,2949119716106008,0), (766988375,2309399295425294,1), (800490600,249728147309008,0), (851860800,1278166001926258,0), (887922000,563958064107883,0), (894726000,2364588929795383,1),
  (895583975,3601712860958669,0), (907653600,1728942437324008,0), (940653000,3634628612197258,0), (1001889000,1864854372357883,1), (1024179575,2255427963222044,1), (1076052600,283995659819008,1),
  (1086939000,1944653255656633,1), (1088477375,1170004504467794,0), (1142731800,1900692479191258,1), (1163484000,928050384526633,1), (1213833600,1290603839800258,0), (1216215000,1030297661437258,1),
  (1217072975,978106434411794,0), (1240029000,1065834341077258,1), (1295821800,856961160657508,1), (1345668575,456383556447044,1), (1347192000,3699435458772883,1), (1366923600,246872521266508,1),
  (1387675800,98792446373758,0), (1397541600,3072514490320258,1), (1409966375,855171733282169,1), (1525456800,3084349473807508,0), (1537704000,1510042836577258,0), (1538561975,3624047408669,1),
  (1540765800,1034009975292508,0), (1581249600,3535125909205258,1), (1607445000,3310356410482258,1), (1611867600,423921335901508,0), (1617310800,1666531143706258,0), (1642485600,610964841685258,0),
  (1647928800,1358837437626883,1), (1660176000,1928392051803508,0), (1667157575,1955587228759544,0), (1668681000,386195342962258,1), (1709164800,3382048488738133,0), (1731455375,3014025021412169,0),
  (1745226000,523979299512883,0), (1767339000,604095474594133,1), (1785709800,221584366201258,1), (1795575600,391795542923383,0), (1860050975,183528488086169,0), (1889811000,2836481133318508,0),
  (1923490800,2547491777817508,0), (1928934000,2305889950032883,0), (1988646575,1970579265482669,1), (2009901600,381800851774633,0), (2040519600,2053055993147758,0), (2045962800,492154933728133,1),
  (2052944375,1214980614637169,1), (2058210000,1391534355813508,1), (2104137000,1507187210534758,0), (2127951000,1707636294129133,0), (2180682000,3129182802674758,0), (2181539975,33608120854919,1),
  (2193609600,514587462750883,1), (2204496000,2505069866497258,1), (2211300000,3316226308458508,0), (2229670800,460029140750008,1), (2254845600,1548324090135883,1), (2285463600,2230104807782758,0),
  (2310135575,1325921686388294,0), (2364390000,3097057009696633,0), (2367451800,3445586168183758,1), (2374433375,2714184286949669,1), (2392626600,2554932270117133,0), (2407935600,1988804407191508,1),
  (2502171000,2289628746179758,0), (2503028975,2687198620848044,1), (2548098000,426332753448508,0), (2571912000,1286431452860383,0), (2581777800,137343397947508,0), (2612395800,2798072963046883,1),
  (2617839000,2226646327353508,1), (2631624575,2495300550792044,0), (2633148000,1165781252564758,1), (2679075000,3095470550784133,1), (2685879000,2587327761110383,0), (2695922375,2729176323672794,1),
  (2701188000,207163454686633,0), (2716497000,2774371266894133,0), (2731806000,3197717827694758,1), (2760042600,1006469048571508,0), (2780794800,1353126185541883,1), (2811412800,3024381326915008,1),
  (2824517975,2372365849662419,1), (2867205600,2320770934632133,1), (2928441600,3354507562017133,0), (2933884800,1463781694688758,0), (2953113575,1520818163788919,0), (2959059600,243302988713383,0),
  (2995120800,1178219090438758,1), (3000564000,1431354474517258,1), (3017411375,2084518744578419,1), (3020295600,3091076059596508,1), (3053295000,3677463002834758,1), (3142767600,211177195735258,1),
  (3146006975,738233846841794,0), (3163519800,3526257603884383,1), (3191076000,2045472719546008,0), (3214890000,1421359783368508,0), (3249930600,2350041101567758,1), (3255373800,1943526869828758,0),
  (3260817000,2691399465770383,1), (3274602575,1700722604466419,0), (3338900375,3253897608982169,0), (3341784600,1756784791238383,1), (3352671000,1108668731714758,1), (3374784000,2013346926567883,0),
  (3390093000,787569447824758,1), (3398598000,1554146394344758,0), (3467495975,2732174731017419,0), (3479565600,1114268931675883,0), (3485008800,1037579507845633,1), (3530935800,1977794382338758,0),
  (3536379000,87068515010383,0)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (5478756531373125, 143623932289129, [
  (10043375,1279832156376647,0), (21269975,5349765579682397,0), (52390800,5257130028237379,1), (77402975,3784406570718647,0), (99856175,966760354583897,1), (145945800,1865518842149254,1),
  (178442375,2062511660858522,1), (212122175,3314798868029522,0), (220789800,1343732505828004,1), (224532000,4057021454698504,0), (268255175,1749439859065772,1), (280665000,926303436771004,1),
  (284407200,3639592385641504,1), (340540200,508874367714004,1), (346841375,2845191165340397,1), (392931000,143623932289129,0)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (5478756531373125, 167135253372379, [
  (1878575,1081842084096647,1), (35558375,2334129291267647,1), (56133000,2515173766818004,1), (82328400,5071926814792129,0), (114144575,3429880597542272,1), (125371175,2021057489474897,0),
  (134719200,4706676379367254,1), (170277575,1864521588578522,1), (187110000,4341425943942379,0), (224532000,4080532775781754,0), (246985200,3923996874885379,1), (280665000,949814757854254,1),
  (282543575,4212560102024147,0), (299376000,3558746439460504,0), (306860400,3506567805828379,1), (316223375,5464847309195147,1), (338676575,2647201093060397,1), (349903175,1238377984993022,1),
  (392931000,167135253372379,1)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (5478756531373125, 170228848251754, [
  (4940375,4586266363452647,0), (18711000,2779160529858004,1), (26195400,2726981896225879,0), (27393575,1768620147317897,1), (78586200,2361731460801004,0), (94753175,4273194561659897,0),
  (150886175,2707835552696147,1), (173339375,5368945867934522,0), (194594400,4292340905189629,0), (207019175,1142476543732397,1), (224532000,4083626370661129,1), (246985200,3927090469764754,0),
  (251925575,985940642836022,0), (306860400,3509661400707754,0), (308058575,4899338165245397,0), (319285175,3490515057178022,0), (336798000,3300946866179254,1), (362993400,378943382780254,1),
  (364191575,3333979156281647,1), (392931000,170228848251754,0)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (5478756531373125, 253755909994879, [
  (42702575,2888501493651647,1), (56133000,2601794423440504,1), (82328400,5158547471414629,0), (98835575,1323142484687897,0), (110062175,5393075907993647,0), (130977000,2080008087119254,0),
  (168399000,1819114918958629,1), (187110000,4428046600564879,0), (188648375,1010070682895147,1), (224532000,4167153432404254,0), (243243000,1297328582637379,1), (244781375,4923468205304522,1),
  (246985200,4010617531507879,1), (250727400,1245149949005254,0), (267234575,2105821989169772,0), (278461175,696998881102397,0), (299376000,3645367096083004,1), (303118200,879899513580379,1),
  (323367575,540462980206022,0), (379500575,4453860502615397,0), (392931000,253755909994879,1)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (5478756531373125, 259943099753629, [
  (26195400,2816696147727754,1), (48826175,607284629600522,1), (82328400,5164734661173379,0), (93732575,450748728704147,0), (104959175,4520682152009897,0), (130977000,2086195276878004,0),
  (149865575,4364146251113522,1), (161092175,2955323143046147,1), (217225175,1389964134082397,0), (243243000,1303515772396129,1), (262131575,1233428233186022,0), (295811375,2485715440357022,0),
  (299376000,3651554285841754,1), (306860400,3599375652209629,1), (359251200,3234125216784754,1), (362993400,468657634282129,0), (392931000,259943099753629,1)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (5478756531373125, 317071485192754, [
  (7321775,4830041639947397,1), (52228175,4673505739051022,1), (104781600,5065327145716129,0), (112266000,5013148512084004,1), (119587775,1699323622019897,1), (160914600,1934609127788629,0),
  (175720775,133964613056147,0), (220627175,5456185243532897,1), (254469600,4021754473073629,0), (276760175,3890826234569147,0), (329313600,3499968136752379,0), (336798000,3447789503120254,0),
  (389026175,760108216641647,0), (392931000,317071485192754,0)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (5478756531373125, 323052435292879, [
  (52390800,5436558531241129,1), (56133000,2671090948738504,1), (59875200,5384379897609004,1), (64135175,883233292840772,1), (108523800,2305840513313629,1), (120268175,4796630815250147,0),
  (142721375,1978984599115397,1), (145945800,2044947345153004,0), (172141200,4601700393127129,1), (198854375,413625590151647,1), (210080975,4483559013457397,0), (224532000,4236449957702254,1),
  (288667175,100553788358897,0), (322346975,1352840995529897,0), (367253375,1196305094633522,1), (370477800,479588336189254,1), (392931000,323052435292879,1)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (5478756531373125, 332333219931004, [
  (50867375,3494846090009147,0), (52390800,5445839315879254,0), (59875200,5393660682247129,1), (62093975,2086022981941772,1), (89812800,5184946147718629,1), (112266000,5028410246822254,0),
  (164656800,4663159811397379,0), (172141200,4610981177765254,0), (174359975,4434061495387397,0), (220789800,1532441793469879,1), (252946175,51056270288897,1), (275399375,2712166585527272,1),
  (314344800,3619587138754879,1), (331532375,1146807576563522,0), (365212175,2399094783734522,0), (392931000,332333219931004,0)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (5478756531373125, 762549147822754, [
  (32836775,3236840277069272,0), (56133000,3110587661268379,1), (77743175,3080304376172897,0), (88969775,1671481268105522,0), (112266000,5458626174714004,1), (133876175,1514945367209147,1),
  (142203600,5249911640185504,1), (160914600,2380086790418629,1), (190009175,5428342889618522,0), (201235775,4019519781551147,1), (217047600,4728125303864254,0), (220789800,1962657721361629,0),
  (223688975,1201873565416397,0), (276922800,4310696234807254,0), (279821975,5115271087825772,0), (280665000,1545228652304629,0), (302275175,2297624871691022,1), (310602600,1336514117776129,1),
  (333055800,1179978216879754,1), (335954975,3549912078862022,1), (369634775,4802199286033022,1), (389188800,3528016730325379,0), (392087975,1984553069898272,1), (392931000,762549147822754,0)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (5478756531373125, 848963564786629, [
  (3742200,3562252513657129,1), (45764375,1567536480158522,0), (56133000,3197002078232254,0), (113123975,4072110894500522,1), (172141200,5127611522620879,0), (191710175,5167862200775147,1),
  (202078800,4918896988092379,0), (225389975,941392876573022,1), (228274200,1996893504693379,1), (247843175,3602503191811397,1), (258211800,1788178970164879,0), (280665000,1631643069268504,0),
  (281522975,4854790398982397,0), (284407200,4344932018139004,0), (314344800,4136217483610504,0), (326429375,4698254498086022,1), (337655975,3289431390018647,1), (360109175,471785173883897,0),
  (382562375,3132895489122272,0), (389188800,3614431147289254,1), (392931000,848963564786629,1)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (5478756531373125, 1050253471604629, [
  (14465975,5112177492946397,0), (36919175,2294531276811647,1), (70598975,3546818483982647,0), (93052175,729172267847897,1), (149185175,4642569790257272,1), (160914600,2667791114200504,1),
  (164656800,5381080063071004,0), (182864975,416100466055147,1), (216544775,1668387673226147,0), (224532000,4963650994014004,0), (254469600,4754936459485504,0), (276922800,4598400558589129,0),
  (310602600,1624218441558004,1), (317584175,5425249294739147,1), (329313600,4233150123164254,1), (333055800,1467682540661629,1), (351263975,1198779970537022,1), (384943775,2451067177708022,0),
  (385446600,1102432105236754,0), (389188800,3815721054107254,1), (392931000,1050253471604629,1)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (9861761756471625, 470238068144447, [
  (6981575,3376405206052771,1), (19228775,1247393210066896,1), (22834895,689597429349721,0), (24808055,5675276184882196,1), (25719120,2582915883167222,0), (28958495,9272467062687721,0),
  (33313055,4780402306108321,0), (33993455,969918373352821,0), (38578680,1709779664412422,0), (45560255,6939112812936196,0), (50391095,2009325004891096,1), (64297800,5537546480560697,0),
  (66992855,5250010008797446,1), (77947295,2471508079869721,1), (80464775,3465500738578771,0), (83526575,5613074303840896,1), (86588375,2186608615445146,0), (90016920,2504957292206972,0),
  (90194495,1628812834727971,0), (98291255,6621916217970946,0), (102876480,774276572889422,0), (103734455,7867191276748696,1), (107476655,7919369910380821,1), (109858055,156715399394446,0),
  (122105255,7031920659317446,0), (128595600,8889765891851447,1), (135577175,5247411389098771,0), (141700775,5254836016809271,0), (144218255,4962511924674196,0), (145306895,3410723485247971,0),
  (146599655,8347935921003571,1), (154314720,1998226450965347,0), (154492295,8567127430190221,0), (157554095,2568028240106221,1), (162589055,8843736060338071,0), (163677695,1289136116972596,0),
  (166739495,6866887684485721,0), (167174280,4555268234461547,0), (168712655,2848349184109321,1), (175380575,5724443719498396,0), (178986695,3880331187937096,1), (180279455,8817543623692696,1),
  (184021655,8869722257324821,1), (189464855,7971136064695696,0), (192893400,1093906795826447,0), (195588455,7978560692406196,1), (206542895,2627425261790221,0), (208516055,9328193018448196,1),
  (209060375,6194051422187521,1), (212666495,4349938890626221,0), (215183975,5343931549335271,1), (215728295,5639967955325596,1), (217701455,9339329960013946,1), (218612520,3635356861130597,1),
  (220763255,6770408772180946,1), (221851895,9506342835568471,0), (226206455,9730772832084196,0), (229948655,9782951465716321,1), (231472080,4477309643501297,1), (238453655,9745622087505196,1),
  (240222695,3097032964479346,1), (241515455,6319156399109446,1), (242740175,6663659124876646,0), (243284495,6530923280585596,1), (245257655,6371335032741571,1), (257191200,9591393210493697,0),
  (259886255,338618778301696,1), (261655295,6124424913435721,0), (264717095,2697959225039971,1), (282910320,4414942770733097,1), (285061055,416783608920571,0), (291184655,1281752737193821,0),
  (295769880,3970578802259672,1), (314998655,834212677977571,0), (321489000,5654484367001072,0), (331532375,6342543976397521,1), (335138495,9214926197931346,1), (340717775,9355086669932896,1),
  (346297055,7780158140808946,1), (347208120,9482251183149347,1), (349358855,3496147951850446,0), (360067680,5607709212424922,1), (360925655,1747441886369071,1), (367729655,517016083012321,0),
  (370111055,9476479332999571,1), (371880095,7544384963068846,1), (378003695,8409354091342096,1), (385786800,4718981275478072,0), (392768375,2129067750688771,1), (394605455,2217049589058196,1),
  (411505920,2972708837968472,1), (423930695,2462227295231596,0), (424365480,6387295122027422,0), (425223455,1396628227047946,0), (425903855,3160183547950321,1), (438151055,6605210805622321,1),
  (441212855,606111615538321,1), (443594255,9136802615244196,1), (450084600,8499972937050197,0), (454548695,7644617437160596,1), (472375175,81726659518396,1), (475803720,5038611498415097,1),
  (475981295,6384286883303221,0), (487139855,3234429825055321,0), (488228495,8114225139849721,0), (488663280,1592841777972047,1), (493807775,3537890858756146,0), (499931375,8690582489843146,0),
  (506599295,9422815773825346,0), (515240375,5707738307149771,0), (517077455,3651858894112321,0), (523201055,4516828022385571,1), (524425775,8291508750403771,0), (527487575,4007498561445271,1),
  (528031895,7733712969686596,1), (540101520,3674336156610722,0), (551437655,6313794167985196,1), (552961080,4945061189262797,0), (553819055,1552545408968446,0), (557561255,1604724042600571,0),
  (560623055,5038614358706821,1), (564229175,2336957326582771,1), (566066255,3282483665514946,0), (578680200,7915283504848322,0), (586206095,943890928434346,1), (589267895,9523048247917096,0),
  (592329695,4810265808677221,1), (597908975,2806565029271896,0), (600970775,237643841438896,1), (604399320,9599189069589722,1), (612673655,5101723694246071,1), (615735455,1675258005850321,1),
  (617258880,7010963849709422,0), (618116855,5060682002179696,0), (622403375,3265035790395271,1), (625465175,9700331858471146,0), (626009495,5279873511366346,1), (627302255,4214274443182696,0),
  (636487655,9370678388124946,0), (640774175,2429765172964021,0), (642978000,9552413915013572,1), (643835975,3719794237663396,0), (651796655,5530289704868821,1), (659689295,5749481214055471,0),
  (665812895,1897955589233596,1), (668697120,8663685978066722,0), (681121895,2774061659072596,0), (681556680,5646688507905047,1), (682414655,8140046345109571,1), (693369095,6219088916744596,1),
  (707275800,470238068144447,0)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (16436269594119375, 83376471311687, [
  (10206000,4395847733160437,0), (43042775,8781684580665091,0), (61236000,13095036533962937,1), (63454775,2504780570413216,1), (73660775,6155222528075716,1), (78763775,9409684341178216,1),
  (81648000,3139848212134187,1), (91854000,5308458222576062,0), (127575000,12541283050554812,0), (132678000,8980555344394187,1), (134896775,10192363845660091,0), (201235775,333076965091966,1),
  (226750775,10173802276383841,0), (236956775,3104937977011966,0), (250047000,7835925239025437,1), (285768000,2920202975698562,0), (306180000,9401284247989187,1), (316386000,11569894258431062,0),
  (328810775,14520303081905716,0), (333913775,10628560723651966,1), (336798000,9475530525094187,1), (349222775,4670296985975716,1), (377622000,15291488898319187,1), (413343000,371080795093562,0),
  (420664775,13072500678358216,1), (430870775,9576738464664466,0), (443961000,8306151660690437,0), (481900775,4246474487501341,1), (489888000,1985937322127312,0), (556227000,11436869678617937,0),
  (597051000,2960419709130437,0), (604372775,172210031364466,1), (609475775,1997431010195716,1), (614578775,14541958246061341,1), (627669000,5178527237642312,1), (632772000,10193244537109187,0),
  (634990775,13982017572894466,1), (655402775,12707456482591966,0), (658287000,6682014349018562,1), (665608775,2780110514677591,0), (670711775,15324637750543216,1), (678699000,13877716038444812,0),
  (680917775,11114255119713841,1), (683802000,6743886246606062,0), (699111000,3922527716616062,0), (704214000,14654208353167937,0), (716638775,1737569040328216,1), (721741775,3562790019159466,1),
  (760347000,16219567362131687,0), (772771775,2520248544810091,1), (775656000,535041323700437,0), (777874775,4345469523641341,1), (811377000,7053245734543562,0), (864625775,3930927809805091,1),
  (867510000,8618604743507312,0), (895243775,2019086174351341,0), (900346775,3129686736046966,1), (913437000,1583769987808562,0), (930964775,10507910523356341,0), (964467000,14570681291424812,1),
  (974673000,16024670884731062,1), (1002406775,7476187541568841,1), (1035909000,13314681770398562,0), (1038127775,5245705633539466,0), (1046115000,15483291780840437,0), (1056321000,8361836368519187,1),
  (1058539775,8258867046050716,1), (1073848775,156742056967591,0), (1094260775,6028385138021341,1), (1099363775,12855949036801966,0), (1107351000,2768616826609187,0), (1178793000,83376471311687,1)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (16436269594119375, 235856325588437, [
  (857975,3336682606753591,1), (1878575,3558802719092716,1), (22290575,7286584548739591,0), (41681975,7933764597504841,1), (48988800,16362147712794437,1), (51887975,2294141132404216,1),
  (64297800,13540789182804437,0), (93732575,6398722818358966,0), (100018800,8625066919477562,0), (105121800,1491237127638812,1), (107163000,2639579546862812,0), (118226975,1010299257463591,0),
  (133535975,11488305113906716,1), (143741975,3704820397399216,0), (147987000,3453195000138437,1), (165174575,16230167345012716,0), (179462975,2903579323641091,0), (183708000,13544501496659687,0),
  (184565975,14018865725235466,0), (199874975,4487499901881091,1), (205998575,7964081827322716,0), (215183975,16394746592595466,0), (216204575,10185282950713966,0), (221307575,576577255375216,1),
  (224532000,6497292361443437,1), (262131575,8746761331804591,1), (273520800,6187314154530062,0), (280665000,8062651370407187,0), (287646575,12155902888875841,1), (291728975,4468938332604841,1),
  (295974000,238949920467812,0), (297852575,10089381509453341,1), (312140975,6052858910844841,1), (321489000,16022470995039062,0), (331695000,8901015582717812,0), (332552975,6207538654813591,1),
  (350065800,15662995270055687,0), (352964975,16366904238681091,1), (369294575,4913797276258966,1), (382725000,3307796040807812,1), (419303975,4363756106706091,1), (420324575,7444357887587716,0),
  (428652000,11279990044957187,0), (430530575,11094799845250216,1), (443961000,12031733600645312,0), (447022800,15898108480888187,1), (450942575,9820238754947716,1), (465230975,1495993653525466,0),
  (489888000,4282278427810937,0), (494991000,6438514058735312,0), (498052800,12448750190385062,1), (500094000,13597092609609062,1), (505197000,14324087406262187,0), (512178575,15286620906803341,1),
  (521363975,2278673158007341,1), (528670800,13952237301761312,0), (558105575,5272654282266466,1), (574597800,5488161711791312,0), (579700800,13361360679800687,1), (583620575,15113379593558341,1),
  (605215800,6277028406031937,1), (612360000,291541033417187,0), (615421800,4157915913660062,1), (619341575,12168277268393341,1), (635833800,14926719688764437,0), (658287000,8978355454702187,0),
  (661348800,7842387414995687,1), (669350975,10903615681704841,1), (679556975,8837094302282341,1), (694865975,2878830564606091,1), (707275800,10097618082060062,1), (719523000,12699950094590312,1),
  (720380975,7002592538812966,1), (724626000,3422259051344687,1), (741813575,3806290309442716,1), (746916575,16350817545308341,1), (748099800,1621168112572562,1), (757122575,12140434914478966,0),
  (772431575,2609069091124591,1), (781616975,12468974690668591,1), (790965000,10014709739292812,0), (809335800,5342762752460687,1), (823461575,137286782503966,1), (855262800,13314956756610062,0),
  (867510000,910260009292187,0), (872613000,13071181480115312,1), (879594575,919966286985841,1), (883676975,3237687570613591,1), (918540000,6036346724416562,0), (926704800,15632059321261937,0),
  (936910800,4222881406126937,1), (964467000,9720818225752187,1), (971448575,3045265969116466,1), (986757575,13523271825559591,1), (993043800,5788240415090687,1), (1003249800,10100711676939437,1),
  (1005291000,11249054096163437,1), (1044073800,3053502541723187,1), (1047993575,3268004800431466,0), (1062281975,16382372213077966,0), (1063302575,12316769822603341,0), (1064485800,244518391250687,0),
  (1068405575,1993443710128966,0), (1071630000,1405235189992187,1), (1086939000,10732423751307812,1), (1107351000,5064957932292812,1), (1108208975,6368405588541091,0), (1120618800,1809877400214437,0),
  (1143929975,9140266600461091,0), (1149032975,14538589664970466,0), (1151236800,5457225762997562,1), (1178793000,235856325588437,1)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (16436269594119375, 987256148512187, [
  (25515000,15341536388812187,1), (61236000,3279609954129062,0), (69918575,5965963268010841,0), (75021575,4218082161163966,1), (85227575,12870867038775841,0), (100536575,8341844135370841,0),
  (136257575,10399084730155216,1), (147987000,10636178577282812,0), (168399000,5683333175403437,0), (193914000,3601343821584062,0), (238317575,8314001781456466,1), (255150000,1605975124387187,0),
  (258729575,14185644862510216,1), (314862575,14968324366992091,0), (321489000,9627666646606562,1), (345480575,15200343982945216,0), (347004000,15406501881279062,1), (381201575,12255241657780216,0),
  (391407575,2327895689865841,1), (447540575,3110575194347716,1), (469476000,6413421566935937,0), (484785000,3592063036945937,1), (489888000,14323743673497812,0), (505197000,15075487229185937,1),
  (513879575,1112112902271466,1), (544497575,8490336689580841,0), (564909575,784191845057716,1), (612360000,11047626696239687,0), (683802000,8362386340942187,1), (699111000,1253305308138437,1),
  (729729000,4900653670921562,1), (745038000,4937776809474062,1), (790965000,7193007476538437,0), (809853575,3354969189818341,0), (811377000,4384023326065937,0), (850677575,5808189929162716,1),
  (852201000,13058463367833437,1), (857304000,8068494827401562,1), (865986575,4137648694300216,1), (872613000,2388654628869062,1), (876192575,6358849817691466,1), (917016575,15958274728392091,1),
  (944055000,1847275524978437,0), (1024179575,2835245250083341,1), (1039488575,9740149020848341,1), (1046115000,2809383532464062,0), (1065003575,11720049743648341,1), (1080312575,3617924754565216,1),
  (1086939000,7196101071417812,0), (1116033575,10677508269298966,0), (1146651575,8051046216709591,1), (1153278000,10215449673687812,1), (1172166575,11460187773780841,1), (1178793000,987256148512187,1)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (49308808782358125, 1, [
  (59712575,32727834238212068,1), (74341175,7307971354046318,1), (88969775,18333749743797443,0), (98835575,17992010629455818,1), (129453575,16340030963869568,1), (135577175,42593514548197568,1),
  (150886175,48199108469625068,0), (180823775,21953255752666193,0), (182184575,38983083084308318,1), (251925575,39746169821220818,0), (287986775,48329245694217443,0), (319965575,18686007080728943,1),
  (365212175,13052777045045693,0), (405015575,3616075225000193,0), (450942575,33296024497723943,1), (457066175,48830201825017568,0), (471694775,12691032683817443,1), (472375175,30853321980969443,1),
  (502312775,4607469264010568,0), (517621775,10213063185438068,1), (518982575,27242890517080193,1), (533611175,31837085152610693,0), (564229175,2314909218735068,0), (578857775,24059993865520568,1),
  (580218575,34658237442942068,1), (588723575,28005977253992693,1), (640774175,328821306176318,0), (641454575,29210416860362693,0), (655402775,41368657215623693,1), (702690575,47345070043258943,1),
  (717319175,19781345907686318,1), (772431575,43820434277357693,0), (823801775,10844156540830568,0), (840471575,46342745302341443,1), (855100175,48793078686465068,1), (885718175,38565654015251318,0),
  (886398575,28857747044113943,1), (901707575,28031757211320818,0), (910212575,10660190765337068,0), (946273775,25674850392554318,1), (971448575,11643953936978318,1), (976891775,19735148224154318,1),
  (1047993575,37528062292708943,0), (1145290775,38519456331719318,0), (1146651575,36254532400699568,0), (1170465575,906086110667693,0), (1176589175,10008679683740693,0), (1237825175,28143332866636943,0),
  (1298380775,13108667992533068,0), (1299061175,44134124798126318,0), (1344307775,49220201019477443,1), (1345668575,4078052060320193,0), (1374925775,2547135074346818,0), (1391595575,35901862584450818,0),
  (1415409575,17704306305673943,1), (1482088775,26779263764491193,1), (1507263575,38474702325797693,0), (1589932175,28440317975056943,1), (1605921575,9330976165498943,1), (1614426575,39124357250466443,0),
  (1667157575,21034045594174568,0), (1690971575,19987379326652693,0), (1706280575,19161389493859568,1), (1736898575,23940993582493943,0), (1743022175,35187448406973818,1), (1743702575,23335680184429568,0),
  (1757650775,7623724271401193,1), (1758331175,47224626082621943,0), (1850185175,35837103331642568,0), (1864813775,12561101698883693,1), (1865494175,13572500984780693,1), (1911421175,4662947732180693,1),
  (1941358775,27725903797579943,0), (1972657175,20653739663670068,1), (2017903775,25739815885021193,0), (2111118575,16375091705835818,1), (2125066775,9238580798434943,1), (2196168575,27031494866989568,1),
  (2216920775,47159866829813693,0), (2232229775,24895264482951818,1), (2247538775,45507887164227443,0), (2264208575,25266083389159568,1), (2356062575,18166283140993943,0), (2386680575,37952915989476443,1),
  (2401309175,10389191853903818,0), (2431246775,33452147919303068,1), (2456421575,34428280223575193,0), (2471730575,12163677876713318,0), (2493843575,38602570914145193,1), (2569027775,13155071915723693,1),
  (2570388575,19465592990331443,0), (2578893575,19244916555602693,1), (2585017175,30491371380082568,0), (2594202575,1268036711554568,0), (2614954775,4245518663123693,0), (2660881775,10342994170371818,1),
  (2691499775,2259430750564943,0), (2793219575,22688087656347068,1), (2829280775,29127302277936818,0), (2845270175,3586376714158193,1), (2907186575,7725400423103318,1), (2967061775,4542503771543693,0),
  (2982370775,3716513938750568,1), (3105523175,263855813709443,0), (3114708575,13917746173318943,1), (3130017575,10947895089118943,1), (3136821575,12486442942461443,1), (3145326575,37992101524615193,1),
  (3167439575,15122185779688943,0), (3212005775,14909140212329318,1), (3257932775,10287309462543068,1), (3274602575,39354314469833318,1), (3298416575,29732203196683943,1), (3313725575,7467600849822068,1),
  (3334477775,36171417818273693,0), (3344343575,46548984960966443,0), (3456949775,48858250418590568,0), (3472939175,31892769860439443,0), (3488928575,6351844296660818,0), (3536379000,1,0)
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

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73 ++ (orbList_74 ++ (orbList_75 ++ (orbList_76 ++ (orbList_77 ++ (orbList_78 ++ (orbList_79 ++ (orbList_80 ++ (orbList_81 ++ (orbList_82 ++ (orbList_83 ++ (orbList_84 ++ (orbList_85 ++ (orbList_86))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (forall_append orbList_25_ok (forall_append orbList_26_ok (forall_append orbList_27_ok (forall_append orbList_28_ok (forall_append orbList_29_ok (forall_append orbList_30_ok (forall_append orbList_31_ok (forall_append orbList_32_ok (forall_append orbList_33_ok (forall_append orbList_34_ok (forall_append orbList_35_ok (forall_append orbList_36_ok (forall_append orbList_37_ok (forall_append orbList_38_ok (forall_append orbList_39_ok (forall_append orbList_40_ok (forall_append orbList_41_ok (forall_append orbList_42_ok (forall_append orbList_43_ok (forall_append orbList_44_ok (forall_append orbList_45_ok (forall_append orbList_46_ok (forall_append orbList_47_ok (forall_append orbList_48_ok (forall_append orbList_49_ok (forall_append orbList_50_ok (forall_append orbList_51_ok (forall_append orbList_52_ok (forall_append orbList_53_ok (forall_append orbList_54_ok (forall_append orbList_55_ok (forall_append orbList_56_ok (forall_append orbList_57_ok (forall_append orbList_58_ok (forall_append orbList_59_ok (forall_append orbList_60_ok (forall_append orbList_61_ok (forall_append orbList_62_ok (forall_append orbList_63_ok (forall_append orbList_64_ok (forall_append orbList_65_ok (forall_append orbList_66_ok (forall_append orbList_67_ok (forall_append orbList_68_ok (forall_append orbList_69_ok (forall_append orbList_70_ok (forall_append orbList_71_ok (forall_append orbList_72_ok (forall_append orbList_73_ok (forall_append orbList_74_ok (forall_append orbList_75_ok (forall_append orbList_76_ok (forall_append orbList_77_ok (forall_append orbList_78_ok (forall_append orbList_79_ok (forall_append orbList_80_ok (forall_append orbList_81_ok (forall_append orbList_82_ok (forall_append orbList_83_ok (forall_append orbList_84_ok (forall_append orbList_85_ok (orbList_86_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [22944, 30504, 39954, 41844, 77754, 88884, 98754, 125004, 145584] [
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,1,4),(139,11,4),(168,16,1),(100,12,4),(125,20,4),(106,0,1),(146,14,15),(22,0,8),(54,3,1),(91,103,31),(145,43,49),(118,222,38),(120,196,3),(115,15,64),(171,46,55),(154,90,15),(169,99,113),(157,45,49),(173,0,2),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,1,5),(133,0,10),(161,0,4),(98,3,21),(130,1,7),(104,0,2),(149,4,6),(13,7,1),(55,8,3),(91,79,25),(145,60,74),(118,191,19),(120,195,22),(115,49,104),(171,35,44),(154,46,94),(169,118,143),(157,93,97),(173,0,4),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,2,3),(140,5,4),(165,13,1),(96,6,7),(128,2,8),(114,7,9),(144,8,10),(32,0,3),(60,6,7),(91,82,47),(145,211,227),(118,27,111),(120,192,42),(115,0,79),(171,104,3),(154,47,109),(169,148,22),(157,36,41),(173,0,5),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,0,3),(137,0,1),(167,3,6),(95,9,14),(124,0,8),(111,13,14),(153,9,10),(16,0,6),(46,1,4),(91,107,70),(145,98,117),(118,134,231),(120,191,48),(115,38,3),(171,77,88),(154,92,45),(169,0,27),(157,84,90),(173,0,6),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,2,4),(134,7,6),(160,0,13),(93,8,11),(126,14,10),(107,1,4),(148,6,9),(24,0,3),(66,2,5),(91,90,14),(145,82,118),(118,92,24),(120,186,110),(115,42,76),(171,50,76),(154,51,63),(169,106,7),(157,115,125),(173,0,10),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(81,4,3),(141,0,3),(163,4,1),(97,1,8),(127,2,12),(109,6,8),(147,4,6),(25,0,2),(58,1,4),(90,59,21),(145,21,55),(118,108,62),(120,235,197),(117,47,7),(170,10,25),(156,36,56),(169,18,87),(157,102,114),(173,0,11),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,3,5),(135,11,5),(159,9,5),(94,10,3),(129,14,12),(105,9,12),(151,5,8),(35,2,3),(75,1,3),(92,19,52),(145,119,155),(118,50,30),(120,124,100),(116,53,29),(172,2,18),(155,13,35),(169,133,58),(157,53,69),(173,0,12),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,4,3),(137,6,8),(167,15,16),(95,6,18),(124,6,11),(111,13,1),(153,7,10),(16,9,2),(46,0,6),(91,105,1),(145,101,150),(118,1,35),(120,174,214),(115,36,43),(171,66,101),(154,58,24),(169,93,25),(157,135,2),(173,0,14),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,4,5),(138,0,8),(162,1,5),(102,9,10),(119,3,9),(113,0,1),(142,6,7),(36,4,5),(48,8,9),(90,69,24),(145,179,6),(118,89,171),(120,229,71),(117,14,41),(170,63,19),(156,41,42),(169,32,137),(157,62,85),(173,0,17),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [145794, 155034, 164694, 174144, 181704, 202284, 221394, 238404, 259404] [
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,1,3),(137,7,13),(167,12,18),(95,2,3),(124,14,22),(111,13,2),(153,6,10),(16,4,5),(46,7,8),(91,19,66),(145,40,107),(118,22,105),(120,171,24),(115,94,23),(171,65,107),(154,104,105),(169,0,101),(157,71,90),(173,0,18),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,0,3),(137,5,1),(167,1,4),(95,15,19),(124,16,1),(111,0,6),(153,2,8),(34,2,1),(73,0,4),(90,70,37),(145,94,157),(118,169,31),(120,227,87),(117,55,27),(170,31,70),(156,43,53),(169,70,14),(157,12,32),(173,0,19),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,0,3),(140,9,10),(165,6,11),(96,13,5),(128,0,10),(114,7,2),(144,3,10),(32,7,5),(60,5,2),(91,27,106),(145,95,165),(118,177,59),(120,167,58),(115,108,82),(171,91,30),(154,106,22),(169,66,16),(157,108,133),(173,0,22),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,2,3),(136,5,11),(166,12,23),(99,12,6),(122,10,19),(108,3,10),(143,7,14),(30,9,2),(72,8,3),(91,29,15),(145,0,77),(118,17,153),(120,165,76),(115,67,53),(171,51,100),(154,107,41),(169,88,63),(157,51,77),(173,0,23),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,3,4),(134,13,2),(160,11,4),(93,0,19),(126,6,19),(107,1,8),(148,2,9),(24,2,1),(66,0,8),(91,12,10),(145,23,108),(118,216,137),(120,164,89),(115,99,98),(171,40,93),(154,65,6),(169,106,85),(157,98,125),(173,0,26),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,1,2),(131,3,4),(164,3,14),(101,14,3),(121,12,10),(112,0,3),(150,1,4),(23,2,1),(69,0,3),(90,6,26),(145,112,200),(118,71,41),(120,219,193),(117,51,4),(170,49,14),(156,49,29),(169,54,37),(157,30,57),(173,0,29),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,4,3),(132,7,1),(158,12,8),(103,0,2),(123,11,13),(110,0,5),(152,11,4),(17,6,2),(63,0,1),(91,38,3),(145,20,120),(118,156,168),(120,158,168),(115,61,17),(171,67,20),(154,111,3),(169,75,76),(157,75,104),(173,0,31),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,3,5),(133,6,4),(161,2,1),(98,14,2),(130,6,14),(104,0,8),(149,16,6),(13,4,11),(55,7,13),(91,21,16),(145,184,51),(118,202,7),(120,156,210),(115,44,35),(171,11,87),(154,68,101),(169,118,134),(157,59,97),(173,0,32),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,1,3),(140,2,6),(165,10,12),(96,3,4),(128,12,16),(114,6,1),(144,4,11),(21,0,2),(52,2,3),(92,37,1),(145,222,100),(118,154,12),(120,106,203),(116,1,12),(172,37,25),(155,22,52),(169,148,23),(157,8,41),(173,0,34),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [278304, 323454, 353484, 353904, 361254, 363144, 382044, 400734, 400944] [
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(81,0,3),(141,10,9),(163,11,2),(97,10,6),(127,5,10),(109,0,7),(147,5,2),(15,0,5),(74,2,5),(92,41,20),(145,39,158),(118,70,206),(120,103,4),(116,7,38),(172,52,41),(155,25,11),(169,59,95),(157,43,81),(173,0,38),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,4,5),(138,7,8),(162,0,11),(102,14,11),(119,1,20),(113,10,2),(142,5,12),(38,0,2),(47,2,1),(91,46,81),(145,75,219),(118,173,165),(120,148,139),(115,80,111),(171,86,75),(154,79,17),(169,73,139),(157,14,52),(173,0,43),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,6,5),(138,6,4),(162,3,2),(102,15,13),(119,6,13),(113,0,8),(142,14,7),(36,0,2),(48,7,5),(90,27,20),(145,66,226),(118,101,159),(120,208,30),(117,9,71),(170,53,52),(156,57,48),(169,32,127),(157,38,85),(173,0,44),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,1,5),(133,0,10),(161,6,4),(98,15,5),(130,4,12),(104,14,7),(149,17,10),(41,3,4),(51,0,3),(92,49,43),(145,19,175),(118,210,25),(120,96,150),(116,45,34),(172,0,51),(155,30,19),(169,118,71),(157,46,97),(173,0,45),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,1,3),(136,15,13),(166,18,17),(99,3,1),(122,8,13),(108,3,13),(143,4,14),(30,0,8),(72,0,10),(91,57,49),(145,180,109),(118,2,74),(120,145,225),(115,5,109),(171,31,29),(154,83,78),(169,21,123),(157,87,140),(173,0,46),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,0,5),(133,12,11),(161,13,12),(98,1,23),(130,5,15),(104,0,12),(149,12,6),(13,0,13),(55,6,5),(91,76,73),(145,70,231),(118,109,193),(120,144,230),(115,41,40),(171,111,110),(154,13,11),(169,26,128),(157,138,37),(173,0,47),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,5,3),(136,16,6),(166,14,20),(99,0,10),(122,14,24),(108,3,14),(143,3,14),(30,4,11),(72,7,11),(91,80,5),(145,130,54),(118,26,143),(120,143,33),(115,63,95),(171,27,36),(154,18,44),(169,88,49),(157,27,77),(173,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(81,6,3),(141,12,11),(163,0,5),(97,4,5),(127,13,9),(109,6,3),(147,9,6),(25,0,1),(58,3,4),(90,38,11),(145,89,24),(118,10,170),(120,204,116),(117,6,48),(170,61,69),(156,59,24),(169,18,147),(157,56,114),(173,0,49),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,3,2),(131,0,11),(164,0,6),(101,13,15),(121,17,11),(112,10,6),(150,10,6),(26,5,6),(50,2,3),(91,84,42),(145,177,122),(118,181,97),(120,140,72),(115,83,37),(171,58,70),(154,19,75),(169,141,114),(157,58,121),(173,0,50),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [429504, 436854, 457434, 465204, 495654, 514554, 521904, 542484, 542694] [
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,6,4),(139,12,9),(168,15,5),(100,0,19),(125,9,7),(106,11,8),(146,7,4),(43,0,2),(56,5,4),(92,5,8),(145,237,182),(118,100,85),(120,88,77),(116,28,30),(172,1,11),(155,34,29),(169,38,29),(157,50,110),(173,0,54),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,1,3),(137,3,13),(167,7,2),(95,11,12),(124,2,3),(111,13,11),(153,12,10),(16,9,10),(46,5,6),(91,71,97),(145,166,123),(118,132,133),(120,135,137),(115,87,106),(171,34,57),(154,87,88),(169,93,94),(157,89,2),(173,0,55),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,0,5),(138,12,2),(162,14,9),(102,12,3),(119,0,4),(113,0,12),(142,10,7),(36,4,1),(48,4,9),(90,46,17),(145,12,215),(118,228,37),(120,200,5),(117,45,11),(170,45,62),(156,63,10),(169,32,56),(157,24,85),(173,0,56),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,2,3),(136,3,11),(166,7,3),(99,22,15),(122,17,4),(108,3,1),(143,0,14),(30,3,6),(72,6,2),(91,78,45),(145,133,96),(118,124,190),(120,133,205),(115,59,18),(171,18,54),(154,91,23),(169,21,46),(157,74,140),(173,0,57),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,0,2),(131,5,8),(164,5,7),(101,0,11),(121,8,3),(112,7,4),(150,0,9),(39,0,2),(49,1,2),(92,11,23),(145,68,48),(118,161,48),(120,84,215),(116,33,46),(172,23,42),(155,36,26),(169,82,117),(157,111,29),(173,0,59),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,0,5),(135,12,10),(159,14,1),(94,7,11),(129,4,15),(105,9,8),(151,9,8),(35,0,1),(75,0,2),(92,14,44),(145,129,115),(118,72,8),(120,82,18),(116,47,19),(172,33,6),(155,37,39),(169,133,35),(157,0,69),(173,0,61),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,3,4),(139,0,13),(168,13,2),(100,10,16),(125,16,11),(106,0,14),(146,1,15),(22,3,4),(54,2,5),(91,95,50),(145,52,45),(118,106,54),(120,128,83),(115,6,75),(171,105,42),(154,98,5),(169,38,98),(157,39,110),(173,0,62),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,5,3),(132,4,10),(158,13,4),(103,9,6),(123,10,8),(110,3,2),(152,2,1),(14,2,1),(64,4,2),(90,60,56),(145,143,141),(118,201,198),(120,188,175),(117,66,60),(170,16,54),(156,68,28),(169,130,61),(157,122,44),(173,0,67),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,6,4),(139,2,9),(168,12,3),(100,3,2),(125,0,22),(106,0,15),(146,0,15),(22,7,5),(54,8,7),(91,13,8),(145,234,233),(118,126,123),(120,126,120),(115,65,56),(171,102,48),(154,32,84),(169,99,17),(157,127,49),(173,0,68),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [571044, 589944, 599184, 608844, 655884, 684234, 693684, 741144, 750384] [
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,2,5),(133,5,7),(161,18,9),(98,11,4),(130,13,19),(104,0,1),(149,5,6),(13,9,10),(55,4,1),(91,17,64),(145,198,210),(118,120,179),(120,125,187),(115,33,85),(171,90,41),(154,33,20),(169,26,122),(157,107,37),(173,0,69),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,7,3),(136,8,2),(166,19,15),(99,7,14),(122,15,7),(108,3,4),(143,13,14),(30,1,7),(72,5,9),(91,22,104),(145,10,36),(118,40,131),(120,122,221),(115,55,22),(171,5,80),(154,39,49),(169,88,40),(157,149,77),(173,0,72),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,6,3),(136,7,4),(166,2,1),(99,19,5),(122,16,9),(108,8,11),(143,6,9),(42,0,2),(53,4,2),(90,71,61),(145,61,92),(118,184,58),(120,179,62),(117,32,26),(170,1,50),(156,71,17),(169,146,105),(157,83,19),(173,0,73),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,0,2),(131,7,8),(164,2,4),(101,1,17),(121,5,13),(112,10,11),(150,5,6),(26,1,4),(50,0,7),(91,28,32),(145,63,97),(118,194,87),(120,119,31),(115,77,81),(171,37,109),(154,42,82),(169,141,107),(157,34,121),(173,0,74),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,6,4),(139,6,9),(168,10,18),(100,6,7),(125,14,15),(106,2,7),(146,8,13),(37,0,1),(71,0,1),(90,10,68),(145,230,42),(118,164,167),(120,166,170),(117,1,56),(170,58,43),(156,1,2),(169,5,6),(157,47,141),(173,0,77),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,2,5),(133,8,7),(161,14,5),(98,17,8),(130,3,10),(104,5,9),(149,15,1),(31,0,1),(76,1,3),(90,15,31),(145,194,13),(118,148,215),(120,162,233),(117,52,2),(170,51,37),(156,5,33),(169,91,109),(157,33,129),(173,0,79),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,4,3),(140,1,3),(165,8,4),(96,14,16),(128,4,9),(114,0,3),(144,2,5),(29,0,1),(68,0,1),(90,16,45),(145,105,167),(118,234,76),(120,160,20),(117,28,54),(170,21,13),(156,7,46),(169,116,145),(157,130,72),(173,0,81),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,2,3),(132,0,3),(158,10,11),(103,8,13),(123,16,9),(110,0,4),(152,0,4),(17,4,5),(63,4,6),(91,62,85),(145,213,57),(118,64,20),(120,108,65),(115,101,13),(171,9,14),(154,52,71),(169,75,129),(157,4,104),(173,0,85),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,1,3),(132,12,5),(158,14,2),(103,1,10),(123,0,12),(110,3,8),(152,8,1),(14,0,5),(64,3,1),(90,23,49),(145,27,121),(118,213,185),(120,154,127),(117,61,20),(170,3,11),(156,9,31),(169,130,47),(157,91,44),(173,0,86),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [758154, 769704, 795954, 797844, 807084, 862104, 873234, 920484, 958494] [
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,1,5),(133,0,10),(161,0,4),(98,3,21),(130,9,7),(104,0,6),(149,0,6),(13,12,6),(55,12,10),(91,44,101),(145,144,235),(118,107,96),(120,105,92),(115,91,29),(171,74,83),(154,8,57),(169,118,42),(157,145,97),(173,0,87),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,4,5),(133,1,2),(161,11,20),(98,10,16),(130,18,20),(104,14,4),(149,2,10),(41,0,2),(51,5,1),(92,48,30),(145,32,132),(118,232,5),(120,57,68),(116,39,25),(172,31,39),(155,48,28),(169,118,53),(157,143,97),(173,0,89),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,4,2),(131,1,9),(164,8,15),(101,16,12),(121,4,7),(112,10,2),(150,2,6),(26,3,8),(50,6,5),(91,55,67),(145,11,127),(118,176,11),(120,99,169),(115,12,25),(171,15,39),(154,12,7),(169,82,24),(157,68,29),(173,0,92),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,1,3),(136,1,13),(166,22,13),(99,18,16),(122,23,11),(108,3,12),(143,5,14),(30,9,5),(72,4,3),(91,75,91),(145,140,7),(118,45,119),(120,98,176),(115,50,68),(171,96,6),(154,61,55),(169,88,28),(157,120,77),(173,0,93),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,0,3),(136,18,17),(166,5,21),(99,4,9),(122,0,12),(108,8,15),(143,2,9),(42,3,1),(53,3,5),(90,30,53),(145,190,62),(118,197,44),(120,149,13),(117,30,50),(170,60,2),(156,13,21),(169,146,100),(157,54,19),(173,0,95),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,2,5),(133,3,7),(161,10,15),(98,19,13),(130,0,24),(104,0,11),(149,13,6),(13,4,5),(55,2,13),(91,69,93),(145,85,225),(118,0,212),(120,93,73),(115,24,54),(171,62,99),(154,21,1),(169,118,111),(157,131,97),(173,0,98),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,4,5),(138,0,8),(162,1,5),(102,9,10),(119,8,9),(113,0,7),(142,0,7),(36,7,8),(48,2,3),(90,43,2),(145,26,168),(118,14,15),(120,141,142),(117,37,68),(170,15,48),(156,18,19),(169,32,33),(157,118,85),(173,0,99),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(81,5,3),(141,4,2),(163,12,7),(97,12,3),(127,1,8),(109,6,2),(147,0,6),(25,4,3),(58,0,2),(90,51,63),(145,44,208),(118,152,21),(120,136,11),(117,33,46),(170,24,64),(156,23,67),(169,18,64),(157,137,114),(173,0,103),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,3,4),(139,5,13),(168,20,17),(100,1,8),(125,12,6),(106,0,9),(146,6,15),(22,0,1),(54,6,1),(91,9,96),(145,2,183),(118,151,103),(120,86,39),(115,52,28),(171,63,19),(154,76,95),(169,99,2),(157,67,49),(173,0,104),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [966054, 968154, 977604, 1005534, 1022754, 1032204, 1071894, 1109904, 1118934] [
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,3,5),(133,6,4),(161,2,1),(98,14,2),(130,17,14),(104,0,13),(149,11,6),(13,7,3),(55,11,3),(91,99,88),(145,31,214),(118,116,84),(120,85,54),(115,84,74),(171,52,8),(154,29,64),(169,118,31),(157,116,97),(173,0,106),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,2,3),(137,12,11),(167,20,19),(95,7,1),(124,13,9),(111,10,8),(153,0,13),(44,0,1),(77,0,1),(92,17,15),(145,5,193),(118,166,128),(120,37,7),(116,5,2),(172,43,26),(155,2,20),(169,93,4),(157,21,2),(173,0,107),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,0,5),(133,9,11),(161,17,19),(98,20,18),(130,25,23),(104,14,10),(149,14,10),(41,3,1),(51,4,3),(92,21,27),(145,151,110),(118,3,235),(120,35,29),(116,37,42),(172,24,7),(155,4,31),(169,118,43),(157,112,97),(173,0,109),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,0,3),(140,0,10),(165,3,9),(96,0,8),(128,17,6),(114,0,8),(144,9,5),(29,0,2),(68,2,1),(90,65,35),(145,172,137),(118,125,178),(120,129,189),(117,53,29),(170,0,57),(156,26,14),(169,116,68),(157,82,72),(173,0,111),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,1,5),(135,4,9),(159,0,8),(94,14,16),(129,18,8),(105,0,11),(151,6,4),(20,0,4),(61,7,8),(91,0,98),(145,192,160),(118,99,195),(120,80,159),(115,27,10),(171,25,2),(154,38,43),(169,133,90),(157,78,69),(173,0,114),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,2,3),(132,11,3),(158,6,15),(103,14,4),(123,6,15),(110,0,11),(152,5,4),(17,0,3),(63,3,5),(91,4,6),(145,103,73),(118,180,46),(120,78,194),(115,96,100),(171,92,79),(154,40,62),(169,9,119),(157,25,17),(173,0,116),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,0,5),(138,9,2),(162,15,12),(102,8,16),(119,15,10),(113,10,9),(142,13,12),(38,3,1),(47,0,3),(91,34,110),(145,99,90),(118,114,75),(120,74,34),(115,58,19),(171,7,1),(154,85,56),(169,124,110),(157,150,147),(173,0,118),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(81,1,3),(141,1,8),(163,6,8),(97,7,13),(127,3,7),(109,0,1),(147,1,2),(15,3,1),(74,0,4),(92,33,51),(145,59,64),(118,113,155),(120,25,63),(116,52,13),(172,12,14),(155,9,27),(169,59,72),(157,80,81),(173,0,1),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,4,3),(136,14,9),(166,0,4),(99,8,2),(122,20,5),(108,8,9),(143,8,9),(42,3,4),(53,1,5),(90,14,44),(145,22,37),(118,88,147),(120,115,184),(117,59,23),(170,35,47),(156,32,62),(169,146,11),(157,15,19),(173,0,3),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [1138044, 1147284, 1147704, 1204194, 1230654, 1232544, 1251234, 1251654, 1270134] [
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,1,4),(134,5,8),(160,12,1),(93,5,12),(126,2,13),(107,1,3),(148,7,9),(24,7,6),(66,7,1),(91,52,26),(145,171,186),(118,175,42),(120,69,161),(115,72,46),(171,56,69),(154,93,53),(169,12,51),(157,55,60),(173,0,7),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,0,4),(134,3,11),(160,18,7),(93,14,4),(126,4,15),(107,5,7),(148,3,5),(19,2,6),(59,0,5),(90,19,13),(145,223,3),(118,81,205),(120,114,8),(117,44,35),(170,29,41),(156,35,20),(169,80,115),(157,148,6),(173,0,8),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,0,3),(132,2,8),(158,9,1),(103,15,7),(123,4,14),(110,9,10),(152,6,7),(33,0,3),(65,0,2),(92,40,35),(145,173,197),(118,189,68),(120,15,130),(116,14,11),(172,38,45),(155,10,1),(169,9,55),(157,9,17),(173,0,9),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,2,3),(140,8,4),(165,0,15),(96,17,1),(128,5,7),(114,7,11),(144,6,10),(32,2,6),(60,3,4),(91,68,53),(145,1,50),(118,237,4),(120,64,70),(115,88,70),(171,95,17),(154,102,50),(169,66,135),(157,119,133),(173,0,13),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,3,5),(135,11,5),(159,3,5),(94,2,1),(129,5,9),(105,0,3),(151,1,4),(20,8,1),(61,6,3),(91,54,83),(145,80,142),(118,110,182),(120,60,117),(115,20,57),(171,0,47),(154,60,48),(169,133,83),(157,48,69),(173,0,15),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,4,2),(131,2,9),(164,12,13),(101,5,4),(121,15,6),(112,10,1),(150,3,6),(26,1,7),(50,8,7),(91,74,2),(145,206,28),(118,224,55),(120,59,121),(115,60,97),(171,84,13),(154,103,97),(169,141,89),(157,99,121),(173,0,16),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,1,4),(134,9,8),(160,9,16),(93,10,15),(126,17,7),(107,5,9),(148,1,5),(19,4,5),(59,4,6),(90,34,9),(145,164,236),(118,209,79),(120,102,218),(117,5,49),(170,23,56),(156,44,58),(169,80,34),(157,132,6),(173,0,20),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,1,3),(132,6,5),(158,3,7),(103,11,3),(123,1,5),(110,9,1),(152,3,7),(33,1,2),(65,1,3),(92,0,32),(145,116,178),(118,69,188),(120,6,109),(116,41,23),(172,32,5),(155,14,32),(169,9,120),(157,146,17),(173,0,21),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,5,3),(132,4,10),(158,13,4),(103,9,6),(123,2,8),(110,3,7),(152,9,1),(14,4,3),(64,0,5),(90,36,32),(145,221,58),(118,115,34),(120,101,28),(117,21,16),(170,42,6),(156,45,3),(169,130,103),(157,22,44),(173,0,24),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [1270554, 1289244, 1289454, 1308354, 1345734, 1355394, 1364844, 1365054, 1372404] [
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,3,5),(138,3,11),(162,13,4),(102,7,6),(119,17,11),(113,6,13),(142,9,1),(28,2,1),(57,4,3),(92,2,53),(145,169,4),(118,223,136),(120,2,146),(116,0,51),(172,46,20),(155,16,42),(169,73,39),(157,31,52),(173,0,25),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,4,3),(137,9,8),(167,0,10),(95,0,10),(124,10,5),(111,13,3),(153,5,10),(16,0,3),(46,10,4),(91,89,11),(145,134,218),(118,208,162),(120,55,9),(115,7,34),(171,59,4),(154,108,80),(169,0,140),(157,61,90),(173,0,27),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,3,5),(133,6,4),(161,8,1),(98,0,12),(130,22,16),(104,14,3),(149,3,10),(41,3,5),(51,2,3),(92,3,18),(145,224,67),(118,135,93),(120,0,198),(116,6,22),(172,9,34),(155,18,5),(169,118,104),(157,70,97),(173,0,28),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,0,3),(136,10,17),(166,11,6),(99,23,21),(122,2,1),(108,0,6),(143,11,1),(18,2,1),(62,3,2),(92,7,36),(145,41,138),(118,52,47),(120,234,231),(116,16,50),(172,21,53),(155,21,17),(169,21,20),(157,106,140),(173,0,30),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,4,2),(131,6,9),(164,9,11),(101,10,9),(121,9,14),(112,0,5),(150,11,4),(23,0,3),(69,2,1),(90,48,62),(145,203,72),(118,18,95),(120,94,172),(117,69,10),(170,46,22),(156,51,12),(169,54,77),(157,26,57),(173,0,33),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,0,5),(135,2,10),(159,11,16),(94,12,18),(129,2,11),(105,0,5),(151,12,4),(20,6,2),(61,5,9),(91,108,35),(145,204,78),(118,23,122),(120,51,134),(115,16,62),(171,98,73),(154,2,72),(169,45,78),(157,124,11),(173,0,35),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(88,1,3),(132,9,5),(158,0,5),(103,12,5),(123,7,3),(110,0,6),(152,10,4),(17,4,1),(63,2,6),(91,109,60),(145,113,229),(118,98,220),(120,50,155),(115,90,30),(171,61,33),(154,4,89),(169,75,108),(157,65,104),(173,0,36),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,1,4),(139,8,4),(168,19,4),(100,11,20),(125,21,10),(106,11,5),(146,10,4),(43,0,3),(56,1,4),(92,10,42),(145,205,84),(118,36,150),(120,228,107),(116,44,20),(172,10,48),(155,24,8),(169,38,79),(157,73,110),(173,0,37),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,2,3),(137,12,11),(167,11,19),(95,21,16),(124,18,7),(111,13,7),(153,1,10),(16,9,1),(46,9,6),(91,87,48),(145,136,15),(118,63,207),(120,49,178),(115,4,78),(171,49,24),(154,70,59),(169,93,138),(157,113,2),(173,0,39),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [1383534, 1391304, 1392984, 1506384, 1506804, 1515834, 1582194, 1589754, 1618104] [
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,6,4),(139,6,9),(168,10,18),(100,6,7),(125,23,15),(106,2,10),(146,5,13),(37,2,3),(71,3,4),(90,55,42),(145,69,201),(118,83,6),(120,91,21),(117,25,8),(170,9,68),(156,52,55),(169,5,69),(157,101,141),(173,0,40),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,1,3),(140,2,6),(165,5,12),(96,9,15),(128,3,14),(114,7,5),(144,0,10),(32,4,1),(60,0,1),(91,92,86),(145,181,79),(118,217,160),(120,47,217),(115,21,14),(171,81,60),(154,74,86),(169,148,60),(157,1,41),(173,0,41),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,2,5),(138,5,13),(162,16,8),(102,1,5),(119,12,5),(113,0,5),(142,2,7),(36,4,3),(48,6,9),(90,57,54),(145,220,114),(118,158,102),(120,90,41),(117,65,63),(170,55,40),(156,54,64),(169,32,92),(157,42,85),(173,0,42),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,5,3),(137,14,4),(167,5,17),(95,20,4),(124,17,12),(111,0,12),(153,11,8),(34,4,6),(73,3,5),(90,5,64),(145,65,8),(118,118,73),(120,81,36),(117,70,57),(170,18,28),(156,60,37),(169,70,50),(157,126,32),(173,0,51),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,0,3),(140,7,10),(165,7,14),(96,10,2),(128,1,13),(114,6,4),(144,1,11),(21,0,1),(52,1,3),(92,29,22),(145,17,202),(118,226,183),(120,212,157),(116,32,27),(172,29,36),(155,33,12),(169,148,131),(157,136,41),(173,0,52),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,3,5),(133,13,4),(161,3,16),(98,6,22),(130,2,26),(104,5,17),(149,7,1),(31,3,2),(76,0,2),(90,8,7),(145,217,161),(118,200,172),(120,79,56),(117,39,38),(170,66,5),(156,61,50),(169,91,86),(157,66,129),(173,0,53),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,2,4),(139,14,1),(168,7,8),(100,5,18),(125,5,17),(106,0,12),(146,3,15),(22,0,6),(54,4,1),(91,56,63),(145,145,124),(118,192,67),(120,27,131),(115,32,45),(171,108,38),(154,26,110),(169,99,136),(157,134,49),(173,0,58),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,2,5),(133,3,7),(161,10,15),(98,19,13),(130,8,24),(104,0,16),(149,8,6),(13,7,8),(55,9,3),(91,33,61),(145,162,146),(118,149,49),(120,26,147),(115,66,93),(171,97,26),(154,96,81),(169,118,10),(157,28,97),(173,0,60),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(81,2,3),(141,5,6),(163,9,13),(97,9,2),(127,0,11),(109,5,4),(147,8,7),(27,0,1),(78,0,1),(91,37,7),(145,131,125),(118,144,104),(120,19,211),(115,39,2),(171,85,23),(154,99,10),(169,59,112),(157,13,81),(173,0,63),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [1627554, 1629444, 1629654, 1667034, 1667244, 1714284, 1743054, 1769304, 1780434] [
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,0,2),(131,5,8),(164,16,7),(101,7,2),(121,2,1),(112,10,9),(150,7,6),(26,0,2),(50,4,1),(91,41,24),(145,38,34),(118,221,204),(120,17,232),(115,103,92),(171,43,94),(154,100,27),(169,82,149),(157,103,29),(173,0,64),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,2,3),(136,5,11),(166,12,23),(99,12,6),(122,22,19),(108,3,2),(143,15,14),(30,4,10),(72,1,11),(91,65,51),(145,159,153),(118,94,77),(120,16,236),(115,26,11),(171,10,68),(154,31,77),(169,88,1),(157,5,77),(173,0,65),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(81,6,3),(141,7,11),(163,3,10),(97,0,11),(127,6,4),(109,0,9),(147,3,2),(15,2,4),(74,3,1),(92,46,38),(145,14,9),(118,28,13),(120,201,185),(116,17,9),(172,40,13),(155,38,3),(169,59,121),(157,10,81),(173,0,66),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,5,4),(134,12,1),(160,14,10),(93,6,1),(126,8,12),(107,5,6),(148,4,5),(19,0,3),(59,3,1),(90,28,66),(145,176,187),(118,230,53),(120,66,123),(117,0,34),(170,71,34),(156,69,66),(169,80,19),(157,76,6),(173,0,70),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,3,5),(135,13,5),(159,7,2),(94,15,9),(129,0,7),(105,0,1),(151,3,4),(20,6,9),(61,0,9),(91,72,18),(145,33,46),(118,163,227),(120,12,75),(115,69,9),(171,71,22),(154,35,25),(169,45,142),(157,79,11),(173,0,71),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,1,3),(137,10,13),(167,9,13),(95,5,8),(124,21,15),(111,0,4),(153,4,8),(34,2,5),(73,2,4),(90,40,58),(145,196,228),(118,129,60),(120,61,223),(117,67,15),(170,8,59),(156,0,40),(169,70,41),(157,96,32),(173,0,75),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(83,3,2),(131,10,11),(164,1,10),(101,8,6),(121,0,16),(112,7,8),(150,8,9),(39,0,1),(49,0,2),(92,6,47),(145,111,149),(118,229,218),(120,190,180),(116,21,8),(172,15,4),(155,41,40),(169,82,81),(157,88,29),(173,0,76),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,1,4),(139,8,4),(168,11,4),(100,21,14),(125,3,8),(106,0,4),(146,11,15),(22,3,2),(54,0,5),(91,77,100),(145,91,148),(118,174,225),(120,1,52),(115,89,105),(171,89,78),(154,0,37),(169,38,62),(157,18,110),(173,0,78),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,3,5),(135,3,5),(159,4,18),(94,0,17),(129,13,19),(105,2,6),(151,11,2),(40,3,2),(67,2,1),(90,47,4),(145,30,93),(118,196,29),(120,53,118),(117,3,31),(170,30,26),(156,6,39),(169,102,125),(157,7,100),(173,0,80),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_11 : checkRows orbitTable [1790304, 1818654, 1828104, 1854354, 1884384, 1884804, 1892154, 1912734, 1922184] [
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,1,5),(138,10,1),(162,10,7),(102,0,4),(119,19,7),(113,6,11),(142,11,1),(28,0,4),(57,0,1),(92,9,39),(145,128,188),(118,127,233),(120,183,45),(116,18,48),(172,22,19),(155,44,23),(169,73,96),(157,109,52),(173,0,82),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(82,2,3),(140,5,4),(165,2,1),(96,12,11),(128,15,11),(114,6,10),(144,7,11),(21,0,3),(52,0,3),(92,13,12),(145,86,163),(118,121,43),(120,177,95),(116,4,3),(172,17,16),(155,46,45),(169,148,48),(157,92,41),(173,0,83),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,6,3),(136,0,4),(166,8,9),(99,11,17),(122,6,21),(108,0,5),(143,12,1),(18,0,3),(62,0,1),(92,16,25),(145,232,76),(118,203,138),(120,173,112),(116,35,43),(172,49,50),(155,47,51),(169,21,84),(157,35,140),(173,0,84),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,2,5),(135,8,6),(159,10,17),(94,6,4),(129,17,16),(105,0,4),(151,0,4),(20,8,7),(61,4,3),(91,102,58),(145,216,71),(118,146,142),(120,226,222),(115,8,73),(171,53,64),(154,9,66),(169,133,67),(157,117,69),(173,0,88),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,4,5),(135,7,1),(159,15,6),(94,13,5),(129,6,10),(105,2,7),(151,10,2),(40,0,1),(67,0,3),(90,67,1),(145,212,81),(118,78,139),(120,44,97),(117,36,43),(170,27,38),(156,11,4),(169,102,52),(157,142,100),(173,0,90),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,6,4),(139,12,9),(168,15,5),(100,0,19),(125,1,7),(106,11,3),(146,12,4),(43,4,1),(56,3,2),(92,24,28),(145,156,29),(118,186,9),(120,163,237),(116,10,15),(172,35,44),(155,49,43),(169,38,132),(157,3,110),(173,0,91),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,1,3),(137,3,13),(167,7,2),(95,11,12),(124,20,3),(111,13,5),(153,3,10),(16,7,8),(46,2,3),(91,111,20),(145,87,199),(118,214,56),(120,220,67),(115,47,71),(171,106,16),(154,14,16),(169,93,44),(157,40,2),(173,0,94),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,0,5),(138,12,2),(162,14,9),(102,12,3),(119,14,4),(113,0,4),(142,3,7),(36,0,9),(48,1,5),(90,0,39),(145,174,53),(118,66,199),(120,40,153),(117,24,58),(170,17,33),(156,15,34),(169,32,150),(157,123,85),(173,0,96),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(89,2,3),(137,2,11),(167,14,8),(95,17,13),(124,4,19),(111,0,9),(153,14,8),(34,0,3),(73,1,6),(90,3,50),(145,83,207),(118,141,51),(120,38,182),(117,62,40),(170,65,12),(156,16,47),(169,70,30),(157,64,32),(173,0,97),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_12 : checkRows orbitTable [1969644, 1988754, 2007234, 2052804, 2062254, 2082834, 2102154, 2109504, 2120634] [
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,2,4),(134,10,6),(160,5,8),(93,18,2),(126,0,1),(107,1,10),(148,0,9),(24,4,8),(66,4,6),(91,39,94),(145,191,102),(118,219,236),(120,216,224),(115,51,102),(171,82,12),(154,67,73),(169,12,15),(157,94,60),(173,0,100),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,0,4),(139,3,7),(168,6,14),(100,15,9),(125,13,19),(106,11,6),(146,9,4),(43,0,5),(56,0,4),(92,34,26),(145,104,16),(118,65,117),(120,151,213),(116,36,26),(172,30,3),(155,0,15),(169,38,65),(157,139,110),(173,0,101),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(85,5,4),(139,15,10),(168,0,9),(100,13,17),(125,18,2),(106,2,13),(146,2,13),(37,2,4),(71,2,4),(90,18,22),(145,209,135),(118,112,211),(120,32,113),(117,12,22),(170,36,4),(156,22,65),(169,5,36),(157,16,141),(173,0,102),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,0,4),(134,0,11),(160,17,15),(93,16,7),(126,11,5),(107,1,12),(148,11,9),(24,2,5),(66,3,8),(91,36,23),(145,195,139),(118,82,39),(120,207,152),(115,48,31),(171,72,32),(154,28,54),(169,106,13),(157,144,125),(173,0,105),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(86,4,5),(135,0,1),(159,12,13),(94,19,8),(129,3,1),(105,0,10),(151,7,4),(20,3,5),(61,2,1),(91,40,43),(145,106,47),(118,157,130),(120,206,181),(115,110,1),(171,28,103),(154,30,69),(169,133,57),(157,86,69),(173,0,108),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,2,4),(134,14,6),(160,3,6),(93,3,9),(126,16,18),(107,5,2),(148,8,5),(19,2,1),(59,2,5),(90,25,52),(145,185,147),(118,16,33),(120,23,43),(117,64,18),(170,39,20),(156,25,70),(169,80,3),(157,20,6),(173,0,110),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,4,5),(138,7,8),(162,6,11),(102,2,17),(119,16,2),(113,6,3),(142,4,1),(28,0,3),(57,2,1),(92,50,31),(145,189,152),(118,32,90),(120,138,209),(116,40,24),(172,8,47),(155,6,53),(169,73,8),(157,63,52),(173,0,112),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(79,0,5),(133,9,11),(161,7,19),(98,9,7),(130,11,21),(104,0,15),(149,9,6),(13,4,2),(55,0,13),(91,59,30),(145,126,88),(118,61,140),(120,202,46),(115,107,86),(171,45,21),(154,36,34),(169,118,74),(157,105,97),(173,0,113),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(84,2,5),(138,5,13),(162,16,8),(102,1,5),(119,18,5),(113,0,14),(142,8,7),(36,7,6),(48,0,3),(90,33,29),(145,56,35),(118,80,187),(120,14,111),(117,19,17),(170,7,67),(156,27,38),(169,32,144),(157,95,85),(173,0,115),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_13 : checkRows orbitTable [2158434, 2168304] [
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(80,7,3),(136,12,2),(166,16,10),(99,13,20),(122,3,18),(108,8,7),(143,10,9),(42,0,5),(53,0,2),(90,41,12),(145,170,154),(118,145,91),(120,10,199),(117,42,13),(170,44,32),(156,30,8),(169,146,126),(157,23,19),(173,0,117),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(87,5,4),(134,4,1),(160,2,19),(93,17,13),(126,9,3),(107,0,11),(148,12,10),(45,0,1),(70,0,1),(92,4,45),(145,25,18),(118,86,57),(120,132,104),(116,49,31),(172,28,27),(155,7,50),(169,106,97),(157,128,125),(173,0,119),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (forall_append (checkRows_sound orbitTable_ok rowChunk_10) (forall_append (checkRows_sound orbitTable_ok rowChunk_11) (forall_append (checkRows_sound orbitTable_ok rowChunk_12) (checkRows_sound orbitTable_ok rowChunk_13)))))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 :=
  A249609OrbitProof.all_rows
