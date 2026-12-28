import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、64行の商のパリティを確かめる (135周期)。 -/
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
private def orb13 : Orbit := (4958150707125, 215624066747, [
  (52835,862459225396,0), (5666135,2987380957021,0), (13097700,3521057871497,0), (20634935,2042971298521,0), (24377135,1806868883896,0), (26195400,1868340969122,1),
  (29990435,3931790615521,0), (35603735,1098561640021,1), (39293100,215624066747,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (4958150707125, 315788727497, [
  (3965135,48388054021,1), (13097700,3621222532247,0), (13320635,1937207371021,0), (24547235,1228900127146,1), (26418335,3589924273396,1), (39293100,315788727497,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (4958150707125, 365871057872, [
  (1243535,2253877012771,1), (6856835,4378798744396,0), (14341235,3906593915146,0), (26195400,2018587960247,1), (29310035,2962184256646,0), (39293100,365871057872,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (4958150707125, 616282709747, [
  (10088735,1301690594896,0), (11959835,3662714741146,1), (13097700,3921716514497,1), (13830935,1065588180271,0), (26195400,2268999612122,0), (28799735,121178521771,0),
  (39293100,616282709747,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (4958150707125, 666365040122, [
  (31691435,4236017442271,1), (39293100,666365040122,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (4958150707125, 816612031247, [
  (1073435,2137225622146,1), (13097700,4122045835997,0), (23526635,720611134396,0), (25397735,3081635280646,0), (39293100,816612031247,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (4958150707125, 916776691997, [
  (8727935,4536200354146,0), (13097700,4222210496747,0), (26195400,2569493594372,0), (27438935,3355688281021,0), (29310035,758561720146,0), (33052235,522459305521,0),
  (39293100,916776691997,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (4958150707125, 966859022372, [
  (2264135,4175358719146,1), (7877435,1342129743646,1), (11619635,1106027329021,1), (13097700,4272292827122,1), (19104035,633822499771,1), (24717335,2758744231396,1),
  (26195400,2619575924747,1), (26588435,161617670521,1), (39293100,966859022372,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (4958150707125, 1117106013497, [
  (12810335,1419586267021,1), (39293100,1117106013497,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (4958150707125, 1217270674247, [
  (11109335,851882832646,0), (13097700,4522704478997,1), (14851535,615780418021,1), (20464835,2740702149646,0), (26195400,2869987576622,0), (29820335,4629521466646,1),
  (39293100,1217270674247,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (4958150707125, 1267353004622, [
  (4645535,4155761285521,0), (10258835,1322532310021,0), (13097700,4572786809372,1), (28969835,142020236896,0), (32712035,4864068529396,0), (39293100,1267353004622,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (4958150707125, 1367517665372, [
  (12300035,4183446548896,0), (39293100,1367517665372,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (4958150707125, 1517764656497, [
  (19104035,3388350670396,1), (26195400,3170481558872,0), (35943935,4804965158146,1), (37815035,2207838597271,0), (39293100,1517764656497,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (4958150707125, 1668011647622, [
  (18423635,1340885462146,0), (24036935,3465807193771,1), (26195400,3320728549997,0), (39005735,2521397535271,1), (39293100,1668011647622,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (4958150707125, 1718093977997, [
  (25057535,908186570521,1), (30670835,3033108302146,0), (39293100,1718093977997,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (4958150707125, 1818258638747, [
  (19614335,1007729090521,1), (21485435,3368753236771,0), (26195400,3470975541122,0), (39293100,1818258638747,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (4958150707125, 2118752620997, [
  (3284735,1953071960146,1), (21995735,772559887021,1), (26195400,3771469523372,0), (39293100,2118752620997,0)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (4958150707125, 2168834951372, [
  (11789735,1941251285896,1), (39293100,2168834951372,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (4958150707125, 2419246603247, [
  (52835,1964270493646,1), (5666135,4089192225271,0), (39293100,2419246603247,0)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (4958150707125, 3070316898122, [
  (2094035,1543703346646,1), (11449535,3432522663646,0), (26195400,4723033800497,1), (39293100,3070316898122,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (4958150707125, 3220563889247, [
  (5155835,4865001740521,0), (26195400,4873280791622,1), (36964535,379055862646,1), (39293100,3220563889247,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (4958150707125, 4372457487872, [
  (563135,3751369798021,1), (6176435,918140822521,1), (23016335,2334755310271,1), (39293100,4372457487872,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (14874452121375, 30980770312, [
  (5613300,739288014187,1), (16839900,2155902501937,1), (20582100,7586258038312,0), (32201735,9790324516316,0), (33679800,4280824233562,1), (48648600,11127794257687,1),
  (50519700,6405745965187,0), (58397135,6484890711566,0), (65488500,13252715989312,0), (71494835,4832173809191,0), (97690235,1526740004441,1), (110787935,14748475223441,0),
  (112266000,14197125647812,1), (117879300,30980770312,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (14874452121375, 184027394812, [
  (11109335,13846993276691,1), (37304735,10541559471941,0), (61746300,7975407077437,0), (72972900,9392021565187,0), (76597835,5583408764816,0), (95426100,12225250540687,1),
  (97297200,7503202248187,0), (115890935,625258057691,0), (117879300,184027394812,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (14874452121375, 207357672937, [
  (5613300,915664916812,0), (20582100,7762634940937,1), (50062235,11593288409816,1), (76257635,8287854605066,1), (89355335,6635137702691,0), (93555000,2096176989937,0),
  (115550735,3329703897941,0), (117879300,207357672937,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (14874452121375, 242819695687, [
  (1871100,10395223524562,0), (16839900,2367741427312,0), (30160535,12795264338816,1), (43258235,11142547436441,1), (44906400,5909277646687,1), (69453635,7837113631691,0),
  (82551335,6184396729316,0), (95426100,12284042841562,0), (97297200,7561994549062,1), (117879300,242819695687,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (14874452121375, 685161768937, [
  (10088735,2127727968941,0), (24324300,13670794573312,1), (36284135,13696746285566,0), (58004100,3046185915187,1), (61746300,8476541451562,1), (72972900,9893155939312,0),
  (75577235,8738595578441,1), (89812800,12018077670937,1), (114870335,3780444871316,0), (117879300,685161768937,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (14874452121375, 1359873412312, [
  (1871100,11512277241187,1), (25397735,9339583542941,1), (90886235,1075999031066,0), (91683900,7970741021812,1), (102910500,9387355509562,1), (103983935,14297734250066,1),
  (117879300,1359873412312,1)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (14874452121375, 1828345397062, [
  (26195400,10091929908937,0), (32712035,10691806463066,1), (56133000,8911417835812,0), (58907435,7386372658316,1), (67359600,10328032323562,0), (98200535,2428221951191,0),
  (101039400,14577875786812,0), (111298235,775505048816,0), (116008200,6550393689562,1), (117879300,1828345397062,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (14874452121375, 2374273905187, [
  (3742200,7804629441562,1), (11226600,3790888392937,0), (16892735,12494770356566,1), (22453200,5207502880687,0), (33679800,6624117368437,0), (37422000,12054472904812,1),
  (56185835,7536619649441,0), (82381235,4231185844691,1), (84199500,12998882563312,1), (95426100,14415497051062,1), (95478935,2578468942316,1), (117879300,2374273905187,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (14874452121375, 3673303791187, [
  (5613300,4381611035062,1), (6856835,9640077525191,0), (16839900,5798225522812,1), (26195400,11936888303062,1), (37422000,13353502790812,0), (46149935,4681926818066,0),
  (59247635,3029209915691,1), (82328400,4145508620437,0), (84199500,14297912449312,0), (85443035,14598228232316,0), (98540735,12945511329941,0), (110394900,7687044839812,0),
  (117879300,3673303791187,0)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (14874452121375, 4378811401687, [
  (14968800,11225781425812,0), (26195400,12642395913562,1), (39005735,6935631684941,0), (78298835,1977480977816,0), (91396535,324764075441,1), (99168300,6975937962562,0),
  (117879300,4378811401687,0)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (14874452121375, 5506130440687, [
  (563135,10090818498566,0), (16839900,7631052172312,1), (33679800,9755973903937,1), (41164200,5742232855312,1), (52953935,3479950889066,1), (117879300,5506130440687,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (24350029028325, 711046089907, [
  (249480,18103923967282,0), (498960,11146772816332,0), (653855,9841031579501,1), (997920,21582499542757,0), (1247400,14625348391807,0), (1746360,711046089907,0)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (24350029028325, 931035059107, [
  (498960,11366761785532,1), (585815,18503097241751,0), (997920,21802488511957,1), (1746360,931035059107,0)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (24350029028325, 1096026786007, [
  (498960,11531753512432,0), (748440,4574602361482,0), (971375,23411601117026,1), (1496880,8053177936957,1), (1746360,1096026786007,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (24350029028325, 1302266444632, [
  (249480,18695144322007,0), (498960,11737993171057,0), (748440,4780842020107,1), (997920,22173719897482,1), (1016735,17636890675526,1), (1496880,8259417595582,1),
  (1746360,1302266444632,0)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (24350029028325, 1494756792682, [
  (249480,18887634670057,0), (498960,11930483519107,1), (748440,4973332368157,0), (1175495,19658039330051,1), (1247400,15409059094582,1), (1496880,8451907943632,0),
  (1746360,1494756792682,0)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (24350029028325, 2333464737757, [
  (498960,12769191464182,1), (748440,5812040313232,1), (1243535,22641639724826,1), (1247400,16247767039657,1), (1746360,2333464737757,1)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (24350029028325, 2347214048332, [
  (249480,19740091925707,0), (498960,12782940774757,1), (748440,5825789623807,0), (997920,23218667501182,0), (1130135,23315355943001,1), (1746360,2347214048332,0)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (24350029028325, 2470957843507, [
  (109535,2911379049701,0), (249480,19863835720882,1), (498960,12906684569932,1), (997920,23342411296357,0), (1247400,16385260145407,1), (1746360,2470957843507,0)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (24350029028325, 2580952328107, [
  (748440,6059527903582,0), (948695,10418502623651,0), (997920,23452405780957,1), (1746360,2580952328107,0)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (24350029028325, 3474657515482, [
  (249480,20867535392857,1), (498960,13910384241907,0), (563135,17155664805401,0), (997920,24346110968332,0), (1746360,3474657515482,0)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (24350029028325, 7379461718782, [
  (498960,17815188445207,1), (748440,10858037294257,0), (1247400,21293764020682,1), (1538375,9456050883401,1), (1746360,7379461718782,0)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (24790753535625, 40843295026, [
  (1413635,58392841193,0), (3402000,764081916901,0), (5103000,19988231091901,1), (14171135,17864061106193,0), (22963500,19204333746901,0), (24664500,23338459030651,0),
  (26078135,24494526149318,1), (28629635,893616798068,1), (30330635,18932587844318,0), (32031635,19725817300568,0), (37134635,23183364518693,1), (42525000,24710279384401,1),
  (47628000,16633337097526,1), (49892135,15120420398693,0), (52443635,18465982281818,0), (56983500,17813849170651,1), (58684500,13325103659401,0), (60948635,8419964521193,1),
  (64350635,8928564584318,1), (68040000,14505615732526,1), (74844000,9484939880026,1), (78246000,10208178501901,0), (81648000,22787864466901,0), (82211135,3245308833068,0),
  (85900500,2943129893776,0), (86751000,16866639878776,0), (88164635,23267353519943,1), (94405500,22535897463151,1), (94968635,5960953206818,0), (97807500,3857676796276,1),
  (101772635,11289588730568,1), (103473635,5615665090568,1), (105462000,19227664025026,0), (108576635,22007518501193,0), (112829135,18601297894943,0), (113967000,6484666113151,1),
  (114530135,11849515405568,1), (115668000,14930226794401,0), (123322500,7665178186276,0), (130126500,4800220032526,1), (130689635,4295171348693,0), (137493635,5312371474943,0),
  (140045135,17280804153068,1), (140332500,17748524391901,0), (148550135,1845492145568,1), (150251135,20962322041193,1), (153653135,15003769008068,0), (155354135,12563421916193,0),
  (158193000,8341756251901,0), (159043500,20109548538151,1), (160744500,12387226478776,0), (163859135,2517404155568,1), (165847500,8621719589401,1), (166410635,20952989929943,1),
  (167548500,9522268325026,0), (169249500,7189240512526,0), (173214635,15503036959943,1), (177467135,19641828299318,1), (181719635,4379160349943,0), (184271135,20659028425568,0),
  (193063500,19796922811276,1), (193914000,12163255808776,0), (194764500,19619612697526,0), (196465500,40843295026,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (24790753535625, 188601723151, [
  (1413635,3708803691818,1), (1701000,8634162404401,1), (3965135,7054365574943,1), (9068135,16979065889318,1), (11056500,9814674477526,1), (15872135,22307701413068,1),
  (16722635,1147139153693,1), (19274135,9881995283693,0), (21262500,2283660698776,1), (28066500,3730137942526,0), (28629635,22867628088068,1), (34020000,7420987941901,1),
  (36284135,17814289846193,0), (37134635,6354457231193,1), (39123000,13356210696901,1), (39686135,11855736813068,1), (57546635,7250339911193,0), (59535000,10150630482526,0),
  (60098135,10595901794318,0), (69453635,23581534598693,0), (70304135,17510996230568,0), (81648000,6767740154401,0), (87314135,1730396106818,0), (88164635,24762046671818,1),
  (89015135,18691508303693,0), (95256000,20439283135651,1), (97807500,15861882567526,0), (103473635,2798922844943,1), (106025135,2910908179943,1), (106875635,1151805209318,1),
  (107163000,17042394640651,0), (108576635,21346493954318,0), (108864000,16865084526901,1), (118219500,18045596600026,0), (122472000,4668015123151,1), (123322500,23980819355026,1),
  (125874000,19403418786901,0), (128988635,8230211592443,0), (130977000,16715770746901,1), (133528500,16449805576276,0), (135229500,20583930860026,1), (136080000,12950263857526,1),
  (140332500,17896282820026,1), (140895635,5159946991193,0), (143447135,5271932326193,1), (144297635,3512829355568,0), (144585000,21764442933151,1), (148837500,12698296853776,1),
  (149400635,13437529669943,0), (153940500,22944955006276,0), (160457135,1347779545568,1), (161307635,7133688520568,1), (162445500,23136263286901,0), (171513635,19438077203693,0),
  (176053500,5549899636276,1), (176904000,16239833073151,1), (178317635,7520971137443,1), (180306000,22352365941901,1), (187673135,20506603941818,1), (188811000,7453650331276,1),
  (189661500,23532878015026,0), (194764500,7910923782526,1), (196178135,3993433084943,1), (196465500,188601723151,0)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (193367877577875, 1357847122319, [
  (5613300,185517730529819,1), (16839900,167101742189069,1), (39293100,130269765507569,0), (48021035,105192417526267,1), (64860935,188064365059642,1), (67359600,84229794655694,1),
  (81700835,77568435015142,0), (84199500,56605812144569,1), (98540735,160440382548517,0), (106652700,19773835463069,0), (117879300,1357847122319,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (193367877577875, 3614351622569, [
  (4135235,88814562282517,0), (20975135,171686509815892,1), (33679800,141734264178194,0), (37815035,61190579771392,0), (50519700,114110281667069,1), (54654935,144062527304767,0),
  (61746300,95694293326319,0), (67359600,86486299155944,1), (71494835,33566597260267,1), (95426100,40446328304069,1), (101039400,31238334133694,0), (105174635,5942614749142,1),
  (112266000,12822345792944,0), (117879300,3614351622569,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (193367877577875, 4524232469444, [
  (17403035,143734970199892,0), (33679800,142644145025069,1), (67359600,87396180002819,0), (67922735,5615057644267,0), (84762635,88487005177642,1), (89812800,50564203321319,0),
  (101602535,171358952711017,1), (117879300,4524232469444,0)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (193367877577875, 4597022937194, [
  (5666135,49835266802392,0), (16839900,170340918003944,1), (28066500,151924929663194,1), (39345935,22211284291267,1), (50519700,115092952981694,0), (56185835,105083231824642,0),
  (67359600,87468970470569,1), (73025735,187955179358017,1), (84199500,59844987959444,1), (89865635,77459249313517,0), (95426100,41428999618694,1), (101039400,32221005448319,0),
  (106705535,160331196846892,1), (117879300,4597022937194,0)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (193367877577875, 5142951445319, [
  (10258835,24176626920517,1), (27098735,107048574453892,1), (43938635,189920521987267,1), (44906400,124846875660194,0), (50519700,115638881489819,0), (61746300,97222893149069,0),
  (67359600,88014898978694,1), (77618435,162296539476142,1), (84199500,60390916467569,0), (111298235,134672556965017,1), (117879300,5142951445319,1)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (193367877577875, 16389078712694, [
  (7197035,163388396492392,1), (11226600,191340967949819,0), (61746300,108469020416444,1), (78586200,80845037905319,0), (91396535,191012379003517,1), (108236435,80516448959017,1),
  (117879300,16389078712694,0)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (193367877577875, 17480935728944, [
  (11226600,192432824966069,1), (33222335,18389784734392,0), (50062235,101261732267767,0), (61746300,109560877432694,0), (66902135,184133679801142,1), (67359600,100352883262319,1),
  (83742035,73637749756642,1), (117879300,17480935728944,0)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (193367877577875, 18500002277444, [
  (3624935,47760738471517,0), (33679800,156619914833069,1), (37304735,20136755960392,0), (54144635,103008703493767,1), (56133000,119787938151569,1), (67359600,101371949810819,1),
  (87824435,75384720982642,1), (101039400,46123984788569,1), (104664335,158256668516017,1), (117879300,18500002277444,0)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (193367877577875, 43139575610819, [
  (30160535,80734820362267,0), (44906400,162843499825694,1), (47000435,163606767895642,1), (61746300,135219517314569,1), (80680235,135982785384517,0), (84199500,98387540633069,0),
  (95426100,79971552292319,0), (114360035,108358802873392,0), (117879300,43139575610819,0)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (193367877577875, 51874431740819, [
  (2604335,165026182016767,1), (19444235,54530251972267,1), (36284135,137402199505642,1), (50519700,162370361785319,0), (61746300,143954373444569,0), (69963935,109778216994517,0),
  (78586200,116330390933444,0), (95426100,88706408422319,1), (103643735,82154234483392,1), (112266000,61082425911194,0), (117879300,51874431740819,0)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (193367877577875, 60500102169194, [
  (1073435,91107462016642,1), (34753235,63483479505517,1), (61746300,152580043872944,0), (68433035,35859496994392,1), (84199500,115748067191444,1), (101039400,88124084680319,1),
  (117879300,60500102169194,0)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (223116781820625, 3296089132139, [
  (1033920635,189049031909902,1), (1178793000,77668349739014,1), (1230386135,65095264231777,1), (1398785135,22596829599277,1), (1651383635,181965959471152,1), (1768189500,3296089132139,1)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (223116781820625, 3590050636514, [
  (541481135,86092514544277,1), (589396500,152334571850264,1), (1046678135,181713992467402,1), (1271210135,199421673564277,0), (1439609135,156923238931777,0), (1608008135,114424804299277,1),
  (1692207635,93175586983027,0), (1768189500,3590050636514,1)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (223116781820625, 5059858158389, [
  (43938635,297749767402,1), (689468135,134876126103652,0), (857867135,92377691471152,0), (1054332635,191540705613652,1), (1178793000,79432118765264,1), (1306931135,127793053664902,0),
  (1391130635,106543836348652,1), (1768189500,5059858158389,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (223116781820625, 7705511697764, [
  (130689635,73942105696777,0), (214889135,52692888380527,1), (327155135,173105119839277,0), (1178793000,82077772304639,0), (1477881635,180188192278027,1), (1768189500,7705511697764,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (223116781820625, 26519047977764, [
  (77108135,24556572961777,0), (245507135,205174920149902,0), (273573635,123719587104277,1), (589396500,175263569191514,0), (610371635,38722717839277,1), (694571135,17473500523027,0),
  (862970135,198091847711152,0), (1115568635,134344195762402,1), (1368167135,70596543813652,0), (1761098135,45805790278027,1), (1768189500,26519047977764,0)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (223116781820625, 30046586030264, [
  (174065135,89746036098652,1), (398597135,107453717195527,1), (589396500,178791107244014,0), (595062635,206616731338027,0), (679262135,185367514021777,1), (903794135,203075195118652,0),
  (1016060135,100370644756777,1), (1100259635,79121427440527,1), (1437057635,217241339996152,0), (1768189500,30046586030264,1)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (223116781820625, 38571469657139, [
  (291434135,76587759236152,0), (375633635,55338541919902,1), (908897135,69504686797402,1), (1178793000,112943730264014,0), (1582493135,122627730088027,0), (1768189500,38571469657139,1)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (223116781820625, 44744661249014, [
  (54144635,20945045908027,1), (390942635,159064958463652,1), (475142135,137815741147402,1), (1178793000,119116921855889,1), (1317137135,148440349805527,0), (1682001635,205104929315527,1),
  (1768189500,44744661249014,0)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (223116781820625, 47684276292764, [
  (181719635,161010703659277,1), (406251635,178718384756152,1), (574650635,136219950123652,0), (589396500,196428797506514,1), (658850135,114970732807402,0), (1023714635,171635312317402,0),
  (1585044635,104346124149277,1), (1768189500,47684276292764,0)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (223116781820625, 50035968327764, [
  (396045635,183939701000527,0), (452178635,21029034909277,1), (648644135,120192049051777,0), (788976635,159148947464902,1), (873176135,137899730148652,0), (957375635,116650512832402,0),
  (1153841135,215813526974902,1), (1178793000,124408228934639,1), (1743237635,67069005761152,1), (1768189500,50035968327764,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (223116781820625, 66791774077139, [
  (365427635,5589056846152,0), (674159135,2047520626777,1), (926757635,161416650498652,1), (1178793000,141164034684014,1), (1179356135,97668998549902,1), (1768189500,66791774077139,1)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (322279795963125, 6242481798268, [
  (8217635,57706787324999,1), (10206000,138539156933893,1), (10769135,289362450939374,0), (11619635,128374199765624,1), (15021635,297126767499374,1), (16159500,74422886590768,0),
  (18423635,115575209186249,0), (21825635,172230456584999,1), (25515000,273929426948893,1), (33169500,89405591202643,0), (33732635,174353511894374,1), (34870500,151156171343893,1),
  (35721000,280116616707643,0), (42237635,203894310056249,0), (43938635,176173273588124,1), (45927000,62109165796393,1), (47340635,190792025861249,0), (50742635,191398613092499,0),
  (51880500,166138875955768,1), (53581500,227889456097018,0), (54144635,149968705198124,0), (56133000,236442336057643,1), (57546635,304709107889999,0), (61799135,312473424449999,0),
  (62086500,242386890923893,0), (66902135,243322480087499,1), (67189500,133383165468268,1), (70591500,242872160708893,0), (81648000,181849485245143,0), (84199500,190402365205768,0),
  (87601500,215818370195143,1), (89302500,319605445462018,1), (93267635,269041778692499,1), (97807500,236017724995768,0), (99508500,73573664467018,1), (104324135,320055764840624,0),
  (107726135,96467711401874,1), (109714500,135809514393268,1), (113679635,258669137038124,0), (114817500,222976099523893,0), (123322500,41303223764518,0), (124173000,100202843918893,0),
  (125586635,22585386635624,1), (130689635,23495267482499,1), (132678000,240809764122643,0), (140045135,284388435643124,1), (140895635,221485339762499,0), (151101635,13122625828124,1),
  (151389000,317543048875768,1), (154503635,111814368352499,0), (156204635,84093331884374,1), (158756135,161615180038124,1), (159894000,107845843032643,1), (173502000,181485532906393,0),
  (177754500,251788993008268,1), (178605000,184579127785768,1), (182570135,249934280908124,0), (184271135,222213244439999,1), (186259500,154189107500143,0), (186822635,299735092593749,0),
  (192213000,258218817659518,1), (193626635,160826616637499,0), (194477135,196008676049999,1), (196465500,6242481798268,0)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (322279795963125, 16473586432018, [
  (4815635,132276577619999,1), (11619635,133489752082499,1), (13608000,62088946222018,0), (14458500,22903411083268,0), (15309000,221924681656393,0), (17860500,118380241282018,1),
  (20124635,233091375453749,0), (25515000,284160531582643,0), (26928635,262328879999999,1), (29767500,312427496558893,1), (31468500,318129416532643,0), (43375500,175884710804518,1),
  (46490135,258810674058749,1), (46777500,47166900333268,0), (49041635,210223036835624,0), (50179500,72582905322643,1), (51030000,215555515728268,1), (53581500,238120560730768,1),
  (54995135,78168996592499,0), (55845635,197424046256249,0), (56696135,134520950375624,0), (58397135,148836409033124,0), (63500135,93697629712499,1), (64638000,149073555183268,1),
  (68040000,202513890256393,1), (74556635,74650790651249,1), (75407135,11747694770624,0), (76257635,187051404601874,1), (82211135,293204170070624,0), (82498500,321041035242643,1),
  (83061635,216288909148124,1), (84762635,272640862931249,0), (85900500,220347554855143,1), (90153000,206578024705768,0), (100071635,135248855053124,1), (100922135,170430914465624,0),
  (104611500,297080839608268,0), (110277635,109044286663124,1), (110565000,275001064390768,0), (118782635,12475599448124,0), (122472000,286890174123268,0), (134091635,85266067198124,0),
  (138631500,228961093538893,1), (145148135,178316548471874,1), (151952135,179529722934374,0), (153940500,154168887925768,1), (154791000,114983352787018,1), (163008635,104434223705624,0),
  (167548500,87686927380768,0), (171801000,87929562273268,1), (172364135,43047595903124,0), (172651500,230902172678893,1), (174065135,225509035063124,0), (174352500,68458112150143,1),
  (175203000,253467217681393,0), (179455500,281734182657643,1), (180869135,100612724148749,0), (182570135,255049833224999,0), (186259500,164420212133893,1), (187673135,241947549029999,1),
  (189661500,217860547207018,0), (190224635,39226096346249,0), (191925635,193663205422499,1), (196465500,16473586432018,0)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (580103632733625, 402058874089, [
  (16839900,28026041385214,1), (35773835,279510808699877,0), (50519700,83274006407464,1), (89812800,147729965600089,1), (106652700,175353948111214,1), (117879300,193769936451964,1),
  (170493035,390006738744377,0), (187332935,113766913633127,1), (271532435,472878686277752,0), (322052135,224262843677627,1), (353637900,402058874089,1)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (580103632733625, 4254508712527, [
  (4135235,344411832732686,0), (7197035,240139487680811,1), (9238235,347177870507186,1), (15361835,491739739458686,0), (16329600,226483806753277,1), (16892735,225217441792061,0),
  (18370800,20959921061152,0), (23016335,243669825366686,1), (24494400,438486044075152,0), (24547235,229366498453811,1), (30160535,303030451816811,1), (33732635,446209301881061,0),
  (36231300,347570749855402,0), (39345935,519873255244061,1), (39856235,464661685455686,1), (40876835,102019575125186,1), (41387135,450358358542811,0), (49041635,353619826903061,1),
  (53581500,76098700381777,0), (59705100,216183955566652,1), (62309435,179213866174061,1), (63787500,309574125689902,0), (64297800,504106650751777,0), (65371235,503713771403561,0),
  (72005135,265179408586811,0), (72972900,179206397949652,0), (73536035,326541772900061,0), (76034700,85306694552152,0), (80680235,385902399350186,0), (81190535,431578417863311,0),
  (85730400,48583903572277,0), (87261300,379962508004152,1), (88845035,486171268675811,1), (89865635,22641570043811,1), (90323100,210397113380527,1), (91396535,184891522658561,0),
  (91854000,466110026586277,1), (92874600,527290414730152,1), (95936400,357725020106527,1), (97520135,26790626705561,1), (98030435,72466645218686,1), (99561335,436491774436436,0),
  (112776300,219605107550902,1), (113339435,105986655617561,1), (114870335,293458505307686,0), (119463035,553211289473561,0), (125023500,499775617920652,0), (132678000,391135844803777,0),
  (144925200,393865487344402,0), (144978035,62603536838561,1), (145488335,32613864125561,0), (151559100,501486193912777,0), (153090000,76207886083402,1), (154110600,540938627433277,0),
  (154620900,407586490515277,0), (156151800,108417668062777,0), (160234200,554914397241277,0), (160744500,547671745700152,0), (163859135,188858603150936,1), (167941535,327269677577561,1),
  (169419600,96662007521152,1), (169929900,518191606261402,1), (169982735,55979604273311,0), (177126935,418002995627936,0), (177637235,236681940462686,0), (180135900,247229090062027,1),
  (183708000,322640014651027,0), (183760835,381243809414186,1), (189321300,469967921377027,0), (192893400,217494183986152,0), (193966835,58891222983311,1), (196008035,115485811658936,1),
  (197028635,206837848685186,0), (197486100,253197908417527,1), (204630300,126578889766402,0), (205140600,573330385582027,0), (208255235,354165755411186,0), (217387800,46400189539777,0),
  (218408400,309355754286652,0), (219992135,345394504047311,1), (220449600,103831868594527,0), (226115735,212515505169686,0), (226626035,560854288587311,0), (229177535,7355571816311,0),
  (232239335,54414609216686,0), (233717400,142520002203652,1), (237289500,545815588772527,1), (240404135,154683478542311,1), (241371900,538318170594277,0), (244433700,444418467196777,0),
  (245964600,145249644744277,0), (246474900,465891655183027,0), (249589535,321082487818811,0), (255202835,394746441181811,1), (258211800,400198258038652,1), (258264635,492249272732936,0),
  (259795535,74395592614061,1), (261783900,299055903100027,1), (272553035,510082937331686,0), (273520800,359471991332527,1), (276582600,416903670387277,0), (278623800,160935990544402,1),
  (281685600,142701978373027,0), (282759035,137286556750061,0), (283216500,448858685729527,1), (285768000,336979736797777,1), (288829800,16082959721902,0), (291944435,354129360177311,1),
  (298068035,372581743751936,0), (298525500,4582065817402,1), (298578335,216482585662061,0), (305722535,477618388715186,0), (310315235,157267540147436,1), (312303600,464799798166777,0),
  (314855100,302477055084277,0), (316438835,579270276928061,0), (317916900,32024072159152,0), (324603635,99435513520061,1), (325571400,427822240549777,0), (328686035,86515205494436,0),
  (337818600,455773780165777,0), (345983400,188559973055527,0), (347004000,476737434877777,1), (347567135,364101654259061,1), (348587735,455453691285311,1), (349045200,170325960884152,1),
  (351649535,199849963781186,1), (353637900,4254508712527,1)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (580103632733625, 7941908119006, [
  (1530900,482462967381256,0), (6123600,417934217720881,1), (6686735,182676285751208,1), (12247200,172157203363006,1), (14288400,510596483166631,0), (14341235,516020232812333,0),
  (20412000,390928954185631,1), (23016335,488578226470583,1), (30618000,216704969626006,1), (32148900,262453778606881,0), (38272500,571558499907256,1), (38835635,331714768469333,0),
  (43375500,446613662014381,0), (43428335,435877927819583,0), (44906400,164477809015381,1), (44959235,537857373137333,1), (45979835,504956081714333,0), (52050600,150975177247756,0),
  (52560900,191446677316756,1), (57153600,328693104259381,1), (58174200,283526619020506,1), (61746300,440717634126631,0), (62766900,420773045963131,0), (63330035,323962583653958,1),
  (64297800,189080987114881,0), (64860935,350276337745583,1), (68943335,370002554505833,0), (70421400,271188634736881,1), (70474235,396316308597458,1), (73536035,322834331403833,0),
  (77055300,418989679503256,0), (78639035,233993565514958,1), (84252335,280033536366833,0), (89302500,431873592295006,0), (92364300,69377062900006,1), (93895200,115125871880881,1),
  (94915800,523953533998756,0), (97009835,20098776031583,0), (101092235,418153448922458,1), (102570300,399591019847881,1), (103080600,440062519916881,0), (103133435,251463277774958,0),
  (104664335,429108414318833,0), (109257035,154943117538458,0), (110277635,475148385170708,1), (110735100,391365696992131,0), (110787935,408253945308458,1), (122472000,212446727262631,1),
  (124513200,273445139237131,0), (126044100,41753080388881,1), (130126500,365525080940881,0), (134719200,477549610808131,1), (134772035,114289641300083,0), (137833835,368692326086333,0),
  (139822200,100385802161506,0), (142884000,317992905500131,0), (143957435,171284577548333,1), (147529535,434458513698458,0), (148550135,477222913501583,0), (149060435,460772267790083,0),
  (153653135,85719382708208,0), (160744500,372512965844881,0), (165337200,106209039581506,0), (165390035,35239193323583,1), (166920935,288550021093583,0), (167431235,19880404628333,0),
  (169982735,38514764372333,0), (171971100,556672849252381,0), (172991700,461062569862756,0), (173502000,72761819650381,0), (173554835,276466803447083,0), (182229935,173359105879208,1),
  (191362500,556054130276506,1), (193456535,265439047582958,0), (204120000,357190572383506,0), (204172835,500079120375083,1), (205650900,529048866741256,0), (205703735,97620624185333,0),
  (206671500,433438587351631,1), (211317035,143660595037208,0), (213358235,178745600492708,0), (214378835,145844309069708,1), (215909735,449598930990458,0), (217898100,37494838025506,0),
  (229687835,156762879232208,1), (231729035,544954443742958,1), (237799800,329566589872381,1), (239330700,501424884230131,0), (243923400,235120957966756,1), (243976235,99695152516208,1),
  (244996835,419900420148458,0), (246527735,294882791787833,0), (248058635,422084134180958,0), (249536700,327200899670506,1), (251067600,372949708651381,0), (253108800,408726223550506,1),
  (258722100,500806165254256,0), (261783900,289641018311506,0), (266429435,283855035923708,1), (268470635,268496247228458,1), (273010500,473800901719006,1), (276125135,72180355706708,0),
  (278676635,116036612526083,1), (281685600,531268976007631,1), (289340100,381684564781381,1), (295974000,529485609547756,1), (296026835,187262085219458,0), (297557735,289241530537208,1),
  (300619535,543644215323458,0), (301587300,41461918517881,0), (302150435,544736072339708,1), (303681335,470162238129833,1), (312356435,392276437637333,0), (316949135,118111140856958,1),
  (318937500,534726523225756,0), (323019900,354060582270256,0), (326081700,445558200232006,1), (327612600,62534758931506,0), (329706635,463501910330708,1), (332715600,114143200566256,0),
  (336850835,31417693766708,1), (340370100,418552936696756,1), (341443535,286912235569208,1), (342974435,212338401359333,1), (344505335,490871126204708,1), (346493700,197997819414256,1),
  (349098035,90596344047458,1), (353637900,7941908119006,1)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (580103632733625, 9282495939589, [
  (28066500,55322466791464,0), (33679800,64530460961839,0), (39345935,120645612835502,1), (50519700,92154443472964,1), (89865635,452133402969002,1), (140385335,203517560368877,1),
  (185238900,313146303561964,1), (190905035,535005350502377,0), (202078800,340770286073089,1), (218918700,368394268584214,0), (224584835,562629333013502,0), (230145300,386810256924964,1),
  (275104535,314013490413377,0), (291944435,37773665302127,1), (342464135,369261455435627,1), (353637900,9282495939589,1)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (580103632733625, 13540738302964, [
  (4135235,552475062762377,1), (20975135,276235237651127,1), (71494835,27619395051002,0), (84199500,151660650858589,1), (101039400,179284633369714,1), (105174635,55243377562127,1),
  (122014535,359107185184502,1), (202078800,345028528436464,0), (213305400,363444516777214,1), (269438400,455524458480964,0), (273573635,193363290117752,0), (280665000,473940446821714,1),
  (303118200,510772423503214,0), (307253435,220987272628877,1), (314344800,529188411843964,1), (324093335,524851080251252,0), (353637900,13540738302964,1)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (580103632733625, 29591036441839, [
  (25567835,47272821343502,1), (78586200,158502954827089,1), (84199500,167710948997464,1), (109767335,406384593988127,0), (112266000,213750919849339,0), (145945800,268998884871589,1),
  (160287035,157768751388002,1), (185238900,333454844064214,1), (210806735,489256541521502,0), (227646635,213016716410252,0), (235758600,416326791597589,0), (261326435,240640698921377,0),
  (280665000,489990744960589,0), (328686035,295888663943627,0), (353637900,29591036441839,0)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (580103632733625, 62201165993839, [
  (3624935,519064238065127,1), (16839900,89825148504964,1), (20464835,242824412953877,1), (33679800,117449131016089,1), (104664335,21832552864877,1), (106652700,237153055230964,1),
  (155184035,353320342998377,1), (168399000,338440991105089,1), (306743135,187576447931627,0), (353637900,62201165993839,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (580103632733625, 126220382379964, [
  (50519700,209092329913339,0), (94458335,273614780812127,0), (128138135,301238763323252,0), (144978035,24998938212002,0), (195497735,356486728345502,0), (196465500,448500178343089,0),
  (218918700,485332155024589,0), (229177535,384110710856627,1), (252598500,540580120046839,0), (263825100,558996108387589,0), (347056835,190742833278752,0), (353637900,126220382379964,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (580103632733625, 129495953428714, [
  (11226600,147911941769464,1), (36284135,351355000369127,1), (44906400,203159906791714,1), (112266000,313655836836214,1), (137323535,434226947902502,1), (151559100,378111796028839,0),
  (179625600,424151766880714,1), (238362935,517098895435877,0), (255202835,240859070324627,1), (288882635,268483052835752,1), (305722535,572346860458127,1), (353637900,129495953428714,1)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (580103632733625, 134372914767964, [
  (563135,448311903412127,1), (51082835,199696060812002,0), (101039400,300116809834714,0), (202078800,465860704901464,1), (202641935,33952165745252,1), (207692100,475068699071839,0),
  (219481835,337815973367627,1), (353637900,134372914767964,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (580103632733625, 193988307855214, [
  (33679800,249236272877464,0), (46490135,352992785893502,0), (97009835,104376943293377,0), (147529535,435864733426877,1), (164369435,159624908315627,1), (190852200,507060109647964,0),
  (202078800,525476097988714,0), (353637900,193988307855214,1)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (580103632733625, 252657424861714, [
  (11226600,271073413202464,1), (85272935,155039108847377,0), (101039400,418401319928464,1), (168399000,528897249972964,0), (219992135,265535038891877,0), (236832035,569398846514252,1),
  (337871435,72167161314002,0), (353637900,252657424861714,0)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (580103632733625, 326976492434464, [
  (22453200,363808469115964,0), (33679800,382224457456714,0), (106652700,501928381671589,1), (207234635,410315279246627,1), (224074535,134075454135377,1), (257754335,161699436646502,0),
  (274594235,465563244268877,0), (353637900,326976492434464,1)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (1826252177124375, 7475463441917, [
  (2264135,686590969569331,0), (18711000,1051048136084417,1), (20975135,1208377305890581,0), (37422000,268368631602542,1), (39686135,1730163642211831,1), (56133000,1311941304245042,1),
  (74844000,529261799763167,1), (77108135,947484137729956,1), (95819135,1469270474051206,0), (112266000,790154967923792,1), (114530135,164804633248081,1), (130977000,7475463441917,1)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (1826252177124375, 36349015649417, [
  (3965135,546348001704331,0), (18711000,1079921688291917,0), (37422000,297242183810042,0), (41387135,1589920674346831,1), (56133000,1340814856452542,1), (60098135,285454833543706,0),
  (116231135,24561665383081,1), (130977000,36349015649417,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (1826252177124375, 51816990046292, [
  (18711000,1095389662688792,1), (36284135,1307372342030581,1), (37422000,312710158206917,0), (54995135,2906501227456,0), (56133000,1356282830849417,1), (92417135,1046479173869956,1),
  (111128135,1568265510191206,0), (112266000,834496494528167,0), (129839135,263799669388081,1), (130977000,51816990046292,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (1826252177124375, 66253766150042, [
  (9068135,851582696469331,1), (46490135,68903191987456,1), (56133000,1370719606953167,1), (102623135,1634262200951206,1), (112266000,848933270631917,0), (130977000,66253766150042,0)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (1826252177124375, 129156862030667, [
  (29480135,575221553911831,0), (37422000,390050030191292,1), (48191135,1097007890233081,1), (56133000,1433622702833792,0), (85613135,314328385751206,0), (112266000,911836366512542,0),
  (123035135,1357901058393706,1), (130977000,129156862030667,0)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (1826252177124375, 130188060323792, [
  (18711000,1173760732966292,0), (51593135,669060598586206,1), (107726135,408167430425581,1), (112266000,912867564805667,0), (126437135,929953766746831,0), (130977000,130188060323792,1)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (1826252177124375, 139468844961917, [
  (7367135,1797191531264956,1), (18711000,1183041517604417,0), (26078135,492725690461831,1), (56133000,1443934685765042,1), (82211135,231832522301206,1), (93555000,1704827853925667,0),
  (100922135,753618858622456,1), (112266000,922148349443792,0), (119633135,1275405194943706,0), (130977000,139468844961917,1)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (1826252177124375, 147718431306917, [
  (18711000,1191291103949417,0), (34583135,41060838073081,0), (53294135,562847174394331,1), (72005135,1084633510715581,0), (74844000,669504767628167,0), (93555000,1713077440270667,0),
  (109427135,301954006233706,1), (112266000,930397935788792,0), (128138135,823740342554956,1), (130977000,147718431306917,0)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (1826252177124375, 214746320360042, [
  (18711000,1258318993002542,0), (31181135,344233136251831,1), (68603135,1387805808894331,1), (74844000,736532656681292,1), (87314135,83339968091206,1), (93555000,1780105329323792,0),
  (124736135,1126912640733706,0), (130977000,214746320360042,0)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (1826252177124375, 246713467446917, [
  (5666135,417448215063706,1), (24377135,939234551384956,0), (37422000,507606635607542,0), (43088135,1461020887706206,0), (56133000,1551179308250042,1), (61799135,156555046903081,1),
  (74844000,768499803768167,0), (80510135,678341383224331,1), (93555000,1812072476410667,0), (112266000,1029392971928792,1), (117932135,1721914055866831,0), (130977000,246713467446917,1)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (1826252177124375, 284867804292542, [
  (18711000,1328440476935042,1), (37985135,1189815736614331,1), (56133000,1589333645095667,1), (75407135,407136232132456,0), (94118135,928922568453706,0), (112266000,1067547308774417,1),
  (112829135,1450708904774956,1), (130977000,284867804292542,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (2900518163668125, 8025605785133, [
  (563135,2165193689475694,0), (5103000,2366254784715758,0), (43375500,569058135968258,1), (45927000,1180680041237633,1), (73993500,720280332718883,1), (76545000,575245325727008,0),
  (100071635,993631111039444,1), (133241135,1822168610203819,0), (148550135,2602300448314444,0), (161307635,1591968755944444,0), (165847500,2056713320608883,1), (237289500,1526798715388883,0),
  (242392500,858400245274508,1), (248058635,2439613752893194,1), (280665000,1205064847933883,1), (290871000,1507691217604508,0), (306180000,2655232941683258,0), (322052135,1649291249297569,1),
  (324603635,2052550440632569,1), (347567135,259175291441944,1), (367979135,963059114584444,0), (382725000,1456919866348883,1), (383288135,2878176321086944,0), (398597135,883899480906319,1),
  (406251635,958691686519444,0), (439421135,2417776612568194,0), (462384635,498291978000694,1), (482233500,340496067233258,0), (482796635,193299918128194,1), (505760135,922114476475069,0),
  (508311635,2712578006955694,0), (531275135,1549750284649444,1), (551124000,1595039778904508,0), (556227000,2187736162558883,1), (602154000,1342638831981383,1), (605268635,2651070061706944,0),
  (609808500,529205354875133,0), (612360000,1266936745521383,1), (620577635,1791778589918194,0), (642978000,30954603126383,0), (643541135,628950867611944,0), (646092635,2671633368846319,0),
  (686353500,2861957870093258,1), (716971500,1121537786190758,1), (743049635,1096811599075069,0), (757795500,2079824294119508,0), (770553000,1480758744537008,0), (776219135,2555896525123819,0),
  (781322135,966334685633194,1), (788413500,2483265461623883,1), (808825500,944656949558258,0), (819031500,616735892344508,0), (819594635,331419830683819,0), (829800635,809471227631944,1),
  (854752500,99559618980758,1), (862407000,2186644305542633,1), (865521635,275735122855069,1), (872613000,1102066336067633,1), (880830635,1686414387850069,1), (903231000,2136054930456383,1),
  (949158000,1543176570632633,0), (952272635,997270634426944,0), (959927135,2080938723055069,0), (964467000,2060170867827008,0), (992533500,1599771159308258,0), (1007842500,2747312883387008,0),
  (1010957135,2579553427142569,0), (1023151500,237679531536383,1), (1025703000,1858177319820758,0), (1026266135,2098590411484444,0), (1036472135,306671071648819,0), (1041575135,1239298939695694,0),
  (1046115000,1076225720016383,0), (1107351000,1756998569648258,0), (1113017135,2694016437679444,0), (1125211500,2759505286735133,0), (1140520500,628200391015133,1), (1141083635,2463816583420069,0),
  (1171138500,22765675504508,1), (1171701635,2006328493611319,0), (1186447500,1674745341090758,1), (1187010635,2786460331721944,1), (1197216635,2003416874901319,1), (1202319635,413855035410694,0),
  (1245132000,356691946307633,1), (1248246635,2754250549742569,1), (1258452635,2853973490560069,1), (1273761635,1364134591886944,0), (1289070635,1135390546982569,1), (1314022500,1359016687225133,0),
  (1329331500,1876010984419508,0), (1334997635,2466910178299444,1), (1354846500,1812865253646383,0), (1367604000,2601004043209508,0), (1419197135,1776310615521319,1), (1426851635,1472774365003819,0),
  (1449815135,2832136350235069,0), (1451803500,1219804917653258,0), (1472778635,912651715667569,1), (1493190635,607659655795069,0), (1507936500,299005500615758,1), (1508499635,2144448406166944,0),
  (1515591000,1251104818785758,0), (1520694000,708815834048258,0), (1523245500,1950985166202008,1), (1534014635,2141536787456944,0), (1546772135,2896737890363194,1), (1566621000,115937474224508,0),
  (1569735635,1733910168056944,0), (1574275500,1194146277771383,0), (1576827000,2688534580678883,0), (1587596135,395111489965069,0), (1592136000,1818324538727633,1), (1602905135,2436338181844444,0),
  (1607445000,569786040645758,0), (1608008135,2233980681499444,1), (1610559635,1502254504442569,1), (1622754000,2095656220855133,0), (1623317135,2761893548856319,1), (1650820500,1635256512336383,1),
  (1727365500,1950257261524508,0), (1735020000,254057386780133,0), (1748340635,1082981410202569,1), (1750329000,771051683974508,0), (1752880500,2769877928389508,1), (1755995135,1914430528076944,0),
  (1763649635,1610894277559444,1), (1768189500,8025605785133,0)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (2900518163668125, 151878781303148, [
  (168399000,1533077906859398,1), (392931000,1440997965155648,0), (850212635,423626513733964,0), (898128000,2684077178156273,1), (1439609135,1390465901623339,1), (1515591000,980598256636898,0),
  (1599790500,1671197819415023,0), (1768189500,151878781303148,0)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (2900518163668125, 180812992233773, [
  (84199500,871412555011898,0), (214889135,2326733293057714,0), (505197000,1423892205234398,1), (804285635,393054517278964,1), (1655923500,226852963085648,0), (1768189500,180812992233773,1)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (2900518163668125, 188092039008773, [
  (43938635,274588031015839,1), (420997500,740571689231273,1), (505197000,1431171252009398,0), (633335135,1241427418905214,1), (757795500,602451776675648,1), (954261000,1247011368601898,0),
  (1122660000,2628210494158148,0), (1768189500,188092039008773,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (2900518163668125, 224487272883773, [
  (84199500,915086835661898,1), (168399000,1605686398440023,0), (308731500,823006893958148,0), (505197000,1467566485884398,1), (561330000,2894805582292523,0), (957375635,354839521710214,1),
  (982327500,546767068846898,0), (1546772135,1321678909599589,1), (1571724000,2480445844625648,1), (1768189500,224487272883773,1)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (2900518163668125, 271619100751898, [
  (252598500,2343417789086273,0), (505197000,1514698313752523,1), (673596000,2895897439308773,0), (757795500,685978838418773,0), (778770635,2739455245200214,1), (1094593500,547858925863148,0),
  (1122660000,2711737555901273,0), (1291059000,1192418517789398,1), (1368167135,805776469421464,1), (1375258500,1883018080567523,1), (1768189500,271619100751898,1)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (2900518163668125, 279262099865648, [
  (84199500,969861662643773,1), (196465500,923821691791898,0), (420997500,831741750088148,0), (505197000,1522341312866273,1), (510863135,641451988475839,1), (701662500,2166900904792523,1),
  (926194500,2074820963088773,1), (1100259635,1608291376365214,1), (1431391500,417382012421273,1), (1768189500,279262099865648,0)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (2900518163668125, 279808028373773, [
  (365427635,2716526247858964,0), (954261000,1338727357966898,1), (954824135,782847472080214,0), (1206859500,510007882633148,0), (1459458000,2581806570967523,1), (1768189500,279808028373773,0)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (2900518163668125, 433577891495648, [
  (69453635,1753508359526464,0), (84199500,1124177454273773,0), (252598500,2505376579830023,0), (477130500,2413296638126273,1), (658850135,2720347747415839,0), (841995000,1538537191940648,1),
  (1403325000,1308337337681273,1), (1768189500,433577891495648,1)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (2900518163668125, 700718908138148, [
  (168399000,2081918033694398,1), (219992135,840169965433339,1), (364864500,2726477625620648,1), (1398785135,2773848741212089,0), (1515591000,1529438383471898,1), (1768189500,700718908138148,1)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (2900518163668125, 865589317591898, [
  (364864500,2891348035074398,1), (503208635,117906549183964,0), (1206859500,1095789171851273,1), (1291059000,1786388734629398,0), (1627857000,1648268822073773,0), (1682001635,2051585324962714,1),
  (1768189500,865589317591898,0)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (2900518163668125, 981326161314398, [
  (533263500,1487765840685023,0), (617463000,2178365403463148,0), (908897135,2097443319645214,0), (1094593500,1257565986425648,0), (1498293635,163764543866464,1), (1768189500,981326161314398,0)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (3287253918823875, 122248606975382, [
  (5103000,1283584124692757,1), (6686735,593891488811701,1), (7144200,1633779065038007,0), (9525600,3281015218475882,1), (11226600,904928111457257,0), (12247200,222481081067132,0),
  (15191735,883864448838451,1), (16212335,1627564657840201,1), (17232935,84479532007951,1), (18711000,1426714447778507,0), (21432600,1941282396047882,0), (24834600,2048527018532882,0),
  (25057535,2546568576673201,0), (27438935,375277450669201,0), (27896400,1001654511352382,0), (28917000,2463068732369132,1), (33222335,1778738327612326,0), (37644935,1666543953320326,0),
  (38665535,2410244162322076,1), (40143600,3245748236851007,0), (41844600,297964796123882,1), (45469535,1555999496297326,1), (46267200,866155055635757,1), (47850935,385176954283201,1),
  (48308400,1216349995981007,1), (48988800,809026670196632,1), (49551935,2815711331178826,0), (50349600,2567013520316132,0), (51593135,2159250497775451,1), (52390800,487499042400257,0),
  (54654935,1388945372811076,0), (58056935,1962291623788576,0), (58737335,2076960873984076,0), (60215400,1591706174678507,1), (72005135,311136916836826,0), (73025735,2484077960109826,0),
  (73823400,2306532831472757,1), (75524400,2646003309569507,0), (80627400,1663477575880007,0), (81190535,2859640378465951,1), (85613135,317736585912826,0), (88674935,3120533546626576,1),
  (89355335,2091810129405076,1), (90716135,2606996796650326,1), (92194200,170096207776382,1), (92874600,191545132273382,1), (93437735,1922281130015326,1), (96499535,437355587915326,0),
  (100922135,2183174298175951,1), (101602535,1869071298090076,1), (106142400,1753191827381882,1), (106705535,2014470257420701,1), (107163000,1213668880418882,0), (112606200,1956956610103382,0),
  (113169335,102422382308326,1), (114647400,1735455216740132,0), (118389600,1996348384900757,0), (118729800,2149996930576382,1), (118952735,1220035092397201,0), (119292935,3135382802047576,0),
  (119410200,2886066272209007,1), (123375335,2965853802657826,1), (124395935,2137389093961201,0), (127575000,3000529282745882,1), (131540135,2912643970732576,1), (131997600,1996554624559382,1),
  (132220535,740527886094076,0), (134038800,3061369982040257,0), (134719200,2939894823110132,1), (135282335,1399463595400951,0), (136302935,1571467470694201,0), (138121200,903278194188257,1),
  (139364735,2659175430282451,0), (139822200,813976422003632,0), (140162400,2253941718523382,0), (140385335,1544862554731576,1), (141183000,428102020716257,0), (144925200,688995188876882,0),
  (145828535,461279388315826,1), (149007600,817688735858882,1), (156034535,2181318141248326,0), (156151800,1471674693358757,0), (160797335,983065724637076,1), (161595000,2072038339616132,1),
  (162158135,1784100558736576,1), (165900335,270920183404951,0), (166240535,2615040143336701,0), (166357800,792939976823882,1), (168281735,1243958892797701,0), (168739200,2583100213688882,0),
  (173842200,1314726313145132,0), (174862800,2776140534161882,0), (176446535,1190749060872451,0), (177467135,1362752936165701,1), (180188735,2964822604364701,1), (182687400,3165727249304507,0),
  (183027600,746742293291882,0), (183708000,339418967507507,0), (186652535,2196167396669326,0), (187790400,611036597916632,0), (191755535,1198173688582951,0), (195497735,2972247232075201,1),
  (195837935,1314492856047451,0), (196295400,2880085322108882,1), (200037600,3140978490269507,0), (200377800,150297200548382,0), (200600735,1545481273707451,0), (204120000,411190368709007,1),
  (204683135,2233496774880451,1), (205140600,1443832339444382,0), (209105735,2978846901151201,0), (209223000,2572994470416257,0), (213188135,2809317901761451,1), (216707400,3094780806737507,1),
  (217270535,1353472151527576,1), (221012735,3127545695019826,0), (221810400,1683482822766632,1), (222033335,583991985197701,1), (223053935,2328160778189326,1), (224532000,2626823021317382,1),
  (226115735,1414931569797826,0), (226913400,2987742423911132,1), (229517735,844885153358326,1), (229975200,1940869916730632,0), (231676200,851099560556132,0), (233037000,2466162327248507,0),
  (235641335,304743487419451,1), (235758600,122248606975382,1)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (3792985290950625, 38693152211158, [
  (563135,3422008314104144,1), (56133000,3350029517326783,1), (76545000,1660688744351158,1), (117369000,3229379317031158,1), (168399000,2386731665656783,0), (306180000,3063515037729283,1),
  (321489000,848263135259908,1), (322052135,2282613523146644,0), (382725000,1881999762644908,1), (392931000,460135962316783,1), (398034000,821134687856158,1), (408240000,58920503345533,0),
  (438858000,1400350836809908,1), (530712000,1136919334389283,1), (566433000,3169173201301783,1), (622566000,2687524275466783,0), (627669000,1729223769371158,0), (643541135,1967780751961019,1),
  (668493000,824228282735533,1), (775656000,2303442572750533,0), (826686000,306408093695533,0), (887922000,1340144721080533,0), (959364000,3590616011407408,0), (964467000,2632315505311783,1),
  (965030135,333648749140394,1), (1025703000,2346752901061783,0), (1148175000,3424751732105533,0), (1194102000,901806123556783,0), (1209411000,335678260631158,1), (1270647000,544852868244283,1),
  (1280853000,1761587531186158,0), (1285956000,3112060680451783,0), (1286519135,2327589633316019,1), (1311471000,2443368248833033,1), (1342089000,2630411754616783,1), (1372707000,1498156028765533,0),
  (1403325000,3169411170138658,0), (1418634000,2768195711167408,0), (1469664000,2090460463747408,0), (1495179000,2411242455854908,0), (1530900000,1804897859497408,0), (1602342000,757121070736783,0),
  (1608008135,33808014677894,1), (1632960000,1603814192338033,0), (1663578000,966295678349908,1), (1694196000,163864760407408,0), (1724814000,185995862236783,1), (1816668000,1901513207268658,0),
  (1908522000,2627556128574283,0), (1923831000,2226340669603033,0), (1928934000,938215355598658,1), (1929497135,48800051401019,1), (2097333000,3286253869044283,1), (2138157000,1061959150773658,0),
  (2158569000,2341041648976783,0), (2250986135,3197127763257269,1), (2265732000,1841307091539283,1), (2306556000,3409997664219283,0), (2311659000,2451697158123658,0), (2326968000,896094871471783,0),
  (2342277000,2473828259953033,0), (2418822000,2446699812549283,0), (2572475135,573521336710394,0), (2597427000,239538850533658,0), (2628045000,1580969183998033,0), (2878092000,1624279512309283,0),
  (2893401000,1058151649383658,0), (2893964135,3392024240657894,1), (2964843000,2484060919938658,0), (3010770000,785677331161783,0), (3138345000,2389587291699283,1), (3215453135,3571928681335394,0),
  (3398598000,516296607819283,1), (3470040000,1942205878374283,1), (3536379000,38693152211158,0)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (5478756531373125, 41934031276429, [
  (56133000,2389972544722054,0), (92417135,4927840486067372,0), (112266000,4738011058167679,1), (148550135,3362481477103622,1), (168399000,1607293040240179,0), (204683135,1797122468139872,1),
  (260816135,231763459176122,1), (280665000,824613535758304,1), (373082135,2579801972621747,0), (392931000,41934031276429,1)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (5478756531373125, 72869980070179, [
  (10769135,5466125995078622,1), (56133000,2420908493515804,0), (235301135,4683446490596747,0), (280665000,855549484552054,0), (291434135,3118087481632997,1), (336798000,3203587997997679,0),
  (347567135,1552728472669247,0), (392931000,72869980070179,1)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (5478756531373125, 79057169828929, [
  (61799135,3028373230131122,0), (112266000,4775134196720179,1), (117932135,1463014221167372,1), (168399000,1644416178792679,1), (174065135,5376411743576747,1), (224532000,3992454692238304,0),
  (230198135,3811052734612997,0), (280665000,861736674310804,1), (286331135,2245693725649247,0), (336798000,3209775187756429,0), (342464135,680334716685497,1), (392931000,79057169828929,1)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (5478756531373125, 119273903260804, [
  (56696135,2292097648839872,1), (112829135,726738639876122,1), (168399000,1684632912224554,1), (168962135,4640136162285497,0), (224532000,4032671425670179,1), (280665000,901953407742679,0),
  (337361135,5422815666767372,0), (392931000,119273903260804,0)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (5478756531373125, 307983190902679, [
  (41387135,593714060062997,1), (97520135,4507111582472372,0), (112266000,5004060217793929,1), (168399000,1873342199866429,0), (209786135,1376393564544872,0), (280665000,1090662695384554,0),
  (322052135,3724432077990497,1), (392931000,307983190902679,0)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (5478756531373125, 660653007151429, [
  (31181135,3306796769274872,0), (56133000,3008691520597054,1), (87314135,1741437760311122,1), (112266000,5356730034042679,0), (143447135,176078751347372,1), (336798000,3791371025078929,1),
  (367979135,4872155778238622,1), (392931000,660653007151429,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (5478756531373125, 710150525221429, [
  (56133000,3058189038667054,0), (158756135,207014700141122,1), (214889135,4120412222550497,0), (271022135,2555053213586747,0), (336798000,3840868543148929,1), (392931000,710150525221429,0)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (5478756531373125, 768928827929554, [
  (26078135,5224825594487372,1), (56133000,3116967341375179,0), (138344135,2094107576559872,1), (168399000,2334287836893304,1), (194477135,528748567596122,0), (224532000,4682326350338929,0),
  (250610135,4442146090005497,0), (336798000,3899646845857054,1), (362876135,1311428072077997,0), (392931000,768928827929554,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (5478756531373125, 772022422808929, [
  (51593135,432847126335497,1), (112266000,5468099449700179,1), (163859135,2780885639781122,1), (224532000,4685419945218304,1), (276125135,5128924153226747,0), (392931000,772022422808929,0)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (5478756531373125, 1081381910746429, [
  (20975135,5339288605024247,1), (56133000,3429420424192054,0), (133241135,2208570587096747,1), (168399000,2646740919710179,0), (189374135,643211578132997,1), (224532000,4994779433155804,0),
  (245507135,4556609100542372,0), (280665000,1864061415228304,0), (301640135,2991250091578622,0), (336798000,4212099928673929,1), (357773135,1425891082614872,1), (392931000,1081381910746429,1)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (5478756531373125, 1938307692333304, [
  (15872135,961851850708622,1), (56133000,4286346205778929,1), (72005135,4875249373117997,0), (128138135,3309890364154247,1), (168399000,3503666701297054,0), (240404135,179172346226747,0),
  (280665000,2720987196815179,0), (336798000,5069025710260804,1), (352670135,2527210859672372,0), (392931000,1938307692333304,0)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (9861761756471625, 2483648610677837, [
  (563135,3012496703340016,1), (5666135,9593191730746516,0), (8727935,5309181541788016,0), (28119335,44501776067641,1), (37304735,913183218196141,0), (39345935,201037676964016,1),
  (64297800,6264640272249962,1), (74046335,4816681236991516,1), (76087535,6248396947166266,0), (80169935,4395333614420641,0), (92417135,4410182869841641,0), (106705535,1140253082342266,0),
  (128595600,6186681681289712,1), (131199935,8887852098249016,1), (138344135,2322006326263516,1), (141405935,5755896642369766,1), (171003335,5505934176116266,0), (177126935,7657220055233641,1),
  (178147535,4514127657788641,1), (192893400,5679950840048087,0), (196518335,2392540289513266,1), (198559535,9827067503627266,1), (201621335,3827968313543266,0), (217950935,4991159988188266,1),
  (245507135,5453343063166891,1), (257191200,7317081250213337,0), (265919135,904521152533891,0), (268980935,4767183718921516,0), (270001535,6769358324853016,0), (278166335,9066043163301016,0),
  (305722535,7384364986872766,1), (321489000,8096667159815837,0), (330216935,6556518997152016,0), (333278735,1843736557912141,1), (334299335,9848722667782891,1), (346546535,6862166171234266,0),
  (370020335,6176006826988891,0), (385786800,3302213815760462,1), (386349935,7339198501633891,0), (389411735,2626416062394016,1), (395535335,8636652194043766,1), (397576535,7495734402530266,0),
  (398597135,5210186505648016,0), (425132735,7957917477508891,0), (428194535,9247946542208266,1), (450084600,6654433227051212,0), (450647735,9561018344001016,1), (455750735,277140110996641,0),
  (465956735,6149401911026266,1), (502698335,2334999424756891,1), (510863135,6775545514611766,0), (514382400,8720335887497837,1), (514945535,9210204684679891,0), (518007335,638471992907641,1),
  (530254535,653321248328641,0), (578680200,7356060545693462,0), (579243335,1999035020856766,0), (591490535,5444062278528766,1), (594552335,9306724844916391,1), (599655335,451618862193391,1),
  (603737735,3743822532824266,0), (618026135,1760209496169016,0), (627211535,913801937172016,0), (631293935,2062144356396016,1), (636396935,6070205882114266,0), (642978000,3419151702200837,1),
  (643541135,9366121866600391,1), (648644135,4369966136409766,0), (651705935,2229817198858141,1), (652726535,2516902803664141,1), (654767735,9522657767496766,1), (682323935,4839573839098891,0),
  (700694735,1860441970260766,1), (703756535,7009421287492516,0), (707275800,2483648610677837,0)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (16436269594119375, 636667061263787, [
  (1701000,2546446300131287,1), (5103000,5651384360730662,1), (15309000,14251578125393162,0), (20975135,3304215901382491,1), (27779135,4070396233174366,1), (45927000,14325824402498162,0),
  (46490135,15288802464081241,0), (57834000,4111805309095037,1), (68603135,6523616972518741,0), (76545000,10112348176789412,0), (78246000,5590543661436287,1), (78809135,15891022267266241,1),
  (83912135,4853075737656241,0), (91854000,10864091732477537,1), (97520135,10673158904053741,1), (127575000,946026549201287,0), (134942135,237432177628741,0), (144585000,6466031012299412,0),
  (153653135,11455838408535616,0), (164997000,12947112284590037,1), (174065135,9466656901097491,1), (188811000,13243066194716912,0), (190512000,8721261679363787,1), (210924000,5912277528891287,0),
  (219992135,4455033196509991,1), (242105135,3550672293439366,0), (247208135,1802791186592491,0), (251748000,14586717570658787,1), (265919135,13021197417499366,1), (267057000,7477636537855037,0),
  (272160000,3916908831694412,0), (292572000,3966406349764412,1), (295974000,5642103576092537,0), (297675000,11124984900638162,0), (301640135,7217613423791866,1), (306180000,7810713586534412,1),
  (316386000,689258174213162,0), (316949135,15551758028828116,1), (326592000,5716349853197537,0), (336798000,10028821115046287,1), (341901000,15043538414513162,0), (347567135,1491369302068741,0),
  (357773135,8000292928273741,1), (358911000,13417338706255037,0), (367416000,11532308226422537,1), (379323000,10608354555782537,1), (403137000,13048169717316287,0), (413343000,3068232636452537,1),
  (423549000,13097667235386287,1), (433755000,4546970988793787,1), (434318135,15369235930944991,1), (443961000,3857099330693162,0), (461534135,12002373503891866,1), (464936135,7740430958406241,0),
  (466637135,6681390311366866,1), (474579000,12506790613425662,0), (475142135,5673909578983741,0), (480245135,6784510140679366,1), (495554135,5113968905816866,0), (497255135,9057271178726866,1),
  (505197000,14724898141937537,0), (510300000,3303345847285037,1), (512001000,8071606754695037,1), (522770135,7464069815848741,0), (563594135,16348874309413741,0), (568134000,9636965763658787,0),
  (573800135,13567732512855616,1), (578903135,8246749320330616,1), (581742000,7764309663343787,0), (582305135,11131010946201241,1), (587408135,7239268587947491,1), (588546000,7542602030321912,0),
  (602717135,1281004850271241,0), (614624135,15306332835064366,1), (624267000,11202324772622537,1), (629933135,14350412017337491,0), (633335135,10088469471851866,1), (637875000,9329668672307537,0),
  (638438135,11913690450683116,1), (639576000,4807864156954412,0), (644679000,9107961039285662,0), (649782000,4117992498853787,0), (675297000,4894484813576912,0), (689468135,10871148976333741,0),
  (709880135,4594244966081866,1), (711581135,15683751410348116,1), (716684135,6075045715009366,1), (726890135,435422249908741,0), (730292135,10465888047135616,1), (734832000,9564781883140037,1),
  (737096135,14805170464605616,0), (745038000,1728706053683162,0), (755807135,9587307101393116,1), (818744135,1846101514903741,1), (828387000,6694957033373162,1), (828950135,7640404723973116,1),
  (833490000,3134229327212537,1), (834053135,13753348205618116,1), (857304000,4859424071610662,1), (862970135,15044408468610616,1), (872613000,9184269712976912,1), (900392135,4608681742185616,0),
  (915138000,11907664405120037,1), (941216135,9205763732936866,1), (970133135,14784546498743116,0), (987143135,4194140028349366,1), (990545135,8507642488491241,1), (992246135,3160879338638116,0),
  (997349135,9988443237418741,1), (1001889000,7830306354103787,0), (1016060135,4770579874206241,1), (1025703000,9555501098501912,1), (1047816000,7941675769761287,1), (1048379135,3943558843119991,1),
  (1051781135,7542440886126241,1), (1058585135,447796629426241,0), (1066527000,13942218637455662,0), (1073331000,7288927250213162,1), (1086939000,5416271149898162,1), (1097708135,15393984689979991,0),
  (1103949000,9507034778725037,1), (1114718135,1230476133908116,0), (1149876000,6759922525840037,0), (1154979000,1769953985408162,1), (1155542135,6542178541794991,1), (1158944135,10855681001936866,1),
  (1175391000,8251035257698787,0), (1178793000,636667061263787,1)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (49308808782358125, 1, [
  (563135,7547195608740743,1), (5666135,8701106498747618,1), (20975135,18594422922988868,1), (77108135,24855858958843868,1), (138344135,36558928387519493,1), (245507135,43640167066408868,0),
  (327155135,2074626267126368,1), (398597135,3222349967374493,1), (434318135,39169922465711993,0), (510863135,15745222039084493,0), (526172135,25638538463325743,0), (643541135,43603043927856368,0),
  (648644135,40469232315049493,1), (658850135,14906857826773868,0), (720086135,45904678518111368,0), (847661135,4005029471856368,0), (903794135,10266465507711368,1), (908897135,47866017671635118,1),
  (965030135,4818644925131993,1), (980339135,31862851360628243,0), (1041575135,34990475783676368,0), (1153841135,47513347855386368,1), (1230386135,39095676188606993,0), (1271210135,39751518303034493,0),
  (1306931135,4951669504945118,1), (1352858135,11049145012193243,1), (1378373135,23250283216448243,1), (1398785135,8571175513813868,1), (1439609135,9227017628241368,0), (1516154135,28679542229751368,1),
  (1546772135,42034591324013243,0), (1582493135,24385632537178868,1), (1608008135,28011325735806368,1), (1623317135,33616919657233868,0), (1720274135,40534197807516368,1), (1761098135,15463704905061368,0),
  (1812128135,11995785045281993,1), (1858055135,18093260552530118,1), (1873364135,27986576976771368,0), (2041763135,46770885084336368,1), (2067278135,48252717031556993,1), (2133617135,48246529841798243,1),
  (2164235135,12292770153701993,0), (2174441135,36039204447784493,1), (2194853135,6353067985301993,1), (2225471135,47578313347853243,1), (2342840135,5514703772991368,0), (2546960135,4506191842315118,1),
  (2572475135,5988023789535743,1), (2649020135,44735299653707618,0), (2822522135,26084016125955743,0), (2832728135,41255005414410743,1), (3031745135,503080068403868,1), (3047054135,1820951487017618,1),
  (3128702135,43865999492603243,1), (3159320135,14343823558727618,0), (3215453135,20605259594582618,1), (3220556135,30334615490216993,0), (3230762135,32642437270230743,0), (3353234135,19602934853665118,0),
  (3419573135,36747637675161368,1), (3450191135,11513184244099493,1), (3460397135,37403479789588868,0), (3511427135,14640808667147618,1), (3536379000,1,0)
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

private def orbList_67 : List Orbit := [orb134]
private lemma orbList_67_ok : ∀ o ∈ orbList_67, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (forall_append orbList_25_ok (forall_append orbList_26_ok (forall_append orbList_27_ok (forall_append orbList_28_ok (forall_append orbList_29_ok (forall_append orbList_30_ok (forall_append orbList_31_ok (forall_append orbList_32_ok (forall_append orbList_33_ok (forall_append orbList_34_ok (forall_append orbList_35_ok (forall_append orbList_36_ok (forall_append orbList_37_ok (forall_append orbList_38_ok (forall_append orbList_39_ok (forall_append orbList_40_ok (forall_append orbList_41_ok (forall_append orbList_42_ok (forall_append orbList_43_ok (forall_append orbList_44_ok (forall_append orbList_45_ok (forall_append orbList_46_ok (forall_append orbList_47_ok (forall_append orbList_48_ok (forall_append orbList_49_ok (forall_append orbList_50_ok (forall_append orbList_51_ok (forall_append orbList_52_ok (forall_append orbList_53_ok (forall_append orbList_54_ok (forall_append orbList_55_ok (forall_append orbList_56_ok (forall_append orbList_57_ok (forall_append orbList_58_ok (forall_append orbList_59_ok (forall_append orbList_60_ok (forall_append orbList_61_ok (forall_append orbList_62_ok (forall_append orbList_63_ok (forall_append orbList_64_ok (forall_append orbList_65_ok (forall_append orbList_66_ok (orbList_67_ok)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [173, 1748, 75773, 123023, 134048, 162398, 198623, 200198, 302573] [
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(55,0,3),(106,6,7),(124,3,4),(61,3,4),(92,0,1),(80,4,5),(114,2,3),(34,0,1),(45,0,1),(57,53,54),(107,0,1),(85,40,42),(84,49,51),(82,30,31),(133,124,125),(119,74,76),(132,66,67),(120,7,8),(134,0,1),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(50,3,4),(105,10,11),(123,6,7),(62,7,8),(86,2,3),(75,3,4),(113,4,5),(13,0,2),(42,2,3),(58,41,44),(107,47,48),(85,88,91),(84,31,36),(81,19,23),(133,33,35),(119,75,79),(132,20,22),(120,31,33),(134,0,2),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,0,5),(96,4,3),(130,4,1),(60,10,12),(87,9,6),(74,0,2),(112,7,9),(25,2,3),(35,6,8),(57,2,15),(107,118,7),(85,110,74),(84,48,10),(82,8,26),(133,1,27),(119,82,86),(132,26,50),(120,11,18),(134,0,6),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(50,3,4),(105,10,11),(123,6,7),(62,3,8),(86,12,13),(75,0,2),(113,6,8),(31,0,2),(42,6,8),(57,6,9),(107,125,23),(85,62,78),(84,47,63),(82,4,7),(133,20,65),(119,88,47),(132,20,58),(120,22,33),(134,0,8),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(48,4,3),(97,2,6),(125,6,7),(67,0,5),(83,5,8),(78,4,6),(115,7,1),(32,0,1),(38,1,7),(58,62,16),(107,5,31),(85,20,54),(84,23,50),(81,35,47),(133,6,58),(119,90,65),(132,56,31),(120,14,25),(134,0,9),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,2,5),(96,10,11),(130,6,11),(60,8,1),(87,5,11),(74,4,8),(112,1,5),(20,7,1),(35,2,10),(58,5,46),(107,108,19),(85,13,83),(84,20,85),(81,20,60),(133,119,51),(119,92,123),(132,26,9),(120,4,18),(134,0,11),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(52,1,5),(102,2,1),(128,4,1),(66,8,3),(89,8,5),(77,4,1),(117,5,2),(22,0,3),(36,3,8),(57,17,35),(107,115,29),(85,2,107),(84,43,18),(82,46,2),(133,23,98),(119,96,59),(132,52,47),(120,24,43),(134,0,12),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(51,1,3),(104,6,5),(126,4,7),(59,3,9),(88,3,1),(79,0,3),(111,3,6),(15,4,2),(43,0,7),(58,10,23),(107,37,87),(85,56,33),(84,19,125),(81,41,57),(133,62,126),(119,97,63),(132,7,2),(120,50,63),(134,0,13),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(52,2,5),(102,4,9),(128,0,5),(66,6,9),(89,4,9),(77,4,2),(117,4,2),(22,2,1),(36,0,2),(57,33,32),(107,81,24),(85,73,47),(84,39,4),(82,17,15),(133,11,116),(119,110,2),(132,52,10),(120,17,43),(134,0,20),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [321473, 379748, 417548, 425423, 444323, 501023, 530948, 559298, 578198] [
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(51,1,3),(104,6,5),(126,4,7),(59,0,9),(88,13,12),(79,8,2),(111,4,8),(19,2,6),(43,4,2),(57,36,57),(107,113,57),(85,25,16),(84,38,27),(82,33,44),(133,46,26),(119,112,35),(132,7,43),(120,41,63),(134,0,21),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(54,0,2),(101,0,2),(129,2,3),(69,6,2),(94,4,7),(70,0,3),(116,1,4),(18,2,4),(40,4,2),(58,33,51),(107,3,88),(85,70,124),(84,9,71),(81,53,5),(133,49,57),(119,117,18),(132,38,23),(120,45,68),(134,0,23),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(50,0,4),(105,0,4),(123,10,3),(62,5,13),(86,9,6),(75,3,1),(113,7,5),(13,3,7),(42,0,7),(58,37,28),(107,55,26),(85,101,80),(84,7,113),(81,10,3),(133,112,4),(119,124,89),(132,20,14),(120,74,33),(134,0,26),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(51,2,3),(104,0,3),(126,6,5),(59,8,4),(88,6,4),(79,8,4),(111,2,8),(19,3,5),(43,8,6),(57,51,52),(107,79,49),(85,94,81),(84,28,15),(82,56,58),(133,30,55),(119,125,102),(132,7,4),(120,28,63),(134,0,27),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(53,5,1),(98,3,2),(121,0,7),(68,7,9),(91,4,5),(71,0,5),(108,0,5),(16,5,2),(39,8,9),(57,56,11),(107,111,86),(85,48,58),(84,26,41),(82,6,29),(133,66,96),(119,0,13),(132,32,36),(120,53,1),(134,0,29),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(54,0,2),(101,0,2),(129,2,3),(69,3,2),(94,1,5),(70,2,1),(116,3,2),(24,0,1),(40,0,3),(57,63,14),(107,69,59),(85,37,112),(84,22,99),(82,41,53),(133,32,91),(119,6,116),(132,38,59),(120,30,68),(134,0,34),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(53,0,1),(98,8,9),(121,1,6),(68,4,1),(91,0,11),(71,2,1),(108,4,3),(27,0,2),(39,4,1),(58,56,38),(107,104,99),(85,84,67),(84,0,112),(81,16,63),(133,56,111),(119,10,42),(132,32,63),(120,48,1),(134,0,35),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(46,5,3),(103,0,7),(131,7,4),(63,7,10),(90,1,2),(72,0,1),(110,0,1),(23,0,1),(41,5,8),(58,61,14),(107,85,89),(85,75,93),(84,126,14),(81,0,15),(133,40,105),(119,12,99),(132,0,42),(120,37,72),(134,0,37),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,6,5),(96,0,5),(130,10,7),(60,5,4),(87,10,2),(74,4,6),(112,3,5),(20,0,8),(35,1,12),(58,2,30),(107,120,126),(85,31,72),(84,122,40),(81,12,46),(133,78,19),(119,16,8),(132,26,3),(120,58,18),(134,0,39),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [671123, 786098, 793973, 871148, 935723, 965648, 975098, 992423, 993998] [
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(48,2,3),(97,3,7),(125,0,5),(67,4,8),(83,6,7),(78,0,2),(115,3,5),(14,2,5),(38,2,6),(57,21,27),(107,77,107),(85,4,26),(84,13,33),(82,12,21),(133,81,53),(119,26,50),(132,56,64),(120,60,25),(134,0,44),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,1,5),(96,7,1),(130,0,5),(60,11,6),(87,0,3),(74,4,9),(112,0,5),(20,7,5),(35,0,10),(58,26,24),(107,51,112),(85,36,64),(84,114,11),(81,9,7),(133,48,73),(119,37,14),(132,26,72),(120,44,18),(134,0,48),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(47,1,2),(99,3,1),(127,0,3),(64,2,6),(93,0,3),(73,4,2),(109,0,4),(26,0,1),(44,6,4),(57,40,45),(107,76,10),(85,28,66),(84,5,44),(82,50,62),(133,97,114),(119,38,31),(132,13,57),(120,67,52),(134,0,49),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(46,1,3),(103,8,3),(131,5,6),(63,9,8),(90,0,11),(72,0,4),(110,5,1),(23,0,5),(41,0,8),(58,40,4),(107,124,71),(85,19,17),(84,110,108),(81,30,51),(133,0,54),(119,45,41),(132,0,73),(120,10,72),(134,0,51),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(55,2,3),(106,3,4),(124,5,2),(61,0,5),(92,4,2),(80,4,2),(114,5,3),(34,0,2),(45,3,1),(57,62,24),(107,103,67),(85,1,76),(84,123,72),(82,43,9),(133,18,94),(119,51,36),(132,66,15),(120,21,8),(134,0,53),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(48,0,3),(97,5,4),(125,3,2),(67,6,1),(83,4,2),(78,4,1),(115,4,1),(32,3,2),(38,9,4),(58,55,52),(107,13,114),(85,49,29),(84,105,84),(81,25,17),(133,39,120),(119,54,93),(132,56,17),(120,36,25),(134,0,55),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(46,2,3),(103,1,2),(131,0,1),(63,5,2),(90,7,5),(72,0,7),(110,2,1),(23,3,4),(41,3,2),(58,58,63),(107,91,62),(85,87,82),(84,103,96),(81,55,62),(133,117,84),(119,56,111),(132,0,33),(120,2,72),(134,0,56),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(46,1,3),(103,8,3),(131,5,6),(63,4,8),(90,6,8),(72,5,3),(110,6,4),(28,3,1),(41,1,4),(57,5,29),(107,64,41),(85,118,3),(84,121,6),(82,14,40),(133,113,88),(119,57,17),(132,0,39),(120,0,72),(134,0,57),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,3,5),(96,2,9),(130,2,3),(60,3,9),(87,4,7),(74,4,3),(112,6,5),(20,4,3),(35,13,4),(58,60,20),(107,122,95),(85,46,59),(84,102,116),(81,6,33),(133,22,115),(119,58,19),(132,26,68),(120,23,18),(134,0,58),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [1068023, 1097948, 1115273, 1134173, 1192448, 1249148, 1294823, 1313723, 1353098] [
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(53,4,1),(98,0,4),(121,5,2),(68,10,3),(91,1,10),(71,0,7),(108,6,5),(16,5,6),(39,6,9),(57,16,58),(107,52,45),(85,69,38),(84,119,93),(82,59,38),(133,118,109),(119,69,33),(132,32,25),(120,3,1),(134,0,63),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,4,5),(96,6,8),(130,8,9),(60,0,2),(87,13,16),(74,4,5),(112,4,5),(20,7,2),(35,7,10),(58,15,19),(107,90,92),(85,106,114),(84,98,104),(81,38,44),(133,10,15),(119,77,85),(132,26,30),(120,16,18),(134,0,3),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,3,5),(96,2,9),(130,2,3),(60,13,9),(87,12,1),(74,0,1),(112,8,9),(25,0,4),(35,3,11),(57,22,48),(107,61,70),(85,10,44),(84,117,17),(82,55,20),(133,8,17),(119,78,118),(132,26,35),(120,15,18),(134,0,4),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(52,3,5),(102,6,7),(128,6,9),(66,2,4),(89,2,7),(77,4,5),(117,1,2),(22,0,4),(36,6,8),(57,26,8),(107,93,100),(85,97,14),(84,115,42),(82,3,45),(133,44,60),(119,80,29),(132,52,70),(120,39,43),(134,0,5),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(47,0,2),(99,5,2),(127,5,4),(64,0,5),(93,6,5),(73,0,3),(109,5,2),(21,0,1),(44,0,5),(58,22,6),(107,110,8),(85,5,123),(84,92,80),(81,31,8),(133,47,89),(119,84,9),(132,13,48),(120,42,52),(134,0,7),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(50,1,4),(105,3,2),(123,4,9),(62,2,6),(86,7,15),(75,3,8),(113,0,5),(13,0,1),(42,10,3),(58,31,11),(107,68,106),(85,122,57),(84,87,16),(81,61,39),(133,16,79),(119,91,113),(132,20,74),(120,20,33),(134,0,10),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(48,1,3),(97,0,1),(125,4,1),(67,7,3),(83,1,10),(78,0,5),(115,0,5),(14,2,1),(38,0,6),(57,50,10),(107,22,72),(85,23,6),(84,107,88),(82,5,32),(133,123,76),(119,98,70),(132,56,55),(120,6,25),(134,0,14),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(47,0,2),(99,5,2),(127,5,4),(64,4,5),(93,1,2),(73,4,1),(109,1,4),(26,3,4),(44,2,3),(57,55,31),(107,50,102),(85,105,111),(84,106,111),(82,16,57),(133,31,108),(119,100,107),(132,13,16),(120,29,52),(134,0,15),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(50,2,4),(105,7,1),(123,0,1),(62,12,1),(86,4,8),(75,3,9),(113,9,5),(13,3,8),(42,5,7),(58,50,8),(107,35,97),(85,68,113),(84,81,2),(81,32,48),(133,3,100),(119,104,49),(132,20,34),(120,13,33),(134,0,16),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1370423, 1371998, 1389323, 1447598, 1483823, 1494848, 1523198, 1559423, 1568873] [
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(50,1,4),(105,3,2),(123,4,9),(62,11,6),(86,1,11),(75,0,6),(113,2,8),(31,0,1),(42,1,8),(57,61,37),(107,12,78),(85,98,43),(84,101,46),(82,47,28),(133,127,102),(119,105,83),(132,20,40),(120,9,33),(134,0,17),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(56,2,4),(100,2,1),(122,4,1),(65,6,2),(95,1,5),(76,0,3),(118,0,3),(33,0,1),(37,1,5),(58,53,25),(107,66,9),(85,15,92),(84,78,24),(81,42,18),(133,37,7),(119,106,87),(132,46,69),(120,35,56),(134,0,18),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(56,1,4),(100,0,3),(122,2,3),(65,4,7),(95,0,6),(76,4,2),(118,1,5),(29,0,2),(37,6,7),(57,3,60),(107,40,116),(85,52,12),(84,100,65),(82,61,51),(133,34,13),(119,108,121),(132,46,1),(120,32,56),(134,0,19),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(51,0,3),(104,1,7),(126,2,1),(59,10,7),(88,11,14),(79,0,7),(111,9,6),(15,4,1),(43,9,7),(58,0,54),(107,56,14),(85,89,121),(84,76,109),(81,27,14),(133,41,38),(119,114,101),(132,7,51),(120,38,63),(134,0,22),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(53,2,1),(98,1,7),(121,8,9),(68,8,6),(91,7,2),(71,0,4),(108,1,5),(16,0,4),(39,5,3),(57,13,43),(107,60,25),(85,79,24),(84,95,45),(82,49,23),(133,75,87),(119,120,40),(132,32,19),(120,57,1),(134,0,24),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(46,0,3),(103,5,4),(131,8,3),(63,0,1),(90,9,4),(72,0,6),(110,3,1),(23,0,2),(41,7,8),(58,9,49),(107,65,32),(85,41,127),(84,74,34),(81,22,58),(133,61,77),(119,122,60),(132,0,60),(120,49,72),(134,0,25),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(54,3,2),(101,1,3),(129,4,1),(69,5,4),(94,3,2),(70,0,4),(116,0,4),(18,0,3),(40,1,6),(58,12,17),(107,44,20),(85,34,30),(84,70,64),(81,2,11),(133,45,71),(119,126,115),(132,38,37),(120,40,68),(134,0,28),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(55,1,3),(106,1,5),(124,0,7),(61,2,1),(92,3,5),(80,4,3),(114,4,3),(34,0,3),(45,2,1),(57,23,7),(107,46,30),(85,18,61),(84,91,124),(82,39,19),(133,82,106),(119,1,52),(132,66,5),(120,61,8),(134,0,30),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(51,0,3),(104,1,7),(126,2,1),(59,6,7),(88,2,9),(79,8,6),(111,0,8),(19,2,4),(43,12,2),(57,25,18),(107,6,119),(85,63,108),(84,90,8),(82,10,1),(133,24,68),(119,3,73),(132,7,21),(120,26,63),(134,0,31),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1579898, 1587773, 1635023, 1664948, 1721648, 1729523, 1749998, 1759448, 1768898] [
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(56,3,4),(100,6,7),(122,6,7),(65,0,3),(95,3,7),(76,0,5),(118,4,3),(33,2,3),(37,0,3),(58,18,21),(107,11,123),(85,22,85),(84,67,127),(81,40,43),(133,14,59),(119,4,94),(132,46,62),(120,19,56),(134,0,32),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(53,3,1),(98,5,6),(121,3,4),(68,5,2),(91,3,8),(71,0,6),(108,7,5),(16,3,1),(39,0,7),(57,28,41),(107,28,18),(85,11,86),(84,89,30),(82,24,36),(133,63,104),(119,5,109),(132,32,53),(120,51,1),(134,0,33),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,1,5),(96,7,1),(130,0,5),(60,7,6),(87,15,14),(74,0,10),(112,10,9),(25,2,1),(35,9,8),(57,38,34),(107,38,36),(85,95,90),(84,86,83),(82,18,13),(133,83,12),(119,11,67),(132,26,61),(120,62,18),(134,0,36),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(50,5,4),(105,5,8),(123,8,5),(62,0,10),(86,0,5),(75,3,5),(113,3,5),(13,3,5),(42,9,7),(58,27,59),(107,74,83),(85,7,45),(84,62,97),(81,54,26),(133,99,43),(119,15,127),(132,20,65),(120,69,33),(134,0,38),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(49,3,5),(96,2,9),(130,2,3),(60,3,9),(87,8,7),(74,4,7),(112,2,5),(20,7,6),(35,5,10),(58,36,3),(107,34,54),(85,126,99),(84,58,29),(81,29,52),(133,69,29),(119,20,103),(132,26,18),(120,54,18),(134,0,40),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(47,3,2),(99,0,4),(127,1,2),(64,3,1),(93,7,4),(73,4,5),(109,3,4),(26,0,2),(44,1,4),(57,49,19),(107,58,80),(85,116,100),(84,79,59),(82,11,42),(133,110,86),(119,21,119),(132,13,8),(120,73,52),(134,0,41),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(55,4,3),(106,0,2),(124,6,1),(61,6,7),(92,6,7),(80,0,1),(114,0,1),(30,0,1),(45,4,5),(58,42,32),(107,15,42),(85,120,125),(84,56,60),(81,13,1),(133,52,25),(119,23,32),(132,66,71),(120,47,8),(134,0,42),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(51,2,3),(104,0,3),(126,6,5),(59,1,4),(88,8,10),(79,0,1),(111,5,6),(15,4,5),(43,3,7),(58,43,45),(107,94,127),(85,35,53),(84,55,73),(81,49,50),(133,2,107),(119,25,44),(132,7,12),(120,12,63),(134,0,43),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(50,6,4),(105,9,6),(123,2,11),(62,9,4),(86,10,14),(75,3,7),(113,1,5),(13,6,4),(42,4,11),(58,47,57),(107,43,75),(85,77,103),(84,53,82),(81,28,36),(133,92,70),(119,28,62),(132,20,27),(120,65,33),(134,0,45),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [1778348, 1814573, 1909073, 1965773, 2031923, 2088623, 2126423, 2146898, 2156348] [
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(53,5,1),(98,3,2),(121,0,7),(68,0,9),(91,6,9),(71,2,3),(108,2,3),(27,0,1),(39,2,1),(58,48,7),(107,2,27),(85,115,27),(84,52,94),(81,59,21),(133,36,21),(119,30,81),(132,32,44),(120,34,1),(134,0,46),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(48,0,3),(97,5,4),(125,3,2),(67,2,1),(83,3,9),(78,0,3),(115,2,5),(14,0,4),(38,5,3),(57,0,59),(107,4,39),(85,104,60),(84,75,25),(82,34,27),(133,72,67),(119,34,22),(132,56,11),(120,55,25),(134,0,47),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(56,0,4),(100,4,5),(122,0,5),(65,1,5),(95,2,4),(76,4,1),(118,2,5),(29,3,1),(37,2,4),(57,12,42),(107,17,82),(85,0,71),(84,69,3),(82,25,48),(133,103,5),(119,39,71),(132,46,29),(120,71,56),(134,0,50),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(52,4,5),(102,0,5),(128,2,3),(66,0,1),(89,0,1),(77,4,3),(117,3,2),(22,5,6),(36,4,5),(57,20,46),(107,105,53),(85,117,119),(84,66,68),(82,52,22),(133,80,122),(119,46,48),(132,52,54),(120,59,43),(134,0,52),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(46,4,3),(103,6,9),(131,2,9),(63,6,3),(90,10,3),(72,5,2),(110,7,4),(28,0,2),(41,9,6),(57,30,1),(107,16,109),(85,21,102),(84,61,12),(82,0,35),(133,121,74),(119,53,43),(132,0,24),(120,5,72),(134,0,54),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(51,4,3),(104,4,2),(126,0,3),(59,2,5),(88,5,7),(79,8,5),(111,1,8),(19,0,1),(43,5,10),(57,39,4),(107,101,84),(85,9,32),(84,57,77),(82,37,63),(133,95,64),(119,61,27),(132,7,49),(120,66,63),(134,0,59),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(48,2,3),(97,3,7),(125,0,5),(67,4,8),(83,0,7),(78,0,7),(115,6,5),(14,0,3),(38,8,3),(57,44,47),(107,33,21),(85,51,109),(84,54,118),(82,54,60),(133,28,9),(119,64,95),(132,56,41),(120,27,25),(134,0,60),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(54,1,2),(101,4,5),(129,0,5),(69,0,1),(94,0,6),(70,0,5),(116,5,4),(18,0,1),(40,5,6),(58,34,1),(107,121,117),(85,55,8),(84,37,120),(81,56,24),(133,101,93),(119,66,7),(132,38,28),(120,70,68),(134,0,61),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(52,0,5),(102,8,3),(128,8,7),(66,5,7),(89,6,3),(77,0,6),(117,0,6),(17,0,1),(36,7,1),(58,35,13),(107,73,63),(85,96,65),(84,35,1),(81,34,4),(133,50,42),(119,68,24),(132,52,45),(120,46,43),(134,0,62),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [2175248] [
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(51,0,3),(104,1,7),(126,2,1),(59,10,7),(88,0,14),(79,0,9),(111,7,6),(15,0,3),(43,1,11),(58,39,29),(107,98,96),(85,50,39),(84,32,21),(81,45,37),(133,90,85),(119,72,55),(132,7,6),(120,64,63),(134,0,64),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (checkRows_sound orbitTable_ok rowChunk_7)))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 :=
  A249609OrbitProof.all_rows
