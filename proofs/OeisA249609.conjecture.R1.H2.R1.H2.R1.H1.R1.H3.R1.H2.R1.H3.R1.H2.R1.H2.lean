import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、57行の商のパリティを確かめる (134周期)。 -/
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
private def orb13 : Orbit := (4958150707125, 68715897647, [
  (7537235,3622234116346,0), (24377135,80697896971,1), (29990435,2205619628596,1), (39293100,68715897647,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (4958150707125, 218962888772, [
  (8727935,55501196596,0), (10599035,2416525342846,1), (13097700,3524396693522,0), (26195400,1871679791147,1), (27438935,3833139830596,1), (31181135,3597037415971,1),
  (34923335,3360935001346,1), (39293100,218962888772,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (4958150707125, 289078151297, [
  (7537235,3732415243171,0), (39293100,289078151297,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (4958150707125, 369209879897, [
  (11789735,1867797201346,1), (13660835,4228821347596,1), (26195400,2021926782272,0), (39293100,369209879897,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (4958150707125, 519456871022, [
  (3624935,1801539211471,1), (11109335,1329334382221,0), (12980435,3690358528471,0), (13097700,3824890675772,1), (26195400,2172173773397,1), (27949235,2745948869971,0),
  (39175835,2037641626096,0), (39293100,519456871022,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (4958150707125, 669703862147, [
  (1073435,411054635221,1), (4815635,174952220596,1), (13097700,3975137666897,0), (26195400,2322420764522,1), (31011035,3480386025346,1), (39293100,669703862147,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (4958150707125, 819950853272, [
  (11619635,4338007049221,1), (13097700,4125384658022,1), (13490735,1740880488346,1), (17232935,1504778073721,1), (30330635,3157494976096,0), (35943935,324266000596,1),
  (39293100,819950853272,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (4958150707125, 970197844397, [
  (1583735,401722523971,0), (3454835,2762746670221,0), (13097700,4275631649147,1), (26195400,2622914746772,1), (29650235,1110029767846,0), (33392435,873927353221,1),
  (39005735,2998849084846,0), (39293100,970197844397,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (4958150707125, 1040313106922, [
  (11619635,4448188176046,0), (39293100,1040313106922,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (4958150707125, 1120444835522, [
  (8387735,2193487883971,0), (13097700,4425878640272,1), (14001035,4318409615596,0), (17743235,4082307200971,0), (26195400,2773161737897,0), (30840935,776873396221,0),
  (32712035,3137897542471,0), (39293100,1120444835522,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (4958150707125, 1340807089172, [
  (13097700,4646240893922,0), (14001035,4428590742421,1), (15872135,1831464181546,0), (26195400,2993523991547,0), (28969835,3484181083921,0), (39293100,1340807089172,0)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (4958150707125, 1420938817772, [
  (10769135,1958318680471,0), (16382435,4083240412096,0), (18253535,1486113851221,0), (21995735,1250011436596,0), (26195400,3073655720147,1), (39293100,1420938817772,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (4958150707125, 1491054080297, [
  (13097700,4796487885047,1), (17062835,636020730421,1), (37644935,1816532803546,0), (39293100,1491054080297,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (4958150707125, 1641301071422, [
  (16382435,4193421538921,0), (18253535,1596294978046,0), (26195400,3294017973797,0), (39293100,1641301071422,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (4958150707125, 1791548062547, [
  (26928635,1653220856671,0), (39293100,1791548062547,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (4958150707125, 2092042044797, [
  (21825635,165682323421,0), (39293100,2092042044797,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (4958150707125, 2242289035922, [
  (8047535,561363840421,1), (23016335,4575104889046,0), (26195400,3895005938297,1), (39293100,2242289035922,0)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (4958150707125, 3223902711272, [
  (15702035,598630071346,1), (32541935,2015244559096,1), (39293100,3223902711272,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (4958150707125, 4195499920547, [
  (19784435,993440591296,0), (39293100,4195499920547,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (4958150707125, 4495993902797, [
  (14681435,3817337455546,1), (39293100,4495993902797,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (4958150707125, 4576125631397, [
  (3965135,525839603596,1), (20805035,1942454091346,0), (26418335,4067375822971,0), (39293100,4576125631397,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (14874452121375, 525644880637, [
  (1447655,965817904241,0), (26569620,10819710158287,0), (40740755,10882119318491,0), (49022820,13652939133787,0), (80033855,5923968611366,0), (88315920,3736637719537,1),
  (98370635,3610164948041,1), (117879300,525644880637,1)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (14874452121375, 755028175162, [
  (11619635,11332860291866,0), (29956415,9019056628541,0), (33679800,5004871638412,1), (50912735,6374709584741,0), (72972900,9963022345537,1), (89812800,12087944077162,0),
  (96922980,6043722262762,0), (106652700,14212865808787,1), (117879300,755028175162,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (14874452121375, 758014450762, [
  (9729720,8927157996787,0), (10633055,7276191531491,0), (28969835,4962387868166,0), (49926155,2318040824366,0), (68262935,4237161041,1), (71476020,1844085558037,1),
  (78586200,10674315865012,1), (82702620,3260700045787,1), (89219255,12234342238616,0), (93929220,4677314533537,1), (106652700,14215852084387,0), (107556035,9920538575291,1),
  (110769120,6802236265162,1), (117879300,758014450762,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (14874452121375, 853015343287, [
  (22453200,3686244318787,1), (25908035,11783601265241,0), (29563380,12516474625762,0), (61746300,8644395025912,0), (65201135,6825450558116,0), (83537915,4511646894791,0),
  (84199500,11477624001412,0), (89812800,12185931245287,1), (104494235,1867299850991,1), (117879300,853015343287,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (14874452121375, 931405077787, [
  (8523815,905719107791,1), (29480135,13135824185366,1), (33679800,5181248541037,0), (47816915,10822020522041,0), (68856480,2678562946012,1), (84199500,11556013735912,1),
  (89812800,12264320979787,0), (96922980,6220099165387,1), (108066335,3219522771116,0), (117879300,931405077787,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (14874452121375, 1144177214287, [
  (11226600,2560791702037,0), (16839900,3269098945912,0), (27949235,5473227637991,0), (67242335,515076930866,0), (67359600,9643864140787,1), (106535435,10431378345116,1),
  (106652700,14602014847912,1), (117879300,1144177214287,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (14874452121375, 1202969515162, [
  (16839900,3327891246787,1), (20805035,7726932504866,0), (33679800,5452812978412,0), (39141815,5413128841541,1), (40789980,14283043285387,0), (113762880,8616585334387,0),
  (117728015,10371279548666,1), (117879300,1202969515162,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (14874452121375, 1564122220537, [
  (869315,12174243442166,1), (16839900,3689043952162,0), (21825635,9529896398366,1), (61118735,4571745691241,0), (72972900,10772116390912,0), (78586200,11480423634787,1),
  (89812800,12897038122537,1), (96922980,6852816308137,0), (100411835,14488047105491,1), (117879300,1564122220537,0)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (14874452121375, 1681706822287, [
  (16839900,3806628553912,0), (46830335,9079155424991,1), (65167115,6765351761666,1), (96922980,6970400909887,1), (101039400,14431237212037,1), (117879300,1681706822287,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (14874452121375, 1975854968887, [
  (8591855,3670263744491,1), (15343020,10853305758787,0), (32182920,12978227490412,0), (66221735,11272761495416,0), (117879300,1975854968887,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (14874452121375, 4671901909012, [
  (4116420,12132738211162,1), (8047535,12624984415541,0), (11226600,6088516396762,0), (29003855,9980637371741,1), (86633735,2708683001291,0), (93929220,8591201991787,1),
  (107590055,64335957491,0), (117879300,4671901909012,0)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (24350029028325, 931035059107, [
  (585815,18503097241751,0), (748440,4409610634582,1), (1247400,14845337361007,1), (1496880,7888186210057,0), (1746360,931035059107,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (24350029028325, 1096026786007, [
  (249480,18488904663382,0), (498960,11531753512432,0), (748440,4574602361482,0), (971375,23411601117026,1), (1746360,1096026786007,0)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (24350029028325, 1302266444632, [
  (748440,4780842020107,1), (1016735,17636890675526,1), (1247400,15216568746532,0), (1496880,8259417595582,1), (1746360,1302266444632,0)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (24350029028325, 1494756792682, [
  (1175495,19658039330051,1), (1247400,15409059094582,1), (1496880,8451907943632,0), (1746360,1494756792682,0)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (24350029028325, 2333464737757, [
  (249480,19726342615132,0), (1243535,22641639724826,1), (1247400,16247767039657,1), (1496880,9290615888707,0), (1746360,2333464737757,1)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (24350029028325, 3474657515482, [
  (249480,20867535392857,1), (563135,17155664805401,0), (997920,24346110968332,0), (1247400,17388959817382,0), (1746360,3474657515482,0)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (24350029028325, 5949533418982, [
  (249480,23342411296357,0), (1107455,2911379049701,0), (1247400,19863835720882,1), (1746360,5949533418982,0)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (24350029028325, 6059527903582, [
  (200255,10418502623651,0), (498960,16495254630007,0), (1496880,13016679054532,1), (1746360,6059527903582,0)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (24350029028325, 7379461718782, [
  (498960,17815188445207,1), (748440,10858037294257,0), (1247400,21293764020682,1), (1538375,9456050883401,1), (1746360,7379461718782,0)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (24350029028325, 7668197240857, [
  (498960,18103923967282,1), (748440,11146772816332,1), (903335,9841031579501,0), (1247400,21582499542757,1), (1496880,14625348391807,1), (1746360,7668197240857,0)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (24350029028325, 12782940774757, [
  (498960,23218667501182,1), (631175,23315355943001,0), (748440,16261516350232,0), (1496880,19740091925707,1), (1746360,12782940774757,0)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (24790753535625, 95487990901, [
  (5103000,22198593486526,1), (6804000,5853400632151,0), (11907000,19333635332776,1), (12757500,6310674083401,1), (15309000,12511862009026,1), (17403035,21550970880818,0),
  (17860500,1467308344651,1), (22963500,18181119593401,0), (27609035,11220323727068,0), (33562535,6451614878318,1), (36114035,22731482953943,0), (37815035,6278970820193,0),
  (38665535,9909162096443,1), (40366535,13935968100818,1), (40824000,9852210302776,1), (45076500,1863923072776,1), (45469535,10926362222693,0), (47170535,19264603624568,0),
  (49722035,2130847369568,1), (51880500,3310400316526,1), (53581500,11755960997776,1), (53974535,5191779859568,0), (56983500,24335646962776,0), (57834000,7001250315901,0),
  (63330035,18177412663943,1), (65881535,20445115697693,0), (67582535,14771192057693,1), (69283535,8019409568318,1), (71442000,19594934447776,0), (71835035,8131394903318,1),
  (79489535,16012362853943,0), (84199500,10720096649026,1), (86751000,3986978382151,0), (87144035,4491871515818,1), (88845035,4207242122693,0), (89302500,8032448609026,0),
  (89695535,9993151097693,1), (104611500,12903810681526,0), (105004535,17132216203943,1), (105462000,6348002528401,0), (107163000,4014974715901,0), (110107535,8733316078943,1),
  (110565000,10127507584651,0), (111415500,13272429075901,1), (112266000,14261632868401,1), (118612535,23478051853943,0), (119920500,11308019657776,1), (121164035,17122884092693,1),
  (123322500,15264834827776,1), (124566035,6852895662068,0), (125023500,20476818960901,0), (125416535,11560945787693,1), (127968035,11672931122693,1), (129276000,12488531730901,1),
  (129669035,3843289783943,0), (131827500,8988990012151,0), (133071035,6507607545818,0), (133528500,9889538747776,0), (137323535,24658563927068,1), (137781000,22380569655901,0),
  (139482000,16813965295276,0), (142426535,19493240350193,0), (145828535,13534687317068,0), (146286000,4248277497151,1), (147529535,11094340225193,1), (152239500,12250562894026,1),
  (154333535,20734411146443,1), (154791000,16296033120901,0), (155641500,5428789570276,1), (157342500,16030067950276,1), (159436535,1556922527693,1), (161137535,20673752423318,1),
  (164146500,17476545194026,1), (164997000,6609301643401,0), (165847500,1131352339651,0), (167548500,20355501514651,0), (168792035,14542555332068,0), (174745535,2228834537693,0),
  (175203000,2311864412776,0), (178998035,6367625877068,1), (180699035,10394431881443,1), (181549535,15102482007068,0), (194307035,1650243640193,1), (196465500,95487990901,0)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (24790753535625, 132505365526, [
  (2551500,21423717182401,0), (8505000,10024543290526,1), (8727935,16965482482943,1), (11907000,22604229255526,0), (26588435,16671520978568,0), (29767500,7808166868651,1),
  (30840935,7876006125443,0), (31468500,7630856754901,1), (33392435,13377285707318,1), (43375500,24713286398026,1), (47628000,9179987222401,0), (51252935,8771888805443,1),
  (62309435,2071432927943,0), (65488500,8396089877401,0), (68262935,10237030271693,0), (80169935,3933189122318,0), (107163000,10519145186776,1), (115890935,5500983812318,0),
  (119070000,15745127486776,1), (120143435,22574081344193,1), (121844435,6121569210443,1), (133751435,1973445759818,0), (138003935,5034378249818,1), (154791000,3398744303026,0),
  (167771435,14604458336693,1), (169249500,24526644173026,1), (187110000,23742746828026,1), (188183435,1488175974818,0), (192213000,8120792595526,0), (196465500,132505365526,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (193367877577875, 292679944244, [
  (7026935,31280976572917,1), (23866835,114152924106292,0), (40706735,3656994061792,1), (50519700,110788609988744,1), (54178655,108628127604067,1), (57546635,86528941595167,1),
  (58378320,136570993665794,0), (67359600,83164627477619,1), (75218220,108947011154669,0), (87858455,81004145092942,1), (101039400,27916662455369,1), (117879300,292679944244,0)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (193367877577875, 2585579678369, [
  (16212335,35211661831417,0), (33679800,140705492233994,1), (49892135,7587679320292,0), (66732035,90459626853667,0), (67359600,85457527211744,1), (75218220,111239910888794,0),
  (84199500,57833544700619,1), (97043855,84934830351442,1), (117251735,145707591875917,0), (117879300,2585579678369,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (193367877577875, 5751965025494, [
  (49585955,40605435491692,1), (52953935,18506249482792,1), (75218220,114406296235919,1), (83265755,12981452980567,0), (86633735,184250144549542,1), (92058120,86782313724794,0),
  (101039400,33375947536619,0), (117879300,5751965025494,0)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (193367877577875, 15578678171744, [
  (34583135,9443836247917,0), (50519700,126074608216244,0), (51423035,92315783781292,1), (58378320,151856991893294,0), (64894955,3919039745692,1), (68262935,175187731314667,0),
  (75218220,124233009382169,1), (84199500,70826643193994,0), (98574755,169662934812442,0), (101039400,43202660682869,0), (101942735,147563748803542,1), (117879300,15578678171744,1)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (193367877577875, 19727734833494, [
  (16839900,185471629900244,0), (22335935,33027947798917,0), (33679800,157847647389119,1), (50519700,130223664877994,1), (56015735,5403965287792,0), (89695535,171147860354542,0),
  (106535435,60651930310042,1), (117879300,19727734833494,0)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (193367877577875, 24109720992044, [
  (25821180,136447249870619,0), (26418335,170973163231942,1), (43258235,60477233187442,1), (46626215,38378047178542,1), (63466115,121249994711917,1), (67359600,106981668525419,0),
  (76340880,53575302337244,0), (110020680,191695214892869,0), (113985815,176497959734167,0), (117879300,24109720992044,0)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (193367877577875, 32844577122044, [
  (8981280,172806088511744,1), (35909915,12173478788542,0), (42661080,117558123489494,1), (66221735,6648682286317,1), (103269515,150293391344167,1), (117879300,32844577122044,0)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (193367877577875, 41674060860119, [
  (8251655,123804940129942,0), (45299435,74081771609917,0), (50519700,152169990904619,0), (67359600,124546008393494,1), (75218220,150328392070544,1), (78979235,46457789098792,1),
  (84199500,96922025882369,0), (95819135,129329736632167,1), (112659035,18833806587667,0), (117879300,41674060860119,1)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (193367877577875, 42656732174744, [
  (7858620,68439115851794,0), (33679800,180776644730369,0), (46830335,35102476129792,0), (84199500,97904697196994,1), (93982055,112449627160942,0), (97350035,90350441152042,0),
  (114189935,173222388685417,0), (117879300,42656732174744,0)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (193367877577875, 43311846384494, [
  (25397735,159246618877417,0), (33679800,181431758940119,1), (38869655,70849874841817,1), (58378320,179590160106044,1), (92757335,103998653855167,1), (117879300,43311846384494,0)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (193367877577875, 82072770461369, [
  (11313455,115506826806442,0), (48361235,65783658286417,1), (50519700,192568700505869,1), (67359600,164944717994744,0), (75218220,190727101671794,1), (82041035,38159675775292,0),
  (84199500,137320735483619,0), (98880935,121031623308667,1), (115720835,10535693264167,1), (117879300,82072770461369,0)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (223116781820625, 454461256514, [
  (319330535,203300098999777,1), (403530035,182050881683527,0), (571929035,139552447051027,1), (589396500,149198982470264,1), (656128535,118303229734777,0), (729101435,174259502000902,0),
  (1750722035,65180186444152,1), (1768189500,454461256514,1)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (223116781820625, 17210267005889, [
  (589396500,165954788219639,0), (878109035,99321715452277,0), (951081935,155277987718402,0), (1046508035,56823280819777,0), (1372079435,49031901137152,1), (1768189500,17210267005889,1)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (223116781820625, 28380804172139, [
  (212167535,94828303885402,1), (464766035,31080651936652,0), (1178793000,102753064779014,1), (1716531935,12664663595902,0), (1768189500,28380804172139,1)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (223116781820625, 51309801513389, [
  (449457035,4960072547902,0), (533656535,206827637052277,0), (786255035,143079985103527,1), (954654035,100581550471027,1), (1038853535,79332333154777,1), (1111826435,135288605420902,0),
  (1178793000,125682062120264,0), (1768189500,51309801513389,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (223116781820625, 54837339565889, [
  (855145535,66607999465402,1), (1107744035,2860347516652,0), (1178793000,129209600172764,1), (1264916435,37567402466527,0), (1360342535,162229477388527,1), (1768189500,54837339565889,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (223116781820625, 72475029828389, [
  (694401035,180371101658527,0), (946999535,116623449709777,1), (1019972435,172579721975902,1), (1104171935,151330504659652,0), (1178793000,146847290435264,1), (1199598035,52875797761027,1),
  (1768189500,72475029828389,0)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (223116781820625, 102459103274639, [
  (216249935,23541239257777,1), (227476535,169452531496027,1), (816873035,20708010282277,1), (1153671035,158827922837902,0), (1178793000,176831363881514,1), (1768189500,102459103274639,1)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (223116781820625, 104222872300889, [
  (135622535,51531973741027,0), (461193935,43740594058402,0), (472420535,189651886296652,0), (556620035,168402668980402,0), (629592935,1242159425902,0), (725019035,125904234347902,1),
  (977617535,62156582399152,0), (1050590435,118112854665277,0), (1178793000,178595132907764,1), (1768189500,104222872300889,0)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (223116781820625, 106868525840264, [
  (82041035,86219431257277,0), (407612435,78428051574652,0), (671437535,160591691864152,0), (839836535,118093257231652,1), (1008235535,75594822599152,0), (1178793000,181240786447139,0),
  (1513432535,171216300522277,0), (1768189500,106868525840264,1)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (223116781820625, 137734483799639, [
  (147359435,187319791695277,1), (495384035,25117432847902,0), (1178793000,212106744406514,0), (1253179535,56991258822277,1), (1589977535,195111171377902,1), (1747149935,6701444507152,0),
  (1758376535,152612736745402,0), (1768189500,137734483799639,1)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (223116781820625, 143907675391514, [
  (173895035,213840718656652,0), (510693035,128843849391652,0), (1100089535,203216109998527,1), (1268488535,160717675366027,1), (1521087035,96970023417277,0), (1768189500,143907675391514,0)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (322279795963125, 6389410705393, [
  (850500,191398516236643,0), (4252500,132741530974768,1), (6804000,225367401186643,1), (7654500,46060215629143,1), (13150535,280476621987374,0), (14001035,63439710646124,1),
  (14458500,96892225607893,0), (15702035,217876819722374,1), (17860500,206381220848518,0), (24207035,205381122758624,0), (25057535,156490191919874,0), (26758535,128769155451749,1),
  (32712035,262946251004249,1), (34020000,232525130515393,0), (35263535,4176138152999,0), (36114035,67382527649249,1), (39123000,151545735143518,0), (43375500,109751874910393,0),
  (43768535,33716936314874,0), (44226000,56554174729768,1), (50179500,230644710098518,0), (53124035,294610104475499,0), (54825035,266889068007374,1), (56983500,99318574532893,0),
  (61236000,127585539509143,1), (61629035,282114407511749,1), (68890500,307377994851643,1), (69741000,240168129629143,0), (78639035,173050023332999,1), (80340035,159341151906749,1),
  (82891535,82729184599874,1), (85900500,182239049044768,1), (87144035,272651646704249,1), (87601500,61831483641643,0), (88845035,216906280152374,0), (89302500,81545568657268,1),
  (90153000,140445188811643,1), (91854000,230220099036643,0), (97350035,50276767727999,1), (100752035,219029335461749,1), (105004535,296854477231124,1), (109714500,163980773384143,1),
  (113509535,298370945309249,1), (114817500,40964882886643,1), (115210535,88491763296749,1), (115668000,15791512789768,0), (122472000,206745173187268,1), (122865035,236984317506749,0),
  (125416535,188396680283624,0), (126267035,293639564905499,0), (131370035,56342640040499,1), (133071035,112694593823624,0), (136473035,113301181054874,0), (138174035,295762620214874,0),
  (140332500,98469352409143,1), (142884000,317204707997893,1), (143277035,226611675852374,1), (143734500,292031337901018,0), (146286000,48365247107893,1), (147136500,317447342890393,0),
  (150081035,255849180398624,0), (150538500,160705202335393,1), (150931535,52824434099249,0), (156492000,194674087285393,0), (157342500,15366901727893,1), (158193000,298461162552268,1),
  (158586035,271377813518624,0), (161137535,250814506379249,0), (163296000,301554757431643,1), (168399000,52429381557268,1), (169642535,252330974457374,1), (172194035,203743337234249,1),
  (174745535,141143534969249,0), (176053500,92100186481018,0), (178605000,114665231483518,0), (178998035,190944346654874,1), (182857500,142932196459768,0), (185802035,52035870698624,1),
  (186259500,252421191700393,0), (186652535,87217930111124,1), (191755535,186212966251124,1), (192213000,20158940854768,0), (194764500,168833471234143,0), (196465500,6389410705393,0)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (322279795963125, 22759178119393, [
  (14458500,113261993021893,1), (25737935,119957464939124,1), (29139935,274697867630999,0), (35943935,303935372177249,0), (37644935,38007529997249,0), (43375500,126121642324393,0),
  (44226000,72923942143768,1), (47000435,298900698157874,0), (50179500,247014477512518,1), (58907435,34792617671624,1), (67189500,121875531705643,1), (77395500,226147876757518,0),
  (82721435,319282029127874,0), (83571935,116257282828499,1), (85900500,198608816458768,1), (96957000,277707791413768,0), (107163000,87724670586268,1), (115668000,32161280203768,1),
  (118442435,115468719427874,0), (121621500,38105835070018,1), (126947435,313155498092249,0), (137153435,314975259785999,1), (139482000,238097645213143,1), (150538500,177074969749393,1),
  (154163435,219923040649124,1), (172023935,146040715882874,1), (183930935,8042120773499,0), (190734935,23267460277874,1), (193063500,95428328423143,1), (196465500,22759178119393,0)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (580103632733625, 3786223370002, [
  (3061800,565655843932252,0), (3250715,285565592254661,1), (4592700,291708918555127,0), (5496035,315031173599861,0), (13573980,527433569316727,0), (13778100,136119293739502,0),
  (16839900,445769943548002,1), (18559715,344307499728911,0), (20805035,373773081074111,0), (29276015,345071799640286,1), (29990435,136621737144611,1), (30618000,578103013917502,0),
  (31521335,374537380985486,1), (35210700,336365870519752,0), (35399615,565299359817911,1), (37644935,14661308429486,1), (39803400,220738212498877,0), (45722880,525140669582602,0),
  (46830335,357613597233611,0), (48361235,15425608340861,1), (52050600,198245957964127,1), (56015735,397903121133236,0), (57970080,351317032595602,1), (59705100,140049978998002,0),
  (62139335,239802225180236,0), (64297800,301863188806252,0), (69793835,143063693540486,0), (74386535,327150786480236,0), (78979235,460794085269236,0), (80510135,219493684677986,0),
  (85730400,502109765586502,0), (101039400,335274013503502,0), (104101200,317040001332127,0), (108066335,189030873924611,1), (111128135,336977499626486,0), (112659035,322674172713611,1),
  (113286600,338003656044127,0), (116348400,143216364345127,0), (117251735,254542294899611,1), (120941100,178920088776502,0), (124191815,467141414057036,1), (127968035,557969359715486,0),
  (128595600,499052565941002,1), (139107780,435608394250102,1), (143277035,137495222757611,0), (149824080,207847020660352,1), (150931535,116422382343986,0), (152462435,303894232034111,0),
  (153278915,371931482240036,1), (156151800,208836971021752,1), (156340715,242437240112786,0), (160744500,471537769131502,0), (163995215,372695782151411,0), (167057015,495420510777911,1),
  (168399000,362897996014627,0), (170833235,308807588607236,1), (172364135,42285290940611,1), (179304215,355771998399536,0), (188300700,206544071287627,0), (191362500,137866264965502,1),
  (192893400,40472619116002,1), (196144115,576763858488536,1), (201451235,199294329877361,0), (204513035,170687676051611,0), (206467380,463232376761227,1), (207574835,66415330999736,0),
  (211453115,458952486435161,1), (212795100,388556635896502,1), (214121880,304148809493602,1), (218291135,420286189966361,0), (222883835,125157238473986,0), (225042300,441730072587877,0),
  (229635000,250436723340877,1), (230538335,129306295135736,1), (235131035,61174417321736,0), (238616280,486161374102477,0), (241882200,303610160032252,1), (246474900,112316810785252,0),
  (249536700,522855048895252,1), (249725615,252700696065536,1), (252598500,252402065970127,1), (254129400,281117905497502,1), (255660300,234168053798752,1), (256563635,567140958651986,1),
  (257191200,540324761155252,1), (260441915,556127760881411,0), (261783900,222921926531377,1), (270765180,458646577292977,0), (270969300,142997992941877,0), (271872635,474551483673986,1),
  (278419680,350006804176102,0), (279527135,226481569581986,0), (281058035,212178242669111,1), (281481480,331772792004727,0), (281685600,117011795955127,0), (283012380,57825866627602,1),
  (288712535,115439711029361,1), (292590815,356645484012536,1), (293932800,371960409249502,0), (294836135,386111065357736,1), (304021535,552510074634236,1), (313206935,88361657026361,1),
  (313630380,102482818592227,0), (313834500,139940793296377,1), (316896300,550479031406377,1), (333108635,53749789611236,0), (335062980,428838880749352,1), (335267100,87968399322877,0),
  (336593880,331445234899852,1), (343824935,382398751502486,1), (345355835,468983012891111,1), (346886735,530345377204361,0), (352107000,529952119500877,0), (353637900,3786223370002,1)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (580103632733625, 5288725609039, [
  (68262935,288347571484727,0), (71630915,349120333009202,1), (98794080,283370149554364,1), (118782635,39731728884602,0), (134719200,226280585698039,1), (151559100,253904568209164,0),
  (169302335,371219519018102,1), (252598500,419648463275914,0), (267193080,559609974665614,0), (270341735,454091466551477,0), (319958100,530144393320414,0), (324229415,266248385475827,0),
  (334552680,90002271976489,1), (353637900,5288725609039,0)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (580103632733625, 5486443006906, [
  (1530900,480007502269156,1), (2347380,327853587531331,0), (3250715,446910536381558,0), (5409180,343685514266956,1), (6940080,515543808624706,0), (20718180,422845147945081,0),
  (21825635,382811250480908,0), (23152415,7110530236058,1), (26214215,564175979926808,0), (37558080,118981340322706,1), (39088980,316061531755831,1), (50708615,405092412659183,0),
  (51336180,303723547472206,0), (52867080,576469430131456,1), (53770415,281166641314808,0), (55301315,156149012954183,1), (58990680,280248621622831,1), (61424915,362291617622183,0),
  (64297800,186625522002781,1), (65114280,261468680943331,1), (66017615,37682526691058,1), (70814435,190753601322533,0), (71237880,91357357811581,1), (72768780,288437549244706,1),
  (75014100,557310979019656,0), (78264815,500411530177808,0), (81326615,174710582230433,0), (86123435,100784583183533,1), (92042915,283241169645683,0), (92247035,281705290776158,1),
  (96446700,390693598339906,0), (97263180,515980551431206,0), (104917680,63733375300456,0), (107556035,494399037541658,0), (108693900,529686996508531,1), (111944615,196547722555433,0),
  (118695780,248475582449956,0), (126350280,225000656600581,1), (130942980,488356568920081,1), (131846315,8966687163683,0), (133377215,10058544179933,0), (144093515,370808102348933,0),
  (149313780,482460541032331,1), (156340715,404764855554308,1), (156544835,327563285458658,1), (160744500,370057500732781,0), (163091880,414983777428081,1), (163995215,258892758183308,1),
  (166153680,178596733409956,1), (171460800,185861222091406,1), (177773315,66944294726558,0), (181462680,156868778786581,0), (182366015,423326424830558,1), (182570135,270459163508783,0),
  (192893400,170575223863906,1), (195240780,38948221031581,1), (196144115,307043652599933,0), (201364380,45390177427456,1), (202895280,469467442538956,1), (208391315,366222302880683,1),
  (209922215,89873292067808,0), (211453115,343184119837808,0), (213611580,83495987294581,1), (214514915,93148863116558,0), (214719035,419497646226908,0), (219107615,45980640014558,0),
  (219735180,165603634916581,0), (220638515,324513364859933,0), (222796980,257101252878331,1), (228293015,481304032393433,1), (231982380,405484621386706,1), (234620735,408469890362783,1),
  (240351300,403359139728406,0), (242071115,62358495258308,0), (245337035,63006330421283,1), (245760480,287564063631706,1), (246663815,141299757533183,0), (246867935,240651466965158,0),
  (251256515,396794299335683,1), (258007680,426557461800331,1), (259538580,18312123424456,1), (260441915,504233029734683,1), (266769635,380955093553283,0), (269438400,364598215651531,1),
  (275750915,338598320369558,0), (279016835,339246155532533,0), (285563880,266382037516456,0), (286467215,18356657503433,0), (287094780,110355669894331,1), (294749280,86880744044956,0),
  (296280180,536179906231831,1), (297811080,304487847383581,0), (298918535,529993576271408,1), (300449435,77091285930908,1), (301587300,39006453405781,0), (304838015,435009294904433,1),
  (306368915,32550798714683,1), (307899815,487636803087683,0), (308527380,95069671666831,1), (310058280,266927966024581,1), (310961615,338489134667933,0), (315365400,501189528384406,0),
  (317712780,344340628476706,0), (318616115,369170316824558,1), (321489000,507631484780281,0), (324739715,45653082909683,1), (326270615,172854425302808,1), (331490880,276863864872456,0),
  (335456015,507290229380183,0), (344641415,34625327045558,0), (347514300,24266383686406,1), (348330780,553103689983706,0), (349861680,18748866230956,0), (353637900,5486443006906,1)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (580103632733625, 5725468415539, [
  (5496035,8941361026352,0), (67359600,116221398460039,1), (84199500,143845380971164,1), (106535435,91813308559727,0), (207574835,174685256093102,1), (252598500,420085206082414,0),
  (258094535,506173046226602,0), (303118200,502957153615789,0), (353637900,5725468415539,0)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (580103632733625, 22649252167414, [
  (36114035,518292659106977,0), (90001715,330449578031327,1), (132473880,355978641134989,1), (191041115,413321525564702,0), (286278300,492256954856539,1), (288712535,435420711573602,0),
  (300872880,52114833512614,1), (353637900,22649252167414,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (580103632733625, 28858279066489, [
  (33766655,8613803921477,1), (84286355,340101594054977,0), (136964520,137512610276914,1), (153804420,165136592788039,0), (204324120,248008540321414,0), (235845455,174357698988227,1),
  (271683720,358504470365914,0), (288523620,386128452877039,1), (289733135,566618250646202,0), (336884855,257229646521602,1), (353637900,28858279066489,1)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (580103632733625, 36188279168914, [
  (10088735,89847965930477,0), (81954180,286645720603114,1), (212167535,255591860997227,1), (252598500,450548016835789,0), (266055215,67748779921577,0), (353637900,36188279168914,1)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (580103632733625, 46779292226539, [
  (16212335,144877559549477,1), (33679800,102027257248789,1), (66732035,476365349682977,1), (101039400,212523187293289,1), (134719200,267771152315539,1), (218291135,310621454616227,1),
  (268810835,62005612016102,0), (269438400,488763012404539,1), (300872880,76244873571739,0), (322698515,454266163674077,0), (353637900,46779292226539,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (580103632733625, 76477803068539, [
  (16839900,104101785579664,1), (92757335,169771899519977,1), (96125315,230544661044452,1), (134719200,297469663157539,1), (244316435,4028004453227,1), (351392580,188815331947114,1),
  (353637900,76477803068539,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (580103632733625, 82046273851414, [
  (41012915,189272465830202,0), (91532615,520760255963702,1), (138684335,211371651839102,1), (151559100,330662116451539,1), (166153680,470623627841239,0), (199833480,525871592863489,1),
  (252598500,496406011518289,1), (290243435,45627756772352,1), (340763135,377115546905852,0), (353637900,82046273851414,1)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (580103632733625, 85976959109914, [
  (78979235,456711923390477,1), (101039400,251720854176664,1), (132866915,268868842314827,1), (134719200,306968819198914,0), (180018635,539583870923852,1), (199833480,529802278121989,1),
  (230538335,290968028323727,0), (252598500,500336696776789,0), (281058035,42352185723602,0), (286278300,555584661799039,1), (353637900,85976959109914,1)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (580103632733625, 132380882300539, [
  (44074715,43837111265702,0), (50519700,215252829833914,1), (91226435,314552139874727,0), (115633980,438086288756989,0), (141746135,65936297274602,0), (145114115,126709058799077,1),
  (182993580,548582218801489,0), (192265835,397424087408102,0), (202078800,463868672434039,0), (242785535,148808244807977,0), (269438400,574364602478539,1), (353637900,132380882300539,1)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (580103632733625, 164590664279914, [
  (97350035,52506455974727,0), (147869735,383994246108227,1), (151559100,413206506880039,0), (166153680,553168018269739,0), (252277115,527638955166077,1), (252598500,578950401946789,0),
  (299428835,218250351041477,0), (353637900,164590664279914,1)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (1826252177124375, 6031785831542, [
  (7484400,1153961725738292,1), (8727935,344233136251831,0), (26195400,371282221256417,1), (63617400,632175389417042,1), (83571935,605126304412456,1), (101039400,893068557577667,1),
  (102282935,1126912640733706,1), (120993935,1648698977054956,0), (130977000,6031785831542,0)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (1826252177124375, 24799594766417, [
  (18253535,575221553911831,0), (18711000,1068372267408917,0), (36964535,1097007890233081,1), (74386535,314328385751206,0), (74844000,546585931087667,0), (93555000,1590158603730167,0),
  (104781600,1485801336465917,0), (111808535,1357901058393706,1), (123492600,703121831984042,0), (130977000,24799594766417,0)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (1826252177124375, 35111577697667, [
  (18711000,1078684250340167,0), (52273535,1536298363104331,1), (70984535,231832522301206,1), (93555000,1600470586661417,0), (108406535,1275405194943706,0), (112266000,817791082179542,1),
  (127117535,1797191531264956,0), (130977000,35111577697667,1)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (1826252177124375, 43361164042667, [
  (23356535,41060838073081,0), (42067535,562847174394331,1), (56133000,1347827004845792,1), (74844000,565147500363917,1), (79489535,1606419847036831,1), (86070600,460790233099667,1),
  (93555000,1608720173006417,0), (98200535,301954006233706,1), (104781600,1504362905742167,0), (116911535,823740342554956,1), (130977000,43361164042667,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (1826252177124375, 222789667046417, [
  (16552535,590689528308706,0), (18711000,1266362339688917,0), (35263535,1112475864629956,1), (37422000,483682835207042,1), (72685535,329796360148081,0), (93555000,1788148676010167,1),
  (123492600,901111904264042,0), (128818535,68903191987456,0), (130977000,222789667046417,0)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (1826252177124375, 286723961220167, [
  (37422000,547617129380792,1), (40366535,1712633271228706,0), (77788535,929953766746831,0), (86070600,704153030277167,1), (96499535,1451740103068081,1), (130977000,286723961220167,1)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (1826252177124375, 320547265234667, [
  (7484400,1468477205141417,1), (26195400,685797700659542,0), (44906400,1729370373302042,0), (54654935,1208377305890581,0), (73365935,1730163642211831,1), (92076935,425697801408706,0),
  (101039400,1207584036980792,0), (129498935,1469270474051206,0), (130977000,320547265234667,1)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (1826252177124375, 364888791839042, [
  (7484400,1512818731745792,1), (13830935,1568265510191206,0), (88674935,2906501227456,0), (101039400,1251925563585167,1), (107385935,524692837548706,1), (130977000,364888791839042,0)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (1826252177124375, 597939606085292, [
  (7484400,1745869545992042,1), (15531935,1450708904774956,1), (18711000,1641512278727792,1), (52953935,668029400293081,0), (71664935,1189815736614331,1), (119750400,702296873349542,1),
  (127797935,928922568453706,0), (130977000,597939606085292,0)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (1826252177124375, 610313985602792, [
  (222935,546348001704331,0), (7484400,1758243925509542,0), (18933935,1068134338025581,0), (37644935,1589920674346831,1), (63617400,1236457589188292,1), (74844000,1132100321924042,0),
  (101039400,1497350757348917,1), (112488935,24561665383081,1), (130977000,610313985602792,0)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (1826252177124375, 1081571605560917, [
  (1923935,1461020887706206,0), (20634935,156555046903081,1), (26195400,1446822040985792,0), (39345935,678341383224331,1), (63617400,1707715209146417,1), (119750400,1185928872825167,0),
  (130977000,1081571605560917,1)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (2900518163668125, 7656601201148, [
  (84199500,698256163979273,0), (252598500,2079455289535523,0), (505197000,1250735814201773,1), (589396500,1941335376979898,0), (1038853535,1128056265384589,1), (1628250035,2094895653273964,1),
  (1695216600,1922919388639148,1), (1768189500,7656601201148,1)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (2900518163668125, 8348110644773, [
  (147359435,486044339829589,0), (157172400,1684203049653023,1), (168399000,1389547236201023,0), (325571400,164884011541148,0), (662369400,26764098985523,1), (736755935,1452883727718964,0),
  (1420164900,441123836652398,0), (1768189500,8348110644773,0)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (2900518163668125, 22134824784008, [
  (6006335,416718127142194,1), (19391400,1164617611354133,0), (68890500,1024459565701508,1), (105514835,1641235770866569,0), (112659035,122062313690194,0), (145435500,1339460314889633,0),
  (164826900,1094738762314133,0), (176053500,1490682511640258,1), (252598500,1679573775451508,0), (273403535,2197136573073319,1), (290871000,2404566834241508,0), (296367035,655980394636444,1),
  (313834500,1477580227445258,1), (321489000,2681898516369008,1), (336798000,298374649895258,0), (340880400,1049972624647883,1), (372912035,16698111622069,1), (395875535,871622155345819,1),
  (405688500,1300699390812758,1), (420997500,1817693688007133,1), (426493535,288024580160194,1), (427003835,2764756640587819,0), (434148035,1119473698034569,1), (451615500,455602060235258,0),
  (472420535,1997872667607694,1), (474579000,1294148248715258,0), (501624900,1370978587425383,0), (518347535,428874135256444,1), (551124000,2113586939410883,1), (556620035,1307273104829569,1),
  (579583535,1027211780161444,0), (587748335,1939312736302819,0), (594892535,1807343618272069,1), (612360000,650498537635883,1), (617856035,1779501264357694,0), (627669000,2680806659352758,0),
  (641329835,2841186631725319,1), (658287000,57620177812133,1), (662369400,178670725680383,0), (663783035,336612217383319,1), (665941500,1135828981359008,1), (679092035,1116744055493944,0),
  (694401035,1644656922850819,1), (732673535,1009742067901444,1), (733183835,1342612876922194,0), (734832000,372620927000258,0), (773104500,340957073529008,1), (778600535,954057360072694,1),
  (786765335,1740048830837194,1), (807804900,1495996215786008,1), (839836535,1047957063470194,0), (862800035,263457797294569,1), (893418035,1445393017385194,1), (895576500,189188948270258,1),
  (909237335,1549519781501569,1), (933849000,661963036306508,1), (939345035,2776912648702069,1), (979776000,1708507986382133,1), (985272035,1838461543235194,1), (1010394000,850854300117758,1),
  (1014476400,1602452274870383,1), (1022130900,2050113651532883,0), (1048666500,1575847358907758,0), (1054162535,241620656969569,1), (1063975500,327308860825883,0), (1069471535,1147861980457069,1),
  (1069981835,1480732789477819,1), (1077126035,1222654186070194,1), (1123563335,1878168743392819,0), (1171138500,1550188719025883,0), (1194102000,2136515936752133,1), (1199598035,401577709850194,1),
  (1209411000,2527400748569633,0), (1224720000,2666066589633383,0), (1230216035,1583512929940819,0), (1237870535,2667181018568944,1), (1251765900,2112349501459133,0), (1253179535,1303451605272694,1),
  (1276143035,14514397589569,0), (1335965400,731150375902883,0), (1337379035,612852042494569,0), (1339537500,1688308631581508,0), (1370155500,2722297225970258,1), (1375651535,1365141526690819,0),
  (1385464500,1852087184019008,0), (1412510400,2811683920367258,1), (1416082500,2129418866146508,1), (1436887535,702384317827069,0), (1446700500,893436723751508,1), (1462009500,1284321535569008,0),
  (1466091900,1027043627306633,0), (1467505535,2640976450178944,0), (1469664000,470888058462758,0), (1505778035,2132171080606444,1), (1550291400,2546362665418508,0), (1551705035,1950376887400819,1),
  (1559359535,1899059607637069,1), (1559869835,2484149387411569,1), (1582323035,2880093136737694,0), (1590487835,2657208724487194,1), (1592136000,445229418580883,0), (1613451335,863833575296569,0),
  (1626836400,213064221692258,1), (1657454400,490395903819758,1), (1681831535,2843515926693319,1), (1691644500,2733761724640883,0), (1697140535,2362552911035194,1), (1699299000,2550875674419008,0),
  (1712959835,2845008131282194,1), (1735413035,340433716940194,1), (1737571500,879788511048383,0), (1751232335,444560481056569,1), (1760535000,583349331136508,1), (1768189500,22134824784008,0)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (2900518163668125, 153419512870523, [
  (252598500,2225218201204898,0), (1107744035,1930571172328339,0), (1515591000,982138988204273,1), (1611017100,1378082737530398,0), (1697140535,2897410560217714,0), (1768189500,153419512870523,0)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (2900518163668125, 197239374456023, [
  (84199500,887838937234148,1), (157172400,1873094313464273,0), (409770900,1044374838130523,1), (1104171935,142109379710839,0), (1672763400,2701813788798023,0), (1693568435,1108948767600214,0),
  (1768189500,197239374456023,1)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (2900518163668125, 200369364569273, [
  (252598500,2272168052903648,0), (348024600,2668111802229773,0), (420997500,752849014791773,0), (505197000,1443448577569898,1), (516423600,1148792764117898,0), (841995000,1305328665014273,0),
  (977617535,1563707214868339,1), (1567014035,2530546602757714,1), (1695216600,2115632152007273,0), (1768189500,200369364569273,0)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (2900518163668125, 280220507691023, [
  (216249935,1162449761396464,0), (805646435,2129289149285839,0), (830768400,1679835621588023,0), (1167566400,1541715709032398,1), (1756962900,574876321143023,1), (1768189500,280220507691023,1)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (2900518163668125, 325386992929898, [
  (168399000,1706586118486148,1), (757795500,739746730596773,1), (1094593500,601626818041148,0), (1268488535,440186345147089,0), (1515591000,1154106468263648,0), (1768189500,325386992929898,0)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (2900518163668125, 348315990271148, [
  (252598500,2420114678605523,1), (464766035,1712745697586464,0), (516423600,1296739389819773,0), (1054162535,2679585085475839,0), (1768189500,348315990271148,0)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (2900518163668125, 678748318622273, [
  (72972900,1664003694852398,1), (139704935,1643958705562714,0), (157172400,2354603257630523,0), (325571400,835284219518648,1), (409770900,1525883782296773,0), (729101435,2610798093452089,0),
  (746568900,1387763869741148,1), (1768189500,678748318622273,1)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (2900518163668125, 791609938868648, [
  (168399000,2172809064424898,1), (432224100,1049433775639148,0), (757795500,1205969676535523,1), (839836535,715334313242089,0), (1094593500,1067849763979898,1), (1429233035,1682173701131464,0),
  (1599790500,2310928976980523,0), (1768189500,791609938868648,1)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (2900518163668125, 1240508753482898, [
  (325571400,1397044654379273,1), (420997500,1792988403705398,1), (493970400,2778243779935523,1), (782682935,1105127268043339,1), (1372079435,2071966655932714,1), (1768189500,1240508753482898,0)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (3287253918823875, 153280800943157, [
  (2944535,613223019480151,1), (6123600,2633106456250157,0), (9049320,1467604897428557,1), (13150535,904020938141401,1), (15191735,533408271592276,1), (15309000,2065122436396907,1),
  (16212335,1562956647448276,1), (16329600,1668523572861032,1), (20275920,2250284401910432,0), (21432600,685997839171532,1), (30481920,285232934531432,0), (32659200,1468677343653407,0),
  (37644935,1316087776074151,0), (37762200,343227526536782,1), (38782800,3233882581824782,1), (44906400,3283998818870657,0), (46830335,434413235452276,0), (47850935,2178582028443901,1),
  (51914520,1532570389895432,0), (60098135,2098767280556026,1), (63277200,1433410362028532,1), (64297800,1179735581919782,0), (66339000,529461938275157,0), (67359600,1562103909010532,0),
  (70421400,1801548152674157,0), (73365935,2048032324534276,0), (79489535,2508359242585276,0), (79606800,2805729050519282,0), (80510135,3252059451587026,0), (81648000,2584227657156032,1),
  (85730400,2998769370992282,0), (87771600,2062647560493407,0), (89695535,1226992243548151,1), (92738520,532720524881432,1), (94779720,3169700800060682,1), (96957000,494194956650282,1),
  (98880935,631165869780526,0), (100922135,3261958955201026,0), (103983935,2491653830236651,1), (105889055,1697919880052476,0), (106006320,665126385718682,0), (107163000,3102714158939282,0),
  (110224800,340752650633282,0), (113286600,1866513645141032,1), (115210535,1239366623065651,0), (120294720,3259415051562557,0), (120313535,2242310082959026,0), (123239255,2335200425203726,1),
  (123356520,3213011128371932,0), (123375335,757384540859026,0), (127321655,307658341261351,1), (128342255,2480599384534351,1), (132560735,161558167091401,0), (134719200,2970927017077907,1),
  (135486455,1254917093325976,1), (138801600,812835229225907,1), (140725535,1108816919156026,1), (141746135,2710061628720526,0), (145828535,1540064045340901,0), (148754255,1918802554439851,1),
  (150028200,1595514733707782,0), (153993335,1772702380269901,0), (155898455,836044346658601,1), (158075735,316856630036026,1), (158960255,351587388548476,1), (159096335,1060556839037776,1),
  (160116935,2804725632029401,1), (160234200,1488476350881407,0), (164180520,2784857597066432,0), (165337200,1649343284608907,0), (166221720,2563356203703182,1), (166357800,966896254218782,1),
  (167261135,1864891507675276,1), (170304120,2977897917539432,1), (170440200,2810678802326282,1), (175425935,2240453926031401,1), (177331055,446251391857351,1), (178351655,1618723851140476,0),
  (180510120,2299163201004557,0), (181666800,306104387984282,1), (182687400,3053835359845157,1), (183590735,1472623676970526,1), (184611335,2502172052826526,0), (186769800,181123154857532,1),
  (187673135,1303094677580776,1), (188693735,474629968884151,0), (191619455,1567988895118726,0), (195955200,1042379969275532,0), (196858535,1421888720948776,0), (202982135,1882215638999776,0),
  (207181800,1825059473757407,0), (208085135,169601513777776,0), (208202400,285067942804532,1), (208969655,776028605998726,1), (211146935,1257309473366026,0), (213052055,2178664524307351,1),
  (214326000,2336121347830157,0), (216367200,2114619954466907,0), (217270535,1003015974281401,0), (218291135,2032564350137401,1), (218408400,2607738978239282,1), (220449600,2529161668303157,0),
  (221216855,267441607829476,0), (222373535,5022266195026,0), (223375320,791963775773057,0), (223394135,2177963309468026,0), (224414735,2635815351615526,0), (224532000,2657855215285157,0),
  (226455935,121341433659526,0), (228478320,2667919710626057,1), (228614400,499763427433157,0), (234484655,1931795652933226,0), (234738000,2407892749031657,0), (235758600,153280800943157,1)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (3792985290950625, 129851081323408, [
  (61236000,668850496845283,0), (76545000,267635037874033,0), (109204200,2116272150253783,1), (111128135,2633427182467769,0), (124513200,3694005538735033,1), (185749200,934756875169408,1),
  (216367200,1616537592816283,0), (229635000,3016889010290908,0), (260253000,2049545688394033,1), (304021535,1850842865520644,0), (336798000,1032942817264033,0), (413343000,1170726773814658,0),
  (428652000,604598910889033,1), (432617135,2813331623145269,1), (597051000,2952637424334658,0), (625510535,51798458745644,1), (642978000,1748991047420908,0), (750141000,2073818509755283,0),
  (754106135,2663411255914019,1), (796068000,2354383768430908,0), (828727200,1399510013586283,0), (872613000,3151817340799033,0), (946999535,1551002131058144,0), (964467000,909436990925908,1),
  (981817200,355778695052533,1), (1073671200,3390595271719408,0), (1075595135,1524016464956519,0), (1150216200,2703817208498158,0), (1194102000,1817526072440908,0), (1268488535,1565994167781269,1),
  (1285956000,2873393801655283,0), (1301265000,1812528726866533,0), (1377810000,2609962299234658,0), (1397084135,1209183693770894,0), (1471705200,3513387191546908,0), (1576827000,2836270663102783,1),
  (1589977535,921336588686894,0), (1686031200,1194618845036908,0), (1718573135,3368036981900894,0), (1793194200,2838745539006283,1), (1911466535,2090715453090644,0), (1928934000,3338146940072158,0),
  (2005479000,2981193684759658,0), (2040062135,1568992575125894,1), (2082024000,2294415621538408,0), (2097333000,1893200162567158,0), (2204496000,733815989312158,0), (2232955535,1116233066087519,1),
  (2267773200,3429146223293158,0), (2329009200,175160347864408,1), (2418822000,3197507357479033,1), (2436172200,1984199445788158,1), (2480058000,3076857157183408,0), (2541294000,1636907725252783,0),
  (2554444535,1296137506765019,1), (2663766000,3374556172114033,0), (2683040135,3083188284161519,1), (2740311000,214092049577158,1), (2801547000,1247828676962158,1), (2847474000,3342430379135908,0),
  (2862783000,2116652900392783,0), (2875933535,1146217139533769,0), (2893401000,984397174541533,0), (2908710000,2562130563022783,0), (2954637000,1688308994017783,0), (2985255000,2535002115619033,1),
  (3004529135,2438530705067144,1), (3184272000,452536824125908,1), (3197422535,6822348576269,0), (3214890000,3443091197134033,1), (3232240200,415746841945033,1), (3291435000,2591400729958408,0),
  (3306744000,705973635397783,1), (3326018135,3607909569470894,0), (3367980000,1574797858828408,0), (3383289000,1998144419629033,0), (3518911535,3484974868341269,1), (3536379000,129851081323408,0)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (5478756531373125, 94112664908554, [
  (10088735,5240912287860122,1), (134719200,4633653790903429,0), (144807935,4771304585170997,1), (178487735,544835260968872,1), (359251200,3068294781939679,1), (392931000,94112664908554,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (5478756531373125, 125048613702304, [
  (40706735,2648479778943872,0), (63159935,5309590094182247,1), (78586200,2316551226251554,0), (96839735,1083120769980122,0), (112266000,4821125640593554,1), (134719200,4664589739697179,1),
  (175425935,2178872076254747,0), (190852200,1533871721769679,0), (246985200,3881910235215304,1), (321371735,300441265498247,0), (377504735,4213838787907622,1), (392931000,125048613702304,1)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (5478756531373125, 194345139000304, [
  (28459535,4869680902335122,1), (33679800,2698919553342304,0), (84592535,3304321893371372,1), (112266000,4890422165891554,0), (163178735,4400073199645997,1), (168399000,1759704147964054,1),
  (196858535,173603875443872,0), (224532000,4107742661409679,0), (365257535,956283379925747,1), (392931000,194345139000304,1)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (5478756531373125, 268591416105304, [
  (56133000,2616629929550929,1), (79489535,1274923652501372,1), (112266000,4964668442996554,0), (135622535,5188321174910747,1), (191755535,3622962165946997,0), (214208735,805315949812247,0),
  (224532000,4181988938514679,1), (258211800,1207806821483554,0), (326474735,3153354463257872,1), (360154535,4405641670428872,0), (370477800,425127317001679,1), (392931000,268591416105304,0)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (5478756531373125, 556295739887179, [
  (56133000,2904334253332804,0), (89812800,5408908667674804,1), (94798535,4402548075549497,1), (150931535,2837189066585747,1), (168399000,2121654748850929,1), (224532000,4469693262296554,0),
  (229517735,3932940372860372,1), (263197535,5185227580031372,0), (319330535,3619868571067622,1), (392931000,556295739887179,1)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (5478756531373125, 605793257957179, [
  (53974535,520086501933872,1), (56133000,2953831771402804,0), (112266000,5301870284848429,0), (132560735,1615837808208497,0), (166240535,2868125015379497,1), (280665000,1388472762439054,0),
  (314344800,3893047176781054,0), (334639535,3650804519861372,0), (390772535,2085445510897622,0), (392931000,605793257957179,0)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (5478756531373125, 757379407046554, [
  (125416535,1776086022960122,0), (168399000,2322738416010304,0), (204002735,2871837329234747,0), (224532000,4670776929455929,1), (293815535,2558765527441997,0), (314344800,4044633325870429,1),
  (349948535,993406518478247,1), (392931000,757379407046554,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (5478756531373125, 1142841329016679, [
  (15191735,2472144870819497,1), (71324735,906785861855747,0), (78586200,3334343941565929,1), (239723735,1689465366337622,1), (246985200,4899702950529679,1), (303118200,1768984932602179,0),
  (318309935,2785216672612247,1), (336798000,4273559346944179,1), (374442935,1219857663648497,1), (392931000,1142841329016679,0)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (5478756531373125, 2229930569629054, [
  (33562535,3189858882834497,1), (56133000,4577969083074679,0), (89695535,1624499873870747,1), (168399000,3795289578592804,0), (201961535,3972538387316372,1), (280665000,3012610074110929,0),
  (314227535,841820369388872,0), (392931000,2229930569629054,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (5478756531373125, 2233024164508429, [
  (2944535,5441995955019497,0), (168399000,3798383173472179,0), (171343535,745918928128247,0), (193796735,3407029243366622,1), (370477800,2389560065404804,0), (392931000,2233024164508429,0)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (5478756531373125, 2362955149442179, [
  (30500735,2135561747943497,0), (33679800,4867529563784179,1), (64180535,3387848955114497,1), (145945800,4084850059302304,1), (176446535,257130937186997,1), (280665000,3145634653924054,1),
  (311165735,5266279765870997,1), (392931000,2362955149442179,0)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (9861761756471625, 207257754638537, [
  (8251655,8194804349405566,0), (25719120,2319935569661312,0), (44993255,4380401863136191,0), (48055055,2240252925584566,1), (54178655,3105222053857816,0), (64297800,5274566167054787,0),
  (72549455,2698723686707941,1), (90016920,2241976978701062,1), (96839735,5672410828558366,1), (97043855,1870877696987191,0), (100105655,7019857014218941,1), (103167455,1020757824134941,0),
  (109291055,9603627457472941,0), (112352855,5319617268514441,1), (118272335,1839446773012741,1), (128595600,8626785578345537,1), (154314720,1735246137459437,0), (158075735,5746657105663366,0),
  (161341655,4092697539354316,0), (164403455,2810093102365441,1), (173588855,4107546794775316,0), (182570135,6205127866786741,0), (185836055,1549762548508066,1), (188897855,4983652864614316,1),
  (201145055,8428680122286316,1), (218612520,3372376547624687,0), (222373535,8826021448593241,0), (222577655,5453260567303441,0), (228701255,5031912944732566,0), (231763055,3749308507743691,0),
  (250133855,5057899141719316,0), (257191200,9328412896987787,1), (282910320,4151962457227187,1), (296060855,5971128350110816,0), (302184455,9837503230353691,0), (311165735,2073322545893491,0),
  (314431655,8137263484649191,1), (321489000,5391504053495162,1), (329740655,6440736052799941,1), (332802455,5158131615811066,0), (347208120,9219270869643437,0), (354235055,3897801061953691,1),
  (375463535,7725320390511616,0), (385786800,4456000961972162,1), (390976655,7801299080749066,0), (394038455,6089922393478816,0), (411505920,2709728524462562,1), (433841855,6566954723878441,1),
  (439965455,5716834851026191,0), (446089055,4437942727892566,0), (450084600,8236992623544287,0), (452008535,100227731828116,0), (475803720,4775631184909187,1), (479768855,4907550430581691,0),
  (495077855,7498745501546191,1), (514382400,8159034032584037,1), (516306335,8753631328415866,1), (525695855,9679729891505566,0), (537738935,204172519775116,1), (540101520,3411355843104812,1),
  (543862535,211597147485616,0), (547128455,5846765835959941,0), (550190255,1562755647001441,0), (553252055,9284368465921441,0), (565295135,8813028350099866,0), (574684655,7595265661782691,0),
  (578680200,7652303191342412,0), (586931855,9753976168610566,1), (604399320,9336208756083812,1), (611222135,1150812552863866,0), (632654735,9752243755478116,0), (632858855,805443620530441,0),
  (642978000,9289433601507662,0), (651229655,2971578755068816,0), (668697120,8400705664560812,0), (678785855,1289900578640566,0), (696952535,3398618592217741,1), (707275800,207257754638537,0)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (16436269594119375, 76657641544037, [
  (2944535,4470569917459741,1), (13150535,2404048538037241,1), (19051200,5315763689594912,0), (28459535,12882054394480366,1), (51593135,765886929578866,1), (76545000,3120755002849037,1),
  (89695535,2626787369352241,0), (107163000,8911964617039037,1), (110107535,1352226279049741,1), (112266000,3207375659471537,1), (135622535,16195294510290991,0), (137781000,8986210894144037,0),
  (156034535,5630667997225366,0), (163859135,2331245938542616,1), (191755535,541704420653491,1), (196858535,15230092907925991,0), (199580135,2959245699055741,1), (201961535,4192146378315991,0),
  (204120000,14864041164956537,0), (242785535,6645367117660366,0), (284407200,12390815178725537,0), (304021535,2107063429617241,1), (309124535,359182322770366,0), (321489000,6573206888231537,1),
  (334639535,4482944296977241,1), (347004000,3061976700140912,0), (360154535,2889742934099116,0), (365257535,1141861827252241,0), (372519000,3123848597728412,1), (377622000,8138565897195287,0),
  (411184535,8993405631105991,1), (413343000,12512909056631537,1), (422188200,4864098837206162,0), (427291200,16310399890893662,0), (444524135,6244643460951991,0), (447703200,6355211569064912,1),
  (457111535,12557226932145991,1), (457909200,8523821579506787,0), (480245135,6872643221465116,0), (484785000,6254566615655912,1), (505197000,14164888722217787,0), (525609000,15643627074559037,0),
  (538759535,8888223405207241,0), (548965535,11109424528598491,1), (566433000,7167177105071537,0), (574480535,10230843582855991,1), (579583535,11341444144551616,1), (587408135,5183540417326366,0),
  (591948000,82844831302787,1), (612360000,6563926103593412,1), (620407535,13080044466760366,0), (625510535,14905265445591616,1), (627669000,10888771744959662,0), (632772000,1611080701714037,1),
  (642978000,6638172380698412,0), (648081000,1648203840266537,1), (661231535,12674783537562241,0), (662029200,4016453840257412,0), (663390000,12404633235853412,1), (673596000,2424696154989662,1),
  (699674135,6748899426290116,1), (713059200,567095549754287,0), (727570535,9961700828350366,0), (739935000,14019489762887162,1), (743677200,2070582661130537,0), (750141000,5468793516294662,1),
  (766013135,9752780054163241,1), (769192200,2132454558718037,1), (773497535,14240142546525991,1), (775656000,15535351253780912,0), (778600535,4631436851187241,0), (780759000,11260003130484662,0),
  (793909535,817034364917866,1), (801171000,6307157728605287,0), (801734135,4663816477591366,0), (806274000,7034152525258412,1), (806837135,2915935370744491,1), (839836535,11527059837314116,1),
  (844939535,16210762484687866,1), (852764135,10767479174598241,1), (857304000,7872516737569037,0), (876355200,12397002368484287,0), (877716000,775810084282787,0), (882819000,5790527383749662,0),
  (901072535,557172395050366,0), (908897135,11550158679080116,1), (933849000,2341169093246537,1), (936793535,1185172155563491,0), (944055000,3795158686552787,0), (946999535,6979475364632866,0),
  (947797200,8282521178915537,1), (959927135,11222237621866366,0), (967411535,15709600114229116,0), (969570000,11003234755496537,0), (983518200,4081419332724287,1), (995085000,8921245401677162,1),
  (995648135,3274792376751991,0), (1000188000,5360517695516537,1), (1008235535,13875098350759741,0), (1013338535,2122531404014116,0), (1043956535,15932338945544116,0), (1049059535,2750531164527241,0),
  (1056321000,6925876704480287,0), (1071630000,4819138591625912,1), (1089883535,13064576492363491,1), (1107351000,12051963419604662,1), (1110295535,2499949979297866,1), (1122660000,14947568226699662,1),
  (1123223135,1025748899446366,0), (1141711200,3750404680631162,1), (1148175000,4290133867252787,1), (1151119535,12099374889998491,1), (1162123200,13089967621464287,1), (1178793000,76657641544037,1)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (49308808782358125, 1, [
  (135622535,2499273724235243,0), (212167535,513185811676493,1), (227476535,6118779733103993,1), (288712535,19965710413186493,1), (457111535,38750018520751493,0), (472420535,40067889939365243,1),
  (533656535,6749873088496493,0), (537738935,17105991306692243,0), (568356935,19741734143919743,0), (671437535,20754577107427118,1), (736755935,38526042251484743,0), (839836535,39538885214992118,0),
  (855145535,34425172879385243,1), (946999535,27325372631219618,1), (951081935,24818323340974118,1), (977617535,47112005479702118,0), (997008935,37347382602442868,0), (1008235535,9014384540198993,0),
  (1038853535,13793988628833368,0), (1100089535,25497058057508993,0), (1161325535,28624682480557118,1), (1253179535,17237159729577743,0), (1268488535,44281366165073993,1), (1360342535,41469288419722118,1),
  (1498123535,16884489913328993,0), (1513432535,16058500080535868,0), (1589977535,5496967162349618,0), (1609368935,32177985559007243,0), (1639986935,2655809625131618,1), (1701222935,18646601556620993,1),
  (1758376535,24281275269914618,0), (1834921535,5144297346100868,0), (1850230535,4318307513307743,0), (1854312935,27537593239944743,1), (1942084535,20800981030617743,0), (2217646535,46666527817072118,1),
  (2232955535,28689647973023993,1), (2263573535,31325390810251493,0), (2278882535,9060788463389618,0), (2324809535,151235210789618,1), (2462590535,48457719252230243,0), (2493208535,18935543318354618,0),
  (2497290935,9996910273888493,1), (2554444535,34926335249843993,1), (2573835935,1579238607109118,1), (2585062535,22555049327223368,1), (2722843535,4401834575050868,1), (2818779935,35528348813370368,0),
  (2875933535,13292826258374618,1), (2921860535,10814856759995243,1), (2967787535,6193026010208993,0), (2987178935,5003848138577243,1), (3140268935,22470284827528493,1), (3289276535,23149019544063368,1),
  (3350512535,26276643967111493,1), (3461757935,41570139612789743,0), (3518911535,45060952074676493,1), (3536379000,1,0)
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

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (forall_append orbList_25_ok (forall_append orbList_26_ok (forall_append orbList_27_ok (forall_append orbList_28_ok (forall_append orbList_29_ok (forall_append orbList_30_ok (forall_append orbList_31_ok (forall_append orbList_32_ok (forall_append orbList_33_ok (forall_append orbList_34_ok (forall_append orbList_35_ok (forall_append orbList_36_ok (forall_append orbList_37_ok (forall_append orbList_38_ok (forall_append orbList_39_ok (forall_append orbList_40_ok (forall_append orbList_41_ok (forall_append orbList_42_ok (forall_append orbList_43_ok (forall_append orbList_44_ok (forall_append orbList_45_ok (forall_append orbList_46_ok (forall_append orbList_47_ok (forall_append orbList_48_ok (forall_append orbList_49_ok (forall_append orbList_50_ok (forall_append orbList_51_ok (forall_append orbList_52_ok (forall_append orbList_53_ok (forall_append orbList_54_ok (forall_append orbList_55_ok (forall_append orbList_56_ok (forall_append orbList_57_ok (forall_append orbList_58_ok (forall_append orbList_59_ok (forall_append orbList_60_ok (forall_append orbList_61_ok (forall_append orbList_62_ok (forall_append orbList_63_ok (forall_append orbList_64_ok (forall_append orbList_65_ok (orbList_66_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [41858, 70208, 89108, 145808, 164708, 165968, 175418, 259208, 307718] [
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(54,5,3),(98,7,8),(123,7,10),(61,8,11),(83,5,10),(76,0,1),(111,6,7),(22,0,4),(36,6,9),(56,43,19),(108,20,30),(84,24,60),(82,40,84),(80,21,78),(132,40,51),(118,68,20),(131,75,10),(119,51,55),(133,0,1),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(52,3,1),(100,0,5),(129,2,1),(67,2,1),(90,1,5),(75,0,2),(112,5,1),(18,0,5),(34,4,3),(56,49,67),(108,6,17),(84,17,88),(82,38,110),(80,2,15),(132,26,46),(118,72,64),(131,41,66),(119,43,48),(133,0,3),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(50,0,2),(103,6,2),(130,6,5),(60,0,2),(86,0,6),(70,1,2),(117,3,4),(16,0,2),(44,6,4),(56,56,9),(108,29,51),(84,87,68),(82,37,20),(80,17,51),(132,56,88),(118,75,106),(131,69,23),(119,64,69),(133,0,4),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(54,0,3),(98,0,5),(123,1,4),(61,2,3),(83,0,4),(76,0,3),(111,4,7),(22,2,3),(36,1,2),(56,70,14),(108,0,25),(84,80,8),(82,33,71),(80,58,12),(132,29,79),(118,81,82),(131,75,48),(119,45,55),(133,0,6),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(47,0,2),(101,3,4),(122,8,9),(65,3,9),(92,2,9),(72,0,2),(106,3,5),(19,2,6),(35,8,4),(56,75,42),(108,19,57),(84,39,101),(82,32,93),(80,75,48),(132,60,4),(118,84,4),(131,26,3),(119,66,77),(133,0,7),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(51,3,2),(102,0,2),(120,0,3),(64,0,4),(88,2,5),(71,3,4),(114,3,4),(27,0,1),(43,0,4),(57,10,28),(108,62,98),(84,73,22),(82,109,54),(81,12,2),(132,38,97),(118,34,65),(131,0,59),(119,7,19),(133,0,8),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(53,2,4),(96,7,1),(121,0,7),(58,9,5),(93,7,1),(78,3,6),(107,3,6),(26,0,2),(38,5,4),(57,11,5),(108,16,55),(84,0,65),(82,107,62),(81,29,26),(132,3,48),(118,35,87),(131,16,77),(119,52,67),(133,0,9),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(45,2,1),(99,2,5),(125,0,1),(68,4,6),(87,5,10),(77,0,4),(116,0,4),(20,4,1),(37,8,9),(56,3,26),(108,41,94),(84,59,109),(82,31,70),(80,64,6),(132,98,57),(118,91,39),(131,8,28),(119,13,30),(133,0,12),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(45,2,1),(99,7,5),(125,7,4),(68,5,1),(87,0,9),(77,6,2),(116,2,6),(32,0,1),(37,3,6),(57,17,21),(108,86,37),(84,50,34),(82,103,80),(81,7,10),(132,91,67),(118,49,77),(131,56,9),(119,38,57),(133,0,17),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [391508, 419858, 467108, 496718, 506168, 525068, 542708, 571058, 572318] [
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(55,0,2),(97,1,5),(128,0,3),(62,0,6),(85,0,5),(79,0,4),(113,0,4),(17,0,2),(39,2,6),(56,29,72),(108,111,76),(84,6,70),(82,26,90),(80,4,39),(132,66,78),(118,0,33),(131,53,39),(119,70,23),(133,0,23),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(48,2,1),(105,6,4),(126,2,7),(66,2,6),(94,3,1),(73,0,5),(109,3,2),(13,0,2),(42,5,2),(56,32,28),(108,90,64),(84,5,97),(82,24,4),(80,66,57),(132,50,73),(118,2,85),(131,17,11),(119,59,16),(133,0,24),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(45,3,1),(99,6,3),(125,2,9),(68,0,8),(87,8,1),(77,0,7),(116,5,4),(20,3,6),(37,7,5),(56,40,18),(108,101,81),(84,67,104),(82,21,47),(80,60,35),(132,70,107),(118,8,45),(131,8,24),(119,72,30),(133,0,26),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(46,0,4),(104,0,4),(127,8,9),(63,6,2),(91,6,1),(74,5,3),(110,1,6),(25,0,3),(40,5,7),(57,29,9),(108,7,1),(84,102,45),(82,96,41),(81,0,5),(132,33,80),(118,69,48),(131,32,52),(119,3,39),(133,0,28),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(54,2,3),(98,6,1),(123,8,9),(61,7,5),(83,3,12),(76,9,8),(111,9,8),(23,0,5),(36,0,12),(57,0,15),(108,77,69),(84,25,94),(82,94,49),(81,18,27),(132,113,35),(118,71,63),(131,44,70),(119,50,14),(133,0,29),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(47,1,2),(101,0,8),(122,2,5),(65,5,1),(92,6,3),(72,7,6),(106,7,6),(21,0,1),(35,7,2),(57,2,23),(108,104,100),(84,95,72),(82,91,67),(81,24,14),(132,21,77),(118,74,103),(131,73,27),(119,71,34),(133,0,30),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(53,0,4),(96,2,4),(121,8,11),(58,4,3),(93,9,8),(78,0,7),(107,2,1),(24,5,2),(38,0,9),(56,61,55),(108,89,88),(84,20,16),(82,17,11),(80,37,30),(132,74,18),(118,12,57),(131,47,4),(119,75,37),(133,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(45,4,1),(99,0,1),(125,6,5),(68,7,2),(87,4,6),(77,0,1),(116,3,4),(20,4,5),(37,1,9),(56,66,12),(108,70,78),(84,13,41),(82,14,39),(80,20,50),(132,59,13),(118,15,1),(131,8,58),(119,65,30),(133,0,33),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(48,3,1),(105,0,2),(126,6,3),(66,1,5),(94,4,5),(73,3,4),(109,4,5),(15,0,1),(42,4,3),(57,6,18),(108,2,4),(84,46,78),(82,88,2),(81,23,3),(132,36,109),(118,79,60),(131,67,36),(119,6,44),(133,0,34),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [599408, 684458, 703358, 760058, 769508, 770768, 788408, 797858, 901808] [
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(55,1,2),(97,4,3),(128,2,1),(62,4,7),(85,3,7),(79,0,1),(113,3,4),(17,5,1),(39,1,4),(56,74,62),(108,54,66),(84,10,62),(82,12,64),(80,83,72),(132,42,9),(118,16,38),(131,53,34),(119,54,23),(133,0,35),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(47,3,2),(101,7,6),(122,6,1),(65,0,8),(92,4,7),(72,0,1),(106,4,5),(19,0,4),(35,3,1),(56,2,25),(108,3,28),(84,113,29),(82,7,36),(80,24,43),(132,10,112),(118,21,66),(131,26,37),(119,32,77),(133,0,36),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(55,3,2),(97,0,2),(128,6,5),(62,1,5),(85,8,4),(79,0,2),(113,2,4),(17,0,7),(39,5,6),(56,5,57),(108,26,59),(84,69,9),(82,6,56),(80,38,5),(132,32,25),(118,24,107),(131,53,72),(119,47,23),(133,0,39),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(46,3,4),(104,2,8),(127,6,1),(63,7,5),(91,0,9),(74,0,1),(110,3,4),(33,0,3),(40,3,2),(56,15,63),(108,106,35),(84,56,53),(82,3,111),(80,0,41),(132,12,20),(118,28,83),(131,60,21),(119,33,10),(133,0,41),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(54,5,3),(98,7,8),(123,7,10),(61,8,11),(83,8,10),(76,0,6),(111,1,7),(22,2,6),(36,13,2),(56,16,81),(108,60,110),(84,99,107),(82,1,9),(80,46,23),(132,83,100),(118,30,99),(131,75,40),(119,1,55),(133,0,42),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(49,3,2),(95,0,2),(124,2,7),(59,6,8),(89,9,10),(69,0,6),(115,0,6),(28,0,1),(41,8,1),(57,19,13),(108,103,32),(84,19,28),(82,76,86),(81,1,25),(132,58,75),(118,105,51),(131,51,15),(119,21,74),(133,0,43),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(47,4,2),(101,1,5),(122,0,7),(65,7,2),(92,0,1),(72,0,3),(106,2,5),(19,2,3),(35,6,4),(56,21,22),(108,87,23),(84,52,82),(82,0,29),(80,62,63),(132,0,16),(118,31,17),(131,26,74),(119,24,77),(133,0,44),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(52,3,1),(100,0,5),(129,2,1),(67,2,1),(90,4,5),(75,0,3),(112,4,1),(18,3,2),(34,6,5),(56,24,35),(108,46,96),(84,90,12),(82,113,34),(80,28,40),(132,64,93),(118,32,27),(131,41,12),(119,68,48),(133,0,46),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(52,0,1),(100,1,3),(129,0,3),(67,0,5),(90,0,2),(75,0,4),(112,3,1),(18,4,1),(34,2,1),(56,38,31),(108,13,92),(84,38,66),(82,108,28),(80,69,54),(132,53,2),(118,43,90),(131,41,49),(119,60,48),(133,0,50),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [921968, 969218, 1015208, 1034108, 1156958, 1232558, 1298708, 1318868, 1355408] [
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(54,0,3),(98,9,5),(123,11,6),(61,4,9),(83,9,2),(76,9,5),(111,2,8),(23,1,2),(36,11,3),(57,27,7),(108,80,49),(84,35,83),(82,69,8),(81,16,22),(132,62,14),(118,9,78),(131,44,61),(119,25,14),(133,0,52),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(50,1,2),(103,0,7),(130,2,1),(60,6,1),(86,3,2),(70,0,5),(117,0,5),(29,3,2),(44,3,5),(57,4,3),(108,91,67),(84,105,86),(82,65,53),(81,15,13),(132,82,39),(118,11,40),(131,38,71),(119,35,27),(133,0,53),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(55,4,2),(97,6,7),(128,4,7),(62,3,2),(85,6,1),(79,0,5),(113,5,4),(17,0,6),(39,0,6),(56,69,39),(108,58,44),(84,23,51),(82,105,27),(80,74,49),(132,6,99),(118,54,50),(131,53,29),(119,29,23),(133,0,54),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(49,1,2),(95,1,5),(124,1,8),(59,7,1),(89,4,7),(69,4,2),(115,4,2),(14,0,2),(41,7,3),(56,73,78),(108,85,72),(84,92,36),(82,104,42),(80,7,11),(132,30,15),(118,56,86),(131,2,62),(119,46,41),(133,0,55),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(51,1,2),(102,1,3),(120,5,4),(64,1,5),(88,0,3),(71,0,1),(114,1,2),(30,0,1),(43,3,1),(56,8,13),(108,83,99),(84,2,64),(82,99,48),(80,56,67),(132,45,71),(118,70,58),(131,33,55),(119,56,62),(133,0,2),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(50,3,2),(103,1,5),(130,0,3),(60,7,5),(86,5,1),(70,1,4),(117,1,4),(16,3,1),(44,1,7),(56,23,48),(108,74,105),(84,58,96),(82,95,13),(80,32,61),(132,49,102),(118,80,73),(131,69,42),(119,58,69),(133,0,5),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(45,4,1),(99,0,1),(125,6,5),(68,7,2),(87,7,6),(77,0,3),(116,1,4),(20,0,2),(37,4,2),(56,33,77),(108,113,40),(84,89,79),(82,89,75),(80,42,81),(132,103,44),(118,88,67),(131,8,5),(119,15,30),(133,0,10),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(53,0,4),(96,9,4),(121,5,2),(58,7,10),(93,4,6),(78,3,1),(107,0,6),(26,3,1),(38,8,1),(57,26,20),(108,61,112),(84,84,93),(82,46,58),(81,6,28),(132,110,61),(118,41,55),(131,16,18),(119,49,67),(133,0,11),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(48,0,1),(105,5,1),(126,4,5),(66,4,7),(94,0,2),(73,0,1),(109,1,2),(13,0,3),(42,1,2),(56,45,82),(108,73,12),(84,81,15),(82,87,22),(80,9,33),(132,72,37),(118,93,47),(131,17,35),(119,73,16),(133,0,13),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [1383758, 1385018, 1393208, 1402658, 1412108, 1431008, 1449908, 1478258, 1553858] [
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(46,2,4),(104,7,1),(127,3,4),(63,8,9),(91,7,3),(74,0,2),(110,2,4),(33,0,1),(40,1,2),(56,51,37),(108,56,5),(84,76,40),(82,85,45),(80,70,52),(132,55,31),(118,97,100),(131,60,7),(119,63,10),(133,0,14),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(50,4,2),(103,3,4),(130,4,7),(60,3,4),(86,7,4),(70,0,3),(117,2,5),(29,0,1),(44,0,2),(57,1,25),(108,95,45),(84,1,75),(82,44,10),(81,11,4),(132,34,17),(118,46,52),(131,38,65),(119,5,27),(133,0,15),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(54,4,3),(98,3,10),(123,0,5),(61,0,1),(83,6,1),(76,0,7),(111,0,7),(22,2,1),(36,10,2),(56,54,50),(108,9,75),(84,4,85),(82,83,57),(80,34,31),(132,19,1),(118,98,5),(131,75,30),(119,36,55),(133,0,16),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(45,0,1),(99,4,8),(125,3,8),(68,3,9),(87,3,2),(77,0,5),(116,7,4),(20,3,7),(37,0,5),(56,58,71),(108,82,31),(84,37,21),(82,82,63),(80,3,13),(132,89,69),(118,101,18),(131,8,45),(119,9,30),(133,0,18),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(47,3,2),(101,7,6),(122,6,1),(65,0,8),(92,8,7),(72,0,5),(106,0,5),(19,2,5),(35,5,4),(56,60,83),(108,38,107),(84,71,61),(82,81,74),(80,47,76),(132,41,28),(118,102,29),(131,26,63),(119,53,77),(133,0,19),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(55,3,2),(97,0,2),(128,6,5),(62,1,5),(85,2,4),(79,0,3),(113,1,4),(17,4,3),(39,7,3),(56,64,27),(108,65,18),(84,33,42),(82,79,97),(80,65,29),(132,76,63),(118,108,59),(131,53,19),(119,76,23),(133,0,20),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(49,3,2),(95,3,2),(124,5,4),(59,5,3),(89,8,1),(69,4,7),(115,7,2),(14,3,7),(41,6,4),(56,68,59),(108,93,52),(84,108,26),(82,78,112),(80,82,73),(132,106,105),(118,111,95),(131,2,54),(119,18,41),(133,0,21),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(53,1,4),(96,6,3),(121,9,10),(58,11,6),(93,2,10),(78,0,4),(107,5,1),(24,5,4),(38,3,9),(56,76,17),(108,71,42),(84,103,44),(82,77,30),(80,59,10),(132,94,101),(118,113,26),(131,47,31),(119,11,37),(133,0,22),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(49,4,2),(95,4,8),(124,0,9),(59,2,9),(89,5,6),(69,4,1),(115,5,2),(14,4,6),(41,2,9),(56,1,53),(108,63,48),(84,47,77),(82,73,102),(80,36,8),(132,96,11),(118,6,37),(131,2,13),(119,12,41),(133,0,25),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [1582208, 1657808, 1780658, 1790108, 1809008, 1885868, 1931858, 1961468, 1979108] [
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(53,2,4),(96,0,1),(121,3,4),(58,8,1),(93,11,3),(78,0,5),(107,4,1),(24,0,3),(38,7,2),(56,7,11),(108,47,33),(84,43,106),(82,72,19),(80,18,26),(132,81,7),(118,10,89),(131,47,68),(119,0,37),(133,0,27),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(49,0,2),(95,6,7),(124,6,3),(59,0,4),(89,0,3),(69,4,5),(115,1,2),(14,0,5),(41,5,3),(56,20,46),(108,36,43),(84,112,18),(82,68,92),(80,77,22),(132,84,27),(118,14,104),(131,2,50),(119,2,41),(133,0,32),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(51,0,2),(102,4,5),(120,2,1),(64,3,2),(88,4,1),(71,0,2),(114,0,2),(30,0,2),(43,2,1),(56,41,80),(108,34,68),(84,14,48),(82,61,101),(80,44,80),(132,104,90),(118,22,76),(131,33,46),(119,17,62),(133,0,37),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(53,3,4),(96,5,8),(121,6,1),(58,0,2),(93,0,5),(78,0,2),(107,7,1),(24,5,1),(38,6,9),(56,44,6),(108,108,21),(84,49,98),(82,60,106),(80,14,53),(132,54,43),(118,23,92),(131,47,64),(119,61,37),(133,0,38),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(54,1,3),(98,4,2),(123,3,2),(61,10,6),(83,11,7),(76,0,4),(111,3,7),(22,5,7),(36,8,4),(56,47,34),(108,15,53),(84,11,74),(82,59,16),(80,27,16),(132,87,85),(118,25,13),(131,75,20),(119,8,55),(133,0,40),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(52,2,1),(100,4,2),(129,5,4),(67,4,3),(90,6,3),(75,5,1),(112,0,2),(31,0,1),(34,0,7),(57,8,12),(108,50,102),(84,111,30),(82,23,51),(81,17,21),(132,65,92),(118,110,94),(131,6,57),(119,26,4),(133,0,45),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(47,1,2),(101,2,8),(122,4,3),(65,4,6),(92,10,5),(72,0,4),(106,1,5),(19,0,1),(35,0,1),(56,79,65),(108,14,79),(84,32,110),(82,55,25),(80,1,71),(132,108,23),(118,36,109),(131,26,14),(119,20,77),(133,0,47),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(54,2,3),(98,6,1),(123,8,9),(61,7,5),(83,13,12),(76,9,2),(111,5,8),(23,4,3),(36,7,5),(57,14,22),(108,39,109),(84,55,54),(82,18,15),(81,9,19),(132,68,5),(118,3,112),(131,44,43),(119,28,14),(133,0,48),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(48,3,1),(105,3,2),(126,0,1),(66,0,3),(94,6,7),(73,0,2),(109,0,2),(13,0,1),(42,0,2),(56,0,52),(108,24,97),(84,100,3),(82,52,66),(80,79,45),(132,8,52),(118,42,62),(131,17,25),(119,31,16),(133,0,49),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [2007458, 2159918, 2177558] [
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(46,1,4),(104,5,3),(127,5,2),(63,1,4),(91,4,8),(74,0,6),(110,5,4),(33,0,2),(40,0,2),(56,4,10),(108,8,84),(84,91,27),(82,50,100),(80,55,68),(132,111,47),(118,44,7),(131,60,76),(119,22,10),(133,0,51),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(46,2,4),(104,6,1),(127,0,7),(63,0,3),(91,5,2),(74,5,4),(110,0,6),(25,1,2),(40,6,4),(57,24,16),(108,27,22),(84,31,7),(82,5,98),(81,20,8),(132,95,86),(118,19,96),(131,32,22),(119,40,39),(133,0,56),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(49,3,2),(95,3,2),(124,5,4),(59,5,3),(89,2,1),(69,4,3),(115,3,2),(14,4,1),(41,0,9),(56,36,30),(108,11,10),(84,63,57),(82,43,35),(80,25,19),(132,24,22),(118,61,53),(131,2,1),(119,42,41),(133,0,57),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (checkRows_sound orbitTable_ok rowChunk_6))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 :=
  A249609OrbitProof.all_rows
