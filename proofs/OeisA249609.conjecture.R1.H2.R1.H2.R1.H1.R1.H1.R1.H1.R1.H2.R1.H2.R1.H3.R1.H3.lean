import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、174行の商のパリティを確かめる (432周期)。 -/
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
private def orb2 : Orbit := (231905038365, 2402846893, [
  (23760,35532138088,1), (68159,114998314154,1), (83160,2402846893,1)
])

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (231905038365, 2533792708, [
  (14159,185578108439,1), (59400,201309539878,1), (83160,2533792708,1)
])

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (231905038365, 6069329713, [
  (23760,39198620908,1), (53039,215826591704,0), (83160,6069329713,0)
])

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (231905038365, 8033516938, [
  (59400,206809264108,1), (74639,155329625174,0), (83160,8033516938,1)
])

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (231905038365, 30949034563, [
  (21719,165412452929,0), (59400,229724781733,1), (83160,30949034563,0)
])

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (231905038365, 49150502848, [
  (119,64584175379,1), (23760,82279794043,0), (83160,49150502848,1)
])

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (231905038365, 51900364963, [
  (23760,85029656158,0), (30359,84749830889,1), (83160,51900364963,1)
])

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (231905038365, 104147745148, [
  (22799,125081141909,1), (23760,137277036343,1), (83160,104147745148,1)
])

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (231905038365, 148145538988, [
  (7679,4087208849,1), (23760,181274830183,0), (83160,148145538988,0)
])

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (231905038365, 165561332383, [
  (23760,198690623578,1), (60599,205743763949,0), (83160,165561332383,1)
])

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (231905038365, 171977677318, [
  (23760,205106968513,1), (75719,225909419459,1), (83160,171977677318,1)
])

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (550905634125, 1113911714, [
  (340319,276098641507,0), (964019,118697031757,1), (1746360,221476165364,1), (3957779,464980573207,0), (4365900,1113911714,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (550905634125, 4452733739, [
  (3232019,206688471832,0), (3855719,49286862082,0), (4365900,4452733739,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (550905634125, 13511717519, [
  (4100339,430829698372,0), (4365900,13511717519,1)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (550905634125, 14988572129, [
  (3334079,170231484727,0), (3957779,12829874977,0), (4365900,14988572129,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (550905634125, 25383084719, [
  (3363239,511007511472,1), (4365900,25383084719,0)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (550905634125, 25704600914, [
  (4293119,3705341482,0), (4365900,25704600914,1)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (550905634125, 28672442714, [
  (2081819,547281235882,1), (4365900,28672442714,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (550905634125, 30205827644, [
  (471539,384894972997,0), (4213739,542296582747,1), (4365900,30205827644,0)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (550905634125, 31682682254, [
  (4071179,124296759352,0), (4365900,31682682254,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (550905634125, 34502131964, [
  (1746360,254864385614,0), (2438219,434018701882,1), (4184579,544199828707,1), (4365900,34502131964,1)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (550905634125, 37840953989, [
  (340319,19009345582,1), (4365900,37840953989,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (550905634125, 42398711039, [
  (40619,67267388107,0), (4365900,42398711039,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (550905634125, 45366552839, [
  (1571519,385006190257,1), (4365900,45366552839,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (550905634125, 48376792379, [
  (4184579,92049130477,1), (4365900,48376792379,0)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (550905634125, 54535064114, [
  (453719,130476229957,0), (1077419,523980254332,0), (4365900,54535064114,1)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (550905634125, 58771304969, [
  (4213739,97491292972,1), (4365900,58771304969,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (550905634125, 63438589514, [
  (1927919,2412012907,1), (4365900,63438589514,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (550905634125, 63594047894, [
  (698339,32970688747,0), (4365900,63594047894,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (550905634125, 65070902504, [
  (4297979,323278109227,0), (4365900,65070902504,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (550905634125, 67890352214, [
  (1746360,288252605864,1), (1916579,510500538082,1), (3288719,164216996632,0), (4365900,67890352214,0)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (550905634125, 75786931289, [
  (1514819,214922126107,1), (4365900,75786931289,0)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (550905634125, 80132699639, [
  (3288719,445790987407,1), (4365900,80132699639,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (550905634125, 80288158019, [
  (1435439,82845638872,0), (4365900,80288158019,0)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (550905634125, 87700696229, [
  (612479,358493579902,1), (4365900,87700696229,1)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (550905634125, 87923284364, [
  (2551619,408158384707,0), (2619540,418466664839,1), (3300059,219276453007,0), (4365900,87923284364,1)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (550905634125, 92481041414, [
  (1004519,196361593732,1), (1628219,38959983982,1), (4365900,92481041414,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (550905634125, 96826809764, [
  (2778419,211658685157,0), (4365900,96826809764,0)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (550905634125, 96982268144, [
  (2172539,84815751247,1), (4365900,96982268144,1)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (550905634125, 104394806354, [
  (1349579,144891922402,0), (4365900,104394806354,0)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (550905634125, 112142993339, [
  (154019,57552775507,1), (4365900,112142993339,1)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (550905634125, 113520919889, [
  (3515519,117819122032,1), (4139219,511323146407,0), (4365900,113520919889,0)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (550905634125, 115153232879, [
  (2767079,123881998852,0), (4365900,115153232879,0)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (550905634125, 117972682589, [
  (510419,495195875632,1), (4365900,117972682589,1)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (550905634125, 121088916479, [
  (1462979,328216063402,0), (4365900,121088916479,0)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (550905634125, 128837103464, [
  (267419,97162403257,0), (4365900,128837103464,1)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (550905634125, 130215030014, [
  (510419,225864232282,1), (4365900,130215030014,1)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (550905634125, 131847343004, [
  (2880479,546730328602,0), (4365900,131847343004,1)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (550905634125, 134666792714, [
  (623819,534805503382,1), (4365900,134666792714,1)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (550905634125, 138005614739, [
  (2891819,287463079207,0), (4139219,523565493832,1), (4365900,138005614739,0)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (550905634125, 142241855594, [
  (2285939,254478142222,0), (4365900,142241855594,1)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (550905634125, 154477136729, [
  (2313479,250033709152,1), (2937179,92632099402,0), (4365900,154477136729,1)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (550905634125, 154699724864, [
  (4252619,395508189457,1), (4365900,154699724864,1)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (550905634125, 158935965719, [
  (2399339,126420837847,1), (4365900,158935965719,1)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (550905634125, 163603250264, [
  (737219,89511717907,0), (1360919,483015742282,1), (4365900,163603250264,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (550905634125, 163758708644, [
  (131339,513574418122,0), (4365900,163758708644,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (550905634125, 165235563254, [
  (4354679,95574594727,1), (4365900,165235563254,0)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (550905634125, 171171246854, [
  (3674279,166459468402,0), (4365900,171171246854,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (550905634125, 171393834989, [
  (119,435117817207,0), (1372259,88834275757,0), (2619540,501937215464,0), (4365900,171393834989,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (550905634125, 175951592039, [
  (324119,397831506607,1), (4365900,175951592039,0)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (550905634125, 178919433839, [
  (2478719,127025159257,1), (4365900,178919433839,0)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (550905634125, 181929673379, [
  (102179,39374546977,0), (4365900,181929673379,1)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (550905634125, 184749123089, [
  (2835119,13762625257,0), (4365900,184749123089,1)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (550905634125, 187865356979, [
  (3787679,373736028277,0), (4365900,187865356979,1)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (550905634125, 188087945114, [
  (113519,259155675082,1), (737219,101754065332,1), (4365900,188087945114,1)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (550905634125, 192324185969, [
  (3873539,226170738097,1), (4365900,192324185969,1)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (550905634125, 192645702164, [
  (437519,54202432357,1), (4365900,192645702164,1)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (550905634125, 196991470514, [
  (2211419,452738225782,1), (4365900,196991470514,1)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (550905634125, 201443233214, [
  (2324819,282631119382,0), (4365900,201443233214,1)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (550905634125, 213685580639, [
  (2324819,13299476032,1), (4365900,213685580639,1)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (550905634125, 213841039019, [
  (1718939,437362176247,0), (4365900,213841039019,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (550905634125, 218137343339, [
  (1689779,439265422207,1), (1746360,438499596989,0), (3685619,486485905132,1), (4365900,218137343339,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (550905634125, 229001764214, [
  (2818919,437473393507,1), (3442619,280071783757,0), (4066319,122670174007,0), (4365900,229001764214,1)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (550905634125, 230535149144, [
  (1832339,405114547372,0), (4365900,230535149144,0)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (550905634125, 232012003754, [
  (1066079,144516333727,0), (1689779,538020358102,1), (4365900,232012003754,0)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (550905634125, 242406516344, [
  (471539,307360105972,1), (4365900,242406516344,0)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (550905634125, 242728032539, [
  (2025119,385181311357,0), (2648819,227779701607,1), (4365900,242728032539,1)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (550905634125, 248706113879, [
  (1803179,218343702727,1), (4365900,248706113879,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (550905634125, 254641797479, [
  (1122779,193418900902,1), (4365900,254641797479,0)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (550905634125, 259100626469, [
  (1208639,117710867347,1), (4365900,259100626469,0)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (550905634125, 259422142664, [
  (2138519,424790939107,1), (2762219,267389329357,0), (4365900,259422142664,0)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (550905634125, 262389984464, [
  (550919,331916846257,1), (4365900,262389984464,1)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (550905634125, 263923369394, [
  (2682839,135312842122,1), (4365900,263923369394,0)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (550905634125, 265400224004, [
  (2540279,268218652852,1), (4365900,265400224004,0)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (550905634125, 268219673714, [
  (283619,376055922007,1), (1746360,488581927364,0), (3901079,14032219582,1), (4365900,268219673714,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (550905634125, 275794736594, [
  (1945739,191538236347,1), (2569439,34136626597,0), (4365900,275794736594,0)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (550905634125, 276116252789, [
  (2875619,91427187232,1), (4365900,276116252789,0)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (550905634125, 279084094589, [
  (664319,395478892882,1), (1288019,238077283132,1), (4365900,279084094589,1)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (550905634125, 280617479519, [
  (4043639,530786978872,0), (4365900,280617479519,1)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (550905634125, 284913783839, [
  (1020719,282216358882,1), (1746360,505276037489,1), (3390779,234995875957,0), (4014479,77594266207,0), (4365900,284913783839,0)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (550905634125, 292488846719, [
  (2059139,398814796222,0), (4365900,292488846719,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (550905634125, 297156131264, [
  (1020719,12884715532,1), (4365900,297156131264,0)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (550905634125, 301607893964, [
  (1757819,547663078882,1), (4365900,301607893964,1)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (550905634125, 304946715989, [
  (4025819,276368235832,0), (4365900,304946715989,0)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (550905634125, 312472314839, [
  (1514819,149629606507,1), (2138519,543133630882,1), (4365900,312472314839,1)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (550905634125, 318302004089, [
  (2494919,429871096882,0), (4365900,318302004089,1)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (550905634125, 321418237979, [
  (3447479,334748541277,0), (4365900,321418237979,1)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (550905634125, 329166424964, [
  (2875619,209769879007,1), (4365900,329166424964,1)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (550905634125, 330544351514, [
  (2494919,160539453532,1), (4365900,330544351514,1)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (550905634125, 342892693289, [
  (834419,376471340857,0), (4365900,342892693289,1)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (550905634125, 345860535089, [
  (2365319,310971441007,1), (4365900,345860535089,0)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (550905634125, 347238461639, [
  (2608319,535482945532,1), (4365900,347238461639,1)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (550905634125, 348870774629, [
  (612479,305443407727,0), (4365900,348870774629,0)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (550905634125, 351690224339, [
  (3345419,40307297257,0), (4365900,351690224339,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (550905634125, 354806458229, [
  (555779,218926671652,0), (4365900,354806458229,1)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (550905634125, 359265287219, [
  (641639,454600083472,0), (4365900,359265287219,1)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (550905634125, 359586803414, [
  (1571519,450298709857,0), (4365900,359586803414,0)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (550905634125, 362554645214, [
  (3726119,179492362507,0), (4365900,362554645214,0)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (550905634125, 364088030144, [
  (1492139,509841573622,1), (2115839,352439963872,1), (4365900,364088030144,1)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (550905634125, 365564884754, [
  (725879,249243359977,0), (4365900,365564884754,1)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (550905634125, 375959397344, [
  (1378739,121236331597,0), (4365900,375959397344,1)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (550905634125, 376280913539, [
  (2308619,500173659982,0), (4365900,376280913539,1)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (550905634125, 379248755339, [
  (97319,133557637132,1), (3215819,448360856632,0), (3839519,290959246882,1), (4365900,379248755339,1)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (550905634125, 388194678479, [
  (782579,34669319527,0), (4365900,388194678479,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (550905634125, 388417266614, [
  (3345419,334123635457,1), (4365900,388417266614,0)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (550905634125, 392653507469, [
  (1492139,65036283847,0), (4365900,392653507469,0)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (550905634125, 392975023664, [
  (1798319,266041357732,1), (2422019,108639747982,0), (4365900,392975023664,1)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (550905634125, 395942865464, [
  (3952919,258711618007,0), (4365900,395942865464,1)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (550905634125, 397320792014, [
  (4195919,459270703657,0), (4365900,397320792014,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (550905634125, 401772554714, [
  (567119,538953108382,1), (4365900,401772554714,1)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (550905634125, 412636975589, [
  (324119,332538987007,0), (4365900,412636975589,1)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (550905634125, 415647215129, [
  (2313479,196983536977,0), (4365900,415647215129,0)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (550905634125, 421582898729, [
  (2256779,206276476402,0), (4365900,421582898729,0)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (550905634125, 426363243914, [
  (3896219,280246904857,1), (4365900,426363243914,1)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (550905634125, 429331085714, [
  (1061219,382413937132,1), (1684919,225012327382,1), (4365900,429331085714,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (550905634125, 430709012264, [
  (680519,500850443782,1), (4365900,430709012264,1)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (550905634125, 430864470644, [
  (3816839,531409119622,1), (4365900,430864470644,0)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (550905634125, 432341325254, [
  (3050579,270810905977,1), (4365900,432341325254,1)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (550905634125, 443057354039, [
  (3385919,477258142357,0), (4365900,443057354039,0)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (550905634125, 447403122389, [
  (1417619,550725393907,0), (4365900,447403122389,0)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (550905634125, 447558580769, [
  (3930239,187780045372,1), (4365900,447558580769,0)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (550905634125, 449035435379, [
  (3787679,320685856102,1), (4365900,449035435379,0)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (550905634125, 455193707114, [
  (56819,119588766832,0), (4365900,455193707114,1)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (550905634125, 459751464164, [
  (4123019,143894390482,1), (4365900,459751464164,0)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (550905634125, 464097232514, [
  (2154719,1789872157,0), (4365900,464097232514,0)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (550905634125, 479413416089, [
  (2025119,319888791757,0), (4365900,479413416089,1)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (550905634125, 482423655629, [
  (272279,386218015102,1), (4365900,482423655629,0)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (550905634125, 492818168219, [
  (301439,295850502097,1), (4043639,453252111847,0), (4365900,492818168219,0)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (550905634125, 497640911144, [
  (2399339,203955704872,1), (4365900,497640911144,0)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (550905634125, 499117765754, [
  (1009379,100759100977,0), (4365900,499117765754,1)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (550905634125, 514179562889, [
  (3118619,370408266532,0), (4365900,514179562889,1)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (550905634125, 515811875879, [
  (1122779,140368728727,0), (4365900,515811875879,1)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (550905634125, 521747559479, [
  (1689779,40164896152,1), (4365900,521747559479,1)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (550905634125, 526206388469, [
  (1151939,73953634597,0), (4365900,526206388469,1)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (550905634125, 529495746464, [
  (494219,48635424757,0), (4365900,529495746464,0)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (550905634125, 531029131394, [
  (2626139,67603190497,0), (3249839,461107214872,0), (4365900,531029131394,0)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (550905634125, 538441669604, [
  (1179479,428795484652,1), (1803179,271393874902,1), (4365900,538441669604,1)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (550905634125, 542900498594, [
  (1889039,507067286722,1), (4365900,542900498594,1)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (550905634125, 547723241519, [
  (3986939,247505557372,0), (4365900,547723241519,1)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (8263584511875, 1162323697, [
  (7756679,6392825921711,1), (19663679,938206896086,0), (23814000,7284875154322,0), (25617179,546258223586,1), (29767500,1830256128697,0), (37524179,121647161711,0),
  (47628000,3071426924947,0), (49431179,1493467515461,1), (53581500,1928243296822,1), (65488500,1162323697,1)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (8263584511875, 57660603997, [
  (6804000,136983549622,1), (23571119,5592374695136,0), (26973119,7678101559511,0), (29524619,1248276908261,0), (35478119,4808477350136,0), (35721000,6132865027747,0),
  (38880119,67764835136,0), (41674500,7504685381497,0), (48478500,2554000363372,1), (53338619,39768501386,0), (53581500,4859031842122,1), (65488500,57660603997,1)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (8263584511875, 123585797947, [
  (850500,6735386618572,1), (10138079,1003773618461,0), (19493579,8086846057211,0), (23814000,7407298628572,1), (36571500,7780583078572,1), (37354079,4036709774711,0),
  (47628000,3193850399197,0), (51812579,56564326586,0), (63719579,7895537776586,1), (65488500,123585797947,1)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (8263584511875, 140094253372, [
  (4860119,988533145136,1), (5710619,8066939528261,0), (6804000,3812280030247,0), (7654500,2160496338997,0), (8262119,8104267973261,1), (10813619,5985878719511,0),
  (11907000,7554456641497,0), (12757500,4465527817747,0), (13608000,1017312710872,0), (14215619,8071605583886,0), (17860500,2099837615872,0), (18711000,3681630472747,0),
  (23571119,6891093510761,0), (23814000,2034512837122,0), (26122619,461268859511,1), (28674119,5887891551386,0), (29767500,3765619473997,1), (34627619,106648632011,1),
  (35721000,3341008412122,1), (37422000,7223166692122,1), (42525000,5576049056497,1), (46534619,41323853261,1), (47628000,3569645137747,1), (52488119,2164379162636,0),
  (53581500,270743810872,1), (54432000,6882544631497,0), (55890119,7124396292011,1), (58441619,7880297303261,1), (59292119,6335832891386,1), (61843619,983867089511,0),
  (64395119,1021195534511,0), (65488500,140094253372,1)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (8263584511875, 169092924997, [
  (850500,3547317197497,0), (1701000,1176960939997,0), (3669419,3009591934886,1), (7654500,4345212709372,0), (9622919,4414074678011,1), (13024919,1829079861761,0),
  (18711000,3710629144372,0), (30618000,1783548171247,1), (33436919,331276006136,1), (36838919,3854148003011,0), (39390419,1017186183011,0), (41941919,5006663742386,0),
  (42792419,7414348444886,1), (48478500,5899009232497,0), (51297419,3826151669261,1), (54432000,803676489997,0), (55282500,5978332178122,0), (57250919,3434202996761,0),
  (60385500,3612641976247,1), (65488500,169092924997,1)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (8263584511875, 216015175372, [
  (3231900,5508255465247,1), (4933019,4114000393886,0), (5273219,7304649230261,0), (8335019,2247578143886,1), (8675219,3641795564636,1), (12757500,948585908497,0),
  (15138900,3581174492122,0), (15989400,1929390800872,0), (16840019,6922965880136,1), (17010000,3108969662872,1), (17180219,7239324451511,1), (21092400,4234422279622,0),
  (22793519,6531017207636,1), (24664500,3692226615997,0), (29767500,1685822697247,0), (34870500,7224430724122,1), (35040719,8219196132761,0), (38442719,5634201316511,1),
  (40994219,8186533743386,1), (44906400,5410268297122,1), (47798219,4453689243386,0), (51710400,2974587260872,0), (52731000,4872738689122,0), (53751719,5858171986511,1),
  (55963019,6297714426386,0), (56303219,3739782732761,0), (58514519,8131474287011,1), (58684500,6603845325997,1), (58854719,4136397460886,0), (59535000,5670634200997,1),
  (64638000,6179234264122,0), (65488500,216015175372,1)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (8263584511875, 218596894897, [
  (9940439,742024850411,0), (21847439,3550990336661,1), (22963500,3764799169897,0), (23814000,316584063022,1), (24398939,6462609046661,0), (28917000,2980901824897,0),
  (54166439,5940010816661,1), (65488500,218596894897,1)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (8263584511875, 260906086822, [
  (2653679,8064829187336,0), (12009179,6884317114211,0), (15411179,706459466711,0), (16159500,4087071699322,0), (23814000,1436752104322,0), (27318179,1359707254211,0),
  (34870500,7628607918697,0), (35721000,3102533962447,0), (39225179,5605817872961,0), (40824000,4329706591822,1), (41674500,2677922900572,1), (45178679,8088159465461,1),
  (45927000,8071883203072,1), (47730179,939762247961,1), (50281679,1695663259211,1), (56235179,3100146002336,1), (57834000,2551939398697,1), (65488500,260906086822,1)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (8263584511875, 264016790572, [
  (3504179,1132625880461,0), (9457679,1099963491086,0), (17860500,2223760153072,1), (23916179,7179833970461,1), (29767500,3889542011197,0), (29869679,1398591051086,0),
  (33271679,5999321897336,1), (35823179,1725214944836,0), (36571500,5765296372447,0), (41674500,2321747321197,0), (42525000,5699971593697,0), (47730179,3456321581711,1),
  (54432000,7006467168697,0), (65488500,264016790572,1)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (8263584511875, 383329561072, [
  (5103000,6281223871072,1), (17010000,7947005729197,1), (22963500,7522394667322,1), (23814000,1559175578572,1), (32251079,1397277642836,1), (53513579,870013357211,0),
  (56065079,6296636049086,0), (62018579,515393129711,0), (65420579,5116123975961,0), (65488500,383329561072,1)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (8263584511875, 410172465622, [
  (1117919,5428164100511,0), (5103000,918772528747,0), (10473419,4247652027386,0), (28917000,6765340226872,1), (47628000,2043291934372,0), (52147919,2222583886136,1),
  (54699419,4774916313011,0), (65488500,410172465622,1)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (8263584511875, 546776140522, [
  (850500,6440004394897,0), (2285939,4925921394161,1), (5953500,2277882777397,0), (20146439,5546506792286,1), (26099939,843122722286,0), (35455439,7926195161036,1),
  (35721000,7699839413647,0), (38006939,4011374491661,1), (47628000,2898468175522,1), (48478500,2324543333647,1), (53581500,6066719944897,0), (59269439,2765537639786,0),
  (60385500,2193893776147,1), (61820939,3521438651036,0), (65222939,4888592949161,1), (65488500,546776140522,1)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (8263584511875, 1063681947247, [
  (3231900,3840918255247,1), (4422719,6219013621511,1), (8334900,1475228053372,1), (11056500,2584816080997,0), (12587519,7344466238261,1), (15139019,4507504418261,1),
  (22283219,2168877339011,0), (22963500,1735593957247,1), (28236719,2854787515886,0), (29767500,6126352300372,0), (30788219,6844265075261,1), (32999400,4951439493997,0),
  (34870500,4479234664747,1), (35721000,2108878407247,1), (38102400,2945035575247,1), (41674500,5277130176622,1), (42695219,311787200261,1), (47628000,8086095662872,1),
  (48648719,6027705340886,0), (52050719,7394859639011,1), (52731000,4642546611622,0), (53581500,8020770884122,0), (54602219,7432188084011,1), (58004219,4847193267761,0),
  (60215519,6723880840136,0), (62767019,4605491586386,1), (63957719,6251676010886,0), (65488500,1063681947247,1)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (8263584511875, 1081724028997, [
  (850500,2663516885872,0), (11907000,2747505887122,1), (11907119,7080056419511,0), (20752319,4526790781511,0), (23814000,1179711197122,0), (26365619,3818483537636,1),
  (29767500,2551531550872,1), (31638600,2079326721622,0), (35721119,2637971464511,1), (36061319,7265765433386,0), (41674619,6557458189511,0), (44226119,3720496369511,1),
  (48478500,6093067770247,1), (50179619,6202837962011,1), (56133119,6529461855761,1), (60385500,3447414230872,1), (62256600,2975209401622,1), (65488500,1081724028997,1)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (8263584511875, 1608424767022, [
  (6028139,3786919934411,1), (9430139,5872646798786,1), (11056500,3129558900772,0), (17860500,6801744677647,0), (22963500,2280336777022,0), (29842139,6171274358786,0),
  (39197639,4990762285661,0), (40824000,6755084121397,1), (47702639,8229004889411,1), (51104639,4925437506911,1), (53656139,5681338518161,1), (58684500,6559109785147,0),
  (59535000,2033035828897,0), (65488500,1608424767022,1)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (8263584511875, 1886832752647, [
  (2626139,4894330469411,0), (5953500,4695798238897,1), (14533139,6266150823161,0), (23038139,3396526613786,0), (23814000,5936969035147,0), (34870500,7458103168897,0),
  (38347139,2901924717536,0), (40824000,3440629275772,0), (41674500,2866704433897,1), (46777500,6608881045147,0), (52805639,358924401911,0), (53581500,2736054876397,1),
  (56207639,5318941531286,1), (58759139,6074842542536,0), (62161139,7441996840661,0), (65488500,1886832752647,1)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (8263584511875, 2177052195622, [
  (5953500,2830299983122,0), (10473419,2616087910511,1), (13024919,5168420337386,1), (17860500,6292513256872,1), (24931919,5821668124886,1), (30885419,1118284054886,1),
  (42525000,4738716733747,1), (47628000,5247316796872,0), (48745919,4613159718011,1), (53581500,4104133168747,0), (54699419,4221211045511,1), (65488500,2177052195622,1)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (8263584511875, 2246775739897, [
  (3986939,3944494361036,0), (12491939,4308446699786,1), (18711000,5788311959272,1), (24398939,5680267053536,1), (24664500,4645128331147,0), (33754439,4499754980411,0),
  (41674500,6460223969272,0), (54166439,4798382540411,1), (59535000,2671386801772,0), (65488500,2246775739897,1)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (8263584511875, 2301845729872, [
  (6804000,3099741241747,1), (15649319,571116202886,0), (18711000,5843381949247,0), (19051319,1938270501011,1), (21602819,1975598946011,1), (25004819,7654188641636,0),
  (30618000,7149877524247,1), (30958319,795086872886,0), (36911819,762424483511,1), (45416819,6156384786011,1), (47628000,4653537764872,0), (48818819,1415672271011,0),
  (53581500,7821789534247,1), (54432000,4732860710497,0), (60385500,3948963365497,1), (65488500,2301845729872,1)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (8263584511875, 2346183627322, [
  (850500,3927976484197,1), (8437079,1790781667211,1), (17860500,3587354423572,1), (23746079,5607615168461,0), (32251079,6690140073461,0), (42525000,5985707014822,0),
  (48478500,7357527368572,1), (53513579,55008974711,0), (65420579,1786115611586,0), (65488500,2346183627322,1)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (8263584511875, 2473200409522, [
  (4252500,7148588145772,0), (16159500,5580793455772,1), (18785639,2609518565036,1), (21337139,6958282407536,0), (27290639,7284906301286,0), (51955139,4531933482536,0),
  (64638000,3047125251397,0), (65488500,2473200409522,1)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (8263584511875, 3214837280497, [
  (5103000,5519868759247,0), (13948319,1781179961636,0), (19901819,1389231289136,1), (52731000,6793701944872,1), (53071319,1155928507886,0), (55622819,2989688368511,0),
  (64638000,4866620971747,0), (65488500,3214837280497,1)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (8263584511875, 3493245266122, [
  (11907000,6236885973622,0), (12757500,3866529716122,1), (19901819,4582368688511,1), (34360319,602223240386,1), (35721000,7772018274247,1), (40313819,2725278549761,1),
  (41674500,4473116947372,1), (46267319,177612178511,1), (52220819,1582094921636,0), (53581500,4342467389872,1), (64127819,6546778106636,1), (65488500,3493245266122,1)
])

set_option maxRecDepth 4096 in
private def orb174 : Orbit := (8263584511875, 5247869810872, [
  (11907000,6913651668997,0), (15066119,7284597535136,1), (17860500,6489040607122,1), (38880119,3920371429511,0), (44833619,6402713022011,1), (65488500,5247869810872,1)
])

set_option maxRecDepth 4096 in
private def orb175 : Orbit := (14874452121375, 11297391058, [
  (25991399,8047810698404,1), (31230479,445312947479,1), (64740060,1239029947108,0), (73143119,13997591546954,1), (75966660,2655644434858,1), (104407380,7236031278583,1),
  (109816679,5403463654604,1), (117879300,11297391058,1)
])

set_option maxRecDepth 4096 in
private def orb176 : Orbit := (14874452121375, 17866604863, [
  (17084639,8707084955969,1), (56377739,3748934248844,0), (89812800,11350782506863,0), (106652700,13475704238488,1), (117879300,17866604863,0)
])

set_option maxRecDepth 4096 in
private def orb177 : Orbit := (14874452121375, 45614082313, [
  (63692039,10289686595819,1), (101039400,12795144472063,1), (117879300,45614082313,0)
])

set_option maxRecDepth 4096 in
private def orb178 : Orbit := (14874452121375, 187674293683, [
  (4558799,12104479458779,1), (5613300,895981537558,1), (12417419,8137958893079,1), (43851899,7146328751654,0), (51710519,3179808185954,1), (76340880,3870871961833,1),
  (87567480,5287486449583,1), (91003619,13096109600204,0), (112266000,14353819171183,1), (117879300,187674293683,0)
])

set_option maxRecDepth 4096 in
private def orb179 : Orbit := (14874452121375, 343138379383, [
  (27823619,13669910013929,0), (67116719,8711759306804,1), (101039400,13092668769133,0), (106409819,3753608599679,0), (106652700,13800976013008,1), (112266000,14509283256883,1),
  (117879300,343138379383,0)
])

set_option maxRecDepth 4096 in
private def orb180 : Orbit := (14874452121375, 493033416598, [
  (5613300,1201340660473,0), (11226600,1909647904348,1), (22453200,3326262392098,1), (28508879,13272399403124,0), (67801979,8314248695999,0), (107095079,3356097988874,1),
  (117879300,493033416598,1)
])

set_option maxRecDepth 4096 in
private def orb181 : Orbit := (14874452121375, 498632683348, [
  (11226600,1915247171098,0), (31570679,651652148624,0), (110156879,5609802855749,1), (117879300,498632683348,0)
])

set_option maxRecDepth 4096 in
private def orb182 : Orbit := (14874452121375, 533708978833, [
  (28747019,2638919017904,1), (66985380,7994545280983,0), (68040119,12555220432154,0), (72598680,8702852524858,1), (73279199,4952722681229,0), (75898739,8588699866454,0),
  (89812800,11866624880833,1), (112572299,14869024095479,0), (114511320,6058505481058,0), (117879300,533708978833,1)
])

set_option maxRecDepth 4096 in
private def orb183 : Orbit := (14874452121375, 764398768933, [
  (3367980,10114054388083,0), (5579399,1286696097779,0), (10818479,8558650468229,0), (13438019,12194627653454,1), (16839900,2889320500558,0), (28066500,4305934988308,0),
  (84165599,6244846804904,1), (87193260,4825360300483,0), (92024219,2278326239204,1), (110020680,8697439900333,1), (117879300,764398768933,1)
])

set_option maxRecDepth 4096 in
private def orb184 : Orbit := (14874452121375, 949249228573, [
  (16839900,3074170960198,0), (18643079,3696657835424,0), (22453200,3782478204073,1), (28066500,4490785447948,0), (57936179,13612959249674,1), (97229279,8654808542549,0),
  (117879300,949249228573,0)
])

set_option maxRecDepth 4096 in
private def orb185 : Orbit := (14874452121375, 1079379742933, [
  (6050819,8882039230079,1), (101039400,13828910132683,1), (117879300,1079379742933,1)
])

set_option maxRecDepth 4096 in
private def orb186 : Orbit := (14874452121375, 1255756645558, [
  (23911319,7980557283329,1), (89812800,12588672547558,0), (102497519,12938707990454,1), (117879300,1255756645558,0)
])

set_option maxRecDepth 4096 in
private def orb187 : Orbit := (14874452121375, 1297751146183, [
  (7581719,7529816309954,0), (16839900,3422672877808,1), (33679800,5547594609433,0), (117879300,1297751146183,1)
])

set_option maxRecDepth 4096 in
private def orb188 : Orbit := (14874452121375, 1342607494258, [
  (11226600,2759221982008,1), (24251519,1950644706179,1), (101039400,14092137884008,1), (102837719,6908795413304,0), (117879300,1342607494258,1)
])

set_option maxRecDepth 4096 in
private def orb189 : Orbit := (14874452121375, 1421006116483, [
  (17214120,4584778472458,1), (21466739,4441882911404,0), (29325359,475362345704,0), (36299340,12942803950183,1), (41912640,13651111194058,0), (65998919,6755686574729,0),
  (107911559,5433513052829,0), (117879300,1421006116483,0)
])

set_option maxRecDepth 4096 in
private def orb190 : Orbit := (14874452121375, 1646283282058, [
  (21534779,13967542148729,0), (24154319,2729067212579,0), (55588799,1737437071154,1), (60827879,9009391441604,0), (75966660,4290630325858,0), (87193260,5707244813608,0),
  (98794080,8162709925708,0), (115633980,10287631657333,1), (117879300,1646283282058,1)
])

set_option maxRecDepth 4096 in
private def orb191 : Orbit := (14874452121375, 1733271001723, [
  (5613300,2441578245598,1), (38714879,9215730642749,0), (117301079,14173881349874,1), (117879300,1733271001723,0)
])

set_option maxRecDepth 4096 in
private def orb192 : Orbit := (14874452121375, 2109707039008, [
  (5613300,2818014282883,1), (11494019,8261018333429,0), (50787119,3302867626304,0), (90080219,13219169040554,0), (95426100,14150930184883,0), (101039400,14859237428758,1),
  (117879300,2109707039008,0)
])

set_option maxRecDepth 4096 in
private def orb193 : Orbit := (14874452121375, 2680069088188, [
  (5613300,3388376332063,1), (11131139,2176349075069,0), (89717339,7134499782194,1), (117879300,2680069088188,0)
])

set_option maxRecDepth 4096 in
private def orb194 : Orbit := (14874452121375, 2841801390073, [
  (31910879,1893693941924,1), (117879300,2841801390073,0)
])

set_option maxRecDepth 4096 in
private def orb195 : Orbit := (14874452121375, 2945313168058, [
  (27216119,4982772079454,1), (58650599,3991141938029,1), (63889679,11263096308479,0), (64740060,4173045724108,0), (75966660,5589660211858,1), (81579960,6297967455733,0),
  (81954180,7336818080083,1), (87567480,8045125323958,0), (97943699,13907443352279,1), (103182779,6304945601354,0), (104407380,10170047055583,1), (115633980,11586661543333,1),
  (117879300,2945313168058,0)
])

set_option maxRecDepth 4096 in
private def orb196 : Orbit := (14874452121375, 3206400162688, [
  (23888639,10740427569194,0), (117879300,3206400162688,1)
])

set_option maxRecDepth 4096 in
private def orb197 : Orbit := (14874452121375, 3292467706558, [
  (11226600,4709082194308,1), (17962679,2248276840979,1), (20582219,5884254026204,1), (22453200,6125696682058,0), (52016699,4892623884779,1), (57255779,12164578255229,1),
  (59875319,926103319079,1), (75966660,5936814750358,1), (98419860,8770043725858,1), (99168419,10842404733329,0), (104407380,10517201594083,0), (117879300,3292467706558,0)
])

set_option maxRecDepth 4096 in
private def orb198 : Orbit := (14874452121375, 3305088276058, [
  (16839900,5430010007683,1), (44323319,4825370469704,1), (117879300,3305088276058,0)
])

set_option maxRecDepth 4096 in
private def orb199 : Orbit := (14874452121375, 3411022255363, [
  (5613300,4119329499238,1), (11226600,4827636743113,0), (25759739,1044488408594,0), (65052839,10960789822844,1), (104345939,6002639115719,1), (117879300,3411022255363,1)
])

set_option maxRecDepth 4096 in
private def orb200 : Orbit := (14874452121375, 3941982649558, [
  (3367980,13291638268708,0), (53547599,13456702378904,1), (58786679,5854204627979,0), (64740060,5169715205608,1), (87193260,8002944181108,0), (92840699,8498551671779,0),
  (93180780,9750102049333,0), (98079779,896053920854,1), (100699319,4532031106079,1), (117879300,3941982649558,1)
])

set_option maxRecDepth 4096 in
private def orb201 : Orbit := (14874452121375, 3957402852433, [
  (5613300,4665710096308,1), (47385119,7079075336579,0), (86678219,2120924629454,0), (117879300,3957402852433,1)
])

set_option maxRecDepth 4096 in
private def orb202 : Orbit := (14874452121375, 4091084309188, [
  (36135839,9838945622444,1), (117879300,4091084309188,1)
])

set_option maxRecDepth 4096 in
private def orb203 : Orbit := (14874452121375, 4167437569633, [
  (5613300,4875744813508,0), (36498719,1049162759429,1), (75791819,10965464173679,1), (117879300,4167437569633,1)
])

set_option maxRecDepth 4096 in
private def orb204 : Orbit := (14874452121375, 4360550058433, [
  (5613300,5068857302308,0), (16839900,6485471790058,1), (32076119,5726852416454,0), (71369219,768701709329,1), (117879300,4360550058433,0)
])

set_option maxRecDepth 4096 in
private def orb205 : Orbit := (14874452121375, 4769296531183, [
  (19828919,6628334363204,1), (28066500,8310832750558,0), (98415119,11586485070329,0), (117879300,4769296531183,1)
])

set_option maxRecDepth 4096 in
private def orb206 : Orbit := (14874452121375, 4878553334608, [
  (11226600,6295167822358,1), (16839900,7003475066233,0), (17214120,8042325690583,0), (22827420,8750632934458,0), (26059439,5343364858154,1), (31298519,12615319228604,0),
  (34054020,10167247422208,1), (39667320,10875554666083,1), (65352539,385214151029,1), (70591619,7657168521479,0), (117879300,4878553334608,0)
])

set_option maxRecDepth 4096 in
private def orb207 : Orbit := (14874452121375, 5001666101308, [
  (5613300,5709973345183,0), (11226600,6418280589058,0), (16839900,7126587832933,1), (29014319,3473147549579,1), (33679800,9251509564558,0), (68307419,13389448963829,1),
  (107600519,8431298256704,1), (117879300,5001666101308,1)
])

set_option maxRecDepth 4096 in
private def orb208 : Orbit := (14874452121375, 5004013645738, [
  (32393639,143006461844,1), (117879300,5004013645738,1)
])

set_option maxRecDepth 4096 in
private def orb209 : Orbit := (14874452121375, 5375594022598, [
  (28066500,8917130241973,0), (65760779,5159061882374,0), (105053879,200911175249,0), (117879300,5375594022598,0)
])

set_option maxRecDepth 4096 in
private def orb210 : Orbit := (14874452121375, 6027908598973, [
  (16839900,8152830330598,0), (108115679,2454616042124,1), (117879300,6027908598973,0)
])

set_option maxRecDepth 4096 in
private def orb211 : Orbit := (14874452121375, 6135517618183, [
  (59632319,6177593389829,0), (117879300,6135517618183,0)
])

set_option maxRecDepth 4096 in
private def orb212 : Orbit := (14874452121375, 6426227400238, [
  (102815039,7354862035844,0), (117879300,6426227400238,0)
])

set_option maxRecDepth 4096 in
private def orb213 : Orbit := (14874452121375, 6426679489183, [
  (100966619,4374629496329,0), (117879300,6426679489183,1)
])

set_option maxRecDepth 4096 in
private def orb214 : Orbit := (14874452121375, 6431055804973, [
  (92806679,1102393121999,1), (117879300,6431055804973,0)
])

set_option maxRecDepth 4096 in
private def orb215 : Orbit := (14874452121375, 6534443154808, [
  (95902499,10752256538654,1), (103761119,6785735972954,1), (110020680,14467484286208,1), (117879300,6534443154808,1)
])

set_option maxRecDepth 4096 in
private def orb216 : Orbit := (14874452121375, 6789408876973, [
  (22453200,9622637852473,1), (53003279,11469435509624,1), (92296379,6511284802499,1), (117879300,6789408876973,0)
])

set_option maxRecDepth 4096 in
private def orb217 : Orbit := (14874452121375, 7548109521598, [
  (22453200,10381338497098,1), (35653079,6962025775874,1), (114239279,11920176482999,1), (117879300,7548109521598,0)
])

set_option maxRecDepth 4096 in
private def orb218 : Orbit := (14874452121375, 7618100355973, [
  (34632479,2905357015499,0), (117879300,7618100355973,0)
])

set_option maxRecDepth 4096 in
private def orb219 : Orbit := (14874452121375, 7674615029188, [
  (22453200,10507844004688,0), (31032839,4430053941944,0), (109619039,9388204649069,0), (117879300,7674615029188,1)
])

set_option maxRecDepth 4096 in
private def orb220 : Orbit := (14874452121375, 7833547697698, [
  (50281679,10457772436049,0), (117879300,7833547697698,0)
])

set_option maxRecDepth 4096 in
private def orb221 : Orbit := (14874452121375, 8488786335598, [
  (5613300,9197093579473,0), (11226600,9905400823348,1), (39225179,3806838962249,1), (78518279,13723140376499,1), (117811379,8764989669374,1), (117879300,8488786335598,0)
])

set_option maxRecDepth 4096 in
private def orb222 : Orbit := (14874452121375, 8536255674823, [
  (2313479,13162218276299,0), (16839900,10661177406448,0), (22453200,11369484650323,1), (80899679,3245916862049,1), (117879300,8536255674823,1)
])

set_option maxRecDepth 4096 in
private def orb223 : Orbit := (14874452121375, 8926814307133, [
  (6391019,2852126652929,1), (11226600,10343428794883,1), (16839900,11051736038758,1), (45684119,12768428067179,0), (117879300,8926814307133,0)
])

set_option maxRecDepth 4096 in
private def orb224 : Orbit := (14874452121375, 9262007152813, [
  (16839900,11386928884438,0), (34604939,1274867128319,1), (117879300,9262007152813,0)
])

set_option maxRecDepth 4096 in
private def orb225 : Orbit := (14874452121375, 9295851609613, [
  (11226600,10712466097363,0), (16839900,11420773341238,0), (21677339,9608566902719,1), (100263539,14566717609844,0), (117879300,9295851609613,1)
])

set_option maxRecDepth 4096 in
private def orb226 : Orbit := (14874452121375, 9681952159063, [
  (28481339,6683758808819,1), (117879300,9681952159063,0)
])

set_option maxRecDepth 4096 in
private def orb227 : Orbit := (14874452121375, 9776493259948, [
  (51812579,4147398808799,1), (117879300,9776493259948,0)
])

set_option maxRecDepth 4096 in
private def orb228 : Orbit := (14874452121375, 9830581584238, [
  (78320639,9157825929344,1), (117879300,9830581584238,0)
])

set_option maxRecDepth 4096 in
private def orb229 : Orbit := (14874452121375, 9883774618363, [
  (11226600,11300389106113,1), (16839900,12008696349988,1), (68114639,13214494689719,0), (107407739,8256343982594,0), (117879300,9883774618363,1)
])

set_option maxRecDepth 4096 in
private def orb230 : Orbit := (14874452121375, 10161452625508, [
  (11226600,11578067113258,1), (13535219,11416205147054,0), (92121419,1499903732804,0), (117879300,10161452625508,1)
])

set_option maxRecDepth 4096 in
private def orb231 : Orbit := (14874452121375, 10337829528133, [
  (109981919,598421786054,0), (117879300,10337829528133,0)
])

set_option maxRecDepth 4096 in
private def orb232 : Orbit := (14874452121375, 10387459769563, [
  (11226600,11804074257313,1), (21337139,12994132436069,0), (60630239,8035981728944,1), (117879300,10387459769563,1)
])

set_option maxRecDepth 4096 in
private def orb233 : Orbit := (14874452121375, 10469350082683, [
  (28066500,14010886302058,1), (32586419,317960735954,1), (71879519,10234262150204,1), (117879300,10469350082683,0)
])

set_option maxRecDepth 4096 in
private def orb234 : Orbit := (14874452121375, 11445721185313, [
  (5613300,12154028429188,1), (49913939,2627090048444,1), (89207039,12543391462694,1), (117879300,11445721185313,1)
])

set_option maxRecDepth 4096 in
private def orb235 : Orbit := (14874452121375, 11591550977113, [
  (11226600,13008165464863,1), (58929239,1495229381969,1), (98222339,11411530796219,1), (117879300,11591550977113,0)
])

set_option maxRecDepth 4096 in
private def orb236 : Orbit := (14874452121375, 12291459320863, [
  (5613300,12999766564738,0), (9430139,10510048849469,0), (48723239,5551898142344,1), (117879300,12291459320863,0)
])

set_option maxRecDepth 4096 in
private def orb237 : Orbit := (14874452121375, 12562774901938, [
  (11226600,13979389389688,1), (32053439,3528571995194,1), (71346539,13444873409444,1), (117879300,12562774901938,0)
])

set_option maxRecDepth 4096 in
private def orb238 : Orbit := (14874452121375, 12654516369448, [
  (93146879,2344434915299,1), (117879300,12654516369448,0)
])

set_option maxRecDepth 4096 in
private def orb239 : Orbit := (14874452121375, 13536400882573, [
  (103863179,7753326595799,0), (117879300,13536400882573,0)
])

set_option maxRecDepth 4096 in
private def orb240 : Orbit := (14874452121375, 13707178518448, [
  (79368779,9556290489299,1), (117879300,13707178518448,0)
])

set_option maxRecDepth 4096 in
private def orb241 : Orbit := (14874452121375, 14474278063198, [
  (27318179,5950362702299,1), (117879300,14474278063198,0)
])

set_option maxRecDepth 4096 in
private def orb242 : Orbit := (14874452121375, 14512082890258, [
  (34967819,7359536386679,0), (117879300,14512082890258,0)
])

set_option maxRecDepth 4096 in
private def orb243 : Orbit := (14874452121375, 14832631135198, [
  (105394079,1442952968549,0), (117879300,14832631135198,0)
])

set_option maxRecDepth 4096 in
private def orb244 : Orbit := (24350029028325, 196225970002, [
  (106920,21564618790777,1), (249480,17589103847377,1), (498960,10631952696427,0), (521759,16517860529201,1), (748440,3674801545477,1), (771239,13039284953726,0),
  (855360,693165337927,1), (997920,21067679422852,0), (1354320,11128892064352,0), (1496880,7153377120952,0), (1603800,4171740913402,1), (1746360,196225970002,1)
])

set_option maxRecDepth 4096 in
private def orb245 : Orbit := (24350029028325, 539958734377, [
  (119,9381968340776,1), (249480,17932836611752,1), (356400,14951200404202,0), (855360,1036898102302,1), (997920,21411412187227,1), (1104840,18429775979677,0),
  (1247400,14454261036277,0), (1354320,11472624828727,1), (1496880,7497109885327,1), (1496999,12860543916251,0), (1603800,4515473677777,0), (1746360,539958734377,0)
])

set_option maxRecDepth 4096 in
private def orb246 : Orbit := (24350029028325, 569421542752, [
  (142560,20943935627677,1), (392040,13986784476727,1), (641520,7029633325777,1), (748440,4047997118227,0), (1140480,17465360052202,1), (1247400,14483723844652,0),
  (1389960,10508208901252,0), (1480799,24313719625226,1), (1639440,3551057750302,1), (1730279,20835144049751,0), (1746360,569421542752,0)
])

set_option maxRecDepth 4096 in
private def orb247 : Orbit := (24350029028325, 622454597827, [
  (106920,21990847418602,1), (249480,18015332475202,0), (605880,8076545116702,0), (855360,1119393965752,1), (997920,21493908050677,1), (1104840,18512271843127,0),
  (1247400,14536756899727,0), (1354320,11555120692177,0), (1451639,252426118976,1), (1496880,7579605748777,0), (1603800,4597969541227,1), (1701119,21123879571826,1),
  (1746360,622454597827,0)
])

set_option maxRecDepth 4096 in
private def orb248 : Orbit := (24350029028325, 1062432536227, [
  (45479,15940389485051,0), (106920,22430825357002,1), (294959,12461813909576,1), (356400,15473674206052,0), (498960,11498159262652,1), (605880,8516523055102,0),
  (855360,1559371904152,0), (997920,21933885989077,0), (1247400,14976734838127,0), (1354320,11995098630577,0), (1496880,8019583687177,1), (1603800,5037947479627,0),
  (1746360,1062432536227,1)
])

set_option maxRecDepth 4096 in
private def orb249 : Orbit := (24350029028325, 1158677710252, [
  (249480,18551555587627,1), (356400,15569919380077,0), (605880,8612768229127,1), (855360,1655617078177,0), (997920,22030131163102,1), (1104840,19048494955552,0),
  (1156799,19405215749951,1), (1247400,15072980012152,1), (1354320,12091343804602,0), (1406279,15926640174476,1), (1496880,8115828861202,1), (1603800,5134192653652,1),
  (1746360,1158677710252,0)
])

set_option maxRecDepth 4096 in
private def orb250 : Orbit := (24350029028325, 1419914611177, [
  (106920,22788307431952,1), (249480,18812792488552,0), (431039,10358169391601,0), (498960,11855641337602,1), (605880,8874005130052,1), (680519,6879593816126,1),
  (748440,4898490186652,0), (997920,22291368064027,1), (1104840,19309731856477,1), (1247400,15334216913077,0), (1354320,12352580705527,0), (1496880,8377065762127,1),
  (1603800,5395429554577,1), (1746360,1419914611177,1)
])

set_option maxRecDepth 4096 in
private def orb251 : Orbit := (24350029028325, 2079881518777, [
  (68159,12186827698076,0), (106920,23448274339552,0), (317639,8708252122601,1), (498960,12515608245202,0), (605880,9533972037652,1), (855360,2576820886702,0),
  (997920,22951334971627,0), (1247400,15994183820677,1), (1354320,13012547613127,0), (1496880,9037032669727,1), (1746360,2079881518777,1)
])

set_option maxRecDepth 4096 in
private def orb252 : Orbit := (24350029028325, 2863592221552, [
  (106920,24231985042327,1), (249480,20256470098927,1), (356400,17274833891377,1), (498960,13299318947977,0), (748440,6342167797027,1), (1104840,20753409466852,1),
  (1354320,13796258315902,0), (1383599,18923989879826,0), (1496880,9820743372502,0), (1603800,6839107164952,1), (1633079,15445414304351,1), (1746360,2863592221552,1)
])

set_option maxRecDepth 4096 in
private def orb253 : Orbit := (24350029028325, 2904840153277, [
  (106920,24273232974052,0), (249480,20297718030652,0), (356400,17316081823102,1), (605880,10358930672152,0), (748440,6383415728752,0), (855360,3401779521202,0),
  (997920,23776293606127,0), (1104840,20794657398577,1), (1247400,16819142455177,1), (1354320,13837506247627,0), (1360919,5738401038401,1), (1496880,9861991304227,1),
  (1603800,6880355096677,1), (1610399,2259825462926,0), (1746360,2904840153277,1)
])

set_option maxRecDepth 4096 in
private def orb254 : Orbit := (24350029028325, 7084630568077, [
  (226919,19790196446051,1), (356400,21495872237902,0), (476399,16311620870576,1), (605880,14538721086952,1), (1247400,20998932869977,1), (1354320,18017296662427,1),
  (1496880,14041781719027,1), (1603800,11060145511477,0), (1746360,7084630568077,0)
])

set_option maxRecDepth 4096 in
private def orb255 : Orbit := (193367877577875, 1436677061507, [
  (7110180,28446793294607,0), (12990899,153538179517066,0), (16839900,167180572128257,1), (25660919,13313582579641,0), (32076119,118547801669641,0), (34267860,133067146106582,0),
  (39132839,79611140606341,1), (40789980,166566705850232,0), (46617120,190156709962907,1), (50519700,111932607106007,1), (59340719,179057477646391,1), (63510599,15418266961441,0),
  (65755919,90923819158516,1), (74469780,111318740827982,1), (78051600,177265518124382,1), (80296920,134908744940657,1), (80350499,98290214494816,1), (82595819,173795766691891,0),
  (94891500,149641535613257,0), (99756479,184582274148616,0), (106492439,24363175584091,1), (108149580,56070775805732,1), (109860419,40937565090766,1), (111731400,122017553102132,0),
  (114030299,70666231983691,0), (117879300,1436677061507,0)
])

set_option maxRecDepth 4096 in
private def orb256 : Orbit := (193367877577875, 1635221727827, [
  (4456739,133537230734251,0), (14220360,55655454194027,1), (71816339,78289265712001,1), (93146879,118804440061651,1), (98419860,110903419216277,1), (117879300,1635221727827,0)
])

set_option maxRecDepth 4096 in
private def orb257 : Orbit := (193367877577875, 1696296396482, [
  (2323199,164273733646366,0), (5827140,25286300509157,0), (10317780,133940631719582,0), (16839900,167440191463232,1), (18842339,125863243678516,0), (19163099,53777803601866,0),
  (33436919,133229639014816,0), (39506940,163406213064782,0), (43997580,78692666697332,0), (50276819,22733708970316,0), (56346840,135782230553657,0), (59578859,59302600104091,0),
  (67116719,105605656503691,1), (67359600,84568243929857,1), (69682799,109025768624116,1), (76418759,142174547637466,1), (77089320,29934145185632,0), (77677380,23444701675082,1),
  (83956619,188477604037066,1), (84199500,56944261418732,0), (86522699,191897716157491,0), (94517280,189188596741832,1), (110098559,114550565126341,1), (117879300,1696296396482,1)
])

set_option maxRecDepth 4096 in
private def orb258 : Orbit := (193367877577875, 1717717591277, [
  (14730779,124693188902626,0), (36299340,58193415169577,1), (86581019,27088450696651,0), (98930279,152317171413751,0), (101039400,29341700102402,1), (117879300,1717717591277,0)
])

set_option maxRecDepth 4096 in
private def orb259 : Orbit := (193367877577875, 7870060357847, [
  (5239080,37949507981072,0), (13818719,20055990296686,0), (16839900,173613955424597,1), (21677339,187641484197511,1), (81178319,158175902852311,0), (84199500,63118025380097,0),
  (89036939,132393519175261,0), (89438580,93197473003322,1), (105876839,21897589130761,1), (117879300,7870060357847,0)
])

set_option maxRecDepth 4096 in
private def orb260 : Orbit := (193367877577875, 8525174567597, [
  (244739,48102157520761,1), (16839900,174269069634347,0), (33679800,146645087123222,1), (33924539,20478175009636,1), (38918880,176724534746447,1), (55758780,149100552235322,0),
  (67604339,186222070076386,0), (76585619,101508523708936,0), (110265419,73884541197811,1), (117879300,8525174567597,0)
])

set_option maxRecDepth 4096 in
private def orb261 : Orbit := (193367877577875, 8705602495277, [
  (2619540,120429265095827,1), (54432119,94019285792776,0), (67359600,91577550028652,0), (100461179,191624023998751,1), (117301079,81128093954251,1), (117879300,8705602495277,0)
])

set_option maxRecDepth 4096 in
private def orb262 : Orbit := (193367877577875, 9557666913482, [
  (7834439,34823165799766,1), (12004319,64551832692691,1), (14249639,140057384889766,1), (16839900,175301561980232,1), (20421720,47880461698757,0), (24674339,117695113333141,1),
  (43409520,93043480724882,1), (45684119,36927850181566,1), (47929439,112433402378641,1), (54986159,73496741315341,0), (60249420,65419498213757,1), (70941420,158376391743257,1),
  (77677380,31306072192082,0), (81929999,12723979790866,0), (84199500,64805631935732,1), (106866540,60771653537282,1), (113043719,175047762737191,0), (117879300,9557666913482,0)
])

set_option maxRecDepth 4096 in
private def orb263 : Orbit := (193367877577875, 10234202318027, [
  (2619540,121957864918577,1), (5545379,174700240246876,0), (10036019,132343467063151,0), (19459440,94333882407452,1), (22385279,64204310202376,1), (26875919,21847537018651,0),
  (36299340,66709899896327,1), (43715819,104719484552026,1), (50519700,120730132362527,0), (69979140,11461934874077,0), (94235519,159967449574276,1), (101039400,37858184829152,0),
  (106584779,91828292713501,0), (117879300,10234202318027,0)
])

set_option maxRecDepth 4096 in
private def orb264 : Orbit := (193367877577875, 10343388019652, [
  (850619,31019135955151,1), (33679800,148463300575277,0), (46879679,128623874161126,0), (86819040,177315015642452,1), (114239279,73375909138876,0), (117879300,10343388019652,1)
])

set_option maxRecDepth 4096 in
private def orb265 : Orbit := (193367877577875, 13486965686882, [
  (24766679,132282323070241,0), (34870619,182005491590266,1), (41285819,93871833102391,0), (50519700,123982895731382,1), (51710519,71509561545766,0), (58446479,104658340559116,0),
  (67359600,96358913220257,1), (68550419,154381509079141,0), (74965619,66247850591266,0), (89560199,73614245927566,0), (90347400,141521932246382,1), (90935460,135032488735832,1),
  (97457580,168532048479482,0), (107187300,113897949735257,0), (107775360,107408506224707,1), (117879300,13486965686882,1)
])

set_option maxRecDepth 4096 in
private def orb266 : Orbit := (193367877577875, 13494244733657, [
  (14594580,28227035406257,0), (20742480,101014036943507,0), (21330540,94524593432957,1), (38748899,178293177735016,1), (45164099,90159519247141,1), (45484859,18074079170491,1),
  (52220819,51222858183841,0), (54422280,45766071921257,0), (85900619,23598875672716,0), (88102080,183885984476882,1), (95683799,145407484269391,0), (96004559,73322044192741,1),
  (101039400,41118227244782,1), (105530040,149772558455207,1), (112523699,34911554224891,1), (117879300,13494244733657,0)
])

set_option maxRecDepth 4096 in
private def orb267 : Orbit := (193367877577875, 18688017918257, [
  (2391239,178751757681841,1), (9929099,31686936503566,1), (12174419,107192488700641,1), (12495179,35107048623991,0), (17427960,177942469474457,1), (26768999,114558884036941,0),
  (29014319,190064436234016,0), (33679800,156807930473882,1), (34267860,150318486963332,0), (46174979,7483066112866,0), (50519700,129183947962757,1), (56278919,57206234632891,1),
  (57629880,156194064195857,1), (63457020,179784068308532,1), (67359600,101559965451632,0), (79534019,51944523678391,1), (94891500,166892876470007,1), (96373919,134816471211766,0),
  (101039400,46312000429382,1), (103430639,95879810148466,0), (108149580,73322116662482,0), (113213819,24320541167266,1), (113976720,96912120775157,0), (117879300,18688017918257,1)
])

set_option maxRecDepth 4096 in
private def orb268 : Orbit := (193367877577875, 21480329585402, [
  (19323479,27627100158001,0), (69843179,82875065180251,0), (74333819,40518291996526,1), (84199500,76728294607652,0), (86819040,188451957208202,1), (117879300,21480329585402,0)
])

set_option maxRecDepth 4096 in
private def orb269 : Orbit := (193367877577875, 22572186601652, [
  (2619540,134295849202202,0), (11668979,50883654604126,0), (16159619,8526881420401,1), (16839900,188316081668402,1), (28508879,133755602137501,0), (32999519,91398828953776,0),
  (33679800,160692099157277,0), (36299340,79047884179952,0), (67359600,105444134135027,1), (79028579,189003567159751,0), (83519219,146646793976026,1), (86819040,189543814224452,0),
  (112708379,161379584648626,1), (117879300,22572186601652,0)
])

set_option maxRecDepth 4096 in
private def orb270 : Orbit := (193367877577875, 23209438261697, [
  (36135839,106640251685311,1), (78960420,48377955660722,1), (111354059,25609902986011,0), (117879300,23209438261697,1)
])

set_option maxRecDepth 4096 in
private def orb271 : Orbit := (193367877577875, 27244364091632, [
  (2415539,29931646366966,0), (6147900,100031365628882,1), (29038619,41244324919141,0), (36095339,2307663855841,1), (69604920,67759538441282,1), (73143119,184625948429266,0),
  (74095560,176413869651707,1), (77312999,20986737744316,0), (86444820,40135555930157,1), (90347400,155279330651132,1), (96398219,179364237474766,0), (97457580,182289446884232,1),
  (110992799,186730632811066,1), (113558879,190150744931491,1), (114297480,154665464373107,1), (117879300,27244364091632,0)
])

set_option maxRecDepth 4096 in
private def orb272 : Orbit := (193367877577875, 27523486650347, [
  (5239080,57602934273572,0), (72598680,140474881806947,1), (78116519,180449785983811,0), (94956419,69953855939311,1), (102815039,44171472262261,1), (117879300,27523486650347,1)
])

set_option maxRecDepth 4096 in
private def orb273 : Orbit := (193367877577875, 31837442606657, [
  (767999,10781514165766,1), (14594580,46570233279257,1), (17928659,21568021622491,0), (20742480,119357234816507,1), (28032599,71291190142516,1), (38170440,85243808794832,0),
  (41504519,137588748169216,1), (51608459,187311916689241,1), (55010340,57619826283707,1), (61712399,43667207631391,0), (71262180,36485287283132,1), (95392199,16043225120266,1),
  (98794080,101818198301507,0), (101807399,121277444210266,1), (115633980,74194215790382,1), (117879300,31837442606657,0)
])

set_option maxRecDepth 4096 in
private def orb274 : Orbit := (193367877577875, 40189028038847, [
  (5239080,70268475662072,1), (39844019,48116715614311,1), (47702639,22334331937261,0), (81382439,188078227004011,1), (89438580,125516440684322,0), (101039400,67813010549972,0),
  (107203619,186236628169936,1), (117879300,40189028038847,1)
])

set_option maxRecDepth 4096 in
private def orb275 : Orbit := (193367877577875, 43403847932132, [
  (272279,28228349421616,0), (16791419,183185737031641,1), (17112179,111100296954991,0), (22987800,88566866958257,0), (27216119,160823465475016,1), (31385999,190552132367941,1),
  (33952079,604366910491,1), (35925120,139166987304032,0), (40415760,54453440936582,1), (57527939,116625093457216,0), (67311119,45065824476016,0), (67631879,166348261977241,0),
  (69604920,83919022281782,0), (74095560,192573353492207,1), (74367839,6129163412716,0), (86444820,56295039770657,0), (90935460,164949370981082,1), (107187300,143814831980507,0),
  (107775360,137325388469957,1), (108047639,171873058479466,1), (114297480,170824948213607,0), (117879300,43403847932132,1)
])

set_option maxRecDepth 4096 in
private def orb276 : Orbit := (193367877577875, 49458559039577, [
  (27318179,116074797521026,1), (90187139,103183605682501,0), (115259760,131102774016902,0), (117879300,49458559039577,0)
])

set_option maxRecDepth 4096 in
private def orb277 : Orbit := (193367877577875, 49741563756572, [
  (1129259,112849278584386,1), (10110539,28135732216936,1), (11600820,185406011200097,1), (34809059,85225296073261,0), (43790339,511749705811,1), (45280620,130158046177847,1),
  (62120520,102534063666722,0), (101039400,77365546267697,1), (102168659,29977331051011,0), (117879300,49741563756572,0)
])

set_option maxRecDepth 4096 in
private def orb278 : Orbit := (193367877577875, 49847190813107, [
  (3241739,178729920541516,1), (5827140,73437194925782,0), (9729720,188580969646757,1), (16713659,51659600990341,0), (20421720,88169985598382,1), (41091419,180834604923316,1),
  (60837480,99219578602832,0), (74771219,153210622412191,1), (77337299,156630734532616,1), (77677380,71595596091707,0), (84073259,189779513545966,1), (84199500,105095155835357,0),
  (90026640,128685159948032,0), (101039400,77471173324232,0), (108451019,125586639901066,0), (110696339,7724314520266,1), (111017099,129006752021491,1), (117879300,49847190813107,1)
])

set_option maxRecDepth 4096 in
private def orb279 : Orbit := (193367877577875, 62135354065472, [
  (50519700,172631284109972,1), (53826239,138726289869511,1), (70666139,28230359825011,1), (87506039,111102307358386,1), (89438580,147462766710947,0), (101039400,89759336576597,0),
  (113327219,109260708524311,0), (117879300,62135354065472,0)
])

set_option maxRecDepth 4096 in
private def orb280 : Orbit := (193367877577875, 63663953888222, [
  (18411419,92336924772436,0), (43109939,149426488628761,1), (50519700,174159883932722,0), (59949839,38930558584261,1), (68931119,147584889794686,0), (72598680,176615349044822,0),
  (106278480,121367384022572,0), (117879300,63663953888222,1)
])

set_option maxRecDepth 4096 in
private def orb281 : Orbit := (193367877577875, 101669151153257, [
  (19828919,33492140103766,1), (47093519,94001816080516,1), (53508719,5868157592641,1), (61211700,111754097149382,1), (70669379,16654665049366,1), (84787560,150427672664957,0),
  (101039400,129293133664382,0), (117879300,101669151153257,1)
])

set_option maxRecDepth 4096 in
private def orb282 : Orbit := (193367877577875, 104116043165822, [
  (33074039,20820290208061,1), (49913939,103692237741436,1), (67359600,186987990699197,0), (117879300,104116043165822,0)
])

set_option maxRecDepth 4096 in
private def orb283 : Orbit := (193367877577875, 107737033869152, [
  (20854379,140197558533376,1), (101039400,135361016380277,1), (105053879,167821541044501,1), (117879300,107737033869152,0)
])

set_option maxRecDepth 4096 in
private def orb284 : Orbit := (193367877577875, 120184203854402, [
  (22283219,32438550076276,0), (34632479,157667270793376,1), (36299340,176659901432702,1), (117879300,120184203854402,1)
])

set_option maxRecDepth 4096 in
private def orb285 : Orbit := (193367877577875, 181354886602577, [
  (79368779,88123257905026,1), (117879300,181354886602577,1)
])

set_option maxRecDepth 4096 in
private def orb286 : Orbit := (193367877577875, 191246233062572, [
  (28481339,57834243058936,0), (117879300,191246233062572,1)
])

set_option maxRecDepth 4096 in
private def orb287 : Orbit := (193367877577875, 191957153297597, [
  (78320639,108263479116136,1), (117879300,191957153297597,1)
])

set_option maxRecDepth 4096 in
private def orb288 : Orbit := (223116781820625, 395940501389, [
  (91683900,152445895519889,0), (141597839,43172911362682,0), (171392879,178259470038982,0), (196465500,198721968786389,1), (233887619,83157417428032,1), (301247219,66158043575032,0),
  (312473819,212069335813282,0), (340807619,49091211889282,1), (505464419,32327940450907,1), (667982700,183847516665014,0), (673863419,212946287639032,0), (761805119,165961907128657,0),
  (1014403619,102214255179907,0), (1160082119,72532808769907,0), (1178793000,74768201108264,0), (1236191339,213166649892682,1), (1238668319,201444727155157,1), (1347459419,42952549109032,1),
  (1441869779,31167665727607,0), (1571724000,25186694037014,1), (1581079619,189403504009282,0), (1600057919,202321678980907,0), (1650310200,59893748986889,0), (1768189500,395940501389,0)
])

set_option maxRecDepth 4096 in
private def orb289 : Orbit := (223116781820625, 9580604393639, [
  (437519,81965440189657,1), (60045419,197959183603282,1), (88379219,34981059679282,0), (104781600,55856677660139,1), (141767939,188431889024557,0), (210998639,47006542664182,1),
  (339961979,57903231247732,0), (421435019,198836135429032,1), (576298800,40982225538764,1), (884594639,100129585954807,1), (890813819,62672500023157,1), (1087109100,155019691802639,0),
  (1407237419,81088488363907,0), (1434555479,4780187957107,1), (1480040100,105438184731389,0), (1558190639,153252629245432,1), (1558626300,140145239681264,1), (1571724000,34371357929264,0),
  (1603970219,98728711628032,1), (1610438879,133928208756982,1), (1676505600,80647431195764,0), (1749648719,69047265218032,0), (1768189500,9580604393639,0)
])

set_option maxRecDepth 4096 in
private def orb290 : Orbit := (223116781820625, 12644336517014, [
  (43545719,198902660050657,0), (83106119,181835828364907,1), (89574779,217035325493857,0), (136494839,112169875889557,1), (228784619,152154381954907,0), (334688879,204757999933357,0),
  (471517200,220886666216264,0), (626723039,87615224768557,0), (810090839,165292919180182,0), (982327500,111807350659514,1), (1089757919,175697165584657,1), (1323378119,99031338664282,0),
  (1342356419,111949513635907,0), (1375258500,62225843588264,1), (1401964319,4826475228907,0), (1453844700,96932898538139,1), (1466942400,214275798606764,1), (1571724000,37435090052639,1),
  (1663407900,189485045071139,1), (1681880879,87887304693982,1), (1682896619,1217481176782,0), (1763353919,5703427054657,0), (1768189500,12644336517014,0)
])

set_option maxRecDepth 4096 in
private def orb291 : Orbit := (223116781820625, 13153869791264, [
  (13097700,130496769859889,0), (70591619,175870076274532,0), (117879300,176772843126389,1), (209563200,105706016324264,0), (227764019,210577131224407,1), (266308679,57063341235232,0),
  (314344800,151982089590764,1), (431981219,176747028100282,1), (480362519,146829479275657,0), (491589119,69623989693282,0), (688321919,87264212957407,1), (694790579,122463710086357,0),
  (741710639,17598260482057,1), (785862000,137107637469389,0), (810941339,99289695942307,1), (852978719,70500941519032,1), (1063539839,35542043993557,1), (1105577219,6753289570282,1),
  (1162708139,134468955721432,0), (1192503179,46438732577107,1), (1296672300,28028321912639,0), (1322357519,157454087933782,0), (1484537339,152412739232932,1), (1526574719,123623984809657,1),
  (1574956019,93706435985032,0), (1586182619,16500946402657,0), (1689603300,201563596662014,1), (1768189500,13153869791264,1)
])

set_option maxRecDepth 4096 in
private def orb292 : Orbit := (223116781820625, 16269861737639, [
  (10376219,121926740405032,0), (21602819,44721250822657,0), (91683900,168319816756139,1), (178775219,79428305772532,0), (196465500,214595890022639,1), (274201319,204090380694532,1),
  (301519379,127782080287732,0), (469918379,85283645655232,1), (616612619,192049157548657,1), (667982700,199721437901264,0), (683972219,175049783695657,1), (695198819,97844294113282,1),
  (891931619,115484517377407,1), (945320339,45818564902057,1), (1056588419,98721245939032,0), (1144530119,51736865428657,0), (1178793000,90642122344514,1), (1525967219,185674392353782,0),
  (1571724000,41060615273264,1), (1768189500,16269861737639,1)
])

set_option maxRecDepth 4096 in
private def orb293 : Orbit := (223116781820625, 16367848905764, [
  (16914539,14376815678557,1), (39973619,195786668104282,1), (69162779,218169177010732,1), (78586200,51074903855639,0), (91683900,168417803924264,1), (116082839,113303727406432,1),
  (118559819,101581804668907,1), (145877879,25273504262107,1), (146893619,161720462565532,1), (196465500,214693877190764,0), (227350919,166206408443407,0), (288149400,143627050388639,0),
  (368681339,49556075457682,1), (392931000,189903123655139,1), (528330719,72541207670032,0), (567891119,55474375984282,1), (690510539,67499858969182,1), (696729719,30042773037532,0),
  (742758779,48175438480732,0), (792155819,154704847959532,1), (819473879,78396547552732,1), (864448200,175028671533764,1), (900946919,219329451734032,0), (1241487119,108597419274907,0),
  (1375258500,65949355977014,1), (1409886119,66098984642407,1), (1416354779,101298481771357,0), (1493069879,131519590843357,1), (1662484619,2351332693657,1), (1668953279,37550829822607,1),
  (1768189500,16367848905764,1)
])

set_option maxRecDepth 4096 in
private def orb294 : Orbit := (223116781820625, 20163218551139, [
  (12077219,7525321802407,0), (117981479,60128939780857,1), (241616639,208601381069182,1), (247835819,171144295137532,0), (293864879,189276960580732,1), (410015639,166102946436682,0),
  (576298800,51564839696264,1), (792593219,26582159554282,0), (960992219,207200506742407,0), (1014380939,137534554267057,1), (1044175979,49504331122732,0), (1087109100,165602305960139,0),
  (1435378439,31288467685807,1), (1480040100,116020798888889,0), (1558626300,150727853838764,1), (1571724000,44953972086764,0), (1757207639,49232251197307,1), (1768189500,20163218551139,1)
])

set_option maxRecDepth 4096 in
private def orb295 : Orbit := (223116781820625, 21045103064264, [
  (19636139,133221252447307,1), (104781600,67321176330764,0), (371402939,168400512226432,1), (373879919,156678589488907,1), (440633639,26975165866057,1), (482671019,221303193263407,0),
  (577081379,209518309881982,0), (624001439,104652860277682,1), (716291219,144637366343032,0), (735269519,157555541314657,1), (903668519,115057106682157,0), (991610219,68072726171782,1),
  (1087109100,166484190473264,0), (1204648319,21391905908782,0), (1215874919,167303198147032,0), (1373047319,202010253096907,0), (1480040100,116902683402014,0), (1558626300,151609738351889,1),
  (1571724000,45835856599889,0), (1676505600,92111929866389,0), (1768189500,21045103064264,0)
])

set_option maxRecDepth 4096 in
private def orb296 : Orbit := (223116781820625, 27316281824264, [
  (104781600,73592355090764,0), (545097719,205646710219282,0), (551566379,17729425527607,0), (667717139,217672193204182,1), (690776219,175965263809282,0), (772764300,33927149433764,0),
  (943374719,112217611860532,0), (1111773719,69719177228032,1), (1179133319,52719803375032,1), (1217677979,122322795206482,0), (1283574600,147964615697639,0), (1442958419,134883443664532,1),
  (1470276479,58575143257732,1), (1600130819,169590498614407,0), (1639691219,152523666928657,1), (1676505600,98383108626389,0), (1755091800,133090163576264,1), (1768189500,27316281824264,0)
])

set_option maxRecDepth 4096 in
private def orb297 : Orbit := (223116781820625, 33391486248014, [
  (157269719,39642449248657,1), (279889139,51667932233557,1), (409868219,199011579120532,1), (463256939,129345626645182,1), (532487639,211037062105432,0), (576298800,64793107393139,0),
  (662466719,135263927171782,1), (791305319,109832324225032,0), (837334379,127964989668232,1), (953485139,104790975524182,1), (1043903819,46084672276282,0), (1082448479,115687664107732,0),
  (1087109100,178830573657014,0), (1229142719,222453176001157,0), (1305251939,139970235303307,0), (1307728919,128248312565782,1), (1480040100,129249066585764,1), (1558626300,163956121535639,1),
  (1571724000,58182239783639,1), (1676505600,104458313050139,1), (1728726419,22002225984532,0), (1768189500,33391486248014,0)
])

set_option maxRecDepth 4096 in
private def orb298 : Orbit := (223116781820625, 35155255274264, [
  (49090979,142774117010857,0), (104781600,81431328540764,0), (111585719,47672064399907,0), (178945319,30672690546907,1), (224974379,48805355990107,0), (271894439,167056688206432,0),
  (471104219,172974988733032,1), (576298800,66556876419389,1), (639503219,130476554100532,1), (722686979,195897160301482,1), (785181719,100795107690532,0), (804160019,113713282662157,1),
  (1014721139,78754385136682,0), (1066969379,59429964648232,1), (1087109100,180594342683264,0), (1143684479,89651073720232,1), (1458777719,153918150981157,0), (1480040100,131012835612014,0),
  (1526137319,136918777128157,0), (1558626300,165719890561889,1), (1564681979,206521768959607,1), (1571724000,59946008809889,1), (1740565379,112553007938857,1), (1768189500,35155255274264,1)
])

set_option maxRecDepth 4096 in
private def orb299 : Orbit := (322279795963125, 1789929183758, [
  (7654500,139545889400633,0), (9112619,253545184463929,0), (16767119,161283266590804,1), (18468119,84731958007054,0), (19318619,256638779343304,0), (27823619,238198527513304,0),
  (34627619,58102778555179,1), (35721000,93505918548758,0), (37179119,69385301056429,1), (39973500,271235977305008,0), (44833619,299403179146429,0), (45684119,22920719142679,1),
  (52488119,24983115728929,0), (71442000,143185412788133,1), (79096500,14710237209383,1), (79704119,243415177702054,1), (81405119,180876034160179,1), (85900500,4822865340008,0),
  (86751000,194502692551883,0), (88209119,98865440495179,0), (89302500,273116397721883,0), (103761000,176790345399383,1), (104611500,296409347401883,1), (107163000,290950062320633,0),
  (108013500,242423083820633,1), (111415500,62327334862508,0), (114817500,148462721700008,1), (115425119,247236677258929,1), (116275619,236985353050804,0), (123930119,4601784758929,0),
  (125023500,280759396835633,1), (134136119,231890020308304,0), (139482000,16287364010633,0), (141790619,55555112183929,1), (142884000,102422750848133,0), (143491619,63076793851429,1),
  (143734500,250066082934383,0), (144342119,52825469643304,0), (151146119,209021681690179,1), (151996619,142721697314554,1), (161595000,71729436946883,1), (168399000,47829900035633,1),
  (169006619,133865523738304,0), (175203000,9918198082508,0), (176053500,185585860252508,1), (177511619,115425271908304,1), (178605000,54017089794383,0), (186259500,261833875220633,0),
  (195372119,222427259500804,0), (196465500,1789929183758,0)
])

set_option maxRecDepth 4096 in
private def orb300 : Orbit := (322279795963125, 3706115781083, [
  (3402000,5768512367333,0), (6538439,241781525957329,0), (13342439,229831757501704,0), (17860500,315795246259208,1), (23548439,232925352381079,1), (28917000,231418962392333,1),
  (31202939,14553949131079,0), (32903939,64112125924204,0), (41408939,45671874094204,1), (49913939,321487088143579,1), (61236000,82865749459208,0), (67774439,260343095233579,0),
  (84784439,139389601322329,1), (96957000,174581738824208,0), (100359000,162631970368583,1), (103495439,124042944371704,0), (104345939,141815950247329,1), (107163000,250829753792333,1),
  (113967000,254954546964833,1), (114817500,290500558716083,1), (121355939,189008436838579,1), (129860939,44458699631704,0), (142884000,244460587864208,1), (147721439,39363366889204,1),
  (149422439,4848553431079,1), (157076939,192829936395454,1), (157342500,260231855876708,1), (160744500,178221262211708,0), (167282939,13765385730454,1), (167548500,70248735049208,0),
  (175203000,39858714763583,1), (182007000,128056498187333,1), (185409000,214191885024833,1), (196465500,3706115781083,0)
])

set_option maxRecDepth 4096 in
private def orb301 : Orbit := (322279795963125, 3730815756383, [
  (9695819,311875382890429,1), (10206000,164051820975758,0), (17350319,37455319472929,0), (26705819,190921888979179,1), (35210819,102420811939804,1), (39123000,209606522042633,1),
  (42525000,295741908880133,0), (45416819,175575232028554,0), (45927000,213731315215133,1), (56983500,87318536222633,1), (61576319,275055537953554,1), (62426819,264804213745429,0),
  (72632819,71727498038554,1), (79436819,185887214959804,1), (81137819,249457556794804,1), (81648000,39216168784508,0), (88452000,29328796915133,1), (92704500,136998030462008,1),
  (98147819,170540558009179,0), (98998319,244362224052304,0), (102910500,157197385262633,1), (115157819,161684384432929,1), (116008319,221493885434179,0), (120771000,90958059610133,1),
  (124173000,149069116363883,0), (128425500,284762679994508,1), (142033500,40793295585758,0), (153090000,124562992221383,0), (156492000,238722709142633,1), (161084819,112550818701679,1),
  (164146500,96235368522008,0), (170440319,266017388207929,0), (170950500,72335831610758,0), (178094819,173755470334804,0), (187450319,4942243877929,1), (196465500,3730815756383,0)
])

set_option maxRecDepth 4096 in
private def orb302 : Orbit := (322279795963125, 5163902161133, [
  (6804000,93361685584883,1), (20679419,141503130965554,0), (25515000,62668371683633,1), (28066500,281403727272383,0), (32319000,66793164856133,0), (35721000,124904221609883,1),
  (38539919,38322642929929,1), (42525000,86992519656758,1), (55549919,85515129521179,1), (56400419,5202980103679,0), (56983500,102763787669258,0), (61236000,56299205755508,1),
  (65755919,158669549609929,0), (74260919,70168472570554,0), (75111419,312136119116179,1), (79096500,312339676066133,0), (84466919,143322892659304,0), (89302500,10259234903633,0),
  (91270919,89336629078054,1), (100359000,262174912041758,0), (100626419,242803198584304,0), (102327419,208288385126179,0), (107163000,266299705214258,1), (109131419,168306084304,1),
  (125023500,73950894184883,1), (127842419,307101445096804,1), (128425500,216134941189883,1), (128692919,58643315176804,0), (131827500,302270328027383,1), (135496919,144778702014304,1),
  (138048419,212109884683054,1), (142884000,91784558783633,1), (144852419,298245271520554,1), (149688000,81897186914258,0), (153940500,189566420461133,0), (162712919,110991793233679,1),
  (163563419,282898614569929,1), (172068419,264458362739929,0), (185409000,201637506363008,1), (196465500,5163902161133,0)
])

set_option maxRecDepth 4096 in
private def orb303 : Orbit := (322279795963125, 5178537281633, [
  (510419,297204059723929,0), (3912300,8951509860008,1), (9015419,68581332265804,0), (10376219,24154883449054,1), (11566800,216768295286258,1), (14968800,302903682123758,1),
  (18030719,282197091622804,1), (18370919,222047901772054,0), (19731719,177621452955304,1), (28236719,89120375915929,0), (28576919,113044176316429,1), (29427300,94480309466258,0),
  (34870500,257518825481633,0), (35040719,203280092837179,1), (45927000,61045221279758,0), (46097219,98037208215304,1), (50179500,168714454826633,1), (54091800,46377942028133,1),
  (54091919,141796411077679,0), (54602219,261755101929679,0), (54942419,19447766534554,0), (60895800,36490570158758,1), (62256719,85420193805304,0), (64297800,304784102540633,0),
  (71101919,315098383045804,1), (78246000,122674483974758,0), (80457419,146285156588929,0), (80967719,70073536854679,0), (81307919,234118987673929,0), (85900500,316479104359133,1),
  (88452000,142873838775383,0), (88622219,314103579986554,1), (89302500,318541500945383,1), (89472719,163730605359679,0), (89812919,299751726095179,0), (96106500,252605468908508,1),
  (96616800,156230889607508,0), (106482719,98825771615929,1), (107163000,112180524874133,1), (111075300,228050817787508,1), (114477300,47955068829383,0), (117369000,272501530093508,1),
  (122131800,87625873753133,1), (124343219,37681778705929,0), (125023500,45941199221633,0), (135399719,114597039628429,1), (138631500,110239445734133,0), (142033500,224399162655383,1),
  (142884000,175872184155383,1), (143054219,22335121755304,1), (144244919,316250898785179,0), (146286000,318056231160383,0), (146796300,235693816901258,0), (151899419,181952485786429,1),
  (153090000,322181024332883,1), (153600300,85684794613133,0), (159894000,214208497170383,0), (160744500,193705848754133,1), (161254800,293501580039383,0), (169759919,92784162792679,1),
  (170270219,72621203225929,0), (170610419,166605828835804,0), (171120719,160455034310929,0), (171460919,156354504627679,1), (172311300,54991480711883,1), (177754500,35871851182883,0),
  (177924719,288626916274054,1), (178264919,312550716674554,1), (178775219,208314766856554,0), (180476219,313921603817179,1), (182517300,159263825763758,0), (185409000,33506160981008,1),
  (185919300,105277562182508,0), (188130719,39501540399679,1), (188811000,147665877902258,1), (188981219,57274546275304,1), (189321419,151259171885179,1), (196465500,5178537281633,0)
])

set_option maxRecDepth 4096 in
private def orb304 : Orbit := (322279795963125, 12214409975483, [
  (2653679,141306019000504,0), (3402000,98349796812983,1), (6804000,16339203147983,1), (10206000,74450259901733,0), (12009179,294772588506754,1), (13608000,230646471948608,1),
  (20412000,80637449660483,0), (20514179,108186356174254,1), (21364679,125959362049879,1), (24664500,146270188081733,1), (37524179,197415337891129,0), (49329000,154216480811108,1),
  (71442000,69536903328608,1), (72394679,169451666530504,1), (78246000,297856337171108,1), (82600679,256618251661129,0), (91956179,87805025204254,1), (92806679,161626691247379,1),
  (96106500,77483196057983,1), (100461179,307571579086129,1), (107163000,77179902442358,1), (108966179,78948851628004,0), (109714500,169805772654233,0), (120771000,43392993661733,0),
  (125023500,221123052417983,1), (127677179,63602194677379,1), (131827500,197223515506733,1), (143836679,275179820937379,1), (144687179,320977156896754,1), (145435500,317570422186733,1),
  (145537679,198628512353629,0), (146286000,269043443686733,1), (154893179,29815285896754,1), (164146500,286877108285483,1), (164248679,183281855403004,1), (174352500,223003472834858,1),
  (179557679,138879670075504,1), (180408179,156652675951129,0), (182109179,290283842995504,0), (188811000,126677420512358,0), (190614179,75673280579254,0), (196465500,12214409975483,0)
])

set_option maxRecDepth 4096 in
private def orb305 : Orbit := (322279795963125, 20934438417608, [
  (6736079,150172976349754,1), (14458500,134790861723233,0), (21262500,68854829686358,1), (33952079,270519883029754,1), (34802579,288292888905379,0), (53581500,242581412716358,0),
  (56983500,76497828800108,1), (74844000,220440978775733,1), (79028579,175588981339129,1), (79096500,173976396861983,0), (79879079,151325492089129,0), (96106500,268361370044483,0),
  (105394079,250138552059754,1), (106244579,1680422139754,1), (118219500,57572307185108,0), (125023500,61697100357608,1), (132610079,132278653027879,0), (139482000,245614348872608,0),
  (140264579,54028900196629,0), (149620079,207495469702879,0), (149688000,97667723170733,0), (150470579,57122495076004,0), (157342500,95302032968858,0), (158975579,38682243246004,1),
  (167480579,314497457295379,0), (168399000,66974409269483,0), (187042079,176802155801629,1), (189661500,114894800538233,1), (193846079,318986202806629,0), (196465500,20934438417608,0)
])

set_option maxRecDepth 4096 in
private def orb306 : Orbit := (322279795963125, 41465496940583, [
  (6804000,255772765741208,1), (8579639,254740925160079,0), (11056500,237332513911208,0), (22113000,68883239793083,1), (23888639,196326574790704,1), (25515000,225079451839958,0),
  (39123000,191292543059333,1), (42525000,179342774603708,0), (42599639,180979917840079,0), (43375500,46742805852458,0), (43450139,58631273296954,1), (46777500,287012008150583,1),
  (52805639,212097842803204,0), (53581500,179039480988083,1), (56983500,307211362951208,1), (64638000,94663197121208,0), (70666139,319099830395704,0), (74844000,240972037298708,1),
  (86825639,152349000525079,0), (96181139,305815570031329,1), (96957000,268389780151208,0), (97031639,1308779943829,0), (103761000,230478078198083,0), (104686139,217314492991954,1),
  (107163000,274576969909958,0), (114892139,290468913080704,1), (118219500,246249346210583,1), (122546639,226231325291329,0), (123397139,201967836041329,1), (131902139,57418098834454,1),
  (150613139,42071441883829,1), (160744500,314065798664333,1), (171801000,145616524546208,0), (184633139,276578065485079,0), (185483639,14107770523204,1), (186334139,270087582110704,0),
  (195689639,101274355653829,1), (196465500,41465496940583,0)
])

set_option maxRecDepth 4096 in
private def orb307 : Orbit := (580103632733625, 152788093228, [
  (422939,502105357332464,0), (967140,41370563767303,0), (2498040,359974441109053,0), (5730059,52202034263264,1), (7008120,107317341063703,1), (10473419,98356736757164,1),
  (13010220,558554116177828,0), (14201039,573840363300089,0), (17651639,437271580950089,0), (17875199,219685621509239,1), (21277080,150286940661628,0), (22317120,14509494682453,1),
  (24251519,170091742724789,1), (26909820,289329905672578,1), (29850120,254690308555453,0), (31381020,548072288821828,1), (31585140,32308150532428,0), (32148900,259250458049353,1),
  (32960639,416089554834839,0), (41178780,4414843290628,1), (48493199,177321569278739,0), (50519700,248768630693353,0), (51657059,316540617897389,0), (54466020,374494752940078,0),
  (54718859,307259833259264,1), (56400419,34810658411414,1), (57931319,446331567836039,0), (60468120,321293586546703,1), (63578639,121506531850589,0), (63802199,559689896369489,1),
  (64297800,64353980648728,1), (65109539,507805544199839,0), (65264940,4684168021303,1), (66966059,194471003480639,1), (73327680,490509586925128,1), (77580299,177430754980364,1),
  (78498839,252834400522589,0), (80573940,340648571921428,0), (81137700,340593805759978,0), (85336859,12676810275014,1), (86614920,406595349217828,1), (86867759,398975822624264,1),
  (87105780,381760628106628,1), (90080219,311050483522664,1), (92617020,504725565276703,1), (94147920,293669604035578,1), (94420199,315550667535989,1), (95882940,373950210917053,1),
  (96869639,272815383919964,0), (97413840,36784764299053,0), (97481999,255826088747114,1), (97977600,36729998137603,1), (102176759,150796722830639,1), (104985720,43006962806578,0),
  (105389219,567309325236539,0), (105476580,371278800750628,0), (106516620,235501354771453,0), (109456920,200861757654328,0), (109505639,562398395012339,0), (114098339,535866269517464,1),
  (114817500,312969823248853,0), (119254680,186864150706003,0), (120698219,420017813744414,1), (122229119,125325605058539,1), (125956739,348590260847714,0), (126296820,477101582765578,1),
  (126345539,120414674834339,0), (127064700,289167340294603,0), (127876439,2275745676089,1), (128099999,11686859913614,0), (128595600,481661732259478,1), (129407339,413796655100714,0),
  (131093640,9160781787928,0), (134325659,166847020969514,1), (134563680,144500098475503,0), (135603720,412273005702328,0), (136094580,463103975817253,0), (137134620,75107559084328,1),
  (141605820,560847015911953,0), (143185439,258534587389964,0), (143408999,570608466531989,1), (144327539,519902626697339,0), (144667620,542285446635703,0), (144939899,149806772469239,0),
  (146470799,233443019913989,1), (148103759,11584953258764,1), (149634659,473549656834139,1), (150912720,344687056396453,0), (158105639,288974867760464,0), (158494439,111243075897839,1),
  (160025339,396654499945589,0), (160744500,261543357783478,1), (161167439,77918906519339,0), (163242540,318702245894803,0), (164943659,149704865814389,0), (168243480,116876115964378,1),
  (169283520,384649023191203,0), (169774380,435479993306128,1), (173803439,216170535159464,1), (174026999,276025443547739,0), (178007339,216038819074964,0), (178396139,416635483342964,1),
  (182021580,411677510351878,1), (183061620,326343858523453,0), (183314459,169685849211764,1), (186123420,80785215568828,0), (186614280,131616185683753,0), (190866899,414145356103364,0),
  (191362500,50705767945603,1), (192893400,293643954061228,0), (193860540,536636906338303,0), (198774119,221190651085289,1), (200392380,300308094694378,1), (205903620,322385443562953,1),
  (207434520,565323629678578,1), (208202400,326945593056853,0), (208625339,123230972693714,0), (209237699,358460648274614,0), (210545039,230910604878839,0), (212401559,245460726139514,1),
  (214170480,443778106629628,0), (215210520,232334969424328,1), (215614019,359310563640914,0), (223015799,430195654242239,0), (224323139,50426640092714,1), (227540340,509012923827178,1),
  (230923019,338128537525664,0), (232453919,497430476196539,0), (233581320,574959701123578,1), (234072180,272684112183253,0), (235112220,565678916485453,0), (239583420,294761461051828,1),
  (240774239,542831624038589,0), (241318440,47157405953428,0), (241386599,248401461036614,0), (242305139,399470797804964,1), (242693939,221739005942339,1), (242849340,138764209616803,0),
  (246081359,521700551250764,1), (247762919,476248450081289,1), (247850280,416154124118503,0), (249293819,55446756018539,0), (254552339,438013350478589,1), (254892420,227175511745953,1),
  (254941139,134172073239089,1), (256627440,30015250798303,1), (258722100,575561435656978,1), (259689240,415004034728053,1), (264199320,389344008361078,1), (265730220,480950812024453,0),
  (273263220,267137478540703,0), (274842839,464786377759589,0), (275066399,524641286147864,0), (275562000,271697628034603,1), (278230259,462085158163514,1), (278468280,381869813808253,1),
  (282570120,177087004402078,0), (284101020,243471910990078,1), (287313599,109189691464739,1), (287809200,147007556778853,0), (288232139,134149542856214,1), (290151839,267051072116714,0),
  (296348220,68338045583578,1), (298282619,310504555014539,0), (298369980,84666333985003,1), (299410020,453326829513328,1), (304649100,423247381890103,0), (305616240,111358598508928,1),
  (306991739,405170984672339,1), (307215299,540691584286739,0), (308678040,572013073664803,0), (308848259,217945929330014,0), (311657220,177305375805328,0), (313591619,264100631823914,1),
  (313678980,117967972980628,1), (315122519,448624467570164,1), (315209880,360906159096253,0), (316249920,149463021890953,1), (319462499,100018092528239,0), (319958100,27776770604353,1),
  (321911939,410389367967464,1), (322456140,387598423620178,0), (327369719,335835637791539,0), (334547939,397309614155339,0), (335267100,10634615449228,0), (336078839,1729817167964,1),
  (337220939,363985444776839,1), (337561020,457448156473078,1), (339140639,244668003283589,1), (339364199,405410499973364,1), (340997159,334883815770389,0), (342528059,494185754441264,1),
  (342766080,269517726836128,1), (343806120,411181148686078,0), (344296980,335902633424128,1), (345740519,154041444585914,1), (347271419,540340456935164,1), (351611399,343065464345489,1),
  (352107000,286874440560478,0), (352529939,115806344983214,1), (352870020,87199442262703,0), (352918739,139849729723589,1), (353142299,376257917639489,1), (353637900,152788093228,1)
])

set_option maxRecDepth 4096 in
private def orb308 : Orbit := (580103632733625, 421789310713, [
  (4361159,558121388883944,0), (13172339,296849710291019,1), (13778100,118669904170588,0), (28610820,10253355154813,1), (31543139,266386899537644,1), (44396100,210495079237213,0),
  (60759720,370238613412438,1), (62766900,73903766504338,0), (64297800,367285746770713,1), (77599620,66374805790063,1), (78075900,182871096726088,1), (79001039,387364656938144,1),
  (79606800,350143591615588,1), (80906159,426989361232319,0), (85498859,324791544511319,1), (89846820,395678881891063,1), (94310039,240073145446019,0), (94439520,342614630901313,1),
  (97746059,565109273787944,0), (99276959,396526550478944,0), (109619039,345000604707644,0), (114585959,123125553609944,0), (123526620,368054899379938,0), (129520739,221620761871394,0),
  (129894959,379384395323819,1), (132956759,92662742856569,0), (138835620,73471876395688,0), (146734859,517504307879444,1), (155675520,349711701506938,0), (174046320,36567109246438,1),
  (176053500,572554865825713,1), (176978639,317376622196519,0), (178883759,508332708942944,0), (189355320,322087718995813,0), (203133420,440335833855688,0), (206671500,412161070138588,0),
  (211032659,171276448026569,0), (218442420,423193678700563,0), (221504220,228078829896688,0), (221980500,445462709134213,1), (224436539,539241967898519,0), (225042300,48572683727338,0),
  (236813220,412711851344563,1), (237289500,377876759828338,0), (238344120,504318655007938,0), (238820400,141598901511838,1), (244712459,447516273137819,1), (256585439,151741912831394,1),
  (258116339,235378160276144,0), (258490559,393141793728569,0), (261552359,5532552959819,1), (267431220,504537026411188,1), (270969300,350252777317213,1), (276861359,387900880050569,0),
  (284271120,200673218788813,0), (286278300,55669754332963,1), (287203439,84155963525519,1), (288734339,268679799271769,1), (290265239,427981737942644,1), (301587300,265524672856213,1),
  (304043339,222275876081144,1), (305574239,406799711827394,0), (307479359,143761651217069,0), (309010259,227397898661819,1), (316420020,434548991669563,1), (317950920,173049236277688,1),
  (334661339,432130794604394,1), (341159159,420001476328319,1), (342690059,503637723773069,0), (352107000,514140515456338,1), (353032139,250336601398769,0), (353637900,421789310713,0)
])

set_option maxRecDepth 4096 in
private def orb309 : Orbit := (580103632733625, 2318960796661, [
  (44912999,400061303906018,1), (55384560,557254076131261,0), (156423960,142894338464386,0), (168399000,278558785907911,1), (240623460,281014251020011,0), (245869139,42791130095468,1),
  (246991799,565805198972768,0), (297511499,317189356372643,1), (346908539,125663077628843,1), (353637900,2318960796661,1)
])

set_option maxRecDepth 4096 in
private def orb310 : Orbit := (580103632733625, 3437103267853, [
  (1496999,154601796836114,1), (2546640,282249898103428,1), (5885579,540995436793439,0), (7849019,450391755099914,1), (7921800,546991255659103,0), (8777160,464470088856028,1),
  (9452700,483991105821478,1), (9491580,11342148065503,0), (10910819,286504016960789,0), (15576300,181546712320228,0), (23736359,435401771441264,0), (27041040,56126310038053,0),
  (29087100,67529110121728,0), (33645899,186702393113864,0), (36707699,98480346200864,0), (37932419,113635321586414,1), (38578680,504206405200753,0), (40926060,24233339904028,0),
  (41601600,270751430547853,0), (42456960,188230263744778,1), (42831299,224699017279364,1), (43059719,268160819087789,1), (43132500,207751280710228,1), (43171380,315205955687878,1),
  (46194300,157416672261103,0), (47049660,74895505458028,1), (47117819,479516607731789,0), (47725200,523188772704853,1), (49761659,265618005414389,0), (50179619,391294560818789,0),
  (58174200,484727676030853,0), (59705100,421727526193228,1), (60720840,359990117660428,1), (61236000,257839788054103,0), (62008859,265836376817639,0), (62766900,371392917744103,1),
  (63782640,309655509211303,0), (65794799,496243857220739,1), (68856599,458465604458489,0), (69196680,555742056367753,0), (70183379,428643349821314,1), (75281400,574615238170228,1),
  (76204919,95401309415039,0), (78382080,202963054417378,0), (79266719,208954439105039,1), (88034159,196940199092264,0), (88986719,231146866236914,1), (91338840,562857151279678,0),
  (91820099,124684914590864,0), (94157759,499712149698389,1), (94881899,288681838431614,0), (94915800,561703595676478,1), (95931540,499966187143678,0), (102876480,279502231256503,1),
  (103692960,240857771928028,0), (104368500,209934994742728,0), (107129099,288900209834864,0), (107357519,54921143814164,0), (108285660,51857322415153,1), (108353819,1392420315914,0),
  (110492100,235375263221353,1), (110997659,140600377053764,0), (111347460,152854096418278,1), (112023000,71487525082228,1), (120183059,405594074897639,0), (121135619,36250388836289,0),
  (122233979,467404273898189,1), (123968999,509892069923864,1), (124197419,275913003903164,1), (125018640,286617326168428,0), (126306659,103040495694764,0), (127064700,449351508704353,0),
  (128357579,543179150825939,0), (128595600,285463770565228,0), (131142240,337279491722428,0), (131419379,303625721460689,0), (135025380,41040658907503,1), (136444619,49134301628039,0),
  (137440919,222602651808164,1), (138087180,495143991965878,1), (139277999,522775982715614,1), (139506419,314018813770289,0), (139579200,198579681773728,1), (140434560,116058514970653,1),
  (141965460,355721130037528,0), (142679880,407031130754503,0), (146626319,512818246727414,0), (152331959,387250877024639,1), (153056099,403217639436239,0), (154382879,373395384799064,0),
  (156117899,163664210070989,1), (158698440,10377501057178,0), (159408119,118903964966414,0), (160506479,575279747103689,0), (161760240,111374275060303,0), (162469919,535119859560914,0),
  (164822040,61039666611178,0), (168365099,214326375624989,1), (168593519,232566280358039,0), (169589819,456478424688914,0), (171655319,119122336369664,1), (174828780,446010426234628,1),
  (175295459,103913981307764,0), (176320800,325999395570103,0), (178775219,141368489799164,0), (181837019,507140590242914,0), (185238900,224428963356853,1), (185433419,453558140447039,0),
  (186769800,564979166725228,0), (187785540,503241758192428,1), (188495219,340114196458664,1), (192378240,314241308679553,0), (193666259,406904303317139,1), (193909140,478238232520303,1),
  (194618819,516776661687914,1), (195440040,415238082682678,0), (195717179,266939325714689,0), (197452199,410314710041864,0), (198676919,148028817598289,0), (199284300,440316825171478,1),
  (199323180,169443044018503,1), (201670560,320017405606153,1), (203915880,30886388656378,1), (205446780,522767974477003,1), (206977680,283214545111753,0), (207794160,143682497481778,0),
  (207862319,186025441763789,1), (208469700,465866279351728,1), (213985919,236578421616164,1), (215618879,248377756438439,0), (218680679,513262268580689,0), (220415699,126977814324989,1),
  (221980500,175295397625603,0), (223511400,440179909767853,0), (224527140,378442501235053,0), (224804279,513371454282314,1), (226767719,422767772588789,1), (227588940,201998407409053,1),
  (230927879,210817875079439,1), (231433200,378408532350103,0), (232891319,44548502159789,0), (233819460,81555833257153,0), (236064780,372528449041003,0), (236881260,535659166315528,1),
  (238412160,296105736950278,1), (240618600,530067471907228,0), (242655059,407777788930139,1), (243073019,29016402827039,0), (249536700,378053245543228,0), (250829579,318365791180064,0),
  (251840459,17002162814264,1), (254902259,433218057408764,0), (255854819,63874371347414,1), (256953179,495028256409314,1), (262090080,259957990665628,1), (263620980,423954914506378,0),
  (265151880,360954764668753,0), (266682780,197067026529628,0), (268102019,316311713504414,0), (268174800,430162554920353,1), (268213680,310620156219628,0), (269030160,347641388117278,1),
  (271236600,102387078642103,1), (271275480,58510371167503,1), (272767500,569046767387353,0), (281651699,355066745019614,0), (284713499,468619874709614,0), (284747400,64035167669728,0),
  (286278300,555916753490353,1), (288824940,254625915592303,0), (291065519,562634656370414,1), (291886740,406066483746178,1), (293898899,456172704724364,1), (295769880,563821798288003,0),
  (297261900,292479385171228,0), (300022499,456281890425989,0), (300250919,348412309782164,1), (300323700,191700982571353,1), (301179060,109179815768278,0), (302709960,71401563006028,0),
  (303385500,65700682896103,1), (310014659,131537963818889,1), (313076459,472088167187264,0), (318189179,42125966068814,0), (319200059,320865970436639,0), (323214419,367738178969789,1),
  (324312779,218788431298064,1), (327272519,553872070538414,1), (327879900,243127448036728,0), (330266160,97606131396028,0), (332171399,437938692552989,1), (332399819,77850141155414,1),
  (336039959,541857830525639,1), (336457919,87430753196414,0), (337065300,369564490518478,0), (345225359,75416513183639,0), (345983400,394103543682103,0), (347276279,515555168314814,0),
  (348287159,542076201928889,1), (349011299,78826919908364,1), (349239719,298842001244414,1), (353122740,29921741648053,1), (353399879,540886251091814,1), (353637900,3437103267853,1)
])

set_option maxRecDepth 4096 in
private def orb311 : Orbit := (580103632733625, 3826855775251, [
  (35283719,329087408934038,0), (36566759,429586088164988,1), (42019679,566653658529713,0), (48916019,381704518479038,0), (74202480,26101432149301,0), (136323119,411959356467413,0),
  (155034000,506758727842876,0), (168399000,280066680886501,1), (171873900,534382710354001,0), (188125859,263842193098238,0), (193578779,400909763462963,0), (199085040,446424442231276,0),
  (215924940,474048424742401,1), (217902960,493867536004351,0), (234742860,521491518515476,1), (238645559,15226350498113,0), (250994819,547448413545788,1), (252598500,418186593442126,0),
  (257570399,47322787320563,1), (283284540,4440722053276,0), (287882219,246215461400663,0), (300124440,32064704564401,1), (339684959,98098298031488,0), (340272900,230518902731626,0),
  (352034219,50216728345538,1), (353637900,3826855775251,0)
])

set_option maxRecDepth 4096 in
private def orb312 : Orbit := (580103632733625, 5589078337351, [
  (13642139,126919163805188,0), (34695540,510011768508751,1), (45236999,426310517116238,0), (149581080,234385809675526,0), (151729319,66146402280713,1), (158625659,461300894963663,0),
  (168399000,281828903448601,0), (209937420,117926607215926,1), (246032759,491555732952038,0), (252768719,149018349814088,0), (287294040,344267873442001,0), (290768940,18480270175876,1),
  (297835499,343438569582863,1), (310184759,295556999896913,0), (334819980,538249617297901,0), (353637900,5589078337351,0)
])

set_option maxRecDepth 4096 in
private def orb313 : Orbit := (580103632733625, 11252176728301, [
  (6760379,558316030380863,0), (9997020,127097512909876,0), (23843160,265831291743526,0), (25685219,10308834469688,0), (57280079,309700187780738,1), (59500980,340898368027726,1),
  (69629339,261818618094788,1), (76204919,341796624603188,1), (84199500,149372089283926,0), (107799779,61084345180613,1), (113252699,198151915545338,1), (124882560,431575186810276,1),
  (143700480,479018280583351,1), (163772399,529639705678838,0), (177244319,424668572136563,1), (209082060,569695099365901,0), (227764019,176052729536438,1), (252598500,425611914395176,0),
  (264811799,32408020478588,0), (293281560,127711379187901,1), (309878579,226828240247363,0), (312099480,175154472960976,0), (336798000,563731826950801,1), (353637900,11252176728301,0)
])

set_option maxRecDepth 4096 in
private def orb314 : Orbit := (580103632733625, 12147499481626, [
  (13365000,365559085258876,0), (18030719,100780106836163,1), (80724600,476055015303376,1), (87567480,387833661632926,1), (120353159,284150733600488,0), (128250540,89933126425651,1),
  (132702419,236269163914538,0), (185238900,316011307104001,1), (233741819,319141111447913,0), (240317399,399119117956313,0), (255966480,83969854010551,0), (269438400,454131219659626,1),
  (270629219,17908159302788,1), (321148919,349395949436288,0), (341356799,481991065489688,1), (353637900,12147499481626,1)
])

set_option maxRecDepth 4096 in
private def orb315 : Orbit := (580103632733625, 14900552804908, [
  (2483579,240925394728904,0), (4014479,122786465570654,1), (17792579,93633883236779,1), (19323479,379045307284529,1), (29325240,186865606515358,1), (30618000,510276081077533,1),
  (33679919,148886700956879,0), (34632479,231753795792404,1), (46165140,463105431626608,1), (47457900,206412273455158,0), (47696040,252049470385483,1), (51472379,369873708348029,1),
  (59705100,510494452480783,0), (61236000,97663314636658,1), (64297800,482652098566408,0), (64297919,358741619480129,1), (85152179,66009900725654,1), (91854000,164266592627908,1),
  (94915800,70039332125533,0), (95153940,519226882261858,0), (96684840,131617641493108,0), (114239279,116562880578029,0), (117301079,309057272542904,0), (127064700,455246487458533,1),
  (128595719,37735656702629,0), (132610079,111321966900029,0), (142373700,412882435228033,1), (146966519,57716640100004,0), (157682700,320074588846783,1), (174760740,213179360606983,1),
  (177584519,166683970321754,1), (178537079,426104344684904,0), (179115419,452095394369504,1), (180067979,5302650622154,0), (181598879,88938898066904,0), (183129779,525681704566904,0),
  (188300700,159680793159658,1), (191362500,292450606335658,0), (193131540,253141327401733,1), (195955319,10111674191504,1), (206671500,376196039482033,1), (208202400,568690431446908,1),
  (212795219,148231586747129,0), (222218640,404691081257233,0), (223511400,72332231859658,0), (225042300,264826623824533,1), (226573319,547851254694629,0), (228104219,940075255004,1),
  (239058540,100827273634858,0), (240589440,167212180222858,0), (244365779,213956526427529,1), (244944119,139059987810629,1), (247427579,557782300844654,0), (255898440,377067098746108,1),
  (258722219,488235861607379,1), (259674779,545881059367529,1), (272500200,380672653248658,1), (278045579,490196351538779,0), (286278300,70148517827158,0), (306418140,45579308612608,0),
  (318427200,51805319954158,0), (321489000,386350309733158,0), (324550919,23869072596254,1), (337036140,213070174905358,0), (338329019,499154431769879,0), (338567040,506452155171733,1),
  (339281579,102805482173279,1), (339859919,78352737707129,0), (340812479,564770185748654,1), (343874279,76273356678404,0), (352345140,322037505127108,1), (353637900,14900552804908,1)
])

set_option maxRecDepth 4096 in
private def orb316 : Orbit := (580103632733625, 17168216217661, [
  (49913939,79805082946343,1), (269438400,459151936395661,1), (353032139,328420925546468,1), (353637900,17168216217661,1)
])

set_option maxRecDepth 4096 in
private def orb317 : Orbit := (580103632733625, 22623931108033, [
  (7722540,362273959025233,1), (12315240,576823862718358,1), (23956679,457997064927029,1), (24739139,541943885034179,0), (30080279,180665382799529,0), (33142079,445549894941779,1),
  (47525940,187140093618733,1), (47702639,561269754221804,1), (59949839,233603463645179,1), (61236000,529245586648033,0), (64297800,403245286972783,1), (65828700,163691857607533,1),
  (67359600,50247913619158,1), (68352779,490316032608029,0), (73551240,24125841092608,0), (76613040,352119688774108,1), (82913339,479926406511179,0), (94378079,143978987053529,0),
  (95160539,177482013009929,1), (105700140,214436519024983,0), (107231040,327989648714983,0), (115062239,285029929110554,0), (117341579,390301929919529,1), (125533800,77544339025408,0),
  (128595600,556869569159158,1), (132650579,554517225163529,1), (142441740,417521924047483,1), (156151800,28192401890908,1), (162275400,280629744047908,1), (173236439,424787627190554,0),
  (181639379,429281225399654,0), (185483639,248452719066179,1), (186769800,508500303339283,0), (189831600,332056209513283,0), (200615940,369152658227608,0), (203677740,192708564401608,1),
  (205208640,129708414563983,1), (211508939,482219306245304,0), (214570739,242665876880054,0), (217632539,507550389022304,0), (220449600,232260478228033,0), (221980500,471923093294908,0),
  (222973679,95828092636904,1), (228104100,522585258848908,0), (229097279,171602969564654,1), (238888440,433572222186358,1), (240596039,148547802079304,0), (252598500,271239773708158,1),
  (254129400,536124285850408,0), (255122579,1819203537779,0), (264913740,245336072584858,1), (269506440,56335623071983,1), (275806739,243757733896304,1), (281147879,336473379018404,1),
  (284209679,223029435030029,0), (284992139,231310563911054,0), (287271479,462692050096904,1), (289340100,499547075806033,1), (304717140,524196354535108,0), (307955639,452411609701679,1),
  (320202839,276076701577304,0), (322482179,305683011160154,1), (323019900,223307250694783,0), (333804240,159516111107608,0), (336866040,83959605583108,1), (337042739,497068561666304,1),
  (342383879,362787133110029,0), (346228139,509843288756429,0), (348507479,60233553907154,1), (349289939,270289859391179,1), (352107000,136067875096408,1), (353637900,22623931108033,0)
])

set_option maxRecDepth 4096 in
private def orb318 : Orbit := (580103632733625, 24741706211731, [
  (51812579,515864837561828,0), (78211980,385081211412406,0), (162411480,523201123968031,1), (229192859,197268239266853,0), (279712559,528756029400353,1), (353637900,24741706211731,1)
])

set_option maxRecDepth 4096 in
private def orb319 : Orbit := (580103632733625, 36712456808536, [
  (20826839,38205330627218,1), (72224460,39167921920636,0), (72469199,312603556904393,1), (121866239,121077278160593,0), (139584060,149663851965136,0), (168399000,312952281919786,1),
  (224028299,146859661837643,1), (240623460,315407747031886,0), (325067699,229731609371018,1), (353637900,36712456808536,0)
])

set_option maxRecDepth 4096 in
private def orb320 : Orbit := (580103632733625, 39442099349161, [
  (9702299,361082008425893,0), (16839900,67066081860286,0), (89064360,69521546972386,1), (109619039,501043519815593,0), (173263860,207641459528011,1), (211781099,526825903492643,0),
  (261178139,335299624748843,1), (262300799,278210060892518,1), (341662860,483881284639261,1), (353637900,39442099349161,1)
])

set_option maxRecDepth 4096 in
private def orb321 : Orbit := (580103632733625, 39508465769281, [
  (54534179,548409455692853,1), (67359600,150004395813781,1), (155573579,51177770492603,0), (353637900,39508465769281,1)
])

set_option maxRecDepth 4096 in
private def orb322 : Orbit := (580103632733625, 41993047068481, [
  (16397759,360391677494603,1), (41096279,264628538122703,0), (61372080,374708569758031,1), (66917459,111775834894478,0), (67359600,152488977112981,0), (84199500,180112959624106,0),
  (91615979,16012695522578,0), (145571580,512828482313656,1), (168399000,318232872179731,0), (243175079,430372433189453,1), (319515959,28903887361103,0), (330810480,236588657202406,0),
  (344214479,513244380722828,1), (353637900,41993047068481,1)
])

set_option maxRecDepth 4096 in
private def orb323 : Orbit := (580103632733625, 46752087849976, [
  (24698520,435329441839801,1), (35074739,478060380231188,1), (41538420,462953424350926,1), (51535440,578798760532501,0), (79018859,149466531122663,0), (101039400,212495982916726,0),
  (122369940,363507087310876,1), (122642219,85799828573213,1), (166420980,303172801699276,0), (173161919,417287618706713,1), (185238900,350615895472351,1), (186633839,312316485164438,0),
  (226777320,186713599239676,0), (230577959,563826268789538,1), (237153539,63700642564313,0), (267465359,262593316644413,0), (274201319,500159566240088,1), (287673239,395188432697813,0),
  (294136920,297209529284176,0), (304133940,413054865465751,0), (319268099,114476153275238,0), (353637900,46752087849976,1)
])

set_option maxRecDepth 4096 in
private def orb324 : Orbit := (580103632733625, 53724721417876, [
  (27629219,418838055669788,0), (41261519,471455165214788,1), (47837099,551433171723188,0), (91781219,222839322614663,0), (133703460,405645489091351,0), (151559100,302340564018001,0),
  (185924279,490660410198713,0), (199396199,385689276656438,0), (239233500,114672873307501,1), (242601480,352239122903176,0), (243340319,57095427547913,1), (252598500,468084459084751,0),
  (286963679,573532357732088,0), (302102460,101781681468976,1), (343640880,517983017969926,1), (353637900,53724721417876,0)
])

set_option maxRecDepth 4096 in
private def orb325 : Orbit := (580103632733625, 55908839850118, [
  (1530900,219905763690868,0), (4558680,157519480131268,1), (6089580,573735374725768,1), (7620480,107184871682143,0), (13540079,6180577284509,0), (25413059,272203047072584,0),
  (25787279,6398948687759,1), (32148900,120110032405618,0), (34598459,562418641991834,1), (35210700,523769571313243,0), (36707580,524383437591268,0), (39769380,297495549614518,1),
  (42627179,227390808776759,0), (42831180,196717147014643,0), (45892980,70716847339393,0), (70387380,248143612480018,0), (74776079,461266581657509,1), (74980080,134808854193268,0),
  (78041880,462802701874768,0), (83961479,146156646767759,0), (92772659,576066854694959,0), (94915800,235846876128118,0), (97977600,462953135508118,0), (104067180,552007420102393,1),
  (105019859,248400564118334,1), (107128980,325119532125643,1), (118797959,507170676969584,0), (119172179,241366578584759,1), (133154280,187327176674893,1), (136216080,111770671150393,1),
  (137168759,280501160396084,0), (145197479,449911268688509,1), (157070459,413270973572084,0), (159213600,389471158314493,0), (163194059,539489644650584,0), (168364980,175971863705893,0),
  (186157559,230930851858334,1), (186531779,545230386207134,1), (189219359,193152599096084,1), (189831600,214009735803118,1), (191362500,327562865493118,1), (195342959,218483681873084,0),
  (202044780,479835671328268,0), (215244659,23368833069209,1), (220449600,164657798668618,0), (221980500,101657648830993,0), (233615459,200249669701709,0), (241644179,92218910165009,0),
  (244705979,558878598910259,0), (247393559,484241679628334,0), (247767779,218437581243509,1), (250455359,421241529790709,1), (253517159,534794659480709,0), (263280780,103690929230143,0),
  (267873480,242575141697143,1), (270731279,489982421184884,1), (270935280,167018636172643,1), (285666059,163344902552459,1), (288727859,529117002996209,1), (290871000,545497525936618,1),
  (291789659,440894956083209,0), (298491480,319332689939518,0), (305941979,484304764700384,1), (311691359,548442872183834,0), (312065579,282638773799009,1), (321489000,496145588802118,0),
  (324550800,269257700825368,1), (326047680,269871567103393,0), (341152679,175964343311384,1), (349045200,244909289362993,0), (353025659,467208710174834,0), (353637900,55908839850118,1)
])

set_option maxRecDepth 4096 in
private def orb326 : Orbit := (580103632733625, 56200891374136, [
  (185238900,360064698996511,0), (197213940,495729146440036,0), (239065139,19439948041268,0), (269438400,498184611552136,1), (289584839,350927738174768,1), (338981879,159401459430968,0),
  (340104539,102311895574643,1), (353637900,56200891374136,1)
])

set_option maxRecDepth 4096 in
private def orb327 : Orbit := (580103632733625, 57655406676376, [
  (45854219,210064595524538,0), (47525940,251637150532276,0), (49503960,271456261794226,0), (84199500,195775319232001,1), (96373919,541552385658038,0), (101039400,223399301743126,1),
  (131725440,389757063087901,1), (168399000,333895231787626,0), (203988899,124298706966188,0), (235583759,423690060277238,1), (241036679,560757630641963,0), (247933019,375808490591288,1),
  (252598500,472015144343251,1), (256073400,146227541077126,0), (276281280,411417773183926,1), (286103459,175074217677113,0), (291556379,312141788041838,1), (298452719,127192647991163,0),
  (305028299,207170654499563,1), (318942360,133336349238601,1), (335340119,406063328579663,1), (343640880,521913703228426,0), (348972419,458680438124663,0), (353637900,57655406676376,1)
])

set_option maxRecDepth 4096 in
private def orb328 : Orbit := (580103632733625, 70671035552626, [
  (50485799,22756004454938,1), (67359600,181166965597126,1), (80797619,221648678535038,1), (87567480,446357197703926,0), (144949619,25649945479913,0), (151525199,105627951988313,1),
  (168399000,346910860663876,0), (181764000,120218813707501,0), (181837019,304520626068413,0), (195469319,357137735613413,0), (239092679,293471033063963,0), (255966480,142493390081551,0),
  (265963500,258338726263126,1), (282876419,387392573601788,1), (315467460,472139581380976,1), (353637900,70671035552626,1)
])

set_option maxRecDepth 4096 in
private def orb329 : Orbit := (580103632733625, 73452232230886, [
  (84199500,211572144786511,0), (126186779,322524897658718,0), (197213940,512980487296786,0), (277745879,156781002591968,0), (278868539,99691438735643,0), (298253340,98620749629911,0),
  (329388239,431179228869143,1), (353637900,73452232230886,1)
])

set_option maxRecDepth 4096 in
private def orb330 : Orbit := (580103632733625, 74884633095781, [
  (16839900,102508615606906,1), (45348779,386596245884603,0), (70047299,290833106512703,1), (95868479,137980403284478,0), (120566999,42217263912578,1), (146388179,469468193417978,0),
  (185238900,378748440718156,1), (191226420,156528848073106,0), (208066320,184152830584231,1), (269438400,516868353273781,0), (272126099,456577001579453,0), (292265820,322272743139856,1),
  (297947279,303724298351228,1), (353637900,74884633095781,0)
])

set_option maxRecDepth 4096 in
private def orb331 : Orbit := (580103632733625, 88905047724001, [
  (20207880,354095279830801,1), (87567480,464591209875301,1), (135662159,558643587485738,1), (141115079,115607525116838,1), (145090440,194314657179151,0), (148011419,510762017799788,1),
  (205106699,342124181708063,0), (212450040,304810587223651,1), (231267960,352253680996726,1), (236701559,61411902285488,0), (248107860,379877663507851,0), (282803400,304196720945626,0),
  (306146099,424996129241438,1), (313489440,470554482290401,1), (336457919,43785170587913,0), (337740959,144283849818863,0), (343193879,281351420183588,0), (353637900,88905047724001,0)
])

set_option maxRecDepth 4096 in
private def orb332 : Orbit := (580103632733625, 95166483759856, [
  (79368779,68094275197703,1), (353637900,95166483759856,0)
])

set_option maxRecDepth 4096 in
private def orb333 : Orbit := (580103632733625, 96721773420781, [
  (48410579,79020124406978,0), (149449979,161892071940353,0), (185238900,400585581043156,1), (275425920,316485900953731,0), (325707599,480488670235328,1), (353637900,96721773420781,0)
])

set_option maxRecDepth 4096 in
private def orb334 : Orbit := (580103632733625, 111770266750651, [
  (18817920,159213360523726,0), (40148460,310224464917876,0), (43516440,547790714513551,0), (96203819,59446559656238,1), (137712960,221652330517126,1), (159072779,343052780103788,1),
  (165648359,423030786612188,0), (168399000,388010091861901,0), (202696139,279386077554338,0), (205072560,332148260561626,1), (260112179,425924727637163,0), (269438400,553753986928651,1),
  (296999579,124691775492038,1), (298282619,225190454722988,1), (309586860,172104552362251,1), (347519279,456179565625538,0), (348802319,556678244856488,0), (353637900,111770266750651,0)
])

set_option maxRecDepth 4096 in
private def orb335 : Orbit := (580103632733625, 118204666802731, [
  (61372080,450920189492281,1), (78211980,478544172003406,1), (149790179,560412603824828,0), (175611359,407559900596603,0), (327170459,241816005529853,0), (353637900,118204666802731,0)
])

set_option maxRecDepth 4096 in
private def orb336 : Orbit := (580103632733625, 140286868369156, [
  (16839900,167910850880281,0), (53003279,329273752531478,1), (178741199,316382560692953,1), (191226420,221931083346481,0), (204562379,163529857464728,1), (353637900,140286868369156,0)
])

set_option maxRecDepth 4096 in
private def orb337 : Orbit := (580103632733625, 150156400796911, [
  (146360639,13310990656718,0), (353637900,150156400796911,0)
])

set_option maxRecDepth 4096 in
private def orb338 : Orbit := (580103632733625, 151794186321286, [
  (18887699,483260808544268,0), (89064360,181873633944511,1), (101039400,317538081388036,0), (118804439,43118687200343,0), (119927099,566132756077643,1), (257463360,458113459055761,1),
  (270363539,457478424867218,0), (353637900,151794186321286,1)
])

set_option maxRecDepth 4096 in
private def orb339 : Orbit := (580103632733625, 155136123790156, [
  (191226420,236780338767481,1), (210685979,366287705382353,0), (336423899,353396513543828,1), (353637900,155136123790156,0)
])

set_option maxRecDepth 4096 in
private def orb340 : Orbit := (580103632733625, 161032151677906, [
  (91275779,507464817583478,0), (115974299,411701678211578,0), (242834879,341720922516728,0), (252598500,575391889344781,0), (258586020,353172296699731,1), (353637900,161032151677906,1)
])

set_option maxRecDepth 4096 in
private def orb341 : Orbit := (580103632733625, 161491008921751, [
  (43244399,502954720201688,1), (67359600,271986938966251,1), (87188519,174360871093163,1), (175241880,349509480362551,1), (188227919,257232818626538,1), (326154719,38871814014788,1),
  (340272900,388183055878126,0), (353637900,161491008921751,0)
])

set_option maxRecDepth 4096 in
private def orb342 : Orbit := (580103632733625, 213156550634536, [
  (72224460,215612015746636,1), (222497399,457383797259143,1), (271894439,265857518515343,1), (353637900,213156550634536,1)
])

set_option maxRecDepth 4096 in
private def orb343 : Orbit := (580103632733625, 274135551817636, [
  (314079239,81020683757768,1), (353637900,274135551817636,1)
])

set_option maxRecDepth 4096 in
private def orb344 : Orbit := (580103632733625, 286678204410106, [
  (62324759,207422509517978,0), (263450880,370777884499531,1), (339621779,28787422612703,0), (353637900,286678204410106,0)
])

set_option maxRecDepth 4096 in
private def orb345 : Orbit := (580103632733625, 373113603515161, [
  (40320299,66935728248143,0), (84199500,511233516070786,1), (173263860,541312963694011,1), (241276439,289769187171218,1), (291796139,41153344571093,0), (353637900,373113603515161,0)
])

set_option maxRecDepth 4096 in
private def orb346 : Orbit := (1826252177124375, 20045501346887, [
  (4490640,708803465290937,0), (6609719,4452800049706,0), (11226600,1741940411207012,0), (12295800,601464561819137,1), (18711000,1063618173989387,1), (25320719,526239136370956,0),
  (31006800,1645037234461637,0), (33339719,1271648188258456,0), (44906400,1428868609414262,1), (52050719,1793434524579706,0), (70761719,488968683776581,0), (81453719,265345968210331,0),
  (82328400,1689761777574887,0), (89472719,1010755020097831,0), (100164719,787132304531581,1), (102108600,1592858600829512,0), (108183719,1532541356419081,1), (124561800,1384144066301012,1),
  (130977000,20045501346887,0)
])

set_option maxRecDepth 4096 in
private def orb347 : Orbit := (1826252177124375, 26026451447012, [
  (119,850919284663456,1), (748440,140819445437687,0), (1069200,711802779183512,1), (10692119,627296569097206,1), (14968800,495634154136137,0), (16038000,1181410481872637,0),
  (34749000,398730977390762,0), (38491200,972695947344137,0), (48114119,1670869241739706,0), (52390800,756527322296762,1), (56133119,590026116502831,0), (57202200,190016442862262,0),
  (74844119,1111812452824081,0), (85536119,888189737257831,1), (93555000,1591385460410762,1), (93555119,1633598789145331,0), (94624200,450909611022887,1), (101039400,913063223193137,1),
  (104247119,1409976073579081,1), (105530040,1601821187137187,1), (109593000,920517313712012,0), (112266000,808705955928887,0), (112266119,329132948342206,1), (122958119,105510232775956,0),
  (130977000,26026451447012,1)
])

set_option maxRecDepth 4096 in
private def orb348 : Orbit := (1826252177124375, 30180707427887, [
  (4033919,302321792720956,1), (6415200,492334319598137,0), (13899600,1640264259504887,0), (18711000,1073753380070387,1), (22744919,824108129042206,0), (25126200,1535906992240637,1),
  (32610600,857584755023012,1), (33436919,600485413475956,1), (41455919,1345894465363456,0), (52390800,760681578277637,0), (55812240,763663214485187,0), (56133000,1334646548231012,0),
  (60166919,41428624560331,0), (62548200,1796800160401262,0), (67038840,659305947220937,1), (70032600,1118477923183637,0), (70858919,1644058086118456,1), (74844000,551967043749137,0),
  (89569919,339592245315331,1), (93234240,1024556382645812,1), (97588919,1085001297202831,0), (99970200,231441151437512,1), (116299919,1606787633524081,1), (126991919,1383164917957831,0),
  (130977000,30180707427887,1)
])

set_option maxRecDepth 4096 in
private def orb349 : Orbit := (1826252177124375, 33453043344737, [
  (3742200,607418013298112,0), (76619639,1459473591649081,1), (78586200,1129204349619362,1), (114041639,676794087167206,1), (130977000,33453043344737,0)
])

set_option maxRecDepth 4096 in
private def orb350 : Orbit := (1826252177124375, 36546638224112, [
  (5177639,1313043434025331,1), (41164200,871404776338112,0), (56133000,1341012479027237,0), (61310639,1052150265864706,0), (74844000,558332974545362,1), (98732639,269470761382831,0),
  (117443639,791257097704081,0), (130977000,36546638224112,1)
])

set_option maxRecDepth 4096 in
private def orb351 : Orbit := (1826252177124375, 52961350863437, [
  (18643079,962288700320956,1), (21704760,1555705999468637,0), (22773960,415230150080762,1), (26195400,418211786288312,0), (29335079,738665984754706,0), (37354079,1484075036642206,1),
  (41484960,1458802822723262,0), (44906400,1461784458930812,1), (45227160,206515615552262,1), (56065079,179609195839081,1), (56133000,1357427191666562,1), (66757079,1782238657397206,0),
  (74776079,701395532160331,0), (78906960,1719695990883887,1), (85468079,477772816594081,1), (89064360,929562395883137,0), (93487079,1223181868481581,0), (93555000,1618320359827187,1),
  (96548760,251240158665512,1), (97617960,937016486402012,1), (100290960,825205128618887,1), (101039400,939998122609562,0), (101360160,1510981456355387,1), (104179079,999559152915331,0),
  (107775360,146882891401262,1), (112198079,1744968204802831,0), (112266000,835640855345312,0), (116328960,154336981920137,1), (122890079,1521345489236581,0), (130909079,440502363999706,0),
  (130977000,52961350863437,1)
])

set_option maxRecDepth 4096 in
private def orb352 : Orbit := (1826252177124375, 67604366625812, [
  (6055679,524029425742831,0), (11226600,1789499276485937,0), (18711000,1111177039268312,0), (24766679,1045815762064081,0), (37422000,328497534786437,0), (48648600,224140267522187,1),
  (54169679,1343979382819081,1), (55384560,1257277213438262,1), (62188679,263136257582206,0), (62868960,578954976220637,0), (74095560,474597708956387,1), (81579960,1622527648863137,1),
  (90133560,1629981739382012,0), (91591679,561299878337206,0), (93555000,1632963375589562,0), (99610679,1306708930224706,1), (104781600,1528606108325312,1), (108844560,847302234900137,0),
  (112586760,1421267204853512,1), (118321679,2243089421581,0), (129013679,1604872550979706,0), (130228560,1779063549759512,0), (130977000,67604366625812,1)
])

set_option maxRecDepth 4096 in
private def orb353 : Orbit := (1826252177124375, 68101305993737, [
  (9940439,1343979382819081,0), (89812800,1059495345004112,0), (122206439,822193046497831,0), (130977000,68101305993737,1)
])

set_option maxRecDepth 4096 in
private def orb354 : Orbit := (1826252177124375, 111026653608887, [
  (4374119,437408769120331,0), (10157400,1147145235732512,0), (22132440,1157580962458937,0), (23085119,959195105441581,0), (41796119,1480981441762831,0), (52488119,1257358726196581,1),
  (56133000,1415492494412012,0), (58806000,1303681136628887,0), (60507119,176515600959706,0), (71199119,1779145062517831,0), (79218119,698301937280956,1), (89492040,531437358873437,1),
  (89910119,474679221714706,0), (92485800,990609334836137,1), (93555000,1676385662572637,1), (103712400,886252067571887,0), (111196800,207929830354262,0), (130977000,111026653608887,1)
])

set_option maxRecDepth 4096 in
private def orb355 : Orbit := (1826252177124375, 141316384805612, [
  (59269439,1409976073579081,0), (74844000,663102721126862,1), (96691439,627296569097206,1), (130977000,141316384805612,1)
])

set_option maxRecDepth 4096 in
private def orb356 : Orbit := (1826252177124375, 166475658970637, [
  (1020719,530216615501581,1), (11712719,306593899935331,1), (19731719,1052002951822831,1), (30423719,828380236256581,1), (44906400,1575298767038012,0), (45975600,434822917650137,1),
  (56133000,1470941499773762,1), (57153719,269323447340956,0), (63617400,792619262556137,0), (68108040,1481377226500187,0), (74844000,688261995291887,0), (75864719,791109783662206,1),
  (83397600,695716085810762,0), (86819040,698697722018312,0), (87139800,1269681055764137,1), (93555000,1731834667934387,1), (94575719,1312896119983456,0), (101039400,1053512430716762,1),
  (113286719,8430279180331,1), (123492600,844797896188262,1), (123978719,1611059740738456,0), (130977000,166475658970637,0)
])

set_option maxRecDepth 4096 in
private def orb357 : Orbit := (1826252177124375, 174931484974262, [
  (340319,1020035804735956,1), (3742200,748896454927637,1), (4490640,863689448918312,1), (19051319,1541822141057206,1), (29743319,1318199425490956,0), (37762319,237356300254081,0),
  (38491200,1121600980871387,1), (41912640,1124582617078937,0), (67165319,535519921009081,1), (75184319,1280928972896581,0), (93895319,1802715309217831,1), (97297200,488003286767012,1),
  (104781600,1635933226673762,1), (112606319,498249468414706,0), (113335200,1643387317192637,1), (116008200,1531575959409512,1), (123492600,853253722191887,1), (127983240,1542011686135937,0),
  (130977000,174931484974262,1)
])

set_option maxRecDepth 4096 in
private def orb358 : Orbit := (1826252177124375, 182149873026137, [
  (1069200,867926200762637,1), (2041319,1536666149591581,0), (4490640,870907836970187,1), (12733319,1313043434025331,1), (23522400,659211666234137,1), (29937600,1121365278404387,0),
  (31444319,8577593222206,0), (38491200,1128819368923262,0), (39463319,753986645109706,1), (42233400,1702784338876637,1), (50155319,530363929543456,1), (53139240,1027443737866562,1),
  (58174319,1275772981430956,0), (59875200,234328506658262,0), (68866319,1052150265864706,0), (76885319,1797559317752206,0), (79334640,1392694173291437,0), (95596319,493093476949081,1),
  (112266000,964829377508012,1), (130977000,182149873026137,1)
])

set_option maxRecDepth 4096 in
private def orb359 : Orbit := (1826252177124375, 290221418332862, [
  (78320639,274626752848456,0), (130977000,290221418332862,1)
])

set_option maxRecDepth 4096 in
private def orb360 : Orbit := (1826252177124375, 323219763712862, [
  (8579639,735572389875331,1), (37422000,584112931873487,0), (78586200,1418971069987487,0), (83423639,996465558035956,1), (112266000,1105899268194737,0), (116008200,1679864238148112,1),
  (120845639,213786053554081,0), (130977000,323219763712862,1)
])

set_option maxRecDepth 4096 in
private def orb361 : Orbit := (1826252177124375, 325282160299112, [
  (18711000,1368854832941612,1), (35795639,607703801527831,1), (37422000,586175328459737,0), (54506639,1129490137849081,1), (59875200,377460793931237,1), (78586200,1421033466573737,0),
  (91928639,346810633367206,1), (110639639,868596969688456,1), (130977000,325282160299112,1)
])

set_option maxRecDepth 4096 in
private def orb362 : Orbit := (1826252177124375, 346027905769562, [
  (320760,917011239515387,1), (4840679,937687255327831,0), (12859679,1683096307215331,0), (15289560,1386618942204512,1), (31570679,378630466412206,0), (32931360,1744415287110512,1),
  (34000560,603939437722637,1), (42262679,155007750845956,0), (48648600,502563806665937,0), (55384560,1535700752582012,0), (60973679,676794087167206,0), (75164760,1438797575836637,1),
  (87703679,117737298251581,0), (93875760,656118071354762,1), (100290960,1118271683525012,0), (106414679,639523634572831,0), (111517560,1013914416260762,0), (112266000,1128707410251437,1),
  (117106679,415900919006581,0), (125125679,1161309970894081,0), (130977000,346027905769562,0)
])

set_option maxRecDepth 4096 in
private def orb363 : Orbit := (1826252177124375, 366530092024112, [
  (3742200,940495061977487,1), (18785639,738665984754706,1), (56207639,1782238657397206,1), (74844000,888316428345362,1), (93629639,999559152915331,1), (97297200,679601893816862,0),
  (112340639,1521345489236581,1), (130977000,366530092024112,1)
])

set_option maxRecDepth 4096 in
private def orb364 : Orbit := (1826252177124375, 373982218355762, [
  (10157400,1410100800479387,0), (18711000,1417554890998262,0), (23571119,607703801527831,1), (40843440,637857022723937,0), (69012119,570433348933456,0), (78265440,898750190884562,1),
  (87723119,1092219685254706,0), (89492040,794392923620312,0), (98415119,868596969688456,1), (106434119,1614006021575956,0), (114939000,1044850365054512,0), (130977000,373982218355762,1)
])

set_option maxRecDepth 4096 in
private def orb365 : Orbit := (1826252177124375, 699194661386237, [
  (67774439,45700731774706,1), (130977000,699194661386237,0)
])

set_option maxRecDepth 4096 in
private def orb366 : Orbit := (1826252177124375, 761479038290987, [
  (10280639,1308918640852831,1), (28991639,4452800049706,0), (59875200,813657671923112,1), (85124639,1569811809013456,0), (97297200,1074550840083737,1), (112266000,1544158542772862,0),
  (130977000,761479038290987,0)
])

set_option maxRecDepth 4096 in
private def orb367 : Orbit := (1826252177124375, 764160153853112, [
  (8239439,861378581636581,1), (14968800,1233767856542237,1), (26950439,1383164917957831,0), (45661439,78699077154706,1), (83083439,1122271749797206,0), (89812800,1755554192863487,0),
  (108523800,972874688381612,1), (112266000,1546839658334987,1), (120505439,339592245315331,0), (130977000,764160153853112,1)
])

set_option maxRecDepth 4096 in
private def orb368 : Orbit := (2900518163668125, 2357538668603, [
  (9841619,2515757269505539,1), (25685219,1364267529104539,0), (26535600,1637559001438478,1), (40483919,1009013651250664,0), (40994219,1983896385826414,1), (48138419,1760211278430664,1),
  (54363960,1822619060297153,0), (55792919,2259189934856914,1), (69449400,1042682369964353,1), (72462600,58733755940978,1), (115376400,724951978235603,1), (124489019,1226140684123414,1),
  (147452519,326996431241539,0), (147622619,399738372013039,1), (149007600,1084533422707853,0), (162931619,1145476714111789,0), (163466219,257124514627039,0), (178775219,246205944464539,1),
  (184266900,2644436612803103,1), (185895119,120222975853039,0), (185919419,653068263953164,0), (190730700,2708079745105853,1), (208202400,2530224902690603,0), (212455019,2290380650287789,1),
  (220109519,1276045482191539,1), (222762960,1960738972852778,1), (223715639,2238070993813714,1), (225552600,470909779575353,1), (231370139,2484830679486214,0), (233207100,2603852460819728,0),
  (239024639,2227152423651214,0), (246474900,1845084624993728,0), (254333639,1964014882734964,1), (261035460,1401708180532778,0), (269924519,2509618606725289,1), (274930200,1326880619549603,1),
  (276120900,2765632741606853,1), (284747400,2042710744934978,1), (285233519,2246481065809039,0), (286380360,337062667476653,0), (291653460,349158016867778,1), (292265939,1917344061162589,1),
  (299920439,2794651173719464,0), (306738900,1965301548695603,0), (308197019,969008356796539,0), (309752100,1990228817687228,0), (313202700,1272287768737103,0), (314393400,441069154010603,0),
  (324652860,2678550038824778,0), (331330619,2664795752223664,1), (339009419,1426648959966289,0), (339519719,2023203238411414,0), (359761500,624170109422978,1), (361972919,2419146987737539,1),
  (362483219,1502387441660164,1), (367416000,2378784334536728,0), (369151139,873249723501214,1), (373199519,1166859780566539,0), (377281919,1147133563806289,0), (380854019,909181524731539,0),
  (384460139,1240659609469339,1), (398034000,2839547995394228,1), (405688500,2324191483724228,1), (443961000,2143489147534853,1), (445355939,2312596301045089,0), (445978019,114084313072789,0),
  (452397960,1380962897224028,0), (461287019,1364260596679039,0), (467483400,348807236137478,1), (468319439,1413452048163214,1), (468941519,1484910796974664,0), (473947200,1925764192962728,0),
  (481601700,1410407681292728,1), (484955219,2550024248752039,0), (492075119,1667384367879289,0), (493051860,2816669951380403,1), (500264219,395244427182664,0), (505755900,2564185122108728,0),
  (513410400,2048828610438728,1), (518635019,1693680790907164,1), (522036900,2460891982158728,1), (522717419,791188176508789,0), (523227719,2270508852592039,1), (529691400,558331131343103,0),
  (537550139,2392568761613089,0), (549253019,2428500562843414,0), (582524460,1321456689838403,0), (583759019,141926666987164,1), (596419200,742191187347728,1), (615523860,2137534887272903,1),
  (636718439,32252922606964,0), (642978000,1102949411048603,1), (644508900,1655647432674353,0), (645699719,1930941320538289,1), (646141860,2598298548130403,1), (652819619,2057177322680539,0),
  (653796360,2082942036460403,0), (666500400,2208785663319353,0), (668152919,2326885069864414,1), (668663219,1914563465294539,1), (671725019,197290750136539,0), (674154900,2702305034664353,0),
  (676317719,2161323150967039,1), (679379519,1074597862693414,0), (682781400,1096616640354353,0), (688905000,1794094902334853,0), (690640139,2031164089234339,0), (691116419,2310507214620664,0),
  (692068860,1902239700271028,1), (694688519,1442007748661539,1), (697341960,2797101447300278,1), (705949139,1011369636056839,0), (709997519,1304979693122164,0), (712427400,2899931154605603,1),
  (718891200,189165608617103,1), (719523000,489325767916103,0), (721258139,1378779522024964,1), (730341360,1217099422574153,0), (736567139,1241751466485589,0), (758354400,1321105909108103,0),
  (789808439,2571366413896339,1), (790430519,1003401852808414,0), (790600619,2337238647348664,0), (791985600,2815672721972228,1), (803090700,1708484646728978,1), (806444219,2572953246093289,1),
  (811377000,1241069323604228,1), (819813960,352433587916528,0), (827244900,213962894630603,1), (828873119,1805504280434914,0), (828897419,68378831751289,1), (829407719,917152080950164,1),
  (833708700,1160372424571478,1), (836551919,945685944308164,0), (843525900,362888725434353,1), (849649500,1690914414299228,0), (851384639,529314763382464,1), (858086460,1937264047003403,1),
  (863087519,60808623105289,1), (873171900,2796750666569978,1), (880267500,1268911677518603,0), (881798400,182186389244978,0), (889452900,1936800614358728,0), (891085860,861699963784778,1),
  (897311639,2514310818924964,1), (905248019,2813154857242789,0), (914457600,749333318719103,0), (917908200,2679691462683353,0), (927589439,833675972534464,0), (927725400,1882207763546228,0),
  (942285960,556064921447153,1), (949716900,417594228161228,1), (951175019,1771523263740289,0), (952730100,946959438660353,1), (958999619,956039521792414,1), (965997900,1701505427356853,1),
  (981963119,56895268910539,0), (987989400,993548804233103,0), (989617619,2195297235236164,1), (991002600,1775132985485978,1), (993214019,2111862028130914,1), (997272119,424305154878664,1),
  (1011924900,501008637989978,1), (1012605419,1702888785077539,1), (1013557860,2830864092591653,0), (1018830960,572988705199028,0), (1020259919,2832414868388164,0), (1036929600,2466278476772228,0),
  (1041012000,30745821091103,1), (1051830360,1767395358764153,0), (1065992519,554648619129664,1), (1073647019,1431955731686539,0), (1078652700,1315416120878978,1), (1086939000,848000797754228,1),
  (1103030460,2092307743310903,0), (1103642939,1338659842550089,0), (1104265019,1662337562115289,1), (1111919519,1404659306280289,0), (1113474600,843778950624728,1), (1120278719,1088027703993289,1),
  (1150362119,1576214307022414,0), (1150386419,1982950109745664,0), (1155197700,1962887331515228,0), (1165695419,206498744306914,1), (1171138500,2367319835866103,0), (1174302360,1971026692294778,0),
  (1180528139,168456019511839,0), (1187229960,711108617754653,0), (1190019600,1365140675884103,0), (1197674100,2363097988736603,0), (1203491639,1791501474167464,0), (1242046019,50756606130289,1),
  (1250847360,1987950476046653,1), (1256732939,1229474140925089,1), (1271205900,1220109135104978,0), (1272664019,281138436559039,0), (1278860400,2091956962580603,1), (1285324200,2155600094883353,1),
  (1288677719,2607346742105164,1), (1296332219,205807234863289,1), (1302047460,1177877492201528,1), (1309478400,1039406798915603,0), (1311130919,102772327763164,1), (1311641219,1329874033092664,0),
  (1315942200,2616363755740853,1), (1323596700,2101007244070853,1), (1325759400,1566661085849978,0), (1326950219,1445064948307039,0), (1330012019,2249981940686539,1), (1333618139,1950912598539964,0),
  (1337666519,2370632140982164,1), (1347974460,2877898866502778,1), (1355405400,2739428173216853,0), (1362501000,2346574552557353,1), (1364236139,2307403914345589,1), (1395136019,2589870097419664,1),
  (1402168439,1756295151265714,1), (1410445019,1570075644242164,1), (1416864960,1518536881271528,0), (1424519460,2012056252616528,1), (1425754019,1937485530210289,1), (1432786439,2491114923201964,0),
  (1433408519,1553697788998414,0), (1446700500,965375427001103,0), (1448231400,1770292419380603,0), (1456542119,2114499816033664,1), (1464196619,2613478472459914,1), (1470222900,2071211679271853,1),
  (1473236100,2222248433640353,0), (1487694719,825982020093289,0), (1490756519,369804158704039,0), (1492627500,2287068345171728,0), (1502017139,569713472983714,1), (1508718960,630857127060278,1),
  (1509671639,2455896468555589,0), (1511508600,2167655582827853,0), (1516149900,492386433774353,1), (1524776400,1787216203132478,0), (1546991460,828483247001528,1), (1560886200,879765171395228,1),
  (1562912939,1137212223051964,1), (1569172500,412349848270478,0), (1571189519,2212087569797164,0), (1572336360,1907698985352278,1), (1578221939,1504622109020089,0), (1585263960,1656656793827153,1),
  (1585876439,1120834367808214,0), (1586498519,2327278485011539,1), (1594323119,1007356801556164,1), (1600349400,2011705471886228,0), (1601185439,1109915797645714,0), (1607445000,862194938965478,0),
  (1608975900,406017077576228,1), (1610166719,108086031908914,1), (1615099500,1103495339556728,1), (1617286619,2882621226965539,1), (1630967400,1968031191236228,1), (1632595619,1232279346903664,0),
  (1636192019,2409938993567164,1), (1637431200,266141528262728,0), (1641635100,2360368346195978,1), (1645085700,2399084209507103,0), (1647928919,240892240318789,1), (1653372000,1931668886382353,1),
  (1666810019,2388101853242164,1), (1670416139,2089032511095589,0), (1675703700,1850971987349603,1), (1678070639,1074697342999339,1), (1679907600,2305775495383478,1), (1721630700,1785460566374603,0),
  (1724279519,2607339809679664,0), (1740735360,2045818897907903,0), (1746008460,2562352188806528,0), (1762722119,2526675839668039,1), (1763256719,1638323640183289,0), (1768189500,2357538668603,0)
])

set_option maxRecDepth 4096 in
private def orb369 : Orbit := (2900518163668125, 20652163815728, [
  (69230700,1104126144529853,0), (252598500,2092450852150103,1), (532487639,1190817310424464,1), (728953139,1513097106387589,1), (995425200,2899685007752978,0), (1347192000,2368690677261353,0),
  (1768189500,20652163815728,1)
])

set_option maxRecDepth 4096 in
private def orb370 : Orbit := (2900518163668125, 34361844024953, [
  (13195019,567743038229089,1), (196732800,1500625296678953,0), (248953619,374375160651214,1), (445419119,696654956614339,0), (489372840,1361277651567278,1), (617730300,2053104946901453,1),
  (696316500,2891032416405578,0), (734486940,728995385201528,1), (838350119,1341214548540589,0), (881555400,929729658115703,0), (995522519,2179142018044714,1), (1134153900,101010182781953,1),
  (1262992500,1691800794692453,0), (1515591000,863081319358703,1), (1768189500,34361844024953,1)
])

set_option maxRecDepth 4096 in
private def orb371 : Orbit := (2900518163668125, 40443360042203, [
  (19976339,1194307795010389,1), (38272500,1625273819129078,0), (48818700,2658340400926328,0), (50594339,1550799110816014,0), (56473200,251341608603203,0), (141767939,1950976839016264,0),
  (164731439,421285159250014,1), (171290700,1726986366065078,0), (172385939,1424701757183764,1), (180040439,2302008869740639,1), (199017000,260998477324703,0), (247835700,2248348091324453,1),
  (255490200,345787240508828,1), (275562000,908469687960953,0), (321489000,2482381576885328,0), (325475939,1819953997066264,1), (341465339,1343346277728514,0), (352107000,42627074074703,1),
  (377962200,801637544793203,0), (470911439,202913756000014,0), (486220439,2840294378751889,0), (493874939,438754871510014,1), (501529439,559405071805639,0), (512851500,2587745778953453,0),
  (517518839,208906837844764,1), (531052200,204937685412578,1), (538706700,1581223454395703,0), (576979200,1022192662075703,0), (597051000,1206546653397203,0), (615251700,1724256723524453,1),
  (635323500,1656391744092203,1), (655299839,1497844045527889,0), (678263339,1481466190284139,0), (803722500,1794511656647828,1), (823698839,116644919971639,0), (831353339,2255046886297264,0),
  (834340500,1372508919867203,1), (846662339,100267064727889,0), (880267500,2315873381907203,1), (898468200,941941171381328,0), (918540000,2891827957979078,0), (945490439,1125532934731264,1),
  (953144939,2255059018041889,1), (975013200,1967740838148203,1), (976788839,2655758411261014,0), (984443339,758656845526639,1), (1013285700,2417585928843203,0), (1059212700,586541712591953,0),
  (1079284500,1653662101551578,0), (1117557000,1599069250739078,1), (1121543939,873859892485639,0), (1129198439,490072151273764,1), (1168151339,2393166798852889,1), (1175805839,622174718495389,1),
  (1212302700,2133703104618203,1), (1219957200,1492237107571328,0), (1266979439,1148461932072514,1), (1290623339,1423051839914764,1), (1296502200,752503979061953,1), (1304156700,111037982015078,0),
  (1321241339,896776758082264,1), (1362501000,871346549408453,1), (1400773500,1068972669349703,1), (1443032939,644569919073139,0), (1450687439,2782971885398764,0), (1459022339,41852714358514,0),
  (1465996439,628192063829389,0), (1481985839,1412679198260389,1), (1489640339,2416095796194139,1), (1617991200,798361973744453,0), (1627421339,1561171752470389,1), (1768189500,40443360042203,0)
])

set_option maxRecDepth 4096 in
private def orb372 : Orbit := (2900518163668125, 43581161156978, [
  (252598500,2115379849491353,0), (321829200,298335666537353,1), (853976639,239263920762589,1), (1050442139,561543716725714,1), (1347192000,2391619674602603,1), (1669021200,2646374179982978,0),
  (1768189500,43581161156978,0)
])

set_option maxRecDepth 4096 in
private def orb373 : Orbit := (2900518163668125, 57290841366203, [
  (68375340,831726998686028,1), (196732800,1523554294020203,1), (207959400,1228898480568203,1), (256340700,2030870925216578,0), (334684019,2516707812235339,0), (373977119,2001060138694339,1),
  (460557900,400179005234453,0), (570442619,2323339934657464,0), (617730300,2076033944242703,1), (766908119,2645619730620589,0), (870328800,1247314468908953,0), (881555400,952658655456953,1),
  (910370340,1936686299131028,0), (929936700,1754631100105328,0), (1134153900,123939180123203,1), (1159839119,389661158878714,0), (1317011519,1227588628382839,0), (1350934200,2307110750327828,1),
  (1408082940,475684557431528,1), (1603532700,1478391274994078,1), (1768189500,57290841366203,0)
])

set_option maxRecDepth 4096 in
private def orb374 : Orbit := (2900518163668125, 64054462305278, [
  (214428060,1397372018175578,0), (360106560,2546178909908078,0), (564664079,797033011641589,0), (800422679,603665134063714,1), (849479400,972576553782278,0), (996888179,925944930026839,1),
  (1033702560,2269939084796828,0), (1073262960,2060347598442578,1), (1102077900,143857078448528,1), (1230435360,835684373782703,1), (1389819179,1570504521953089,1), (1494260460,2612827248665078,0),
  (1546991579,2408431991457214,1), (1561620060,844892367953078,1), (1730019060,2226091493509328,0), (1768189500,64054462305278,0)
])

set_option maxRecDepth 4096 in
private def orb375 : Orbit := (2900518163668125, 91684337378078, [
  (31055519,619970198839714,0), (168399000,1472883462934328,1), (313489440,233838228332153,0), (489372840,1418600144920403,1), (713156400,2506371189580703,0), (816917519,1909089382692214,1),
  (948915000,2119635434424953,1), (1249141619,2038001301077464,1), (1331367840,2523559445365403,1), (1642072619,2682560893003714,1), (1768189500,91684337378078,0)
])

set_option maxRecDepth 4096 in
private def orb376 : Orbit := (2900518163668125, 104550225863528, [
  (146388179,2580399471516589,1), (272164860,1994293715172203,0), (291143160,2324904553479953,0), (436821660,573193281544328,1), (497712600,1544066647832153,0), (605220660,1954392407100578,0),
  (673596000,2728828564420403,0), (750311100,715347172498403,0), (897379560,916081445412578,0), (926194500,1900109089086653,0), (932250179,969000491700964,0), (964739160,2048664728368703,1),
  (971543279,453352818159964,0), (1318377060,1468561095635078,0), (1347192000,2452588739309153,1), (1364474279,1097912410086214,1), (1385736660,2601144378591203,0), (1423907100,439107347387153,1),
  (1757405279,1742472002012464,1), (1768189500,104550225863528,1)
])

set_option maxRecDepth 4096 in
private def orb377 : Orbit := (2900518163668125, 114922867517903, [
  (76715100,1001959639264028,1), (272164860,2004666356826578,0), (380955960,2878548851186453,0), (476382060,373974436844453,1), (605220660,1964765048754953,0), (644781060,1755173562400703,0),
  (673596000,2739201206074778,0), (740887679,991929489042214,0), (750311100,725719814152778,0), (780180779,476281815501214,1), (918710100,2106918939709028,0), (945760860,1728426531715328,1),
  (976646279,798561611464339,1), (1026218160,2517244698977453,0), (1054551960,2602309026075203,1), (1094593500,391162692629153,0), (1133138160,539718331911203,0), (1171308600,1278199464375278,0),
  (1173111779,1120841407427464,1), (1278816660,1688525223643703,0), (1531415160,859805748309953,1), (1566042779,1765400999353714,1), (1699814160,2241004873866203,0), (1723215179,2603328468857839,0),
  (1768189500,114922867517903,1)
])

set_option maxRecDepth 4096 in
private def orb378 : Orbit := (2900518163668125, 156148962102578, [
  (197213940,2521375731332903,1), (469378800,1510601056973453,1), (694926540,1060373989633403,0), (746739119,2402062825529089,1), (786032219,1886415151988089,0), (802434600,1470699748901828,0),
  (830768400,1555764075999578,1), (870809940,2245135906221653,0), (890376300,2063080707195953,0), (909354600,2393691545503703,0), (982497719,2208694947951214,0), (1055033100,641980273568078,0),
  (1178963219,2530974743914339,1), (1251765900,2108243726222078,1), (1571894219,275016172172464,1), (1729066619,1112943641676589,1), (1768189500,156148962102578,1)
])

set_option maxRecDepth 4096 in
private def orb379 : Orbit := (2900518163668125, 242951594894453, [
  (28814940,1226979238568528,0), (67359600,1375534877850578,1), (409770900,1090087058568953,1), (487506719,292849836771214,0), (505197000,1486030807895078,0), (662369400,261367583235203,1),
  (673596000,2867229933451328,1), (683972219,615129632734339,1), (880437719,937409428697464,0), (926194500,2038510458117578,0), (1273368719,1581969020623714,0), (1307631600,2800581594694328,0),
  (1395573300,492444389320328,0), (1430541119,2419896490127839,0), (1560230100,1971862119360578,1), (1628605440,2746298276680403,0), (1756962900,537607408346453,0), (1768189500,242951594894453,1)
])

set_option maxRecDepth 4096 in
private def orb380 : Orbit := (2900518163668125, 263696878203203, [
  (65488619,97698592733464,0), (67359600,1396280161159328,0), (104781719,2482569082860589,0), (273929040,615442255511528,1), (301247219,2804848878823714,1), (469378800,1618148973074078,0),
  (488357100,1948759811381828,1), (497712719,226610511118714,1), (721977300,789429497740328,1), (830768400,1663311992100203,0), (890643719,871170103044964,1), (909354600,2501239461604328,0),
  (1047816119,1709097572549089,1), (1055033100,749528189668703,1), (1307631600,2821326878003078,1), (1395573300,513189672629078,1), (1544405940,2076443997211028,0), (1563972300,1894388798185328,0),
  (1728629100,473288364557453,1), (1756962900,558352691655203,0), (1768189500,263696878203203,0)
])

set_option maxRecDepth 4096 in
private def orb381 : Orbit := (2900518163668125, 283899699216578, [
  (168399000,1665098824772828,1), (187377300,1995709663080578,1), (420997500,836379349439078,1), (529788600,1710261843798953,1), (759593819,659459027594089,1), (798886919,143811354053089,0),
  (995352419,466091150016214,0), (1191817919,788370945979339,0), (1298810700,1829965768013828,1), (1455983100,605302543353953,1), (1467209700,310646729901953,1), (1584748919,1432930537905589,0),
  (1680247800,2592036904590578,1), (1741138740,662392107210278,1), (1768189500,283899699216578,1)
])

set_option maxRecDepth 4096 in
private def orb382 : Orbit := (2900518163668125, 332729162549228, [
  (604365300,1873533520391978,1), (772764300,354214482280103,1), (1014380939,2532163654887589,1), (1025362800,2426013170614478,0), (1210846439,2854443450850714,0), (1347192000,2680767675994853,0),
  (1768189500,332729162549228,0)
])

set_option maxRecDepth 4096 in
private def orb383 : Orbit := (2900518163668125, 485043216316103, [
  (183367800,1473367923936353,0), (252598500,2556841904650478,0), (604365300,2025847574158853,1), (624001439,1282533299789464,1), (820466939,1604813095752589,0), (1768189500,485043216316103,1)
])

set_option maxRecDepth 4096 in
private def orb384 : Orbit := (2900518163668125, 548370923258603, [
  (24398939,1937283557200714,1), (99168300,846096068100728,1), (1193761800,1122335893211978,1), (1515591000,1377090398592353,1), (1596122939,1615003761237589,1), (1768189500,548370923258603,1)
])

set_option maxRecDepth 4096 in
private def orb385 : Orbit := (2900518163668125, 559483601335103, [
  (742826700,1366717756937978,0), (1014721139,1592074763896339,1), (1211186639,1914354559859464,0), (1768189500,559483601335103,1)
])

set_option maxRecDepth 4096 in
private def orb386 : Orbit := (2900518163668125, 559590129606953, [
  (4252619,2723068788306589,1), (43545719,2207421114765589,0), (48381300,1361562574255328,1), (128838600,2150380741517453,1), (240011219,2529700910728714,0), (409770900,1406725593281453,0),
  (436476719,2851980706691839,1), (469378800,1914042224477828,0), (488357100,2244653062785578,1), (721977300,1085322749144078,0), (829407719,596022134949964,1), (986580119,1433949604454089,0),
  (1123408440,1819857598392278,0), (1368522540,1187575332026528,1), (1544405940,2372337248614778,1), (1582950600,2520892887896828,0), (1728629100,769181615961203,1), (1768189500,559590129606953,1)
])

set_option maxRecDepth 4096 in
private def orb387 : Orbit := (2900518163668125, 628270593358853, [
  (69230700,1711744574072978,0), (210998639,124618934056339,1), (407464139,446898730019464,0), (420997500,1180750243581353,0), (1094593500,904510418470103,0), (1768189500,628270593358853,1)
])

set_option maxRecDepth 4096 in
private def orb388 : Orbit := (2900518163668125, 1010226441132353, [
  (241276439,445624896833839,0), (437741939,767904692796964,0), (1094593500,1286466266243603,1), (1277961300,2274790973863853,1), (1768189500,1010226441132353,1)
])

set_option maxRecDepth 4096 in
private def orb389 : Orbit := (2900518163668125, 1703749754365103, [
  (667717139,1742387079800089,1), (1768189500,1703749754365103,0)
])

set_option maxRecDepth 4096 in
private def orb390 : Orbit := (2900518163668125, 2212906944531728, [
  (853636439,1431571782507589,1), (1768189500,2212906944531728,1)
])

set_option maxRecDepth 4096 in
private def orb391 : Orbit := (2900518163668125, 2509892052951728, [
  (1094593500,2786131878062978,1), (1144507439,720772864928839,0), (1768189500,2509892052951728,0)
])

set_option maxRecDepth 4096 in
private def orb392 : Orbit := (3287253918823875, 21518900014226, [
  (612360,511173097521701,1), (2653560,2953256895300326,1), (7824719,486491427202588,1), (8777160,1275291032727326,0), (14492639,754437991688188,0), (15513239,1900924253984563,1),
  (17622479,687698838157138,0), (25515000,176198643982976,0), (26127360,237080591209076,0), (27556200,3047054692042976,1), (29869679,1296518310418138,0), (30277919,1269170931684463,0),
  (35244720,1731121926220301,0), (37285920,1314724055456426,1), (38782800,542480277700976,1), (39055079,1753132914613888,0), (40483919,2872271798176588,0), (41096279,44231103247138,1),
  (41368320,624852397355801,1), (41436360,901584771298826,0), (46131239,707415349521688,0), (48988800,1604820759278351,0), (49669319,3185962318945213,1), (51302279,218091135468013,1),
  (54636120,1419906281355176,0), (60759720,1742877586761926,1), (62800920,1040631549143801,0), (71714279,279963033055513,1), (76068720,549368682299051,1), (78790439,377638135380313,1),
  (80899679,2308742554949638,1), (82328519,2570336937949588,1), (84233520,313018033514801,0), (84301560,2876535742291826,1), (88996439,837346334455438,1), (90425160,198101295728951,1),
  (91037639,2272774358485438,0), (94167479,1062642537537388,1), (94507560,2795483556452201,0), (100223039,2872313046108313,0), (102740519,774195750984463,1), (103080600,1932741816492101,1),
  (104373479,236033985768388,0), (105121800,2230964362863851,1), (105666120,1586341685865551,1), (115940160,3211262708240201,0), (120635039,2076640443133063,0), (121655639,1793885871158188,0),
  (122676239,367738631766313,0), (123764879,2152825373029138,0), (124785479,12057716501638,0), (125193719,1556875255466338,1), (126214319,1417044766918588,1), (128595600,229408475908226,0),
  (130636800,2671492273686851,1), (136012079,2047024428154513,1), (137032679,2621814356742388,0), (137372760,2483649192611201,1), (144108839,2576565375640063,1), (145197479,2789487199204513,0),
  (147987000,1776205915595726,0), (148531320,2846672239722926,0), (148599360,3266328697093076,0), (152681760,146747620731326,1), (154722960,1588362834520076,0), (156764160,1886585380891826,0),
  (157852919,2799262959023338,1), (158465279,2829703932636388,1), (158805360,469718926138076,0), (158873519,1087267552777213,0), (160846560,3054726807343826,0), (163500239,3064115928629563,0),
  (163840320,1510239251832926,1), (165881520,236296880506301,0), (166630079,853515523691638,1), (169691879,1577416725465388,0), (170031960,1252398430619951,0), (177584400,2670254835735101,0),
  (178264919,2003590356048088,1), (182279160,2327113291714826,1), (185272920,782625736203926,1), (187314120,937924199148551,1), (188470919,3034994888831713,0), (189491519,751303148877088,0),
  (190852200,178054800910601,1), (192893400,1619670014699351,1), (194934600,1917892561071101,1), (195546960,3265091259141326,1), (196975800,501026106317351,0), (199289279,523738309550263,1),
  (199697519,1782707681660713,1), (201738719,2503515288555088,1), (204664320,185561924484551,0), (208406639,1342221018769438,0), (208746720,1353703350936551,0), (209495279,983446508625388,1),
  (210924119,530420474489713,1), (212284800,2594771120678351,1), (214326000,463284248788976,0), (214870320,1104978322634801,0), (216979560,393616492105451,1), (217592039,2370531956673688,1),
  (218612639,2945321885261563,0), (221130119,2991065841544588,0), (221742479,1306417814032138,1), (222763079,1166587325484388,0), (223103160,144891463803701,1), (227798039,3259012406030188,1),
  (228818639,1118244749502688,0), (229839239,1693034678090563,0), (230179320,626089835307551,1), (231948479,1766126013107263,1), (234329760,927570968285576,1), (235758600,21518900014226,1)
])

set_option maxRecDepth 4096 in
private def orb393 : Orbit := (3287253918823875, 40037257171526, [
  (1798319,1423504978701613,0), (21432600,1170436826095151,0), (24251519,2206184483183488,0), (27556200,2636800798918901,0), (57931319,1736576780494363,1), (64297800,2859539630233901,0),
  (67116719,2336115468117238,0), (68380200,1312123471570526,1), (76302119,2792730072312988,1), (81648000,677936521298651,1), (85730400,1989002031177776,1), (87528719,1540442865141988,1),
  (109981919,2323122369623863,0), (113286600,1155587570674151,1), (124513200,1938267075156026,1), (126554400,521400620402276,0), (128595600,3106408501608026,1), (130393919,2527918350638488,1),
  (131414519,2102239695236488,1), (134719200,2857683473306276,1), (141620519,1275631143467488,0), (145945800,353109058964276,1), (150028200,2378794985979026,0), (151826519,2878732009959613,0),
  (163053119,1626444802788613,1), (165337200,41893414099151,1), (169419600,1781731174259651,1), (173502000,2949872600711651,1), (175300319,806023440778363,1), (186526919,2840990152431238,0),
  (194691719,2722814828039113,1), (195712319,582047171511613,1), (206938919,2617013883164488,0), (210243600,3172611432026651,0), (217144919,218240413697113,0), (218165519,1364726675993488,1),
  (218408400,2793336699815276,1), (229392119,112439468822488,0), (231676200,2302073832970526,1), (235758600,40037257171526,1)
])

set_option maxRecDepth 4096 in
private def orb394 : Orbit := (3287253918823875, 86041533734771, [
  (9600239,677721290837398,1), (19391400,1918687140276521,0), (19806239,2137898073902398,1), (40218239,1628073637781398,1), (44906400,3216759551662271,1), (46947600,1799893096908521,0),
  (51030000,3110958606787646,1), (62671439,2410753142263273,1), (66339000,1631601535470521,1), (72462600,525332006606021,1), (74918639,1304483613398773,0), (84104039,474781466750398,0),
  (105121800,1723790662875896,0), (109204200,1605615338483771,0), (117783839,5173764061273,0), (126969239,604712451684148,0), (128595600,1151475610191521,0), (137175239,778572483905023,1),
  (147987000,2269500799597646,1), (175543200,1007314088812646,1), (177584400,2448929302601396,0), (181061039,2626686064843648,1), (182081639,2343931492868773,0), (192287639,1374398857672648,0),
  (194934600,1410718861083146,1), (201058200,1161993832781396,1), (201473039,2831482045858273,0), (211679039,1147328993526523,1), (212699639,1579194838687273,0), (213720239,1153516183285273,0),
  (216367200,683105345454146,0), (220449600,850778187916271,0), (233111639,1355218569420523,0), (235758600,86041533734771,0)
])

set_option maxRecDepth 4096 in
private def orb395 : Orbit := (3287253918823875, 110928702496226, [
  (7581719,809502016353838,0), (8602319,383823360951838,0), (16767119,1837812954258088,0), (18808319,2844468728006713,1), (21432600,2813493189118226,1), (29014319,1160315675674963,1),
  (33679800,2458967215941851,0), (38199719,1474006196443588,0), (40240919,3195282387327838,1), (48988800,1265458311478976,0), (51467519,1942995180156838,0), (59632319,2110668022618963,1),
  (62694119,690707972985838,1), (66339000,2656957288221851,1), (70421400,1967085630121226,0), (71879519,1004398493754463,1), (74503800,133821304603601,1), (85730400,916500809085476,0),
  (87771600,1214723355457226,1), (92291519,2209663058758963,0), (95936400,2264689457517101,1), (102497519,1097206340135713,0), (107163000,3047368961998976,1), (109204200,2916819258089351,0),
  (113286600,1655251266280226,0), (113724119,3132173051788588,1), (115765319,2423739824411713,0), (123930119,304627332039838,1), (134719200,2928574918630976,0), (145362719,2513454075913588,1),
  (150028200,1735066014168101,0), (157609919,3122273548174588,0), (162275400,1666388207845976,0), (171460800,2436693332810351,0), (173502000,2449067712327851,1), (177584400,901651553664476,0),
  (178021919,2326600945199338,1), (179042519,2043846373224463,0), (179625600,2772039017734601,1), (188227919,70751559159088,1), (192893400,2852472484598351,1), (205140600,1497477927432101,1),
  (212722319,1574238670535338,1), (214326000,2124858968969351,0), (220887119,26822511871963,1), (222490800,745115652768101,1), (224532000,2615503116838226,1), (231093119,1629923378364088,0),
  (234154919,2639672746992088,1), (235758600,110928702496226,1)
])

set_option maxRecDepth 4096 in
private def orb396 : Orbit := (3287253918823875, 151419636464711, [
  (11158679,1709704342231693,0), (23405879,2318523814492693,1), (23473800,865421334624461,0), (25515000,2307036548413211,1), (27556200,2605259094784961,0), (32591279,2775138418688443,0),
  (44906400,3282137654392211,1), (54023879,2554255744301068,0), (55044479,270564004346443,1), (70421400,2150500647516836,0), (76477079,49681329959068,1), (87703679,2084648041611943,0),
  (87771600,1112290205998586,0), (91854000,994114881606461,1), (95868479,251383716094318,0), (98930279,832360834440943,1), (107163000,1229846811414836,0), (119342279,1608853149164068,0),
  (120362879,2040718994324818,0), (126554400,2776644251102336,1), (130568879,356565941993068,0), (130636800,1658000342720336,0), (140774879,1816742725058068,0), (141795479,2391532653645943,0),
  (143904600,1738433809584086,0), (147987000,1620258485191961,1), (150980879,2705223174414568,0), (154110600,228140789473211,1), (161186879,1306918288937068,1), (162207479,1452935967243568,0),
  (165337200,1010820293955086,1), (169419600,1178493136417211,0), (175543200,1501464441823961,0), (181598879,2798031020795818,1), (203031479,2005452012699943,1), (206093279,2872277297900818,0),
  (208202400,1699454514103961,1), (212284800,1009582856003336,0), (215278679,2328423318106693,1), (216367200,2463572449309586,0), (220449600,1344928540927586,1), (235758600,151419636464711,0)
])

set_option maxRecDepth 4096 in
private def orb397 : Orbit := (3287253918823875, 173171045794361, [
  (272279,1354092173519893,0), (4082400,2913477389944736,1), (12519479,676594894936768,1), (21704879,990285415705393,1), (31910879,2879234449051768,0), (70421400,1314707556283736,0),
  (72462600,3185095020353861,1), (83689200,680520606011861,1), (87771600,1991586115890986,0), (97229279,2648452271050393,0), (98249879,2508621782502643,1), (111245400,2705587814050736,0),
  (113286600,859949109015611,0), (128595600,523984705115486,0), (130636800,3108992586321236,0), (136760400,2860267558019486,0), (140094479,777446088004393,1), (149279879,2091605192762893,0),
  (154110600,2536677533636861,1), (160506479,839317985591893,0), (161527079,1842880164461143,1), (169419600,1486092712601111,0), (173502000,367448804219111,1), (192145079,363523093144018,0),
  (194186279,369710282902768,0), (203371679,2398489804796893,1), (214326000,1329556811704736,1), (214598279,1146202597625893,1), (215618879,1578068442786643,1), (235758600,173171045794361,0)
])

set_option maxRecDepth 4096 in
private def orb398 : Orbit := (3287253918823875, 445324768370096, [
  (755039,2855309601084748,1), (8919839,3022982443546873,0), (10961039,1028232465325873,1), (13267800,1240378652369471,0), (21432600,861103920158096,1), (23473800,2874415467655346,0),
  (31373039,518408029204873,1), (32393639,664425707511373,0), (41579039,3121977479686873,0), (43620239,2699392419164248,0), (54846839,1447105211993248,0), (64032239,617403065344873,0),
  (64297800,1406814056879846,0), (65052839,48800326515748,0), (68380200,2717879566758971,0), (74238239,2792200265545498,0), (81648000,1369072199351471,0), (83689200,1238522495441846,0),
  (101039400,914932471059221,1), (105876839,2173481289670498,0), (109204200,1250278155983471,0), (116082839,1203948654474373,0), (117103439,921194082499498,0), (122472000,1330711622847221,0),
  (139556639,1703873586981373,0), (145945800,758396570162846,0), (150028200,2212386163469096,0), (167378400,1174175721950846,1), (182421839,2548424989050748,1), (213039839,1497840168014998,0),
  (214326000,3030951368551721,0), (216367200,899464496662346,0), (224266439,245552960843998,1), (225287039,820342889431873,1), (227593800,1682144001144221,0), (229635000,1551594297234596,0),
  (231676200,1135196426470721,0), (235758600,445324768370096,0)
])

set_option maxRecDepth 4096 in
private def orb399 : Orbit := (3792985290950625, 872147338318, [
  (36401519,506094287847584,0), (91854000,1746373565816443,1), (115395959,2646871463128559,1), (129752280,3029333369601718,1), (134719200,2637900016284943,0), (136828559,231154612475684,1),
  (149688119,529795984000334,0), (184524480,1035170381178343,1), (190988280,839782101514843,0), (207862319,310198341332084,1), (232599600,1893701205910693,1), (245760480,3298254019859593,1),
  (278283719,382874024113709,0), (313460280,2562438511652968,1), (313567200,3247870804442443,1), (321489000,2894335234901443,1), (352107000,727628975154568,1), (357890519,2365106841515084,0),
  (374803200,3202180787762443,0), (405421200,2354773759650568,0), (406879319,2709638123542709,1), (413343000,3155625017790193,1), (436884959,2362022765389184,1), (458317559,3574378801732559,1),
  (471177119,2718633345576584,1), (474579000,1295898557612068,1), (481859280,1117491734147968,0), (486826200,3364656844101193,1), (492852600,1864431038975068,1), (518464800,1878827020421068,0),
  (529351319,1179736471273334,1), (543202200,1757234010257443,1), (573713280,224394689356093,1), (573820200,909826982145568,1), (599772719,3726098213370584,1), (604438200,2536106013349318,1),
  (635056200,3172910620826818,1), (691869600,2210675696628193,1), (704214000,794736187153318,1), (726910200,3104375595806818,1), (728368319,775665386259584,1), (734832000,3245577238128943,1),
  (758373959,3231560895330434,0), (772730280,405726943054843,0), (779806559,156194428860059,0), (783723600,2307053075562568,1), (792666119,3423259071563459,0), (803348280,1042531550532343,0),
  (833966280,2833722985690468,0), (838933200,3431764056099943,0), (839953800,3288078472394818,1), (850840319,1719449793305834,1), (864584280,2645965573396093,1), (895202280,973996525512343,0),
  (895309200,1659428818301818,0), (919356480,1311452200790218,1), (921261719,307913840498084,1), (931807800,3384455851329193,1), (956438280,1917780932558593,1), (1000868519,2949796273716959,0),
  (1049857319,490816688520209,1), (1068568200,951652838188693,0), (1079862959,3771274217362934,1), (1101295559,3004681406253809,1), (1105212600,1407530872175068,0), (1117557000,981065786426443,1),
  (1135830600,3033809903378818,0), (1161442800,3378030692733568,0), (1166448600,3670614510856318,0), (1172329319,1269688691612084,0), (1186180200,123102007436818,0), (1216691280,2877985189349218,1),
  (1242750719,3156400817891834,1), (1255338000,3516861712166443,0), (1278034200,549304194279943,1), (1283914800,318227388194818,0), (1322357519,3489509595749459,1), (1365465600,223873877558818,0),
  (1369888200,2789542824621193,0), (1371346319,1360354818461459,0), (1401351959,3321513115669184,1), (1415708280,585631383732343,0), (1422784559,1895270688742559,0), (1435644119,1534262444449709,0),
  (1476944280,2848715022413593,0), (1482931800,3303070509117943,0), (1493818319,1644489609690209,1), (1501098480,1701959062102093,1), (1544167800,1113519241031068,1), (1564239719,2046990100380584,1),
  (1576827000,3606813932505193,0), (1592952480,3117635672671468,1), (1607445000,120808441123318,0), (1668681000,2713716887713318,0), (1691377200,3374232256823068,0), (1692835319,1900068140493959,1),
  (1722840959,3696314033747309,0), (1737197280,1335233219888593,0), (1744273559,291122759368184,1), (1748190600,268136081217568,1), (1761351480,1672688895166468,1), (1773802800,3745692545705443,0),
  (1803400200,1557759465709318,0), (1809426600,1047008084309443,1), (1815307319,699991296133334,1), (1834018200,3184038496913068,0), (1859669280,1243853186528593,0), (1865656800,1698208673232943,0),
  (1885728719,442842171006209,0), (1928934000,1530059893097068,1), (1965335519,3414549412133834,0), (1977825600,3395046597755068,0), (2012866200,990498417846193,1), (2014324319,1450307038800209,1),
  (2039061600,2030057349440068,0), (2044329959,2751815720190434,0), (2051406000,614117839965193,1), (2065762559,995748485355059,0), (2069679600,1842299937145693,0), (2078622119,2118951876651584,0),
  (2082024000,3064958890940818,0), (2089304280,2391814855613593,0), (2124889200,2307361301865568,1), (2125909800,679464082571068,0), (2130915600,2126434728374443,1), (2136796319,3383565869572709,1),
  (2144076480,67827059281468,0), (2150647200,1547345496133693,0), (2156527800,1316268690048568,1), (2186125200,3251145708911818,0), (2187145800,3107460125206693,1), (2205312480,2660735505871468,1),
  (2207217719,1147467896993084,0), (2250423000,1620012113435818,0), (2286824519,2470051098576959,1), (2299314600,681487950869443,1), (2303737200,2422594878159943,1), (2334355200,1080450638184943,1),
  (2335813319,1825107956878334,0), (2354524200,1806198931406818,1), (2365818959,1642405002679184,1), (2387251559,1040724595524434,0), (2400111119,2658665198684084,1), (2403513000,2989998707325193,0),
  (2446378200,418364674751818,1), (2458285319,1779417940198334,0), (2472029280,292215807865468,1), (2476996200,3363942937590568,1), (2496183480,1289321098960843,1), (2508634800,3197412345545443,0),
  (2526801480,3410337342027718,1), (2528706719,1192444007162459,1), (2569870800,3151722328865443,1), (2571912000,1545051929820193,1), (2625226200,368685847091818,0), (2651421600,1408244778685693,1),
  (2655844200,1005490454569318,0), (2657302319,880609643321459,1), (2676013200,3545275191289318,1), (2706631200,389094507816193,0), (2712657600,43255530370693,1), (2721600119,2208904096990334,0),
  (2725818480,128509112684593,1), (2762900280,405013036544218,1), (2779774319,2484043666185209,1), (2824243200,3353528968014943,1), (2850195719,3051456560829959,0), (2860741800,1120658306137318,1),
  (2878908480,673933686802093,1), (2885479200,1163977699928068,0), (2891359800,932900893842943,0), (2929802519,3549477742641959,1), (2946715200,1448112491156818,0), (2977333200,435793059090568,1),
  (2978791319,3564184216760834,1), (2985255000,3380505568637068,1), (3008796959,742882799291684,1), (3030229559,2614888451452559,0), (3034146600,133207750709443,1), (3043089119,2583705015068459,1),
  (3058738200,2270238163313068,1), (3077925480,855265940500843,0), (3095382600,87517734029443,1), (3101263319,2529019776354584,1), (3119974200,2224548146633068,1), (3139161480,3283261983136468,0),
  (3150592200,1377141118521193,1), (3151612800,2552754766451068,0), (3171684719,2766607863090584,1), (3182230800,1210610526476068,1), (3206968200,1748667132129943,1), (3251291519,461118177678209,1),
  (3276126000,1349441545908943,1), (3300280319,1960036287386459,0), (3330285959,787858909461059,1), (3351718559,3484426581393809,0), (3364578119,1639206701511584,0), (3367980000,1445818924843318,1),
  (3405878280,3058603536537343,0), (3416871600,1661681589957568,0), (3422752319,595047039071459,1), (3430032480,922373152499593,0), (3441463200,5726711610568,0), (3493173719,3636145993031834,0),
  (3497839200,1366727148945568,1), (3528350280,2472486291314218,1), (3536379000,872147338318,1)
])

set_option maxRecDepth 4096 in
private def orb400 : Orbit := (3792985290950625, 46573344776368, [
  (185483639,2314866860674034,1), (228348839,286944026592659,0), (247325400,902816949030868,0), (321489000,1455824796750118,1), (382725000,3389083627522618,1), (506972639,2689667778752159,0),
  (520506000,3616105897901368,0), (549837839,2145956580260159,1), (551124000,1944136850017618,1), (568814400,1487506381232743,1), (599432400,1134836564983993,0), (660668400,1913708568075868,0),
  (673596000,1852756816657618,0), (704214000,1500087000408868,1), (721904400,548719319760868,1), (871326839,1861107882520784,0), (903231000,3000718485742618,1), (982157400,2993135212140868,0),
  (995085000,3262008268631368,0), (1149950639,635758747684034,1), (1192815839,2730646012462034,0), (1194102000,1629304078831993,1), (1255338000,1913438870060743,0), (1273028400,2941020036865243,0),
  (1285956000,901119437994493,1), (1334264400,3719892039957118,1), (1364882400,563711356483993,1), (1471439639,2824596109260284,1), (1514304839,3270359334494534,0), (1625135400,2843214844909618,1),
  (1792928639,3529221835247159,1), (1867698000,3435487550713243,0), (2114417639,3574197945416534,0), (2157282839,3195399150878909,1), (2189187000,227191691964493,1), (2478771839,2250900837322034,0),
  (2480058000,3638236999730743,0), (2497748400,1367570087447743,1), (2510676000,1636443143938243,0), (2571912000,3569701974710743,0), (2602530000,1732820522872618,0), (2757395639,1355376510394034,0),
  (2800260839,1141490119810784,1), (2880473400,2731131522741493,0), (2911091400,729337666948993,1), (2972327400,2662596497721493,0), (3078884639,2224914640335284,1), (3121749839,3330327481387034,1),
  (3153654000,1651435180661368,0), (3232580400,819289887287743,0), (3263198400,1126269686856493,1), (3400373639,2764627962367784,0), (3443238839,241967916423284,0), (3492833400,2274231355941493,1),
  (3536379000,46573344776368,1)
])

set_option maxRecDepth 4096 in
private def orb401 : Orbit := (5478756531373125, 12947259530224, [
  (29937600,5282989256374849,0), (68114639,3931173858889787,0), (169154039,2209278949029662,1), (180380639,800455840962287,1), (224532000,3926344781939599,1), (236513639,4713853363371662,0),
  (280665000,795626764012099,1), (281420039,4557317462475287,1), (310602600,586912229483599,1), (392931000,12947259530224,1)
])

set_option maxRecDepth 4096 in
private def orb402 : Orbit := (5478756531373125, 27244578340999, [
  (388919,766756280742962,1), (4558799,3530733045141812,1), (33679800,2531818992682999,1), (38238599,4783020252312812,1), (101428319,4523617902255962,0), (144448920,2855326521202174,1),
  (150504599,1652302234385312,0), (159417720,2750969253937924,0), (172957799,4313412549623687,1), (208882919,1996681216357337,0), (223462800,2382737182305499,0), (229090799,2748053540659937,0),
  (242562719,3248968423528337,0), (256714920,2072647016720299,1), (265015919,431322207393587,1), (280665000,809924082822874,0), (281053919,3897474298670462,1), (312847920,4420685530165924,1),
  (314344800,3314498497164874,0), (318903599,2434981738867187,0), (321148919,4344719729802962,1), (327816720,4316328262901674,1), (335728800,1600057677823624,0), (354828719,118250405600837,1),
  (368980920,1289967512238424,1), (370477800,183780479237374,1), (375036599,869622729903437,1), (383949720,1185610244974174,1), (384377400,4000274824901374,0), (392931000,27244578340999,0)
])

set_option maxRecDepth 4096 in
private def orb403 : Orbit := (5478756531373125, 53849494303624, [
  (13899600,3870343839967624,0), (21821519,2475658092109712,1), (69604920,3403717773486049,0), (73143119,1514080415174837,1), (89181119,4980232506451712,1), (133650000,3035485701853624,0),
  (134719200,4593390620298499,1), (157172400,4436854719402124,1), (196635719,2453295820553087,1), (223035120,5073434049714049,1), (239296799,387021928720937,1), (269438400,3654175214920249,1),
  (279168120,1942716031786549,1), (294564600,4653023344449499,1), (295429799,4300419451130312,0), (302486519,127619578664087,0), (308901719,4801334333998712,0), (313713119,4197553001969837,1),
  (317882999,1482773234995562,0), (331354919,1983688117863962,0), (358182000,1470126692889874,0), (392931000,53849494303624,1)
])

set_option maxRecDepth 4096 in
private def orb404 : Orbit := (5478756531373125, 99567916152724, [
  (56133000,2447606429598349,1), (98732639,1734721494533537,1), (112266000,4795644943043974,0), (143639039,1578185593637162,1), (154865639,169362485569787,0), (198336600,1456212390587974,0),
  (210998639,4082760007979162,0), (392931000,99567916152724,1)
])

set_option maxRecDepth 4096 in
private def orb405 : Orbit := (5478756531373125, 133787985986674, [
  (3246599,4928878831454087,0), (18643079,805275956412437,0), (59379599,3363519822490337,1), (64045080,5244312445727374,0), (65114280,1323460832799124,1), (74776079,4718673478821812,1),
  (88247999,5219588361690212,0), (98794080,3828035247141124,1), (120178080,2113594427799874,1), (121927799,993119037488087,1), (126739199,389337705459212,0), (164588879,4405601677029062,1),
  (168399000,1699146994950424,1), (176311080,4461632941245499,1), (178060799,4906516559897462,0), (182872199,4302735227868587,0), (187042079,1587955460894312,0), (209563200,4151542775660299,0),
  (220721879,2840242668065312,1), (224959680,1383093556950124,0), (232444080,1330914923317999,0), (239005199,2737376218904837,0), (255966480,2732283940866499,1), (265696200,1020824757732799,0),
  (276854879,1274883659101562,1), (280665000,916467490468549,0), (281092680,3731132070395749,0), (288577080,3678953436763624,1), (295138199,1172017209941087,0), (312099480,5080322454312124,0),
  (321829200,3368863271178424,0), (335233199,1619262641073587,1), (336798000,3264506003914174,0), (345779280,2106140337280999,0), (351271199,5085414732350462,0), (355441079,2370634965376187,1),
  (368912999,2871549848244587,0), (392931000,133787985986674,1)
])

set_option maxRecDepth 4096 in
private def orb406 : Orbit := (5478756531373125, 134282961167374, [
  (48648719,4822989498154337,0), (53460119,4219208166125462,1), (70032600,820059288903874,0), (93555119,4666453597257962,1), (98366519,4062672265229087,1), (126165600,3168097802349499,0),
  (134719200,4673824087162249,1), (154499519,2497313256265337,1), (157172400,4517288186265874,1), (165726119,1088490148197962,1), (166902120,2805829003132174,1), (168399000,1699641970131124,1),
  (189783000,5463957682162999,0), (205821119,1535735579330462,0), (217047719,126912471263087,1), (239500919,2788022786501462,0), (259708799,3539395110804062,1), (266765519,4845351769710962,0),
  (280665000,916962465649249,1), (294564600,4733456811313249,1), (302049000,4681278177681124,0), (322898519,3279992760747212,1), (325571400,603890663856499,1), (338294999,4635146417078687,0),
  (350269920,4266830744831674,0), (350697600,1602738793385749,1), (358182000,1550560159753624,1), (374220119,2318415083812337,0), (390258119,305810643716087,0), (392931000,134282961167374,0)
])

set_option maxRecDepth 4096 in
private def orb407 : Orbit := (5478756531373125, 229498901086474, [
  (21167039,4408824908265287,0), (32393639,3000001800197912,1), (142203600,4716861393449224,0), (392931000,229498901086474,0)
])

set_option maxRecDepth 4096 in
private def orb408 : Orbit := (5478756531373125, 280919358449749, [
  (32182920,3891680805792799,0), (43545719,2212614138937712,0), (47579400,1123231587082624,1), (55063800,1071052953450499,1), (63753599,2963986463240312,1), (86206799,146340247105562,1),
  (126943319,2704584113183462,0), (133358519,1899542337144962,0), (145945800,2002814268309874,1), (159845400,340552082600749,1), (167329800,288373448968624,0), (176019599,5312024976685937,0),
  (202078800,4350852781755499,0), (234397919,177647427284837,1), (239209319,5052622626629087,1), (250435919,3643799518561712,1), (271683720,2221964529564799,1), (290530919,4091044949694212,0),
  (295342319,3487263617665337,1), (303118200,907062962035249,1), (312847920,4674360310274674,1), (362701919,513081500634212,0), (384377400,4253949605010124,0), (392931000,280919358449749,0)
])

set_option maxRecDepth 4096 in
private def orb409 : Orbit := (5478756531373125, 300017150838424, [
  (3197999,910829413696712,0), (23405879,1662201737999312,1), (57629880,1541868631282999,1), (75368999,2811622496009837,0), (80083080,1385332730386624,1), (102536280,1228796829490249,0),
  (113218679,1349129936206562,1), (135146880,2175466325387374,0), (191279880,4523504838832999,0), (205276799,2945796125349587,1), (214802280,446117325008374,1), (238956599,4198083332520587,0),
  (243767999,3594302000491712,0), (248482080,2950691739350374,1), (299900999,2028942991527962,1), (351222599,1067365314593087,0), (351766800,3326377901501674,0), (359678880,610107316423624,0),
  (373675799,3728475629831462,1), (392931000,300017150838424,0)
])

set_option maxRecDepth 4096 in
private def orb410 : Orbit := (5478756531373125, 585947813556124, [
  (21384000,4350263525587999,1), (77517000,1219545507660499,1), (108864119,5439852317101712,1), (110769120,909455342075299,0), (112266000,5282024840447374,0), (124902119,3427247877005462,0),
  (162751799,1964755317202187,0), (181035119,1861888868041712,1), (181870920,3153136588256674,0), (221130119,2309134299174212,0), (246985200,4342809435069124,1), (254809919,3561421506345212,0),
  (279168120,2474814351039049,1), (280665000,1368627318037999,1), (288489719,4813708713516212,1), (325571400,1055555516245249,0), (333396119,4657172812619837,0), (353603999,5408545136922437,1),
  (359251200,3560129930587249,1), (367075919,430703488417712,1), (387283799,1182075812720312,0), (392931000,585947813556124,0)
])

set_option maxRecDepth 4096 in
private def orb411 : Orbit := (5478756531373125, 593372441266624, [
  (17826599,4931512806522812,1), (31298519,5432427689391212,0), (36109919,4828646357362337,1), (55063800,1383506036267374,1), (78586200,2784875053815874,1), (81016319,4672110456465962,0),
  (103712400,3783723183345124,1), (109884719,1049422464292712,1), (112266000,5289449468157874,1), (137149319,3106751447502212,1), (143564519,2301709671463712,0), (144448920,3421454384127799,1),
  (159417720,3317097116863549,0), (159845400,653005165417624,0), (166017719,4962819986702087,0), (168399000,2158731450230374,1), (186225599,235435779631562,0), (193282319,1541392438538462,1),
  (199697519,736350662499962,1), (215978400,3001043678863249,1), (249415319,5454789960947837,1), (264811799,1331187085906187,1), (272111400,5349082192308874,0), (303118200,1219516044852124,0),
  (334416719,266742959810837,1), (336798000,3724090459194124,0), (359251200,3567554558297749,0), (368980920,1856095375164049,0), (390549719,4180140482220212,0), (392931000,593372441266624,1)
])

set_option maxRecDepth 4096 in
private def orb412 : Orbit := (5478756531373125, 596193014121724, [
  (26195400,3152946062095849,0), (98392439,192255087677162,0), (165752039,2696829502019162,0), (224532000,4509590536531099,0), (250727400,1587587053132099,1), (278018039,5044868015464787,1),
  (306860400,3935625566577724,0), (322924439,4888332114568412,1), (334151039,3479509006501037,0), (392931000,596193014121724,0)
])

set_option maxRecDepth 4096 in
private def orb413 : Orbit := (5478756531373125, 686180287647874, [
  (9574319,4783479872123462,1), (20800919,3374656764056087,0), (33679800,3190754701989874,0), (38442719,1160791879950212,0), (55063800,1476313882648624,1), (56133000,3034218801093499,1),
  (60895919,3821902195188587,1), (94575719,5074189402359587,1), (134719200,5225721413642749,0), (150708719,3508830393395837,1), (168399000,2251539296611624,1), (170916599,4260202717698437,0),
  (184388519,4761117600566837,1), (189199919,4157336268537962,1), (190852200,2095003395715249,0), (256714920,2731582726027174,0), (279595800,5389711405057999,1), (283182599,1129484699770937,0),
  (296654519,1630399582639337,0), (303118200,1312323891233374,1), (319107719,4291509897877712,0), (328244400,2311172020762624,0), (336798000,3816898305575374,1), (352787519,65040573675587,1),
  (368980920,1948903221545299,0), (392931000,686180287647874,0)
])

set_option maxRecDepth 4096 in
private def orb414 : Orbit := (5478756531373125, 783252384494599, [
  (86070600,2922576363411724,0), (92609039,4025219143222787,0), (216101639,4964434548601037,1), (254469600,4487935372375474,0), (261008039,4807898647704662,1), (280665000,1565931888976474,1),
  (328367639,1833716530673537,1), (392931000,783252384494599,1)
])

set_option maxRecDepth 4096 in
private def orb415 : Orbit := (5478756531373125, 868702385530999, [
  (25174919,1801784738956712,1), (32182920,4479463832874049,0), (97345919,3702577821269837,1), (111196800,4006874493977374,0), (135195599,2240085261466562,1), (209611919,571859803342337,1),
  (223462800,3224194989495499,0), (256714920,2914104823910299,1), (271683720,2809747556646049,0), (314344800,4155956304354874,0), (339519719,706033432682087,1), (359727599,1457405756984687,1),
  (382180799,4118516072223062,1), (392931000,868702385530999,0)
])

set_option maxRecDepth 4096 in
private def orb416 : Orbit := (5478756531373125, 1057138651148599, [
  (26195400,3613891699122724,1), (129010439,2589791119192787,1), (185143439,1024432110229037,0), (336798000,4187856669076099,0), (364769039,398288506643537,1), (392931000,1057138651148599,0)
])

set_option maxRecDepth 4096 in
private def orb417 : Orbit := (5478756531373125, 1371131656749874, [
  (1069200,2929036575194749,1), (5540519,1791973623767837,1), (20936999,3147127280099312,0), (23522400,2772500674298374,0), (113335200,2146357070712874,1), (124221719,3334970361174962,0),
  (147015000,4650931485054874,1), (160914600,2988669299345749,0), (169128119,3178434460278587,0), (173939519,2574653128249712,1), (191921400,4337859683262124,1), (202807919,4430721667449587,1),
  (216619920,2522043232864174,0), (273180600,2205989794863874,0), (286205519,4922691641695337,0), (292620719,4117649865656837,1), (297432119,3513868533627962,1), (315073919,1300003649522087,0),
  (385446600,1423310290381999,1), (392931000,1371131656749874,1)
])

set_option maxRecDepth 4096 in
private def orb418 : Orbit := (5478756531373125, 1536645857451724, [
  (246379439,2382520262274662,1), (302512439,817161253310912,0), (336798000,4667363875379224,1), (392931000,1536645857451724,0)
])

set_option maxRecDepth 4096 in
private def orb419 : Orbit := (5478756531373125, 1644921678229849, [
  (26195400,4201674726203974,0), (32053439,1083210412937162,1), (43280039,5153143836242912,0), (138461400,3418995221722099,1), (144319439,3431248926382787,1), (155546039,2022425818315412,1),
  (250727400,2636315717240224,1), (267812039,4370464331761037,0), (280665000,2427601182711724,1), (392931000,1644921678229849,0)
])

set_option maxRecDepth 4096 in
private def orb420 : Orbit := (5478756531373125, 2308394660026474, [
  (56133000,4656433173472099,0), (86070600,4447718638943599,0), (138536039,118008810572162,1), (262028639,1057224215950412,0), (310602600,2882359629979849,0), (318161639,4970621738359787,0),
  (363068039,4814085837463412,1), (392931000,2308394660026474,1)
])

set_option maxRecDepth 4096 in
private def orb421 : Orbit := (5478756531373125, 3762384253332724, [
  (78320639,3312454883014787,0), (392931000,3762384253332724,0)
])

set_option maxRecDepth 4096 in
private def orb422 : Orbit := (5478756531373125, 3810438093792349, [
  (67774439,1537968860205287,0), (392931000,3810438093792349,0)
])

set_option maxRecDepth 4096 in
private def orb423 : Orbit := (9861761756471625, 226551869639243, [
  (2682839,3315082714653784,1), (21092519,6266543113866109,0), (27177239,8762903297233159,1), (38578680,5145738959231018,1), (40688039,9081219478916659,0), (41028120,3919932924227468,0),
  (57834119,9507393109499359,0), (58543679,783325913305009,0), (60857039,9232510999922284,1), (60895919,5418279397941484,1), (63918839,9002347540896784,0), (64297800,9854437853230118,0),
  (71033760,4125223880422793,0), (88452119,7205758519244359,1), (90016920,9417869743852718,1), (92330399,1911875217862684,1), (94536839,9702118702611409,0), (100660439,7955475033716284,0),
  (102876480,5340635436631643,1), (105325920,8831324154723218,0), (119886599,3699354339165559,1), (122131919,7675366221933484,0), (128216639,309964648828909,1), (128595600,8334245329505243,1),
  (128965079,4922555861908759,0), (135331560,2605031356697918,1), (149688119,8176528592392234,0), (152749919,228464628301984,1), (154314720,7468904969846468,0), (155772839,1668671519850409,1),
  (159583079,2192149021372384,0), (162644879,5392163564597884,0), (164958239,549408892492534,1), (167174280,1676581661499893,0), (169623720,1308320127059093,0), (172345439,5187002244759409,0),
  (187139279,3979628142675259,1), (187246199,4638569744543809,1), (190307999,7409812037487934,1), (192893400,3383874803529368,1), (199629360,7516422587193668,0), (199901639,4830620114655409,1),
  (206025239,5656609947448534,1), (217047719,9115743997770484,0), (218612520,4662395695277468,0), (220109519,1167680033680234,1), (220819079,4449235845364384,0), (220925999,5108177447232934,1),
  (223880879,7220478138308509,0), (226942679,3131364426750634,1), (229256039,1718787756896284,0), (231472080,7445517392558393,0), (233921520,6648483607836218,1), (244603919,7044272866540984,0),
  (251543999,7523037610073059,0), (254498879,4918843548053509,1), (257191200,5722632532336868,0), (259874039,8850142672831534,0), (278283719,7513880569230109,0), (282910320,6143608923522218,0),
  (288178679,5388451250742634,1), (291240479,8159693543686759,0), (295769880,5496552618552143,0), (298219320,6843380085236843,1), (300941039,6239443222722784,0), (321489000,1201034256642368,1),
  (324171839,4016710033296034,0), (324920279,8629301246375884,0), (328224960,5333582040306668,1), (347208120,5909733150641468,1), (360067680,2690043343983143,1), (362517120,3179326310105093,1),
  (365238839,5264960835719659,1), (368300639,7178658628101034,1), (376261319,7866550385478859,1), (377077799,4946691794529559,1), (379323119,8922703677297484,0), (380139599,5145300585785434,0),
  (382346039,2216237813499784,0), (382384919,9121312468553359,0), (385786800,1395930734042993,1), (392522760,5528478517707293,1), (398918639,5734568538408784,1), (411505920,4389540626916593,0),
  (416774279,7298436729268759,1), (422149439,2654290848419284,0), (426814920,8948262041163593,0), (432598439,6204176241097909,1), (441375599,4829753908089184,0), (444437399,5885907199907809,1),
  (446682719,157326204109,1), (447499199,6084515991163684,1), (450084600,7593638715382868,1), (452767439,5069151011259409,0), (456820560,1864424742575543,0), (457092839,3076551818049784,0),
  (460154639,4132705109868409,1), (463216439,4331313901124284,0), (471177119,4161661157939359,1), (475803720,9300931857412343,1), (478117199,6355514902596934,1), (481072079,5895182091984259,1),
  (486447239,5538758713948534,0), (491112720,6999297267157343,1), (508628279,5110027711598884,0), (514003439,1752198581593534,0), (514382400,3500812689969743,1), (524452439,4015767223428034,1),
  (535474919,5331040022343109,0), (540101520,1777927829748218,0), (542308079,5579635414288009,0), (545369879,6635788706106634,1), (548431679,6834397497362509,0), (550745039,4564276326945409,1),
  (552961080,2417188275622268,1), (555410520,4192787992588343,0), (569971199,1594472383238809,0), (572216519,5570484266006734,0), (575278319,4054004056137109,1), (576094799,6708184718845684,0),
  (578301239,2492805195715909,0), (578680200,1551847915963493,1), (585416160,5684395699627793,0), (585688439,9703032049671034,0), (591812039,4954982628806284,1), (599772719,3070240884495859,1),
  (604399320,7118091310525343,0), (608919239,1906259606586409,0), (615042839,3161021689660909,1), (617258880,7328579506118018,0), (619708320,5674001220833093,1), (622430039,8656159542490534,1),
  (634268999,2763851247642559,0), (637330799,2533687788617059,0), (639537239,5607436520270659,0), (642599039,2375867309275534,1), (642978000,8607100397866118,1), (643347479,6988458522355384,1),
  (649713960,2877886425058793,1), (664886999,33444407106184,0), (667948799,3233458950331684,0), (668697120,7312987787925968,0), (670155239,7593524432829409,1), (677027279,7458066225044509,0),
  (679340639,3901628303783284,0), (681556680,9667337234925518,1), (683666039,1480256860292284,1), (684006120,5440125447952343,1), (694688519,5796935411176984,1), (703873919,7679078535788734,1),
  (707275800,226551869639243,0)
])

set_option maxRecDepth 4096 in
private def orb424 : Orbit := (9861761756471625, 387146567017358, [
  (15036959,3776826204531454,0), (18098759,5690523996912829,0), (19663679,4381850867073754,1), (48716759,4246433907220579,0), (50281679,6796711029913879,0), (54840359,4214879239450954,1),
  (60011280,6371767733065883,0), (64297800,8728715799764108,1), (80899679,5352620940221629,0), (113014559,2843179269936079,1), (116076359,5185649312598829,1), (119138159,7099347104980204,1),
  (124309080,7852980961310633,0), (128595600,3778345273788233,0), (143632559,3114178181369329,0), (146694359,3312786972625204,1), (174250559,2527632592239829,1), (181939079,6761444048289004,0),
  (188606880,7619105188429883,0), (192893400,6117103002595733,1), (212557079,4888581708315379,1), (215618879,7231051750978129,1), (238548359,6698417208613204,0), (257191200,1595504726901233,0),
  (273793079,4573035030619129,0), (312031559,5462216694814954,0), (317202480,1148542138729133,1), (367143959,461729931793204,1), (373267559,8576848019369704,1), (381500280,3487299867536633,1),
  (385786800,7988109185641733,1), (400823759,931337634482329,0), (433006679,2037524667483379,0), (434503559,1400945337171454,1), (436068479,1807361208457879,0), (437565359,1170781878145954,0),
  (439130279,290880998588254,0), (445798080,8827463348313758,0), (450084600,3895283160228608,0), (497304479,9638487286107754,0), (510095880,9022359825714383,0), (514382400,1946318386222358,0),
  (534046079,3446347775550754,1), (563099159,4168475316260329,1), (567725879,3915955478239879,0), (574393680,5358306050582633,1), (578680200,9001570868124983,1), (601405679,4385563180929004,0),
  (627396959,2336448428694454,0), (628961879,5744270051950504,1), (630458759,5107690721638579,0), (638691480,1265480025169508,0), (642978000,621022339898108,0), (688632959,3307218501842329,1),
  (702989280,9178277007634883,1), (707275800,387146567017358,0)
])

set_option maxRecDepth 4096 in
private def orb425 : Orbit := (9861761756471625, 424616188196348, [
  (14703239,6663248829187024,0), (20826839,6631694161417399,0), (45321239,4790386489213399,0), (55724760,4052289287546648,1), (64297800,619512665596973,1), (120022560,3818413514665898,0),
  (128595600,6817220646936848,0), (140168999,6902858064577549,0), (184320360,2298220990941023,1), (192893400,2724394621523723,1), (210658439,6939816211403149,0), (238146599,9828161382514549,0),
  (241208399,8311681172644924,1), (257191200,775429847517473,1), (268764599,666170787757549,0), (274956239,6822878324962774,1), (302444399,1135778490446674,1), (302512439,2178773692045024,1),
  (305506199,905615031421174,0), (308567999,9250896578023174,0), (308636039,7292486027651899,1), (312915960,9548369950244273,1), (321489000,7830682329420098,0), (339185999,1375222734110299,0),
  (339254039,1131901184864524,0), (377213760,5026771674549773,1), (385786800,9311895557664848,1), (400421999,9206348811760174,0), (406613639,2071116590242774,0), (431108039,1087353418601524,1),
  (434169839,4287367961827024,1), (437231639,4057204502801524,1), (450084600,9078019784784098,0), (467781599,283802460666799,0), (495337799,2071281581969674,0), (505809360,1557614376818648,0),
  (514382400,7557827261059223,0), (529085639,6585290238226774,0), (532147439,2496176526668899,1), (535209239,5696191069894399,0), (562697399,3010496987347924,1), (562765439,7054897940915899,0),
  (565759199,5781739280292049,1), (570107160,7326550107877148,1), (578680200,2607456735083348,1), (596377199,3480104690037049,0), (620871599,1638797017833049,1), (623933399,3981267060495799,1),
  (626995199,5894964852877174,0), (634404960,5377585333870898,0), (654551399,2108404720522174,1), (660743039,5692478756039149,1), (688231199,2578012423211299,1), (698702760,2571076059301898,0),
  (707275800,424616188196348,0)
])

set_option maxRecDepth 4096 in
private def orb426 : Orbit := (16436269594119375, 324661388088227, [
  (12247200,14945609506990352,0), (19051319,3687268969665376,1), (22453200,10812566748145352,1), (33407759,6430627660763401,1), (43545719,4015808745855001,1), (59875319,12572073463230376,1),
  (63957719,14175174329722501,1), (71442119,13183780290712126,1), (83008800,6203935336511102,0), (85390319,8120390431809751,0), (86751000,5212541297500727,1), (89472719,10438111715437501,0),
  (93214800,15648680503242977,1), (99746759,144442865873401,1), (111721680,7887304678140077,1), (112266119,5632315190157751,0), (119410200,8708922230170352,0), (120158759,14591530952554651,0),
  (126214319,10573611171154126,0), (127575000,7975121524782602,0), (137781000,8844421685886977,1), (150708719,897465107445001,0), (155811719,5581167754818751,1), (158193119,16342340662554001,1),
  (179965800,10531874572756727,1), (186497759,9734586991935901,1), (190171800,11401174733861102,1), (192553319,4287426376264126,1), (193914000,10409780694850727,1), (195955200,1293575304308477,1),
  (196635719,5175906825620626,0), (212965319,2298244868826001,0), (219429119,5372453220290251,1), (244944000,5466216077609477,1), (244944119,13783937697310876,0), (262974719,2462824116408751,1),
  (273248759,7890804443828401,1), (301077000,7031575086573227,1), (305635680,2965395225054452,0), (313324200,10218596531305352,0), (334484759,11927945761412776,0), (336253680,14148740713995077,0),
  (365034719,7523945339066251,0), (372519119,6532551300055876,0), (392386680,15714099722958827,0), (392931119,9545712712567126,0), (406879319,14487008693563501,1), (427291319,16070929271803501,0),
  (430693200,9853552335539102,0), (438858000,544306624523852,1), (451785719,8538644459501251,1), (459270119,7547250420490876,0), (481042800,14380306602699227,1), (507238200,7440548329626602,1),
  (519961680,4069808596991327,0), (534454319,14381826467664751,1), (535815000,1299143775091352,1), (540373680,5093788502064452,0), (540918119,8880589813501501,0), (566433000,1763183006997602,0),
  (579360719,8433462233602501,1), (588205800,3855896823065477,0), (595690319,1982698191129751,1), (618823800,4319936054971727,0), (622566000,3328542015961352,1), (625287719,5565699780421876,0),
  (635561759,15996023027790901,1), (637330680,2990143984089452,1), (645699719,11437342861475626,0), (647536680,16007991236499452,1), (653184000,1648719996460727,0), (695368800,9053136220415477,0),
  (707956319,3548057200093501,1), (713875680,12011066652346952,0), (722312759,14152240479683401,1), (729729000,4238058910497602,1), (736192800,13244957281968602,0), (739935000,12253563242958227,0),
  (752182200,14725964270554727,1), (752862719,14035962560150626,1), (760347000,7560579810946352,1), (762388200,6305199008895977,1), (764905680,11355224537919452,1), (775656119,8515545617735251,0),
  (780759000,13586902635968852,0), (793686719,7913738293867501,1), (798789719,6165857187020626,1), (801171119,6922344254857126,1), (802531800,5674930612137977,0), (803960759,1907791947117151,0),
  (814098719,13785381374921251,1), (815119319,1858954395954751,1), (821583119,12793987335910876,0), (822943800,3125808431532977,0), (831244680,4499818285224452,1), (851656680,16243104447331952,0),
  (857304000,11888519047191977,1), (859345200,9203897410870352,1), (860025719,12346859756011876,0), (867510000,12757819208296352,0), (879757200,5940154813129727,0), (890711759,64009399009651,0),
  (896767319,6050775457507876,1), (899488800,12146731099790477,0), (905952719,9479097302831251,0), (911123759,15225717902826526,0), (916226759,3473150956080901,0), (928746119,15392607034585876,0),
  (930106800,10466909080289852,0), (935890200,7505513822093477,0), (942694319,12473078427090376,1), (946776719,1927632202276876,0), (948613680,4134774089458202,0), (949158119,15547286778554626,0),
  (957050759,3067890026882776,0), (963106319,4766933582567251,0), (966508200,8684173471135352,0), (969570119,9270382768302751,1), (976714200,4551130712290352,1), (977462759,6081051439394026,0),
  (995085000,6830491419413852,1), (995085119,5533320154017751,1), (1003930319,2932431819097876,1), (1016857800,4635482732667977,1), (1024342319,6660213648744751,0), (1027063800,11936366647992977,0),
  (1033527719,1513090488440626,0), (1037269800,16378768894775477,1), (1041012000,15387374855765102,1), (1043053200,14131994053714727,0), (1045570680,2745749988618827,0), (1053259200,4996608374920352,1),
  (1065982680,1625868642285077,0), (1076733119,16156724969791501,0), (1115175719,4275670715722501,0), (1120278719,383928357468751,1), (1143072119,9870540174901501,0), (1144432800,5139738698006102,0),
  (1148175000,4148344658995727,0), (1150964759,4537347594585901,1), (1158381000,15736951077134477,0), (1164844800,5449098185943602,1), (1170628200,14636250019052852,1), (1178793000,324661388088227,1)
])

set_option maxRecDepth 4096 in
private def orb427 : Orbit := (16436269594119375, 446126726082227, [
  (30618000,9485610963615977,1), (61236000,14237372698335977,0), (78003119,14332132530872251,1), (93312119,6944627958924751,0), (98415119,13057571440569751,1), (159651119,2087683998306001,0),
  (168399000,5142203752973477,1), (185166119,10499168475326626,1), (205578119,8509986967888501,1), (275562000,11054063567459102,1), (292329119,13812408591137251,1), (321489000,8177020329640352,1),
  (353565119,12847206988772251,1), (372519000,15382002803704727,1), (382725000,16251302964809102,1), (394389119,3151880636811001,1), (419904119,5846401776746626,0), (460728119,16160447104582876,0),
  (479682000,5572213441206602,1), (489888000,12873097356531602,1), (506655119,4717239645774751,1), (546021000,14438456365495352,1), (566433000,11889334184890352,1), (567891119,6610519711952251,1),
  (586845000,2908628250064727,0), (597051000,5207169245440352,0), (608715119,8349120034161001,0), (613818119,10174341012992251,0), (673596000,2794165239527852,1), (720981119,9914479043124751,1),
  (770553000,4263622807230977,0), (782217119,12522379526437876,1), (848556119,10523917234361626,1), (887922000,13903264451363477,0), (889380119,12262517556570376,0), (908334000,14212623939300977,0),
  (918540000,10079581180455977,0), (950616119,14870418039883501,1), (964467000,15777982948264727,0), (974673000,11644940189419727,0), (984879000,3224174927760977,0), (995085000,10525058843085977,0),
  (1016955119,12871955747807251,0), (1025703000,4557514320771602,0), (1042470119,13422615636336001,0), (1057779119,14610556070016001,0), (1081836000,6122873329735352,1), (1144530119,12766773521908501,0),
  (1149633119,16021235335011001,1), (1178793000,446126726082227,1)
])

set_option maxRecDepth 4096 in
private def orb428 : Orbit := (16436269594119375, 490802819243927, [
  (11981639,14087610208502926,0), (66339000,14359388663482052,0), (96957000,1245639969811427,0), (98732639,12243827660395426,0), (163296000,12255744145507052,0), (165071639,15247708288268551,0),
  (183708000,3275038210681427,1), (193914000,5573579206057052,0), (205895639,8410863604849801,0), (272234639,1410058392824176,1), (338573639,7987041106375426,1), (387828000,2080910587242677,0),
  (399809639,14882664092502301,1), (466148639,5737997629069801,1), (494991000,9422011235999552,0), (591948000,10891468803702677,1), (602154000,15333871050485177,1), (622566000,4923924281388302,0),
  (632772000,15797910282391427,0), (634547639,8086036142515426,0), (654959639,14672299640704801,1), (680474639,2359792020792301,0), (741710639,7826174172647926,0), (808049639,6542332297707301,0),
  (816480000,716635245438302,0), (894800639,8986272252413551,1), (915212639,11999433664924801,1), (944055000,5508613713590177,0), (976448639,8890370811152926,1), (1051218000,11420473528075802,0),
  (1063199639,11334310765859176,0), (1071630000,1010526758978927,1), (1088714639,10455729820116676,1), (1104023639,4497466082440426,0), (1117557000,5994308109652052,1), (1127763000,2575885767942677,1),
  (1168587000,11770049749445177,0), (1178793000,490802819243927,1)
])

set_option maxRecDepth 4096 in
private def orb429 : Orbit := (16436269594119375, 519461620314827, [
  (31570679,220682793011776,1), (47346120,13906908018665852,0), (66339000,10100324961739202,0), (70577039,5926285271187376,1), (75680039,12753849169968001,0), (76545000,964939282944827,1),
  (77497679,6642985762594276,1), (86751000,5407341529727327,0), (96957000,14852086696459202,0), (107163000,11433664354749827,0), (118321679,14813169839023651,1), (127575000,8169921757009202,1),
  (136916039,3213202561975501,1), (159145679,830120984248651,0), (164715120,9968761737221477,1), (214326000,10913940415014827,0), (225484679,10980205783478026,0), (244079039,15101887683413626,0),
  (251466120,6281196641006477,1), (266308679,1284879431516776,0), (280665000,8346256665133577,1), (301077000,7226375318799827,0), (305315039,5561241075421126,1), (310418039,10244943722794876,0),
  (317805120,12288957896752727,1), (348423120,12752997128658977,1), (351242039,9839682793596751,1), (387828000,2824189805449202,1), (398986679,2290297767313651,1), (417581039,7126600084384876,0),
  (428652000,12018353786951702,0), (437993039,10854381914031751,0), (455586120,13662514023195227,1), (465325679,5294178395186776,1), (465792120,5241748761536477,0), (475998120,12542632676861477,0),
  (480634679,6482118828866776,1), (505197000,14607692700988577,1), (519641039,12187721307042376,0), (524744039,2579015611703626,1), (542337120,2114124338488352,1), (565568039,10749199688133001,0),
  (567385679,4638336280759276,1), (572488679,7892798093861776,0), (606392039,13202420427477376,1), (632772000,5821883243563577,1), (669912120,7620723223775852,0), (672731039,6916235632587376,1),
  (690324120,11503184797391477,1), (729729000,4432859142724202,0), (740887679,10240836607307401,0), (746457120,13068543806355227,1), (759482039,70110164530501,1), (761299679,10395516351276151,0),
  (766869120,8375560374343352,0), (777075120,1384035946955852,1), (779894039,10229475748398001,0), (781711679,4118612341024276,0), (797487120,8839599606249602,1), (800306039,16101118829451751,1),
  (827638679,9111674476335526,1), (853620120,10404958615213352,0), (893977679,5683971349988026,0), (934801679,14568775843553026,0), (944055000,14827337937424202,0), (953396039,10829633154996751,0),
  (955213679,4718769747623026,1), (970989120,2893710248090852,0), (975625679,2729588240184901,0), (984879000,14016816079027952,0), (991401120,14636996410198352,1), (1016449679,10899772316614276,0),
  (1030806000,11139772841209202,0), (1051218000,8590650660604202,0), (1055456039,3027586869213001,1), (1082788679,13903652944487401,0), (1092042000,2777785882258577,0), (1098564120,3397966213428977,1),
  (1118976120,3707325701366477,1), (1148175000,4343144891222327,1), (1167722039,4592945878176751,1), (1178793000,519461620314827,1)
])

set_option maxRecDepth 4096 in
private def orb430 : Orbit := (16436269594119375, 810336797006927, [
  (77980439,11460254450726176,1), (83083439,7568512092472426,0), (96957000,15142961873151302,0), (123907439,5734010329003051,0), (204120000,6047792927788802,0), (214326000,11204815591706927,1),
  (234738000,15087277165322552,1), (255150000,10394293733310677,1), (271894439,9356609932751176,0), (292306439,8082048842448676,0), (297409439,12765751489822426,1), (338233439,12360490560624301,0),
  (341901000,12423691974180677,1), (424984439,13375189681059301,0), (438858000,1029982033442552,0), (459270000,4912443607058177,0), (465808439,15113790003268051,0), (469476000,12213327522383177,0),
  (556227000,7811142009032552,1), (618898439,16273888083033676,1), (639310439,2850779901425551,0), (680134439,7447861892176801,0), (766885439,12750283515425551,1), (828121439,11785081913060551,0),
  (847098000,10075653460735052,1), (874048439,3200356122794926,1), (974673000,9865289008937552,1), (981211439,3655114570063051,0), (984879000,14307691255720052,0), (1005291000,3897744486623177,0),
  (1092042000,3068661058950677,1), (1102248000,14657267477089427,1), (1129198439,13709297928031801,1), (1178793000,810336797006927,1)
])

set_option maxRecDepth 4096 in
private def orb431 : Orbit := (49308808782358125, 1, [
  (123930119,27340592258141663,1), (151729319,1795424049957038,0), (181939079,20741341554020588,1), (185483639,46172445481675013,0), (216101639,7490135109970013,1), (241276439,7556750519705888,1),
  (271894439,46053445198648388,1), (274201319,12143498921466413,0), (278283719,8272174289416538,0), (307638119,46078496442516038,1), (308998919,6913172790311288,1), (444913679,3793803846169838,0),
  (445419119,37085416128172913,1), (476037119,15553995767722913,1), (476354639,32427603432611888,0), (477397919,25697480897876288,1), (503428079,43349332932493088,1), (506149679,33622245673103588,1),
  (508015919,32036256805715663,1), (532147439,4531214727677138,0), (537273119,38950853840436038,1), (538633919,29799587707927538,0), (564664079,30300549731289338,1), (567385679,1278711209237963,1),
  (567891119,45289629748275413,1), (595690319,19744461540090788,0), (598826639,40631817052714388,0), (599772719,28736304416482163,0), (624001439,29979126205415888,0), (628621679,41826459293206088,0),
  (630487919,5938690403308163,1), (766908119,12528459975694163,0), (768171719,47520612524047163,1), (792666119,17861080977527288,1), (797843639,7870647280133138,1), (798886919,24722998510873163,0),
  (823284119,2761244371297913,0), (829407719,6601633054554038,0), (853636439,24995344854742763,1), (858256679,397036668616088,0), (860025719,45098327733496538,1), (860122919,954909052635038,1),
  (890643719,29998491127267163,1), (914872439,33385174167607763,1), (921261719,36337267035106538,1), (950616119,44129531668509788,0), (951879719,34100597937318413,1), (1088397119,32992590102759788,1),
  (1089660719,5812766360313413,0), (1089757919,28129046473065038,0), (1144507439,26257531565527763,0), (1149950639,8947218298155638,1), (1150993919,2217095763420038,0), (1175391119,27420289154796038,0),
  (1206009119,27327481308414788,0), (1210363679,37919248960555463,1), (1210869119,15470468705979788,0), (1211186639,25912492616648138,1), (1212229919,6319202573471288,1), (1238668319,39234109280153288,0),
  (1240981679,27107134857139838,1), (1241487119,21809244613819163,1), (1271599679,12007298250910463,1), (1273368719,5255919282025913,0), (1409886119,40593552721384163,0), (1435378439,14656550767871513,1),
  (1466262119,43689504625429163,1), (1468303319,12811715415411413,0), (1471439639,33699070928035013,1), (1472385719,4652668280547788,1), (1498921319,4143462563402663,0), (1531852679,26225460316517963,1),
  (1559749079,7989543461236838,0), (1590367079,14328319369076213,1), (1731375119,9605012814684788,1), (1758766079,33112627476641213,1), (1763353919,4648661338608788,0), (1789792319,33275845542477038,1),
  (1793874719,29404520910427163,0), (1818103439,2777146431071513,1), (1820002079,22207705526844338,0), (1820410319,13888286433433913,1), (1848721439,9115922338910888,0), (1885728719,5543623605807788,1),
  (1885825919,32147626221373163,0), (1909957439,47519809171472138,0), (1910223119,33768345847273538,1), (1914577679,3626749722683588,0), (1915083119,47637668261721038,0), (2054127719,24327931713372788,1),
  (2080663319,34538032253262038,1), (2084745719,652650101515913,1), (2084842919,42263681476929413,0), (2109240119,31021233594388538,1), (2115363719,559842255134663,1), (2139592439,1802664044068388,0),
  (2139858119,20209119490972913,0), (2141899319,38640139063313288,1), (2144718119,6208245637131038,0), (2146078919,27071037024318788,1), (2170476119,5109282884743538,1), (2172109079,10421109036425588,1),
  (2174830679,11413328034070463,1), (2175653639,1550432941570013,1), (2201094119,11448058792582913,1), (2202727079,48917803715368088,1), (2206271639,25040098860664388,1), (2207217719,47446366246942163,1),
  (2231446439,7955824259145263,0), (2233753319,14779241758693913,0), (2236066679,26234741101156088,1), (2374670639,43824406968229388,1), (2404971119,35433436462586663,0), (2405288639,5142096596524388,0),
  (2430729119,19327444950351038,1), (2432362079,9632242342184963,1), (2435906639,30775623767025638,1), (2461347119,42817110869445413,1), (2462980079,7395573244396838,0), (2463388319,9795460408020788,1),
  (2465701679,31970266007517338,0), (2466207119,15953069507162288,1), (2467470719,5924135775970913,0), (2467567919,19664970883095038,1), (2497142639,11295256811601263,0), (2527443119,32918343825654788,0),
  (2554834079,32843484722135588,0), (2559421919,8667241086916913,0), (2695842119,2393843150861663,1), (2696159639,8548144558716263,0), (2697105719,39529856950621538,0), (2721334439,2183176214231513,1),
  (2726460119,36602815326990413,0), (2756572679,48239481478150463,0), (2782570439,17004589281317138,0), (2782836119,7540848459932288,1), (2815087079,8472144262419338,1), (2817808679,39478420779760463,0),
  (2818631639,36047109441480638,1), (2848932119,6217526421769163,1), (2849249639,27378856589471888,1), (3016825679,6717251007179213,0), (3017331119,25001834529334163,0), (3044722079,44221726688476838,0),
  (3047949119,35628332939987288,0), (3073441439,3259747232254013,0), (3075748319,10083164731802663,0), (3078061679,21538664074264838,0), (3105958079,35460665990086838,1), (3106366319,35716691902303913,1),
  (3109185119,11860243481749163,0), (3110545919,6996699852054413,1), (3165561119,29963224145642288,1), (3167602319,16236324946879538,0), (3169915679,8397073026679838,0), (3171781919,30393557924767538,1),
  (3196179119,6287942533785413,0), (3338314679,27181381134244838,0), (3340083719,41868614679429038,0), (3364312439,30248268959921513,0), (3364578119,25072250641350413,0), (3366619319,13489212693994538,0),
  (3370798919,6207833157813788,1), (3399550679,35571210447109838,1), (3430674119,19461206100373538,0), (3431937719,3000688614961538,0), (3432034919,44611719990375038,1), (3458473319,43224846674547038,1),
  (3461609639,14803393404812513,1), (3489091319,40988177576758913,0), (3491404679,15998035645304213,0), (3493173719,32829130441895288,1), (3517668119,7457321398189163,0), (3522845639,3898471455015638,1),
  (3536379000,1,0)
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

private def orbList_130 : List Orbit := [orb260, orb261]
private lemma orbList_130_ok : ∀ o ∈ orbList_130, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_131 : List Orbit := [orb262, orb263]
private lemma orbList_131_ok : ∀ o ∈ orbList_131, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_132 : List Orbit := [orb264, orb265]
private lemma orbList_132_ok : ∀ o ∈ orbList_132, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_133 : List Orbit := [orb266, orb267]
private lemma orbList_133_ok : ∀ o ∈ orbList_133, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_134 : List Orbit := [orb268, orb269]
private lemma orbList_134_ok : ∀ o ∈ orbList_134, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_135 : List Orbit := [orb270, orb271]
private lemma orbList_135_ok : ∀ o ∈ orbList_135, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_136 : List Orbit := [orb272, orb273]
private lemma orbList_136_ok : ∀ o ∈ orbList_136, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_137 : List Orbit := [orb274, orb275]
private lemma orbList_137_ok : ∀ o ∈ orbList_137, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_138 : List Orbit := [orb276, orb277]
private lemma orbList_138_ok : ∀ o ∈ orbList_138, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_139 : List Orbit := [orb278, orb279]
private lemma orbList_139_ok : ∀ o ∈ orbList_139, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_140 : List Orbit := [orb280, orb281]
private lemma orbList_140_ok : ∀ o ∈ orbList_140, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_141 : List Orbit := [orb282, orb283]
private lemma orbList_141_ok : ∀ o ∈ orbList_141, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_142 : List Orbit := [orb284, orb285]
private lemma orbList_142_ok : ∀ o ∈ orbList_142, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_143 : List Orbit := [orb286, orb287]
private lemma orbList_143_ok : ∀ o ∈ orbList_143, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_144 : List Orbit := [orb288, orb289]
private lemma orbList_144_ok : ∀ o ∈ orbList_144, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_145 : List Orbit := [orb290, orb291]
private lemma orbList_145_ok : ∀ o ∈ orbList_145, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_146 : List Orbit := [orb292, orb293]
private lemma orbList_146_ok : ∀ o ∈ orbList_146, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_147 : List Orbit := [orb294, orb295]
private lemma orbList_147_ok : ∀ o ∈ orbList_147, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_148 : List Orbit := [orb296, orb297]
private lemma orbList_148_ok : ∀ o ∈ orbList_148, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_149 : List Orbit := [orb298, orb299]
private lemma orbList_149_ok : ∀ o ∈ orbList_149, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_150 : List Orbit := [orb300, orb301]
private lemma orbList_150_ok : ∀ o ∈ orbList_150, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_151 : List Orbit := [orb302, orb303]
private lemma orbList_151_ok : ∀ o ∈ orbList_151, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_152 : List Orbit := [orb304, orb305]
private lemma orbList_152_ok : ∀ o ∈ orbList_152, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_153 : List Orbit := [orb306, orb307]
private lemma orbList_153_ok : ∀ o ∈ orbList_153, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_154 : List Orbit := [orb308, orb309]
private lemma orbList_154_ok : ∀ o ∈ orbList_154, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_155 : List Orbit := [orb310, orb311]
private lemma orbList_155_ok : ∀ o ∈ orbList_155, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_156 : List Orbit := [orb312, orb313]
private lemma orbList_156_ok : ∀ o ∈ orbList_156, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_157 : List Orbit := [orb314, orb315]
private lemma orbList_157_ok : ∀ o ∈ orbList_157, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_158 : List Orbit := [orb316, orb317]
private lemma orbList_158_ok : ∀ o ∈ orbList_158, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_159 : List Orbit := [orb318, orb319]
private lemma orbList_159_ok : ∀ o ∈ orbList_159, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_160 : List Orbit := [orb320, orb321]
private lemma orbList_160_ok : ∀ o ∈ orbList_160, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_161 : List Orbit := [orb322, orb323]
private lemma orbList_161_ok : ∀ o ∈ orbList_161, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_162 : List Orbit := [orb324, orb325]
private lemma orbList_162_ok : ∀ o ∈ orbList_162, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_163 : List Orbit := [orb326, orb327]
private lemma orbList_163_ok : ∀ o ∈ orbList_163, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_164 : List Orbit := [orb328, orb329]
private lemma orbList_164_ok : ∀ o ∈ orbList_164, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_165 : List Orbit := [orb330, orb331]
private lemma orbList_165_ok : ∀ o ∈ orbList_165, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_166 : List Orbit := [orb332, orb333]
private lemma orbList_166_ok : ∀ o ∈ orbList_166, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_167 : List Orbit := [orb334, orb335]
private lemma orbList_167_ok : ∀ o ∈ orbList_167, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_168 : List Orbit := [orb336, orb337]
private lemma orbList_168_ok : ∀ o ∈ orbList_168, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_169 : List Orbit := [orb338, orb339]
private lemma orbList_169_ok : ∀ o ∈ orbList_169, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_170 : List Orbit := [orb340, orb341]
private lemma orbList_170_ok : ∀ o ∈ orbList_170, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_171 : List Orbit := [orb342, orb343]
private lemma orbList_171_ok : ∀ o ∈ orbList_171, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_172 : List Orbit := [orb344, orb345]
private lemma orbList_172_ok : ∀ o ∈ orbList_172, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_173 : List Orbit := [orb346, orb347]
private lemma orbList_173_ok : ∀ o ∈ orbList_173, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_174 : List Orbit := [orb348, orb349]
private lemma orbList_174_ok : ∀ o ∈ orbList_174, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_175 : List Orbit := [orb350, orb351]
private lemma orbList_175_ok : ∀ o ∈ orbList_175, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_176 : List Orbit := [orb352, orb353]
private lemma orbList_176_ok : ∀ o ∈ orbList_176, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_177 : List Orbit := [orb354, orb355]
private lemma orbList_177_ok : ∀ o ∈ orbList_177, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_178 : List Orbit := [orb356, orb357]
private lemma orbList_178_ok : ∀ o ∈ orbList_178, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_179 : List Orbit := [orb358, orb359]
private lemma orbList_179_ok : ∀ o ∈ orbList_179, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_180 : List Orbit := [orb360, orb361]
private lemma orbList_180_ok : ∀ o ∈ orbList_180, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_181 : List Orbit := [orb362, orb363]
private lemma orbList_181_ok : ∀ o ∈ orbList_181, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_182 : List Orbit := [orb364, orb365]
private lemma orbList_182_ok : ∀ o ∈ orbList_182, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_183 : List Orbit := [orb366, orb367]
private lemma orbList_183_ok : ∀ o ∈ orbList_183, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_184 : List Orbit := [orb368, orb369]
private lemma orbList_184_ok : ∀ o ∈ orbList_184, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_185 : List Orbit := [orb370, orb371]
private lemma orbList_185_ok : ∀ o ∈ orbList_185, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_186 : List Orbit := [orb372, orb373]
private lemma orbList_186_ok : ∀ o ∈ orbList_186, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_187 : List Orbit := [orb374, orb375]
private lemma orbList_187_ok : ∀ o ∈ orbList_187, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_188 : List Orbit := [orb376, orb377]
private lemma orbList_188_ok : ∀ o ∈ orbList_188, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_189 : List Orbit := [orb378, orb379]
private lemma orbList_189_ok : ∀ o ∈ orbList_189, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_190 : List Orbit := [orb380, orb381]
private lemma orbList_190_ok : ∀ o ∈ orbList_190, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_191 : List Orbit := [orb382, orb383]
private lemma orbList_191_ok : ∀ o ∈ orbList_191, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_192 : List Orbit := [orb384, orb385]
private lemma orbList_192_ok : ∀ o ∈ orbList_192, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_193 : List Orbit := [orb386, orb387]
private lemma orbList_193_ok : ∀ o ∈ orbList_193, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_194 : List Orbit := [orb388, orb389]
private lemma orbList_194_ok : ∀ o ∈ orbList_194, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_195 : List Orbit := [orb390, orb391]
private lemma orbList_195_ok : ∀ o ∈ orbList_195, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_196 : List Orbit := [orb392, orb393]
private lemma orbList_196_ok : ∀ o ∈ orbList_196, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_197 : List Orbit := [orb394, orb395]
private lemma orbList_197_ok : ∀ o ∈ orbList_197, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_198 : List Orbit := [orb396, orb397]
private lemma orbList_198_ok : ∀ o ∈ orbList_198, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_199 : List Orbit := [orb398, orb399]
private lemma orbList_199_ok : ∀ o ∈ orbList_199, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_200 : List Orbit := [orb400, orb401]
private lemma orbList_200_ok : ∀ o ∈ orbList_200, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_201 : List Orbit := [orb402, orb403]
private lemma orbList_201_ok : ∀ o ∈ orbList_201, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_202 : List Orbit := [orb404, orb405]
private lemma orbList_202_ok : ∀ o ∈ orbList_202, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_203 : List Orbit := [orb406, orb407]
private lemma orbList_203_ok : ∀ o ∈ orbList_203, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_204 : List Orbit := [orb408, orb409]
private lemma orbList_204_ok : ∀ o ∈ orbList_204, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_205 : List Orbit := [orb410, orb411]
private lemma orbList_205_ok : ∀ o ∈ orbList_205, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_206 : List Orbit := [orb412, orb413]
private lemma orbList_206_ok : ∀ o ∈ orbList_206, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_207 : List Orbit := [orb414, orb415]
private lemma orbList_207_ok : ∀ o ∈ orbList_207, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_208 : List Orbit := [orb416, orb417]
private lemma orbList_208_ok : ∀ o ∈ orbList_208, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_209 : List Orbit := [orb418, orb419]
private lemma orbList_209_ok : ∀ o ∈ orbList_209, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_210 : List Orbit := [orb420, orb421]
private lemma orbList_210_ok : ∀ o ∈ orbList_210, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_211 : List Orbit := [orb422, orb423]
private lemma orbList_211_ok : ∀ o ∈ orbList_211, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_212 : List Orbit := [orb424, orb425]
private lemma orbList_212_ok : ∀ o ∈ orbList_212, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_213 : List Orbit := [orb426, orb427]
private lemma orbList_213_ok : ∀ o ∈ orbList_213, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_214 : List Orbit := [orb428, orb429]
private lemma orbList_214_ok : ∀ o ∈ orbList_214, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbList_215 : List Orbit := [orb430, orb431]
private lemma orbList_215_ok : ∀ o ∈ orbList_215, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73 ++ (orbList_74 ++ (orbList_75 ++ (orbList_76 ++ (orbList_77 ++ (orbList_78 ++ (orbList_79 ++ (orbList_80 ++ (orbList_81 ++ (orbList_82 ++ (orbList_83 ++ (orbList_84 ++ (orbList_85 ++ (orbList_86 ++ (orbList_87 ++ (orbList_88 ++ (orbList_89 ++ (orbList_90 ++ (orbList_91 ++ (orbList_92 ++ (orbList_93 ++ (orbList_94 ++ (orbList_95 ++ (orbList_96 ++ (orbList_97 ++ (orbList_98 ++ (orbList_99 ++ (orbList_100 ++ (orbList_101 ++ (orbList_102 ++ (orbList_103 ++ (orbList_104 ++ (orbList_105 ++ (orbList_106 ++ (orbList_107 ++ (orbList_108 ++ (orbList_109 ++ (orbList_110 ++ (orbList_111 ++ (orbList_112 ++ (orbList_113 ++ (orbList_114 ++ (orbList_115 ++ (orbList_116 ++ (orbList_117 ++ (orbList_118 ++ (orbList_119 ++ (orbList_120 ++ (orbList_121 ++ (orbList_122 ++ (orbList_123 ++ (orbList_124 ++ (orbList_125 ++ (orbList_126 ++ (orbList_127 ++ (orbList_128 ++ (orbList_129 ++ (orbList_130 ++ (orbList_131 ++ (orbList_132 ++ (orbList_133 ++ (orbList_134 ++ (orbList_135 ++ (orbList_136 ++ (orbList_137 ++ (orbList_138 ++ (orbList_139 ++ (orbList_140 ++ (orbList_141 ++ (orbList_142 ++ (orbList_143 ++ (orbList_144 ++ (orbList_145 ++ (orbList_146 ++ (orbList_147 ++ (orbList_148 ++ (orbList_149 ++ (orbList_150 ++ (orbList_151 ++ (orbList_152 ++ (orbList_153 ++ (orbList_154 ++ (orbList_155 ++ (orbList_156 ++ (orbList_157 ++ (orbList_158 ++ (orbList_159 ++ (orbList_160 ++ (orbList_161 ++ (orbList_162 ++ (orbList_163 ++ (orbList_164 ++ (orbList_165 ++ (orbList_166 ++ (orbList_167 ++ (orbList_168 ++ (orbList_169 ++ (orbList_170 ++ (orbList_171 ++ (orbList_172 ++ (orbList_173 ++ (orbList_174 ++ (orbList_175 ++ (orbList_176 ++ (orbList_177 ++ (orbList_178 ++ (orbList_179 ++ (orbList_180 ++ (orbList_181 ++ (orbList_182 ++ (orbList_183 ++ (orbList_184 ++ (orbList_185 ++ (orbList_186 ++ (orbList_187 ++ (orbList_188 ++ (orbList_189 ++ (orbList_190 ++ (orbList_191 ++ (orbList_192 ++ (orbList_193 ++ (orbList_194 ++ (orbList_195 ++ (orbList_196 ++ (orbList_197 ++ (orbList_198 ++ (orbList_199 ++ (orbList_200 ++ (orbList_201 ++ (orbList_202 ++ (orbList_203 ++ (orbList_204 ++ (orbList_205 ++ (orbList_206 ++ (orbList_207 ++ (orbList_208 ++ (orbList_209 ++ (orbList_210 ++ (orbList_211 ++ (orbList_212 ++ (orbList_213 ++ (orbList_214 ++ (orbList_215)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (forall_append orbList_25_ok (forall_append orbList_26_ok (forall_append orbList_27_ok (forall_append orbList_28_ok (forall_append orbList_29_ok (forall_append orbList_30_ok (forall_append orbList_31_ok (forall_append orbList_32_ok (forall_append orbList_33_ok (forall_append orbList_34_ok (forall_append orbList_35_ok (forall_append orbList_36_ok (forall_append orbList_37_ok (forall_append orbList_38_ok (forall_append orbList_39_ok (forall_append orbList_40_ok (forall_append orbList_41_ok (forall_append orbList_42_ok (forall_append orbList_43_ok (forall_append orbList_44_ok (forall_append orbList_45_ok (forall_append orbList_46_ok (forall_append orbList_47_ok (forall_append orbList_48_ok (forall_append orbList_49_ok (forall_append orbList_50_ok (forall_append orbList_51_ok (forall_append orbList_52_ok (forall_append orbList_53_ok (forall_append orbList_54_ok (forall_append orbList_55_ok (forall_append orbList_56_ok (forall_append orbList_57_ok (forall_append orbList_58_ok (forall_append orbList_59_ok (forall_append orbList_60_ok (forall_append orbList_61_ok (forall_append orbList_62_ok (forall_append orbList_63_ok (forall_append orbList_64_ok (forall_append orbList_65_ok (forall_append orbList_66_ok (forall_append orbList_67_ok (forall_append orbList_68_ok (forall_append orbList_69_ok (forall_append orbList_70_ok (forall_append orbList_71_ok (forall_append orbList_72_ok (forall_append orbList_73_ok (forall_append orbList_74_ok (forall_append orbList_75_ok (forall_append orbList_76_ok (forall_append orbList_77_ok (forall_append orbList_78_ok (forall_append orbList_79_ok (forall_append orbList_80_ok (forall_append orbList_81_ok (forall_append orbList_82_ok (forall_append orbList_83_ok (forall_append orbList_84_ok (forall_append orbList_85_ok (forall_append orbList_86_ok (forall_append orbList_87_ok (forall_append orbList_88_ok (forall_append orbList_89_ok (forall_append orbList_90_ok (forall_append orbList_91_ok (forall_append orbList_92_ok (forall_append orbList_93_ok (forall_append orbList_94_ok (forall_append orbList_95_ok (forall_append orbList_96_ok (forall_append orbList_97_ok (forall_append orbList_98_ok (forall_append orbList_99_ok (forall_append orbList_100_ok (forall_append orbList_101_ok (forall_append orbList_102_ok (forall_append orbList_103_ok (forall_append orbList_104_ok (forall_append orbList_105_ok (forall_append orbList_106_ok (forall_append orbList_107_ok (forall_append orbList_108_ok (forall_append orbList_109_ok (forall_append orbList_110_ok (forall_append orbList_111_ok (forall_append orbList_112_ok (forall_append orbList_113_ok (forall_append orbList_114_ok (forall_append orbList_115_ok (forall_append orbList_116_ok (forall_append orbList_117_ok (forall_append orbList_118_ok (forall_append orbList_119_ok (forall_append orbList_120_ok (forall_append orbList_121_ok (forall_append orbList_122_ok (forall_append orbList_123_ok (forall_append orbList_124_ok (forall_append orbList_125_ok (forall_append orbList_126_ok (forall_append orbList_127_ok (forall_append orbList_128_ok (forall_append orbList_129_ok (forall_append orbList_130_ok (forall_append orbList_131_ok (forall_append orbList_132_ok (forall_append orbList_133_ok (forall_append orbList_134_ok (forall_append orbList_135_ok (forall_append orbList_136_ok (forall_append orbList_137_ok (forall_append orbList_138_ok (forall_append orbList_139_ok (forall_append orbList_140_ok (forall_append orbList_141_ok (forall_append orbList_142_ok (forall_append orbList_143_ok (forall_append orbList_144_ok (forall_append orbList_145_ok (forall_append orbList_146_ok (forall_append orbList_147_ok (forall_append orbList_148_ok (forall_append orbList_149_ok (forall_append orbList_150_ok (forall_append orbList_151_ok (forall_append orbList_152_ok (forall_append orbList_153_ok (forall_append orbList_154_ok (forall_append orbList_155_ok (forall_append orbList_156_ok (forall_append orbList_157_ok (forall_append orbList_158_ok (forall_append orbList_159_ok (forall_append orbList_160_ok (forall_append orbList_161_ok (forall_append orbList_162_ok (forall_append orbList_163_ok (forall_append orbList_164_ok (forall_append orbList_165_ok (forall_append orbList_166_ok (forall_append orbList_167_ok (forall_append orbList_168_ok (forall_append orbList_169_ok (forall_append orbList_170_ok (forall_append orbList_171_ok (forall_append orbList_172_ok (forall_append orbList_173_ok (forall_append orbList_174_ok (forall_append orbList_175_ok (forall_append orbList_176_ok (forall_append orbList_177_ok (forall_append orbList_178_ok (forall_append orbList_179_ok (forall_append orbList_180_ok (forall_append orbList_181_ok (forall_append orbList_182_ok (forall_append orbList_183_ok (forall_append orbList_184_ok (forall_append orbList_185_ok (forall_append orbList_186_ok (forall_append orbList_187_ok (forall_append orbList_188_ok (forall_append orbList_189_ok (forall_append orbList_190_ok (forall_append orbList_191_ok (forall_append orbList_192_ok (forall_append orbList_193_ok (forall_append orbList_194_ok (forall_append orbList_195_ok (forall_append orbList_196_ok (forall_append orbList_197_ok (forall_append orbList_198_ok (forall_append orbList_199_ok (forall_append orbList_200_ok (forall_append orbList_201_ok (forall_append orbList_202_ok (forall_append orbList_203_ok (forall_append orbList_204_ok (forall_append orbList_205_ok (forall_append orbList_206_ok (forall_append orbList_207_ok (forall_append orbList_208_ok (forall_append orbList_209_ok (forall_append orbList_210_ok (forall_append orbList_211_ok (forall_append orbList_212_ok (forall_append orbList_213_ok (forall_append orbList_214_ok (orbList_215_ok)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [137319, 137475, 146925, 147023, 147345, 155379, 156219, 156795, 164243] [
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,2,10),(357,8,11),(410,4,7),(256,5,3),(340,0,1),(296,6,10),(374,9,13),(16,0,2),(210,1,2),(158,4,1),(368,41,119),(315,18,36),(325,15,31),(304,7,14),(429,12,44),(396,37,34),(424,30,12),(399,59,81),(431,0,12),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(247,8,9),(354,0,6),(409,9,13),(266,2,15),(324,0,4),(297,17,1),(370,0,4),(114,0,1),(187,3,1),(154,0,24),(368,257,45),(307,104,152),(310,28,82),(299,8,20),(427,7,28),(395,34,30),(423,87,33),(399,95,126),(431,0,13),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(252,3,8),(362,7,19),(408,11,16),(262,7,9),(334,5,11),(290,14,2),(386,17,7),(42,0,1),(233,1,2),(152,6,10),(368,152,221),(307,163,32),(310,25,99),(299,18,43),(427,36,9),(395,35,37),(423,116,67),(399,19,52),(431,0,14),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(247,1,9),(360,2,7),(412,5,9),(259,6,7),(320,3,6),(297,19,2),(369,2,4),(20,0,1),(225,2,3),(166,6,11),(371,47,69),(308,27,51),(317,29,56),(306,7,28),(428,37,14),(398,19,20),(425,44,24),(400,13,20),(431,0,15),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,4,10),(347,12,4),(406,3,8),(255,22,25),(311,13,23),(288,4,11),(380,16,3),(33,0,1),(192,1,2),(167,1,5),(368,183,258),(307,109,176),(310,116,185),(302,1,19),(429,49,81),(393,15,18),(423,41,144),(399,104,135),(431,0,16),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(254,0,3),(364,8,5),(415,9,13),(264,4,1),(335,0,3),(294,15,5),(375,3,6),(41,0,1),(194,0,1),(160,2,8),(368,40,121),(315,30,63),(325,23,51),(305,7,25),(426,70,140),(397,0,5),(424,53,37),(399,151,178),(431,0,17),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(247,2,12),(354,3,1),(409,0,7),(284,0,2),(344,2,1),(297,6,12),(370,5,11),(21,0,1),(218,0,1),(159,0,12),(368,111,191),(315,61,23),(325,14,42),(304,24,11),(429,31,64),(396,38,1),(424,52,36),(399,107,141),(431,0,18),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,5,3),(351,9,5),(405,27,1),(267,21,6),(327,7,16),(293,14,23),(377,2,10),(108,0,1),(203,0,2),(161,2,7),(368,72,157),(307,167,55),(310,114,199),(302,11,38),(429,19,53),(393,16,25),(423,69,25),(399,29,60),(431,0,19),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,1,11),(367,0,1),(401,1,3),(277,8,5),(309,4,9),(291,4,13),(372,2,3),(67,0,1),(232,0,3),(162,11,14),(371,29,52),(308,11,48),(317,52,18),(300,28,16),(430,29,12),(394,25,3),(425,7,52),(400,45,53),(431,0,20),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [165825, 166245, 174279, 175119, 175275, 183855, 184823, 185115, 192593] [
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,3,10),(347,7,9),(406,21,2),(255,0,13),(311,8,25),(288,20,8),(380,19,8),(47,0,1),(204,1,4),(154,8,15),(368,213,12),(307,97,202),(310,23,137),(299,48,32),(427,1,24),(395,36,1),(423,20,136),(399,75,105),(431,0,21),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,4,11),(348,12,17),(411,7,21),(257,20,7),(313,12,21),(291,7,16),(373,20,6),(38,0,2),(179,0,2),(155,16,3),(368,240,50),(307,31,142),(310,112,11),(302,23,10),(429,71,27),(393,17,32),(423,95,61),(399,161,192),(431,0,22),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,5,10),(357,18,6),(410,9,18),(256,0,4),(340,5,2),(296,17,3),(374,0,3),(46,0,1),(238,0,1),(170,7,4),(368,109,194),(315,11,55),(325,22,63),(305,23,17),(426,113,41),(397,2,10),(424,20,5),(399,202,24),(431,0,23),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,4,3),(352,3,9),(402,14,4),(269,4,13),(330,7,2),(298,8,16),(376,15,1),(26,0,1),(180,2,6),(151,5,1),(368,175,266),(315,38,12),(325,12,53),(304,10,1),(429,50,11),(396,40,11),(424,19,4),(399,164,195),(431,0,24),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,1,3),(351,3,12),(405,9,29),(267,0,18),(327,4,18),(293,0,16),(377,5,19),(122,0,1),(207,2,7),(152,9,3),(368,102,192),(307,157,80),(310,19,153),(299,10,4),(427,31,6),(395,39,9),(423,53,17),(399,205,31),(431,0,25),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,4,6),(351,19,6),(405,30,10),(267,23,1),(327,3,17),(293,10,20),(377,3,13),(29,0,1),(182,2,5),(169,7,9),(368,10,99),(307,148,86),(310,6,150),(301,31,32),(426,89,33),(392,45,110),(423,4,133),(399,86,120),(431,0,26),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,5,3),(363,4,2),(420,1,4),(280,3,4),(329,1,7),(293,5,17),(384,3,1),(30,0,1),(236,0,2),(165,0,2),(371,5,32),(308,45,25),(317,28,8),(306,10,13),(428,16,1),(398,21,1),(425,26,15),(400,37,47),(431,0,27),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,0,6),(356,7,1),(413,23,10),(275,19,1),(323,19,12),(292,17,1),(379,7,11),(91,2,3),(195,8,9),(163,22,27),(368,106,199),(307,165,108),(310,54,200),(303,58,63),(426,29,86),(392,58,11),(423,81,59),(399,134,167),(431,0,28),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(249,3,7),(366,3,2),(414,4,2),(274,1,2),(338,0,7),(295,0,8),(383,0,4),(139,0,2),(224,0,2),(162,1,6),(371,15,42),(308,9,67),(317,51,31),(300,20,25),(430,25,10),(394,26,15),(425,37,30),(400,38,48),(431,0,29),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [194019, 194595, 335925, 336315, 336345, 353243, 354923, 355245, 362775] [
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,7,6),(351,8,1),(405,31,12),(263,12,5),(322,8,4),(293,22,28),(377,16,24),(31,0,1),(221,0,3),(158,11,3),(368,234,57),(315,15,67),(325,11,64),(304,25,35),(429,73,37),(396,41,24),(424,38,28),(399,4,43),(431,0,30),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(249,6,7),(346,18,15),(417,8,2),(278,0,6),(331,8,3),(295,2,10),(381,1,6),(118,0,1),(188,3,2),(155,2,13),(368,198,14),(307,22,183),(310,110,62),(302,12,22),(429,62,23),(393,20,5),(423,26,8),(399,136,172),(431,0,31),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,2,1),(244,1,4),(356,13,21),(413,17,14),(275,18,2),(323,4,5),(292,19,13),(379,15,9),(89,0,2),(198,1,2),(154,14,31),(368,228,122),(307,41,60),(310,10,22),(299,24,3),(427,15,11),(395,44,28),(423,64,145),(399,138,201),(431,0,48),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,7,6),(351,25,1),(405,5,37),(267,5,10),(327,15,19),(293,25,18),(377,4,22),(37,0,1),(182,0,1),(156,31,19),(368,62,230),(307,193,10),(310,44,57),(303,66,32),(426,34,23),(392,77,31),(423,66,150),(399,144,204),(431,0,49),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(252,7,8),(362,1,8),(408,23,19),(262,15,17),(334,12,14),(290,0,11),(386,10,2),(78,0,2),(223,3,4),(155,0,12),(368,267,162),(307,185,6),(310,97,113),(302,4,30),(429,15,5),(393,26,9),(423,139,68),(399,11,77),(431,0,50),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,4,10),(355,0,3),(418,3,2),(282,3,1),(316,2,3),(288,1,16),(391,0,2),(107,0,1),(234,1,3),(157,3,7),(371,50,22),(308,40,62),(317,46,62),(300,32,24),(430,16,14),(394,0,27),(425,45,21),(400,26,36),(431,0,51),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(247,3,9),(360,5,4),(412,7,6),(259,3,9),(320,5,8),(297,19,10),(369,6,4),(72,0,1),(225,1,4),(165,3,9),(371,8,61),(308,29,47),(317,25,40),(306,32,30),(428,28,27),(398,26,23),(425,44,19),(400,0,20),(431,0,52),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,8,10),(347,3,19),(406,6,5),(255,8,2),(311,22,2),(288,4,18),(380,9,3),(82,0,2),(192,0,4),(161,4,1),(368,47,227),(307,116,164),(310,95,151),(302,27,21),(429,35,32),(393,27,21),(423,41,138),(399,67,135),(431,0,53),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,9,10),(357,2,1),(410,5,3),(273,13,12),(328,7,14),(296,11,5),(374,1,11),(13,0,2),(183,5,4),(164,7,6),(368,156,58),(307,46,117),(310,169,27),(303,2,1),(426,49,48),(392,54,52),(423,110,65),(399,50,114),(431,0,54),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [372225, 373569, 373725, 373823, 374145, 382305, 383019, 383175, 392469] [
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,10,6),(356,20,3),(413,3,7),(275,0,5),(323,7,16),(292,17,9),(379,2,11),(91,0,1),(195,0,1),(163,12,25),(368,38,231),(307,115,200),(310,168,43),(303,18,29),(426,143,2),(392,55,67),(423,142,97),(399,181,41),(431,0,55),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(252,9,11),(362,0,5),(408,1,5),(258,5,1),(333,0,2),(290,7,20),(386,15,12),(141,0,1),(181,0,2),(151,9,2),(368,151,61),(315,19,51),(325,4,33),(304,19,26),(429,65,69),(396,3,9),(424,7,44),(399,199,63),(431,0,56),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,4,10),(347,21,4),(406,27,29),(255,10,18),(311,18,4),(288,20,13),(380,14,8),(96,0,1),(204,0,3),(152,1,7),(368,79,271),(307,106,186),(310,7,93),(299,26,36),(427,41,43),(395,46,4),(423,20,128),(399,36,105),(431,0,57),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(251,6,1),(353,2,3),(407,0,2),(270,2,3),(342,1,2),(298,22,13),(385,0,3),(75,0,1),(208,0,1),(166,2,7),(371,28,1),(308,4,33),(317,24,53),(306,16,22),(428,2,4),(398,27,29),(425,6,48),(400,17,33),(431,0,58),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,8,11),(348,0,8),(411,14,18),(257,4,10),(313,16,1),(291,7,24),(373,14,6),(88,0,1),(179,6,1),(167,7,2),(368,115,16),(307,39,128),(310,92,182),(302,5,13),(429,55,60),(393,28,33),(423,95,56),(399,115,192),(431,0,59),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(245,7,1),(347,10,23),(406,9,15),(255,9,21),(311,14,3),(288,0,17),(380,10,5),(142,0,1),(197,8,2),(169,14,12),(368,269,182),(307,94,191),(310,190,90),(301,6,20),(426,124,134),(392,62,94),(423,130,89),(399,124,197),(431,0,60),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,7,3),(352,15,4),(402,18,27),(269,9,2),(330,10,4),(298,8,1),(376,7,1),(76,0,1),(180,1,5),(159,9,7),(368,34,233),(315,42,8),(325,3,37),(304,32,5),(429,38,43),(396,4,12),(424,19,1),(399,122,195),(431,0,61),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,5,3),(351,20,5),(405,14,22),(267,11,22),(327,8,23),(293,0,24),(377,23,19),(25,0,1),(207,1,6),(174,3,2),(368,250,172),(307,166,67),(310,5,111),(299,41,6),(427,22,27),(395,47,11),(423,53,9),(399,166,31),(431,0,62),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(245,9,1),(347,2,16),(406,11,17),(276,3,2),(339,0,2),(288,10,3),(380,17,13),(143,0,1),(214,0,1),(158,0,6),(368,212,137),(315,62,32),(325,2,44),(304,0,18),(429,3,14),(396,5,19),(424,27,17),(399,44,116),(431,0,63),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [393015, 534375, 542829, 544245, 552405, 553665, 561143, 561729, 561855] [
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,3,6),(356,0,17),(413,0,8),(275,9,3),(323,1,15),(292,17,11),(379,0,11),(51,0,1),(195,7,2),(156,14,24),(368,255,180),(307,177,100),(310,40,166),(303,30,70),(426,139,7),(392,80,18),(423,81,54),(399,91,167),(431,0,64),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(246,4,8),(357,7,9),(410,1,8),(273,4,14),(328,8,5),(296,16,15),(374,7,6),(62,0,1),(201,1,3),(154,23,6),(368,202,196),(307,194,169),(310,195,177),(299,47,34),(427,26,49),(395,5,22),(423,35,103),(399,174,70),(431,0,75),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,4,6),(351,27,6),(405,26,6),(263,4,3),(322,0,13),(293,4,3),(377,9,8),(59,0,1),(184,4,2),(170,3,2),(368,95,91),(315,44,43),(325,10,7),(305,21,19),(426,42,107),(397,8,24),(424,24,48),(399,92,196),(431,0,76),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(252,1,8),(362,12,2),(408,3,15),(262,4,2),(334,0,17),(290,0,22),(386,3,2),(125,0,1),(223,2,1),(167,10,9),(368,133,130),(307,199,197),(310,75,71),(302,34,33),(429,79,40),(393,34,12),(423,139,62),(399,183,77),(431,0,77),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,8,6),(356,18,8),(413,9,24),(275,8,10),(323,6,8),(292,0,2),(379,6,8),(43,0,2),(195,6,10),(169,0,5),(368,3,6),(307,38,53),(310,180,187),(301,29,34),(426,27,88),(392,81,35),(423,19,101),(399,190,84),(431,0,78),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,9,14),(348,14,5),(411,26,15),(257,9,15),(313,0,4),(291,21,22),(373,15,16),(14,0,2),(206,8,9),(163,8,19),(368,92,100),(307,62,84),(310,24,39),(303,55,69),(426,81,31),(392,101,51),(423,93,22),(399,22,133),(431,0,79),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,8,10),(355,2,1),(418,0,1),(282,0,2),(316,0,1),(288,1,2),(391,1,2),(149,0,1),(234,0,2),(162,7,4),(371,14,16),(308,46,58),(317,37,50),(300,18,26),(430,7,26),(394,5,29),(425,45,16),(400,12,36),(431,0,80),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(248,0,3),(358,12,9),(403,3,19),(261,1,2),(318,0,1),(289,17,20),(378,3,4),(65,0,1),(227,0,1),(153,0,8),(368,170,176),(315,20,28),(325,8,20),(305,6,13),(426,68,14),(397,9,4),(424,42,21),(399,149,45),(431,0,81),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(247,5,12),(354,14,11),(409,6,16),(266,0,7),(324,5,7),(297,20,21),(370,2,3),(120,0,1),(190,6,1),(173,10,6),(368,179,184),(307,111,139),(310,179,203),(301,2,12),(426,109,46),(392,82,48),(423,52,134),(399,108,7),(431,0,82),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [570593, 582015, 582045, 589493, 589575, 590919, 591075, 732923, 742275] [
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,9,3),(363,6,7),(420,2,7),(280,7,5),(329,3,4),(293,12,13),(384,4,5),(87,0,1),(177,2,1),(168,3,6),(371,62,64),(308,70,12),(317,36,55),(300,27,9),(430,27,17),(394,6,1),(425,0,31),(400,44,21),(431,0,83),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(249,0,10),(346,0,10),(417,1,18),(278,10,9),(331,2,7),(295,13,14),(381,11,12),(95,0,1),(200,7,6),(163,14,7),(368,56,74),(307,56,124),(310,17,91),(303,39,10),(426,65,22),(392,107,106),(423,24,126),(399,0,109),(431,0,84),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,13,11),(348,18,24),(411,20,10),(257,14,13),(313,20,5),(291,7,8),(373,4,6),(135,0,1),(179,5,4),(161,0,6),(368,262,274),(307,52,123),(310,70,147),(302,35,15),(429,41,4),(393,37,36),(423,95,47),(399,78,192),(431,0,85),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(248,6,1),(350,2,7),(404,6,4),(279,5,7),(326,2,6),(289,0,5),(387,1,2),(92,0,1),(196,0,1),(162,10,12),(371,0,6),(308,42,2),(317,35,67),(300,11,2),(430,3,24),(394,7,11),(425,14,3),(400,3,34),(431,0,86),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(247,2,12),(354,8,1),(409,3,1),(266,1,4),(324,9,1),(297,13,14),(370,7,9),(70,0,1),(190,0,2),(164,1,3),(368,84,101),(307,188,65),(310,149,16),(303,12,64),(426,54,6),(392,78,92),(423,15,124),(399,62,175),(431,0,87),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,10,3),(352,5,20),(402,25,20),(269,0,5),(330,0,6),(298,8,10),(376,0,1),(123,0,1),(180,0,4),(158,5,9),(368,188,210),(315,46,3),(325,68,27),(304,13,9),(429,21,72),(396,10,16),(424,19,54),(399,82,195),(431,0,88),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,9,3),(351,7,29),(405,21,16),(267,19,3),(327,13,1),(293,0,9),(377,14,19),(74,0,1),(207,0,4),(154,4,13),(368,120,146),(307,178,59),(310,189,66),(299,19,9),(427,12,46),(395,7,13),(423,53,3),(399,128,31),(431,0,89),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(254,4,1),(361,1,2),(419,4,6),(260,2,4),(319,2,9),(294,16,6),(382,1,5),(150,0,1),(176,0,1),(171,1,4),(371,55,4),(308,16,69),(317,13,61),(306,1,5),(428,32,33),(398,35,2),(425,4,20),(400,5,42),(431,0,112),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(246,6,8),(357,15,5),(410,2,6),(273,11,1),(328,13,10),(296,16,2),(374,2,6),(109,0,1),(201,0,2),(152,8,2),(368,69,177),(307,5,162),(310,181,141),(299,22,39),(427,14,17),(395,14,26),(423,35,94),(399,137,70),(431,0,113),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [742373, 750225, 750729, 751823, 759675, 760179, 760305, 761019, 761175] [
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(249,3,7),(366,6,2),(414,6,7),(274,0,3),(338,2,1),(295,19,5),(383,1,5),(90,0,1),(235,1,2),(166,8,4),(371,26,53),(308,35,26),(317,12,70),(306,15,24),(428,19,22),(398,36,9),(425,9,34),(400,41,28),(431,0,114),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(248,5,3),(358,14,2),(403,0,4),(271,0,6),(312,12,9),(289,12,22),(378,10,15),(32,0,3),(175,0,4),(156,7,13),(368,207,25),(307,79,49),(310,134,105),(303,37,60),(426,17,28),(392,98,23),(423,29,98),(399,203,139),(431,0,115),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,8,6),(351,11,30),(405,33,2),(263,10,6),(322,6,2),(293,4,19),(377,1,8),(106,0,1),(184,3,6),(160,3,5),(368,244,70),(315,49,40),(325,1,65),(305,8,20),(426,15,26),(397,14,26),(424,24,45),(399,56,196),(431,0,116),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(246,0,8),(359,0,1),(421,0,1),(287,0,1),(343,0,1),(296,0,4),(389,0,1),(15,0,1),(228,0,1),(165,12,1),(371,70,25),(308,65,54),(317,11,4),(306,25,35),(428,8,10),(398,37,16),(425,22,49),(400,25,1),(431,0,117),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(254,7,3),(364,11,7),(415,10,1),(281,4,2),(341,7,6),(294,12,1),(375,7,10),(105,0,1),(215,0,2),(164,2,14),(368,93,211),(307,144,133),(310,133,127),(303,53,19),(426,98,116),(392,99,32),(423,60,132),(399,123,61),(431,0,118),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,7,14),(348,15,9),(411,13,22),(268,5,3),(336,4,3),(291,0,12),(373,19,5),(36,0,1),(243,0,1),(153,4,9),(368,144,247),(315,71,68),(325,0,69),(305,16,4),(426,96,115),(397,15,1),(424,31,3),(399,186,118),(431,0,119),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,10,6),(356,5,3),(413,15,19),(275,16,15),(323,11,10),(292,0,12),(379,17,8),(93,0,1),(195,5,3),(173,1,9),(368,154,263),(307,50,40),(310,162,154),(301,16,35),(426,138,8),(392,111,40),(423,19,90),(399,150,84),(431,0,120),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,1,10),(357,3,14),(410,13,21),(256,2,1),(340,4,3),(296,6,13),(374,5,13),(16,0,1),(210,0,2),(158,7,2),(368,201,29),(315,27,26),(325,62,59),(304,40,20),(429,46,51),(396,17,39),(424,30,2),(399,147,81),(431,0,121),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(247,6,9),(354,15,10),(409,18,4),(266,8,5),(324,12,11),(297,17,3),(370,14,4),(114,0,3),(187,2,1),(154,12,30),(368,140,243),(307,129,125),(310,178,171),(299,1,29),(427,29,32),(395,15,38),(423,87,11),(399,191,126),(431,0,122),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [761565, 761595, 770723, 780075, 788529, 789945, 931119, 931275, 939729] [
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,0,14),(348,2,23),(411,0,8),(257,22,21),(313,9,8),(291,21,5),(373,7,16),(66,0,2),(206,7,5),(156,30,18),(368,242,77),(307,77,70),(310,8,1),(303,26,74),(426,57,69),(392,9,56),(423,93,14),(399,193,133),(431,0,123),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(251,2,1),(352,19,14),(402,29,5),(265,13,10),(314,6,5),(298,2,12),(376,2,13),(101,0,1),(231,0,1),(155,19,11),(368,173,1),(307,71,63),(310,53,46),(302,25,7),(429,33,42),(393,2,19),(423,13,85),(399,65,1),(431,0,124),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(247,11,9),(360,0,1),(412,1,3),(259,0,4),(320,9,1),(297,19,5),(369,0,4),(20,0,2),(225,0,3),(166,12,15),(371,13,46),(308,34,37),(317,10,17),(306,3,31),(428,15,20),(398,0,25),(425,44,12),(400,35,20),(431,0,125),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(251,9,1),(352,13,21),(402,11,1),(265,14,3),(314,3,7),(298,18,7),(376,6,16),(119,0,1),(186,2,1),(174,0,4),(368,197,35),(307,57,90),(310,175,201),(299,25,17),(427,40,48),(395,17,2),(423,148,79),(399,34,184),(431,0,126),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(249,11,10),(346,1,11),(417,13,3),(285,0,1),(332,0,1),(295,18,7),(381,14,5),(115,0,1),(240,0,1),(153,5,6),(368,90,217),(315,66,16),(325,70,17),(305,10,11),(426,74,106),(397,16,11),(424,8,40),(399,163,99),(431,0,127),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,3,11),(348,4,19),(411,23,6),(257,0,19),(313,3,10),(291,7,18),(373,18,6),(38,0,1),(179,3,2),(155,4,6),(368,125,249),(307,61,112),(310,48,103),(302,16,17),(429,25,39),(393,4,38),(423,95,37),(399,38,192),(431,0,128),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,5,14),(348,11,13),(411,12,1),(268,0,2),(336,1,5),(291,14,6),(373,1,17),(58,0,1),(216,1,3),(158,13,15),(368,219,145),(315,13,53),(325,57,25),(304,23,37),(429,70,34),(396,25,15),(424,46,6),(399,206,177),(431,0,142),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(254,4,1),(364,2,3),(415,7,3),(281,7,3),(341,0,5),(294,14,9),(375,0,8),(146,0,1),(205,2,3),(154,17,18),(368,158,71),(307,88,189),(310,165,58),(299,31,49),(427,44,21),(395,23,12),(423,131,18),(399,40,10),(431,0,143),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,8,3),(352,17,1),(402,22,12),(269,8,3),(330,9,3),(298,20,14),(376,18,11),(144,0,1),(222,3,1),(170,0,5),(368,49,251),(315,5,52),(325,67,38),(305,12,29),(426,83,37),(397,22,18),(424,0,22),(399,169,142),(431,0,144),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [940725, 948593, 949305, 950019, 958629, 958755, 959625, 960045, 977025] [
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(249,3,7),(346,16,2),(417,0,17),(278,3,16),(331,12,6),(295,17,12),(381,13,8),(83,0,1),(213,0,1),(152,0,5),(368,44,248),(307,149,72),(310,163,78),(299,44,16),(427,25,5),(395,24,20),(423,6,58),(399,173,146),(431,0,145),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(247,11,9),(360,3,1),(412,0,8),(259,1,2),(320,2,7),(297,0,15),(369,5,3),(28,0,1),(219,1,2),(157,6,5),(371,31,9),(308,56,32),(317,27,6),(300,1,22),(430,32,21),(394,17,18),(425,10,32),(400,51,43),(431,0,146),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(249,5,10),(346,9,17),(417,11,6),(278,2,4),(331,11,4),(295,20,15),(381,10,7),(136,0,1),(200,5,8),(169,11,10),(368,229,164),(307,134,74),(310,145,76),(301,21,5),(426,64,24),(392,13,21),(423,115,16),(399,58,25),(431,0,147),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(254,5,3),(364,4,10),(415,2,12),(264,2,3),(335,2,5),(294,7,2),(375,4,1),(63,0,1),(217,1,2),(159,5,6),(368,7,215),(315,59,35),(325,55,35),(304,6,29),(429,10,61),(396,26,29),(424,13,29),(399,54,23),(431,0,148),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,12,6),(351,0,17),(405,0,36),(263,1,8),(322,9,7),(293,4,27),(377,18,8),(148,0,2),(184,1,5),(153,7,2),(368,118,43),(315,54,33),(325,66,49),(305,0,24),(426,133,67),(397,23,28),(424,24,43),(399,12,196),(431,0,149),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,2,10),(357,0,11),(410,16,15),(273,0,7),(328,15,11),(296,1,12),(374,10,4),(69,0,1),(183,8,3),(173,5,11),(368,124,54),(307,2,155),(310,144,94),(301,28,23),(426,25,108),(392,14,30),(423,146,55),(399,188,162),(431,0,150),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,2,1),(244,11,4),(356,6,2),(413,5,2),(275,4,11),(323,20,14),(292,19,16),(379,12,9),(89,0,1),(198,0,2),(154,21,5),(368,114,39),(307,78,29),(310,160,115),(299,15,11),(427,34,18),(395,25,32),(423,64,121),(399,15,201),(431,0,151),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(252,6,8),(362,14,11),(408,10,7),(262,0,8),(334,8,4),(290,0,13),(386,8,2),(78,0,1),(223,0,4),(155,7,15),(368,148,75),(307,18,174),(310,37,196),(302,0,37),(429,47,18),(393,6,13),(423,139,49),(399,100,77),(431,0,152),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(249,1,10),(346,3,8),(417,7,9),(278,5,1),(331,0,15),(295,13,9),(381,2,12),(86,0,1),(200,0,9),(156,22,4),(368,143,80),(307,16,8),(310,109,100),(303,43,51),(426,30,123),(392,8,53),(423,84,5),(399,5,194),(431,0,153),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [977655, 978369, 978945, 986475, 1129725, 1138305, 1147629, 1148723, 1158173] [
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(247,2,12),(354,17,1),(409,11,12),(266,13,9),(324,14,13),(297,20,16),(370,6,3),(71,0,1),(190,5,4),(169,15,4),(368,190,131),(307,126,120),(310,142,131),(301,10,15),(426,53,16),(392,19,59),(423,52,117),(399,30,7),(431,0,154),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,3,6),(356,10,17),(413,16,18),(283,0,3),(321,2,1),(292,10,7),(379,1,14),(138,0,1),(209,0,3),(159,11,1),(368,239,187),(315,57,56),(325,54,52),(304,34,41),(429,80,58),(396,28,2),(424,41,15),(399,27,3),(431,0,155),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,6,10),(347,17,24),(406,20,22),(255,14,12),(311,12,10),(288,4,22),(380,6,3),(82,0,1),(192,6,4),(161,5,3),(368,206,155),(307,147,140),(310,33,29),(302,20,28),(429,68,45),(393,8,29),(423,41,111),(399,156,135),(431,0,156),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,7,10),(357,12,4),(410,14,17),(273,2,5),(328,2,3),(296,11,7),(374,15,11),(13,0,1),(183,0,4),(164,13,9),(368,23,259),(307,83,89),(310,107,119),(303,65,11),(426,110,63),(392,10,70),(423,110,42),(399,140,114),(431,0,157),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(248,2,1),(358,8,7),(403,21,5),(271,10,11),(312,2,6),(289,15,19),(378,12,13),(126,0,2),(185,0,1),(154,25,22),(368,129,153),(307,24,102),(310,146,9),(299,0,30),(427,2,8),(395,31,8),(423,104,129),(399,79,87),(431,0,1),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(248,5,3),(358,19,2),(403,8,17),(271,9,1),(312,0,5),(289,21,2),(378,7,11),(34,0,1),(175,5,7),(172,7,3),(368,28,59),(307,17,105),(310,126,3),(301,25,14),(426,13,35),(392,29,108),(423,63,92),(399,171,180),(431,0,2),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,0,3),(352,6,16),(402,28,9),(269,12,6),(330,12,5),(298,20,23),(376,8,11),(53,0,2),(222,2,4),(160,1,7),(368,193,222),(315,9,48),(325,60,28),(305,3,1),(426,58,75),(397,27,20),(424,0,18),(399,132,142),(431,0,3),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(254,8,1),(361,3,7),(419,7,3),(260,0,7),(319,8,3),(294,16,17),(382,4,5),(110,0,2),(176,4,2),(165,8,6),(371,59,68),(308,23,64),(317,0,32),(306,14,9),(428,18,24),(398,17,7),(425,4,13),(400,40,42),(431,0,4),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(249,12,7),(366,0,4),(414,0,3),(274,6,4),(338,6,5),(295,19,1),(383,3,5),(40,0,1),(235,0,3),(171,7,3),(371,30,36),(308,43,20),(317,71,39),(306,23,29),(428,7,13),(398,18,12),(425,9,28),(400,23,28),(431,0,5),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [1165943, 1175393, 1176105, 1177365, 1186425, 1186845, 1328175, 1328565, 1336125] [
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(252,6,8),(349,1,4),(416,4,3),(272,2,3),(345,0,4),(290,19,4),(388,0,1),(145,0,1),(193,1,2),(168,5,1),(371,39,51),(308,8,61),(317,21,69),(300,31,5),(430,15,22),(394,20,22),(425,23,42),(400,24,29),(431,0,6),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(251,5,1),(353,0,1),(407,3,1),(270,0,1),(342,0,3),(298,0,6),(385,1,2),(81,0,1),(202,0,1),(157,0,1),(371,11,20),(308,31,17),(317,20,3),(300,6,17),(430,0,9),(394,21,30),(425,33,1),(400,54,2),(431,0,7),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,5,6),(356,9,12),(413,20,13),(275,13,20),(323,0,17),(292,0,6),(379,3,8),(43,0,1),(195,4,10),(169,3,8),(368,168,203),(307,73,23),(310,122,67),(301,26,1),(426,72,118),(392,33,49),(423,19,76),(399,68,84),(431,0,8),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,7,14),(348,6,9),(411,9,29),(257,18,1),(313,18,15),(291,21,25),(373,12,16),(14,0,1),(206,4,9),(163,16,24),(368,264,17),(307,98,47),(310,174,132),(303,45,4),(426,11,43),(392,46,68),(423,93,2),(399,110,133),(431,0,9),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(252,6,8),(362,4,11),(408,4,22),(262,11,3),(334,10,6),(290,14,21),(386,4,7),(137,0,1),(233,0,3),(154,9,29),(368,37,88),(307,14,184),(310,140,108),(299,23,5),(427,39,4),(395,33,49),(423,116,30),(399,32,52),(431,0,10),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,11,10),(347,8,14),(406,26,18),(255,1,17),(311,20,16),(288,4,9),(380,18,3),(130,0,1),(192,5,3),(155,17,10),(368,73,123),(307,154,127),(310,12,193),(302,3,31),(429,52,75),(393,14,30),(423,41,105),(399,112,135),(431,0,11),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,8,11),(348,10,8),(411,4,3),(257,17,5),(313,2,7),(291,27,11),(373,0,10),(99,0,1),(211,0,1),(154,7,28),(368,98,223),(307,173,9),(310,128,159),(299,14,13),(427,10,45),(395,41,3),(423,72,86),(399,113,165),(431,0,32),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,8,6),(356,11,8),(413,6,4),(275,17,7),(323,13,18),(292,17,4),(379,5,11),(51,0,2),(195,12,2),(156,23,17),(368,214,55),(307,121,153),(310,164,191),(303,48,44),(426,21,105),(392,63,96),(423,81,91),(399,121,167),(431,0,33),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,4,3),(352,8,9),(402,19,21),(265,7,2),(314,8,13),(298,15,3),(376,12,19),(22,0,2),(178,2,8),(163,3,6),(368,238,86),(307,45,101),(310,74,129),(303,24,25),(426,3,92),(392,42,83),(423,70,88),(399,187,21),(431,0,34),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_11 : checkRows orbitTable [1337723, 1338045, 1345575, 1347465, 1354943, 1356369, 1356915, 1356945, 1366365] [
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,13,11),(367,2,3),(401,5,6),(277,3,9),(309,3,7),(291,1,15),(372,1,4),(147,0,2),(229,2,4),(166,10,14),(371,3,38),(308,52,1),(317,63,9),(306,18,19),(428,3,26),(398,24,30),(425,36,46),(400,19,31),(431,0,35),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(249,2,7),(346,4,6),(417,14,15),(278,14,8),(331,5,10),(295,2,11),(381,0,6),(18,0,1),(188,1,4),(167,4,6),(368,22,159),(307,180,27),(310,2,50),(302,8,9),(429,59,30),(393,22,1),(423,26,50),(399,125,172),(431,0,36),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(245,5,1),(347,15,1),(406,12,14),(255,24,23),(311,9,21),(288,15,5),(380,2,11),(97,0,1),(197,4,3),(156,12,27),(368,135,265),(307,114,181),(310,72,148),(303,41,54),(426,82,47),(392,44,104),(423,100,125),(399,106,158),(431,0,37),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(252,0,11),(362,15,3),(408,0,2),(262,13,14),(334,3,7),(290,10,1),(386,0,11),(54,0,1),(189,1,2),(163,21,11),(368,0,132),(307,43,118),(310,161,15),(303,15,34),(426,50,12),(392,64,16),(423,137,7),(399,176,13),(431,0,38),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,2,1),(244,7,4),(365,0,1),(422,0,1),(286,0,1),(337,0,1),(292,3,14),(390,0,1),(52,0,1),(226,0,1),(162,0,2),(371,63,21),(308,36,71),(317,16,43),(300,0,12),(430,31,23),(394,31,16),(425,5,11),(400,50,8),(431,0,39),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(248,9,3),(358,3,16),(403,10,15),(261,3,4),(318,2,4),(289,9,14),(378,8,16),(85,0,1),(191,1,2),(158,10,14),(368,128,268),(315,41,2),(325,43,71),(304,4,16),(429,9,67),(396,0,27),(424,55,16),(399,53,97),(431,0,40),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,8,3),(352,10,1),(402,16,24),(265,15,1),(314,4,10),(298,15,4),(376,9,19),(73,2,1),(178,7,1),(156,0,5),(368,174,18),(307,113,203),(310,158,38),(303,36,61),(426,0,99),(392,65,28),(423,12,44),(399,94,152),(431,0,41),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,2,1),(244,9,4),(356,15,4),(413,22,1),(275,21,6),(323,9,21),(292,5,15),(379,13,4),(24,0,1),(242,0,1),(155,1,5),(368,89,226),(307,110,196),(310,202,88),(302,32,2),(429,78,57),(393,23,7),(423,82,112),(399,179,18),(431,0,42),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(245,0,1),(347,18,13),(406,7,16),(255,6,20),(311,5,19),(288,15,6),(380,0,11),(60,0,1),(197,11,5),(164,17,10),(368,63,200),(307,175,81),(310,157,51),(303,52,20),(426,78,51),(392,66,43),(423,40,75),(399,17,73),(431,0,43),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_12 : checkRows orbitTable [1373843, 1375815, 1384875, 1385265, 1526625, 1534493, 1544025, 1544655, 1545623] [
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(252,10,8),(349,3,2),(416,0,2),(272,1,4),(345,2,5),(290,19,9),(388,3,1),(55,0,1),(193,0,3),(157,4,2),(371,2,43),(308,13,57),(317,15,54),(300,15,8),(430,6,33),(394,32,24),(425,23,38),(400,11,29),(431,0,44),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,12,6),(351,16,17),(405,34,7),(267,9,4),(327,22,9),(293,25,15),(377,6,22),(134,0,1),(182,7,3),(163,0,2),(368,232,94),(307,35,159),(310,156,68),(303,0,46),(426,38,5),(392,69,57),(423,66,109),(399,154,204),(431,0,45),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(247,4,9),(354,7,13),(409,8,15),(266,10,11),(324,6,2),(297,17,7),(370,13,4),(114,0,2),(187,0,1),(154,20,2),(368,11,171),(307,158,99),(310,120,47),(299,45,38),(427,0,38),(395,42,43),(423,87,143),(399,71,126),(431,0,46),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,12,14),(348,22,1),(411,16,25),(257,3,6),(313,23,17),(291,21,9),(373,3,16),(66,0,1),(206,3,5),(156,6,21),(368,127,275),(307,107,36),(310,155,89),(303,17,9),(426,129,91),(392,71,76),(423,93,149),(399,74,133),(431,0,47),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,13,3),(351,28,15),(405,28,11),(267,8,7),(327,6,5),(293,0,26),(377,21,19),(74,0,3),(207,5,4),(154,19,1),(368,78,13),(307,122,119),(310,104,101),(299,35,46),(427,20,30),(395,0,48),(423,53,51),(399,157,31),(431,0,65),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(254,2,1),(361,5,4),(419,9,5),(260,6,8),(319,0,1),(294,0,13),(382,6,3),(17,0,1),(237,1,2),(168,9,8),(371,37,23),(308,44,49),(317,7,14),(300,30,7),(430,30,2),(394,2,4),(425,27,29),(400,46,16),(431,0,66),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,7,3),(352,22,4),(402,26,15),(265,0,5),(314,12,14),(298,15,11),(376,3,19),(73,0,3),(178,0,5),(156,20,2),(368,105,60),(307,58,93),(310,52,87),(303,73,27),(426,119,10),(392,61,91),(423,70,83),(399,148,21),(431,0,67),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,2,14),(348,16,21),(411,24,19),(257,2,12),(313,6,11),(291,3,26),(373,11,8),(56,0,2),(206,2,10),(169,13,2),(368,160,108),(307,168,4),(310,85,117),(301,24,3),(426,9,44),(392,73,102),(423,34,48),(399,168,47),(431,0,68),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,3,11),(367,6,9),(401,7,4),(277,7,1),(309,5,8),(291,1,23),(372,5,4),(57,0,1),(229,1,3),(165,5,11),(371,44,33),(308,55,68),(317,58,68),(306,0,20),(428,30,6),(398,28,33),(425,36,41),(400,4,31),(431,0,69),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_13 : checkRows orbitTable [1545915, 1554105, 1564269, 1572879, 1582329, 1725465, 1733655, 1734915, 1734945] [
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(247,10,12),(354,2,5),(409,5,19),(266,14,6),(324,15,3),(297,13,8),(370,12,9),(27,0,2),(190,8,3),(163,4,17),(368,252,204),(307,195,21),(310,143,173),(303,42,7),(426,71,112),(392,88,7),(423,107,118),(399,2,90),(431,0,70),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(248,11,3),(358,0,13),(403,12,9),(271,5,4),(312,7,10),(289,21,13),(378,14,11),(131,0,1),(175,3,2),(173,7,4),(368,46,4),(307,33,87),(310,84,136),(301,33,19),(426,94,137),(392,74,5),(423,63,78),(399,89,180),(431,0,71),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(248,0,3),(358,17,9),(403,13,11),(261,0,5),(318,3,5),(289,9,7),(378,1,16),(133,0,1),(191,0,3),(151,0,4),(368,273,235),(315,45,69),(325,36,58),(304,27,17),(429,74,17),(396,7,30),(424,55,10),(399,9,97),(431,0,72),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(245,9,1),(347,20,16),(406,25,24),(276,0,1),(339,1,3),(288,23,19),(380,4,1),(80,0,1),(241,0,1),(160,0,6),(368,97,65),(315,39,65),(325,46,5),(305,15,14),(426,95,4),(397,6,29),(424,14,25),(399,182,64),(431,0,73),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,10,6),(351,18,26),(405,13,17),(263,7,11),(322,5,10),(293,4,30),(377,11,8),(148,0,1),(184,0,5),(153,1,3),(368,272,241),(315,60,25),(325,45,13),(305,26,27),(426,45,90),(397,7,3),(424,24,33),(399,101,196),(431,0,74),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(249,5,10),(346,5,17),(417,5,12),(278,7,17),(331,1,13),(295,13,16),(381,9,12),(86,2,3),(200,1,2),(156,16,29),(368,169,208),(307,11,170),(310,125,81),(303,31,67),(426,60,36),(392,113,75),(423,24,10),(399,198,109),(431,0,90),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(245,5,1),(347,5,1),(406,23,1),(255,16,7),(311,15,11),(288,0,7),(380,20,5),(100,0,1),(197,9,6),(172,1,6),(368,236,8),(307,48,25),(310,63,41),(301,27,11),(426,77,52),(392,93,72),(423,130,120),(399,76,197),(431,0,91),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,2,10),(357,13,11),(410,11,20),(273,9,3),(328,4,1),(296,11,14),(374,8,11),(13,3,4),(183,1,7),(164,8,4),(368,53,103),(307,75,51),(310,124,98),(303,47,23),(426,20,127),(392,1,90),(423,57,46),(399,117,35),(431,0,92),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(248,4,1),(358,5,4),(403,14,2),(271,15,8),(312,15,13),(289,4,8),(378,2,5),(113,0,1),(230,1,3),(167,0,11),(368,260,20),(307,68,44),(310,172,152),(302,39,24),(429,2,66),(393,39,31),(423,123,113),(399,200,111),(431,0,93),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_14 : checkRows orbitTable [1742475, 1744365, 1751843, 1751925, 1752555, 1753425, 1753845, 1761375, 1761879] [
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(252,2,11),(362,17,20),(408,9,18),(262,5,1),(334,15,13),(290,10,12),(386,9,11),(45,0,1),(189,5,3),(156,1,9),(368,81,139),(307,7,1),(310,36,30),(303,22,3),(426,1,111),(392,85,79),(423,45,43),(399,185,96),(431,0,94),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,2,6),(356,16,19),(413,11,21),(275,14,12),(323,3,2),(292,17,18),(379,10,11),(91,2,4),(195,11,9),(163,13,23),(368,224,2),(307,141,135),(310,123,118),(303,75,50),(426,100,66),(392,2,112),(423,81,77),(399,42,167),(431,0,95),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(249,4,7),(366,5,1),(414,1,5),(274,5,7),(338,3,4),(295,0,3),(383,2,4),(139,0,1),(224,1,2),(162,9,5),(371,49,65),(308,3,5),(317,2,5),(300,23,21),(430,13,4),(394,9,12),(425,37,39),(400,18,48),(431,0,96),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,10,3),(352,11,20),(402,3,10),(265,4,8),(314,0,2),(298,15,17),(376,17,19),(121,0,1),(178,9,3),(164,0,12),(368,253,24),(307,66,82),(310,34,45),(303,40,35),(426,79,56),(392,86,97),(423,70,73),(399,103,21),(431,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,5,14),(348,3,13),(411,27,11),(257,11,16),(313,13,14),(291,3,10),(373,2,8),(103,0,1),(206,1,6),(173,0,8),(368,15,82),(307,182,192),(310,59,73),(301,9,4),(426,128,93),(392,95,109),(423,34,38),(399,131,47),(431,0,98),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(248,12,1),(358,1,11),(403,6,18),(271,2,3),(312,11,14),(289,15,3),(378,6,13),(126,0,1),(185,2,1),(154,3,27),(368,9,66),(307,54,69),(310,83,96),(299,42,40),(427,23,13),(395,10,16),(423,104,106),(399,170,87),(431,0,99),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(249,9,7),(346,7,12),(417,19,10),(278,12,15),(331,14,16),(295,2,6),(381,3,6),(118,0,2),(188,0,2),(155,14,9),(368,36,96),(307,0,13),(310,170,183),(302,18,14),(429,26,13),(393,0,3),(423,26,31),(399,46,172),(431,0,100),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(245,2,1),(347,22,11),(406,19,4),(255,19,4),(311,24,1),(288,15,21),(380,7,11),(50,0,1),(197,1,7),(163,1,5),(368,150,209),(307,132,161),(310,32,60),(303,59,62),(426,40,19),(392,87,3),(423,100,108),(399,28,158),(431,0,101),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(252,2,11),(362,9,20),(408,17,6),(258,2,3),(333,4,5),(290,16,3),(386,14,1),(124,0,1),(220,0,1),(170,6,8),(368,186,245),(315,64,7),(325,41,48),(305,18,22),(426,39,18),(397,12,21),(424,47,50),(399,88,6),(431,0,102),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_15 : checkRows orbitTable [1762719, 1762973, 1770825, 1771329, 1772423, 1772715, 1780193, 1780905, 1781619] [
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,7,14),(348,20,9),(411,28,17),(268,4,1),(336,0,2),(291,14,20),(373,13,17),(104,0,1),(216,0,2),(151,3,6),(368,246,27),(315,24,34),(325,30,39),(304,3,8),(429,8,76),(396,13,23),(424,46,49),(399,49,177),(431,0,103),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(248,4,1),(350,3,1),(404,0,7),(279,0,2),(326,1,3),(289,18,6),(387,0,3),(35,0,1),(199,2,4),(166,9,13),(371,56,71),(308,7,22),(317,49,60),(306,33,36),(428,12,9),(398,31,8),(425,50,53),(400,32,6),(431,0,104),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,0,6),(351,21,13),(405,8,32),(267,17,12),(327,14,21),(293,25,2),(377,17,22),(37,2,3),(182,9,6),(156,8,25),(368,32,104),(307,201,37),(310,31,79),(303,6,21),(426,132,103),(392,89,17),(423,127,147),(399,160,80),(431,0,105),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,10,3),(352,2,20),(402,8,2),(269,1,11),(330,8,11),(298,20,5),(376,5,11),(53,0,1),(222,0,4),(160,4,9),(368,76,149),(315,21,31),(325,40,56),(305,28,5),(426,131,102),(397,13,25),(424,0,9),(399,8,142),(431,0,106),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(254,6,1),(361,0,8),(419,1,8),(260,3,1),(319,5,7),(294,16,3),(382,2,5),(110,0,1),(176,3,2),(165,13,7),(371,27,45),(308,30,50),(317,48,66),(306,6,17),(428,36,29),(398,32,14),(425,4,8),(400,9,42),(431,0,107),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,4,3),(352,12,9),(402,0,13),(265,12,6),(314,11,15),(298,15,19),(376,14,19),(22,1,3),(178,6,4),(163,18,9),(368,185,254),(307,130,179),(310,121,167),(303,49,76),(426,76,61),(392,4,38),(423,12,27),(399,16,152),(431,0,108),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(247,1,9),(360,6,7),(412,4,2),(259,8,5),(320,0,4),(297,0,4),(369,1,3),(77,0,1),(219,0,3),(162,13,15),(371,34,57),(308,0,21),(317,1,23),(300,14,29),(430,5,1),(394,10,23),(425,10,18),(400,10,43),(431,0,109),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(249,8,10),(346,13,14),(417,4,16),(278,13,11),(331,9,17),(295,20,4),(381,4,7),(39,0,1),(200,4,3),(173,2,3),(368,261,51),(307,171,34),(310,55,130),(301,0,13),(426,104,84),(392,100,37),(423,115,140),(399,102,25),(431,0,110),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(254,7,3),(364,6,7),(415,8,5),(264,0,5),(335,1,4),(294,7,11),(375,9,1),(111,0,1),(217,0,3),(158,8,12),(368,26,107),(315,0,22),(325,29,50),(304,21,39),(429,28,20),(396,14,36),(424,13,23),(399,98,23),(431,0,111),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_16 : checkRows orbitTable [1923525, 1923623, 1923915, 1931393, 1932975, 1942269, 1950293, 1950375, 1960329] [
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(251,5,1),(352,18,7),(402,23,17),(265,11,9),(314,1,9),(298,18,9),(376,4,16),(19,0,1),(186,0,3),(154,11,16),(368,19,178),(307,12,137),(310,64,192),(299,21,7),(427,37,3),(395,18,40),(423,148,114),(399,20,184),(431,0,129),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(252,10,8),(349,0,2),(416,1,5),(272,0,5),(345,3,1),(290,17,8),(388,4,2),(140,0,1),(212,0,1),(171,2,5),(371,12,54),(308,38,15),(317,44,19),(306,8,34),(428,0,11),(398,4,22),(425,54,43),(400,14,52),(431,0,130),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(254,7,3),(364,1,7),(415,0,11),(281,6,5),(341,4,1),(294,12,4),(375,5,10),(116,0,1),(215,3,1),(156,28,3),(368,141,5),(307,156,85),(310,102,21),(303,57,38),(426,85,136),(392,20,60),(423,0,119),(399,26,189),(431,0,131),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,6,11),(367,8,5),(401,9,8),(277,0,2),(309,0,6),(291,4,19),(372,6,3),(112,0,1),(232,1,2),(168,7,2),(371,24,67),(308,6,59),(317,65,45),(300,19,13),(430,8,20),(394,13,33),(425,7,2),(400,15,53),(431,0,132),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(245,6,10),(347,6,24),(406,13,10),(255,3,5),(311,0,17),(288,20,12),(380,15,8),(96,0,2),(204,2,3),(152,11,4),(368,195,68),(307,76,19),(310,61,4),(299,33,28),(427,19,33),(395,19,45),(423,20,1),(399,155,105),(431,0,133),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(251,8,3),(352,0,1),(402,6,7),(269,7,10),(330,1,13),(298,8,21),(376,10,1),(76,0,2),(180,3,5),(159,3,4),(368,166,31),(315,29,17),(325,26,9),(304,36,38),(429,0,29),(396,20,8),(424,19,11),(399,33,195),(431,0,134),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(254,6,1),(361,6,8),(419,0,2),(260,5,9),(319,6,4),(294,0,10),(382,0,3),(117,0,1),(237,0,3),(162,3,8),(371,41,7),(308,53,41),(317,64,57),(300,4,10),(430,19,28),(394,14,8),(425,27,25),(400,30,16),(431,0,135),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(252,5,11),(362,10,13),(408,13,14),(262,12,6),(334,2,16),(290,10,5),(386,16,11),(94,0,1),(189,4,7),(164,5,15),(368,225,110),(307,15,187),(310,13,194),(303,71,8),(426,117,32),(392,0,84),(423,45,36),(399,145,96),(431,0,136),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(247,0,12),(354,12,4),(409,17,2),(284,3,1),(344,0,3),(297,18,9),(370,8,1),(98,0,1),(239,0,1),(170,1,9),(368,165,42),(315,50,47),(325,34,32),(305,2,9),(426,55,120),(397,19,17),(424,39,35),(399,127,83),(431,0,137),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_17 : checkRows orbitTable [1961169, 1961423, 1970775, 1970873, 2121819, 2122365, 2129843, 2129925, 2130555] [
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,12,6),(351,4,17),(405,18,25),(263,0,13),(322,12,11),(293,22,8),(377,7,24),(79,0,1),(221,2,5),(151,7,8),(368,220,112),(315,6,4),(325,24,21),(304,15,31),(429,22,54),(396,22,18),(424,38,34),(399,85,43),(431,0,138),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(253,10,11),(367,7,4),(401,0,2),(277,6,4),(309,2,1),(291,1,17),(372,0,4),(147,0,1),(229,0,4),(166,0,1),(371,48,17),(308,66,63),(317,42,38),(306,12,26),(428,17,31),(398,5,3),(425,36,35),(400,39,31),(431,0,139),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(254,6,1),(364,0,9),(415,4,6),(281,0,1),(341,2,3),(294,14,8),(375,2,8),(102,0,1),(205,0,1),(174,1,5),(368,48,216),(307,131,145),(310,56,69),(299,37,12),(427,47,16),(395,21,27),(423,131,135),(399,55,10),(431,0,140),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(248,7,1),(350,0,6),(404,1,5),(279,1,3),(326,4,5),(289,18,10),(387,5,3),(84,0,1),(199,1,3),(165,4,10),(371,19,66),(308,10,19),(317,41,47),(306,21,37),(428,5,21),(398,6,10),(425,50,51),(400,22,6),(431,0,141),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(244,10,6),(356,14,3),(413,25,12),(283,2,1),(321,0,3),(292,10,8),(379,16,14),(44,0,1),(209,1,2),(158,17,16),(368,67,33),(315,37,70),(325,19,47),(304,30,28),(429,77,63),(396,31,35),(424,41,26),(399,14,3),(431,0,158),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(248,8,3),(358,6,18),(403,7,20),(271,7,14),(312,8,1),(289,12,11),(378,0,15),(32,1,2),(175,6,1),(156,10,11),(368,116,83),(307,103,190),(310,86,176),(303,13,14),(426,121,87),(392,34,50),(423,122,80),(399,66,57),(431,0,159),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,11,3),(363,1,5),(420,5,3),(280,6,1),(329,6,2),(293,12,6),(384,0,5),(87,0,2),(177,0,1),(168,0,4),(371,18,10),(308,60,24),(317,59,26),(300,33,3),(430,18,11),(394,19,28),(425,0,40),(400,27,21),(431,0,160),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,3,10),(357,16,10),(410,0,10),(273,15,10),(328,0,9),(296,11,8),(374,14,11),(64,0,1),(183,6,9),(163,15,26),(368,142,113),(307,28,136),(310,0,106),(303,56,68),(426,101,73),(392,15,41),(423,110,74),(399,130,114),(431,0,161),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(252,2,11),(362,6,20),(408,20,8),(262,16,10),(334,1,9),(290,18,15),(386,6,5),(48,0,1),(189,0,6),(172,4,2),(368,189,167),(307,146,42),(310,26,139),(301,17,22),(426,142,122),(392,25,47),(423,71,39),(399,153,143),(431,0,162),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_18 : checkRows orbitTable [2131845, 2140719, 2150325, 2150715, 2150745, 2158905, 2159873, 2168355, 2169069] [
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,1,3),(351,23,12),(405,20,3),(267,13,2),(327,2,10),(293,14,11),(377,12,10),(61,0,1),(203,1,3),(167,8,3),(368,205,181),(307,160,64),(310,138,35),(302,29,36),(429,36,24),(393,10,24),(423,69,32),(399,69,60),(431,0,163),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(252,4,11),(362,18,16),(408,21,12),(258,0,4),(333,3,1),(290,7,6),(386,13,12),(49,0,1),(181,1,3),(159,10,8),(368,138,117),(315,14,58),(325,18,61),(304,12,22),(429,16,7),(396,32,6),(424,7,51),(399,72,63),(431,0,164),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,11,3),(351,14,24),(405,4,35),(267,15,16),(327,0,12),(293,0,29),(377,20,19),(74,0,2),(207,3,4),(154,26,10),(368,237,218),(307,150,91),(310,42,186),(299,27,2),(427,42,35),(395,29,6),(423,53,23),(399,37,31),(431,0,165),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(246,7,10),(357,17,4),(410,19,12),(273,6,8),(328,12,6),(296,11,9),(374,12,11),(23,0,1),(183,10,2),(156,15,26),(368,64,52),(307,96,30),(310,80,14),(303,72,28),(426,97,80),(392,36,105),(423,57,28),(399,39,35),(431,0,166),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(248,10,1),(358,10,15),(403,1,16),(271,12,13),(312,4,3),(289,4,1),(378,9,5),(68,0,1),(230,0,2),(155,8,18),(368,270,256),(307,92,26),(310,135,65),(302,6,26),(429,56,48),(393,11,35),(423,123,102),(399,119,111),(431,0,167),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,0,6),(351,2,13),(405,23,15),(267,14,20),(327,20,11),(293,10,7),(377,15,13),(127,0,1),(182,4,8),(172,0,5),(368,147,134),(307,138,95),(310,20,184),(301,7,30),(426,126,114),(392,26,103),(423,4,141),(399,129,120),(431,0,168),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(250,1,3),(363,0,3),(420,0,6),(280,0,2),(329,0,5),(293,5,1),(384,2,1),(128,0,1),(236,1,3),(166,5,3),(371,40,35),(308,39,28),(317,34,22),(306,27,11),(428,25,23),(398,13,34),(425,26,17),(400,49,47),(431,0,169),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(253,0,14),(348,7,23),(411,5,2),(257,8,23),(313,22,19),(291,3,2),(373,9,8),(56,0,1),(206,0,10),(169,1,6),(368,30,21),(307,3,172),(310,18,198),(301,18,8),(426,62,59),(392,27,6),(423,34,21),(399,51,47),(431,0,170),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(250,2,6),(351,22,10),(405,24,19),(263,9,2),(322,3,1),(293,22,21),(377,0,24),(129,0,1),(221,1,4),(159,13,2),(368,87,85),(315,10,1),(325,16,6),(304,2,33),(429,6,1),(396,33,21),(424,38,32),(399,48,43),(431,0,171),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_19 : checkRows orbitTable [2169615, 2177175, 2178773] [
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(247,7,12),(354,16,9),(409,14,10),(266,3,12),(324,10,8),(297,13,11),(370,10,9),(27,0,1),(190,7,3),(163,10,20),(368,136,126),(307,20,198),(310,77,49),(303,33,16),(426,141,135),(392,39,24),(423,107,99),(399,93,90),(431,0,172),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(245,7,1),(347,0,23),(406,0,28),(255,15,11),(311,7,6),(288,15,14),(380,12,11),(60,3,2),(197,0,10),(164,16,11),(368,163,161),(307,151,143),(310,197,188),(303,5,77),(426,130,125),(392,22,12),(423,100,96),(399,159,158),(431,0,173),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(248,10,1),(350,5,4),(404,3,2),(279,6,4),(326,0,7),(289,18,16),(387,4,3),(132,0,1),(199,0,5),(171,0,6),(371,60,58),(308,18,14),(317,33,30),(306,4,2),(428,35,34),(398,15,11),(425,50,47),(400,7,6),(431,0,174),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (forall_append (checkRows_sound orbitTable_ok rowChunk_10) (forall_append (checkRows_sound orbitTable_ok rowChunk_11) (forall_append (checkRows_sound orbitTable_ok rowChunk_12) (forall_append (checkRows_sound orbitTable_ok rowChunk_13) (forall_append (checkRows_sound orbitTable_ok rowChunk_14) (forall_append (checkRows_sound orbitTable_ok rowChunk_15) (forall_append (checkRows_sound orbitTable_ok rowChunk_16) (forall_append (checkRows_sound orbitTable_ok rowChunk_17) (forall_append (checkRows_sound orbitTable_ok rowChunk_18) (checkRows_sound orbitTable_ok rowChunk_19)))))))))))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 :=
  A249609OrbitProof.all_rows
