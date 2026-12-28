import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、97行の商のパリティを確かめる (122周期)。 -/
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
private def orb13 : Orbit := (4958150707125, 77619423047, [
  (1980635,1268461366171,1), (2619540,2721966466847,0), (2729075,229610741821,1), (5239080,408162803522,0), (5722835,1032358951546,0), (7219715,3912808409971,0),
  (9090815,1315681849096,1), (12833015,1079579434471,0), (13097700,3383053227797,0), (18336780,3713596608272,1), (21440075,4007249375821,1), (26195400,1730336325422,0),
  (27053375,1174020400321,1), (28814940,4374683369222,0), (30047135,1976768610046,1), (31918235,4337792756296,1), (38279975,465713156446,1), (39293100,77619423047,0)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (4958150707125, 107668821272, [
  (721895,865127517946,0), (3715655,1667875727671,1), (5212535,4548325186096,1), (5586755,4028899873921,1), (7457855,1431773313046,0), (7858620,3082559245547,1),
  (10478160,768755582222,0), (13819595,2517844420321,1), (18310235,1242891381346,0), (19432895,4642766151946,0), (20956320,1429842343172,0), (23575860,4074189386972,1),
  (26195400,1760385723647,1), (28788395,1573434761821,1), (33279035,298481722846,0), (34054020,4735276147922,0), (34401695,3698356493446,1), (38892335,2423403454471,0),
  (39266555,1903978142296,1), (39293100,107668821272,1)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (4958150707125, 227866414172, [
  (177575,2072702713696,0), (6913535,2639348508796,0), (10655735,2403246094171,1), (12526835,4764270240421,1), (13097700,3533300218922,0), (14023715,2686568991721,0),
  (18336780,3863843599397,0), (20011235,4292065411171,1), (23379215,4575388308721,0), (26195400,1880583316547,0), (28814940,4524930360347,1), (31237835,3583758167296,0),
  (31434480,2211126697022,1), (33108935,986631606421,1), (34980035,3347655752671,0), (39293100,227866414172,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (4958150707125, 318014608847, [
  (10478160,979101369797,1), (13097700,3623448413597,1), (13989695,3827326270921,1), (15860795,1230199710046,0), (16609235,191349085696,0), (20351435,4913397378196,0),
  (23575860,4284535174547,0), (25216295,3119019027046,0), (28958495,2882916612421,0), (36673560,2631818272172,1), (39293100,318014608847,1)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (4958150707125, 678607387547, [
  (1878575,2376929540446,1), (5239080,1009150768022,0), (7491875,4501851272071,0), (13097700,3984041192297,0), (13105175,1668622296571,1), (13853615,629771672221,0),
  (14227835,110346360046,1), (15717240,1670237528972,0), (16098935,2471370506296,1), (17595815,393669257596,0), (23583335,1999165677046,1), (26195400,2331324289922,1),
  (30693515,2046386159971,1), (31434480,2661867670397,0), (32938835,3887984994046,1), (39293100,678607387547,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (4958150707125, 858903776897, [
  (6675395,4804211676571,1), (13037135,932132076721,0), (13097700,4164337581647,0), (18650435,3057053808346,1), (19773095,1498777871821,1), (20956320,2181077298797,1),
  (22392635,2820951393721,0), (23575860,4825424342597,1), (25386395,3623699603446,1), (26509055,2065423666921,1), (29877035,2348746564471,0), (36673560,3172707440222,1),
  (39293100,858903776897,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (4958150707125, 919002573347, [
  (1538375,2675370458221,1), (2619540,3563349617147,0), (7525895,4280866877671,0), (10145435,644889692446,1), (10478160,1580089334297,0), (15010295,3808662048421,0),
  (15717240,1910632714772,0), (16881395,1211535487546,0), (23575860,4885523139047,0), (23991575,1258755970471,1), (24365795,739330658296,1), (28107995,503228243671,1),
  (31475975,786551141221,0), (33721295,2628149975296,0), (35592395,31023414421,1), (36673560,3232806236672,1), (39293100,919002573347,0)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (4958150707125, 1129348360922, [
  (4702235,4140885208921,1), (10315535,1307656233421,1), (15717240,2120978502347,1), (16677275,2393727340696,0), (17799935,835451404171,1), (21167915,1118774301721,1),
  (26195400,2782065263297,1), (31434480,3112608643772,0), (38382035,2015963477296,1), (39293100,1129348360922,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (4958150707125, 1279595352047, [
  (2619540,3923942395847,1), (4021835,1446704691046,0), (12254675,4893799944571,1), (13097700,4585029156797,0), (15717240,2271225493472,0), (17867975,2060570969071,0),
  (18336780,4915572537272,1), (19739075,4421595115321,1), (20861735,2863319178796,1), (22732835,266192617921,0), (28346135,2391114349546,1), (31434480,3262855634897,0),
  (33585215,77310686221,0), (35456315,2438334832471,1), (37701635,4279933666546,0), (39293100,1279595352047,0)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (4958150707125, 1369743546722, [
  (10478160,2030830307672,1), (12594875,772552974346,1), (13717535,4172427744946,0), (15717240,2361373688147,0), (18582395,2378049393796,0), (24944135,3464120501071,1),
  (26195400,3022460449097,0), (28686335,3228018086446,1), (33551195,1433639735296,0), (34299635,394789110946,1), (36673560,3683547210047,1), (39293100,1369743546722,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (4958150707125, 1820484520097, [
  (3443495,3205807661671,1), (10478160,2481571281047,0), (15717240,2812114661522,1), (20283395,4622422149421,1), (21780275,2544720900721,1), (22154495,2025295588546,1),
  (28516235,3111366695821,1), (36673560,4134288183422,1), (39293100,1820484520097,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (14874452121375, 70963682512, [
  (1674455,631935701741,1), (28066500,3612499901887,0), (33108935,11539867257416,1), (39293100,5029114389637,1), (40967555,10548237115991,1), (46029060,11828863930837,1),
  (56684795,8564976833141,1), (72402035,6581716550291,0), (72972900,9278957852887,0), (75218220,6587390326162,0), (78586200,9987265096762,1), (89812800,11403879584512,1),
  (97671420,9420619301662,0), (101039400,12820494072262,1), (111695135,1623565843166,1), (117879300,70963682512,0)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (14874452121375, 233342418262, [
  (4021835,14695054071041,0), (11880455,13703423929616,0), (17962560,8449706447212,1), (23575860,9158013691087,0), (47151720,3208232842537,1), (51642360,12699549910462,1),
  (66890795,6762012939641,1), (72972900,9441336588637,0), (75218220,6749769061912,1), (82608035,4778752656791,1), (84199500,10857951076387,0), (90466655,3787122515366,1),
  (101039400,12982872808012,0), (106183895,1803862232516,0), (106652700,13691180051887,0), (117879300,233342418262,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (14874452121375, 277576625587, [
  (21330540,11893815425137,1), (36068675,13793572124291,0), (43783740,14727044400637,0), (56133000,7360649064337,0), (59644535,10818681700016,1), (71850240,3394128498637,0),
  (75361775,8835421417166,0), (83076840,4810742986387,0), (98937635,5860530992891,0), (114654875,3877270710041,0), (117879300,277576625587,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (14874452121375, 725517965587, [
  (1122660,6816960262912,1), (5960975,271342923041,1), (10103940,10925142277387,1), (11226600,2142132453337,0), (29536835,12170904620141,0), (33679800,4975361428837,0),
  (34802460,11066803726162,1), (44906400,6391975916587,0), (45254075,10187644337291,0), (53112695,9196014195866,1), (66236940,3133762594762,0), (68829935,7212753913016,0),
  (71850240,3842069838637,0), (74095560,1150502311912,1), (78586200,10641819379837,1), (84547175,5229493630166,0), (85322160,2567116799662,1), (92405795,4237863488741,0),
  (99916740,7383606058012,1), (117879300,725517965587,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (14874452121375, 737276425762, [
  (4532135,722083896416,1), (5613300,1445583669637,0), (12390755,14604905876366,0), (28107995,12621645593516,0), (33679800,4987119889012,0), (43825235,10638385310666,0),
  (50519700,7112041620637,1), (51683855,9646755169241,1), (56133000,7820348864512,0), (57255660,13911791161837,1), (72972900,9945270596137,0), (78586200,10653577840012,0),
  (83118335,5680234603541,1), (92058120,9378624801037,1), (108898020,11503546532662,1), (114511320,12211853776537,1), (117879300,737276425762,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (14874452121375, 1091710011037, [
  (4490640,10583027078962,1), (16839900,3216631742662,0), (17595815,2975788763291,0), (37047780,8741428244887,1), (41171675,898339016,1), (53887680,10866349976512,0),
  (55010340,2083340152462,1), (56888915,12892090177541,1), (59500980,11574657220387,1), (64747535,11900460036116,0), (78586200,11008011425287,0), (81954180,14407886195887,1),
  (88690140,6333183615712,0), (96182015,7933939470416,1), (104040635,6942309328991,1), (117879300,1091710011037,1)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (14874452121375, 1369993568512, [
  (4736255,10998978089366,0), (7858620,14261185407037,0), (12349260,8878050353587,1), (34802460,11711279329087,0), (36170735,7032457523666,1), (59746595,4057567099391,0),
  (85322160,3211592402587,1), (96548760,4628206890337,1), (99039695,13973868513641,0), (106652700,14827831202137,0), (114756935,11990608230791,1), (117879300,1369993568512,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (14874452121375, 2163969593662, [
  (5613300,2872276837537,1), (8981280,6272151608137,1), (15717240,13071901149337,1), (22392635,1533417648491,1), (22453200,4997198569162,1), (49397040,2447292491212,0),
  (56133000,9247042032412,0), (77402975,9466458779891,0), (93120215,7483198497041,0), (94303440,8113750442212,0), (100978835,6491568355616,0), (116696075,4508308072766,1),
  (117879300,2163969593662,0)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (14874452121375, 2834201823637, [
  (28066500,6375738043012,0), (35252195,451639312391,0), (44906400,8500659774637,1), (46029060,14592102071962,1), (50969435,13342831150916,0), (52765020,6517399491787,1),
  (58828055,12351201009491,0), (90262535,8384680443791,1), (117879300,2834201823637,1)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (14874452121375, 3717766116787, [
  (7593935,5139345435491,1), (10103940,13917390428587,0), (20207880,9242562619012,0), (23311175,3156085152641,1), (39028415,1172824869791,1), (46887035,181194728366,0),
  (48274380,12784098838387,0), (56133000,10800838555537,0), (59500980,14200713326137,0), (66236940,6126010745962,0), (78321515,11089126284041,0), (83076840,8250932477587,1),
  (84199500,14342374774912,0), (101897375,8114235859766,1), (115633980,6409333643512,0), (116756640,12500775940837,1), (117614615,6130975576916,1), (117879300,3717766116787,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (14874452121375, 4200422910637, [
  (12186635,9286162390541,1), (33679800,8450266373887,0), (51479735,4328011683416,1), (67359600,12700109837137,1), (69604920,10008542310412,0), (72972900,13408417081012,1),
  (75055595,1353121259141,0), (98631455,13252682956241,0), (113388660,9583557964087,0), (117879300,4200422910637,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (24350029028325, 422310567832, [
  (249480,17815188445207,1), (498960,10858037294257,0), (748440,3900886143307,0), (997920,21293764020682,1), (1247400,14336612869732,1), (1288895,9456050883401,1),
  (1496880,7379461718782,0), (1746360,422310567832,0)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (24350029028325, 1096026786007, [
  (249480,18488904663382,0), (498960,11531753512432,0), (748440,4574602361482,0), (971375,23411601117026,1), (997920,21967480238857,0), (1496880,8053177936957,1),
  (1746360,1096026786007,0)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (24350029028325, 1302266444632, [
  (249480,18695144322007,0), (748440,4780842020107,1), (997920,22173719897482,1), (1016735,17636890675526,1), (1746360,1302266444632,0)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (24350029028325, 1494756792682, [
  (249480,18887634670057,0), (498960,11930483519107,1), (997920,22366210245532,0), (1175495,19658039330051,1), (1247400,15409059094582,1), (1746360,1494756792682,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (24350029028325, 2333464737757, [
  (498960,12769191464182,1), (748440,5812040313232,1), (997920,23204918190607,1), (1243535,22641639724826,1), (1496880,9290615888707,0), (1746360,2333464737757,1)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (24350029028325, 2347214048332, [
  (249480,19740091925707,0), (498960,12782940774757,1), (748440,5825789623807,0), (997920,23218667501182,0), (1130135,23315355943001,1), (1247400,16261516350232,1),
  (1496880,9304365199282,1), (1746360,2347214048332,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (24350029028325, 2470957843507, [
  (109535,2911379049701,0), (249480,19863835720882,1), (498960,12906684569932,1), (748440,5949533418982,0), (997920,23342411296357,0), (1247400,16385260145407,1),
  (1496880,9428108994457,0), (1746360,2470957843507,0)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (24350029028325, 3474657515482, [
  (249480,20867535392857,1), (498960,13910384241907,0), (563135,17155664805401,0), (1247400,17388959817382,0), (1496880,10431808666432,1), (1746360,3474657515482,0)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (24350029028325, 4189621665382, [
  (249480,21582499542757,1), (748440,7668197240857,0), (1247400,18103923967282,1), (1496880,11146772816332,1), (1651775,9841031579501,0), (1746360,4189621665382,0)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (24350029028325, 4409610634582, [
  (498960,14845337361007,0), (748440,7888186210057,1), (1247400,18323912936482,1), (1496880,11366761785532,0), (1583735,18503097241751,1), (1746360,4409610634582,0)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (24350029028325, 6059527903582, [
  (200255,10418502623651,0), (249480,23452405780957,1), (498960,16495254630007,0), (748440,9538103479057,1), (1746360,6059527903582,0)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (24790753535625, 59645771026, [
  (1130135,3114728402318,1), (1190700,24079566917401,1), (2831135,21153699448568,1), (3402000,14795049434776,1), (3742200,5490001307401,0), (3912300,298547819026,1),
  (4021835,2738644318943,1), (7083635,13436043444818,1), (8164800,9556002179026,0), (10206000,20552962076026,0), (10655735,4538808579068,0), (13887635,10141808173568,1),
  (14057735,16903855985318,1), (15649200,20416713251776,0), (16669800,7591592760901,1), (20412000,13021948297276,0), (20691635,17626161396068,1), (21882335,288965115818,1),
  (22453200,7851025453651,0), (25855200,22586429117401,1), (26365500,8089927501651,0), (27556200,22409119003651,1), (27726300,12906230117776,1), (27835835,12765997857068,1),
  (28066500,3601181990401,1), (28516235,23646306363443,1), (29257200,2830349601151,0), (29536835,4936356518318,0), (30897635,10529090790443,1), (31748135,5536411271693,0),
  (34299635,8881973154818,1), (34469735,18877597514693,0), (36571500,15648937614151,1), (39572735,22335144732818,0), (40253135,23514723594818,0), (41273735,1571197201568,1),
  (42804635,23626708929818,1), (43715700,23958249471151,0), (44226000,24551771746651,1), (45696335,14627754051443,0), (45927000,16829449687276,1), (46437300,15267254264026,1),
  (47057135,2974746733568,0), (48247835,6116868591443,0), (52390800,1712362673401,1), (53581500,941530284151,0), (53861135,3991946859818,0), (54432000,11631463721026,0),
  (56133000,7142718209776,1), (56983500,1664768906026,0), (58453835,20576974973318,1), (59134235,14211541889693,1), (59984735,2751709274693,1), (61576200,23174352126151,1),
  (62366135,23048118032318,0), (62426700,1528520081776,0), (63277200,2517723874276,1), (63787500,12811975794151,0), (64917635,525067530443,0), (64978200,2340413760526,1),
  (67469135,8182064811068,1), (67639235,11710536074693,1), (67809335,8771854242068,0), (70081200,8275636515526,1), (70251300,14940630370276,0), (71721635,11242997301068,0),
  (71891735,21238621660943,0), (72061835,3209915937068,0), (72292500,3302554430401,0), (73993500,20370985906651,0), (75123635,17140891611068,0), (75293735,14202209778443,0),
  (75974135,7836776694818,1), (76994735,24696168879068,0), (78525635,20883068222318,1), (79436700,9456148588651,0), (80226635,1196979540443,0), (81137700,3889544228026,0),
  (81648000,4483066503526,1), (82097735,8752256808443,0), (83118335,16988778197693,1), (84479135,5335770879818,0), (84709800,12355635554026,0), (86520335,9952366315193,0),
  (88221335,20446325415818,1), (92194200,23216346626776,1), (92364300,20180610837151,0), (92704500,22732010052901,0), (92984135,14691212407943,1), (93154235,13908248274068,1),
  (93895200,24116895362401,0), (95256000,22466044882276,0), (95596200,21783867549901,0), (96386135,2265506278568,1), (97297200,17295122038651,0), (97807500,18966503163526,0),
  (98087135,3058735734818,0), (99277835,12668010688943,1), (99958235,10614013002818,0), (103420800,14716659700276,0), (104101200,12274446186151,0), (104891135,10543088957318,0),
  (104951700,22964379623026,1), (105972300,2594247186526,0), (107442635,16044368539193,0), (109714500,8024602722901,1), (109994135,7533483079193,1), (110565000,18714536159776,1),
  (111075300,22541634983401,0), (111184835,6364169539568,0), (111695135,15871724481068,0), (115327800,3774759259651,1), (116798135,4239247807943,1), (117138335,517601841443,1),
  (117879300,9975947185276,0), (118559700,8611592520526,0), (122751635,23183433645443,1), (123772235,15252072294068,1), (125533800,15645204769651,0), (125874000,22508039382901,0),
  (126214200,15358708954276,1), (127575000,23408588118526,1), (128705135,8713995152318,1), (128765700,10781308386151,1), (128875235,24098913759068,1), (131317200,4048190119276,0),
  (131487300,18258195919651,0), (136420200,7827695175526,1), (137210135,2979412789193,1), (138060635,21699627956693,0), (138121200,11961820459276,1), (138291300,22938249711526,1),
  (139081235,10534690057193,0), (142653335,13493902534568,0), (143163635,17612163229193,0), (143333735,7128469450943,1), (143394300,7316295479026,1), (144925200,17719733100526,1),
  (145775700,9008207248651,1), (146735735,1169916417818,0), (146905835,7931964229568,0), (147476700,13142332532401,0), (148436735,23520322861568,0), (149177700,12965022418651,0),
  (149967635,21862939903568,0), (150878700,18177006551776,1), (151729200,4076186453026,1), (152579700,10454684492401,1), (153539735,8654269640318,1), (153600300,19186740989026,1),
  (155981700,13333640813026,0), (156771635,22880140029818,0), (156941735,13474305100943,1), (159383700,7589726338651,0), (159493235,7119137339693,0), (161024135,14084625176693,0),
  (161595000,9083797349776,0), (161874635,18792675302318,1), (161935200,11635196565526,1), (163296000,2439334139776,0), (164146500,9895691028526,0), (164486700,11369231394901,0),
  (164656800,15878507550901,1), (166297235,1669184369693,1), (169759800,5645847565276,0), (169869335,1394820298943,1), (170440200,6437210599276,1), (171400235,21294614328443,0),
  (171460800,10857831698401,0), (172080635,1994875052318,0), (173271335,4059138060818,1), (173842200,12549743468026,0), (174692700,15694664959276,0), (175822835,17105429588318,0),
  (176333135,744372144818,1), (177183635,7608139969193,0), (178884635,1934216329193,1), (179735135,15265137249818,1), (181496700,3128977161151,0), (182626835,17044770865193,1),
  (184157735,3530940564068,0), (184838135,12255531371693,0), (184898700,17864380824901,1), (187450200,11131262558026,0), (187620300,550514822776,1), (188811000,9480412077901,1),
  (189321300,1451063558401,1), (189941135,8168066644193,0), (191131835,14543765050193,1), (192662735,10730664393443,1), (192832835,18570571054568,0), (194254200,19044892898026,0),
  (195384335,24071850636443,1), (196465500,59645771026,0)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (193367877577875, 3583617869519, [
  (857975,52074786860167,0), (6735960,108554751411794,1), (23575860,80930768900669,1), (31169795,46549990357942,0), (33679800,141703530425144,1), (41273735,173620309909117,1),
  (50519700,114079547914019,0), (58113635,63124379864617,0), (60623640,174852309438494,0), (67359600,86455565402894,0), (68217575,190194699415792,0), (74953535,145996327397992,0),
  (77463540,147228326927369,1), (81689495,101797955380192,1), (101897375,162570716904667,1), (107775360,136178733922919,1), (108633335,118372344886867,0), (111143340,91980361905119,0),
  (115369295,74173972869067,0), (117879300,3583617869519,0)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (193367877577875, 5046706271294, [
  (9124835,53210318157067,0), (10103940,65819467795769,1), (16839900,170790601338044,0), (19228775,180280637708242,0), (42804635,25586335645942,1), (69748475,42160725152617,0),
  (76484435,191330230712692,1), (94303440,121067432818019,1), (101039400,32670688782419,1), (117879300,5046706271294,1)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (193367877577875, 6029377585919, [
  (10103940,66802139110394,0), (10655735,14231022676942,1), (16839900,171773272652669,1), (20759675,141301342228117,1), (27495635,97102970210317,1), (30863615,75003784201417,0),
  (33679800,144149290141544,0), (44335535,179974917743692,1), (50519700,116525307630419,1), (53887680,72326935612619,1), (78015335,152350935232567,1), (87567480,17078970590369,1),
  (98223215,19755819179167,1), (101039400,33653360097044,1), (111695135,124726952721442,0), (117879300,6029377585919,0)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (193367877577875, 7798185952244, [
  (16779335,113655522576667,1), (33679800,145918098507869,0), (40415760,57521354472269,0), (50459135,86031540065542,0), (50519700,118294115996744,1), (63931055,191002673607817,1),
  (67299035,168903487598917,0), (84199500,63046150974494,0), (90874895,14209185536617,1), (97671420,79620540481169,1), (107714795,97081133069992,0), (107775360,140393302005644,0),
  (117818735,30783575043292,0), (117879300,7798185952244,0)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (193367877577875, 16947947748419, [
  (1470335,155626506281317,0), (3367980,166117453308494,1), (4838315,133527320272417,0), (10103940,77720709272894,0), (20207880,138493470797369,0), (21678215,23031390227917,0),
  (26943840,50096726761769,0), (45254075,61704965743492,0), (50519700,127443877792919,1), (51990035,17506593725692,1), (60623640,188216639317394,0), (62093975,144576913276867,0),
  (68829935,100378541259067,1), (70727580,55621523263994,0), (77463540,160592656806269,0), (78933875,34080983232367,1), (84199500,72195912770669,1), (85669835,183250488792442,1),
  (95773775,116952930765742,0), (101039400,44571930259544,1), (105877715,50655372739042,0), (117879300,16947947748419,0)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (193367877577875, 18913290377669, [
  (3367980,168082795937744,0), (4532135,10409523120067,0), (10103940,79686051902144,1), (33679800,157033202933294,1), (37047780,112834830915494,1), (41579915,154054232177917,1),
  (50519700,129409220422169,0), (55051835,65657488142317,1), (67359600,101785237911044,1), (71891735,148529435675692,0), (87567480,29962883382119,1), (88731635,38033505631192,1),
  (92099615,15934319622292,1), (98835575,165103825182367,1), (101039400,46537272888794,0), (105571535,120905453164567,0), (108939515,98806267155667,1), (117879300,18913290377669,0)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (193367877577875, 21206190111794, [
  (6981575,58538580396367,1), (10103940,81978951636269,1), (23821475,141410527929742,1), (26943840,54354969125144,0), (30557435,97212155911942,1), (57501275,113786545418617,1),
  (67605215,47488987391917,0), (70727580,59879765627369,1), (77463540,164850899169644,1), (101039400,48830172622919,1), (108020975,169034510440867,0), (111143340,109602934147394,0),
  (114756935,124836138423067,1), (117879300,21206190111794,1)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (193367877577875, 34199288605169, [
  (15248435,99068312839567,0), (26943840,67348067618519,0), (33679800,172319201160794,1), (35456315,159841074364042,0), (50519700,144695218649669,1), (53887680,100496846631869,1),
  (59032175,5146772301742,1), (65768135,154316277861817,1), (67359600,117071236138544,0), (69136115,132217091852917,0), (70727580,72872864120744,0), (75872075,88018719835117,1),
  (77463540,177843997663019,0), (82608035,43820347817317,0), (92711975,170890667368492,0), (94303440,150220015151894,0), (99447935,126692295350692,0), (101039400,61823271116294,0),
  (116287835,16196365306192,0), (117879300,34199288605169,1)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (193367877577875, 34308474306794, [
  (6063035,138375165424567,0), (10103940,95081235831269,0), (20207880,155853997355744,1), (26270915,5780049371167,1), (67359600,117180421840169,0), (73422635,83127200402317,0),
  (90262535,165999147935692,1), (101039400,61932456817919,1), (117206375,182573537442367,1), (117879300,34308474306794,0)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (193367877577875, 38348345266919, [
  (3001235,122652424390567,0), (3367980,187517850826994,1), (10103940,99121106791394,0), (13105175,56354866363867,0), (19841135,12156494346067,1), (26943840,71497124280269,0),
  (29945075,139226813897242,0), (33679800,176468257822544,1), (46784975,28730883852742,0), (56888915,155801203403917,0), (67359600,121220292800294,1), (70360835,67404459368317,1),
  (77463540,181993054324769,0), (84199500,93596310289169,0), (87200735,150276406901692,1), (87567480,49397938271369,1), (107408615,17681290848292,0), (117879300,38348345266919,0)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (193367877577875, 50970212374769, [
  (6735960,155941345917044,0), (18922595,100160169855817,0), (22290575,78060983846917,0), (35762495,183032117389192,1), (52602395,72536187344692,0), (57255660,73069398383669,1),
  (79546235,89110576851367,0), (107775360,183565328428169,0), (111143340,139366956410369,1), (117879300,50970212374769,0)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (223116781820625, 18255463465889, [
  (160683935,201790785540277,0), (278563235,172041881297527,1), (581681435,95544698959027,0), (918479435,10547829694027,1), (1709954735,33921968741902,1), (1760474435,21172438352152,1),
  (1768189500,18255463465889,0)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (223116781820625, 21783001518389, [
  (229574435,125318799902152,0), (600052235,31822243710652,0), (633732035,23322556784152,0), (650571935,19072713320902,1), (818970935,199691060509027,0), (903170435,178441843192777,0),
  (987369935,157192625876527,1), (1071569435,135943408560277,1), (1408367435,50946539295277,1), (1475727035,33947165442277,1), (1768189500,21783001518389,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (223116781820625, 39420691780889, [
  (51990035,20214963737902,1), (102509735,7465433348152,0), (136189535,222082528242277,0), (186709235,209332997852527,0), (405627935,154085032830277,1), (557187035,115836441661027,0),
  (574026935,111586598197777,0), (607706735,103086911271277,1), (742425935,69088163565277,1), (1079223935,207208076120902,0), (1314982535,147710267635402,0), (1365502235,134960737245652,1),
  (1449701735,113711519929402,0), (1768189500,39420691780889,0)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (223116781820625, 69404765227139, [
  (22902935,121917245351527,1), (595459535,200539349421652,1), (1403774735,219663645006277,1), (1538493935,185664897300277,1), (1622693435,164415679984027,1), (1768189500,69404765227139,1)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (223116781820625, 71168534253389, [
  (99447935,184615034784652,0), (352046435,120867382835902,1), (554125235,69869261276902,1), (722524235,27370826644402,0), (1194041435,131491991494027,1), (1227721235,122992304567527,0),
  (1261401035,114492617641027,0), (1429800035,71994183008527,1), (1615038935,25245904912777,1), (1699238435,3996687596527,0), (1768189500,71168534253389,0)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (223116781820625, 73814187792764, [
  (29026535,435553943527,1), (79546235,210802805374402,0), (298464935,155554840352152,1), (803661935,28059536454652,0), (1308858935,123681014377777,1), (1393058435,102431797061527,1),
  (1768189500,73814187792764,1)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (223116781820625, 104680145752139, [
  (122411435,20080581335902,1), (206610935,221948145840277,0), (324490235,192199241597527,0), (459209435,158200493891527,0), (526569035,141201120038527,1), (1132805435,211323537182152,1),
  (1200165035,194324163329152,0), (1217004935,190074319865902,0), (1301204435,168825102549652,1), (1385403935,147575885233402,1), (1452763535,130576511380402,0), (1768189500,104680145752139,1)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (223116781820625, 110853337344014, [
  (205080035,106807624026652,0), (390318935,60059345930902,0), (423998735,51559659004402,0), (457678535,43059972077902,0), (929195735,147181136927527,0), (1063914935,113182389221527,1),
  (1232313935,70683954589027,1), (1316513435,49434737272777,1), (1636471535,191804493291652,1), (1686991235,179054962901902,0), (1768189500,110853337344014,0)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (223116781820625, 116144644422764, [
  (114756935,7020291641527,1), (401035235,157889734586902,0), (485234735,136640517270652,0), (906232235,30394430689402,1), (939912035,21894743762902,1), (1243030235,168514343245027,0),
  (1461948935,113266378222777,1), (1768189500,116144644422764,1)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (223116781820625, 132900450172139, [
  (319897535,215405402642902,0), (673535435,126158689914652,1), (825094535,87910098745402,1), (1044013235,32662133723152,0), (1077693035,24162446796652,0), (1128212735,11412916406902,0),
  (1633409735,107034394330027,0), (1751289035,77285490087277,0), (1768189500,132900450172139,1)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (223116781820625, 218443247945264, [
  (175992935,4794583108402,1), (344391935,185412930296527,0), (765389435,79166843715277,1), (832749035,62167469862277,1), (967468235,28168722156277,1), (1102187435,217286756270902,0),
  (1169547035,200287382417902,1), (1337946035,157788947785402,0), (1388465735,145039417395652,1), (1472665235,123790200079402,1), (1725263735,60042548130652,0), (1768189500,218443247945264,1)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (322279795963125, 1645449233143, [
  (449735,158166169973624,0), (850500,200666719806268,1), (1020600,145188251636143,1), (2041200,106572908494768,0), (4252500,71948909335018,1), (5273100,201479546696143,0),
  (6804000,150562614505018,0), (7654500,97364914324393,0), (8104235,40427588387999,1), (8444435,214239093630374,1), (10206000,77893464201268,0), (10995935,221700116574749,0),
  (11676335,148958175803249,1), (12696935,264039905315999,0), (13948200,286607998729768,1), (14397935,54160723303499,1), (15928835,100673832195749,1), (16098935,320695152714749,1),
  (16159500,27789358900018,1), (18030600,132146626164268,1), (20412000,140129314127518,0), (21031835,87571548000749,0), (21432600,59477475860518,1), (22902935,139750181632874,0),
  (24603935,154065640290374,1), (25004700,155524498056643,1), (25114235,281667330256124,1), (25454435,259308524912249,1), (31067735,93564629845499,0), (31407935,141266649710999,0),
  (32088335,40500378855749,1), (32319000,25908938483143,0), (32659200,41061487519768,1), (33108935,253667263661624,0), (33339600,155439575844268,0), (34360200,32751242451643,1),
  (35210700,259796843108518,0), (35891100,149980290763018,1), (39973500,23543248281268,1), (40994100,321219866144893,0), (41613935,16976926027874,0), (41674500,225415478841268,0),
  (42464435,192280635859124,1), (43314935,31292384685374,1), (43825235,158894074651124,0), (44226000,304029184011268,1), (45015935,17583513259124,1), (45526235,117160873141124,1),
  (46777500,32338763134393,0), (47397335,169339506773249,0), (48928235,187828285581749,1), (49669200,280238832801643,1), (50629235,174119414155499,1), (51200100,5127259940518,0),
  (51819935,130894008056624,0), (52670435,292185552845999,1), (53581500,181255928406268,0), (54371435,278476681419749,1), (54602100,226713575516143,1), (56752835,107952878970749,1),
  (56922935,201864714112874,0), (56983500,108586778102518,1), (57153600,53108309932393,1), (60324935,216483466385999,1), (60385500,302148763594393,1), (60835235,63841855514249,0),
  (61175435,69507380254124,1), (62426700,308991067562893,1), (64407335,88299452678249,1), (65488500,109072047887518,1), (66788735,226043281150499,1), (67189500,170822628028768,0),
  (67809335,102918204951374,0), (71442000,199089593005018,1), (74613335,62094884288249,0), (75014100,309148780243018,0), (76034700,144423951724768,1), (76715100,90656059546768,0),
  (77164835,41531577148874,1), (77735700,234198861949768,0), (78185435,156613306661624,0), (82437935,94316798012249,1), (82498500,82018257373768,1), (83118335,287805993036374,0),
  (84649235,250246111677374,1), (85669835,43048045226999,1), (85900500,247555912781893,1), (86350235,264561570334874,0), (86921100,166904074514893,1), (87370835,155448659177624,0),
  (87601500,281282162839393,0), (88221335,316740203966999,1), (88792200,271261341779143,1), (89302500,188898927520018,0), (89472600,63359634140518,1), (90153000,275822877758143,0),
  (90323100,38186264043643,0), (91343700,167716901404768,1), (97746935,293216751139124,0), (98597435,146240665007249,0), (99678600,237692804401768,0), (100298435,90495298455374,1),
  (101659235,71120902289249,0), (103250700,39484360718518,0), (103700435,217211371063499,1), (103761000,139280092003768,1), (104101200,98383980872893,0), (104550935,252393430475999,1),
  (105632100,243637359268018,1), (107333100,235327114199893,1), (108183600,140092918893643,1), (110735100,134633633812393,1), (111415500,178950896927518,1), (112885835,61912908118874,0),
  (113055935,155824743260999,1), (113456700,297890521231018,1), (114416735,80401686927374,1), (115607435,233346591414749,1), (118559700,216911125859143,0), (118839335,69980518294499,0),
  (119070000,288682527060643,1), (121390835,77441541238874,0), (121621500,16992106183768,0), (123091835,119781329980124,0), (123261935,129620174870999,0), (123942335,56878234099499,0),
  (124112435,52704913948499,1), (125023500,112468936382518,0), (125363700,225706640712268,1), (125473235,5306187698624,1), (128194835,8593890491999,1), (128425500,165909271455643,0),
  (129725735,209240814844874,1), (130746335,16054913436374,0), (130916435,292124894122874,0), (130977000,216498646541893,1), (131766935,33051487655999,1), (136080000,219592241421268,1),
  (138230735,224769447964874,1), (138631500,312218111633143,1), (138971700,173236845209143,0), (139251335,241766022184499,1), (139482000,132910926075643,1), (140271935,230738266320374,1),
  (140782235,204206140825499,0), (141353100,237268193339893,1), (143054100,74824132811143,0), (143904600,259833238342393,0), (144925200,179181400075393,0), (146055335,256991361688874,0),
  (146225435,599070784124,0), (146456100,268386118303018,1), (148157100,288100203318643,1), (148837500,10137670470643,1), (149688000,293231931295018,0), (150137735,142819513022999,0),
  (153539735,143426100254249,1), (154560335,314556489934499,0), (156431435,44455327603499,0), (157281935,247783367518499,0), (158132435,198892436679749,1), (158812835,154174825991999,1),
  (158982935,107965010715374,0), (159833435,171171400211624,1), (161765100,151557417564268,1), (162785700,56893414255393,0), (164085935,38814066352874,1), (164146500,173552270569393,0),
  (166017600,277909537833643,1), (166637435,186396739715999,1), (168399000,47685420085018,0), (169699235,195349967249249,1), (170039435,144966831821624,1), (171801000,143162250283768,0),
  (172420835,86540349707624,1), (174972335,23940547442624,1), (175203000,196602585356893,0), (175652735,301502732717999,1), (175992935,125010111913499,1), (177244200,259493549492893,0),
  (179455500,308942540584393,1), (180646200,172812234147268,0), (182007000,317495420545018,1), (182177100,219980457249268,1), (183307235,141727656006749,0), (184898700,229103529207268,1),
  (185348435,63623484110999,1), (185749200,203930159110393,1), (186259500,163604239976893,0), (190512000,219895535036893,1), (194363735,178729477112999,1), (194533835,132519661836374,0),
  (194764500,220138169929393,0), (196465500,1645449233143,0)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (580103632733625, 2501067222727, [
  (2755620,205520960824252,1), (3674160,348859949917552,1), (5817420,136843154502127,0), (6123600,293917704859852,1), (7348320,39449508652627,0), (9124835,521366268615911,1),
  (9185400,225239898537727,1), (10716300,127846252688227,1), (11941020,226484615536252,1), (12247200,282671577592477,1), (17452260,304639740759427,1), (19901700,174031804475602,1),
  (20453495,415521649460636,1), (20514060,210740037361927,0), (22902935,367414429324661,0), (24188220,481433228830627,1), (24433835,75670234582661,1), (25046195,196058389194386,1),
  (26577095,560083518412136,0), (27556200,569829972866227,1), (28720355,161730404603486,1), (29699460,332591280375427,0), (32148900,176761447016227,1), (33619235,141181655557661,1),
  (35823060,321345153108052,1), (36741600,35911891919977,1), (37966320,235437843069502,0), (39497220,440706962124502,0), (39742835,8302656680036,0), (42865200,529103706160102,1),
  (44947895,514553080834511,0), (49601160,125793561497677,1), (51990035,549645365336786,1), (53214755,185096144751236,0), (58725995,57938476638761,0), (59705100,390983793604477,1),
  (61787795,155441308189886,1), (61848360,103301306962927,1), (64237235,409996852958411,1), (66380495,112531327451261,0), (67971960,470383635826177,1), (71891735,288036424243286,0),
  (72564660,77315109976177,0), (73483200,321541687370977,0), (74647355,262290435800111,0), (77096795,62851833211886,0), (81077135,50885080313786,0), (81137700,61570531801852,1),
  (81750060,224388250065052,1), (83832755,151248577247486,1), (84138935,224053603091036,1), (84751295,394885551853511,0), (84811860,332263723270552,0), (85669835,411525452781161,0),
  (87200735,195446949265286,0), (88486020,401181738136252,1), (88731635,509028284332286,0), (88792200,230371626514102,0), (93384900,114743968493227,0), (99141755,8215308118736,0),
  (101039400,333988857356227,0), (104040635,416438809354286,1), (106796255,62808158931236,1), (107102435,312166464302411,0), (107775360,510782345427427,1), (112980420,557972405669752,1),
  (113286600,34055734992352,0), (115981655,229207168207736,1), (116900195,195403274984636,1), (117512555,13128664691861,1), (125533800,213338657060602,1), (128535035,389360755351286,1),
  (130065935,375057428438411,0), (131351220,549455920943002,0), (134719200,57749032244977,1), (137414255,129848179728986,0), (139251335,11796599132036,1), (139311900,396115521580852,0),
  (141394595,395322294660011,1), (143904600,280487863559977,1), (145068755,310550515918361,1), (145435500,183094217710477,0), (146905835,15945655793786,1), (148436735,354748887936161,0),
  (148497300,89194514312977,1), (149109660,252012232576177,0), (149661455,91087255652111,1), (151498535,527917410713411,0), (152783820,169598864989627,0), (153090000,175342032895102,0),
  (153641795,104342399829386,1), (154620900,229279769497852,1), (157682700,211045757326477,0), (158295060,96422607760552,0), (169011360,221767793226052,1), (171154620,564632733468877,0),
  (171400235,140198984243036,1), (172991700,119875696469602,1), (173543495,321949503168011,0), (175747320,398561281297252,0), (175992935,324286077182786,1), (177584400,4248038448727,1),
  (181258560,249719332842052,0), (181810355,345599126139986,1), (182116535,216628975380536,1), (185790695,560629446920261,0), (186403055,50470174647611,0), (187321595,546326120007386,0),
  (189464855,501079565253986,1), (190443960,270682987554052,0), (192832835,545277937271786,1), (195649020,166541665344127,0), (197486100,503663437681477,0), (201099695,140155309962386,0),
  (203242955,271462034736611,1), (208141835,477910359369161,1), (210958020,277146781090252,1), (212428355,34310690807111,0), (214938360,553583140464427,1), (219470495,422509534364636,0),
  (222592860,293611984895302,1), (223450835,536652266843411,0), (224981735,118798586724536,0), (225042300,238669739837602,1), (227124995,527546179327886,1), (228716460,433697240080177,1),
  (230799155,493218194736986,1), (231105335,540801323505161,0), (231165900,227423612570227,0), (232390620,300840078342877,0), (232636235,299500922913911,0), (233309160,141516302531677,0),
  (235391855,399864419847611,0), (240045120,318309790602877,0), (241515455,90432141442361,0), (241821635,339790446813536,0), (245556360,295577327524552,1), (249230520,162720165787252,0),
  (249476135,520492783002911,0), (250088495,136442996107136,1), (251619395,223027257495761,0), (254129400,506829823028602,0), (255599735,84951019220786,1), (258415920,385458997102252,1),
  (260865360,103519678366177,1), (261783900,473855741137852,1), (263254235,416984737862411,1), (264785135,402681410949536,0), (269438400,112996997267227,0), (269990195,505381481898011,0),
  (273970535,39420581643161,1), (274643460,160187057509552,0), (277092900,130466709527227,1), (277644695,30314494127636,0), (281318855,576090142270361,0), (281685600,393167507636977,1),
  (282237395,290067278293511,0), (290871000,313243574047477,1), (291422795,128581625590136,0), (292035155,173304088975736,1), (293932800,572450429705227,0), (295403135,217502460993536,1),
  (296627855,559166358518486,0), (298525500,255047595081352,0), (300668760,169140285042802,0), (301281120,4073341326127,0), (302139095,305899205029136,0), (304588535,383901470270036,0),
  (306792360,183116054850802,0), (309854160,13550660227177,0), (310772700,434330517149602,0), (313834500,542205990355102,0), (314998655,437970229714736,1), (315059220,60740720469502,1),
  (321428435,24789697625411,0), (323019900,8287909408852,0), (324244620,207813860558377,1), (326081700,570157529971102,0), (329082935,79382548437911,1), (329695295,477211570878761,1),
  (331899120,502724440647502,1), (336737435,58309708024286,0), (338328900,396333892984102,0), (341942495,211453573123511,0), (342554855,256176036509111,1), (342861035,505534341880286,0),
  (345677220,332394746112502,1), (345922835,300374408526911,0), (348066095,431681133301136,0), (349045200,420791490148102,1), (350515535,106133045336036,0), (351188460,334884180109552,1),
  (352046435,344048689176911,1), (353637900,2501067222727,1)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (580103632733625, 2652901893514, [
  (1470335,316956651659402,1), (11574275,499274936232827,1), (40415760,300991913013664,0), (43783740,422537436062614,0), (62093975,250659093632702,0), (90935460,383863860547039,1),
  (112613675,2043251032577,1), (117879300,196020779471389,0), (151559100,251268744493639,1), (178502940,63425663417989,1), (203549135,482700546726152,1), (208814760,577231738124914,0),
  (213653075,84915198565952,0), (242494560,52376070413539,1), (243964895,51766419552602,1), (245862540,173921593462489,0), (254068835,234084704126027,1), (294484595,383254209686102,1),
  (303118200,499884587093764,0), (304588535,565572494259527,1), (313222140,284417523506989,0), (319958100,527508569604889,0), (345004295,134638367085977,0), (353637900,2652901893514,1)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (580103632733625, 6518075731039, [
  (67359600,117014005775539,0), (77463540,481650574922389,0), (85057475,278304913284152,1), (87567480,266183511335614,1), (127983240,564522522455764,1), (145681115,212007355257452,1),
  (175992935,178858576244102,0), (202078800,338005865864539,0), (229022640,150162784788889,0), (236616575,112561018217402,1), (246720515,294879302790827,0), (255966480,542423336446864,0),
  (262702440,205410749811139,0), (277032335,261730523777477,1), (287136275,444048808350902,1), (306486180,45191651246614,0), (323326080,72815633757739,1), (327552035,13114681177352,0),
  (337655975,195432965750777,1), (347759915,377751250324202,1), (353637900,6518075731039,1)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (580103632733625, 7850141290864, [
  (16839900,35474123801989,1), (27495635,174665845301702,1), (50519700,90722088824239,0), (57807455,141517066288352,0), (84199500,145970053846489,0), (117879300,201218018868739,1),
  (128535035,257537792835077,0), (168950795,406707298395152,0), (185238900,311713948913239,1), (229574435,340409740368452,0), (235758600,394585896446614,0), (259886255,307260961355102,0),
  (276174360,112821274833139,0), (280094135,91793897768327,0), (330613835,423281687901827,1), (333430020,438784268464414,0), (350269920,466408250975539,1), (353637900,7850141290864,1)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (580103632733625, 8044623556831, [
  (612360,152453632526056,1), (1164155,88236315326408,1), (1470335,148987239710558,0), (2755620,65170582647031,1), (8266860,507307162807306,1), (9185400,433868859894331,0),
  (10410120,142583245099156,0), (10716300,202176801046081,0), (13411355,500521524662408,0), (14329895,178336356307358,0), (14942255,375503896301783,0), (15309000,440310816290206,0),
  (18922595,433830898109858,1), (22657320,306798540343156,0), (27250020,418823070210406,0), (29026535,168640666003058,0), (31782155,513623808857408,1), (36435420,37546600135906,1),
  (41946660,479683180296181,0), (42865200,406244877383206,1), (46478795,352596736100858,0), (48682620,126096204153781,0), (51071495,128875233471233,1), (51990035,563346977377433,0),
  (54133295,55393256277608,0), (55112400,545238275551831,1), (57807455,532185378133658,0), (61175435,443788634098058,0), (63931055,334777629595658,0), (64910160,459702196898806,0),
  (67053420,221087764567531,1), (67971960,97205667503806,1), (68523755,60612332815283,0), (68584320,418167956000656,0), (68829935,121363257199433,0), (68890500,225542541193831,1),
  (70115220,9922617624781,0), (70360835,248564599592558,0), (72504095,472045893678608,1), (76238820,369471133075906,0), (77157360,270810933087556,1), (78627695,375525733442108,1),
  (86955120,286162442736031,0), (93018155,229413427527533,0), (93324335,113611072384058,0), (97059060,335885611256056,0), (100120860,301273743840931,0), (102264120,390543973489531,1),
  (103734455,10059352962908,1), (106244460,307715700236806,1), (106856820,527790400432156,1), (109245695,220809594239483,0), (109858055,367533340083158,0), (110776595,348010936632608,0),
  (115369295,426952198907483,1), (116042220,70848239131531,0), (116348400,357438868756831,1), (119104020,86680165867156,1), (120941100,292910119096456,0), (127616495,486130849188233,0),
  (128228855,431079418428908,0), (131351220,74342181583531,0), (134352455,309337361117033,0), (134413020,165839799545281,1), (136862460,87706511462431,1), (138393360,385674291197056,1),
  (139005720,50867255734156,0), (139311900,186126502907206,1), (142986060,396811232762806,0), (143598420,314223168053656,1), (145129320,32087315054656,0), (147518195,21108945967358,0),
  (148130555,445273559640158,0), (148191120,350582006694781,1), (149661455,320255931279533,0), (150579995,351177321979733,1), (151252920,442079624656531,0), (152723255,171108262859783,0),
  (153090000,446534401282831,1), (154254155,424419090629783,0), (157315955,174383833908533,1), (157622135,336022346594183,1), (160744500,19509122227456,1), (161969220,308327140165906,1),
  (166501355,458375843835158,1), (166807535,317351591616308,1), (166868100,25951078623331,0), (168032255,5473553494658,1), (168950795,515610988626983,0), (169011360,14333719970431,1),
  (169623720,335296008467281,1), (171094055,562539003185408,1), (171460800,541525961696581,0), (173543495,140558103545108,0), (175747320,240850376561656,1), (179054735,250420756520183,0),
  (181810355,141409752017783,0), (182728895,399328216396358,0), (183647435,455471504171933,0), (183708000,302190903734581,1), (186403055,447348087971033,0), (187994520,203290495202656,1),
  (189525420,299483098334281,1), (191056320,168678627787531,1), (193505760,65323442629306,0), (196567560,81155369364931,1), (201099695,185433426912983,0), (201160260,218401796307556,1),
  (201772620,110591834523031,0), (202630595,211747181004608,0), (202691160,566813370192931,1), (203303520,307672025956156,0), (207283860,224843752703431,0), (207896220,444918452898781,1),
  (209427120,213226394050531,1), (211815995,16523146499108,0), (212428355,541575348473408,0), (212488920,556942982766031,1), (212734535,526660581631433,0), (215796335,453178604437808,1),
  (218551955,419833291161533,0), (218858135,329252833093433,0), (221674320,175666512691531,0), (224675555,146759851397408,1), (225042300,578976657353956,0), (226206455,173073605489033,0),
  (228716460,436554828154306,1), (229328820,253079175143656,1), (234167135,289727609105183,0), (234840060,190777813796431,0), (235391855,557953203717158,1), (238453655,534915020674283,0),
  (243046355,311193518044658,0), (243352535,548497721956433,1), (244577255,312285375060908,1), (247026695,16413960797483,1), (249230520,267710059161406,0), (249536700,352525512183706,0),
  (250700855,568871773879658,0), (256824455,194910745814033,1), (261723335,334602932473058,0), (261783900,516740807427706,0), (262948055,375831453406658,0), (264478955,74260545518408,1),
  (266376600,48661704561331,1), (269071655,254089396094783,0), (269990195,184123198493483,0), (273724920,520474958423281,0), (275501435,142654469016308,1), (279848520,501695017743781,0),
  (280767060,302147229453931,1), (282849755,390025594617908,1), (284441220,512831959309531,1), (286217735,301628850582308,1), (289340100,154790206540831,1), (290504255,471150570925283,1),
  (292401900,523728692331706,0), (293014260,289809245170306,1), (297606960,578387054565181,1), (298219320,92248636650031,0), (299077295,103980893500733,1), (299689655,528145507173533,0),
  (301220555,403127878812908,1), (302139095,434049269513108,1), (302199660,135529848774181,0), (303669995,460363023604733,0), (305873820,396658372780531,1), (308262695,85310138522858,1),
  (308875055,257255781441908,1), (311997420,176103255498031,0), (313773935,195172791497933,0), (316896300,297277547161456,0), (318060455,541247791368533,0), (318121020,485207976798406,1),
  (321489000,308414488727206,1), (322101360,225826424018056,1), (325163160,418211630281306,1), (326021135,557014206683183,1), (327245855,421689448089158,0), (327612600,12193680218581,0),
  (329755860,353682880620931,1), (333369455,224281699551158,0), (334287995,482200163929733,0), (335206535,538343451705308,1), (335818895,130185461890733,1), (335879460,107905866263056,1),
  (339799235,138068669548058,1), (342554855,533495606553158,1), (343473395,539195100177983,0), (345616655,560901217661033,1), (345677220,148479272986906,1), (345922835,445098862517558,1),
  (350269920,184838111628031,1), (353637900,8044623556831,1)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (580103632733625, 9204043991014, [
  (6735960,252295090088914,1), (9737195,97951971339977,0), (29945075,462588540486827,0), (50519700,92075991524389,1), (127983240,567208490715739,0), (141455160,473286950177914,0),
  (144823140,14728840493239,1), (161663040,42352823004364,1), (181504175,296844645420077,1), (202078800,340691834124514,0), (211815995,263695866406727,0), (221919935,446014150980152,0),
  (229022640,152848753048864,0), (232023875,48228802819952,1), (259334460,86551195022164,1), (272439635,197398308380027,1), (322959335,528886098513527,1), (333063275,131100750353327,0),
  (353637900,9204043991014,0)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (580103632733625, 12108383654239, [
  (9124835,330255470117327,0), (16839900,39732366165364,1), (49540595,479424975677402,1), (107775360,420943324818889,0), (110164235,413127417650702,1), (134719200,233100243743239,0),
  (211203635,495999365184077,0), (251619395,65065238010527,1), (303118200,509340068854489,1), (326694060,199951464729889,0), (353637900,12108383654239,1)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (580103632733625, 25363527831514, [
  (10103940,390000096978364,0), (11268095,569306645255102,1), (31475975,353839581668327,0), (74095560,378950503973914,0), (81995675,105223739068202,1), (132515375,436711529201702,0),
  (162827195,403562750188352,1), (183035075,188095686601577,1), (212182740,141384254378239,0), (213346895,154946907588227,0), (229022640,169008236889364,0), (245862540,196632219400489,0),
  (279542340,251880184422739,1), (313222140,307128149444989,0), (324490235,420137139695027,1), (326694060,213206608907164,1), (330062040,334752131956114,0), (334594175,22351791534827,1),
  (343533960,240830591418289,1), (353637900,25363527831514,1)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (580103632733625, 28158681793114, [
  (3613595,499078401969902,1), (44029355,68144274796352,0), (54133295,250462559369777,1), (107775360,436993622957764,0), (114756935,184165001343077,1), (155172695,333334506903152,0),
  (165031020,182852983855414,1), (168399000,304398506904364,1), (215796335,267036948876452,1), (276174360,133129815335389,0), (306731795,167590611836402,1), (309854160,188377780357639,0),
  (326694060,216001762868764,0), (353637900,28158681793114,0)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (580103632733625, 36020052310114, [
  (151559100,284635894910239,0), (158295060,527726941008139,0), (197425535,462260983381952,0), (237841295,31326856208402,1), (247945235,213645140781827,0), (249230520,328834266928039,1),
  (269438400,478003772488114,1), (278257055,180496361768477,0), (298464935,545132930915327,1), (303118200,533251737510364,0), (353637900,36020052310114,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (580103632733625, 81375792765139, [
  (6675395,27199636686977,1), (23575860,352090821374164,0), (40415760,379714803885289,1), (158234495,441559374353852,1), (202078800,412863582898639,0), (208754195,192943531753727,1),
  (218858135,375261816327152,1), (235758600,468111547920889,1), (242494560,131098961285164,1), (269377835,126645973727027,1), (279481775,308964258300452,0), (293014260,213970908818539,0),
  (309793595,275815479287102,0), (313222140,363140414378614,0), (353637900,81375792765139,0)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (580103632733625, 86114452215664, [
  (10103940,450751021362514,0), (15248435,543102076865102,1), (35456315,327635013278327,1), (37047780,262907940286864,0), (67359600,196610382260164,0), (85976015,79019170678202,0),
  (104407380,373403870331364,0), (126391775,228188676238277,0), (136495715,410506960811702,1), (138087180,428651835353614,1), (176911475,559676466371777,1), (212182740,202135178762389,1),
  (227431175,311060623771652,0), (267846935,460230129331727,0), (279542340,312631108806889,0), (288054815,244763065744952,0), (289646280,97164045220114,0), (306486180,124788027731239,1),
  (338574515,576250855878452,0), (353637900,86114452215664,0)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (580103632733625, 251225070212989, [
  (22902935,457675183913702,0), (67359600,361721000257489,0), (101039400,416968965279739,0), (154254155,507398352433727,0), (214877795,441100794407027,0), (224981735,43315446246827,1),
  (225654660,273324256221889,1), (266070420,571663267342039,0), (275501435,374803236380327,1), (353637900,251225070212989,0)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (1826252177124375, 17031234291542, [
  (3742200,590996204244917,0), (7484400,1164961174198292,1), (7593935,2906501227456,1), (18711000,1060603906934042,0), (22453200,1634568876887417,0), (26304935,524692837548706,0),
  (37422000,277924402452167,1), (41164200,851889372405542,1), (44906400,1425854342358917,0), (45015935,1046479173869956,0), (63617400,643174837877042,1), (63726935,1568265510191206,1),
  (78586200,1112782540566167,0), (82437935,263799669388081,0), (101148935,785586005709331,1), (119859935,1307372342030581,0), (130977000,17031234291542,0)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (1826252177124375, 53741893526792, [
  (8954735,24561665383081,1), (14968800,523349596215917,1), (27665735,546348001704331,0), (33679800,1566922268858417,0), (37422000,314635061687417,1), (41164200,888600031640792,0),
  (46376735,1068134338025581,0), (52390800,784242764376542,0), (56133000,1358207734329917,1), (65087735,1589920674346831,1), (83798735,285454833543706,0), (89812800,1045135932537167,0),
  (97297200,366813695319542,1), (112266000,836421398008667,1), (116008200,1410386367962042,0), (121220735,1329027506186206,0), (130977000,53741893526792,0)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (1826252177124375, 93546147641417, [
  (1810535,146243063971831,1), (11226600,1815441057501542,0), (20521535,668029400293081,0), (37422000,354439315802042,0), (52390800,824047018491167,1), (56133000,1398011988444542,1),
  (76654535,407136232132456,0), (93555000,1658905156605167,1), (95365535,928922568453706,0), (114076535,1450708904774956,1), (127234800,1345833354812417,1), (130977000,93546147641417,0)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (1826252177124375, 94371106275917, [
  (789935,1097007890233081,1), (18711000,1137943778918417,1), (19500935,1618794226554331,0), (26195400,459621541700792,1), (38211935,314328385751206,0), (56133000,1398836947079042,0),
  (56922935,836114722072456,1), (63617400,720514709861417,0), (74844000,616157442597167,1), (75633935,1357901058393706,1), (94344935,53435217590581,1), (97297200,407442908068667,1),
  (112266000,877050610757792,1), (113055935,575221553911831,0), (119750400,198728373540167,1), (130977000,94371106275917,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (1826252177124375, 104683089207167, [
  (7484400,1252613029113917,0), (16098935,1536298363104331,1), (22453200,1722220731803042,0), (34809935,231832522301206,1), (37422000,365576257367792,0), (41164200,939541227321167,1),
  (53520935,753618858622456,1), (56133000,1409148930010292,0), (72231935,1275405194943706,0), (90942935,1797191531264956,0), (93555000,1670042098170917,1), (97297200,417754890999917,0),
  (101039400,991719860953292,1), (109653935,492725690461831,0), (128364935,1014512026783081,0), (130977000,104683089207167,1)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (1826252177124375, 112932675552167, [
  (3742200,686897645505542,1), (5892935,562847174394331,1), (37422000,373825843712792,0), (43314935,1606419847036831,1), (56133000,1417398516355292,0), (59875200,165111309184292,1),
  (63617400,739076279137667,0), (80736935,823740342554956,1), (82328400,1782648951780167,0), (93555000,1678291684515917,1), (99447935,1345526678876206,0), (112266000,895612180034042,1),
  (116008200,1469577149987417,1), (118158935,41060838073081,0), (130977000,112932675552167,0)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (1826252177124375, 199759571833292, [
  (34129535,1190846934907456,0), (48648600,356295472729667,0), (52840535,1712633271228706,0), (67359600,1399868145372167,1), (71551535,408167430425581,1), (89812800,1191153610843667,0),
  (90262535,929953766746831,0), (104781600,1660761313532792,0), (130977000,199759571833292,1)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (1826252177124375, 211927711692167, [
  (7484400,1359857651598917,0), (18711000,1255500384334667,0), (33108935,678341383224331,0), (41164200,1046785849806167,0), (44906400,1620750819759542,0), (51819935,1200127719545581,1),
  (74844000,733714048013417,0), (89241935,417448215063706,1), (93555000,1777286720655917,0), (107952935,939234551384956,0), (112266000,994607216174042,1), (126663935,1461020887706206,0),
  (130977000,211927711692167,1)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (1826252177124375, 232139198237417, [
  (17459735,1126912640733706,1), (33679800,1745319573569042,1), (36170735,1648698977054956,0), (52390800,962640069087167,1), (56133000,1536605039040542,1), (59875200,284317831869542,1),
  (73592735,866019472573081,0), (74844000,753925534558667,0), (92303735,1387805808894331,0), (93555000,1797498207201167,0), (111014735,83339968091206,0), (130977000,232139198237417,0)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (1826252177124375, 292361178555917, [
  (36510935,329796360148081,0), (41164200,1127219316669917,0), (55221935,851582696469331,0), (56133000,1596827019359042,0), (73932935,1373369032790581,1), (101039400,1179397950302042,0),
  (111354935,590689528308706,0), (112266000,1075040683037792,1), (130065935,1112475864629956,1), (130977000,292361178555917,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (1826252177124375, 755369212169042, [
  (18711000,1798941884811542,0), (37422000,1016262380329667,0), (48417935,947484137729956,1), (59875200,807547845801167,0), (67128935,1469270474051206,0), (97297200,1068441013961792,0),
  (104550935,686590969569331,1), (123261935,1208377305890581,1), (130977000,755369212169042,1)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (2900518163668125, 5979384858383, [
  (13717535,515959842089569,0), (22902935,2093802416272444,1), (24433835,2587976901827194,0), (29026535,2431077048592069,0), (30618000,409420552362758,1), (47457900,2453595258186008,1),
  (50519700,337467174991883,0), (53581500,995747770089008,1), (55051835,1626050870510944,1), (55112400,1892380751833508,1), (59644535,1973588958783319,0), (67299035,1165614766758319,1),
  (85730400,530289124061633,1), (91854000,2225178770386508,0), (93324335,1117245500938444,0), (101039400,668954965125383,1), (108633335,1897377339049069,1), (136189535,2721511014914569,1),
  (137720435,2585138073584944,1), (151498535,475015203980194,1), (154560335,706707262828444,1), (162214835,1790375351456569,1), (168399000,144099297414008,1), (169929900,2049608162173508,0),
  (195955200,393697811328758,0), (200547900,309188078271008,1), (214265435,2071965275947444,1), (214326000,1316753732866508,0), (220389035,2030911452136444,1), (237228935,152480641379944,0),
  (254068835,1174567994291569,1), (254129400,668409036617258,1), (264845700,1648241523000008,1), (277032335,516178213492819,1), (280154700,1913016849440633,1), (283155935,2366766670334944,1),
  (296934035,1265519683745194,0), (298525500,2836072770978383,1), (300056400,1210516045185383,1), (306119435,1203938948028694,1), (315304835,2403453066080944,0), (315365400,1979729313133508,0),
  (319897535,1994334242092069,1), (322959335,2226026300940319,0), (323019900,1796843262911633,0), (345922835,1945964976272194,0), (375009935,742083430154944,0), (376540835,353491518071569,1),
  (376601400,1651626279750383,0), (381133535,574920120967069,1), (425590200,455933661255008,1), (434715035,2863998355535194,0), (440899200,1603475385333758,0), (443900435,1541322766049944,0),
  (459270000,1643764909233383,1), (460800900,270427154194133,1), (483703835,1022253940524694,1), (491418900,1934963175467258,1), (505136435,1635222469447444,1), (506667335,2003287469625319,0),
  (512851500,1120219469941508,0), (514321835,564765850715944,0), (517444200,405162309999383,0), (529630835,1344897688826569,0), (532753200,669937636440008,1), (552594335,1317055334912194,0),
  (552654900,2867954995852883,1), (578680200,77059276616258,1), (586334700,1155268080163133,0), (590866835,1312687906847194,0), (595459535,2038554451250194,1), (598581900,131215384622258,1),
  (601643700,1924481348111258,0), (619953935,2504886582890569,0), (621484835,1485747243922819,0), (636793835,626455772134069,1), (659757335,2364146213495944,0), (665880935,1061997535916194,0),
  (678188700,2113372611922508,1), (682781400,1650534422734133,0), (688905000,1579891273782758,0), (696498935,2370042241383694,1), (698029835,2864216726938444,1), (698090400,401995924652258,1),
  (702622535,2707316873703319,1), (713338835,491611430627194,0), (720993335,2836374373024069,1), (734771435,1735127386434319,1), (734832000,1995888796974008,0), (736302335,1850973415858444,1),
  (739424700,1911379063916258,0), (748549535,129442458337069,1), (765389435,1151529811248694,0), (770042700,2062601260666883,0), (771513035,101600104422694,1), (774574835,585511134024694,1),
  (780698435,1679442678605569,1), (794476535,1839290545784569,1), (812907900,1063661276499758,0), (820501835,1160373853080319,1), (825094535,751255029091444,0), (828216900,2211203000578508,0),
  (835810835,2066615176567819,0), (843525900,2602087812396008,0), (854242200,681402135110633,0), (857243435,1292379366344944,0), (874083335,2314466719256569,1), (874143900,861667728493508,1),
  (889452900,243676657296008,0), (895576500,1686347332867133,0), (897046835,521091570065944,1), (897107400,2582980314611633,0), (926133935,1082742819224944,0), (941442935,601779803566819,1),
  (958282835,1623867156478444,0), (978184535,1616551714469569,1), (987369935,2563846861768069,1), (988961400,2532208963356008,0), (995085000,696033019128383,1), (999677700,1872618139839383,1),
  (1004270400,2796984289796633,0), (1010394000,834698860192133,0), (1024111535,930319579756444,0), (1040951435,1952406932668069,0), (1063975500,1824467245422758,0), (1065506400,2721100227167258,1),
  (1068568200,1866066997741883,1), (1073100335,1989093328414069,1), (1080754835,1811666563273444,1), (1102248000,153380082052133,0), (1103718335,1531605238605319,1), (1119027335,2311737076715944,1),
  (1132866000,2196244559455883,0), (1148114435,98979647583694,1), (1149705900,1339901101611008,0), (1155829500,890929496529008,0), (1157299835,1298493765635944,0), (1163484000,834152931684008,0),
  (1165014900,2487442825689758,1), (1172669400,34586038684133,0), (1180263335,2279527294736569,1), (1180323900,2878327637507258,0), (1221658200,352207244711258,0), (1229312700,1304306562881258,1),
  (1241559900,1289129750355383,1), (1247622935,566840379046819,1), (1253746535,1786881409004569,1), (1256808335,1514135526345319,1), (1284364535,824955377688319,1), (1321166700,622987784741258,0),
  (1333413900,2625562738245383,1), (1371686400,954475574874758,1), (1377749435,2090526845223694,0), (1382402700,1303760634373133,0), (1390057200,490327157266883,1), (1402243835,2178530520733444,1),
  (1408428000,2548368447196508,1), (1417552835,1949786475829069,0), (1422145535,405682283448319,0), (1423737000,1678158405245258,0), (1432922400,1635248424506633,1), (1477318500,902393995199633,0),
  (1500221435,1395559854380569,0), (1501812900,2763682650801008,1), (1515591000,1249058597859008,0), (1517121900,254049298950383,1), (1520183700,2803972174700633,0), (1540085400,1092595487430383,1),
  (1543147200,1498657111773758,0), (1547679335,2590706544367819,1), (1555394400,2618465667639758,1), (1559926535,2508598896745819,1), (1562988335,1731415072579069,0), (1566110700,1580546387992508,0),
  (1573765200,2280426735408758,0), (1584420935,704960291602444,1), (1593666900,1830144901907258,0), (1624224335,1068657863715319,0), (1630347935,18728156889319,1), (1631939400,32948253159758,0),
  (1642655700,2147766107934383,1), (1662496835,55414552635319,1), (1662557400,184170449910383,0), (1677866400,448945776351008,0), (1683929435,668383081558069,0), (1708484400,1230715399986008,1),
  (1720671035,43731682561444,1), (1723793400,2756585580195383,1), (1726855200,766566982378133,1), (1729917000,2559832945867133,1), (1745165435,2149487124101194,1), (1754411400,1520603437800383,1),
  (1762005335,271056313344694,1), (1768189500,5979384858383,0)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (2900518163668125, 40396136029148, [
  (303118200,786243663829523,0), (420997500,592875786251648,1), (581681435,698349870767089,1), (589396500,1974074911807898,1), (639916200,648123751273898,0), (1431391500,178516048584773,1),
  (1768189500,40396136029148,1)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (2900518163668125, 104815699987898, [
  (134719200,2369982265900148,1), (269438400,1734630668144273,0), (336798000,2867213951100398,1), (757795500,519175437654773,1), (926194500,1900374563211023,0), (1102187435,1283039302968964,0),
  (1145113200,1955622528233273,0), (1397711700,1126903052899523,1), (1481911200,1817502615677648,1), (1532430900,491551455143648,0), (1700829900,1872750580699898,1), (1768189500,104815699987898,0)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (2900518163668125, 137134667668898, [
  (50519700,1711701670803023,0), (370477800,2015565478425398,1), (454677300,2706165041203523,0), (623076300,1186846003091648,1), (757795500,551494405335773,1), (1229312700,2678541058692398,0),
  (1262992500,1794573618336398,1), (1296672300,910606177980398,1), (1481911200,1849821583358648,0), (1686991235,10479950529589,1), (1768189500,137134667668898,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (2900518163668125, 186159047698523, [
  (16839900,2644693491188648,0), (50519700,1760726050832648,1), (420997500,738638697921023,1), (650571935,1500864777710839,1), (943034400,1539734190743648,1), (1010394000,2672317473699773,0),
  (1347192000,2534197561144148,1), (1431391500,324278960254148,0), (1515591000,1014878523032273,0), (1599790500,1705478085810398,1), (1768189500,186159047698523,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (2900518163668125, 197623546369148, [
  (606236400,1689318601969898,1), (673596000,2821901884926023,1), (808315200,2186550287170148,1), (926194500,1993182409592273,0), (1010394000,2683781972370398,1), (1132805435,56337945212089,1),
  (1448231400,2794277902414898,1), (1515591000,1026343021702898,0), (1599790500,1716942584481023,1), (1683990000,2407542147259148,0), (1700829900,1965558427081148,1), (1768189500,197623546369148,0)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (2900518163668125, 244245840963023, [
  (29026535,285627918624589,1), (404157600,1238709211363523,0), (488357100,1929308774141648,0), (993554100,271869823474148,1), (1498751100,1514949036474773,1), (1717669800,1570197001497023,0),
  (1768189500,244245840963023,1)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (2900518163668125, 358890827669273, [
  (235758600,2872673236181648,0), (572556600,2734553323626023,0), (707275800,2099201725870148,1), (740955600,1215234285514148,1), (757795500,773250565336148,1), (909354600,2596433411070398,1),
  (1128273300,2651681376092648,0), (1178793000,1325730215558648,0), (1212472800,441762775202648,0), (1262992500,2016329778336773,0), (1314982535,2612921148761464,0), (1633470300,994242425425148,0),
  (1717669800,1684841988203273,0), (1768189500,358890827669273,1)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (2900518163668125, 453664016679773, [
  (114756935,1214252310945214,0), (420997500,1006143666902273,1), (639916200,1061391631924523,0), (943034400,1807239159724898,0), (976714200,923271719368898,1), (1397711700,1475751369591398,1),
  (1481911200,2166350932369523,1), (1768189500,453664016679773,1)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (2900518163668125, 509348724508523, [
  (471517200,2636395377865148,0), (639916200,1117076339753273,0), (841995000,1614308024953523,0), (1094593500,785588549619773,0), (1194041435,1134000820250839,0), (1262992500,2166787675176023,1),
  (1347192000,2857387237954148,1), (1532430900,896084479664273,0), (1700829900,2277283605220523,0), (1734509700,1393316164864523,1), (1768189500,509348724508523,0)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (2900518163668125, 607615855971023, [
  (134719200,2872782421883273,0), (943034400,1961190999016148,1), (1515591000,1436335331304773,1), (1538493935,732743366778964,1), (1683990000,2817534456861023,0), (1768189500,607615855971023,1)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (2900518163668125, 711560643918023, [
  (33679800,2728111367230148,0), (252598500,2783359332252398,1), (404157600,1706024014318523,0), (757795500,1125920381584898,0), (1077693035,675420873425839,1), (1094593500,987800469029273,1),
  (1212472800,794432591451398,0), (1717669800,2037511804452023,1), (1768189500,711560643918023,0)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (3287253918823875, 18560472825782, [
  (449735,1312833772571401,0), (2653560,1331358395837357,1), (4286520,2183210681822057,1), (9185400,451045036962407,0), (10410120,947010168023807,0), (14492520,1218627798432932,1),
  (14900760,2574983537346107,0), (15309000,72389023726907,0), (15513120,2965890186303932,0), (17350200,2709369298906157,1), (21432600,694201594481282,1), (23923535,2410441235773651,0),
  (24127655,901261909819351,0), (25964735,467663651526151,1), (26535600,855068528208782,1), (26739720,461315771961932,0), (31680095,2802956554068751,0), (31842720,2051423539960682,0),
  (32292455,562203911039851,0), (32659200,1476881098963157,0), (32700695,1688643678517876,0), (32863320,2512369176987557,1), (33313055,1734676370322976,0), (35721000,430008591782657,1),
  (36333360,392142990459107,0), (37191335,2502630363179026,0), (38211935,2960482405326526,1), (40415760,1521305121430982,1), (41477855,109301620699351,1), (42048720,1801461073707182,0),
  (43069320,2834103044442557,0), (43314935,1104944196677401,0), (43519055,2597170622692726,1), (45560255,1511937539007976,0), (48172320,279412393054682,1), (48580560,1635768131967857,0),
  (48622055,312860163762226,1), (50050895,2325924223669126,1), (53275320,2584140578189057,1), (54091800,294509136066032,1), (54133295,298382139726751,0), (55766255,2517355874804851,0),
  (56174495,2929175225147251,0), (57153600,248105212875407,0), (58378320,1458690761072432,1), (63481320,47392777101557,1), (64297800,759167086948157,1), (66992855,1265068667633851,0),
  (67809335,373618367193151,0), (68584320,1351652378246057,1), (69442295,2449668018844126,0), (70013160,2740181503904732,0), (70054655,780611709523726,0), (71075255,1095539668244101,0),
  (71483495,2079055352295001,0), (71891735,2490874702637401,0), (74545295,1594598394184876,1), (76545000,1859868145029782,1), (80260655,1214333711612101,0), (83280960,1014574280189357,0),
  (83322455,2302041671200351,1), (85730400,1863580458885032,1), (86180135,468282370502026,1), (86955120,1644925172810807,1), (90874895,2488647314324251,1), (91487255,3249300423264976,1),
  (92507855,1563291214005601,1), (92916095,1689262397493751,0), (94099320,1870138880029307,1), (94915800,1581444605886032,0), (96590255,393293630625976,1), (96998495,2377277898666751,1),
  (100060295,749428273139626,0), (100631160,1418597771435732,1), (100672655,795460964944726,0), (101651760,736150741045607,0), (101693255,1825009340800726,0), (102264120,412436972867807,0),
  (104713560,2261911735553357,1), (105775655,3084721175682226,0), (109408320,3210284181774557,1), (109858055,3201040343146726,1), (110224800,920652739651532,0), (110674535,165728791299151,0),
  (110878655,1657955217314476,1), (114756935,1425440626180651,0), (116960760,75358874811107,0), (117410495,1386708818290876,1), (117573120,1609658191185932,1), (118431095,1558712693584126,1),
  (122063760,3237631560508232,0), (123084360,2983956780399482,1), (123125855,1578140469426601,1), (123696720,2517318928794557,1), (123942335,686690168985901,1), (127208255,1408611470036851,1),
  (127616495,2392127154087751,1), (129820320,2138662915559057,0), (131249160,811634456102357,1), (132311255,696465928804726,0), (138393360,1322696330175107,1), (138843095,1139839946916751,0),
  (139005720,1713602979132932,1), (139863695,2169388322772751,1), (140026320,3175017200149682,1), (141496655,1958652639589726,1), (142884000,2950669699497407,0), (144516960,1515736650648107,1),
  (145374935,3155378882727151,0), (147578760,611788226894732,0), (148640855,1876363015798351,1), (150232320,2496282483614807,0), (150477935,299372090088151,1), (152069400,2239761596217032,0),
  (152273520,416768005698932,1), (152681760,2773592328601982,0), (152723255,706365432418726,0), (154314720,3053748280878182,1), (155172695,2176812950483251,0), (156601535,1903091675556151,0),
  (157213895,1520352117079876,1), (157826255,2138081142593476,0), (158397120,1038580576453307,1), (160683935,1876486759593526,0), (160888055,939003767347726,0), (162887760,2666553945775607,0),
  (164316600,767829152610407,0), (164358095,1438062493288501,1), (165541320,549173866536182,0), (165786935,2736506136059776,1), (165949560,1619681438595107,0), (166561920,1581815837271557,1),
  (169052855,885793935422476,0), (170073455,1057797810715726,0), (171664920,2314379104707557,1), (172685520,774387573754682,0), (174114360,161979531433607,0), (176563800,2011454294119157,0),
  (176605295,500703244837876,1), (178034135,2513767304744776,1), (178238255,718739811936226,0), (178646495,1845179579414251,0), (181300055,3092764522368601,1), (181708295,3075811622429626,0),
  (183341255,1721683271829601,0), (184770095,447493412912626,1), (186361560,1834376923223732,0), (186403055,236757729729601,1), (186769800,2333188161574157,1), (186973920,2082359488754432,1),
  (187423655,265837521595726,0), (188444255,1009537730597476,0), (190281335,1433483972867026,0), (190443960,1105525969642982,0), (192076920,99365171075057,1), (193547255,154468105938226,1),
  (195546960,2266861487360357,0), (196159320,513906884911307,0), (198037895,968454790599376,0), (198200520,2865038993236307,1), (200079095,454918040623126,0), (200487335,9192890402776,1),
  (203303520,882044675556932,0), (204324120,1771762562865182,1), (205794455,2504362776311476,1), (207223295,1230172917394501,0), (207385920,1296586389393182,0), (207794160,2510018044879232,0),
  (207835655,561585192063976,1), (208202400,2865905199802532,0), (208406520,1042911609284432,0), (208814760,112482013363607,0), (210243600,1072238888740907,0), (210447720,392637965639807,1),
  (214775735,845082226809901,1), (214979855,2623156819679476,0), (215346600,3091118907021032,1), (216571320,2157843203811182,1), (216979560,226945023900482,0), (217021055,1252075569140476,0),
  (218858135,2676490395399901,0), (219633120,1825591113766307,0), (221103455,3083483737730476,1), (221919935,3049577937852526,0), (222694920,2207959440857057,0), (223715520,2668905077883932,0),
  (224123760,166310564264732,0), (224573495,581136711701626,1), (226206455,1370869612508476,1), (228043535,937271354215276,1), (228614400,1794283933587032,0), (233350655,2574896739561226,0),
  (234942120,164330663541932,1), (235758600,18560472825782,1)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (3792985290950625, 70464636032158, [
  (27556200,1228278214963783,0), (88792200,1767277630485658,0), (97977600,174266642677033,1), (104101200,1366062171514408,0), (119410200,799934308588783,0), (151498535,826387022773769,1),
  (211264200,206677998259408,0), (215796335,1060262795654519,0), (260253000,2155071647057158,0), (280094135,304664144809019,0), (349045200,3357147429647533,0), (373539600,2847132618457033,0),
  (398034000,1842380595403408,0), (410281200,2576847613534408,1), (419466600,3127697877132658,1), (434775600,1077358378617658,1), (472987535,3644889926721269,1), (486826200,2549719166130658,1),
  (511320600,1709879547031408,1), (537285335,415605216560144,0), (593989200,1225422588921283,1), (601583135,1803867817121519,0), (612360000,842911480528408,0), (624607200,258079267024408,1),
  (639916200,2165637463414408,1), (740955600,1298669396911408,0), (750141000,3168818892144658,0), (756264600,237804322122658,1), (765450000,1613216605492783,1), (794476535,31809076448144,1),
  (823624200,3452810902071283,0), (832809600,1035237894490783,0), (858774335,1584984080963894,0), (923072135,1818859853844644,0), (976714200,3068729199355033,0), (979776000,1438309510389658,0),
  (1016517600,1168024505467033,0), (1037950200,144568131835033,0), (1053259200,567914692635658,0), (1071630000,3648564067284658,0), (1086939000,278925337134658,0), (1115965535,3674874000167519,1),
  (1117557000,301056438964033,0), (1132866000,394578191855908,0), (1145113200,1623782421850033,0), (1180263335,610501693960769,0), (1244561135,1174202274750269,0), (1298203200,2064262738905658,1),
  (1301265000,2742616705301533,0), (1338006600,493382852926408,0), (1383933600,1763422535328283,0), (1437454535,2535479209210019,0), (1451293200,1185443824326283,0), (1454355000,1204148174904658,1),
  (1501752335,790406134638269,1), (1546209000,2919665519936533,0), (1566050135,2343581139154019,0), (1711546200,1950751603716283,1), (1714608000,1474718742431533,1), (1720731600,2666514271268908,0),
  (1818709200,3429965893731283,0), (1823241335,640485767407019,0), (1864636200,1731582304954408,1), (1879945200,505804826211283,1), (1887539135,1369098752150894,0), (1904439600,655439630838283,1),
  (1913625000,216815470710283,1), (1944243000,2877545035809658,0), (1980984600,3431822050658908,1), (2033035200,286635527449408,0), (2042220600,177836175230158,1), (2051406000,2377810478372158,1),
  (2080432535,586514435203769,1), (2109580200,3392842755178783,1), (2118765600,1799831767370158,1), (2127951000,3010331646785908,1), (2144730335,3294076267400144,0), (2180001600,854619547302658,0),
  (2186125200,1221853056368158,1), (2209028135,1549003192828394,1), (2225928600,2124659229704533,1), (2265732000,1543253767451533,1), (2277979200,1947895977673783,1), (2354524200,3569891569813783,0),
  (2401921535,2580455319379394,1), (2415760200,2624679349746283,0), (2466219335,2979243496214519,0), (2501490600,3313313569895158,1), (2530517135,1399082825597144,0), (2547417600,3428966424616408,1),
  (2553541200,2311988298092533,1), (2623962600,1257976725805783,0), (2685198600,312764505738283,0), (2694384000,3502213232606533,1), (2715816600,1984019647111408,1), (2723410535,286673700741269,1),
  (2752558200,3527771085686908,1), (2783176200,1406040936109408,1), (2787708335,1345111493393894,0), (2829103200,2346255810602533,0), (2852006135,259688034639644,1), (2868906600,445551116714533,1),
  (2890339200,3215080034033158,1), (2905648200,3638426594833783,1), (2920957200,2082824308181908,1), (2997502200,901309033097533,0), (3006687600,2771458528330783,0), (3012811200,3633429249259408,0),
  (3015873000,2497746772157158,1), (3044899535,301665737464394,0), (3074047200,2193479817328783,1), (3089356200,637877530676908,0), (3109197335,3339052377569519,0), (3150592200,1341789350153158,1),
  (3165901200,3249347546543158,0), (3173495135,3737840554404644,1), (3181210200,2188482471754408,0), (3190395600,3563894755124533,1), (3196519200,138142973239408,0), (3291435000,2696926688621533,0),
  (3312867600,683995891263283,1), (3366388535,3449993449320644,1), (3395536200,2673224992468783,0), (3413907000,3610013115710908,1), (3430686335,1045270758931394,0), (3494984135,2103708551584019,1),
  (3511884600,2229603486766408,1), (3533317200,1041234709180033,1), (3536379000,70464636032158,0)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (5478756531373125, 238411679393179, [
  (1470335,2524323504451622,0), (35150135,3776610711622622,0), (44906400,5404096408973554,0), (46376735,2367787603555247,0), (56133000,2586450192838804,0), (57603335,958964495487872,1),
  (67359600,5247560508077179,0), (101039400,2273378391046054,1), (102509735,802428594591497,0), (112266000,4934488706284429,0), (123492600,2116842490149679,0), (157172400,4621416904491679,1),
  (158642735,4715826117000872,1), (179625600,4464881003595304,0), (226002335,1741643999969747,0), (269438400,3838737400009804,1), (315815135,1428572198176997,1), (336798000,3369129697320679,1),
  (338268335,4089682513415372,0), (371948135,5341969720586372,1), (383174735,3933146612518997,1), (392931000,238411679393179,0)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (5478756531373125, 278009693849179, [
  (2490935,3672047204699747,0), (11226600,2939120009087554,0), (47397335,3515511303803372,0), (103530335,1950152294839622,0), (179625600,4504479018051304,1), (235758600,1373761000123804,0),
  (271929335,2732831799321497,1), (280665000,1060689198331054,1), (283155935,1324008691254122,0), (291891600,3721799513569429,1), (316835735,2576295898425122,0), (359251200,3252191810880304,0),
  (384195335,5080870312767122,0), (392931000,278009693849179,1)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (5478756531373125, 285434321559679, [
  (18820535,283942092808247,1), (30047135,4353875516113997,0), (33679800,2790008735901679,1), (44906400,5451119051140054,1), (97406735,1379693399082872,0), (145945800,2007329231419804,1),
  (198446135,5136555020595872,0), (209672735,3727731912528497,1), (213305400,1537721528730679,0), (224532000,4198831843969054,1), (243352535,4980019119699497,1), (258211800,1224649726937929,1),
  (269438400,3885760042176304,0), (299485535,3414660110735747,1), (310712135,2005837002668372,1), (325571400,755042024248804,0), (336798000,3416152339487179,1), (366845135,440477993704622,0),
  (378071735,4510411417010372,1), (392931000,285434321559679,1)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (5478756531373125, 303377171860054, [
  (32088335,544422781651622,0), (44906400,5469061901440429,1), (56133000,2651415685305679,1), (65768135,1796709988822622,0), (88221335,4457820304060997,0), (101039400,2338343883512929,1),
  (144354335,2892461295097247,1), (157172400,4686382396958554,0), (179625600,4529846496062179,0), (189260735,2735925394200872,1), (200487335,1327102286133497,1), (213305400,1555664379031054,1),
  (245393735,1170566385237122,1), (269438400,3903702892476679,0), (291891600,3747166991580304,1), (301526735,5083963907646497,1), (336798000,3434095189787554,0), (346433135,4927428006750122,0),
  (368886335,2109781790615372,1), (392931000,303377171860054,0)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (5478756531373125, 316370270353429, [
  (4532135,3326802016161497,0), (15758735,1917978908094122,0), (33679800,2820944684695429,1), (49438535,3170266115265122,0), (71891735,352619899130372,1), (105571535,1604907106301372,0),
  (168399000,1881729279317179,1), (202078800,4386303693659179,1), (224532000,4229767792762804,0), (240290735,1135299403612247,0), (258211800,1255585675731679,1), (269438400,3916695990970054,0),
  (273970535,2387586610783247,0), (296423735,5048696926021622,1), (314344800,3603624189177304,0), (352556735,3483337917057872,1), (370477800,472906171249804,1), (392931000,316370270353429,1)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (5478756531373125, 322557460112179, [
  (44335535,2297872359281372,0), (66788735,4958982674519747,1), (89812800,5175170387899804,1), (122921735,3393623665555997,1), (168399000,1887916469075929,1), (179054735,1828264656592247,1),
  (202078800,4392490883417929,0), (213305400,1574844667283179,1), (223961135,1671728755695872,0), (235187735,262905647628497,1), (258211800,1261772865490429,1), (268867535,1515192854799497,1),
  (314344800,3609811378936054,0), (347453735,2610944161074122,0), (370477800,479093361008554,0), (392931000,322557460112179,1)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (5478756531373125, 327507211919179, [
  (17799935,3702983153493497,0), (56133000,2675545725364804,0), (67359600,5336656040603179,0), (73932935,2137624144529747,1), (190852200,1736330319986554,0), (219878735,259193333773247,1),
  (336798000,3458225229846679,1), (343371335,1198408739151497,1), (354597935,5268342162457247,0), (392931000,327507211919179,0)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (5478756531373125, 362774193544054, [
  (5552735,309309570819122,0), (112266000,5058851220435304,0), (151498535,3909635291435747,1), (168399000,1928133202507804,0), (207631535,2344276282471997,1), (314344800,3650028112367929,1),
  (319897535,4692314795917622,1), (325571400,832381896233179,0), (331124135,3283491687850247,1), (336798000,3493492211471554,1), (376030535,3126955786953872,0), (381704400,3180420409678804,0),
  (387257135,1718132678886497,1), (392931000,362774193544054,0)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (5478756531373125, 386285514627304, [
  (31067735,1363606705710122,0), (56133000,2734324028072929,0), (123492600,2264716325383804,1), (154560335,2302822111088372,0), (165786935,893999003020997,0), (168399000,1951644523591054,0),
  (179625600,4612754838829429,0), (190852200,1795108622694679,0), (199466735,2146286210191997,0), (210693335,737463102124622,1), (221919935,4807396525430372,0), (224532000,4299683037036679,0),
  (235758600,1482036820901929,0), (266826335,4650860624533997,0), (334185935,1676678507502872,0), (359251200,3360467631658429,1), (390318935,111319498539122,0), (392931000,386285514627304,1)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (5478756531373125, 698738597444179, [
  (37191335,69246608179622,1), (112266000,5394815624335429,1), (123492600,2577169408200679,1), (160683935,1008462013557872,0), (224532000,4612136119853554,1), (261723335,4765323635070872,1),
  (272949935,3356500527003497,1), (348024600,1011810399236929,0), (385215935,225782509075997,0), (392931000,698738597444179,1)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (5478756531373125, 2267809920263179, [
  (11226600,4928920235501554,0), (101039400,4302776631916054,0), (123942335,15418057278497,0), (213755135,5181102786858872,0), (224981735,3772279678791497,0), (236208335,2363456570724122,1),
  (292341335,798097561760372,1), (325571400,2737417622952304,0), (381704400,5085456136397929,1), (392931000,2267809920263179,0)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (9861761756471625, 124101924280937, [
  (9431015,1615951729616116,1), (10655735,9249582710166691,1), (13105175,4364548908043216,1), (16166975,5654577972742591,1), (19841135,8403175151169691,0), (24740015,8066097053112991,1),
  (29026535,3697817339640316,0), (38578680,4365049272518537,0), (43110815,2085559432305241,1), (44335535,9719190412855816,1), (46172615,802954995316366,1), (47397335,7150269225022816,1),
  (49234415,5951934312548116,1), (51438240,6922091056014737,0), (64297800,6048954837259937,0), (64543415,2111545629291991,0), (70667015,2976514757565241,0), (71891735,6751195485583441,1),
  (81077135,7619876927711941,1), (85976015,422442825153241,0), (89037815,2570016390415366,0), (95161415,4721302269532741,0), (98223215,2581153331981116,1), (98835575,3182176945146091,1),
  (101285015,12232144148116,1), (102876480,6002179682683787,1), (115736040,6844132465054487,1), (122717615,3039624093104491,1), (128595600,5113451745736937,1), (136189535,1255114822885816,0),
  (141700775,4520466089963716,1), (150273815,7360757420615491,0), (153947975,6250404346510216,0), (157622135,1709873270153941,0), (163133375,7547858038920091,1), (167174280,6781765592286287,0),
  (169256975,9699143918037466,0), (177830015,3963990243061741,1), (180033840,6337401623812862,0), (182116535,9028700035779316,0), (187627775,6720012049199341,1), (192893400,8894443407309062,0),
  (203549135,2194330228264066,0), (208448015,3143568881051491,0), (215183975,7182195124177966,1), (218245775,8472224188877341,0), (221919935,1359059610832816,0), (231472080,1987312248230912,0),
  (233554775,5060607755902591,0), (244331640,7974532033978112,1), (254375015,2770481338598866,0), (257191200,8816484816348812,0), (263560415,7069340782978366,1), (266622215,4929191845426741,1),
  (272745815,5794160973699991,1), (282543575,8121410529556216,0), (286217735,4009651703481316,0), (291116615,5387662606550116,0), (295769880,5339531659521662,0), (306425615,6263768676389116,0),
  (308629440,8754117943580612,0), (318672815,9708795934061116,0), (321489000,8309753975107187,0), (329082935,2775307346610691,0), (330920015,8008556188356616,1), (343167215,5021999691807991,0),
  (343779575,7338112306098466,0), (355414415,4179304446666241,0), (356026775,9068050562644966,1), (360067680,7405434319968287,0), (362150375,8217930689792716,0), (367661615,6338014953494116,0),
  (372927240,3959664599525237,1), (384195335,1984584495442441,0), (386032415,786249582967741,0), (393380735,4997127188977816,0), (398891975,973350201272341,0), (401341415,6807622656183241,0),
  (402566135,2864402879136691,1), (405627935,5011976444398816,0), (408077375,984487142838091,0), (420324575,1428108648540466,1), (424365480,6041158978163912,1), (426448175,5294483528783341,1),
  (437225040,7311884010815987,1), (450084600,864708538403312,0), (459515615,7735701119995741,1), (466251575,1912565606650591,0), (484010015,6907855130274991,1), (488663280,2104250134671287,0),
  (494420135,6405950297045191,1), (497481935,5123345860056316,0), (501522840,9377786671262612,1), (502380815,8216445764250616,0), (511566215,7370038205253616,0), (514382400,5932016950819562,1),
  (536060615,8686053466939741,0), (536672975,9287077080104716,1), (539734775,5003066891146216,1), (548920175,3727887081867841,0), (551369615,7847070535653241,1), (552961080,1168747043148287,0),
  (558717935,6055136637724066,1), (565820640,8013511329458237,1), (575864015,158868541430491,0), (578680200,9284236362110312,1), (578925815,8309253610631866,1), (588111215,3603895799102491,0),
  (600970775,3790996417407091,1), (601583135,1819386528883816,0), (604032575,364530729011341,0), (607706735,7829622660533566,0), (613217975,1233212171139841,1), (615667415,207128621548741,0),
  (616892135,7840759602099316,0), (617258880,4949738704720412,0), (619341575,2955725799975841,1), (621791015,4073503501791616,1), (630118440,4076602485965612,0), (642978000,1488377266085312,0),
  (652409015,9255893643720616,1), (664656215,7126881647734741,1), (667718015,2842871458776241,0), (668330375,4730211822785341,0), (681556680,4871780113760162,0), (686088815,9725501346409741,0),
  (689150615,5012718907169866,0), (694416240,3141099394442612,0), (707275800,124101924280937,0)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (16436269594119375, 51106839392162, [
  (4532135,8286186926163241,1), (11226600,13513194316480412,0), (12247200,6226540937600537,1), (22453200,10539012199449287,0), (34129535,6866845595505991,1), (36741600,12860445796932287,1),
  (37762200,7717653669459287,1), (47397335,9039786638778991,1), (51030000,8750295640194662,1), (55562135,2955922949000116,0), (57153600,10766082063595412,0), (58174200,2764808267579912,1),
  (63277200,3491803064233037,0), (65768135,13752569078018866,1), (68380200,7791899946564287,1), (72462600,3657001030791662,0), (81648000,963717328807787,1), (93895200,9283012678423037,0),
  (98998200,3578423720855537,1), (113736335,2753601843888991,0), (116798135,9851545935126991,0), (119410200,5057162073196787,0), (120880535,5737683464534116,0), (124513200,9357258955528037,1),
  (127004135,16360469561331991,0), (137781000,2529076337771537,0), (144925200,15123719810683037,0), (147416135,6510463465401991,0), (150028200,10848371687386787,1), (155131200,5143782729819287,1),
  (160234200,13016981697828662,0), (164316600,9596703199191662,0), (167828135,4521281957963866,1), (171910535,10412105327269741,0), (172931135,10634225439608866,0), (179625600,1773001749252287,0),
  (200487335,12343745969951491,0), (204120000,13409249528533412,1), (205140600,1120253229704162,0), (214326000,2000071613398412,1), (220899335,6066841959699616,1), (225552600,15462159090486662,0),
  (226573200,7460885294471162,1), (235758600,3338360758216037,0), (243352535,3092659842668491,0), (250047000,5659794355699037,1), (258661535,9997563613433491,0), (259682135,8075822474365741,1),
  (264785135,13474145538875116,0), (272500200,16147699715756162,1), (274991135,15695346662266366,1), (275562000,15011731676049662,1), (282706200,9026244303434912,0), (286788600,12037549559018537,1),
  (294382535,9196322539675366,1), (303118200,1929537650148662,0), (308221200,6944254949615537,1), (309691535,7525781304812866,1), (312753335,13909104978915241,1), (313324200,3383527243454912,0),
  (320918135,14256825043356991,1), (321489000,830692748994662,1), (328062335,12953184161188366,0), (331124135,41756572628866,0), (332715600,14292780226082912,0), (338268335,5884319861816491,1),
  (343942200,11318598109051787,0), (350515535,9979002044157241,0), (377051135,15039504547838866,0), (384195335,13735863665670241,1), (386236535,7033899718992241,1), (389869200,4998383770488662,0),
  (393951600,3721966523258537,0), (410281200,12194085459914912,1), (419916335,10790761340505241,0), (433184135,15822184052320741,0), (434775600,9537924896483537,0), (435796200,12970577774638037,0),
  (445431335,9197559977627116,0), (448493135,8434679480373241,1), (464373000,9752620381112162,0), (471517200,6625614677039912,0), (478090535,9873819818258491,1), (481723200,8079604270346162,0),
  (486826200,3804256147049912,0), (493399535,2486315246310991,0), (494420135,3423055775785741,0), (501114600,2552587658854787,1), (519935135,5402956498585741,1), (530141135,2621814702027616,1),
  (540347135,11989219996775116,0), (541938600,10512407283486662,1), (548062200,16101295792565537,1), (571536000,722416928216537,0), (583212335,7025856372305866,0), (591377135,14519780608103866,1),
  (595459535,14693640640324741,1), (599092200,6934974164977412,1), (600562535,13660379950613491,0), (610768535,10164617736919741,0), (619504200,1982128763098037,1), (624607200,2709123559751162,0),
  (627098135,5143094528718241,1), (631180535,13892399566566616,1), (633792600,2874321526309787,0), (634242335,980971978007116,0), (642407135,4187173710991366,1), (649101600,5769926333404787,1),
  (649551335,2168912411687116,0), (654204600,13643125301414162,0), (655225200,8500333173941162,0), (659757335,102391032264616,0), (663390000,14522943685108412,1), (664860335,1212991593960241,0),
  (672004535,15630999888775366,0), (673025135,11565397498300741,0), (679719600,6558793027645412,1), (704214000,3902632464214037,0), (706255200,14341040306201162,1), (717931535,5617033264238491,1),
  (734261135,2024750890308241,1), (741405335,3579591676682116,0), (745038000,1143145831811537,1), (749570135,4641932158259491,0), (754673135,5752532719955116,1), (756264600,14605233308899787,0),
  (756714335,15486838367396491,0), (757285200,3030857427206162,1), (761367600,8900644351332287,0), (763858535,605409559650991,1), (764879135,15119938014702616,1), (766920335,5559492399482116,0),
  (769982135,4081991485092616,1), (779167535,12512656250365366,1), (780188135,6303192608483866,1), (784270535,760089303619741,0), (786882600,14679479586004787,0), (789373535,2585310282450991,0),
  (797538335,4362271181163991,0), (800600135,9316354020995116,1), (805703135,5424611662741366,1), (826115135,4864670989574491,0), (830197535,7182392273202241,0), (831789000,2782751117880287,1),
  (844036200,8243564798953037,1), (848118600,11254870054536662,1), (863877335,10939253894715241,1), (872042135,1996908536393866,0), (877716000,15757288041979037,0), (879757200,14761769209796162,0),
  (895066200,2650345257043037,1), (900169200,9808923807916787,1), (904701335,2673168377025241,0), (907763135,9056492051127616,1), (912866135,10881713029958866,1), (917969135,6989970671705116,0),
  (920010335,11721933399197116,1), (949158000,923500595375912,1), (951199200,4215704266006787,0), (955281600,2939287018776662,1), (963896135,9839171555609491,0), (968999135,11664392534440741,0),
  (970590600,12266475580092287,1), (976714200,4277576163594287,1), (979205135,8883250737882616,0), (994514135,7212709503020116,1), (995085000,3178731262440287,1), (1000188000,7478828144771537,1),
  (1002229200,3624827644046162,1), (1025132135,12447072038922616,0), (1032847200,5842935172558037,0), (1039420535,1264345268957866,0), (1058362200,5190186653009912,0), (1062894335,1370764932808366,0),
  (1071630000,1935106120931537,1), (1076162135,11404530564573241,0), (1078774200,3095822919673037,0), (1081265135,13229751543404491,0), (1082856600,15397193598019787,1), (1088409335,14069971912642741,0),
  (1093512335,3746645800168366,1), (1102248000,5582454483714662,1), (1107351000,6309449280367787,0), (1116986135,10999269635375116,0), (1117557000,5619577622267162,1), (1119027335,2153444437290241,0),
  (1122660000,14922017424547787,0), (1124701200,16070359843771787,0), (1134336335,9058348208055241,0), (1136377535,4500245512784116,0), (1144092600,13401824900822912,1), (1169607600,4173631375647287,1),
  (1170057335,8257107134297116,1), (1178793000,51106839392162,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (49308808782358125, 1, [
  (22902935,45757148415641618,1), (29026535,31277268223238993,0), (99447935,11613141731979743,0), (102509735,5445132261481868,1), (114756935,23650319407627868,1), (136189535,19063755639466493,0),
  (160683935,27603933663469118,0), (175992935,9627053819420993,1), (206610935,12262796656648493,1), (298464935,41608637682399743,1), (319897535,7008016394542118,1), (344391935,28411361926985993,0),
  (390318935,8782502417351618,0), (405627935,29395125098627243,1), (423998735,22401125795336243,0), (457678535,36019749173320868,0), (485234735,25528750218384368,0), (574026935,48179433206192243,0),
  (595459535,30729701929589618,0), (607706735,12489247801818743,0), (650571935,24754732779564743,1), (742425935,17654932531399118,0), (803661935,48652753222736618,0), (818970935,43539040887129743,1),
  (825094535,14052131934878993,1), (929195735,29445241335673118,1), (987369935,13014540212336618,0), (1063914935,34610926065253493,1), (1079223935,5914739964170993,1), (1128212735,38002124772024368,1),
  (1217004935,26351027737322243,1), (1232313935,4086425390460368,0), (1308858935,6388059980715368,1), (1314982535,2627486045347118,0), (1385403935,45135335844887243,0), (1388465735,6809407603286243,1),
  (1403774735,12415001524713743,0), (1449701735,7793170774927493,0), (1452763535,23063773818498368,0), (1461948935,25998357921073493,1), (1538493935,17580686254294118,0), (1615038935,32745488352990368,0),
  (1633409735,45046240312361243,0), (1636471535,19583479579201493,0), (1709954735,13046094880106243,1), (1725263735,44378023818416243,0), (1820179535,9671601585683993,1), (1847735735,27050798899036868,1),
  (1890600935,2870642602865993,1), (1954898735,14837286315264368,0), (1973269535,7843287011973368,0), (1997763935,27102771293010368,0), (2046752735,1305902312878118,0), (2092679735,35273574088415618,0),
  (2120235935,39789603893327243,0), (2169224735,16136596164601868,1), (2227398935,40439258817995993,0), (2294758535,18367696791607118,0), (2322314735,22883726596518743,0), (2325376535,16715717126020868,1),
  (2349870935,25255895150023493,1), (2368241735,28981202103766868,1), (2401921535,42599825481751493,1), (2441724935,26731539907485368,1), (2490713735,41668034704083743,1), (2533578935,26063323413540368,1),
  (2600938535,3991761387151493,1), (2671359935,3622386158554118,0), (2674421735,23180711704938743,1), (2686668935,13515702582795368,1), (2708101535,36799335082923368,0), (2735657735,9157446116731868,0),
  (2812202735,28609970718241868,1), (2839758935,22406694266119118,0), (2845882535,42228594096226493,1), (2870376935,14323130846312243,1), (2900994935,16958873683539743,0), (2937736535,41560377602281493,0),
  (2962230935,35093526866435993,0), (2968354535,44196120439508993,1), (2995910735,48712150244420618,0), (3011219735,11440519137710618,1), (3029590535,13021964840047118,1), (3069393935,35743181791104743,0),
  (3084702935,13478579444242868,0), (3106135535,11035876927488368,0), (3133691735,47709825503503118,1), (3161247935,15780214034497868,1), (3176556935,10666501698890993,1), (3197989535,31806272947612118,0),
  (3240854735,16201561657068743,1), (3243916535,37903748454860243,1), (3390882935,26972840308076618,0), (3455180735,15357010254999368,1), (3467427935,42137642406772868,0), (3519478535,18748208961770243,1),
  (3528663935,8819625555904118,0), (3536379000,1,0)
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

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (forall_append orbList_25_ok (forall_append orbList_26_ok (forall_append orbList_27_ok (forall_append orbList_28_ok (forall_append orbList_29_ok (forall_append orbList_30_ok (forall_append orbList_31_ok (forall_append orbList_32_ok (forall_append orbList_33_ok (forall_append orbList_34_ok (forall_append orbList_35_ok (forall_append orbList_36_ok (forall_append orbList_37_ok (forall_append orbList_38_ok (forall_append orbList_39_ok (forall_append orbList_40_ok (forall_append orbList_41_ok (forall_append orbList_42_ok (forall_append orbList_43_ok (forall_append orbList_44_ok (forall_append orbList_45_ok (forall_append orbList_46_ok (forall_append orbList_47_ok (forall_append orbList_48_ok (forall_append orbList_49_ok (forall_append orbList_50_ok (forall_append orbList_51_ok (forall_append orbList_52_ok (forall_append orbList_53_ok (forall_append orbList_54_ok (forall_append orbList_55_ok (forall_append orbList_56_ok (forall_append orbList_57_ok (forall_append orbList_58_ok (forall_append orbList_59_ok (orbList_60_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [7068, 8958, 31638, 35418, 54318, 63768, 92118, 120468, 141258] [
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,0,1),(89,4,7),(118,2,3),(55,8,1),(82,0,1),(61,0,1),(104,3,4),(23,8,4),(32,1,5),(46,144,170),(94,108,111),(74,103,117),(70,90,101),(69,138,163),(120,151,156),(106,160,183),(119,48,51),(107,63,65),(121,0,1),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(44,1,5),(92,6,9),(114,5,6),(57,9,3),(79,6,8),(63,0,1),(100,0,1),(20,8,6),(34,5,8),(46,187,18),(94,5,11),(74,0,16),(70,89,104),(69,4,29),(120,94,99),(106,44,63),(119,52,57),(107,109,110),(121,0,2),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,6,4),(84,14,11),(108,0,9),(51,15,12),(71,9,17),(60,0,2),(101,9,11),(14,7,17),(27,8,5),(46,79,181),(94,63,74),(74,108,166),(70,86,141),(69,165,73),(120,42,63),(106,7,88),(119,104,124),(107,93,99),(121,0,4),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(39,0,4),(91,2,1),(109,8,1),(53,0,13),(78,0,5),(66,0,1),(102,0,1),(22,11,9),(30,0,11),(46,159,77),(94,72,86),(74,95,156),(70,85,147),(69,96,10),(120,128,148),(106,164,61),(119,116,6),(107,53,57),(121,0,5),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,3,1),(83,0,10),(110,3,8),(47,3,14),(72,17,6),(68,0,1),(96,5,6),(13,9,16),(33,3,11),(46,167,145),(94,121,141),(74,22,124),(70,82,175),(69,128,108),(120,173,10),(106,171,111),(119,36,66),(107,84,89),(121,0,8),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,3,6),(86,2,11),(112,3,10),(52,4,2),(77,17,8),(64,0,2),(99,4,6),(19,16,3),(28,11,6),(46,173,182),(94,45,64),(74,84,11),(70,80,191),(69,46,58),(120,101,142),(106,174,143),(119,59,94),(107,38,47),(121,0,9),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(44,0,5),(92,0,1),(114,2,9),(57,8,5),(79,0,9),(63,0,3),(100,5,1),(20,7,2),(34,4,1),(46,184,89),(94,6,46),(74,74,44),(70,78,51),(69,193,102),(120,84,135),(106,178,33),(119,125,55),(107,24,34),(121,0,10),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,1,5),(87,11,10),(116,0,17),(56,8,12),(75,7,9),(65,0,2),(97,8,10),(17,12,11),(29,9,14),(46,5,1),(94,168,22),(74,64,92),(70,75,97),(69,154,151),(120,67,121),(106,185,106),(119,70,9),(107,7,22),(121,0,13),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,4,5),(87,13,4),(116,16,1),(56,2,17),(75,15,2),(65,0,4),(97,6,10),(17,2,13),(29,0,15),(46,45,114),(94,130,172),(74,93,149),(70,74,133),(69,52,117),(120,62,134),(106,62,56),(119,120,76),(107,82,96),(121,0,16),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [177168, 252768, 254658, 286788, 328368, 375618, 403968, 405858, 428538] [
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,6,4),(84,4,11),(108,12,19),(51,20,18),(71,16,7),(60,0,7),(101,4,11),(14,11,4),(27,19,16),(46,27,12),(94,118,173),(74,51,179),(70,71,188),(69,62,41),(120,15,107),(106,193,77),(119,83,58),(107,105,126),(121,0,18),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,5,4),(90,0,3),(113,7,10),(49,0,15),(73,6,10),(59,0,5),(98,10,4),(15,0,14),(24,0,15),(46,57,94),(94,104,182),(74,167,29),(70,67,123),(69,0,34),(120,18,155),(106,9,96),(119,8,32),(107,106,10),(121,0,24),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(42,5,3),(85,8,1),(115,10,11),(50,0,13),(80,3,4),(67,0,3),(105,2,5),(18,3,2),(31,5,4),(46,100,134),(94,0,101),(74,57,129),(70,66,127),(69,68,103),(120,158,97),(106,83,190),(119,15,40),(107,23,52),(121,0,25),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,4,5),(87,3,4),(116,3,14),(56,6,4),(75,0,12),(65,0,5),(97,5,10),(17,8,1),(29,7,5),(46,0,136),(94,175,88),(74,41,161),(70,65,180),(69,146,92),(120,32,181),(106,52,43),(119,93,4),(107,88,125),(121,0,26),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,3,5),(87,5,7),(116,2,15),(56,14,15),(75,13,14),(65,0,6),(97,4,10),(17,4,9),(29,6,8),(46,95,177),(94,84,193),(74,77,80),(70,61,62),(69,143,25),(120,22,1),(106,18,117),(119,70,1),(107,111,22),(121,0,28),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,7,6),(86,0,5),(112,15,16),(52,7,12),(77,13,5),(64,0,8),(99,10,6),(19,16,15),(28,2,6),(46,116,152),(94,102,34),(74,7,85),(70,59,139),(69,132,170),(120,53,61),(106,30,59),(119,59,23),(107,1,47),(121,0,31),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(44,2,5),(92,8,7),(114,7,4),(57,1,2),(79,10,3),(63,0,5),(100,3,1),(20,7,9),(34,0,1),(46,126,59),(94,67,15),(74,193,135),(70,58,182),(69,83,18),(120,27,51),(106,35,141),(119,125,105),(107,114,34),(121,0,33),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,5,4),(84,15,16),(108,14,17),(51,2,6),(71,6,23),(60,0,11),(101,0,11),(14,13,3),(27,7,10),(46,169,110),(94,162,123),(74,83,28),(70,56,185),(69,149,85),(120,168,190),(106,107,32),(119,0,112),(107,29,73),(121,0,34),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,0,1),(83,1,14),(110,9,2),(47,10,6),(72,13,10),(68,0,9),(96,9,6),(13,14,3),(33,2,14),(46,58,74),(94,25,176),(74,5,185),(70,53,35),(69,111,122),(120,110,147),(106,74,57),(119,61,56),(107,16,62),(121,0,36),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [447438, 451218, 498468, 504138, 532488, 570288, 583518, 645888, 687468] [
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,3,4),(84,0,1),(108,10,21),(51,11,19),(71,22,1),(60,0,13),(101,12,11),(14,12,10),(27,6,12),(46,69,140),(94,73,36),(74,130,147),(70,49,69),(69,147,22),(120,160,8),(106,79,104),(119,104,109),(107,50,99),(121,0,38),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(39,3,4),(91,4,7),(109,0,9),(53,10,5),(78,8,9),(66,0,7),(102,2,1),(22,1,5),(30,10,5),(46,148,37),(94,80,48),(74,115,140),(70,48,72),(69,74,161),(120,57,96),(106,45,80),(119,116,122),(107,4,57),(121,0,40),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,1,5),(88,3,8),(111,6,7),(54,0,14),(81,10,19),(62,0,9),(103,7,5),(21,0,2),(25,0,10),(46,172,17),(94,99,77),(74,34,146),(70,44,151),(69,65,105),(120,82,154),(106,50,23),(119,102,11),(107,21,80),(121,0,42),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(42,0,3),(85,5,10),(115,8,13),(50,12,9),(80,0,7),(67,0,7),(105,7,5),(18,12,5),(31,3,12),(46,96,155),(94,7,185),(74,113,39),(70,43,159),(69,54,114),(120,117,189),(106,87,73),(119,119,31),(107,19,77),(121,0,43),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,2,1),(83,8,12),(110,4,7),(47,5,17),(72,5,3),(68,0,11),(96,7,6),(13,2,17),(33,10,4),(46,108,62),(94,169,163),(74,105,76),(70,41,18),(69,6,162),(120,92,180),(106,92,159),(119,61,117),(107,3,62),(121,0,46),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(44,4,5),(92,2,3),(114,3,8),(57,0,7),(79,2,4),(63,0,2),(100,6,1),(20,3,4),(34,9,7),(46,122,11),(94,69,78),(74,158,13),(70,38,79),(69,76,158),(120,191,106),(106,99,68),(119,27,100),(107,66,8),(121,0,48),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,1,6),(86,9,1),(112,17,14),(52,15,16),(77,1,6),(64,0,1),(99,5,6),(19,9,12),(28,0,1),(46,14,130),(94,192,17),(74,15,75),(70,36,105),(69,121,47),(120,12,133),(106,64,66),(119,59,16),(107,103,47),(121,0,49),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,3,6),(86,12,11),(112,12,1),(52,3,14),(77,0,15),(64,0,3),(99,3,6),(19,0,4),(28,10,4),(46,157,90),(94,53,93),(74,66,52),(70,32,13),(69,20,150),(120,192,153),(106,110,90),(119,85,81),(107,69,20),(121,0,54),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,2,6),(86,13,14),(112,8,5),(52,9,8),(77,11,18),(64,0,4),(99,2,6),(19,16,11),(28,9,6),(46,56,123),(94,151,3),(74,118,173),(70,30,84),(69,19,82),(120,188,166),(106,81,176),(119,59,78),(107,91,47),(121,0,57),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [708258, 717708, 725268, 730938, 753618, 768738, 781968, 802758, 825438] [
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,5,6),(86,15,7),(112,7,6),(52,5,13),(77,19,7),(64,0,5),(99,1,6),(19,7,13),(28,16,8),(46,109,44),(94,110,159),(74,138,35),(70,28,118),(69,116,53),(120,182,172),(106,170,109),(119,106,10),(107,40,122),(121,0,58),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,0,4),(84,13,10),(108,7,2),(51,5,21),(71,3,15),(60,0,6),(101,5,11),(14,13,15),(27,17,10),(46,112,81),(94,28,95),(74,6,119),(70,27,135),(69,33,1),(120,113,104),(106,173,140),(119,0,43),(107,120,73),(121,0,60),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(37,0,4),(93,0,8),(117,0,9),(48,3,1),(76,6,1),(58,0,3),(95,0,3),(16,10,9),(26,8,7),(46,76,66),(94,49,115),(74,170,101),(70,26,148),(69,87,81),(120,93,91),(106,89,82),(119,26,65),(107,31,116),(121,0,61),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,3,4),(90,4,6),(113,8,9),(49,1,4),(73,13,8),(59,0,2),(98,2,4),(15,11,1),(24,6,7),(46,4,13),(94,154,27),(74,46,189),(70,25,157),(69,78,90),(120,126,132),(106,131,139),(119,39,84),(107,26,113),(121,0,62),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(42,1,3),(85,2,9),(115,6,1),(50,10,6),(80,14,11),(67,0,2),(105,3,5),(18,6,10),(31,2,9),(46,86,175),(94,16,96),(74,160,144),(70,23,193),(69,39,127),(120,74,87),(106,94,169),(119,90,25),(107,14,101),(121,0,64),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,3,5),(88,1,2),(111,3,10),(54,13,15),(81,12,13),(62,0,4),(103,1,5),(21,1,6),(25,6,7),(46,16,149),(94,51,134),(74,106,116),(70,22,31),(69,152,84),(120,36,59),(106,137,55),(119,128,69),(107,90,55),(121,0,65),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,3,1),(83,0,10),(110,3,8),(47,3,14),(72,4,6),(68,0,3),(96,3,6),(13,12,5),(33,9,17),(46,103,82),(94,177,70),(74,153,188),(70,20,54),(69,190,173),(120,50,80),(106,98,53),(119,36,107),(107,128,89),(121,0,66),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,6,1),(83,2,16),(110,0,11),(47,18,1),(72,8,18),(68,0,4),(96,2,6),(13,4,8),(33,0,1),(46,150,7),(94,136,29),(74,175,45),(70,16,87),(69,98,139),(120,46,86),(106,191,1),(119,86,47),(107,72,42),(121,0,67),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(39,1,4),(91,5,11),(109,5,4),(53,4,11),(78,4,11),(66,0,4),(102,5,1),(22,7,8),(30,8,6),(46,41,164),(94,181,97),(74,90,10),(70,14,120),(69,59,176),(120,179,41),(106,147,17),(119,14,111),(107,60,33),(121,0,69),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [829218, 844338, 876468, 878358, 885918, 895368, 906708, 914268, 916158] [
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(37,1,4),(93,2,7),(117,5,4),(48,9,7),(76,0,7),(58,0,4),(95,6,3),(16,1,8),(26,1,10),(46,121,55),(94,188,107),(74,70,2),(70,12,128),(69,181,118),(120,78,131),(106,105,192),(119,26,123),(107,18,116),(121,0,70),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,5,1),(83,5,3),(110,16,15),(47,7,12),(72,2,19),(68,0,5),(96,1,6),(13,2,13),(33,16,4),(46,48,34),(94,35,146),(74,19,164),(70,11,154),(69,95,75),(120,39,95),(106,154,72),(119,61,45),(107,92,62),(121,0,72),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,3,4),(90,9,6),(113,15,2),(49,7,8),(73,1,2),(59,0,8),(98,7,4),(15,0,3),(24,14,15),(46,142,35),(94,13,137),(74,4,9),(70,10,15),(69,171,67),(120,98,178),(106,112,125),(119,8,13),(107,35,10),(121,0,74),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(42,4,3),(85,6,3),(115,2,5),(50,2,4),(80,12,13),(67,0,5),(105,0,5),(18,3,11),(31,1,4),(46,185,84),(94,122,43),(74,87,99),(70,9,21),(69,36,133),(120,52,130),(106,4,14),(119,15,19),(107,76,52),(121,0,75),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,4,1),(83,7,6),(110,12,19),(47,16,4),(72,16,20),(68,0,6),(96,0,6),(13,0,1),(33,15,5),(46,147,71),(94,140,60),(74,56,81),(70,8,33),(69,91,12),(120,31,116),(106,115,156),(119,36,44),(107,119,89),(121,0,76),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,4,6),(86,6,10),(112,11,2),(52,0,10),(77,14,3),(64,0,6),(99,0,6),(19,9,8),(28,7,1),(46,151,107),(94,58,178),(74,128,163),(70,7,47),(69,7,160),(120,152,49),(106,118,189),(119,59,72),(107,64,47),(121,0,77),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,7,1),(83,9,15),(110,10,1),(47,13,11),(72,1,7),(68,0,7),(96,11,6),(13,10,7),(33,8,6),(46,6,189),(94,89,18),(74,79,141),(70,5,68),(69,186,178),(120,26,120),(106,8,95),(119,86,103),(107,59,42),(121,0,78),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,3,5),(88,5,2),(111,12,1),(54,18,19),(81,18,6),(62,0,5),(103,0,5),(21,4,11),(25,15,1),(46,162,178),(94,112,44),(74,48,131),(70,4,77),(69,42,61),(120,4,103),(106,123,42),(119,102,126),(107,98,80),(121,0,79),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,0,6),(86,8,3),(112,9,4),(52,11,17),(77,4,10),(64,0,7),(99,11,6),(19,2,10),(28,15,3),(46,9,28),(94,8,147),(74,145,24),(70,3,81),(69,107,130),(120,149,58),(106,10,120),(119,106,2),(107,13,122),(121,0,80),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [929388, 935058, 952068, 967188, 980418, 1001208, 1046568, 1086258, 1122168] [
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(39,2,4),(91,10,9),(109,2,7),(53,12,6),(78,13,6),(66,0,6),(102,3,1),(22,0,6),(30,4,9),(46,88,153),(94,143,82),(74,1,98),(70,2,106),(69,153,17),(120,163,79),(106,172,119),(119,14,49),(107,51,33),(121,0,82),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,1,5),(88,7,8),(111,9,4),(54,11,4),(81,5,14),(62,0,7),(103,9,5),(21,12,14),(25,5,2),(46,15,98),(94,55,187),(74,68,187),(70,1,115),(69,141,27),(120,0,115),(106,11,184),(119,29,64),(107,49,30),(121,0,83),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,2,5),(87,0,9),(116,12,5),(56,0,5),(75,5,3),(65,0,8),(97,2,10),(17,4,15),(29,4,8),(46,179,117),(94,186,148),(74,109,49),(70,0,143),(69,113,56),(120,102,35),(106,132,148),(119,70,114),(107,39,22),(121,0,85),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,1,4),(84,9,7),(108,5,4),(51,4,16),(71,0,20),(60,0,12),(101,13,11),(14,7,1),(27,15,5),(46,106,99),(94,33,179),(74,47,23),(70,192,167),(69,23,13),(120,73,193),(106,179,38),(119,104,35),(107,118,99),(121,0,87),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,5,4),(90,0,3),(113,7,10),(49,0,15),(73,11,10),(59,0,9),(98,6,4),(15,5,2),(24,4,3),(46,192,29),(94,161,128),(74,102,97),(70,190,186),(69,70,100),(120,85,25),(106,136,37),(119,8,75),(107,25,10),(121,0,89),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,1,4),(90,1,10),(113,5,12),(49,12,6),(73,17,4),(59,0,10),(98,5,4),(15,13,6),(24,13,5),(46,42,141),(94,119,85),(74,125,154),(70,187,34),(69,166,71),(120,81,34),(106,24,175),(119,63,7),(107,94,85),(121,0,92),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,4,1),(89,2,1),(118,9,6),(55,0,7),(82,2,9),(61,0,5),(104,5,4),(23,2,6),(32,0,8),(46,22,75),(94,26,9),(74,148,61),(70,183,111),(69,94,144),(120,159,141),(106,150,29),(119,48,20),(107,70,65),(121,0,93),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(42,0,3),(85,0,10),(115,4,3),(50,8,7),(80,2,1),(67,0,8),(105,6,5),(18,0,7),(31,0,11),(46,83,63),(94,23,20),(74,100,86),(70,181,173),(69,26,9),(120,9,5),(106,40,26),(119,15,12),(107,54,52),(121,0,96),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,0,5),(88,0,11),(111,14,19),(54,3,1),(81,4,9),(62,0,1),(103,4,5),(21,0,9),(25,13,10),(46,54,156),(94,10,21),(74,58,121),(70,178,42),(69,32,137),(120,164,176),(106,163,48),(119,102,121),(107,74,80),(121,0,3),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [1133508, 1141068, 1190208, 1197768, 1216668, 1222338, 1241238, 1275258, 1279038] [
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,5,4),(84,15,16),(108,14,17),(51,2,6),(71,12,23),(60,0,3),(101,8,11),(14,0,9),(27,14,18),(46,104,40),(94,38,52),(74,20,96),(70,177,63),(69,15,156),(120,40,68),(106,47,162),(119,0,30),(107,68,73),(121,0,6),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(37,3,4),(93,1,3),(117,2,7),(48,0,5),(76,9,5),(58,0,1),(95,2,3),(16,1,3),(26,6,10),(46,64,31),(94,56,75),(74,191,78),(70,176,73),(69,72,30),(120,19,48),(106,167,100),(119,26,53),(107,108,116),(121,0,7),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(42,1,3),(85,4,9),(115,0,7),(50,5,1),(80,9,6),(67,0,1),(105,4,5),(18,3,4),(31,7,4),(46,127,51),(94,165,12),(74,12,184),(70,174,155),(69,119,48),(120,185,47),(106,58,124),(119,15,74),(107,43,52),(121,0,11),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,7,1),(83,4,15),(110,6,5),(47,2,19),(72,12,11),(68,0,2),(96,4,6),(13,0,15),(33,7,5),(46,93,43),(94,184,31),(74,174,169),(70,172,168),(69,174,125),(120,169,33),(106,182,67),(119,36,95),(107,79,89),(121,0,12),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,2,4),(84,2,3),(108,3,6),(51,0,10),(71,21,2),(60,0,5),(101,6,11),(14,16,5),(27,13,2),(46,101,113),(94,42,87),(74,104,133),(70,171,6),(69,11,24),(120,24,90),(106,186,122),(119,83,28),(107,112,126),(121,0,14),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,7,5),(87,12,15),(116,7,10),(56,13,7),(75,10,16),(65,0,3),(97,7,10),(17,8,3),(29,13,5),(46,25,52),(94,150,191),(74,181,21),(70,170,19),(69,3,31),(120,65,127),(106,25,188),(119,93,46),(107,107,125),(121,0,15),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(39,5,4),(91,8,3),(109,10,13),(53,2,3),(78,10,3),(66,0,3),(102,6,1),(22,0,3),(30,7,9),(46,33,125),(94,189,54),(74,111,183),(70,169,52),(69,38,131),(120,105,186),(106,28,41),(119,14,98),(107,12,33),(121,0,17),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,2,1),(89,0,5),(118,1,4),(55,3,4),(82,8,4),(61,0,2),(104,2,4),(23,3,5),(32,6,7),(46,165,174),(94,81,149),(74,180,120),(70,166,109),(69,180,185),(120,118,23),(106,70,181),(119,96,79),(107,124,17),(121,0,19),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,5,4),(84,5,16),(108,18,13),(51,7,8),(71,19,11),(60,0,8),(101,3,11),(14,7,14),(27,4,5),(46,46,67),(94,94,153),(74,165,110),(70,165,114),(69,109,126),(120,11,114),(106,36,146),(119,104,88),(107,78,99),(121,0,20),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [1292268, 1320618, 1339518, 1396218, 1424568, 1439688, 1471818, 1519068, 1524738] [
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,1,4),(90,11,10),(113,3,14),(49,3,11),(73,9,7),(59,0,4),(98,0,4),(15,5,15),(24,12,3),(46,131,3),(94,24,100),(74,18,182),(70,164,136),(69,155,16),(120,29,140),(106,3,145),(119,8,127),(107,115,10),(121,0,21),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,3,4),(84,8,1),(108,16,15),(51,17,1),(71,10,13),(60,0,9),(101,2,11),(14,6,2),(27,3,9),(46,146,105),(94,183,76),(74,14,27),(70,161,179),(69,106,64),(120,3,125),(106,5,34),(119,83,87),(107,97,126),(121,0,22),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(44,3,5),(92,4,5),(114,0,1),(57,6,4),(79,1,5),(63,0,4),(100,4,1),(20,7,1),(34,2,1),(46,154,176),(94,39,131),(74,137,190),(70,158,24),(69,140,159),(120,60,184),(106,6,85),(119,125,17),(107,5,34),(121,0,23),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,2,4),(90,2,8),(113,13,4),(49,14,5),(73,3,15),(59,0,7),(98,8,4),(15,10,12),(24,2,8),(46,183,188),(94,166,90),(74,123,73),(70,156,116),(69,49,55),(120,7,170),(106,16,54),(119,8,62),(107,100,10),(121,0,27),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,5,4),(84,12,16),(108,8,1),(51,9,13),(71,4,5),(60,0,10),(101,1,11),(14,11,19),(27,11,16),(46,2,97),(94,145,66),(74,114,126),(70,153,162),(69,2,99),(120,177,165),(106,22,133),(119,83,21),(107,86,126),(121,0,29),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(42,2,3),(85,11,7),(115,12,9),(50,3,11),(80,5,10),(67,0,6),(105,8,5),(18,12,9),(31,6,12),(46,120,72),(94,174,113),(74,50,94),(70,152,184),(69,110,60),(120,146,139),(106,60,21),(119,119,67),(107,37,77),(121,0,30),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,0,5),(87,8,14),(116,6,11),(56,11,1),(75,8,18),(65,0,7),(97,3,10),(17,0,7),(29,12,3),(46,19,73),(94,152,103),(74,31,132),(70,149,55),(69,189,44),(120,13,21),(106,31,71),(119,70,38),(107,104,22),(121,0,32),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,3,6),(86,2,11),(112,3,10),(52,4,2),(77,9,8),(64,0,10),(99,8,6),(19,9,14),(28,5,1),(46,38,47),(94,164,132),(74,150,139),(70,146,131),(69,177,187),(120,43,76),(106,39,13),(119,59,54),(107,123,47),(121,0,35),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,3,1),(89,6,3),(118,0,5),(55,2,9),(82,7,5),(61,0,3),(104,1,4),(23,0,7),(32,4,2),(46,161,190),(94,91,47),(74,30,25),(70,145,140),(69,169,192),(120,77,112),(106,76,65),(119,73,71),(107,121,46),(121,0,37),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [1539858, 1566318, 1596558, 1619238, 1653258, 1694838, 1700508, 1708068, 1723188] [
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,7,6),(86,4,5),(112,0,13),(52,1,6),(77,16,2),(64,0,11),(99,7,6),(19,2,1),(28,14,3),(46,87,166),(94,125,92),(74,172,3),(70,144,163),(69,77,157),(120,38,83),(106,114,153),(119,106,115),(107,67,122),(121,0,39),(0,0,0)],
  [(0,0,0),(0,0,0),(1,4,17),(3,0,1),(45,2,1),(89,8,5),(118,8,7),(55,5,6),(82,3,6),(61,0,4),(104,0,4),(23,8,1),(32,3,5),(46,60,30),(94,180,156),(74,67,143),(70,142,17),(69,168,135),(120,72,124),(106,46,151),(119,48,68),(107,11,65),(121,0,41),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,4,5),(87,13,4),(116,16,1),(56,2,17),(75,6,2),(65,0,9),(97,1,10),(17,14,10),(29,11,10),(46,115,180),(94,61,50),(74,155,82),(70,138,70),(69,182,51),(120,183,71),(106,127,113),(119,120,34),(107,41,96),(121,0,44),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(37,2,4),(93,4,5),(117,3,6),(48,2,6),(76,4,3),(58,0,5),(95,5,3),(16,0,6),(26,0,5),(46,10,143),(94,120,114),(74,65,42),(70,137,108),(69,148,86),(120,129,20),(106,91,144),(119,50,99),(107,28,87),(121,0,45),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,2,4),(84,6,3),(108,11,20),(51,14,3),(71,14,18),(60,0,1),(101,10,11),(14,13,18),(27,1,10),(46,137,193),(94,190,1),(74,142,171),(70,134,160),(69,93,145),(120,144,55),(106,138,84),(119,0,80),(107,9,73),(121,0,47),(0,0,0)],
  [(0,0,0),(0,2,0),(1,16,1),(6,0,1),(36,1,4),(84,9,7),(108,5,4),(51,4,16),(71,8,20),(60,0,4),(101,7,11),(14,12,8),(27,0,12),(46,39,32),(94,105,124),(74,186,89),(70,132,40),(69,89,79),(120,137,70),(106,101,166),(119,104,77),(107,32,99),(121,0,50),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,6,5),(87,1,2),(116,8,9),(56,16,10),(75,1,11),(65,0,1),(97,9,10),(17,2,6),(29,2,15),(46,163,171),(94,14,37),(74,59,178),(70,130,50),(69,80,88),(120,167,100),(106,149,27),(119,120,91),(107,27,96),(121,0,51),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,5,4),(90,0,3),(113,7,10),(49,0,15),(73,0,10),(59,0,1),(98,3,4),(15,10,8),(24,11,8),(46,124,158),(94,32,57),(74,37,162),(70,129,64),(69,136,167),(120,150,89),(106,69,165),(119,8,118),(107,61,10),(121,0,52),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(37,3,4),(93,6,3),(117,8,1),(48,8,4),(76,10,8),(58,0,2),(95,1,3),(16,2,5),(26,4,9),(46,50,133),(94,68,106),(74,176,136),(70,126,91),(69,40,124),(120,108,66),(106,108,51),(119,50,37),(107,15,87),(121,0,53),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [1745868, 1760988, 1808238, 1832808, 1915968, 1927308, 1959438, 2016138, 2038818] [
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,4,5),(88,10,14),(111,2,11),(54,9,8),(81,17,16),(62,0,2),(103,3,5),(21,0,15),(25,11,10),(46,139,102),(94,126,158),(74,91,88),(70,124,122),(69,5,164),(120,56,14),(106,78,75),(119,102,101),(107,2,80),(121,0,55),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(39,3,4),(91,0,7),(109,6,3),(53,9,1),(78,12,1),(66,0,2),(102,7,1),(22,7,10),(30,3,6),(46,70,80),(94,155,2),(74,32,55),(70,121,150),(69,112,120),(120,16,174),(106,116,161),(119,14,24),(107,81,33),(121,0,56),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,1,5),(88,13,8),(111,17,16),(54,16,7),(81,15,8),(62,0,3),(103,2,5),(21,5,8),(25,4,14),(46,92,53),(94,167,40),(74,151,60),(70,119,37),(69,101,69),(120,44,37),(106,126,97),(119,128,41),(107,95,55),(121,0,59),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,2,4),(90,5,8),(113,0,1),(49,10,13),(73,16,12),(59,0,3),(98,1,4),(15,7,9),(24,10,1),(46,23,68),(94,138,4),(74,157,122),(70,117,76),(69,129,172),(120,123,138),(106,177,12),(119,63,110),(107,0,85),(121,0,63),(0,0,0)],
  [(0,0,0),(0,9,0),(1,14,11),(7,0,1),(38,0,4),(90,7,12),(113,11,6),(49,9,2),(73,5,14),(59,0,6),(98,9,4),(15,5,4),(24,9,3),(46,20,135),(94,142,41),(74,43,152),(70,113,29),(69,123,43),(120,111,162),(106,103,180),(119,8,108),(107,45,10),(121,0,68),(0,0,0)],
  [(0,0,0),(0,4,0),(1,6,7),(8,0,1),(39,0,4),(91,6,1),(109,12,11),(53,8,7),(78,7,2),(66,0,5),(102,4,1),(22,4,2),(30,2,1),(46,65,24),(94,160,71),(74,8,134),(70,112,45),(69,104,66),(120,175,45),(106,0,86),(119,42,18),(107,36,6),(121,0,71),(0,0,0)],
  [(0,0,0),(0,10,0),(1,20,3),(4,0,1),(42,0,3),(85,5,10),(115,8,13),(50,12,9),(80,8,7),(67,0,4),(105,1,5),(18,8,1),(31,10,8),(46,160,26),(94,144,59),(74,177,168),(70,110,99),(69,184,50),(120,54,122),(106,157,142),(119,119,113),(107,102,77),(121,0,73),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,2,5),(88,6,4),(111,0,13),(54,2,12),(81,1,11),(62,0,6),(103,10,5),(21,1,3),(25,3,7),(46,186,36),(94,79,19),(74,159,54),(70,103,189),(69,97,142),(120,2,109),(106,168,102),(119,128,33),(107,71,55),(121,0,81),(0,0,0)],
  [(0,0,0),(0,8,0),(1,8,19),(11,0,1),(35,1,6),(86,9,1),(112,17,14),(52,15,16),(77,12,6),(64,0,9),(99,9,6),(19,5,6),(28,12,13),(46,78,8),(94,139,83),(74,71,17),(70,102,39),(69,57,179),(120,145,69),(106,129,134),(119,59,97),(107,58,47),(121,0,84),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [2050158, 2067168, 2078508, 2091738, 2157888, 2161668, 2180568] [
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,4,1),(83,11,6),(110,17,14),(47,9,15),(72,0,14),(68,0,8),(96,10,6),(13,4,6),(33,13,1),(46,119,85),(94,157,116),(74,36,192),(70,100,60),(69,37,191),(120,17,143),(106,15,49),(119,86,5),(107,56,42),(121,0,86),(0,0,0)],
  [(0,0,0),(0,1,0),(1,10,9),(9,0,1),(44,3,5),(92,4,5),(114,0,1),(57,6,4),(79,7,5),(63,0,6),(100,2,1),(20,0,5),(34,6,3),(46,91,111),(94,109,62),(74,62,53),(70,98,88),(69,8,28),(120,119,64),(106,135,19),(119,125,60),(107,48,34),(121,0,88),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,3,5),(88,9,2),(111,15,18),(54,6,10),(81,0,2),(62,0,8),(103,8,5),(21,7,13),(25,9,12),(46,132,191),(94,133,98),(74,26,38),(70,96,107),(69,188,45),(120,187,136),(106,20,130),(119,29,92),(107,44,30),(121,0,90),(0,0,0)],
  [(0,0,0),(0,3,0),(1,0,15),(5,0,1),(41,3,1),(83,13,10),(110,13,18),(47,0,8),(72,9,15),(68,0,10),(96,8,6),(13,2,11),(33,12,4),(46,21,118),(94,65,30),(74,69,107),(70,95,125),(69,35,134),(120,6,157),(106,187,128),(119,61,3),(107,75,62),(121,0,91),(0,0,0)],
  [(0,0,0),(0,5,0),(1,12,21),(12,0,1),(40,1,5),(87,6,10),(116,13,4),(56,3,9),(75,4,17),(65,0,10),(97,0,10),(17,8,5),(29,1,5),(46,49,168),(94,127,117),(74,127,72),(70,94,46),(69,63,175),(120,88,75),(106,2,121),(119,93,82),(107,127,125),(121,0,94),(0,0,0)],
  [(0,0,0),(0,7,0),(1,2,5),(10,0,1),(43,2,5),(88,12,4),(111,8,5),(54,5,17),(81,7,3),(62,0,10),(103,6,5),(21,4,10),(25,8,1),(46,128,61),(94,135,129),(74,112,63),(70,93,57),(69,183,115),(120,171,161),(106,155,93),(119,102,89),(107,83,80),(121,0,95),(0,0,0)],
  [(0,0,0),(0,6,0),(1,18,13),(2,0,1),(37,0,4),(93,0,8),(117,0,9),(48,3,1),(76,2,1),(58,0,6),(95,4,3),(16,7,4),(26,3,2),(46,138,129),(94,171,170),(74,40,33),(70,92,83),(69,21,14),(120,30,28),(106,158,152),(119,26,22),(107,117,116),(121,0,97),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (checkRows_sound orbitTable_ok rowChunk_10))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 :=
  A249609OrbitProof.all_rows
