import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic

/- 列23の二進長除法で余りの周期を共有し、139行の商のパリティを確かめる (357周期)。 -/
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
private def orb13 : Orbit := (550905634125, 371951264, [
  (1984619,427633694407,1), (4365900,371951264,1)
])

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (550905634125, 2332846739, [
  (267419,492998303332,0), (4365900,2332846739,0)
])

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (550905634125, 4972106054, [
  (1519679,108141837877,0), (4365900,4972106054,0)
])

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (550905634125, 19026956864, [
  (380819,317036161207,0), (4365900,19026956864,0)
])

set_option maxRecDepth 4096 in
private def orb17 : Orbit := (550905634125, 21666216179, [
  (260939,326368074952,1), (1746360,242028469829,0), (2256779,373588557877,0), (4365900,21666216179,1)
])

set_option maxRecDepth 4096 in
private def orb18 : Orbit := (550905634125, 33760171514, [
  (2835119,397356177907,0), (4365900,33760171514,0)
])

set_option maxRecDepth 4096 in
private def orb19 : Orbit := (550905634125, 35721066989, [
  (494219,260836113457,1), (4365900,35721066989,1)
])

set_option maxRecDepth 4096 in
private def orb20 : Orbit := (550905634125, 36834007664, [
  (3329219,420194010232,0), (4365900,36834007664,1)
])

set_option maxRecDepth 4096 in
private def orb21 : Orbit := (550905634125, 38360326304, [
  (374339,365977702702,1), (1746360,258722579954,0), (2370179,413198185627,0), (4365900,38360326304,1)
])

set_option maxRecDepth 4096 in
private def orb22 : Orbit := (550905634125, 41699148329, [
  (1519679,401958176077,1), (4365900,41699148329,0)
])

set_option maxRecDepth 4096 in
private def orb23 : Orbit := (550905634125, 52415177114, [
  (1231319,286758644707,0), (4365900,52415177114,1)
])

set_option maxRecDepth 4096 in
private def orb24 : Orbit := (550905634125, 58393258454, [
  (2256779,116499261952,0), (2619540,388936638929,0), (3005219,478522964377,1), (4365900,58393258454,1)
])

set_option maxRecDepth 4096 in
private def orb25 : Orbit := (550905634125, 63965028119, [
  (3930239,179618480422,0), (4365900,63965028119,1)
])

set_option maxRecDepth 4096 in
private def orb26 : Orbit := (550905634125, 71748546554, [
  (1746360,292110800204,1), (1848539,369917927452,0), (3220679,23634386002,0), (4365900,71748546554,1)
])

set_option maxRecDepth 4096 in
private def orb27 : Orbit := (550905634125, 88442656679, [
  (215579,443060941627,0), (1746360,308804910329,1), (1961939,2336434327,0), (2585639,395840458702,0), (3957779,49556917252,1), (4365900,88442656679,0)
])

set_option maxRecDepth 4096 in
private def orb28 : Orbit := (550905634125, 91781478704, [
  (2619540,422324859179,1), (3107279,373650771952,0), (3855719,184768840252,0), (4365900,91781478704,0)
])

set_option maxRecDepth 4096 in
private def orb29 : Orbit := (550905634125, 102497507489, [
  (3442619,125002049707,1), (4365900,102497507489,0)
])

set_option maxRecDepth 4096 in
private def orb30 : Orbit := (550905634125, 105136766804, [
  (328979,3622191877,0), (952679,397126216252,1), (1746360,325499020454,0), (2699039,507307343077,1), (4365900,105136766804,0)
])

set_option maxRecDepth 4096 in
private def orb31 : Orbit := (550905634125, 108327196739, [
  (3175319,169141125457,1), (4365900,108327196739,1)
])

set_option maxRecDepth 4096 in
private def orb32 : Orbit := (550905634125, 114047358494, [
  (1746360,334409612144,0), (1775639,353195749672,0), (3521999,463376876497,0), (4365900,114047358494,0)
])

set_option maxRecDepth 4096 in
private def orb33 : Orbit := (550905634125, 117230722139, [
  (283619,208743840532,0), (4365900,117230722139,1)
])

set_option maxRecDepth 4096 in
private def orb34 : Orbit := (550905634125, 117386180519, [
  (4043639,81900906622,0), (4365900,117386180519,0)
])

set_option maxRecDepth 4096 in
private def orb35 : Orbit := (550905634125, 130741468619, [
  (1265339,550206987172,1), (1746360,351103722269,1), (4259099,345584894497,0), (4365900,130741468619,1)
])

set_option maxRecDepth 4096 in
private def orb36 : Orbit := (550905634125, 136998668414, [
  (2762219,206177592232,1), (4365900,136998668414,0)
])

set_option maxRecDepth 4096 in
private def orb37 : Orbit := (550905634125, 138524987054, [
  (1179479,45201932002,1), (1803179,438705956377,1), (4365900,138524987054,1)
])

set_option maxRecDepth 4096 in
private def orb38 : Orbit := (550905634125, 147435578744, [
  (6599,169622752372,0), (630299,12221142622,0), (1253999,405725166997,0), (1746360,367797832394,0), (2002439,216843235297,0), (4365900,147435578744,0)
])

set_option maxRecDepth 4096 in
private def orb39 : Orbit := (550905634125, 153692778539, [
  (2875619,30215450107,1), (4365900,153692778539,0)
])

set_option maxRecDepth 4096 in
private def orb40 : Orbit := (550905634125, 155219097179, [
  (2540279,488580906502,1), (4365900,155219097179,0)
])

set_option maxRecDepth 4096 in
private def orb41 : Orbit := (550905634125, 164129688869, [
  (2739539,3241577797,1), (4365900,164129688869,1)
])

set_option maxRecDepth 4096 in
private def orb42 : Orbit := (550905634125, 167313052514, [
  (2494919,262559015407,0), (4365900,167313052514,1)
])

set_option maxRecDepth 4096 in
private def orb43 : Orbit := (550905634125, 167468510894, [
  (1889039,135716081497,1), (4365900,167468510894,1)
])

set_option maxRecDepth 4096 in
private def orb44 : Orbit := (550905634125, 169273947989, [
  (777719,112351854457,1), (4365900,169273947989,1)
])

set_option maxRecDepth 4096 in
private def orb45 : Orbit := (550905634125, 175252029329, [
  (1179479,339018270202,1), (4365900,175252029329,1)
])

set_option maxRecDepth 4096 in
private def orb46 : Orbit := (550905634125, 180823798994, [
  (2852939,186565718797,0), (4365900,180823798994,1)
])

set_option maxRecDepth 4096 in
private def orb47 : Orbit := (550905634125, 185968058114, [
  (1514819,545465506582,1), (2138519,388063896832,1), (4365900,185968058114,0)
])

set_option maxRecDepth 4096 in
private def orb48 : Orbit := (550905634125, 187080998789, [
  (3726119,550843567732,1), (4365900,187080998789,1)
])

set_option maxRecDepth 4096 in
private def orb49 : Orbit := (550905634125, 191797747364, [
  (1871219,432202972582,0), (4365900,191797747364,1)
])

set_option maxRecDepth 4096 in
private def orb50 : Orbit := (550905634125, 200701272764, [
  (3969119,266499240157,1), (4365900,200701272764,0)
])

set_option maxRecDepth 4096 in
private def orb51 : Orbit := (550905634125, 203775108914, [
  (97319,504908842357,1), (4365900,203775108914,1)
])

set_option maxRecDepth 4096 in
private def orb52 : Orbit := (550905634125, 208491857489, [
  (1984619,256240830457,0), (4365900,208491857489,1)
])

set_option maxRecDepth 4096 in
private def orb53 : Orbit := (550905634125, 208640249579, [
  (1406279,154760918077,1), (2029979,548264942452,0), (4365900,208640249579,1)
])

set_option maxRecDepth 4096 in
private def orb54 : Orbit := (550905634125, 214212019244, [
  (584939,344485779172,1), (4365900,214212019244,0)
])

set_option maxRecDepth 4096 in
private def orb55 : Orbit := (550905634125, 217395382889, [
  (3458819,56319356782,1), (4365900,217395382889,0)
])

set_option maxRecDepth 4096 in
private def orb56 : Orbit := (550905634125, 221995537679, [
  (4241279,308263779127,1), (4365900,221995537679,1)
])

set_option maxRecDepth 4096 in
private def orb57 : Orbit := (550905634125, 230906129369, [
  (74639,182210733547,1), (1746360,451268383019,1), (3068399,528494274997,1), (3692099,371092665247,0), (4365900,230906129369,1)
])

set_option maxRecDepth 4096 in
private def orb58 : Orbit := (550905634125, 234089493014, [
  (4195919,10384631407,1), (4365900,234089493014,1)
])

set_option maxRecDepth 4096 in
private def orb59 : Orbit := (550905634125, 234244951394, [
  (3590039,434447331622,0), (4365900,234244951394,1)
])

set_option maxRecDepth 4096 in
private def orb60 : Orbit := (550905634125, 247600239494, [
  (811739,232085683672,0), (1746360,467962493144,0), (3805499,27463590997,1), (4365900,247600239494,1)
])

set_option maxRecDepth 4096 in
private def orb61 : Orbit := (550905634125, 250939061519, [
  (3703439,402199702747,0), (4327139,244798092997,1), (4365900,250939061519,0)
])

set_option maxRecDepth 4096 in
private def orb62 : Orbit := (550905634125, 267633171644, [
  (74639,476027071747,1), (4365900,267633171644,1)
])

set_option maxRecDepth 4096 in
private def orb63 : Orbit := (550905634125, 272077868054, [
  (1462979,495528144877,0), (4365900,272077868054,0)
])

set_option maxRecDepth 4096 in
private def orb64 : Orbit := (550905634125, 288771978179, [
  (827939,244971326827,0), (1746360,509134231829,0), (2200079,449593419502,1), (3946439,8868912202,0), (4365900,288771978179,0)
])

set_option maxRecDepth 4096 in
private def orb65 : Orbit := (550905634125, 297682569869, [
  (2399339,12158928547,0), (3023039,405662952922,0), (4365900,297682569869,0)
])

set_option maxRecDepth 4096 in
private def orb66 : Orbit := (550905634125, 301021391894, [
  (1548839,527872134247,0), (4365900,301021391894,0)
])

set_option maxRecDepth 4096 in
private def orb67 : Orbit := (550905634125, 302826828989, [
  (437519,384745812832,0), (4365900,302826828989,1)
])

set_option maxRecDepth 4096 in
private def orb68 : Orbit := (550905634125, 303939769664, [
  (2648819,533838387232,1), (4365900,303939769664,1)
])

set_option maxRecDepth 4096 in
private def orb69 : Orbit := (550905634125, 308656518239, [
  (793919,271483278832,0), (4365900,308656518239,1)
])

set_option maxRecDepth 4096 in
private def orb70 : Orbit := (550905634125, 317715502019, [
  (2285939,434032571122,0), (4365900,317715502019,0)
])

set_option maxRecDepth 4096 in
private def orb71 : Orbit := (550905634125, 319520939114, [
  (1798319,229314315457,1), (4365900,319520939114,1)
])

set_option maxRecDepth 4096 in
private def orb72 : Orbit := (550905634125, 320633879789, [
  (3385919,416046405232,0), (4009619,258644795482,1), (4365900,320633879789,0)
])

set_option maxRecDepth 4096 in
private def orb73 : Orbit := (550905634125, 331070790119, [
  (3249839,269310438547,1), (4365900,331070790119,0)
])

set_option maxRecDepth 4096 in
private def orb74 : Orbit := (550905634125, 334254153764, [
  (3005219,432818200657,0), (3628919,275416590907,1), (4365900,334254153764,1)
])

set_option maxRecDepth 4096 in
private def orb75 : Orbit := (550905634125, 337327989914, [
  (380819,476186677732,1), (4365900,337327989914,0)
])

set_option maxRecDepth 4096 in
private def orb76 : Orbit := (550905634125, 342044738489, [
  (2268119,179613828082,1), (4365900,342044738489,1)
])

set_option maxRecDepth 4096 in
private def orb77 : Orbit := (550905634125, 342193130579, [
  (1689779,317658104452,0), (4365900,342193130579,0)
])

set_option maxRecDepth 4096 in
private def orb78 : Orbit := (550905634125, 347764900244, [
  (3986939,55708781047,0), (4365900,347764900244,1)
])

set_option maxRecDepth 4096 in
private def orb79 : Orbit := (550905634125, 350948263889, [
  (3742319,315026218657,1), (4365900,350948263889,1)
])

set_option maxRecDepth 4096 in
private def orb80 : Orbit := (550905634125, 354022100039, [
  (4236419,26482605607,1), (4365900,354022100039,1)
])

set_option maxRecDepth 4096 in
private def orb81 : Orbit := (550905634125, 358738848614, [
  (3005219,445060548082,1), (4365900,358738848614,1)
])

set_option maxRecDepth 4096 in
private def orb82 : Orbit := (550905634125, 367642374014, [
  (3855719,139064076532,0), (4365900,367642374014,1)
])

set_option maxRecDepth 4096 in
private def orb83 : Orbit := (550905634125, 369603269489, [
  (3385919,440531100082,1), (4365900,369603269489,0)
])

set_option maxRecDepth 4096 in
private def orb84 : Orbit := (550905634125, 375432958739, [
  (3742319,327268566082,0), (4365900,375432958739,1)
])

set_option maxRecDepth 4096 in
private def orb85 : Orbit := (550905634125, 381153120494, [
  (471539,193098196672,0), (4365900,381153120494,1)
])

set_option maxRecDepth 4096 in
private def orb86 : Orbit := (550905634125, 384336484139, [
  (226919,476368053157,0), (850619,318966443407,1), (4365900,384336484139,0)
])

set_option maxRecDepth 4096 in
private def orb87 : Orbit := (550905634125, 386297379614, [
  (2875619,421970567707,0), (4123019,107167348207,0), (4365900,386297379614,0)
])

set_option maxRecDepth 4096 in
private def orb88 : Orbit := (550905634125, 392127068864, [
  (113519,544810448332,1), (4365900,392127068864,1)
])

set_option maxRecDepth 4096 in
private def orb89 : Orbit := (550905634125, 397847230619, [
  (1832339,396952982422,1), (4365900,397847230619,0)
])

set_option maxRecDepth 4096 in
private def orb90 : Orbit := (550905634125, 401030594264, [
  (1587719,344888974657,0), (4365900,401030594264,0)
])

set_option maxRecDepth 4096 in
private def orb91 : Orbit := (550905634125, 404104430414, [
  (2081819,367726806982,1), (4365900,404104430414,1)
])

set_option maxRecDepth 4096 in
private def orb92 : Orbit := (550905634125, 408821178989, [
  (226919,488610400582,0), (850619,331208790832,1), (4365900,408821178989,0)
])

set_option maxRecDepth 4096 in
private def orb93 : Orbit := (550905634125, 417724704389, [
  (1701119,456355859032,1), (4365900,417724704389,1)
])

set_option maxRecDepth 4096 in
private def orb94 : Orbit := (550905634125, 419685599864, [
  (607619,76889831707,0), (4349819,234291441457,1), (4365900,419685599864,1)
])

set_option maxRecDepth 4096 in
private def orb95 : Orbit := (550905634125, 425515289114, [
  (340319,121028907457,1), (4365900,425515289114,0)
])

set_option maxRecDepth 4096 in
private def orb96 : Orbit := (550905634125, 436379709989, [
  (97319,345758325832,0), (4365900,436379709989,1)
])

set_option maxRecDepth 4096 in
private def orb97 : Orbit := (550905634125, 464623671119, [
  (4157039,35281826422,0), (4365900,464623671119,0)
])

set_option maxRecDepth 4096 in
private def orb98 : Orbit := (550905634125, 472407189554, [
  (3447479,502060622752,1), (4365900,472407189554,0)
])

set_option maxRecDepth 4096 in
private def orb99 : Orbit := (550905634125, 475597619489, [
  (1927919,116673922207,0), (4365900,475597619489,1)
])

set_option maxRecDepth 4096 in
private def orb100 : Orbit := (550905634125, 475746011579, [
  (1973279,264983520952,1), (4365900,475746011579,1)
])

set_option maxRecDepth 4096 in
private def orb101 : Orbit := (550905634125, 481317781244, [
  (3646739,64626131797,0), (4270439,458130156172,0), (4365900,481317781244,0)
])

set_option maxRecDepth 4096 in
private def orb102 : Orbit := (550905634125, 486462040364, [
  (2308619,279811406332,1), (4365900,486462040364,1)
])

set_option maxRecDepth 4096 in
private def orb103 : Orbit := (550905634125, 487574981039, [
  (154019,428903980732,1), (4365900,487574981039,1)
])

set_option maxRecDepth 4096 in
private def orb104 : Orbit := (550905634125, 489101299679, [
  (3560879,469812993877,0), (4365900,489101299679,0)
])

set_option maxRecDepth 4096 in
private def orb105 : Orbit := (550905634125, 501195255014, [
  (4139219,62437074157,0), (4365900,501195255014,1)
])

set_option maxRecDepth 4096 in
private def orb106 : Orbit := (550905634125, 501350713394, [
  (3533339,486499774372,1), (4365900,501350713394,0)
])

set_option maxRecDepth 4096 in
private def orb107 : Orbit := (550905634125, 504269091164, [
  (891119,311111998732,1), (4365900,504269091164,0)
])

set_option maxRecDepth 4096 in
private def orb108 : Orbit := (550905634125, 508985839739, [
  (3402119,168518984707,1), (4365900,508985839739,1)
])

set_option maxRecDepth 4096 in
private def orb109 : Orbit := (550905634125, 514706001494, [
  (1378739,6974422297,0), (4365900,514706001494,0)
])

set_option maxRecDepth 4096 in
private def orb110 : Orbit := (550905634125, 522489519929, [
  (669179,42609678877,0), (4365900,522489519929,0)
])

set_option maxRecDepth 4096 in
private def orb111 : Orbit := (550905634125, 525679949864, [
  (3515519,232081031332,1), (4365900,525679949864,1)
])

set_option maxRecDepth 4096 in
private def orb112 : Orbit := (550905634125, 525828341954, [
  (2937179,370125307702,1), (4365900,525828341954,0)
])

set_option maxRecDepth 4096 in
private def orb113 : Orbit := (550905634125, 534583475264, [
  (623819,367493421907,1), (4365900,534583475264,1)
])

set_option maxRecDepth 4096 in
private def orb114 : Orbit := (550905634125, 534738933644, [
  (3760139,398052097747,1), (4365900,534738933644,1)
])

set_option maxRecDepth 4096 in
private def orb115 : Orbit := (550905634125, 536544370739, [
  (154019,453388675582,1), (4365900,536544370739,1)
])

set_option maxRecDepth 4096 in
private def orb116 : Orbit := (550905634125, 537657311414, [
  (2365319,315052223482,1), (4365900,537657311414,1)
])

set_option maxRecDepth 4096 in
private def orb117 : Orbit := (550905634125, 542374059989, [
  (4252619,497527751332,1), (4365900,542374059989,1)
])

set_option maxRecDepth 4096 in
private def orb118 : Orbit := (550905634125, 542522452079, [
  (4297979,286551066952,0), (4365900,542522452079,1)
])

set_option maxRecDepth 4096 in
private def orb119 : Orbit := (550905634125, 548094221744, [
  (1605539,134098515547,1), (4365900,548094221744,1)
])

set_option maxRecDepth 4096 in
private def orb120 : Orbit := (8263584511875, 98065189372, [
  (738839,3995717611961,1), (1079039,5030648749586,0), (3290339,5110904906336,0), (5399460,3929670089572,1), (6249960,7667180645197,0), (7071419,5239448073011,1),
  (8121060,7194975815947,1), (9243839,7233960215711,1), (9584039,5394601088336,1), (11056500,541340473747,1), (11352960,630768762697,0), (15537539,6799083831461,1),
  (17306460,1284016550197,1), (20028060,5627181125947,0), (21491039,6766421442086,1), (23259960,500119205197,0), (24552839,3505781771336,1), (28917000,5016087818122,0),
  (30885419,7264516214261,0), (33057839,2791875260711,0), (34287419,2164517416136,1), (35721000,6891842179372,0), (37038060,7442276764072,1), (39011339,6711361985711,1),
  (48745919,5729383913636,0), (48945060,1922332959697,0), (52147919,2066530248011,1), (53877960,3192433300822,1), (54660539,2221683263336,0), (58684500,2174459942497,1),
  (59535000,6989829347497,1), (60614039,4704024855836,0), (60852060,3228828534697,1), (61702560,5529193957822,1), (62825339,5502853578836,0), (64054919,4875495734261,0),
  (64934460,2557849735822,1), (65488500,98065189372,1)
])

set_option maxRecDepth 4096 in
private def orb121 : Orbit := (8263584511875, 124298790997, [
  (5953500,5088981975997,1), (19488719,6739636801511,0), (33947219,603773654636,0), (34870500,4617710357872,0), (45854219,1257021442136,0), (49256219,4420607155886,1),
  (58684500,2200693544122,1), (65488500,124298790997,1)
])

set_option maxRecDepth 4096 in
private def orb122 : Orbit := (8263584511875, 147836449372, [
  (228539,1929277110836,1), (3630539,5452149107711,1), (3669419,2460034272386,1), (5953500,2956801935622,1), (6249960,890512525822,0), (8733539,6604664847086,0),
  (9584039,748765037711,0), (11795339,1906880043836,0), (14925060,6605497455322,1), (18978419,3761863791761,1), (20028060,3880520970322,1), (20640539,72186972086,1),
  (23702339,4715845530086,0), (24931919,4088487685511,1), (26253839,7627464240086,1), (26832060,3959843915947,1), (27483419,7000106395511,0), (29213460,8029577632072,1),
  (30063960,2066358543322,0), (32785560,3175946570947,1), (33436919,4452440024261,1), (36571500,8164120013122,1), (37038060,6414189174697,1), (38739060,7422057189697,1),
  (39351539,5974747337711,0), (41120460,8258214357697,0), (44114339,6451618222586,1), (47628000,1780955918122,1), (47924460,3307529339572,1), (48478500,6596325323122,0),
  (50067839,3185379285086,0), (53469839,5271106149461,0), (53581500,997058573122,1), (53810039,2713174455836,0), (53877960,2164345711447,1), (57250919,6477508165511,1),
  (58980960,4828663473322,0), (59423339,2004867211961,1), (59831460,3536166065197,1), (60852060,4356458644072,1), (61702560,3063961235947,1), (63165539,1532662382711,0),
  (65376839,5924353936961,1), (65488500,147836449372,1)
])

set_option maxRecDepth 4096 in
private def orb123 : Orbit := (8263584511875, 174070050997, [
  (777719,4814111180261,0), (3329219,5210725908386,1), (17010000,911306839747,0), (28917000,6529237812247,0), (29767500,3081022705372,1), (30545219,7525089498386,0),
  (35721000,4452843059122,0), (40824000,1727866574122,1), (48405719,6708529764011,1), (56910719,5994623253386,0), (62864219,1650525466511,0), (65488500,174070050997,1)
])

set_option maxRecDepth 4096 in
private def orb124 : Orbit := (8263584511875, 209299347022, [
  (3476639,7960274648786,0), (4082400,7801905060022,1), (6538439,7214638959911,1), (9430139,7927612259411,1), (10035900,910140901897,1), (12491939,4666972588661,0),
  (17010000,5976544099522,0), (18785639,6747100186286,0), (21942900,6528071874397,0), (23814000,6055867045147,0), (24398939,6038792942411,1), (27290639,3877475976911,0),
  (27896400,5744174529397,0), (28917000,3690176843272,0), (30352439,2772554004911,1), (30692639,7400347973786,0), (33244139,4563386153786,1), (34870500,3624852064522,1),
  (36305939,6692040729911,1), (39803400,4894952405647,1), (42599639,3382874080661,0), (46777500,4931347639522,1), (47628000,7231713062647,0), (50764439,6664044396161,1),
  (50859900,4260368840647,1), (60119939,5483532323036,1), (63617400,681504176272,1), (65488500,209299347022,1)
])

set_option maxRecDepth 4096 in
private def orb125 : Orbit := (8263584511875, 227341428772, [
  (5007539,7057548420536,1), (7824600,7953396332647,0), (8409539,5550412453661,1), (8675100,5583040075147,1), (12757500,959912161897,1), (14363039,5877036347411,0),
  (14628600,487707332647,0), (14703239,6193394918786,0), (17254739,6949295930036,0), (20316539,5485087674911,1), (23208239,90194161286,0), (23814000,325328596897,1),
  (26610239,5768783856911,0), (30618000,5434659506272,0), (32223539,5060476613036,0), (33339600,4029243552022,1), (35965739,4588271783786,1), (38442600,4537843615147,1),
  (38517239,7140604210661,1), (41068739,710779559411,1), (42525000,3866864816272,1), (43545600,6842875093897,0), (48478500,5238685170022,0), (50084039,3166058029286,0),
  (54432000,1939783843147,0), (56303100,1467579013897,0), (56377739,3090467928161,1), (58589039,4248582934286,0), (61406100,5209755625147,0), (65488500,227341428772,1)
])

set_option maxRecDepth 4096 in
private def orb126 : Orbit := (8263584511875, 279024207997, [
  (10546319,2419219864136,1), (17860500,7268775534247,1), (23814000,6484878189247,0), (25004819,7421231494136,0), (34870500,6568867190497,1), (40313819,1896621634136,0),
  (46777500,5001072500497,1), (48818819,1542001406636,0), (52731000,6372892854247,1), (53581500,1846818897997,0), (54772319,1868625300386,1), (58174319,361489333511,1),
  (64127819,688113227261,0), (65488500,279024207997,1)
])

set_option maxRecDepth 4096 in
private def orb127 : Orbit := (8263584511875, 336468537247, [
  (850500,5511124225372,0), (2721719,7746714796511,1), (26535719,6538206389636,0), (30618000,6621645464122,1), (35040719,6902158728386,0), (48478500,6784957410997,1),
  (50349719,7126129398386,0), (65488500,336468537247,1)
])

set_option maxRecDepth 4096 in
private def orb128 : Orbit := (8263584511875, 629788150372, [
  (4252500,3868030754122,0), (8432219,6411457555886,0), (10983719,7526644850261,1), (11907000,8044150538497,1), (13535219,18961349636,0), (22113000,2594197568497,0),
  (26292719,205603574636,0), (29767500,4255313370997,1), (32246219,5921521715261,1), (34870500,5482486000372,0), (37349219,2044029490886,0), (39973500,961078099747,1),
  (40824000,6135733787872,0), (46704719,863517417761,0), (61163219,835521084011,0), (65488500,629788150372,1)
])

set_option maxRecDepth 4096 in
private def orb129 : Orbit := (8263584511875, 876175637872, [
  (5273219,5359249668386,0), (17180219,4934638606511,1), (18711000,4417711857247,0), (19561500,3484500732247,0), (29087219,6306458960261,0), (30618000,2849917167247,1),
  (37592219,3436834750886,1), (40143719,7785598593386,0), (43375500,7534637014747,1), (49499219,6605086520261,0), (55452719,6931710414011,1), (60385500,5038297255372,0),
  (61236000,4464372413497,1), (65488500,876175637872,1)
])

set_option maxRecDepth 4096 in
private def orb130 : Orbit := (8263584511875, 893623229572, [
  (3334079,1828179238961,1), (7358040,1387451893747,1), (8096879,5897912955086,0), (14050379,8020968264461,1), (18711000,4435159448947,0), (23405879,6840456191336,0),
  (27148079,6368251362086,1), (35312879,5697272563211,1), (35653079,6372917417711,1), (39293100,7504490839072,1), (42525000,6329578032697,0), (45047459,6871012189886,0),
  (50349600,7588479840322,1), (53581500,1024272787072,1), (54135540,6109500186247,1), (54402959,5690500116761,0), (56303100,7163868778447,1), (57153600,1200649689697,0),
  (65420579,5491032904586,1), (65488500,893623229572,1)
])

set_option maxRecDepth 4096 in
private def orb131 : Orbit := (8263584511875, 1307111797372, [
  (13948319,2683629682886,0), (17350319,5847215396636,1), (28917000,7662279558622,1), (29257319,5063318051636,0), (34870500,6878382213622,1), (35721000,5585884805497,0),
  (49669319,3206227912886,0), (59535000,6402444539872,1), (64978319,7741633980386,1), (65488500,1307111797372,1)
])

set_option maxRecDepth 4096 in
private def orb132 : Orbit := (8263584511875, 1499619262522, [
  (9260039,4642086958661,0), (10450739,7006843949411,1), (21167039,7451052444911,0), (23814000,6268328111272,1), (24569039,5943916478036,0), (28917000,1746920210647,1),
  (32489100,3001155962647,1), (34264739,5798335542536,1), (34870500,4555885696897,0), (36476039,5878591699286,1), (36816239,446369740661,1), (37592100,5665473724522,1),
  (39027539,6634492710536,0), (40824000,4490560918147,0), (44981039,8038975453661,1), (50349600,1727322777022,1), (58684500,4653872865022,1), (65488500,1499619262522,1)
])

set_option maxRecDepth 4096 in
private def orb133 : Orbit := (8263584511875, 2293101195997, [
  (11907000,3599596770997,1), (17010000,5904628249747,0), (23814000,3828233496622,1), (38442719,6732625374011,0), (44396219,6699962984636,0), (46947719,270138333386,0),
  (50349719,3433724047136,0), (65488500,2293101195997,1)
])

set_option maxRecDepth 4096 in
private def orb134 : Orbit := (8263584511875, 2437852610497, [
  (1190819,1445569590386,1), (16499819,1669540260386,0), (19051319,7814735518511,1), (29767500,6422664114247,0), (30618000,3333735290497,0), (34360319,2290125658511,0),
  (42865319,1935505431011,1), (47628000,2633826946747,1), (60385500,4444256529247,0), (65488500,2437852610497,1)
])

set_option maxRecDepth 4096 in
private def orb135 : Orbit := (14874452121375, 67202366338, [
  (5613300,775509610213,1), (20486639,3939247104269,1), (51921119,2947616962844,1), (59779739,13855548518519,0), (76340880,3750400034488,0), (95426100,12108425512213,0),
  (99072839,8897397811394,1), (101039400,12816732756088,1), (112266000,14233347243838,1), (117879300,67202366338,0)
])

set_option maxRecDepth 4096 in
private def orb136 : Orbit := (14874452121375, 251705019673, [
  (5613300,960012263548,0), (6565979,4888617298349,0), (14424599,922096732649,0), (33679800,4501548482923,1), (35925120,10734652229023,0), (41538420,11442959472898,0),
  (47151720,12151266716773,0), (52765020,12859573960648,0), (53717699,10838398146899,0), (85152179,9846768005474,1), (93010799,5880247439774,1), (117879300,251705019673,0)
])

set_option maxRecDepth 4096 in
private def orb137 : Orbit := (14874452121375, 458741018458, [
  (27046019,11303162172779,1), (66985380,7919577320608,0), (71578199,13616965836104,0), (83825280,10044499052233,0), (89438580,10752806296108,1), (101039400,13208271408208,1),
  (110871299,8658815128979,0), (117879300,458741018458,1)
])

set_option maxRecDepth 4096 in
private def orb138 : Orbit := (14874452121375, 762150174508, [
  (10711559,1680200122154,1), (40041540,7798002130333,1), (45654840,8506309374208,0), (50004659,11596501536404,1), (60482819,11265958155929,0), (62494740,10631231105833,0),
  (117879300,762150174508,1)
])

set_option maxRecDepth 4096 in
private def orb139 : Orbit := (14874452121375, 980729550523, [
  (20139959,10748249952224,1), (93180780,6788848950298,0), (98726159,831948537974,1), (98794080,7497156194173,0), (101039400,13730259940273,1), (106584779,11739880093649,0),
  (117879300,980729550523,0)
])

set_option maxRecDepth 4096 in
private def orb140 : Orbit := (14874452121375, 1115945028613, [
  (67434239,6102803776469,1), (101039400,13865475418363,0), (106652700,14573782662238,1), (106727339,1144653069344,0), (114511320,6640741530838,1), (114585959,12052584625019,1),
  (117879300,1115945028613,0)
])

set_option maxRecDepth 4096 in
private def orb141 : Orbit := (14874452121375, 1478217587338, [
  (5613300,2186524831213,1), (6198239,1685542237394,0), (37632719,693912095969,1), (45491339,11601843651644,1), (81954180,5869722499363,0), (98794080,7994644230988,0),
  (117879300,1478217587338,1)
])

set_option maxRecDepth 4096 in
private def orb142 : Orbit := (14874452121375, 1494742238173, [
  (13471920,9144460472023,0), (24698520,10561074959773,0), (30311820,11269382203648,1), (57595979,4437876324974,0), (65454599,471355759274,0), (101039400,14244272627923,0),
  (104747699,10387657173524,1), (117879300,1494742238173,0)
])

set_option maxRecDepth 4096 in
private def orb143 : Orbit := (14874452121375, 1578407726233, [
  (11600820,4033872838333,1), (17214120,4742180082208,0), (28951139,9950939252654,0), (73483319,12264742915979,0), (101039400,14327938115983,1), (107537339,34637838404,0),
  (117879300,1578407726233,0)
])

set_option maxRecDepth 4096 in
private def orb144 : Orbit := (14874452121375, 1839097143298, [
  (10138079,1733430484724,1), (16839900,3964018874923,1), (117879300,1839097143298,0)
])

set_option maxRecDepth 4096 in
private def orb145 : Orbit := (14874452121375, 1897889444173, [
  (30311820,11672529409648,0), (41538420,13089143897398,1), (42286979,3085653404849,1), (50145599,13993584960524,1), (89438699,9035434253399,1), (117879300,1897889444173,0)
])

set_option maxRecDepth 4096 in
private def orb146 : Orbit := (14874452121375, 2054942062588, [
  (5613300,2763249306463,1), (7218839,5742210997769,1), (85805039,10700361704894,0), (117879300,2054942062588,0)
])

set_option maxRecDepth 4096 in
private def orb147 : Orbit := (14874452121375, 2352341931508, [
  (28814940,7971579399583,0), (94400759,12047242509779,1), (104878919,11716699129304,0), (117879300,2352341931508,1)
])

set_option maxRecDepth 4096 in
private def orb148 : Orbit := (14874452121375, 2581911868258, [
  (11226600,3998526356008,1), (16839900,4706833599883,1), (22453200,5415140843758,1), (23469059,10244278616279,0), (33947219,9913735235804,1), (56881440,11742685555708,1),
  (62494740,12450992799583,1), (62762159,5286127909154,0), (68108040,13159300043458,1), (73240319,4955584528679,1), (73721340,13867607287333,0), (102055259,327977202029,0),
  (112533419,14871885942929,1), (117879300,2581911868258,0)
])

set_option maxRecDepth 4096 in
private def orb149 : Orbit := (14874452121375, 2936826575713, [
  (10076519,243171122594,0), (96521339,1234801264019,1), (115633980,11578174950988,0), (117879300,2936826575713,1)
])

set_option maxRecDepth 4096 in
private def orb150 : Orbit := (14874452121375, 2940264940258, [
  (11226600,4356879428008,1), (22958759,778718175404,1), (28814940,8559502408333,1), (33436919,448174794929,1), (40041540,9976116896083,1), (62251859,10695019589654,1),
  (62494740,12809345871583,0), (72730019,10364476209179,1), (117879300,2940264940258,0)
])

set_option maxRecDepth 4096 in
private def orb151 : Orbit := (14874452121375, 2990658341008, [
  (28066500,6532194560383,0), (45654840,10734817540708,1), (60993119,5857066475429,1), (89808059,1229459148779,1), (100286219,898915768304,0), (117879300,2990658341008,1)
])

set_option maxRecDepth 4096 in
private def orb152 : Orbit := (14874452121375, 3524749584463, [
  (5613300,4233056828338,1), (8981280,13582712447488,0), (25079339,4840729051019,1), (28066500,7066285803838,1), (56513819,3849098909594,1), (64372439,14757030465269,1),
  (93180780,9332868984238,0), (103665539,9798879758144,1), (110020680,11457790715863,1), (117879300,3524749584463,1)
])

set_option maxRecDepth 4096 in
private def orb153 : Orbit := (14874452121375, 3566147422483, [
  (15683339,11753903146154,1), (20922419,4151405395229,0), (22453200,6399376397983,0), (28066500,7107683641858,0), (28440720,8146534266208,1), (60215519,14067706809479,1),
  (99508619,9109556102354,0), (117879300,3566147422483,1)
])

set_option maxRecDepth 4096 in
private def orb154 : Orbit := (14874452121375, 3675656637298, [
  (7858620,10617067627273,0), (71374079,12100472872349,0), (79232699,8133952306649,1), (117879300,3675656637298,0)
])

set_option maxRecDepth 4096 in
private def orb155 : Orbit := (14874452121375, 3685340702458, [
  (777719,14751688350029,0), (11255879,14421144969554,1), (22453200,6518569677958,1), (60997860,9399019136383,1), (72224460,10815633624133,1), (79363919,4835386935779,0),
  (89842079,4504843555304,0), (117879300,3685340702458,0)
])

set_option maxRecDepth 4096 in
private def orb156 : Orbit := (14874452121375, 3851896668958, [
  (114307319,8598716332529,0), (117879300,3851896668958,1)
])

set_option maxRecDepth 4096 in
private def orb157 : Orbit := (14874452121375, 4211671776958, [
  (11226600,5628286264708,1), (13535219,8441314722779,1), (92121419,13399465429904,0), (117879300,4211671776958,1)
])

set_option maxRecDepth 4096 in
private def orb158 : Orbit := (14874452121375, 4323491800273, [
  (1258859,12551213845724,0), (3367980,13673147419423,1), (9117479,8584693280024,0), (11226600,5740106288023,1), (48410579,3626542572899,1), (79845059,2634912431474,0),
  (98794080,10839918443923,0), (117879300,4323491800273,0)
])

set_option maxRecDepth 4096 in
private def orb159 : Orbit := (14874452121375, 4381164247798, [
  (32795399,4528024519649,0), (103522979,13452695792474,1), (114511320,9905960750023,1), (117879300,4381164247798,0)
])

set_option maxRecDepth 4096 in
private def orb160 : Orbit := (14874452121375, 4431557648548, [
  (11226600,5848172136298,1), (13199879,3987135351599,1), (13471920,12081275882398,1), (60351599,9936916200149,0), (91786079,8945286058724,0), (117879300,4431557648548,0)
])

set_option maxRecDepth 4096 in
private def orb161 : Orbit := (14874452121375, 4583011000213, [
  (6504419,3398357936219,0), (8981280,14640973863238,1), (45797519,13314659350469,1), (53656139,9348138784769,0), (85090619,8356508643344,0), (98794080,11099437643863,1),
  (104407380,11807744887738,0), (117879300,4583011000213,1)
])

set_option maxRecDepth 4096 in
private def orb162 : Orbit := (14874452121375, 5035954944358, [
  (22827420,8908034544208,0), (28066500,8577491163733,1), (33543839,10852421199404,1), (38782919,3249923448479,0), (50893920,12449570763583,0), (72836939,5894270492279,1),
  (78076019,13166224862729,0), (117879300,5035954944358,0)
])

set_option maxRecDepth 4096 in
private def orb163 : Orbit := (14874452121375, 5156339179483, [
  (11226600,6572953667233,0), (26025419,9560297075729,0), (104611619,14518447782854,0), (117879300,5156339179483,1)
])

set_option maxRecDepth 4096 in
private def orb164 : Orbit := (14874452121375, 5734507021273, [
  (26263559,5339358271724,1), (93180780,11542626421048,1), (98794080,12250933664923,0), (104849759,10297508978849,0), (112708379,6330988413149,1), (117879300,5734507021273,1)
])

set_option maxRecDepth 4096 in
private def orb165 : Orbit := (14874452121375, 5747061821608, [
  (17214120,8910834177583,1), (22827420,9619141421458,1), (68754539,14458348986404,0), (108047639,9500198279279,1), (113286719,1897700528354,0), (117879300,5747061821608,0)
])

set_option maxRecDepth 4096 in
private def orb166 : Orbit := (14874452121375, 6035424059233, [
  (29971739,14007608013029,0), (35210819,6405110262104,0), (39667320,12032425390708,1), (117879300,6035424059233,1)
])

set_option maxRecDepth 4096 in
private def orb167 : Orbit := (14874452121375, 6360778193338, [
  (74884619,7455026696594,1), (82743239,3488506130894,0), (93180780,12168897593113,0), (98794080,12877204836988,0), (114177719,2496875989469,0), (117879300,6360778193338,0)
])

set_option maxRecDepth 4096 in
private def orb168 : Orbit := (14874452121375, 6401652840613, [
  (10790939,6553544749844,0), (13471920,14051371074463,0), (19085220,14759678318338,1), (57942659,12503325598394,0), (97235759,7545174891269,0), (117879300,6401652840613,1)
])

set_option maxRecDepth 4096 in
private def orb169 : Orbit := (14874452121375, 6408371960713, [
  (5613300,7116679204588,0), (30182339,10249620731519,0), (108768539,333319317269,1), (117879300,6408371960713,0)
])

set_option maxRecDepth 4096 in
private def orb170 : Orbit := (14874452121375, 6802523603983, [
  (5613300,7510830847858,0), (11226600,8219138091733,0), (17214239,5443529518904,1), (22453319,12715483889354,1), (28440720,11382910447708,1), (39667320,12799524935458,1),
  (61746419,7757333182229,1), (95800439,10401680226029,0), (101039519,2799182475104,1), (117879300,6802523603983,0)
])

set_option maxRecDepth 4096 in
private def orb171 : Orbit := (14874452121375, 6974744606398, [
  (11226600,8391359094148,0), (44328179,12190621067024,1), (83621279,7232470359899,0), (117879300,6974744606398,0)
])

set_option maxRecDepth 4096 in
private def orb172 : Orbit := (14874452121375, 12024026490583, [
  (5613300,12732333734458,0), (25004819,13106126066279,0), (103591019,3189824652029,1), (117879300,12024026490583,1)
])

set_option maxRecDepth 4096 in
private def orb173 : Orbit := (14874452121375, 12226648845133, [
  (3329219,2251138688429,0), (5613300,12934956089008,0), (81915419,7209289395554,0), (117879300,12226648845133,0)
])

set_option maxRecDepth 4096 in
private def orb174 : Orbit := (14874452121375, 12457259830738, [
  (11226600,13873874318488,0), (21507239,11962436430344,0), (100093439,2046135016094,0), (117879300,12457259830738,0)
])

set_option maxRecDepth 4096 in
private def orb175 : Orbit := (14874452121375, 13100507742583, [
  (41091419,8892055696154,1), (117879300,13100507742583,1)
])

set_option maxRecDepth 4096 in
private def orb176 : Orbit := (14874452121375, 14508723330208, [
  (103858319,3032423042279,1), (117879300,14508723330208,1)
])

set_option maxRecDepth 4096 in
private def orb177 : Orbit := (24350029028325, 72482174827, [
  (249480,17465360052202,1), (356400,14483723844652,0), (498960,10508208901252,0), (589799,24313719625226,1), (605880,7526572693702,1), (839279,20835144049751,0),
  (855360,569421542752,0), (997920,20943935627677,1), (1104840,17962299420127,1), (1247400,13986784476727,1), (1496880,7029633325777,1), (1603800,4047997118227,0),
  (1746360,72482174827,0)
])

set_option maxRecDepth 4096 in
private def orb178 : Orbit := (24350029028325, 127479417127, [
  (106920,21495872237902,0), (226919,16311620870576,1), (249480,17520357294502,0), (356400,14538721086952,1), (498960,10563206143552,0), (997920,20998932869977,1),
  (1104840,18017296662427,1), (1496880,7084630568077,0), (1603800,4102994360527,0), (1723799,19790196446051,1), (1746360,127479417127,0)
])

set_option maxRecDepth 4096 in
private def orb179 : Orbit := (24350029028325, 622454597827, [
  (106920,21990847418602,1), (498960,11058181324252,1), (748440,4101030173302,1), (997920,21493908050677,1), (1247400,14536756899727,0), (1354320,11555120692177,0),
  (1451639,252426118976,1), (1701119,21123879571826,1), (1746360,622454597827,0)
])

set_option maxRecDepth 4096 in
private def orb180 : Orbit := (24350029028325, 693165337927, [
  (142560,21067679422852,1), (498960,11128892064352,1), (748440,4171740913402,0), (1140480,17589103847377,1), (1412759,16517860529201,1), (1639440,3674801545477,1),
  (1662239,13039284953726,0), (1746360,693165337927,1)
])

set_option maxRecDepth 4096 in
private def orb181 : Orbit := (24350029028325, 1036898102302, [
  (142560,21411412187227,0), (249480,18429775979677,1), (498960,11472624828727,0), (641520,7497109885327,0), (641639,12860543916251,1), (748440,4515473677777,1),
  (891119,9381968340776,0), (997920,21908351555152,0), (1140480,17932836611752,0), (1247400,14951200404202,1), (1389960,10975685460802,1), (1496880,7994049253252,0),
  (1639440,4018534309852,0), (1746360,1036898102302,0)
])

set_option maxRecDepth 4096 in
private def orb182 : Orbit := (24350029028325, 1158677710252, [
  (249480,18551555587627,1), (605880,8612768229127,1), (1104840,19048494955552,0), (1156799,19405215749951,1), (1354320,12091343804602,0), (1406279,15926640174476,1),
  (1496880,8115828861202,1), (1746360,1158677710252,0)
])

set_option maxRecDepth 4096 in
private def orb183 : Orbit := (24350029028325, 1916853979102, [
  (142560,22291368064027,1), (249480,19309731856477,1), (392040,15334216913077,0), (498960,12352580705527,0), (641520,8377065762127,1), (1247400,15831156281002,1),
  (1322039,10358169391601,1), (1389960,11855641337602,0), (1571519,6879593816126,0), (1639440,4898490186652,1), (1746360,1916853979102,1)
])

set_option maxRecDepth 4096 in
private def orb184 : Orbit := (24350029028325, 2079881518777, [
  (68159,12186827698076,0), (106920,23448274339552,0), (249480,19472759396152,0), (317639,8708252122601,1), (356400,16491123188602,1), (605880,9533972037652,1),
  (855360,2576820886702,0), (1104840,19969698764077,0), (1247400,15994183820677,1), (1603800,6055396462177,0), (1746360,2079881518777,1)
])

set_option maxRecDepth 4096 in
private def orb185 : Orbit := (24350029028325, 2863592221552, [
  (106920,24231985042327,1), (249480,20256470098927,1), (356400,17274833891377,1), (498960,13299318947977,0), (605880,10317682740427,1), (1247400,16777894523452,1),
  (1354320,13796258315902,0), (1383599,18923989879826,0), (1496880,9820743372502,0), (1603800,6839107164952,1), (1633079,15445414304351,1), (1746360,2863592221552,1)
])

set_option maxRecDepth 4096 in
private def orb186 : Orbit := (24350029028325, 3401779521202, [
  (249480,20794657398577,1), (392040,16819142455177,1), (498960,13837506247627,0), (505559,5738401038401,1), (641520,9861991304227,1), (748440,6880355096677,1),
  (755039,2259825462926,0), (997920,24273232974052,1), (1140480,20297718030652,1), (1389960,13340566879702,1), (1746360,3401779521202,1)
])

set_option maxRecDepth 4096 in
private def orb187 : Orbit := (24350029028325, 8516523055102, [
  (641520,14976734838127,0), (748440,11995098630577,0), (1185959,15940389485051,1), (1247400,22430825357002,0), (1435439,12461813909576,0), (1496880,15473674206052,1),
  (1639440,11498159262652,0), (1746360,8516523055102,1)
])

set_option maxRecDepth 4096 in
private def orb188 : Orbit := (193367877577875, 473000592752, [
  (11668979,39834061599676,0), (55452719,61933247608576,0), (60623640,17047390099427,0), (67359600,83344948126127,0), (112708379,150329991644176,1), (117879300,473000592752,0)
])

set_option maxRecDepth 4096 in
private def orb189 : Orbit := (193367877577875, 1600374735647, [
  (6735960,67897932762347,0), (26712299,13453894871761,1), (53656139,146049010925161,1), (74095560,150769880295722,1), (94071899,151573807427386,0), (107775360,95521915273472,0),
  (110911799,41077877382886,1), (117879300,1600374735647,0)
])

set_option maxRecDepth 4096 in
private def orb190 : Orbit := (193367877577875, 2473860348647, [
  (6735960,68771418375347,1), (16839900,168217755415397,1), (37428599,20769336880636,0), (40415760,13523453353097,0), (54268499,103641284414011,1), (64372439,153364452934036,0),
  (74095560,151643365908722,1), (81212339,42868522889536,1), (84199500,57721825370897,1), (104788199,158889249436261,0), (114892139,15244540378411,0), (117879300,2473860348647,0)
])

set_option maxRecDepth 4096 in
private def orb191 : Orbit := (193367877577875, 3180805993052, [
  (16839900,168924701059802,0), (49941479,36929721936451,0), (83621279,9305739425326,0), (117879300,3180805993052,0)
])

set_option maxRecDepth 4096 in
private def orb192 : Orbit := (193367877577875, 7221092898707, [
  (30068939,22733708970316,0), (33757679,160590535978216,0), (43861619,16945826920366,1), (56721060,102019585262282,1), (67116719,11684115965866,1), (67359600,90093040432082,1),
  (67437479,132966553467091,1), (73560960,74395602751157,0), (75218220,38528273077982,1), (77541419,182689721987116,0), (84199500,62469057920957,1), (92058120,10904290566857,0),
  (94891500,155425951450457,1), (100796519,177428011032616,0), (111731400,127801968939332,1), (114268439,50357691481441,1), (117636419,66932080988116,0), (117879300,7221092898707,1)
])

set_option maxRecDepth 4096 in
private def orb193 : Orbit := (193367877577875, 7355581953407, [
  (9185519,180134776569091,0), (22336679,125149897094566,0), (27478440,161172932189957,0), (35337060,109608164835857,0), (93064259,86476321578991,0), (93385019,14390881502341,1),
  (101039400,34979564464532,0), (117879300,7355581953407,0)
])

set_option maxRecDepth 4096 in
private def orb194 : Orbit := (193367877577875, 8010696163157, [
  (10638540,189452028910832,0), (14696759,173190565945741,1), (21330540,89041044862457,0), (21432719,12971467381216,1), (34583879,151354465484566,0), (35337060,110263279045607,0),
  (38272619,95843414914591,1), (50519700,118506626207657,1), (52176960,82639296534482,0), (54791759,57432924946741,1), (65216459,35070653390116,0), (68263679,123730482973441,0),
  (84199500,63258661185407,1), (88792319,151091379936841,0), (105530040,144289009884707,0), (117879300,8010696163157,1)
])

set_option maxRecDepth 4096 in
private def orb195 : Orbit := (193367877577875, 10335230865647, [
  (9260039,112310629123036,0), (16839900,176079125932397,0), (26099939,1814699078536,1), (32835899,34963478091886,1), (33679800,148455143421272,1), (42939839,84686646611911,1),
  (50519700,120831160910147,1), (57255660,187128718936847,0), (76619639,57062664100786,0), (84199500,65583195887897,0), (93459539,139934611634161,1), (117879300,10335230865647,1)
])

set_option maxRecDepth 4096 in
private def orb196 : Orbit := (193367877577875, 13772234996207, [
  (4670579,156004736509966,0), (6201360,191442674893157,0), (10692000,106729128525707,0), (17821739,101019857035441,0), (23041260,163818692382032,0), (33679800,151892147551832,0),
  (38029619,7098316497616,1), (38350379,128380753998841,0), (54869519,89970264030991,1), (55190279,17884823954341,1), (56721060,108570727359782,1), (75218220,45079415175482,0),
  (84199500,69020200018457,1), (105389219,145218229053241,1), (115813919,122855957496616,1), (117879300,13772234996207,0)
])

set_option maxRecDepth 4096 in
private def orb197 : Orbit := (193367877577875, 15082463415707, [
  (5589119,58763950642741,0), (12004319,163998169732741,1), (22429019,141635898176116,1), (23041260,165128920801532,1), (24698520,129261591128357,0), (29164979,174784677189466,0),
  (33679800,153202375971332,0), (41538420,101637608617232,1), (44371800,52791391922957,0), (56721060,109880955779282,1), (59156039,9303867670441,0), (79363919,108750204710491,1),
  (92835839,175047762737191,0), (96524579,119536712167216,0), (111731400,135663339456332,1), (117879300,15082463415707,0)
])

set_option maxRecDepth 4096 in
private def orb198 : Orbit := (193367877577875, 15955533083177, [
  (26059439,154697419709176,1), (36163379,11052710651326,0), (40415760,27005126087627,1), (117879300,15955533083177,0)
])

set_option maxRecDepth 4096 in
private def orb199 : Orbit := (193367877577875, 20690795645207, [
  (50519700,131186725689707,0), (75116279,52169134264591,0), (79708860,160652307034907,0), (85220219,101892302784616,1), (102060119,184764250317991,1), (117879300,20690795645207,1)
])

set_option maxRecDepth 4096 in
private def orb200 : Orbit := (193367877577875, 23816903600177, [
  (21466739,168891560920426,0), (23575860,62490479115752,1), (31570679,25246851862576,1), (88826339,113643595898176,1), (101039400,51440886111302,0), (107775360,117738444138002,1),
  (115770179,52870834373701,1), (117879300,23816903600177,0)
])

set_option maxRecDepth 4096 in
private def orb201 : Orbit := (193367877577875, 26131640474627, [
  (10103940,125577977514677,1), (26943840,97953995003552,1), (35551019,58985233664701,1), (42286979,92134012678051,0), (69230819,31361251153576,1), (117879300,26131640474627,0)
])

set_option maxRecDepth 4096 in
private def orb202 : Orbit := (193367877577875, 31189699876022, [
  (6198239,38501094824536,0), (6735960,97487257902722,1), (40415760,42239292880472,1), (63453899,126897838860136,1), (67359600,114061647409397,0), (107237639,148997024869036,0),
  (113973599,182145803882386,1), (117879300,31189699876022,1)
])

set_option maxRecDepth 4096 in
private def orb203 : Orbit := (193367877577875, 31787459818802, [
  (952679,141092881286701,0), (7688639,174241660300051,1), (23575860,70461035334377,1), (50519700,142283389863302,0), (67359600,114659407352177,0), (68312279,85844916264451,1),
  (74095560,180956965378877,0), (85152179,168716863797826,1), (90935460,153332982867752,1), (91888139,8497765233301,1), (101039400,59411442329927,1), (101992079,58220933753326,1),
  (108728039,91369712766676,0), (117879300,31787459818802,1)
])

set_option maxRecDepth 4096 in
private def orb204 : Orbit := (193367877577875, 32333388326927, [
  (5545379,185749833251326,1), (12281339,25530734686801,0), (23575860,71006963842502,0), (29121239,108402682220176,1), (72904979,130501868229076,1), (84199500,87581353349177,0),
  (90935460,153878911375877,1), (117879300,32333388326927,0)
])

set_option maxRecDepth 4096 in
private def orb205 : Orbit := (193367877577875, 33971589796832, [
  (2512739,43042249472566,0), (5880719,59616638979241,0), (6201479,180899076480466,0), (10692000,126928483326332,0), (19352639,125914197005941,0), (22720619,142488586512616,0),
  (23041260,184018047182657,1), (24698520,148150717509482,1), (27531900,99304500815207,1), (33679800,172091502352457,0), (39560519,31992656468116,0), (39881160,156394064671532,0),
  (50519700,144467519841332,1), (53032439,98290214494816,0), (58378320,92902752487232,1), (75218220,65278769976107,0), (83665019,175374279978241,0), (90400860,73522117138157,1),
  (90400979,15155181413716,1), (92058120,37654787464982,0), (101039400,61595572307957,1), (103552139,153538179517066,1), (106920119,170112569023741,1), (107240879,98027128947091,1),
  (117344819,147750297467116,0), (117879300,33971589796832,0)
])

set_option maxRecDepth 4096 in
private def orb206 : Orbit := (193367877577875, 34050365258597, [
  (4667339,151246250322511,1), (88866839,178870232833636,0), (101039400,61674347769722,1), (117879300,34050365258597,1)
])

set_option maxRecDepth 4096 in
private def orb207 : Orbit := (193367877577875, 37832950800332, [
  (13559519,142161029407741,1), (30720179,152947536864466,1), (90347400,165867917359832,1), (108183719,147422740362241,0), (113388660,122546497167782,0), (117879300,37832950800332,1)
])

set_option maxRecDepth 4096 in
private def orb208 : Orbit := (193367877577875, 43492167033002, [
  (26943840,115314521561927,1), (73823519,84425502143326,1), (80559479,117574281156676,1), (101039400,71116149544127,0), (114239279,89950298645551,1), (117879300,43492167033002,1)
])

set_option maxRecDepth 4096 in
private def orb209 : Orbit := (193367877577875, 45929769595397, [
  (90935460,167475292644347,0), (96521339,145284711013786,1), (103257299,178433490027136,0), (117879300,45929769595397,0)
])

set_option maxRecDepth 4096 in
private def orb210 : Orbit := (193367877577875, 46584883805147, [
  (24569039,143865296892661,0), (41408939,33369366848161,1), (50519700,157080813849647,1), (117879300,46584883805147,0)
])

set_option maxRecDepth 4096 in
private def orb211 : Orbit := (193367877577875, 47532037993127, [
  (10138079,174678403106551,1), (77497679,119430438084301,1), (84199500,102780003015377,1), (117879300,47532037993127,1)
])

set_option maxRecDepth 4096 in
private def orb212 : Orbit := (193367877577875, 50130657691802, [
  (7076279,116962841227576,1), (23575860,88804233207377,1), (33679800,188250570247427,1), (47492039,122487637729801,0), (50519700,160626587736302,1), (74435879,61714876205326,1),
  (91275779,144586823738701,1), (98011739,177735602752051,0), (107775360,144052198229627,0), (117879300,50130657691802,0)
])

set_option maxRecDepth 4096 in
private def orb213 : Orbit := (193367877577875, 57525291107972, [
  (33754439,57346546925011,1), (43783740,101723663125772,0), (43858379,107069715445036,0), (67359600,140397238641347,0), (67434239,29722564413886,1), (84199500,112773256130222,0),
  (84274139,112594511947261,0), (117879300,57525291107972,1)
])

set_option maxRecDepth 4096 in
private def orb214 : Orbit := (193367877577875, 59779276826957, [
  (2843219,175681039806616,0), (22987800,104942295853082,0), (36523019,148057057295491,1), (39827700,77318313341957,1), (114307319,70446820716616,1), (117879300,59779276826957,0)
])

set_option maxRecDepth 4096 in
private def orb215 : Orbit := (193367877577875, 61307876649707, [
  (67359600,144179824183082,1), (86751119,191642949520366,0), (93166319,103509291032491,0), (103591019,81147019475866,0), (107187300,161718860698082,1), (117879300,61307876649707,1)
])

set_option maxRecDepth 4096 in
private def orb216 : Orbit := (193367877577875, 64272967468397, [
  (67359600,147144915001772,0), (68965139,148778653465786,0), (85805039,38282723421286,1), (117879300,64272967468397,1)
])

set_option maxRecDepth 4096 in
private def orb217 : Orbit := (193367877577875, 67244112605357, [
  (65075519,156486193460941,0), (67359600,150116060138732,1), (81915419,45990263416441,1), (117879300,67244112605357,1)
])

set_option maxRecDepth 4096 in
private def orb218 : Orbit := (193367877577875, 72571080791897, [
  (6735960,138868638818597,0), (17526899,19022365654636,1), (50519700,183067010836397,0), (78150539,123993499196911,0), (94990439,13497569152411,0), (117879300,72571080791897,0)
])

set_option maxRecDepth 4096 in
private def orb219 : Orbit := (193367877577875, 99780157636847, [
  (25487579,72567033731536,0), (60623640,116354547143522,0), (67359600,182652105170222,1), (82743239,160963777767136,0), (99583139,50467847722636,0), (117879300,99780157636847,1)
])

set_option maxRecDepth 4096 in
private def orb220 : Orbit := (193367877577875, 102212237366927, [
  (23575860,140885812882502,1), (71374079,95999186515576,1), (94949939,18652035484426,1), (117879300,102212237366927,0)
])

set_option maxRecDepth 4096 in
private def orb221 : Orbit := (223116781820625, 3237568377014, [
  (196465500,201563596662014,0), (235515719,72625863250657,0), (307615439,97400876625307,1), (575040179,48563654308732,0), (589396500,151982089590764,1), (681080400,80915262788639,1),
  (740712719,168247341173782,0), (785862000,127191336055139,1), (964371539,154773763379182,0), (981211439,150523919915932,1), (1015764419,173205491880907,1), (1060913700,137107637469389,0),
  (1149610439,108025485283432,1), (1161710219,62001254592532,0), (1216970039,91026111430432,1), (1307388719,32319808182532,1), (1436761919,66959405299657,0), (1469568539,27278459481682,1),
  (1475787719,212938155370657,0), (1571213819,114483448472032,1), (1686473579,214307549375482,1), (1739612819,71985013839532,0), (1768189500,3237568377014,1)
])

set_option maxRecDepth 4096 in
private def orb222 : Orbit := (223116781820625, 8600732712389, [
  (13195019,125583728172157,1), (104781600,54876805978889,0), (316045919,130609336712032,0), (379833300,64793107393139,1), (431305679,7316655794857,1), (498665279,213434063762482,1),
  (667064279,170935629129982,0), (852303179,124187351034232,1), (1087109100,154039820121389,0), (1104901679,60439699085482,1), (1172261279,43440325232482,1), (1308994139,213398086251682,0),
  (1506332819,120625577465032,1), (1525899179,177310394324857,0), (1663237919,13738641472657,1), (1676505600,79667559514514,0), (1746831539,102902156207182,0), (1768189500,8600732712389,0)
])

set_option maxRecDepth 4096 in
private def orb223 : Orbit := (223116781820625, 10364501738639, [
  (307302779,28028343503107,0), (379833300,66556876419389,1), (492541679,204396847227982,1), (495428519,216417833024032,0), (629274539,151237826426557,0), (980898779,81151386793732,1),
  (1087109100,155803589147639,1), (1117631639,27992365992307,0), (1169024519,46424094494032,1), (1302870539,204360869717182,0), (1370230139,187361495864182,0), (1768189500,10364501738639,1)
])

set_option maxRecDepth 4096 in
private def orb224 : Orbit := (223116781820625, 12644336517014, [
  (91683900,164694291535514,0), (115770179,36889183134982,0), (135496919,44660325467782,0), (174522719,190639075538782,0), (196465500,210970364802014,0), (269342939,202597100690932,0),
  (449841719,114074435367532,1), (471517200,220886666216264,0), (521941439,138849448742182,1), (859345319,166556629247032,0), (942938939,32603362160932,1), (1010298539,15603988307932,1),
  (1041964679,26264574476857,1), (1111943819,102808977298282,0), (1178793000,87016597123889,1), (1195537439,191972492032807,0), (1227203579,202633078201732,1), (1269116219,137516032248157,1),
  (1363936439,149474057400307,1), (1375258500,62225843588264,1), (1376036219,103449826709407,0), (1482688919,150906412049032,1), (1648201079,96386991620482,1), (1768189500,12644336517014,0)
])

set_option maxRecDepth 4096 in
private def orb225 : Orbit := (223116781820625, 16367848905764, [
  (261030719,157706721516907,1), (316290539,186731578354807,0), (392931000,189903123655139,1), (484614900,118836296853014,0), (568889039,122983926406057,0), (864448200,175028671533764,1),
  (1021552679,27398425993732,0), (1080305219,181148318397532,0), (1206791579,203766929718607,0), (1427723939,129358691600932,0), (1459390079,140019277769857,1), (1663482539,69860883115432,1),
  (1695148679,80521469284357,0), (1753901219,11154579867532,0), (1768189500,16367848905764,1)
])

set_option maxRecDepth 4096 in
private def orb226 : Orbit := (223116781820625, 24010848019514, [
  (99775919,68471207322157,0), (150028319,137244467810782,1), (245721719,180383751854407,0), (275051700,33927149433764,1), (332647679,220069194861232,0), (486220439,162660330596557,1),
  (585246179,156321542912482,0), (812397719,44456218863157,1), (823624319,190367511101407,0), (938884079,67074830184232,0), (982327500,123173862162014,1), (1087716719,191008360512532,1),
  (1159816439,215783373887182,1), (1178793000,98383108626389,1), (1191482579,3327178235482,1), (1340315219,127260708563782,1), (1571724000,48801601555139,1), (1612480079,120197873474857,1),
  (1663407900,200851556573639,1), (1749818819,179742902443282,0), (1768189500,24010848019514,0)
])

set_option maxRecDepth 4096 in
private def orb227 : Orbit := (223116781820625, 25186694037014, [
  (117273539,222846848892307,0), (218918819,86935056062032,1), (230412719,151323557421907,1), (285672539,180348414259807,1), (302512439,176098570796557,0), (334178579,186759156965482,0),
  (337065419,198780142761532,1), (392931000,198721968786389,0), (484614900,127655141984264,1), (589396500,173931215250764,1), (639916319,203805751301407,0), (755176079,80513070384232,1),
  (758062919,92534056180282,1), (864448200,183847516665014,1), (904008719,204446600712532,0), (1049687219,174765154302532,0), (1211867039,169723805601682,1), (1313512319,33812012771407,1),
  (1325006219,98200514131282,1), (1431658919,145657099470907,1), (1470684719,68519067721282,1), (1496131679,116636739821857,0), (1571724000,49977447572639,0), (1577604719,34452862182532,1),
  (1684257419,81909447522157,0), (1768189500,25186694037014,0)
])

set_option maxRecDepth 4096 in
private def orb228 : Orbit := (223116781820625, 40982225538764, [
  (131414519,126588796553782,0), (150980879,183273613413607,1), (371913239,108865375295932,0), (552412019,20342709972532,1), (903741300,105438184731389,1), (1281267839,102490610101057,1),
  (1296672300,55856677660139,0), (1371686519,43784306853157,0), (1388356200,207906632678639,0), (1466506739,55742332005307,0), (1498172879,66402918174232,0), (1768189500,40982225538764,0)
])

set_option maxRecDepth 4096 in
private def orb229 : Orbit := (223116781820625, 41060615273264, [
  (85220219,177410807841907,0), (349045319,36457666310782,0), (464305079,136281767214232,1), (484614900,143529063220514,0), (589396500,189805136487014,1), (700063679,76783958728732,0),
  (758816219,7417069311907,1), (864448200,199721437901264,0), (1089395039,182994067799182,1), (1274633939,136245789703432,0), (1762991039,13000329269182,0), (1768189500,41060615273264,1)
])

set_option maxRecDepth 4096 in
private def orb230 : Orbit := (223116781820625, 41648538282014, [
  (3986939,217337170410307,1), (275051700,51564839696264,0), (341390819,21927569094532,1), (437084219,65066853138157,1), (498563219,56634624044407,0), (524010179,104752296144982,0),
  (593989319,181296698966407,0), (751161719,216003753916282,1), (945007679,221622991384357,1), (964734419,6277351896532,0), (982327500,140811552424514,1), (1098580439,164214127119682,0),
  (1133133419,186895699084657,1), (1178793000,116020798888889,1), (1382845079,111127061339857,1), (1435984319,191921307624532,0), (1571724000,66439291817639,1), (1663407900,218489246836139,0),
  (1768189500,41648538282014,1)
])

set_option maxRecDepth 4096 in
private def orb231 : Orbit := (223116781820625, 42530422795139, [
  (108183719,23752930055032,1), (270363539,18711581354182,0), (275051700,52446724209389,0), (624607319,42168918395782,0), (691361039,135582276593557,1), (975625679,82495210813732,0),
  (1178793000,116902683402014,0), (1228224179,18747558864982,0), (1571724000,67321176330764,0), (1663407900,219371131349264,0), (1730694719,53434376465032,1), (1768189500,42530422795139,0)
])

set_option maxRecDepth 4096 in
private def orb232 : Orbit := (322279795963125, 48349844258, [
  (267419,209825072778679,1), (1117919,227598078654304,0), (3402000,268341882226133,1), (4165020,64587151521608,1), (6804000,88246133268008,0), (7567020,304856353819733,0),
  (8417520,18122569607858,1), (8927820,187979126102483,0), (10473419,58784852197429,1), (11056500,322024852191758,1), (12431999,303010043107129,1), (14983499,48061429812754,1),
  (15731820,276176909526233,1), (17860500,172015829903633,1), (18978419,194478415828054,1), (19133820,40032500400608,1), (22637999,194006317651504,1), (22978199,35771972507629,0),
  (23828699,81569308467004,0), (26788320,37666810198733,0), (30190320,151826527119983,1), (33082020,166190512755983,0), (33592320,153888923706233,1), (36484020,294362394719108,0),
  (39647999,269223134326504,0), (41246820,249608388797483,0), (43288020,130341207389108,0), (46690020,132403603975358,0), (46777500,245594861054258,0), (49003499,100409907869629,0),
  (49853999,272316729205879,0), (50194199,86058053978254,1), (50704499,9846434244004,0), (53848919,278612064802429,0), (54699419,268360740594304,1), (54854820,313906635309983,1),
  (62509320,199443624773108,1), (63204419,109798838345554,0), (65401020,101710290074108,1), (66353699,157514029819504,1), (66863999,207411895462129,1), (68803020,89760521618483,0),
  (72559919,263265407851804,0), (75368999,315081129009004,1), (75709199,310980599325754,1), (77410199,206404960658254,1), (79009020,264093691879733,1), (81648000,287752673626133,0),
  (85064699,142167372868879,0), (85574999,192065238511504,1), (91270919,247918750901179,0), (94420199,295633942375129,0), (94828320,64902576881858,1), (102074699,63250374083254,1),
  (102925199,137072040126379,0), (108436320,31115668101233,0), (111089999,178780978147129,0), (117636419,56237185826179,1), (118982520,281320769247233,1), (120785699,47903717132629,1),
  (121295999,27740757565879,0), (121636199,121725383175754,1), (125023500,68835341868008,1), (128425500,211019388873008,0), (129290699,267670271014504,1), (130651499,181207327072129,0),
  (133441020,184994716924733,1), (133951320,256766118126233,1), (135229500,215144182045508,0), (135496919,303360823837429,1), (137455499,99196733407129,1), (138646199,98857044557629,0),
  (143151419,84989420587429,1), (146286000,88731403053008,1), (147559320,138906219094358,1), (147661499,228399813663379,0), (154207919,288014166886804,0), (155213820,276662179311233,0),
  (156506699,23700886605754,0), (157357199,83510387607004,0), (158615820,264712410855608,0), (161507520,138954746072858,0), (165011699,5260634775754,0), (169162020,24491735535983,1),
  (171713520,243227091124733,1), (175203000,134286104119883,1), (175217699,8354229655129,0), (175727999,44239930255879,0), (176476320,114400094951858,0), (182007000,138410897292383,1),
  (182770020,242923797509108,0), (183280320,230622208459358,0), (184232999,221969989012129,1), (187022520,224483545679108,1), (187532820,86072471252483,1), (188811000,30438370129883,1),
  (189928919,207762676192429,1), (193078199,143380547331379,0), (193588499,53156762555254,1), (193826520,158547513642233,0), (194336820,62172934341233,1), (196465500,48349844258,0)
])

set_option maxRecDepth 4096 in
private def orb233 : Orbit := (322279795963125, 849763907708, [
  (2041200,49728563001833,0), (4667339,279253789160704,1), (6293700,213446456716208,0), (9695700,159460193134958,1), (12321839,172979706245704,0), (13172339,92667556828204,1),
  (13512539,130603522270579,1), (14363039,204425188313704,1), (17860500,200841574050833,0), (21167039,290560575151204,0), (21262500,188891805595208,1), (22868039,284070091776829,0),
  (30522539,121747348694329,1), (31032839,157633049295079,1), (34870500,281214382191458,0), (37762200,113420222283083,0), (38612700,275075719411208,0), (38687339,23334636296329,0),
  (39123000,38579489691458,0), (39537839,13083312088204,0), (39878039,275213918200579,0), (40728539,12743623238704,1), (41164200,255604269288083,0), (41238839,230787469383829,0),
  (48818700,295275074211833,0), (49329000,142851834743333,1), (50084039,166210192744954,0), (52731000,88865571162083,0), (53581500,250521068290208,0), (55622700,131253886881833,1),
  (56983500,308632125043958,0), (58589039,259867261249954,1), (59875200,224910955386833,1), (60385500,142548541127708,1), (63277200,311046342224333,1), (66679200,229035748559333,1),
  (67944539,91054034793079,0), (70591500,106699235760833,0), (74748539,149165091546829,0), (76109339,314921118358204,1), (84614339,72286225858204,1), (84954539,26149201049329,0),
  (85464839,146107891901329,1), (85805039,226080352469329,1), (91343700,265006371372458,1), (92609039,45984603511204,0), (94310039,179615770555579,1), (94745700,182995777707458,1),
  (101964539,199451173017454,0), (105802200,56582998714958,0), (110469539,12864940684954,0), (119484839,198456369958204,1), (124173000,20078579138333,0), (125023500,209758406350208,1),
  (128425500,127747812685208,1), (130466700,8480631276833,1), (131827500,185858869438958,1), (134719200,102137699781833,0), (138121200,188273086619333,0), (138195839,183109713007579,1),
  (139046339,32736738380704,0), (142884000,311665061200208,0), (145850339,90847795134454,0), (147551339,14296486550704,0), (147891539,304451422746829,1), (155205839,244314364640704,0),
  (157247039,135638196289954,1), (160744500,161352745296458,0), (170950500,265625090348333,0), (173066339,141133876605079,1), (174352500,211638826767083,1), (181571339,276827440235704,1),
  (182007000,265321796732708,1), (191702700,87640264954958,1), (192968039,209520521056204,0), (196465500,849763907708,0)
])

set_option maxRecDepth 4096 in
private def orb234 : Orbit := (322279795963125, 2288486117633, [
  (7144319,220469426999179,1), (13608000,66586732630133,1), (17350319,27392711292304,0), (21262500,274403518056383,1), (25004819,215374094256679,1), (25855319,205122770048554,0),
  (34360319,46560867799804,0), (34870500,170555784066383,1), (39123000,152115532236383,0), (42014819,192505755638554,0), (43715819,200027437306054,0), (51370319,23692529181679,1),
  (69230819,270816167192929,0), (88452000,266093272988258,0), (88792319,315279011243554,0), (95596319,37098106992304,1), (96106500,151630262451383,1), (97297319,86656283785429,0),
  (104951819,190564676498554,1), (107163000,235399959087008,0), (128425500,17089214560133,0), (133018319,6404793091054,1), (141523319,114074026637929,0), (149177819,161933759183554,0),
  (156492000,293329039671383,1), (164146500,262939019385758,0), (170950500,28857006846383,0), (177754500,32981800018883,0), (178605000,68527811770133,1), (185409000,226786420403258,1),
  (188811000,228848816989508,1), (192213000,216899048533883,0), (195955319,284707014788554,1), (196465500,2288486117633,0)
])

set_option maxRecDepth 4096 in
private def orb235 : Orbit := (322279795963125, 2337205663508, [
  (2551500,305145551503508,0), (3402000,60448262417258,1), (5880719,31213440579679,0), (16937219,178189526711554,0), (25442219,75676284630304,0), (34797719,229142854136554,0),
  (42452219,150893101305304,0), (42525000,140214483326633,1), (43302719,520126678429,1), (49329000,228412266750383,1), (53581500,139911189711008,0), (56133000,232537059922883,1),
  (60385500,312181963386008,1), (88452000,266141992534133,1), (95183219,75797602076554,0), (97734719,227201774996554,1), (122399219,294229664049679,1), (124173000,105639011145383,1),
  (132605219,45104288175304,0), (145435500,293681052832883,1), (148764719,144584594100304,0), (149688000,79070490416633,1), (151316219,29757631224679,1), (153090000,137181547170383,0),
  (158120219,298051163606554,0), (159894000,99269845217258,1), (160744500,274937507387258,0), (167475719,129237937149679,0), (170950500,28905726392258,1), (174352500,115041113229758,1),
  (176831219,282704506655929,0), (182007000,112675423027883,0), (187037219,103639955990929,0), (193841219,259836168037804,1), (194691719,193536183662179,0), (196465500,2337205663508,0)
])

set_option maxRecDepth 4096 in
private def orb236 : Orbit := (322279795963125, 2765668072883, [
  (170219,10513410604054,0), (1871219,116120247564679,0), (14458500,60573431211008,1), (28066500,279005493184133,0), (28917000,258502844767883,1), (35721000,248615472898508,0),
  (36741719,60132246120304,1), (43375500,92115967236008,1), (46947719,133286666209054,0), (63107219,232766972134054,0), (64638000,69975533295383,0), (81818219,217420315183429,0),
  (96106500,264204764741633,1), (100359000,21569872241633,1), (103761000,135729589162883,0), (114817500,233511450840383,1), (118389719,112905335239054,0), (125023500,253710805641008,0),
  (126044219,272862388119679,1), (126894719,10392093157804,0), (133698719,54490984869679,1), (135399719,104049161662804,1), (157342500,49108932540383,1), (161765219,192610897425304,0),
  (162615719,70262252882179,1), (164146500,137306715964133,1), (171971219,223728822388429,1), (186259500,192748788900383,1), (188981219,284933474021554,1), (196465500,2765668072883,0)
])

set_option maxRecDepth 4096 in
private def orb237 : Orbit := (580103632733625, 1753217113903, [
  (714420,507057365187628,0), (738839,245265790631489,1), (1530900,544078597085278,1), (6123600,102859176818653,0), (12577799,223617905522639,0), (14759820,67175903042503,0),
  (17923680,254771496527803,0), (20105939,15511344710489,1), (27556319,36242069925689,0), (28270620,180155374522378,1), (29801520,344152298363128,0), (31332420,281152148525503,1),
  (32148900,519948557026153,0), (36741600,179616725061028,0), (38603099,53834139495764,1), (42316020,345599442186253,1), (43846920,30380321594878,1), (45377820,270042936661753,0),
  (47010780,318863503381678,0), (48196739,63253226022614,1), (48439620,371039710664878,0), (49193039,236721576202739,1), (51501420,320705102215753,1), (54665280,205637930796553,1),
  (60419520,244356567077878,0), (61440239,489158918359739,0), (67359600,29377199625028,0), (70421400,483480532683403,0), (74222039,549238783955489,0), (78280139,130047145715114,1),
  (79606919,100224891077939,1), (80588520,157800035391253,0), (82119420,94799885553628,0), (88792319,213887206469564,0), (96446700,17803515252778,1), (98692020,308776131036628,0),
  (102900899,193701023277389,1), (105962699,357697947118139,0), (111206520,58004304106003,1), (111755819,561097737637064,1), (114370380,346487485892803,1), (114817619,498097587799439,0),
  (115799220,398663693176003,0), (115901280,132155953602928,1), (119614439,200144366158364,1), (127064700,220670548872028,0), (129334439,247558690365614,0), (130126500,321667322875153,1),
  (131987999,112248489865139,1), (133188300,271332714426028,0), (138519839,436886696983364,0), (140293620,449980972939753,0), (140842919,555310895450939,1), (143904719,240091774859564,1),
  (144643439,58667426554364,0), (144988380,120582269230678,1), (146519280,536798163825178,1), (146966519,404088698700314,1), (147705239,550549012374989,0), (153090119,25869428271314,0),
  (154825139,43135327221614,0), (163806300,45427497763903,1), (170911620,299741447503753,1), (173322299,81458122006889,0), (173973420,173741147828503,0), (174726839,100239449171489,1),
  (177788639,466011549615239,0), (179854139,330430637898989,1), (180097020,325290901684003,0), (180199080,260558338713928,1), (180850439,377789502702239,1), (188300819,297632639615939,0),
  (190546020,387717393311503,1), (193607820,34720019957878,1), (196285799,504334344400514,0), (196669620,539267147167003,1), (205140719,518624499704939,0), (205471199,542330968566014,0),
  (205879439,160646871872114,0), (212347980,148206251741803,0), (214326119,127848873589064,0), (216061139,498221331594614,1), (220449719,329733235893689,0), (222311099,183219195921389,0),
  (222694920,199699615113253,1), (223511400,161055155784778,1), (225042300,47611211796403,0), (225756720,452027771568628,0), (228434699,233772175773764,0), (228842939,3419461532114,1),
  (231496499,195993923011514,0), (231904739,495301047352739,1), (237289619,550725095982689,0), (239904180,426629790885553,0), (240351419,462503049069689,0), (242863920,541915333708003,0),
  (246027780,452070059364178,1), (248210039,101549677590989,1), (255660300,124368760038778,1), (256374720,503563422735628,0), (257521799,26210156984639,0), (264053639,275182672876739,1),
  (270420120,265457137193503,1), (273239039,464510679494489,1), (274235339,385760058920864,1), (275012820,505228937962003,1), (276645780,74833460249803,0), (278623919,267715757370689,1),
  (279707580,175830234252928,1), (293140739,521614801444364,0), (294647220,366207810091378,0), (295463700,579782321516653,0), (295794299,537635983396139,1), (296202539,307283269154489,0),
  (302326139,105617278253114,1), (313834619,312481895036939,0), (320672520,203193557565253,0), (321693239,531632156291864,0), (322227839,566271753408989,0), (326081700,379099001929903,1),
  (331656120,242418954150628,1), (335471339,512961401313989,0), (340598639,188270854383239,0), (341594939,109520233809614,1), (344005380,102457442760928,1), (349759620,40288490740753,0),
  (350906699,84624507354014,1), (353637900,1753217113903,1)
])

set_option maxRecDepth 4096 in
private def orb238 : Orbit := (580103632733625, 3637750769908, [
  (1530900,520741233665908,0), (5892059,14785612192979,1), (11941020,425269256165008,1), (18064620,475931421719008,0), (25793759,197999219519729,0), (45620820,149029431053758,0),
  (50213520,86138466917758,1), (50594339,315723243011804,1), (51744420,199691596607758,1), (56717939,492385708241054,1), (57942659,230099815797479,1), (61236000,56265258953158,1),
  (65828700,447368442173908,1), (70189859,205096290125354,0), (77769720,213230623609258,1), (82743239,549599015892554,0), (83893320,390002274540133,0), (85805039,234379895301179,0),
  (109918620,252209919089383,1), (111449520,517094431231633,0), (119178659,332079261115229,0), (122240459,168191522976104,1), (122472000,83670870061033,0), (124077539,216145883129804,0),
  (128364059,445741576506854,0), (128595600,83889241464283,0), (140536620,328967467331758,0), (143598420,556073726711758,0), (143979239,550690872908804,1), (147041039,512912620146554,1),
  (156226439,122136994030679,1), (173066339,343128854119679,0), (174216420,52727642220508,1), (180340020,204277396076008,1), (183476459,471946144896854,0), (185313539,343347225522929,0),
  (186769800,161629461021283,1), (188300700,577845355615783,1), (189600059,472055330598479,0), (191362500,477066953015908,1), (192893400,439288700253658,0), (195723659,169501751395604,1),
  (204834420,482591749518133,1), (215625359,277049667496229,1), (217387800,364496494640533,0), (217462439,577222998403679,1), (218687159,516712282563104,1), (220449600,465493268643658,0),
  (226573200,163048875142408,1), (236983320,420683456696758,0), (240425939,66889029008429,1), (243487739,483104923602929,1), (252598500,252253593370033,1), (263083259,473365559017979,0),
  (270663120,144443631585508,0), (279923159,114253786373354,0), (286046759,240472457451854,1), (286278300,556117400992408,1), (289340100,329229513015658,0), (292170359,291025437304229,0),
  (295232159,253247184541979,0), (298600139,181424830013054,0), (301281120,498642047657008,0), (312072059,474239044630979,0), (318427200,115880652040408,0), (333430020,285402372383383,0),
  (333810839,125303379377804,1), (336872639,11859435389429,1), (338022720,172067614096633,1), (341084520,500061461778133,1), (344220959,506339640908729,1), (346058039,302075030308679,1),
  (347282759,418117593995729,1), (349119839,264296777546429,0), (350576100,180081844595908,1), (353637900,3637750769908,0)
])

set_option maxRecDepth 4096 in
private def orb239 : Orbit := (580103632733625, 5569785378928, [
  (1530900,349395559796053,1), (1531019,439241083034639,1), (3591540,182209026982753,0), (4592819,102075636416639,0), (5836860,335061730210978,1), (18370800,45531752173678,0),
  (18370919,577360995590264,0), (21145860,242253883829728,1), (33679919,530957072399639,0), (34209540,173146613747878,1), (35210819,135377275412264,0), (36741719,294679214083139,1),
  (37985760,518493708940978,0), (41742540,438549324696253,1), (43152059,176883093365864,1), (44294159,387807338522489,1), (46213859,495486970707614,0), (47987640,266172831532378,1),
  (48988800,263466412617178,0), (50519700,254185627979053,1), (57051540,396185272465753,0), (64827540,542412656643628,0), (67889340,145522631236753,0), (81137819,298828270744889,0),
  (81667440,238548849021253,0), (82668600,235842430106053,0), (82668719,559017797717264,1), (83912760,391401552249478,0), (84199619,365213177332889,0), (91752059,281788022244614,0),
  (92140859,255387612834239,1), (98507340,514788674132503,0), (100752660,87537744627103,0), (107449859,536868351623489,1), (108980759,393507525389864,0), (110122859,503544182244989,1),
  (116061660,19951795321228,0), (117592560,363777569738353,0), (119901179,14866070247914,1), (128595600,33084582188428,1), (133596540,108699320087128,1), (135127440,452525094504253,0),
  (136658340,115359647886253,1), (136741079,152985982803539,0), (138189240,55635069097378,1), (139598759,149368296556364,0), (143904600,142051912410178,0), (151272360,336153587227228,1),
  (153498240,391599472997503,1), (157580759,94862101062614,0), (159500459,227763630323114,1), (160642559,337800287178239,0), (163806300,298842579943678,1), (168807240,424901111993128,1),
  (168889979,396033354620789,1), (173278559,425608121667614,1), (175951559,392283952289114,0), (176053500,375927685290928,1), (178114140,334850637854503,0), (179115300,281700424788553,1),
  (181175940,391954759804378,1), (181890360,554088247670728,1), (182668079,341658875211539,1), (184116240,357315162687253,0), (184198979,198298048977914,1), (189729659,186578090427614,1),
  (191260559,371101926173864,0), (192893400,72063877668553,1), (193423140,519483659302378,0), (200261160,240943655410228,1), (205038659,518502623367614,1), (206569559,324698002983239,1),
  (208732140,502341504147253,1), (213324840,373611561931378,0), (221878559,76518903189614,0), (222267359,100562287929989,0), (226573319,349817993403764,1), (228104100,363043772499178,0),
  (237576359,54158364739364,1), (239107259,238682200485614,0), (240638159,397984139156489,1), (240881040,307445026746628,1), (241882319,152082687760889,1), (252496559,261151924637489,1),
  (255947159,376802113041239,0), (260253000,16815912646303,0), (260253119,45954185781389,0), (263805779,209216619140414,1), (265336679,368518557811289,1), (266867579,452154805256039,0),
  (270867359,230689113884114,0), (272787059,514922025596864,0), (276091740,447093539125003,1), (276806160,432673747463728,1), (279114779,162812695949789,0), (280562940,125732289540628,1),
  (282093840,217339093204003,0), (284645459,75427046173364,0), (289869840,237456992005003,1), (290871119,129699618927764,0), (295176960,296082434730853,1), (297485579,485456444251664,0),
  (298933740,493578918315253,1), (299016479,64654750188914,1), (301485359,213546958728989,1), (304935959,26534382228239,1), (306180119,184183284038639,1), (308240640,252197061724378,0),
  (309241919,124458705249764,0), (310485960,405049764952603,0), (311180940,217557464607253,0), (312711840,384829959496753,1), (312794579,439052521061039,1), (314325479,43472724073664,1),
  (317183159,266852111504864,1), (323019900,39854095689178,1), (326081819,262578617805389,1), (328856760,268458452219728,1), (329551740,80966151874378,0), (331165379,181592636629289,0),
  (336798000,309433593001303,1), (338328900,73155734684803,1), (340389540,486072834605128,1), (341390819,544059356594639,0), (341920440,224573079213253,1), (350862959,543091936616114,0),
  (352393859,374509213307114,1), (353637900,5569785378928,1)
])

set_option maxRecDepth 4096 in
private def orb240 : Orbit := (580103632733625, 6021569256211, [
  (59779739,247412413987493,1), (67359600,116517499300711,0), (70727580,354083748896386,0), (84199500,144141481811836,0), (110299439,578900204120993,1), (168399000,282261394367461,1),
  (211338839,81668518920743,1), (261858539,413156309054243,0), (282066419,545751425107643,1), (312378239,164540466454118,1), (336798000,558501219478711,1), (353637900,6021569256211,0)
])

set_option maxRecDepth 4096 in
private def orb241 : Orbit := (580103632733625, 6684195886138, [
  (8266860,203742550178938,1), (9797760,371015045068438,1), (12321839,462297590788919,0), (12934199,41757942410069,0), (15383639,226019732472419,1), (16839900,282924020997388,0),
  (29087100,57346361440138,0), (29774099,179877854965694,0), (38884860,68570651567188,1), (45083099,32586343473569,0), (46001639,158433783166544,0), (47457900,273861607762513,0),
  (58786560,452358392779063,1), (62841539,296553695722169,1), (63453899,456117680076944,1), (64297800,550101432873763,0), (79681439,434673608277794,1), (86342760,184416680991313,0),
  (89404560,317186494167313,1), (95602799,446946081140444,1), (103182660,460656506102563,0), (104713560,400931927313688,1), (108768539,233007617376419,0), (110911799,551873540402069,1),
  (111830339,324614421039794,0), (118491660,493958145098188,1), (124077539,489266459090294,0), (125608439,371127529932044,1), (139998899,551982726103694,0), (143904600,244053911218888,0),
  (145435500,7776052902388,0), (160744500,520293736330138,1), (185851260,438710180075938,1), (188375339,143038599237419,1), (188987699,226936892366069,0), (190518599,386238831036944,1),
  (202691160,134846372453563,1), (205827599,365056804921694,0), (209733300,198086730834763,0), (216469260,76541207785813,0), (220524239,83423206150169,1), (221136599,318652881731069,1),
  (221980500,22952865428263,1), (223586039,452470877642669,0), (231778260,286396126309063,1), (237364139,221543118705794,0), (238820400,299192690539513,1), (240425939,10487157464669,0),
  (241038299,220494935970194,0), (241882200,104077841735638,1), (254129400,408160020761263,1), (255660300,575432515650763,0), (263927160,167165340134563,0), (265458060,258772143797938,1),
  (269513039,61040137317044,0), (273187199,337432822410569,0), (282297960,535011968909188,0), (284822039,115523802427919,0), (286352939,199160049872669,0), (289340100,547808533139638,1),
  (297606960,139541357623438,0), (301661939,253643714983544,0), (306180000,243944725517263,0), (311385060,535230340312438,0), (316970939,232461688868294,0), (318427200,245364139638388,1),
  (319114199,500883817743194,1), (320645099,180969711981944,0), (321489000,352912055739013,0), (335267100,521603964749638,0), (337484999,319089624537569,0), (338328900,49048248116638,1),
  (349119839,324177678233294,1), (351263099,365602733429819,1), (352793999,197020010120819,1), (353637900,6684195886138,0)
])

set_option maxRecDepth 4096 in
private def orb242 : Orbit := (580103632733625, 8670541472101, [
  (8733539,56957125659188,1), (16839900,36294523983226,1), (38063520,170555848505551,0), (82668719,192183097189838,0), (122263020,308675761061176,1), (133188419,523670887323338,0),
  (139102920,336299743572301,0), (157065480,249744598370776,0), (160292639,471316863326063,1), (197180039,170083911180938,1), (209937420,121008070350676,0), (210812339,222701020725938,1),
  (286278300,478278244161226,0), (335267219,109311149656463,1), (335427599,266899392743738,1), (353637900,8670541472101,1)
])

set_option maxRecDepth 4096 in
private def orb243 : Orbit := (580103632733625, 10072000611181, [
  (84199500,148191913166806,0), (136896599,211222171934528,0), (157104479,343817287987928,1), (207624179,95201445387803,0), (249230520,186865488682381,0), (338975399,376966067001278,1),
  (350269920,352609383749131,0), (353637900,10072000611181,1)
])

set_option maxRecDepth 4096 in
private def orb244 : Orbit := (580103632733625, 15083982491086, [
  (84199500,153203895046711,0), (237364139,178625421963743,0), (287883839,510113212097243,1), (353637900,15083982491086,1)
])

set_option maxRecDepth 4096 in
private def orb245 : Orbit := (580103632733625, 15549240674476, [
  (4140839,210253850740688,1), (27716699,171580275225113,0), (38063520,177434547707926,0), (54660539,541741640874188,0), (54903420,205058530219051,1), (72865980,118503385017526,0),
  (78076019,345479822271338,1), (91547939,240508688729063,0), (179115419,428351769804713,0), (206462520,453674372819176,1), (226777320,155510752064176,1), (256739339,127381903207313,0),
  (258104880,422367192639901,0), (280315199,88708327691738,0), (286278300,485156943363601,1), (294136920,266006682108676,1), (344146439,157636741195688,0), (353637900,15549240674476,0)
])

set_option maxRecDepth 4096 in
private def orb246 : Orbit := (580103632733625, 17387442620056, [
  (13471920,387548808269131,0), (37388099,275423364490028,1), (101039400,183131337686806,1), (158635379,490890428076803,1), (181870920,83685000646756,0), (239466899,441167259556778,1),
  (282910320,249428895713506,1), (289986599,192551416956653,0), (310194479,325146533010053,1), (353637900,17387442620056,1)
])

set_option maxRecDepth 4096 in
private def orb247 : Orbit := (580103632733625, 21962681693461, [
  (16839900,49586664204586,0), (20207880,287152913800261,0), (30692639,166178251978493,1), (84199500,160082594249086,1), (101420219,50157525431768,0), (131732039,249050199511868,1),
  (171766980,535768756400386,0), (252979319,464517263098643,1), (272806380,121409018733511,1), (303499019,215901420498518,0), (333810839,414794094578618,1), (353637900,21962681693461,1)
])

set_option maxRecDepth 4096 in
private def orb248 : Orbit := (580103632733625, 25762344110011, [
  (3136439,335787320882768,0), (53656139,87171478282643,1), (63991620,478795657292461,1), (67359600,136258274154511,1), (154695539,170043425816018,0), (235527059,120320257295993,1),
  (336798000,578241994332511,0), (353637900,25762344110011,1)
])

set_option maxRecDepth 4096 in
private def orb249 : Orbit := (580103632733625, 26408725756183, [
  (5511240,225039354152383,0), (7994819,55942979035829,1), (22351140,501279179263633,0), (30618000,118233900822808,1), (40143719,147658968400829,1), (40721940,516019248983008,0),
  (41674619,332182804147079,0), (48988800,561746220823558,1), (50519700,275024568356308,1), (52969140,492216766028758,1), (56030940,473655196752508,0), (56065079,159931441263479,1),
  (71374079,264858900525104,1), (72904979,298051353819104,0), (73823519,423898793512079,0), (74435879,3359145133229,0), (86648940,464592783517633,1), (88179840,76983542748883,0),
  (88213979,402978813080729,1), (89132519,175719693718454,0), (91275779,141479057688854,1), (96446700,324485691192433,0), (103522979,205243507437854,0), (135637740,192829572173008,0),
  (145435500,204053862300058,0), (146966400,573101533792558,1), (150946740,226131211168633,0), (154042679,39499612371104,1), (159213600,347523874235308,1), (162275400,480293687411308,0),
  (168739319,312747749257829,1), (169351679,320980351160354,0), (170270219,194608820099579,0), (172413479,513474743125229,0), (181564740,444065871612133,0), (184626540,198507228657508,0),
  (198404640,140202063989758,1), (199969679,354281990155979,0), (200888219,303576150321329,0), (203031479,17116543537979,1), (203950019,470848645210829,0), (215244540,416441889101008,1),
  (219259019,147003854191079,1), (230553540,46193174890633,0), (232084440,112578081478633,1), (233615340,103297296840508,0), (238820400,571136191163308,1), (240351300,561855406525183,1),
  (249877019,104639801960579,0), (252020279,347840033760104,1), (265186019,487008129051329,0), (265798379,142134171898604,0), (266716919,242759714516204,0), (274031100,534231424014058,0),
  (275562000,297953565697558,0), (280495019,188385235106954,0), (281073240,294809017490758,1), (283556819,380879627071829,0), (287809200,173263494441808,1), (296416379,351989090421854,0),
  (298865819,183144321428954,0), (300396719,518999539627454,1), (304649100,449503319553058,1), (311691240,462299883783508,0), (312643919,380988812773454,1), (315705719,321264233984579,1),
  (323019900,212024418518683,1), (333157979,114510189387479,0), (335267100,36890553112183,1), (339859800,488264243629933,1), (345371040,434675901272383,0), (346936079,186245195355104,1),
  (348466979,446434722327479,1), (353637900,26408725756183,1)
])

set_option maxRecDepth 4096 in
private def orb250 : Orbit := (580103632733625, 32043271823818, [
  (14084280,557160985219093,0), (18098759,389752373442059,0), (18676980,418604329856968,1), (19323479,1356995621609,0), (31876859,345859721388809,1), (34938659,30640600797434,0),
  (38272500,247794218234818,0), (54534179,323564001116984,1), (57595979,109232468827109,0), (65828700,147889301247943,0), (67359600,59667254334943,0), (70149359,75406738463684,1),
  (79334759,88181465553809,0), (80559479,128558338014734,0), (84505680,484006565130343,0), (96446700,123759261188818,1), (97977600,489531361632568,0), (101039400,363531061957318,1),
  (109646579,21883907527109,0), (114545459,32060014918559,0), (115770179,47214990304109,0), (116654580,422098272308968,1), (118831979,211211914144859,1), (128323559,341273921920559,0),
  (128595600,314069939121193,0), (131657400,213291536521318,1), (139618080,284196731156593,1), (144857279,545866089625484,1), (145741680,259193205484468,0), (160744500,201717852149068,1),
  (163806300,151383243699943,1), (165337200,517155344143693,1), (171766980,247510335410593,1), (174828780,474616594790593,0), (179421480,563057013106843,1), (183129779,351078797926484,0),
  (189253379,351187983628109,1), (191362500,404584885768318,0), (192893400,568581809609068,1), (198744959,556915682629934,1), (199017000,240915519032443,0), (204868559,103030720974809,1),
  (207930359,40030571137184,0), (209155079,357848311427234,0), (211570380,122820264154843,1), (227832059,374575560916184,0), (228104100,229341834660193,0), (233955659,97243878788684,1),
  (236064780,401134617596968,1), (240657480,35580888556468,1), (241303979,87286142800484,0), (242188380,502240577301718,0), (250489379,74838972815234,0), (255660300,507765373803943,1),
  (256919159,167013542127059,0), (269166359,167231913530309,1), (269744580,124894792485718,0), (272806380,578998125544093,0), (279576479,573490072136609,0), (282638279,460046128148234,1),
  (293932800,319965967008943,0), (295191659,98335735804934,0), (302539979,340596970570484,0), (317848979,378702780437609,0), (321216959,306880425908684,1), (324550800,220170235723693,1),
  (330402359,92658079320434,1), (332511480,417184915735843,0), (334042380,253297177596718,0), (335573280,366850307286718,0), (336525959,471095721152684,1), (337750679,183587931633734,0),
  (343874279,385472293938359,0), (353637900,32043271823818,1)
])

set_option maxRecDepth 4096 in
private def orb251 : Orbit := (580103632733625, 32240094929551, [
  (19245719,247267803591563,0), (31327560,299096535505276,0), (42821579,208594228075988,1), (56133119,526138484180063,1), (69765419,578755593725063,0), (97564500,523771593262426,1),
  (115527060,437216448060901,0), (120285119,330139751124938,0), (143700480,500006198784601,1), (157172519,28906798979813,0), (168399000,308479920040801,1), (181764000,81787873084426,0),
  (194220299,465365722655588,0), (194380679,42850333009238,1), (227899980,58022478606601,1), (244739999,216749880055463,0), (244900379,374338123142738,0), (265963500,219907785640051,1),
  (283926060,133352640438526,1), (295259699,548237670188963,0), (295420079,125722280542613,0), (300765960,160976622949651,0), (312099480,196142391162226,0), (322363919,495883646191688,1),
  (350163000,358027698195676,0), (353637900,32240094929551,0)
])

set_option maxRecDepth 4096 in
private def orb252 : Orbit := (580103632733625, 44814890868256, [
  (3367980,282381140463931,0), (70727580,392877070508431,0), (84199500,182934803423881,0), (118831979,306868846558028,1), (154927080,530996983064056,0), (168399000,321054715979506,1),
  (169351679,58253003957903,1), (189559559,190848120011303,0), (219871379,389740794091403,0), (240079259,522335910144803,0), (252598500,459174628535131,1), (270391079,141124951491278,0),
  (290598959,273720067544678,0), (353637900,44814890868256,0)
])

set_option maxRecDepth 4096 in
private def orb253 : Orbit := (580103632733625, 45130593525526, [
  (28173420,107920344249226,0), (133596540,380301581327176,1), (196572420,384160169360476,1), (239437739,472244421857963,1), (317061659,171274555260563,1), (340477139,555116369391338,1),
  (340637519,132600979744988,0), (353637900,45130593525526,0)
])

set_option maxRecDepth 4096 in
private def orb254 : Orbit := (580103632733625, 46998604900756, [
  (3367980,284564854496431,0), (18098759,145317682433678,0), (20207880,312188837007556,0), (48410579,344210356513778,1), (185238900,350862412523131,0), (220177559,311061577500428,0),
  (301009079,261338408980403,1), (353637900,46998604900756,0)
])

set_option maxRecDepth 4096 in
private def orb255 : Orbit := (580103632733625, 51784335520426, [
  (13574099,9406232669588,0), (27046019,484538731860938,0), (63884700,488067868831051,1), (115527060,456760688651776,1), (126860580,491926456864351,1), (143700480,519550439375476,1),
  (165133199,423765970336463,0), (165293579,1250580690113,0), (178605119,318794836794188,0), (182886660,567256618696276,1), (215652899,175150127736338,1), (227899980,77566719197476,0),
  (252598500,466144073187301,0), (266332979,84122528223488,0), (343796519,205668051272438,1), (353637900,51784335520426,0)
])

set_option maxRecDepth 4096 in
private def orb256 : Orbit := (580103632733625, 54528536154601, [
  (31842839,240836245833938,0), (41538420,470729872655551,0), (139102920,382157738254801,1), (270969419,262935431842838,1), (298073639,210581407845563,1), (353637900,54528536154601,0)
])

set_option maxRecDepth 4096 in
private def orb257 : Orbit := (580103632733625, 56356177705336, [
  (58248839,78720504976868,1), (108768539,410208295110368,0), (269438400,498339897883336,0), (353637900,56356177705336,0)
])

set_option maxRecDepth 4096 in
private def orb258 : Orbit := (580103632733625, 63245437302556, [
  (94337579,64411077529553,1), (101039400,228989332369306,0), (245896679,478770815196428,1), (353637900,63245437302556,0)
])

set_option maxRecDepth 4096 in
private def orb259 : Orbit := (580103632733625, 68817304973926, [
  (13365000,422228890751176,0), (77419919,78248337476063,1), (114307319,357119018064563,1), (181764000,118365083128801,0), (330018419,575480022676313,0), (353637900,68817304973926,0)
])

set_option maxRecDepth 4096 in
private def orb260 : Orbit := (580103632733625, 83630765971261, [
  (56717939,24608071251518,0), (188069159,306372692864993,1), (208277039,438967808918393,1), (238588859,57756850264868,0), (252598500,497990503638136,1), (266070420,288048236553586,0),
  (350269920,426168149109211,0), (353637900,83630765971261,1)
])

set_option maxRecDepth 4096 in
private def orb261 : Orbit := (580103632733625, 86283620345431, [
  (63719579,473857458623303,1), (168399000,362523445456681,1), (249230520,263077108416631,0), (296110199,258390395036528,1), (316318079,390985511089928,1), (353637900,86283620345431,0)
])

set_option maxRecDepth 4096 in
private def orb262 : Orbit := (580103632733625, 86709802757086, [
  (104407380,490019947419511,0), (332279939,127198956498368,0), (352487819,259794072551768,1), (353637900,86709802757086,1)
])

set_option maxRecDepth 4096 in
private def orb263 : Orbit := (580103632733625, 124607801615806, [
  (25140899,568914530458028,1), (196907879,535765751444678,1), (247427579,287149908844553,0), (266070420,329025272198131,0), (269438400,566591521793806,0), (353637900,124607801615806,0)
])

set_option maxRecDepth 4096 in
private def orb264 : Orbit := (580103632733625, 133036937781256, [
  (168399000,409276762892506,0), (244365779,382862094889028,0), (264573659,515457210942428,1), (340165980,342979204865806,1), (345405179,465734042422403,1), (353637900,133036937781256,0)
])

set_option maxRecDepth 4096 in
private def orb265 : Orbit := (580103632733625, 133869452759551, [
  (3474900,388185482227051,0), (16839900,161493435270676,1), (85939499,426713984280338,0), (87674400,526305394782676,1), (113043719,374359960283063,0), (119001960,213058202624776,0),
  (136619579,335686384767488,0), (231374880,413967865904101,1), (237658979,418558332300863,1), (250970519,155998955671313,0), (287400960,489298027736026,0), (288018299,12354246613463,0),
  (301490219,487486745804813,0), (315122519,540103855349813,1), (332414280,579711760970851,1), (353637900,133869452759551,0)
])

set_option maxRecDepth 4096 in
private def orb266 : Orbit := (580103632733625, 158750528689261, [
  (79375259,136698112539743,0), (84199500,296870441244886,1), (251142239,103549333526393,1), (301661939,435037123659893,1), (350269920,501287911827211,0), (353637900,158750528689261,0)
])

set_option maxRecDepth 4096 in
private def orb267 : Orbit := (580103632733625, 160388314213636, [
  (21507239,547716767736893,1), (185238900,464252121836011,0), (274105739,464844820203518,1), (353637900,160388314213636,1)
])

set_option maxRecDepth 4096 in
private def orb268 : Orbit := (580103632733625, 191010663185851, [
  (24698520,579588017175676,0), (25719239,542516339423813,1), (76238939,293900496823688,0), (113286719,150255787765838,1), (294136920,441468104620051,0), (353637900,191010663185851,1)
])

set_option maxRecDepth 4096 in
private def orb269 : Orbit := (580103632733625, 197238130336756, [
  (83621279,48098733706778,1), (185238900,501101937959131,1), (336219779,545330418907028,0), (353637900,197238130336756,1)
])

set_option maxRecDepth 4096 in
private def orb270 : Orbit := (580103632733625, 217710807566761, [
  (16914539,247019345461643,1), (47226359,445912019541743,0), (84199500,355830720122386,0), (117953939,329891292995018,0), (165031020,256384383082336,1), (168473639,81275450394893,1),
  (185238900,521574615189136,0), (353637900,217710807566761,1)
])

set_option maxRecDepth 4096 in
private def orb271 : Orbit := (580103632733625, 224188558386301, [
  (13365000,577600144163551,1), (19391519,105882718625438,1), (69911219,437370508758938,1), (84199500,362308470941926,0), (235102619,324243723237188,0), (353637900,224188558386301,1)
])

set_option maxRecDepth 4096 in
private def orb272 : Orbit := (580103632733625, 228683612404756, [
  (20207880,493873844511556,1), (241610159,64083520424678,1), (271921979,262976194504778,1), (353637900,228683612404756,0)
])

set_option maxRecDepth 4096 in
private def orb273 : Orbit := (580103632733625, 266757024736711, [
  (3367980,504323274332386,1), (78150539,282788581313993,0), (84199500,404876937292336,1), (128670239,34172738713868,0), (249917519,249639802300643,1), (353637900,266757024736711,1)
])

set_option maxRecDepth 4096 in
private def orb274 : Orbit := (580103632733625, 356964957366526, [
  (84199500,495084869922151,0), (115595219,228902768578238,1), (166114919,560390558711738,1), (353637900,356964957366526,1)
])

set_option maxRecDepth 4096 in
private def orb275 : Orbit := (580103632733625, 365471459400556, [
  (118525799,67752159999278,1), (165031020,404145034916131,1), (189253379,531835066186178,0), (353637900,365471459400556,1)
])

set_option maxRecDepth 4096 in
private def orb276 : Orbit := (1826252177124375, 15922672361612, [
  (37422000,276815840522237,0), (48648600,172458573257987,0), (51104639,822193046497831,0), (88526639,39513542015956,0), (107237639,561299878337206,0), (123492600,694244909579237,0),
  (125948639,1083086214658456,0), (130977000,15922672361612,1)
])

set_option maxRecDepth 4096 in
private def orb277 : Orbit := (1826252177124375, 20872424168612, [
  (4157039,306593899935331,1), (22868039,828380236256581,1), (44906400,1429695532235987,0), (60290039,45700731774706,0), (119750400,125229691432862,1), (130977000,20872424168612,0)
])

set_option maxRecDepth 4096 in
private def orb278 : Orbit := (1826252177124375, 28831310804312, [
  (10283879,1579092593651581,1), (18302879,498249468414706,1), (26516160,965065079975012,0), (28994879,274626752848456,0), (29189160,853253722191887,0), (37422000,289724478964937,1),
  (47705879,796413089169706,0), (55724879,1541822141057206,1), (63617400,654974914389812,1), (66416879,1318199425490956,0), (74095560,435824653134887,1), (74435879,237356300254081,0),
  (82649160,443278743653762,1), (93146879,759142636575331,0), (97617960,912886446342887,1), (101039400,915868082550437,1), (111517560,696717821295512,0), (111857879,1280928972896581,0),
  (112266000,811510815286187,0), (120071160,704171911814387,1), (130228560,1740290493938012,1), (130568879,1802715309217831,1), (130977000,28831310804312,1)
])

set_option maxRecDepth 4096 in
private def orb279 : Orbit := (1826252177124375, 30180707427887, [
  (4033919,302321792720956,1), (22453200,1647718350023762,0), (22744919,824108129042206,0), (33436919,600485413475956,1), (52070040,189698244531812,0), (59554440,1337628184438562,1),
  (59875200,82359341060012,0), (78586200,1125932013702512,0), (78877919,563214960881581,1), (81259200,1014120655919387,0), (88743600,335798418701762,1), (97588919,1085001297202831,0),
  (99970200,231441151437512,1), (107454600,1379371091344262,1), (108280919,861378581636581,1), (112266000,812860211909762,1), (126991919,1383164917957831,0), (130977000,30180707427887,1)
])

set_option maxRecDepth 4096 in
private def orb280 : Orbit := (1826252177124375, 62326595552237, [
  (27290639,213786053554081,1), (48648600,218862496448612,0), (64712639,1257358726196581,1), (130977000,62326595552237,1)
])

set_option maxRecDepth 4096 in
private def orb281 : Orbit := (1826252177124375, 85837916635487, [
  (755039,861378581636581,1), (7484400,1233767856542237,1), (19466039,1383164917957831,0), (37422000,346731084796112,1), (38177039,78699077154706,1), (44906400,1494661024702862,0),
  (56888039,600485413475956,0), (75599039,1122271749797206,0), (101039400,972874688381612,1), (112266000,868517421117362,0), (130977000,85837916635487,1)
])

set_option maxRecDepth 4096 in
private def orb282 : Orbit := (1826252177124375, 105634959676262, [
  (13413719,868596969688456,1), (15717240,690035656356062,0), (21432719,1614006021575956,0), (26195400,470885395101137,1), (34428240,1733608328998562,0), (37422000,366528127836887,1),
  (58854719,831326517094081,0), (63617400,731778563261762,0), (64365840,846571557252437,1), (69546719,607703801527831,0), (77565719,1353112853415331,0), (88257719,1129490137849081,0),
  (90882000,1782805326423137,0), (96276719,48647012612206,1), (105850800,426160851987887,0), (114987719,570433348933456,1), (119750400,209992226940512,0), (124561800,1469733524630387,1),
  (130977000,105634959676262,1)
])

set_option maxRecDepth 4096 in
private def orb283 : Orbit := (1826252177124375, 116801364050387, [
  (22132440,1163355672900437,1), (24445919,784922593903456,1), (43156919,1306708930224706,0), (74844000,638587700371637,1), (80578919,524029425742831,0), (91270919,300406710176581,0),
  (96976440,1685142009221687,1), (108203040,1580784741957437,1), (128692919,1343979382819081,1), (130977000,116801364050387,1)
])

set_option maxRecDepth 4096 in
private def orb284 : Orbit := (1826252177124375, 137313371241062, [
  (2993760,596485347203762,0), (9117479,378630466412206,1), (19809479,155007750845956,1), (27828479,900416802733456,0), (29189160,961735782628637,1), (37422000,398206539401687,0),
  (37742760,969189873147512,1), (66611160,1222628950789262,1), (75164760,1230083041308137,0), (75942479,1720366759809706,0), (77837760,1118271683525012,1), (83961479,639523634572831,1),
  (90133560,1699690743997262,0), (94653479,415900919006581,1), (102672479,1161309970894081,1), (104781600,1598315112940562,0), (108844560,917011239515387,0), (121383479,1683096307215331,1),
  (123492600,815635608458687,1), (130977000,137313371241062,0)
])

set_option maxRecDepth 4096 in
private def orb285 : Orbit := (1826252177124375, 166186923448562, [
  (10478160,1773288839318012,0), (15289560,1206777959883512,0), (15921479,698301937280956,1), (29189160,990609334836137,1), (29937600,1105402328826812,0), (34632479,1220088273602206,1),
  (48648600,322722824344937,1), (53343479,1741874609923456,1), (56133000,1470652764251687,0), (86070600,583615992505562,0), (90765479,959195105441581,1), (93875760,476277089033762,1),
  (104781600,1627188665148062,0), (112266000,948866427930437,0), (120168479,1257358726196581,0), (128187479,176515600959706,1), (130977000,166186923448562,1)
])

set_option maxRecDepth 4096 in
private def orb286 : Orbit := (1826252177124375, 189988944241112, [
  (9260039,937687255327831,1), (18711000,1233561616883612,0), (27971039,1459473591649081,1), (37422000,450882112401737,0), (44906400,1598812052308487,1), (46682039,155007750845956,1),
  (56133000,1494454785044237,1), (93555000,1755347953204862,0), (102815039,1720366759809706,0), (121526039,415900919006581,1), (130977000,189988944241112,0)
])

set_option maxRecDepth 4096 in
private def orb287 : Orbit := (1826252177124375, 192998079069812, [
  (320760,763981412815637,0), (2993760,652170055032512,1), (6201479,366403400936581,0), (15289560,1233589115504762,1), (21704760,1695742727675012,1), (24912479,888189737257831,1),
  (29189160,1017420490457387,0), (32931479,1633598789145331,0), (43623479,1409976073579081,1), (48648600,349533979966187,0), (56453760,242195076494387,1), (62334479,105510232775956,0),
  (67359600,1393106652608687,1), (70353479,850919284663456,0), (71422560,711802779183512,0), (75164760,1285767749136887,1), (81045479,627296569097206,0), (85322160,495634154136137,1),
  (89064479,1372705620984706,0), (90133560,1755375451826012,1), (99756479,1149082905418456,0), (104033160,1539206826778637,0), (107775479,68239780181581,1), (108844560,972695947344137,1),
  (112586760,1546660917297512,0), (118467479,1670869241739706,1), (126486479,590026116502831,1), (130977000,192998079069812,1)
])

set_option maxRecDepth 4096 in
private def orb288 : Orbit := (1826252177124375, 193082539120487, [
  (12662039,1052150265864706,0), (44906400,1601905647187862,0), (68795039,791257097704081,0), (74844000,714868875441737,1), (106217039,8577593222206,1), (130977000,193082539120487,1)
])

set_option maxRecDepth 4096 in
private def orb289 : Orbit := (1826252177124375, 258694249184387, [
  (7095719,1744968204802831,1), (18390240,731283588081062,0), (25806719,440502363999706,1), (40095000,407776059561887,0), (44517719,962288700320956,1), (63228719,1484075036642206,1),
  (67038840,887819488977437,0), (93234240,1253069924402312,0), (96228000,1712241900365012,0), (104460840,1148712657138062,0), (119361719,1223181868481581,0), (130053719,999559152915331,0),
  (130977000,258694249184387,1)
])

set_option maxRecDepth 4096 in
private def orb290 : Orbit := (1826252177124375, 262172824759862, [
  (7484400,1410102764666612,0), (26195400,627423260184737,0), (26270039,1260452321075956,0), (101039400,1149209596505987,0), (101114039,1521345489236581,1), (119825039,216879648433456,1),
  (130977000,262172824759862,1)
])

set_option maxRecDepth 4096 in
private def orb291 : Orbit := (1826252177124375, 350030919334112, [
  (18711000,1393603591976612,1), (25589639,1670869241739706,0), (56133000,1654496760137237,0), (63011639,888189737257831,1), (81722639,1409976073579081,1), (86070600,767459988391112,1),
  (100433639,105510232775956,0), (130977000,350030919334112,1)
])

set_option maxRecDepth 4096 in
private def orb292 : Orbit := (1826252177124375, 427368827131262, [
  (19731719,269323447340956,1), (26943840,907412256546812,0), (38442719,791109783662206,0), (53139240,1272662691971687,0), (56133000,1731834667934387,0), (63617400,1053512430716762,0),
  (75864719,8430279180331,0), (130977000,427368827131262,0)
])

set_option maxRecDepth 4096 in
private def orb293 : Orbit := (1826252177124375, 481818061195487, [
  (24569039,1651276474170331,1), (74844000,1003604397516737,1), (118124039,607703801527831,0), (130977000,481818061195487,1)
])

set_option maxRecDepth 4096 in
private def orb294 : Orbit := (1826252177124375, 500585870130362, [
  (10280639,265345968210331,1), (18711000,1544158542772862,1), (66413639,4452800049706,1), (130977000,500585870130362,0)
])

set_option maxRecDepth 4096 in
private def orb295 : Orbit := (1826252177124375, 604446198026687, [
  (17622479,1271648188258456,0), (36333479,1793434524579706,0), (37422000,865339366187312,0), (47900160,646189104932387,1), (55044479,488968683776581,0), (56453760,653643195451262,0),
  (77837760,1585404510310637,1), (84447479,787132304531581,1), (130977000,604446198026687,0)
])

set_option maxRecDepth 4096 in
private def orb296 : Orbit := (1826252177124375, 707650487389862, [
  (29672039,1318199425490956,0), (67094039,535519921009081,1), (74844000,1229436823711112,0), (130977000,707650487389862,1)
])

set_option maxRecDepth 4096 in
private def orb297 : Orbit := (1826252177124375, 818729203338062, [
  (1292879,1797559317752206,0), (26516160,1754962972508762,0), (45227160,972283468026887,0), (57425879,1536666149591581,1), (68117879,1313043434025331,0), (112266000,1601408707819937,0),
  (122744160,1382258446565012,0), (124250879,1052150265864706,1), (130977000,818729203338062,1)
])

set_option maxRecDepth 4096 in
private def orb298 : Orbit := (2900518163668125, 2029935816353, [
  (420997500,554509586038853,1), (656756100,167773830883103,1), (1515591000,830749411150103,0), (1599865139,1292723965274464,1), (1768189500,2029935816353,1)
])

set_option maxRecDepth 4096 in
private def orb299 : Orbit := (2900518163668125, 14320201904453, [
  (151316219,2001060138694339,1), (468790740,1881438334108778,1), (505197000,1257399414905078,0), (544247219,2645619730620589,0), (740712719,67381362915589,1), (769289400,955727986847078,0),
  (937688400,2336927112403328,1), (1033114500,2732870861729453,0), (1072140300,879871653919703,1), (1094350619,1227588628382839,0), (1201513500,1213551823617578,0), (1347192000,2362358715350078,1),
  (1493137800,1432351304142203,0), (1580224140,1715694439042028,1), (1723040219,1678780342731214,0), (1768189500,14320201904453,0)
])

set_option maxRecDepth 4096 in
private def orb300 : Orbit := (2900518163668125, 28553441526728, [
  (5880719,399629186311414,1), (20737739,2407745574138964,1), (38272500,2874478754382353,0), (42816600,1308242793592853,1), (60725700,765848089366478,1), (63228719,2116253719685164,1),
  (69726539,2675468914523464,0), (70304760,1622700040621778,0), (81089100,1127540457403478,0), (85681919,2512197469011289,1), (88743600,2882154682517228,1), (93336419,110657961769414,0),
  (98998200,585145753177103,0), (100990919,231308162065039,0), (102453660,366190986321278,1), (122472000,1493279628826103,0), (127016100,2827561831704728,0), (151316219,1935326079667039,0),
  (158970719,1173209882324539,0), (160744500,1312577292636728,1), (166625219,2302735965635164,1), (173259119,725839667533039,1), (186653160,1885510024433153,0), (188568119,1849906465762414,1),
  (192776760,943564976514278,1), (196791239,1147196648878339,0), (212100239,127402195700839,1), (213815700,925805142247103,1), (222816539,170202990737839,0), (223394760,1404328637371778,0),
  (227409239,494812081668964,1), (231117419,1651814140206289,0), (232580160,54465808181903,0), (238125539,1294269788967214,1), (239282219,1234033250555164,0), (245780039,2171576901524089,0),
  (249488100,1265660369959103,1), (269389919,1750627200176914,1), (280106100,87000720917228,1), (283216500,2146756053051728,1), (298015200,2445124180358978,0), (299497500,2043462913101728,1),
  (326033100,778146212203478,1), (329143500,1450697205192353,0), (337770000,2619417489173603,0), (347397660,1025672624136278,0), (353521260,2227588827624278,1), (359761500,272037556150478,1),
  (369408719,2528429743319539,1), (377063219,2775189428992039,1), (380499239,1646721233812714,0), (384139260,1048929178582403,1), (391861919,23855328977539,1), (406524539,2813588827079089,1),
  (415335719,2874002488962664,0), (422411760,1498774269277403,0), (431597160,2544991662248153,0), (449841719,1722413961498289,0), (465150719,72072081436414,0), (498514500,1381251632746103,0),
  (510057119,863959580088664,0), (528160500,410157468706103,1), (533589239,1285316561433964,0), (535304700,2611086446828978,1), (536787000,1326658781933603,0), (551960039,2709862410535339,1),
  (554069160,1739747112763778,0), (559614539,308322903293464,0), (563322600,1196327449427228,0), (574923539,1432389701522839,0), (581231700,653932745200853,1), (583156260,638936868980528,0),
  (592341660,1180716320443778,1), (601595100,1772282025499103,1), (612360000,1929476506817978,1), (620986500,2845977820045478,1), (633549719,1591391119548289,1), (663715739,2705822539575214,0),
  (665431200,2173251783312728,1), (668886660,1828187531080028,0), (671370239,2448144283740214,1), (675010260,255695056276778,1), (678456119,2383278618200539,1), (686110619,2503928818496164,0),
  (705050039,1591800825895339,1), (707159160,1647485194890653,0), (709642739,907534033811464,0), (713350919,2316755063102539,0), (721005419,545762982745039,1), (741976200,2190175567064603,0),
  (743458500,1284076358299853,1), (751555260,777056781536153,1), (753086160,446988405523778,1), (763676219,2885787612312664,0), (769994100,1910401938054728,0), (771330719,232029134317039,1),
  (786639719,1860533874053914,1), (801948719,210191993992039,1), (818521200,2837646777700853,0), (823891619,766238377134289,0), (839769239,1066945158183964,0), (846855119,1002079492644289,0),
  (851642219,1301728385562664,1), (858140039,221520270501589,1), (865794539,468279956174089,1), (865930500,2118255118714853,0), (866951219,1669138271530789,1), (881103539,2096784695910964,1),
  (904203000,2315881238656103,1), (904713419,1928053965317539,0), (912299760,2313299603399903,0), (913830660,1100464829749403,0), (923084100,1818140020181603,1), (933849000,714239647731728,0),
  (939729719,1751348172428914,0), (950572260,114845501180528,1), (952103160,1298090949690653,1), (964467000,2183879191604228,0), (969011100,617643230814728,0), (969327119,2680263726620539,0),
  (970347719,1729511032103914,1), (984636119,2543235671081164,1), (992290619,2285557415246164,1), (1020041219,2821047423674539,0), (1023477239,2323126655379589,0), (1026675000,1762855659925478,1),
  (1028648160,2576109587211278,0), (1035350219,287939145974539,1), (1048666500,802680066047978,1), (1066920660,1512640853383778,1), (1073112419,546854839761289,1), (1095565500,1790698013839853,1),
  (1100474219,123389361200164,1), (1111316760,1398869352290528,0), (1112847660,1194910461655028,0), (1141492500,2734062475879853,1), (1145949239,470245298803339,1), (1149589260,713729074593653,1),
  (1151120160,131441727827528,1), (1157243760,198372562923653,1), (1168912739,1462743326574589,1), (1171138500,2141296767970478,1), (1187283539,743427924269089,0), (1187419500,2668551054904853,0),
  (1187861760,911355194534903,0), (1196094719,677732100775789,0), (1202592539,606399868729714,0), (1203238919,958484934887539,0), (1211403719,1423470442874539,0), (1217901539,2234904608466589,0),
  (1226202419,2203201933412539,1), (1233856919,1819414192200664,1), (1261218719,2026496140523914,0), (1262482200,2204369708275853,1), (1306125119,2818383639176164,1), (1313779619,2434595897964289,1),
  (1322002739,218572256557714,1), (1328772600,1365565286945978,1), (1363983419,1474387375065664,0), (1370991539,2125718906841589,1), (1374699600,2435039234362853,1), (1406654219,2301098180110789,0),
  (1412972100,2884884325057853,0), (1444926719,508268959428289,1), (1467438239,493174296144589,0), (1484973000,2071963847438603,1), (1508772539,514137950856589,0), (1517005260,946294619054903,1),
  (1524081539,881547836824714,0), (1524727919,2873056212881914,1), (1527789600,1081682462720978,0), (1530900000,2006452426463603,0), (1540036919,1096604847443164,0), (1567398719,2817000620288914,1),
  (1573716600,2025046924760978,1), (1576827000,1688722034734853,0), (1583971200,2880775129842728,0), (1612305119,708369955273039,1), (1615099500,625253300907353,1), (1629898200,2058606796606478,1),
  (1631822760,2043610920386153,0), (1633353660,956885632112528,0), (1635837239,2012493334256464,1), (1650577619,2572715810519914,1), (1651146239,2127684249470839,1), (1653372000,2210083759994228,0),
  (1655364719,2746255218061414,1), (1660516200,627728176810853,1), (1661862539,152733278477839,0), (1663019219,596934681573289,1), (1666455239,2873422591569589,0), (1670673719,1095913337999539,0),
  (1671626160,271745354415653,1), (1678328219,1216563538295164,0), (1693126919,1491857087325664,0), (1700271000,2315335310147978,0), (1707925500,2808854681492978,0), (1716022260,662411794829903,1),
  (1717553160,2476204670224403,0), (1744715700,2147047214922728,0), (1746198000,105962637766103,0), (1768189500,28553441526728,0)
])

set_option maxRecDepth 4096 in
private def orb301 : Orbit := (2900518163668125, 48713697916328, [
  (95693400,1266361307970203,0), (437084219,1071161913188089,1), (468790740,1915831830120653,0), (633549719,1393441709151214,0), (769289400,990121482858953,1), (906628140,2026327760165153,0),
  (1026480719,2038001301077464,1), (1072140300,914265149931578,0), (1222946219,2360281097040589,1), (1240539300,2295464275487828,1), (1327625640,2578807410387653,0), (1454112000,419225844295703,0),
  (1576584119,619970198839714,0), (1611284400,2095080783303953,1), (1706710500,2491024532630078,1), (1768189500,48713697916328,0)
])

set_option maxRecDepth 4096 in
private def orb302 : Orbit := (2900518163668125, 79546700191403, [
  (19566360,2798009664833828,0), (20344079,2851980706691839,0), (126486360,820483297767578,1), (216809579,273742338986839,1), (283658760,2496338236775828,1), (536257260,1667618761442078,1),
  (570447479,1433949604454089,1), (926194500,1875105563414528,0), (945760860,1693050364388828,0), (1161953100,1488369808258778,1), (1199137079,1885141318802464,0), (1221079860,1096723122878828,1),
  (1260105660,2144242078737203,0), (1395602579,2207421114765589,0), (1582950600,2040849458481278,0), (1681103160,2696721728959703,1), (1768189500,79546700191403,1)
])

set_option maxRecDepth 4096 in
private def orb303 : Orbit := (2900518163668125, 88609113426278, [
  (113728979,925944930026839,0), (204805260,845769319778828,1), (310194479,1248224725989964,1), (353637900,2409023644360778,1), (468897660,544097891720828,0), (480124260,249442078268828,1),
  (606236400,1580304169027028,0), (663832379,2408431991457214,0), (1046800260,1950728620223828,1), (1094593500,364848938537528,0), (1142493660,267858066609578,1), (1192746060,1020721209015953,1),
  (1292521979,2859623705805589,0), (1310892660,1649057192165828,0), (1488987479,281385338100589,1), (1515591000,917328588760028,0), (1720396260,1674488795112578,0), (1768189500,88609113426278,0)
])

set_option maxRecDepth 4096 in
private def orb304 : Orbit := (2900518163668125, 119651520698828, [
  (1530900,2185663366847078,0), (30618000,832634152310078,1), (32148900,1637551144689578,0), (76545000,2154327070480703,0), (78075900,1572039723714578,0), (116348400,256352019133328,0),
  (140917439,2866947821693014,0), (156226439,1594934397761764,0), (192893400,273275802885203,0), (200547900,1775671057245203,1), (237289500,1798927611691328,0), (238820400,2351625633317078,0),
  (267982139,2095332468309139,0), (275562000,2248772702386328,0), (283291139,2084413898146639,1), (290945639,1070078730050389,1), (301661939,1238989010464264,0), (309316439,1485748696136764,0),
  (398034000,2704623006670703,1), (462406439,241577626119889,0), (466999139,440077231674139,0), (470060939,2758308048576139,0), (474653639,939055888100389,1), (500678939,2484251937497389,0),
  (597125639,2617240122076639,1), (630805439,1760896664231764,0), (635323500,726724021733828,1), (635398139,1959396269786014,1), (644508900,1016284502443328,1), (653768939,1366190352857389,0),
  (673596000,672131170921328,0), (675126900,2738143017069578,0), (681250500,1543978998396953,0), (719523000,2246043059845703,1), (773179139,852253255308514,1), (783895439,12287652707389,0),
  (788488139,841334685146014,0), (822167939,2885509390969264,1), (841995000,810251083476953,0), (843525900,2876262929625203,1), (944639939,654299578262389,1), (956812500,142034589531953,0),
  (958343400,946951581911453,0), (965997900,1944908894763953,0), (967603439,1899016576787389,1), (995085000,970208136357578,1), (1002739500,1463727507702578,0), (1004270400,881440160936453,0),
  (1087013639,1006751023107889,0), (1094668139,244634825765389,0), (1119087900,2483194403775203,0), (1126742400,1085071494467078,0), (1136002439,517817451231139,0), (1143656939,134029710019264,1),
  (1165014900,1661026070538953,1), (1247683500,2627647087025078,1), (1255412639,2526070061219764,0), (1266128939,2568870856256764,0), (1273783439,2689521056552389,0), (1278376139,2509692205976014,1),
  (1304401439,2037136489343014,1), (1400848139,2044015188545389,0), (1431466139,382754738321014,0), (1439046000,715259523063203,0), (1442182439,1308321930996139,0), (1446700500,2217654777423203,1),
  (1448231400,1887586401410828,1), (1478849400,2600569033022078,0), (1486503900,1706884065221453,0), (1569247139,662816062989139,0), (1584556139,1786882861218514,1), (1592210639,2664189973775389,1),
  (1608975900,2541062825636453,0), (1756016939,75615359649889,0), (1760535000,635008032368828,1), (1768189500,119651520698828,0)
])

set_option maxRecDepth 4096 in
private def orb305 : Orbit := (2900518163668125, 159798190885778, [
  (165512160,1948253744320328,0), (1094593500,436038015997028,0), (1260105660,2224493569431578,0), (1342021079,1420192206049339,1), (1582950600,2121100949175653,1), (1695658979,2580399471516589,0),
  (1768189500,159798190885778,1)
])

set_option maxRecDepth 4096 in
private def orb306 : Orbit := (2900518163668125, 173446403588903, [
  (19566360,2891909368231328,0), (67359600,1306029686545028,0), (319958100,477310211211278,0), (438790079,1018934752577464,1), (505197000,1416525616589528,0), (673596000,2797724742145778,1),
  (740955600,1029789861433778,1), (792427979,2179142018044714,0), (1209853260,1485278639728328,0), (1414551600,753550036322528,1), (1421117579,2630333732393089,1), (1512704160,1409422306800953,1),
  (1617583079,52095364688089,0), (1630850760,2037758289950828,1), (1768189500,173446403588903,1)
])

set_option maxRecDepth 4096 in
private def orb307 : Orbit := (2900518163668125, 248350221252578, [
  (145678500,1397157112985078,1), (291624300,467149701777203,0), (361870740,1192476556855028,1), (409770900,1095485684927078,1), (460290719,2160289286897464,0), (656756219,2482569082860589,0),
  (712621800,1019629351999703,0), (819274500,1120917287873828,1), (830768400,1647965335149578,0), (968107140,2684171612455778,0), (1049687219,226610511118714,1), (1133619300,1572109002222203,0),
  (1240272000,1673396938096328,0), (1246152719,548890307081839,1), (1347192000,2596388734698203,1), (1386217800,743389526888453,1), (1492870500,844677462762578,0), (1504364400,1371725510038328,1),
  (1599790619,1709097572549089,1), (1709062740,639996906632528,0), (1768189500,248350221252578,0)
])

set_option maxRecDepth 4096 in
private def orb308 : Orbit := (2900518163668125, 322769808995078, [
  (47793240,1637408290976903,0), (527917500,1798241255819453,1), (602931719,1886415151988089,0), (995862719,2530974743914339,1), (1347192000,2670808322440703,0), (1394985240,1084928640754403,1),
  (1545966119,1112943641676589,1), (1768189500,322769808995078,1)
])

set_option maxRecDepth 4096 in
private def orb309 : Orbit := (2900518163668125, 336684111296978, [
  (909354600,2574226694698103,1), (1582950600,2297986869586853,0), (1661101139,2702857301761339,0), (1768189500,336684111296978,1)
])

set_option maxRecDepth 4096 in
private def orb310 : Orbit := (2900518163668125, 343011798212528, [
  (59126760,2851883276500703,0), (228546479,2871088204476214,1), (468897660,798500576507078,0), (732722760,2575643451389453,1), (817942979,937409428697464,1), (1368046379,2419896490127839,1),
  (1532430900,729747553368278,0), (1768189500,343011798212528,1)
])

set_option maxRecDepth 4096 in
private def orb311 : Orbit := (2900518163668125, 544136944384478, [
  (67359600,1676720227340603,0), (252598500,2615935632718853,1), (740955600,1400480402229353,0), (1370230139,1269794967933214,1), (1768189500,544136944384478,1)
])

set_option maxRecDepth 4096 in
private def orb312 : Orbit := (2900518163668125, 580714154428853, [
  (252598500,2652512842763228,0), (319958100,884577962051228,1), (488357100,2265777087607478,1), (505197000,1823793367429478,1), (788488139,2817502288467589,0), (1161953100,1989537262496228,0),
  (1768189500,580714154428853,0)
])

set_option maxRecDepth 4096 in
private def orb313 : Orbit := (2900518163668125, 740125278801353, [
  (67359600,1872708561757478,0), (488357100,2425188211979978,1), (740955600,1596468736646228,1), (918614639,123345100870714,0), (1414551600,1320228911534978,0), (1582950600,2701428037091228,1),
  (1768189500,740125278801353,1)
])

set_option maxRecDepth 4096 in
private def orb314 : Orbit := (2900518163668125, 837846481755728, [
  (604780139,1109291986544464,0), (1094593500,1114086306866978,1), (1582950600,2799149240045603,1), (1768189500,837846481755728,1)
])

set_option maxRecDepth 4096 in
private def orb315 : Orbit := (2900518163668125, 891627314461328, [
  (148832640,2454881639043278,1), (158970719,143811354053089,0), (401431140,1626162163709528,0), (551901719,788370945979339,0), (1102005119,2270858007409714,0), (1106087400,1694915186848328,1),
  (1622511000,2643338586396953,0), (1730694719,2722049721758089,0), (1768189500,891627314461328,1)
])

set_option maxRecDepth 4096 in
private def orb316 : Orbit := (2900518163668125, 1301667342258728, [
  (591002039,1097827487873839,1), (1094593500,1577907167369978,1), (1768189500,1301667342258728,0)
])

set_option maxRecDepth 4096 in
private def orb317 : Orbit := (2900518163668125, 1411071415286978, [
  (168399000,2792270540843228,1), (841995000,2516030715731978,1), (1569247139,398493068965714,0), (1751349600,1853055135464978,0), (1768189500,1411071415286978,0)
])

set_option maxRecDepth 4096 in
private def orb318 : Orbit := (2900518163668125, 1458021266985728, [
  (420997500,2010500917208228,0), (796142639,960253503826339,1), (1768189500,1458021266985728,1)
])

set_option maxRecDepth 4096 in
private def orb319 : Orbit := (2900518163668125, 1578993940607528, [
  (185238900,2518209345985778,0), (342343379,2603328468857839,0), (480124260,1739826905450078,0), (1167498479,476281815501214,0), (1279832400,2794449171097028,0), (1299398760,2612393972071328,0),
  (1515591000,2407713415941278,0), (1560429479,1120841407427464,0), (1574717760,2016066730561328,0), (1768189500,1578993940607528,1)
])

set_option maxRecDepth 4096 in
private def orb320 : Orbit := (2900518163668125, 1747690933396853, [
  (1094593500,2023930758508103,1), (1203362039,2209883858924464,1), (1768189500,1747690933396853,0)
])

set_option maxRecDepth 4096 in
private def orb321 : Orbit := (2900518163668125, 2242848090266228, [
  (437837400,2353344020310728,0), (1746831539,868537514461339,1), (1768189500,2242848090266228,1)
])

set_option maxRecDepth 4096 in
private def orb322 : Orbit := (3287253918823875, 16649679883451, [
  (2041200,1172416726817951,0), (10983719,367722918268513,0), (13024919,945606441735763,1), (14045519,662851869760888,0), (14930039,1103833507832863,1), (16971239,2110489281581488,1),
  (20275920,1587865895152151,1), (22210319,2402689629921388,0), (22317120,1886088441523901,0), (33436919,1150402422750388,0), (37383239,1886513012314738,1), (38782800,3253168642685576,0),
  (44663519,3185369134403263,0), (53848919,926426153483638,1), (54091800,1916735654795576,1), (54869519,1501216082071513,1), (57795239,1376688576193738,1), (61099920,3264594319773401,0),
  (62256600,1251612755729951,1), (63141120,3276968699290901,1), (66339000,561741097629326,1), (78450120,2512232045109401,1), (82532520,393119552737526,1), (87771600,977520249417326,0),
  (98755319,2491785162447388,0), (107163000,1095076854833576,0), (108961319,93011692980013,0), (113928239,1689760377986488,1), (121208519,3274464666929263,0), (123356520,2355696144213026,1),
  (129373319,1298276257984513,0), (131414519,875691197461888,1), (131521320,118408327449026,1), (134340239,3180873109845238,1), (139822200,435522426550826,0), (142747920,901087831930901,1),
  (145945800,329721481676201,1), (150805919,2220786251014138,0), (152953920,2963896897498151,0), (163296000,1721220458419076,1), (164073719,260065816466263,1), (165978839,2562154133970238,1),
  (168262920,2199160243316651,0), (169419600,1043723179835951,0), (184485719,1751178548325013,0), (184728600,278986525654451,1), (186769800,2149373989724576,1), (191736720,197604356361026,0),
  (195712319,498891341154013,0), (198638039,2375301003255988,1), (203877119,2667501351595888,0), (206161200,1981082428286576,1), (207823439,545130272617738,1), (208844039,119451617215738,1),
  (211128120,1744401796048526,1), (219050039,2580096984270613,1), (220070639,2154418328868613,1), (221091239,3157980507737863,1), (225552600,1669866783421451,1), (228478320,706191354530276,1),
  (229635000,122450624758076,0), (230276639,1327809777099613,1), (233717400,1290592051210076,1), (235758600,16649679883451,1)
])

set_option maxRecDepth 4096 in
private def orb323 : Orbit := (3287253918823875, 26342027218121, [
  (612360,658920308152721,1), (686999,1411700737262623,0), (1707599,1843566582423373,1), (10280639,2841436546714573,1), (11913599,159413530091623,0), (21432600,2871830597267246,0),
  (22119599,1619590313156623,1), (33754439,1912120644950323,0), (34700400,1808871396713996,1), (42865200,2001292998211121,1), (43552199,1255783555342123,1), (44981039,659833437779323,1),
  (45518760,502384407256346,0), (53145839,2828443448221198,1), (55799399,1149982610467498,0), (58786560,582817874120096,1), (63964199,2461048120346623,1), (64372439,1576156241050198,0),
  (64910160,334092845818346,1), (66339000,2715294696370871,0), (74578439,2607560773833823,0), (75599039,323869033879198,1), (77565600,210720282028871,0), (79606800,1652335495817621,1),
  (80219160,3142458277314971,0), (85730400,3118699468641371,0), (85805039,1355273566662823,0), (86417399,3243727624828498,0), (87846239,2076081173557198,0), (88383960,1762714961113721,1),
  (92466360,2930856387565721,1), (95602799,556012393627498,0), (98052239,1106548538361073,0), (106829399,2590979105280373,1), (109204200,2546384415956996,1), (109278839,3141515250013948,1),
  (122472000,54184381132496,0), (125125560,2985922376418596,0), (127166760,3141220839363221,0), (130636800,2962163567744996,0), (131249160,1307956513845596,1), (133290360,1606179060217346,1),
  (138876239,1087368250108948,0), (139488599,260264723159248,1), (141863400,457589153402996,0), (144516960,2388858564699221,0), (146558160,971992109945471,1), (150028200,3079720173161246,0),
  (150640560,2283057619824596,1), (152144039,841736816686573,1), (163296000,3017229556597871,0), (167378400,3184902399059996,1), (171127199,2357103332399623,0), (173502000,220619785642871,0),
  (173576639,1192550476007698,0), (181333199,1530494780630623,1), (183782639,2652727259072698,1), (190852200,182877928114496,1), (193505760,113210171430971,1), (193988639,253953789605323,1),
  (194600999,856091096926873,1), (194934600,2923184272264871,1), (195009239,1400440051901698,1), (204806999,1887495629710498,1), (205215239,2288920501258198,0), (210855960,647164647611096,1),
  (213992399,629021232780748,1), (215421239,890615615780698,0), (216367200,1480950339500246,1), (219020760,2840523417087971,1), (224198399,2089198015845748,0), (226239599,3095853789594373,1),
  (226647839,2925582327433573,1), (232288560,1777564216534721,1), (233717400,2157828899107496,1), (235758600,26342027218121,0)
])

set_option maxRecDepth 4096 in
private def orb324 : Orbit := (3287253918823875, 33494549525051, [
  (2109359,708597790231138,0), (10274040,2373035989035326,0), (16397640,2696007294442076,0), (19391519,2981070092756563,1), (23541959,916487366125138,1), (25515000,331098376920926,1),
  (27556200,200548673011301,1), (32727359,1658950137175138,1), (39803519,3185866073771188,1), (40824000,566830306729301,0), (44974559,552680608310638,1), (46947600,3176586946970051,0),
  (51030119,1933578866600188,0), (54159959,3010232380486138,1), (55180440,2216500088138951,1), (60215519,2961889804504438,1), (62256719,681291659429188,0), (81648000,957241980506426,0),
  (87771600,2852378203611551,0), (89812800,3007676666556176,1), (89880840,3284409040499201,0), (98045759,1428167959173763,1), (103080719,3234744872865313,1), (107163000,2255314391892176,0),
  (108251759,1887876158248888,0), (114307319,1982457665694313,1), (115395840,1295227533061076,0), (116348519,3274961606297188,0), (119478359,635588951077888,1), (126554400,800706079610051,1),
  (139890359,3127170266926513,0), (140910840,1735755443884076,0), (145945919,2221283190382063,0), (147987000,358940730835301,1), (147987119,1512849963005188,0), (151116959,1874883059755513,1),
  (152069400,2098778490995801,0), (156151800,3266919917447801,1), (157172519,968995983211063,1), (166425840,1032890687290076,1), (167378400,762345503105801,1), (171528959,2079679040770138,0),
  (180646319,1611844999145188,1), (181734840,2840787534796826,1), (185817240,1579219542987701,0), (193982159,2862358545252013,0), (196975800,1942242590099426,1), (201058319,959096479597063,0),
  (202078919,2534354992174813,0), (203167559,603415564332388,0), (205208640,982155731268326,1), (207249840,2852543195338451,0), (209291040,2150297157720326,0), (211264319,1132956511817938,1),
  (220449600,3227940621967676,0), (220517640,2932976662202201,0), (221470319,163423876621813,1), (224600040,2814801337810076,1), (226641359,1960884997402138,1), (228682440,2267853763136576,0),
  (231676200,723366207625676,1), (233717519,1915636016299813,0), (234806159,2128557839864263,1), (235758600,33494549525051,1)
])

set_option maxRecDepth 4096 in
private def orb325 : Orbit := (3287253918823875, 311791595011511, [
  (5035079,627936084811843,0), (6055679,2203194597389593,0), (8164800,2648074447915511,0), (15241079,801796117032718,1), (16669919,2635555417731043,1), (17690519,2209876762329043,0),
  (18302879,811076901670843,1), (18779040,2512327504608536,0), (22861440,679063179090911,1), (26875919,951402365399293,0), (36673679,1867230193489468,0), (38170440,343098775190786,0),
  (38782800,3119538307532261,1), (39123119,130981003389043,0), (39735479,1733586894700468,1), (58514519,2047772390649793,0), (59603040,3045663261812786,0), (60555719,481794662710168,1),
  (63685440,2355791603712161,1), (65726640,2368165983229661,0), (66339000,2857820180737136,0), (70421400,2167948522636511,1), (71374079,1114867918825468,1), (80967719,2830451895131668,0),
  (81580079,145335283629343,1), (81648000,2950628027118386,1), (82600679,3149834630478343,1), (89200440,2653395431108036,1), (93214919,2724650950257043,1), (103012679,3211706528065843,0),
  (104509440,2889127360916411,0), (106550640,2043957239871161,1), (107163000,3248231854514261,0), (109204200,3117682150604636,0), (112198079,1953232131136093,0), (114239279,1959419320894843,1),
  (115327800,2011412621740136,0), (123424679,700944923965093,1), (125942040,1446893428151786,0), (133630679,2161121707030093,1), (134038919,418685327170918,1), (136080119,2997506018617918,1),
  (143292240,2123771987759036,1), (145265519,2453652038823793,1), (146898479,1915490273607718,1), (147987000,3209871278010011,0), (164724840,2825399306401286,0), (165677519,3087220270119793,0),
  (167718719,3236331543305668,0), (169419600,2482257762381011,1), (172889640,3160744991325536,1), (174930840,2458498953707411,0), (175543200,804291899808011,0), (176904119,1834933062948793,1),
  (177924719,408785823556918,1), (187722479,1181689568219968,1), (188130719,582645855777793,0), (190852200,468327495907886,0), (194322240,2576055559123661,0), (196975800,2935160052721511,1),
  (199357319,2617612567430668,1), (201058200,2388212478048011,0), (209563319,1648079932234543,0), (209631240,2668863405504911,0), (210175679,1964369072701843,0), (211672440,2681237785022411,1),
  (215754840,1133821626359036,1), (218408400,2493394703946761,1), (220381679,1280684604359968,1), (220449600,647755998911636,1), (222490800,945978545283386,1), (232016519,2430759436716418,0),
  (233105040,1810700185966286,1), (235758600,311791595011511,0)
])

set_option maxRecDepth 4096 in
private def orb326 : Orbit := (3792985290950625, 53050780970443, [
  (1496880,2063132298121843,0), (43108200,3611788614380818,0), (61236000,1491572399879818,0), (91854000,1798552199448568,0), (104344200,2246799366065818,0), (110224919,2371817562714959,1),
  (118797959,3120619823579309,0), (122472000,1445882383199818,0), (124513200,3632197275105193,1), (166834080,3687840735002218,0), (197452080,2345696495027218,1), (216367200,3563662250085193,0),
  (228070080,2652676294595968,0), (232696919,2655952353943709,1), (296994719,3489509595749459,0), (303118319,3058452844634084,0), (311691359,1993218662000309,1), (352107000,779807608786693,0),
  (395215200,3678895826379568,0), (431713919,2911530884747459,0), (440286959,197172662569934,0), (474579000,1348077191244193,0), (476620200,1720355639651443,1), (488323080,1633931703934093,0),
  (537856200,1674665622971443,0), (554185919,1711454040386834,0), (618483719,3039748494055709,0), (624607319,1454304915259709,0), (633180359,883807944489059,1), (697312800,3695363269891318,1),
  (716704200,1624986795311443,1), (727930800,1528657010144443,0), (753202919,2461769783053709,1), (761775959,736885984602434,1), (779194080,757254508886593,0), (789166800,163667761829443,1),
  (798109200,1645395456035818,0), (875674919,602043322875584,0), (901666080,665874475526593,0), (946096319,2158930641246584,1), (946339200,2608036060442068,0), (954669359,3072645306065309,1),
  (976957200,2420278648147693,1), (996581880,2969793566615593,1), (1025703000,2585991080667943,0), (1038193200,2704413439376443,1), (1074691919,2836570701131834,1), (1083264959,287124882908684,1),
  (1119598200,1075698060557068,1), (1131301080,1813836144611593,1), (1150216200,3526539111532693,0), (1197163919,2790880684451834,0), (1237210200,247147229805193,1), (1253773080,1887368515205968,0),
  (1261461719,2470051098576959,0), (1276158359,3777271032052184,1), (1316574000,1709313885620443,1), (1340290800,2555968478933818,0), (1370908800,1708561450821943,0), (1379306880,870194518867468,1),
  (1390300200,3431170267192693,0), (1396180919,1892072387574959,1), (1401526800,3334840482025693,1), (1404753959,661925800986809,0), (1471160880,3275345553163093,0), (1514026080,3507222387814093,1),
  (1518652919,3495506410438709,1), (1575262080,2472057947407843,1), (1582950719,1360640381065709,1), (1589074319,269934014132834,1), (1597647359,29261851270934,0), (1608941880,2183068591906843,0),
  (1638063000,3613302549457318,0), (1670177880,982991747546218,1), (1699299000,599189261598568,0), (1726242959,3510412778380559,1), (1731413880,3246075386227468,1), (1760535000,3027185304234193,0),
  (1762031880,1244281530434968,1), (1774279080,674441353654093,0), (1835515080,1453313356745968,1), (1849570200,1109546294640193,0), (1866133080,2090117964223468,1), (1910563319,3778070607344084,0),
  (1910806200,2053330701686443,1), (1919136359,1888274404938434,0), (1928934000,1582238526729193,1), (1991666880,1732593583702468,0), (2022284880,3688697422814968,0), (2039158919,2971499031639959,1),
  (2047731959,2401002060869309,1), (2051406000,666296473597318,0), (2065150080,2436362621876593,0), (2075122800,1348038662956318,0), (2083520880,1334233750773718,0), (2114138880,1641213550342468,1),
  (2114683200,827972501370193,0), (2187622080,1520420568744718,1), (2225928719,461118177678209,0), (2237155200,1396242083827693,1), (2240625359,1603425707199059,0), (2281041000,1979170546636693,1),
  (2282537880,196266772837468,1), (2313155880,3636582247539343,1), (2360647919,3676124757626834,0), (2374936200,1623264354206443,1), (2405009880,1259273567158093,1), (2483119919,1321661085585584,1),
  (2547417719,506094287847584,0), (2553541319,1394336768367209,0), (2562114359,2472963837140309,0), (2656864800,2728019947994443,1), (2676256200,2471679916912693,0), (2690709959,1501479857481809,0),
  (2725002000,2472479945478568,0), (2804608919,2191199215526834,1), (2814037200,1379402955656443,0), (2849515200,1269166724936443,1), (2875030319,944575666673459,0), (2883603359,3012677159172809,0),
  (2893401000,1027533167973568,1), (2894897880,3037614685124968,0), (2905891200,1805605142499568,0), (2917117800,1709275357332568,1), (2936509200,2442409749977068,0), (2978353800,344286109017568,0),
  (3003625919,1787128130513084,0), (3012198959,1546455967651184,1), (3017914200,3617205238382068,1), (3039589800,2277544939790068,1), (3090853080,846492822714718,1), (3109768200,3713582617316443,1),
  (3121471080,493823006465968,0), (3126097919,2730912537559334,1), (3135526200,2788654407630193,1), (3166144200,2600896995335818,1), (3190395719,2080258143775709,0), (3205092359,2562916057479059,1),
  (3207988800,832598162285068,1), (3216386880,983705654056843,1), (3269224800,1776382569331318,1), (3325114919,1502279432773709,0), (3333687959,3405468521318684,0), (3337362000,3334879010313568,0),
  (3338858880,1551975236514343,1), (3381724080,464552839530343,1), (3400639200,3661467442040818,1), (3442960080,2067986862394093,0), (3447586919,2281151435865584,1), (3461875200,647354154182068,0),
  (3518008319,374878271194709,0), (3518251200,2832916611288943,0), (3529477800,2736586826121943,1), (3536379000,53050780970443,1)
])

set_option maxRecDepth 4096 in
private def orb327 : Orbit := (3792985290950625, 146916870991993, [
  (165337200,2431274923689868,0), (183782639,2264893404930284,0), (260253000,2921157571280743,0), (290871000,3557962178758243,0), (312378239,2942533464815534,0), (333736200,986328146184868,1),
  (505271639,2309869515099659,1), (633867239,1998035151258659,0), (685843200,888522954229243,1), (826760639,375896777816534,1), (872613000,155483749119493,0), (903231000,3101062011958243,1),
  (955356239,888624433747409,0), (976714200,3145181434314868,1), (1007332200,2792511618066118,1), (1129804200,2206394372842993,0), (1163484000,1917405017341993,1), (1255338000,2013782396276368,0),
  (1298203200,761447595337993,0), (1316574000,3452304015185743,1), (1328821200,573690183043618,1), (1359439200,2694706426110493,1), (1451293200,2296346593181743,1), (1469738639,960586210018409,1),
  (1598334239,3782087521310534,1), (1638063000,3377343831570118,0), (1668681000,1375549975777618,0), (1791227639,1500299532050909,1), (1919823239,34078340529284,0), (1941181200,776439632061118,0),
  (1971799200,2567631067219243,0), (1990170000,1465502196116368,0), (2002417200,2379873654924868,0), (2241312239,1893090894196784,1), (2262670200,206742236582368,0), (2354524200,2611893270877993,1),
  (2385142200,1764486242766118,1), (2434205639,1425339348435284,0), (2541294000,1549029257859493,1), (2562801239,1608242196457409,0), (2584159200,1945818496464868,0), (2602530000,1833164049088243,1),
  (2755694639,480841034878409,0), (2884290239,2477780326398659,1), (2924019000,933641845700743,1), (2936266200,2012925708463618,0), (2954637000,2559920876904493,1), (3028120200,625091451808618,0),
  (3058738200,3570669714647368,1), (3077183639,3164415608317784,0), (3123036000,1114974099399493,1), (3153654000,1751778706876993,0), (3184272000,3542970142035118,0), (3205779239,3017493648431159,1),
  (3398672639,1560267678943409,1), (3527268239,2567732546737409,0), (3536379000,146916870991993,1)
])

set_option maxRecDepth 4096 in
private def orb328 : Orbit := (5478756531373125, 19436934121624, [
  (1069200,1577341852566499,1), (5151719,3561421506345212,0), (14132999,242860407342062,0), (18283320,5292460567173799,0), (32416319,139993958181587,0), (56133000,2367475447567249,0),
  (113335200,794662348084624,1), (133455719,3896855579694587,1), (148852199,5252009236026062,1), (153002520,4353245161795549,0), (169468200,3142700861530249,0), (207230519,117631686624962,0),
  (224532000,3932834456530999,1), (238664999,4938937434233312,1), (242815320,3727101558210049,1), (261118199,2121291218098562,1), (263363519,4031029209034337,0), (298948320,596383540282549,1),
  (301854719,4679535084176462,1), (317251199,555932209134812,1), (321401520,439847639386174,0), (325571400,489044636810749,1), (357987719,3114176075212712,0), (371547000,1733877753462874,1),
  (375629519,900311191106837,1), (392931000,19436934121624,0)
])

set_option maxRecDepth 4096 in
private def orb329 : Orbit := (5478756531373125, 37379784421999, [
  (11226600,2698490099660374,0), (12295800,4256395018105249,0), (56133000,2385418297867624,0), (67359600,5046528613105999,1), (68428800,1125677000177749,0), (84466919,4845351769710962,0),
  (85642920,4840795714785049,0), (102108600,3630251414519749,1), (108096120,4684259813888674,1), (123492600,1915810595178499,1), (124561800,3473715513623374,0), (129373319,4688815868814587,0),
  (147015119,2474950984708712,1), (168399000,1602738793385749,1), (169468319,5136061299947087,1), (185506319,3123456859850837,0), (196732919,1714633751783462,1), (197908920,4058116210303174,1),
  (203148119,909591975744962,0), (241639319,1558097850887087,1), (252865919,149274742819712,0), (257035799,2913251507218562,1), (259281119,4822989498154337,0), (281734319,2005343282019587,0),
  (297772319,5471495373296462,1), (308998919,4062672265229087,1), (336798000,3168097802349499,0), (346848599,2600179705425812,0), (348024600,350451586214749,1), (369301799,5261290020664187,1),
  (382773600,4412930919001624,0), (392931000,37379784421999,0)
])

set_option maxRecDepth 4096 in
private def orb330 : Orbit := (5478756531373125, 96458607775549, [
  (15445199,2271392441645837,0), (50145480,1390488721852249,0), (98842799,2763362415891587,0), (105257999,1958320639853087,1), (128731680,3581991334401499,0), (143749199,2606826514995212,1),
  (161390999,392961630889337,0), (183844199,3054071946127712,1), (211108799,5111400929337212,0), (228701880,4059053127609499,0), (248958479,3648908369533937,1), (258211800,1035674013153799,1),
  (274677480,5303886244261624,0), (280665000,879138112257424,1), (296061480,3589445424920374,0), (297130680,5147350343365249,0), (329789999,1175641135371212,0), (340967880,3276373623127624,0),
  (353263680,2016632325437749,1), (361224479,518190351606437,1), (383677679,3179300666844812,0), (392931000,96458607775549,0)
])

set_option maxRecDepth 4096 in
private def orb331 : Orbit := (5478756531373125, 130806349779124, [
  (90882000,1062567664638499,0), (108028199,4562137577925437,1), (130549320,4621150478349424,0), (132726719,3654229352726462,1), (147015000,3410606178084124,1), (153002520,4464614577453049,0),
  (188859719,2088870343762712,1), (209135520,1333896559525549,1), (253973999,2683706767168937,0), (261030719,3989663426075837,1), (310106999,1118347758205187,0), (332560199,3779458073443562,0),
  (355081320,3055791469385674,0), (392931000,130806349779124,1)
])

set_option maxRecDepth 4096 in
private def orb332 : Orbit := (5478756531373125, 185224156847749, [
  (17214120,3900342871455049,1), (39667320,3743806970558674,1), (40619999,722986332621062,1), (43837200,3793003967983249,1), (73347120,769624853527549,0), (95800320,613088952631174,1),
  (98998319,1067365314593087,1), (112266000,4881301183738999,1), (129480120,3117663366973174,0), (148716119,307048081667837,0), (151933320,2961127466076799,1), (211264319,3415403828038712,0),
  (242698799,2757953044273937,0), (265151999,5419063359512312,0), (279595800,4888755274257874,1), (298831799,1192594035310187,1), (305888519,2498550694217087,0), (321284999,3853704350548562,1),
  (354012120,1552304358009424,1), (354964799,5105991557719562,1), (377417999,2288345341584812,0), (392931000,185224156847749,0)
])

set_option maxRecDepth 4096 in
private def orb333 : Orbit := (5478756531373125, 270018119350999, [
  (865199,2108916838581062,0), (41601719,4667160704658962,1), (90882000,1201779434210374,0), (112266000,4966095146242249,0), (242815320,3977682743439424,1), (281530199,5239634856508562,1),
  (322266719,2319122191213337,1), (355081320,3195003238957549,1), (362361719,2766367622345837,0), (392931000,270018119350999,1)
])

set_option maxRecDepth 4096 in
private def orb334 : Orbit := (5478756531373125, 291355085176174, [
  (9117479,1242091553380187,0), (16174199,2548048212287087,0), (33815999,334183328181212,1), (50145480,1585385199252874,1), (87703679,2337842859654812,1), (89812800,5143968012963799,0),
  (106278480,3933423712698499,0), (116435880,5036629109491999,1), (128731680,3776887811802124,1), (139666799,3487263617665337,1), (168399000,1856714094139924,1), (177516479,2024771057862062,1),
  (183795480,4567021406802874,0), (184573199,3330727716768962,1), (202078800,4361288508481924,1), (228701880,4253949605010124,0), (251932799,356545599737837,1), (258347999,5030260355072462,0),
  (280801199,2212614138937712,0), (336934199,647255129973962,1), (352194480,653623884393499,0), (353263680,2211528802838374,1), (368368679,5468560877582312,1), (392931000,291355085176174,0)
])

set_option maxRecDepth 4096 in
private def orb335 : Orbit := (5478756531373125, 332479273105999, [
  (10157400,1435684669899499,0), (16329719,2614781473256462,0), (21384000,4096794985137874,1), (32367719,602177033160212,1), (50009519,3867068680427462,1), (122423400,653005165417624,0),
  (155860319,1541392438538462,1), (160030199,4305369202937312,1), (193709999,78899878735187,0), (245916000,2531435976174124,0), (246985200,4089340894618999,0), (256899719,5298254060051462,0),
  (268126319,3889430951984087,0), (280665000,1115158777587874,0), (286652520,2169167176956799,0), (296994719,266742959810837,1), (313032719,3732895051087712,1), (320332320,4673741591298799,1),
  (330674519,1519030166981837,1), (358182000,1748756471692249,0), (359251200,3306661390137124,1), (392931000,332479273105999,1)
])

set_option maxRecDepth 4096 in
private def orb336 : Orbit := (5478756531373125, 378816413930974, [
  (65393039,3842078326363787,0), (99072839,5094365533534787,0), (112266000,5074893440822224,0), (121526039,2276719317400037,0), (168399000,1944175422894724,1), (177659039,711360308436287,0),
  (280665000,1161495918412849,1), (289925039,3059398821881912,1), (336798000,3509534431858474,0), (346058039,1494039812918162,0), (359251200,3352998530962099,1), (392931000,378816413930974,0)
])

set_option maxRecDepth 4096 in
private def orb337 : Orbit := (5478756531373125, 425287119487249, [
  (32455199,503341096185437,1), (39667320,3983869933198174,0), (56133000,2773325632932874,0), (118253520,696616014374299,1), (225552719,378112375468337,1), (281685719,4291509897877712,0),
  (315365519,65040573675587,1), (346799999,4886346321283937,1), (359251200,3399469236518374,0), (392931000,425287119487249,0)
])

set_option maxRecDepth 4096 in
private def orb338 : Orbit := (5478756531373125, 522359216333974, [
  (10280639,4181755044119162,0), (112266000,5218436243225224,1), (290945639,1833716530673537,0), (392931000,522359216333974,1)
])

set_option maxRecDepth 4096 in
private def orb339 : Orbit := (5478756531373125, 527308968140974, [
  (56133000,2875347481586599,1), (141938039,2842847180325662,0), (198071039,1277488171361912,0), (392931000,527308968140974,0)
])

set_option maxRecDepth 4096 in
private def orb340 : Orbit := (5478756531373125, 534733595851474, [
  (33679800,3039308010193474,1), (53145839,4244245660682537,0), (86825639,17776336480412,1), (89812800,5387346523639099,1), (142958639,3931173858889787,0), (168399000,2100092604815224,0),
  (202078800,4604667019157224,0), (277677839,3461566156200662,0), (311357639,4713853363371662,0), (336798000,3665451613778974,1), (389943839,330848138273162,0), (392931000,534733595851474,1)
])

set_option maxRecDepth 4096 in
private def orb341 : Orbit := (5478756531373125, 591433788475549, [
  (46063199,517324145040212,1), (62101199,3983476236317087,0), (72598680,1728928001655874,0), (167310479,5025558090855812,0), (224532000,4504831310884924,1), (296061480,4084420605620374,0),
  (304274999,986931847729337,0), (330810480,2668143407034124,1), (335709479,329481063964562,0), (392931000,591433788475549,1)
])

set_option maxRecDepth 4096 in
private def orb342 : Orbit := (5478756531373125, 701787719337724, [
  (56133000,3049826232783349,1), (81722639,2539056163171037,0), (137855639,973697154207287,1), (168399000,2267146728301474,1), (258211800,1641003124715974,0), (272574839,504089451518162,1),
  (362387639,191017649725412,0), (392931000,701787719337724,0)
])

set_option maxRecDepth 4096 in
private def orb343 : Orbit := (5478756531373125, 777890153370349, [
  (56133000,3125928666815974,1), (83763839,4865439512461037,1), (190852200,2186713261437724,0), (218483039,4395831809771912,0), (274616039,2830472800808162,1), (392931000,777890153370349,1)
])

set_option maxRecDepth 4096 in
private def orb344 : Orbit := (5478756531373125, 820359809549299, [
  (1885799,610220379846587,1), (4169880,869556806973874,1), (60302880,3217595320419499,0), (62188679,1808838135281687,1), (145945800,2542254719409424,1), (208134479,5409163855898312,0),
  (264267479,3843804846934562,1), (336798000,3951077827476799,0), (338683799,2175579388810337,1), (392931000,820359809549299,0)
])

set_option maxRecDepth 4096 in
private def orb345 : Orbit := (5478756531373125, 1264821987383974, [
  (22527839,1370296017743162,1), (56207639,2622583224914162,1), (224532000,5178219509793349,1), (258211800,2204037392762224,0), (280739639,1839903720432287,0), (336798000,4395540005311474,1),
  (336872639,274544711468537,1), (392931000,1264821987383974,1)
])

set_option maxRecDepth 4096 in
private def orb346 : Orbit := (5478756531373125, 1410220946714599, [
  (145945800,3132115856574724,1), (150102839,2790256067376287,1), (296048639,911825256619787,0), (336798000,4540938964642099,1), (352181639,4825222779029162,1), (392931000,1410220946714599,0)
])

set_option maxRecDepth 4096 in
private def orb347 : Orbit := (5478756531373125, 1690500642785974, [
  (129690839,651963286752287,1), (190852200,3099323750853349,0), (320543039,4095753106472537,1), (336798000,4821218660713474,1), (354222839,5348040313643537,1), (359251200,4664682759817099,1),
  (376676039,2530394097508787,1), (392931000,1690500642785974,0)
])

set_option maxRecDepth 4096 in
private def orb348 : Orbit := (5478756531373125, 2531958449975974, [
  (24569039,1552818115626287,0), (56133000,4879996963421599,0), (361367039,3118177124590037,1), (392931000,2531958449975974,0)
])

set_option maxRecDepth 4096 in
private def orb349 : Orbit := (5478756531373125, 2892052893935224, [
  (326666639,1914149997537287,0), (349119839,4575260312775662,0), (370477800,3048588794831599,1), (392931000,2892052893935224,0)
])

set_option maxRecDepth 4096 in
private def orb350 : Orbit := (9861761756471625, 94591486464623, [
  (38578680,8872728828588773,1), (42939839,3494252730618724,0), (57024119,720411817975924,0), (60085919,6493059862889674,1), (63147719,9693074406115174,1), (64297800,8007388468929998,1),
  (87642119,8280538984192549,1), (102876480,3922358302612898,0), (127445519,7432275268267924,1), (128595600,5200879194360998,1), (171535439,6261782709707599,0), (188681519,9689362092259924,1),
  (192893400,6682092422605748,0), (205215239,6731390412396724,0), (231472080,1739517755725898,0), (235833239,4429755822141724,1), (257191200,6448216649724998,1), (269513039,4899363524830849,0),
  (272574839,7670605817774974,1), (283597319,1267978111625299,1), (289720919,1236423443855674,1), (295769880,1934414233126523,0), (300131039,7314223687670974,1), (306254639,8140213520464099,0),
  (333810839,7783831390360099,0), (339934439,8609821223153224,0), (360067680,8132122214466398,0), (381574919,334331177029924,0), (384636719,2676801219692674,1), (385786800,9839415356495873,0),
  (404232239,6777794335587349,1), (424365480,4039296189053273,0), (442810919,18784499333674,1), (450084600,2316411328831748,0), (462406439,5406094366072474,0), (476490719,488392202022799,1),
  (488663280,2090331415047023,1), (496086239,5875702068761599,1), (499148039,8218172111424349,1), (513232319,2014153196530549,1), (514382400,7656574809608873,1), (532827839,8687779814113474,1),
  (546912119,2483760899219674,1), (552961080,9145583896949648,0), (557322239,5560155391065349,1), (578680200,7851471287009498,0), (611209919,2366823012779299,0), (642978000,4187417511877748,1),
  (655299839,338785953656224,1), (661423439,8025131790951349,1), (669384119,8284251298047799,1), (672445919,8054087839022299,0), (681556680,531159595842023,0), (685917839,2324873866214974,0),
  (688979639,808393656345349,1), (703063919,8753859000736924,1), (707275800,94591486464623,0)
])

set_option maxRecDepth 4096 in
private def orb351 : Orbit := (9861761756471625, 96620884705493, [
  (13637279,9525206323442884,1), (15309000,7656748050922118,1), (23269799,2703010548348184,0), (28168560,1864424742575543,1), (38578680,4158263473734518,1), (50378879,8049561565981009,1),
  (53887799,2116464959218684,1), (56133119,6092476841986609,1), (64297800,2435378613512993,1), (70178519,6275323030761859,0), (77935079,8550723936439759,0), (79606800,4850238776353118,1),
  (86751119,9793653755670859,1), (87567599,2586072661907809,0), (92466360,7633360473634043,0), (106920119,3513361522455859,0), (111614879,9020331639128884,0), (114307319,2148143370783484,1),
  (118185599,6287249575592059,1), (121247399,3055680364596934,1), (128595600,7775542094290118,1), (134476319,8731018646009734,1), (140599919,3982969225144984,1), (143904600,6331452004597868,1),
  (147987119,2617751073472609,0), (167174280,9264551181630893,1), (174279719,4452576927834109,1), (182483399,8742945190839934,0), (187790519,1340715107266609,1), (192893400,7970438571690743,1),
  (207959519,4922184630523234,0), (219224999,7696072683659434,1), (221061960,2877886425058793,0), (231472080,884002653404018,1), (237148679,7301530324148134,0), (249842999,9682160596218184,1),
  (252904799,8165680386348559,1), (257191200,4306384796558993,1), (267766679,1140945481360759,1), (272500200,4577383707992243,0), (277399199,7181917214707309,0), (279644519,1296167341003609,1),
  (285359760,4359099653303543,1), (304508279,8240745729526384,1), (307200719,3083646462306484,1), (310262519,5854888755250609,1), (333493319,1917066564698359,0), (336798000,9488774938487993,1),
  (338188079,8710353432215509,1), (343942319,6324496457939734,1), (349657560,4125223880422793,1), (360067680,8991696113270018,1), (371867879,9179961134904634,0), (375376799,2818092277860934,1),
  (385786800,8126355753611243,0), (391667519,974138845464859,0), (394729319,3745381138408984,1), (401095800,1965770910823868,0), (405178319,6437722030524859,0), (405994799,516457687605934,1),
  (424365480,4041325587294143,0), (431470919,125875129540234,0), (433103879,5005464204676009,0), (436165679,3488983994806384,1), (450084600,5319846479042243,0), (459027119,1913354250843109,1),
  (465393600,7305934391600993,0), (470292599,3400925553135184,0), (475599719,5431684975752109,1), (476416199,4226915385928309,0), (478253160,7516422587193668,1), (488663280,6380083316101643,1),
  (489645119,4328214413683234,1), (500094119,3590377303548109,0), (514382400,6801059707286993,1), (523324919,4797822116372359,1), (524957879,7533549940101259,0), (529448519,5623811949165484,0),
  (542550960,9855180316001168,0), (574393799,2864496201051559,0), (592317479,8472765345479509,0), (593746319,3791785061599609,1), (593989200,3836777093869868,1), (598071719,4800591620359609,1),
  (605011799,5279356363891684,1), (617258880,2053381517807768,1), (618240719,1950477389395609,1), (624364319,6206645224439734,0), (631751519,5270199323048734,1), (638691599,5748964066580809,0),
  (642978000,5046991410681368,1), (658287000,9605712824928368,1), (681556680,8251089499147643,1), (685600319,2889692794773859,0), (690295079,7110346160602759,0), (696049319,5153261436608359,1),
  (707275800,96620884705493,0)
])

set_option maxRecDepth 4096 in
private def orb352 : Orbit := (9861761756471625, 938053943136458, [
  (8300999,9703906505823604,0), (25719120,5646752837135558,1), (45042599,6941944997517604,0), (53003279,5057203253207179,0), (64297800,1132950420537083,1), (123424679,9196433201810929,0),
  (126486479,8966269742785429,1), (128595600,7330658401876958,0), (139958399,3237055769978104,0), (154042679,6466026361274554,0), (154314720,9037951543906433,0), (157104479,9666040904500054,0),
  (170576399,3936826931692729,1), (173638199,3706663472667229,1), (184660679,1162986019049929,0), (192893400,3237832376463833,1), (207317999,4176271175356354,1), (218612520,1514947516242308,1),
  (240997799,4645878878045479,0), (245896679,1276211591635054,0), (271615799,5345650039760104,0), (282910320,6855110997019433,1), (299171999,6704356910781604,1), (319379879,3041416829806429,0),
  (321489000,8344120084360208,0), (329789999,4402722320526604,1), (343874279,771336907321054,1), (346936079,2685034699702429,0), (347208120,7050007474420058,1), (349997879,739782239551429,0),
  (366531599,7643572316159854,1), (377554079,1240944610010179,0), (385786800,9825333312604958,1), (411505920,3385953699288308,1), (427767599,7756797888744979,1), (450084600,9591457539724208,0),
  (475803720,9154889430346808,1), (492065399,6782315501741854,1), (495127199,8696013294123229,1), (503087879,9383905051501054,1), (514382400,8071265015999333,0), (528806999,9165620996812354,1),
  (540101520,7205924656340558,1), (578680200,3120894490023458,1), (604399320,4399415381771558,1), (607189079,1987119694915429,0), (623722799,6318276269835604,1), (631683479,6148623526650679,0),
  (634745279,4632143316781054,0), (642978000,5459652218830958,1), (654340799,6589275181268854,0), (665363279,6618231229339804,1), (668697120,5880628610016308,0), (684958799,6002729592139354,0),
  (691082399,7257491675213854,1), (702104879,5571358722159304,1), (707275800,938053943136458,0)
])

set_option maxRecDepth 4096 in
private def orb353 : Orbit := (16436269594119375, 85120899250577, [
  (12179279,5073295720799401,1), (15124439,14840994515253001,1), (28508879,13629560438174776,1), (40824000,2847701126532452,1), (55510920,10594905340806977,0), (69332879,1790372834806651,1),
  (73415279,7681196204112526,1), (75922920,14477366914422602,0), (89744879,10520497584402901,1), (96334920,9784383482410727,1), (115259879,13215018724338526,1), (115327800,7407041259755327,0),
  (124571520,1589244407287727,1), (132833639,10682996757714376,1), (137936639,11793597319410001,1), (156083879,7092794458055401,1), (185681279,9246555213076276,0), (193291920,14112322718656352,0),
  (209038439,10593488745871126,1), (224687639,3518231017081876,0), (229450439,12177409324111126,1), (239996639,16140098124931876,1), (242902800,15057501396449702,0), (267329279,5577551686137526,1),
  (273520800,16236161045491577,1), (283658879,15563057237784151,1), (300454920,4302533356158227,1), (308153279,8030772425481901,1), (309173879,1106688366464776,0), (313256279,2709789232956901,0),
  (318485520,15247465799728352,0), (319447800,12644497390537202,0), (326747639,15725556411095626,1), (331850639,14692295721384376,1), (336613439,10488306519972376,1), (339859800,13668477295610327,0),
  (341901000,6696133156474952,0), (349997879,5703770357216026,0), (352107000,11853155820393077,1), (360271800,12548595949276577,0), (370477800,554728601939702,0), (376999920,1174908933110102,1),
  (387205920,10619654099841977,0), (390821879,13873954433645401,1), (405236520,9416039452106477,1), (407617920,1638948165016352,0), (423364439,69078966237376,0), (425648520,4723056020094602,0),
  (438858000,8165590724178077,1), (446060520,10749378845117102,0), (447022800,8146410435925952,0), (457228800,2584126842809702,1), (459270000,5616468543573077,0), (473956920,5502848169355727,0),
  (477572879,3454726879910401,0), (477640800,5751967999289702,1), (484600439,13396285706584876,0), (487846800,904304823309077,0), (489703439,14506886268280501,0), (502193520,12314737854080852,1),
  (507170279,1320765132117526,1), (522479279,13942632239967526,0), (522605520,9050995256340227,1), (524986920,10563969392013227,0), (541073639,10203489551411251,0), (543979800,2469663832272827,0),
  (546021000,499662613086827,0), (554185800,7626686496190952,1), (556227000,1368962774191202,1), (564323879,3040185166074151,1), (566433000,12957569192329952,1), (566588639,14327251525618126,1),
  (568406279,8216388118244401,1), (584803800,2373762391012202,1), (587000639,1618763761145626,1), (596866439,14961644715548626,0), (609356520,11795013914345852,1), (625559879,2789603980844776,1),
  (653184000,7126142844708077,0), (668648639,2952103154156251,1), (678076920,15028026802951352,1), (695981279,12398928395159401,0), (698488920,11764284205210727,0), (712310879,3804303101279776,1),
  (716393279,11838987721992526,0), (736805279,10564426631690026,1), (741908279,15248129279063776,1), (748099800,12709462883004077,0), (750141000,10024841246682452,0), (758237879,7368124402319776,0),
  (778649879,13954387900509151,1), (790965000,2782735634065577,1), (821738639,14116887073820626,1), (842150639,12127705566382501,0), (844094520,13923407191355852,1), (852016439,3317353589581126,0),
  (854300520,5502641929697102,1), (855262800,2899673520505952,0), (865400879,7108262432452276,0), (867510000,5372074548102452,1), (867665639,5532161283555001,0), (874712520,809658497685227,0),
  (888077639,7116081861795001,0), (889895279,1005218454421276,1), (896086800,4233012913516577,0), (908334000,1703071021163702,0), (908489639,7270761605763751,1), (913252439,10927596992843626,1),
  (938767439,4332052710016126,1), (949313639,6865500676565626,0), (953638920,2768110295988227,0), (962425800,236088329364077,0), (976646279,16312325917568776,1), (992975879,7717700623689151,0),
  (995085000,13022534684796827,1), (999565920,15612716235153227,1), (1015497000,9044171669920577,0), (1030183920,8215930878567602,0), (1033799879,9456300945897901,1), (1036064639,7880199797000626,1),
  (1040389920,15516814793892602,0), (1056476639,9464120375240626,1), (1058294279,3353256967866901,0), (1058420520,7881616391936477,1), (1059314879,1431515828799151,1), (1063397279,2319996278155651,0),
  (1066342439,4226870484117376,0), (1068626520,3748573633091477,1), (1078832520,11764077965552102,0), (1081836000,15766553342802452,1), (1102248000,3212745322298702,0), (1106728920,5088306455519477,0),
  (1107166439,6680091223461751,0), (1112454000,10513629237623702,1), (1116934920,14533051622251352,1), (1124633279,9930239681418151,0), (1132681439,7230751111990501,0), (1178793000,85120899250577,1)
])

set_option maxRecDepth 4096 in
private def orb354 : Orbit := (16436269594119375, 1103265858807302, [
  (18445439,9726328894112926,0), (74503800,12808810163386427,1), (84709800,3673424484592052,1), (84784439,4869384933494176,1), (121526039,3575643554939551,0), (141938039,1586462047501426,1),
  (163296000,15726688853612927,0), (173502000,3732821506276052,0), (183708000,13177566673007927,0), (191947439,1751041295084176,0), (212359439,5478823124731051,1), (237874439,6029483013259801,0),
  (249101039,12760526751803926,1), (254204039,3151821056465176,0), (270459000,8060760742521677,1), (278623800,15187784625625802,1), (288829800,11054741866780802,1), (301077000,9239420391563552,1),
  (311283000,5106377632718552,1), (356264039,15359146450478926,1), (361367039,14325885760767676,1), (365449439,8782782455903551,1), (375580800,15942621776193302,1), (377622000,14687240974142927,1),
  (406198800,16406661008099552,1), (406273439,8377521526705426,0), (426610800,3138232570460177,1), (443015039,14229984319507051,1), (472612439,5664438817493551,0), (494991000,14322196778376677,0),
  (525609000,15500856427418552,0), (533773800,16196296556302052,0), (533848439,11130820969349176,1), (535815000,11367813668573552,0), (543979800,4202429208965177,0), (574672439,10725560040151051,1),
  (575693039,15235402655303926,0), (651142800,9399668606315177,0), (661423439,11740259160586051,1), (666526439,6419275968061051,1), (703268039,9413257092320176,0), (707350439,15304080461626051,1),
  (727762439,5454074365696051,0), (750141000,5326022869154177,1), (773689439,13305618169549801,1), (784916039,3600392313974551,0), (790019039,14715678715568926,1), (806274000,6891381878117927,1),
  (834850800,5037699826396427,0), (851255039,13750477113203926,0), (855262800,12493263485690177,0), (871667039,11761295605765801,1), (901264439,13200435943651051,1), (923643000,13672541853707927,0),
  (962425800,13402780380226427,0), (972631800,4982015118567677,0), (978830039,6499090715948926,1), (999242039,9512252128460176,0), (1020600000,7995795250054802,0), (1024757039,5060569097039551,0),
  (1028764800,6547374127531427,1), (1030806000,13152817913972927,0), (1038970800,13848258042856427,1), (1049176800,1854390695519552,1), (1069663439,15548474457096676,0), (1071630000,12342296055576677,1),
  (1085993039,9097710414623926,1), (1106405039,9252390158592676,0), (1115590439,12680712003916051,0), (1127763000,13907655064540427,1), (1137969000,6916130637152927,1), (1148175000,3497708295443552,1),
  (1152332039,15674693128175176,0), (1166545800,2203966916888927,1), (1172744039,7968548283652051,0), (1178793000,1103265858807302,1)
])

set_option maxRecDepth 4096 in
private def orb355 : Orbit := (16436269594119375, 1153057350231977, [
  (11226719,8115509426555626,0), (13608119,1011171905900251,1), (20412000,5035518923847602,0), (31638719,11843291256202501,0), (52050719,13427211834442501,0), (59535119,12435817795432126,1),
  (72462719,13581891578411251,1), (72802800,7592271971821727,1), (86751000,13901761848136352,1), (100359119,6313593529149001,1), (117369000,7934217325821977,0), (118389719,3567924953874376,0),
  (146286119,11306655664460251,1), (169759800,10490970373796102,1), (204120000,7105133898149477,0), (207522119,13199935730637751,1), (224532000,7414493386086977,1), (276922800,9971246434061102,0),
  (297334800,13853708007676727,0), (311283000,3726928289871977,0), (312303719,15756688778611876,1), (317746800,9160724575664852,1), (355509119,11820192414436501,1), (373539719,11218385090568751,0),
  (373879800,10726083584628602,1), (393951719,653758577503126,1), (414703800,13488663811910477,1), (418446000,12497269772900102,1), (428652000,13366569934004477,0), (491248800,11075659805997977,0),
  (506217719,2219117586466876,1), (567453719,9829360989729376,1), (569835119,2010403051938376,1), (595350119,1131822106195876,1), (639235800,3313830253646102,0), (656586119,3025102172373376,1),
  (676998119,4609022750613376,0), (682101119,3575762060902126,1), (695368800,4879189262609852,1), (700131719,3688575154170001,0), (715440719,14166581010613126,0), (750141000,8948916446256977,1),
  (763749119,3479860619641501,1), (789264119,6174381759577126,1), (790965000,10282255839267602,0), (802191719,7320455542556251,1), (836892000,15266037189940727,1), (843355800,12839008887241727,1),
  (868530719,6036613667615626,0), (870912119,8936961986859001,1), (909694800,8842084303089227,0), (930106800,12009925459569227,0), (937251119,6938499694782751,1), (940312800,7162262283588602,1),
  (950518800,12319284947506727,1), (995085000,10517369050100102,0), (1024002119,15099402986574001,1), (1027063800,1330835935966727,1), (1051218000,12082728059063852,0), (1067887800,2664175328977352,1),
  (1081836000,12546767290970102,0), (1103268719,4956949054713751,0), (1151577119,12850359509268376,0), (1178793000,1153057350231977,1)
])

set_option maxRecDepth 4096 in
private def orb356 : Orbit := (49308808782358125, 1, [
  (150028319,34673119229661413,1), (150805919,43838321270531288,1), (150980879,10258798425087713,0), (157104479,48400967130853838,0), (158970719,12513198240955913,1), (177659039,36620249452799513,0),
  (211264319,15192752274237038,0), (248958479,11676902317793213,1), (300131039,14810405553205763,1), (303895919,39086559535811288,0), (310194479,47936927898947588,1), (449841719,15919246203147788,1),
  (468530039,33594713660770763,0), (472469879,20003622295118963,1), (511077719,39316104275860913,0), (533530919,31958916933731288,0), (535889639,11523151634381888,1), (567453719,10254137408802788,0),
  (570447479,25709448690638213,1), (572313719,43418211085912163,1), (591002039,35367343526652638,0), (593989319,5457209188843913,1), (594941879,28207835915221463,0), (601065479,14897334587222588,1),
  (602931719,34749958233903413,1), (624607319,16083707599497038,0), (625559879,25971166817433338,0), (631683479,49106306763351338,1), (633549719,8930815370639663,1), (790019039,4750035005478263,0),
  (796142639,6446562437327513,0), (823624319,11192734095205163,1), (830700479,24920581996397588,0), (851255039,13139864318343263,0), (885637919,7309152934871288,0), (915478319,19489755561688913,0),
  (916430879,46528104790880213,1), (918614639,40377111074312513,1), (943109039,42875498298895763,0), (953172479,48131824376348213,1), (1087959719,40834322791424663,0), (1117631639,48349305078461888,0),
  (1146065879,45832045943020838,1), (1176508919,23578368405504413,0), (1176683879,24300625582570838,0), (1178867639,39588244380071888,1), (1184673719,15835719141404663,0), (1203362039,24935741593400138,0),
  (1237919879,47697483655283963,0), (1264598039,11886958392196388,0), (1412442479,21013371663746963,0), (1414308719,38722134059020913,0), (1435984319,761132161952663,1), (1436761919,31364946716891288,0),
  (1470684719,28954918454624663,0), (1498172879,12606836938533338,0), (1527838319,36928349896725788,0), (1536780719,40494763924902788,0), (1558456319,17540790787682663,0), (1586087039,13056337256600138,1),
  (1598016719,21014396969478413,1), (1818709319,38190536607510788,0), (1819661879,22351660808564588,1), (1825785479,19760465737600088,1), (1846340039,27274499322207638,1), (1850104919,97983271048163,0),
  (1852463639,16107859245615638,0), (1853409719,4212346609383413,0), (1876958039,1455356458943888,0), (1880722919,34306955447176913,0), (1880897879,39316935127057088,0), (1887021479,280098782175713,0),
  (1919505719,45766249599357788,0), (2051480639,32655498255392513,1), (2055420479,19064406889740713,0), (2109580319,26589555809854538,0), (2110532879,31373753873963,0), (2143334639,8794600950773138,1),
  (2198447039,15487902831788888,0), (2210376719,17014378790446538,0), (2236134719,908387278210913,1), (2372969639,3810819600100013,0), (2397464039,23460096835938263,1), (2431069319,40622102182699538,1),
  (2432021879,18351642629532713,1), (2438145479,9328863804347588,1), (2462464919,8961132600457538,0), (2465769719,4500050933165288,0), (2468763479,19955362215000713,1), (2492305319,14710151473054538,0),
  (2493082919,36738521022365663,0), (2493257879,48180084456466463,0), (2495441639,35597506985678138,0), (2519936039,3794114187751388,0), (2523875879,26648664096016463,0), (2527005719,30040770257285288,1),
  (2553541319,18812258283105788,0), (2556677639,39699613795729388,1), (2560617479,26108522430077588,0), (2700264719,36968065762415288,1), (2721940319,37596566390670788,0), (2722717919,29610878420285663,1),
  (2783953919,33712985230336913,1), (2792118719,32401919720457788,0), (2817876719,31302956968070288,0), (2848494719,37641732875909663,0), (2872043039,41316326479690763,1), (2875982879,38444541371073338,0),
  (2879112719,35405063778121538,0), (3040442039,10791825804897638,1), (3046565639,29639243248001888,1), (3047511719,4880563103328413,0), (3050505479,20335874385163838,1), (3052371719,12318301763555288,1),
  (3071060039,49288520483840138,1), (3077183639,10251684138958763,0), (3105617879,44180066277434588,0), (3108747719,19701976170414038,1), (3136235879,44087258431053338,1), (3138419639,27216958457451263,0),
  (3144225719,20615323230039038,0), (3162914039,38290790687662013,1), (3165901319,40538575120956413,0), (3169037639,12117121851221888,1), (3169983719,6653192969210288,1), (3337436639,30901429958786888,0),
  (3368054639,37240205866626263,0), (3371994479,40800004512229463,1), (3373860719,13487680627959038,1), (3396313919,6130493285829413,0), (3404478719,19826456535798413,0), (3427106879,45349445141838338,0),
  (3429290639,26335283916829388,0), (3430236719,33734522543259038,1), (3463848479,38377719721678838,0), (3515021039,39367361705684513,1), (3518008319,15888811122096413,0), (3518785919,25054013162966288,1),
  (3522090719,14161347741453413,0), (3536379000,1,0)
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

private def orbList_178 : List Orbit := [orb356]
private lemma orbList_178_ok : ∀ o ∈ orbList_178, OrbitValid o :=
  checkOrbits_sound (by decide +kernel)

private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73 ++ (orbList_74 ++ (orbList_75 ++ (orbList_76 ++ (orbList_77 ++ (orbList_78 ++ (orbList_79 ++ (orbList_80 ++ (orbList_81 ++ (orbList_82 ++ (orbList_83 ++ (orbList_84 ++ (orbList_85 ++ (orbList_86 ++ (orbList_87 ++ (orbList_88 ++ (orbList_89 ++ (orbList_90 ++ (orbList_91 ++ (orbList_92 ++ (orbList_93 ++ (orbList_94 ++ (orbList_95 ++ (orbList_96 ++ (orbList_97 ++ (orbList_98 ++ (orbList_99 ++ (orbList_100 ++ (orbList_101 ++ (orbList_102 ++ (orbList_103 ++ (orbList_104 ++ (orbList_105 ++ (orbList_106 ++ (orbList_107 ++ (orbList_108 ++ (orbList_109 ++ (orbList_110 ++ (orbList_111 ++ (orbList_112 ++ (orbList_113 ++ (orbList_114 ++ (orbList_115 ++ (orbList_116 ++ (orbList_117 ++ (orbList_118 ++ (orbList_119 ++ (orbList_120 ++ (orbList_121 ++ (orbList_122 ++ (orbList_123 ++ (orbList_124 ++ (orbList_125 ++ (orbList_126 ++ (orbList_127 ++ (orbList_128 ++ (orbList_129 ++ (orbList_130 ++ (orbList_131 ++ (orbList_132 ++ (orbList_133 ++ (orbList_134 ++ (orbList_135 ++ (orbList_136 ++ (orbList_137 ++ (orbList_138 ++ (orbList_139 ++ (orbList_140 ++ (orbList_141 ++ (orbList_142 ++ (orbList_143 ++ (orbList_144 ++ (orbList_145 ++ (orbList_146 ++ (orbList_147 ++ (orbList_148 ++ (orbList_149 ++ (orbList_150 ++ (orbList_151 ++ (orbList_152 ++ (orbList_153 ++ (orbList_154 ++ (orbList_155 ++ (orbList_156 ++ (orbList_157 ++ (orbList_158 ++ (orbList_159 ++ (orbList_160 ++ (orbList_161 ++ (orbList_162 ++ (orbList_163 ++ (orbList_164 ++ (orbList_165 ++ (orbList_166 ++ (orbList_167 ++ (orbList_168 ++ (orbList_169 ++ (orbList_170 ++ (orbList_171 ++ (orbList_172 ++ (orbList_173 ++ (orbList_174 ++ (orbList_175 ++ (orbList_176 ++ (orbList_177 ++ (orbList_178))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o :=
  forall_append orbList_0_ok (forall_append orbList_1_ok (forall_append orbList_2_ok (forall_append orbList_3_ok (forall_append orbList_4_ok (forall_append orbList_5_ok (forall_append orbList_6_ok (forall_append orbList_7_ok (forall_append orbList_8_ok (forall_append orbList_9_ok (forall_append orbList_10_ok (forall_append orbList_11_ok (forall_append orbList_12_ok (forall_append orbList_13_ok (forall_append orbList_14_ok (forall_append orbList_15_ok (forall_append orbList_16_ok (forall_append orbList_17_ok (forall_append orbList_18_ok (forall_append orbList_19_ok (forall_append orbList_20_ok (forall_append orbList_21_ok (forall_append orbList_22_ok (forall_append orbList_23_ok (forall_append orbList_24_ok (forall_append orbList_25_ok (forall_append orbList_26_ok (forall_append orbList_27_ok (forall_append orbList_28_ok (forall_append orbList_29_ok (forall_append orbList_30_ok (forall_append orbList_31_ok (forall_append orbList_32_ok (forall_append orbList_33_ok (forall_append orbList_34_ok (forall_append orbList_35_ok (forall_append orbList_36_ok (forall_append orbList_37_ok (forall_append orbList_38_ok (forall_append orbList_39_ok (forall_append orbList_40_ok (forall_append orbList_41_ok (forall_append orbList_42_ok (forall_append orbList_43_ok (forall_append orbList_44_ok (forall_append orbList_45_ok (forall_append orbList_46_ok (forall_append orbList_47_ok (forall_append orbList_48_ok (forall_append orbList_49_ok (forall_append orbList_50_ok (forall_append orbList_51_ok (forall_append orbList_52_ok (forall_append orbList_53_ok (forall_append orbList_54_ok (forall_append orbList_55_ok (forall_append orbList_56_ok (forall_append orbList_57_ok (forall_append orbList_58_ok (forall_append orbList_59_ok (forall_append orbList_60_ok (forall_append orbList_61_ok (forall_append orbList_62_ok (forall_append orbList_63_ok (forall_append orbList_64_ok (forall_append orbList_65_ok (forall_append orbList_66_ok (forall_append orbList_67_ok (forall_append orbList_68_ok (forall_append orbList_69_ok (forall_append orbList_70_ok (forall_append orbList_71_ok (forall_append orbList_72_ok (forall_append orbList_73_ok (forall_append orbList_74_ok (forall_append orbList_75_ok (forall_append orbList_76_ok (forall_append orbList_77_ok (forall_append orbList_78_ok (forall_append orbList_79_ok (forall_append orbList_80_ok (forall_append orbList_81_ok (forall_append orbList_82_ok (forall_append orbList_83_ok (forall_append orbList_84_ok (forall_append orbList_85_ok (forall_append orbList_86_ok (forall_append orbList_87_ok (forall_append orbList_88_ok (forall_append orbList_89_ok (forall_append orbList_90_ok (forall_append orbList_91_ok (forall_append orbList_92_ok (forall_append orbList_93_ok (forall_append orbList_94_ok (forall_append orbList_95_ok (forall_append orbList_96_ok (forall_append orbList_97_ok (forall_append orbList_98_ok (forall_append orbList_99_ok (forall_append orbList_100_ok (forall_append orbList_101_ok (forall_append orbList_102_ok (forall_append orbList_103_ok (forall_append orbList_104_ok (forall_append orbList_105_ok (forall_append orbList_106_ok (forall_append orbList_107_ok (forall_append orbList_108_ok (forall_append orbList_109_ok (forall_append orbList_110_ok (forall_append orbList_111_ok (forall_append orbList_112_ok (forall_append orbList_113_ok (forall_append orbList_114_ok (forall_append orbList_115_ok (forall_append orbList_116_ok (forall_append orbList_117_ok (forall_append orbList_118_ok (forall_append orbList_119_ok (forall_append orbList_120_ok (forall_append orbList_121_ok (forall_append orbList_122_ok (forall_append orbList_123_ok (forall_append orbList_124_ok (forall_append orbList_125_ok (forall_append orbList_126_ok (forall_append orbList_127_ok (forall_append orbList_128_ok (forall_append orbList_129_ok (forall_append orbList_130_ok (forall_append orbList_131_ok (forall_append orbList_132_ok (forall_append orbList_133_ok (forall_append orbList_134_ok (forall_append orbList_135_ok (forall_append orbList_136_ok (forall_append orbList_137_ok (forall_append orbList_138_ok (forall_append orbList_139_ok (forall_append orbList_140_ok (forall_append orbList_141_ok (forall_append orbList_142_ok (forall_append orbList_143_ok (forall_append orbList_144_ok (forall_append orbList_145_ok (forall_append orbList_146_ok (forall_append orbList_147_ok (forall_append orbList_148_ok (forall_append orbList_149_ok (forall_append orbList_150_ok (forall_append orbList_151_ok (forall_append orbList_152_ok (forall_append orbList_153_ok (forall_append orbList_154_ok (forall_append orbList_155_ok (forall_append orbList_156_ok (forall_append orbList_157_ok (forall_append orbList_158_ok (forall_append orbList_159_ok (forall_append orbList_160_ok (forall_append orbList_161_ok (forall_append orbList_162_ok (forall_append orbList_163_ok (forall_append orbList_164_ok (forall_append orbList_165_ok (forall_append orbList_166_ok (forall_append orbList_167_ok (forall_append orbList_168_ok (forall_append orbList_169_ok (forall_append orbList_170_ok (forall_append orbList_171_ok (forall_append orbList_172_ok (forall_append orbList_173_ok (forall_append orbList_174_ok (forall_append orbList_175_ok (forall_append orbList_176_ok (forall_append orbList_177_ok (orbList_178_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private lemma rowChunk_0 : checkRows orbitTable [138840, 144608, 145824, 157740, 164670, 165398, 175140, 176064, 176640] [
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,3,8),(284,7,14),(334,21,2),(197,7,2),(265,2,5),(224,0,7),(302,9,14),(115,0,1),(155,3,1),(128,1,15),(300,166,21),(239,73,106),(237,23,59),(235,20,3),(353,111,20),(322,59,51),(351,12,78),(326,113,134),(356,0,12),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,0,4),(281,0,8),(340,7,8),(190,0,11),(247,1,6),(221,6,13),(312,2,5),(109,0,1),(152,4,3),(132,6,13),(304,32,54),(241,51,5),(238,34,61),(233,15,51),(354,66,21),(323,45,43),(350,48,31),(327,16,25),(356,0,13),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,3,8),(285,10,6),(332,19,3),(203,5,6),(252,0,4),(222,4,8),(306,3,8),(30,0,2),(136,8,9),(130,0,4),(300,15,70),(249,35,62),(250,41,64),(232,92,40),(353,117,29),(325,47,48),(352,37,19),(326,68,91),(356,0,14),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,10,5),(287,1,26),(329,4,16),(205,21,6),(251,18,5),(227,8,15),(307,1,6),(14,0,1),(148,7,12),(121,7,5),(300,16,77),(239,25,80),(237,21,79),(235,10,28),(353,8,75),(322,61,10),(351,48,23),(326,2,26),(356,0,15),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,12,5),(287,20,21),(329,3,17),(205,16,5),(251,7,21),(227,23,7),(307,7,14),(107,0,1),(148,1,10),(122,28,36),(300,200,61),(239,38,102),(237,80,15),(232,64,43),(353,97,19),(322,43,62),(351,71,44),(326,32,55),(356,0,16),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,6,4),(281,2,3),(340,6,9),(190,4,10),(247,9,5),(221,6,15),(312,1,5),(38,4,2),(152,9,5),(125,7,13),(304,11,35),(241,1,36),(238,65,30),(233,36,6),(354,64,26),(323,59,7),(350,27,12),(327,53,2),(356,0,17),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(185,0,11),(284,11,18),(334,7,19),(197,9,3),(265,4,13),(224,20,4),(302,12,2),(117,0,1),(143,1,6),(127,6,3),(300,42,107),(239,119,66),(237,117,71),(236,23,22),(355,0,32),(324,15,36),(351,65,46),(326,147,20),(356,0,18),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(185,4,11),(284,6,12),(334,0,12),(200,6,4),(254,1,6),(224,8,13),(302,0,7),(17,2,1),(158,7,6),(120,14,2),(300,92,157),(249,8,52),(250,70,40),(232,42,31),(353,68,136),(325,68,25),(352,25,15),(326,104,120),(356,0,19),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,8,4),(279,7,15),(335,10,4),(192,11,5),(245,3,12),(221,5,14),(299,12,1),(16,0,1),(150,5,2),(123,0,9),(300,62,133),(239,108,56),(237,18,102),(235,22,19),(353,42,110),(322,63,25),(351,83,66),(326,41,67),(356,0,20),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [182408, 183330, 183624, 185514, 186090, 192780, 193074, 194964, 195540] [
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(177,12,4),(296,0,2),(339,0,3),(216,1,2),(244,0,2),(226,19,6),(316,0,1),(119,0,1),(146,1,2),(125,23,24),(304,69,18),(241,0,46),(238,33,11),(233,19,22),(354,30,67),(323,48,8),(350,34,25),(327,46,56),(356,0,21),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(178,0,2),(282,4,14),(330,5,17),(194,13,14),(255,5,1),(230,0,7),(301,14,2),(86,0,1),(137,2,3),(126,10,12),(300,95,159),(239,20,100),(237,87,40),(234,21,22),(355,14,43),(324,6,35),(351,34,19),(326,57,84),(356,0,22),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(183,3,9),(289,7,1),(331,3,12),(204,0,1),(243,5,2),(225,6,11),(319,7,2),(37,0,1),(139,5,6),(122,29,32),(300,112,167),(249,57,31),(250,39,14),(232,95,98),(353,49,119),(325,51,18),(352,22,13),(326,146,21),(356,0,23),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(184,0,4),(283,7,3),(344,0,6),(188,0,1),(263,0,3),(223,2,6),(305,2,6),(112,0,1),(164,2,4),(130,18,1),(300,8,81),(249,30,12),(250,69,46),(232,59,66),(353,12,85),(325,70,36),(352,36,27),(326,44,71),(356,0,24),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(187,2,3),(297,3,8),(333,4,7),(214,2,3),(259,4,2),(228,7,1),(308,0,3),(67,0,1),(157,0,2),(121,1,2),(300,179,58),(239,23,115),(237,17,110),(235,2,4),(353,135,65),(322,0,32),(351,2,87),(326,136,14),(356,0,25),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(182,1,6),(295,4,1),(341,3,7),(207,5,2),(256,0,4),(231,0,4),(315,6,8),(33,0,1),(166,0,2),(131,8,4),(300,11,88),(239,53,24),(237,86,53),(234,29,3),(355,51,23),(324,7,43),(351,52,41),(326,0,28),(356,0,26),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(186,2,7),(279,5,3),(335,18,8),(198,0,2),(272,0,3),(221,12,21),(299,2,10),(28,1,3),(159,3,1),(120,28,17),(300,33,104),(249,6,65),(250,38,19),(232,26,46),(353,0,78),(325,52,29),(352,34,26),(326,93,114),(356,0,27),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(181,11,7),(287,0,23),(329,9,28),(201,0,4),(264,4,3),(227,14,22),(307,10,19),(21,2,1),(145,0,3),(122,16,2),(300,140,2),(249,55,38),(250,68,55),(232,84,12),(353,98,28),(325,71,45),(352,44,40),(326,140,17),(356,0,28),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(178,4,10),(282,13,10),(330,15,6),(194,1,10),(255,3,15),(230,17,4),(301,0,4),(19,0,1),(151,2,4),(128,8,2),(300,114,174),(239,61,34),(237,16,119),(235,11,16),(353,81,14),(322,1,41),(351,24,10),(326,82,108),(356,0,29),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [335790, 344948, 353724, 363120, 363174, 363848, 365640, 371408, 382074] [
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(178,3,2),(282,6,11),(330,13,8),(194,15,2),(255,0,2),(230,14,5),(301,15,7),(92,0,2),(137,0,1),(129,0,8),(300,132,55),(239,41,52),(237,111,118),(236,4,21),(355,45,40),(324,21,63),(351,75,29),(326,100,142),(356,0,41),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(184,2,1),(276,1,5),(347,2,1),(202,2,4),(260,0,1),(223,0,8),(311,2,4),(61,0,2),(141,6,3),(124,14,17),(304,64,37),(241,9,20),(238,59,72),(233,16,70),(354,55,53),(323,74,53),(350,53,29),(327,45,7),(356,0,42),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,5,8),(285,5,16),(332,1,21),(203,0,8),(252,3,7),(222,4,14),(306,10,8),(64,0,3),(136,7,3),(122,37,15),(300,127,54),(249,37,58),(250,32,53),(232,56,45),(353,92,90),(325,64,54),(352,37,17),(326,39,91),(356,0,43),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(184,6,1),(283,0,9),(344,2,1),(217,2,1),(274,0,2),(223,7,4),(305,1,4),(91,0,1),(173,2,1),(122,4,3),(300,177,123),(239,8,44),(237,70,113),(232,3,2),(353,128,127),(322,55,54),(351,51,17),(326,59,109),(356,0,44),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(185,2,11),(284,16,15),(334,6,5),(200,0,7),(254,5,7),(224,8,23),(302,10,7),(17,0,3),(158,4,3),(120,37,35),(300,46,169),(249,64,15),(250,31,59),(232,81,79),(353,39,38),(325,66,63),(352,45,31),(326,133,34),(356,0,45),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(183,6,7),(290,2,3),(345,6,7),(213,4,5),(270,0,4),(225,4,12),(298,1,4),(62,0,1),(140,3,4),(125,18,19),(304,4,57),(241,54,8),(238,58,8),(233,59,60),(354,3,4),(323,1,2),(350,15,56),(327,4,24),(356,0,46),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,0,5),(287,16,17),(329,10,12),(205,10,11),(251,25,8),(227,8,24),(307,13,6),(47,0,1),(148,6,8),(128,13,14),(300,129,59),(239,32,76),(237,6,51),(235,29,31),(353,118,120),(322,12,13),(351,48,16),(326,123,26),(356,0,47),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(178,9,10),(293,0,1),(348,0,1),(210,0,1),(257,3,1),(230,18,12),(320,0,2),(41,0,1),(169,1,2),(132,0,5),(304,12,65),(241,30,59),(238,28,57),(233,34,42),(354,72,75),(323,58,68),(350,13,55),(327,22,40),(356,0,48),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(181,9,7),(287,13,27),(329,18,22),(201,1,5),(264,1,5),(227,14,6),(307,3,19),(21,0,3),(145,1,5),(122,5,43),(300,93,29),(249,36,2),(250,30,72),(232,37,62),(353,79,84),(325,67,14),(352,11,54),(326,24,76),(356,0,49),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [390308, 561330, 561624, 563514, 569858, 571020, 571748, 572040, 579308] [
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(177,2,4),(296,3,1),(339,1,2),(216,0,3),(244,1,3),(226,19,13),(316,2,1),(46,0,1),(146,0,3),(124,5,15),(304,29,7),(241,6,41),(238,27,71),(233,68,27),(354,15,20),(323,62,12),(350,34,23),(327,35,56),(356,0,50),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(181,1,7),(287,18,14),(329,2,23),(205,12,19),(251,9,13),(227,10,11),(307,4,5),(42,0,1),(170,2,7),(131,3,1),(300,4,12),(239,122,11),(237,62,81),(234,27,5),(355,19,53),(324,24,9),(351,61,20),(326,75,151),(356,0,62),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,0,8),(285,13,11),(332,5,18),(203,4,12),(252,6,9),(222,4,5),(306,7,8),(98,0,1),(136,6,11),(120,16,8),(300,23,34),(249,42,53),(250,26,36),(232,23,49),(353,71,3),(325,8,57),(352,37,14),(326,13,91),(356,0,63),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,0,6),(278,16,14),(328,10,3),(212,9,4),(246,3,4),(226,4,5),(303,7,8),(27,2,4),(142,0,4),(122,41,34),(300,134,141),(249,22,28),(250,58,67),(232,82,17),(353,23,104),(325,21,2),(352,50,28),(326,60,138),(356,0,64),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(187,2,3),(288,0,1),(343,0,5),(218,0,4),(273,0,2),(228,9,10),(309,2,3),(25,0,1),(168,3,5),(132,4,10),(304,5,8),(241,12,28),(238,20,39),(233,57,7),(354,9,50),(323,75,60),(350,6,38),(327,33,5),(356,0,65),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(184,8,1),(283,4,6),(344,3,9),(217,0,3),(274,1,3),(223,7,9),(305,3,4),(20,0,1),(173,0,3),(120,22,27),(300,90,100),(239,13,39),(237,57,89),(232,63,9),(353,95,35),(322,7,57),(351,51,11),(326,30,109),(356,0,66),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(183,0,7),(290,4,6),(345,0,5),(213,0,7),(270,3,6),(225,4,5),(298,3,4),(57,2,3),(140,2,1),(124,0,8),(304,47,49),(241,57,4),(238,53,68),(233,35,64),(354,63,33),(323,13,5),(350,15,51),(327,52,24),(356,0,67),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(180,4,7),(292,5,7),(337,0,6),(199,0,4),(268,5,2),(229,0,1),(310,4,5),(76,0,1),(165,2,4),(127,4,7),(300,201,6),(239,43,75),(237,100,124),(236,15,29),(355,29,62),(324,32,25),(351,30,89),(326,51,127),(356,0,68),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(178,4,10),(293,2,3),(348,2,3),(210,3,2),(257,0,2),(230,18,1),(320,1,2),(78,0,1),(169,0,3),(125,14,3),(304,55,59),(241,32,55),(238,19,47),(233,73,47),(354,54,28),(323,0,73),(350,13,49),(327,9,40),(356,0,69),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [580470, 580524, 582414, 592440, 732398, 739958, 750330, 750624, 752514] [
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,6,5),(287,24,6),(329,14,6),(205,15,14),(251,19,3),(227,23,25),(307,12,14),(72,0,1),(148,0,13),(130,2,16),(300,5,22),(239,48,88),(237,56,101),(232,86,51),(353,45,133),(322,9,6),(351,71,35),(326,124,55),(356,0,70),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(184,3,4),(283,8,2),(344,5,4),(188,3,2),(263,4,1),(223,2,3),(305,5,6),(104,0,1),(164,0,5),(122,19,8),(300,73,85),(249,18,39),(250,25,51),(232,68,32),(353,100,44),(325,9,6),(352,2,38),(326,50,128),(356,0,71),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,3,8),(285,14,6),(332,2,20),(203,9,10),(252,2,8),(222,4,6),(306,6,8),(30,3,4),(136,1,2),(130,10,7),(300,168,183),(249,67,19),(250,57,6),(232,39,93),(353,66,7),(325,22,23),(352,16,52),(326,103,29),(356,0,72),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,1,4),(279,8,4),(335,20,17),(192,6,14),(245,10,1),(221,5,7),(299,0,1),(87,0,1),(150,3,6),(128,4,9),(300,75,94),(239,125,46),(237,121,47),(235,0,23),(353,132,80),(322,24,29),(351,83,56),(326,135,67),(356,0,73),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,2,1),(180,0,5),(277,3,4),(346,4,5),(219,3,4),(266,0,3),(229,4,9),(314,0,1),(70,0,1),(167,4,5),(125,2,11),(304,2,28),(241,18,71),(238,49,24),(233,56,63),(354,38,40),(323,25,32),(350,22,43),(327,32,10),(356,0,82),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(184,5,1),(276,2,4),(347,4,7),(202,5,6),(260,6,2),(223,0,5),(311,3,4),(54,0,1),(141,1,4),(132,9,1),(304,9,38),(241,66,48),(238,17,2),(233,28,46),(354,34,37),(323,9,21),(350,17,42),(327,49,29),(356,0,83),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(185,9,11),(284,8,2),(334,22,3),(197,4,14),(265,15,12),(224,5,10),(302,6,11),(74,0,2),(143,0,4),(126,7,11),(300,69,151),(239,40,29),(237,50,34),(234,32,13),(355,55,57),(324,34,57),(351,26,70),(326,8,110),(356,0,84),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,11,6),(278,6,18),(328,15,20),(212,0,6),(246,7,6),(226,4,10),(303,0,8),(27,0,1),(142,3,7),(122,26,31),(300,86,160),(249,1,66),(250,18,9),(232,36,65),(353,4,11),(325,17,41),(352,18,42),(326,98,48),(356,0,85),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(178,0,2),(282,2,14),(330,14,20),(208,0,3),(261,0,5),(230,2,9),(301,6,13),(100,0,1),(160,1,5),(130,13,19),(300,181,63),(249,48,40),(250,52,42),(232,91,41),(353,105,113),(325,33,56),(352,33,56),(326,145,101),(356,0,86),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [760020, 761040, 761964, 769230, 769470, 769524, 770198, 777758, 778974] [
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(179,6,7),(285,2,15),(332,4,10),(193,4,2),(253,0,7),(222,9,1),(306,12,4),(51,0,1),(147,0,3),(122,33,17),(300,154,24),(239,62,55),(237,44,37),(232,74,35),(353,31,47),(322,18,42),(351,15,63),(326,112,69),(356,0,87),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(182,7,6),(295,7,5),(341,8,1),(207,0,4),(256,2,1),(231,7,1),(315,7,4),(108,0,1),(166,3,1),(129,12,7),(300,60,146),(239,96,91),(237,88,82),(236,18,7),(355,61,1),(324,44,14),(351,91,42),(326,132,90),(356,0,88),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(182,1,6),(295,3,1),(341,5,9),(211,3,2),(258,2,1),(231,3,6),(315,3,5),(53,0,2),(144,2,1),(122,11,1),(300,116,185),(249,0,72),(250,50,48),(232,24,76),(353,52,73),(325,34,69),(352,41,10),(326,89,42),(356,0,89),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(181,4,7),(287,7,8),(329,5,19),(205,18,24),(251,15,16),(227,10,18),(307,18,5),(79,0,1),(170,1,4),(134,5,6),(300,119,195),(239,1,7),(237,48,58),(234,17,7),(355,8,16),(324,37,13),(351,61,14),(326,45,151),(356,0,90),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,3,8),(284,13,14),(334,8,17),(197,8,11),(265,6,7),(224,15,3),(302,13,4),(103,0,1),(155,5,7),(120,31,36),(300,71,155),(239,101,113),(237,41,49),(232,0,70),(353,124,2),(322,20,50),(351,33,81),(326,58,15),(356,0,91),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,2,8),(285,7,8),(332,9,14),(203,11,1),(252,11,12),(222,4,10),(306,2,8),(30,0,1),(136,5,9),(130,5,6),(300,135,7),(249,45,49),(250,17,21),(232,78,52),(353,37,55),(325,19,61),(352,37,9),(326,131,91),(356,0,92),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,6,5),(291,3,4),(342,0,3),(189,4,5),(248,7,1),(227,9,17),(317,2,3),(35,2,3),(161,7,1),(124,10,16),(304,39,70),(241,33,38),(238,48,51),(233,58,40),(354,2,11),(323,30,72),(350,8,36),(327,3,43),(356,0,93),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(187,4,3),(288,4,5),(343,1,4),(218,3,5),(273,3,4),(228,9,3),(309,1,3),(60,0,1),(168,2,4),(125,25,10),(304,48,74),(241,16,23),(238,15,22),(233,31,12),(354,71,5),(323,10,65),(350,6,35),(327,21,5),(356,0,94),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(185,6,11),(284,19,4),(334,15,23),(200,5,3),(254,0,4),(224,8,17),(302,15,7),(24,2,3),(158,0,5),(122,35,13),(300,57,143),(249,71,5),(250,16,28),(232,8,87),(353,130,6),(325,20,72),(352,45,23),(326,80,34),(356,0,95),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [779940, 788130, 789098, 790314, 938408, 940298, 940590, 941514, 942090] [
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(180,6,7),(292,0,3),(337,3,5),(199,1,5),(268,1,3),(229,0,7),(310,1,5),(111,0,1),(165,1,3),(133,0,4),(300,109,190),(239,49,71),(237,85,105),(236,5,2),(355,15,24),(324,45,29),(351,30,84),(326,23,127),(356,0,96),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(186,2,7),(279,11,3),(335,11,5),(192,8,2),(245,0,7),(221,8,20),(299,7,15),(82,0,1),(162,0,7),(131,0,9),(300,161,53),(239,78,107),(237,46,77),(234,0,33),(355,25,33),(324,38,28),(351,93,60),(326,87,40),(356,0,97),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,3,4),(281,9,5),(340,10,5),(190,7,3),(247,7,8),(221,6,18),(312,0,5),(38,4,1),(152,7,5),(125,16,17),(304,56,13),(241,13,29),(238,45,62),(233,17,24),(354,23,36),(323,31,15),(350,27,7),(327,17,2),(356,0,98),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,5,8),(285,9,16),(332,6,16),(203,3,13),(252,5,10),(222,4,11),(306,0,8),(64,2,4),(136,0,10),(122,20,25),(300,82,165),(249,70,13),(250,49,65),(232,94,99),(353,32,62),(325,37,27),(352,16,48),(326,72,29),(356,0,99),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,7,8),(286,2,6),(336,7,6),(195,5,1),(240,0,7),(224,1,19),(313,5,4),(32,0,2),(135,1,7),(132,17,3),(304,3,61),(241,43,17),(238,9,54),(233,53,10),(354,44,14),(323,23,14),(350,10,26),(327,1,54),(356,0,110),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,2,1),(180,2,5),(277,5,2),(346,0,3),(219,0,5),(266,2,4),(229,4,11),(314,2,1),(106,0,1),(167,3,1),(124,18,1),(304,42,21),(241,21,68),(238,41,10),(233,30,66),(354,27,69),(323,38,34),(350,22,40),(327,20,10),(356,0,111),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(186,5,7),(279,13,1),(335,0,16),(192,13,10),(245,11,8),(221,1,19),(299,8,4),(88,0,1),(162,5,3),(127,0,5),(300,196,149),(239,111,57),(237,76,26),(236,13,1),(355,56,31),(324,56,50),(351,38,69),(326,118,105),(356,0,112),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(186,9,7),(279,6,12),(335,15,9),(198,3,1),(272,1,2),(221,12,4),(299,14,10),(28,0,2),(159,0,2),(120,23,9),(300,52,191),(249,4,50),(250,45,13),(232,6,57),(353,41,126),(325,46,40),(352,8,30),(326,79,56),(356,0,113),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(177,7,4),(278,20,4),(328,13,8),(196,0,14),(242,7,1),(226,17,12),(303,2,15),(94,0,1),(138,6,4),(123,3,10),(300,20,164),(239,99,51),(237,106,55),(235,14,34),(353,18,103),(322,40,38),(351,58,88),(326,19,149),(356,0,114),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [947858, 949748, 958524, 959490, 967974, 968648, 970440, 976208, 977130] [
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(184,7,1),(276,6,3),(347,0,3),(202,0,1),(260,7,4),(223,0,10),(311,1,4),(89,0,1),(141,0,2),(125,0,28),(304,51,30),(241,70,44),(238,7,60),(233,71,49),(354,19,60),(323,24,27),(350,17,39),(327,37,29),(356,0,115),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(179,6,7),(280,0,3),(349,0,1),(209,1,3),(262,1,3),(222,0,12),(321,1,2),(59,0,1),(149,3,1),(132,12,11),(304,14,71),(241,40,24),(238,40,18),(233,50,20),(354,74,42),(323,39,44),(350,32,52),(327,0,50),(356,0,116),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,1,6),(278,19,12),(328,18,16),(212,5,7),(246,1,8),(226,4,18),(303,10,8),(63,0,1),(142,2,5),(120,4,20),(300,182,147),(249,3,61),(250,11,73),(232,89,72),(353,115,70),(325,31,44),(352,18,39),(326,66,48),(356,0,117),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(178,0,2),(282,0,14),(330,2,1),(194,3,11),(255,13,9),(230,14,8),(301,12,7),(92,0,1),(137,6,1),(129,3,10),(300,45,194),(239,64,36),(237,74,45),(236,0,24),(355,11,49),(324,58,8),(351,75,13),(326,12,142),(356,0,118),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(180,1,7),(292,2,1),(337,2,1),(220,0,2),(275,2,1),(229,8,3),(310,0,6),(15,0,1),(154,1,3),(130,11,8),(300,117,66),(249,24,20),(250,10,4),(232,21,18),(353,69,16),(325,32,55),(352,29,51),(326,11,143),(356,0,119),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,1,2),(184,10,1),(276,0,7),(347,6,5),(202,3,7),(260,5,3),(223,0,11),(311,0,4),(61,0,1),(141,5,3),(124,23,21),(304,33,15),(241,19,10),(238,38,29),(233,4,2),(354,17,65),(323,41,64),(350,53,20),(327,12,7),(356,0,120),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,5,8),(284,9,10),(334,13,14),(197,0,12),(265,0,14),(224,0,21),(302,1,14),(44,0,1),(155,0,6),(123,5,6),(300,186,153),(239,93,79),(237,103,92),(235,8,9),(353,5,94),(322,44,3),(351,12,57),(326,152,134),(356,0,121),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,1,4),(281,4,7),(340,1,2),(190,9,6),(247,0,11),(221,6,3),(312,6,5),(38,0,5),(152,1,8),(125,5,15),(304,40,22),(241,69,62),(238,6,5),(233,55,65),(354,8,57),(323,26,57),(350,48,18),(327,31,25),(356,0,122),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(181,9,7),(287,22,27),(329,11,13),(205,7,3),(251,23,20),(227,10,2),(307,9,5),(113,0,1),(170,0,9),(126,2,6),(300,17,170),(239,6,2),(237,35,31),(234,4,11),(355,58,36),(324,47,17),(351,61,7),(326,18,151),(356,0,123),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [978098, 978390, 1137780, 1138020, 1138074, 1139964, 1140540, 1146308, 1156680] [
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,10,5),(291,0,2),(342,1,2),(189,1,7),(248,4,2),(227,9,1),(317,1,3),(114,0,1),(161,6,5),(132,16,2),(304,0,62),(241,37,35),(238,37,32),(233,33,43),(354,61,39),(323,42,3),(350,8,33),(327,51,43),(356,0,124),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,3,6),(278,5,8),(328,24,2),(196,3,15),(242,11,10),(226,14,8),(303,6,1),(95,0,1),(153,5,1),(133,3,7),(300,91,50),(239,21,16),(237,73,67),(236,14,20),(355,28,5),(324,60,22),(351,9,59),(326,49,33),(356,0,125),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,8,6),(278,21,2),(328,7,17),(196,2,8),(242,13,4),(226,0,2),(303,11,13),(90,0,1),(153,4,6),(134,0,3),(300,113,131),(239,58,117),(237,28,83),(234,14,10),(355,35,44),(324,61,33),(351,72,90),(326,115,119),(356,0,1),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(178,7,10),(282,18,1),(330,18,3),(194,6,12),(255,4,14),(230,11,13),(301,8,9),(116,0,1),(151,1,3),(120,18,25),(300,64,84),(239,37,90),(237,24,78),(232,96,73),(353,50,76),(322,36,17),(351,43,64),(326,130,137),(356,0,2),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(187,1,5),(297,6,1),(333,5,1),(191,1,2),(269,2,3),(228,0,2),(308,6,7),(40,0,1),(171,1,2),(130,14,3),(300,130,150),(249,10,41),(250,7,37),(232,75,54),(353,106,125),(325,43,16),(352,43,55),(326,54,64),(356,0,3),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(183,10,9),(289,2,5),(331,6,11),(204,7,2),(243,0,3),(225,6,7),(319,1,2),(118,0,1),(139,4,1),(120,33,15),(300,30,51),(249,59,21),(250,35,71),(232,47,25),(353,74,87),(325,58,35),(352,0,12),(326,107,111),(356,0,4),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(182,3,4),(295,6,8),(341,6,2),(207,3,1),(256,3,5),(231,9,11),(315,0,2),(71,0,1),(175,0,1),(123,8,2),(300,0,19),(239,69,127),(237,96,20),(235,26,17),(353,46,72),(322,52,31),(351,40,62),(326,46,52),(356,0,5),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,1,8),(286,8,1),(336,9,4),(195,10,3),(240,4,8),(224,1,6),(313,3,4),(65,0,2),(135,0,4),(125,12,1),(304,43,53),(241,47,14),(238,4,42),(233,26,13),(354,31,41),(323,37,18),(350,10,24),(327,48,54),(356,0,6),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,0,8),(285,1,11),(332,0,12),(193,0,6),(253,1,4),(222,2,3),(306,9,11),(93,0,1),(163,1,3),(131,5,7),(300,158,173),(239,19,87),(237,27,108),(234,31,1),(355,54,63),(324,0,54),(351,5,36),(326,4,16),(356,0,7),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_9 : checkRows orbitTable [1168314, 1184108, 1185270, 1187214, 1335308, 1337198, 1345680, 1347864, 1354208] [
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(178,6,2),(282,5,3),(330,0,11),(208,4,5),(261,2,1),(230,2,6),(301,11,13),(26,1,2),(160,0,2),(120,7,32),(300,198,26),(249,54,32),(250,34,12),(232,22,50),(353,51,82),(325,60,65),(352,33,49),(326,88,101),(356,0,8),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,6,4),(281,10,3),(340,4,11),(190,2,8),(247,4,3),(221,6,10),(312,3,5),(73,0,1),(152,0,6),(124,20,6),(304,1,17),(241,72,58),(238,3,64),(233,29,67),(354,70,13),(323,40,63),(350,48,16),(327,19,25),(356,0,9),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,7,8),(284,17,3),(334,16,10),(197,5,13),(265,11,9),(224,15,22),(302,16,4),(68,0,1),(155,4,2),(122,30,14),(300,79,120),(239,118,95),(237,19,127),(232,29,77),(353,77,108),(322,39,58),(351,33,77),(326,153,15),(356,0,10),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,11,6),(278,9,18),(328,21,14),(212,2,8),(246,0,9),(226,4,7),(303,4,8),(27,2,3),(142,6,4),(122,9,42),(300,47,78),(249,26,23),(250,33,24),(232,67,33),(353,88,123),(325,62,15),(352,50,20),(326,122,138),(356,0,11),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,2,1),(180,3,5),(277,0,1),(346,1,2),(219,2,1),(266,5,1),(229,4,10),(314,3,1),(97,0,1),(167,0,2),(132,14,15),(304,68,24),(241,7,25),(238,70,14),(233,38,39),(354,0,47),(323,51,4),(350,46,50),(327,23,34),(356,0,30),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(182,5,4),(294,0,1),(338,0,1),(206,0,2),(267,2,3),(231,10,5),(318,0,2),(66,0,1),(174,1,3),(124,7,12),(304,27,63),(241,53,75),(238,26,46),(233,1,5),(354,51,29),(323,66,17),(350,1,9),(327,42,55),(356,0,31),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,11,6),(278,11,18),(328,11,12),(196,11,10),(242,2,6),(226,0,9),(303,5,13),(18,0,1),(153,3,2),(126,9,4),(300,9,110),(239,68,109),(237,14,60),(234,2,12),(355,27,6),(324,10,39),(351,72,85),(326,92,119),(356,0,32),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(183,3,9),(289,8,1),(331,8,9),(204,3,4),(243,1,4),(225,6,13),(319,5,2),(45,0,1),(139,2,3),(130,17,9),(300,138,27),(249,63,16),(250,29,56),(232,4,30),(353,40,1),(325,0,38),(352,0,6),(326,77,111),(356,0,33),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,5,8),(286,4,9),(336,0,1),(195,2,6),(240,6,10),(224,1,11),(313,1,4),(101,0,2),(135,9,2),(124,25,24),(304,6,45),(241,52,11),(238,69,25),(233,69,21),(354,18,73),(323,52,22),(350,10,19),(327,36,54),(356,0,34),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_10 : checkRows orbitTable [1364820, 1374030, 1374324, 1374998, 1382558, 1385664, 1527414, 1527990, 1534680] [
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(177,2,4),(278,15,10),(328,22,5),(196,12,4),(242,8,15),(226,11,1),(303,12,3),(48,0,1),(138,0,5),(120,0,21),(300,13,122),(239,5,65),(237,7,75),(232,14,58),(353,63,21),(322,48,34),(351,79,1),(326,141,27),(356,0,35),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(185,6,11),(284,5,4),(334,9,18),(197,10,6),(265,8,3),(224,5,14),(302,5,11),(74,0,1),(143,5,4),(126,0,13),(300,175,89),(239,60,9),(237,13,95),(234,26,18),(355,18,2),(324,12,4),(351,26,54),(326,73,110),(356,0,36),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,10,6),(278,0,22),(328,4,9),(212,3,1),(246,5,2),(226,4,15),(303,16,8),(27,0,5),(142,1,7),(122,39,38),(300,199,105),(249,11,51),(250,0,44),(232,20,80),(353,67,26),(325,59,49),(352,18,35),(326,10,48),(356,0,37),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,7,8),(286,5,6),(336,11,2),(195,8,4),(240,3,9),(224,1,12),(313,0,4),(32,1,3),(135,5,3),(132,7,8),(304,66,25),(241,2,42),(238,23,67),(233,3,61),(354,16,1),(323,70,61),(350,44,3),(327,11,28),(356,0,38),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(183,6,7),(290,0,3),(345,4,1),(213,2,3),(270,5,2),(225,4,10),(298,2,4),(57,0,1),(140,5,6),(124,27,11),(304,73,36),(241,50,27),(238,66,44),(233,54,44),(354,7,68),(323,54,55),(350,41,2),(327,30,44),(356,0,39),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,0,2),(182,0,6),(295,0,2),(341,0,4),(211,0,1),(258,0,3),(231,3,8),(315,1,5),(53,0,1),(144,0,1),(122,24,7),(300,25,137),(249,9,60),(250,27,5),(232,7,88),(353,112,86),(325,3,7),(352,41,4),(326,1,42),(356,0,40),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(185,2,11),(284,0,15),(334,11,1),(200,2,1),(254,3,2),(224,8,2),(302,8,7),(24,0,1),(158,2,1),(122,23,6),(300,72,31),(249,69,68),(250,22,20),(232,85,11),(353,25,61),(325,13,11),(352,25,24),(326,65,120),(356,0,51),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,6,4),(279,2,17),(335,3,12),(192,0,17),(245,5,4),(221,5,2),(299,3,1),(87,0,2),(150,7,6),(128,12,5),(300,48,1),(239,82,81),(237,69,68),(235,12,15),(353,10,34),(322,15,14),(351,83,82),(326,5,67),(356,0,52),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(178,8,2),(282,17,16),(330,16,7),(194,0,4),(255,6,7),(230,0,16),(301,5,2),(50,0,1),(137,5,7),(134,8,7),(300,74,38),(239,121,4),(237,4,9),(234,8,16),(355,60,13),(324,18,23),(351,34,37),(326,22,84),(356,0,53),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_11 : checkRows orbitTable [1534920, 1545390, 1553874, 1563030, 1565790, 1572480, 1581008, 1584690, 1724648] [
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,8,4),(279,16,15),(335,1,13),(192,12,16),(245,13,14),(221,0,17),(299,9,5),(75,0,1),(150,1,4),(120,10,6),(300,28,184),(239,94,104),(237,125,5),(232,69,1),(353,102,137),(322,60,5),(351,4,6),(326,36,99),(356,0,54),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(181,4,7),(287,2,8),(329,31,24),(205,9,17),(251,0,4),(227,0,21),(307,15,11),(84,0,1),(170,6,8),(133,2,6),(300,65,35),(239,42,67),(237,36,61),(236,26,10),(355,3,21),(324,27,42),(351,0,8),(326,150,62),(356,0,55),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(187,7,5),(297,0,4),(333,8,6),(191,0,3),(269,0,1),(228,0,11),(308,1,7),(110,0,1),(171,0,3),(120,11,3),(300,139,108),(249,17,33),(250,66,8),(232,101,60),(353,53,91),(325,73,24),(352,43,47),(326,148,64),(356,0,56),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(180,1,7),(292,6,1),(337,9,7),(199,3,2),(268,0,4),(229,5,2),(310,3,2),(105,0,1),(165,0,5),(134,9,2),(300,43,10),(239,116,27),(237,3,42),(234,30,23),(355,52,10),(324,19,48),(351,86,3),(326,3,70),(356,0,57),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(177,5,4),(278,13,7),(328,0,23),(196,6,7),(242,3,9),(226,17,16),(303,17,15),(94,0,2),(138,3,4),(123,7,1),(300,142,115),(239,123,35),(237,65,114),(235,13,5),(353,83,122),(322,19,45),(351,58,76),(326,85,149),(356,0,58),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,4,8),(285,4,3),(332,8,7),(193,7,1),(253,3,6),(222,2,15),(306,14,11),(58,0,1),(163,0,2),(126,3,1),(300,163,148),(239,26,77),(237,0,54),(234,9,6),(355,30,50),(324,20,62),(351,5,28),(326,102,16),(356,0,59),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,2,5),(291,6,7),(342,5,6),(189,0,3),(248,3,6),(227,9,5),(317,4,3),(35,0,1),(161,0,4),(124,9,19),(304,67,58),(241,31,65),(238,63,21),(233,0,8),(354,24,46),(323,69,50),(350,30,45),(327,41,8),(356,0,60),(0,0,0)],
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(179,6,7),(285,12,15),(332,15,17),(193,3,5),(253,2,5),(222,16,13),(306,1,13),(96,0,1),(147,1,2),(128,0,7),(300,176,162),(239,74,15),(237,63,2),(235,27,33),(353,116,22),(322,21,4),(351,92,22),(326,117,38),(356,0,61),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,8,4),(281,6,1),(340,0,3),(190,1,5),(247,2,10),(221,6,9),(312,4,5),(38,4,3),(152,2,5),(125,29,9),(304,46,60),(241,64,49),(238,13,74),(233,48,72),(354,35,12),(323,16,71),(350,27,21),(327,27,2),(356,0,74),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_12 : checkRows orbitTable [1725864, 1742580, 1742874, 1752998, 1770008, 1773690, 1781640, 1924890, 1931580] [
  [(0,0,0),(0,9,0),(1,4,17),(3,2,1),(179,0,8),(285,0,11),(332,11,13),(203,7,2),(252,1,13),(222,4,7),(306,5,8),(64,2,1),(136,4,10),(122,40,12),(300,56,87),(249,47,34),(250,15,2),(232,28,71),(353,58,17),(325,26,4),(352,16,7),(326,96,29),(356,0,75),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(178,3,2),(282,8,11),(330,19,4),(194,8,7),(255,12,11),(230,0,3),(301,1,2),(86,0,2),(137,4,3),(126,5,8),(300,171,14),(239,0,124),(237,120,116),(234,25,19),(355,48,34),(324,30,26),(351,34,32),(326,144,84),(356,0,76),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(183,5,9),(289,10,11),(331,13,2),(204,6,5),(243,7,6),(225,6,9),(319,0,2),(37,0,2),(139,0,6),(122,18,27),(300,193,36),(249,44,43),(250,61,60),(232,16,83),(353,134,99),(325,12,10),(352,22,21),(326,83,21),(356,0,77),(0,0,0)],
  [(0,0,0),(0,5,0),(1,2,5),(12,1,2),(182,2,4),(294,2,3),(338,2,3),(206,3,1),(267,0,1),(231,10,2),(318,1,2),(34,0,1),(174,0,2),(125,4,27),(304,34,50),(241,61,67),(238,12,16),(233,25,14),(354,25,10),(323,19,28),(350,1,4),(327,18,55),(356,0,78),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,10,8),(286,7,3),(336,3,10),(195,0,9),(240,11,1),(224,1,9),(313,2,4),(65,0,1),(135,8,4),(125,21,6),(304,10,26),(241,60,3),(238,55,73),(233,11,32),(354,62,52),(323,6,33),(350,10,14),(327,15,54),(356,0,79),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,2,1),(177,9,4),(278,3,1),(328,6,19),(196,13,9),(242,5,12),(226,17,3),(303,9,15),(23,0,1),(138,2,1),(121,0,6),(300,44,96),(239,3,31),(237,52,90),(235,32,6),(353,54,33),(322,26,49),(351,58,73),(326,53,149),(356,0,80),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,2,1),(187,1,5),(297,7,1),(333,3,9),(214,0,5),(259,0,3),(228,5,8),(308,2,4),(69,0,1),(156,0,1),(129,13,1),(300,144,187),(239,45,84),(237,25,66),(236,8,17),(355,47,41),(324,40,11),(351,55,74),(326,106,47),(356,0,81),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,2,5),(287,25,12),(329,29,25),(205,0,23),(251,6,24),(227,8,19),(307,17,6),(47,0,2),(148,11,8),(128,6,11),(300,3,121),(239,18,92),(237,43,123),(235,1,21),(353,64,101),(322,35,2),(351,48,31),(326,61,26),(356,0,100),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(186,10,7),(279,14,9),(335,21,19),(192,4,7),(245,15,9),(221,8,22),(299,6,15),(13,0,1),(162,2,4),(134,4,1),(300,39,152),(239,47,12),(237,112,72),(234,28,24),(355,22,38),(324,41,16),(351,93,80),(326,78,40),(356,0,101),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_13 : checkRows orbitTable [1931820, 1950720, 1953240, 1961190, 1970640, 1977908, 1979124, 1980090, 2121548] [
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,3,5),(287,15,9),(329,27,26),(205,20,22),(251,22,14),(227,23,13),(307,2,14),(36,0,1),(148,3,5),(120,30,19),(300,188,102),(239,28,120),(237,109,64),(232,48,34),(353,13,59),(322,22,53),(351,71,53),(326,94,55),(356,0,102),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,1,2),(186,1,4),(279,0,4),(335,6,7),(192,9,1),(245,6,2),(221,0,11),(299,13,5),(39,0,1),(150,0,8),(122,0,21),(300,41,156),(239,110,89),(237,107,91),(232,90,15),(353,48,96),(322,23,11),(351,4,95),(326,126,99),(356,0,103),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(187,6,3),(297,2,5),(333,0,2),(214,4,1),(259,1,5),(228,7,4),(308,5,3),(102,0,1),(157,1,3),(128,10,3),(300,172,97),(239,10,126),(237,39,29),(235,24,35),(353,43,93),(322,37,27),(351,2,94),(326,43,14),(356,0,104),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(181,13,7),(287,5,19),(329,8,15),(205,4,25),(251,11,10),(227,0,16),(307,0,11),(49,0,1),(170,5,3),(127,1,2),(300,76,192),(239,54,50),(237,12,8),(236,3,12),(355,42,4),(324,51,46),(351,0,96),(326,97,62),(356,0,105),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(183,8,9),(289,9,6),(331,1,7),(215,1,2),(271,0,2),(225,0,8),(319,3,8),(99,0,1),(172,1,2),(133,1,5),(300,197,124),(239,97,105),(237,11,22),(236,11,25),(355,20,46),(324,52,59),(351,21,25),(326,37,6),(356,0,106),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,1,2),(185,3,8),(286,0,10),(336,5,8),(195,7,11),(240,2,5),(224,1,16),(313,6,4),(101,0,1),(135,6,2),(124,2,26),(304,52,20),(241,63,73),(238,50,56),(233,62,37),(354,48,6),(323,20,36),(350,10,11),(327,6,54),(356,0,107),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,0,2),(178,5,2),(282,9,7),(330,12,21),(208,1,2),(261,3,4),(230,2,15),(301,3,13),(26,0,3),(160,3,4),(120,5,1),(300,67,189),(249,46,56),(250,54,63),(232,53,19),(353,89,9),(325,28,42),(352,53,1),(326,35,7),(356,0,108),(0,0,0)],
  [(0,0,0),(0,1,0),(1,0,15),(8,0,2),(186,10,7),(279,10,9),(335,14,2),(192,15,3),(245,16,17),(221,1,16),(299,11,4),(52,0,1),(162,1,6),(129,4,2),(300,126,49),(239,14,30),(237,10,30),(236,16,9),(355,59,26),(324,53,5),(351,38,45),(326,129,105),(356,0,109),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,3,5),(291,1,5),(342,4,7),(189,6,2),(248,0,5),(227,9,4),(317,0,3),(43,0,1),(161,2,3),(125,22,20),(304,31,23),(241,26,56),(238,1,31),(233,23,18),(354,56,45),(323,46,56),(350,8,47),(327,47,43),(356,0,126),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_14 : checkRows orbitTable [2130998, 2132214, 2132790, 2139720, 2142240, 2149224, 2149898, 2150190, 2160564] [
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(183,2,7),(290,1,5),(345,3,2),(213,6,1),(270,7,1),(225,4,2),(298,0,4),(57,2,4),(140,0,1),(124,22,4),(304,75,72),(241,45,15),(238,0,36),(233,45,52),(354,32,22),(323,47,67),(350,15,5),(327,26,24),(356,0,127),(0,0,0)],
  [(0,0,0),(0,4,0),(1,18,13),(9,0,1),(180,1,7),(292,4,1),(337,4,8),(220,1,3),(275,0,3),(229,8,6),(310,7,6),(22,0,1),(154,0,2),(120,26,12),(300,145,125),(249,29,73),(250,3,43),(232,27,44),(353,56,30),(325,50,1),(352,5,46),(326,95,86),(356,0,128),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,6,5),(287,11,6),(329,1,20),(205,13,2),(251,12,1),(227,8,3),(307,8,6),(83,0,1),(148,9,4),(123,4,11),(300,118,98),(239,22,85),(237,33,104),(235,18,25),(353,27,15),(322,46,8),(351,48,27),(326,31,26),(356,0,129),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,2,1),(181,8,5),(287,4,3),(329,0,21),(205,8,1),(251,2,17),(227,23,20),(307,16,14),(72,0,2),(148,2,13),(130,15,12),(300,99,83),(239,33,114),(237,97,38),(232,5,38),(353,129,109),(322,30,56),(351,71,49),(326,63,55),(356,0,130),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,0,2),(183,4,7),(289,0,12),(331,0,10),(215,5,3),(271,1,5),(225,3,1),(319,6,4),(29,0,1),(176,0,1),(121,4,3),(300,40,18),(239,59,17),(237,32,115),(235,30,7),(353,121,107),(322,47,16),(351,67,47),(326,125,116),(356,0,131),(0,0,0)],
  [(0,0,0),(0,2,0),(1,6,7),(7,0,1),(181,1,7),(287,10,14),(329,7,30),(201,2,3),(264,0,2),(227,14,12),(307,20,19),(56,0,1),(145,2,4),(120,13,24),(300,80,68),(249,27,7),(250,47,23),(232,13,55),(353,131,114),(325,39,5),(352,11,3),(326,81,76),(356,0,132),(0,0,0)],
  [(0,0,0),(0,6,0),(1,8,19),(6,0,1),(187,0,3),(288,2,3),(343,3,2),(218,1,2),(273,1,5),(228,9,6),(309,0,3),(60,2,3),(168,0,1),(125,26,8),(304,19,16),(241,22,74),(238,75,52),(233,74,41),(354,49,43),(323,49,11),(350,37,28),(327,39,38),(356,0,133),(0,0,0)],
  [(0,0,0),(0,3,0),(1,12,21),(4,0,2),(185,6,11),(284,1,4),(334,4,20),(197,15,1),(265,1,10),(224,20,18),(302,3,2),(81,0,1),(143,2,3),(129,6,11),(300,136,128),(239,112,72),(237,1,98),(236,6,19),(355,17,12),(324,2,31),(351,65,50),(326,25,20),(356,0,134),(0,0,0)],
  [(0,0,0),(0,8,0),(1,20,3),(2,0,2),(184,9,4),(283,1,5),(344,8,7),(188,4,5),(263,5,2),(223,2,1),(305,0,6),(77,0,1),(164,3,1),(120,34,29),(300,111,101),(249,25,14),(250,1,62),(232,100,61),(353,36,24),(325,53,30),(352,36,32),(326,74,71),(356,0,135),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_15 : checkRows orbitTable [2176358, 2177280, 2177520, 2178540] [
  [(0,0,0),(0,9,0),(1,4,17),(3,0,1),(179,1,7),(280,2,1),(349,3,2),(209,0,2),(262,0,2),(222,0,17),(321,0,2),(85,0,1),(149,0,2),(124,13,3),(304,44,41),(241,39,34),(238,43,35),(233,9,75),(354,59,58),(323,35,29),(350,0,54),(327,14,13),(356,0,136),(0,0,0)],
  [(0,0,0),(0,10,0),(1,10,9),(10,0,1),(177,0,6),(278,17,14),(328,1,25),(196,5,1),(242,0,14),(226,0,20),(303,14,13),(55,0,1),(153,0,7),(131,6,2),(300,37,32),(239,86,83),(237,99,93),(234,20,15),(355,39,37),(324,55,49),(351,72,68),(326,121,119),(356,0,137),(0,0,0)],
  [(0,0,0),(0,0,0),(1,16,1),(11,1,2),(178,1,10),(282,15,12),(330,10,9),(194,9,5),(255,10,8),(230,11,10),(301,10,9),(80,0,1),(151,0,5),(122,22,10),(300,180,178),(239,70,63),(237,94,84),(232,10,97),(353,60,57),(322,33,28),(351,43,39),(326,139,137),(356,0,138),(0,0,0)],
  [(0,0,0),(0,7,0),(1,14,11),(5,1,2),(183,1,9),(289,4,3),(331,5,4),(215,0,4),(271,4,3),(225,0,14),(319,9,8),(31,0,1),(172,0,3),(129,9,5),(300,106,103),(239,103,98),(237,126,122),(236,28,27),(355,9,7),(324,3,1),(351,21,18),(326,9,6),(356,0,139),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (forall_append (checkRows_sound orbitTable_ok rowChunk_8) (forall_append (checkRows_sound orbitTable_ok rowChunk_9) (forall_append (checkRows_sound orbitTable_ok rowChunk_10) (forall_append (checkRows_sound orbitTable_ok rowChunk_11) (forall_append (checkRows_sound orbitTable_ok rowChunk_12) (forall_append (checkRows_sound orbitTable_ok rowChunk_13) (forall_append (checkRows_sound orbitTable_ok rowChunk_14) (checkRows_sound orbitTable_ok rowChunk_15)))))))))))))))

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 :=
  A249609OrbitProof.all_rows
