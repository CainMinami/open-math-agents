import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Tactic

/- 列24の二進長除法で余りの周期を共有し、1694 < jを満たす109行の商の桁和が偶数であることを示す (351周期)。 -/
-- Credit: @huurou (column 23 bounded-step certificate, PR #398341)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6e017ffea020bbced91de5a884db839d8a91dd6/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.lean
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
  [(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma fallingCol (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    columnSpec.foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 = (x * B).descFactorial 24 := by
  let low (n c : ℕ) := (n * x + 0) * B + c; let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123948) 35925) 1237940039285380274896191448) 168423870) 1237940039285380267664454628) 241276443495) 1237940039285373874308788128) 137272511800830) 1237940039282974228860479668) 34701806448704205) 1237940038872023560597810168) 4070384057007569520) 1237940006203668906324919228) 220984454979433717395) 1237938834536120113161491728) 5304713715525445812975) 1237921450509025222949347648) 50779532534302850198975) 1237835033974624357446139648) 157375898285941510732799) 1237780499435104208038580224) 96538966652493066239999) 1237914187268641389922484224) 0) := rfl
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
        have f24 := lift 23 _ f23 (by decide)
        rw [f24]; simp only [Nat.succ_sub_one]; ring

private theorem expandCol (w : ℕ) : word w columnSpec = (2 ^ (w + 90)).descFactorial 24 := by
  rw [pow_add]; exact fallingCol (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 147926426347074375 w columnSpec ws with | some (_, 0) => true | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 147926426347074375 w columnSpec ws with
  | none => rw [hcs] at h; cases h
  | some sp => rcases sp with ⟨s, p⟩; rw [hcs] at h; cases p with
    | zero => have hst := checkSteps_sound horbs (by decide : 0 < 147926426347074375) hcs;
              have hpar : wt (word w columnSpec / 147926426347074375) % 2 = 0 := congrArg Prod.snd hst;
              rw [expandCol] at hpar; exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | r :: rs, ws :: wss => checkRow orbs (5918945 + 6123600 * r - 90) ws && checkRows orbs rs wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {rs : List ℕ} {wss : List (List StepRef)}, checkRows orbs rs wss = true →
      ∀ r ∈ rs, (Nat.digits 2 ((2 ^ (5918945 + 6123600 * r)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0
  | [], [], _, _, hr => by cases hr
  | r0 :: rs, ws :: wss, h, r, hr => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr'
    · have h1 := checkRow_sound horbs h.1
      rwa [show 5918945 + 6123600 * r - 90 + 90 = 5918945 + 6123600 * r by omega] at h1
    · exact checkRows_sound horbs h.2 r hr'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
private def orb0 : Orbit := (3,1,[(1,2,0),(2,1,1)])
private def orb1 : Orbit := (7436429,176509,[(360,1793124,0),(455,5367392,0),(720,6642969,1),(1080,6319646,0),(1440,5349677,1),(1800,2439770,1),(2160,1146478,0),(2520,4703031,1),(2880,499832,1),(3240,2763093,0),(3600,2116447,0),(3960,176509,0)])
private def orb2 : Orbit := (695715115095,24899502406,[(67415,421611913703,1),(249480,24899502406,0)])
private def orb3 : Orbit := (695715115095,46898399326,[(135455,603102813293,0),(249480,46898399326,1)])
private def orb4 : Orbit := (695715115095,71647158361,[(180815,88878597788,0),(249480,71647158361,1)])
private def orb5 : Orbit := (695715115095,74397020476,[(158135,361114947173,1),(249480,74397020476,0)])
private def orb6 : Orbit := (695715115095,242138609491,[(22055,58630114523,0),(249480,242138609491,1)])
private def orb7 : Orbit := (695715115095,280636679101,[(203495,391363430438,1),(249480,280636679101,1)])
private def orb8 : Orbit := (695715115095,321884610826,[(112775,663599779823,0),(249480,321884610826,0)])
private def orb9 : Orbit := (695715115095,354882956206,[(90095,330866463908,0),(249480,354882956206,0)])
private def orb10 : Orbit := (695715115095,398880750046,[(226175,209872530848,0),(249480,398880750046,0)])
private def orb11 : Orbit := (695715115095,456627854461,[(248855,179624047583,1),(249480,456627854461,1)])
private def orb12 : Orbit := (695715115095,541873580026,[(44735,270369497378,1),(249480,541873580026,0)])
private def q13_0 : { xs : List Point // Path 1843940345625 (0,307530149471,0) xs } := ⟨[(16635155,1837092311428,0),(33475055,906341470303,1),(100834655,871218797053,0),(218713955,1731724291678,0),(235553855,800973450553,1),(353637900,1782682425971,1),(471312455,678044094178,1),(707275800,1413894356846,0)], checkPathQM_sound (by decide +kernel)⟩
private def q13_1 : { xs : List Point // Path 1843940345625 (707275800,1413894356846,0) xs } := ⟨[(1060913700,1045106287721,0),(1414551600,676318218596,0),(1448026655,168765332053,0),(1549066055,116081322178,0),(1683785255,45835975678,1)], checkPathQM_sound (by decide +kernel)⟩
private def q13_2 : { xs : List Point // Path 1843940345625 (1683785255,45835975678,1) xs } := ⟨[(1768189500,307530149471,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb13 : Orbit := (1843940345625,307530149471,q13_0.1 ++ (q13_1.1 ++ (q13_2.1)))
private lemma orb13_ok : OrbitValid orb13 := ⟨by decide, by decide, Path.trans (q13_0.2) (Path.trans (q13_1.2) (q13_2.2)), by decide +kernel⟩
private def orb14 : Orbit := (8924671272825,197429455277,[(57050915,7580894565586,1),(70727580,197429455277,1)])
private def orb15 : Orbit := (8924671272825,259245360197,[(4081775,1270632923671,1),(20207880,6634010555072,1),(34393595,3820539001621,0),(40415760,4084104477122,0),(44497535,7645398118546,0),(60623640,1534198399172,1),(63991620,1109214052847,0),(64705415,6370445079571,1),(70727580,259245360197,0)])
private def orb16 : Orbit := (8924671272825,351969217577,[(40823375,5136814629211,0),(70727580,351969217577,0)])
private def orb17 : Orbit := (8924671272825,475601027417,[(30311820,5575413183317,1),(46028435,4323465141106,0),(56132375,8148324258031,1),(70727580,475601027417,0)])
private def orb18 : Orbit := (8924671272825,599232837257,[(713795,6115454471776,1),(51233495,7390407510751,1),(60623640,1874185876232,0),(70727580,599232837257,0)])
private def orb19 : Orbit := (8924671272825,653321754062,[(18778415,1016650183891,0),(26943840,6178118256287,1),(28882355,4841509300816,1),(57255660,2353259139362,1),(69298115,2291603222866,0),(70727580,653321754062,0)])
private def orb20 : Orbit := (8924671272825,807861516362,[(53070575,6055990258891,1),(70727580,807861516362,1)])
private def orb21 : Orbit := (8924671272825,1093760076617,[(21534035,4802202448231,0),(23575860,7043540925167,1),(50519700,3643666154567,1),(61949795,2252296370281,0),(70727580,1093760076617,1)])
private def orb22 : Orbit := (8924671272825,1155575981537,[(49396415,8913296081416,1),(53887680,3280497713162,0),(59500355,3813483925516,0),(60623640,2430529020512,1),(69604295,7638343042441,1),(70727580,1155575981537,0)])
private def orb23 : Orbit := (8924671272825,1441474541792,[(7755935,1894503224956,0),(30311820,6541286697692,1),(48171695,8269268419831,1),(67359600,1866458888117,0),(68379575,6994315380856,1),(70727580,1441474541792,0)])
private def orb24 : Orbit := (8924671272825,1464655506137,[(6837395,200277091741,1),(20207880,7839420701012,1),(37149215,2750183169691,0),(70727580,1464655506137,0)])
private def orb25 : Orbit := (8924671272825,1487836470482,[(13471920,8712570358007,0),(46334615,6820962082276,1),(53887680,3612758202107,1),(56438555,1721149926376,0),(66542495,5546009043301,1),(70727580,1487836470482,1)])
private def orb26 : Orbit := (8924671272825,1727373102047,[(16635155,1971101194096,0),(26739095,5795960311021,0),(37047780,5977216565297,0),(63991620,2577341794697,0),(67154855,3246054233071,0),(70727580,1727373102047,0)])
private def orb27 : Orbit := (8924671272825,1881912864347,[(407615,8451692530546,1),(10511555,3351880374646,0),(37047780,6131756327597,1),(40415760,5706771981272,0),(50927315,801974296696,0),(70727580,1881912864347,1)])
private def orb28 : Orbit := (8924671272825,1966909733612,[(7143575,3606870982441,0),(23575860,7916690582162,0),(37455395,6156777060391,0),(43783740,5366784504212,1),(70727580,1966909733612,0)])
private def orb29 : Orbit := (8924671272825,2036452626647,[(4387955,2404484440546,0),(33679800,6711280436222,1),(54907655,3679437479521,0),(70727580,2036452626647,1)])
private def orb30 : Orbit := (8924671272825,2067360579107,[(23371115,1716110586301,1),(70727580,2067360579107,0)])
private def orb31 : Orbit := (8924671272825,2129176484027,[(26943840,7653972986252,0),(31025615,505661100286,1),(41129555,4330520217211,1),(61337435,3055567178236,0),(63991620,2979145176677,0),(70727580,2129176484027,1)])
private def orb32 : Orbit := (8924671272825,2144630460257,[(50621135,2240201954101,0),(70727580,2144630460257,1)])
private def orb33 : Orbit := (8924671272825,2214173353292,[(17553695,5860463863981,0),(23575860,8163954201842,1),(33679800,6889001162867,0),(68073395,7135416902956,0),(70727580,2214173353292,0)])
private def orb34 : Orbit := (8924671272825,2221900341407,[(7143575,8196701922751,0),(70727580,2221900341407,0)])
private def orb35 : Orbit := (8924671272825,2275989258212,[(5000315,880588001866,0),(35312135,3430494079816,1),(50519700,4825895336162,1),(70727580,2275989258212,0)])
private def orb36 : Orbit := (8924671272825,2654611675847,[(30311820,7754423831747,0),(37047780,6904455139097,1),(40517195,7595004717796,0),(50621135,2495192561896,1),(60725075,6320051678821,0),(70727580,2654611675847,1)])
private def orb37 : Orbit := (8924671272825,3033234093482,[(45722255,506668968301,1),(70727580,3033234093482,0)])
private def orb38 : Orbit := (8924671272825,3110503974632,[(2244695,8403314865826,1),(70727580,3110503974632,1)])
private def orb39 : Orbit := (8924671272825,3388675546772,[(1326155,2762277585871,0),(11430095,6587136702796,1),(40415760,7213534663697,1),(63991620,4238644239422,1),(70727580,3388675546772,0)])
private def orb40 : Orbit := (8924671272825,3465945427922,[(18472235,625597394071,0),(28576175,4450456510996,1),(48784055,3175503472021,0),(53887680,5590867159547,0),(57255660,5165882813222,0),(70727580,3465945427922,0)])
private def orb41 : Orbit := (8924671272825,3543215309072,[(55826195,4586518693021,0),(70727580,3543215309072,1)])
private def orb42 : Orbit := (8924671272825,3744117000062,[(17553695,6625435687366,0),(27657635,1525623531466,0),(53887680,5869038731687,1),(70727580,3744117000062,1)])
private def orb43 : Orbit := (8924671272825,4107285441467,[(3163235,4011026056456,1),(40415760,7932144558392,0),(63786875,186166939531,0),(70727580,4107285441467,1)])
private def orb44 : Orbit := (8924671272825,4655901597632,[(52152035,8020325020126,1),(70727580,4655901597632,1)])
private def orb45 : Orbit := (8924671272825,4787260395587,[(6531215,8600856996766,1),(16635155,3501044840866,1),(40415760,8612119512512,0),(70727580,4787260395587,1)])
private def orb46 : Orbit := (8924671272825,5049977991497,[(36536855,4440377830846,1),(56744735,3165424791871,1),(60623640,6324931030472,1),(70727580,5049977991497,1)])
private def orb47 : Orbit := (8924671272825,5073158955842,[(15410435,7901396594356,1),(70727580,5073158955842,0)])
private def orb48 : Orbit := (8924671272825,5320422575522,[(15716615,8658305473621,1),(43783740,8720297346122,1),(46028435,2283540278746,1),(70727580,5320422575522,0)])
private def orb49 : Orbit := (8924671272825,5459508361592,[(10205375,1985211346306,1),(40517195,4535117424256,0),(50519700,8009414439542,0),(70727580,5459508361592,0)])
private def orb50 : Orbit := (8924671272825,5521324266512,[(7755935,3934428087316,0),(17859875,7759287204241,1),(43783740,8921199037112,0),(48171695,1384522009366,1),(50519700,8071230344462,0),(53887680,7646245998137,0),(58275635,5209381126291,1),(70727580,5521324266512,0)])
private def orb51 : Orbit := (8924671272825,5652683064467,[(42966635,191206279606,0),(70727580,5652683064467,0)])
private def orb52 : Orbit := (8924671272825,6278569101782,[(58581815,5057193056026,1),(70727580,6278569101782,0)])
private def orb53 : Orbit := (8924671272825,7097629841972,[(36230675,5800999651096,1),(56438555,4526046612121,0),(57255660,8797567227272,0),(70727580,7097629841972,1)])
private def orb54 : Orbit := (8924671272825,7429890330917,[(33168875,1380490537306,0),(70727580,7429890330917,0)])
private def orb55 : Orbit := (8924671272825,8109865285037,[(46640795,870509321716,1),(70727580,8109865285037,0)])
private def orb56 : Orbit := (8924671272825,8364855892832,[(16328975,2910434184076,0),(70727580,8364855892832,1)])
private def orb57 : Orbit := (13922487185607,2286486369143,[(111550955,4409916647215,0),(212182740,2286486369143,0)])
private def orb58 : Orbit := (13922487185607,4832696931038,[(3367980,9252534132818,0),(20921675,1053111436456,0),(31025615,7682867239126,0),(127983240,5716664371394,0),(141455160,9473525992907,1),(192688655,2379062596990,1),(212182740,4832696931038,1)])
private def orb59 : Orbit := (13922487185607,12250336756634,[(127778495,256492557400,1),(212182740,12250336756634,1)])
private def q60_0 : { xs : List Point // Path 20283343801875 (0,15636230431,0) xs } := ⟨[(131452655,2032032018833,0),(215652155,11690767162583,0),(249331955,11497592459708,0),(353637900,16242311271931,0),(485090555,10145369539583,1),(687169355,8986321322333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q60_1 : { xs : List Point // Path 20283343801875 (687169355,8986321322333,0) xs } := ⟨[(1060913700,8128973751181,1),(1259725955,5702351373458,0),(1414551600,4072304990806,1),(1495484555,4350128453333,1),(1647043655,13622514191333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q60_2 : { xs : List Point // Path 20283343801875 (1647043655,13622514191333,0) xs } := ⟨[(1768189500,15636230431,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb60 : Orbit := (20283343801875,15636230431,q60_0.1 ++ (q60_1.1 ++ (q60_2.1)))
private lemma orb60_ok : OrbitValid orb60 := ⟨by decide, by decide, Path.trans (q60_0.2) (Path.trans (q60_1.2) (q60_2.2)), by decide +kernel⟩
private def q61_0 : { xs : List Point // Path 20283343801875 (0,929589271306,0) xs } := ⟨[(440694455,2839853503583,1),(707275800,13099595552431,1),(895371755,10373666915708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q61_1 : { xs : List Point // Path 20283343801875 (895371755,10373666915708,0) xs } := ⟨[(1060913700,9042926792056,0),(1164810155,8828269292708,0),(1400568755,7476046372583,0),(1414551600,4986258031681,1),(1602647555,6316998155333,0),(1768189500,929589271306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb61 : Orbit := (20283343801875,929589271306,q61_0.1 ++ (q61_1.1))
private lemma orb61_ok : OrbitValid orb61 := ⟨by decide, by decide, Path.trans (q61_0.2) (q61_1.2), by decide +kernel⟩
private def q62_0 : { xs : List Point // Path 20283343801875 (0,1057863382306,0) xs } := ⟨[(532548455,12639079340333,0),(707275800,13227869663431,1),(818826755,855422464958,1),(919866155,275898356333,0),(953545955,82723653458,1),(1004065655,9934633500083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q62_1 : { xs : List Point // Path 20283343801875 (1004065655,9934633500083,0) xs } := ⟨[(1060913700,9171200903056,0),(1138784855,9161934688583,0),(1172464655,8968759985708,1),(1414551600,5114532142681,1),(1711341455,5877964739708,1),(1768189500,1057863382306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb62 : Orbit := (20283343801875,1057863382306,q62_0.1 ++ (q62_1.1))
private lemma orb62_ok : OrbitValid orb62 := ⟨by decide, by decide, Path.trans (q62_0.2) (q62_1.2), by decide +kernel⟩
private def q63_0 : { xs : List Point // Path 20283343801875 (0,1218206021056,0) xs } := ⟨[(125329055,7598975728958,1),(175848755,17450885575583,0),(209528555,17257710872708,1),(260048255,6826276917458,0),(276888155,16871361466958,0),(310567955,16678186764083,1),(353637900,17444881062556,1),(495806855,5474053997333,1),(529486655,5280879294458,0),(596846255,4894529888708,0),(707275800,13388212302181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q63_1 : { xs : List Point // Path 20283343801875 (707275800,13388212302181,1) xs } := ⟨[(1060913700,9331543541806,1),(1236762455,1224210534083,0),(1287282155,11076120380708,0),(1388321555,10496596272083,1),(1414551600,5274874781431,1),(1539880655,19768982010083,1),(1708279655,18803108495708,1)], checkPathQM_sound (by decide +kernel)⟩
private def q63_2 : { xs : List Point // Path 20283343801875 (1708279655,18803108495708,1) xs } := ⟨[(1758799355,8371674540458,0),(1768189500,1218206021056,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb63 : Orbit := (20283343801875,1218206021056,q63_0.1 ++ (q63_1.1 ++ (q63_2.1)))
private lemma orb63_ok : OrbitValid orb63 := ⟨by decide, by decide, Path.trans (q63_0.2) (Path.trans (q63_1.2) (q63_2.2)), by decide +kernel⟩
private def q64_0 : { xs : List Point // Path 20283343801875 (0,1554925562431,0) xs } := ⟨[(353637900,17781600603931,1),(677983955,11251733746958,1),(762183455,627125088833,0),(795863255,433950385958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q64_1 : { xs : List Point // Path 20283343801875 (795863255,433950385958,0) xs } := ⟨[(1060913700,9668263083181,1),(1216860755,8160938500958,1),(1452619355,6808715580833,1),(1536818855,16467450724583,0),(1553658755,6229191472208,1),(1705217855,15501577210208,1),(1722057755,5263317957833,1),(1768189500,1554925562431,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb64 : Orbit := (20283343801875,1554925562431,q64_0.1 ++ (q64_1.1))
private lemma orb64_ok : OrbitValid orb64 := ⟨by decide, by decide, Path.trans (q64_0.2) (q64_1.2), by decide +kernel⟩
private def q65_0 : { xs : List Point // Path 20283343801875 (0,2019919214806,0) xs } := ⟨[(143699855,11181488400458,1),(211059455,10795138994708,1),(353637900,18246594256306,0),(682576655,8090693154458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q65_1 : { xs : List Point // Path 20283343801875 (682576655,8090693154458,1) xs } := ⟨[(1060913700,10133256735556,1),(1103574155,15817681269458,1),(1137253955,15624506566583,0),(1288813055,4613548502708,0),(1414551600,6076587975181,0),(1474051955,13692759537833,0),(1541411555,13306410132083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q65_2 : { xs : List Point // Path 20283343801875 (1541411555,13306410132083,1) xs } := ⟨[(1768189500,2019919214806,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb65 : Orbit := (20283343801875,2019919214806,q65_0.1 ++ (q65_1.1 ++ (q65_2.1)))
private lemma orb65_ok : OrbitValid orb65 := ⟨by decide, by decide, Path.trans (q65_0.2) (Path.trans (q65_1.2) (q65_2.2)), by decide +kernel⟩
private def q66_0 : { xs : List Point // Path 20283343801875 (0,2212330381306,0) xs } := ⟨[(550919255,4051585730708,1),(651958655,3472061622083,0),(668798555,13517146171583,0),(707275800,14382336662431,0),(921397055,1926663999083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q66_1 : { xs : List Point // Path 20283343801875 (921397055,1926663999083,1) xs } := ⟨[(1060913700,10325667902056,0),(1106635955,11005875034208,0),(1342394555,9653652114083,0),(1414551600,6268999141681,0),(1768189500,2212330381306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb66 : Orbit := (20283343801875,2212330381306,q66_0.1 ++ (q66_1.1))
private lemma orb66_ok : OrbitValid orb66 := ⟨by decide, by decide, Path.trans (q66_0.2) (q66_1.2), by decide +kernel⟩
private def q67_0 : { xs : List Point // Path 20283343801875 (0,3238523269306,0) xs } := ⟨[(207997655,7493607709208,1),(353637900,19465198310806,0),(494275955,15993294635708,0),(679514855,4789161868958,1),(707275800,15408529550431,1),(881593655,3630113651708,1)], checkPathQM_sound (by decide +kernel)⟩
private def q67_1 : { xs : List Point // Path 20283343801875 (881593655,3630113651708,1) xs } := ⟨[(1060913700,11351860790056,1),(1134192155,12322975281083,1),(1167871955,12129800578208,0),(1538349755,10004878846583,0),(1768189500,3238523269306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb67 : Orbit := (20283343801875,3238523269306,q67_0.1 ++ (q67_1.1))
private lemma orb67_ok : OrbitValid orb67 := ⟨by decide, by decide, Path.trans (q67_0.2) (q67_1.2), by decide +kernel⟩
private def q68_0 : { xs : List Point // Path 20283343801875 (0,3463002963556,0) xs } := ⟨[(335062355,14693755725458,0),(452941655,3875972364458,1),(570820955,13341532805333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q68_1 : { xs : List Point // Path 20283343801875 (570820955,13341532805333,0) xs } := ⟨[(1060913700,11576340484306,0),(1328616455,19136773891583,1),(1379136155,8705339936333,1),(1414551600,7519671723931,1),(1547535155,7739466421958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q68_2 : { xs : List Point // Path 20283343801875 (1547535155,7739466421958,0) xs } := ⟨[(1768189500,3463002963556,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb68 : Orbit := (20283343801875,3463002963556,q68_0.1 ++ (q68_1.1 ++ (q68_2.1)))
private lemma orb68_ok : OrbitValid orb68 := ⟨by decide, by decide, Path.trans (q68_0.2) (Path.trans (q68_1.2) (q68_2.2)), by decide +kernel⟩
private def q69_0 : { xs : List Point // Path 20283343801875 (0,11592374748181,0) xs } := ⟨[(253924655,223214346458,0),(624402455,18381636416708,0),(674922155,7950202461458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q69_1 : { xs : List Point // Path 20283343801875 (674922155,7950202461458,0) xs } := ⟨[(1060913700,19705712268931,1),(1079079755,5632106026958,1),(1264318655,14711317062083,1),(1414551600,15649043508556,1),(1415877755,3700358998208,0),(1668476255,12393220627583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q69_2 : { xs : List Point // Path 20283343801875 (1668476255,12393220627583,0) xs } := ⟨[(1768189500,11592374748181,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb69 : Orbit := (20283343801875,11592374748181,q69_0.1 ++ (q69_1.1 ++ (q69_2.1)))
private lemma orb69_ok : OrbitValid orb69 := ⟨by decide, by decide, Path.trans (q69_0.2) (Path.trans (q69_1.2) (q69_2.2)), by decide +kernel⟩
private def orb70 : Orbit := (69612435928035,152238639433,[(16328975,36110954634149,0),(70727580,46560529258123,0),(181870920,10096872343438,1),(198199895,6277053522134,0),(212182740,152238639433,0)])
private def orb71 : Orbit := (69612435928035,2121948696748,[(103284095,2516697958169,0),(113388035,35665476971519,1),(127983240,6541785898528,0),(212182740,2121948696748,1)])
private def orb72 : Orbit := (69612435928035,2323723873351,[(10103940,68621281900051,0),(23575860,17793154079581,0),(51845855,40358715170168,1),(61949795,3895058255483,0),(151559100,22212991281361,1),(203404955,50303348874173,1),(212182740,2323723873351,1)])
private def orb73 : Orbit := (69612435928035,2602365783898,[(70727580,49010656402588,1),(124615260,54535452904813,0),(125635235,2346368263634,0),(166050995,65329048388999,1),(212182740,2602365783898,0)])
private def orb74 : Orbit := (69612435928035,4053225387091,[(14185715,7917459503348,0),(54601475,1287703700678,0),(84913295,31121604812693,1),(87567480,21732574194211,1),(141455160,27257370696436,0),(158295060,68140864812901,0),(181870920,13997859091096,1),(212182740,4053225387091,0)])
private def orb75 : Orbit := (69612435928035,5369568205882,[(45722255,54121354488596,0),(70727580,51777858824572,0),(212182740,5369568205882,0)])
private def orb76 : Orbit := (69612435928035,7233586504024,[(94711055,69120849435032,0),(104814995,32657192520347,1),(127983240,11653423705804,1),(141455160,30437731813369,1),(151559100,27122853912034,1),(165438635,22712558816342,0),(212182740,7233586504024,1)])
private def orb77 : Orbit := (69612435928035,7464186705856,[(33679800,19618739010751,1),(41435735,6987197325503,0),(53887680,12988983208081,0),(122267255,63340121648198,1),(162683015,56710365845528,0),(212182740,7464186705856,1)])
private def orb78 : Orbit := (69612435928035,7473795047599,[(53070575,17786099959022,0),(212182740,7473795047599,0)])
private def orb79 : Orbit := (69612435928035,8252070728782,[(30311820,67919872952812,1),(31025615,30458629232426,1),(61337435,60292530344441,0),(70727580,54660361347472,0),(212182740,8252070728782,0)])
private def orb80 : Orbit := (69612435928035,11009664809023,[(63991620,13219583409913,0),(69910475,5189563933949,1),(170949875,58227610355309,1),(212182740,11009664809023,1)])
private def orb81 : Orbit := (69612435928035,13440575270002,[(53070575,55575708034241,1),(73278455,52260830132906,1),(77463540,34434801978457,1),(141455160,36644720579347,0),(174317855,35686440626231,0),(191974860,20070331072672,0),(212182740,13440575270002,0)])
private def orb82 : Orbit := (69612435928035,14382192760816,[(60623640,64105361280841,0),(141556595,32405628663803,0),(202180235,22460994959798,0),(212182740,14382192760816,1)])
private def orb83 : Orbit := (69612435928035,16467202919047,[(58581815,69529640701916,0),(70727580,62875493537737,0),(212182740,16467202919047,1)])
private def orb84 : Orbit := (69612435928035,16640153070421,[(70727580,63048443689111,1),(86138015,18320673154178,0),(212182740,16640153070421,0)])
private def orb85 : Orbit := (69612435928035,19244013682774,[(47253155,3897678712322,1),(151559100,39133281090784,1),(198812255,13842312416327,0),(212182740,19244013682774,0)])
private def orb86 : Orbit := (69612435928035,21367457207977,[(70727580,67775747826667,1),(87056555,310273299731,0),(212182740,21367457207977,0)])
private def orb87 : Orbit := (69612435928035,21982391079529,[(75727895,65255675597507,1),(136351535,55311041893502,1),(141455160,45186536388874,0),(151559100,41871658487539,0),(212182740,21982391079529,1)])
private def orb88 : Orbit := (69612435928035,22453199824936,[(35924495,527771217368,1),(141455160,45657345134281,1),(157171775,50250939737393,1),(191974860,29082955627606,0),(212182740,22453199824936,0)])
private def orb89 : Orbit := (69612435928035,22799100127684,[(77258795,25149583676612,0),(168194255,45038851084622,0),(191974860,29428855930354,0),(212182740,22799100127684,1)])
private def orb90 : Orbit := (69612435928035,23337167265292,[(2244695,29698696749116,0),(212182740,23337167265292,1)])
private def orb91 : Orbit := (69612435928035,24816851893714,[(32250335,19646624314712,0),(63991620,27026770494604,1),(123185795,39535891722722,1),(133289735,3072234808037,0),(141455160,48020997203059,1),(191974860,31446607696384,0),(212182740,24816851893714,1)])
private def orb92 : Orbit := (69612435928035,24903326969401,[(103896455,57326173202693,1),(212182740,24903326969401,1)])
private def orb93 : Orbit := (69612435928035,27795437834044,[(34699775,64666072808732,1),(37047780,62049176147839,1),(97671420,42159908739829,0),(107775360,38845030838494,1),(111143340,60944216847394,1),(166050995,8313148486037,0),(181870920,37740071538049,1),(186258875,4998270584702,0),(196362815,38147049598052,1),(212182740,27795437834044,1)])
private def orb94 : Orbit := (69612435928035,31340915937211,[(113694215,19775026699823,0),(212182740,31340915937211,0)])
private def orb95 : Orbit := (69612435928035,32148016643623,[(63991620,34357935244513,1),(72359915,59288895375104,0),(92567795,55974017473769,1),(107775360,43197609648073,0),(203711135,2935971052409,1),(212182740,32148016643623,0)])
private def orb96 : Orbit := (69612435928035,33224150918839,[(34393595,19188044367887,1),(54601475,15873166466552,1),(97671420,47588621824624,0),(212182740,33224150918839,0)])
private def orb97 : Orbit := (69612435928035,35174644292668,[(20003135,52331582467559,1),(30107075,15867925552874,0),(53887680,40699440794893,1),(70522835,9238169750204,0),(127983240,39594481494448,0),(212182740,35174644292668,0)])
private def orb98 : Orbit := (69612435928035,37288479476128,[(20615495,49894557607289,0),(87567480,54967828283248,0),(101447015,36635046001949,1),(141862775,30005290199279,1),(191974860,43918235278798,0),(212182740,37288479476128,1)])
private def orb99 : Orbit := (69612435928035,41179857882043,[(33679800,53334410186938,0),(34393595,23165897849489,0),(44497535,56314676862839,1),(95017235,13221264145484,0),(125329055,43055165257499,0),(141455160,64384003191388,1),(151559100,61069125290053,1),(161663040,57754247388718,1),(171766980,54439369487383,0),(185952695,33110531553494,0),(212182740,41179857882043,1)])
private def orb100 : Orbit := (69612435928035,41679491652679,[(67359600,65988596262469,1),(76340255,38317379292587,1),(96548135,35002501391252,0),(97671420,56043962558464,0),(126859955,64836402503267,0),(138087180,42784450953124,0),(141455160,64883636962024,0),(212182740,41679491652679,0)])
private def orb101 : Orbit := (69612435928035,44879069453098,[(101435,1245776391254,0),(40517195,64228456516619,1),(138087180,45984028753543,0),(161764475,44339189108609,0),(191974860,51508825255768,1),(212182740,44879069453098,1)])
private def orb102 : Orbit := (69612435928035,46733479409497,[(193607195,46692359350031,0),(212182740,46733479409497,0)])
private def orb103 : Orbit := (69612435928035,48876139618186,[(83994755,60287289430763,1),(161663040,65450529124861,1),(174930215,10564120910738,0),(212182740,48876139618186,1)])
private def orb104 : Orbit := (69612435928035,50768982941557,[(7143575,47242655286221,0),(212182740,50768982941557,1)])
private def orb105 : Orbit := (69612435928035,51604908673198,[(88893635,12513740798954,1),(117879300,59339623776313,0),(138087180,52709867973643,0),(159621215,35717886108299,0),(210140915,62236909318979,0),(212182740,51604908673198,1)])
private def orb106 : Orbit := (69612435928035,51864333900259,[(46640795,22188467448542,1),(212182740,51864333900259,0)])
private def orb107 : Orbit := (69612435928035,54179944260322,[(94098695,26475534837146,0),(212182740,54179944260322,0)])
private def orb108 : Orbit := (69612435928035,60396541368043,[(55826195,10364966190974,0),(212182740,60396541368043,0)])
private def orb109 : Orbit := (69612435928035,66094288021642,[(50621135,38372408886206,0),(212182740,66094288021642,0)])
private def orb110 : Orbit := (73050087084975,1376984399254,[(339575,40599895842647,1),(748440,43119891304954,0),(1496880,11812711125679,0),(2245320,53555618031379,0),(2993760,22248437852104,0),(3742200,63991344757804,0),(4490640,32684164578529,1),(5239080,1376984399254,0)])
private def orb111 : Orbit := (73050087084975,2861909941354,[(271535,16057376466272,0),(748440,44604816847054,1),(1496880,13297636667779,1),(2993760,23733363394204,1),(3742200,65476270299904,0),(4490640,34169090120629,1),(5239080,2861909941354,1)])
private def orb112 : Orbit := (73050087084975,3563124780679,[(748440,45306031686379,0),(1496880,13998851507104,1),(3877655,59078969255447,1),(4490640,34870304959954,1),(5239080,3563124780679,1)])
private def orb113 : Orbit := (73050087084975,3686868575854,[(815855,18655996164947,0),(1496880,14122595302279,1),(2245320,55865502207979,0),(3742200,66301228934404,0),(5239080,3686868575854,1)])
private def orb114 : Orbit := (73050087084975,4718066868979,[(748440,46460973774679,0),(1496255,44930928673772,0),(1496880,15153793595404,0),(2245320,56896700501104,0),(2993760,25589520321829,0),(3742200,67332427227529,0),(4490640,36025247048254,0),(5239080,4718066868979,0)])
private def orb115 : Orbit := (73050087084975,7234190704204,[(1496880,17669917430629,0),(2108615,53015523291872,1),(2993760,28105644157054,1),(5239080,7234190704204,0)])
private def orb116 : Orbit := (73050087084975,9832810402879,[(679775,68029770439772,0),(748440,51575717308579,0),(1496880,20268537129304,0),(2245320,62011444035004,1),(3742200,72447170761429,1),(4490640,41139990582154,1),(5239080,9832810402879,0)])
private def orb117 : Orbit := (73050087084975,24269586506629,[(1496880,34705313233054,1),(2993760,45141039959479,0),(4490640,55576766685904,0),(4966295,48395754938672,1),(5239080,24269586506629,1)])
private def orb118 : Orbit := (73050087084975,25672016185279,[(748440,67414923090979,1),(1700375,13747492289672,1),(2993760,46543469638129,1),(4490640,56979196364554,1),(5239080,25672016185279,1)])
private def orb119 : Orbit := (73050087084975,26661966546679,[(748440,68404873452379,0),(1496880,37097693273104,0),(2993760,47533419999529,1),(3401375,36557598533597,1),(4490640,57969146725954,0),(5239080,26661966546679,0)])
private def orb120 : Orbit := (73050087084975,37757660180704,[(1292135,18944731687022,1),(1496880,48193386907129,0),(2993760,58629113633554,0),(4490640,69064840359979,1),(5239080,37757660180704,0)])
private def orb121 : Orbit := (311424055467525,2876147957407,[(53070575,36893491678451,1),(424365480,2876147957407,1)])
private def orb122 : Orbit := (311424055467525,4271196427222,[(76952615,25604149859696,0),(161663040,78419781062347,0),(258823535,203560752983996,0),(303118200,182227799551522,1),(424365480,4271196427222,0)])
private def orb123 : Orbit := (311424055467525,5842091342812,[(53070575,194088491104916,1),(73278455,179258774177891,1),(202078800,20671808269837,1),(269438400,25615047245512,1),(343533960,124479826759012,0),(376396655,268237075740041,1),(424365480,5842091342812,1)])
private def orb124 : Orbit := (311424055467525,8362557065587,[(405789935,1126324607816,1),(424365480,8362557065587,1)])
private def orb125 : Orbit := (311424055467525,11265977270272,[(112469495,302562301955321,0),(202078800,26095694197297,0),(274132535,183924566539121,0),(377213760,288087359908072,1),(395379815,94946264976971,1),(424365480,11265977270272,1)])
private def orb126 : Orbit := (311424055467525,14231920655677,[(94303440,83437266315127,1),(101039400,177358806852952,0),(132677375,133503528987236,0),(242494560,281166825342127,1),(354964055,281800698257486,1),(415587695,237311547476411,1),(424365480,14231920655677,0)])
private def orb127 : Orbit := (311424055467525,18991497787987,[(94098695,89108162977241,0),(424365480,18991497787987,1)])
private def orb128 : Orbit := (311424055467525,19030574775937,[(7143575,222692846284316,0),(424365480,19030574775937,1)])
private def orb129 : Orbit := (311424055467525,20019222571072,[(13879535,270147940450796,1),(53887680,148543435938622,0),(94711055,210829072742696,0),(255966480,163373152865647,0),(397829255,299807374304846,1),(424365480,20019222571072,1)])
private def orb130 : Orbit := (311424055467525,25853416872007,[(33679800,184037064093607,1),(89812175,212212398116126,0),(110020055,197382681189101,0),(175134960,287845082582782,0),(271683095,78744945772901,1),(282910320,233469453850357,0),(303118200,203810019996307,0),(424365480,25853416872007,1)])
private def orb131 : Orbit := (311424055467525,26521633365952,[(141455160,130329651855127,1),(227593175,268377752896661,0),(424365480,26521633365952,0)])
private def orb132 : Orbit := (311424055467525,32547304907842,[(6735960,126468845445667,0),(111857135,144605301263831,1),(152272895,114945867409781,1),(175134960,294538970618617,0),(282910320,240163341886192,0),(313935935,307732187461106,1),(424365480,32547304907842,1)])
private def orb133 : Orbit := (311424055467525,34430815727032,[(67359600,39374054702707,1),(79402055,173467564563701,1),(148191120,232160374754032,0),(281480855,25170395293451,0),(350269920,246990091681057,0),(382520255,262445866125851,0),(424365480,34430815727032,1)])
private def orb134 : Orbit := (311424055467525,36490172991997,[(74095560,135354952505497,1),(181053815,167395000636271,0),(282093215,93246416001146,1),(424365480,36490172991997,0)])
private def orb135 : Orbit := (311424055467525,36892665967882,[(181870920,81381816748957,1),(320059535,208578238236776,0),(380683175,164089087455701,1),(424365480,36892665967882,0)])
private def orb136 : Orbit := (311424055467525,39999286509907,[(181870920,84488437290982,0),(196975175,273993116065076,1),(257598815,229503965284001,0),(323326080,188296455780157,0),(424365480,39999286509907,1)])
private def orb137 : Orbit := (311424055467525,44637724979572,[(177379655,209246454730721,0),(276174360,158332221420097,0),(399666335,46119568533446,0),(424365480,44637724979572,0)])
private def orb138 : Orbit := (311424055467525,44880002304862,[(141455160,148688020794037,1),(200036975,151299189299666,1),(424365480,44880002304862,0)])
private def orb139 : Orbit := (311424055467525,48592316160112,[(2244695,235939945199366,0),(424365480,48592316160112,0)])
private def orb140 : Orbit := (311424055467525,50342965220272,[(10817735,227651716055171,0),(47151720,84945638049997,0),(148191120,248072524247272,1),(172480775,109013980638971,1),(229022640,129434788831072,0),(233104415,64524829857896,1),(249230520,99775354977022,1),(293728055,20035679076821,1),(354351695,286970583763271,1),(370477800,233242807320247,0),(424365480,50342965220272,1)])
private def orb141 : Orbit := (311424055467525,54575003015257,[(14491895,56588293605251,1),(141455160,158383021504432,0),(148191120,252304562042257,1),(176154935,249374613656576,1),(236778575,204885462875501,1),(249230520,104007392772007,1),(256986455,190055745948476,0),(303118200,232531606139557,0),(390685680,207815411261182,1),(424365480,54575003015257,1)])
private def orb142 : Orbit := (311424055467525,58529594195797,[(26943840,122791700879572,0),(41435735,246408670271171,0),(81851495,216749236417121,1),(168399000,226599719368747,1),(424365480,58529594195797,1)])
private def orb143 : Orbit := (311424055467525,59631565255987,[(50621135,54349182195716,1),(424365480,59631565255987,0)])
private def orb144 : Orbit := (311424055467525,62112953990812,[(45722255,108216810084791,0),(282910320,269728990969162,0),(424365480,62112953990812,0)])
private def orb145 : Orbit := (311424055467525,72487894291537,[(282910320,280103931269887,0),(299239295,52297640328341,1),(424365480,72487894291537,1)])
private def orb146 : Orbit := (311424055467525,74058789207127,[(113694215,27995661522236,1),(424365480,74058789207127,0)])
private def orb147 : Orbit := (311424055467525,75383499098632,[(94303440,144588844758082,1),(108182975,21008696076776,1),(168806615,287943600763226,0),(276174360,189077995539157,0),(391093295,124816714565951,0),(417629520,292886014028332,0),(424365480,75383499098632,0)])
private def orb148 : Orbit := (311424055467525,86219547857167,[(127778495,201814011622631,1),(424365480,86219547857167,1)])
private def orb149 : Orbit := (311424055467525,87208195652302,[(80831520,279994515703627,0),(134514455,249269105789111,1),(255761735,160290804226961,1),(424365480,87208195652302,1)])
private def orb150 : Orbit := (311424055467525,87911581435402,[(24289655,28933509233036,1),(26943840,152173688119177,0),(121247280,221379033778627,1),(141455160,191719599924577,1),(168399000,255981706608352,0),(266784215,162400961576261,1),(307199975,132741527722211,0),(424365480,87911581435402,1)])
private def orb151 : Orbit := (311424055467525,88900229230537,[(91649255,31899452618441,0),(273520175,209856055742741,1),(282910320,296516266208887,0),(303118200,266856832354837,1),(424365480,88900229230537,0)])
private def orb152 : Orbit := (311424055467525,95117378013382,[(67154855,95040049748051,1),(188402135,6061748185901,0),(202078800,109947094940407,1),(424365480,95117378013382,1)])
private def orb153 : Orbit := (311424055467525,103272745398547,[(74095560,202137524912047,1),(102671735,271027172679671,1),(122879615,256197455752646,0),(203711135,196878588044546,0),(370477800,286172587498522,0),(424365480,103272745398547,1)])
private def orb154 : Orbit := (311424055467525,106101919326127,[(103896455,108650564651036,1),(424365480,106101919326127,0)])
private def orb155 : Orbit := (311424055467525,113018546193277,[(50621135,81042672664361,1),(181870920,157507696974352,1),(414362975,125531823445436,1),(424365480,113018546193277,1)])
private def orb156 : Orbit := (311424055467525,113901686120947,[(53682935,166222690997771,1),(94098695,136563257143721,1),(249230520,163334075877697,1),(276174360,227596182561472,0),(316385375,284860426413971,0),(424365480,113901686120947,0)])
private def orb157 : Orbit := (311424055467525,115871166313627,[(7755935,195987632719286,0),(202078800,130700883240652,0),(229022640,194962989924427,1),(310874135,284965934281436,1),(351289895,255306500427386,0),(424365480,115871166313627,1)])
private def orb158 : Orbit := (311424055467525,128840818614232,[(258823535,265845564077501,1),(424365480,128840818614232,0)])
private def orb159 : Orbit := (311424055467525,154541753588947,[(26943840,218803860272722,1),(151660535,27655691727071,0),(202078800,169371470515972,1),(272907815,250101445632446,1),(313323575,220442011778396,0),(424365480,154541753588947,0)])
private def orb160 : Orbit := (311424055467525,157023142323772,[(268008935,303969073521521,1),(424365480,157023142323772,1)])
private def orb161 : Orbit := (311424055467525,181071120708202,[(56132375,55017398689661,1),(202078800,195900837635227,0),(343533960,299708856124402,0),(359250575,143995700251811,1),(424365480,181071120708202,0)])
private def orb162 : Orbit := (311424055467525,190066643334292,[(323733695,23974639462181,0),(424365480,190066643334292,0)])
private def orb163 : Orbit := (311424055467525,209515260237007,[(226368455,97150207097351,0),(246576335,82320490170326,0),(269438400,229288216139707,0),(424365480,209515260237007,0)])
private def orb164 : Orbit := (348062179640175,6232936574101,[(40415760,271423168680901,0),(50519700,337720726707601,1),(80831520,188551221147526,0),(105121175,224397998096618,0),(115225115,257546777109968,0),(121247280,105679273614151,0),(125329055,290695556123318,1),(135432995,323844335136668,1),(175848755,108377271549893,0),(198710820,265898372178676,1),(209528555,218873201594393,1),(212182740,6232936574101,1)])
private def orb165 : Orbit := (348062179640175,6254773714426,[(16635155,43477290503993,0),(90730715,286568336601893,1),(144823140,260395412816776,1),(174930215,214745982072968,0),(198710820,265920209319001,0),(212182740,6254773714426,1)])
private def orb166 : Orbit := (348062179640175,10517383505866,[(6735960,54715755523666,0),(58275635,157458428144363,0),(68379575,190607207157713,0),(71747555,201656800162163,0),(127983240,154162092563716,1),(141455160,242558836599316,1),(142475135,85636073615438,0),(172786955,185082410655488,0),(181870920,159686889065941,1),(198710820,270182819110441,1),(209834735,306627933704438,1),(212182740,10517383505866,1)])
private def orb167 : Orbit := (348062179640175,12862692376771,[(713795,233237672500178,1),(3367980,34961878385671,0),(24289655,310584823531328,0),(54601475,61968980931203,0),(70727580,128883418923496,0),(121247280,112309029416821,0),(142168955,1196219406728,0),(144823140,267003331479121,0),(196056635,177989707477928,1),(212182740,12862692376771,0)])
private def orb168 : Orbit := (348062179640175,13858465975591,[(5306495,269439283730963,1),(43783740,301147884091291,0),(53887680,19383262477816,0),(69298115,131319371175338,0),(146761655,37397830637513,0),(185238900,185127157544566,0),(197281355,203141725704263,0),(212182740,13858465975591,1)])
private def orb169 : Orbit := (348062179640175,18278303177371,[(86138015,188777254798478,0),(141455160,250319756270821,1),(156865595,72756528251753,0),(212182740,18278303177371,1)])
private def orb170 : Orbit := (348062179640175,19531755032026,[(3367980,41630941040926,1),(17247515,24610001263193,1),(80831520,201850039605451,1),(121654895,19085204760968,0),(141862775,85382762787668,0),(212182740,19531755032026,0)])
private def orb171 : Orbit := (348062179640175,35931447416101,[(3367980,58030633425001,0),(41435735,288948584897318,1),(129003215,228175823372843,1),(144823140,290072086518451,0),(199730795,112155096826118,1),(212182740,35931447416101,0)])
private def orb172 : Orbit := (348062179640175,36088674826441,[(57050915,16958267293313,0),(77258795,83255825320013,0),(80831520,218406959399866,1),(212182740,36088674826441,0)])
private def orb173 : Orbit := (348062179640175,45164190345511,[(58581815,260394340208348,1),(129309395,144373613661623,0),(141455160,277205643438961,1),(212182740,45164190345511,1)])
private def orb174 : Orbit := (348062179640175,49348186431781,[(127778495,255629476189433,1),(212182740,49348186431781,1)])
private def orb175 : Orbit := (348062179640175,52042889547886,[(193607195,125571835841798,1),(212182740,52042889547886,0)])
private def orb176 : Orbit := (348062179640175,53610796223221,[(54907655,341986631318678,1),(80831520,235929080796646,0),(88587455,104420381723003,1),(108795335,170717939749703,1),(144823140,307751435325571,0),(212182740,53610796223221,1)])
private def orb177 : Orbit := (348062179640175,55567403996341,[(57255660,83191386507466,1),(62868335,298919423169713,0),(70727580,171588130543066,1),(130227935,171849103618538,0),(160539755,271295440658588,1),(161663040,72141793503016,0),(198710820,315232839600916,0),(200955515,55828377071813,0),(204323495,66877970076263,0),(212182740,55567403996341,1)])
private def orb178 : Orbit := (348062179640175,57305640366211,[(26943840,234099128437411,1),(37047780,300396686464111,1),(59806535,321385473136073,0),(110326235,139067188562648,0),(130534115,205364746589348,0),(168399000,118078401890686,1),(207997655,111443206051523,0),(212182740,57305640366211,0)])
private def orb179 : Orbit := (348062179640175,63385100232691,[(107876795,123064932132488,1),(168500435,321957606212588,1),(181870920,212554605792766,1),(212182740,63385100232691,1)])
private def orb180 : Orbit := (348062179640175,63948498453076,[(65317775,117854590450943,1),(117879300,141295649484226,1),(131351220,229692393519826,0),(183197075,156528165966518,1),(203404955,222825723993218,0),(212182740,63948498453076,0)])
private def orb181 : Orbit := (348062179640175,67512319754116,[(5000315,210653701976063,1),(141455160,299553772847566,1),(146455475,326674428522788,0),(156559415,11761027895963,1),(171766980,150384267287491,1),(212182740,67512319754116,1)])
private def orb182 : Orbit := (348062179640175,70320575999911,[(61337435,112797108751673,0),(90935460,318936418600036,0),(91649255,212243445791723,1),(132065015,344838561845123,1),(141455160,302362029093361,0),(212182740,70320575999911,0)])
private def orb183 : Orbit := (348062179640175,76561630704796,[(10103940,142859188731496,1),(15716615,328753324281728,0),(66236315,146435039708303,0),(86444195,212732597735003,1),(141455160,308603083798246,0),(212182740,76561630704796,1)])
private def orb184 : Orbit := (348062179640175,81627847260196,[(14798075,309012549427928,1),(23575860,236322149322496,0),(24902015,342161328441278,1),(38373935,38297520818903,0),(53887680,87152643762421,1),(166357175,110119875347828,0),(195342840,319194096855871,1),(212182740,81627847260196,0)])
private def orb185 : Orbit := (348062179640175,88244500778671,[(113694215,165586211773328,1),(212182740,88244500778671,0)])
private def orb186 : Orbit := (348062179640175,89934695439826,[(26432915,237150888046418,1),(56744735,336597225086468,0),(70727580,205955421986551,0),(127472315,220576498539743,1),(191974860,305401759026601,0),(212182740,89934695439826,1)])
private def orb187 : Orbit := (348062179640175,93249573341161,[(87056555,263669911257098,0),(141455160,325291026434611,1),(157784135,147649184710373,0),(212182740,93249573341161,0)])
private def orb188 : Orbit := (348062179640175,100870735314586,[(2244695,296709504568823,1),(212182740,100870735314586,0)])
private def orb189 : Orbit := (348062179640175,105373553649601,[(13471920,193770297685201,1),(80831520,287691838223026,0),(87668915,77761600814243,0),(141556595,254555088885443,1),(161764475,320852646912143,0),(212182740,105373553649601,0)])
private def orb190 : Orbit := (348062179640175,106806070054921,[(10103940,173103628081621,1),(134514455,306457604009903,1),(185034155,124139319436478,0),(212182740,106806070054921,1)])
private def orb191 : Orbit := (348062179640175,112003309452271,[(20309315,208146798266753,1),(30311820,310895983532371,0),(80932955,58977292706678,1),(212182740,112003309452271,1)])
private def orb192 : Orbit := (348062179640175,114409762316086,[(70727580,230430488862811,1),(116449835,162258231587798,0),(187177415,46237505041073,1),(212182740,114409762316086,0)])
private def orb193 : Orbit := (348062179640175,118938785219491,[(34393595,48709469325863,1),(132065015,21085486814738,0),(175134960,223909918761766,0),(212182740,118938785219491,0)])
private def orb194 : Orbit := (348062179640175,121188010672966,[(20615495,86487722088113,0),(30311820,320080684753066,1),(34087415,130686094105913,0),(44191355,163834873119263,1),(53887680,126712807175191,1),(70727580,237208737219691,0),(104814995,14665367559188,1),(212182740,121188010672966,1)])
private def orb195 : Orbit := (348062179640175,128023035594691,[(53070575,334644984741413,1),(212182740,128023035594691,0)])
private def orb196 : Orbit := (348062179640175,159822279335956,[(31025615,232132713199733,0),(34393595,243182306204183,1),(53887680,165347075838181,1),(57255660,187446261847081,0),(70727580,275843005882681,0),(159008855,303955067728658,1),(172480775,91260106283,1),(212182740,159822279335956,1)])
private def orb197 : Orbit := (348062179640175,170011489011601,[(42966635,322490432436518,0),(106958255,184370519880893,0),(185238900,341280180580576,1),(212182740,170011489011601,1)])
private def orb198 : Orbit := (348062179640175,175798331197726,[(28576175,342143858729018,1),(72359915,137726388146693,1),(107775360,186847924202176,1),(176767295,132201591644468,1),(185238900,347067022766701,0),(212182740,175798331197726,0)])
private def orb199 : Orbit := (348062179640175,177392442441451,[(55826195,168887987390468,1),(212182740,177392442441451,0)])
private def orb200 : Orbit := (348062179640175,178645894296106,[(111550955,65493495379658,1),(212182740,178645894296106,1)])
private def orb201 : Orbit := (348062179640175,213576583959976,[(29188535,93396993286943,1),(53887680,219101380462201,0),(113388035,21574638758018,0),(212182740,213576583959976,1)])
private def orb202 : Orbit := (348062179640175,235789323098566,[(46640795,28313580262313,0),(212182740,235789323098566,1)])
private def orb203 : Orbit := (348062179640175,306506718327046,[(103896455,251515358952203,1),(212182740,306506718327046,0)])
private def orb204 : Orbit := (348062179640175,318958255740361,[(94098695,279938580799223,1),(212182740,318958255740361,0)])
private def orb205 : Orbit := (348062179640175,332235237057961,[(7143575,321844053082898,0),(212182740,332235237057961,0)])
private def orb206 : Orbit := (348062179640175,340729884644386,[(50621135,247925333082773,1),(212182740,340729884644386,1)])
private def orb207 : Orbit := (1243079213000625,1849420814779,[(12028500,909494560466029,0),(31274100,124184200506904,0),(54032855,264689147230322,1),(263328755,1199958269392697,1),(299414255,75267552868322,1),(341609400,668771284297654,0),(377694900,905548277250154,0),(395642255,1219689685472072,1),(530361455,335722245116072,0),(552012755,903987028202072,1),(561635555,1018429241462447,1),(630293400,76828801916404,0),(642321900,984473941567654,1),(657863555,919772161065572,1),(659161800,763482081478654,0),(757795500,1849420814779,0)])
private def orb208 : Orbit := (1243079213000625,17801779957862,[(11605055,1114946052515791,1),(74153255,199408346432791,1),(108256500,195384524672237,0),(218495255,1146516318242791,0),(264203555,286226577182041,1),(278637755,1126784902163416,0),(324769500,550550014100987,1),(326751755,613768084099666,1),(433026000,728132758815362,0),(463876655,519057286918666,0),(504773555,207300912864541,1),(531236255,298065426829666,0),(541282500,905715503529737,0),(603407255,771619412734666,0),(649539000,1083298248244112,0),(728503655,183623213569291,1),(752560655,1170194017538041,1),(757795500,17801779957862,0)])
private def orb209 : Orbit := (1243079213000625,19225545330529,[(9636755,1011800109578072,1),(14434200,362552185111654,1),(43316555,790808249489072,0),(81793800,721663957756279,0),(132327455,917089312397072,0),(252598500,433585282997404,0),(384925955,502729574730197,0),(399360155,52853288120447,0),(440243100,1167593961150154,0),(512428055,1086779490679697,1),(548513555,1205167987155947,1),(550905300,70527227136904,1),(574962300,642738293438779,1),(586990800,307304220089404,0),(651958655,881572763454197,0),(692841600,338874485816404,0),(704884055,889465329885947,1),(757795500,19225545330529,0)])
private def orb210 : Orbit := (1243079213000625,24435263093779,[(28226255,325287211632197,1),(76340255,897498277934072,0),(90774455,447621991324322,1),(117237155,451568274540197,1),(155728355,909337127581697,1),(208653755,917229694013447,1),(252598500,438795000760654,0),(283230455,250307830530572,1),(300712500,340137920363779,1),(372883500,813691906268779,0),(447460200,722927392303654,0),(478734300,845262171995779,1),(483545700,959704385256154,0),(533423255,739646949299072,1),(570150900,533505797941654,1),(581537255,68778802600322,1),(594207900,1105716864243529,1),(624839855,1205308368772322,0),(625482000,1228051643935654,0),(660925355,80617652247947,0),(736144200,130984909922404,0),(757795500,24435263093779,0)])
private def orb211 : Orbit := (1243079213000625,40964746659737,[(888755,368178245230291,1),(20134355,660203203205041,1),(108256500,218547491374112,1),(145230755,72207004039666,1),(216513000,396130236088487,0),(227024555,691773468932041,1),(328063955,360285678798541,0),(433026000,751295725517237,1),(455566055,119562402630166,0),(590285255,920657895452791,0),(649539000,1106461214945987,1),(650427755,900926479373416,0),(696136055,40636738312666,1),(757795500,40964746659737,1)])
private def orb212 : Orbit := (1243079213000625,62728248449404,[(232655,1198086514507697,0),(62548200,307397807833654,1),(65186555,416722437764447,1),(82026455,306226507719947,0),(118111955,424615004196197,1),(158776200,110083647039904,1),(171037355,432507570627947,0),(183065855,886330140453572,0),(190050300,232418426732029,1),(209295900,690187279773529,0),(245381400,926964272726029,1),(252831155,783726776840822,1),(262221300,705972412637029,0),(262453955,898168990101197,1),(269438400,256096126027279,0),(300712500,378430905719404,1),(307929600,1171633832110279,1),(310567955,227300843402447,0),(404157600,974319671316529,1),(411374700,524443384706779,0),(423635855,18147832961072,1),(428214600,303451524617779,1),(428447255,696908546091572,0),(433258655,132590046221447,1),(483545700,997997370611779,0),(507835355,708747395739197,0),(514819800,1120332150303904,0),(560760755,716639962170947,0),(567745200,1136117283167404,1),(570383555,831082175431322,1),(587223455,720586245386822,1),(606236400,808575776249779,1),(618497555,160214028732572,1),(630526055,614036598558197,0),(642321900,1045352769202279,0),(680813100,717811262284654,0),(688262855,57610665119822,1),(714492900,275827542106654,0),(731565455,1194140231291822,1),(757795500,62728248449404,0)])
private def orb213 : Orbit := (1243079213000625,71151145431904,[(15104255,769906986606572,1),(234022955,576539109028697,0),(252598500,485510883098779,1),(330250955,477882028631822,1),(452941655,383171231450822,1),(520301255,1184266724273447,1),(606906455,971167430616197,0),(623076300,596006813143279,1),(642321900,1053775666184779,1),(649539000,603899379575029,0),(664643255,414741497177822,0),(690435900,955118585787904,0),(702464400,619684512438529,1),(757795500,71151145431904,0)])
private def orb214 : Orbit := (1243079213000625,71848702262237,[(4606655,114524262398041,0),(40692155,351301255350541,1),(108256500,249431446976612,0),(168194255,110577979182166,1),(189845555,749875860153916,1),(271639355,126363112045666,1),(324769500,604596936405362,0),(326970455,655165062972916,0),(394330055,434173202883916,1),(454472555,414441786804541,1),(456878255,761714709801541,0),(541282500,959762425834112,0),(757795500,71848702262237,1)])
private def orb215 : Orbit := (1243079213000625,87290680063487,[(61906055,645291555954541,0),(76340255,242770667935291,1),(108256500,264873424777862,0),(122048555,625560139875166,0),(124454255,972833062872166,0),(216513000,442456169492237,1),(249550655,384836863706791,1),(285636155,621613856659291,0),(288041855,968886779656291,1),(324769500,620038914206612,1),(328938755,657130405602166,1),(433026000,797621658920987,1),(449223755,617667573443416,0),(541282500,975204403635362,0),(629651255,558473325205291,0),(649539000,1152787148349737,0),(754747655,1213556339040541,1),(757795500,87290680063487,0)])
private def orb216 : Orbit := (1243079213000625,89478745347529,[(9418055,686879059499447,1),(146542955,142291975708697,1),(146747700,472268217287404,1),(168194255,710556758794697,1),(194656955,714503042010572,0),(281466900,1190491762576654,0),(317347655,619792244829572,0),(387112955,517188881216822,0),(548294855,880246937077322,1),(548499600,705098927024029,0),(584380355,998635433553572,1),(586990800,377557420106404,1),(615859200,1064210699668654,1),(637305755,1006527999985322,1),(666378900,401235119401654,1),(690435900,973446185703529,1),(721710000,1095780965395654,1),(757795500,89478745347529,0)])
private def orb217 : Orbit := (1243079213000625,96061083359779,[(76121555,303028926458072,1),(177160955,883132559191697,0),(198812255,208318129277072,1),(269438400,289428960937654,1),(285417455,1238298048620447,1),(316691555,677925831966197,1),(348826500,313106660232904,0),(364805555,7057685267447,1),(384912000,549883653185404,0),(416186100,672218432877529,0),(524442600,139470198734404,0),(550905300,147362765166154,0),(614998355,496396804035947,1),(659161800,857693744023654,1),(723254855,851562293464697,1),(757795500,96061083359779,1)])
private def orb218 : Orbit := (1243079213000625,101255203165654,[(28868400,787908482727904,1),(115924955,302405008163072,1),(137576255,870669791249072,1),(146747700,484044675105529,0),(165993300,941813528147029,1),(202530155,89305714505822,1),(281466900,1202268220394779,0),(368523455,1131124483496822,1),(440694455,124822263448697,0),(553762355,1158748466007947,0),(606236400,847102730966029,1),(671190300,527453790480154,1),(707727155,503665452172697,0),(757795500,101255203165654,1)])
private def orb219 : Orbit := (1243079213000625,109288151213779,[(38067755,139593529082822,1),(40896900,460507357426654,0),(86181755,711804595384697,0),(100615955,261928308774947,1),(108256500,819619130071279,0),(112644455,715750878600572,0),(117455855,151432378730447,1),(132313500,148750983372529,1),(230947200,630197535709279,1),(267032700,866974528661779,1),(353214455,1090647784108697,0),(384912000,563110721039404,1),(406139855,1098540350540447,1),(449865900,243461780553529,0),(505197000,938007626547529,0),(519207755,889387340099072,0),(543264755,553953266749697,1),(565339500,503916472801279,0),(591378755,1126164333051572,1),(646709855,230358043047947,0),(651521255,909118756178447,1),(676001700,649928951788654,0),(702464400,657821518220404,0),(757795500,109288151213779,1)])
private def orb220 : Orbit := (1243079213000625,133616613467237,[(15104255,565102457089666,1),(108256500,311199358181612,0),(123360755,32354222946541,0),(181097555,908429096870791,0),(216513000,488782102895987,0),(267702755,979462194756541,1),(301382555,868966264712041,1),(324769500,666364847610362,0),(587660855,1172830072334416,0),(710351555,237560950172041,0),(757795500,133616613467237,1)])
private def orb221 : Orbit := (1243079213000625,141337602367862,[(50971055,1007554115988916,1),(123142055,238028888893291,0),(190501655,17037028804291,1),(216513000,496503091796612,1),(289135355,581355528674416,1),(354089255,13090745588416,1),(375740555,652388626560166,0),(541282500,1029251325939737,1),(541733855,995715266341291,0),(757795500,141337602367862,1)])
private def orb222 : Orbit := (1243079213000625,147253579464529,[(110662200,293266058451904,1),(128390855,337313236768322,0),(214107300,889154824049029,1),(255892955,921363152717822,0),(316035455,704317575844697,1),(325658255,818759789105072,0),(356043600,1157502082728529,1),(400234955,151837925622197,0),(416186100,723410928982279,0),(426697655,155784208838072,0),(452271600,960187921934779,0),(507602700,411654554928154,1),(508491455,507003415050947,1),(591802200,549774467483779,1),(615859200,1121985533785654,1),(703353155,649069610822447,0),(715381655,1102892180648072,0),(757795500,147253579464529,0)])
private def orb223 : Orbit := (1243079213000625,149058591268487,[(108256500,326641335982862,0),(324769500,681806825411612,0),(362181155,602818318022416,0),(364586855,950091241019416,1),(427135055,34553534936416,1),(506523155,306847076831791,0),(614779655,1017178055689291,1),(617185355,121371765685666,1),(631619555,961930090667041,0),(649539000,1214555059554737,0),(674922155,997446639609916,0),(715819055,685690265555791,1),(757795500,149058591268487,1)])
private def orb224 : Orbit := (1243079213000625,156779580169112,[(9855455,150649131678541,0),(53158055,186165680621416,1),(69997955,130917715599166,0),(108256500,334362324883487,1),(132546155,458459222516791,0),(134951855,805732145513791,1),(211934255,730752764412166,0),(216513000,511945069597862,0),(216745655,182219397405541,0),(322596455,545277453266041,1),(324769500,689527814312237,0),(377927555,1074079404193291,1),(433026000,867110559026612,1),(457315655,103293733088041,0),(459721355,450566656085041,0),(522269555,778108163002666,1),(527080955,229574795996041,0),(541282500,1044693303740987,1),(558355055,1014885155955166,1),(582412055,758376746923291,1),(584817755,1105649669920291,1),(640148855,391372407846916,0),(649539000,1222276048455362,0),(666611555,482136921812041,1),(709914155,517653470754916,1),(721942655,1010938872739291,0),(757795500,156779580169112,1)])
private def orb225 : Orbit := (1243079213000625,172221557970362,[(20353055,1010439738103291,0),(22758755,114633448099666,1),(108256500,349804302684737,0),(186346355,110687164883791,0),(216513000,527387047399112,1),(282574355,327732741756916,0),(304225655,967030622728666,0),(429322055,379034423563291,1),(433026000,882552536827862,1),(535172855,742092479423791,1),(541282500,1060135281542237,1),(571258355,978869472376291,1),(649539000,1237718026256612,1),(757795500,172221557970362,1)])
private def orb226 : Orbit := (1243079213000625,187663535771612,[(33693755,516748789227166,0),(69779255,753525782179666,0),(108256500,365246280485987,1),(129921755,733794366100291,0),(197281355,512802506011291,0),(319972055,820612596849541,1),(324769500,720411769914737,0),(435445655,86603918696791,1),(538890755,102389051560291,1),(541282500,1075577259343487,1),(688044155,500963656363666,0),(702478355,98442768344416,1),(757795500,187663535771612,0)])
private def orb227 : Orbit := (1243079213000625,226268480274737,[(100178555,68401102440166,1),(108256500,403851224989112,1),(198812255,632719602310291,0),(304663055,995777658170791,0),(307068755,99971368167166,1),(324769500,759016714417862,1),(384051155,24991987065541,1),(470656355,96025084951291,1),(492307655,735322965923041,0),(541282500,1114182203846612,1),(593347055,403835175789541,0),(757795500,226268480274737,1)])
private def orb228 : Orbit := (1243079213000625,232543210391029,[(22977455,219517462672322,0),(102365555,231356312319947,1),(107176955,910117025450447,0),(150479555,803567378621822,0),(164913755,353691092012072,0),(165993300,1073101535372404,1),(167319455,693071448577322,0),(190050300,402233388673654,0),(197267400,1195436315064529,0),(274249800,540353301229279,0),(384912000,686365780216654,0),(417512255,1182410567345822,1),(571477055,527327553510572,0),(671190300,658741797705529,1),(672516455,1107431186244197,1),(702464400,781076577397654,1),(721710000,1238845430439154,0),(757795500,232543210391029,0)])
private def orb229 : Orbit := (5478756531373125,62082308781134,[(11226600,2723192624019509,1),(14083655,4660786722289837,1),(182482655,5443466226771712,0),(202078800,4132015732086884,1),(235758600,1157833615055759,0),(238615655,3878107217807962,0),(325571400,531690011470259,1),(392931000,62082308781134,0)])
private def orb230 : Orbit := (5478756531373125,109104950947634,[(11226600,2770215266186009,1),(13063055,2451959978416087,1),(22453200,5431325581424384,1),(33679800,2613679365289634,0),(56133000,2457143464393259,1),(69196055,886600969452337,0),(125329055,4799998491861712,1),(181462055,3234639482897962,1),(213305400,1361392158118634,0),(235758600,1204856257222259,1),(237595055,1669280473934212,1),(246985200,3865966572460634,0),(280665000,891784455429509,1),(291891600,3552894770667884,0),(293728055,103921464970462,0),(314344800,3396358869771509,0),(336798000,3239822968875134,1),(349861055,4017318987379837,0),(381704400,2926751167082384,0),(392931000,109104950947634,1)])
private def orb231 : Orbit := (5478756531373125,264403413892259,[(11226600,2925513729130634,0),(22248455,110108654729212,0),(44906400,5430088143472634,1),(78381455,4023506177138587,0),(134719200,4803944539887134,1),(157172400,4647408638990759,1),(190647455,892788159211087,1),(202078800,4334336837198009,0),(213305400,1516690621063259,1),(246780455,4806185681620462,1),(246985200,4021265035405259,0),(314344800,3551657332716134,1),(392931000,264403413892259,0)])
private def orb232 : Orbit := (5478756531373125,920864247295634,[(33679800,3425438661637634,0),(72257855,3939979115395462,0),(123492600,2799295058052134,0),(128390855,2374620106431712,1),(145945800,2642759157155759,0),(179625600,5147333571497759,0),(184523855,809261097467962,1),(202078800,4990797670601384,0),(296789855,3157299610913587,0),(352922855,1591940601949837,0),(381704400,3738510463430384,1),(392931000,920864247295634,1)])
private def orb233 : Orbit := (5478756531373125,1054507546084634,[(11226600,3715617861323009,1),(45722255,3135644446757962,0),(56133000,3402546059530259,1),(101855255,1570285437794212,0),(213305400,2306794753255634,0),(214121255,3918323951239837,0),(270254255,2352964942276087,0),(280665000,1837187050566509,1),(359251200,4028689663115759,1),(392931000,1054507546084634,0)])
private def orb234 : Orbit := (5478756531373125,1159689771983384,[(11226600,3820800087221759,0),(50825255,2201378793186712,1),(101039400,3194656483636259,0),(163091255,4549417306632337,0),(190852200,2568512880050759,0),(213305400,2411976979154384,1),(219224255,2984058297668587,0),(275357255,1418699288704837,0),(325571400,1629297474672509,0),(331490255,5332096811114212,1),(359251200,4133871889014509,0),(387623255,3766737802150462,1),(392931000,1159689771983384,0)])
private def orb235 : Orbit := (5478756531373125,1243835552702384,[(11226600,3904945867940759,0),(54907655,2835565743458587,1),(167173655,5183604256904212,0),(179625600,5470304876904509,1),(213305400,2496122759873384,1),(223306655,3618245247940462,1),(224532000,5157233075111759,1),(269438400,4844161273319009,0),(279439655,2052886238976712,1),(325571400,1713443255391509,1),(335572655,487527230012962,1),(336798000,4374553570629884,1),(381704400,4061481768837134,1),(391705655,4400924752422337,0),(392931000,1243835552702384,0)])
private def orb236 : Orbit := (5478756531373125,1457912318355134,[(48784055,3364570467831712,1),(78586200,3649414930904384,0),(161050055,233852449904212,1),(217183055,4147249972313587,0),(224532000,5371309840764509,0),(258211800,2397127723733384,0),(280665000,2240591822837009,0),(314344800,4745166237179009,1),(329449055,1016531954386087,0),(392931000,1457912318355134,1)])
private def orb237 : Orbit := (5478756531373125,1534633471363634,[(29392655,292630752612337,0),(33679800,4039207885705634,0),(56133000,3882671984809259,1),(85525655,4206028275021712,1),(123492600,3413064282120134,0),(141658655,2640669266057962,0),(235758600,2630384777638259,1),(253924655,4988707779503587,1),(392931000,1534633471363634,0)])
private def orb238 : Orbit := (5478756531373125,1665183175273259,[(33679800,4169757589615259,1),(53887055,3315072949761712,0),(110020055,1749713940797962,0),(145945800,3387078085133384,1),(166153055,184354931834212,0),(213305400,2917470382444259,0),(222286055,4097752454243587,0),(258211800,2604398580651509,0),(278419055,2532393445279837,1),(325571400,2134790877962384,0),(334552055,967034436316087,0),(336798000,4795901193200759,1),(359251200,4639365292304384,0),(390685055,4880431958725462,1),(392931000,1665183175273259,1)])
private def orb239 : Orbit := (5478756531373125,1691788091235884,[(30413255,2365339321793587,1),(56133000,4039826604681509,0),(78586200,3883290703785134,0),(198812255,3148018826275462,0),(235758600,2787539397510509,1),(246985200,5448649712748884,0),(254945255,1582659817311712,0),(291891600,5135577910956134,1),(325571400,2161395793925009,0),(359251200,4665970208267009,0),(367211255,3930698330757337,1),(392931000,1691788091235884,1)])
private def q240_0 : { xs : List Point // Path 8701554491004375 (0,14146488084934,0) xs } := ⟨[(15104255,3138058770674612,1)], checkPathQM_sound (by decide +kernel)⟩
private def q240_1 : { xs : List Point // Path 8701554491004375 (15104255,3138058770674612,1) xs } := ⟨[(1261256855,3662914438385987,1)], checkPathQM_sound (by decide +kernel)⟩
private def q240_2 : { xs : List Point // Path 8701554491004375 (1261256855,3662914438385987,1) xs } := ⟨[(1278096755,3552418508341487,1),(1296672300,400882243240684,1),(1515591000,6229542553088059,1),(1768189500,2914664651753059,1)], checkPathQM_sound (by decide +kernel)⟩
private def q240_3 : { xs : List Point // Path 8701554491004375 (1768189500,2914664651753059,1) xs } := ⟨[(2593344600,787617998396434,1)], checkPathQM_sound (by decide +kernel)⟩
private def q240_4 : { xs : List Point // Path 8701554491004375 (2593344600,787617998396434,1) xs } := ⟨[(3046286255,651900344673362,1)], checkPathQM_sound (by decide +kernel)⟩
private def q240_5 : { xs : List Point // Path 8701554491004375 (3046286255,651900344673362,1) xs } := ⟨[(3703042355,5044113563942237,0),(3738457800,3163280494353184,0),(3871441355,3939154263497237,1)], checkPathQM_sound (by decide +kernel)⟩
private def q240_6 : { xs : List Point // Path 8701554491004375 (3871441355,3939154263497237,1) xs } := ⟨[(4664652300,8411837171466934,1),(4696596455,7226408182321112,0)], checkPathQM_sound (by decide +kernel)⟩
private def q240_7 : { xs : List Point // Path 8701554491004375 (4696596455,7226408182321112,0) xs } := ⟨[(5304568500,14146488084934,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb240 : Orbit := (8701554491004375,14146488084934,q240_0.1 ++ (q240_1.1 ++ (q240_2.1 ++ (q240_3.1 ++ (q240_4.1 ++ (q240_5.1 ++ (q240_6.1 ++ (q240_7.1))))))))
private lemma orb240_ok : OrbitValid orb240 := ⟨by decide, by decide, Path.trans (q240_0.2) (Path.trans (q240_1.2) (Path.trans (q240_2.2) (Path.trans (q240_3.2) (Path.trans (q240_4.2) (Path.trans (q240_5.2) (Path.trans (q240_6.2) (q240_7.2))))))), by decide +kernel⟩
private def q241_0 : { xs : List Point // Path 8701554491004375 (0,17270931290518,0) xs } := ⟨[(67359600,5845931241137893,1),(330469655,2555004128455049,0),(690435900,5376323538448768,1),(707275800,4658099993159518,0),(751467155,2278764303343799,0),(818826755,842317212765299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q241_1 : { xs : List Point // Path 8701554491004375 (818826755,842317212765299,1) xs } := ⟨[(1340863655,7112961242790674,0),(1526102555,3162731743699799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q241_2 : { xs : List Point // Path 8701554491004375 (1526102555,3162731743699799,0) xs } := ⟨[(2098659155,8356040455791299,1),(2206026900,1647085899446893,1)], checkPathQM_sound (by decide +kernel)⟩
private def q241_3 : { xs : List Point // Path 8701554491004375 (2206026900,1647085899446893,1) xs } := ⟨[(3462691055,5372650344589799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q241_4 : { xs : List Point // Path 8701554491004375 (3462691055,5372650344589799,1) xs } := ⟨[(3546890555,3577091481366674,1),(3873177000,155390843846143,1),(3974216400,4547604063115018,1),(4041576000,1674709881958018,1)], checkPathQM_sound (by decide +kernel)⟩
private def q241_5 : { xs : List Point // Path 8701554491004375 (4041576000,1674709881958018,1) xs } := ⟨[(4742523455,4184819096611424,0),(4816211400,3442644762670018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q241_6 : { xs : List Point // Path 8701554491004375 (4816211400,3442644762670018,0) xs } := ⟨[(5304568500,17270931290518,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb241 : Orbit := (8701554491004375,17270931290518,q241_0.1 ++ (q241_1.1 ++ (q241_2.1 ++ (q241_3.1 ++ (q241_4.1 ++ (q241_5.1 ++ (q241_6.1)))))))
private lemma orb241_ok : OrbitValid orb241 := ⟨by decide, by decide, Path.trans (q241_0.2) (Path.trans (q241_1.2) (Path.trans (q241_2.2) (Path.trans (q241_3.2) (Path.trans (q241_4.2) (Path.trans (q241_5.2) (q241_6.2)))))), by decide +kernel⟩
private def q242_0 : { xs : List Point // Path 8701554491004375 (0,26442530227018,0) xs } := ⟨[(101039400,4418655749495893,1),(175848755,7335809259807299,0),(361087655,3385579760716424,0),(808315200,357930320360518,0),(815764955,2391116390315924,1),(933644255,8578888472807924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q242_1 : { xs : List Point // Path 8701554491004375 (933644255,8578888472807924,1) xs } := ⟨[(1186242755,3192211883138549,0),(1313512200,4915887434696143,0),(1414551600,606546162960643,0),(1556720555,3993307375961174,1),(1640920055,2197748512738049,1),(1869228900,7319173913164018,1)], checkPathQM_sound (by decide +kernel)⟩
private def q242_2 : { xs : List Point // Path 8701554491004375 (1869228900,7319173913164018,1) xs } := ⟨[(2129277155,485061597048299,0),(2138667300,4529151679540393,1),(2196636755,7750168997474174,0),(2533434755,567933544581674,1),(2576504700,3258448484028643,1),(2694384000,6932438158008268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q242_3 : { xs : List Point // Path 8701554491004375 (2694384000,6932438158008268,1) xs } := ⟨[(3266940600,8617501091186893,0),(3324910055,1092789212293049,1),(3334300200,5744606910029893,0),(3358589855,374565667003799,0),(3392269655,8357896612718924,0),(3469019400,8700373038720268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q242_4 : { xs : List Point // Path 8701554491004375 (3469019400,8700373038720268,1) xs } := ⟨[(3906856800,7429669843208518,1),(3914306555,5926986151739924,1),(4007896200,3120328571473018,0),(4284784355,6728081644562549,1),(4352143955,5291634553984049,0),(4462573500,1131401830672018,1),(4470023255,2777852145471674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q242_5 : { xs : List Point // Path 8701554491004375 (4470023255,2777852145471674,1) xs } := ⟨[(4597292700,4087167959362393,0),(4647812400,1932497323494643,1),(4664652300,1214273778205393,1),(4688941955,6810953592095924,1),(4773141455,5015394728872799,1),(5136169500,7208677983119518,0),(5177299055,5098266676406174,1),(5237208900,2899336711384018,0),(5304568500,26442530227018,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb242 : Orbit := (8701554491004375,26442530227018,q242_0.1 ++ (q242_1.1 ++ (q242_2.1 ++ (q242_3.1 ++ (q242_4.1 ++ (q242_5.1))))))
private lemma orb242_ok : OrbitValid orb242 := ⟨by decide, by decide, Path.trans (q242_0.2) (Path.trans (q242_1.2) (Path.trans (q242_2.2) (Path.trans (q242_3.2) (Path.trans (q242_4.2) (q242_5.2))))), by decide +kernel⟩
private def q243_0 : { xs : List Point // Path 8701554491004375 (0,34345842885559,0) xs } := ⟨[(168399000,6525981732999934,0),(437837400,2990111971575934,1)], checkPathQM_sound (by decide +kernel)⟩
private def q243_1 : { xs : List Point // Path 8701554491004375 (437837400,2990111971575934,1) xs } := ⟨[(1089796055,8357790422559362,1),(1296672300,421081598041309,1)], checkPathQM_sound (by decide +kernel)⟩
private def q243_2 : { xs : List Point // Path 8701554491004375 (1296672300,421081598041309,1) xs } := ⟨[(2206026900,5890630135244059,0)], checkPathQM_sound (by decide +kernel)⟩
private def q243_3 : { xs : List Point // Path 8701554491004375 (2206026900,5890630135244059,0) xs } := ⟨[(2453827955,8109174579959237,0),(2487507755,7888182719870237,1),(2571707255,7335703069647737,0),(2761743600,7299453243311434,1)], checkPathQM_sound (by decide +kernel)⟩
private def q243_4 : { xs : List Point // Path 8701554491004375 (2761743600,7299453243311434,1) xs } := ⟨[(3497901755,1258426917200237,1),(3536379000,5835382170221809,1)], checkPathQM_sound (by decide +kernel)⟩
private def q243_5 : { xs : List Point // Path 8701554491004375 (3536379000,5835382170221809,1) xs } := ⟨[(4041576000,7907180858556184,0),(4222017455,5208656416291112,0),(4323056855,4545680836024112,1),(4529933100,1498416915975184,0)], checkPathQM_sound (by decide +kernel)⟩
private def q243_6 : { xs : List Point // Path 8701554491004375 (4529933100,1498416915975184,0) xs } := ⟨[(4626175055,2556754095223112,0),(5266091255,7059463244536487,0),(5304568500,34345842885559,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb243 : Orbit := (8701554491004375,34345842885559,q243_0.1 ++ (q243_1.1 ++ (q243_2.1 ++ (q243_3.1 ++ (q243_4.1 ++ (q243_5.1 ++ (q243_6.1)))))))
private lemma orb243_ok : OrbitValid orb243 := ⟨by decide, by decide, Path.trans (q243_0.2) (Path.trans (q243_1.2) (Path.trans (q243_2.2) (Path.trans (q243_3.2) (Path.trans (q243_4.2) (Path.trans (q243_5.2) (q243_6.2)))))), by decide +kernel⟩
private def q244_0 : { xs : List Point // Path 8701554491004375 (0,62302125222938,0) xs } := ⟨[(413138255,1284660004379734,1),(454677300,3045692236424438,0),(606236400,4040155606824938,1)], checkPathQM_sound (by decide +kernel)⟩
private def q244_1 : { xs : List Point // Path 8701554491004375 (606236400,4040155606824938,1) xs } := ⟨[(1086734255,7361936156827234,1),(1490891855,5787369153693109,0),(1642450955,6284600838893359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q244_2 : { xs : List Point // Path 8701554491004375 (1642450955,6284600838893359,1) xs } := ⟨[(2181327755,4185178168047859,0),(2366566655,6726584559071359,0),(2568645455,1588523812002109,1)], checkPathQM_sound (by decide +kernel)⟩
private def q244_3 : { xs : List Point // Path 8701554491004375 (2568645455,1588523812002109,1) xs } := ⟨[(2753884355,4129930203025609,1),(2879622900,1553997180823688,1),(2939123255,6671336594049109,0),(3259081355,8687887317361234,0),(3334300200,4537387292025188,1)], checkPathQM_sound (by decide +kernel)⟩
private def q244_4 : { xs : List Point // Path 8701554491004375 (3334300200,4537387292025188,1) xs } := ⟨[(3788977500,7520777403226688,1),(4092095700,808149653023313,0)], checkPathQM_sound (by decide +kernel)⟩
private def q244_5 : { xs : List Point // Path 8701554491004375 (4092095700,808149653023313,0) xs } := ⟨[(4546773000,3791539764224813,1),(4623113255,4461417993159109,0)], checkPathQM_sound (by decide +kernel)⟩
private def q244_6 : { xs : List Point // Path 8701554491004375 (4623113255,4461417993159109,0) xs } := ⟨[(5304568500,62302125222938,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb244 : Orbit := (8701554491004375,62302125222938,q244_0.1 ++ (q244_1.1 ++ (q244_2.1 ++ (q244_3.1 ++ (q244_4.1 ++ (q244_5.1 ++ (q244_6.1)))))))
private lemma orb244_ok : OrbitValid orb244 := ⟨by decide, by decide, Path.trans (q244_0.2) (Path.trans (q244_1.2) (Path.trans (q244_2.2) (Path.trans (q244_3.2) (Path.trans (q244_4.2) (Path.trans (q244_5.2) (q244_6.2)))))), by decide +kernel⟩
private def q245_0 : { xs : List Point // Path 8701554491004375 (0,104556991751813,0) xs } := ⟨[(694823855,2839464395519734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q245_1 : { xs : List Point // Path 8701554491004375 (694823855,2839464395519734,1) xs } := ⟨[(1212472800,8060263954955813,1),(1621018355,6844941859632859,0),(1667150100,2342099575152938,1)], checkPathQM_sound (by decide +kernel)⟩
private def q245_2 : { xs : List Point // Path 8701554491004375 (1667150100,2342099575152938,1) xs } := ⟨[(2176735055,5767606541698984,1),(2345134055,7286925579810859,0),(2378813855,629545794629734,1),(2424945600,7314416427155438,1)], checkPathQM_sound (by decide +kernel)⟩
private def q245_3 : { xs : List Point // Path 8701554491004375 (2424945600,7314416427155438,1) xs } := ⟨[(2715611855,3668183870853484,0),(3389207855,1043905532296609,1),(3456567455,5132254943943109,1)], checkPathQM_sound (by decide +kernel)⟩
private def q245_4 : { xs : List Point // Path 8701554491004375 (3456567455,5132254943943109,1) xs } := ⟨[(3624966455,6651573982054984,0),(3788977500,7563032269755563,0),(3940536600,8557495640156063,0),(3944924555,8668124705367109,0),(4243654800,1844867889952688,1),(4483801355,6568702034521609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q245_5 : { xs : List Point // Path 8701554491004375 (4483801355,6568702034521609,0) xs } := ⟨[(4698332100,4828258001154188,0),(4887958955,4994135031387484,0),(5001450300,6817184741955188,1),(5304568500,104556991751813,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb245 : Orbit := (8701554491004375,104556991751813,q245_0.1 ++ (q245_1.1 ++ (q245_2.1 ++ (q245_3.1 ++ (q245_4.1 ++ (q245_5.1))))))
private lemma orb245_ok : OrbitValid orb245 := ⟨by decide, by decide, Path.trans (q245_0.2) (Path.trans (q245_1.2) (Path.trans (q245_2.2) (Path.trans (q245_3.2) (Path.trans (q245_4.2) (q245_5.2))))), by decide +kernel⟩
private def q246_0 : { xs : List Point // Path 8701554491004375 (0,148402958942143,0) xs } := ⟨[(651958655,6753521913041174,1),(1022436455,7554617405863799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q246_1 : { xs : List Point // Path 8701554491004375 (1022436455,7554617405863799,0) xs } := ⟨[(1229312700,8628965589857518,0),(1460273855,6919265808107924,1),(1696032455,1891700991083174,1),(1734509700,4485368213188768,1),(1768189500,3048921122610268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q246_2 : { xs : List Point // Path 8701554491004375 (1768189500,3048921122610268,0) xs } := ⟨[(2319108755,6007674385240799,1),(2627024400,1225738276876018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q246_3 : { xs : List Point // Path 8701554491004375 (2627024400,1225738276876018,0) xs } := ⟨[(3738457800,6032311233811768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q246_4 : { xs : List Point // Path 8701554491004375 (3738457800,6032311233811768,0) xs } := ⟨[(3923696700,6833406726634393,0),(4087298255,3107156221572674,0),(4188337655,952485585704924,0),(4395213900,4126256440544143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q246_5 : { xs : List Point // Path 8701554491004375 (4395213900,4126256440544143,0) xs } := ⟨[(4979812955,1477341253416299,1),(5232411455,4792219154751299,0),(5270888700,1584850049520643,1),(5304568500,148402958942143,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb246 : Orbit := (8701554491004375,148402958942143,q246_0.1 ++ (q246_1.1 ++ (q246_2.1 ++ (q246_3.1 ++ (q246_4.1 ++ (q246_5.1))))))
private lemma orb246_ok : OrbitValid orb246 := ⟨by decide, by decide, Path.trans (q246_0.2) (Path.trans (q246_1.2) (Path.trans (q246_2.2) (Path.trans (q246_3.2) (Path.trans (q246_4.2) (q246_5.2))))), by decide +kernel⟩
private def q247_0 : { xs : List Point // Path 8701554491004375 (0,152925012562208,0) xs } := ⟨[(399360155,8295000180310969,0),(555716700,484412802695708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q247_1 : { xs : List Point // Path 8701554491004375 (555716700,484412802695708,0) xs } := ⟨[(1460273855,3074067485708344,1)], checkPathQM_sound (by decide +kernel)⟩
private def q247_2 : { xs : List Point // Path 8701554491004375 (1460273855,3074067485708344,1) xs } := ⟨[(1953428400,263420942606708,0),(2206026900,3578298843941708,1),(2222866800,1478876173096208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q247_3 : { xs : List Point // Path 8701554491004375 (2222866800,1478876173096208,1) xs } := ⟨[(3300620400,6340697095054208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q247_4 : { xs : List Point // Path 8701554491004375 (3300620400,6340697095054208,1) xs } := ⟨[(3536379000,3053443176230333,1),(3582101255,1333756587507469,1),(3974216400,677780680273583,1),(3991056300,7279912500432458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q247_5 : { xs : List Point // Path 8701554491004375 (3991056300,7279912500432458,0) xs } := ⟨[(4643014955,4814378383909219,0)], checkPathQM_sound (by decide +kernel)⟩
private def q247_6 : { xs : List Point // Path 8701554491004375 (4643014955,4814378383909219,0) xs } := ⟨[(5304568500,152925012562208,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb247 : Orbit := (8701554491004375,152925012562208,q247_0.1 ++ (q247_1.1 ++ (q247_2.1 ++ (q247_3.1 ++ (q247_4.1 ++ (q247_5.1 ++ (q247_6.1)))))))
private lemma orb247_ok : OrbitValid orb247 := ⟨by decide, by decide, Path.trans (q247_0.2) (Path.trans (q247_1.2) (Path.trans (q247_2.2) (Path.trans (q247_3.2) (Path.trans (q247_4.2) (Path.trans (q247_5.2) (q247_6.2)))))), by decide +kernel⟩
private def q248_0 : { xs : List Point // Path 8701554491004375 (0,243873204303934,0) xs } := ⟨[(137576255,798427556254112,0),(623076300,768728872015309,0),(743812655,5522128565656487,1),(794332355,5190640775522987,0)], checkPathQM_sound (by decide +kernel)⟩
private def q248_1 : { xs : List Point // Path 8701554491004375 (794332355,5190640775522987,0) xs } := ⟨[(1566110700,5796293689040059,0),(1768189500,3144391367972059,0),(1787886455,7372935393901862,0)], checkPathQM_sound (by decide +kernel)⟩
private def q248_2 : { xs : List Point // Path 8701554491004375 (1787886455,7372935393901862,0) xs } := ⟨[(1905765755,6599463883590362,0),(2562521855,2290122611854862,0)], checkPathQM_sound (by decide +kernel)⟩
private def q248_3 : { xs : List Point // Path 8701554491004375 (2562521855,2290122611854862,0) xs } := ⟨[(3334300200,8696811852708184,0)], checkPathQM_sound (by decide +kernel)⟩
private def q248_4 : { xs : List Point // Path 8701554491004375 (3334300200,8696811852708184,0) xs } := ⟨[(3926553755,2041506769254737,0),(4092095700,7453732639707559,1)], checkPathQM_sound (by decide +kernel)⟩
private def q248_5 : { xs : List Point // Path 8701554491004375 (4092095700,7453732639707559,1) xs } := ⟨[(5153009400,2232799945104934,0)], checkPathQM_sound (by decide +kernel)⟩
private def q248_6 : { xs : List Point // Path 8701554491004375 (5153009400,2232799945104934,0) xs } := ⟨[(5304568500,243873204303934,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb248 : Orbit := (8701554491004375,243873204303934,q248_0.1 ++ (q248_1.1 ++ (q248_2.1 ++ (q248_3.1 ++ (q248_4.1 ++ (q248_5.1 ++ (q248_6.1)))))))
private lemma orb248_ok : OrbitValid orb248 := ⟨by decide, by decide, Path.trans (q248_0.2) (Path.trans (q248_1.2) (Path.trans (q248_2.2) (Path.trans (q248_3.2) (Path.trans (q248_4.2) (Path.trans (q248_5.2) (q248_6.2)))))), by decide +kernel⟩
private def q249_0 : { xs : List Point // Path 8701554491004375 (0,268616416431268,0) xs } := ⟨[(791475300,1318327751854018,0),(841995000,7865211606990643,0),(880062755,728327340268799,1),(909354600,4992317425833643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q249_1 : { xs : List Point // Path 8701554491004375 (909354600,4992317425833643,0) xs } := ⟨[(1216860755,2247646378380674,1),(1317900155,92975742512924,1),(1402099655,6998971370294174,1),(1435779455,6280747825004924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q249_2 : { xs : List Point // Path 8701554491004375 (1435779455,6280747825004924,1) xs } := ⟨[(2677544100,7892835589501768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q249_3 : { xs : List Point // Path 8701554491004375 (2677544100,7892835589501768,0) xs } := ⟨[(2845943100,710600136609268,0),(2862783000,8693931082324393,1),(2896462800,7257483991745893,0),(3086089655,5894012069849174,1),(3456567455,6695107562671799,0),(3536379000,6069652743767518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q249_4 : { xs : List Point // Path 8701554491004375 (3536379000,6069652743767518,1) xs } := ⟨[(4248042755,7219963230383174,1),(4294174500,8555811169768768,0),(4416441755,3628845503936924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q249_5 : { xs : List Point // Path 8701554491004375 (4416441755,3628845503936924,1) xs } := ⟨[(4630972500,2892894754988143,0),(4753239755,5148164542048799,1),(4833051300,2975766702521518,1),(5140557455,5590148262226799,0),(5174237255,4871924716937549,1),(5304568500,268616416431268,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb249 : Orbit := (8701554491004375,268616416431268,q249_0.1 ++ (q249_1.1 ++ (q249_2.1 ++ (q249_3.1 ++ (q249_4.1 ++ (q249_5.1))))))
private lemma orb249_ok : OrbitValid orb249 := ⟨by decide, by decide, Path.trans (q249_0.2) (Path.trans (q249_1.2) (Path.trans (q249_2.2) (Path.trans (q249_3.2) (Path.trans (q249_4.2) (q249_5.2))))), by decide +kernel⟩
private def q250_0 : { xs : List Point // Path 8701554491004375 (0,302073925991438,0) xs } := ⟨[(151559100,1296537296391938,0),(674922155,7938327475705609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q250_1 : { xs : List Point // Path 8701554491004375 (674922155,7938327475705609,0) xs } := ⟨[(1264318655,203612372590609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q250_2 : { xs : List Point // Path 8701554491004375 (1264318655,203612372590609,0) xs } := ⟨[(2342072255,4706321521903984,0)], checkPathQM_sound (by decide +kernel)⟩
private def q250_3 : { xs : List Point // Path 8701554491004375 (2342072255,4706321521903984,0) xs } := ⟨[(2897788955,3628986203970109,1),(3031182000,2788232351992688,0),(3285106655,1032331847924359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q250_4 : { xs : List Point // Path 8701554491004375 (3285106655,1032331847924359,1) xs } := ⟨[(3436665755,1529563533124609,0),(4092095700,1047921453791813,1)], checkPathQM_sound (by decide +kernel)⟩
private def q250_5 : { xs : List Point // Path 8701554491004375 (4092095700,1047921453791813,1) xs } := ⟨[(4665978455,6529504367638234,1),(4699658255,8573679073461484,1),(4849891200,6020238305794313,1),(5053296155,3932850011592484,0)], checkPathQM_sound (by decide +kernel)⟩
private def q250_6 : { xs : List Point // Path 8701554491004375 (5053296155,3932850011592484,0) xs } := ⟨[(5304568500,302073925991438,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb250 : Orbit := (8701554491004375,302073925991438,q250_0.1 ++ (q250_1.1 ++ (q250_2.1 ++ (q250_3.1 ++ (q250_4.1 ++ (q250_5.1 ++ (q250_6.1)))))))
private lemma orb250_ok : OrbitValid orb250 := ⟨by decide, by decide, Path.trans (q250_0.2) (Path.trans (q250_1.2) (Path.trans (q250_2.2) (Path.trans (q250_3.2) (Path.trans (q250_4.2) (Path.trans (q250_5.2) (q250_6.2)))))), by decide +kernel⟩
private def q251_0 : { xs : List Point // Path 8701554491004375 (0,331116077614208,0) xs } := ⟨[(168399000,5441552842172333,1),(269438400,1546571308103708,0),(505197000,6960871880284208,1),(926194500,6684632055172958,0),(959874300,2485786713481958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q251_1 : { xs : List Point // Path 8701554491004375 (959874300,2485786713481958,1) xs } := ⟨[(1936588500,2541034678504208,0),(1953428400,441612007658708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q251_2 : { xs : List Point // Path 8701554491004375 (1953428400,441612007658708,0) xs } := ⟨[(2273386500,4060353716616083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q251_3 : { xs : List Point // Path 8701554491004375 (2273386500,4060353716616083,0) xs } := ⟨[(3136609355,749067155305594,1)], checkPathQM_sound (by decide +kernel)⟩
private def q251_4 : { xs : List Point // Path 8701554491004375 (3136609355,749067155305594,1) xs } := ⟨[(3553218900,1132211570436833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q251_5 : { xs : List Point // Path 8701554491004375 (3553218900,1132211570436833,0) xs } := ⟨[(4197523055,4229688951707344,1),(4496253300,5386304877150083,1),(4580452800,3590746013926958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q251_6 : { xs : List Point // Path 8701554491004375 (4580452800,3590746013926958,0) xs } := ⟨[(5258436755,7710310748109094,1),(5304568500,331116077614208,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb251 : Orbit := (8701554491004375,331116077614208,q251_0.1 ++ (q251_1.1 ++ (q251_2.1 ++ (q251_3.1 ++ (q251_4.1 ++ (q251_5.1 ++ (q251_6.1)))))))
private lemma orb251_ok : OrbitValid orb251 := ⟨by decide, by decide, Path.trans (q251_0.2) (Path.trans (q251_1.2) (Path.trans (q251_2.2) (Path.trans (q251_3.2) (Path.trans (q251_4.2) (Path.trans (q251_5.2) (q251_6.2)))))), by decide +kernel⟩
private def q252_0 : { xs : List Point // Path 8701554491004375 (0,360051533554313,0) xs } := ⟨[(103896455,2836079638769359,0),(137576255,4880254344592609,0),(289135355,5377486029792859,0),(339655055,8443748088527734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q252_1 : { xs : List Point // Path 8701554491004375 (339655055,8443748088527734,1) xs } := ⟨[(1350049055,156553335190234,1)], checkPathQM_sound (by decide +kernel)⟩
private def q252_2 : { xs : List Point // Path 8701554491004375 (1350049055,156553335190234,1) xs } := ⟨[(1515591000,1603130746554938,0),(1905765755,7780772508260734,0),(2107844555,2642711761191484,0)], checkPathQM_sound (by decide +kernel)⟩
private def q252_3 : { xs : List Point // Path 8701554491004375 (2107844555,2642711761191484,0) xs } := ⟨[(2879622900,1851746589155063,1)], checkPathQM_sound (by decide +kernel)⟩
private def q252_4 : { xs : List Point // Path 8701554491004375 (2879622900,1851746589155063,1) xs } := ⟨[(4243654800,2100362431755188,0)], checkPathQM_sound (by decide +kernel)⟩
private def q252_5 : { xs : List Point // Path 8701554491004375 (4243654800,2100362431755188,0) xs } := ⟨[(4698332100,5083752542956688,0)], checkPathQM_sound (by decide +kernel)⟩
private def q252_6 : { xs : List Point // Path 8701554491004375 (4698332100,5083752542956688,0) xs } := ⟨[(5304568500,360051533554313,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb252 : Orbit := (8701554491004375,360051533554313,q252_0.1 ++ (q252_1.1 ++ (q252_2.1 ++ (q252_3.1 ++ (q252_4.1 ++ (q252_5.1 ++ (q252_6.1)))))))
private lemma orb252_ok : OrbitValid orb252 := ⟨by decide, by decide, Path.trans (q252_0.2) (Path.trans (q252_1.2) (Path.trans (q252_2.2) (Path.trans (q252_3.2) (Path.trans (q252_4.2) (Path.trans (q252_5.2) (q252_6.2)))))), by decide +kernel⟩
private def q253_0 : { xs : List Point // Path 8701554491004375 (0,426717312384268,0) xs } := ⟨[(607562555,6962394160249799,1),(808315200,758205102517768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q253_1 : { xs : List Point // Path 8701554491004375 (808315200,758205102517768,0) xs } := ⟨[(1314838355,581254200179924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q253_2 : { xs : List Point // Path 8701554491004375 (1314838355,581254200179924,1) xs } := ⟨[(1987108200,2691883878296518,0),(2072633855,1824333413180549,0),(2088147600,7084097097565393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q253_3 : { xs : List Point // Path 8701554491004375 (2088147600,7084097097565393,0) xs } := ⟨[(2628350555,7376753897916674,1),(2662030355,6658530352627424,0),(2829103200,1586924577851518,1),(2965148555,194518445024174,0),(3066187955,6741402300160799,1),(3083027855,6382290527516174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q253_4 : { xs : List Point // Path 8701554491004375 (3083027855,6382290527516174,0) xs } := ⟨[(3856337100,1283060770229143,0),(4041576000,2084156263051768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q253_5 : { xs : List Point // Path 8701554491004375 (4041576000,2084156263051768,0) xs } := ⟨[(4597292700,4487442741519643,1),(4715172000,8161432415499268,1),(4834377455,3840884136492674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q253_6 : { xs : List Point // Path 8701554491004375 (4834377455,3840884136492674,1) xs } := ⟨[(5304568500,426717312384268,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb253 : Orbit := (8701554491004375,426717312384268,q253_0.1 ++ (q253_1.1 ++ (q253_2.1 ++ (q253_3.1 ++ (q253_4.1 ++ (q253_5.1 ++ (q253_6.1)))))))
private lemma orb253_ok : OrbitValid orb253 := ⟨by decide, by decide, Path.trans (q253_0.2) (Path.trans (q253_1.2) (Path.trans (q253_2.2) (Path.trans (q253_3.2) (Path.trans (q253_4.2) (Path.trans (q253_5.2) (q253_6.2)))))), by decide +kernel⟩
private def q254_0 : { xs : List Point // Path 8701554491004375 (0,438769681704559,0) xs } := ⟨[(33679800,8698340452530934,0),(57969455,713153523284987,1),(134719200,7372389291996934,0),(151559100,7151397431907934,0),(387317700,4057511390661934,1),(522036900,2289576509949934,0),(791475300,7455261239530309,0),(1017843755,3116440001752862,1)], checkPathQM_sound (by decide +kernel)⟩
private def q254_1 : { xs : List Point // Path 8701554491004375 (1017843755,3116440001752862,1) xs } := ⟨[(1195632900,2151456597394309,1),(1236762455,1679992911174362,0),(1313512200,604513576771309,1),(1539880655,8392620661377737,0),(1573560455,8171628801288737,0),(1758799355,6956173570799237,0),(1801869300,2897304125194684,0),(1809319055,6624685780665737,1),(1919748600,1350361104571684,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_2 : { xs : List Point // Path 8701554491004375 (1919748600,1350361104571684,0) xs } := ⟨[(2280836255,3530799739419737,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_3 : { xs : List Point // Path 8701554491004375 (2280836255,3530799739419737,0) xs } := ⟨[(3004951955,7481029238510612,0),(3139671155,6597061798154612,0),(3149061300,2621064300083434,0),(3156511055,6486565868110112,1),(3274390355,5713094357798612,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_4 : { xs : List Point // Path 8701554491004375 (3274390355,5713094357798612,0) xs } := ⟨[(3493309055,4276647267220112,0),(3526988855,4055655407131112,0),(3536379000,6239806009040809,0),(3577508555,3724167616997612,0),(3603738600,5355838568684809,1),(3796427255,2287720526419112,1),(3923696700,1156993226993809,0),(4024736100,8532596557464184,0),(4049025755,630281575751612,1)], checkPathQM_sound (by decide +kernel)⟩
private def q254_5 : { xs : List Point // Path 8701554491004375 (4049025755,630281575751612,1) xs } := ⟨[(4546773000,1681848894705184,0),(4917250800,5521582463751559,1),(4934090700,5300590603662559,1),(5059419755,2702080264085987,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_6 : { xs : List Point // Path 8701554491004375 (5059419755,2702080264085987,0) xs } := ⟨[(5109939455,2370592473952487,1),(5143619255,2149600613863487,1),(5186689200,1985712702327559,1),(5304568500,438769681704559,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb254 : Orbit := (8701554491004375,438769681704559,q254_0.1 ++ (q254_1.1 ++ (q254_2.1 ++ (q254_3.1 ++ (q254_4.1 ++ (q254_5.1 ++ (q254_6.1)))))))
private lemma orb254_ok : OrbitValid orb254 := ⟨by decide, by decide, Path.trans (q254_0.2) (Path.trans (q254_1.2) (Path.trans (q254_2.2) (Path.trans (q254_3.2) (Path.trans (q254_4.2) (Path.trans (q254_5.2) (q254_6.2)))))), by decide +kernel⟩
private def q255_0 : { xs : List Point // Path 8701554491004375 (0,594686863625059,0) xs } := ⟨[(4387955,729968121335237,0),(235758600,6202355313383434,0),(408545555,6779620291271612,1),(639916200,898550671247434,1),(745343555,4569701690381612,1),(880062755,3685734250025612,0),(892514700,6285227260916809,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_1 : { xs : List Point // Path 8701554491004375 (892514700,6285227260916809,1) xs } := ⟨[(1519978955,8188443399338987,0),(1566110700,6147107348361184,0),(1768189500,3495205027293184,0)], checkPathQM_sound (by decide +kernel)⟩
private def q255_2 : { xs : List Point // Path 8701554491004375 (1768189500,3495205027293184,0) xs } := ⟨[(2176735055,3879102127603487,0),(2189187000,6671963016072559,1),(2193574955,3768606197558987,0),(2323906200,4904028135360559,0),(2408105700,3799068834915559,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_3 : { xs : List Point // Path 8701554491004375 (2408105700,3799068834915559,1) xs } := ⟨[(2845943100,6754834963605934,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_4 : { xs : List Point // Path 8701554491004375 (2845943100,6754834963605934,1) xs } := ⟨[(3540766955,3630486285003362,0),(3658646255,2857014774691862,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_5 : { xs : List Point // Path 8701554491004375 (3658646255,2857014774691862,1) xs } := ⟨[(3961764455,868088033890862,0),(4092095700,7804546299028684,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_6 : { xs : List Point // Path 8701554491004375 (4092095700,7804546299028684,1) xs } := ⟨[(5035130100,4130556625049059,1),(5090037755,2166415211913737,0)], checkPathQM_sound (by decide +kernel)⟩
private def q255_7 : { xs : List Point // Path 8701554491004375 (5090037755,2166415211913737,0) xs } := ⟨[(5224756955,1282447771557737,1),(5304568500,594686863625059,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb255 : Orbit := (8701554491004375,594686863625059,q255_0.1 ++ (q255_1.1 ++ (q255_2.1 ++ (q255_3.1 ++ (q255_4.1 ++ (q255_5.1 ++ (q255_6.1 ++ (q255_7.1))))))))
private lemma orb255_ok : OrbitValid orb255 := ⟨by decide, by decide, Path.trans (q255_0.2) (Path.trans (q255_1.2) (Path.trans (q255_2.2) (Path.trans (q255_3.2) (Path.trans (q255_4.2) (Path.trans (q255_5.2) (Path.trans (q255_6.2) (q255_7.2))))))), by decide +kernel⟩
private def q256_0 : { xs : List Point // Path 8701554491004375 (0,609972861852559,0) xs } := ⟨[(134719200,7543592472144934,1),(454472555,6623484737947862,1),(639916200,913836669474934,0),(909354600,6079521399055309,1),(943034400,5637537678877309,0)], checkPathQM_sound (by decide +kernel)⟩
private def q256_1 : { xs : List Point // Path 8701554491004375 (943034400,5637537678877309,0) xs } := ⟨[(1060708955,2645631256345862,1),(1094388755,2424639396256862,1),(1431391500,7930328227300684,0),(1801664555,6485364825392237,0),(1885864055,5932885175169737,1),(1919543855,5711893315080737,0)], checkPathQM_sound (by decide +kernel)⟩
private def q256_2 : { xs : List Point // Path 8701554491004375 (1919543855,5711893315080737,0) xs } := ⟨[(2104782755,4496438084591237,0)], checkPathQM_sound (by decide +kernel)⟩
private def q256_3 : { xs : List Point // Path 8701554491004375 (2104782755,4496438084591237,0) xs } := ⟨[(3233260800,1687308179786434,1)], checkPathQM_sound (by decide +kernel)⟩
private def q256_4 : { xs : List Point // Path 8701554491004375 (3233260800,1687308179786434,1) xs } := ⟨[(3586693955,3474350731679612,0),(3620578500,5306049888743809,0)], checkPathQM_sound (by decide +kernel)⟩
private def q256_5 : { xs : List Point // Path 8701554491004375 (3620578500,5306049888743809,0) xs } := ⟨[(4950930600,5250801923721559,0)], checkPathQM_sound (by decide +kernel)⟩
private def q256_6 : { xs : List Point // Path 8701554491004375 (4950930600,5250801923721559,0) xs } := ⟨[(5237004155,1347304078322987,0),(5304568500,609972861852559,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb256 : Orbit := (8701554491004375,609972861852559,q256_0.1 ++ (q256_1.1 ++ (q256_2.1 ++ (q256_3.1 ++ (q256_4.1 ++ (q256_5.1 ++ (q256_6.1)))))))
private lemma orb256_ok : OrbitValid orb256 := ⟨by decide, by decide, Path.trans (q256_0.2) (Path.trans (q256_1.2) (Path.trans (q256_2.2) (Path.trans (q256_3.2) (Path.trans (q256_4.2) (Path.trans (q256_5.2) (q256_6.2)))))), by decide +kernel⟩
private def q257_0 : { xs : List Point // Path 8701554491004375 (0,633447787701934,0) xs } := ⟨[(76340255,2220462134218112,0),(151559100,7346075537905309,0),(555716700,2042270895769309,1),(632056955,7275650933753987,1),(639916200,937311595324309,1),(656756100,716319735235309,1)], checkPathQM_sound (by decide +kernel)⟩
private def q257_1 : { xs : List Point // Path 8701554491004375 (656756100,716319735235309,1) xs } := ⟨[(1036214555,4623748612685987,1),(1086734255,4292260822552487,0),(1120414055,4071268962463487,0),(1431391500,7953803153150059,0)], checkPathQM_sound (by decide +kernel)⟩
private def q257_2 : { xs : List Point // Path 8701554491004375 (1431391500,7953803153150059,0) xs } := ⟨[(1777170155,8463482181732362,1),(1919748600,1545039210569059,0),(2323906200,4942789059437434,0)], checkPathQM_sound (by decide +kernel)⟩
private def q257_3 : { xs : List Point // Path 8701554491004375 (2323906200,4942789059437434,0) xs } := ⟨[(2821243955,1612734518973362,1),(2854923755,1391742658884362,0)], checkPathQM_sound (by decide +kernel)⟩
private def q257_4 : { xs : List Point // Path 8701554491004375 (2854923755,1391742658884362,0) xs } := ⟨[(4168435955,1474614606417737,1)], checkPathQM_sound (by decide +kernel)⟩
private def q257_5 : { xs : List Point // Path 8701554491004375 (4168435955,1474614606417737,1) xs } := ⟨[(4176295200,6738347922660559,1),(4336834955,369655305972737,0),(4589433455,7413770846309612,0),(5169849300,2401382668413934,0),(5186689200,2180390808324934,1)], checkPathQM_sound (by decide +kernel)⟩
private def q257_6 : { xs : List Point // Path 8701554491004375 (5186689200,2180390808324934,1) xs } := ⟨[(5304568500,633447787701934,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb257 : Orbit := (8701554491004375,633447787701934,q257_0.1 ++ (q257_1.1 ++ (q257_2.1 ++ (q257_3.1 ++ (q257_4.1 ++ (q257_5.1 ++ (q257_6.1)))))))
private lemma orb257_ok : OrbitValid orb257 := ⟨by decide, by decide, Path.trans (q257_0.2) (Path.trans (q257_1.2) (Path.trans (q257_2.2) (Path.trans (q257_3.2) (Path.trans (q257_4.2) (Path.trans (q257_5.2) (q257_6.2)))))), by decide +kernel⟩
private def q258_0 : { xs : List Point // Path 8701554491004375 (0,673959180716708,0) xs } := ⟨[(639916200,7911442598631458,1),(883124555,6052544240336719,1),(926194500,7027475158275458,0),(959874300,2828629816584458,1),(1027233900,3132493624206833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q258_1 : { xs : List Point // Path 8701554491004375 (1027233900,3132493624206833,1) xs } := ⟨[(1246152600,1944662376228458,1),(1296672300,4347948854696333,1),(1616630400,7966690563653708,0),(1944038255,831611545734094,1)], checkPathQM_sound (by decide +kernel)⟩
private def q258_2 : { xs : List Point // Path 8701554491004375 (1944038255,831611545734094,1) xs } := ⟨[(2879622900,7137971088319958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q258_3 : { xs : List Point // Path 8701554491004375 (2879622900,7137971088319958,1) xs } := ⟨[(3004951955,4312233342135844,0),(3014342100,7745698703564708,1),(3233260800,6557867455586333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q258_4 : { xs : List Point // Path 8701554491004375 (3233260800,6557867455586333,0) xs } := ⟨[(4065865655,7792855138537594,1),(4176295200,2110406271295208,0),(4243654800,2414270078917583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q258_5 : { xs : List Point // Path 8701554491004375 (4243654800,2414270078917583,0) xs } := ⟨[(4277334600,6916979228230958,1),(4513093200,3629725309407083,0),(4563612900,6033011787874958,0),(4597292700,1834166446183958,0),(4647812400,4237452924651833,0),(5001450300,3657349291918208,0),(5126779355,2571922443934969,1),(5254048800,6972227193253208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q258_6 : { xs : List Point // Path 8701554491004375 (5254048800,6972227193253208,0) xs } := ⟨[(5304568500,673959180716708,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb258 : Orbit := (8701554491004375,673959180716708,q258_0.1 ++ (q258_1.1 ++ (q258_2.1 ++ (q258_3.1 ++ (q258_4.1 ++ (q258_5.1 ++ (q258_6.1)))))))
private lemma orb258_ok : OrbitValid orb258 := ⟨by decide, by decide, Path.trans (q258_0.2) (Path.trans (q258_1.2) (Path.trans (q258_2.2) (Path.trans (q258_3.2) (Path.trans (q258_4.2) (Path.trans (q258_5.2) (q258_6.2)))))), by decide +kernel⟩
private def q259_0 : { xs : List Point // Path 8701554491004375 (0,766830772946143,0) xs } := ⟨[(151559100,3004373356347268,0),(945891455,7501334783470799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q259_1 : { xs : List Point // Path 8701554491004375 (945891455,7501334783470799,0) xs } := ⟨[(1364031900,3501605041547518,0),(1919748600,5904891520015393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_2 : { xs : List Point // Path 8701554491004375 (1919748600,5904891520015393,1) xs } := ⟨[(2107844555,125731453000424,1),(2259403655,5595279990203174,1),(2714080955,4600816619802674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_3 : { xs : List Point // Path 8701554491004375 (2714080955,4600816619802674,1) xs } := ⟨[(3536379000,6567867100282393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_4 : { xs : List Point // Path 8701554491004375 (3536379000,6567867100282393,1) xs } := ⟨[(3876034055,5926767780336674,0),(4007896200,3860716814192143,0),(4381231055,3854969092002299,1),(4546773000,6982226837949268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q259_5 : { xs : List Point // Path 8701554491004375 (4546773000,6982226837949268,0) xs } := ⟨[(5172706355,4379824759713674,1),(5304568500,766830772946143,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb259 : Orbit := (8701554491004375,766830772946143,q259_0.1 ++ (q259_1.1 ++ (q259_2.1 ++ (q259_3.1 ++ (q259_4.1 ++ (q259_5.1))))))
private lemma orb259_ok : OrbitValid orb259 := ⟨by decide, by decide, Path.trans (q259_0.2) (Path.trans (q259_1.2) (Path.trans (q259_2.2) (Path.trans (q259_3.2) (Path.trans (q259_4.2) (q259_5.2))))), by decide +kernel⟩
private def q260_0 : { xs : List Point // Path 8701554491004375 (0,794392254618563,0) xs } := ⟨[(214121255,4928186867605984,0),(303118200,2783318995419563,1),(399360155,7469593258629484,0),(606236400,4772245736220563,1),(955076855,6392257940695609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q260_1 : { xs : List Point // Path 8701554491004375 (955076855,6392257940695609,0) xs } := ⟨[(1477113755,3270747916938484,1),(1982310755,7828705031274109,1)], checkPathQM_sound (by decide +kernel)⟩
private def q260_2 : { xs : List Point // Path 8701554491004375 (1982310755,7828705031274109,1) xs } := ⟨[(2167549655,1668556931293234,1),(2403308255,7276225381051609,1),(2723266355,591221613359359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q260_3 : { xs : List Point // Path 8701554491004375 (2723266355,591221613359359,1) xs } := ⟨[(3031182000,3280550680619813,1),(3632620955,3574611724560859,1)], checkPathQM_sound (by decide +kernel)⟩
private def q260_4 : { xs : List Point // Path 8701554491004375 (3632620955,3574611724560859,1) xs } := ⟨[(3788977500,8252867532622313,1),(4243654800,2534703152819438,1)], checkPathQM_sound (by decide +kernel)⟩
private def q260_5 : { xs : List Point // Path 8701554491004375 (4243654800,2534703152819438,1) xs } := ⟨[(5304568500,794392254618563,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb260 : Orbit := (8701554491004375,794392254618563,q260_0.1 ++ (q260_1.1 ++ (q260_2.1 ++ (q260_3.1 ++ (q260_4.1 ++ (q260_5.1))))))
private lemma orb260_ok : OrbitValid orb260 := ⟨by decide, by decide, Path.trans (q260_0.2) (Path.trans (q260_1.2) (Path.trans (q260_2.2) (Path.trans (q260_3.2) (Path.trans (q260_4.2) (q260_5.2))))), by decide +kernel⟩
private def q261_0 : { xs : List Point // Path 8701554491004375 (0,805309579771583,0) xs } := ⟨[(16839900,7407441399930458,0),(942829655,4030206674838469,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_1 : { xs : List Point // Path 8701554491004375 (942829655,4030206674838469,1) xs } := ⟨[(1987108200,5418514659129458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_2 : { xs : List Point // Path 8701554491004375 (1987108200,5418514659129458,1) xs } := ⟨[(2003743355,7510828471240219,1),(2088147600,1523533125060833,1),(2323906200,6937833697241333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q261_3 : { xs : List Point // Path 8701554491004375 (2323906200,6937833697241333,0) xs } := ⟨[(3064657055,2289895776637594,1),(3300620400,6993081662263583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_4 : { xs : List Point // Path 8701554491004375 (3300620400,6993081662263583,1) xs } := ⟨[(3671098200,4313555358684458,0),(3738457800,4617419166306833,1),(3991056300,7932297067641833,1),(4125570755,5770517573039344,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_5 : { xs : List Point // Path 8701554491004375 (4125570755,5770517573039344,1) xs } := ⟨[(5186484455,549584878436719,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_6 : { xs : List Point // Path 8701554491004375 (5186484455,549584878436719,1) xs } := ⟨[(5304568500,805309579771583,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb261 : Orbit := (8701554491004375,805309579771583,q261_0.1 ++ (q261_1.1 ++ (q261_2.1 ++ (q261_3.1 ++ (q261_4.1 ++ (q261_5.1 ++ (q261_6.1)))))))
private lemma orb261_ok : OrbitValid orb261 := ⟨by decide, by decide, Path.trans (q261_0.2) (Path.trans (q261_1.2) (Path.trans (q261_2.2) (Path.trans (q261_3.2) (Path.trans (q261_4.2) (Path.trans (q261_5.2) (q261_6.2)))))), by decide +kernel⟩
private def q262_0 : { xs : List Point // Path 8701554491004375 (0,819941708798813,0) xs } := ⟨[(501930455,2185987971294109,0),(606236400,4797795190400813,1),(687169355,4727394362317609,1),(889248155,8290888106252734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q262_1 : { xs : List Point // Path 8701554491004375 (889248155,8290888106252734,1) xs } := ⟨[(1667150100,3057484292199938,0),(1818709200,4051947662600438,0)], checkPathQM_sound (by decide +kernel)⟩
private def q262_2 : { xs : List Point // Path 8701554491004375 (1818709200,4051947662600438,0) xs } := ⟨[(1983841655,5114130117473359,1),(2017521455,7158304823296609,1),(2152240655,6633449155585234,1),(2424945600,8029801144202438,1),(2505878555,1992620093716234,1)], checkPathQM_sound (by decide +kernel)⟩
private def q262_3 : { xs : List Point // Path 8701554491004375 (2505878555,1992620093716234,1) xs } := ⟨[(2879622900,2311636764399563,1),(3182741100,4300563505200563,0)], checkPathQM_sound (by decide +kernel)⟩
private def q262_4 : { xs : List Point // Path 8701554491004375 (3182741100,4300563505200563,0) xs } := ⟨[(4021469555,6964936945718734,0)], checkPathQM_sound (by decide +kernel)⟩
private def q262_5 : { xs : List Point // Path 8701554491004375 (4021469555,6964936945718734,0) xs } := ⟨[(4849891200,6538106088601688,1)], checkPathQM_sound (by decide +kernel)⟩
private def q262_6 : { xs : List Point // Path 8701554491004375 (4849891200,6538106088601688,1) xs } := ⟨[(5304568500,819941708798813,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb262 : Orbit := (8701554491004375,819941708798813,q262_0.1 ++ (q262_1.1 ++ (q262_2.1 ++ (q262_3.1 ++ (q262_4.1 ++ (q262_5.1 ++ (q262_6.1)))))))
private lemma orb262_ok : OrbitValid orb262 := ⟨by decide, by decide, Path.trans (q262_0.2) (Path.trans (q262_1.2) (Path.trans (q262_2.2) (Path.trans (q262_3.2) (Path.trans (q262_4.2) (Path.trans (q262_5.2) (q262_6.2)))))), by decide +kernel⟩
private def q263_0 : { xs : List Point // Path 8701554491004375 (0,830200422030184,0) xs } := ⟨[(101039400,8205803752500559,1),(595315355,2284117398265487,0),(892514700,6520740819321934,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_1 : { xs : List Point // Path 8701554491004375 (892514700,6520740819321934,0) xs } := ⟨[(1262992500,1658919897363934,0),(1639389155,4134924226510862,1)], checkPathQM_sound (by decide +kernel)⟩
private def q263_2 : { xs : List Point // Path 8701554491004375 (1639389155,4134924226510862,1) xs } := ⟨[(2195105855,488558535042362,0),(2632943255,6317218844889737,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_3 : { xs : List Point // Path 8701554491004375 (2632943255,6317218844889737,0) xs } := ⟨[(2980662300,5222413641299059,0),(3205499855,2560357223376737,1)], checkPathQM_sound (by decide +kernel)⟩
private def q263_4 : { xs : List Point // Path 8701554491004375 (3205499855,2560357223376737,1) xs } := ⟨[(4260494700,5830141256543809,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_5 : { xs : List Point // Path 8701554491004375 (4260494700,5830141256543809,0) xs } := ⟨[(4367452955,3637692541310612,0),(4630972500,968320334585809,1),(4799371500,7459956224700184,0),(4973689355,8361393550712987,0),(5243127755,6593458670000987,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_6 : { xs : List Point // Path 8701554491004375 (5243127755,6593458670000987,0) xs } := ⟨[(5304568500,830200422030184,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb263 : Orbit := (8701554491004375,830200422030184,q263_0.1 ++ (q263_1.1 ++ (q263_2.1 ++ (q263_3.1 ++ (q263_4.1 ++ (q263_5.1 ++ (q263_6.1)))))))
private lemma orb263_ok : OrbitValid orb263 := ⟨by decide, by decide, Path.trans (q263_0.2) (Path.trans (q263_1.2) (Path.trans (q263_2.2) (Path.trans (q263_3.2) (Path.trans (q263_4.2) (Path.trans (q263_5.2) (q263_6.2)))))), by decide +kernel⟩
private def q264_0 : { xs : List Point // Path 8701554491004375 (0,858265890069188,0) xs } := ⟨[(41129555,1597149482430484,1),(151559100,1852729260469688,0),(260048255,6182730579277234,1),(454677300,3841656001270688,1),(647365955,3586076223231484,0),(984163955,6624714299455234,1)], checkPathQM_sound (by decide +kernel)⟩
private def q264_1 : { xs : List Point // Path 8701554491004375 (984163955,6624714299455234,1) xs } := ⟨[(1169402855,464566199474359,1),(1337801855,1983885237586234,0),(1741959455,409318234452109,0),(1944038255,3972811978387234,1),(1960878155,4994899331298859,1),(1970268300,5084735214271313,1)], checkPathQM_sound (by decide +kernel)⟩
private def q264_2 : { xs : List Point // Path 8701554491004375 (1970268300,5084735214271313,1) xs } := ⟨[(2121827400,6079198584671813,0),(2651314055,3392708345653609,0),(2879622900,2349960945669938,1),(3004951955,7453433774788984,0)], checkPathQM_sound (by decide +kernel)⟩
private def q264_3 : { xs : List Point // Path 8701554491004375 (3004951955,7453433774788984,0) xs } := ⟨[(3182741100,4338887686470938,1),(3334300200,5333351056871438,1),(3577508555,7398185809766734,1),(3729067655,7895417494966984,1)], checkPathQM_sound (by decide +kernel)⟩
private def q264_4 : { xs : List Point // Path 8701554491004375 (3729067655,7895417494966984,1) xs } := ⟨[(4116385355,5298763138921234,1),(4251104555,4773907471209859,1),(4395213900,3593040158670563,1),(4486863155,1680021429963859,1),(4520542955,3724196135787109,1),(4546773000,4587503529071063,1),(4698332100,5581966899471563,0),(4705781855,6265602526810609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q264_5 : { xs : List Point // Path 8701554491004375 (4705781855,6265602526810609,0) xs } := ⟨[(4849891200,6576430269872063,0),(4874180855,7784921564922484,0),(5025739955,8282153250122734,1),(5153009400,8565357010673063,1),(5304568500,858265890069188,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb264 : Orbit := (8701554491004375,858265890069188,q264_0.1 ++ (q264_1.1 ++ (q264_2.1 ++ (q264_3.1 ++ (q264_4.1 ++ (q264_5.1))))))
private lemma orb264_ok : OrbitValid orb264 := ⟨by decide, by decide, Path.trans (q264_0.2) (Path.trans (q264_1.2) (Path.trans (q264_2.2) (Path.trans (q264_3.2) (Path.trans (q264_4.2) (q264_5.2))))), by decide +kernel⟩
private def q265_0 : { xs : List Point // Path 8701554491004375 (0,913945855176559,0) xs } := ⟨[(186565055,1929809796492362,0),(252598500,6300622444845934,0),(253924655,1487826076314362,1),(353637900,4974671284311934,1),(961200455,5548551505449737,1),(976714200,5499526952023309,0)], checkPathQM_sound (by decide +kernel)⟩
private def q265_1 : { xs : List Point // Path 8701554491004375 (976714200,5499526952023309,0) xs } := ⟨[(1516917155,1902185813981237,1),(1532430900,6908350060090684,0),(1768189500,3814464018844684,0),(1954754555,7730846123828612,1)], checkPathQM_sound (by decide +kernel)⟩
private def q265_2 : { xs : List Point // Path 8701554491004375 (1954754555,7730846123828612,1) xs } := ⟨[(3199581000,2433264893288434,1)], checkPathQM_sound (by decide +kernel)⟩
private def q265_3 : { xs : List Point // Path 8701554491004375 (3199581000,2433264893288434,1) xs } := ⟨[(3739783955,4719832030115987,1),(3790303655,4388344239982487,1),(3874503155,3835864589759987,1)], checkPathQM_sound (by decide +kernel)⟩
private def q265_4 : { xs : List Point // Path 8701554491004375 (3874503155,3835864589759987,1) xs } := ⟨[(4513093200,2599008788355184,0)], checkPathQM_sound (by decide +kernel)⟩
private def q265_5 : { xs : List Point // Path 8701554491004375 (4513093200,2599008788355184,0) xs } := ⟨[(5086975955,4581712117560362,0),(5153009400,2902872595977559,0),(5304568500,913945855176559,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb265 : Orbit := (8701554491004375,913945855176559,q265_0.1 ++ (q265_1.1 ++ (q265_2.1 ++ (q265_3.1 ++ (q265_4.1 ++ (q265_5.1))))))
private lemma orb265_ok : OrbitValid orb265 := ⟨by decide, by decide, Path.trans (q265_0.2) (Path.trans (q265_1.2) (Path.trans (q265_2.2) (Path.trans (q265_3.2) (Path.trans (q265_4.2) (q265_5.2))))), by decide +kernel⟩
private def q266_0 : { xs : List Point // Path 8701554491004375 (0,954453750479434,0) xs } := ⟨[(165132455,7714031525778362,1),(404157600,4352203599347809,1),(505197000,3026252438813809,1),(990287555,2299730953597862,1)], checkPathQM_sound (by decide +kernel)⟩
private def q266_1 : { xs : List Point // Path 8701554491004375 (990287555,2299730953597862,1) xs } := ⟨[(1546004255,7354919753133737,1),(1919748600,1866045173346559,0)], checkPathQM_sound (by decide +kernel)⟩
private def q266_2 : { xs : List Point // Path 8701554491004375 (1919748600,1866045173346559,0) xs } := ⟨[(2421679055,1609131390819737,0)], checkPathQM_sound (by decide +kernel)⟩
private def q266_3 : { xs : List Point // Path 8701554491004375 (2421679055,1609131390819737,0) xs } := ⟨[(2997502200,5125675109659309,1),(3196314455,5227873099777112,0)], checkPathQM_sound (by decide +kernel)⟩
private def q266_4 : { xs : List Point // Path 8701554491004375 (3196314455,5227873099777112,0) xs } := ⟨[(3620578500,5650530777370684,0),(3738457800,4103587756747684,0),(3768871055,1471011478264112,0),(3819390755,1139523688130612,1)], checkPathQM_sound (by decide +kernel)⟩
private def q266_5 : { xs : List Point // Path 8701554491004375 (3819390755,1139523688130612,1) xs } := ⟨[(4425627155,5863224697532987,1),(4513093200,2639516683658059,0)], checkPathQM_sound (by decide +kernel)⟩
private def q266_6 : { xs : List Point // Path 8701554491004375 (4513093200,2639516683658059,0) xs } := ⟨[(5304568500,954453750479434,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb266 : Orbit := (8701554491004375,954453750479434,q266_0.1 ++ (q266_1.1 ++ (q266_2.1 ++ (q266_3.1 ++ (q266_4.1 ++ (q266_5.1 ++ (q266_6.1)))))))
private lemma orb266_ok : OrbitValid orb266 := ⟨by decide, by decide, Path.trans (q266_0.2) (Path.trans (q266_1.2) (Path.trans (q266_2.2) (Path.trans (q266_3.2) (Path.trans (q266_4.2) (Path.trans (q266_5.2) (q266_6.2)))))), by decide +kernel⟩
private def q267_0 : { xs : List Point // Path 8701554491004375 (0,955831222459018,0) xs } := ⟨[(443756255,4907628441368924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q267_1 : { xs : List Point // Path 8701554491004375 (443756255,4907628441368924,1) xs } := ⟨[(1364031900,3690605491060393,0),(1386790655,2200478155278674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q267_2 : { xs : List Point // Path 8701554491004375 (1386790655,2200478155278674,1) xs } := ⟨[(1538349755,7670026692481424,0),(1605709355,6233579601902924,0),(1818709200,1701678750259393,1),(2279305355,570663187122299,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_3 : { xs : List Point // Path 8701554491004375 (2279305355,570663187122299,0) xs } := ⟨[(2559664800,4906060721549893,1),(2627024400,2033166540392893,1),(3132221400,6591123654728518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_4 : { xs : List Point // Path 8701554491004375 (3132221400,6591123654728518,0) xs } := ⟨[(3357058955,3692173210879424,1),(3906856800,8359058535440518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q267_5 : { xs : List Point // Path 8701554491004375 (3906856800,8359058535440518,1) xs } := ⟨[(4479413400,1342566977614768,0),(4822130255,7255666954814549,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_6 : { xs : List Point // Path 8701554491004375 (4822130255,7255666954814549,0) xs } := ⟨[(5074728755,1868990365145174,0),(5304568500,955831222459018,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb267 : Orbit := (8701554491004375,955831222459018,q267_0.1 ++ (q267_1.1 ++ (q267_2.1 ++ (q267_3.1 ++ (q267_4.1 ++ (q267_5.1 ++ (q267_6.1)))))))
private lemma orb267_ok : OrbitValid orb267 := ⟨by decide, by decide, Path.trans (q267_0.2) (Path.trans (q267_1.2) (Path.trans (q267_2.2) (Path.trans (q267_3.2) (Path.trans (q267_4.2) (Path.trans (q267_5.2) (q267_6.2)))))), by decide +kernel⟩
private def q268_0 : { xs : List Point // Path 8701554491004375 (0,974221105194938,0) xs } := ⟨[(44191355,5280310755346609,0),(303118200,2963147845995938,1),(414669155,1661569046389234,0),(633587855,6247150143235984,1),(768307055,5722294475524609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q268_1 : { xs : List Point // Path 8701554491004375 (768307055,5722294475524609,0) xs } := ⟨[(1105105055,59378060743984,1),(1515591000,2217300318195563,0),(1559782355,1551073116344734,1),(1667150100,3211763688596063,1)], checkPathQM_sound (by decide +kernel)⟩
private def q268_2 : { xs : List Point // Path 8701554491004375 (1667150100,3211763688596063,1) xs } := ⟨[(2250218255,8650436621703859,1)], checkPathQM_sound (by decide +kernel)⟩
private def q268_3 : { xs : List Point // Path 8701554491004375 (2250218255,8650436621703859,1) xs } := ⟨[(2879622900,2465916160795688,0)], checkPathQM_sound (by decide +kernel)⟩
private def q268_4 : { xs : List Point // Path 8701554491004375 (2879622900,2465916160795688,0) xs } := ⟨[(3327971855,4451591280012859,0)], checkPathQM_sound (by decide +kernel)⟩
private def q268_5 : { xs : List Point // Path 8701554491004375 (3327971855,4451591280012859,0) xs } := ⟨[(4546773000,4703458744196813,1)], checkPathQM_sound (by decide +kernel)⟩
private def q268_6 : { xs : List Point // Path 8701554491004375 (4546773000,4703458744196813,1) xs } := ⟨[(4698332100,5697922114597313,1),(4809883055,7379733426192109,0),(5304568500,974221105194938,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb268 : Orbit := (8701554491004375,974221105194938,q268_0.1 ++ (q268_1.1 ++ (q268_2.1 ++ (q268_3.1 ++ (q268_4.1 ++ (q268_5.1 ++ (q268_6.1)))))))
private lemma orb268_ok : OrbitValid orb268 := ⟨by decide, by decide, Path.trans (q268_0.2) (Path.trans (q268_1.2) (Path.trans (q268_2.2) (Path.trans (q268_3.2) (Path.trans (q268_4.2) (Path.trans (q268_5.2) (q268_6.2)))))), by decide +kernel⟩
private def q269_0 : { xs : List Point // Path 8701554491004375 (0,999505503109018,0) xs } := ⟨[(42660455,5950679448992549,1),(379458455,7469998487104424,0),(522036900,4839239072155393,0),(682576655,1005986579501174,0),(935175155,4320864480836174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q269_1 : { xs : List Point // Path 8701554491004375 (935175155,4320864480836174,0) xs } := ⟨[(1212472800,1496737188309268,0),(1262992500,8043621043445893,0),(1397711700,2297832681131893,0),(1768189500,3900023666777143,0),(1810849955,3050161285324424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q269_2 : { xs : List Point // Path 8701554491004375 (1810849955,3050161285324424,0) xs } := ⟨[(2071307700,8375108833579393,1),(2147647955,4569480323436299,1),(2248687355,2414809687568549,0),(2433926255,7166134679482049,0),(2703364655,1420346317168049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_3 : { xs : List Point // Path 8701554491004375 (2703364655,1420346317168049,1) xs } := ⟨[(3073842455,2221441809990674,1),(3165901200,5198350844800018,0),(3595879355,8492085840016049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q269_4 : { xs : List Point // Path 8701554491004375 (3595879355,8492085840016049,0) xs } := ⟨[(3839497200,2574072506243143,1),(3906856800,8402732816090518,0),(3923696700,7684509270801268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_5 : { xs : List Point // Path 8701554491004375 (3923696700,7684509270801268,1) xs } := ⟨[(5304568500,999505503109018,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb269 : Orbit := (8701554491004375,999505503109018,q269_0.1 ++ (q269_1.1 ++ (q269_2.1 ++ (q269_3.1 ++ (q269_4.1 ++ (q269_5.1))))))
private lemma orb269_ok : OrbitValid orb269 := ⟨by decide, by decide, Path.trans (q269_0.2) (Path.trans (q269_1.2) (Path.trans (q269_2.2) (Path.trans (q269_3.2) (Path.trans (q269_4.2) (q269_5.2))))), by decide +kernel⟩
private def q270_0 : { xs : List Point // Path 8701554491004375 (0,1015009872739768,0) xs } := ⟨[(33679800,8280117273165643,1),(808110455,5421783910321049,0),(959669555,2189777956519424,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_1 : { xs : List Point // Path 8701554491004375 (959669555,2189777956519424,1) xs } := ⟨[(1144908455,6941102948432924,0),(1296672300,6622678322498143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_2 : { xs : List Point // Path 8701554491004375 (1296672300,6622678322498143,1) xs } := ⟨[(2003743355,6029511525565799,0),(2037627900,1125505802784268,0),(2172347100,4081271931474643,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_3 : { xs : List Point // Path 8701554491004375 (2172347100,4081271931474643,1) xs } := ⟨[(2492100455,4316824609876049,1),(2677544100,8639229045810268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q270_4 : { xs : List Point // Path 8701554491004375 (2677544100,8639229045810268,0) xs } := ⟨[(3620373755,6360999315699299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_5 : { xs : List Point // Path 8701554491004375 (3620373755,6360999315699299,1) xs } := ⟨[(3872972255,974322726029924,0),(3974216400,5545343004564268,0),(4176295200,5628214952097643,1),(4243450055,1775418218852549,1),(4647812400,2921064666007393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_6 : { xs : List Point // Path 8701554491004375 (4647812400,2921064666007393,1) xs } := ⟨[(5152804655,8488045969055924,0),(5304568500,1015009872739768,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb270 : Orbit := (8701554491004375,1015009872739768,q270_0.1 ++ (q270_1.1 ++ (q270_2.1 ++ (q270_3.1 ++ (q270_4.1 ++ (q270_5.1 ++ (q270_6.1)))))))
private lemma orb270_ok : OrbitValid orb270 := ⟨by decide, by decide, Path.trans (q270_0.2) (Path.trans (q270_1.2) (Path.trans (q270_2.2) (Path.trans (q270_3.2) (Path.trans (q270_4.2) (Path.trans (q270_5.2) (q270_6.2)))))), by decide +kernel⟩
private def q271_0 : { xs : List Point // Path 8701554491004375 (0,1216940919907313,0) xs } := ⟨[(303118200,3205867660708313,0),(606236400,5194794401509313,1),(757795500,6189257771909813,1),(942829655,7235935857151984,0),(993349355,1600643424882484,0)], checkPathQM_sound (by decide +kernel)⟩
private def q271_1 : { xs : List Point // Path 8701554491004375 (993349355,1600643424882484,0) xs } := ⟨[(1364031900,1465556762507438,0),(1498546355,6158600539218109,0),(1667150100,3454483503308438,1),(1683785255,8700006930241609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q271_2 : { xs : List Point // Path 8701554491004375 (1683785255,8700006930241609,0) xs } := ⟨[(2407900955,440436159415234,1),(2643659555,6048104609173609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q271_3 : { xs : List Point // Path 8701554491004375 (2643659555,6048104609173609,0) xs } := ⟨[(2879622900,2708635975508063,1),(2946777755,7042567979574109,1),(3334095455,4445913623528359,1),(3502494455,5965232661640234,0)], checkPathQM_sound (by decide +kernel)⟩
private def q271_4 : { xs : List Point // Path 8701554491004375 (3502494455,5965232661640234,0) xs } := ⟨[(4243654800,2957251818108188,0)], checkPathQM_sound (by decide +kernel)⟩
private def q271_5 : { xs : List Point // Path 8701554491004375 (4243654800,2957251818108188,0) xs } := ⟨[(4849891200,6935105299710188,0)], checkPathQM_sound (by decide +kernel)⟩
private def q271_6 : { xs : List Point // Path 8701554491004375 (4849891200,6935105299710188,0) xs } := ⟨[(5304568500,1216940919907313,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb271 : Orbit := (8701554491004375,1216940919907313,q271_0.1 ++ (q271_1.1 ++ (q271_2.1 ++ (q271_3.1 ++ (q271_4.1 ++ (q271_5.1 ++ (q271_6.1)))))))
private lemma orb271_ok : OrbitValid orb271 := ⟨by decide, by decide, Path.trans (q271_0.2) (Path.trans (q271_1.2) (Path.trans (q271_2.2) (Path.trans (q271_3.2) (Path.trans (q271_4.2) (Path.trans (q271_5.2) (q271_6.2)))))), by decide +kernel⟩
private def q272_0 : { xs : List Point // Path 8701554491004375 (0,1238882503212559,0) xs } := ⟨[(134719200,8172502113504934,0),(387317700,4857624212169934,0),(785146955,916129742605862,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_1 : { xs : List Point // Path 8701554491004375 (785146955,916129742605862,1) xs } := ⟨[(1526102555,4755863311652237,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_2 : { xs : List Point // Path 8701554491004375 (1526102555,4755863311652237,1) xs } := ⟨[(2048139455,1330489480272737,1),(2492305200,3338305174058059,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_3 : { xs : List Point // Path 8701554491004375 (2492305200,3338305174058059,1) xs } := ⟨[(3732129455,7684005457831487,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_4 : { xs : List Point // Path 8701554491004375 (3732129455,7684005457831487,1) xs } := ⟨[(3782649155,7352517667697987,1),(3816328955,7131525807608987,1),(3890016900,2399089768679809,1),(3923696700,1957106048501809,1),(3967888055,6137062437208487,1),(4001567855,5916070577119487,1),(4304686055,3927143836318487,1),(4378374000,4691880317103184,0),(4412053800,4249896596925184,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_5 : { xs : List Point // Path 8701554491004375 (4412053800,4249896596925184,1) xs } := ⟨[(4799371500,7868638305882559,0),(5304568500,1238882503212559,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb272 : Orbit := (8701554491004375,1238882503212559,q272_0.1 ++ (q272_1.1 ++ (q272_2.1 ++ (q272_3.1 ++ (q272_4.1 ++ (q272_5.1))))))
private lemma orb272_ok : OrbitValid orb272 := ⟨by decide, by decide, Path.trans (q272_0.2) (Path.trans (q272_1.2) (Path.trans (q272_2.2) (Path.trans (q272_3.2) (Path.trans (q272_4.2) (q272_5.2))))), by decide +kernel⟩
private def q273_0 : { xs : List Point // Path 8701554491004375 (0,1268256954661583,0) xs } := ⟨[(440694455,3885753991588594,1),(606236400,4003031223262958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q273_1 : { xs : List Point // Path 8701554491004375 (606236400,4003031223262958,0) xs } := ⟨[(1501608155,7366375787990344,1)], checkPathQM_sound (by decide +kernel)⟩
private def q273_2 : { xs : List Point // Path 8701554491004375 (1501608155,7366375787990344,1) xs } := ⟨[(2562521855,2145443093387719,0)], checkPathQM_sound (by decide +kernel)⟩
private def q273_3 : { xs : List Point // Path 8701554491004375 (2562521855,2145443093387719,0) xs } := ⟨[(2576504700,2014104482461958,0),(3536379000,4168775118329708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q273_4 : { xs : List Point // Path 8701554491004375 (3536379000,4168775118329708,0) xs } := ⟨[(4344694200,7815140809798208,0),(4580452800,4527886890974333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q273_5 : { xs : List Point // Path 8701554491004375 (4580452800,4527886890974333,1) xs } := ⟨[(4684349255,405132195186844,0),(4849891200,5743342121463833,0),(5304568500,1268256954661583,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb273 : Orbit := (8701554491004375,1268256954661583,q273_0.1 ++ (q273_1.1 ++ (q273_2.1 ++ (q273_3.1 ++ (q273_4.1 ++ (q273_5.1))))))
private lemma orb273_ok : OrbitValid orb273 := ⟨by decide, by decide, Path.trans (q273_0.2) (Path.trans (q273_1.2) (Path.trans (q273_2.2) (Path.trans (q273_3.2) (Path.trans (q273_4.2) (q273_5.2))))), by decide +kernel⟩
private def q274_0 : { xs : List Point // Path 8701554491004375 (0,1283825070140518,0) xs } := ⟨[(284542655,7435059062584424,0),(1042338155,8678138275585049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q274_1 : { xs : List Point // Path 8701554491004375 (1042338155,8678138275585049,1) xs } := ⟨[(1347192000,4736822884031143,0),(1785029400,3466119688519393,0),(2003948100,2830768090763518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q274_2 : { xs : List Point // Path 8701554491004375 (2003948100,2830768090763518,1) xs } := ⟨[(2574769055,2103630437937299,0)], checkPathQM_sound (by decide +kernel)⟩
private def q274_3 : { xs : List Point // Path 8701554491004375 (2574769055,2103630437937299,0) xs } := ⟨[(3248365055,5142268514161049,1),(3300620400,8438436540521893,1)], checkPathQM_sound (by decide +kernel)⟩
private def q274_4 : { xs : List Point // Path 8701554491004375 (3300620400,8438436540521893,1) xs } := ⟨[(4107199955,4230677091293924,0)], checkPathQM_sound (by decide +kernel)⟩
private def q274_5 : { xs : List Point // Path 8701554491004375 (4107199955,4230677091293924,0) xs } := ⟨[(4578717155,2877101948248799,1),(5068809900,2637400213185643,1)], checkPathQM_sound (by decide +kernel)⟩
private def q274_6 : { xs : List Point // Path 8701554491004375 (5068809900,2637400213185643,1) xs } := ⟨[(5184953555,7352187115051049,0),(5220369000,4874942796586768,0),(5304568500,1283825070140518,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb274 : Orbit := (8701554491004375,1283825070140518,q274_0.1 ++ (q274_1.1 ++ (q274_2.1 ++ (q274_3.1 ++ (q274_4.1 ++ (q274_5.1 ++ (q274_6.1)))))))
private lemma orb274_ok : OrbitValid orb274 := ⟨by decide, by decide, Path.trans (q274_0.2) (Path.trans (q274_1.2) (Path.trans (q274_2.2) (Path.trans (q274_3.2) (Path.trans (q274_4.2) (Path.trans (q274_5.2) (q274_6.2)))))), by decide +kernel⟩
private def q275_0 : { xs : List Point // Path 8701554491004375 (0,1394804427854438,0) xs } := ⟨[(757795500,6367121279856938,0),(909354600,7361584650257438,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_1 : { xs : List Point // Path 8701554491004375 (909354600,7361584650257438,1) xs } := ⟨[(1083672455,8186288204095984,0),(1268911355,2026140104115109,1),(1470990155,5589633848050234,0),(1515591000,2637883640855063,1),(1689908855,1473660453892609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q275_2 : { xs : List Point // Path 8701554491004375 (1689908855,1473660453892609,0) xs } := ⟨[(2121827400,6615737122457063,0),(2424945600,8604663863258063,0)], checkPathQM_sound (by decide +kernel)⟩
private def q275_3 : { xs : List Point // Path 8701554491004375 (2424945600,8604663863258063,0) xs } := ⟨[(2952901355,8517775994229484,1),(3458098355,4374178617560734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_4 : { xs : List Point // Path 8701554491004375 (3458098355,4374178617560734,1) xs } := ⟨[(3508618055,7440440676295609,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_5 : { xs : List Point // Path 8701554491004375 (3508618055,7440440676295609,1) xs } := ⟨[(4586371655,3241595334604609,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_6 : { xs : List Point // Path 8701554491004375 (4586371655,3241595334604609,1) xs } := ⟨[(4849891200,7112968807657313,0),(5304568500,1394804427854438,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb275 : Orbit := (8701554491004375,1394804427854438,q275_0.1 ++ (q275_1.1 ++ (q275_2.1 ++ (q275_3.1 ++ (q275_4.1 ++ (q275_5.1 ++ (q275_6.1)))))))
private lemma orb275_ok : OrbitValid orb275 := ⟨by decide, by decide, Path.trans (q275_0.2) (Path.trans (q275_1.2) (Path.trans (q275_2.2) (Path.trans (q275_3.2) (Path.trans (q275_4.2) (Path.trans (q275_5.2) (q275_6.2)))))), by decide +kernel⟩
private def q276_0 : { xs : List Point // Path 8701554491004375 (0,1681197278207333,0) xs } := ⟨[(757795500,2924276491207958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q276_1 : { xs : List Point // Path 8701554491004375 (757795500,2924276491207958,1) xs } := ⟨[(1682254355,2021626507744969,1),(1717669800,5078947127075708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q276_2 : { xs : List Point // Path 8701554491004375 (1717669800,5078947127075708,0) xs } := ⟨[(2761743600,5438058899720333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q276_3 : { xs : List Point // Path 8701554491004375 (2761743600,5438058899720333,0) xs } := ⟨[(3804081755,281315609544094,1)], checkPathQM_sound (by decide +kernel)⟩
private def q276_4 : { xs : List Point // Path 8701554491004375 (3804081755,281315609544094,1) xs } := ⟨[(4294174500,5824794654876083,0),(4412053800,8531944940966333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q276_5 : { xs : List Point // Path 8701554491004375 (4412053800,8531944940966333,0) xs } := ⟨[(4864995455,3761937405945844,1),(5085649800,2869028526185708,1),(5304568500,1681197278207333,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb276 : Orbit := (8701554491004375,1681197278207333,q276_0.1 ++ (q276_1.1 ++ (q276_2.1 ++ (q276_3.1 ++ (q276_4.1 ++ (q276_5.1))))))
private lemma orb276_ok : OrbitValid orb276 := ⟨by decide, by decide, Path.trans (q276_0.2) (Path.trans (q276_1.2) (Path.trans (q276_2.2) (Path.trans (q276_3.2) (Path.trans (q276_4.2) (q276_5.2))))), by decide +kernel⟩
private def q277_0 : { xs : List Point // Path 8701554491004375 (0,1990411185209333,0) xs } := ⟨[(253924655,1271848294686094,0),(606236400,4725185453810708,1),(943034400,6244504491922583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q277_1 : { xs : List Point // Path 8701554491004375 (943034400,6244504491922583,1) xs } := ⟨[(2375752055,8233091887489594,1)], checkPathQM_sound (by decide +kernel)⟩
private def q277_2 : { xs : List Point // Path 8701554491004375 (2375752055,8233091887489594,1) xs } := ⟨[(3165901200,7570455652456583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q277_3 : { xs : List Point // Path 8701554491004375 (3165901200,7570455652456583,0) xs } := ⟨[(3536379000,4890929348877458,0),(3890016900,4310825716143833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q277_4 : { xs : List Point // Path 8701554491004375 (3890016900,4310825716143833,1) xs } := ⟨[(4294174500,6134008561878083,1),(4497579455,6492780989288719,0),(4883571000,2266651010320583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q277_5 : { xs : List Point // Path 8701554491004375 (4883571000,2266651010320583,0) xs } := ⟨[(4934090700,4669937488788458,1),(5304568500,1990411185209333,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb277 : Orbit := (8701554491004375,1990411185209333,q277_0.1 ++ (q277_1.1 ++ (q277_2.1 ++ (q277_3.1 ++ (q277_4.1 ++ (q277_5.1))))))
private lemma orb277_ok : OrbitValid orb277 := ⟨by decide, by decide, Path.trans (q277_0.2) (Path.trans (q277_1.2) (Path.trans (q277_2.2) (Path.trans (q277_3.2) (Path.trans (q277_4.2) (q277_5.2))))), by decide +kernel⟩
private def q278_0 : { xs : List Point // Path 8701554491004375 (0,2073064761339458,0) xs } := ⟨[(336798000,3592383799451333,0),(724115700,7514989316031083,0),(922927955,4855650579123469,0)], checkPathQM_sound (by decide +kernel)⟩
private def q278_1 : { xs : List Point // Path 8701554491004375 (922927955,4855650579123469,0) xs } := ⟨[(1296672300,5747054435319083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q278_2 : { xs : List Point // Path 8701554491004375 (1296672300,5747054435319083,0) xs } := ⟨[(1983841655,8336272375525219,0)], checkPathQM_sound (by decide +kernel)⟩
private def q278_3 : { xs : List Point // Path 8701554491004375 (1983841655,8336272375525219,0) xs } := ⟨[(3266940600,3758127694518083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q278_4 : { xs : List Point // Path 8701554491004375 (3266940600,3758127694518083,0) xs } := ⟨[(3620578500,3178024061784458,1),(4024736100,5001206907518708,0),(4105669055,6595961477324344,0)], checkPathQM_sound (by decide +kernel)⟩
private def q278_5 : { xs : List Point // Path 8701554491004375 (4105669055,6595961477324344,0) xs } := ⟨[(5166582755,1375028782721719,0)], checkPathQM_sound (by decide +kernel)⟩
private def q278_6 : { xs : List Point // Path 8701554491004375 (5166582755,1375028782721719,0) xs } := ⟨[(5270888700,6271910103030458,0),(5304568500,2073064761339458,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb278 : Orbit := (8701554491004375,2073064761339458,q278_0.1 ++ (q278_1.1 ++ (q278_2.1 ++ (q278_3.1 ++ (q278_4.1 ++ (q278_5.1 ++ (q278_6.1)))))))
private lemma orb278_ok : OrbitValid orb278 := ⟨by decide, by decide, Path.trans (q278_0.2) (Path.trans (q278_1.2) (Path.trans (q278_2.2) (Path.trans (q278_3.2) (Path.trans (q278_4.2) (Path.trans (q278_5.2) (q278_6.2)))))), by decide +kernel⟩
private def q279_0 : { xs : List Point // Path 8701554491004375 (0,2319715261310333,0) xs } := ⟨[(387317700,6242320777890083,1),(673596000,5358353337534083,0),(881593655,7297588795966594,0)], checkPathQM_sound (by decide +kernel)⟩
private def q279_1 : { xs : List Point // Path 8701554491004375 (881593655,7297588795966594,0) xs } := ⟨[(1768189500,8120751588646583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q279_2 : { xs : List Point // Path 8701554491004375 (1768189500,8120751588646583,0) xs } := ⟨[(1942507355,2076656101363969,0)], checkPathQM_sound (by decide +kernel)⟩
private def q279_3 : { xs : List Point // Path 8701554491004375 (1942507355,2076656101363969,0) xs } := ⟨[(3738457800,6131824847845583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q279_4 : { xs : List Point // Path 8701554491004375 (3738457800,6131824847845583,0) xs } := ⟨[(4064334755,336345203163094,1),(4647812400,5883209005245458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q279_5 : { xs : List Point // Path 8701554491004375 (4647812400,5883209005245458,0) xs } := ⟨[(5018290200,3203682701666333,0),(5051970000,7706391850979708,0),(5125248455,3816966999564844,1),(5304568500,2319715261310333,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb279 : Orbit := (8701554491004375,2319715261310333,q279_0.1 ++ (q279_1.1 ++ (q279_2.1 ++ (q279_3.1 ++ (q279_4.1 ++ (q279_5.1))))))
private lemma orb279_ok : OrbitValid orb279 := ⟨by decide, by decide, Path.trans (q279_0.2) (Path.trans (q279_1.2) (Path.trans (q279_2.2) (Path.trans (q279_3.2) (Path.trans (q279_4.2) (q279_5.2))))), by decide +kernel⟩
private def q280_0 : { xs : List Point // Path 8701554491004375 (0,2484649416612268,0) xs } := ⟨[(151559100,4722192000013393,1),(535610255,2096751738734924,0),(687169355,7566300275937674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q280_1 : { xs : List Point // Path 8701554491004375 (687169355,7566300275937674,0) xs } := ⟨[(1293405755,3339830951735549,0),(1512324455,7372932398359799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q280_2 : { xs : List Point // Path 8701554491004375 (1512324455,7372932398359799,1) xs } := ⟨[(1849122455,190696945467299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q280_3 : { xs : List Point // Path 8701554491004375 (1849122455,190696945467299,1) xs } := ⟨[(2643864300,2843761189256893,1),(2711223900,8672421499104268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q280_4 : { xs : List Point // Path 8701554491004375 (2711223900,8672421499104268,0) xs } := ⟨[(3384819900,6048143160547393,0),(3600472055,6350845045448174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q280_5 : { xs : List Point // Path 8701554491004375 (3600472055,6350845045448174,0) xs } := ⟨[(3940536600,8451429639015268,0),(4159455300,7816078041259393,0),(4358267555,7593924258448799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q280_6 : { xs : List Point // Path 8701554491004375 (4358267555,7593924258448799,1) xs } := ⟨[(4647812400,4390704209879893,1),(5132902955,8477891698804799,0),(5304568500,2484649416612268,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb280 : Orbit := (8701554491004375,2484649416612268,q280_0.1 ++ (q280_1.1 ++ (q280_2.1 ++ (q280_3.1 ++ (q280_4.1 ++ (q280_5.1 ++ (q280_6.1)))))))
private lemma orb280_ok : OrbitValid orb280 := ⟨by decide, by decide, Path.trans (q280_0.2) (Path.trans (q280_1.2) (Path.trans (q280_2.2) (Path.trans (q280_3.2) (Path.trans (q280_4.2) (Path.trans (q280_5.2) (q280_6.2)))))), by decide +kernel⟩
private def q281_0 : { xs : List Point // Path 8701554491004375 (0,3201936975449813,0) xs } := ⟨[(606236400,7179790457051813,0),(1042338155,2711826310320109,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_1 : { xs : List Point // Path 8701554491004375 (1042338155,2711826310320109,1) xs } := ⟨[(1530695255,6247696071744109,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_2 : { xs : List Point // Path 8701554491004375 (1530695255,6247696071744109,1) xs } := ⟨[(2121827400,8422869670052438,1),(2507409455,4617881103587734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_3 : { xs : List Point // Path 8701554491004375 (2507409455,4617881103587734,1) xs } := ⟨[(2844207455,7656519179811484,1),(2879622900,4693632031050563,1),(3031182000,5688095401451063,1),(3046286255,2518458432742234,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_4 : { xs : List Point // Path 8701554491004375 (3046286255,2518458432742234,1) xs } := ⟨[(4243654800,4942247873650688,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_5 : { xs : List Point // Path 8701554491004375 (4243654800,4942247873650688,1) xs } := ⟨[(4696596455,6965919617033359,1),(4814475755,5418976596410359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_6 : { xs : List Point // Path 8701554491004375 (4814475755,5418976596410359,1) xs } := ⟨[(5304568500,3201936975449813,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb281 : Orbit := (8701554491004375,3201936975449813,q281_0.1 ++ (q281_1.1 ++ (q281_2.1 ++ (q281_3.1 ++ (q281_4.1 ++ (q281_5.1 ++ (q281_6.1)))))))
private lemma orb281_ok : OrbitValid orb281 := ⟨by decide, by decide, Path.trans (q281_0.2) (Path.trans (q281_1.2) (Path.trans (q281_2.2) (Path.trans (q281_3.2) (Path.trans (q281_4.2) (Path.trans (q281_5.2) (q281_6.2)))))), by decide +kernel⟩
private def q282_0 : { xs : List Point // Path 8701554491004375 (0,3277492235964833,0) xs } := ⟨[(211059455,1629540653209594,0),(690435900,4216707641343083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q282_1 : { xs : List Point // Path 8701554491004375 (690435900,4216707641343083,1) xs } := ⟨[(1296672300,6951481909944458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q282_2 : { xs : List Point // Path 8701554491004375 (1296672300,6951481909944458,0) xs } := ⟨[(2273386500,7006729874966708,0),(2332886855,8590784246013094,0)], checkPathQM_sound (by decide +kernel)⟩
private def q282_3 : { xs : List Point // Path 8701554491004375 (2332886855,8590784246013094,0) xs } := ⟨[(2610184500,8526048913078583,0),(2643864300,4327203571387583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q282_4 : { xs : List Point // Path 8701554491004375 (2643864300,4327203571387583,1) xs } := ⟨[(3393800555,3369851551410469,0),(3603738600,6481874207255333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q282_5 : { xs : List Point // Path 8701554491004375 (3603738600,6481874207255333,0) xs } := ⟨[(3974216400,3802347903676208,0),(4041576000,4106211711298583,1),(4226814900,7117225805011208,1),(4378374000,5625530749410458,1),(4454714255,6850473347812219,1)], checkPathQM_sound (by decide +kernel)⟩
private def q282_6 : { xs : List Point // Path 8701554491004375 (4454714255,6850473347812219,1) xs } := ⟨[(5304568500,3277492235964833,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb282 : Orbit := (8701554491004375,3277492235964833,q282_0.1 ++ (q282_1.1 ++ (q282_2.1 ++ (q282_3.1 ++ (q282_4.1 ++ (q282_5.1 ++ (q282_6.1)))))))
private lemma orb282_ok : OrbitValid orb282 := ⟨by decide, by decide, Path.trans (q282_0.2) (Path.trans (q282_1.2) (Path.trans (q282_2.2) (Path.trans (q282_3.2) (Path.trans (q282_4.2) (Path.trans (q282_5.2) (q282_6.2)))))), by decide +kernel⟩
private def q283_0 : { xs : List Point // Path 8701554491004375 (0,3336015772035833,0) xs } := ⟨[(111550955,6589082778121969,0)], checkPathQM_sound (by decide +kernel)⟩
private def q283_1 : { xs : List Point // Path 8701554491004375 (111550955,6589082778121969,0) xs } := ⟨[(1172464655,1368150083519344,1)], checkPathQM_sound (by decide +kernel)⟩
private def q283_2 : { xs : List Point // Path 8701554491004375 (1172464655,1368150083519344,1) xs } := ⟨[(1582950600,6126038005659458,0),(1633470300,8529324484127333,0),(1667150100,4330479142436333,1),(2054467800,8253084659016083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q283_3 : { xs : List Point // Path 8701554491004375 (2054467800,8253084659016083,0) xs } := ⟨[(2643864300,4385727107458583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q283_4 : { xs : List Point // Path 8701554491004375 (2643864300,4385727107458583,1) xs } := ⟨[(3294292055,8329393676322844,0),(3401659800,5628806320459208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q283_5 : { xs : List Point // Path 8701554491004375 (3401659800,5628806320459208,0) xs } := ⟨[(4355205755,3108460981720219,1)], checkPathQM_sound (by decide +kernel)⟩
private def q283_6 : { xs : List Point // Path 8701554491004375 (4355205755,3108460981720219,1) xs } := ⟨[(4950930600,3916119404769458,0),(4984610400,8418828554082833,0),(5304568500,3336015772035833,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb283 : Orbit := (8701554491004375,3336015772035833,q283_0.1 ++ (q283_1.1 ++ (q283_2.1 ++ (q283_3.1 ++ (q283_4.1 ++ (q283_5.1 ++ (q283_6.1)))))))
private lemma orb283_ok : OrbitValid orb283 := ⟨by decide, by decide, Path.trans (q283_0.2) (Path.trans (q283_1.2) (Path.trans (q283_2.2) (Path.trans (q283_3.2) (Path.trans (q283_4.2) (Path.trans (q283_5.2) (q283_6.2)))))), by decide +kernel⟩
private def q284_0 : { xs : List Point // Path 16436269594119375 (0,103903885284044,0) xs } := ⟨[(112266000,7930698930102794,1),(190852200,10122201542652044,1),(267192455,9024326620057717,0),(278419055,4484785494062842,0),(415384200,9339522038170169,1),(491724455,414852070757092,1),(516423600,9809129740859294,1),(538876800,8087234830999169,0),(559084055,6050144503026592,0),(682576655,5424000899441092,1),(684822600,5113052713968044,0),(693803255,884459773446217,0),(862202255,14972690854119967,0)], checkPathQM_sound (by decide +kernel)⟩
private def q284_1 : { xs : List Point // Path 16436269594119375 (862202255,14972690854119967,0) xs } := ⟨[(1032847200,3078086002315169,1),(1109187455,13720403646948967,0),(1178793000,103903885284044,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb284 : Orbit := (16436269594119375,103903885284044,q284_0.1 ++ (q284_1.1))
private lemma orb284_ok : OrbitValid orb284 := ⟨by decide, by decide, Path.trans (q284_0.2) (q284_1.2), by decide +kernel⟩
private def q285_0 : { xs : List Point // Path 16436269594119375 (0,150100514620759,0) xs } := ⟨[(137576255,437390624611337,1),(339655055,5603075354191712,0),(505197000,9542254568403259,1),(575413655,8890329273015587,0),(710132855,1376606029989587,0),(844852055,10299152381082962,0),(1010394000,2498139028066384,1)], checkPathQM_sound (by decide +kernel)⟩
private def q285_1 : { xs : List Point // Path 16436269594119375 (1010394000,2498139028066384,1) xs } := ⟨[(1178793000,150100514620759,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb285 : Orbit := (16436269594119375,150100514620759,q285_0.1 ++ (q285_1.1))
private lemma orb285_ok : OrbitValid orb285 := ⟨by decide, by decide, Path.trans (q285_0.2) (q285_1.2), by decide +kernel⟩
private def q286_0 : { xs : List Point // Path 16436269594119375 (0,360672260272169,0) xs } := ⟨[(24289655,14568667362873592,1),(33679800,5995964692541669,1),(35516255,10029126236878717,1),(69196055,12846772453013467,0),(78586200,2552174872821419,1),(112266000,8187467305090919,0),(179625600,3021782575510544,1),(280665000,3491390278199669,0),(282501455,8776839029707717,0),(293728055,4237297903712842,1),(327407855,7054944119847592,0),(370477800,13040080232878544,1),(405994055,8150695426122217,1),(437837400,7874395503298169,0),(516423600,10065898115847419,0),(550103400,15701190548116919,0),(551939855,14881739164666342,1),(574393055,5802656912676592,0),(608072855,8620303128811342,0),(617463000,10535505818536544,1),(785862000,5839428791645294,1),(821378255,4550369705505592,0),(843831455,11907557047635217,0),(866284655,2828474795645467,1),(877511255,14725203263769967,1),(965487600,8500539106883669,1)], checkPathQM_sound (by decide +kernel)⟩
private def q286_1 : { xs : List Point // Path 16436269594119375 (965487600,8500539106883669,1) xs } := ⟨[(999167400,14135831539153169,1),(1032847200,3334854377303294,1),(1079590055,15194810966459092,0),(1178793000,360672260272169,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb286 : Orbit := (16436269594119375,360672260272169,q286_0.1 ++ (q286_1.1))
private lemma orb286_ok : OrbitValid orb286 := ⟨by decide, by decide, Path.trans (q286_0.2) (q286_1.2), by decide +kernel⟩
private def q287_0 : { xs : List Point // Path 16436269594119375 (0,555568737672794,0) xs } := ⟨[(22248455,8832523737536467,0),(112266000,8382363782491544,1),(145741055,8206380133950967,1),(179625600,3216679052911169,1),(348024600,14956871620139294,0),(460085855,12589385359049467,0),(482743800,4625502160978544,1),(617258255,14780887971598717,1),(662369400,7286612476216919,1),(718297655,6797557025883592,1),(729729000,2120927746636544,1),(785657255,12432849458153092,0),(864448200,8225827881595169,0)], checkPathQM_sound (by decide +kernel)⟩
private def q287_1 : { xs : List Point // Path 16436269594119375 (864448200,8225827881595169,0) xs } := ⟨[(1032642455,11180562250982092,1),(1032847200,3529750854703919,1),(1043869055,6641021124987217,0),(1100002055,379585089132217,0),(1178793000,555568737672794,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb287 : Orbit := (16436269594119375,555568737672794,q287_0.1 ++ (q287_1.1))
private lemma orb287_ok : OrbitValid orb287 := ⟨by decide, by decide, Path.trans (q287_0.2) (q287_1.2), by decide +kernel⟩
private def q288_0 : { xs : List Point // Path 16436269594119375 (0,830898681937169,0) xs } := ⟨[(52866455,10004996196819592,0),(64093055,5465455070824717,1),(235758600,7405406519584919,1),(359251200,6153119312413919,0),(367211255,14388001421918092,1),(370477800,13510306654543544,0),(449064000,15701809267092794,1),(468250655,6404670476202967,0),(558063455,2960880656482717,1),(864448200,8501157825859544,1),(872408255,7343885881581217,0),(909354600,5057368006139294,1),(1010394000,5526975708828419,1),(1018354055,14074929620125342,1)], checkPathQM_sound (by decide +kernel)⟩
private def q288_1 : { xs : List Point // Path 16436269594119375 (1018354055,14074929620125342,1) xs } := ⟨[(1074487055,7813493584270342,0),(1178793000,830898681937169,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb288 : Orbit := (16436269594119375,830898681937169,q288_0.1 ++ (q288_1.1))
private lemma orb288_ok : OrbitValid orb288 := ⟨by decide, by decide, Path.trans (q288_0.2) (q288_1.2), by decide +kernel⟩
private def q289_0 : { xs : List Point // Path 16436269594119375 (0,957528778137634,0) xs } := ⟨[(94711055,1380318343844837,0),(168399000,15045759858811384,1),(505197000,10349682831920134,0),(566228255,7954826181492587,0),(673596000,8001644318474509,1),(734627255,14998941721829462,1),(768307055,13120510911072962,0),(841995000,5653605805028884,1),(869346455,7485218478803462,0)], checkPathQM_sound (by decide +kernel)⟩
private def q289_1 : { xs : List Point // Path 16436269594119375 (869346455,7485218478803462,0) xs } := ⟨[(1105105055,10772472397627337,1),(1138784855,8894041586870837,1),(1178793000,957528778137634,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb289 : Orbit := (16436269594119375,957528778137634,q289_0.1 ++ (q289_1.1))
private lemma orb289_ok : OrbitValid orb289 := ⟨by decide, by decide, Path.trans (q289_0.2) (q289_1.2), by decide +kernel⟩
private def q290_0 : { xs : List Point // Path 16436269594119375 (0,976090347413884,0) xs } := ⟨[(214121255,5578945314132587,1),(336798000,12716282914642009,1),(382520255,12623060854469462,0),(483559655,6987768422199962,0),(505197000,10368244401196384,0),(584599055,1352475989930462,1),(618278855,15910314773293337,0),(1010394000,3324128860859509,1)], checkPathQM_sound (by decide +kernel)⟩
private def q290_1 : { xs : List Point // Path 16436269594119375 (1010394000,3324128860859509,1) xs } := ⟨[(1056116255,7926983827578212,1),(1178793000,976090347413884,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb290 : Orbit := (16436269594119375,976090347413884,q290_0.1 ++ (q290_1.1))
private lemma orb290_ok : OrbitValid orb290 := ⟨by decide, by decide, Path.trans (q290_0.2) (q290_1.2), by decide +kernel⟩
private def q291_0 : { xs : List Point // Path 16436269594119375 (0,1143144470900134,0) xs } := ⟨[(76340255,5940895915019462,1),(143699855,2184034293506462,1),(168399000,15231375551573884,0),(177379655,305603482749962,1),(336798000,12883337038128259,1),(505197000,10535298524682634,1),(514177655,14393834563423712,0),(581537255,10636972941910712,1),(673596000,8187260011237009,1),(783616055,15802657671491087,1),(841995000,5839221497791384,1),(918335255,8288934428465087,1),(952015055,6410503617708587,1),(1010394000,3491182984345759,1)], checkPathQM_sound (by decide +kernel)⟩
private def q291_1 : { xs : List Point // Path 16436269594119375 (1010394000,3491182984345759,1) xs } := ⟨[(1178793000,1143144470900134,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb291 : Orbit := (16436269594119375,1143144470900134,q291_0.1 ++ (q291_1.1))
private lemma orb291_ok : OrbitValid orb291 := ⟨by decide, by decide, Path.trans (q291_0.2) (q291_1.2), by decide +kernel⟩
private def q292_0 : { xs : List Point // Path 16436269594119375 (0,1291637025110134,0) xs } := ⟨[(54907655,7535334715849337,1),(168399000,15379868105783884,1),(223306655,14579450256186212,0),(336798000,13031829592338259,1),(492745055,15988273364253587,0),(505197000,10683791078892634,1),(627464255,8474550121227587,0),(673596000,8335752565447009,0),(795863255,15518665661564462,1),(896902655,9883373229294962,1),(964262255,6126511607781962,0),(997942055,4248080797025462,1),(1010394000,3639675538555759,1)], checkPathQM_sound (by decide +kernel)⟩
private def q292_1 : { xs : List Point // Path 16436269594119375 (1010394000,3639675538555759,1) xs } := ⟨[(1132661255,13170627148118837,1),(1178793000,1291637025110134,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb292 : Orbit := (16436269594119375,1291637025110134,q292_0.1 ++ (q292_1.1))
private lemma orb292_ok : OrbitValid orb292 := ⟨by decide, by decide, Path.trans (q292_0.2) (q292_1.2), by decide +kernel⟩
private def q293_0 : { xs : List Point // Path 16436269594119375 (0,1412287225405759,0) xs } := ⟨[(106958255,8752973660371337,1),(168399000,15500518306079509,0),(174317855,4996112038858337,1),(336798000,13152479792633884,1),(376396655,10161796768438712,0),(477436055,4526504336169212,1),(511115855,2648073525412712,1),(673596000,8456402765742634,1),(841995000,6108364252297009,0),(847913855,300035011967087,0),(1010394000,3760325738851384,0)], checkPathQM_sound (by decide +kernel)⟩
private def q293_1 : { xs : List Point // Path 16436269594119375 (1010394000,3760325738851384,0) xs } := ⟨[(1151032055,16266696903397337,1),(1178793000,1412287225405759,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb293 : Orbit := (16436269594119375,1412287225405759,q293_0.1 ++ (q293_1.1))
private lemma orb293_ok : OrbitValid orb293 := ⟨by decide, by decide, Path.trans (q293_0.2) (q293_1.2), by decide +kernel⟩
private def q294_0 : { xs : List Point // Path 16436269594119375 (0,1530051124675919,0) xs } := ⟨[(67359600,12800635989214919,0),(68175455,3904427094692092,1),(79402055,15801155562816592,1),(236574455,1556388581246467,1),(370477800,14209459097282294,1),(651958655,14392332454749217,1),(719318255,3591355292899342,1),(864448200,9200310268598294,0),(920581200,13113707791007669,0),(966303455,2339068085728342,0)], checkPathQM_sound (by decide +kernel)⟩
private def q294_1 : { xs : List Point // Path 16436269594119375 (966303455,2339068085728342,0) xs } := ⟨[(1032847200,4504233241707044,1),(1178793000,1530051124675919,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb294 : Orbit := (16436269594119375,1530051124675919,q294_0.1 ++ (q294_1.1))
private lemma orb294_ok : OrbitValid orb294 := ⟨by decide, by decide, Path.trans (q294_0.2) (q294_1.2), by decide +kernel⟩
private def q295_0 : { xs : List Point // Path 16436269594119375 (0,1543044223169294,0) xs } := ⟨[(78586200,3734546835718544,0),(134719200,7647944358127919,0),(140638055,15376095626390467,1),(207997655,4575118464540592,1),(303118200,2951867331236669,0),(309037055,13028057112944842,0),(342716855,15845703329079592,0),(353943455,11306162203084717,0),(572556600,15161667601153919,1),(662369400,8274087961713419,1),(718502400,12187485484122794,1),(758101055,12245377608462967,0),(803007455,10523482698602842,1)], checkPathQM_sound (by decide +kernel)⟩
private def q295_1 : { xs : List Point // Path 16436269594119375 (803007455,10523482698602842,1) xs } := ⟨[(1178793000,1543044223169294,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb295 : Orbit := (16436269594119375,1543044223169294,q295_0.1 ++ (q295_1.1))
private lemma orb295_ok : OrbitValid orb295 := ⟨by decide, by decide, Path.trans (q295_0.2) (q295_1.2), by decide +kernel⟩
private def q296_0 : { xs : List Point // Path 16436269594119375 (0,1635026056720759,0) xs } := ⟨[(57969455,2436471635663462,1),(168399000,15723257137394509,1),(192688655,11359017986756837,0),(260048255,7602156365243837,0),(327407855,3845294743730837,0),(336798000,13375218623948884,0),(505197000,11027180110503259,0),(596846255,5254117851798212,0),(630526055,3375687041041712,1),(673596000,8679141597057634,0),(697885655,16055095013648087,0),(731565455,14176664202891587,1),(798925055,10419802581378587,1),(841995000,6331103083612009,0),(899964455,4784510149109087,1),(967324055,1027648527596087,0),(1001003855,15585487310958962,1)], checkPathQM_sound (by decide +kernel)⟩
private def q296_1 : { xs : List Point // Path 16436269594119375 (1001003855,15585487310958962,1) xs } := ⟨[(1010394000,3983064570166384,0),(1135723055,8071764067932962,0),(1178793000,1635026056720759,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb296 : Orbit := (16436269594119375,1635026056720759,q296_0.1 ++ (q296_1.1))
private lemma orb296_ok : OrbitValid orb296 := ⟨by decide, by decide, Path.trans (q296_0.2) (q296_1.2), by decide +kernel⟩
private def q297_0 : { xs : List Point // Path 16436269594119375 (0,1913449595864509,0) xs } := ⟨[(30413255,13207750286671337,1),(64093055,11329319475914837,1),(168399000,16001680676538259,1),(198812255,3815596232888837,1),(400891055,8981280962469212,0),(673596000,8957565136201384,0),(737689055,6633242449023587,0),(771368855,4754811638267087,0),(841995000,6609526622755759,0),(973447655,9920496367847462,0)], checkPathQM_sound (by decide +kernel)⟩
private def q297_1 : { xs : List Point // Path 16436269594119375 (973447655,9920496367847462,0) xs } := ⟨[(1141846655,528342314064962,0),(1178793000,1913449595864509,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb297 : Orbit := (16436269594119375,1913449595864509,q297_0.1 ++ (q297_1.1))
private lemma orb297_ok : OrbitValid orb297 := ⟨by decide, by decide, Path.trans (q297_0.2) (q297_1.2), by decide +kernel⟩
private def q298_0 : { xs : List Point // Path 16436269594119375 (0,2188368115006919,0) xs } := ⟨[(67359600,13458952979545919,1),(105937655,5140627608490342,0),(162070655,15315461166754717,1),(235758600,8762875952654669,1),(375376055,11245527743448967,0),(482743800,6258301538312669,0),(516423600,11893593970582169,0),(595009800,14085096583131419,0),(656041055,12810886752412717,1),(700947455,11088991842552592,1),(959159255,5297163509386717,0),(987940800,8606340051758294,1),(999167400,15963527393887919,0)], checkPathQM_sound (by decide +kernel)⟩
private def q298_1 : { xs : List Point // Path 16436269594119375 (999167400,15963527393887919,0) xs } := ⟨[(1048972055,1853373689666467,0),(1172464655,1227230086080967,1),(1178793000,2188368115006919,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb298 : Orbit := (16436269594119375,2188368115006919,q298_0.1 ++ (q298_1.1))
private lemma orb298_ok : OrbitValid orb298 := ⟨by decide, by decide, Path.trans (q298_0.2) (q298_1.2), by decide +kernel⟩
private def q299_0 : { xs : List Point // Path 16436269594119375 (0,2233534600245794,0) xs } := ⟨[(204935855,9926418886883467,0),(305975255,1943087941168342,1),(404157600,4111965411002294,1),(493970400,13660655365681169,1),(541733855,5230341859992217,1),(609093455,10865634292261717,0),(707275800,5520788519069669,0)], checkPathQM_sound (by decide +kernel)⟩
private def q299_1 : { xs : List Point // Path 16436269594119375 (707275800,5520788519069669,0) xs } := ⟨[(1044073800,12564904059406544,0),(1069384055,5543413661784967,0),(1178793000,2233534600245794,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb299 : Orbit := (16436269594119375,2233534600245794,q299_0.1 ++ (q299_1.1))
private lemma orb299_ok : OrbitValid orb299 := ⟨by decide, by decide, Path.trans (q299_0.2) (q299_1.2), by decide +kernel⟩
private def q300_0 : { xs : List Point // Path 16436269594119375 (0,2459367026440169,0) xs } := ⟨[(183503255,6134909002721467,1),(258211800,7311979954227794,0),(314344800,11225377476637169,1),(374355455,11144057831405467,1),(505197000,4807405539885794,0),(531527855,13335560443954717,1),(538876800,10442697972155294,0),(628689600,3555118332714794,0),(688700255,15527063056503967,1),(980591855,12552880939472842,0)], checkPathQM_sound (by decide +kernel)⟩
private def q300_1 : { xs : List Point // Path 16436269594119375 (980591855,12552880939472842,0) xs } := ⟨[(1092857855,30008867762842,1),(1178793000,2459367026440169,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb300 : Orbit := (16436269594119375,2459367026440169,q300_0.1 ++ (q300_1.1))
private lemma orb300_ok : OrbitValid orb300 := ⟨by decide, by decide, Path.trans (q300_0.2) (q300_1.2), by decide +kernel⟩
private def q301_0 : { xs : List Point // Path 16436269594119375 (0,3463340630431384,0) xs } := ⟨[(15104255,10321426264214462,1),(183503255,929272210431962,0),(336798000,15203533197659509,0),(385582055,6094956940012337,0),(419261855,4216526129255837,0),(553981055,13139072480349212,1),(673596000,10507456170768259,0),(841995000,8159417657322634,1),(890779055,10791033966903587,0)], checkPathQM_sound (by decide +kernel)⟩
private def q301_1 : { xs : List Point // Path 16436269594119375 (890779055,10791033966903587,0) xs } := ⟨[(1178793000,3463340630431384,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb301 : Orbit := (16436269594119375,3463340630431384,q301_0.1 ++ (q301_1.1))
private lemma orb301_ok : OrbitValid orb301 := ⟨by decide, by decide, Path.trans (q301_0.2) (q301_1.2), by decide +kernel⟩
private def q302_0 : { xs : List Point // Path 16436269594119375 (0,3538412920366169,0) xs } := ⟨[(63072455,1579899902329717,0),(85525655,8937087244459342,0),(112266000,11365207965184919,1),(269438400,15748213190283419,1),(287604455,9406694947148467,0),(354964055,15041987379417967,0),(366190655,10502446253423092,1),(785862000,9017169451739294,0),(871387655,3458330713086217,0),(886901400,9486777154428419,0)], checkPathQM_sound (by decide +kernel)⟩
private def q302_1 : { xs : List Point // Path 16436269594119375 (886901400,9486777154428419,0) xs } := ⟨[(1055300400,4790700127537169,0),(1073466455,3927938415775342,0),(1145113200,14339390082216044,1),(1178793000,3538412920366169,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb302 : Orbit := (16436269594119375,3538412920366169,q302_0.1 ++ (q302_1.1))
private lemma orb302_ok : OrbitValid orb302 := ⟨by decide, by decide, Path.trans (q302_0.2) (q302_1.2), by decide +kernel⟩
private def q303_0 : { xs : List Point // Path 16436269594119375 (0,3950479758298919,0) xs } := ⟨[(66134255,5355323093118967,1),(89812800,13499169712977794,1),(213305400,12246882505806794,0),(280665000,7081197776226419,0),(290666255,13182118137937717,1),(358025855,2381140976087842,0),(381704400,7550805478915544,0),(414158855,12555974534352217,0),(436612055,3476892282362467,1),(538876800,11933810704014044,0),(548878055,7390289804771842,1),(571331255,14747477146901467,0),(605011055,1128853768916842,0),(662369400,10681523496843044,0),(841995000,13342633812081419,1),(954261000,4733159262780794,0)], checkPathQM_sound (by decide +kernel)⟩
private def q303_1 : { xs : List Point // Path 16436269594119375 (954261000,4733159262780794,0) xs } := ⟨[(1132661255,1441925570709592,0),(1178793000,3950479758298919,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb303 : Orbit := (16436269594119375,3950479758298919,q303_0.1 ++ (q303_1.1))
private lemma orb303_ok : OrbitValid orb303 := ⟨by decide, by decide, Path.trans (q303_0.2) (q303_1.2), by decide +kernel⟩
private def q304_0 : { xs : List Point // Path 16436269594119375 (0,5421586189075759,0) xs } := ⟨[(168194255,7537190872776962,0),(370273055,12702875602357337,0),(471312455,7067583170087837,1),(504992255,5189152359331337,1),(505197000,14813740242858259,0),(606031655,15990129521181212,0),(673596000,12465701729412634,0),(707071055,10354837088911712,0),(740750855,8476406278155212,1),(875470055,962683035129212,1),(942829655,13642091007735587,0)], checkPathQM_sound (by decide +kernel)⟩
private def q304_1 : { xs : List Point // Path 16436269594119375 (942829655,13642091007735587,0) xs } := ⟨[(1010394000,7769624702521384,1),(1178793000,5421586189075759,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb304 : Orbit := (16436269594119375,5421586189075759,q304_0.1 ++ (q304_1.1))
private lemma orb304_ok : OrbitValid orb304 := ⟨by decide, by decide, Path.trans (q304_0.2) (q304_1.2), by decide +kernel⟩
private def q305_0 : { xs : List Point // Path 16436269594119375 (0,6869388592623259,0) xs } := ⟨[(186565055,3078701932621712,0),(388643855,8244386662202087,0),(505197000,16261542646405759,0),(523363055,730663419176087,1),(759121655,4017917337999962,1),(841995000,11565465619514509,0),(927520655,11062032878336837,1),(1010394000,9217427106068884,0)], checkPathQM_sound (by decide +kernel)⟩
private def q305_1 : { xs : List Point // Path 16436269594119375 (1010394000,9217427106068884,0) xs } := ⟨[(1178793000,6869388592623259,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb305 : Orbit := (16436269594119375,6869388592623259,q305_0.1 ++ (q305_1.1))
private lemma orb305_ok : OrbitValid orb305 := ⟨by decide, by decide, Path.trans (q305_0.2) (q305_1.2), by decide +kernel⟩
private def q306_0 : { xs : List Point // Path 49308808782358125 (0,138372945774242,0) xs } := ⟨[(303118200,4364842269976367,1),(449879855,7698798394590256,0),(955076855,35875260555937756,1)], checkPathQM_sound (by decide +kernel)⟩
private def q306_1 : { xs : List Point // Path 49308808782358125 (955076855,35875260555937756,1) xs } := ⟨[(1460273855,14742913934927131,1)], checkPathQM_sound (by decide +kernel)⟩
private def q306_2 : { xs : List Point // Path 49308808782358125 (1460273855,14742913934927131,1) xs } := ⟨[(2256546600,15165819431826242,1)], checkPathQM_sound (by decide +kernel)⟩
private def q306_3 : { xs : List Point // Path 49308808782358125 (2256546600,15165819431826242,1) xs } := ⟨[(2593344600,3425626864598117,1),(2728063800,38176596863593367,0),(3266940600,29254050512499992,1)], checkPathQM_sound (by decide +kernel)⟩
private def q306_4 : { xs : List Point // Path 49308808782358125 (3266940600,29254050512499992,1) xs } := ⟨[(3481061855,28831145015600881,1),(3536379000,138372945774242,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb306 : Orbit := (49308808782358125,138372945774242,q306_0.1 ++ (q306_1.1 ++ (q306_2.1 ++ (q306_3.1 ++ (q306_4.1)))))
private lemma orb306_ok : OrbitValid orb306 := ⟨by decide, by decide, Path.trans (q306_0.2) (Path.trans (q306_1.2) (Path.trans (q306_2.2) (Path.trans (q306_3.2) (q306_4.2)))), by decide +kernel⟩
private def q307_0 : { xs : List Point // Path 49308808782358125 (0,307283226188117,0) xs } := ⟨[(15104255,25573589607619006,0),(134719200,35058253225183367,1),(471517200,23318060657955242,0),(943034400,46328838089722367,1)], checkPathQM_sound (by decide +kernel)⟩
private def q307_1 : { xs : List Point // Path 49308808782358125 (943034400,46328838089722367,1) xs } := ⟨[(1530695255,11485358526945256,1),(1818709200,25666099171400867,0)], checkPathQM_sound (by decide +kernel)⟩
private def q307_2 : { xs : List Point // Path 49308808782358125 (1818709200,25666099171400867,0) xs } := ⟨[(2035892255,39661820688292756,0)], checkPathQM_sound (by decide +kernel)⟩
private def q307_3 : { xs : List Point // Path 49308808782358125 (2035892255,39661820688292756,0) xs } := ⟨[(3031182000,42571976468209367,1),(3046286255,46705936228629631,0)], checkPathQM_sound (by decide +kernel)⟩
private def q307_4 : { xs : List Point // Path 49308808782358125 (3046286255,46705936228629631,0) xs } := ⟨[(3536379000,307283226188117,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb307 : Orbit := (49308808782358125,307283226188117,q307_0.1 ++ (q307_1.1 ++ (q307_2.1 ++ (q307_3.1 ++ (q307_4.1)))))
private lemma orb307_ok : OrbitValid orb307 := ⟨by decide, by decide, Path.trans (q307_0.2) (Path.trans (q307_1.2) (Path.trans (q307_2.2) (Path.trans (q307_3.2) (q307_4.2)))), by decide +kernel⟩
private def q308_0 : { xs : List Point // Path 49308808782358125 (0,357399463233992,0) xs } := ⟨[(269438400,20550530678866367,1),(370477800,21959353786933742,1),(446818055,30557370958292131,1),(538876800,40743661894498742,0),(673596000,26185823111135867,0),(952015055,9425024337281506,0)], checkPathQM_sound (by decide +kernel)⟩
private def q308_1 : { xs : List Point // Path 49308808782358125 (952015055,9425024337281506,0) xs } := ⟨[(1279832400,34638761759540117,1),(1457212055,37601486498629006,1),(1818709200,25716215408446742,0),(1962409055,16469139877618381,0)], checkPathQM_sound (by decide +kernel)⟩
private def q308_2 : { xs : List Point // Path 49308808782358125 (1962409055,16469139877618381,0) xs } := ⟨[(2467606055,44645602038965881,1),(2559664800,19611315273488117,1),(2972803055,23513255417955256,1)], checkPathQM_sound (by decide +kernel)⟩
private def q308_3 : { xs : List Point // Path 49308808782358125 (2972803055,23513255417955256,1) xs } := ⟨[(3478000055,2380908796944631,0),(3536379000,357399463233992,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb308 : Orbit := (49308808782358125,357399463233992,q308_0.1 ++ (q308_1.1 ++ (q308_2.1 ++ (q308_3.1))))
private lemma orb308_ok : OrbitValid orb308 := ⟨by decide, by decide, Path.trans (q308_0.2) (Path.trans (q308_1.2) (Path.trans (q308_2.2) (q308_3.2))), by decide +kernel⟩
private def q309_0 : { xs : List Point // Path 49308808782358125 (0,430805877794042,0) xs } := ⟨[(24289655,43786386040814656,0),(269438400,41756283714437042,0),(404157600,13110213850400417,0),(529486655,8565808339130281,0),(538876800,33772952768721917,1),(909354600,41286676011747917,0),(1034683655,22654039419804031,0)], checkPathQM_sound (by decide +kernel)⟩
private def q309_1 : { xs : List Point // Path 49308808782358125 (1034683655,22654039419804031,0) xs } := ⟨[(1414551600,20154329390737292,0),(1481911200,30485698849898042,0),(1515591000,35651383579478417,1),(1539880655,36742270500477781,0),(1616630400,1839628985861417,1),(1650310200,7005313715441792,0),(2045077655,1521692798793406,1),(2054467800,19684721688048167,1)], checkPathQM_sound (by decide +kernel)⟩
private def q309_2 : { xs : List Point // Path 49308808782358125 (2054467800,19684721688048167,1) xs } := ⟨[(2323906200,11701390742333042,1),(2550274655,15609923879467156,1),(2694384000,19215113985359042,1),(3055471655,29698154960140906,0)], checkPathQM_sound (by decide +kernel)⟩
private def q309_3 : { xs : List Point // Path 49308808782358125 (3055471655,29698154960140906,0) xs } := ⟨[(3266940600,8414136823509167,0),(3435339600,34242560471411042,0),(3536379000,430805877794042,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb309 : Orbit := (49308808782358125,430805877794042,q309_0.1 ++ (q309_1.1 ++ (q309_2.1 ++ (q309_3.1))))
private lemma orb309_ok : OrbitValid orb309 := ⟨by decide, by decide, Path.trans (q309_0.2) (Path.trans (q309_1.2) (Path.trans (q309_2.2) (q309_3.2))), by decide +kernel⟩
private def q310_0 : { xs : List Point // Path 49308808782358125 (0,799164812008742,0) xs } := ⟨[(269438400,20992296027641117,1),(397829255,6724316007587131,1),(639916200,42594250351340867,1),(673596000,26627588459910617,1),(903026255,34900778168934631,0)], checkPathQM_sound (by decide +kernel)⟩
private def q310_1 : { xs : List Point // Path 49308808782358125 (903026255,34900778168934631,0) xs } := ⟨[(1408223255,13768431547924006,0),(1913420255,41944893709271506,0)], checkPathQM_sound (by decide +kernel)⟩
private def q310_2 : { xs : List Point // Path 49308808782358125 (1913420255,41944893709271506,0) xs } := ⟨[(2054467800,13008965081925992,0),(2323906200,33202096297558367,0)], checkPathQM_sound (by decide +kernel)⟩
private def q310_3 : { xs : List Point // Path 49308808782358125 (2323906200,33202096297558367,0) xs } := ⟨[(3031182000,43063858054029992,1),(3165901200,28506019270667117,0)], checkPathQM_sound (by decide +kernel)⟩
private def q310_4 : { xs : List Point // Path 49308808782358125 (3165901200,28506019270667117,0) xs } := ⟨[(3429011255,27856662628597756,0),(3536379000,799164812008742,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb310 : Orbit := (49308808782358125,799164812008742,q310_0.1 ++ (q310_1.1 ++ (q310_2.1 ++ (q310_3.1 ++ (q310_4.1)))))
private lemma orb310_ok : OrbitValid orb310 := ⟨by decide, by decide, Path.trans (q310_0.2) (Path.trans (q310_1.2) (Path.trans (q310_2.2) (Path.trans (q310_3.2) (q310_4.2)))), by decide +kernel⟩
private def q311_0 : { xs : List Point // Path 49308808782358125 (0,979212033988367,0) xs } := ⟨[(339655055,24209314265814631,0),(844852055,3076967644804006,1),(943034400,47000766897522617,1)], checkPathQM_sound (by decide +kernel)⟩
private def q311_1 : { xs : List Point // Path 49308808782358125 (943034400,47000766897522617,1) xs } := ⟨[(1350049055,31253429806151506,1),(1515591000,22111558654998992,1),(1818709200,26338027979201117,1)], checkPathQM_sound (by decide +kernel)⟩
private def q311_2 : { xs : List Point // Path 49308808782358125 (1818709200,26338027979201117,1) xs } := ⟨[(2222866800,31973320411470617,1)], checkPathQM_sound (by decide +kernel)⟩
private def q311_3 : { xs : List Point // Path 49308808782358125 (2222866800,31973320411470617,1) xs } := ⟨[(3536379000,979212033988367,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb311 : Orbit := (49308808782358125,979212033988367,q311_0.1 ++ (q311_1.1 ++ (q311_2.1 ++ (q311_3.1))))
private lemma orb311_ok : OrbitValid orb311 := ⟨by decide, by decide, Path.trans (q311_0.2) (Path.trans (q311_1.2) (Path.trans (q311_2.2) (q311_3.2))), by decide +kernel⟩
private def q312_0 : { xs : List Point // Path 49308808782358125 (0,1004358368430167,0) xs } := ⟨[(134719200,21667097286751667,0),(673596000,5700435395321417,1),(887717255,1827958691851531,0),(943034400,47025913231964417,1)], checkPathQM_sound (by decide +kernel)⟩
private def q312_1 : { xs : List Point // Path 49308808782358125 (943034400,47025913231964417,1) xs } := ⟨[(1246152600,44208267015829667,0),(1392914255,15916189772525281,0),(1898111255,30004420853199031,0)], checkPathQM_sound (by decide +kernel)⟩
private def q312_2 : { xs : List Point // Path 49308808782358125 (1898111255,30004420853199031,0) xs } := ⟨[(2403308255,44092651933872781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q312_3 : { xs : List Point // Path 49308808782358125 (2403308255,44092651933872781,0) xs } := ⟨[(3199581000,47965128637342667,1)], checkPathQM_sound (by decide +kernel)⟩
private def q312_4 : { xs : List Point // Path 49308808782358125 (3199581000,47965128637342667,1) xs } := ⟨[(3536379000,1004358368430167,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb312 : Orbit := (49308808782358125,1004358368430167,q312_0.1 ++ (q312_1.1 ++ (q312_2.1 ++ (q312_3.1 ++ (q312_4.1)))))
private lemma orb312_ok : OrbitValid orb312 := ⟨by decide, by decide, Path.trans (q312_0.2) (Path.trans (q312_1.2) (Path.trans (q312_2.2) (Path.trans (q312_3.2) (q312_4.2)))), by decide +kernel⟩
private def q313_0 : { xs : List Point // Path 49308808782358125 (0,1379302067810417,0) xs } := ⟨[(101039400,16876356256551542,1),(168399000,27207725715712292,1),(232492055,11015935483595281,0),(538876800,34721448958738292,0),(737689055,25104166564269031,0),(1010394000,8423417608147292,1)], checkPathQM_sound (by decide +kernel)⟩
private def q313_1 : { xs : List Point // Path 49308808782358125 (1010394000,8423417608147292,1) xs } := ⟨[(1044073800,13589102337727667,1),(1242886055,39192397644942781,0),(1818709200,33782233553360042,0)], checkPathQM_sound (by decide +kernel)⟩
private def q313_2 : { xs : List Point // Path 49308808782358125 (1818709200,33782233553360042,0) xs } := ⟨[(3132221400,38008702877562167,1)], checkPathQM_sound (by decide +kernel)⟩
private def q313_3 : { xs : List Point // Path 49308808782358125 (3132221400,38008702877562167,1) xs } := ⟨[(3263674055,46236513185279656,1),(3536379000,1379302067810417,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb313 : Orbit := (49308808782358125,1379302067810417,q313_0.1 ++ (q313_1.1 ++ (q313_2.1 ++ (q313_3.1))))
private lemma orb313_ok : OrbitValid orb313 := ⟨by decide, by decide, Path.trans (q313_0.2) (Path.trans (q313_1.2) (Path.trans (q313_2.2) (q313_3.2))), by decide +kernel⟩
private def q314_0 : { xs : List Point // Path 49308808782358125 (0,1528634484565367,0) xs } := ⟨[(33679800,34870781375493242,1),(57969455,3550287661348381,0),(134719200,36279604483560617,1),(168399000,20312942592130367,0),(563166455,31726749822695881,0),(572556600,25948235024399867,0),(841995000,46141366240032242,1)], checkPathQM_sound (by decide +kernel)⟩
private def q314_1 : { xs : List Point // Path 49308808782358125 (841995000,46141366240032242,1) xs } := ⟨[(1068363455,10594403201685256,1),(1212472800,18434511781373867,0),(1573560455,38770865363032756,1),(1785029400,42854112321208367,0)], checkPathQM_sound (by decide +kernel)⟩
private def q314_2 : { xs : List Point // Path 49308808782358125 (1785029400,42854112321208367,0) xs } := ⟨[(1953428400,12329611646415242,1),(2054467800,13738434754482617,0),(2078757455,17638518742022131,0),(2323906200,33931565970114992,0),(2458625400,19373727186752117,1),(2583954455,45814980903369631,1),(2593344600,4815888403389242,0)], checkPathQM_sound (by decide +kernel)⟩
private def q314_3 : { xs : List Point // Path 49308808782358125 (2593344600,4815888403389242,0) xs } := ⟨[(2963822400,26417842727088992,0),(3089151455,24682634282359006,1),(3469019400,33461958267425867,1),(3536379000,1528634484565367,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb314 : Orbit := (49308808782358125,1528634484565367,q314_0.1 ++ (q314_1.1 ++ (q314_2.1 ++ (q314_3.1))))
private lemma orb314_ok : OrbitValid orb314 := ⟨by decide, by decide, Path.trans (q314_0.2) (Path.trans (q314_1.2) (Path.trans (q314_2.2) (q314_3.2))), by decide +kernel⟩
private def q315_0 : { xs : List Point // Path 49308808782358125 (0,2144038721991917,0) xs } := ⟨[(404157600,14823446694598292,1)], checkPathQM_sound (by decide +kernel)⟩
private def q315_1 : { xs : List Point // Path 49308808782358125 (404157600,14823446694598292,1) xs } := ⟨[(1717669800,19049916018800417,1)], checkPathQM_sound (by decide +kernel)⟩
private def q315_2 : { xs : List Point // Path 49308808782358125 (1717669800,19049916018800417,1) xs } := ⟨[(2057324855,26022964243443406,1),(2562521855,40111195324117156,1),(2660704200,15762662099976542,0)], checkPathQM_sound (by decide +kernel)⟩
private def q315_3 : { xs : List Point // Path 49308808782358125 (2660704200,15762662099976542,0) xs } := ⟨[(3067718855,4890617622432781,0),(3233260800,4961684938126667,1),(3536379000,2144038721991917,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb315 : Orbit := (49308808782358125,2144038721991917,q315_0.1 ++ (q315_1.1 ++ (q315_2.1 ++ (q315_3.1))))
private lemma orb315_ok : OrbitValid orb315 := ⟨by decide, by decide, Path.trans (q315_0.2) (Path.trans (q315_1.2) (Path.trans (q315_2.2) (q315_3.2))), by decide +kernel⟩
private def q316_0 : { xs : List Point // Path 49308808782358125 (0,3131514207488417,0) xs } := ⟨[(101039400,18628568396229542,0),(235758600,39291307314551042,1),(391705655,45930247292221531,0),(606236400,46805030557577042,1)], checkPathQM_sound (by decide +kernel)⟩
private def q316_1 : { xs : List Point // Path 49308808782358125 (606236400,46805030557577042,1) xs } := ⟨[(1077753600,20506999206986042,0),(1402099655,24797900671210906,0)], checkPathQM_sound (by decide +kernel)⟩
private def q316_2 : { xs : List Point // Path 49308808782358125 (1402099655,24797900671210906,0) xs } := ⟨[(1683990000,14871706774716542,0),(1907296655,38886131751884656,1),(1953428400,6888375829001417,1),(2412493655,3665554050200281,1)], checkPathQM_sound (by decide +kernel)⟩
private def q316_3 : { xs : List Point // Path 49308808782358125 (2412493655,3665554050200281,1) xs } := ⟨[(2525985000,45396207449509667,1),(2917690655,17753785130874031,1),(3422887655,31842016211547781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q316_4 : { xs : List Point // Path 49308808782358125 (3422887655,31842016211547781,0) xs } := ⟨[(3469019400,42108953530685792,0),(3536379000,3131514207488417,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb316 : Orbit := (49308808782358125,3131514207488417,q316_0.1 ++ (q316_1.1 ++ (q316_2.1 ++ (q316_3.1 ++ (q316_4.1)))))
private lemma orb316_ok : OrbitValid orb316 := ⟨by decide, by decide, Path.trans (q316_0.2) (Path.trans (q316_1.2) (Path.trans (q316_2.2) (Path.trans (q316_3.2) (q316_4.2)))), by decide +kernel⟩
private def q317_0 : { xs : List Point // Path 49308808782358125 (0,3671655873427292,0) xs } := ⟨[(33679800,8837340603007667,0),(263110055,2134224584909656,0),(768307055,16222455665583406,1)], checkPathQM_sound (by decide +kernel)⟩
private def q317_1 : { xs : List Point // Path 49308808782358125 (768307055,16222455665583406,1) xs } := ⟨[(1273504055,30310686746257156,1),(1414551600,23395179386370542,1),(1683990000,15411848440655417,1)], checkPathQM_sound (by decide +kernel)⟩
private def q317_2 : { xs : List Point // Path 49308808782358125 (1683990000,15411848440655417,1) xs } := ⟨[(2391265800,25273610197127042,1),(2525985000,45936349115448542,1)], checkPathQM_sound (by decide +kernel)⟩
private def q317_3 : { xs : List Point // Path 49308808782358125 (2525985000,45936349115448542,1) xs } := ⟨[(2789095055,23266571205920281,0),(2896462800,4141263576116417,1),(3165901200,45466741412759417,0),(3294292055,37354802286594031,0),(3536379000,3671655873427292,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb317 : Orbit := (49308808782358125,3671655873427292,q317_0.1 ++ (q317_1.1 ++ (q317_2.1 ++ (q317_3.1))))
private lemma orb317_ok : OrbitValid orb317 := ⟨by decide, by decide, Path.trans (q317_0.2) (Path.trans (q317_1.2) (Path.trans (q317_2.2) (q317_3.2))), by decide +kernel⟩
private def q318_0 : { xs : List Point // Path 49308808782358125 (0,4912408563625742,0) xs } := ⟨[(101039400,6321231671693117,0),(235758600,41072201670688367,1),(391705655,24264998973643381,1),(606236400,13365347212029992,1)], checkPathQM_sound (by decide +kernel)⟩
private def q318_1 : { xs : List Point // Path 49308808782358125 (606236400,13365347212029992,1) xs } := ⟨[(1077753600,36376124643797117,1),(1402099655,31309114513980256,1)], checkPathQM_sound (by decide +kernel)⟩
private def q318_2 : { xs : List Point // Path 49308808782358125 (1402099655,31309114513980256,1) xs } := ⟨[(1683990000,44829063292201367,1),(1907296655,10176767892969631,0),(1953428400,15713385725475617,1),(2412493655,38353230054317131,1)], checkPathQM_sound (by decide +kernel)⟩
private def q318_3 : { xs : List Point // Path 49308808782358125 (2412493655,38353230054317131,1) xs } := ⟨[(2525985000,40132986265310117,0),(2917690655,17220883433306506,1),(3422887655,45397345594654006,1)], checkPathQM_sound (by decide +kernel)⟩
private def q318_4 : { xs : List Point // Path 49308808782358125 (3422887655,45397345594654006,1) xs } := ⟨[(3469019400,36845732346486242,1),(3536379000,4912408563625742,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb318 : Orbit := (49308808782358125,4912408563625742,q318_0.1 ++ (q318_1.1 ++ (q318_2.1 ++ (q318_3.1 ++ (q318_4.1)))))
private lemma orb318_ok : OrbitValid orb318 := ⟨by decide, by decide, Path.trans (q318_0.2) (Path.trans (q318_1.2) (Path.trans (q318_2.2) (Path.trans (q318_3.2) (q318_4.2)))), by decide +kernel⟩
private def q319_0 : { xs : List Point // Path 49308808782358125 (0,5342197108289792,0) xs } := ⟨[(354964055,48992906222802781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q319_1 : { xs : List Point // Path 49308808782358125 (354964055,48992906222802781,0) xs } := ⟨[(1448231400,30231405350813417,0)], checkPathQM_sound (by decide +kernel)⟩
private def q319_2 : { xs : List Point // Path 49308808782358125 (1448231400,30231405350813417,0) xs } := ⟨[(1870555055,41948790682465906,0),(2121827400,34927482377704667,1),(2357586000,21778466702409167,1),(2375752055,6728212980781531,0)], checkPathQM_sound (by decide +kernel)⟩
private def q319_3 : { xs : List Point // Path 49308808782358125 (2375752055,6728212980781531,0) xs } := ⟨[(2525985000,47606890350311042,0),(2627024400,13795135756694042,0),(2660704200,18960820486274417,1),(2880949055,20816444061455281,0)], checkPathQM_sound (by decide +kernel)⟩
private def q319_4 : { xs : List Point // Path 49308808782358125 (2880949055,20816444061455281,0) xs } := ⟨[(3536379000,5342197108289792,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb319 : Orbit := (49308808782358125,5342197108289792,q319_0.1 ++ (q319_1.1 ++ (q319_2.1 ++ (q319_3.1 ++ (q319_4.1)))))
private lemma orb319_ok : OrbitValid orb319 := ⟨by decide, by decide, Path.trans (q319_0.2) (Path.trans (q319_1.2) (Path.trans (q319_2.2) (Path.trans (q319_3.2) (q319_4.2)))), by decide +kernel⟩
private def q320_0 : { xs : List Point // Path 49308808782358125 (0,7874835020115242,0) xs } := ⟨[(33475055,33285921641900881,0),(168399000,26659143127680242,0),(538672055,12153575020890256,1),(808315200,19145419884654242,1)], checkPathQM_sound (by decide +kernel)⟩
private def q320_1 : { xs : List Point // Path 49308808782358125 (808315200,19145419884654242,1) xs } := ⟨[(1043869055,40330037182237756,0),(1111433400,23371889208856367,1),(1549066055,19197690561227131,1)], checkPathQM_sound (by decide +kernel)⟩
private def q320_2 : { xs : List Point // Path 49308808782358125 (1549066055,19197690561227131,1) xs } := ⟨[(2121827400,37460120289530117,0),(2391265800,8344442722804367,1)], checkPathQM_sound (by decide +kernel)⟩
private def q320_3 : { xs : List Point // Path 49308808782358125 (2391265800,8344442722804367,1) xs } := ⟨[(2593344600,11162088938939117,1),(2862783000,31355220154571492,1),(3401659800,22432673803478117,1)], checkPathQM_sound (by decide +kernel)⟩
private def q320_4 : { xs : List Point // Path 49308808782358125 (3401659800,22432673803478117,1) xs } := ⟨[(3536379000,7874835020115242,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb320 : Orbit := (49308808782358125,7874835020115242,q320_0.1 ++ (q320_1.1 ++ (q320_2.1 ++ (q320_3.1 ++ (q320_4.1)))))
private lemma orb320_ok : OrbitValid orb320 := ⟨by decide, by decide, Path.trans (q320_0.2) (Path.trans (q320_1.2) (Path.trans (q320_2.2) (Path.trans (q320_3.2) (q320_4.2)))), by decide +kernel⟩
private def q321_0 : { xs : List Point // Path 49308808782358125 (0,8784351914651492,0) xs } := ⟨[(140638055,20032961178658381,0),(269438400,28977483130283867,1),(336798000,46352968129781492,0),(645835055,48209423340005881,1),(875674800,37430421778688117,1)], checkPathQM_sound (by decide +kernel)⟩
private def q321_1 : { xs : List Point // Path 49308808782358125 (875674800,37430421778688117,1) xs } := ⟨[(1151032055,27077076718995256,0),(1656229055,5944730097984631,1)], checkPathQM_sound (by decide +kernel)⟩
private def q321_2 : { xs : List Point // Path 49308808782358125 (1656229055,5944730097984631,1) xs } := ⟨[(2155507200,22402975292636117,1),(2161426055,34121192259332131,0),(2492305200,10662782725407992,1),(2666623055,12988845638321506,1)], checkPathQM_sound (by decide +kernel)⟩
private def q321_3 : { xs : List Point // Path 49308808782358125 (2666623055,12988845638321506,1) xs } := ⟨[(3502699200,24751013806081742,1),(3536379000,8784351914651492,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb321 : Orbit := (49308808782358125,8784351914651492,q321_0.1 ++ (q321_1.1 ++ (q321_2.1 ++ (q321_3.1))))
private lemma orb321_ok : OrbitValid orb321 := ⟨by decide, by decide, Path.trans (q321_0.2) (Path.trans (q321_1.2) (Path.trans (q321_2.2) (q321_3.2))), by decide +kernel⟩
private def q322_0 : { xs : List Point // Path 49308808782358125 (0,9684588024549617,0) xs } := ⟨[(354964055,17722045803765256,1)], checkPathQM_sound (by decide +kernel)⟩
private def q322_1 : { xs : List Point // Path 49308808782358125 (354964055,17722045803765256,1) xs } := ⟨[(1448231400,13441449646062617,0)], checkPathQM_sound (by decide +kernel)⟩
private def q322_2 : { xs : List Point // Path 49308808782358125 (1448231400,13441449646062617,0) xs } := ⟨[(1870555055,3633814723091506,1),(2121827400,39269873293964492,0),(2357586000,26120857618668992,0),(2375752055,31810276884439006,1)], checkPathQM_sound (by decide +kernel)⟩
private def q322_3 : { xs : List Point // Path 49308808782358125 (2375752055,31810276884439006,1) xs } := ⟨[(2525985000,44905165726233992,0),(2627024400,46313988834301367,1),(2660704200,30347326942871117,0),(2880949055,10677930263428381,0)], checkPathQM_sound (by decide +kernel)⟩
private def q322_4 : { xs : List Point // Path 49308808782358125 (2880949055,10677930263428381,0) xs } := ⟨[(3536379000,9684588024549617,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb322 : Orbit := (49308808782358125,9684588024549617,q322_0.1 ++ (q322_1.1 ++ (q322_2.1 ++ (q322_3.1 ++ (q322_4.1)))))
private lemma orb322_ok : OrbitValid orb322 := ⟨by decide, by decide, Path.trans (q322_0.2) (Path.trans (q322_1.2) (Path.trans (q322_2.2) (Path.trans (q322_3.2) (q322_4.2)))), by decide +kernel⟩
private def q323_0 : { xs : List Point // Path 49308808782358125 (0,9765419066820167,0) xs } := ⟨[(202078800,40759527444302417,0),(471517200,32776196498587292,0),(1010394000,16809534607157042,0)], checkPathQM_sound (by decide +kernel)⟩
private def q323_1 : { xs : List Point // Path 49308808782358125 (1010394000,16809534607157042,0) xs } := ⟨[(1145113200,37472273525478542,0),(1178588255,16528721558641531,1),(1313512200,13991888391022292,1),(1683785255,30616952639315281,1),(1953428400,13522280688333167,0)], checkPathQM_sound (by decide +kernel)⟩
private def q323_2 : { xs : List Point // Path 49308808782358125 (1953428400,13522280688333167,0) xs } := ⟨[(2188982255,44705183719989031,1),(2256546600,10704634472198417,1),(2694179255,9484606018304656,1)], checkPathQM_sound (by decide +kernel)⟩
private def q323_3 : { xs : List Point // Path 49308808782358125 (2694179255,9484606018304656,1) xs } := ⟨[(3266940600,17748750012535292,1),(3536379000,9765419066820167,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb323 : Orbit := (49308808782358125,9765419066820167,q323_0.1 ++ (q323_1.1 ++ (q323_2.1 ++ (q323_3.1))))
private lemma orb323_ok : OrbitValid orb323 := ⟨by decide, by decide, Path.trans (q323_0.2) (Path.trans (q323_1.2) (Path.trans (q323_2.2) (q323_3.2))), by decide +kernel⟩
private def q324_0 : { xs : List Point // Path 49308808782358125 (0,13689334811819417,0) xs } := ⟨[(143699855,20203912275339031,1),(648896855,34292143356012781,0),(740955600,28716781297871417,1)], checkPathQM_sound (by decide +kernel)⟩
private def q324_1 : { xs : List Point // Path 49308808782358125 (740955600,28716781297871417,1) xs } := ⟨[(1154093855,48380374436686531,0),(1659290855,13159796735002156,1),(1717669800,30595212108627917,0)], checkPathQM_sound (by decide +kernel)⟩
private def q324_2 : { xs : List Point // Path 49308808782358125 (1717669800,30595212108627917,0) xs } := ⟨[(1987108200,22611881162912792,0),(2088147600,38108935351653917,0),(2164487855,27248027815675906,1),(2256546600,14628550217197667,0),(2391265800,35291289135519167,0),(2669684855,41336258896349656,0)], checkPathQM_sound (by decide +kernel)⟩
private def q324_3 : { xs : List Point // Path 49308808782358125 (2669684855,41336258896349656,0) xs } := ⟨[(2997502200,29655996703249667,1),(3174881855,6115681194665281,0),(3536379000,13689334811819417,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb324 : Orbit := (49308808782358125,13689334811819417,q324_0.1 ++ (q324_1.1 ++ (q324_2.1 ++ (q324_3.1))))
private lemma orb324_ok : OrbitValid orb324 := ⟨by decide, by decide, Path.trans (q324_0.2) (Path.trans (q324_1.2) (Path.trans (q324_2.2) (q324_3.2))), by decide +kernel⟩
private def q325_0 : { xs : List Point // Path 49308808782358125 (0,14066134668127292,0) xs } := ⟨[(336798000,16414173181572917,1),(808315200,39424950613340042,1)], checkPathQM_sound (by decide +kernel)⟩
private def q325_1 : { xs : List Point // Path 49308808782358125 (808315200,39424950613340042,1) xs } := ⟨[(1395976055,38273599965768406,1),(1683990000,25806327235355417,1)], checkPathQM_sound (by decide +kernel)⟩
private def q325_2 : { xs : List Point // Path 49308808782358125 (1683990000,25806327235355417,1) xs } := ⟨[(1901173055,3053022264084031,1)], checkPathQM_sound (by decide +kernel)⟩
private def q325_3 : { xs : List Point // Path 49308808782358125 (1901173055,3053022264084031,1) xs } := ⟨[(2896462800,14535742370816417,1),(2911567055,31229484425431531,0)], checkPathQM_sound (by decide +kernel)⟩
private def q325_4 : { xs : List Point // Path 49308808782358125 (2911567055,31229484425431531,0) xs } := ⟨[(3401659800,42712204532163917,0),(3416764055,45317715506105281,0),(3536379000,14066134668127292,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb325 : Orbit := (49308808782358125,14066134668127292,q325_0.1 ++ (q325_1.1 ++ (q325_2.1 ++ (q325_3.1 ++ (q325_4.1)))))
private lemma orb325_ok : OrbitValid orb325 := ⟨by decide, by decide, Path.trans (q325_0.2) (Path.trans (q325_1.2) (Path.trans (q325_2.2) (Path.trans (q325_3.2) (q325_4.2)))), by decide +kernel⟩
private def q326_0 : { xs : List Point // Path 49308808782358125 (0,14729622553834367,0) xs } := ⟨[(198812255,46343985627742756,1),(471517200,37740399985601492,0),(505197000,21773738094171242,0),(704009255,25211639006732131,1)], checkPathQM_sound (by decide +kernel)⟩
private def q326_1 : { xs : List Point // Path 49308808782358125 (704009255,25211639006732131,1) xs } := ⟨[(1279832400,49010984850140492,0)], checkPathQM_sound (by decide +kernel)⟩
private def q326_2 : { xs : List Point // Path 49308808782358125 (1279832400,49010984850140492,0) xs } := ⟨[(2593344600,18016876472658242,1)], checkPathQM_sound (by decide +kernel)⟩
private def q326_3 : { xs : List Point // Path 49308808782358125 (2593344600,18016876472658242,1) xs } := ⟨[(2724797255,39299870087405881,0),(2997502200,23652168904927742,0),(3098541600,25060992012995117,1),(3165901200,42436477012492742,1),(3229994255,18167523466395256,0),(3536379000,14729622553834367,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb326 : Orbit := (49308808782358125,14729622553834367,q326_0.1 ++ (q326_1.1 ++ (q326_2.1 ++ (q326_3.1))))
private lemma orb326_ok : OrbitValid orb326 := ⟨by decide, by decide, Path.trans (q326_0.2) (Path.trans (q326_1.2) (Path.trans (q326_2.2) (q326_3.2))), by decide +kernel⟩
private def q327_0 : { xs : List Point // Path 49308808782358125 (0,14858713676223167,0) xs } := ⟨[(5918855,19285114596164656,1),(336798000,17206752189668792,0),(511115855,33373345676838406,1)], checkPathQM_sound (by decide +kernel)⟩
private def q327_1 : { xs : List Point // Path 49308808782358125 (511115855,33373345676838406,1) xs } := ⟨[(1347192000,24250867730005667,0),(1380871800,29416552459586042,1),(1521509855,12240999055827781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q327_2 : { xs : List Point // Path 49308808782358125 (1521509855,12240999055827781,0) xs } := ⟨[(1650310200,21433221513870917,0),(1717669800,31764590973031667,1),(2026706855,26329230136501531,1),(2256546600,15797929081601417,1),(2531903855,40417461217175281,1)], checkPathQM_sound (by decide +kernel)⟩
private def q327_3 : { xs : List Point // Path 49308808782358125 (2531903855,40417461217175281,1) xs } := ⟨[(3037100855,5196883515490906,1),(3536379000,14858713676223167,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb327 : Orbit := (49308808782358125,14858713676223167,q327_0.1 ++ (q327_1.1 ++ (q327_2.1 ++ (q327_3.1))))
private lemma orb327_ok : OrbitValid orb327 := ⟨by decide, by decide, Path.trans (q327_0.2) (Path.trans (q327_1.2) (Path.trans (q327_2.2) (q327_3.2))), by decide +kernel⟩
private def q328_0 : { xs : List Point // Path 147926426347074375 (0,1,0) xs } := ⟨[(76340255,10667495577626843,1),(125329055,83488244162210843,0),(174317855,79129987696147343,0),(198812255,121971945742659968,0),(253924655,23810942782139468,1),(339655055,86931415262955218,1),(413138255,48236111792756843,1),(651958655,113815992202675718,0),(976509455,133179421271659718,1)], checkPathQM_sound (by decide +kernel)⟩
private def q328_1 : { xs : List Point // Path 147926426347074375 (976509455,133179421271659718,1) xs } := ⟨[(1141846655,108822930067364468,1),(1239824255,48653747101472468,0),(1264318655,136516791427529468,1),(1386790655,125621150262370718,1),(1448026655,126604913434011968,0),(1460273855,144810100580157968,0),(1539880655,63764720649267593,1),(1729712255,56523852474602468,0),(1901173055,124880543648248343,1),(1944038255,79261774838008718,1)], checkPathQM_sound (by decide +kernel)⟩
private def q328_2 : { xs : List Point // Path 147926426347074375 (1944038255,79261774838008718,1) xs } := ⟨[(2103251855,58665857569081718,1),(2176735055,675802836221468,1),(2195105855,8688832292778593,1),(2244094655,126530667156906968,1),(2403308255,131661084904862468,1),(2562521855,98202000127494218,1),(2574769055,52091349731433968,0),(2703364655,37435134630906968,1),(2746229855,94721705888197343,0)], checkPathQM_sound (by decide +kernel)⟩
private def q328_3 : { xs : List Point // Path 147926426347074375 (2746229855,94721705888197343,0) xs } := ⟨[(2985050255,31669911213703718,0),(3046286255,45516841893786218,1),(3321848255,69238527428833718,0),(3425949455,37466689298676593,0),(3554545055,125715814265679593,1),(3677017055,114820173100520843,0),(3750500255,134009123418308093,0),(3768871055,135590569120644593,1)], checkPathQM_sound (by decide +kernel)⟩
private def q328_4 : { xs : List Point // Path 147926426347074375 (3768871055,135590569120644593,1) xs } := ⟨[(3830107055,52963743487417718,0),(3860725055,40592457564797093,1),(3891343055,15358004133735218,0),(3928084655,18520895538408218,1),(4032185855,134675483755325468,0),(4105669055,25232758988700218,0),(4166905055,90532359702547718,1),(4332242255,34017949727149343,0),(4350613055,42030979183706468,0),(4454714255,55280227333093718,1),(4571062655,106029413891288843,1),(4675163855,106415494532234843,0),(4724152655,114920405574612593,0),(4773141455,39814727812122218,0)], checkPathQM_sound (by decide +kernel)⟩
private def q328_5 : { xs : List Point // Path 147926426347074375 (4773141455,39814727812122218,0) xs } := ⟨[(4809883055,62272370479457093,1),(4993591055,26634157469057093,1),(5177299055,55311782000863343,1),(5269153055,56787426758325218,1),(5416119455,11554738589031593,0),(5759041055,45362780868793343,0),(5789659055,65149413717275843,0)], checkPathQM_sound (by decide +kernel)⟩
private def q328_6 : { xs : List Point // Path 147926426347074375 (5789659055,65149413717275843,0) xs } := ⟨[(5912131055,92843275077440843,1),(5948872655,96006166482113843,0),(5954996255,130835095072069343,1),(5979490655,70771713051051968,1),(5991737855,146861153985183593,0),(6187693055,20091204299178968,0),(6199940255,89749061479089968,0),(6230558255,38788273031145593,1),(6261176255,58574905879628093,1),(6322412255,123874506593475593,1),(6340783055,28982195982502718,0),(6469378655,1462813373534468,1),(6499996655,98428451272664468,0),(6573479855,53301564048245468,1)], checkPathQM_sound (by decide +kernel)⟩
private def q328_7 : { xs : List Point // Path 147926426347074375 (6573479855,53301564048245468,1) xs } := ⟨[(6830671055,139757641423162718,1),(6842918255,112941742289764343,1),(6928648655,73156874703050093,0),(6965390255,95614517370384968,0),(7063367855,29013750650272343,1),(7106233055,47710819382238968,0),(7149098255,59976304359984968,0),(7198087055,132797052944568968,1),(7204210655,45425890204332593,1),(7216457855,37904742333596093,1),(7247075855,128438796478505468,1),(7308311855,129422559650146718,1),(7326682655,73119751564497593,0),(7412413055,136240224045313343,0),(7443031055,85279435597368968,0),(7485896255,97544920575114968,0)], checkPathQM_sound (by decide +kernel)⟩
private def q328_8 : { xs : List Point // Path 147926426347074375 (7485896255,97544920575114968,0) xs } := ⟨[(7724716655,15198374637959468,1),(8251346255,116273543974851218,0),(8330953055,112407169094608343,1)], checkPathQM_sound (by decide +kernel)⟩
private def q328_9 : { xs : List Point // Path 147926426347074375 (8330953055,112407169094608343,1) xs } := ⟨[(8533031855,46192483015441718,0),(8612638655,113073529431625718,1),(8802470255,105832661256960593,1),(9108650255,130046228377828718,0),(9249493055,49984611618579593,0)], checkPathQM_sound (by decide +kernel)⟩
private def q328_10 : { xs : List Point // Path 147926426347074375 (9249493055,49984611618579593,0) xs } := ⟨[(9635279855,147510808909852343,0),(9776122655,86743943413265093,1),(9818987855,144030514670555468,1),(10057808255,80978719996061843,1),(10119044255,94825650676144343,0),(10161909455,49206881865904718,0),(10198651055,71664524533239593,0)], checkPathQM_sound (by decide +kernel)⟩
private def q328_11 : { xs : List Point // Path 147926426347074375 (10198651055,71664524533239593,0) xs } := ⟨[(10394606255,118547336211191843,0),(10443595055,30578490940260218,0),(10465027655,23848065920691968,1),(10498707455,86775498081034718,0),(10501769255,46305708588026843,0),(10563005255,137331644318756843,0),(10599746855,127631368214988593,0),(10609137000,1,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb328 : Orbit := (147926426347074375,1,q328_0.1 ++ (q328_1.1 ++ (q328_2.1 ++ (q328_3.1 ++ (q328_4.1 ++ (q328_5.1 ++ (q328_6.1 ++ (q328_7.1 ++ (q328_8.1 ++ (q328_9.1 ++ (q328_10.1 ++ (q328_11.1))))))))))))
private lemma orb328_ok : OrbitValid orb328 := ⟨by decide, by decide, Path.trans (q328_0.2) (Path.trans (q328_1.2) (Path.trans (q328_2.2) (Path.trans (q328_3.2) (Path.trans (q328_4.2) (Path.trans (q328_5.2) (Path.trans (q328_6.2) (Path.trans (q328_7.2) (Path.trans (q328_8.2) (Path.trans (q328_9.2) (Path.trans (q328_10.2) (q328_11.2))))))))))), by decide +kernel⟩
private def q329_0 : { xs : List Point // Path 147926426347074375 (0,763715584932056,0) xs } := ⟨[(67359600,120983287473348056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q329_1 : { xs : List Point // Path 147926426347074375 (67359600,120983287473348056,0) xs } := ⟨[(2498224055,9757033614942583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q329_2 : { xs : List Point // Path 147926426347074375 (2498224055,9757033614942583,1) xs } := ⟨[(2761743600,48194093556533681,1),(3165901200,29879393151657806,0)], checkPathQM_sound (by decide +kernel)⟩
private def q329_3 : { xs : List Point // Path 147926426347074375 (3165901200,29879393151657806,0) xs } := ⟨[(3744376655,86303089153269958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q329_4 : { xs : List Point // Path 147926426347074375 (3744376655,86303089153269958,0) xs } := ⟨[(5759245800,72613694096368181,0)], checkPathQM_sound (by decide +kernel)⟩
private def q329_5 : { xs : List Point // Path 147926426347074375 (5759245800,72613694096368181,0) xs } := ⟨[(5860285200,105016625581917806,1)], checkPathQM_sound (by decide +kernel)⟩
private def q329_6 : { xs : List Point // Path 147926426347074375 (5860285200,105016625581917806,1) xs } := ⟨[(6842918255,40751141992424833,0),(6870679200,133193087743265306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q329_7 : { xs : List Point // Path 147926426347074375 (6870679200,133193087743265306,0) xs } := ⟨[(7112356655,133263859422182458,0),(7146036455,15392326047212083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q329_8 : { xs : List Point // Path 147926426347074375 (7146036455,15392326047212083,0) xs } := ⟨[(9065785055,101330535639321958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q329_9 : { xs : List Point // Path 147926426347074375 (9065785055,101330535639321958,0) xs } := ⟨[(9396664200,55707816799559681,0),(9570982055,108374651179658833,0),(9739381055,110722689693104458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q329_10 : { xs : List Point // Path 147926426347074375 (9739381055,110722689693104458,1) xs } := ⟨[(10609137000,763715584932056,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb329 : Orbit := (147926426347074375,763715584932056,q329_0.1 ++ (q329_1.1 ++ (q329_2.1 ++ (q329_3.1 ++ (q329_4.1 ++ (q329_5.1 ++ (q329_6.1 ++ (q329_7.1 ++ (q329_8.1 ++ (q329_9.1 ++ (q329_10.1)))))))))))
private lemma orb329_ok : OrbitValid orb329 := ⟨by decide, by decide, Path.trans (q329_0.2) (Path.trans (q329_1.2) (Path.trans (q329_2.2) (Path.trans (q329_3.2) (Path.trans (q329_4.2) (Path.trans (q329_5.2) (Path.trans (q329_6.2) (Path.trans (q329_7.2) (Path.trans (q329_8.2) (Path.trans (q329_9.2) (q329_10.2)))))))))), by decide +kernel⟩
private def q330_0 : { xs : List Point // Path 147926426347074375 (0,1942375233973931,0) xs } := ⟨[(1077753600,2411982936663056,1)], checkPathQM_sound (by decide +kernel)⟩
private def q330_1 : { xs : List Point // Path 147926426347074375 (1077753600,2411982936663056,1) xs } := ⟨[(2978926655,37337669402522458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q330_2 : { xs : List Point // Path 147926426347074375 (2978926655,37337669402522458,0) xs } := ⟨[(3536379000,100559992798690181,0),(3772137600,77549215366923056,0),(3940536600,82245292393814306,1),(4007896200,54538437935155931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q330_3 : { xs : List Point // Path 147926426347074375 (4007896200,54538437935155931,1) xs } := ⟨[(5067074255,125623917508077958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q330_4 : { xs : List Point // Path 147926426347074375 (5067074255,125623917508077958,1) xs } := ⟨[(6111148055,21840615213781333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q330_5 : { xs : List Point // Path 147926426347074375 (6111148055,21840615213781333,1) xs } := ⟨[(6346906655,84298439671434958,0),(6567561000,37162952935658306,1),(6582665255,146756264129088583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q330_6 : { xs : List Point // Path 147926426347074375 (6582665255,146756264129088583,0) xs } := ⟨[(9209689655,124215094400010583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q330_7 : { xs : List Point // Path 147926426347074375 (9209689655,124215094400010583,1) xs } := ⟨[(10119044255,48138646564372333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q330_8 : { xs : List Point // Path 147926426347074375 (10119044255,48138646564372333,1) xs } := ⟨[(10609137000,1942375233973931,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb330 : Orbit := (147926426347074375,1942375233973931,q330_0.1 ++ (q330_1.1 ++ (q330_2.1 ++ (q330_3.1 ++ (q330_4.1 ++ (q330_5.1 ++ (q330_6.1 ++ (q330_7.1 ++ (q330_8.1)))))))))
private lemma orb330_ok : OrbitValid orb330 := ⟨by decide, by decide, Path.trans (q330_0.2) (Path.trans (q330_1.2) (Path.trans (q330_2.2) (Path.trans (q330_3.2) (Path.trans (q330_4.2) (Path.trans (q330_5.2) (Path.trans (q330_6.2) (Path.trans (q330_7.2) (q330_8.2)))))))), by decide +kernel⟩
private def q331_0 : { xs : List Point // Path 147926426347074375 (0,1956668393357768,0) xs } := ⟨[(535610255,134048411146870174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_1 : { xs : List Point // Path 147926426347074375 (535610255,134048411146870174,0) xs } := ⟨[(1343925455,43883732230558174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_2 : { xs : List Point // Path 147926426347074375 (1343925455,43883732230558174,0) xs } := ⟨[(2051201255,112916064525859549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q331_3 : { xs : List Point // Path 147926426347074375 (2051201255,112916064525859549,1) xs } := ⟨[(2391265800,109496832309167393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_4 : { xs : List Point // Path 147926426347074375 (2391265800,109496832309167393,0) xs } := ⟨[(4142615400,113253693930680393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_5 : { xs : List Point // Path 147926426347074375 (4142615400,113253693930680393,0) xs } := ⟨[(4479413400,136734079065136643,1)], checkPathQM_sound (by decide +kernel)⟩
private def q331_6 : { xs : List Point // Path 147926426347074375 (4479413400,136734079065136643,1) xs } := ⟨[(5456127600,116071340146815143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_7 : { xs : List Point // Path 147926426347074375 (5456127600,116071340146815143,0) xs } := ⟨[(5991737855,117142533850061674,0),(6163403400,106209578390343518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_8 : { xs : List Point // Path 147926426347074375 (6163403400,106209578390343518,0) xs } := ⟨[(6938038800,130629178930178018,0),(7136851055,38718047500977799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_9 : { xs : List Point // Path 147926426347074375 (7136851055,38718047500977799,0) xs } := ⟨[(7911486455,50927847770895049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q331_10 : { xs : List Point // Path 147926426347074375 (7911486455,50927847770895049,1) xs } := ⟨[(8585082455,74408232905351299,1),(8652442055,17585700879967174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_11 : { xs : List Point // Path 147926426347074375 (8652442055,17585700879967174,0) xs } := ⟨[(10002900600,137203686767825768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_12 : { xs : List Point // Path 147926426347074375 (10002900600,137203686767825768,0) xs } := ⟨[(10609137000,1956668393357768,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb331 : Orbit := (147926426347074375,1956668393357768,q331_0.1 ++ (q331_1.1 ++ (q331_2.1 ++ (q331_3.1 ++ (q331_4.1 ++ (q331_5.1 ++ (q331_6.1 ++ (q331_7.1 ++ (q331_8.1 ++ (q331_9.1 ++ (q331_10.1 ++ (q331_11.1 ++ (q331_12.1)))))))))))))
private lemma orb331_ok : OrbitValid orb331 := ⟨by decide, by decide, Path.trans (q331_0.2) (Path.trans (q331_1.2) (Path.trans (q331_2.2) (Path.trans (q331_3.2) (Path.trans (q331_4.2) (Path.trans (q331_5.2) (Path.trans (q331_6.2) (Path.trans (q331_7.2) (Path.trans (q331_8.2) (Path.trans (q331_9.2) (Path.trans (q331_10.2) (Path.trans (q331_11.2) (q331_12.2)))))))))))), by decide +kernel⟩
private def q332_0 : { xs : List Point // Path 147926426347074375 (0,2998528525792556,0) xs } := ⟨[(462127055,116963089283779708,1),(495806855,147017982255883708,0),(572556600,137306331494882306,0),(909354600,146698485548664806,0),(1001003855,6135671449146208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_1 : { xs : List Point // Path 147926426347074375 (1001003855,6135671449146208,1) xs } := ⟨[(1044073800,91284776631348056,0),(1203082655,38538602934695833,0),(1944038255,108040542932686333,1),(1987108200,147168093251353931,0)], checkPathQM_sound (by decide +kernel)⟩
private def q332_2 : { xs : List Point // Path 147926426347074375 (1987108200,147168093251353931,0) xs } := ⟨[(2146117055,140443474418235958,0),(2213476655,52626834015369583,1),(2256546600,36340675416720431,1),(2391265800,128853392846478056,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_3 : { xs : List Point // Path 147926426347074375 (2391265800,128853392846478056,1) xs } := ⟨[(3199581000,92223992036726306,0),(3392269655,69063103609488958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q332_4 : { xs : List Point // Path 147926426347074375 (3392269655,69063103609488958,0) xs } := ⟨[(3906856800,23191659741424931,1),(3931146455,106162112121929833,0),(3974216400,143411231629840931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_5 : { xs : List Point // Path 147926426347074375 (3974216400,143411231629840931,1) xs } := ⟨[(4604742455,115554266175712333,0),(4874180855,60140557258395583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_6 : { xs : List Point // Path 147926426347074375 (4874180855,60140557258395583,1) xs } := ⟨[(5345698055,37129779826628458,0),(5489807400,37749498524787806,1),(5792925600,134958292981436681,0)], checkPathQM_sound (by decide +kernel)⟩
private def q332_7 : { xs : List Point // Path 147926426347074375 (5792925600,134958292981436681,0) xs } := ⟨[(6052973855,76576826852514958,1),(6432841800,93632815144793681,0),(6558170855,83620942392851833,0),(6735960000,42915183254368181,0)], checkPathQM_sound (by decide +kernel)⟩
private def q332_8 : { xs : List Point // Path 147926426347074375 (6735960000,42915183254368181,0) xs } := ⟨[(7072758000,52307337308150681,1),(7443235800,121809277306141181,1),(7568564855,97709173473525583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_9 : { xs : List Point // Path 147926426347074375 (7568564855,97709173473525583,1) xs } := ⟨[(8006402255,44643503069654458,0),(8251551000,85179876496389431,0),(8275840655,137156220499412083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_10 : { xs : List Point // Path 147926426347074375 (8275840655,137156220499412083,1) xs } := ⟨[(8891467200,43854398659746431,0),(9016796255,58731734150328208,0),(9026186400,136367116089504056,1),(9218875055,91134665635877833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q332_11 : { xs : List Point // Path 147926426347074375 (9218875055,91134665635877833,0) xs } := ⟨[(10465027655,19754294827130833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_12 : { xs : List Point // Path 147926426347074375 (10465027655,19754294827130833,1) xs } := ⟨[(10474417800,58412237443109306,1),(10609137000,2998528525792556,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb332 : Orbit := (147926426347074375,2998528525792556,q332_0.1 ++ (q332_1.1 ++ (q332_2.1 ++ (q332_3.1 ++ (q332_4.1 ++ (q332_5.1 ++ (q332_6.1 ++ (q332_7.1 ++ (q332_8.1 ++ (q332_9.1 ++ (q332_10.1 ++ (q332_11.1 ++ (q332_12.1)))))))))))))
private lemma orb332_ok : OrbitValid orb332 := ⟨by decide, by decide, Path.trans (q332_0.2) (Path.trans (q332_1.2) (Path.trans (q332_2.2) (Path.trans (q332_3.2) (Path.trans (q332_4.2) (Path.trans (q332_5.2) (Path.trans (q332_6.2) (Path.trans (q332_7.2) (Path.trans (q332_8.2) (Path.trans (q332_9.2) (Path.trans (q332_10.2) (Path.trans (q332_11.2) (q332_12.2)))))))))))), by decide +kernel⟩
private def q333_0 : { xs : List Point // Path 147926426347074375 (0,3384053070701393,0) xs } := ⟨[(253924655,137046104584984549,0),(994880255,103703957694056674,1),(1010394000,73825208474070143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_1 : { xs : List Point // Path 147926426347074375 (1010394000,73825208474070143,1) xs } := ⟨[(1095919655,92433372829517674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q333_2 : { xs : List Point // Path 147926426347074375 (1095919655,92433372829517674,0) xs } := ⟨[(2274712655,59560833641278924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_3 : { xs : List Point // Path 147926426347074375 (2274712655,59560833641278924,1) xs } := ⟨[(3083027855,117322581072041299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_4 : { xs : List Point // Path 147926426347074375 (3083027855,117322581072041299,1) xs } := ⟨[(3790303655,38428487020268299,0)], checkPathQM_sound (by decide +kernel)⟩
private def q333_5 : { xs : List Point // Path 147926426347074375 (3790303655,38428487020268299,0) xs } := ⟨[(4531259255,5086340129340424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q333_6 : { xs : List Point // Path 147926426347074375 (4531259255,5086340129340424,0) xs } := ⟨[(5321408400,48936000231546518,0),(5422447800,26394830502468518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_7 : { xs : List Point // Path 147926426347074375 (5422447800,26394830502468518,1) xs } := ⟨[(5725566000,106697747662308893,1),(5759245800,49875215636924768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_8 : { xs : List Point // Path 147926426347074375 (5759245800,49875215636924768,1) xs } := ⟨[(7072758000,52692861853059518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_9 : { xs : List Point // Path 147926426347074375 (7072758000,52692861853059518,1) xs } := ⟨[(7780033800,42831100096587893,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_10 : { xs : List Point // Path 147926426347074375 (7780033800,42831100096587893,1) xs } := ⟨[(8857787400,147553617796262768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q333_11 : { xs : List Point // Path 147926426347074375 (8857787400,147553617796262768,0) xs } := ⟨[(8976992855,100886311477921924,1),(9650588855,124366696612378174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q333_12 : { xs : List Point // Path 147926426347074375 (9650588855,124366696612378174,0) xs } := ⟨[(10609137000,3384053070701393,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb333 : Orbit := (147926426347074375,3384053070701393,q333_0.1 ++ (q333_1.1 ++ (q333_2.1 ++ (q333_3.1 ++ (q333_4.1 ++ (q333_5.1 ++ (q333_6.1 ++ (q333_7.1 ++ (q333_8.1 ++ (q333_9.1 ++ (q333_10.1 ++ (q333_11.1 ++ (q333_12.1)))))))))))))
private lemma orb333_ok : OrbitValid orb333 := ⟨by decide, by decide, Path.trans (q333_0.2) (Path.trans (q333_1.2) (Path.trans (q333_2.2) (Path.trans (q333_3.2) (Path.trans (q333_4.2) (Path.trans (q333_5.2) (Path.trans (q333_6.2) (Path.trans (q333_7.2) (Path.trans (q333_8.2) (Path.trans (q333_9.2) (Path.trans (q333_10.2) (Path.trans (q333_11.2) (q333_12.2)))))))))))), by decide +kernel⟩
private def q334_0 : { xs : List Point // Path 147926426347074375 (0,3966886345975643,0) xs } := ⟨[(24289655,99806028146044174,0),(91649255,42983496120660049,1),(226368455,77264858416966174,0),(336798000,27447271480431893,0),(404157600,61728633776738018,1),(774635400,28386486885810143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_1 : { xs : List Point // Path 147926426347074375 (774635400,28386486885810143,1) xs } := ⟨[(2112437255,113424651524028799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q334_2 : { xs : List Point // Path 147926426347074375 (2112437255,113424651524028799,0) xs } := ⟨[(2155507200,65485495398251018,1),(2492305200,88965880532707268,1),(2550274655,113894259226717924,1),(2559664800,123247242829013393,0),(2819713055,34530557472255799,0),(3132221400,44822756479929518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_3 : { xs : List Point // Path 147926426347074375 (3132221400,44822756479929518,1) xs } := ⟨[(3502699200,11480609589001643,1),(3873177000,126064889045148143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_4 : { xs : List Point // Path 147926426347074375 (3873177000,126064889045148143,1) xs } := ⟨[(4513093200,81921764992370393,0),(4816211400,14298255805136393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q334_5 : { xs : List Point // Path 147926426347074375 (4816211400,14298255805136393,0) xs } := ⟨[(5220369000,72060003235898768,1),(5345698055,48618788552929549,0),(5523487200,4436494048664768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_6 : { xs : List Point // Path 147926426347074375 (5523487200,4436494048664768,1) xs } := ⟨[(5985614255,26547226526540674,0),(6086653655,15276641662001674,1),(6524491055,15746249364690799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q334_7 : { xs : List Point // Path 147926426347074375 (6524491055,15746249364690799,0) xs } := ⟨[(6601240800,109159011748339643,1),(6634920600,52336479722955518,0),(6659210255,50027611660996924,0),(6668600400,143440374044645768,1),(6726569855,141131505982687174,1),(7299126455,27956049634608049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q334_8 : { xs : List Point // Path 147926426347074375 (7299126455,27956049634608049,0) xs } := ⟨[(8352590400,112915873369852643,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_9 : { xs : List Point // Path 147926426347074375 (8352590400,112915873369852643,1) xs } := ⟨[(8578958855,131739351928904674,0),(8679998255,120468767064365674,0),(9059866200,103054111613381018,1),(9185195255,64115842741670674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_10 : { xs : List Point // Path 147926426347074375 (9185195255,64115842741670674,1) xs } := ⟨[(9632422800,24629625264297143,1),(9892471055,133148175036972049,1),(9993510455,121877590172433049,1),(10060870055,65055058147048924,0),(10161909455,53784473282509924,0)], checkPathQM_sound (by decide +kernel)⟩
private def q334_11 : { xs : List Point // Path 147926426347074375 (10161909455,53784473282509924,0) xs } := ⟨[(10609137000,3966886345975643,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb334 : Orbit := (147926426347074375,3966886345975643,q334_0.1 ++ (q334_1.1 ++ (q334_2.1 ++ (q334_3.1 ++ (q334_4.1 ++ (q334_5.1 ++ (q334_6.1 ++ (q334_7.1 ++ (q334_8.1 ++ (q334_9.1 ++ (q334_10.1 ++ (q334_11.1))))))))))))
private lemma orb334_ok : OrbitValid orb334 := ⟨by decide, by decide, Path.trans (q334_0.2) (Path.trans (q334_1.2) (Path.trans (q334_2.2) (Path.trans (q334_3.2) (Path.trans (q334_4.2) (Path.trans (q334_5.2) (Path.trans (q334_6.2) (Path.trans (q334_7.2) (Path.trans (q334_8.2) (Path.trans (q334_9.2) (Path.trans (q334_10.2) (q334_11.2))))))))))), by decide +kernel⟩
private def q335_0 : { xs : List Point // Path 147926426347074375 (0,4020714896876768,0) xs } := ⟨[(370477800,118604994353023268,0),(639916200,107804017191173393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q335_1 : { xs : List Point // Path 147926426347074375 (639916200,107804017191173393,0) xs } := ⟨[(1861369655,49563572429090674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q335_2 : { xs : List Point // Path 147926426347074375 (1861369655,49563572429090674,0) xs } := ⟨[(2391265800,111560878812686393,1),(2694384000,43937369625452393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q335_3 : { xs : List Point // Path 147926426347074375 (2694384000,43937369625452393,0) xs } := ⟨[(3031182000,67417754759908643,0),(3073842455,62242980401697049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q335_4 : { xs : List Point // Path 147926426347074375 (3073842455,62242980401697049,1) xs } := ⟨[(4454714255,6829271484380299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q335_5 : { xs : List Point // Path 147926426347074375 (4454714255,6829271484380299,1) xs } := ⟨[(4782531600,71174616381421643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q335_6 : { xs : List Point // Path 147926426347074375 (4782531600,71174616381421643,0) xs } := ⟨[(6129723600,17169730572172268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q335_7 : { xs : List Point // Path 147926426347074375 (6129723600,17169730572172268,0) xs } := ⟨[(6230763000,142554987190168643,0),(6307103255,145363543777672174,0),(6567561000,18108945977550518,1),(6610221455,111551789184055174,0),(6980699255,20917502565054049,0),(7115418455,55198864861360174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q335_8 : { xs : List Point // Path 147926426347074375 (7115418455,55198864861360174,0) xs } := ⟨[(7443235800,19987376788307018,1),(7856374055,21856717970432299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q335_9 : { xs : List Point // Path 147926426347074375 (7856374055,21856717970432299,1) xs } := ⟨[(9776122655,103568458238340049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q335_10 : { xs : List Point // Path 147926426347074375 (9776122655,103568458238340049,1) xs } := ⟨[(9843482255,46745926212955924,1),(10517078255,70226311347412174,0),(10609137000,4020714896876768,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb335 : Orbit := (147926426347074375,4020714896876768,q335_0.1 ++ (q335_1.1 ++ (q335_2.1 ++ (q335_3.1 ++ (q335_4.1 ++ (q335_5.1 ++ (q335_6.1 ++ (q335_7.1 ++ (q335_8.1 ++ (q335_9.1 ++ (q335_10.1)))))))))))
private lemma orb335_ok : OrbitValid orb335 := ⟨by decide, by decide, Path.trans (q335_0.2) (Path.trans (q335_1.2) (Path.trans (q335_2.2) (Path.trans (q335_3.2) (Path.trans (q335_4.2) (Path.trans (q335_5.2) (Path.trans (q335_6.2) (Path.trans (q335_7.2) (Path.trans (q335_8.2) (Path.trans (q335_9.2) (q335_10.2)))))))))), by decide +kernel⟩
private def q336_0 : { xs : List Point // Path 147926426347074375 (0,4102941897729431,0) xs } := ⟨[(471517200,106007813381269556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_1 : { xs : List Point // Path 147926426347074375 (471517200,106007813381269556,0) xs } := ⟨[(1536818855,147175755594731833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_2 : { xs : List Point // Path 147926426347074375 (1536818855,147175755594731833,0) xs } := ⟨[(1818709200,143576429596399556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_3 : { xs : List Point // Path 147926426347074375 (1818709200,143576429596399556,0) xs } := ⟨[(3422887655,55132645867663333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q336_4 : { xs : List Point // Path 147926426347074375 (3422887655,55132645867663333,1) xs } := ⟨[(3456567455,85187538839767333,1),(3873177000,112112713516228181,1),(3928084655,62176761408000208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_5 : { xs : List Point // Path 147926426347074375 (3928084655,62176761408000208,0) xs } := ⟨[(5073197855,48558138030015583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q336_6 : { xs : List Point // Path 147926426347074375 (5073197855,48558138030015583,1) xs } := ⟨[(5140557455,108667923974223583,0),(5860285200,108355851894715181,1),(6096043800,85345074462948056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_7 : { xs : List Point // Path 147926426347074375 (6096043800,85345074462948056,0) xs } := ⟨[(6117271655,92701262082793333,1),(6432841800,94737228516730556,1),(6992946455,134496347622125458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q336_8 : { xs : List Point // Path 147926426347074375 (6992946455,134496347622125458,1) xs } := ⟨[(7544275200,7390195816553306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_9 : { xs : List Point // Path 147926426347074375 (7544275200,7390195816553306,0) xs } := ⟨[(8083152000,81588212841435056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_10 : { xs : List Point // Path 147926426347074375 (8083152000,81588212841435056,0) xs } := ⟨[(8676936455,10050306409507333,0),(8891467200,44958812031683306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_11 : { xs : List Point // Path 147926426347074375 (8891467200,44958812031683306,0) xs } := ⟨[(9518931455,21790498976735458,1),(9565063200,63743120139248306,1)], checkPathQM_sound (by decide +kernel)⟩
private def q336_12 : { xs : List Point // Path 147926426347074375 (9565063200,63743120139248306,1) xs } := ⟨[(9956768855,116651254919938708,1),(9969220800,45428419734372431,0),(10192527455,31182653030517958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_13 : { xs : List Point // Path 147926426347074375 (10192527455,31182653030517958,0) xs } := ⟨[(10609137000,4102941897729431,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb336 : Orbit := (147926426347074375,4102941897729431,q336_0.1 ++ (q336_1.1 ++ (q336_2.1 ++ (q336_3.1 ++ (q336_4.1 ++ (q336_5.1 ++ (q336_6.1 ++ (q336_7.1 ++ (q336_8.1 ++ (q336_9.1 ++ (q336_10.1 ++ (q336_11.1 ++ (q336_12.1 ++ (q336_13.1))))))))))))))
private lemma orb336_ok : OrbitValid orb336 := ⟨by decide, by decide, Path.trans (q336_0.2) (Path.trans (q336_1.2) (Path.trans (q336_2.2) (Path.trans (q336_3.2) (Path.trans (q336_4.2) (Path.trans (q336_5.2) (Path.trans (q336_6.2) (Path.trans (q336_7.2) (Path.trans (q336_8.2) (Path.trans (q336_9.2) (Path.trans (q336_10.2) (Path.trans (q336_11.2) (Path.trans (q336_12.2) (q336_13.2))))))))))))), by decide +kernel⟩
private def q337_0 : { xs : List Point // Path 147926426347074375 (0,6168288462138893,0) xs } := ⟨[(1380871800,43267296974579768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_1 : { xs : List Point // Path 147926426347074375 (1380871800,43267296974579768,0) xs } := ⟨[(2728063800,137188837512404768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_2 : { xs : List Point // Path 147926426347074375 (2728063800,137188837512404768,0) xs } := ⟨[(3064861800,12742796299786643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_3 : { xs : List Point // Path 147926426347074375 (3064861800,12742796299786643,0) xs } := ⟨[(3839292455,142328727201005299,1),(3872972255,39954248014776049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_4 : { xs : List Point // Path 147926426347074375 (3872972255,39954248014776049,0) xs } := ⟨[(5557167000,97741790486518268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_5 : { xs : List Point // Path 147926426347074375 (5557167000,97741790486518268,0) xs } := ⟨[(6499996655,42771894230910799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q337_6 : { xs : List Point // Path 147926426347074375 (6499996655,42771894230910799,1) xs } := ⟨[(7005193655,134345396255290174,0),(7139912855,20700332204521924,1),(7173797400,32935927515419018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_7 : { xs : List Point // Path 147926426347074375 (7173797400,32935927515419018,0) xs } := ⟨[(7880868455,135284611660668424,1),(8217871200,46554550893403643,1)], checkPathQM_sound (by decide +kernel)⟩
private def q337_8 : { xs : List Point // Path 147926426347074375 (8217871200,46554550893403643,1) xs } := ⟨[(9329304600,94454536567694393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q337_9 : { xs : List Point // Path 147926426347074375 (9329304600,94454536567694393,1) xs } := ⟨[(9834296855,114621872742346924,1),(10238659200,39510435353066768,1),(10305814055,12717001258806799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_10 : { xs : List Point // Path 147926426347074375 (10305814055,12717001258806799,0) xs } := ⟨[(10507892855,138102257876803174,1),(10609137000,6168288462138893,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb337 : Orbit := (147926426347074375,6168288462138893,q337_0.1 ++ (q337_1.1 ++ (q337_2.1 ++ (q337_3.1 ++ (q337_4.1 ++ (q337_5.1 ++ (q337_6.1 ++ (q337_7.1 ++ (q337_8.1 ++ (q337_9.1 ++ (q337_10.1)))))))))))
private lemma orb337_ok : OrbitValid orb337 := ⟨by decide, by decide, Path.trans (q337_0.2) (Path.trans (q337_1.2) (Path.trans (q337_2.2) (Path.trans (q337_3.2) (Path.trans (q337_4.2) (Path.trans (q337_5.2) (Path.trans (q337_6.2) (Path.trans (q337_7.2) (Path.trans (q337_8.2) (Path.trans (q337_9.2) (q337_10.2)))))))))), by decide +kernel⟩
private def q338_0 : { xs : List Point // Path 147926426347074375 (0,7359941209674143,0) xs } := ⟨[(116143655,18755079744370924,0),(606236400,20039349182280518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_1 : { xs : List Point // Path 147926426347074375 (606236400,20039349182280518,0) xs } := ⟨[(1077753600,112082458909349018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_2 : { xs : List Point // Path 147926426347074375 (1077753600,112082458909349018,0) xs } := ⟨[(3181005455,22042333663194799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_3 : { xs : List Point // Path 147926426347074375 (3181005455,22042333663194799,0) xs } := ⟨[(4142615400,118656966746996768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q338_4 : { xs : List Point // Path 147926426347074375 (4142615400,118656966746996768,1) xs } := ⟨[(5269153055,35660957041179424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_5 : { xs : List Point // Path 147926426347074375 (5269153055,35660957041179424,0) xs } := ⟨[(7188901655,117372697309087174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_6 : { xs : List Point // Path 147926426347074375 (7188901655,117372697309087174,0) xs } := ⟨[(7241157000,68408942559260393,1),(7914753000,115369712828172893,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_7 : { xs : List Point // Path 147926426347074375 (7914753000,115369712828172893,0) xs } := ⟨[(8704492655,96240350688076549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q338_8 : { xs : List Point // Path 147926426347074375 (8704492655,96240350688076549,1) xs } := ⟨[(9142330055,96709958390765674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q338_9 : { xs : List Point // Path 147926426347074375 (9142330055,96709958390765674,1) xs } := ⟨[(10204979400,97524620125986143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q338_10 : { xs : List Point // Path 147926426347074375 (10204979400,97524620125986143,1) xs } := ⟨[(10489522055,143670728659678174,1),(10609137000,7359941209674143,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb338 : Orbit := (147926426347074375,7359941209674143,q338_0.1 ++ (q338_1.1 ++ (q338_2.1 ++ (q338_3.1 ++ (q338_4.1 ++ (q338_5.1 ++ (q338_6.1 ++ (q338_7.1 ++ (q338_8.1 ++ (q338_9.1 ++ (q338_10.1)))))))))))
private lemma orb338_ok : OrbitValid orb338 := ⟨by decide, by decide, Path.trans (q338_0.2) (Path.trans (q338_1.2) (Path.trans (q338_2.2) (Path.trans (q338_3.2) (Path.trans (q338_4.2) (Path.trans (q338_5.2) (Path.trans (q338_6.2) (Path.trans (q338_7.2) (Path.trans (q338_8.2) (Path.trans (q338_9.2) (q338_10.2)))))))))), by decide +kernel⟩
private def q339_0 : { xs : List Point // Path 147926426347074375 (0,7868528207843393,0) xs } := ⟨[(606236400,20547936180449768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q339_1 : { xs : List Point // Path 147926426347074375 (606236400,20547936180449768,0) xs } := ⟨[(1350049055,112713743420748424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q339_2 : { xs : List Point // Path 147926426347074375 (1350049055,112713743420748424,0) xs } := ⟨[(2562521855,125393151393354799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q339_3 : { xs : List Point // Path 147926426347074375 (2562521855,125393151393354799,0) xs } := ⟨[(3471876455,23957887612503799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q339_4 : { xs : List Point // Path 147926426347074375 (3471876455,23957887612503799,1) xs } := ⟨[(3637418400,83944976043481643,0),(4010753255,13156910450653924,0),(4142615400,119165553745166018,0),(4482270455,59178465314188174,1)], checkPathQM_sound (by decide +kernel)⟩
private def q339_5 : { xs : List Point // Path 147926426347074375 (4482270455,59178465314188174,1) xs } := ⟨[(5759245800,54359690774066768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q339_6 : { xs : List Point // Path 147926426347074375 (5759245800,54359690774066768,0) xs } := ⟨[(6098900855,26775533828638549,0)], checkPathQM_sound (by decide +kernel)⟩
private def q339_7 : { xs : List Point // Path 147926426347074375 (6098900855,26775533828638549,0) xs } := ⟨[(7072758000,57177336990201518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q339_8 : { xs : List Point // Path 147926426347074375 (7072758000,57177336990201518,1) xs } := ⟨[(8018649455,108487274096546299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q339_9 : { xs : List Point // Path 147926426347074375 (8018649455,108487274096546299,1) xs } := ⟨[(8150511600,13973428342802018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q339_10 : { xs : List Point // Path 147926426347074375 (8150511600,13973428342802018,0) xs } := ⟨[(10609137000,7868528207843393,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb339 : Orbit := (147926426347074375,7868528207843393,q339_0.1 ++ (q339_1.1 ++ (q339_2.1 ++ (q339_3.1 ++ (q339_4.1 ++ (q339_5.1 ++ (q339_6.1 ++ (q339_7.1 ++ (q339_8.1 ++ (q339_9.1 ++ (q339_10.1)))))))))))
private lemma orb339_ok : OrbitValid orb339 := ⟨by decide, by decide, Path.trans (q339_0.2) (Path.trans (q339_1.2) (Path.trans (q339_2.2) (Path.trans (q339_3.2) (Path.trans (q339_4.2) (Path.trans (q339_5.2) (Path.trans (q339_6.2) (Path.trans (q339_7.2) (Path.trans (q339_8.2) (Path.trans (q339_9.2) (q339_10.2)))))))))), by decide +kernel⟩
private def q340_0 : { xs : List Point // Path 147926426347074375 (0,9956704751421518,0) xs } := ⟨[(1717669800,70536098398318643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_1 : { xs : List Point // Path 147926426347074375 (1717669800,70536098398318643,0) xs } := ⟨[(2795423400,27332189750919143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_2 : { xs : List Point // Path 147926426347074375 (2795423400,27332189750919143,0) xs } := ⟨[(3469019400,74292960019831643,0),(3536379000,108574322316137768,0),(3710696855,124362984298522924,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_3 : { xs : List Point // Path 147926426347074375 (3710696855,124362984298522924,0) xs } := ⟨[(5557167000,101530206775800893,1)], checkPathQM_sound (by decide +kernel)⟩
private def q340_4 : { xs : List Point // Path 147926426347074375 (5557167000,101530206775800893,1) xs } := ⟨[(5899883855,126711022811968549,1),(6472440455,13535566463889424,1)], checkPathQM_sound (by decide +kernel)⟩
private def q340_5 : { xs : List Point // Path 147926426347074375 (6472440455,13535566463889424,1) xs } := ⟨[(7247075855,25745366733806674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_6 : { xs : List Point // Path 147926426347074375 (7247075855,25745366733806674,0) xs } := ⟨[(7752272855,117318868758186049,1),(7819632455,60496336732801924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q340_7 : { xs : List Point // Path 147926426347074375 (7819632455,60496336732801924,1) xs } := ⟨[(8560588055,27154189841874049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_8 : { xs : List Point // Path 147926426347074375 (8560588055,27154189841874049,0) xs } := ⟨[(8992506600,74762567722520768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_9 : { xs : List Point // Path 147926426347074375 (8992506600,74762567722520768,0) xs } := ⟨[(9935541000,110922360829583393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q340_10 : { xs : List Point // Path 147926426347074375 (9935541000,110922360829583393,1) xs } := ⟨[(10379297255,120136514974320799,1),(10609137000,9956704751421518,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb340 : Orbit := (147926426347074375,9956704751421518,q340_0.1 ++ (q340_1.1 ++ (q340_2.1 ++ (q340_3.1 ++ (q340_4.1 ++ (q340_5.1 ++ (q340_6.1 ++ (q340_7.1 ++ (q340_8.1 ++ (q340_9.1 ++ (q340_10.1)))))))))))
private lemma orb340_ok : OrbitValid orb340 := ⟨by decide, by decide, Path.trans (q340_0.2) (Path.trans (q340_1.2) (Path.trans (q340_2.2) (Path.trans (q340_3.2) (Path.trans (q340_4.2) (Path.trans (q340_5.2) (Path.trans (q340_6.2) (Path.trans (q340_7.2) (Path.trans (q340_8.2) (Path.trans (q340_9.2) (q340_10.2)))))))))), by decide +kernel⟩
private def q341_0 : { xs : List Point // Path 147926426347074375 (0,13502520579222431,0) xs } := ⟨[(177379655,70709514804292333,1),(404157600,143114246521420931,1),(774635400,64689760172337056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_1 : { xs : List Point // Path 147926426347074375 (774635400,64689760172337056,0) xs } := ⟨[(1120414055,24687959940758083,0),(1187773655,84797745884966083,1),(1322492855,57090891426307708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_2 : { xs : List Point // Path 147926426347074375 (1322492855,57090891426307708,0) xs } := ⟨[(2155507200,14441735984600681,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_3 : { xs : List Point // Path 147926426347074375 (2155507200,14441735984600681,0) xs } := ⟨[(3040162655,110626169532867958,1),(3165901200,42618198145948181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_4 : { xs : List Point // Path 147926426347074375 (3165901200,42618198145948181,1) xs } := ⟨[(4724152655,134106554667324208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_5 : { xs : List Point // Path 147926426347074375 (4724152655,134106554667324208,0) xs } := ⟨[(4993591055,78692845750007458,0),(5388768000,15850559092668056,1),(5691886200,113059353549316931,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_6 : { xs : List Point // Path 147926426347074375 (5691886200,113059353549316931,0) xs } := ⟨[(6331802400,71733875712673931,0),(6500201400,76429952739565181,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_7 : { xs : List Point // Path 147926426347074375 (6500201400,76429952739565181,0) xs } := ⟨[(7620615455,56151676020929458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_8 : { xs : List Point // Path 147926426347074375 (7620615455,56151676020929458,1) xs } := ⟨[(7847393400,113998568954695181,1),(7890053855,737967103612708,0),(8395250855,7782082643949583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_9 : { xs : List Point // Path 147926426347074375 (8395250855,7782082643949583,1) xs } := ⟨[(10036580400,27121143957207056,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_10 : { xs : List Point // Path 147926426347074375 (10036580400,27121143957207056,1) xs } := ⟨[(10112920655,61317360750509833,1),(10609137000,13502520579222431,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb341 : Orbit := (147926426347074375,13502520579222431,q341_0.1 ++ (q341_1.1 ++ (q341_2.1 ++ (q341_3.1 ++ (q341_4.1 ++ (q341_5.1 ++ (q341_6.1 ++ (q341_7.1 ++ (q341_8.1 ++ (q341_9.1 ++ (q341_10.1)))))))))))
private lemma orb341_ok : OrbitValid orb341 := ⟨by decide, by decide, Path.trans (q341_0.2) (Path.trans (q341_1.2) (Path.trans (q341_2.2) (Path.trans (q341_3.2) (Path.trans (q341_4.2) (Path.trans (q341_5.2) (Path.trans (q341_6.2) (Path.trans (q341_7.2) (Path.trans (q341_8.2) (Path.trans (q341_9.2) (q341_10.2)))))))))), by decide +kernel⟩
private def q342_0 : { xs : List Point // Path 147926426347074375 (0,15313573644547268,0) xs } := ⟨[(101039400,140698830262543643,1),(437837400,16252789049925518,1),(526424855,101407891574584549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_1 : { xs : List Point // Path 147926426347074375 (526424855,101407891574584549,1) xs } := ⟨[(1448231400,86693944453294268,0),(1481911200,29871412427910143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_2 : { xs : List Point // Path 147926426347074375 (1481911200,29871412427910143,1) xs } := ⟨[(3086089655,13121643469029049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_3 : { xs : List Point // Path 147926426347074375 (3086089655,13121643469029049,1) xs } := ⟨[(3165901200,147273338100191393,0),(3536379000,113931191209263518,1),(3726005855,138976507789714549,0),(3759685655,36602028603485299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_4 : { xs : List Point // Path 147926426347074375 (3759685655,36602028603485299,1) xs } := ⟨[(5186689200,140229222559854518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q342_5 : { xs : List Point // Path 147926426347074375 (5186689200,140229222559854518,0) xs } := ⟨[(5220369000,83406690534470393,0),(5713114055,15939289685163799,1),(5780473655,107043184006854049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q342_6 : { xs : List Point // Path 147926426347074375 (5780473655,107043184006854049,0) xs } := ⟨[(6622468655,62430452251387174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q342_7 : { xs : List Point // Path 147926426347074375 (6622468655,62430452251387174,0) xs } := ⟨[(7093985855,108452007114921424,0),(7173797400,42081212697827393,1),(7296064655,85910837385843424,1),(7510595400,65561597832283643,1),(7632862655,97651029953071549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_8 : { xs : List Point // Path 147926426347074375 (7632862655,97651029953071549,1) xs } := ⟨[(7678994400,77301790399511768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_9 : { xs : List Point // Path 147926426347074375 (7678994400,77301790399511768,1) xs } := ⟨[(9081094055,133341215357445049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_10 : { xs : List Point // Path 147926426347074375 (9081094055,133341215357445049,1) xs } := ⟨[(9249493055,65248098467521924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_11 : { xs : List Point // Path 147926426347074375 (9249493055,65248098467521924,1) xs } := ⟨[(10609137000,15313573644547268,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb342 : Orbit := (147926426347074375,15313573644547268,q342_0.1 ++ (q342_1.1 ++ (q342_2.1 ++ (q342_3.1 ++ (q342_4.1 ++ (q342_5.1 ++ (q342_6.1 ++ (q342_7.1 ++ (q342_8.1 ++ (q342_9.1 ++ (q342_10.1 ++ (q342_11.1))))))))))))
private lemma orb342_ok : OrbitValid orb342 := ⟨by decide, by decide, Path.trans (q342_0.2) (Path.trans (q342_1.2) (Path.trans (q342_2.2) (Path.trans (q342_3.2) (Path.trans (q342_4.2) (Path.trans (q342_5.2) (Path.trans (q342_6.2) (Path.trans (q342_7.2) (Path.trans (q342_8.2) (Path.trans (q342_9.2) (Path.trans (q342_10.2) (q342_11.2))))))))))), by decide +kernel⟩
private def q343_0 : { xs : List Point // Path 147926426347074375 (0,15713203480023806,0) xs } := ⟨[(101039400,48116134965573431,1),(235758600,140628852395331056,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_1 : { xs : List Point // Path 147926426347074375 (235758600,140628852395331056,1) xs } := ⟨[(1212268055,136703318209071583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_2 : { xs : List Point // Path 147926426347074375 (1212268055,136703318209071583,0) xs } := ⟨[(1448026655,51234716319650833,1),(2155507200,16652418885402056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_3 : { xs : List Point // Path 147926426347074375 (2155507200,16652418885402056,0) xs } := ⟨[(2391265800,141568067800709306,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_4 : { xs : List Point // Path 147926426347074375 (2391265800,141568067800709306,1) xs } := ⟨[(4277129855,61096478076122458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_5 : { xs : List Point // Path 147926426347074375 (4277129855,61096478076122458,1) xs } := ⟨[(5489602655,107587640642345833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_6 : { xs : List Point // Path 147926426347074375 (5489602655,107587640642345833,0) xs } := ⟨[(5961119855,84576863210578708,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_7 : { xs : List Point // Path 147926426347074375 (5961119855,84576863210578708,1) xs } := ⟨[(7409351255,45599423887381333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_8 : { xs : List Point // Path 147926426347074375 (7409351255,45599423887381333,0) xs } := ⟨[(7780033800,143916106314154931,0),(7880868455,22588646455614208,1),(8150306855,115101363885371833,0),(8386065455,29632761995951083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_9 : { xs : List Point // Path 147926426347074375 (8386065455,29632761995951083,1) xs } := ⟨[(9127225800,33558296182210556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_10 : { xs : List Point // Path 147926426347074375 (9127225800,33558296182210556,0) xs } := ⟨[(9598743000,135463167665750681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_11 : { xs : List Point // Path 147926426347074375 (9598743000,135463167665750681,1) xs } := ⟨[(10238659200,94137689829107681,1),(10609137000,15713203480023806,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb343 : Orbit := (147926426347074375,15713203480023806,q343_0.1 ++ (q343_1.1 ++ (q343_2.1 ++ (q343_3.1 ++ (q343_4.1 ++ (q343_5.1 ++ (q343_6.1 ++ (q343_7.1 ++ (q343_8.1 ++ (q343_9.1 ++ (q343_10.1 ++ (q343_11.1))))))))))))
private lemma orb343_ok : OrbitValid orb343 := ⟨by decide, by decide, Path.trans (q343_0.2) (Path.trans (q343_1.2) (Path.trans (q343_2.2) (Path.trans (q343_3.2) (Path.trans (q343_4.2) (Path.trans (q343_5.2) (Path.trans (q343_6.2) (Path.trans (q343_7.2) (Path.trans (q343_8.2) (Path.trans (q343_9.2) (Path.trans (q343_10.2) (q343_11.2))))))))))), by decide +kernel⟩
private def q344_0 : { xs : List Point // Path 147926426347074375 (0,15733065110190518,0) xs } := ⟨[(572556600,85235005108181018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_1 : { xs : List Point // Path 147926426347074375 (572556600,85235005108181018,0) xs } := ⟨[(1279832400,75373243351709393,1),(1347192000,109654605648015518,0),(1408223255,81604553313753424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_2 : { xs : List Point // Path 147926426347074375 (1408223255,81604553313753424,0) xs } := ⟨[(2587016255,48732014125514674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_3 : { xs : List Point // Path 147926426347074375 (2587016255,48732014125514674,0) xs } := ⟨[(2660704200,112472251864150268,1),(3361651655,60941814395431924,1),(3429011255,4119282370047799,1),(3530050655,140775123852583174,1)], checkPathQM_sound (by decide +kernel)⟩
private def q344_4 : { xs : List Point // Path 147926426347074375 (3530050655,140775123852583174,1) xs } := ⟨[(3940536600,24186003758594768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q344_5 : { xs : List Point // Path 147926426347074375 (3940536600,24186003758594768,1) xs } := ⟨[(6062364000,142527144836254268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q344_6 : { xs : List Point // Path 147926426347074375 (6062364000,142527144836254268,1) xs } := ⟨[(6695951855,132791792906868049,1),(7072758000,65041873892548643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_7 : { xs : List Point // Path 147926426347074375 (7072758000,65041873892548643,0) xs } := ⟨[(7335868055,110720230880479174,0),(7403227655,53897698855095049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_8 : { xs : List Point // Path 147926426347074375 (7403227655,53897698855095049,0) xs } := ⟨[(9160905600,92279120648517893,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_9 : { xs : List Point // Path 147926426347074375 (9160905600,92279120648517893,0) xs } := ⟨[(10501769255,102736899934764049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_10 : { xs : List Point // Path 147926426347074375 (10501769255,102736899934764049,0) xs } := ⟨[(10609137000,15733065110190518,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb344 : Orbit := (147926426347074375,15733065110190518,q344_0.1 ++ (q344_1.1 ++ (q344_2.1 ++ (q344_3.1 ++ (q344_4.1 ++ (q344_5.1 ++ (q344_6.1 ++ (q344_7.1 ++ (q344_8.1 ++ (q344_9.1 ++ (q344_10.1)))))))))))
private lemma orb344_ok : OrbitValid orb344 := ⟨by decide, by decide, Path.trans (q344_0.2) (Path.trans (q344_1.2) (Path.trans (q344_2.2) (Path.trans (q344_3.2) (Path.trans (q344_4.2) (Path.trans (q344_5.2) (Path.trans (q344_6.2) (Path.trans (q344_7.2) (Path.trans (q344_8.2) (Path.trans (q344_9.2) (q344_10.2)))))))))), by decide +kernel⟩
private def q345_0 : { xs : List Point // Path 147926426347074375 (0,15787449757128806,0) xs } := ⟨[(639916200,122388398267560181,0),(651958655,3336586802287708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_1 : { xs : List Point // Path 147926426347074375 (651958655,3336586802287708,0) xs } := ⟨[(1111433400,76366843404025931,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_2 : { xs : List Point // Path 147926426347074375 (1111433400,76366843404025931,0) xs } := ⟨[(2571707255,89274796394397583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_3 : { xs : List Point // Path 147926426347074375 (2571707255,89274796394397583,1) xs } := ⟨[(2975864855,6154233018422458,0),(3043224455,66264018962630458,1),(3211623455,68612057476076083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_4 : { xs : List Point // Path 147926426347074375 (3211623455,68612057476076083,1) xs } := ⟨[(4188337655,52645395584645833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_5 : { xs : List Point // Path 147926426347074375 (4188337655,52645395584645833,0) xs } := ⟨[(5018290200,96559974619658306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_6 : { xs : List Point // Path 147926426347074375 (5018290200,96559974619658306,0) xs } := ⟨[(5254048800,73549197187891181,0),(6028684200,124736436781005806,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_7 : { xs : List Point // Path 147926426347074375 (6028684200,124736436781005806,0) xs } := ⟨[(6108086255,138583605176755708,0),(7072758000,65096258539486931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_8 : { xs : List Point // Path 147926426347074375 (7072758000,65096258539486931,1) xs } := ⟨[(8184191400,125675652186384056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_9 : { xs : List Point // Path 147926426347074375 (8184191400,125675652186384056,0) xs } := ⟨[(8554669200,47251165837300181,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_10 : { xs : List Point // Path 147926426347074375 (8554669200,47251165837300181,0) xs } := ⟨[(9779184455,12259133153381083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_11 : { xs : List Point // Path 147926426347074375 (9779184455,12259133153381083,1) xs } := ⟨[(10284381455,19303248693717958,1),(10609137000,15787449757128806,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb345 : Orbit := (147926426347074375,15787449757128806,q345_0.1 ++ (q345_1.1 ++ (q345_2.1 ++ (q345_3.1 ++ (q345_4.1 ++ (q345_5.1 ++ (q345_6.1 ++ (q345_7.1 ++ (q345_8.1 ++ (q345_9.1 ++ (q345_10.1 ++ (q345_11.1))))))))))))
private lemma orb345_ok : OrbitValid orb345 := ⟨by decide, by decide, Path.trans (q345_0.2) (Path.trans (q345_1.2) (Path.trans (q345_2.2) (Path.trans (q345_3.2) (Path.trans (q345_4.2) (Path.trans (q345_5.2) (Path.trans (q345_6.2) (Path.trans (q345_7.2) (Path.trans (q345_8.2) (Path.trans (q345_9.2) (Path.trans (q345_10.2) (q345_11.2))))))))))), by decide +kernel⟩
private def q346_0 : { xs : List Point // Path 147926426347074375 (0,18727046234449643,0) xs } := ⟨[(348840455,25767640616938174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_1 : { xs : List Point // Path 147926426347074375 (348840455,25767640616938174,0) xs } := ⟨[(1460273855,49717633454083549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_2 : { xs : List Point // Path 147926426347074375 (1460273855,49717633454083549,1) xs } := ⟨[(2391265800,126267210150259268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_3 : { xs : List Point // Path 147926426347074375 (2391265800,126267210150259268,1) xs } := ⟨[(2627024400,24362338666719143,0),(3064861800,25301554072097393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_4 : { xs : List Point // Path 147926426347074375 (3064861800,25301554072097393,1) xs } := ⟨[(3435339600,139885833528243893,1),(4087298255,52535279670218299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_5 : { xs : List Point // Path 147926426347074375 (4087298255,52535279670218299,1) xs } := ⟨[(4120978055,98087226831063424,0),(4412053800,119223094609922393,1),(4996652855,99026442236441674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_6 : { xs : List Point // Path 147926426347074375 (4996652855,99026442236441674,0) xs } := ⟨[(5468170055,145047997099975924,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_7 : { xs : List Point // Path 147926426347074375 (5468170055,145047997099975924,1) xs } := ⟨[(7072758000,68035855016807768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_8 : { xs : List Point // Path 147926426347074375 (7072758000,68035855016807768,0) xs } := ⟨[(7623677255,101844088452576424,0),(7657357055,147396035613421549,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_9 : { xs : List Point // Path 147926426347074375 (7657357055,147396035613421549,0) xs } := ⟨[(8162554055,91043111290726549,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_10 : { xs : List Point // Path 147926426347074375 (8162554055,91043111290726549,0) xs } := ⟨[(9464023800,27649592585543018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_11 : { xs : List Point // Path 147926426347074375 (9464023800,27649592585543018,0) xs } := ⟨[(10508097600,41268215963527643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_12 : { xs : List Point // Path 147926426347074375 (10508097600,41268215963527643,0) xs } := ⟨[(10609137000,18727046234449643,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb346 : Orbit := (147926426347074375,18727046234449643,q346_0.1 ++ (q346_1.1 ++ (q346_2.1 ++ (q346_3.1 ++ (q346_4.1 ++ (q346_5.1 ++ (q346_6.1 ++ (q346_7.1 ++ (q346_8.1 ++ (q346_9.1 ++ (q346_10.1 ++ (q346_11.1 ++ (q346_12.1)))))))))))))
private lemma orb346_ok : OrbitValid orb346 := ⟨by decide, by decide, Path.trans (q346_0.2) (Path.trans (q346_1.2) (Path.trans (q346_2.2) (Path.trans (q346_3.2) (Path.trans (q346_4.2) (Path.trans (q346_5.2) (Path.trans (q346_6.2) (Path.trans (q346_7.2) (Path.trans (q346_8.2) (Path.trans (q346_9.2) (Path.trans (q346_10.2) (Path.trans (q346_11.2) (q346_12.2)))))))))))), by decide +kernel⟩
private def q347_0 : { xs : List Point // Path 147926426347074375 (0,20533643021065931,0) xs } := ⟨[(943034400,76416959641071806,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_1 : { xs : List Point // Path 147926426347074375 (943034400,76416959641071806,0) xs } := ⟨[(2859516455,145885726530032458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_2 : { xs : List Point // Path 147926426347074375 (2859516455,145885726530032458,1) xs } := ⟨[(3095275055,60417124640611708,0),(3364713455,5003415723294958,1),(3566792255,37406347208844583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_3 : { xs : List Point // Path 147926426347074375 (3566792255,37406347208844583,0) xs } := ⟨[(3940536600,100836560180906306,0),(4412053800,54815005317372056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_4 : { xs : List Point // Path 147926426347074375 (4412053800,54815005317372056,0) xs } := ⟨[(4610866055,81549471261622333,0),(5048703455,28483800857751208,1),(5082383255,58538693829855208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_5 : { xs : List Point // Path 147926426347074375 (5082383255,58538693829855208,0) xs } := ⟨[(5991737855,130388672341291333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_6 : { xs : List Point // Path 147926426347074375 (5991737855,130388672341291333,1) xs } := ⟨[(6971718600,37439520317874431,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_7 : { xs : List Point // Path 147926426347074375 (6971718600,37439520317874431,1) xs } := ⟨[(7443235800,139344391801414556,0),(7678994400,116333614369647431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_8 : { xs : List Point // Path 147926426347074375 (7678994400,116333614369647431,0) xs } := ⟨[(10204979400,38848343425941806,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_9 : { xs : List Point // Path 147926426347074375 (10204979400,38848343425941806,1) xs } := ⟨[(10609137000,20533643021065931,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb347 : Orbit := (147926426347074375,20533643021065931,q347_0.1 ++ (q347_1.1 ++ (q347_2.1 ++ (q347_3.1 ++ (q347_4.1 ++ (q347_5.1 ++ (q347_6.1 ++ (q347_7.1 ++ (q347_8.1 ++ (q347_9.1))))))))))
private lemma orb347_ok : OrbitValid orb347 := ⟨by decide, by decide, Path.trans (q347_0.2) (Path.trans (q347_1.2) (Path.trans (q347_2.2) (Path.trans (q347_3.2) (Path.trans (q347_4.2) (Path.trans (q347_5.2) (Path.trans (q347_6.2) (Path.trans (q347_7.2) (Path.trans (q347_8.2) (q347_9.2))))))))), by decide +kernel⟩
private def q348_0 : { xs : List Point // Path 147926426347074375 (0,24195840639270056,0) xs } := ⟨[(220244855,136818399938584333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_1 : { xs : List Point // Path 147926426347074375 (220244855,136818399938584333,0) xs } := ⟨[(1399037855,5328243185629333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_2 : { xs : List Point // Path 147926426347074375 (1399037855,5328243185629333,0) xs } := ⟨[(1836875255,100188999128832583,0),(1904234855,12372358725966208,1),(2106313655,44775290211515833,0),(2357586000,89940919015747556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_3 : { xs : List Point // Path 147926426347074375 (2357586000,89940919015747556,0) xs } := ⟨[(2627024400,127039927528188431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_4 : { xs : List Point // Path 147926426347074375 (2627024400,127039927528188431,0) xs } := ⟨[(3621904655,65907636832526458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_5 : { xs : List Point // Path 147926426347074375 (3621904655,65907636832526458,0) xs } := ⟨[(5388768000,26543879152715681,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_6 : { xs : List Point // Path 147926426347074375 (5388768000,26543879152715681,0) xs } := ⟨[(5979490655,98780176020765208,0),(6096043800,105437973204488681,1),(6163403400,77731118745830306,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_7 : { xs : List Point // Path 147926426347074375 (6163403400,77731118745830306,1) xs } := ⟨[(7274836800,138310512392727431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_8 : { xs : List Point // Path 147926426347074375 (7274836800,138310512392727431,0) xs } := ⟨[(8622028800,27952702260783056,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_9 : { xs : List Point // Path 147926426347074375 (8622028800,27952702260783056,1) xs } := ⟨[(8909633255,50880190346474458,1),(8925147000,125161496717431931,0),(9179071655,143392907776232083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_10 : { xs : List Point // Path 147926426347074375 (9179071655,143392907776232083,1) xs } := ⟨[(10609137000,24195840639270056,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb348 : Orbit := (147926426347074375,24195840639270056,q348_0.1 ++ (q348_1.1 ++ (q348_2.1 ++ (q348_3.1 ++ (q348_4.1 ++ (q348_5.1 ++ (q348_6.1 ++ (q348_7.1 ++ (q348_8.1 ++ (q348_9.1 ++ (q348_10.1)))))))))))
private lemma orb348_ok : OrbitValid orb348 := ⟨by decide, by decide, Path.trans (q348_0.2) (Path.trans (q348_1.2) (Path.trans (q348_2.2) (Path.trans (q348_3.2) (Path.trans (q348_4.2) (Path.trans (q348_5.2) (Path.trans (q348_6.2) (Path.trans (q348_7.2) (Path.trans (q348_8.2) (Path.trans (q348_9.2) (q348_10.2)))))))))), by decide +kernel⟩
private def q349_0 : { xs : List Point // Path 147926426347074375 (0,27614881699955306,0) xs } := ⟨[(67359600,147834453588371306,1),(945891455,97894789166288083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_1 : { xs : List Point // Path 147926426347074375 (945891455,97894789166288083,0) xs } := ⟨[(1111433400,88194275346852431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_2 : { xs : List Point // Path 147926426347074375 (1111433400,88194275346852431,0) xs } := ⟨[(3132221400,144547199669547431,1)], checkPathQM_sound (by decide +kernel)⟩
private def q349_3 : { xs : List Point // Path 147926426347074375 (3132221400,144547199669547431,1) xs } := ⟨[(3233260800,29023704808022681,1),(3471876455,133115366867972458,1),(3536379000,126232499264671556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_4 : { xs : List Point // Path 147926426347074375 (3536379000,126232499264671556,0) xs } := ⟨[(6098900855,110574197138894458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_5 : { xs : List Point // Path 147926426347074375 (6098900855,110574197138894458,0) xs } := ⟨[(6536738255,57508526735023333,1),(7008255455,34497749303256208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_6 : { xs : List Point // Path 147926426347074375 (7008255455,34497749303256208,0) xs } := ⟨[(9433201055,127480074435702958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q349_7 : { xs : List Point // Path 147926426347074375 (9433201055,127480074435702958,1) xs } := ⟨[(9635279855,11956579574178208,0),(10204979400,45929582104831181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q349_8 : { xs : List Point // Path 147926426347074375 (10204979400,45929582104831181,1) xs } := ⟨[(10609137000,27614881699955306,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb349 : Orbit := (147926426347074375,27614881699955306,q349_0.1 ++ (q349_1.1 ++ (q349_2.1 ++ (q349_3.1 ++ (q349_4.1 ++ (q349_5.1 ++ (q349_6.1 ++ (q349_7.1 ++ (q349_8.1)))))))))
private lemma orb349_ok : OrbitValid orb349 := ⟨by decide, by decide, Path.trans (q349_0.2) (Path.trans (q349_1.2) (Path.trans (q349_2.2) (Path.trans (q349_3.2) (Path.trans (q349_4.2) (Path.trans (q349_5.2) (Path.trans (q349_6.2) (Path.trans (q349_7.2) (q349_8.2)))))))), by decide +kernel⟩
private def q350_0 : { xs : List Point // Path 147926426347074375 (0,42709149835401806,0) xs } := ⟨[(336798000,52101303889184306,1)], checkPathQM_sound (by decide +kernel)⟩
private def q350_1 : { xs : List Point // Path 147926426347074375 (336798000,52101303889184306,1) xs } := ⟨[(1582950600,57266988618764681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q350_2 : { xs : List Point // Path 147926426347074375 (1582950600,57266988618764681,1) xs } := ⟨[(2458625400,140857159697428931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q350_3 : { xs : List Point // Path 147926426347074375 (2458625400,140857159697428931,1) xs } := ⟨[(2856454655,99572755028861083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_4 : { xs : List Point // Path 147926426347074375 (2856454655,99572755028861083,0) xs } := ⟨[(3597410255,21148268679777208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_5 : { xs : List Point // Path 147926426347074375 (3597410255,21148268679777208,0) xs } := ⟨[(4304686055,60595315705663708,1)], checkPathQM_sound (by decide +kernel)⟩
private def q350_6 : { xs : List Point // Path 147926426347074375 (4304686055,60595315705663708,1) xs } := ⟨[(4809883055,67639431246000583,0),(4816211400,58675811726832056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_7 : { xs : List Point // Path 147926426347074375 (4816211400,58675811726832056,0) xs } := ⟨[(6056035655,144185486784327958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q350_8 : { xs : List Point // Path 147926426347074375 (6056035655,144185486784327958,1) xs } := ⟨[(6258114455,28661991922803208,1),(6500201400,105636581995744556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_9 : { xs : List Point // Path 147926426347074375 (6500201400,105636581995744556,0) xs } := ⟨[(8083152000,120194420779107431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_10 : { xs : List Point // Path 147926426347074375 (8083152000,120194420779107431,0) xs } := ⟨[(8413621655,29131599625492333,0),(8790427800,51162088483806056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_11 : { xs : List Point // Path 147926426347074375 (8790427800,51162088483806056,0) xs } := ⟨[(9929212655,50263946246502958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_12 : { xs : List Point // Path 147926426347074375 (9929212655,50263946246502958,0) xs } := ⟨[(10036580400,56327773213386431,0),(10535449055,147472740703151833,0),(10609137000,42709149835401806,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb350 : Orbit := (147926426347074375,42709149835401806,q350_0.1 ++ (q350_1.1 ++ (q350_2.1 ++ (q350_3.1 ++ (q350_4.1 ++ (q350_5.1 ++ (q350_6.1 ++ (q350_7.1 ++ (q350_8.1 ++ (q350_9.1 ++ (q350_10.1 ++ (q350_11.1 ++ (q350_12.1)))))))))))))
private lemma orb350_ok : OrbitValid orb350 := ⟨by decide, by decide, Path.trans (q350_0.2) (Path.trans (q350_1.2) (Path.trans (q350_2.2) (Path.trans (q350_3.2) (Path.trans (q350_4.2) (Path.trans (q350_5.2) (Path.trans (q350_6.2) (Path.trans (q350_7.2) (Path.trans (q350_8.2) (Path.trans (q350_9.2) (Path.trans (q350_10.2) (Path.trans (q350_11.2) (q350_12.2)))))))))))), by decide +kernel⟩
private def orbList_0 : List Orbit := [orb0,orb1,orb2,orb3,orb4,orb5,orb6,orb7,orb8,orb9,orb10,orb11,orb12]
private def orbList_0_ok_box : PLift (∀ o ∈ orbList_0, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_1 : List Orbit := [orb13]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o := by intro o ho; rw [List.mem_singleton.mp ho]; exact orb13_ok
private def orbList_2 : List Orbit := [orb14,orb15,orb16,orb17,orb18,orb19,orb20,orb21,orb22,orb23,orb24,orb25]
private def orbList_2_ok_box : PLift (∀ o ∈ orbList_2, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_3 : List Orbit := [orb26,orb27,orb28,orb29,orb30,orb31,orb32,orb33,orb34,orb35,orb36,orb37,orb38]
private def orbList_3_ok_box : PLift (∀ o ∈ orbList_3, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_4 : List Orbit := [orb39,orb40,orb41,orb42,orb43,orb44,orb45,orb46,orb47,orb48,orb49,orb50,orb51]
private def orbList_4_ok_box : PLift (∀ o ∈ orbList_4, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_5 : List Orbit := [orb52,orb53,orb54,orb55,orb56,orb57,orb58,orb59]
private def orbList_5_ok_box : PLift (∀ o ∈ orbList_5, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_6 : List Orbit := [orb60,orb61,orb62,orb63,orb64,orb65,orb66,orb67,orb68,orb69]
private lemma orbList_6_ok : ∀ o ∈ orbList_6, OrbitValid o := List.forall_mem_cons.mpr ⟨orb60_ok, List.forall_mem_cons.mpr ⟨orb61_ok, List.forall_mem_cons.mpr ⟨orb62_ok, List.forall_mem_cons.mpr ⟨orb63_ok, List.forall_mem_cons.mpr ⟨orb64_ok, List.forall_mem_cons.mpr ⟨orb65_ok, List.forall_mem_cons.mpr ⟨orb66_ok, List.forall_mem_cons.mpr ⟨orb67_ok, List.forall_mem_cons.mpr ⟨orb68_ok, List.forall_mem_cons.mpr ⟨orb69_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbList_7 : List Orbit := [orb70,orb71,orb72,orb73]
private def orbList_7_ok_box : PLift (∀ o ∈ orbList_7, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_8 : List Orbit := [orb74,orb75,orb76,orb77]
private def orbList_8_ok_box : PLift (∀ o ∈ orbList_8, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_9 : List Orbit := [orb78,orb79,orb80,orb81]
private def orbList_9_ok_box : PLift (∀ o ∈ orbList_9, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_10 : List Orbit := [orb82,orb83,orb84,orb85]
private def orbList_10_ok_box : PLift (∀ o ∈ orbList_10, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_11 : List Orbit := [orb86,orb87,orb88,orb89]
private def orbList_11_ok_box : PLift (∀ o ∈ orbList_11, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_12 : List Orbit := [orb90,orb91,orb92,orb93]
private def orbList_12_ok_box : PLift (∀ o ∈ orbList_12, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_13 : List Orbit := [orb94,orb95,orb96,orb97]
private def orbList_13_ok_box : PLift (∀ o ∈ orbList_13, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_14 : List Orbit := [orb98,orb99,orb100,orb101]
private def orbList_14_ok_box : PLift (∀ o ∈ orbList_14, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_15 : List Orbit := [orb102,orb103,orb104,orb105]
private def orbList_15_ok_box : PLift (∀ o ∈ orbList_15, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_16 : List Orbit := [orb106,orb107,orb108,orb109,orb110,orb111,orb112,orb113,orb114,orb115]
private def orbList_16_ok_box : PLift (∀ o ∈ orbList_16, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_17 : List Orbit := [orb116,orb117,orb118,orb119,orb120,orb121,orb122]
private def orbList_17_ok_box : PLift (∀ o ∈ orbList_17, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_18 : List Orbit := [orb123,orb124]
private def orbList_18_ok_box : PLift (∀ o ∈ orbList_18, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_19 : List Orbit := [orb125,orb126]
private def orbList_19_ok_box : PLift (∀ o ∈ orbList_19, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_20 : List Orbit := [orb127,orb128]
private def orbList_20_ok_box : PLift (∀ o ∈ orbList_20, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_21 : List Orbit := [orb129,orb130]
private def orbList_21_ok_box : PLift (∀ o ∈ orbList_21, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_22 : List Orbit := [orb131,orb132]
private def orbList_22_ok_box : PLift (∀ o ∈ orbList_22, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_23 : List Orbit := [orb133,orb134]
private def orbList_23_ok_box : PLift (∀ o ∈ orbList_23, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_24 : List Orbit := [orb135,orb136]
private def orbList_24_ok_box : PLift (∀ o ∈ orbList_24, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_25 : List Orbit := [orb137,orb138]
private def orbList_25_ok_box : PLift (∀ o ∈ orbList_25, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_26 : List Orbit := [orb139,orb140]
private def orbList_26_ok_box : PLift (∀ o ∈ orbList_26, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_27 : List Orbit := [orb141,orb142]
private def orbList_27_ok_box : PLift (∀ o ∈ orbList_27, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_28 : List Orbit := [orb143,orb144]
private def orbList_28_ok_box : PLift (∀ o ∈ orbList_28, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_29 : List Orbit := [orb145,orb146]
private def orbList_29_ok_box : PLift (∀ o ∈ orbList_29, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_30 : List Orbit := [orb147,orb148]
private def orbList_30_ok_box : PLift (∀ o ∈ orbList_30, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_31 : List Orbit := [orb149,orb150]
private def orbList_31_ok_box : PLift (∀ o ∈ orbList_31, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_32 : List Orbit := [orb151,orb152]
private def orbList_32_ok_box : PLift (∀ o ∈ orbList_32, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_33 : List Orbit := [orb153,orb154]
private def orbList_33_ok_box : PLift (∀ o ∈ orbList_33, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_34 : List Orbit := [orb155,orb156]
private def orbList_34_ok_box : PLift (∀ o ∈ orbList_34, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_35 : List Orbit := [orb157,orb158]
private def orbList_35_ok_box : PLift (∀ o ∈ orbList_35, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_36 : List Orbit := [orb159,orb160]
private def orbList_36_ok_box : PLift (∀ o ∈ orbList_36, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_37 : List Orbit := [orb161,orb162]
private def orbList_37_ok_box : PLift (∀ o ∈ orbList_37, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_38 : List Orbit := [orb163,orb164,orb165]
private def orbList_38_ok_box : PLift (∀ o ∈ orbList_38, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_39 : List Orbit := [orb166,orb167,orb168,orb169]
private def orbList_39_ok_box : PLift (∀ o ∈ orbList_39, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_40 : List Orbit := [orb170,orb171,orb172,orb173]
private def orbList_40_ok_box : PLift (∀ o ∈ orbList_40, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_41 : List Orbit := [orb174,orb175,orb176,orb177]
private def orbList_41_ok_box : PLift (∀ o ∈ orbList_41, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_42 : List Orbit := [orb178,orb179,orb180,orb181]
private def orbList_42_ok_box : PLift (∀ o ∈ orbList_42, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_43 : List Orbit := [orb182,orb183,orb184,orb185]
private def orbList_43_ok_box : PLift (∀ o ∈ orbList_43, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_44 : List Orbit := [orb186,orb187,orb188,orb189]
private def orbList_44_ok_box : PLift (∀ o ∈ orbList_44, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_45 : List Orbit := [orb190,orb191,orb192,orb193]
private def orbList_45_ok_box : PLift (∀ o ∈ orbList_45, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_46 : List Orbit := [orb194,orb195,orb196,orb197]
private def orbList_46_ok_box : PLift (∀ o ∈ orbList_46, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_47 : List Orbit := [orb198,orb199,orb200,orb201]
private def orbList_47_ok_box : PLift (∀ o ∈ orbList_47, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_48 : List Orbit := [orb202,orb203,orb204,orb205]
private def orbList_48_ok_box : PLift (∀ o ∈ orbList_48, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_49 : List Orbit := [orb206,orb207]
private def orbList_49_ok_box : PLift (∀ o ∈ orbList_49, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_50 : List Orbit := [orb208]
private def orbList_50_ok_box : PLift (∀ o ∈ orbList_50, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_51 : List Orbit := [orb209]
private def orbList_51_ok_box : PLift (∀ o ∈ orbList_51, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_52 : List Orbit := [orb210]
private def orbList_52_ok_box : PLift (∀ o ∈ orbList_52, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_53 : List Orbit := [orb211]
private def orbList_53_ok_box : PLift (∀ o ∈ orbList_53, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_54 : List Orbit := [orb212]
private def orbList_54_ok_box : PLift (∀ o ∈ orbList_54, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_55 : List Orbit := [orb213]
private def orbList_55_ok_box : PLift (∀ o ∈ orbList_55, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_56 : List Orbit := [orb214]
private def orbList_56_ok_box : PLift (∀ o ∈ orbList_56, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_57 : List Orbit := [orb215]
private def orbList_57_ok_box : PLift (∀ o ∈ orbList_57, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_58 : List Orbit := [orb216]
private def orbList_58_ok_box : PLift (∀ o ∈ orbList_58, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_59 : List Orbit := [orb217]
private def orbList_59_ok_box : PLift (∀ o ∈ orbList_59, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_60 : List Orbit := [orb218]
private def orbList_60_ok_box : PLift (∀ o ∈ orbList_60, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_61 : List Orbit := [orb219]
private def orbList_61_ok_box : PLift (∀ o ∈ orbList_61, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_62 : List Orbit := [orb220]
private def orbList_62_ok_box : PLift (∀ o ∈ orbList_62, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_63 : List Orbit := [orb221]
private def orbList_63_ok_box : PLift (∀ o ∈ orbList_63, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_64 : List Orbit := [orb222]
private def orbList_64_ok_box : PLift (∀ o ∈ orbList_64, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_65 : List Orbit := [orb223]
private def orbList_65_ok_box : PLift (∀ o ∈ orbList_65, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_66 : List Orbit := [orb224]
private def orbList_66_ok_box : PLift (∀ o ∈ orbList_66, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_67 : List Orbit := [orb225]
private def orbList_67_ok_box : PLift (∀ o ∈ orbList_67, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_68 : List Orbit := [orb226]
private def orbList_68_ok_box : PLift (∀ o ∈ orbList_68, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_69 : List Orbit := [orb227]
private def orbList_69_ok_box : PLift (∀ o ∈ orbList_69, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_70 : List Orbit := [orb228]
private def orbList_70_ok_box : PLift (∀ o ∈ orbList_70, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_71 : List Orbit := [orb229,orb230]
private def orbList_71_ok_box : PLift (∀ o ∈ orbList_71, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_72 : List Orbit := [orb231,orb232]
private def orbList_72_ok_box : PLift (∀ o ∈ orbList_72, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_73 : List Orbit := [orb233,orb234]
private def orbList_73_ok_box : PLift (∀ o ∈ orbList_73, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_74 : List Orbit := [orb235,orb236]
private def orbList_74_ok_box : PLift (∀ o ∈ orbList_74, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_75 : List Orbit := [orb237,orb238]
private def orbList_75_ok_box : PLift (∀ o ∈ orbList_75, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_76 : List Orbit := [orb239]
private def orbList_76_ok_box : PLift (∀ o ∈ orbList_76, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_77 : List Orbit := [orb240,orb241,orb242,orb243,orb244,orb245,orb246,orb247,orb248,orb249,orb250,orb251,orb252,orb253,orb254,orb255,orb256,orb257,orb258,orb259,orb260,orb261,orb262,orb263,orb264,orb265,orb266,orb267,orb268,orb269,orb270,orb271,orb272,orb273,orb274,orb275,orb276,orb277,orb278,orb279,orb280,orb281,orb282,orb283,orb284,orb285,orb286,orb287,orb288,orb289,orb290,orb291,orb292,orb293,orb294,orb295,orb296,orb297,orb298,orb299,orb300,orb301,orb302,orb303,orb304,orb305,orb306,orb307,orb308,orb309,orb310,orb311,orb312,orb313,orb314,orb315,orb316,orb317,orb318,orb319,orb320,orb321,orb322,orb323,orb324,orb325,orb326,orb327,orb328,orb329,orb330,orb331,orb332,orb333,orb334,orb335,orb336,orb337,orb338,orb339,orb340,orb341,orb342,orb343,orb344,orb345,orb346,orb347,orb348,orb349,orb350]
private lemma orbList_77_ok : ∀ o ∈ orbList_77, OrbitValid o := List.forall_mem_cons.mpr ⟨orb240_ok, List.forall_mem_cons.mpr ⟨orb241_ok, List.forall_mem_cons.mpr ⟨orb242_ok, List.forall_mem_cons.mpr ⟨orb243_ok, List.forall_mem_cons.mpr ⟨orb244_ok, List.forall_mem_cons.mpr ⟨orb245_ok, List.forall_mem_cons.mpr ⟨orb246_ok, List.forall_mem_cons.mpr ⟨orb247_ok, List.forall_mem_cons.mpr ⟨orb248_ok, List.forall_mem_cons.mpr ⟨orb249_ok, List.forall_mem_cons.mpr ⟨orb250_ok, List.forall_mem_cons.mpr ⟨orb251_ok, List.forall_mem_cons.mpr ⟨orb252_ok, List.forall_mem_cons.mpr ⟨orb253_ok, List.forall_mem_cons.mpr ⟨orb254_ok, List.forall_mem_cons.mpr ⟨orb255_ok, List.forall_mem_cons.mpr ⟨orb256_ok, List.forall_mem_cons.mpr ⟨orb257_ok, List.forall_mem_cons.mpr ⟨orb258_ok, List.forall_mem_cons.mpr ⟨orb259_ok, List.forall_mem_cons.mpr ⟨orb260_ok, List.forall_mem_cons.mpr ⟨orb261_ok, List.forall_mem_cons.mpr ⟨orb262_ok, List.forall_mem_cons.mpr ⟨orb263_ok, List.forall_mem_cons.mpr ⟨orb264_ok, List.forall_mem_cons.mpr ⟨orb265_ok, List.forall_mem_cons.mpr ⟨orb266_ok, List.forall_mem_cons.mpr ⟨orb267_ok, List.forall_mem_cons.mpr ⟨orb268_ok, List.forall_mem_cons.mpr ⟨orb269_ok, List.forall_mem_cons.mpr ⟨orb270_ok, List.forall_mem_cons.mpr ⟨orb271_ok, List.forall_mem_cons.mpr ⟨orb272_ok, List.forall_mem_cons.mpr ⟨orb273_ok, List.forall_mem_cons.mpr ⟨orb274_ok, List.forall_mem_cons.mpr ⟨orb275_ok, List.forall_mem_cons.mpr ⟨orb276_ok, List.forall_mem_cons.mpr ⟨orb277_ok, List.forall_mem_cons.mpr ⟨orb278_ok, List.forall_mem_cons.mpr ⟨orb279_ok, List.forall_mem_cons.mpr ⟨orb280_ok, List.forall_mem_cons.mpr ⟨orb281_ok, List.forall_mem_cons.mpr ⟨orb282_ok, List.forall_mem_cons.mpr ⟨orb283_ok, List.forall_mem_cons.mpr ⟨orb284_ok, List.forall_mem_cons.mpr ⟨orb285_ok, List.forall_mem_cons.mpr ⟨orb286_ok, List.forall_mem_cons.mpr ⟨orb287_ok, List.forall_mem_cons.mpr ⟨orb288_ok, List.forall_mem_cons.mpr ⟨orb289_ok, List.forall_mem_cons.mpr ⟨orb290_ok, List.forall_mem_cons.mpr ⟨orb291_ok, List.forall_mem_cons.mpr ⟨orb292_ok, List.forall_mem_cons.mpr ⟨orb293_ok, List.forall_mem_cons.mpr ⟨orb294_ok, List.forall_mem_cons.mpr ⟨orb295_ok, List.forall_mem_cons.mpr ⟨orb296_ok, List.forall_mem_cons.mpr ⟨orb297_ok, List.forall_mem_cons.mpr ⟨orb298_ok, List.forall_mem_cons.mpr ⟨orb299_ok, List.forall_mem_cons.mpr ⟨orb300_ok, List.forall_mem_cons.mpr ⟨orb301_ok, List.forall_mem_cons.mpr ⟨orb302_ok, List.forall_mem_cons.mpr ⟨orb303_ok, List.forall_mem_cons.mpr ⟨orb304_ok, List.forall_mem_cons.mpr ⟨orb305_ok, List.forall_mem_cons.mpr ⟨orb306_ok, List.forall_mem_cons.mpr ⟨orb307_ok, List.forall_mem_cons.mpr ⟨orb308_ok, List.forall_mem_cons.mpr ⟨orb309_ok, List.forall_mem_cons.mpr ⟨orb310_ok, List.forall_mem_cons.mpr ⟨orb311_ok, List.forall_mem_cons.mpr ⟨orb312_ok, List.forall_mem_cons.mpr ⟨orb313_ok, List.forall_mem_cons.mpr ⟨orb314_ok, List.forall_mem_cons.mpr ⟨orb315_ok, List.forall_mem_cons.mpr ⟨orb316_ok, List.forall_mem_cons.mpr ⟨orb317_ok, List.forall_mem_cons.mpr ⟨orb318_ok, List.forall_mem_cons.mpr ⟨orb319_ok, List.forall_mem_cons.mpr ⟨orb320_ok, List.forall_mem_cons.mpr ⟨orb321_ok, List.forall_mem_cons.mpr ⟨orb322_ok, List.forall_mem_cons.mpr ⟨orb323_ok, List.forall_mem_cons.mpr ⟨orb324_ok, List.forall_mem_cons.mpr ⟨orb325_ok, List.forall_mem_cons.mpr ⟨orb326_ok, List.forall_mem_cons.mpr ⟨orb327_ok, List.forall_mem_cons.mpr ⟨orb328_ok, List.forall_mem_cons.mpr ⟨orb329_ok, List.forall_mem_cons.mpr ⟨orb330_ok, List.forall_mem_cons.mpr ⟨orb331_ok, List.forall_mem_cons.mpr ⟨orb332_ok, List.forall_mem_cons.mpr ⟨orb333_ok, List.forall_mem_cons.mpr ⟨orb334_ok, List.forall_mem_cons.mpr ⟨orb335_ok, List.forall_mem_cons.mpr ⟨orb336_ok, List.forall_mem_cons.mpr ⟨orb337_ok, List.forall_mem_cons.mpr ⟨orb338_ok, List.forall_mem_cons.mpr ⟨orb339_ok, List.forall_mem_cons.mpr ⟨orb340_ok, List.forall_mem_cons.mpr ⟨orb341_ok, List.forall_mem_cons.mpr ⟨orb342_ok, List.forall_mem_cons.mpr ⟨orb343_ok, List.forall_mem_cons.mpr ⟨orb344_ok, List.forall_mem_cons.mpr ⟨orb345_ok, List.forall_mem_cons.mpr ⟨orb346_ok, List.forall_mem_cons.mpr ⟨orb347_ok, List.forall_mem_cons.mpr ⟨orb348_ok, List.forall_mem_cons.mpr ⟨orb349_ok, List.forall_mem_cons.mpr ⟨orb350_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73 ++ (orbList_74 ++ (orbList_75 ++ (orbList_76 ++ (orbList_77)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o := forall_append orbList_0_ok_box.down (forall_append orbList_1_ok (forall_append orbList_2_ok_box.down (forall_append orbList_3_ok_box.down (forall_append orbList_4_ok_box.down (forall_append orbList_5_ok_box.down (forall_append orbList_6_ok (forall_append orbList_7_ok_box.down (forall_append orbList_8_ok_box.down (forall_append orbList_9_ok_box.down (forall_append orbList_10_ok_box.down (forall_append orbList_11_ok_box.down (forall_append orbList_12_ok_box.down (forall_append orbList_13_ok_box.down (forall_append orbList_14_ok_box.down (forall_append orbList_15_ok_box.down (forall_append orbList_16_ok_box.down (forall_append orbList_17_ok_box.down (forall_append orbList_18_ok_box.down (forall_append orbList_19_ok_box.down (forall_append orbList_20_ok_box.down (forall_append orbList_21_ok_box.down (forall_append orbList_22_ok_box.down (forall_append orbList_23_ok_box.down (forall_append orbList_24_ok_box.down (forall_append orbList_25_ok_box.down (forall_append orbList_26_ok_box.down (forall_append orbList_27_ok_box.down (forall_append orbList_28_ok_box.down (forall_append orbList_29_ok_box.down (forall_append orbList_30_ok_box.down (forall_append orbList_31_ok_box.down (forall_append orbList_32_ok_box.down (forall_append orbList_33_ok_box.down (forall_append orbList_34_ok_box.down (forall_append orbList_35_ok_box.down (forall_append orbList_36_ok_box.down (forall_append orbList_37_ok_box.down (forall_append orbList_38_ok_box.down (forall_append orbList_39_ok_box.down (forall_append orbList_40_ok_box.down (forall_append orbList_41_ok_box.down (forall_append orbList_42_ok_box.down (forall_append orbList_43_ok_box.down (forall_append orbList_44_ok_box.down (forall_append orbList_45_ok_box.down (forall_append orbList_46_ok_box.down (forall_append orbList_47_ok_box.down (forall_append orbList_48_ok_box.down (forall_append orbList_49_ok_box.down (forall_append orbList_50_ok_box.down (forall_append orbList_51_ok_box.down (forall_append orbList_52_ok_box.down (forall_append orbList_53_ok_box.down (forall_append orbList_54_ok_box.down (forall_append orbList_55_ok_box.down (forall_append orbList_56_ok_box.down (forall_append orbList_57_ok_box.down (forall_append orbList_58_ok_box.down (forall_append orbList_59_ok_box.down (forall_append orbList_60_ok_box.down (forall_append orbList_61_ok_box.down (forall_append orbList_62_ok_box.down (forall_append orbList_63_ok_box.down (forall_append orbList_64_ok_box.down (forall_append orbList_65_ok_box.down (forall_append orbList_66_ok_box.down (forall_append orbList_67_ok_box.down (forall_append orbList_68_ok_box.down (forall_append orbList_69_ok_box.down (forall_append orbList_70_ok_box.down (forall_append orbList_71_ok_box.down (forall_append orbList_72_ok_box.down (forall_append orbList_73_ok_box.down (forall_append orbList_74_ok_box.down (forall_append orbList_75_ok_box.down (forall_append orbList_76_ok_box.down (orbList_77_ok)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private def rowChunk_0_box : PLift (checkRows orbitTable [1708,1714,1724,1730,1744,1752,1760,1764,1773,1787] [[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,5,1),(230,19,11),(296,14,11),(314,9,8),(74,6,1),(254,21,19),(212,29,21),(264,29,28),(33,0,4),(63,7,3),(258,5,2),(242,24,20),(167,8,1),(224,4,26),(309,18,17),(286,26,22),(150,2,7),(334,27,23),(332,0,38),(328,0,105),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,1,4),(232,6,2),(289,8,6),(310,0,12),(76,0,2),(272,11,9),(222,15,13),(268,9,8),(28,4,1),(62,7,5),(283,9,8),(241,10,9),(194,0,7),(211,0,12),(317,10,9),(298,6,5),(147,4,3),(344,0,17),(350,16,15),(328,0,107),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,6,1),(235,5,3),(292,8,7),(318,9,8),(93,0,6),(255,9,8),(219,18,16),(245,8,7),(50,6,1),(64,0,11),(251,0,14),(249,17,16),(166,1,8),(208,15,14),(316,9,8),(303,0,17),(141,8,7),(342,21,20),(336,20,19),(328,0,108),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,7,1),(230,3,2),(296,6,5),(314,6,5),(79,4,3),(254,26,25),(212,13,12),(264,12,11),(18,3,2),(63,0,19),(258,12,11),(242,14,13),(182,5,4),(224,23,22),(309,15,14),(286,2,1),(151,3,2),(334,11,10),(332,36,35),(328,0,109),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,6,2),(238,4,7),(291,11,12),(308,2,3),(100,0,2),(257,3,4),(210,0,2),(244,17,18),(22,2,3),(65,5,7),(282,13,14),(269,11,12),(177,7,2),(215,0,2),(324,8,9),(284,5,6),(130,1,3),(335,11,12),(341,20,21),(328,0,1),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,2,1),(230,5,8),(296,18,19),(314,21,2),(99,0,5),(254,30,32),(212,38,4),(264,23,25),(15,6,5),(63,16,17),(258,22,23),(242,4,6),(164,2,9),(224,13,19),(309,8,11),(286,8,13),(140,5,9),(334,33,34),(332,29,30),(328,0,2),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(116,6,1),(234,3,8),(293,0,3),(321,10,11),(81,0,5),(263,13,14),(207,7,10),(275,6,7),(25,1,2),(67,5,6),(279,4,5),(267,2,4),(178,6,5),(225,3,6),(327,2,3),(295,2,6),(123,3,6),(340,4,5),(329,13,14),(328,0,3),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(117,0,4),(239,2,7),(297,0,4),(326,3,4),(85,0,3),(266,8,9),(217,11,15),(262,6,8),(24,2,1),(60,7,8),(278,2,3),(280,12,13),(179,3,2),(227,0,3),(313,7,8),(288,4,9),(135,1,3),(331,10,11),(347,7,8),(328,0,4),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,4,2),(237,0,8),(305,3,5),(322,4,6),(72,1,3),(265,0,3),(228,14,7),(250,6,7),(21,3,1),(69,0,1),(277,0,1),(253,9,12),(184,7,3),(223,1,3),(319,4,6),(302,3,7),(126,2,5),(333,0,1),(348,16,17),(328,0,5),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(115,3,2),(229,5,3),(285,0,2),(311,0,1),(70,2,4),(248,5,8),(218,1,8),(252,0,4),(46,0,2),(61,4,6),(273,7,9),(259,8,9),(186,0,4),(221,8,2),(315,2,3),(299,8,1),(122,2,1),(339,7,8),(349,4,6),(328,0,6),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_1_box : PLift (checkRows orbitTable [1799,1838,1891,1918,1934,1938,1958,1968,1970,1983] [[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,4,2),(238,1,2),(291,3,8),(308,4,6),(100,6,5),(257,17,19),(210,10,1),(244,0,1),(22,4,1),(65,5,10),(282,11,14),(269,8,10),(177,0,8),(215,6,15),(324,10,12),(284,14,3),(130,6,5),(335,13,15),(341,3,5),(328,0,7),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,4,1),(233,1,7),(290,8,4),(306,1,3),(84,1,2),(243,2,3),(209,0,15),(260,2,5),(47,0,1),(66,0,2),(247,11,12),(246,0,1),(169,2,3),(226,10,8),(312,5,7),(294,1,7),(131,0,2),(346,6,7),(345,0,2),(328,0,8),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,4,1),(231,0,7),(304,7,3),(320,10,1),(59,0,1),(256,5,11),(216,10,1),(271,8,11),(14,0,1),(13,8,13),(261,5,7),(270,14,17),(174,0,1),(214,3,8),(323,1,5),(287,9,6),(148,0,1),(337,13,16),(343,2,3),(328,0,9),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(117,0,4),(239,8,7),(297,0,11),(326,9,4),(82,1,2),(266,2,5),(217,14,5),(262,12,14),(49,0,1),(60,4,10),(278,8,10),(280,1,4),(191,0,3),(227,0,7),(313,1,8),(288,12,11),(155,2,1),(331,15,1),(347,6,10),(328,0,10),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,0,4),(232,3,7),(289,3,4),(310,4,7),(76,3,1),(272,6,7),(222,14,5),(268,14,4),(28,0,3),(62,7,1),(283,6,8),(241,17,5),(194,5,1),(211,3,10),(317,1,4),(298,8,9),(147,0,5),(344,3,5),(350,8,9),(328,0,11),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,0,2),(237,3,6),(305,6,7),(322,8,1),(72,0,6),(265,2,7),(228,10,1),(250,0,3),(21,0,4),(69,0,6),(277,8,1),(253,2,5),(184,2,1),(223,0,6),(319,8,1),(302,8,9),(126,0,6),(333,3,5),(348,6,8),(328,0,12),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(116,4,1),(234,1,7),(293,2,5),(321,2,7),(94,0,1),(263,8,11),(207,15,9),(275,8,12),(51,0,1),(67,7,4),(279,6,11),(267,0,3),(185,0,1),(225,9,7),(327,7,12),(295,0,4),(146,0,1),(340,13,15),(329,6,11),(328,0,13),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,4,1),(231,12,7),(304,7,11),(320,8,1),(103,0,3),(256,16,7),(216,13,9),(271,17,5),(43,2,1),(13,6,2),(261,10,13),(270,8,11),(190,1,3),(214,3,2),(323,12,5),(287,5,8),(149,1,3),(337,6,8),(343,0,4),(328,0,14),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,3,1),(233,5,4),(290,2,7),(306,0,4),(75,2,1),(243,9,13),(209,9,7),(260,14,3),(37,0,1),(66,9,7),(247,0,3),(246,9,12),(192,0,3),(226,0,12),(312,4,8),(294,5,6),(144,2,1),(346,0,2),(345,3,4),(328,0,15),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,2,1),(230,9,8),(296,18,3),(314,13,2),(74,0,2),(254,1,13),(212,6,8),(264,18,30),(33,3,1),(63,7,1),(258,21,2),(242,1,11),(167,0,4),(224,13,14),(309,0,11),(286,15,25),(150,0,6),(334,30,36),(332,27,33),(328,0,16),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_2_box : PLift (checkRows orbitTable [2014,2042,2049,2075,2087,2090,2098,2124,2150,2152] [[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,0,1),(233,8,2),(290,5,9),(306,5,2),(91,0,1),(243,11,17),(209,14,3),(260,13,1),(19,4,1),(66,4,3),(247,10,1),(246,17,5),(168,6,1),(226,7,9),(312,9,6),(294,8,4),(133,5,6),(346,3,8),(345,15,17),(328,0,17),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(112,4,3),(236,5,3),(301,8,4),(307,2,7),(95,0,5),(240,12,2),(213,13,4),(281,1,5),(40,5,3),(68,7,8),(276,9,2),(274,3,7),(198,5,4),(220,8,10),(325,0,5),(300,2,10),(153,0,4),(338,8,11),(330,1,2),(328,0,18),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,0,1),(230,16,15),(296,10,4),(314,3,14),(96,0,1),(254,9,20),(212,0,23),(264,0,10),(42,3,1),(63,12,13),(258,0,9),(242,9,22),(193,0,1),(224,18,7),(309,12,1),(286,5,23),(163,0,2),(334,25,31),(332,9,17),(328,0,19),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(112,2,3),(236,2,4),(301,7,5),(307,4,9),(102,0,1),(240,7,13),(213,8,5),(281,10,2),(44,0,1),(68,0,1),(276,4,8),(274,5,9),(175,0,1),(220,0,9),(325,2,7),(300,8,4),(124,0,1),(338,3,4),(330,6,8),(328,0,20),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,4,1),(235,4,14),(292,0,12),(318,2,10),(73,1,3),(255,0,11),(219,14,11),(245,0,5),(29,0,3),(64,1,3),(251,5,9),(249,4,13),(171,4,5),(208,3,1),(316,2,10),(303,10,6),(142,1,3),(342,8,13),(336,22,2),(328,0,21),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(116,2,1),(234,6,2),(293,8,7),(321,12,9),(81,6,1),(263,0,6),(207,6,4),(275,1,10),(25,3,4),(67,5,8),(279,10,5),(267,9,14),(178,2,4),(225,13,12),(327,4,1),(295,5,3),(123,0,2),(340,6,10),(329,9,12),(328,0,22),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,5,1),(235,0,9),(292,4,3),(318,7,3),(77,0,4),(255,16,22),(219,22,20),(245,2,11),(23,4,3),(64,5,8),(251,7,11),(249,12,22),(176,5,1),(208,0,16),(316,7,3),(303,14,11),(157,3,5),(342,5,9),(336,6,12),(328,0,23),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,3,1),(233,3,4),(290,2,3),(306,6,4),(91,2,4),(243,1,8),(209,13,17),(260,0,9),(19,0,5),(66,4,8),(247,7,1),(246,11,2),(168,0,4),(226,0,4),(312,0,8),(294,9,10),(133,0,4),(346,5,11),(345,1,6),(328,0,24),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(115,1,2),(229,4,2),(285,3,5),(311,6,2),(86,1,2),(248,0,9),(218,12,6),(252,9,2),(56,0,1),(61,7,1),(273,0,4),(259,1,7),(187,2,3),(221,0,5),(315,0,4),(299,3,6),(145,1,2),(339,0,3),(349,7,8),(328,0,25),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(112,2,3),(236,0,4),(301,7,9),(307,3,9),(95,1,3),(240,4,11),(213,12,2),(281,4,11),(40,0,2),(68,7,2),(276,7,2),(274,0,6),(198,0,1),(220,0,7),(325,1,7),(300,3,6),(153,1,2),(338,9,13),(330,4,9),(328,0,26),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_3_box : PLift (checkRows orbitTable [2173,2180,2219,2229,2274,2291,2312,2332,2344,2347] [[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,3,2),(238,6,5),(291,14,4),(308,1,13),(88,0,3),(257,2,15),(210,13,5),(244,16,5),(17,1,2),(65,3,8),(282,2,8),(269,0,15),(183,5,4),(215,10,17),(324,7,4),(284,7,13),(161,2,4),(335,1,7),(341,13,19),(328,0,27),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,1,2),(237,2,1),(305,0,2),(322,9,3),(83,2,1),(265,15,10),(228,16,12),(250,1,5),(52,0,1),(69,7,2),(277,11,4),(253,6,17),(173,3,2),(223,10,4),(319,9,3),(302,13,6),(138,0,2),(333,15,2),(348,12,15),(328,0,28),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,3,1),(235,13,6),(292,6,14),(318,14,12),(93,7,9),(255,14,1),(219,8,3),(245,14,3),(50,3,7),(64,0,6),(251,8,14),(249,15,5),(166,5,7),(208,7,6),(316,14,12),(303,15,5),(141,0,1),(342,1,6),(336,1,5),(328,0,29),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(112,2,3),(236,8,4),(301,7,2),(307,0,9),(87,0,1),(240,0,8),(213,0,1),(281,0,9),(35,0,1),(68,4,3),(276,1,5),(274,8,2),(181,2,1),(220,0,1),(325,8,7),(300,0,9),(136,1,3),(338,5,7),(330,3,11),(328,0,30),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,0,1),(235,8,2),(292,13,9),(318,1,13),(93,4,1),(255,4,19),(219,15,1),(245,18,9),(50,5,4),(64,0,9),(251,6,14),(249,11,3),(166,6,3),(208,13,2),(316,1,13),(303,4,1),(141,6,4),(342,2,10),(336,3,9),(328,0,31),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,2,1),(230,14,8),(296,18,15),(314,4,2),(58,0,3),(254,4,27),(212,22,3),(264,2,19),(31,0,2),(63,11,10),(258,1,14),(242,18,5),(196,0,1),(224,13,3),(309,13,11),(286,14,11),(132,5,6),(334,15,29),(332,23,37),(328,0,32),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,4,2),(237,7,8),(305,3,4),(322,5,6),(105,0,4),(265,8,16),(228,11,4),(250,9,4),(39,4,2),(69,4,5),(277,3,9),(253,16,10),(180,2,1),(223,1,9),(319,5,6),(302,4,5),(125,4,1),(333,10,16),(348,13,1),(328,0,33),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(116,3,1),(234,5,10),(293,11,12),(321,0,1),(80,0,2),(263,10,7),(207,1,14),(275,2,13),(53,3,2),(67,2,3),(279,1,7),(267,12,7),(197,3,1),(225,11,8),(327,5,6),(295,10,13),(134,0,3),(340,2,8),(329,1,5),(328,0,34),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,2,1),(233,0,6),(290,0,1),(306,8,9),(91,6,3),(243,12,7),(209,12,10),(260,11,6),(19,2,3),(66,4,5),(247,4,1),(246,3,15),(168,3,7),(226,3,2),(312,2,3),(294,11,2),(133,3,2),(346,9,15),(345,11,16),(328,0,35),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(117,2,4),(239,10,4),(297,3,5),(326,8,11),(101,0,4),(266,0,12),(217,9,8),(262,10,4),(36,1,4),(60,9,11),(278,1,9),(280,9,6),(189,0,5),(227,6,4),(313,0,3),(288,13,2),(159,3,2),(331,5,12),(347,15,4),(328,0,36),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_4_box : PLift (checkRows orbitTable [2357,2362,2367,2373,2390,2402,2412,2439,2442,2459] [[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,0,1),(230,0,15),(296,10,16),(314,11,14),(99,1,3),(254,11,38),(212,15,18),(264,13,5),(15,7,1),(63,16,18),(258,7,23),(242,27,16),(164,10,11),(224,18,20),(309,20,1),(286,0,10),(140,0,1),(334,8,21),(332,6,20),(328,0,37),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,2,1),(235,1,11),(292,2,5),(318,5,6),(73,2,4),(255,12,5),(219,2,6),(245,13,6),(29,2,1),(64,1,2),(251,13,9),(249,10,7),(171,0,2),(208,9,11),(316,5,6),(303,2,8),(142,0,2),(342,12,22),(336,11,21),(328,0,38),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,3,2),(237,5,4),(305,8,1),(322,7,10),(105,3,5),(265,17,12),(228,0,2),(250,12,8),(39,0,1),(69,4,8),(277,2,9),(253,14,7),(180,3,5),(223,2,5),(319,7,10),(302,10,1),(125,2,3),(333,12,17),(348,14,4),(328,0,39),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,3,1),(235,7,6),(292,6,10),(318,11,12),(77,3,5),(255,21,18),(219,10,13),(245,20,12),(23,2,5),(64,5,7),(251,2,11),(249,21,14),(176,0,4),(208,7,10),(316,11,12),(303,3,13),(157,2,4),(342,7,16),(336,0,7),(328,0,40),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,4,1),(230,12,18),(296,7,17),(314,18,20),(79,1,2),(254,33,23),(212,9,24),(264,4,24),(18,0,1),(63,0,8),(258,17,11),(242,34,23),(182,2,3),(224,8,15),(309,5,7),(286,12,24),(151,4,1),(334,24,1),(332,18,31),(328,0,41),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(117,1,4),(239,6,1),(297,6,2),(326,10,1),(101,3,1),(266,10,7),(217,0,6),(262,13,7),(36,2,3),(60,9,2),(278,0,9),(280,8,5),(189,1,3),(227,10,1),(313,2,5),(288,7,14),(159,1,5),(331,6,13),(347,1,9),(328,0,42),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,6,1),(230,13,7),(296,0,9),(314,12,17),(99,9,4),(254,35,29),(212,35,14),(264,15,9),(15,0,8),(63,16,5),(258,4,23),(242,21,15),(164,0,8),(224,0,12),(309,21,4),(286,20,4),(140,7,4),(334,9,26),(332,13,26),(328,0,43),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,2,1),(235,10,11),(292,2,11),(318,4,6),(93,3,8),(255,7,23),(219,5,21),(245,4,1),(50,0,2),(64,0,4),(251,4,14),(249,2,23),(166,9,2),(208,9,4),(316,4,6),(303,16,12),(141,3,5),(342,4,14),(336,10,23),(328,0,44),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(116,5,1),(234,11,12),(293,9,6),(321,3,6),(80,1,3),(263,3,15),(207,0,11),(275,9,5),(53,0,1),(67,2,9),(279,9,7),(267,8,5),(197,0,2),(225,5,1),(327,8,11),(295,11,8),(134,1,2),(340,3,11),(329,3,10),(328,0,45),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,0,2),(238,8,14),(291,5,1),(308,12,14),(100,4,3),(257,21,18),(210,9,6),(244,15,12),(22,0,5),(65,5,2),(282,0,14),(269,21,16),(177,6,5),(215,14,13),(324,3,5),(284,2,15),(130,7,2),(335,0,8),(341,14,1),(328,0,46),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_5_box : PLift (checkRows orbitTable [2478,2495,2503,2511,2517,2547,2577,2592,2616,2672] [[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,5,1),(230,19,11),(296,14,11),(314,1,8),(74,7,3),(254,7,2),(212,25,26),(264,29,21),(33,2,4),(63,7,15),(258,8,2),(242,33,26),(167,6,3),(224,4,5),(309,10,17),(286,7,3),(150,3,1),(334,6,19),(332,32,11),(328,0,47),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,2,4),(232,0,10),(289,0,11),(310,1,6),(104,0,1),(272,16,8),(222,0,2),(268,11,10),(34,0,1),(62,0,8),(283,12,10),(241,1,16),(205,0,1),(211,11,2),(317,11,3),(298,13,11),(128,0,1),(344,6,14),(350,2,10),(328,0,48),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,5,2),(238,10,11),(291,6,7),(308,7,11),(88,4,1),(257,6,1),(210,11,18),(244,14,10),(17,0,3),(65,3,11),(282,10,8),(269,7,4),(183,1,3),(215,3,8),(324,13,2),(284,11,12),(161,0,1),(335,4,16),(341,9,18),(328,0,49),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,0,1),(230,10,15),(296,10,12),(314,7,14),(58,4,2),(254,31,24),(212,19,34),(264,17,14),(31,1,4),(63,11,2),(258,20,14),(242,0,36),(196,3,6),(224,18,1),(309,16,1),(286,16,19),(132,1,2),(334,18,37),(332,3,21),(328,0,50),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,3,4),(232,1,4),(289,5,7),(310,11,5),(98,0,4),(272,17,14),(222,11,17),(268,0,15),(27,0,1),(62,10,4),(283,5,2),(241,15,12),(170,0,5),(211,8,13),(317,8,2),(298,1,3),(129,4,5),(344,16,7),(350,0,7),(328,0,51),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,1,2),(238,0,9),(291,9,13),(308,0,8),(71,0,2),(257,10,9),(210,17,8),(244,11,9),(48,2,1),(65,9,6),(282,7,5),(269,20,18),(201,0,3),(215,12,4),(324,6,14),(284,0,4),(137,2,1),(335,9,19),(341,0,11),(328,0,52),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,7,1),(230,17,2),(296,6,13),(314,16,5),(99,8,2),(254,39,36),(212,11,5),(264,32,31),(15,2,3),(63,16,14),(258,24,23),(242,8,7),(164,1,7),(224,23,16),(309,3,14),(286,6,18),(140,3,6),(334,14,32),(332,25,5),(328,0,53),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(112,0,3),(236,7,1),(301,0,6),(307,6,1),(95,4,2),(240,10,9),(213,9,7),(281,7,6),(40,4,1),(68,7,6),(276,3,2),(274,13,12),(198,3,2),(220,5,4),(325,4,9),(300,7,11),(153,5,3),(338,0,6),(330,5,12),(328,0,54),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,5,4),(232,11,9),(289,2,9),(310,8,2),(57,0,1),(272,10,13),(222,3,6),(268,2,3),(16,0,1),(62,2,3),(283,0,1),(241,4,6),(200,0,1),(211,5,7),(317,5,12),(298,0,10),(162,0,1),(344,2,12),(350,14,5),(328,0,55),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,0,1),(231,9,4),(304,12,10),(320,11,7),(97,0,2),(256,8,10),(216,16,8),(271,12,14),(26,3,5),(13,10,3),(261,9,12),(270,7,9),(165,3,4),(214,0,10),(323,2,11),(287,0,16),(156,4,2),(337,1,9),(343,6,13),(328,0,56),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_6_box : PLift (checkRows orbitTable [2677,2697,2703,2704,2708,2710,2742,2744,2749,2754] [[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(117,3,4),(239,3,11),(297,9,7),(326,2,7),(101,5,2),(266,3,4),(217,7,1),(262,5,9),(36,0,5),(60,9,1),(278,7,9),(280,14,15),(189,2,4),(227,2,11),(313,6,11),(288,0,15),(159,0,4),(331,9,2),(347,14,2),(328,0,57),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,4,2),(237,7,8),(305,3,4),(322,0,6),(105,2,1),(265,4,5),(228,17,13),(250,9,11),(39,3,2),(69,4,9),(277,7,9),(253,0,1),(180,0,4),(223,1,12),(319,0,6),(302,11,12),(125,0,5),(333,14,6),(348,11,2),(328,0,58),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,4,1),(235,12,14),(292,0,1),(318,0,10),(77,1,2),(255,2,6),(219,9,7),(245,16,19),(23,0,1),(64,5,10),(251,10,11),(249,1,8),(176,2,3),(208,3,17),(316,0,10),(303,7,9),(157,0,1),(342,11,3),(336,16,4),(328,0,59),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,0,4),(232,3,7),(289,3,4),(310,10,7),(76,5,6),(272,1,3),(222,12,8),(268,14,1),(28,2,3),(62,7,11),(283,7,8),(241,3,7),(194,2,4),(211,3,1),(317,7,4),(298,12,14),(147,1,2),(344,11,4),(350,3,13),(328,0,60),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,0,2),(237,3,6),(305,6,7),(322,2,1),(72,2,4),(265,11,14),(228,8,3),(250,0,2),(21,2,4),(69,0,3),(277,10,1),(253,4,8),(184,0,4),(223,0,11),(319,2,1),(302,0,2),(126,1,3),(333,11,4),(348,0,10),(328,0,61),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(117,1,4),(239,9,1),(297,6,8),(326,5,1),(109,0,1),(266,11,14),(217,4,3),(262,0,3),(32,0,1),(60,0,6),(278,4,5),(280,0,3),(206,0,1),(227,10,8),(313,9,5),(288,6,8),(143,0,1),(331,0,8),(347,0,11),(328,0,62),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,0,1),(230,0,15),(296,10,16),(314,19,14),(99,7,10),(254,3,8),(212,32,39),(264,13,16),(15,4,1),(63,16,9),(258,16,23),(242,32,2),(164,3,5),(224,18,24),(309,6,1),(286,21,29),(140,2,8),(334,16,2),(332,39,24),(328,0,63),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(115,0,2),(229,7,6),(285,7,1),(311,7,4),(106,0,1),(248,13,3),(218,0,3),(252,11,3),(55,0,1),(61,2,8),(273,2,3),(259,3,6),(202,0,1),(221,4,6),(315,1,6),(299,0,2),(158,0,1),(339,9,2),(349,5,11),(328,0,64),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,0,1),(231,5,4),(304,12,1),(320,9,7),(89,0,1),(256,1,6),(216,0,4),(271,3,9),(45,0,1),(13,9,4),(261,1,2),(270,1,3),(172,0,2),(214,0,4),(323,0,11),(287,13,1),(152,3,1),(337,12,4),(343,5,14),(328,0,65),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(117,3,4),(239,0,11),(297,9,1),(326,0,7),(85,2,1),(266,15,1),(217,10,13),(262,15,1),(24,0,3),(60,7,3),(278,11,3),(280,7,10),(179,0,1),(227,2,5),(313,4,11),(288,10,1),(135,0,2),(331,4,14),(347,13,3),(328,0,66),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_7_box : PLift (checkRows orbitTable [2764,2767,2788,2793,2805,2847,2849,2863,2869,2885] [[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,3,1),(230,4,6),(296,2,8),(314,15,10),(96,3,2),(254,6,12),(212,16,28),(264,26,3),(42,0,2),(63,12,6),(258,3,9),(242,19,28),(193,3,2),(224,11,21),(309,2,19),(286,28,9),(163,3,1),(334,5,28),(332,34,19),(328,0,67),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,0,2),(238,12,14),(291,5,10),(308,5,14),(71,3,1),(257,0,7),(210,15,3),(244,3,6),(48,0,3),(65,9,4),(282,3,5),(269,6,13),(201,2,1),(215,14,1),(324,11,5),(284,1,9),(137,0,3),(335,10,3),(341,12,4),(328,0,68),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(115,3,2),(229,0,3),(285,0,4),(311,3,1),(92,0,1),(248,2,7),(218,4,10),(252,10,1),(54,0,1),(61,0,5),(273,8,1),(259,10,13),(203,0,1),(221,8,3),(315,5,3),(299,4,9),(154,0,1),(339,13,6),(349,1,9),(328,0,69),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,3,1),(231,8,2),(304,0,6),(320,6,3),(103,2,1),(256,4,12),(216,3,11),(271,1,7),(43,0,3),(13,6,12),(261,11,13),(270,10,12),(190,0,2),(214,7,1),(323,10,7),(287,4,12),(149,0,2),(337,0,7),(343,16,8),(328,0,70),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(116,4,1),(234,9,7),(293,2,10),(321,8,7),(81,3,2),(263,12,2),(207,13,8),(275,0,4),(25,0,5),(67,5,1),(279,2,5),(267,13,1),(178,0,7),(225,9,4),(327,0,12),(295,1,12),(123,4,1),(340,14,7),(329,4,15),(328,0,71),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,5,4),(232,5,9),(289,2,10),(310,3,2),(98,5,1),(272,0,4),(222,9,10),(268,13,5),(27,4,2),(62,10,9),(283,11,2),(241,0,8),(170,3,4),(211,5,6),(317,0,12),(298,4,15),(129,2,3),(344,1,15),(350,12,6),(328,0,72),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(116,0,1),(234,0,4),(293,4,1),(321,5,4),(78,0,1),(263,1,5),(207,2,3),(275,14,3),(20,0,1),(67,0,10),(279,8,3),(267,6,11),(195,0,1),(225,0,2),(327,10,9),(295,9,7),(121,0,1),(340,1,12),(329,0,8),(328,0,73),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,5,1),(230,19,11),(296,14,11),(314,9,8),(74,4,1),(254,34,10),(212,2,7),(264,29,7),(33,0,4),(63,7,3),(258,19,2),(242,39,10),(167,2,7),(224,4,9),(309,18,17),(286,26,22),(150,5,7),(334,13,38),(332,28,15),(328,0,74),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,1,4),(232,6,2),(289,8,6),(310,0,12),(76,4,2),(272,2,5),(222,1,4),(268,9,12),(28,4,1),(62,7,5),(283,4,8),(241,14,2),(194,6,3),(211,0,4),(317,10,9),(298,6,5),(147,6,3),(344,13,8),(350,11,4),(328,0,75),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,7,1),(230,3,2),(296,6,5),(314,6,5),(79,0,3),(254,0,14),(212,27,1),(264,12,20),(18,3,2),(63,0,19),(258,6,11),(242,25,3),(182,0,1),(224,23,6),(309,15,14),(286,2,1),(151,0,2),(334,35,22),(332,22,8),(328,0,76),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_8_box : PLift (checkRows orbitTable [2892,2899,2907,2908,2910,2915,2925,2928,2942,2947] [[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,4,1),(231,6,7),(304,7,8),(320,0,1),(97,5,1),(256,0,9),(216,15,5),(271,2,10),(26,4,2),(13,10,11),(261,6,12),(270,16,4),(165,5,2),(214,3,9),(323,4,5),(287,2,3),(156,0,5),(337,2,14),(343,11,7),(328,0,77),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,6,2),(238,4,7),(291,11,12),(308,2,3),(100,7,2),(257,13,16),(210,7,16),(244,17,4),(22,2,3),(65,5,7),(282,6,14),(269,19,2),(177,1,9),(215,0,11),(324,8,9),(284,5,6),(130,4,3),(335,5,20),(341,15,8),(328,0,78),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,2,1),(230,5,8),(296,18,19),(314,21,2),(99,6,5),(254,5,18),(212,10,31),(264,23,6),(15,6,5),(63,16,17),(258,13,23),(242,17,31),(164,6,4),(224,13,2),(309,8,11),(286,8,13),(140,10,9),(334,20,7),(332,16,2),(328,0,79),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(117,3,4),(239,5,11),(297,9,10),(326,6,7),(82,0,3),(266,6,13),(217,12,2),(262,2,11),(49,3,2),(60,4,5),(278,6,10),(280,11,2),(191,2,1),(227,2,9),(313,10,11),(288,3,5),(155,0,3),(331,7,3),(347,12,5),(328,0,80),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,7,2),(238,13,3),(291,0,2),(308,9,10),(90,0,1),(257,20,11),(210,12,4),(244,2,8),(38,0,1),(65,0,1),(282,9,1),(269,3,14),(188,0,1),(215,16,9),(324,0,1),(284,8,10),(139,0,1),(335,2,18),(341,2,16),(328,0,81),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(116,6,1),(234,3,8),(293,0,3),(321,10,11),(81,4,5),(263,4,9),(207,12,5),(275,6,11),(25,1,2),(67,5,6),(279,0,5),(267,10,15),(178,1,3),(225,3,10),(327,2,3),(295,2,6),(123,5,6),(340,0,9),(329,7,2),(328,0,82),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,2,1),(231,1,10),(304,5,9),(320,4,5),(107,0,1),(256,13,17),(216,12,7),(271,16,4),(30,0,1),(13,0,5),(261,0,4),(270,0,6),(204,0,1),(214,12,6),(323,8,9),(287,7,10),(127,0,1),(337,10,5),(343,1,10),(328,0,83),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,4,2),(237,0,8),(305,3,5),(322,4,6),(72,5,3),(265,9,13),(228,6,15),(250,6,13),(21,3,1),(69,0,1),(277,6,1),(253,15,3),(184,5,6),(223,1,7),(319,4,6),(302,3,7),(126,4,5),(333,13,7),(348,9,5),(328,0,84),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(115,3,2),(229,5,3),(285,0,2),(311,0,1),(70,0,4),(248,10,1),(218,7,2),(252,0,8),(46,0,2),(61,4,6),(273,5,9),(259,0,5),(186,3,2),(221,8,7),(315,2,3),(299,8,1),(122,4,1),(339,1,12),(349,13,10),(328,0,85),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,3,1),(231,3,2),(304,0,2),(320,2,3),(97,3,4),(256,15,2),(216,6,2),(271,6,15),(26,0,1),(13,10,1),(261,3,12),(270,13,2),(165,0,1),(214,7,5),(323,6,7),(287,11,17),(156,3,1),(337,3,17),(343,15,9),(328,0,86),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_9_box : PLift (checkRows orbitTable [2954,2993,3079,3092,3125,3138,3169,3219,3242,3305] [[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,4,2),(238,1,2),(291,3,8),(308,4,6),(100,1,5),(257,5,14),(210,19,14),(244,0,7),(22,4,1),(65,5,10),(282,4,14),(269,17,1),(177,3,4),(215,6,5),(324,10,12),(284,14,3),(130,0,5),(335,6,21),(341,17,10),(328,0,87),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,4,1),(233,1,7),(290,8,4),(306,1,3),(84,0,2),(243,5,16),(209,6,8),(260,2,10),(47,0,1),(66,0,2),(247,6,12),(246,7,13),(169,0,1),(226,10,11),(312,5,7),(294,1,7),(131,1,2),(346,17,13),(345,13,8),(328,0,88),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(120,2,1),(231,11,10),(304,5,4),(320,12,5),(89,3,2),(256,3,14),(216,17,14),(271,0,13),(45,3,2),(13,9,7),(261,8,2),(270,5,15),(172,3,1),(214,12,11),(323,3,9),(287,15,14),(152,0,2),(337,15,11),(343,17,12),(328,0,89),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,0,1),(233,9,2),(290,5,6),(306,7,2),(108,0,1),(243,4,14),(209,2,1),(260,4,12),(41,0,1),(66,6,1),(247,2,9),(246,10,4),(199,0,1),(226,7,6),(312,1,6),(294,0,3),(160,0,1),(346,4,1),(345,10,5),(328,0,90),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,3,1),(233,5,4),(290,2,7),(306,0,4),(75,0,1),(243,15,6),(209,16,5),(260,14,8),(37,0,1),(66,9,7),(247,8,3),(246,14,8),(192,1,2),(226,0,5),(312,4,8),(294,5,6),(144,0,1),(346,12,10),(345,14,12),(328,0,91),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,2,1),(230,9,8),(296,18,3),(314,13,2),(74,5,2),(254,15,37),(212,20,37),(264,18,8),(33,3,1),(63,7,1),(258,10,2),(242,12,38),(167,5,9),(224,13,25),(309,0,11),(286,15,25),(150,4,6),(334,17,12),(332,14,7),(328,0,92),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(113,0,1),(233,8,2),(290,5,9),(306,5,2),(91,5,1),(243,0,10),(209,4,11),(260,13,7),(19,4,1),(66,4,3),(247,5,1),(246,6,16),(168,2,5),(226,7,1),(312,9,6),(294,8,4),(133,1,6),(346,16,14),(345,9,7),(328,0,93),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(112,1,3),(236,6,9),(301,3,1),(307,8,5),(87,4,2),(240,5,1),(213,10,11),(281,8,3),(35,3,2),(68,4,5),(276,0,5),(274,4,1),(181,5,4),(220,2,3),(325,6,3),(300,5,1),(136,0,2),(338,12,10),(330,10,7),(328,0,94),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,4,1),(235,4,14),(292,0,12),(318,2,10),(73,0,3),(255,10,3),(219,23,4),(245,0,15),(29,0,3),(64,1,3),(251,12,9),(249,9,6),(171,1,3),(208,3,5),(316,2,10),(303,10,6),(142,4,3),(342,0,23),(336,13,8),(328,0,95),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(115,1,2),(229,4,2),(285,3,5),(311,6,2),(86,0,2),(248,6,4),(218,5,13),(252,9,7),(56,0,1),(61,7,1),(273,6,4),(259,4,2),(187,0,1),(221,0,9),(315,0,4),(299,3,6),(145,0,2),(339,11,10),(349,0,12),(328,0,96),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_10_box : PLift (checkRows orbitTable [3328,3335,3374,3384,3391,3397,3429,3437,3446] [[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(114,3,2),(238,6,5),(291,14,4),(308,1,13),(88,2,3),(257,12,8),(210,21,20),(244,16,13),(17,1,2),(65,3,8),(282,12,8),(269,9,5),(183,0,2),(215,10,7),(324,7,4),(284,7,13),(161,3,4),(335,17,14),(341,7,6),(328,0,97),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(118,1,2),(237,2,1),(305,0,2),(322,9,3),(83,0,1),(265,6,1),(228,9,5),(250,1,10),(52,0,1),(69,7,2),(277,5,4),(253,13,11),(173,0,1),(223,10,8),(319,9,3),(302,13,6),(138,1,2),(333,9,8),(348,7,3),(328,0,98),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,3,1),(235,13,6),(292,6,14),(318,14,12),(93,5,9),(255,20,17),(219,12,19),(245,14,10),(50,3,7),(64,0,6),(251,3,14),(249,0,20),(166,10,4),(208,7,12),(316,14,12),(303,15,5),(141,2,1),(342,17,15),(336,15,14),(328,0,99),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(112,2,3),(236,8,4),(301,7,2),(307,0,9),(87,3,1),(240,6,3),(213,3,6),(281,0,12),(35,0,1),(68,4,3),(276,6,5),(274,11,10),(181,0,3),(220,0,6),(325,8,7),(300,0,9),(136,4,3),(338,2,1),(330,0,13),(328,0,100),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,4,1),(230,1,18),(296,7,1),(314,0,20),(58,1,6),(254,28,22),(212,17,33),(264,27,22),(31,5,3),(63,11,4),(258,18,14),(242,37,35),(196,4,2),(224,8,17),(309,9,7),(286,27,17),(132,4,3),(334,0,39),(332,4,1),(328,0,101),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(119,0,4),(232,8,7),(289,3,1),(310,9,7),(98,2,3),(272,15,12),(222,7,16),(268,7,6),(27,3,5),(62,10,6),(283,3,2),(241,13,11),(170,1,2),(211,3,9),(317,6,4),(298,7,2),(129,0,1),(344,10,9),(350,1,17),(328,0,102),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(111,0,1),(235,8,2),(292,13,9),(318,1,13),(93,2,1),(255,15,13),(219,0,17),(245,18,17),(50,5,4),(64,0,9),(251,1,14),(249,19,18),(166,0,11),(208,13,8),(316,1,13),(303,4,1),(141,9,4),(342,19,18),(336,18,17),(328,0,103),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(115,0,2),(229,1,6),(285,7,6),(311,5,4),(70,3,1),(248,12,11),(218,11,9),(252,6,5),(46,3,1),(61,4,3),(273,10,9),(259,12,11),(186,5,1),(221,4,1),(315,7,6),(299,7,5),(122,0,3),(339,5,4),(349,3,2),(328,0,104),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(110,2,1),(230,14,8),(296,18,15),(314,4,2),(58,5,3),(254,17,16),(212,36,30),(264,2,1),(31,0,2),(63,11,10),(258,15,14),(242,30,29),(196,5,7),(224,13,10),(309,13,11),(286,14,11),(132,0,6),(334,4,3),(332,12,10),(328,0,106),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private theorem checked_rows : ∀ j ∈ ([1708, 1714, 1724, 1730, 1744, 1752, 1760, 1764, 1773, 1787, 1799, 1838, 1891, 1918, 1934, 1938, 1958, 1968, 1970, 1983, 2014, 2042, 2049, 2075, 2087, 2090, 2098, 2124, 2150, 2152, 2173, 2180, 2219, 2229, 2274, 2291, 2312, 2332, 2344, 2347, 2357, 2362, 2367, 2373, 2390, 2402, 2412, 2439, 2442, 2459, 2478, 2495, 2503, 2511, 2517, 2547, 2577, 2592, 2616, 2672, 2677, 2697, 2703, 2704, 2708, 2710, 2742, 2744, 2749, 2754, 2764, 2767, 2788, 2793, 2805, 2847, 2849, 2863, 2869, 2885, 2892, 2899, 2907, 2908, 2910, 2915, 2925, 2928, 2942, 2947, 2954, 2993, 3079, 3092, 3125, 3138, 3169, 3219, 3242, 3305, 3328, 3335, 3374, 3384, 3391, 3397, 3429, 3437, 3446] : List ℕ), (Nat.digits 2 ((2 ^ (5918945 + 6123600 * j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_1_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_2_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_3_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_4_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_5_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_6_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_7_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_8_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_9_box.down) (checkRows_sound orbitTable_ok rowChunk_10_box.down))))))))))

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro j hmem hgt
  have hfilter : j ∈ ([7, 22, 37, 47, 64, 92, 95, 102, 124, 132, 139, 146, 158, 159, 174, 178, 185, 188, 193, 208, 237, 282, 283, 289, 367, 372, 393, 394, 400, 408, 432, 439, 454, 467, 491, 495, 500, 504, 539, 547, 553, 559, 569, 575, 582, 589, 597, 600, 615, 644, 701, 736, 746, 754, 772, 779, 782, 783, 813, 815, 828, 859, 888, 909, 912, 928, 932, 935, 943, 951, 969, 997, 1018, 1081, 1098, 1119, 1125, 1171, 1192, 1219, 1234, 1241, 1257, 1274, 1294, 1301, 1314, 1329, 1343, 1348, 1356, 1392, 1419, 1444, 1548, 1553, 1554, 1563, 1589, 1599, 1612, 1633, 1648, 1655, 1659, 1687, 1692, 1694, 1708, 1714, 1724, 1730, 1744, 1752, 1760, 1764, 1773, 1787, 1799, 1838, 1891, 1918, 1934, 1938, 1958, 1968, 1970, 1983, 2014, 2042, 2049, 2075, 2087, 2090, 2098, 2124, 2150, 2152, 2173, 2180, 2219, 2229, 2274, 2291, 2312, 2332, 2344, 2347, 2357, 2362, 2367, 2373, 2390, 2402, 2412, 2439, 2442, 2459, 2478, 2495, 2503, 2511, 2517, 2547, 2577, 2592, 2616, 2672, 2677, 2697, 2703, 2704, 2708, 2710, 2742, 2744, 2749, 2754, 2764, 2767, 2788, 2793, 2805, 2847, 2849, 2863, 2869, 2885, 2892, 2899, 2907, 2908, 2910, 2915, 2925, 2928, 2942, 2947, 2954, 2993, 3079, 3092, 3125, 3138, 3169, 3219, 3242, 3305, 3328, 3335, 3374, 3384, 3391, 3397, 3429, 3437, 3446] : List ℕ).filter (fun n => decide (1694 < n)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hgt⟩
  change j ∈ ([1708, 1714, 1724, 1730, 1744, 1752, 1760, 1764, 1773, 1787, 1799, 1838, 1891, 1918, 1934, 1938, 1958, 1968, 1970, 1983, 2014, 2042, 2049, 2075, 2087, 2090, 2098, 2124, 2150, 2152, 2173, 2180, 2219, 2229, 2274, 2291, 2312, 2332, 2344, 2347, 2357, 2362, 2367, 2373, 2390, 2402, 2412, 2439, 2442, 2459, 2478, 2495, 2503, 2511, 2517, 2547, 2577, 2592, 2616, 2672, 2677, 2697, 2703, 2704, 2708, 2710, 2742, 2744, 2749, 2754, 2764, 2767, 2788, 2793, 2805, 2847, 2849, 2863, 2869, 2885, 2892, 2899, 2907, 2908, 2910, 2915, 2925, 2928, 2942, 2947, 2954, 2993, 3079, 3092, 3125, 3138, 3169, 3219, 3242, 3305, 3328, 3335, 3374, 3384, 3391, 3397, 3429, 3437, 3446] : List ℕ) at hfilter
  exact checked_rows j hfilter

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
  A249609OrbitProof.all_rows
