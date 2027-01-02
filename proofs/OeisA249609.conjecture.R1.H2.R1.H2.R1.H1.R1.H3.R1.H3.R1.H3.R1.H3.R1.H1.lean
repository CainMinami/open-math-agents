import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Tactic

/- 列24の二進長除法で余りの周期を共有し、j ≤ 1694を満たす108行の商の桁和の偶奇を確かめる (363周期)。 -/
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
private def q13_0 : { xs : List Point // Path 1843940345625 (0,307530149471,0) xs } := ⟨[(33475055,906341470303,1),(218713955,1731724291678,0),(235553855,800973450553,1),(353637900,1782682425971,1),(707275800,1413894356846,0)], checkPathQM_sound (by decide +kernel)⟩
private def q13_1 : { xs : List Point // Path 1843940345625 (707275800,1413894356846,0) xs } := ⟨[(1060913700,1045106287721,0),(1414551600,676318218596,0),(1448026655,168765332053,0),(1633265555,994148153428,1),(1683785255,45835975678,1),(1700625155,959025480178,1)], checkPathQM_sound (by decide +kernel)⟩
private def q13_2 : { xs : List Point // Path 1843940345625 (1700625155,959025480178,1) xs } := ⟨[(1768189500,307530149471,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb13 : Orbit := (1843940345625,307530149471,q13_0.1 ++ (q13_1.1 ++ (q13_2.1)))
private lemma orb13_ok : OrbitValid orb13 := ⟨by decide, by decide, Path.trans (q13_0.2) (Path.trans (q13_1.2) (q13_2.2)), by decide +kernel⟩
private def orb14 : Orbit := (8924671272825,104705597897,[(10103940,7754423831747,1),(10205375,3770145600871,0),(16839900,6904455139097,0),(20309315,7595004717796,1),(30413255,2495192561896,0),(40517195,6320051678821,1),(50519700,2654611675847,0),(70727580,104705597897,1)])
private def orb15 : Orbit := (8924671272825,120159574127,[(26943840,5644956076352,1),(29800895,2400452968486,1),(60112715,4950359046436,0),(70727580,120159574127,1)])
private def orb16 : Orbit := (8924671272825,197429455277,[(57050915,7580894565586,1),(70727580,197429455277,1)])
private def orb17 : Orbit := (8924671272825,259245360197,[(4081775,1270632923671,1),(40415760,4084104477122,0),(44497535,7645398118546,0),(60623640,1534198399172,1),(63991620,1109214052847,0),(64705415,6370445079571,1),(70727580,259245360197,0)])
private def orb18 : Orbit := (8924671272825,398331146267,[(28882355,251678360506,1),(43783740,3798205916867,0),(69298115,6626443555381,1),(70727580,398331146267,0)])
private def orb19 : Orbit := (8924671272825,475601027417,[(30311820,5575413183317,1),(46028435,4323465141106,0),(56132375,8148324258031,1),(70727580,475601027417,0)])
private def orb20 : Orbit := (8924671272825,653321754062,[(18778415,1016650183891,0),(57255660,2353259139362,1),(69298115,2291603222866,0),(70727580,653321754062,0)])
private def orb21 : Orbit := (8924671272825,730591635212,[(25820555,1263577847566,0),(46028435,8913296081416,0),(50519700,3280497713162,1),(56132375,3813483925516,1),(57255660,2430529020512,0),(70727580,730591635212,0)])
private def orb22 : Orbit := (8924671272825,807861516362,[(32862695,7330943297866,1),(37047780,5057704979612,1),(53070575,6055990258891,1),(70727580,807861516362,1)])
private def orb23 : Orbit := (8924671272825,916039349972,[(8368295,4450456510996,1),(33679800,5590867159547,0),(48784055,1900550433046,1),(50519700,3465945427922,0),(68991935,625597394071,0),(70727580,916039349972,0)])
private def orb24 : Orbit := (8924671272825,1093760076617,[(23575860,7043540925167,1),(31637975,8627061565156,1),(61949795,2252296370281,0),(67359600,1518744422942,1),(70727580,1093760076617,1)])
private def orb25 : Orbit := (8924671272825,1263753815147,[(65317775,6587136702796,1),(70727580,1263753815147,0)])
private def orb26 : Orbit := (8924671272825,1441474541792,[(7755935,1894503224956,0),(27963815,619550185981,1),(48171695,8269268419831,1),(57255660,3141411927092,1),(58275635,3169456263931,0),(60623640,2716427580767,1),(67359600,1866458888117,0),(70727580,1441474541792,0)])
private def orb27 : Orbit := (8924671272825,1464655506137,[(37149215,2750183169691,0),(70727580,1464655506137,0)])
private def orb28 : Orbit := (8924671272825,1487836470482,[(53887680,3612758202107,1),(56438555,1721149926376,0),(66542495,5546009043301,1),(70727580,1487836470482,1)])
private def orb29 : Orbit := (8924671272825,1874185876232,[(31025615,4840501432801,1),(61337435,7390407510751,1),(67359600,2299170222557,0),(70727580,1874185876232,0)])
private def orb30 : Orbit := (8924671272825,1966909733612,[(7143575,3606870982441,0),(17247515,7431730099366,0),(23575860,7916690582162,0),(27351455,2331917943466,1),(37047780,6216753196862,0),(37455395,6156777060391,0),(43783740,5366784504212,1),(53887680,4091831465237,0),(60623640,3241862772587,1),(67359600,2391894079937,0),(70727580,1966909733612,0)])
private def orb31 : Orbit := (8924671272825,2036452626647,[(23575860,7986233475197,0),(54907655,3679437479521,0),(70727580,2036452626647,1)])
private def orb32 : Orbit := (8924671272825,2067360579107,[(23371115,1716110586301,1),(70727580,2067360579107,0)])
private def orb33 : Orbit := (8924671272825,2144630460257,[(50621135,2240201954101,0),(70727580,2144630460257,1)])
private def orb34 : Orbit := (8924671272825,2214173353292,[(17553695,5860463863981,0),(33679800,6889001162867,0),(68073395,7135416902956,0),(70727580,2214173353292,0)])
private def orb35 : Orbit := (8924671272825,2221900341407,[(7143575,8196701922751,0),(70727580,2221900341407,0)])
private def orb36 : Orbit := (8924671272825,2360986127477,[(42048095,7510343804536,1),(70727580,2360986127477,1)])
private def orb37 : Orbit := (8924671272825,2476890949202,[(27351455,2586908551261,1),(47559335,1311955512286,0),(60623640,3751843988177,1),(70727580,2476890949202,0)])
private def orb38 : Orbit := (8924671272825,2577341794697,[(33475055,5795960311021,0),(40415760,6402200911622,1),(43578995,696148155121,1),(70727580,2577341794697,0)])
private def orb39 : Orbit := (8924671272825,2909602283642,[(30413255,8359976541181,0),(47151720,5884492707917,0),(70727580,2909602283642,0)])
private def orb40 : Orbit := (8924671272825,2979145176677,[(7449755,6880426295161,0),(26943840,8503941678902,1),(33679800,7653972986252,1),(47865515,4330520217211,0),(68073395,3055567178236,1),(70727580,2979145176677,1)])
private def orb41 : Orbit := (8924671272825,3033234093482,[(45722255,506668968301,1),(70727580,3033234093482,0)])
private def orb42 : Orbit := (8924671272825,3048688069712,[(65317775,3017268193666,1),(70727580,3048688069712,1)])
private def orb43 : Orbit := (8924671272825,3110503974632,[(2244695,8403314865826,1),(70727580,3110503974632,1)])
private def orb44 : Orbit := (8924671272825,3435037475462,[(9593015,870509321716,0),(33679800,8109865285037,1),(60112715,2145462360691,1),(70727580,3435037475462,0)])
private def orb45 : Orbit := (8924671272825,3543215309072,[(55826195,4586518693021,0),(70727580,3543215309072,1)])
private def orb46 : Orbit := (8924671272825,3744117000062,[(17553695,6625435687366,0),(27657635,1525623531466,0),(30311820,8843929155962,0),(37761575,5350482648391,1),(50519700,6294023078012,1),(57969455,4075529609416,1),(63991620,4594085692712,0),(70727580,3744117000062,1)])
private def orb47 : Orbit := (8924671272825,4787260395587,[(6531215,8600856996766,1),(70727580,4787260395587,1)])
private def orb48 : Orbit := (8924671272825,4825895336162,[(47151720,7800785760437,1),(55520015,3430494079816,0),(70727580,4825895336162,0)])
private def orb49 : Orbit := (8924671272825,5320422575522,[(15716615,8658305473621,1),(43783740,8720297346122,1),(46028435,2283540278746,1),(70727580,5320422575522,0)])
private def orb50 : Orbit := (8924671272825,5606321135777,[(54907655,5464371734086,1),(70727580,5606321135777,0)])
private def orb51 : Orbit := (8924671272825,5706771981272,[(407615,5901786452596,1),(40823375,3351880374646,1),(50519700,8256678059222,0),(70727580,5706771981272,1)])
private def orb52 : Orbit := (8924671272825,5961762589067,[(10511555,5391805237006,0),(50927315,2841899159056,0),(67359600,6386746935392,1),(70727580,5961762589067,0)])
private def orb53 : Orbit := (8924671272825,7089902853857,[(26432915,1635481145101,1),(70727580,7089902853857,1)])
private def orb54 : Orbit := (8924671272825,7097629841972,[(36230675,5800999651096,1),(56438555,4526046612121,0),(57255660,8797567227272,0),(70727580,7097629841972,1)])
private def orb55 : Orbit := (8924671272825,7429890330917,[(33168875,1380490537306,0),(70727580,7429890330917,0)])
private def orb56 : Orbit := (8924671272825,7599884069447,[(36536855,5715330869821,1),(70727580,7599884069447,1)])
private def orb57 : Orbit := (8924671272825,7646245998137,[(24595835,3934428087316,0),(65011595,1384522009366,1),(67359600,8071230344462,0),(70727580,7646245998137,0)])
private def orb58 : Orbit := (8924671272825,7932144558392,[(3163235,1461119978506,0),(33475055,4011026056456,0),(67359600,8357128904717,1),(70727580,7932144558392,1)])
private def orb59 : Orbit := (8924671272825,8480760714557,[(21840215,2920512864226,0),(70727580,8480760714557,1)])
private def orb60 : Orbit := (13922487185607,384034704029,[(90424535,327244892053,0),(100528475,6957000694723,1),(127983240,1268002144385,1),(212182740,384034704029,1)])
private def orb61 : Orbit := (13922487185607,854843449436,[(70727580,10136501573174,1),(84199500,13893363194687,1),(121961075,9671793979927,0),(132065015,2379062596990,0),(138087180,1075835309525,1),(172480775,1053111436456,0),(212182740,854843449436,1)])
private def orb62 : Orbit := (13922487185607,7609507694765,[(57050915,256492557400,0),(212182740,7609507694765,1)])
private def orb63 : Orbit := (13922487185607,8551125185579,[(42048095,6951759781045,1),(212182740,8551125185579,1)])
private def orb64 : Orbit := (13922487185607,8695250311724,[(118286915,5072892227482,0),(148598735,11039672449885,1),(181870920,10684177052525,0),(212182740,8695250311724,0)])
private def orb65 : Orbit := (13922487185607,12586628717639,[(54907655,8822765964091,1),(212182740,12586628717639,1)])
private def q66_0 : { xs : List Point // Path 20283343801875 (0,15636230431,0) xs } := ⟨[(131452655,2032032018833,0),(215652155,11690767162583,0),(249331955,11497592459708,0),(353637900,16242311271931,0),(687169355,8986321322333,0),(737689055,18838231168958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q66_1 : { xs : List Point // Path 20283343801875 (737689055,18838231168958,0) xs } := ⟨[(1060913700,8128973751181,1),(1141846655,16520134734458,0),(1327085555,5316001967708,1),(1414551600,4072304990806,1),(1647043655,13622514191333,0),(1768189500,15636230431,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb66 : Orbit := (20283343801875,15636230431,q66_0.1 ++ (q66_1.1))
private lemma orb66_ok : OrbitValid orb66 := ⟨by decide, by decide, Path.trans (q66_0.2) (q66_1.2), by decide +kernel⟩
private def q67_0 : { xs : List Point // Path 20283343801875 (0,929589271306,0) xs } := ⟨[(353637900,17156264312806,0),(390174755,13271287458833,1),(457534355,12884938053083,0),(707275800,13099595552431,1),(878531855,328582366208,0),(945891455,20225576762333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q67_1 : { xs : List Point // Path 20283343801875 (945891455,20225576762333,0) xs } := ⟨[(1060913700,9042926792056,0),(1164810155,8828269292708,0),(1414551600,4986258031681,1),(1602647555,6316998155333,0),(1686847055,15975733299083,1),(1768189500,929589271306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb67 : Orbit := (20283343801875,929589271306,q67_0.1 ++ (q67_1.1))
private lemma orb67_ok : OrbitValid orb67 := ⟨by decide, by decide, Path.trans (q67_0.2) (q67_1.2), by decide +kernel⟩
private def q68_0 : { xs : List Point // Path 20283343801875 (0,1057863382306,0) xs } := ⟨[(10511555,5491615333958,0),(27351455,15536699883458,1),(162070655,14764001071958,0),(353637900,17284538423806,0),(364149455,13604952854708,1),(532548455,12639079340333,0),(616747955,2014470682208,1),(707275800,13227869663431,1),(953545955,82723653458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q68_1 : { xs : List Point // Path 20283343801875 (953545955,82723653458,1) xs } := ⟨[(1060913700,9171200903056,0),(1138784855,9161934688583,0),(1172464655,8968759985708,1),(1239824255,8582410579958,1),(1414551600,5114532142681,1),(1458742955,17468446912208,0),(1610302055,6457488848333,1),(1711341455,5877964739708,1),(1745021255,5684790036833,1),(1768189500,1057863382306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb68 : Orbit := (20283343801875,1057863382306,q68_0.1 ++ (q68_1.1))
private lemma orb68_ok : OrbitValid orb68 := ⟨by decide, by decide, Path.trans (q68_0.2) (q68_1.2), by decide +kernel⟩
private def q69_0 : { xs : List Point // Path 20283343801875 (0,1218206021056,0) xs } := ⟨[(57969455,7985325134708,0),(125329055,7598975728958,1),(175848755,17450885575583,0),(209528555,17257710872708,1),(260048255,6826276917458,0),(276888155,16871361466958,0),(310567955,16678186764083,1),(353637900,17444881062556,1),(529486655,5280879294458,0),(707275800,13388212302181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q69_1 : { xs : List Point // Path 20283343801875 (707275800,13388212302181,1) xs } := ⟨[(1060913700,9331543541806,1),(1068363455,2190084048458,0),(1414551600,5274874781431,1),(1539880655,19768982010083,1),(1590400355,9337548054833,1),(1607240255,19382632604333,1),(1708279655,18803108495708,1)], checkPathQM_sound (by decide +kernel)⟩
private def q69_2 : { xs : List Point // Path 20283343801875 (1708279655,18803108495708,1) xs } := ⟨[(1741959455,18609933792833,0),(1758799355,8371674540458,0),(1768189500,1218206021056,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb69 : Orbit := (20283343801875,1218206021056,q69_0.1 ++ (q69_1.1 ++ (q69_2.1)))
private lemma orb69_ok : OrbitValid orb69 := ⟨by decide, by decide, Path.trans (q69_0.2) (Path.trans (q69_1.2) (q69_2.2)), by decide +kernel⟩
private def q70_0 : { xs : List Point // Path 20283343801875 (0,1554925562431,0) xs } := ⟨[(172786955,14149354290083,1),(353637900,17781600603931,1),(408545555,12797131369958,1),(762183455,627125088833,0),(1031621855,19365071267708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q70_1 : { xs : List Point // Path 20283343801875 (1031621855,19365071267708,0) xs } := ⟨[(1060913700,9668263083181,1),(1200020855,18399197753333,1),(1414551600,5611594322806,0),(1536818855,16467450724583,0),(1553658755,6229191472208,1),(1705217855,15501577210208,1),(1722057755,5263317957833,1),(1768189500,1554925562431,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb70 : Orbit := (20283343801875,1554925562431,q70_0.1 ++ (q70_1.1))
private lemma orb70_ok : OrbitValid orb70 := ⟨by decide, by decide, Path.trans (q70_0.2) (q70_1.2), by decide +kernel⟩
private def q71_0 : { xs : List Point // Path 20283343801875 (0,2019919214806,0) xs } := ⟨[(143699855,11181488400458,1),(353637900,18246594256306,0),(379458455,9829265480333,1),(682576655,8090693154458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q71_1 : { xs : List Point // Path 20283343801875 (682576655,8090693154458,1) xs } := ⟨[(1060913700,10133256735556,1),(1103574155,15817681269458,1),(1137253955,15624506566583,0),(1288813055,4613548502708,0),(1414551600,6076587975181,0),(1474051955,13692759537833,0),(1541411555,13306410132083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q71_2 : { xs : List Point // Path 20283343801875 (1541411555,13306410132083,1) xs } := ⟨[(1768189500,2019919214806,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb71 : Orbit := (20283343801875,2019919214806,q71_0.1 ++ (q71_1.1 ++ (q71_2.1)))
private lemma orb71_ok : OrbitValid orb71 := ⟨by decide, by decide, Path.trans (q71_0.2) (Path.trans (q71_1.2) (q71_2.2)), by decide +kernel⟩
private def q72_0 : { xs : List Point // Path 20283343801875 (0,2212330381306,0) xs } := ⟨[(550919255,4051585730708,1),(668798555,13517146171583,0),(707275800,14382336662431,0),(736158155,13130796765833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q72_1 : { xs : List Point // Path 20283343801875 (736158155,13130796765833,1) xs } := ⟨[(1060913700,10325667902056,0),(1106635955,11005875034208,0),(1157155655,574441078958,1),(1342394555,9653652114083,0),(1414551600,6268999141681,0),(1768189500,2212330381306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb72 : Orbit := (20283343801875,2212330381306,q72_0.1 ++ (q72_1.1))
private lemma orb72_ok : OrbitValid orb72 := ⟨by decide, by decide, Path.trans (q72_0.2) (q72_1.2), by decide +kernel⟩
private def q73_0 : { xs : List Point // Path 20283343801875 (0,3238523269306,0) xs } := ⟨[(207997655,7493607709208,1),(353637900,19465198310806,0),(494275955,15993294635708,0),(707275800,15408529550431,1)], checkPathQM_sound (by decide +kernel)⟩
private def q73_1 : { xs : List Point // Path 20283343801875 (707275800,15408529550431,1) xs } := ⟨[(1134192155,12322975281083,1),(1167871955,12129800578208,0),(1538349755,10004878846583,0),(1622549255,19663613990333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q73_2 : { xs : List Point // Path 20283343801875 (1622549255,19663613990333,1) xs } := ⟨[(1768189500,3238523269306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb73 : Orbit := (20283343801875,3238523269306,q73_0.1 ++ (q73_1.1 ++ (q73_2.1)))
private lemma orb73_ok : OrbitValid orb73 := ⟨by decide, by decide, Path.trans (q73_0.2) (Path.trans (q73_1.2) (q73_2.2)), by decide +kernel⟩
private def q74_0 : { xs : List Point // Path 20283343801875 (0,3463002963556,0) xs } := ⟨[(149823455,5614544690333,0),(183503255,5421369987458,1),(452941655,3875972364458,1),(587660855,3103273552958,0),(707275800,15633009244681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q74_1 : { xs : List Point // Path 20283343801875 (707275800,15633009244681,1) xs } := ⟨[(1060913700,11576340484306,0),(1328616455,19136773891583,1),(1379136155,8705339936333,1),(1414551600,7519671723931,1),(1463335655,18364075080083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q74_2 : { xs : List Point // Path 20283343801875 (1463335655,18364075080083,1) xs } := ⟨[(1768189500,3463002963556,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb74 : Orbit := (20283343801875,3463002963556,q74_0.1 ++ (q74_1.1 ++ (q74_2.1)))
private lemma orb74_ok : OrbitValid orb74 := ⟨by decide, by decide, Path.trans (q74_0.2) (Path.trans (q74_1.2) (q74_2.2)), by decide +kernel⟩
private def q75_0 : { xs : List Point // Path 20283343801875 (0,3479037227431,0) xs } := ⟨[(353637900,19705712268931,1),(388643855,15677190576458,0),(489683255,15097666467833,0),(557042855,14711317062083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q75_1 : { xs : List Point // Path 20283343801875 (557042855,14711317062083,1) xs } := ⟨[(1060913700,11592374748181,0),(1550596955,19154335228208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q75_2 : { xs : List Point // Path 20283343801875 (1550596955,19154335228208,1) xs } := ⟨[(1735835855,7950202461458,0),(1768189500,3479037227431,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb75 : Orbit := (20283343801875,3479037227431,q75_0.1 ++ (q75_1.1 ++ (q75_2.1)))
private lemma orb75_ok : OrbitValid orb75 := ⟨by decide, by decide, Path.trans (q75_0.2) (Path.trans (q75_1.2) (q75_2.2)), by decide +kernel⟩
private def orb76 : Orbit := (69612435928035,1180331205934,[(3367980,23279517214834,1),(10103940,67477889232634,0),(20207880,64163011331299,0),(27657635,15873166466552,0),(88281275,5928532762547,1),(148904915,65596334986577,1),(151559100,21069598613944,1),(189320675,58966579183907,0),(212182740,1180331205934,0)])
private def orb77 : Orbit := (69612435928035,1612706584369,[(62562155,3072234808037,1),(63991620,3822625185259,1),(173705495,19646624314712,0),(212182740,1612706584369,1)])
private def orb78 : Orbit := (69612435928035,1699181660056,[(33168875,57326173202693,1),(212182740,1699181660056,1)])
private def orb79 : Orbit := (69612435928035,3198082971964,[(70727580,49606373590654,0),(79095875,32106896584157,1),(94303440,65075803796884,0),(149823455,55311041893502,0),(212182740,3198082971964,1)])
private def orb80 : Orbit := (69612435928035,4360692322867,[(77871155,47242655286221,1),(212182740,4360692322867,1)])
private def orb81 : Orbit := (69612435928035,4591292524699,[(95323415,8313148486037,1),(107775360,15640885529149,1),(176154935,64666072808732,1),(212182740,4591292524699,1)])
private def orb82 : Orbit := (69612435928035,5100534637078,[(20207880,68083214762443,0),(40517195,44339189108609,0),(70829015,4560654292589,0),(91036895,1245776391254,1),(131351220,31619557847758,1),(131452655,64228456516619,0),(158295060,69188174062888,1),(161663040,21674924143753,0),(212182740,5100534637078,1)])
private def orb83 : Orbit := (69612435928035,5878810318261,[(20207880,68861490443626,1),(70727580,52287100936951,1),(106652075,50250939737393,0),(197587535,527771217368,0),(212182740,5878810318261,0)])
private def orb84 : Orbit := (69612435928035,6128627203579,[(407615,2823291408332,0),(6735960,50326999221379,1),(20207880,69111307328944,1),(20615495,69120849435032,0),(26943840,43697243418709,1),(30719435,32657192520347,1),(50927315,29342314619012,0),(70727580,52536917822269,0),(90935460,45907162019599,0),(91343075,22712558816342,0),(94303440,68006348028499,0),(101447015,55861337829692,1),(124615260,58061714324494,0),(168399000,66901388728054,0),(192382475,6138169309667,1),(208814760,53641877122714,0),(212182740,6128627203579,1)])
private def orb85 : Orbit := (69612435928035,6926119568248,[(10817735,33110531553494,1),(67359600,31235224178038,1),(81545315,56314676862839,1),(107775360,17975712572698,0),(117879300,14660834671363,1),(132065015,13221264145484,0),(138087180,8031078868693,1),(162376835,43055165257499,0),(212182740,6926119568248,1)])
private def orb86 : Orbit := (69612435928035,6954944593477,[(163295375,66581626758041,0),(212182740,6954944593477,0)])
private def orb87 : Orbit := (69612435928035,7771653641632,[(164826275,26475534837146,1),(212182740,7771653641632,0)])
private def orb88 : Orbit := (69612435928035,11153789935168,[(60623640,60876958455193,0),(109407695,65918651177774,0),(114511320,66401754957418,1),(149823455,59288895375104,1),(170031335,55974017473769,0),(212182740,11153789935168,0)])
private def orb89 : Orbit := (69612435928035,13517442003946,[(6531215,66917045233433,1),(33679800,25671994308841,0),(137882435,10564120910738,0),(212182740,13517442003946,1)])
private def orb90 : Orbit := (69612435928035,13988250749353,[(126553775,10364966190974,0),(212182740,13988250749353,0)])
private def orb91 : Orbit := (69612435928035,15929135781439,[(37149215,3897678712322,1),(212182740,15929135781439,0)])
private def orb92 : Orbit := (69612435928035,16025219198869,[(136045355,44999544232037,1),(212182740,16025219198869,0)])
private def orb93 : Orbit := (69612435928035,18071795990128,[(102059375,2346368263634,0),(117879300,25806511093243,1),(172786955,25550513572979,0),(212182740,18071795990128,0)])
private def orb94 : Orbit := (69612435928035,18475346343334,[(5612675,38317379292587,1),(56132375,64836402503267,0),(138087180,19580305643779,1),(157171775,48262012996592,1),(202078800,21790224244669,0),(212182740,18475346343334,0)])
private def orb95 : Orbit := (69612435928035,19685997402952,[(121348715,38372408886206,0),(212182740,19685997402952,0)])
private def orb96 : Orbit := (69612435928035,20041506047443,[(107264435,65944855746164,1),(212182740,20041506047443,0)])
private def orb97 : Orbit := (69612435928035,20666048260738,[(65317775,58922031417644,0),(212182740,20666048260738,1)])
private def orb98 : Orbit := (69612435928035,20714089969453,[(30719435,39949923903284,1),(80831520,63807502686808,0),(182278535,49894557607289,1),(212182740,20714089969453,1)])
private def orb99 : Orbit := (69612435928035,23135392088689,[(29800895,22188467448542,0),(53887680,28660188590914,1),(70727580,69543682707379,1),(201567875,28818223251212,0),(212182740,23135392088689,0)])
private def orb100 : Orbit := (69612435928035,25326094006093,[(57255660,52950076517218,0),(141455160,48530239315438,1),(174011675,2516697958169,1),(184115615,35665476971519,0),(212182740,25326094006093,1)])
private def orb101 : Orbit := (69612435928035,28573713515227,[(116449835,54121354488596,1),(212182740,28573713515227,0)])
private def orb102 : Orbit := (69612435928035,28746663666601,[(23575860,44216093872831,1),(124716695,19146117058463,1),(195444275,42350262367808,0),(212182740,28746663666601,1)])
private def orb103 : Orbit := (69612435928035,29899664675761,[(57255660,57523647186886,1),(86138015,24950428956848,1),(96241955,58099207970198,1),(127983240,34319501877541,1),(141455160,53103809985106,1),(212182740,29899664675761,0)])
private def orb104 : Orbit := (69612435928035,30677940356944,[(83382395,24415855761692,1),(87567480,48357289164064,1),(123798155,17786099959022,1),(141455160,53882085666289,1),(212182740,30677940356944,0)])
private def orb105 : Orbit := (69612435928035,31456216038127,[(713795,47033018739101,1),(107775360,42505809042577,1),(132065015,60292530344441,1),(212182740,31456216038127,0)])
private def orb106 : Orbit := (69612435928035,34213810118368,[(29494715,58227610355309,0),(63991620,36423728719258,0),(140638055,5189563933949,1),(212182740,34213810118368,1)])
private def orb107 : Orbit := (69612435928035,34626968813317,[(97160495,40088808115751,1),(141455160,57831114122662,0),(212182740,34626968813317,0)])
private def orb108 : Orbit := (69612435928035,36577462187146,[(24902015,3895058255483,1),(33679800,48732014492041,1),(35005955,37043837268833,0),(57255660,64201444698271,0),(166357175,50303348874173,0),(212182740,36577462187146,1)])
private def orb109 : Orbit := (69612435928035,36625503895861,[(20615495,14756851853138,1),(107775360,47675096900311,1),(151966715,28016363458478,0),(212182740,36625503895861,1)])
private def orb110 : Orbit := (69612435928035,40612965719206,[(11123915,63340121648198,0),(33679800,52767518024101,1),(41435735,23561586832178,1),(63991620,42822884320096,1),(142475135,6987197325503,0),(171766980,53872477324546,0),(172786955,36821098437518,0),(205446780,66027029629441,0),(212182740,40612965719206,1)])
private def orb111 : Orbit := (69612435928035,44936719503556,[(37761575,1287703700678,0),(53887680,50461516005781,1),(209528555,7917459503348,0),(212182740,44936719503556,0)])
private def orb112 : Orbit := (69612435928035,46003245437029,[(147986375,25149583676612,0),(212182740,46003245437029,1)])
private def orb113 : Orbit := (69612435928035,46541312574637,[(72972275,29698696749116,0),(212182740,46541312574637,1)])
private def orb114 : Orbit := (69612435928035,57638947287802,[(43783740,66478621691362,1),(46334615,55575708034241,1),(66542495,52260830132906,1),(212182740,57638947287802,0)])
private def orb115 : Orbit := (69612435928035,62798626803793,[(53682935,2608413947534,1),(174930215,52331582467559,0),(191974860,69428382606463,0),(212182740,62798626803793,0)])
private def orb116 : Orbit := (73050087084975,1376984399254,[(339575,40599895842647,1),(748440,43119891304954,0),(1496880,11812711125679,0),(2245320,53555618031379,0),(2993760,22248437852104,0),(3742200,63991344757804,0),(4490640,32684164578529,1),(5239080,1376984399254,0)])
private def orb117 : Orbit := (73050087084975,2861909941354,[(271535,16057376466272,0),(748440,44604816847054,1),(2993760,23733363394204,1),(3742200,65476270299904,0),(4490640,34169090120629,1),(5239080,2861909941354,1)])
private def orb118 : Orbit := (73050087084975,3563124780679,[(748440,45306031686379,0),(1496880,13998851507104,1),(2245320,55741758412804,1),(2993760,24434578233529,0),(3742200,66177485139229,1),(3877655,59078969255447,1),(5239080,3563124780679,1)])
private def orb119 : Orbit := (73050087084975,3686868575854,[(748440,45429775481554,1),(815855,18655996164947,0),(1496880,14122595302279,1),(2245320,55865502207979,0),(5239080,3686868575854,1)])
private def orb120 : Orbit := (73050087084975,4718066868979,[(748440,46460973774679,0),(1496255,44930928673772,0),(1496880,15153793595404,0),(2245320,56896700501104,0),(2993760,25589520321829,0),(3742200,67332427227529,0),(4490640,36025247048254,0),(5239080,4718066868979,0)])
private def orb121 : Orbit := (73050087084975,5790513093829,[(748440,47533419999529,1),(1156055,36557598533597,1),(1496880,16226239820254,0),(2245320,57969146725954,0),(2993760,26661966546679,0),(3742200,68404873452379,0),(4490640,37097693273104,0),(5239080,5790513093829,0)])
private def orb122 : Orbit := (73050087084975,6450480001429,[(543695,18944731687022,0),(748440,48193386907129,1),(3742200,69064840359979,0),(4490640,37757660180704,1),(5239080,6450480001429,0)])
private def orb123 : Orbit := (73050087084975,7234190704204,[(2108615,53015523291872,1),(2245320,59412824336329,0),(2993760,28105644157054,1),(3742200,69848551062754,1),(4490640,38541370883479,1),(5239080,7234190704204,0)])
private def orb124 : Orbit := (73050087084975,9832810402879,[(679775,68029770439772,0),(748440,51575717308579,0),(1496880,20268537129304,0),(2245320,62011444035004,1),(3742200,72447170761429,1),(5239080,9832810402879,0)])
private def orb125 : Orbit := (73050087084975,24269586506629,[(748440,66012493412329,1),(1496880,34705313233054,1),(2993760,45141039959479,0),(4490640,55576766685904,0),(4966295,48395754938672,1),(5239080,24269586506629,1)])
private def orb126 : Orbit := (73050087084975,25672016185279,[(748440,67414923090979,1),(1700375,13747492289672,1),(4490640,56979196364554,1),(5239080,25672016185279,1)])
private def orb127 : Orbit := (311424055467525,199374282832,[(53887680,128723587650382,0),(68379575,249374613656576,0),(149211095,190055745948476,1),(424365480,199374282832,1)])
private def orb128 : Orbit := (311424055467525,2293900836952,[(245351615,108650564651036,1),(424365480,2293900836952,0)])
private def orb129 : Orbit := (311424055467525,11187823294372,[(13471920,199030904370022,0),(104508815,250101445632446,1),(144924575,220442011778396,0),(165132455,205612294851371,0),(175134960,273179489005147,0),(316590120,65563452026797,0),(397421640,258349772078122,0),(407627015,27655691727071,0),(424365480,11187823294372,0)])
private def orb130 : Orbit := (311424055467525,12063147824452,[(68379575,255306500427386,1),(149211095,195987632719286,0),(208814760,120814405289302,0),(229022640,91154971435252,0),(250250495,121839048084161,1),(282910320,219679184802802,0),(331082015,62520180376061,1),(404157600,41722581678502,1),(424365480,12063147824452,1)])
private def orb131 : Orbit := (311424055467525,18983682390397,[(196362815,216749236417121,1),(337817975,112941217927946,0),(377213760,295805065028197,0),(424365480,18983682390397,1)])
private def orb132 : Orbit := (311424055467525,21672179161357,[(78177335,215787942513551,0),(101039400,184799065358632,0),(118593095,186128508659501,0),(179216735,141639357878426,0),(202078800,36501896088382,0),(239840375,97150207097351,1),(242494560,288607083847807,0),(316590120,76047807893782,0),(424365480,21672179161357,0)])
private def orb133 : Orbit := (311424055467525,22660826956492,[(26943840,86922933640267,1),(33679800,180844474178092,1),(84913295,263243036680031,0),(175134960,284652492667267,1),(246576335,144605301263831,0),(286992095,114945867409781,0),(424365480,22660826956492,1)])
private def orb134 : Orbit := (311424055467525,25032800125057,[(16328975,236186130223451,1),(26943840,89294906808832,1),(309854160,296910943787182,1),(400278695,265845564077501,1),(424365480,25032800125057,0)])
private def orb135 : Orbit := (311424055467525,25626770341897,[(20207880,307391391955372,0),(53887680,154150983709447,0),(84913295,109013980638971,1),(101039400,188753656539172,1),(206160575,20035679076821,1),(266784215,286970583763271,1),(303118200,203583373466197,0),(347615735,227651716055171,1),(424365480,25626770341897,1)])
private def orb136 : Orbit := (311424055467525,35837587293232,[(407615,184135582274051,1),(81239135,124816714565951,1),(94303440,105042932952682,0),(101447015,109986997638926,1),(121654895,95157280711901,1),(127983240,263226580174282,1),(141455160,139645605782407,1),(202078800,50667304220257,1),(222694295,21008696076776,0),(249230520,85269977049982,1),(263110055,302773317690251,1),(269438400,55610543195932,1),(283317935,287943600763226,1),(343533960,154475322709432,1),(350269920,248396863247257,1),(397421640,282999536076982,1),(424365480,35837587293232,0)])
private def orb137 : Orbit := (311424055467525,42828460437487,[(97160495,185765092671566,1),(141455160,146636478926662,0),(424365480,42828460437487,1)])
private def orb138 : Orbit := (311424055467525,44735417449447,[(121654895,255318223523771,1),(182278535,210829072742696,0),(383949720,104054285157547,0),(424365480,44735417449447,1)])
private def orb139 : Orbit := (311424055467525,48365669630002,[(381295535,162400961576261,0),(397421640,295527618413752,0),(421711295,132741527722211,1),(424365480,48365669630002,1)])
private def orb140 : Orbit := (311424055467525,54524202930922,[(42660455,209246454730721,0),(148191120,252253761957922,1),(264947135,46119568533446,0),(282910320,262140239909272,1),(424365480,54524202930922,0)])
private def orb141 : Orbit := (311424055467525,60506889786067,[(54907655,29894803136606,0),(424365480,60506889786067,0)])
private def orb142 : Orbit := (311424055467525,64184034352162,[(53887680,192708247719712,1),(105121175,269174923450841,0),(185952695,209856055742741,1),(424365480,64184034352162,0)])
private def orb143 : Orbit := (311424055467525,66485668942417,[(87975095,187101525659456,0),(121247280,199953121285642,1),(330469655,9144922535156,1),(424365480,66485668942417,0)])
private def orb144 : Orbit := (311424055467525,66630253797832,[(348228095,261039094559651,0),(424365480,66630253797832,0)])
private def orb145 : Orbit := (311424055467525,67474316737552,[(53887680,195998530105102,0),(337205615,56600016701636,1),(418037135,308705204461061,0),(424365480,67474316737552,0)])
private def orb146 : Orbit := (311424055467525,74601959339632,[(8368295,66377079086726,1),(94303440,143807304999082,1),(141455160,178409977828807,1),(149823455,273993116065076,0),(424365480,74601959339632,1)])
private def orb147 : Orbit := (311424055467525,77263102219027,[(76340255,143995700251811,0),(197587535,55017398689661,0),(202078800,92092819146052,1),(282910320,284879139197377,1),(424365480,77263102219027,0)])
private def orb148 : Orbit := (311424055467525,78556550520172,[(15104255,271027172679671,1),(26943840,142818657203947,0),(35312135,256197455752646,0),(75727895,226538021898596,1),(269438400,98329506422872,1),(424365480,78556550520172,1)])
private def orb149 : Orbit := (311424055467525,80229045604432,[(217795415,197382681189101,0),(249230520,129661435361182,1),(278419055,152893530408026,1),(323326080,228526214874682,0),(379458455,78744945772901,1),(424365480,80229045604432,1)])
private def orb150 : Orbit := (311424055467525,85340315628292,[(164520095,209492639754806,1),(276174360,199034812068817,1),(386806775,46365753557531,0),(424365480,85340315628292,0)])
private def orb151 : Orbit := (311424055467525,90783740049727,[(18778415,90421149772361,1),(134719200,100670218001077,0),(241065095,238718319042611,1),(276174360,204478236490252,1),(282910320,298399777028077,0),(424365480,90783740049727,0)])
private def orb152 : Orbit := (311424055467525,97340858627737,[(163295375,223572078513191,1),(424365480,97340858627737,1)])
private def orb153 : Orbit := (311424055467525,106684166446582,[(141455160,210492184935757,0),(168399000,274754291619532,1),(335980895,36893491678451,1),(376396655,7234057824401,0),(424365480,106684166446582,1)])
private def orb154 : Orbit := (311424055467525,122799516277162,[(377009015,89108162977241,1),(424365480,122799516277162,1)])
private def orb155 : Orbit := (311424055467525,122838593265112,[(290053895,222692846284316,0),(424365480,122838593265112,1)])
private def orb156 : Orbit := (311424055467525,129423065734687,[(66542495,194088491104916,0),(86750375,179258774177891,0),(296382240,213458128321162,1),(424365480,129423065734687,1)])
private def orb157 : Orbit := (311424055467525,132791502095977,[(94303440,201996847755427,0),(124716695,140361540372461,1),(266171855,36553521883286,1),(424365480,132791502095977,1)])
private def orb158 : Orbit := (311424055467525,137738648770447,[(319447175,70093300640771,0),(424365480,137738648770447,0)])
private def orb159 : Orbit := (311424055467525,140298191481172,[(39598655,167395000636271,0),(74095560,239162970994672,0),(140638055,93246416001146,1),(424365480,140298191481172,0)])
private def orb160 : Orbit := (311424055467525,143182073191882,[(72666095,25170395293451,1),(74095560,242046852705382,1),(173705495,262445866125851,1),(424365480,143182073191882,1)])
private def orb161 : Orbit := (311424055467525,149676668589172,[(65317775,198754283466146,1),(424365480,149676668589172,1)])
private def orb162 : Orbit := (311424055467525,152400334649287,[(285155015,235939945199366,0),(424365480,152400334649287,0)])
private def orb163 : Orbit := (311424055467525,163439583745162,[(333531455,54349182195716,1),(424365480,163439583745162,0)])
private def orb164 : Orbit := (311424055467525,165920972479987,[(328632575,108216810084791,0),(424365480,165920972479987,0)])
private def orb165 : Orbit := (311424055467525,176186497214452,[(229022640,255278320825252,1),(235553855,219609671935061,1),(316385375,160290804226961,1),(424365480,176186497214452,1)])
private def orb166 : Orbit := (311424055467525,202879987683097,[(73890815,195882124851821,0),(202078800,217709704610122,1),(377009015,284860426413971,1),(424365480,202879987683097,0)])
private def orb167 : Orbit := (311424055467525,204114820502317,[(42048095,54513305545106,1),(424365480,204114820502317,1)])
private def orb168 : Orbit := (311424055467525,213755113429582,[(147986375,95040049748051,0),(424365480,213755113429582,1)])
private def orb169 : Orbit := (311424055467525,221847957634027,[(51845855,296630415184511,1),(94303440,291053303293477,1),(132677375,237311547476411,0),(229022640,300939781244827,1),(274132535,133503528987236,1),(424365480,221847957634027,0)])
private def orb170 : Orbit := (311424055467525,244508702946232,[(37149215,208578238236776,1),(424365480,244508702946232,0)])
private def orb171 : Orbit := (311424055467525,260831160812947,[(126553775,303969073521521,0),(424365480,260831160812947,1)])
private def orb172 : Orbit := (311424055467525,293835584835517,[(269233655,201814011622631,0),(424365480,293835584835517,1)])
private def orb173 : Orbit := (348062179640175,2319721027861,[(163295375,175295004361823,0),(212182740,2319721027861,0)])
private def orb174 : Orbit := (348062179640175,3887627703196,[(7755935,336461834816453,0),(14491895,10498841185178,0),(48171695,120994771229678,0),(70727580,119908354249921,0),(78483515,220441108269728,1),(121247280,103333964743246,0),(134719200,191730708778846,1),(185238900,175156319272171,0),(186258875,225965904771953,0),(212182740,3887627703196,1)])
private def orb175 : Orbit := (348062179640175,5167284126241,[(34087415,246706820652638,0),(37455395,257756413657088,0),(44191355,279855599665988,0),(53887680,10692080628466,1),(57255660,32791266637366,0),(57663275,324053971683788,1),(64399235,346153157692688,0),(90935460,253783126726366,1),(108182975,141735687110363,0),(117879300,82514435157391,0),(128390855,208033245137063,1),(131758835,219082838141513,0),(161663040,21741673632916,0),(162070655,318529175181563,1),(171766980,88039231659616,1),(175134960,110138417668516,0),(188606880,198535161704116,1),(198710820,264832719730816,0),(205854395,114111704599238,1),(212182740,5167284126241,1)])
private def orb176 : Orbit := (348062179640175,12002309047966,[(53070575,102603531647963,1),(140638055,41830770123488,1),(141455160,244043762141416,0),(144823140,266142948150316,1),(194525735,218624258194688,1),(212182740,12002309047966,0)])
private def orb177 : Orbit := (348062179640175,15111917830246,[(17247515,22400082662303,0),(77463540,175331016394771,0),(125022875,27924879164528,0),(212182740,15111917830246,1)])
private def orb178 : Orbit := (348062179640175,19492448179441,[(74095560,157612360735066,1),(114511320,74740413201691,1),(121961075,286275718921538,0),(154927080,339930645308491,0),(182584715,137106213361463,0),(185238900,190761139748416,1),(185952695,148155806365913,0),(192688655,170254992374813,1),(202792595,203403771388163,1),(212182740,19492448179441,0)])
private def orb179 : Orbit := (348062179640175,25847056014016,[(43272815,260355033355763,0),(60112715,315602998378013,1),(67359600,119768596551841,0),(141455160,257888509107466,0),(201567875,83561545284563,1),(212182740,25847056014016,1)])
private def orb180 : Orbit := (348062179640175,26122203982111,[(77463540,186341302546636,1),(105121175,234342631800623,1),(209528555,228817835298398,0),(212182740,26122203982111,0)])
private def orb181 : Orbit := (348062179640175,26838462184771,[(5612675,96711871188278,1),(56132375,262455766255028,1),(131351220,192582357251521,0),(141455160,258879915278221,1),(197587535,30414313161578,0),(212182740,26838462184771,1)])
private def orb182 : Orbit := (348062179640175,33856919085226,[(7449755,91802882043218,1),(13471920,122253663120826,1),(81545315,334893928141118,1),(84199500,238274389667551,1),(94303440,304571947694251,0),(134719200,221700000160876,1),(148904915,207823608589943,1),(189320675,340418724643343,1),(199424615,25505324016518,0),(212182740,33856919085226,1)])
private def orb183 : Orbit := (348062179640175,33878756225551,[(80831520,216197040798976,0),(154722335,336291505121918,1),(174930215,54526883508443,1),(212182740,33878756225551,1)])
private def orb184 : Orbit := (348062179640175,34852692684046,[(12042455,128004493274003,1),(25514375,172202865291803,1),(53887680,40377489186271,0),(70727580,150873419230771,1),(96241955,56182138745078,1),(124615260,156398215732996,1),(153497615,244025219820728,1),(212182740,34852692684046,1)])
private def orb185 : Orbit := (348062179640175,49326349291456,[(34393595,187934341181933,0),(108489155,82963207639658,1),(127983240,192971058349306,0),(144823140,303466988393806,1),(179216735,315004660733108,0),(192688655,11140853110733,1),(198710820,308991784896031,1),(212182740,49326349291456,1)])
private def orb186 : Orbit := (348062179640175,52680534045376,[(81239135,251126657854418,1),(111143340,85829313058726,0),(162070655,168254710321043,0),(212182740,52680534045376,0)])
private def orb187 : Orbit := (348062179640175,55650385129576,[(50621135,105385583325368,1),(77564975,193782327360968,1),(80932955,204831920365418,0),(111143340,88799164142926,1),(131351220,221394280196326,0),(131452655,22513635791993,1),(144823140,309791024231926,0),(151660535,88811193818693,0),(202078800,337415006743051,0),(212182740,55650385129576,0)])
private def orb188 : Orbit := (348062179640175,56785916426476,[(107264435,137704551006368,0),(212182740,56785916426476,1)])
private def orb189 : Orbit := (348062179640175,57082901534896,[(63991620,128905256063821,0),(70522835,245684842485428,1),(104202635,8118592889753,1),(212182740,57082901534896,1)])
private def orb190 : Orbit := (348062179640175,57100371247156,[(90935460,305716213847281,1),(178910555,225712593944183,0),(209222375,325158930984233,1),(212182740,57100371247156,1)])
private def orb191 : Orbit := (348062179640175,59777604651001,[(18472235,76953626622218,0),(37047780,302868650748901,0),(72359915,253747114693418,1),(170031335,226123132182293,1),(181870920,208947110211076,1),(212182740,59777604651001,0)])
private def orb192 : Orbit := (348062179640175,67804937434471,[(124716695,180522815755628,1),(148292555,257869966786778,0),(188606880,261172815012346,1),(212182740,67804937434471,1)])
private def orb193 : Orbit := (348062179640175,69106430997841,[(25514375,15298644628613,0),(26943840,245899919069041,0),(173705495,153418557184238,1),(212182740,69106430997841,1)])
private def orb194 : Orbit := (348062179640175,73037116256341,[(8368295,50434603411538,1),(31944155,127781754442688,1),(70727580,189057842803066,1),(149823455,166455329958263,1),(188606880,266404993834216,1),(212182740,73037116256341,1)])
private def orb195 : Orbit := (348062179640175,86916802646911,[(164826275,47897127705773,1),(212182740,86916802646911,0)])
private def orb196 : Orbit := (348062179640175,97555857413251,[(42660455,253616091851468,0),(53887680,103080653915476,0),(113388035,137595365304743,1),(141455160,329597310506701,1),(170643695,325438446380393,1),(212182740,97555857413251,1)])
private def orb197 : Orbit := (348062179640175,100193783964511,[(77871155,89802599989448,0),(212182740,100193783964511,0)])
private def orb198 : Orbit := (348062179640175,102622073968651,[(65317775,311222468028818,0),(212182740,102622073968651,0)])
private def orb199 : Orbit := (348062179640175,108688431550936,[(121348715,15883879989323,0),(212182740,108688431550936,1)])
private def orb200 : Orbit := (348062179640175,109238727487126,[(26943840,286032215558326,1),(140638055,90448979343068,0),(204629675,300391246427618,0),(212182740,109238727487126,1)])
private def orb201 : Orbit := (348062179640175,109823962847836,[(26432915,247095521750423,1),(70727580,225844689394561,1),(97160495,131074795203698,1),(212182740,109823962847836,0)])
private def orb202 : Orbit := (348062179640175,116340165520816,[(103284095,287869830165263,0),(167275715,149749917609638,0),(171766980,199212113054191,0),(177379655,182898696622988,0),(185238900,287608857089791,1),(212182740,116340165520816,1)])
private def orb203 : Orbit := (348062179640175,120301422775771,[(63991620,192123777304696,1),(98997575,82495892836703,0),(132677375,192991822881203,0),(156253235,270338973912353,1),(188606880,313669300353646,1),(212182740,120301422775771,0)])
private def orb204 : Orbit := (348062179640175,126538110052591,[(68379575,74586480610988,0),(77463540,286757208617116,0),(172786955,69061684108763,0),(212182740,126538110052591,1)])
private def orb205 : Orbit := (348062179640175,138552904659406,[(16328975,228311213642858,1),(53887680,144077701161631,1),(100528475,156488859113933,0),(212182740,138552904659406,1)])
private def orb206 : Orbit := (348062179640175,149030364587341,[(136045355,218405886791438,1),(212182740,149030364587341,1)])
private def orb207 : Orbit := (348062179640175,150847214662381,[(54907655,42542660898083,1),(212182740,150847214662381,0)])
private def orb208 : Orbit := (348062179640175,150982604932396,[(51233495,294010434024653,1),(67359600,244904145470221,0),(209528555,117216945953453,1),(212182740,150982604932396,0)])
private def orb209 : Orbit := (348062179640175,152109401373166,[(147986375,199276551866738,0),(212182740,152109401373166,0)])
private def orb210 : Orbit := (348062179640175,173326366912936,[(66542495,227463932598248,1),(107775360,184375959917386,0),(110326235,23046462015923,0),(212182740,173326366912936,0)])
private def orb211 : Orbit := (348062179640175,174051359971726,[(78483515,305522974403993,1),(117879300,251398511002876,0),(196362815,344196549919568,0),(212182740,174051359971726,0)])
private def orb212 : Orbit := (348062179640175,190485991780321,[(33168875,135494632405478,0),(212182740,190485991780321,0)])
private def orb213 : Orbit := (348062179640175,216891461861311,[(72972275,64668051475373,0),(212182740,216891461861311,0)])
private def orb214 : Orbit := (348062179640175,281389639525231,[(57050915,139608749642708,0),(212182740,281389639525231,1)])
private def orb215 : Orbit := (348062179640175,290714098444006,[(42048095,95737934729783,0),(212182740,290714098444006,0)])
private def orb216 : Orbit := (348062179640175,293413168988176,[(126553775,284908713937193,0),(212182740,293413168988176,0)])
private def orb217 : Orbit := (348062179640175,295426553326141,[(37149215,7044205585763,0),(212182740,295426553326141,1)])
private def orb218 : Orbit := (348062179640175,346451215409536,[(116449835,278278958134523,1),(212182740,346451215409536,0)])
private def orb219 : Orbit := (1243079213000625,8010613977904,[(48784055,517344860790572,1),(80058155,1200051857136947,0),(98633700,489457166314654,0),(123360755,1093502210308322,0),(286948355,552861409733447,0),(293495400,773589557857654,0),(348826500,225056190851029,0),(356043600,1018259117241904,1),(440243100,1156379029797529,1),(539546855,138501672066572,1),(566009555,142447955282447,0),(623746355,829101234844697,1),(649539000,540758848121029,1),(692841600,327659554463779,0),(698323055,162179371361822,0),(757795500,8010613977904,0)])
private def orb220 : Orbit := (1243079213000625,13079950124779,[(10511555,1043697932409947,0),(31274100,135414729816904,1),(32162855,368883502495322,0),(55331100,707625796118779,1),(110662200,159092429112154,0),(128390855,270226422098447,1),(138013655,384668635358822,1),(248675855,1079214481352822,0),(260704355,289957838177822,0),(325658255,751672974435197,0),(356043600,1023328453388779,1),(371366555,984503684171822,1),(435431700,1047006152684029,0),(436320455,203139607428572,0),(440243100,1161448365944404,0),(452271600,826014292595029,0),(453160355,92643677384072,0),(462783155,207085890644447,1),(466705800,1169340932376154,0),(476328600,155146145896279,0),(488357100,1062791285547529,1),(501274355,664854743685947,1),(526848300,735249778629904,0),(537359855,783243240162197,0),(585473855,112375093463447,1),(597502355,566197663289072,1),(613453500,309051191315404,0),(633587855,684586159765322,0),(692841600,332728890610654,0),(702464400,561613317131404,0),(712975955,696425009412947,0),(728927100,569505883563154,1),(740955600,234071810213779,0),(757795500,13079950124779,0)])
private def orb221 : Orbit := (1243079213000625,16542696662029,[(57094655,664667568197447,0),(115473600,276997388909779,1),(134719200,734766241951279,1),(146105555,790948631105447,0),(146747700,399332168601904,1),(211059455,9584554362197,1),(221324400,308567654636779,1),(257409900,545344647589279,0),(307287455,1154006686965947,0),(344015100,119146060274779,1),(355401455,483138540267197,0),(368072100,691357126576654,0),(369835655,33262253657447,0),(398704055,376588893438572,0),(434789555,494977389914822,0),(531659700,853154738427529,0),(562291655,1079027305864322,0),(648896855,865928012207072,0),(726521400,1137287129970529,0),(757795500,16542696662029,0)])
private def orb222 : Orbit := (1243079213000625,17801779957862,[(108256500,195384524672237,0),(247363655,341474542204291,1),(350808755,357259675067791,0),(432602555,976826139960166,1),(433026000,728132758815362,0),(475905155,1012342688903041,1),(499962155,755834279871166,1),(516802055,700586314848916,0),(541282500,905715503529737,0),(579350255,1028127821766541,0),(617841455,369098524715416,1),(649539000,1083298248244112,0),(656332655,953148440664916,0),(680389655,696640031633041,1),(757795500,17801779957862,0)])
private def orb223 : Orbit := (1243079213000625,40964746659737,[(12917255,861463647214666,1),(97116755,585223822103416,1),(108256500,218547491374112,1),(135607955,1169273738052916,1),(138013655,273467448049291,1),(216513000,396130236088487,0),(217401755,545760989944666,1),(253487255,782537982897166,0),(272732855,1074562940871916,0),(313629755,762806566817791,1),(324769500,573712980802862,1),(335281055,159025234788916,0),(337686755,506298157785916,0),(397829255,486566741706541,1),(433026000,751295725517237,1),(460377455,814108248624166,1),(541282500,928878470231612,1),(566228255,1177166304484666,1),(602313755,170864084436541,1),(649539000,1106461214945987,1),(667267655,845678514351166,0),(722598755,131401252277791,1),(732221555,277413731265166,0),(757795500,40964746659737,1)])
private def orb224 : Orbit := (1243079213000625,48685735560362,[(73715855,510384822618166,1),(108256500,226268480274737,1),(160321055,581417920503916,0),(162726755,928690843500916,1),(196406555,818194913456416,0),(215652155,1110219871431166,1),(216513000,403851224989112,0),(384051155,557740221208666,0),(433026000,759016714417862,0),(461033555,482760840107041,0),(593347055,936583409932666,1),(649539000,1114182203846612,0),(665518055,167058182837041,0),(757795500,48685735560362,1)])
private def orb225 : Orbit := (1243079213000625,69684937438654,[(9622800,298569363959404,0),(113519255,1190318731734947,1),(144793355,629946515080697,0),(154416155,744388728341072,0),(199673100,468259542242029,1),(231398555,416847221423447,0),(236209955,1095607934553947,1),(262221300,712929101626279,1),(279061200,491937241537279,0),(353637900,401172727572154,1),(377694900,973383793874029,0),(452271600,882619279908904,0),(496025555,456310053582197,0),(611047800,929974678499404,0),(710132855,827260675874447,1),(736595555,831206959090322,0),(741406955,266888459220197,1),(757795500,69684937438654,1)])
private def orb226 : Orbit := (1243079213000625,71848702262237,[(74371955,240805325306041,1),(108256500,249431446976612,0),(177817055,256590458169541,1),(420792755,524937716849041,0),(521832155,193449926715541,1),(524237855,540722849712541,0),(541282500,959762425834112,0),(545889155,1180020730684291,0),(646928555,848532940550791,1),(649539000,1137345170548487,1),(757795500,71848702262237,1)])
private def orb227 : Orbit := (1243079213000625,80775085132279,[(19245600,538543938173779,1),(42004355,1093408622564072,1),(44410055,189709766128697,0),(140638055,91052685731822,0),(251300255,785598531725822,0),(271844100,952903675840654,0),(282574355,225226315071572,1),(294602855,679048884897197,0),(582179400,254411546630779,1),(630293400,155754466233904,1),(636212255,390970210138322,1),(680813100,735858098967529,0),(745767000,416209158481654,0),(757795500,80775085132279,0)])
private def orb228 : Orbit := (1243079213000625,82459664528779,[(7449755,361474472742197,1),(16839900,1104547017440404,0),(33912455,365420755958072,1),(60375155,369367039173947,1),(69997955,483809252434322,0),(76982400,670455863694154,1),(91416600,1013782503475279,0),(108256500,792790643386279,0),(115473600,342914356776529,0),(144342000,1029567636338779,0),(151791755,835028458647197,1),(218918700,938803122373654,1),(231179855,846867308294822,0),(262221300,725703828716404,0),(322363800,291612674970154,0),(322596455,69449514767447,1),(337030655,862652441158322,1),(370710455,641660581069322,1),(413780400,1222935513916654,1),(416418755,874491290805947,0),(438070055,199676860891322,1),(449865900,216633293868529,1),(464300100,559959933649654,0),(486184055,771887927193197,1),(505197000,911179139862529,0),(512646755,775834210409072,0),(596613600,599422765808404,0),(620903255,1130999699837822,0),(627887700,721757545500529,0),(647365955,1134945983053697,1),(678640055,574573766399447,0),(702464400,630993031535404,1),(738782555,357528189526322,0),(745767000,417893737878154,1),(748405355,471970402786697,1),(757795500,82459664528779,0)])
private def orb229 : Orbit := (1243079213000625,87290680063487,[(33037655,207254118992416,0),(108256500,264873424777862,0),(216513000,442456169492237,1),(324769500,620038914206612,1),(374647055,1039919877542041,0),(377052755,144113587538416,0),(433026000,797621658920987,1),(502149155,799196601373666,1),(538234655,1035973594326166,0),(540640355,140167304322541,1),(541282500,975204403635362,0),(567103055,230931818287666,0),(581537255,1071490143269041,1),(627245555,211200402208291,1),(649539000,1152787148349737,0),(725879255,775518902078416,0),(757795500,87290680063487,0)])
private def orb230 : Orbit := (1243079213000625,89556735134404,[(57313355,980151854064197,1),(110662200,235569214121779,0),(170804700,1044557273376154,0),(182833200,709123200026779,1),(192032555,96184413708197,1),(293071955,676288046441822,1),(305523900,519701605664779,1),(309911855,565792116397322,0),(406139855,467135036000447,1),(423403200,215837798042404,1),(440243100,1237925150954029,1),(459065255,475027602432197,1),(495574200,689391783947404,1),(586567355,1059077518381697,0),(629869955,952527871553072,1),(634681355,388209371682947,1),(642321900,1072181255887279,0),(697653000,523647888880654,0),(735720755,968313004416572,1),(757795500,89556735134404,1)])
private def orb231 : Orbit := (1243079213000625,125993563562404,[(25383155,1127162602323572,1),(162508055,582575518532822,1),(178021800,631117815194404,1),(253924655,1048236938006072,1),(338124155,495757287783572,1),(445054500,145724979641779,0),(531659700,962605605327904,1),(673596000,1230952864007404,0),(718224755,665447466066197,0),(757795500,125993563562404,0)])
private def orb232 : Orbit := (1243079213000625,133616613467237,[(48784055,454606527045166,1),(108256500,311199358181612,0),(207560255,999193610835916,0),(216513000,488782102895987,0),(371147855,995247327620041,1),(375959255,446713960613416,0),(414450455,1030763876562916,0),(433026000,843947592324737,0),(433696055,79709621537041,1),(460158755,170474135502166,0),(541282500,1021530337039112,1),(649539000,1199113081753487,1),(698323055,987354761188291,0),(757795500,133616613467237,1)])
private def orb233 : Orbit := (1243079213000625,135523915518529,[(31274100,257858695210654,1),(52064555,658194415886822,0),(120285000,510420821026654,0),(177160955,902863975271072,1),(261360455,350384325048572,0),(324769500,1023437639090404,0),(389723400,703788698604529,0),(449005055,717388664124947,0),(469111500,727466397899779,0),(485090555,835777160601197,1),(505197000,964243390852279,0),(571695755,622677866943947,0),(635104800,324945509880529,0),(689575055,1092285569633072,1),(719304300,463065422436154,0),(735283355,82037066369072,0),(737689055,421417422934322,1),(757795500,135523915518529,1)])
private def orb234 : Orbit := (1243079213000625,149058591268487,[(92742755,243706545377791,0),(108256500,326641335982862,0),(229867655,148995748196791,0),(253924655,1135566552165541,0),(294821555,823810178111416,0),(422323655,583086901943041,1),(649539000,1214555059554737,0),(757795500,149058591268487,1)])
private def orb235 : Orbit := (1243079213000625,156779580169112,[(21883955,643934533662916,1),(77215055,1172736484590166,1),(79620755,276930194586541,1),(108256500,334362324883487,1),(125329055,659719666526416,0),(161414555,896496659478916,1),(187877255,987261173444041,0),(204717155,932013208421791,1),(216513000,511945069597862,0),(305756555,600525418288291,1),(324769500,689527814312237,0),(387550355,1220091883180666,0),(433026000,867110559026612,1),(466938455,249306212075416,1),(469344155,596579135072416,0),(515052455,979368607012291,0),(536703755,375587274983416,0),(541282500,1044693303740987,1),(548732255,868872676967791,1),(616091855,647880816878791,0),(630526055,245359928859541,1),(649539000,1222276048455362,0),(693074255,572901435777166,1),(719536955,663665949742291,0),(757795500,156779580169112,1)])
private def orb236 : Orbit := (1243079213000625,172221557970362,[(34787255,607918850084041,0),(216513000,527387047399112,1),(272951555,181720262769541,0),(275357255,528993185766541,1),(318659855,564509734709416,0),(433026000,882552536827862,1),(438944855,525046902550666,0),(527955755,943352923433416,0),(541282500,1060135281542237,1),(649539000,1237718026256612,1),(681920555,793394161230166,1),(757795500,172221557970362,1)])
private def orb237 : Orbit := (1243079213000625,187663535771612,[(2419655,974517642268666,1),(108256500,365246280485987,1),(216513000,542829025200362,0),(286292255,931108526894041,0),(324769500,720411769914737,0),(447474155,579889320681166,0),(449879855,927162243678166,0),(507616655,560157904601791,1),(572570555,1234972334516416,0),(635118755,319434628433416,0),(700072655,994249058348041,1),(757795500,187663535771612,0)])
private def orb238 : Orbit := (1243079213000625,228378555771904,[(4825355,1059155508168572,0),(12028500,1136023695423154,1),(64967855,842109931295447,1),(86605200,1045259181458029,1),(110662200,374391034759279,0),(192469955,183080634244322,1),(257423855,644795770501697,1),(315160655,88369837063322,1),(570164855,13390455961697,0),(591802200,630899443791154,0),(615859200,1203110510093029,1),(623076300,753234223483279,0),(635118755,475105592219072,0),(702464400,776911922778529,1),(731346755,376448511822197,1),(757795500,228378555771904,0)])
private def orb239 : Orbit := (1243079213000625,290739189357154,[(67359600,649850962001779,0),(115268855,181754807867447,1),(276450755,544812863727947,0),(377490155,1124916496461572,1),(403952855,1128862779677447,1),(504992255,465887199410447,1),(512414100,669582378081154,0),(526643555,1034151982496447,1),(543688200,791917157773279,1),(586990800,578817864116029,0),(623076300,815594857068529,0),(714492900,503838483014404,1),(723910955,272519321832572,0),(757795500,290739189357154,0)])
private def orb240 : Orbit := (1243079213000625,496503091796612,[(108256500,674085836510987,1),(144793355,1054909514579416,1),(149604755,506376147572791,1),(216513000,851668581225362,1),(267484055,119640392417041,1),(324769500,1029251325939737,0),(397391855,226190039245666,0),(433026000,1206834070654112,1),(479185655,845756504138041,1),(642773255,841810220922166,1),(654801755,92016409905916,1),(681264455,182780923871041,1),(741406955,163049507791666,0),(757795500,496503091796612,1)])
private def orb241 : Orbit := (5478756531373125,62082308781134,[(33679800,2566656723123134,1),(70216655,3095427713326087,1),(78586200,2253584921330384,0),(101039400,2097049020434009,1),(134719200,4601623434776009,1),(179625600,4288551632983259,1),(182482655,5443466226771712,0),(238615655,3878107217807962,0),(294748655,2312748208844212,0),(325571400,531690011470259,1),(350881655,747389199880462,0),(392931000,62082308781134,0)])
private def orb242 : Orbit := (5478756531373125,109104950947634,[(11226600,2770215266186009,1),(13063055,2451959978416087,1),(22453200,5431325581424384,1),(33679800,2613679365289634,0),(56133000,2457143464393259,1),(69196055,886600969452337,0),(78586200,2300607563496884,1),(125329055,4799998491861712,1),(145945800,1830999860807759,0),(181462055,3234639482897962,1),(213305400,1361392158118634,0),(235758600,1204856257222259,1),(237595055,1669280473934212,1),(280665000,891784455429509,1),(293728055,103921464970462,0),(314344800,3396358869771509,0),(348024600,422176752740384,1),(349861055,4017318987379837,0),(370477800,265640851844009,0),(381704400,2926751167082384,0),(392931000,109104950947634,1)])
private def orb243 : Orbit := (5478756531373125,256360067205884,[(11226600,2917470382444259,1),(20207255,4097752454243587,1),(76340255,2532393445279837,0),(123492600,2134790877962384,1),(132473255,967034436316087,1),(134719200,4795901193200759,0),(157172400,4639365292304384,1),(188606255,4880431958725462,0),(190852200,1665183175273259,0),(224532000,4169757589615259,1),(244739255,3315072949761712,0),(300872255,1749713940797962,0),(336798000,3387078085133384,1),(357005255,184354931834212,0),(392931000,256360067205884,1)])
private def orb244 : Orbit := (5478756531373125,264403413892259,[(11226600,2925513729130634,0),(78381455,4023506177138587,0),(134719200,4803944539887134,1),(157172400,4647408638990759,1),(190647455,892788159211087,1),(246780455,4806185681620462,1),(269438400,3864729134508884,1),(314344800,3551657332716134,1),(359046455,1675467663692962,0),(370477800,420939314788634,1),(392931000,264403413892259,0)])
private def orb245 : Orbit := (5478756531373125,294720643710134,[(33679800,2799295058052134,0),(38578055,2374620106431712,1),(56133000,2642759157155759,0),(89812800,5147333571497759,0),(94711055,809261097467962,1),(150844055,4722658619877337,0),(179625600,4521189967912259,1),(202078800,4364654067015884,1),(206977055,3157299610913587,0),(263110055,1591940601949837,0),(303118200,920864247295634,1),(314344800,3581974562534009,0),(319243055,26581592986087,1),(325571400,764328346399259,1),(348024600,607792445502884,0),(375376055,3939979115395462,1),(381704400,3112366859844884,0),(392931000,294720643710134,1)])
private def orb246 : Orbit := (5478756531373125,438882165089009,[(78586200,2630384777638259,0),(96752255,4988707779503587,0),(265151255,292630752612337,1),(291891600,3882671984809259,0),(348024600,751953966881759,1),(377417255,2640669266057962,1),(392931000,438882165089009,0)])
private def orb247 : Orbit := (5478756531373125,461156048220509,[(54907655,5183604256904212,1),(56133000,2809194561666134,0),(67359600,5470304876904509,0),(101039400,2496122759873384,0),(157172400,4844161273319009,1),(167173655,2052886238976712,0),(223306655,487527230012962,0),(224532000,4374553570629884,0),(279439655,4400924752422337,1),(280665000,1243835552702384,1),(303118200,1087299651806009,0),(335572655,2835565743458587,0),(392931000,461156048220509,0)])
private def orb248 : Orbit := (5478756531373125,752572685857634,[(7960055,4713377835239212,0),(64093055,3148018826275462,0),(112266000,5448649712748884,0),(120226055,1582659817311712,0),(190852200,2161395793925009,0),(213305400,2004859893028634,0),(224532000,4665970208267009,0),(232492055,3930698330757337,1),(258211800,1691788091235884,1),(288625055,2365339321793587,0),(336798000,3883290703785134,1),(392931000,752572685857634,1)])
private def orb249 : Orbit := (5478756531373125,1159689771983384,[(50825255,2201378793186712,1),(163091255,4549417306632337,0),(168399000,2725048780947134,1),(190852200,2568512880050759,0),(213305400,2411976979154384,1),(219224255,2984058297668587,0),(325571400,1629297474672509,0),(331490255,5332096811114212,1),(359251200,4133871889014509,0),(387623255,3766737802150462,1),(392931000,1159689771983384,0)])
private def orb250 : Orbit := (5478756531373125,1457912318355134,[(11226600,4119022633593509,0),(48784055,3364570467831712,1),(56133000,3805950831800759,1),(104917055,1799211458867962,1),(190852200,2866735426422509,0),(217183055,4147249972313587,0),(258211800,2397127723733384,0),(273316055,2581890963349837,1),(280665000,2240591822837009,0),(329449055,1016531954386087,0),(385582055,4929929476795462,1),(392931000,1457912318355134,1)])
private def orb251 : Orbit := (5478756531373125,1837187050566509,[(45722255,787605933312337,1),(78586200,4028689663115759,0),(157988255,3135644446757962,1),(168399000,3402546059530259,0),(214121255,1570285437794212,1),(291891600,5280976870286759,0),(325571400,2306794753255634,1),(326387255,3918323951239837,1),(348024600,2150258852359259,0),(392931000,1837187050566509,0)])
private def q252_0 : { xs : List Point // Path 8701554491004375 (0,29104929207559,0) xs } := ⟨[(140638055,516182517553487,0),(370477800,3868838498253934,1),(724115700,7929563927389309,0)], checkPathQM_sound (by decide +kernel)⟩
private def q252_1 : { xs : List Point // Path 8701554491004375 (724115700,7929563927389309,0) xs } := ⟨[(1145113200,2404767425164309,0)], checkPathQM_sound (by decide +kernel)⟩
private def q252_2 : { xs : List Point // Path 8701554491004375 (1145113200,2404767425164309,0) xs } := ⟨[(1936588500,719704491985684,1)], checkPathQM_sound (by decide +kernel)⟩
private def q252_3 : { xs : List Point // Path 8701554491004375 (1936588500,719704491985684,1) xs } := ⟨[(2683462955,1234406062842737,1),(2750822555,792422342664737,1),(2812263300,6631236749366434,1),(2913302700,5305285588832434,1)], checkPathQM_sound (by decide +kernel)⟩
private def q252_4 : { xs : List Point // Path 8701554491004375 (2913302700,5305285588832434,1) xs } := ⟨[(3239179655,6289594862378612,0),(3407578655,5184635561933612,0)], checkPathQM_sound (by decide +kernel)⟩
private def q252_5 : { xs : List Point // Path 8701554491004375 (3407578655,5184635561933612,0) xs } := ⟨[(4114854455,543806500064612,1),(4451652455,7035442390178987,0)], checkPathQM_sound (by decide +kernel)⟩
private def q252_6 : { xs : List Point // Path 8701554491004375 (4451652455,7035442390178987,0) xs } := ⟨[(5304568500,29104929207559,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb252 : Orbit := (8701554491004375,29104929207559,q252_0.1 ++ (q252_1.1 ++ (q252_2.1 ++ (q252_3.1 ++ (q252_4.1 ++ (q252_5.1 ++ (q252_6.1)))))))
private lemma orb252_ok : OrbitValid orb252 := ⟨by decide, by decide, Path.trans (q252_0.2) (Path.trans (q252_1.2) (Path.trans (q252_2.2) (Path.trans (q252_3.2) (Path.trans (q252_4.2) (Path.trans (q252_5.2) (q252_6.2)))))), by decide +kernel⟩
private def q253_0 : { xs : List Point // Path 8701554491004375 (0,44894913801643,0) xs } := ⟨[(454677300,6757522664005018,1),(488357100,5321075573426518,1),(555716700,2448181392269518,1),(599908055,1173805002898799,0),(623076300,8276841702116893,0),(684107555,8079800630680049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q253_1 : { xs : List Point // Path 8701554491004375 (684107555,8079800630680049,0) xs } := ⟨[(1044073800,7724362051894393,1),(1128273300,4133244325448143,0),(1138784855,7085337260279549,1),(1212472800,542126599001893,0),(1458742955,262213580031674,1),(1700829900,5818307258626768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q253_2 : { xs : List Point // Path 8701554491004375 (1700829900,5818307258626768,1) xs } := ⟨[(1913420255,7969304700635549,0),(1953428400,3746508570292393,1),(2031299555,5455522292123174,1),(2098659155,4019075201544674,0),(2368097555,6974841330235049,1),(2620696055,1588164740565674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q253_3 : { xs : List Point // Path 8701554491004375 (2620696055,1588164740565674,1) xs } := ⟨[(2957494055,3107483778677549,1),(3041693555,1311924915454424,0),(3294292055,4626802816789424,0),(3317460300,6481282838893768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q253_4 : { xs : List Point // Path 8701554491004375 (3317460300,6481282838893768,1) xs } := ⟨[(3850008755,1477668810521174,1),(3906856800,7448122226783143,0),(4237326455,1919652530699174,0),(4361534100,5459195485982143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q253_5 : { xs : List Point // Path 8701554491004375 (4361534100,5459195485982143,1) xs } := ⟨[(4388885555,7389201067901924,1),(4580452800,4823843888226268,0),(4664652300,1232726161780018,1),(5062481555,1726284653121299,1),(5085649800,680246511557518,1),(5102489700,8663577457272643,1),(5129841155,289837562542799,0),(5304568500,44894913801643,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb253 : Orbit := (8701554491004375,44894913801643,q253_0.1 ++ (q253_1.1 ++ (q253_2.1 ++ (q253_3.1 ++ (q253_4.1 ++ (q253_5.1))))))
private lemma orb253_ok : OrbitValid orb253 := ⟨by decide, by decide, Path.trans (q253_0.2) (Path.trans (q253_1.2) (Path.trans (q253_2.2) (Path.trans (q253_3.2) (Path.trans (q253_4.2) (q253_5.2))))), by decide +kernel⟩
private def q254_0 : { xs : List Point // Path 8701554491004375 (0,62302125222938,0) xs } := ⟨[(454677300,3045692236424438,0),(606236400,4040155606824938,1),(800455955,7389560139338359,0),(834135755,732180354157234,0),(985694855,1229412039357484,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_1 : { xs : List Point // Path 8701554491004375 (985694855,1229412039357484,0) xs } := ⟨[(1515591000,1305381338223563,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_2 : { xs : List Point // Path 8701554491004375 (1515591000,1305381338223563,0) xs } := ⟨[(2854923755,1560899829490984,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_3 : { xs : List Point // Path 8701554491004375 (2854923755,1560899829490984,0) xs } := ⟨[(2879622900,1553997180823688,1),(3334300200,4537387292025188,1)], checkPathQM_sound (by decide +kernel)⟩
private def q254_4 : { xs : List Point // Path 8701554491004375 (3334300200,4537387292025188,1) xs } := ⟨[(3949517255,7085696331715984,0),(4092095700,808149653023313,0),(4134756155,925548231735109,0),(4336834955,4489041975670234,0)], checkPathQM_sound (by decide +kernel)⟩
private def q254_5 : { xs : List Point // Path 8701554491004375 (4336834955,4489041975670234,0) xs } := ⟨[(4522073855,7030448366693734,1),(4546773000,3791539764224813,1),(5027270855,2886850990024984,1),(5178829955,3384082675225234,0),(5304568500,62302125222938,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb254 : Orbit := (8701554491004375,62302125222938,q254_0.1 ++ (q254_1.1 ++ (q254_2.1 ++ (q254_3.1 ++ (q254_4.1 ++ (q254_5.1))))))
private lemma orb254_ok : OrbitValid orb254 := ⟨by decide, by decide, Path.trans (q254_0.2) (Path.trans (q254_1.2) (Path.trans (q254_2.2) (Path.trans (q254_3.2) (Path.trans (q254_4.2) (q254_5.2))))), by decide +kernel⟩
private def q255_0 : { xs : List Point // Path 8701554491004375 (0,82172677909208,0) xs } := ⟨[(370477800,6104200865334458,0),(1044073800,441284450553833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q255_1 : { xs : List Point // Path 8701554491004375 (1044073800,441284450553833,0) xs } := ⟨[(1184711855,336345203163094,1),(1330352100,8258871501202208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q255_2 : { xs : List Point // Path 8701554491004375 (1330352100,8258871501202208,0) xs } := ⟨[(3306539255,7297588795966594,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_3 : { xs : List Point // Path 8701554491004375 (3306539255,7297588795966594,1) xs } := ⟨[(3536379000,2982690841577333,1),(3940536600,4805873687311583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_4 : { xs : List Point // Path 8701554491004375 (3940536600,4805873687311583,1) xs } := ⟨[(4367452955,2076656101363969,1)], checkPathQM_sound (by decide +kernel)⟩
private def q255_5 : { xs : List Point // Path 8701554491004375 (4367452955,2076656101363969,1) xs } := ⟨[(5220369000,1877731541132333,0),(5304568500,82172677909208,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb255 : Orbit := (8701554491004375,82172677909208,q255_0.1 ++ (q255_1.1 ++ (q255_2.1 ++ (q255_3.1 ++ (q255_4.1 ++ (q255_5.1))))))
private lemma orb255_ok : OrbitValid orb255 := ⟨by decide, by decide, Path.trans (q255_0.2) (Path.trans (q255_1.2) (Path.trans (q255_2.2) (Path.trans (q255_3.2) (Path.trans (q255_4.2) (q255_5.2))))), by decide +kernel⟩
private def q256_0 : { xs : List Point // Path 8701554491004375 (0,104556991751813,0) xs } := ⟨[(54907655,7507917439899859,0),(408545555,2867088378030859,0),(454677300,3087947102953313,1),(593784455,5408494769054359,1),(610624355,6430582121965984,1),(947422355,767665707185359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q256_1 : { xs : List Point // Path 8701554491004375 (947422355,767665707185359,1) xs } := ⟨[(1060913700,7065800584555313,0),(1212472800,8060263954955813,1),(1351579955,7894653195055609,0),(1688377955,2231736780274984,1)], checkPathQM_sound (by decide +kernel)⟩
private def q256_2 : { xs : List Point // Path 8701554491004375 (1688377955,2231736780274984,1) xs } := ⟨[(2424945600,7314416427155438,1),(2728063800,601788676952063,1)], checkPathQM_sound (by decide +kernel)⟩
private def q256_3 : { xs : List Point // Path 8701554491004375 (2728063800,601788676952063,1) xs } := ⟨[(3119769455,2093616867719359,1),(3355528055,7701285317477734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q256_4 : { xs : List Point // Path 8701554491004375 (3355528055,7701285317477734,1) xs } := ⟨[(4243654800,1844867889952688,1)], checkPathQM_sound (by decide +kernel)⟩
private def q256_5 : { xs : List Point // Path 8701554491004375 (4243654800,1844867889952688,1) xs } := ⟨[(4466961455,5546614681609984,0),(4698332100,4828258001154188,0)], checkPathQM_sound (by decide +kernel)⟩
private def q256_6 : { xs : List Point // Path 8701554491004375 (4698332100,4828258001154188,0) xs } := ⟨[(5304568500,104556991751813,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb256 : Orbit := (8701554491004375,104556991751813,q256_0.1 ++ (q256_1.1 ++ (q256_2.1 ++ (q256_3.1 ++ (q256_4.1 ++ (q256_5.1 ++ (q256_6.1)))))))
private lemma orb256_ok : OrbitValid orb256 := ⟨by decide, by decide, Path.trans (q256_0.2) (Path.trans (q256_1.2) (Path.trans (q256_2.2) (Path.trans (q256_3.2) (Path.trans (q256_4.2) (Path.trans (q256_5.2) (q256_6.2)))))), by decide +kernel⟩
private def q257_0 : { xs : List Point // Path 8701554491004375 (0,188625239281684,0) xs } := ⟨[(1080610655,3284585982255362,1)], checkPathQM_sound (by decide +kernel)⟩
private def q257_1 : { xs : List Point // Path 8701554491004375 (1080610655,3284585982255362,1) xs } := ⟨[(1181650055,2621610401988362,0),(1431391500,7508980604729809,0),(1448231400,7287988744640809,1),(1872085955,6792831761168237,1),(1956285455,6240352110945737,0),(2054467800,8033836272441184,0)], checkPathQM_sound (by decide +kernel)⟩
private def q257_2 : { xs : List Point // Path 8701554491004375 (2054467800,8033836272441184,0) xs } := ⟨[(2225723855,4472417230233737,1),(2613041555,1931010839210237,0),(2747760755,1047043398854237,1),(2829103200,6569765199351559,0)], checkPathQM_sound (by decide +kernel)⟩
private def q257_3 : { xs : List Point // Path 8701554491004375 (2829103200,6569765199351559,0) xs } := ⟨[(3216420900,1486952417304559,0),(3401659800,7757596447329934,0),(3519539100,6210653426706934,0)], checkPathQM_sound (by decide +kernel)⟩
private def q257_4 : { xs : List Point // Path 8701554491004375 (3519539100,6210653426706934,0) xs } := ⟨[(4381231055,7732047166546487,0),(4515950255,6848079726190487,1)], checkPathQM_sound (by decide +kernel)⟩
private def q257_5 : { xs : List Point // Path 8701554491004375 (4515950255,6848079726190487,1) xs } := ⟨[(5169849300,1956560119993684,0),(5304568500,188625239281684,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb257 : Orbit := (8701554491004375,188625239281684,q257_0.1 ++ (q257_1.1 ++ (q257_2.1 ++ (q257_3.1 ++ (q257_4.1 ++ (q257_5.1))))))
private lemma orb257_ok : OrbitValid orb257 := ⟨by decide, by decide, Path.trans (q257_0.2) (Path.trans (q257_1.2) (Path.trans (q257_2.2) (Path.trans (q257_3.2) (Path.trans (q257_4.2) (q257_5.2))))), by decide +kernel⟩
private def q258_0 : { xs : List Point // Path 8701554491004375 (0,222477549506813,0) xs } := ⟨[(286073555,1683515372415859,1),(757795500,5194794401509313,1),(909354600,6189257771909813,1),(1027029155,3147586445505484,1)], checkPathQM_sound (by decide +kernel)⟩
private def q258_1 : { xs : List Point // Path 8701554491004375 (1027029155,3147586445505484,1) xs } := ⟨[(1818709200,3454483503308438,1),(1970268300,4448946873708938,1)], checkPathQM_sound (by decide +kernel)⟩
private def q258_2 : { xs : List Point // Path 8701554491004375 (1970268300,4448946873708938,1) xs } := ⟨[(2862578255,1434899529815734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q258_3 : { xs : List Point // Path 8701554491004375 (2862578255,1434899529815734,1) xs } := ⟨[(3249895955,7539799664774359,1),(3603533855,2898970602905359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q258_4 : { xs : List Point // Path 8701554491004375 (3603533855,2898970602905359,1) xs } := ⟨[(4327649555,3340954323083359,0),(4395213900,2957251818108188,0)], checkPathQM_sound (by decide +kernel)⟩
private def q258_5 : { xs : List Point // Path 8701554491004375 (4395213900,2957251818108188,0) xs } := ⟨[(4681287455,7401679752218734,0),(5001450300,6935105299710188,0),(5304568500,222477549506813,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb258 : Orbit := (8701554491004375,222477549506813,q258_0.1 ++ (q258_1.1 ++ (q258_2.1 ++ (q258_3.1 ++ (q258_4.1 ++ (q258_5.1))))))
private lemma orb258_ok : OrbitValid orb258 := ⟨by decide, by decide, Path.trans (q258_0.2) (Path.trans (q258_1.2) (Path.trans (q258_2.2) (Path.trans (q258_3.2) (Path.trans (q258_4.2) (q258_5.2))))), by decide +kernel⟩
private def q259_0 : { xs : List Point // Path 8701554491004375 (0,231274906475518,0) xs } := ⟨[(348840455,206638057904549,1),(555716700,2634561384943393,0),(656756100,7026774604212268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_1 : { xs : List Point // Path 8701554491004375 (656756100,7026774604212268,1) xs } := ⟨[(1397711700,1529602084498393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q259_2 : { xs : List Point // Path 8701554491004375 (1397711700,1529602084498393,0) xs } := ⟨[(1953428400,3932888562966268,0),(2133869855,5648562612596174,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_3 : { xs : List Point // Path 8701554491004375 (2133869855,5648562612596174,1) xs } := ⟨[(2588547155,4654099242195674,1),(3165901200,4430120248166518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q259_4 : { xs : List Point // Path 8701554491004375 (3165901200,4430120248166518,1) xs } := ⟨[(3262143155,7692737318419424,0),(3300620400,7385886376856893,0),(3481061855,3024284274039299,0),(3902059355,2748044448928049,1),(4092095700,8435597712279643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q259_5 : { xs : List Point // Path 8701554491004375 (4092095700,8435597712279643,0) xs } := ⟨[(4794574055,1118229480771674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q259_6 : { xs : List Point // Path 8701554491004375 (4794574055,1118229480771674,0) xs } := ⟨[(5249251355,123766110371174,1),(5304568500,231274906475518,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb259 : Orbit := (8701554491004375,231274906475518,q259_0.1 ++ (q259_1.1 ++ (q259_2.1 ++ (q259_3.1 ++ (q259_4.1 ++ (q259_5.1 ++ (q259_6.1)))))))
private lemma orb259_ok : OrbitValid orb259 := ⟨by decide, by decide, Path.trans (q259_0.2) (Path.trans (q259_1.2) (Path.trans (q259_2.2) (Path.trans (q259_3.2) (Path.trans (q259_4.2) (Path.trans (q259_5.2) (q259_6.2)))))), by decide +kernel⟩
private def q260_0 : { xs : List Point // Path 8701554491004375 (0,231975460538708,0) xs } := ⟨[(209528555,4312233342135844,1),(235758600,5646276032719208,1),(370477800,6254003647963958,0),(909354600,8684914108942958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q260_1 : { xs : List Point // Path 8701554491004375 (909354600,8684914108942958,0) xs } := ⟨[(1270442255,7792855138537594,0),(1667150100,1226438830939208,0),(1700829900,5729147980252583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q260_2 : { xs : List Point // Path 8701554491004375 (1700829900,5729147980252583,1) xs } := ⟨[(1987108200,4845180539896583,0),(2037627900,7248467018364458,1),(2331355955,2571922443934969,0),(2677544100,5784395945274833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q260_3 : { xs : List Point // Path 8701554491004375 (2677544100,5784395945274833,0) xs } := ⟨[(3392269655,6052544240336719,1),(3570058800,7635202773520208,1),(3620578500,1336934760983708,1),(3687938100,1640798568606083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q260_4 : { xs : List Point // Path 8701554491004375 (3687938100,1640798568606083,0) xs } := ⟨[(3906856800,452967320627708,0),(3923696700,7055099140786583,0),(3974216400,756831128250083,1),(4453183355,831611545734094,1)], checkPathQM_sound (by decide +kernel)⟩
private def q260_5 : { xs : List Point // Path 8701554491004375 (4453183355,831611545734094,1) xs } := ⟨[(4984610400,5314788242585708,1),(5237208900,8629666143920708,0),(5254048800,6530243473075208,1),(5304568500,231975460538708,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb260 : Orbit := (8701554491004375,231975460538708,q260_0.1 ++ (q260_1.1 ++ (q260_2.1 ++ (q260_3.1 ++ (q260_4.1 ++ (q260_5.1))))))
private lemma orb260_ok : OrbitValid orb260 := ⟨by decide, by decide, Path.trans (q260_0.2) (Path.trans (q260_1.2) (Path.trans (q260_2.2) (Path.trans (q260_3.2) (Path.trans (q260_4.2) (q260_5.2))))), by decide +kernel⟩
private def q261_0 : { xs : List Point // Path 8701554491004375 (0,247106833211143,0) xs } := ⟨[(215652155,3450326881780049,0),(232492055,3091215109135424,1),(639916200,7760830076237143,0),(737689055,1019416420801049,1),(1010394000,661466570878018,1),(1027233900,8644797516593143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_1 : { xs : List Point // Path 8701554491004375 (1027233900,8644797516593143,1) xs } := ⟨[(1262992500,7291222373548018,1),(1613363855,8450267716293674,1),(1768189500,3147624996879268,1),(1818709200,992954361011518,1),(1919748600,5385167580280393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_2 : { xs : List Point // Path 8701554491004375 (1919748600,5385167580280393,1) xs } := ⟨[(2202760355,4582910164736174,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_3 : { xs : List Point // Path 8701554491004375 (2202760355,4582910164736174,1) xs } := ⟨[(3516272555,2676855371468549,0)], checkPathQM_sound (by decide +kernel)⟩
private def q261_4 : { xs : List Point // Path 8701554491004375 (3516272555,2676855371468549,0) xs } := ⟨[(3768871055,5991733272803549,1),(4375107455,1765263948601424,1)], checkPathQM_sound (by decide +kernel)⟩
private def q261_5 : { xs : List Point // Path 8701554491004375 (4375107455,1765263948601424,1) xs } := ⟨[(4630972500,2871385171768018,1),(5200262555,1571896071023549,1),(5304568500,247106833211143,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb261 : Orbit := (8701554491004375,247106833211143,q261_0.1 ++ (q261_1.1 ++ (q261_2.1 ++ (q261_3.1 ++ (q261_4.1 ++ (q261_5.1))))))
private lemma orb261_ok : OrbitValid orb261 := ⟨by decide, by decide, Path.trans (q261_0.2) (Path.trans (q261_1.2) (Path.trans (q261_2.2) (Path.trans (q261_3.2) (Path.trans (q261_4.2) (q261_5.2))))), by decide +kernel⟩
private def q262_0 : { xs : List Point // Path 8701554491004375 (0,299667097834309,0) xs } := ⟨[(84199500,7896262288393684,1),(117879300,7454278568215684,1),(229430255,4092887731385237,0),(397829255,2987928430940237,1),(505197000,2371465786168684,1),(616747955,1551481340361737,0),(667267655,1219993550228237,0),(757795500,7758142375838059,0),(852506555,4538319738737,0)], checkPathQM_sound (by decide +kernel)⟩
private def q262_1 : { xs : List Point // Path 8701554491004375 (852506555,4538319738737,0) xs } := ⟨[(1239824255,6164686419719612,0),(1364031900,8503989903638434,0),(1397711700,8062006183460434,0),(1768189500,3200185261502434,1)], checkPathQM_sound (by decide +kernel)⟩
private def q262_2 : { xs : List Point // Path 8701554491004375 (1768189500,3200185261502434,1) xs } := ⟨[(1896580355,1855345147984112,0),(1936588500,990266660612434,1),(2138667300,7039918830548809,1),(2155507200,6818926970459809,0),(2290226400,5050992089747809,1),(2401777355,7242021737653487,0),(2441785500,3062065348946809,0),(2587016255,6026566507163987,0)], checkPathQM_sound (by decide +kernel)⟩
private def q262_3 : { xs : List Point // Path 8701554491004375 (2587016255,6026566507163987,0) xs } := ⟨[(2923814255,3816647906273987,1),(3008013755,3264168256051487,0)], checkPathQM_sound (by decide +kernel)⟩
private def q262_4 : { xs : List Point // Path 8701554491004375 (3008013755,3264168256051487,0) xs } := ⟨[(3704778000,3890784824280559,0),(3715289555,7324893685186862,0),(3765809255,6993405895053362,0),(3934208255,5888446594608362,1)], checkPathQM_sound (by decide +kernel)⟩
private def q262_5 : { xs : List Point // Path 8701554491004375 (3934208255,5888446594608362,1) xs } := ⟨[(4102607255,4783487294163362,0),(4186806755,4231007643940862,0),(4209975000,5962583512614934,0),(4456245155,2463072763228862,0),(4630972500,437787010389934,1),(4782531600,7150414760593309,1)], checkPathQM_sound (by decide +kernel)⟩
private def q262_6 : { xs : List Point // Path 8701554491004375 (4782531600,7150414760593309,1) xs } := ⟨[(5304568500,299667097834309,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb262 : Orbit := (8701554491004375,299667097834309,q262_0.1 ++ (q262_1.1 ++ (q262_2.1 ++ (q262_3.1 ++ (q262_4.1 ++ (q262_5.1 ++ (q262_6.1)))))))
private lemma orb262_ok : OrbitValid orb262 := ⟨by decide, by decide, Path.trans (q262_0.2) (Path.trans (q262_1.2) (Path.trans (q262_2.2) (Path.trans (q262_3.2) (Path.trans (q262_4.2) (Path.trans (q262_5.2) (q262_6.2)))))), by decide +kernel⟩
private def q263_0 : { xs : List Point // Path 8701554491004375 (0,302073925991438,0) xs } := ⟨[(1970268300,4528543250193563,1)], checkPathQM_sound (by decide +kernel)⟩
private def q263_1 : { xs : List Point // Path 8701554491004375 (1970268300,4528543250193563,1) xs } := ⟨[(2273386500,6517469990994563,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_2 : { xs : List Point // Path 8701554491004375 (2273386500,6517469990994563,0) xs } := ⟨[(3369306155,6142768612482484,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_3 : { xs : List Point // Path 8701554491004375 (3369306155,6142768612482484,0) xs } := ⟨[(3520865255,6640000297682734,1),(4092095700,1047921453791813,1),(4211301155,5037809312037484,1),(4228141055,6059896664949109,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_4 : { xs : List Point // Path 8701554491004375 (4228141055,6059896664949109,0) xs } := ⟨[(4800697655,6004648699926859,0)], checkPathQM_sound (by decide +kernel)⟩
private def q263_5 : { xs : List Point // Path 8701554491004375 (4800697655,6004648699926859,0) xs } := ⟨[(5304568500,302073925991438,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb263 : Orbit := (8701554491004375,302073925991438,q263_0.1 ++ (q263_1.1 ++ (q263_2.1 ++ (q263_3.1 ++ (q263_4.1 ++ (q263_5.1))))))
private lemma orb263_ok : OrbitValid orb263 := ⟨by decide, by decide, Path.trans (q263_0.2) (Path.trans (q263_1.2) (Path.trans (q263_2.2) (Path.trans (q263_3.2) (Path.trans (q263_4.2) (q263_5.2))))), by decide +kernel⟩
private def q264_0 : { xs : List Point // Path 8701554491004375 (0,302682355338268,0) xs } := ⟨[(74809355,927045317226299,0),(260048255,5678370309139799,0),(478966955,1009917264759674,1),(899964455,733677439648424,0),(967324055,7998784840074299,0)], checkPathQM_sound (by decide +kernel)⟩
private def q264_1 : { xs : List Point // Path 8701554491004375 (967324055,7998784840074299,0) xs } := ⟨[(1077753600,6545702402852518,1),(1085203355,5485002431561924,1),(1094593500,5827478857563268,1),(1195632900,1518137585827768,1),(1270442255,1534772932471049,0),(1330352100,4473903714518143,1),(1455681155,6286097924384549,0),(1523040755,4849650833806049,1),(1768189500,3203200519006393,1),(1801869300,1766753428427893,1),(1902908700,6158966647696768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q264_2 : { xs : List Point // Path 8701554491004375 (1902908700,6158966647696768,1) xs } := ⟨[(2095597355,1341405054893174,1),(2593344600,2816464763850643,0),(2651314055,6893825539629299,0),(2660704200,8645125073698018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q264_3 : { xs : List Point // Path 8701554491004375 (2660704200,8645125073698018,0) xs } := ⟨[(3233260800,1628633515872268,0),(3291230255,1949132670137924,1),(3334300200,6020846735141143,0),(3392269655,8496016525274549,0),(3628028255,3468451708249799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q264_4 : { xs : List Point // Path 8701554491004375 (3628028255,3468451708249799,1) xs } := ⟨[(3923696700,6987686123030518,0),(3947986355,5346882519006299,0),(4099545455,2114876565204674,0),(4428893700,2844088746361768,0),(4436343455,3634195603316549,0),(4462573500,1407641655783268,0),(4563612900,5799854875052143,0),(4614132600,3645184239184393,0),(4621582355,8385520595230049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q264_5 : { xs : List Point // Path 8701554491004375 (4621582355,8385520595230049,1) xs } := ⟨[(5035130100,3092704588961893,1),(5304568500,302682355338268,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb264 : Orbit := (8701554491004375,302682355338268,q264_0.1 ++ (q264_1.1 ++ (q264_2.1 ++ (q264_3.1 ++ (q264_4.1 ++ (q264_5.1))))))
private lemma orb264_ok : OrbitValid orb264 := ⟨by decide, by decide, Path.trans (q264_0.2) (Path.trans (q264_1.2) (Path.trans (q264_2.2) (Path.trans (q264_3.2) (Path.trans (q264_4.2) (q264_5.2))))), by decide +kernel⟩
private def q265_0 : { xs : List Point // Path 8701554491004375 (0,380249643345458,0) xs } := ⟨[(16839900,6982381463504333,1),(50519700,2783536121813333,1),(84199500,7286245271126708,0),(336798000,1899568681457333,1),(380989355,1368150083519344,0),(623076300,1015601241101333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q265_1 : { xs : List Point // Path 8701554491004375 (623076300,1015601241101333,0) xs } := ⟨[(1431391500,4661966932569833,0),(1441903055,4848771879921094,1)], checkPathQM_sound (by decide +kernel)⟩
private def q265_2 : { xs : List Point // Path 8701554491004375 (1441903055,4848771879921094,1) xs } := ⟨[(1953428400,490745573389958,1),(2104987500,7700605008793583,1),(2323906200,6512773760815208,0),(2424945600,2617792226746583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q265_3 : { xs : List Point // Path 8701554491004375 (2424945600,2617792226746583,1) xs } := ⟨[(2502816755,8329393676322844,1),(2946982500,7148125358571083,0),(3031182000,5352566495347958,1),(3401659800,2673040191768833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q265_4 : { xs : List Point // Path 8701554491004375 (3401659800,2673040191768833,1) xs } := ⟨[(3563730455,3108460981720219,0),(4378374000,2728288156791083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q265_5 : { xs : List Point // Path 8701554491004375 (4378374000,2728288156791083,0) xs } := ⟨[(4624644155,6589082778121969,0),(4715172000,4247607194902958,1),(4967770500,7562485096237958,0),(5304568500,380249643345458,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb265 : Orbit := (8701554491004375,380249643345458,q265_0.1 ++ (q265_1.1 ++ (q265_2.1 ++ (q265_3.1 ++ (q265_4.1 ++ (q265_5.1))))))
private lemma orb265_ok : OrbitValid orb265 := ⟨by decide, by decide, Path.trans (q265_0.2) (Path.trans (q265_1.2) (Path.trans (q265_2.2) (Path.trans (q265_3.2) (Path.trans (q265_4.2) (q265_5.2))))), by decide +kernel⟩
private def q266_0 : { xs : List Point // Path 8701554491004375 (0,401318986047184,0) xs } := ⟨[(117879300,7555930456428559,0),(644304155,785216086357487,0),(757795500,7859794264050934,1),(762183455,11744576045987,1),(896902655,7829331626694362,1)], checkPathQM_sound (by decide +kernel)⟩
private def q266_1 : { xs : List Point // Path 8701554491004375 (896902655,7829331626694362,1) xs } := ⟨[(1284220355,5287925235670862,1),(1532430900,6395723190961309,1),(1768189500,3301837149715309,1)], checkPathQM_sound (by decide +kernel)⟩
private def q266_2 : { xs : List Point // Path 8701554491004375 (1768189500,3301837149715309,1) xs } := ⟨[(1940976455,978583963935362,0),(2172347100,6699586998583684,1),(2412493655,6586252413693737,0),(2711223900,8329401966740059,1)], checkPathQM_sound (by decide +kernel)⟩
private def q266_3 : { xs : List Point // Path 8701554491004375 (2711223900,8329401966740059,1) xs } := ⟨[(3098541600,3246589184693059,0),(3367980000,8412273914273434,0),(3726005855,6669124361227112,0)], checkPathQM_sound (by decide +kernel)⟩
private def q266_4 : { xs : List Point // Path 8701554491004375 (3726005855,6669124361227112,0) xs } := ⟨[(4378374000,3854316799937809,0),(4416441755,2138791229402612,1)], checkPathQM_sound (by decide +kernel)⟩
private def q266_5 : { xs : List Point // Path 8701554491004375 (4416441755,2138791229402612,1) xs } := ⟨[(4854279155,7967451539249987,1),(5106877655,6310012588582487,0),(5304568500,401318986047184,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb266 : Orbit := (8701554491004375,401318986047184,q266_0.1 ++ (q266_1.1 ++ (q266_2.1 ++ (q266_3.1 ++ (q266_4.1 ++ (q266_5.1))))))
private lemma orb266_ok : OrbitValid orb266 := ⟨by decide, by decide, Path.trans (q266_0.2) (Path.trans (q266_1.2) (Path.trans (q266_2.2) (Path.trans (q266_3.2) (Path.trans (q266_4.2) (q266_5.2))))), by decide +kernel⟩
private def q267_0 : { xs : List Point // Path 8701554491004375 (0,428506225751809,0) xs } := ⟨[(33679800,8688076996578184,0),(82463855,7254032164832237,1),(267702755,6038576934342737,1),(958138655,1508243802518237,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_1 : { xs : List Point // Path 8701554491004375 (958138655,1508243802518237,0) xs } := ⟨[(1446495755,7005416322232112,1),(1549270800,6201918570576934,1),(1582950600,5759934850398934,1)], checkPathQM_sound (by decide +kernel)⟩
private def q267_2 : { xs : List Point // Path 8701554491004375 (1582950600,5759934850398934,1) xs } := ⟨[(2170611455,2254091330318612,0),(2222866800,6063798658021309,1),(2355850355,1038636099829112,0),(2357586000,4295863777309309,1)], checkPathQM_sound (by decide +kernel)⟩
private def q267_3 : { xs : List Point // Path 8701554491004375 (2357586000,4295863777309309,1) xs } := ⟨[(3214685255,4104898158563987,0),(3250100700,1284849683596684,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_4 : { xs : List Point // Path 8701554491004375 (3250100700,1284849683596684,0) xs } := ⟨[(3955640855,7944631727610362,1),(4125775500,7196381940977434,0)], checkPathQM_sound (by decide +kernel)⟩
private def q267_5 : { xs : List Point // Path 8701554491004375 (4125775500,7196381940977434,0) xs } := ⟨[(5304568500,428506225751809,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb267 : Orbit := (8701554491004375,428506225751809,q267_0.1 ++ (q267_1.1 ++ (q267_2.1 ++ (q267_3.1 ++ (q267_4.1 ++ (q267_5.1))))))
private lemma orb267_ok : OrbitValid orb267 := ⟨by decide, by decide, Path.trans (q267_0.2) (Path.trans (q267_1.2) (Path.trans (q267_2.2) (Path.trans (q267_3.2) (Path.trans (q267_4.2) (q267_5.2))))), by decide +kernel⟩
private def q268_0 : { xs : List Point // Path 8701554491004375 (0,467161461838958,0) xs } := ⟨[(67359600,771025269461333,0),(623076300,1102513059594833,1),(811172255,2145443093387719,0)], checkPathQM_sound (by decide +kernel)⟩
private def q268_1 : { xs : List Point // Path 8701554491004375 (811172255,2145443093387719,0) xs } := ⟨[(1279832400,6240573806664083,0),(1347192000,6544437614286458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q268_2 : { xs : List Point // Path 8701554491004375 (1347192000,6544437614286458,1) xs } := ⟨[(1872085955,5626064889789469,0),(2307066300,8699108250154208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q268_3 : { xs : List Point // Path 8701554491004375 (2307066300,8699108250154208,1) xs } := ⟨[(2932999655,405132195186844,0),(3048021900,3340055642995958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q268_4 : { xs : List Point // Path 8701554491004375 (3048021900,3340055642995958,1) xs } := ⟨[(3993913355,3885753991588594,0),(4075255800,5798590086486083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q268_5 : { xs : List Point // Path 8701554491004375 (4075255800,5798590086486083,1) xs } := ⟨[(4597292700,1627368727306208,0),(5054827055,7366375787990344,0)], checkPathQM_sound (by decide +kernel)⟩
private def q268_6 : { xs : List Point // Path 8701554491004375 (5054827055,7366375787990344,0) xs } := ⟨[(5304568500,467161461838958,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb268 : Orbit := (8701554491004375,467161461838958,q268_0.1 ++ (q268_1.1 ++ (q268_2.1 ++ (q268_3.1 ++ (q268_4.1 ++ (q268_5.1 ++ (q268_6.1)))))))
private lemma orb268_ok : OrbitValid orb268 := ⟨by decide, by decide, Path.trans (q268_0.2) (Path.trans (q268_1.2) (Path.trans (q268_2.2) (Path.trans (q268_3.2) (Path.trans (q268_4.2) (Path.trans (q268_5.2) (q268_6.2)))))), by decide +kernel⟩
private def q269_0 : { xs : List Point // Path 8701554491004375 (0,476989419994688,0) xs } := ⟨[(151559100,1471452790395188,1),(162070655,3484751892123484,1),(303118200,2465916160795688,1),(835666655,860473553566609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q269_1 : { xs : List Point // Path 8701554491004375 (835666655,860473553566609,0) xs } := ⟨[(1425063155,1827312941455984,0),(1441903055,2849400294367609,0),(1576622255,2324544626656234,1),(1593462155,3346631979567859,0),(1728181355,2821776311856484,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_2 : { xs : List Point // Path 8701554491004375 (1728181355,2821776311856484,1) xs } := ⟨[(1913420255,5363182702879984,1),(1930260155,6385270055791609,1),(1970268300,4703458744196813,0),(1980779855,749977623522109,1),(2121827400,5697922114597313,0),(2300737955,2766528346834234,1),(2424945600,7686848855398313,0),(2519656655,7352109443680984,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_3 : { xs : List Point // Path 8701554491004375 (2519656655,7352109443680984,1) xs } := ⟨[(2879622900,1968684475595438,1),(3058533455,5252686772835484,0),(3193252655,4727831105124109,1),(3277452155,1136713378677859,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_4 : { xs : List Point // Path 8701554491004375 (3277452155,1136713378677859,1) xs } := ⟨[(3637418400,6941001327597938,0),(3788977500,7935464697998438,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_5 : { xs : List Point // Path 8701554491004375 (3788977500,7935464697998438,1) xs } := ⟨[(4395213900,3211763688596063,0),(4540444655,8180828919014734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q269_6 : { xs : List Point // Path 8701554491004375 (4540444655,8180828919014734,1) xs } := ⟨[(5001450300,7189617170198063,1),(5045641655,4037231542345984,0),(5304568500,476989419994688,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb269 : Orbit := (8701554491004375,476989419994688,q269_0.1 ++ (q269_1.1 ++ (q269_2.1 ++ (q269_3.1 ++ (q269_4.1 ++ (q269_5.1 ++ (q269_6.1)))))))
private lemma orb269_ok : OrbitValid orb269 := ⟨by decide, by decide, Path.trans (q269_0.2) (Path.trans (q269_1.2) (Path.trans (q269_2.2) (Path.trans (q269_3.2) (Path.trans (q269_4.2) (Path.trans (q269_5.2) (q269_6.2)))))), by decide +kernel⟩
private def q270_0 : { xs : List Point // Path 8701554491004375 (0,571325866198688,0) xs } := ⟨[(97772855,7987024298630359,1),(485090555,5390369942584609,0),(909354600,6538106088601688,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_1 : { xs : List Point // Path 8701554491004375 (909354600,6538106088601688,1) xs } := ⟨[(1212472800,8527032829402688,1),(1364031900,819941708798813,0),(1596523955,3235699306716859,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_2 : { xs : List Point // Path 8701554491004375 (1596523955,3235699306716859,1) xs } := ⟨[(2185920455,4202538694606234,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_3 : { xs : List Point // Path 8701554491004375 (2185920455,4202538694606234,1) xs } := ⟨[(3031182000,3057484292199938,0)], checkPathQM_sound (by decide +kernel)⟩
private def q270_4 : { xs : List Point // Path 8701554491004375 (3031182000,3057484292199938,0) xs } := ⟨[(3788977500,8029801144202438,1),(3819390755,7627912525985734,0),(4021469555,2489851778916484,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_5 : { xs : List Point // Path 8701554491004375 (4021469555,2489851778916484,1) xs } := ⟨[(4546773000,4300563505200563,0),(5031863555,2904211516583359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q270_6 : { xs : List Point // Path 8701554491004375 (5031863555,2904211516583359,1) xs } := ⟨[(5116063055,8014648281141484,1),(5284462055,832412828248984,1),(5304568500,571325866198688,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb270 : Orbit := (8701554491004375,571325866198688,q270_0.1 ++ (q270_1.1 ++ (q270_2.1 ++ (q270_3.1 ++ (q270_4.1 ++ (q270_5.1 ++ (q270_6.1)))))))
private lemma orb270_ok : OrbitValid orb270 := ⟨by decide, by decide, Path.trans (q270_0.2) (Path.trans (q270_1.2) (Path.trans (q270_2.2) (Path.trans (q270_3.2) (Path.trans (q270_4.2) (Path.trans (q270_5.2) (q270_6.2)))))), by decide +kernel⟩
private def q271_0 : { xs : List Point // Path 8701554491004375 (0,601086877879393,0) xs } := ⟨[(625933355,5540032025180924,0),(811172255,1589802526090049,0),(844852055,871578980800799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q271_1 : { xs : List Point // Path 8701554491004375 (844852055,871578980800799,1) xs } := ⟨[(1313512200,5490531782348518,1),(1448231400,8446297911038893,1),(1599790500,1982286003435643,0),(1754206655,7584206731004174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q271_2 : { xs : List Point // Path 8701554491004375 (1754206655,7584206731004174,0) xs } := ⟨[(1973125355,2915753686624049,1),(2040484955,1479306596045549,0),(2579361755,7390838853426299,1),(2613041555,6672615308137049,0),(2643864300,960198650524018,1)], checkPathQM_sound (by decide +kernel)⟩
private def q271_3 : { xs : List Point // Path 8701554491004375 (2643864300,960198650524018,1) xs } := ⟨[(3367980000,4882804167103768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q271_4 : { xs : List Point // Path 8701554491004375 (3367980000,4882804167103768,1) xs } := ⟨[(4058415900,1540302283257643,1),(4193135100,4496068411948018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q271_5 : { xs : List Point // Path 8701554491004375 (4193135100,4496068411948018,0) xs } := ⟨[(4431750755,2694761826535049,0),(4849891200,2590013618680393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q271_6 : { xs : List Point // Path 8701554491004375 (4849891200,2590013618680393,1) xs } := ⟨[(5304568500,601086877879393,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb271 : Orbit := (8701554491004375,601086877879393,q271_0.1 ++ (q271_1.1 ++ (q271_2.1 ++ (q271_3.1 ++ (q271_4.1 ++ (q271_5.1 ++ (q271_6.1)))))))
private lemma orb271_ok : OrbitValid orb271 := ⟨by decide, by decide, Path.trans (q271_0.2) (Path.trans (q271_1.2) (Path.trans (q271_2.2) (Path.trans (q271_3.2) (Path.trans (q271_4.2) (Path.trans (q271_5.2) (q271_6.2)))))), by decide +kernel⟩
private def q272_0 : { xs : List Point // Path 8701554491004375 (0,608667376154438,0) xs } := ⟨[(524893955,6758685155349109,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_1 : { xs : List Point // Path 8701554491004375 (524893955,6758685155349109,1) xs } := ⟨[(1568967755,515665107834859,0)], checkPathQM_sound (by decide +kernel)⟩
private def q272_2 : { xs : List Point // Path 8701554491004375 (1568967755,515665107834859,0) xs } := ⟨[(1667150100,2846209959555563,0),(1970268300,4835136700356563,0),(2276243555,8637115966105609,0),(2293083455,957648828012859,1),(2461482455,2476967866124734,1),(2495162255,4521142571947984,0)], checkPathQM_sound (by decide +kernel)⟩
private def q272_3 : { xs : List Point // Path 8701554491004375 (2495162255,4521142571947984,0) xs } := ⟨[(2879622900,2100362431755188,0),(3067718855,4465894606925734,0),(3334300200,5083752542956688,0)], checkPathQM_sound (by decide +kernel)⟩
private def q272_4 : { xs : List Point // Path 8701554491004375 (3334300200,5083752542956688,0) xs } := ⟨[(4532790155,6371949400193359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q272_5 : { xs : List Point // Path 8701554491004375 (4532790155,6371949400193359,1) xs } := ⟨[(4835908355,7366412770593859,1),(4849891200,6326831755957313,0),(5001450300,7321295126357813,0),(5304568500,608667376154438,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb272 : Orbit := (8701554491004375,608667376154438,q272_0.1 ++ (q272_1.1 ++ (q272_2.1 ++ (q272_3.1 ++ (q272_4.1 ++ (q272_5.1))))))
private lemma orb272_ok : OrbitValid orb272 := ⟨by decide, by decide, Path.trans (q272_0.2) (Path.trans (q272_1.2) (Path.trans (q272_2.2) (Path.trans (q272_3.2) (Path.trans (q272_4.2) (q272_5.2))))), by decide +kernel⟩
private def q273_0 : { xs : List Point // Path 8701554491004375 (0,650156697762458,0) xs } := ⟨[(96241955,1333756587507469,0),(606236400,3384930966363833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q273_1 : { xs : List Point // Path 8701554491004375 (606236400,3384930966363833,1) xs } := ⟨[(1157155655,4814378383909219,1),(1582950600,3440178931386083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q273_2 : { xs : List Point // Path 8701554491004375 (1582950600,3440178931386083,0) xs } := ⟨[(2189187000,6174953199987458,0),(2218069355,8295000180310969,1),(2256546600,6478817007609833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q273_3 : { xs : List Point // Path 8701554491004375 (2256546600,6478817007609833,1) xs } := ⟨[(3278983055,3074067485708344,0)], checkPathQM_sound (by decide +kernel)⟩
private def q273_4 : { xs : List Point // Path 8701554491004375 (3278983055,3074067485708344,0) xs } := ⟨[(3536379000,3550674861430583,1),(3586898700,5953961339898458,0),(3957376500,3274435036319333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q273_5 : { xs : List Point // Path 8701554491004375 (3957376500,3274435036319333,0) xs } := ⟨[(5304568500,650156697762458,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb273 : Orbit := (8701554491004375,650156697762458,q273_0.1 ++ (q273_1.1 ++ (q273_2.1 ++ (q273_3.1 ++ (q273_4.1 ++ (q273_5.1))))))
private lemma orb273_ok : OrbitValid orb273 := ⟨by decide, by decide, Path.trans (q273_0.2) (Path.trans (q273_1.2) (Path.trans (q273_2.2) (Path.trans (q273_3.2) (Path.trans (q273_4.2) (q273_5.2))))), by decide +kernel⟩
private def q274_0 : { xs : List Point // Path 8701554491004375 (0,680837879919083,0) xs } := ⟨[(370477800,6702866067344333,0),(497337755,8590784246013094,0),(623076300,1316189477674958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q274_1 : { xs : List Point // Path 8701554491004375 (623076300,1316189477674958,0) xs } := ⟨[(1229312700,4050963746276333,0),(1558251455,3369851551410469,0)], checkPathQM_sound (by decide +kernel)⟩
private def q274_2 : { xs : List Point // Path 8701554491004375 (1558251455,3369851551410469,0) xs } := ⟨[(2576504700,1426685407719458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q274_3 : { xs : List Point // Path 8701554491004375 (2576504700,1426685407719458,0) xs } := ⟨[(2619165155,6850473347812219,1),(3300620400,6868609962411083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q274_4 : { xs : List Point // Path 8701554491004375 (3300620400,6868609962411083,1) xs } := ⟨[(3680078855,1629540653209594,1),(3906856800,901829740008083,0),(3974216400,1205693547630458,1),(4311014400,2725012585742333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q274_5 : { xs : List Point // Path 8701554491004375 (4311014400,2725012585742333,0) xs } := ⟨[(4344694200,7227721735055708,1),(5304568500,680837879919083,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb274 : Orbit := (8701554491004375,680837879919083,q274_0.1 ++ (q274_1.1 ++ (q274_2.1 ++ (q274_3.1 ++ (q274_4.1 ++ (q274_5.1))))))
private lemma orb274_ok : OrbitValid orb274 := ⟨by decide, by decide, Path.trans (q274_0.2) (Path.trans (q274_1.2) (Path.trans (q274_2.2) (Path.trans (q274_3.2) (Path.trans (q274_4.2) (q274_5.2))))), by decide +kernel⟩
private def q275_0 : { xs : List Point // Path 8701554491004375 (0,691865635783208,0) xs } := ⟨[(1431391500,4973582925007583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_1 : { xs : List Point // Path 8701554491004375 (1431391500,4973582925007583,1) xs } := ⟨[(1768189500,6492901963119458,1),(2000681555,6595961477324344,1),(2088147600,1410089181072458,0),(2273386500,4421103274785083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q275_2 : { xs : List Point // Path 8701554491004375 (2273386500,4421103274785083,0) xs } := ⟨[(2677544100,6244286120519333,0),(2728063800,8647572598987208,1),(3061595255,1375028782721719,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_3 : { xs : List Point // Path 8701554491004375 (3061595255,1375028782721719,1) xs } := ⟨[(4122508955,4855650579123469,1)], checkPathQM_sound (by decide +kernel)⟩
private def q275_4 : { xs : List Point // Path 8701554491004375 (4122508955,4855650579123469,1) xs } := ⟨[(4934090700,3371391939362333,1),(5051970000,6078542225452583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q275_5 : { xs : List Point // Path 8701554491004375 (5051970000,6078542225452583,0) xs } := ⟨[(5183422655,8336272375525219,1),(5304568500,691865635783208,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb275 : Orbit := (8701554491004375,691865635783208,q275_0.1 ++ (q275_1.1 ++ (q275_2.1 ++ (q275_3.1 ++ (q275_4.1 ++ (q275_5.1))))))
private lemma orb275_ok : OrbitValid orb275 := ⟨by decide, by decide, Path.trans (q275_0.2) (Path.trans (q275_1.2) (Path.trans (q275_2.2) (Path.trans (q275_3.2) (Path.trans (q275_4.2) (q275_5.2))))), by decide +kernel⟩
private def q276_0 : { xs : List Point // Path 8701554491004375 (0,722437632238208,0) xs } := ⟨[(16839900,7324569452397083,1),(67359600,1026301439860583,1),(286073555,5770517573039344,1)], checkPathQM_sound (by decide +kernel)⟩
private def q276_1 : { xs : List Point // Path 8701554491004375 (286073555,5770517573039344,1) xs } := ⟨[(1346987255,549584878436719,1)], checkPathQM_sound (by decide +kernel)⟩
private def q276_2 : { xs : List Point // Path 8701554491004375 (1346987255,549584878436719,1) xs } := ⟨[(1667150100,1716901002638708,1),(2020788000,1136797369905083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q276_3 : { xs : List Point // Path 8701554491004375 (2020788000,1136797369905083,0) xs } := ⟨[(2407900955,4030206674838469,1)], checkPathQM_sound (by decide +kernel)⟩
private def q276_4 : { xs : List Point // Path 8701554491004375 (2407900955,4030206674838469,1) xs } := ⟨[(3468814655,7510828471240219,1)], checkPathQM_sound (by decide +kernel)⟩
private def q276_5 : { xs : List Point // Path 8701554491004375 (3468814655,7510828471240219,1) xs } := ⟨[(4529728355,2289895776637594,1)], checkPathQM_sound (by decide +kernel)⟩
private def q276_6 : { xs : List Point // Path 8701554491004375 (4529728355,2289895776637594,1) xs } := ⟨[(5001450300,3705827743439708,1),(5018290200,1606405072594208,1),(5304568500,722437632238208,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb276 : Orbit := (8701554491004375,722437632238208,q276_0.1 ++ (q276_1.1 ++ (q276_2.1 ++ (q276_3.1 ++ (q276_4.1 ++ (q276_5.1 ++ (q276_6.1)))))))
private lemma orb276_ok : OrbitValid orb276 := ⟨by decide, by decide, Path.trans (q276_0.2) (Path.trans (q276_1.2) (Path.trans (q276_2.2) (Path.trans (q276_3.2) (Path.trans (q276_4.2) (Path.trans (q276_5.2) (q276_6.2)))))), by decide +kernel⟩
private def q277_0 : { xs : List Point // Path 8701554491004375 (0,794392254618563,0) xs } := ⟨[(96241955,6475129888228984,1),(606236400,4772245736220563,1),(635118755,4375707217383484,1),(786677855,4872938902583734,0)], checkPathQM_sound (by decide +kernel)⟩
private def q277_1 : { xs : List Point // Path 8701554491004375 (786677855,4872938902583734,0) xs } := ⟨[(1712872355,176861875692484,1),(1818709200,4026398208420188,1)], checkPathQM_sound (by decide +kernel)⟩
private def q277_2 : { xs : List Point // Path 8701554491004375 (1818709200,4026398208420188,1) xs } := ⟨[(3750500255,2027668703937859,0)], checkPathQM_sound (by decide +kernel)⟩
private def q277_3 : { xs : List Point // Path 8701554491004375 (3750500255,2027668703937859,0) xs } := ⟨[(3788977500,8252867532622313,1),(3935739155,4569075094961359,0),(4092095700,1540239782418938,0),(4243654800,2534703152819438,1),(4323056855,1972420738915609,0)], checkPathQM_sound (by decide +kernel)⟩
private def q277_4 : { xs : List Point // Path 8701554491004375 (4323056855,1972420738915609,0) xs } := ⟨[(5249251355,5977898203028734,0),(5304568500,794392254618563,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb277 : Orbit := (8701554491004375,794392254618563,q277_0.1 ++ (q277_1.1 ++ (q277_2.1 ++ (q277_3.1 ++ (q277_4.1)))))
private lemma orb277_ok : OrbitValid orb277 := ⟨by decide, by decide, Path.trans (q277_0.2) (Path.trans (q277_1.2) (Path.trans (q277_2.2) (Path.trans (q277_3.2) (q277_4.2)))), by decide +kernel⟩
private def q278_0 : { xs : List Point // Path 8701554491004375 (0,858265890069188,0) xs } := ⟨[(192688655,2094381167630734,1),(512646755,4110931890942859,1),(529486655,5133019243854484,1),(714725555,7674425634877984,0),(765245255,2039133202608484,0),(883124555,492190181985484,0)], checkPathQM_sound (by decide +kernel)⟩
private def q278_1 : { xs : List Point // Path 8701554491004375 (883124555,492190181985484,0) xs } := ⟨[(1970268300,5084735214271313,1)], checkPathQM_sound (by decide +kernel)⟩
private def q278_2 : { xs : List Point // Path 8701554491004375 (1970268300,5084735214271313,1) xs } := ⟨[(2028237755,381694251940984,0),(2121827400,6079198584671813,0),(2273386500,7073661955072313,0),(2415555455,6486594386899609,1),(2424945600,8068125325472813,0),(2701833755,6458970404388484,0),(2752353455,823677972118984,0),(2879622900,2349960945669938,1),(2937592355,3365084363142484,1)], checkPathQM_sound (by decide +kernel)⟩
private def q278_3 : { xs : List Point // Path 8701554491004375 (2937592355,3365084363142484,1) xs } := ⟨[(3105991355,4884403401254359,1),(3182741100,4338887686470938,1),(3324910055,768430007096734,0),(3334300200,5333351056871438,1),(3510148955,3309836398120234,0),(3788977500,8316741168072938,1)], checkPathQM_sound (by decide +kernel)⟩
private def q278_4 : { xs : List Point // Path 8701554491004375 (3788977500,8316741168072938,1) xs } := ⟨[(4049025755,1210413727274734,1),(4243654800,2598576788270063,0),(4395213900,3593040158670563,1),(4546773000,4587503529071063,1),(4698332100,5581966899471563,0),(4773141455,1652397447452734,1)], checkPathQM_sound (by decide +kernel)⟩
private def q278_5 : { xs : List Point // Path 8701554491004375 (4773141455,1652397447452734,1) xs } := ⟨[(4849891200,6576430269872063,0),(5093099555,3668948170764859,1),(5278338455,6210354561788359,1),(5304568500,858265890069188,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb278 : Orbit := (8701554491004375,858265890069188,q278_0.1 ++ (q278_1.1 ++ (q278_2.1 ++ (q278_3.1 ++ (q278_4.1 ++ (q278_5.1))))))
private lemma orb278_ok : OrbitValid orb278 := ⟨by decide, by decide, Path.trans (q278_0.2) (Path.trans (q278_1.2) (Path.trans (q278_2.2) (Path.trans (q278_3.2) (Path.trans (q278_4.2) (q278_5.2))))), by decide +kernel⟩
private def q279_0 : { xs : List Point // Path 8701554491004375 (0,936001366904809,0) xs } := ⟨[(613686155,6016958165420987,0),(714725555,5353982585153987,1),(832604855,4580511074842487,0)], checkPathQM_sound (by decide +kernel)⟩
private def q279_1 : { xs : List Point // Path 8701554491004375 (832604855,4580511074842487,0) xs } := ⟨[(1135723055,2591584334041487,0),(1320961955,1376129103551987,1),(1354641755,1155137243462987,1),(1431391500,8256356732352934,0),(1624080155,8088756853755362,1),(1801869300,3394535810394934,0)], checkPathQM_sound (by decide +kernel)⟩
private def q279_2 : { xs : List Point // Path 8701554491004375 (1801869300,3394535810394934,0) xs } := ⟨[(1876678655,6431317903087862,0),(2206026900,6792285659263309,1),(2668153955,1238009190996362,0),(2744903700,8422100627419684,1),(2752353455,685529540773862,1),(2761743600,8201108767330684,1)], checkPathQM_sound (by decide +kernel)⟩
private def q279_3 : { xs : List Point // Path 8701554491004375 (2761743600,8201108767330684,1) xs } := ⟨[(3132221400,3339287845372684,1),(3149061300,3118295985283684,1),(3266940600,1571352964660684,1),(3392269655,5188238690087237,0),(3401659800,8504972574953059,1),(3409109555,5077742760042737,1),(3519539100,6958029554330059,1),(3536379000,6737037694241059,0),(3620578500,5632078393796059,1),(3654258300,5190094673618059,1)], checkPathQM_sound (by decide +kernel)⟩
private def q279_4 : { xs : List Point // Path 8701554491004375 (3654258300,5190094673618059,1) xs } := ⟨[(3796427255,2536336369019237,0),(3914306555,1762864858707737,0),(4436343455,7039045518332612,1),(4445733600,3505031740439434,1),(4529933100,2400072439994434,1)], checkPathQM_sound (by decide +kernel)⟩
private def q279_5 : { xs : List Point // Path 8701554491004375 (4529933100,2400072439994434,1) xs } := ⟨[(4705781855,5271110637620612,0),(4739461655,5050118777531612,1),(4934090700,5797822288862809,1),(5169849300,2703936247616809,0),(5177299055,2177224596374612,0),(5304568500,936001366904809,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb279 : Orbit := (8701554491004375,936001366904809,q279_0.1 ++ (q279_1.1 ++ (q279_2.1 ++ (q279_3.1 ++ (q279_4.1 ++ (q279_5.1))))))
private lemma orb279_ok : OrbitValid orb279 := ⟨by decide, by decide, Path.trans (q279_0.2) (Path.trans (q279_1.2) (Path.trans (q279_2.2) (Path.trans (q279_3.2) (Path.trans (q279_4.2) (q279_5.2))))), by decide +kernel⟩
private def q280_0 : { xs : List Point // Path 8701554491004375 (0,1124959874276143,0) xs } := ⟨[(50519700,7671843729412768,1),(290666255,673079375246549,0),(471517200,7119364079190268,1),(589396500,2091799262165518,1),(997942055,2993493906181049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q280_1 : { xs : List Point // Path 8701554491004375 (997942055,2993493906181049,1) xs } := ⟨[(1115821355,479711497668674,0),(1296672300,6732628324034518,0),(1789417355,3518349573892424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q280_2 : { xs : List Point // Path 8701554491004375 (1789417355,3518349573892424,0) xs } := ⟨[(2159895155,4319445066715049,1),(2542824900,5793412918656268,0),(2576504700,4356965828077768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q280_3 : { xs : List Point // Path 8701554491004375 (2576504700,4356965828077768,0) xs } := ⟨[(3052409855,2689630098558674,0),(3250100700,1732687489520893,1),(3355528055,4927172681959799,0),(3389207855,4208949136670549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q280_4 : { xs : List Point // Path 8701554491004375 (3389207855,4208949136670549,1) xs } := ⟨[(3974216400,5655293006100643,0),(4007896200,4218845915522143,1),(4096483655,6529363667605049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q280_5 : { xs : List Point // Path 8701554491004375 (4096483655,6529363667605049,1) xs } := ⟨[(4652200355,3380229661336799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q280_6 : { xs : List Point // Path 8701554491004375 (4652200355,3380229661336799,1) xs } := ⟨[(5304568500,1124959874276143,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb280 : Orbit := (8701554491004375,1124959874276143,q280_0.1 ++ (q280_1.1 ++ (q280_2.1 ++ (q280_3.1 ++ (q280_4.1 ++ (q280_5.1 ++ (q280_6.1)))))))
private lemma orb280_ok : OrbitValid orb280 := ⟨by decide, by decide, Path.trans (q280_0.2) (Path.trans (q280_1.2) (Path.trans (q280_2.2) (Path.trans (q280_3.2) (Path.trans (q280_4.2) (Path.trans (q280_5.2) (q280_6.2)))))), by decide +kernel⟩
private def q281_0 : { xs : List Point // Path 8701554491004375 (0,1180753767806518,0) xs } := ⟨[(707275800,5821582829675518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q281_1 : { xs : List Point // Path 8701554491004375 (707275800,5821582829675518,0) xs } := ⟨[(1212268055,5587527805387799,1),(1364031900,3915528036407893,1),(1397711700,2479080945829393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_2 : { xs : List Point // Path 8701554491004375 (1397711700,2479080945829393,1) xs } := ⟨[(1970268300,4164143879008018,1),(2003948100,2727696788429518,0),(2104987500,7119910007698393,0),(2256341855,725706883429799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_3 : { xs : List Point // Path 8701554491004375 (2256341855,725706883429799,1) xs } := ⟨[(3384615155,2769881589253049,0)], checkPathQM_sound (by decide +kernel)⟩
private def q281_4 : { xs : List Point // Path 8701554491004375 (3384615155,2769881589253049,0) xs } := ⟨[(4091890955,5090296120187549,0),(4277129855,1140066621096674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q281_5 : { xs : List Point // Path 8701554491004375 (4277129855,1140066621096674,1) xs } := ⟨[(4984405655,3460481152031174,1),(5135964755,228475198229549,1),(5304568500,1180753767806518,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb281 : Orbit := (8701554491004375,1180753767806518,q281_0.1 ++ (q281_1.1 ++ (q281_2.1 ++ (q281_3.1 ++ (q281_4.1 ++ (q281_5.1))))))
private lemma orb281_ok : OrbitValid orb281 := ⟨by decide, by decide, Path.trans (q281_0.2) (Path.trans (q281_1.2) (Path.trans (q281_2.2) (Path.trans (q281_3.2) (Path.trans (q281_4.2) (q281_5.2))))), by decide +kernel⟩
private def q282_0 : { xs : List Point // Path 8701554491004375 (0,1332673020908434,0) xs } := ⟨[(336798000,5614390310132809,1),(488357100,3625463569331809,0)], checkPathQM_sound (by decide +kernel)⟩
private def q282_1 : { xs : List Point // Path 8701554491004375 (488357100,3625463569331809,0) xs } := ⟨[(1072956155,4766672696113112,0),(1123475855,4435184905979612,0),(1157155655,4214193045890612,1)], checkPathQM_sound (by decide +kernel)⟩
private def q282_2 : { xs : List Point // Path 8701554491004375 (1157155655,4214193045890612,1) xs } := ⟨[(1768189500,4233191184576559,1)], checkPathQM_sound (by decide +kernel)⟩
private def q282_3 : { xs : List Point // Path 8701554491004375 (1768189500,4233191184576559,1) xs } := ⟨[(2773786055,2308138252622987,1)], checkPathQM_sound (by decide +kernel)⟩
private def q282_4 : { xs : List Point // Path 8701554491004375 (2773786055,2308138252622987,1) xs } := ⟨[(3081701700,4398935079643309,0),(3817859855,4158945080868362,1)], checkPathQM_sound (by decide +kernel)⟩
private def q282_5 : { xs : List Point // Path 8701554491004375 (3817859855,4158945080868362,1) xs } := ⟨[(3856337100,2934864006553684,0),(3873177000,2713872146464684,0),(4609335155,7667190859781237,1),(4643014955,7446198999692237,1),(4693534655,7114711209558737,0)], checkPathQM_sound (by decide +kernel)⟩
private def q282_6 : { xs : List Point // Path 8701554491004375 (4693534655,7114711209558737,0) xs } := ⟨[(5153009400,3321599761709434,0),(5304568500,1332673020908434,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb282 : Orbit := (8701554491004375,1332673020908434,q282_0.1 ++ (q282_1.1 ++ (q282_2.1 ++ (q282_3.1 ++ (q282_4.1 ++ (q282_5.1 ++ (q282_6.1)))))))
private lemma orb282_ok : OrbitValid orb282 := ⟨by decide, by decide, Path.trans (q282_0.2) (Path.trans (q282_1.2) (Path.trans (q282_2.2) (Path.trans (q282_3.2) (Path.trans (q282_4.2) (Path.trans (q282_5.2) (q282_6.2)))))), by decide +kernel⟩
private def q283_0 : { xs : List Point // Path 8701554491004375 (0,1394804427854438,0) xs } := ⟨[(757795500,6367121279856938,0),(909354600,7361584650257438,1)], checkPathQM_sound (by decide +kernel)⟩
private def q283_1 : { xs : List Point // Path 8701554491004375 (909354600,7361584650257438,1) xs } := ⟨[(1049992655,6142113498272734,0),(1060913700,8356048020657938,0),(1184711855,5617257830561359,0)], checkPathQM_sound (by decide +kernel)⟩
private def q283_2 : { xs : List Point // Path 8701554491004375 (1184711855,5617257830561359,0) xs } := ⟨[(2424945600,8604663863258063,0)], checkPathQM_sound (by decide +kernel)⟩
private def q283_3 : { xs : List Point // Path 8701554491004375 (2424945600,8604663863258063,0) xs } := ⟨[(2851861955,2385251876759734,1),(3037100855,4926658267783234,1),(3239179655,8490152011718359,0)], checkPathQM_sound (by decide +kernel)⟩
private def q283_4 : { xs : List Point // Path 8701554491004375 (3239179655,8490152011718359,0) xs } := ⟨[(4451652455,3766451002315984,1)], checkPathQM_sound (by decide +kernel)⟩
private def q283_5 : { xs : List Point // Path 8701554491004375 (4451652455,3766451002315984,1) xs } := ⟨[(4620051455,5285770040427859,1),(4849891200,7112968807657313,0),(5304568500,1394804427854438,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb283 : Orbit := (8701554491004375,1394804427854438,q283_0.1 ++ (q283_1.1 ++ (q283_2.1 ++ (q283_3.1 ++ (q283_4.1 ++ (q283_5.1))))))
private lemma orb283_ok : OrbitValid orb283 := ⟨by decide, by decide, Path.trans (q283_0.2) (Path.trans (q283_1.2) (Path.trans (q283_2.2) (Path.trans (q283_3.2) (Path.trans (q283_4.2) (q283_5.2))))), by decide +kernel⟩
private def q284_0 : { xs : List Point // Path 8701554491004375 (0,1518947325592583,0) xs } := ⟨[(172786955,7710310748109094,0),(235758600,6933247897773083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q284_1 : { xs : List Point // Path 8701554491004375 (235758600,6933247897773083,1) xs } := ⟨[(1987108200,6132152404950458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q284_2 : { xs : List Point // Path 8701554491004375 (1987108200,6132152404950458,1) xs } := ⟨[(2003948100,4032729734104958,1),(2294614355,5969999849908219,1),(2677544100,7071367810328708,1),(2946982500,8286823040818208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q284_3 : { xs : List Point // Path 8701554491004375 (2946982500,8286823040818208,1) xs } := ⟨[(3300620400,7706719408084583,0),(3355528055,749067155305594,1),(3923696700,8342071005840458,1),(3940536600,6242648334994958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q284_4 : { xs : List Point // Path 8701554491004375 (3940536600,6242648334994958,1) xs } := ⟨[(4277334600,7761967373106833,0),(4416441755,4229688951707344,1)], checkPathQM_sound (by decide +kernel)⟩
private def q284_5 : { xs : List Point // Path 8701554491004375 (4416441755,4229688951707344,1) xs } := ⟨[(5304568500,1518947325592583,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb284 : Orbit := (8701554491004375,1518947325592583,q284_0.1 ++ (q284_1.1 ++ (q284_2.1 ++ (q284_3.1 ++ (q284_4.1 ++ (q284_5.1))))))
private lemma orb284_ok : OrbitValid orb284 := ⟨by decide, by decide, Path.trans (q284_0.2) (Path.trans (q284_1.2) (Path.trans (q284_2.2) (Path.trans (q284_3.2) (Path.trans (q284_4.2) (q284_5.2))))), by decide +kernel⟩
private def q285_0 : { xs : List Point // Path 8701554491004375 (0,1742556144808684,0) xs } := ⟨[(370477800,5582289713855059,1),(656551355,1513047973389737,1),(959669555,8225675723593112,1)], checkPathQM_sound (by decide +kernel)⟩
private def q285_1 : { xs : List Point // Path 8701554491004375 (959669555,8225675723593112,1) xs } := ⟨[(1279832400,2350283760053434,1),(1565905955,4247822241991112,0),(1784824655,2811375151412612,0)], checkPathQM_sound (by decide +kernel)⟩
private def q285_2 : { xs : List Point // Path 8701554491004375 (1784824655,2811375151412612,0) xs } := ⟨[(2576504700,2737019515209184,1),(2694179255,5546149420013987,1)], checkPathQM_sound (by decide +kernel)⟩
private def q285_3 : { xs : List Point // Path 8701554491004375 (2694179255,5546149420013987,1) xs } := ⟨[(3098541600,4587826343454559,0),(3435134855,684328498055987,1)], checkPathQM_sound (by decide +kernel)⟩
private def q285_4 : { xs : List Point // Path 8701554491004375 (3435134855,684328498055987,1) xs } := ⟨[(3890016900,2902763410275934,1)], checkPathQM_sound (by decide +kernel)⟩
private def q285_5 : { xs : List Point // Path 8701554491004375 (3890016900,2902763410275934,1) xs } := ⟨[(5169644555,6706356685481237,0)], checkPathQM_sound (by decide +kernel)⟩
private def q285_6 : { xs : List Point // Path 8701554491004375 (5169644555,6706356685481237,0) xs } := ⟨[(5169849300,3510491025520684,1),(5304568500,1742556144808684,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb285 : Orbit := (8701554491004375,1742556144808684,q285_0.1 ++ (q285_1.1 ++ (q285_2.1 ++ (q285_3.1 ++ (q285_4.1 ++ (q285_5.1 ++ (q285_6.1)))))))
private lemma orb285_ok : OrbitValid orb285 := ⟨by decide, by decide, Path.trans (q285_0.2) (Path.trans (q285_1.2) (Path.trans (q285_2.2) (Path.trans (q285_3.2) (Path.trans (q285_4.2) (Path.trans (q285_5.2) (q285_6.2)))))), by decide +kernel⟩
private def q286_0 : { xs : List Point // Path 8701554491004375 (0,2004165085902184,0) xs } := ⟨[(522036900,3854971914147559,1),(687169355,4813513362110237,1),(754528955,4371529641932237,0),(973447655,2935082551353737,0),(1027233900,5926770602481934,0)], checkPathQM_sound (by decide +kernel)⟩
private def q286_1 : { xs : List Point // Path 8701554491004375 (1027233900,5926770602481934,0) xs } := ⟨[(1411285055,62188370196737,0),(1498751100,8440553010994309,1)], checkPathQM_sound (by decide +kernel)⟩
private def q286_2 : { xs : List Point // Path 8701554491004375 (1498751100,8440553010994309,1) xs } := ⟨[(2290226400,6755490077815684,1)], checkPathQM_sound (by decide +kernel)⟩
private def q286_3 : { xs : List Point // Path 8701554491004375 (2290226400,6755490077815684,1) xs } := ⟨[(2775316955,8515127018600987,0),(2946982500,6838362025349059,1),(3048021900,5512410864815059,0),(3280513955,5200249117265987,1)], checkPathQM_sound (by decide +kernel)⟩
private def q286_4 : { xs : List Point // Path 8701554491004375 (3280513955,5200249117265987,1) xs } := ⟨[(3331033655,4868761327132487,0),(4142615400,8551048941038809,1),(4260494700,7004105920415809,1),(4290907955,7272047805600362,1)], checkPathQM_sound (by decide +kernel)⟩
private def q286_5 : { xs : List Point // Path 8701554491004375 (4290907955,7272047805600362,1) xs } := ⟨[(4711905455,4509649554487862,0),(5304568500,2004165085902184,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb286 : Orbit := (8701554491004375,2004165085902184,q286_0.1 ++ (q286_1.1 ++ (q286_2.1 ++ (q286_3.1 ++ (q286_4.1 ++ (q286_5.1))))))
private lemma orb286_ok : OrbitValid orb286 := ⟨by decide, by decide, Path.trans (q286_0.2) (Path.trans (q286_1.2) (Path.trans (q286_2.2) (Path.trans (q286_3.2) (Path.trans (q286_4.2) (q286_5.2))))), by decide +kernel⟩
private def q287_0 : { xs : List Point // Path 8701554491004375 (0,2152766825813809,0) xs } := ⟨[(336798000,6434484115038184,0),(413138255,5120980297886237,1),(463657955,4789492507752737,0),(488357100,4445557374237184,1),(892514700,7843307223105559,1),(993554100,6517356062571559,1)], checkPathQM_sound (by decide +kernel)⟩
private def q287_1 : { xs : List Point // Path 8701554491004375 (993554100,6517356062571559,1) xs } := ⟨[(1145113200,4528429321770559,1),(1423532255,7192778986220612,0),(1457212055,6971787126131612,0),(1768189500,5053284989481934,1)], checkPathQM_sound (by decide +kernel)⟩
private def q287_2 : { xs : List Point // Path 8701554491004375 (1768189500,5053284989481934,1) xs } := ⟨[(2113968155,2662445854396112,1)], checkPathQM_sound (by decide +kernel)⟩
private def q287_3 : { xs : List Point // Path 8701554491004375 (2113968155,2662445854396112,1) xs } := ⟨[(3158041955,4513252682641487,1)], checkPathQM_sound (by decide +kernel)⟩
private def q287_4 : { xs : List Point // Path 8701554491004375 (3158041955,4513252682641487,1) xs } := ⟨[(3738457800,5301900832082059,1),(3949517255,8021498461554362,0)], checkPathQM_sound (by decide +kernel)⟩
private def q287_5 : { xs : List Point // Path 8701554491004375 (3949517255,8021498461554362,0) xs } := ⟨[(4505233955,4375132770085862,1),(4513093200,3837829758992434,1),(4529933100,3616837898903434,0),(4909391555,1723230449017862,1)], checkPathQM_sound (by decide +kernel)⟩
private def q287_6 : { xs : List Point // Path 8701554491004375 (4909391555,1723230449017862,1) xs } := ⟨[(4993591055,1170750798795362,1),(5304568500,2152766825813809,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb287 : Orbit := (8701554491004375,2152766825813809,q287_0.1 ++ (q287_1.1 ++ (q287_2.1 ++ (q287_3.1 ++ (q287_4.1 ++ (q287_5.1 ++ (q287_6.1)))))))
private lemma orb287_ok : OrbitValid orb287 := ⟨by decide, by decide, Path.trans (q287_0.2) (Path.trans (q287_1.2) (Path.trans (q287_2.2) (Path.trans (q287_3.2) (Path.trans (q287_4.2) (Path.trans (q287_5.2) (q287_6.2)))))), by decide +kernel⟩
private def q288_0 : { xs : List Point // Path 8701554491004375 (0,2242584716109643,0) xs } := ⟨[(505197000,6800541830445268,0),(547857455,149643121656299,0),(555716700,4645871194577518,0),(884655455,1668962159768174,1),(985694855,8215846014904799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q288_1 : { xs : List Point // Path 8701554491004375 (985694855,8215846014904799,1) xs } := ⟨[(1187773655,3906504743169299,1),(1440372155,7221382644504299,0),(1717669800,7297773515645518,0),(1768189500,5143102879777768,0),(1902908700,8098869008468143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q288_2 : { xs : List Point // Path 8701554491004375 (1902908700,8098869008468143,0) xs } := ⟨[(2332886855,5591567676347924,1),(2576504700,5474590669911268,0),(2643864300,2601696488754268,0),(2939123255,1365098352145799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q288_3 : { xs : List Point // Path 8701554491004375 (2939123255,1365098352145799,0) xs } := ⟨[(4101076355,2691049512679799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q288_4 : { xs : List Point // Path 8701554491004375 (4101076355,2691049512679799,1) xs } := ⟨[(4412053800,5502214652422393,1),(4563612900,7739757235823518,0),(4724152655,6807022906837424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q288_5 : { xs : List Point // Path 8701554491004375 (4724152655,6807022906837424,0) xs } := ⟨[(5178829955,5812559536436924,0),(5304568500,2242584716109643,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb288 : Orbit := (8701554491004375,2242584716109643,q288_0.1 ++ (q288_1.1 ++ (q288_2.1 ++ (q288_3.1 ++ (q288_4.1 ++ (q288_5.1))))))
private lemma orb288_ok : OrbitValid orb288 := ⟨by decide, by decide, Path.trans (q288_0.2) (Path.trans (q288_1.2) (Path.trans (q288_2.2) (Path.trans (q288_3.2) (Path.trans (q288_4.2) (q288_5.2))))), by decide +kernel⟩
private def q289_0 : { xs : List Point // Path 8701554491004375 (0,2542890835431833,0) xs } := ⟨[(35005955,6492780989288719,1),(606236400,5277665104033208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q289_1 : { xs : List Point // Path 8701554491004375 (606236400,5277665104033208,1) xs } := ⟨[(1095919655,1271848294686094,0),(1599790500,3233490398209958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q289_2 : { xs : List Point // Path 8701554491004375 (1599790500,3233490398209958,1) xs } := ⟨[(2156833355,4752470091087844,1),(2189187000,8067687337656833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q289_3 : { xs : List Point // Path 8701554491004375 (2189187000,8067687337656833,0) xs } := ⟨[(5203529100,6437872369500458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q289_4 : { xs : List Point // Path 8701554491004375 (5203529100,6437872369500458,1) xs } := ⟨[(5304568500,2542890835431833,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb289 : Orbit := (8701554491004375,2542890835431833,q289_0.1 ++ (q289_1.1 ++ (q289_2.1 ++ (q289_3.1 ++ (q289_4.1)))))
private lemma orb289_ok : OrbitValid orb289 := ⟨by decide, by decide, Path.trans (q289_0.2) (Path.trans (q289_1.2) (Path.trans (q289_2.2) (Path.trans (q289_3.2) (q289_4.2)))), by decide +kernel⟩
private def q290_0 : { xs : List Point // Path 8701554491004375 (0,2558022208104268,0) xs } := ⟨[(140638055,3471181350790424,0),(488357100,7834202867729143,0),(572556600,4243085141282893,1),(915273455,4355148791146424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q290_1 : { xs : List Point // Path 8701554491004375 (915273455,4355148791146424,0) xs } := ⟨[(1134192155,8388250237770674,0),(1218391655,6592691374547549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q290_2 : { xs : List Point // Path 8701554491004375 (1218391655,6592691374547549,1) xs } := ⟨[(3048021900,3082877875815643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q290_3 : { xs : List Point // Path 8701554491004375 (3048021900,3082877875815643,0) xs } := ⟨[(3216420900,4602196913927518,1),(3609657455,7808146605037049,1),(3957376500,7806578885218018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q290_4 : { xs : List Point // Path 8701554491004375 (3957376500,7806578885218018,0) xs } := ⟨[(4754770655,791655047211299,0),(4771610555,432543274566674,1),(4984610400,7502715077595643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q290_5 : { xs : List Point // Path 8701554491004375 (4984610400,7502715077595643,0) xs } := ⟨[(5304568500,2558022208104268,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb290 : Orbit := (8701554491004375,2558022208104268,q290_0.1 ++ (q290_1.1 ++ (q290_2.1 ++ (q290_3.1 ++ (q290_4.1 ++ (q290_5.1))))))
private lemma orb290_ok : OrbitValid orb290 := ⟨by decide, by decide, Path.trans (q290_0.2) (Path.trans (q290_1.2) (Path.trans (q290_2.2) (Path.trans (q290_3.2) (Path.trans (q290_4.2) (q290_5.2))))), by decide +kernel⟩
private def q291_0 : { xs : List Point // Path 8701554491004375 (0,2648036666096708,0) xs } := ⟨[(454677300,6874505990298833,0),(503461355,2021626507744969,0)], checkPathQM_sound (by decide +kernel)⟩
private def q291_1 : { xs : List Point // Path 8701554491004375 (503461355,2021626507744969,0) xs } := ⟨[(1734509700,3946363844119583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q291_2 : { xs : List Point // Path 8701554491004375 (1734509700,3946363844119583,1) xs } := ⟨[(1768189500,8449072993432958,0),(2357586000,4581715441875458,0),(2625288755,281315609544094,0)], checkPathQM_sound (by decide +kernel)⟩
private def q291_3 : { xs : List Point // Path 8701554491004375 (2625288755,281315609544094,0) xs } := ⟨[(3098541600,7924217325721583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q291_4 : { xs : List Point // Path 8701554491004375 (3098541600,7924217325721583,1) xs } := ⟨[(3686202455,3761937405945844,0),(4075255800,7979465290743833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q291_5 : { xs : List Point // Path 8701554491004375 (4075255800,7979465290743833,1) xs } := ⟨[(4747116155,7242559202347594,1),(5001450300,5631426777298208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q291_6 : { xs : List Point // Path 8701554491004375 (5001450300,5631426777298208,0) xs } := ⟨[(5304568500,2648036666096708,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb291 : Orbit := (8701554491004375,2648036666096708,q291_0.1 ++ (q291_1.1 ++ (q291_2.1 ++ (q291_3.1 ++ (q291_4.1 ++ (q291_5.1 ++ (q291_6.1)))))))
private lemma orb291_ok : OrbitValid orb291 := ⟨by decide, by decide, Path.trans (q291_0.2) (Path.trans (q291_1.2) (Path.trans (q291_2.2) (Path.trans (q291_3.2) (Path.trans (q291_4.2) (Path.trans (q291_5.2) (q291_6.2)))))), by decide +kernel⟩
private def q292_0 : { xs : List Point // Path 8701554491004375 (0,3355623758474893,0) xs } := ⟨[(48784055,446191487269799,0),(267702755,4479292933894049,0),(570820955,6716835517295174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q292_1 : { xs : List Point // Path 8701554491004375 (570820955,6716835517295174,0) xs } := ⟨[(1715934155,8401898450473799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q292_2 : { xs : List Point // Path 8701554491004375 (1715934155,8401898450473799,0) xs } := ⟨[(1936588500,7775460960254893,0),(2559664800,7305853257565768,0),(2627024400,4432959076408768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q292_3 : { xs : List Point // Path 8701554491004375 (2627024400,4432959076408768,1) xs } := ⟨[(3484123655,5501380286805674,0),(3669362555,1551150787714799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q292_4 : { xs : List Point // Path 8701554491004375 (3669362555,1551150787714799,1) xs } := ⟨[(3788977500,7084861397476768,1),(3805817400,6366637852187518,0),(4073520155,1634022735248174,1),(4395213900,7333477240076893,1),(4595557055,7904666765273549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q292_5 : { xs : List Point // Path 8701554491004375 (4595557055,7904666765273549,1) xs } := ⟨[(5287728600,4073847303764143,0),(5304568500,3355623758474893,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb292 : Orbit := (8701554491004375,3355623758474893,q292_0.1 ++ (q292_1.1 ++ (q292_2.1 ++ (q292_3.1 ++ (q292_4.1 ++ (q292_5.1))))))
private lemma orb292_ok : OrbitValid orb292 := ⟨by decide, by decide, Path.trans (q292_0.2) (Path.trans (q292_1.2) (Path.trans (q292_2.2) (Path.trans (q292_3.2) (Path.trans (q292_4.2) (q292_5.2))))), by decide +kernel⟩
private def q293_0 : { xs : List Point // Path 8701554491004375 (0,3400104281177809,0) xs } := ⟨[(1853715155,935346426091862,1)], checkPathQM_sound (by decide +kernel)⟩
private def q293_1 : { xs : List Point // Path 8701554491004375 (1853715155,935346426091862,1) xs } := ⟨[(1887394955,714354566002862,1),(2241032855,7095494526072737,1),(2458625400,5941510672201309,1),(2610184500,3952583931400309,0)], checkPathQM_sound (by decide +kernel)⟩
private def q293_2 : { xs : List Point // Path 8701554491004375 (2610184500,3952583931400309,0) xs } := ⟨[(2946982500,8234301220624684,0)], checkPathQM_sound (by decide +kernel)⟩
private def q293_3 : { xs : List Point // Path 8701554491004375 (2946982500,8234301220624684,0) xs } := ⟨[(3706104155,6183903103205612,0)], checkPathQM_sound (by decide +kernel)⟩
private def q293_4 : { xs : List Point // Path 8701554491004375 (3706104155,6183903103205612,0) xs } := ⟨[(4800697655,7703222141317487,0)], checkPathQM_sound (by decide +kernel)⟩
private def q293_5 : { xs : List Point // Path 8701554491004375 (4800697655,7703222141317487,0) xs } := ⟨[(5287728600,3621096141266809,0),(5304568500,3400104281177809,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb293 : Orbit := (8701554491004375,3400104281177809,q293_0.1 ++ (q293_1.1 ++ (q293_2.1 ++ (q293_3.1 ++ (q293_4.1 ++ (q293_5.1))))))
private lemma orb293_ok : OrbitValid orb293 := ⟨by decide, by decide, Path.trans (q293_0.2) (Path.trans (q293_1.2) (Path.trans (q293_2.2) (Path.trans (q293_3.2) (Path.trans (q293_4.2) (q293_5.2))))), by decide +kernel⟩
private def q294_0 : { xs : List Point // Path 8701554491004375 (0,3713971231208143,0) xs } := ⟨[(202078800,3796843178741518,1),(843321155,7929233548139174,1)], checkPathQM_sound (by decide +kernel)⟩
private def q294_1 : { xs : List Point // Path 8701554491004375 (843321155,7929233548139174,1) xs } := ⟨[(1297998455,6934770177738674,0),(1414551600,4294074863941768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q294_2 : { xs : List Point // Path 8701554491004375 (1414551600,4294074863941768,0) xs } := ⟨[(2257872755,3868508119003799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q294_3 : { xs : List Point // Path 8701554491004375 (2257872755,3868508119003799,0) xs } := ⟨[(2897788955,7625369740516799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q294_4 : { xs : List Point // Path 8701554491004375 (2897788955,7625369740516799,0) xs } := ⟨[(3401659800,6559241429854018,1),(3487185455,3758012188959299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q294_5 : { xs : List Point // Path 8701554491004375 (3487185455,3758012188959299,1) xs } := ⟨[(4580452800,8492920205632768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q294_6 : { xs : List Point // Path 8701554491004375 (4580452800,8492920205632768,1) xs } := ⟨[(5304568500,3713971231208143,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb294 : Orbit := (8701554491004375,3713971231208143,q294_0.1 ++ (q294_1.1 ++ (q294_2.1 ++ (q294_3.1 ++ (q294_4.1 ++ (q294_5.1 ++ (q294_6.1)))))))
private lemma orb294_ok : OrbitValid orb294 := ⟨by decide, by decide, Path.trans (q294_0.2) (Path.trans (q294_1.2) (Path.trans (q294_2.2) (Path.trans (q294_3.2) (Path.trans (q294_4.2) (Path.trans (q294_5.2) (q294_6.2)))))), by decide +kernel⟩
private def q295_0 : { xs : List Point // Path 8701554491004375 (0,4693632031050563,0) xs } := ⟨[(48784055,4065401453365234,1),(151559100,5688095401451063,0),(419261855,446659744407859,0),(606236400,8671485512652563,0),(1008658355,1413499132297234,1)], checkPathQM_sound (by decide +kernel)⟩
private def q295_1 : { xs : List Point // Path 8701554491004375 (1008658355,1413499132297234,1) xs } := ⟨[(1193897255,3954905523320734,1),(1515591000,5936711244051188,0),(1564375055,336163814363359,1),(1732774055,1855482852475234,0),(1818709200,7925637984852188,0)], checkPathQM_sound (by decide +kernel)⟩
private def q295_2 : { xs : List Point // Path 8701554491004375 (1818709200,7925637984852188,0) xs } := ⟨[(2776847855,4314017295965359,1)], checkPathQM_sound (by decide +kernel)⟩
private def q295_3 : { xs : List Point // Path 8701554491004375 (2776847855,4314017295965359,1) xs } := ⟨[(4546773000,8422869670052438,1)], checkPathQM_sound (by decide +kernel)⟩
private def q295_4 : { xs : List Point // Path 8701554491004375 (4546773000,8422869670052438,1) xs } := ⟨[(4831315655,7186911477122359,0),(5304568500,4693632031050563,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb295 : Orbit := (8701554491004375,4693632031050563,q295_0.1 ++ (q295_1.1 ++ (q295_2.1 ++ (q295_3.1 ++ (q295_4.1)))))
private lemma orb295_ok : OrbitValid orb295 := ⟨by decide, by decide, Path.trans (q295_0.2) (Path.trans (q295_1.2) (Path.trans (q295_2.2) (Path.trans (q295_3.2) (q295_4.2)))), by decide +kernel⟩
private def q296_0 : { xs : List Point // Path 16436269594119375 (0,103903885284044,0) xs } := ⟨[(112266000,7930698930102794,1),(267192455,9024326620057717,0),(278419055,4484785494062842,0),(415384200,9339522038170169,1),(491724455,414852070757092,1),(516423600,9809129740859294,1),(538876800,8087234830999169,0),(559084055,6050144503026592,0),(682576655,5424000899441092,1),(684822600,5113052713968044,0),(693803255,884459773446217,0),(862202255,14972690854119967,0),(996921455,9807006124539592,0)], checkPathQM_sound (by decide +kernel)⟩
private def q296_1 : { xs : List Point // Path 16436269594119375 (996921455,9807006124539592,0) xs } := ⟨[(1032847200,3078086002315169,1),(1088980200,6991483524724544,1),(1178793000,103903885284044,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb296 : Orbit := (16436269594119375,103903885284044,q296_0.1 ++ (q296_1.1))
private lemma orb296_ok : OrbitValid orb296 := ⟨by decide, by decide, Path.trans (q296_0.2) (q296_1.2), by decide +kernel⟩
private def q297_0 : { xs : List Point // Path 16436269594119375 (0,150100514620759,0) xs } := ⟨[(103896455,2315821435367837,0),(137576255,437390624611337,1),(171256055,14995229407974212,1),(204935855,13116798597217712,1),(272295455,9359936975704712,1),(336798000,11890293081848884,0),(575413655,8890329273015587,0),(642773255,5133467651502587,0),(673596000,7194216054957634,0),(841995000,4846177541512009,0),(1010394000,2498139028066384,1)], checkPathQM_sound (by decide +kernel)⟩
private def q297_1 : { xs : List Point // Path 16436269594119375 (1010394000,2498139028066384,1) xs } := ⟨[(1178793000,150100514620759,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb297 : Orbit := (16436269594119375,150100514620759,q297_0.1 ++ (q297_1.1))
private lemma orb297_ok : OrbitValid orb297 := ⟨by decide, by decide, Path.trans (q297_0.2) (q297_1.2), by decide +kernel⟩
private def q298_0 : { xs : List Point // Path 16436269594119375 (0,360672260272169,0) xs } := ⟨[(24289655,14568667362873592,1),(33679800,5995964692541669,1),(69196055,12846772453013467,0),(136555655,2045795291163592,0),(280665000,3491390278199669,0),(282501455,8776839029707717,0),(293728055,4237297903712842,1),(314344800,9126682710469169,1),(359251200,5682892890748919,1),(405994055,8150695426122217,1),(415384200,9596290413158294,0),(450900455,6428800516262092,0),(507033455,167364480407092,0),(516423600,10065898115847419,0),(550103400,15701190548116919,0),(551939855,14881739164666342,1),(608072855,8620303128811342,0),(617463000,10535505818536544,1),(785862000,5839428791645294,1),(821378255,4550369705505592,0),(832604855,10828579510717,0),(864448200,8030931404194544,1),(877511255,14725203263769967,1),(956097455,15820954570044592,1),(965487600,8500539106883669,1)], checkPathQM_sound (by decide +kernel)⟩
private def q298_1 : { xs : List Point // Path 16436269594119375 (965487600,8500539106883669,1) xs } := ⟨[(999167400,14135831539153169,1),(1032847200,3334854377303294,1),(1079590055,15194810966459092,0),(1111433400,5526356989852544,0),(1178793000,360672260272169,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb298 : Orbit := (16436269594119375,360672260272169,q298_0.1 ++ (q298_1.1))
private lemma orb298_ok : OrbitValid orb298 := ⟨by decide, by decide, Path.trans (q298_0.2) (q298_1.2), by decide +kernel⟩
private def q299_0 : { xs : List Point // Path 16436269594119375 (0,506689938578669,0) xs } := ⟨[(21227855,5355323093118967,1),(235758600,7081197776226419,0),(258211800,5359302866366294,1),(280665000,3637407956506169,0),(313119455,2381140976087842,0),(336798000,7550805478915544,0),(391705655,3476892282362467,1),(493970400,11933810704014044,0),(503971655,7390289804771842,1),(617463000,10681523496843044,0),(706050455,7859897507460967,1),(728503655,15217084849590592,1),(840769655,2694212777880592,1),(886901400,6455054172640919,0)], checkPathQM_sound (by decide +kernel)⟩
private def q299_1 : { xs : List Point // Path 16436269594119375 (886901400,6455054172640919,0) xs } := ⟨[(1020395255,12242902732559467,0),(1087754855,1441925570709592,0),(1133886600,3950479758298919,0),(1178793000,506689938578669,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb299 : Orbit := (16436269594119375,506689938578669,q299_0.1 ++ (q299_1.1))
private lemma orb299_ok : OrbitValid orb299 := ⟨by decide, by decide, Path.trans (q299_0.2) (q299_1.2), by decide +kernel⟩
private def q300_0 : { xs : List Point // Path 16436269594119375 (0,511639690385669,0) xs } := ⟨[(103896455,8830667580608842,1),(227389055,8204523977023342,0),(249842255,15561711319152967,0),(283522055,1943087941168342,1),(348024600,14912942572852169,0),(426610800,668175591282044,0),(471517200,13660655365681169,1),(718502400,11156080951339169,0),(856078655,534264833100967,1),(1002024455,7265308571645092,1)], checkPathQM_sound (by decide +kernel)⟩
private def q300_1 : { xs : List Point // Path 16436269594119375 (1002024455,7265308571645092,1) xs } := ⟨[(1046930855,5543413661784967,0),(1066527000,9121114239686294,1),(1156339800,2233534600245794,0),(1178793000,511639690385669,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb300 : Orbit := (16436269594119375,511639690385669,q300_0.1 ++ (q300_1.1))
private lemma orb300_ok : OrbitValid orb300 := ⟨by decide, by decide, Path.trans (q300_0.2) (q300_1.2), by decide +kernel⟩
private def q301_0 : { xs : List Point // Path 16436269594119375 (0,779545006939544,0) xs } := ⟨[(44906400,13772024781338669,1),(83484455,5297163509386717,1),(112266000,8606340051758294,0),(117164255,8114809725521467,0),(123492600,15963527393887919,1),(168399000,12519737574167669,0),(173297255,1853373689666467,1),(190852200,10797842664307544,1),(296789855,1227230086080967,0),(341696255,15941604770340217,0),(386602655,14219709860480092,1),(527650200,1405688610525044,0),(538876800,8762875952654669,0),(561330000,7040981042794544,1),(599908055,10149776437174342,0),(678494255,11245527743448967,1),(712174055,14063173959583717,0),(723400655,9523632833588842,1),(785862000,6258301538312669,1),(898128000,14085096583131419,1),(903026255,2636053194148342,0),(943034400,10641306763411169,0),(959159255,12810886752412717,0),(970385855,8271345626417842,1)], checkPathQM_sound (by decide +kernel)⟩
private def q301_1 : { xs : List Point // Path 16436269594119375 (970385855,8271345626417842,1) xs } := ⟨[(1044073800,11110914466100294,0),(1071425255,288014680702717,1),(1122660000,13302417078649544,0),(1178793000,779545006939544,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb301 : Orbit := (16436269594119375,779545006939544,q301_0.1 ++ (q301_1.1))
private lemma orb301_ok : OrbitValid orb301 := ⟨by decide, by decide, Path.trans (q301_0.2) (q301_1.2), by decide +kernel⟩
private def q302_0 : { xs : List Point // Path 16436269594119375 (0,830898681937169,0) xs } := ⟨[(11226600,8188086024066794,0),(52866455,10004996196819592,0),(64093055,5465455070824717,1),(198812255,299770341244342,1),(370477800,13510306654543544,0),(400891055,769378043933467,0),(404157600,2709329492693669,1),(449064000,15701809267092794,1),(468250655,6404670476202967,0),(673596000,14919129762610919,0),(864448200,8501157825859544,1),(984674255,11257283403990592,1),(1010394000,5526975708828419,1),(1018354055,14074929620125342,1)], checkPathQM_sound (by decide +kernel)⟩
private def q302_1 : { xs : List Point // Path 16436269594119375 (1018354055,14074929620125342,1) xs } := ⟨[(1074487055,7813493584270342,0),(1178793000,830898681937169,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb302 : Orbit := (16436269594119375,830898681937169,q302_0.1 ++ (q302_1.1))
private lemma orb302_ok : OrbitValid orb302 := ⟨by decide, by decide, Path.trans (q302_0.2) (q302_1.2), by decide +kernel⟩
private def q303_0 : { xs : List Point // Path 16436269594119375 (0,957528778137634,0) xs } := ⟨[(168399000,15045759858811384,1),(229430255,10302864694938212,1),(336798000,12697721345365759,0),(498868655,11711687803005587,0),(505197000,10349682831920134,0),(532548455,9833256992249087,1),(566228255,7954826181492587,0),(667267655,2319533749223087,0),(673596000,8001644318474509,1),(734627255,14998941721829462,1),(841995000,5653605805028884,1),(936706055,3728356857290462,0),(1010394000,3305567291583259,1)], checkPathQM_sound (by decide +kernel)⟩
private def q303_1 : { xs : List Point // Path 16436269594119375 (1010394000,3305567291583259,1) xs } := ⟨[(1037745455,14529334019140337,0),(1071425255,12650903208383837,1),(1105105055,10772472397627337,1),(1138784855,8894041586870837,1),(1178793000,957528778137634,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb303 : Orbit := (16436269594119375,957528778137634,q303_0.1 ++ (q303_1.1))
private lemma orb303_ok : OrbitValid orb303 := ⟨by decide, by decide, Path.trans (q303_0.2) (q303_1.2), by decide +kernel⟩
private def q304_0 : { xs : List Point // Path 16436269594119375 (0,976090347413884,0) xs } := ⟨[(336798000,12716282914642009,1),(382520255,12623060854469462,0),(505197000,10368244401196384,0),(584599055,1352475989930462,1),(618278855,15910314773293337,0),(841995000,5672167374305134,1),(988756655,11683845449091212,1)], checkPathQM_sound (by decide +kernel)⟩
private def q304_1 : { xs : List Point // Path 16436269594119375 (988756655,11683845449091212,1) xs } := ⟨[(1056116255,7926983827578212,1),(1157155655,2291691395308712,0),(1178793000,976090347413884,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb304 : Orbit := (16436269594119375,976090347413884,q304_0.1 ++ (q304_1.1))
private lemma orb304_ok : OrbitValid orb304 := ⟨by decide, by decide, Path.trans (q304_0.2) (q304_1.2), by decide +kernel⟩
private def q305_0 : { xs : List Point // Path 16436269594119375 (0,1115302116985759,0) xs } := ⟨[(168399000,15203533197659509,1),(336798000,12855494684213884,0),(385582055,13139072480349212,0),(505197000,10507456170768259,1),(587660855,1868487615810212,1),(722380055,10791033966903587,1),(841995000,5811379143877009,0),(890779055,1398879913121087,0),(991818455,12199857074970962,0),(1010394000,3463340630431384,0)], checkPathQM_sound (by decide +kernel)⟩
private def q305_1 : { xs : List Point // Path 16436269594119375 (1010394000,3463340630431384,0) xs } := ⟨[(1025498255,10321426264214462,1),(1178793000,1115302116985759,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb305 : Orbit := (16436269594119375,1115302116985759,q305_0.1 ++ (q305_1.1))
private lemma orb305_ok : OrbitValid orb305 := ⟨by decide, by decide, Path.trans (q305_0.2) (q305_1.2), by decide +kernel⟩
private def q306_0 : { xs : List Point // Path 16436269594119375 (0,1143144470900134,0) xs } := ⟨[(143699855,2184034293506462,1),(168399000,15231375551573884,0),(177379655,305603482749962,1),(336798000,12883337038128259,1),(505197000,10535298524682634,1),(514177655,14393834563423712,0),(581537255,10636972941910712,1),(673596000,8187260011237009,1),(783616055,15802657671491087,1),(841995000,5839221497791384,1),(918335255,8288934428465087,1),(952015055,6410503617708587,1),(1010394000,3491182984345759,1)], checkPathQM_sound (by decide +kernel)⟩
private def q306_1 : { xs : List Point // Path 16436269594119375 (1010394000,3491182984345759,1) xs } := ⟨[(1086734255,15333049968801962,0),(1178793000,1143144470900134,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb306 : Orbit := (16436269594119375,1143144470900134,q306_0.1 ++ (q306_1.1))
private lemma orb306_ok : OrbitValid orb306 := ⟨by decide, by decide, Path.trans (q306_0.2) (q306_1.2), by decide +kernel⟩
private def q307_0 : { xs : List Point // Path 16436269594119375 (0,1291637025110134,0) xs } := ⟨[(54907655,7535334715849337,1),(168399000,15379868105783884,1),(223306655,14579450256186212,0),(336798000,13031829592338259,1),(560104655,12231411742740587,1),(627464255,8474550121227587,0),(673596000,8335752565447009,0),(728503655,2839257688958087,0),(762183455,960826878201587,1),(795863255,15518665661564462,1),(997942055,4248080797025462,1),(1010394000,3639675538555759,1)], checkPathQM_sound (by decide +kernel)⟩
private def q307_1 : { xs : List Point // Path 16436269594119375 (1010394000,3639675538555759,1) xs } := ⟨[(1178793000,1291637025110134,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb307 : Orbit := (16436269594119375,1291637025110134,q307_0.1 ++ (q307_1.1))
private lemma orb307_ok : OrbitValid orb307 := ⟨by decide, by decide, Path.trans (q307_0.2) (q307_1.2), by decide +kernel⟩
private def q308_0 : { xs : List Point // Path 16436269594119375 (0,1530051124675919,0) xs } := ⟨[(79402055,15801155562816592,1),(236574455,1556388581246467,1),(370477800,14209459097282294,1),(382520255,8287432319790592,0),(404157600,3408481935432419,1),(516423600,11235276980251169,0),(651958655,14392332454749217,1),(663185255,9852791328754342,0),(864448200,9200310268598294,0),(920581200,13113707791007669,0),(966303455,2339068085728342,0)], checkPathQM_sound (by decide +kernel)⟩
private def q308_1 : { xs : List Point // Path 16436269594119375 (966303455,2339068085728342,0) xs } := ⟨[(1178793000,1530051124675919,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb308 : Orbit := (16436269594119375,1530051124675919,q308_0.1 ++ (q308_1.1))
private lemma orb308_ok : OrbitValid orb308 := ⟨by decide, by decide, Path.trans (q308_0.2) (q308_1.2), by decide +kernel⟩
private def q309_0 : { xs : List Point // Path 16436269594119375 (0,1635026056720759,0) xs } := ⟨[(57969455,2436471635663462,1),(168399000,15723257137394509,1),(192688655,11359017986756837,0),(260048255,7602156365243837,0),(327407855,3845294743730837,0),(336798000,13375218623948884,0),(428447255,14646271905580712,1),(495806855,10889410284067712,1),(505197000,11027180110503259,0),(596846255,5254117851798212,0),(630526055,3375687041041712,1),(673596000,8679141597057634,0),(697885655,16055095013648087,0),(731565455,14176664202891587,1),(841995000,6331103083612009,0),(933644255,2906079338352587,0),(967324055,1027648527596087,0)], checkPathQM_sound (by decide +kernel)⟩
private def q309_1 : { xs : List Point // Path 16436269594119375 (967324055,1027648527596087,0) xs } := ⟨[(1010394000,3983064570166384,0),(1068363455,11828625689445962,1),(1135723055,8071764067932962,0),(1178793000,1635026056720759,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb309 : Orbit := (16436269594119375,1635026056720759,q309_0.1 ++ (q309_1.1))
private lemma orb309_ok : OrbitValid orb309 := ⟨by decide, by decide, Path.trans (q309_0.2) (q309_1.2), by decide +kernel⟩
private def q310_0 : { xs : List Point // Path 16436269594119375 (0,1651320043947419,0) xs } := ⟨[(33679800,7286612476216919,0),(89608055,6797557025883592,0),(100834655,2258015899888717,0),(235758600,8225827881595169,1),(527445455,10554418647396592,0),(572351855,8832523737536467,1),(662369400,8382363782491544,0),(695844455,8206380133950967,0),(830768400,3686286755600294,0),(898128000,14956871620139294,1),(1010189255,12589385359049467,1)], checkPathQM_sound (by decide +kernel)⟩
private def q310_1 : { xs : List Point // Path 16436269594119375 (1010189255,12589385359049467,1) xs } := ⟨[(1032847200,4625502160978544,0),(1167361655,14780887971598717,0),(1178793000,1651320043947419,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb310 : Orbit := (16436269594119375,1651320043947419,q310_0.1 ++ (q310_1.1))
private lemma orb310_ok : OrbitValid orb310 := ⟨by decide, by decide, Path.trans (q310_0.2) (q310_1.2), by decide +kernel⟩
private def q311_0 : { xs : List Point // Path 16436269594119375 (0,1913449595864509,0) xs } := ⟨[(30413255,13207750286671337,1),(64093055,11329319475914837,1),(131452655,7572457854401837,0),(168399000,16001680676538259,1),(336798000,13653642163092634,0),(400891055,8981280962469212,0),(673596000,8957565136201384,0),(737689055,6633242449023587,0),(771368855,4754811638267087,0),(841995000,6609526622755759,0),(906088055,13677357989360462,0)], checkPathQM_sound (by decide +kernel)⟩
private def q311_1 : { xs : List Point // Path 16436269594119375 (906088055,13677357989360462,0) xs } := ⟨[(1178793000,1913449595864509,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb311 : Orbit := (16436269594119375,1913449595864509,q311_0.1 ++ (q311_1.1))
private lemma orb311_ok : OrbitValid orb311 := ⟨by decide, by decide, Path.trans (q311_0.2) (q311_1.2), by decide +kernel⟩
private def q312_0 : { xs : List Point // Path 16436269594119375 (0,2951867331236669,0) xs } := ⟨[(39598655,15845703329079592,0),(50825255,11306162203084717,0),(269438400,15161667601153919,1),(359251200,8274087961713419,1),(415384200,12187485484122794,1),(454982855,12245377608462967,0),(499889255,10523482698602842,1),(718502400,13596308592190169,1),(954261000,3734546835718544,0),(1016312855,15376095626390467,1)], checkPathQM_sound (by decide +kernel)⟩
private def q312_1 : { xs : List Point // Path 16436269594119375 (1016312855,15376095626390467,1) xs } := ⟨[(1162258655,5670869770815217,1),(1178793000,2951867331236669,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb312 : Orbit := (16436269594119375,2951867331236669,q312_0.1 ++ (q312_1.1))
private lemma orb312_ok : OrbitValid orb312 := ⟨by decide, by decide, Path.trans (q312_0.2) (q312_1.2), by decide +kernel⟩
private def q313_0 : { xs : List Point // Path 16436269594119375 (0,3073547675630134,0) xs } := ⟨[(302913455,7067583170087837,1),(336798000,14813740242858259,0),(505197000,12465701729412634,0),(538672055,10354837088911712,0),(572351855,8476406278155212,1),(774430655,13642091007735587,0),(841995000,7769624702521384,1),(875470055,8006798575466087,0),(942829655,4249936953953087,1)], checkPathQM_sound (by decide +kernel)⟩
private def q313_1 : { xs : List Point // Path 16436269594119375 (942829655,4249936953953087,1) xs } := ⟨[(1178588255,7537190872776962,0),(1178793000,3073547675630134,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb313 : Orbit := (16436269594119375,3073547675630134,q313_0.1 ++ (q313_1.1))
private lemma orb313_ok : OrbitValid orb313 := ⟨by decide, by decide, Path.trans (q313_0.2) (q313_1.2), by decide +kernel⟩
private def q314_0 : { xs : List Point // Path 16436269594119375 (0,3085510630025669,0) xs } := ⟨[(3877655,13335560443954717,1),(11226600,10442697972155294,0),(269438400,15295310899942919,1),(441715055,656152471348342,0),(460290600,8877338963191544,1),(509074655,6291444903617842,0),(565207655,30008867762842,1),(655020455,13022488642161967,0),(763408800,10286162071258919,0),(834646055,6134909002721467,0),(857099255,13492096344851092,1),(965487600,11225377476637169,0)], checkPathQM_sound (by decide +kernel)⟩
private def q314_1 : { xs : List Point // Path 16436269594119375 (965487600,11225377476637169,0) xs } := ⟨[(1156339800,4807405539885794,1),(1178793000,3085510630025669,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb314 : Orbit := (16436269594119375,3085510630025669,q314_0.1 ++ (q314_1.1))
private lemma orb314_ok : OrbitValid orb314 := ⟨by decide, by decide, Path.trans (q314_0.2) (q314_1.2), by decide +kernel⟩
private def q315_0 : { xs : List Point // Path 16436269594119375 (0,3538412920366169,0) xs } := ⟨[(85525655,8937087244459342,0),(444776855,11598197559697717,1),(662369400,10269456658910294,0),(680535455,14885451478521592,0),(785862000,9017169451739294,0),(871387655,3458330713086217,0),(983653655,7371728235495592,1)], checkPathQM_sound (by decide +kernel)⟩
private def q315_1 : { xs : List Point // Path 16436269594119375 (983653655,7371728235495592,1) xs } := ⟨[(1066527000,12147887469666794,0),(1133886600,6982202740086419,0),(1178793000,3538412920366169,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb315 : Orbit := (16436269594119375,3538412920366169,q315_0.1 ++ (q315_1.1))
private lemma orb315_ok : OrbitValid orb315 := ⟨by decide, by decide, Path.trans (q315_0.2) (q315_1.2), by decide +kernel⟩
private def q316_0 : { xs : List Point // Path 16436269594119375 (0,3760325738851384,0) xs } := ⟨[(140638055,16266696903397337,1),(275357255,8752973660371337,1),(336798000,15500518306079509,0),(505197000,13152479792633884,1),(645835055,4526504336169212,1),(679514855,2648073525412712,1),(780554255,13449050687262587,1),(841995000,8456402765742634,1),(1010394000,6108364252297009,0),(1016312855,300035011967087,0)], checkPathQM_sound (by decide +kernel)⟩
private def q316_1 : { xs : List Point // Path 16436269594119375 (1016312855,300035011967087,0) xs } := ⟨[(1178793000,3760325738851384,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb316 : Orbit := (16436269594119375,3760325738851384,q316_0.1 ++ (q316_1.1))
private lemma orb316_ok : OrbitValid orb316 := ⟨by decide, by decide, Path.trans (q316_0.2) (q316_1.2), by decide +kernel⟩
private def q317_0 : { xs : List Point // Path 16436269594119375 (0,6869388592623259,0) xs } := ⟨[(505197000,16261542646405759,0),(523363055,730663419176087,1),(841995000,11565465619514509,0),(927520655,11062032878336837,1),(994880255,7305171256823837,0)], checkPathQM_sound (by decide +kernel)⟩
private def q317_1 : { xs : List Point // Path 16436269594119375 (994880255,7305171256823837,0) xs } := ⟨[(1095919655,1669878824554337,0),(1178793000,6869388592623259,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb317 : Orbit := (16436269594119375,6869388592623259,q317_0.1 ++ (q317_1.1))
private lemma orb317_ok : OrbitValid orb317 := ⟨by decide, by decide, Path.trans (q317_0.2) (q317_1.2), by decide +kernel⟩
private def q318_0 : { xs : List Point // Path 49308808782358125 (0,138372945774242,0) xs } := ⟨[(449879855,7698798394590256,0)], checkPathQM_sound (by decide +kernel)⟩
private def q318_1 : { xs : List Point // Path 49308808782358125 (449879855,7698798394590256,0) xs } := ⟨[(1460273855,14742913934927131,1)], checkPathQM_sound (by decide +kernel)⟩
private def q318_2 : { xs : List Point // Path 49308808782358125 (1460273855,14742913934927131,1) xs } := ⟨[(1965470855,42919376096274631,0),(2256546600,15165819431826242,1),(2323906200,32541304431323867,0)], checkPathQM_sound (by decide +kernel)⟩
private def q318_3 : { xs : List Point // Path 49308808782358125 (2323906200,32541304431323867,0) xs } := ⟨[(2593344600,3425626864598117,1),(2728063800,38176596863593367,0),(2997502200,9060919296867617,1)], checkPathQM_sound (by decide +kernel)⟩
private def q318_4 : { xs : List Point // Path 49308808782358125 (2997502200,9060919296867617,1) xs } := ⟨[(3481061855,28831145015600881,1),(3536379000,138372945774242,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb318 : Orbit := (49308808782358125,138372945774242,q318_0.1 ++ (q318_1.1 ++ (q318_2.1 ++ (q318_3.1 ++ (q318_4.1)))))
private lemma orb318_ok : OrbitValid orb318 := ⟨by decide, by decide, Path.trans (q318_0.2) (Path.trans (q318_1.2) (Path.trans (q318_2.2) (Path.trans (q318_3.2) (q318_4.2)))), by decide +kernel⟩
private def q319_0 : { xs : List Point // Path 49308808782358125 (0,357399463233992,0) xs } := ⟨[(269438400,20550530678866367,1),(370477800,21959353786933742,1),(446818055,30557370958292131,1),(538876800,40743661894498742,0),(673596000,26185823111135867,0),(875674800,29003469327270617,0),(952015055,9425024337281506,0)], checkPathQM_sound (by decide +kernel)⟩
private def q319_1 : { xs : List Point // Path 49308808782358125 (952015055,9425024337281506,0) xs } := ⟨[(1279832400,34638761759540117,1),(1457212055,37601486498629006,1),(1818709200,25716215408446742,0),(1962409055,16469139877618381,0)], checkPathQM_sound (by decide +kernel)⟩
private def q319_2 : { xs : List Point // Path 49308808782358125 (1962409055,16469139877618381,0) xs } := ⟨[(2467606055,44645602038965881,1),(2972803055,23513255417955256,1)], checkPathQM_sound (by decide +kernel)⟩
private def q319_3 : { xs : List Point // Path 49308808782358125 (2972803055,23513255417955256,1) xs } := ⟨[(3478000055,2380908796944631,0),(3536379000,357399463233992,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb319 : Orbit := (49308808782358125,357399463233992,q319_0.1 ++ (q319_1.1 ++ (q319_2.1 ++ (q319_3.1))))
private lemma orb319_ok : OrbitValid orb319 := ⟨by decide, by decide, Path.trans (q319_0.2) (Path.trans (q319_1.2) (Path.trans (q319_2.2) (q319_3.2))), by decide +kernel⟩
private def q320_0 : { xs : List Point // Path 49308808782358125 (0,430805877794042,0) xs } := ⟨[(24289655,43786386040814656,0),(101039400,15927860066535167,0),(202078800,31424914255276292,0),(269438400,41756283714437042,0),(529486655,8565808339130281,0),(909354600,41286676011747917,0)], checkPathQM_sound (by decide +kernel)⟩
private def q320_1 : { xs : List Point // Path 49308808782358125 (909354600,41286676011747917,0) xs } := ⟨[(1034683655,22654039419804031,0),(1414551600,20154329390737292,0),(1481911200,30485698849898042,0),(1539880655,36742270500477781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q320_2 : { xs : List Point // Path 49308808782358125 (1539880655,36742270500477781,0) xs } := ⟨[(2045077655,1521692798793406,1),(2054467800,19684721688048167,1),(2155507200,35181775876789292,1),(2323906200,11701390742333042,1),(2550274655,15609923879467156,1)], checkPathQM_sound (by decide +kernel)⟩
private def q320_3 : { xs : List Point // Path 49308808782358125 (2550274655,15609923879467156,1) xs } := ⟨[(2694384000,19215113985359042,1),(2795423400,34712168174100167,0),(3055471655,29698154960140906,0),(3266940600,8414136823509167,0),(3300620400,13579821553089542,0),(3435339600,34242560471411042,0),(3536379000,430805877794042,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb320 : Orbit := (49308808782358125,430805877794042,q320_0.1 ++ (q320_1.1 ++ (q320_2.1 ++ (q320_3.1))))
private lemma orb320_ok : OrbitValid orb320 := ⟨by decide, by decide, Path.trans (q320_0.2) (Path.trans (q320_1.2) (Path.trans (q320_2.2) (q320_3.2))), by decide +kernel⟩
private def q321_0 : { xs : List Point // Path 49308808782358125 (0,783475694042792,0) xs } := ⟨[(223306655,31842016211547781,0),(336798000,3131514207488417,0),(437837400,18628568396229542,0),(572556600,39291307314551042,1),(728503655,45930247292221531,0)], checkPathQM_sound (by decide +kernel)⟩
private def q321_1 : { xs : List Point // Path 49308808782358125 (728503655,45930247292221531,0) xs } := ⟨[(1738897655,24797900671210906,0)], checkPathQM_sound (by decide +kernel)⟩
private def q321_2 : { xs : List Point // Path 49308808782358125 (1738897655,24797900671210906,0) xs } := ⟨[(1852389000,38352091909172792,1),(1987108200,9706022045136167,0),(2020788000,14871706774716542,0),(2244094655,38886131751884656,1),(2290226400,6888375829001417,1),(2749291655,3665554050200281,1)], checkPathQM_sound (by decide +kernel)⟩
private def q321_3 : { xs : List Point // Path 49308808782358125 (2749291655,3665554050200281,1) xs } := ⟨[(2930142600,6418768126312292,1),(3536379000,783475694042792,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb321 : Orbit := (49308808782358125,783475694042792,q321_0.1 ++ (q321_1.1 ++ (q321_2.1 ++ (q321_3.1))))
private lemma orb321_ok : OrbitValid orb321 := ⟨by decide, by decide, Path.trans (q321_0.2) (Path.trans (q321_1.2) (Path.trans (q321_2.2) (q321_3.2))), by decide +kernel⟩
private def q322_0 : { xs : List Point // Path 49308808782358125 (0,799164812008742,0) xs } := ⟨[(134719200,35550134811003992,0),(235758600,36958957919071367,0),(269438400,20992296027641117,1),(397829255,6724316007587131,1),(639916200,42594250351340867,1),(673596000,26627588459910617,1),(903026255,34900778168934631,0)], checkPathQM_sound (by decide +kernel)⟩
private def q322_1 : { xs : List Point // Path 49308808782358125 (903026255,34900778168934631,0) xs } := ⟨[(1380871800,36489350216382242,0),(1408223255,13768431547924006,0),(1913420255,41944893709271506,0),(1919748600,27566803865288867,0)], checkPathQM_sound (by decide +kernel)⟩
private def q322_2 : { xs : List Point // Path 49308808782358125 (1919748600,27566803865288867,0) xs } := ⟨[(2020788000,28975626973356242,0),(2189187000,47759935080921242,1),(2357586000,17235434406128117,1),(2418617255,20812547088260881,0),(2923814255,48989009249608381,0)], checkPathQM_sound (by decide +kernel)⟩
private def q322_3 : { xs : List Point // Path 49308808782358125 (2923814255,48989009249608381,0) xs } := ⟨[(3031182000,43063858054029992,1),(3367980000,31323665486801867,1),(3401659800,15357003595371617,0),(3429011255,27856662628597756,0),(3536379000,799164812008742,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb322 : Orbit := (49308808782358125,799164812008742,q322_0.1 ++ (q322_1.1 ++ (q322_2.1 ++ (q322_3.1))))
private lemma orb322_ok : OrbitValid orb322 := ⟨by decide, by decide, Path.trans (q322_0.2) (Path.trans (q322_1.2) (Path.trans (q322_2.2) (q322_3.2))), by decide +kernel⟩
private def q323_0 : { xs : List Point // Path 49308808782358125 (0,1004358368430167,0) xs } := ⟨[(134719200,21667097286751667,0),(404157600,13683766341036542,1),(887717255,1827958691851531,0),(943034400,47025913231964417,1)], checkPathQM_sound (by decide +kernel)⟩
private def q323_1 : { xs : List Point // Path 49308808782358125 (943034400,47025913231964417,1) xs } := ⟨[(1392914255,15916189772525281,0)], checkPathQM_sound (by decide +kernel)⟩
private def q323_2 : { xs : List Point // Path 49308808782358125 (1392914255,15916189772525281,0) xs } := ⟨[(2403308255,44092651933872781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q323_3 : { xs : List Point // Path 49308808782358125 (2403308255,44092651933872781,0) xs } := ⟨[(2908505255,8872074232188406,1),(3199581000,47965128637342667,1),(3266940600,8987689314145292,1)], checkPathQM_sound (by decide +kernel)⟩
private def q323_4 : { xs : List Point // Path 49308808782358125 (3266940600,8987689314145292,1) xs } := ⟨[(3536379000,1004358368430167,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb323 : Orbit := (49308808782358125,1004358368430167,q323_0.1 ++ (q323_1.1 ++ (q323_2.1 ++ (q323_3.1 ++ (q323_4.1)))))
private lemma orb323_ok : OrbitValid orb323 := ⟨by decide, by decide, Path.trans (q323_0.2) (Path.trans (q323_1.2) (Path.trans (q323_2.2) (Path.trans (q323_3.2) (q323_4.2)))), by decide +kernel⟩
private def q324_0 : { xs : List Point // Path 49308808782358125 (0,1204823316613667,0) xs } := ⟨[(272295455,11934733162769656,1),(673596000,5900900343504917,1),(740955600,16232269802665667,1),(777492455,26022964243443406,0)], checkPathQM_sound (by decide +kernel)⟩
private def q324_1 : { xs : List Point // Path 49308808782358125 (777492455,26022964243443406,0) xs } := ⟨[(1380871800,15762662099976542,1),(1787886455,4890617622432781,1),(1818709200,33607754802163292,0)], checkPathQM_sound (by decide +kernel)⟩
private def q324_2 : { xs : List Point // Path 49308808782358125 (1818709200,33607754802163292,0) xs } := ⟨[(2293083455,18978848703106531,0),(2660704200,14823446694598292,0),(2798280455,33067079783780281,1)], checkPathQM_sound (by decide +kernel)⟩
private def q324_3 : { xs : List Point // Path 49308808782358125 (2798280455,33067079783780281,1) xs } := ⟨[(3469019400,40182262639811042,1),(3536379000,1204823316613667,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb324 : Orbit := (49308808782358125,1204823316613667,q324_0.1 ++ (q324_1.1 ++ (q324_2.1 ++ (q324_3.1))))
private lemma orb324_ok : OrbitValid orb324 := ⟨by decide, by decide, Path.trans (q324_0.2) (Path.trans (q324_1.2) (Path.trans (q324_2.2) (q324_3.2))), by decide +kernel⟩
private def q325_0 : { xs : List Point // Path 49308808782358125 (0,1379302067810417,0) xs } := ⟨[(168399000,27207725715712292,1),(232492055,11015935483595281,0),(538876800,34721448958738292,0),(606236400,45052818417899042,1),(737689055,25104166564269031,0),(1010394000,8423417608147292,1)], checkPathQM_sound (by decide +kernel)⟩
private def q325_1 : { xs : List Point // Path 49308808782358125 (1010394000,8423417608147292,1) xs } := ⟨[(1242886055,39192397644942781,0),(1515591000,36599879769494792,1),(1785029400,28616548823779667,0),(1818709200,33782233553360042,0)], checkPathQM_sound (by decide +kernel)⟩
private def q325_2 : { xs : List Point // Path 49308808782358125 (1818709200,33782233553360042,0) xs } := ⟨[(2758477055,32148282104605906,0)], checkPathQM_sound (by decide +kernel)⟩
private def q325_3 : { xs : List Point // Path 49308808782358125 (2758477055,32148282104605906,0) xs } := ⟨[(3263674055,46236513185279656,1),(3536379000,1379302067810417,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb325 : Orbit := (49308808782358125,1379302067810417,q325_0.1 ++ (q325_1.1 ++ (q325_2.1 ++ (q325_3.1))))
private lemma orb325_ok : OrbitValid orb325 := ⟨by decide, by decide, Path.trans (q325_0.2) (Path.trans (q325_1.2) (Path.trans (q325_2.2) (q325_3.2))), by decide +kernel⟩
private def q326_0 : { xs : List Point // Path 49308808782358125 (0,1528634484565367,0) xs } := ⟨[(57969455,3550287661348381,0),(563166455,31726749822695881,0),(572556600,25948235024399867,0),(673596000,27357058132467242,0),(841995000,46141366240032242,1)], checkPathQM_sound (by decide +kernel)⟩
private def q326_1 : { xs : List Point // Path 49308808782358125 (841995000,46141366240032242,1) xs } := ⟨[(1068363455,10594403201685256,1),(1212472800,18434511781373867,0),(1313512200,19843334889441242,0),(1573560455,38770865363032756,1),(1785029400,42854112321208367,0),(1818709200,26887450429778117,1)], checkPathQM_sound (by decide +kernel)⟩
private def q326_2 : { xs : List Point // Path 49308808782358125 (1818709200,26887450429778117,1) xs } := ⟨[(1953428400,12329611646415242,1),(2054467800,13738434754482617,0),(2078757455,17638518742022131,0),(2155507200,15147257862549992,1),(2256546600,16556080970617367,0),(2323906200,33931565970114992,0),(2583954455,45814980903369631,1)], checkPathQM_sound (by decide +kernel)⟩
private def q326_3 : { xs : List Point // Path 49308808782358125 (2583954455,45814980903369631,1) xs } := ⟨[(2963822400,26417842727088992,0),(3089151455,24682634282359006,1),(3469019400,33461958267425867,1),(3536379000,1528634484565367,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb326 : Orbit := (49308808782358125,1528634484565367,q326_0.1 ++ (q326_1.1 ++ (q326_2.1 ++ (q326_3.1))))
private lemma orb326_ok : OrbitValid orb326 := ⟨by decide, by decide, Path.trans (q326_0.2) (Path.trans (q326_1.2) (Path.trans (q326_2.2) (q326_3.2))), by decide +kernel⟩
private def q327_0 : { xs : List Point // Path 49308808782358125 (0,2732440468049042,0) xs } := ⟨[(101039400,18229494656790167,0),(269438400,44057918304692042,0),(437837400,20577533170235792,1),(498868655,44398917826930906,1),(1004065655,9178340125246531,1)], checkPathQM_sound (by decide +kernel)⟩
private def q327_1 : { xs : List Point // Path 49308808782358125 (1004065655,9178340125246531,1) xs } := ⟨[(1111433400,25273610197127042,0),(1448231400,27621648710572667,0),(1481911200,32787333440153042,1),(1509262655,23266571205920281,1),(1616630400,4141263576116417,0),(1751349600,24804002494437917,1),(1852389000,40301056683179042,1),(1886068800,45466741412759417,1),(2014459655,37354802286594031,1)], checkPathQM_sound (by decide +kernel)⟩
private def q327_2 : { xs : List Point // Path 49308808782358125 (2014459655,37354802286594031,1) xs } := ⟨[(2256546600,3671655873427292,1),(2290226400,8837340603007667,1),(2519656655,2134224584909656,1),(2997502200,18699102359479292,0),(3024853655,16222455665583406,0)], checkPathQM_sound (by decide +kernel)⟩
private def q327_3 : { xs : List Point // Path 49308808782358125 (3024853655,16222455665583406,0) xs } := ⟨[(3530050655,30310686746257156,0),(3536379000,2732440468049042,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb327 : Orbit := (49308808782358125,2732440468049042,q327_0.1 ++ (q327_1.1 ++ (q327_2.1 ++ (q327_3.1))))
private lemma orb327_ok : OrbitValid orb327 := ⟨by decide, by decide, Path.trans (q327_0.2) (Path.trans (q327_1.2) (Path.trans (q327_2.2) (q327_3.2))), by decide +kernel⟩
private def q328_0 : { xs : List Point // Path 49308808782358125 (0,3110080186901867,0) xs } := ⟨[(489683255,31810276884439006,0),(740955600,46313988834301367,0)], checkPathQM_sound (by decide +kernel)⟩
private def q328_1 : { xs : List Point // Path 49308808782358125 (740955600,46313988834301367,0) xs } := ⟨[(2005274255,17722045803765256,1)], checkPathQM_sound (by decide +kernel)⟩
private def q328_2 : { xs : List Point // Path 49308808782358125 (2005274255,17722045803765256,1) xs } := ⟨[(2424945600,36921834780518867,1),(2829103200,42557127212788367,1)], checkPathQM_sound (by decide +kernel)⟩
private def q328_3 : { xs : List Point // Path 49308808782358125 (2829103200,42557127212788367,1) xs } := ⟨[(3098541600,13441449646062617,0),(3520865255,3633814723091506,1),(3536379000,3110080186901867,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb328 : Orbit := (49308808782358125,3110080186901867,q328_0.1 ++ (q328_1.1 ++ (q328_2.1 ++ (q328_3.1))))
private lemma orb328_ok : OrbitValid orb328 := ⟨by decide, by decide, Path.trans (q328_0.2) (Path.trans (q328_1.2) (Path.trans (q328_2.2) (q328_3.2))), by decide +kernel⟩
private def q329_0 : { xs : List Point // Path 49308808782358125 (0,4912408563625742,0) xs } := ⟨[(101039400,6321231671693117,0),(235758600,41072201670688367,1),(391705655,24264998973643381,1)], checkPathQM_sound (by decide +kernel)⟩
private def q329_1 : { xs : List Point // Path 49308808782358125 (391705655,24264998973643381,1) xs } := ⟨[(1402099655,31309114513980256,1)], checkPathQM_sound (by decide +kernel)⟩
private def q329_2 : { xs : List Point // Path 49308808782358125 (1402099655,31309114513980256,1) xs } := ⟨[(1515591000,26044755184636367,1),(1650310200,11486916401273492,1),(1683990000,44829063292201367,1),(1907296655,10176767892969631,0),(1953428400,15713385725475617,1),(2412493655,38353230054317131,1)], checkPathQM_sound (by decide +kernel)⟩
private def q329_3 : { xs : List Point // Path 49308808782358125 (2412493655,38353230054317131,1) xs } := ⟨[(2593344600,8199662482449617,1),(3199581000,16652601130853867,0),(3422887655,45397345594654006,1)], checkPathQM_sound (by decide +kernel)⟩
private def q329_4 : { xs : List Point // Path 49308808782358125 (3422887655,45397345594654006,1) xs } := ⟨[(3536379000,4912408563625742,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb329 : Orbit := (49308808782358125,4912408563625742,q329_0.1 ++ (q329_1.1 ++ (q329_2.1 ++ (q329_3.1 ++ (q329_4.1)))))
private lemma orb329_ok : OrbitValid orb329 := ⟨by decide, by decide, Path.trans (q329_0.2) (Path.trans (q329_1.2) (Path.trans (q329_2.2) (Path.trans (q329_3.2) (q329_4.2)))), by decide +kernel⟩
private def q330_0 : { xs : List Point // Path 49308808782358125 (0,5205681358190492,0) xs } := ⟨[(36536855,24209314265814631,1),(639916200,47000766897522617,0)], checkPathQM_sound (by decide +kernel)⟩
private def q330_1 : { xs : List Point // Path 49308808782358125 (639916200,47000766897522617,0) xs } := ⟨[(1046930855,31253429806151506,0),(1077753600,36669397438361867,1),(1552127855,10121083185140881,0)], checkPathQM_sound (by decide +kernel)⟩
private def q330_2 : { xs : List Point // Path 49308808782358125 (1552127855,10121083185140881,0) xs } := ⟨[(1919748600,31973320411470617,0),(2057324855,38297545346488381,0)], checkPathQM_sound (by decide +kernel)⟩
private def q330_3 : { xs : List Point // Path 49308808782358125 (2057324855,38297545346488381,0) xs } := ⟨[(2728063800,43243905276009617,1),(2795423400,11310581493149117,0),(3067718855,45341660886825256,0)], checkPathQM_sound (by decide +kernel)⟩
private def q330_4 : { xs : List Point // Path 49308808782358125 (3067718855,45341660886825256,0) xs } := ⟨[(3469019400,37139005141050992,0),(3536379000,5205681358190492,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb330 : Orbit := (49308808782358125,5205681358190492,q330_0.1 ++ (q330_1.1 ++ (q330_2.1 ++ (q330_3.1 ++ (q330_4.1)))))
private lemma orb330_ok : OrbitValid orb330 := ⟨by decide, by decide, Path.trans (q330_0.2) (Path.trans (q330_1.2) (Path.trans (q330_2.2) (Path.trans (q330_3.2) (q330_4.2)))), by decide +kernel⟩
private def q331_0 : { xs : List Point // Path 49308808782358125 (0,5613196019723042,0) xs } := ⟨[(486621455,38273599965768406,1),(774635400,25806327235355417,1),(909354600,46469066153676917,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_1 : { xs : List Point // Path 49308808782358125 (909354600,46469066153676917,0) xs } := ⟨[(1497015455,17141253344757781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_2 : { xs : List Point // Path 49308808782358125 (1497015455,17141253344757781,0) xs } := ⟨[(1987108200,14535742370816417,1),(2002212455,31229484425431531,0),(2507409455,45317715506105281,0)], checkPathQM_sound (by decide +kernel)⟩
private def q331_3 : { xs : List Point // Path 49308808782358125 (2507409455,45317715506105281,0) xs } := ⟨[(2963822400,16414173181572917,1),(3012606455,10097137804420906,1),(3165901200,47408281559055167,0),(3469019400,44590635342920417,1),(3517803455,24185368885094656,0),(3536379000,5613196019723042,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb331 : Orbit := (49308808782358125,5613196019723042,q331_0.1 ++ (q331_1.1 ++ (q331_2.1 ++ (q331_3.1))))
private lemma orb331_ok : OrbitValid orb331 := ⟨by decide, by decide, Path.trans (q331_0.2) (Path.trans (q331_1.2) (Path.trans (q331_2.2) (q331_3.2))), by decide +kernel⟩
private def q332_0 : { xs : List Point // Path 49308808782358125 (0,7874835020115242,0) xs } := ⟨[(33475055,33285921641900881,0),(269438400,28067966235747617,0),(808315200,19145419884654242,1),(1010394000,21963066100788992,0)], checkPathQM_sound (by decide +kernel)⟩
private def q332_1 : { xs : List Point // Path 49308808782358125 (1010394000,21963066100788992,0) xs } := ⟨[(1043869055,40330037182237756,0),(1549066055,19197690561227131,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_2 : { xs : List Point // Path 49308808782358125 (1549066055,19197690561227131,1) xs } := ⟨[(2121827400,37460120289530117,0),(2391265800,8344442722804367,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_3 : { xs : List Point // Path 49308808782358125 (2391265800,8344442722804367,1) xs } := ⟨[(2593344600,11162088938939117,1),(3064657055,5109459480553381,1)], checkPathQM_sound (by decide +kernel)⟩
private def q332_4 : { xs : List Point // Path 49308808782358125 (3064657055,5109459480553381,1) xs } := ⟨[(3536379000,7874835020115242,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb332 : Orbit := (49308808782358125,7874835020115242,q332_0.1 ++ (q332_1.1 ++ (q332_2.1 ++ (q332_3.1 ++ (q332_4.1)))))
private lemma orb332_ok : OrbitValid orb332 := ⟨by decide, by decide, Path.trans (q332_0.2) (Path.trans (q332_1.2) (Path.trans (q332_2.2) (Path.trans (q332_3.2) (q332_4.2)))), by decide +kernel⟩
private def q333_0 : { xs : List Point // Path 49308808782358125 (0,8784351914651492,0) xs } := ⟨[(33679800,42126498805579367,1),(140638055,20032961178658381,0),(336798000,46352968129781492,0),(645835055,48209423340005881,1),(875674800,37430421778688117,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_1 : { xs : List Point // Path 49308808782358125 (875674800,37430421778688117,1) xs } := ⟨[(1151032055,27077076718995256,0),(1656229055,5944730097984631,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_2 : { xs : List Point // Path 49308808782358125 (1656229055,5944730097984631,1) xs } := ⟨[(2155507200,22402975292636117,1),(2161426055,34121192259332131,0)], checkPathQM_sound (by decide +kernel)⟩
private def q333_3 : { xs : List Point // Path 49308808782358125 (2161426055,34121192259332131,0) xs } := ⟨[(3502699200,24751013806081742,1)], checkPathQM_sound (by decide +kernel)⟩
private def q333_4 : { xs : List Point // Path 49308808782358125 (3502699200,24751013806081742,1) xs } := ⟨[(3536379000,8784351914651492,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb333 : Orbit := (49308808782358125,8784351914651492,q333_0.1 ++ (q333_1.1 ++ (q333_2.1 ++ (q333_3.1 ++ (q333_4.1)))))
private lemma orb333_ok : OrbitValid orb333 := ⟨by decide, by decide, Path.trans (q333_0.2) (Path.trans (q333_1.2) (Path.trans (q333_2.2) (Path.trans (q333_3.2) (q333_4.2)))), by decide +kernel⟩
private def q334_0 : { xs : List Point // Path 49308808782358125 (0,9765419066820167,0) xs } := ⟨[(202078800,40759527444302417,0),(673391255,2440490477967781,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_1 : { xs : List Point // Path 49308808782358125 (673391255,2440490477967781,1) xs } := ⟨[(1145113200,37472273525478542,0),(1178588255,16528721558641531,1),(1414551600,29488942579763417,0)], checkPathQM_sound (by decide +kernel)⟩
private def q334_2 : { xs : List Point // Path 49308808782358125 (1414551600,29488942579763417,0) xs } := ⟨[(1953428400,13522280688333167,0),(2155507200,44516389065815417,0),(2188982255,44705183719989031,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_3 : { xs : List Point // Path 49308808782358125 (2188982255,44705183719989031,1) xs } := ⟨[(2694179255,9484606018304656,1)], checkPathQM_sound (by decide +kernel)⟩
private def q334_4 : { xs : List Point // Path 49308808782358125 (2694179255,9484606018304656,1) xs } := ⟨[(3266940600,17748750012535292,1),(3536379000,9765419066820167,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb334 : Orbit := (49308808782358125,9765419066820167,q334_0.1 ++ (q334_1.1 ++ (q334_2.1 ++ (q334_3.1 ++ (q334_4.1)))))
private lemma orb334_ok : OrbitValid orb334 := ⟨by decide, by decide, Path.trans (q334_0.2) (Path.trans (q334_1.2) (Path.trans (q334_2.2) (Path.trans (q334_3.2) (q334_4.2)))), by decide +kernel⟩
private def q335_0 : { xs : List Point // Path 49308808782358125 (0,11108260388037992,0) xs } := ⟨[(587660855,18529474067282131,1)], checkPathQM_sound (by decide +kernel)⟩
private def q335_1 : { xs : List Point // Path 49308808782358125 (587660855,18529474067282131,1) xs } := ⟨[(1077753600,42571976468209367,1),(1092857855,46705936228629631,0),(1598054855,25573589607619006,0)], checkPathQM_sound (by decide +kernel)⟩
private def q335_2 : { xs : List Point // Path 49308808782358125 (1598054855,25573589607619006,0) xs } := ⟨[(2054467800,23318060657955242,0),(2103251855,4441242986608381,0),(2256546600,26135706874089992,1),(2559664800,30362176198292117,0),(2608448855,32617705147955881,0),(2627024400,47737661197789742,1)], checkPathQM_sound (by decide +kernel)⟩
private def q335_3 : { xs : List Point // Path 49308808782358125 (2627024400,47737661197789742,1) xs } := ⟨[(3113645855,11485358526945256,1),(3401659800,25666099171400867,0),(3536379000,11108260388037992,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb335 : Orbit := (49308808782358125,11108260388037992,q335_0.1 ++ (q335_1.1 ++ (q335_2.1 ++ (q335_3.1))))
private lemma orb335_ok : OrbitValid orb335 := ⟨by decide, by decide, Path.trans (q335_0.2) (Path.trans (q335_1.2) (Path.trans (q335_2.2) (q335_3.2))), by decide +kernel⟩
private def q336_0 : { xs : List Point // Path 49308808782358125 (0,13689334811819417,0) xs } := ⟨[(143699855,20203912275339031,1),(648896855,34292143356012781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_1 : { xs : List Point // Path 49308808782358125 (648896855,34292143356012781,0) xs } := ⟨[(1154093855,48380374436686531,0),(1659290855,13159796735002156,1)], checkPathQM_sound (by decide +kernel)⟩
private def q336_2 : { xs : List Point // Path 49308808782358125 (1659290855,13159796735002156,1) xs } := ⟨[(1717669800,30595212108627917,0),(1987108200,22611881162912792,0),(2088147600,38108935351653917,0),(2164487855,27248027815675906,1),(2256546600,14628550217197667,0),(2391265800,35291289135519167,0),(2593344600,16976588730643292,0),(2669684855,41336258896349656,0)], checkPathQM_sound (by decide +kernel)⟩
private def q336_3 : { xs : List Point // Path 49308808782358125 (2669684855,41336258896349656,0) xs } := ⟨[(2997502200,29655996703249667,1),(3174881855,6115681194665281,0),(3536379000,13689334811819417,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb336 : Orbit := (49308808782358125,13689334811819417,q336_0.1 ++ (q336_1.1 ++ (q336_2.1 ++ (q336_3.1))))
private lemma orb336_ok : OrbitValid orb336 := ⟨by decide, by decide, Path.trans (q336_0.2) (Path.trans (q336_1.2) (Path.trans (q336_2.2) (q336_3.2))), by decide +kernel⟩
private def q337_0 : { xs : List Point // Path 49308808782358125 (0,13795135756694042,0) xs } := ⟨[(1264318655,48992906222802781,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_1 : { xs : List Point // Path 49308808782358125 (1264318655,48992906222802781,0) xs } := ⟨[(1683990000,25535328323922167,1),(2088147600,38214736296528542,1)], checkPathQM_sound (by decide +kernel)⟩
private def q337_2 : { xs : List Point // Path 49308808782358125 (2088147600,38214736296528542,1) xs } := ⟨[(2357586000,30231405350813417,0),(2779909655,41948790682465906,0),(2795423400,48076498053000167,0)], checkPathQM_sound (by decide +kernel)⟩
private def q337_3 : { xs : List Point // Path 49308808782358125 (2795423400,48076498053000167,0) xs } := ⟨[(3285106655,6728212980781531,0),(3536379000,13795135756694042,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb337 : Orbit := (49308808782358125,13795135756694042,q337_0.1 ++ (q337_1.1 ++ (q337_2.1 ++ (q337_3.1))))
private lemma orb337_ok : OrbitValid orb337 := ⟨by decide, by decide, Path.trans (q337_0.2) (Path.trans (q337_1.2) (Path.trans (q337_2.2) (q337_3.2))), by decide +kernel⟩
private def q338_0 : { xs : List Point // Path 49308808782358125 (0,14729622553834367,0) xs } := ⟨[(67359600,32105107553331992,0),(198812255,46343985627742756,1),(471517200,37740399985601492,0),(704009255,25211639006732131,1),(976714200,44784515525938367,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_1 : { xs : List Point // Path 49308808782358125 (976714200,44784515525938367,0) xs } := ⟨[(1246152600,15668837959212617,0),(1279832400,49010984850140492,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_2 : { xs : List Point // Path 49308808782358125 (1279832400,49010984850140492,0) xs } := ⟨[(2219600255,11123407926058381,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_3 : { xs : List Point // Path 49308808782358125 (2219600255,11123407926058381,0) xs } := ⟨[(2724797255,39299870087405881,0),(2997502200,23652168904927742,0),(3165901200,42436477012492742,1),(3229994255,18167523466395256,0)], checkPathQM_sound (by decide +kernel)⟩
private def q338_4 : { xs : List Point // Path 49308808782358125 (3229994255,18167523466395256,0) xs } := ⟨[(3536379000,14729622553834367,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb338 : Orbit := (49308808782358125,14729622553834367,q338_0.1 ++ (q338_1.1 ++ (q338_2.1 ++ (q338_3.1 ++ (q338_4.1)))))
private lemma orb338_ok : OrbitValid orb338 := ⟨by decide, by decide, Path.trans (q338_0.2) (Path.trans (q338_1.2) (Path.trans (q338_2.2) (Path.trans (q338_3.2) (q338_4.2)))), by decide +kernel⟩
private def q339_0 : { xs : List Point // Path 49308808782358125 (0,14858713676223167,0) xs } := ⟨[(5918855,19285114596164656,1)], checkPathQM_sound (by decide +kernel)⟩
private def q339_1 : { xs : List Point // Path 49308808782358125 (5918855,19285114596164656,1) xs } := ⟨[(1347192000,24250867730005667,0)], checkPathQM_sound (by decide +kernel)⟩
private def q339_2 : { xs : List Point // Path 49308808782358125 (1347192000,24250867730005667,0) xs } := ⟨[(1380871800,29416552459586042,1),(1414551600,34582237189166417,0),(1521509855,12240999055827781,0),(1717669800,31764590973031667,1),(2026706855,26329230136501531,1),(2256546600,15797929081601417,1)], checkPathQM_sound (by decide +kernel)⟩
private def q339_3 : { xs : List Point // Path 49308808782358125 (2256546600,15797929081601417,1) xs } := ⟨[(2531903855,40417461217175281,1),(3037100855,5196883515490906,1)], checkPathQM_sound (by decide +kernel)⟩
private def q339_4 : { xs : List Point // Path 49308808782358125 (3037100855,5196883515490906,1) xs } := ⟨[(3536379000,14858713676223167,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb339 : Orbit := (49308808782358125,14858713676223167,q339_0.1 ++ (q339_1.1 ++ (q339_2.1 ++ (q339_3.1 ++ (q339_4.1)))))
private lemma orb339_ok : OrbitValid orb339 := ⟨by decide, by decide, Path.trans (q339_0.2) (Path.trans (q339_1.2) (Path.trans (q339_2.2) (Path.trans (q339_3.2) (q339_4.2)))), by decide +kernel⟩
private def q340_0 : { xs : List Point // Path 147926426347074375 (0,1,0) xs } := ⟨[(48784055,66179580812107718,0),(140638055,16202555535804593,0),(232492055,36972951555928343,0),(293728055,102272552269775843,1),(397829255,102658632910721843,0),(569290055,74541567771058343,0),(587660855,37533510948071093,0),(630526055,139841168484905843,0),(765245255,95698044432128093,0),(814234055,91339787966064593,1),(857099255,97173689189589968,1),(899964455,51554920379350343,0),(973447655,90038621959799468,1),(979571255,99141215532872468,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_1 : { xs : List Point // Path 147926426347074375 (979571255,99141215532872468,0) xs } := ⟨[(1071425255,29869438993907468,0),(1095919655,117732483319964468,0),(1138784855,7797876967518593,1),(1157155655,22242490178296343,0),(1187773655,16302788009896343,0),(1279627655,107820605326446968,1),(1457212055,75942966251415218,0),(1732774055,106096235540683343,1),(1738897655,70177742834211968,1),(1775639255,60477466730443718,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_2 : { xs : List Point // Path 147926426347074375 (1775639255,60477466730443718,0) xs } := ⟨[(2253280055,114458222499633968,1),(2283898055,76360601560130843,0),(2412493655,145314975264471968,1),(2418617255,32217477507353093,0),(2455358855,48243536420467343,0),(2504347655,24590528691741968,0),(2651314055,69400013081537093,0),(2694179255,88097081813503718,0),(2786033255,25256889028759343,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_3 : { xs : List Point // Path 147926426347074375 (2786033255,25256889028759343,0) xs } := ⟨[(2865640055,72843184182281468,1),(3012606455,130515836080517843,1),(3037100855,102610372830603593,1),(3067718855,6628498103114843,0),(3092213255,107354709937613093,1),(3306539255,14324124725048093,0),(3355528055,132165959589176468,1),(3392269655,122465683485408218,1),(3429011255,144923326152743093,0),(3490247255,88022835536398718,0),(3526988855,78322559432630468,1),(3569854055,97019628164597093,0),(3612719255,109285113142343093,1),(3661708055,34179435379852718,1),(3680078855,87213551115954218,0),(3771932855,30804942085430468,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_4 : { xs : List Point // Path 147926426347074375 (3771932855,30804942085430468,0) xs } := ⟨[(3949517255,146853729357473093,0),(4298562455,119016943913880968,0),(4512888455,83870612489301593,0),(4574124455,65559624398280968,0),(4623113255,74064535440658718,1),(4733338055,109279544671560218,0),(4776203255,147271364666188718,0),(4794574055,13789551529892093,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_5 : { xs : List Point // Path 147926426347074375 (4794574055,13789551529892093,0) xs } := ⟨[(4800697655,87207982645171343,1),(4984405655,77296104651653843,1),(4996652855,95501291797799843,1),(5076259655,14455911866909468,1),(5266091255,7215043692244343,0),(5443675655,39653242159418843,1),(5572271255,31428610813112468,1),(5590642055,26578472761228343,1),(5688619655,24293543583321968,1),(5713114055,99293420400937718,1),(5731484855,107306449857494843,1),(5780473655,77221858374548843,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_6 : { xs : List Point // Path 147926426347074375 (5780473655,77221858374548843,0) xs } := ⟨[(5829462455,137179439450691593,1),(5939687255,82352276122504343,0),(6111148055,2782540949075843,1),(6239743655,136052752195623218,1),(6625530455,98515690648262843,1),(6729631655,98901771289208843,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_7 : { xs : List Point // Path 147926426347074375 (6729631655,98901771289208843,0) xs } := ⟨[(6858227255,19929718646475593,0),(6894968855,10229442542707343,0),(7176654455,139527477964137218,1),(7305250055,86281760338286468,1),(7470587255,4041015346005593,1),(7562441255,69832497645673718,0),(7605306455,107824317640302218,0),(7703284055,41223550920189593,1)], checkPathQM_sound (by decide +kernel)⟩
private def q340_8 : { xs : List Point // Path 147926426347074375 (7703284055,41223550920189593,1) xs } := ⟨[(7807385255,41609631561135593,1),(7929857255,146482497971948093,1),(7972722455,100863729161708468,0),(8052329255,523597968156218,0),(8144183255,79178247776265593,1),(8229913655,71551298960654468,1),(8260531655,65611596792254468,1),(8309520455,138432345376838468,1),(8529970055,125251775033773343,1),(8695307255,23716278778830593,0)], checkPathQM_sound (by decide +kernel)⟩
private def q340_9 : { xs : List Point // Path 147926426347074375 (8695307255,23716278778830593,0) xs } := ⟨[(8848397255,109786275512801843,0),(9485251655,46697357699755718,0),(9515869655,21462904268693843,1),(9521993255,36997081595987468,1),(9577105655,73899337474100093,1)], checkPathQM_sound (by decide +kernel)⟩
private def q340_10 : { xs : List Point // Path 147926426347074375 (9577105655,73899337474100093,1) xs } := ⟨[(9736319255,40440252696731843,1),(9797555255,9266097097269968,1),(9877162055,127599813547218968,1),(10005757655,100080430938250718,0),(10097611655,30808654399285718,0),(10140476855,55937306885472968,0),(10164971255,8737092372896843,0),(10336432055,128546453580307718,1),(10367050055,90448832640804593,1),(10379297255,63632933507406218,1),(10609137000,1,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb340 : Orbit := (147926426347074375,1,q340_0.1 ++ (q340_1.1 ++ (q340_2.1 ++ (q340_3.1 ++ (q340_4.1 ++ (q340_5.1 ++ (q340_6.1 ++ (q340_7.1 ++ (q340_8.1 ++ (q340_9.1 ++ (q340_10.1)))))))))))
private lemma orb340_ok : OrbitValid orb340 := ⟨by decide, by decide, Path.trans (q340_0.2) (Path.trans (q340_1.2) (Path.trans (q340_2.2) (Path.trans (q340_3.2) (Path.trans (q340_4.2) (Path.trans (q340_5.2) (Path.trans (q340_6.2) (Path.trans (q340_7.2) (Path.trans (q340_8.2) (Path.trans (q340_9.2) (q340_10.2)))))))))), by decide +kernel⟩
private def q341_0 : { xs : List Point // Path 147926426347074375 (0,1120097715036056,0) xs } := ⟨[(327407855,143730728337059833,1),(630526055,118371912391847083,0),(639916200,107721046225467431,1),(899964455,62958203474530333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_1 : { xs : List Point // Path 147926426347074375 (899964455,62958203474530333,0) xs } := ⟨[(1582950600,15677936498398931,0),(1683990000,48080867983948556,1),(1818709200,140593585413706181,1),(1842998855,16936648610996083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_2 : { xs : List Point // Path 147926426347074375 (1842998855,16936648610996083,1) xs } := ⟨[(2088147600,29766167579072681,0),(2112437255,109449366040753708,0),(2348195855,23980764151332958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_3 : { xs : List Point // Path 147926426347074375 (2348195855,23980764151332958,1) xs } := ⟨[(3165901200,30235775281761806,0),(3291230255,125885635634873083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_4 : { xs : List Point // Path 147926426347074375 (3291230255,125885635634873083,0) xs } := ⟨[(3695387855,42765072258897958,1),(3796427255,132929751175209958,0),(3974216400,141532800819084431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_5 : { xs : List Point // Path 147926426347074375 (3974216400,141532800819084431,0) xs } := ⟨[(4436343455,112267012256888458,0),(4681492200,72500468523783056,1),(4782531600,104903400009332681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_6 : { xs : List Point // Path 147926426347074375 (4782531600,104903400009332681,1) xs } := ⟨[(5413057655,96300350365458208,0),(5624526600,128383785143788931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_7 : { xs : List Point // Path 147926426347074375 (5624526600,128383785143788931,1) xs } := ⟨[(6120333455,135747397391344708,0),(6264442800,87058307307145931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_8 : { xs : List Point // Path 147926426347074375 (6264442800,87058307307145931,1) xs } := ⟨[(7072758000,50428906497394181,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_9 : { xs : List Point // Path 147926426347074375 (7072758000,50428906497394181,0) xs } := ⟨[(7332806255,34312133610493708,0),(7400165855,94421919554701708,1),(7847393400,101616146090508806,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_10 : { xs : List Point // Path 147926426347074375 (7847393400,101616146090508806,0) xs } := ⟨[(8309520455,18345471719063458,1),(8343200255,48400364691167458,0),(8419950000,87997522712524181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_11 : { xs : List Point // Path 147926426347074375 (8419950000,87997522712524181,1) xs } := ⟨[(9050476055,87847411717053958,0),(9127225800,18965190417222806,0)], checkPathQM_sound (by decide +kernel)⟩
private def q341_12 : { xs : List Point // Path 147926426347074375 (9127225800,18965190417222806,0) xs } := ⟨[(9666102600,93163207442104556,0),(9791431655,9422925367970083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q341_13 : { xs : List Point // Path 147926426347074375 (9791431655,9422925367970083,1) xs } := ⟨[(10238659200,79544584064119931,0),(10609137000,1120097715036056,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb341 : Orbit := (147926426347074375,1120097715036056,q341_0.1 ++ (q341_1.1 ++ (q341_2.1 ++ (q341_3.1 ++ (q341_4.1 ++ (q341_5.1 ++ (q341_6.1 ++ (q341_7.1 ++ (q341_8.1 ++ (q341_9.1 ++ (q341_10.1 ++ (q341_11.1 ++ (q341_12.1 ++ (q341_13.1))))))))))))))
private lemma orb341_ok : OrbitValid orb341 := ⟨by decide, by decide, Path.trans (q341_0.2) (Path.trans (q341_1.2) (Path.trans (q341_2.2) (Path.trans (q341_3.2) (Path.trans (q341_4.2) (Path.trans (q341_5.2) (Path.trans (q341_6.2) (Path.trans (q341_7.2) (Path.trans (q341_8.2) (Path.trans (q341_9.2) (Path.trans (q341_10.2) (Path.trans (q341_11.2) (Path.trans (q341_12.2) (q341_13.2))))))))))))), by decide +kernel⟩
private def q342_0 : { xs : List Point // Path 147926426347074375 (0,4290413747419556,0) xs } := ⟨[(857099255,142060187102197333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_1 : { xs : List Point // Path 147926426347074375 (857099255,142060187102197333,1) xs } := ⟨[(1919748600,28240406584564931,0)], checkPathQM_sound (by decide +kernel)⟩
private def q342_2 : { xs : List Point // Path 147926426347074375 (1919748600,28240406584564931,0) xs } := ⟨[(3165901200,33406091314145306,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_3 : { xs : List Point // Path 147926426347074375 (3165901200,33406091314145306,1) xs } := ⟨[(3214685255,27006299943361708,1),(3753562055,64105308455802583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_4 : { xs : List Point // Path 147926426347074375 (3753562055,64105308455802583,1) xs } := ⟨[(4393478255,43442569537481083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_5 : { xs : List Point // Path 147926426347074375 (4393478255,43442569537481083,1) xs } := ⟨[(5624526600,131554101176172431,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_6 : { xs : List Point // Path 147926426347074375 (5624526600,131554101176172431,1) xs } := ⟨[(6500201400,67217845907762306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q342_7 : { xs : List Point // Path 147926426347074375 (6500201400,67217845907762306,0) xs } := ⟨[(7072758000,53599222529777681,0),(7357300655,25597476835294333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q342_8 : { xs : List Point // Path 147926426347074375 (7357300655,25597476835294333,0) xs } := ⟨[(8030896655,34989630889076833,0),(8251551000,86471761718016431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q342_9 : { xs : List Point // Path 147926426347074375 (8251551000,86471761718016431,0) xs } := ⟨[(9497703600,91637446447596806,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_10 : { xs : List Point // Path 147926426347074375 (9497703600,91637446447596806,1) xs } := ⟨[(9512807855,26067084537983458,1),(9546487655,56121977510087458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q342_11 : { xs : List Point // Path 147926426347074375 (9546487655,56121977510087458,1) xs } := ⟨[(10609137000,4290413747419556,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb342 : Orbit := (147926426347074375,4290413747419556,q342_0.1 ++ (q342_1.1 ++ (q342_2.1 ++ (q342_3.1 ++ (q342_4.1 ++ (q342_5.1 ++ (q342_6.1 ++ (q342_7.1 ++ (q342_8.1 ++ (q342_9.1 ++ (q342_10.1 ++ (q342_11.1))))))))))))
private lemma orb342_ok : OrbitValid orb342 := ⟨by decide, by decide, Path.trans (q342_0.2) (Path.trans (q342_1.2) (Path.trans (q342_2.2) (Path.trans (q342_3.2) (Path.trans (q342_4.2) (Path.trans (q342_5.2) (Path.trans (q342_6.2) (Path.trans (q342_7.2) (Path.trans (q342_8.2) (Path.trans (q342_9.2) (Path.trans (q342_10.2) (q342_11.2))))))))))), by decide +kernel⟩
private def q343_0 : { xs : List Point // Path 147926426347074375 (0,5050881991708643,0) xs } := ⟨[(238615655,87354927475535674,0),(373334855,121636289771841799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_1 : { xs : List Point // Path 147926426347074375 (373334855,121636289771841799,0) xs } := ⟨[(1787886455,111774528015370174,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_2 : { xs : List Point // Path 147926426347074375 (1787886455,111774528015370174,1) xs } := ⟨[(1818709200,43089105909527768,1),(1852389000,134193000231218018,1),(2391265800,112591045907518268,1),(2458625400,146872408203824393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_3 : { xs : List Point // Path 147926426347074375 (2458625400,146872408203824393,1) xs } := ⟨[(2831960255,44620626530825299,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_4 : { xs : List Point // Path 147926426347074375 (2831960255,44620626530825299,0) xs } := ⟨[(3805817400,92867522394575018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_5 : { xs : List Point // Path 147926426347074375 (3805817400,92867522394575018,0) xs } := ⟨[(4886428055,12687302747964799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_6 : { xs : List Point // Path 147926426347074375 (4886428055,12687302747964799,1) xs } := ⟨[(6368339255,93929435313183424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_7 : { xs : List Point // Path 147926426347074375 (6368339255,93929435313183424,0) xs } := ⟨[(7982112600,147342015906513518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_8 : { xs : List Point // Path 147926426347074375 (7982112600,147342015906513518,1) xs } := ⟨[(8288087855,27714749234016799,0),(8422807055,61996111530322924,1),(8891467200,92397914691885893,0),(8925147000,35575382666501768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q343_9 : { xs : List Point // Path 147926426347074375 (8925147000,35575382666501768,0) xs } := ⟨[(9736319255,63404934638390299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q343_10 : { xs : List Point // Path 147926426347074375 (9736319255,63404934638390299,1) xs } := ⟨[(10609137000,5050881991708643,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb343 : Orbit := (147926426347074375,5050881991708643,q343_0.1 ++ (q343_1.1 ++ (q343_2.1 ++ (q343_3.1 ++ (q343_4.1 ++ (q343_5.1 ++ (q343_6.1 ++ (q343_7.1 ++ (q343_8.1 ++ (q343_9.1 ++ (q343_10.1)))))))))))
private lemma orb343_ok : OrbitValid orb343 := ⟨by decide, by decide, Path.trans (q343_0.2) (Path.trans (q343_1.2) (Path.trans (q343_2.2) (Path.trans (q343_3.2) (Path.trans (q343_4.2) (Path.trans (q343_5.2) (Path.trans (q343_6.2) (Path.trans (q343_7.2) (Path.trans (q343_8.2) (Path.trans (q343_9.2) (q343_10.2)))))))))), by decide +kernel⟩
private def q344_0 : { xs : List Point // Path 147926426347074375 (0,6420725804295893,0) xs } := ⟨[(303118200,86723642964136268,1),(587660855,64307026905216049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q344_1 : { xs : List Point // Path 147926426347074375 (587660855,64307026905216049,1) xs } := ⟨[(1279832400,66060904045814768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q344_2 : { xs : List Point // Path 147926426347074375 (1279832400,66060904045814768,1) xs } := ⟨[(2069572055,145549159470434674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q344_3 : { xs : List Point // Path 147926426347074375 (2069572055,145549159470434674,1) xs } := ⟨[(2391265800,113960889720105518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_4 : { xs : List Point // Path 147926426347074375 (2391265800,113960889720105518,0) xs } := ⟨[(3248365055,112676620282195924,0),(3315724655,55854088256811799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_5 : { xs : List Point // Path 147926426347074375 (3315724655,55854088256811799,0) xs } := ⟨[(5826605400,87193250666825393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_6 : { xs : List Point // Path 147926426347074375 (5826605400,87193250666825393,0) xs } := ⟨[(5875389455,115494266498330674,0),(6784744055,14059002717479674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q344_7 : { xs : List Point // Path 147926426347074375 (6784744055,14059002717479674,1) xs } := ⟨[(7106437800,146833428908344268,1),(7390980455,94361919877320049,0),(7510595400,56668749992032268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q344_8 : { xs : List Point // Path 147926426347074375 (7510595400,56668749992032268,1) xs } := ⟨[(9243369455,84969765823537549,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_9 : { xs : List Point // Path 147926426347074375 (9243369455,84969765823537549,0) xs } := ⟨[(9464023800,15343272155389268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q344_10 : { xs : List Point // Path 147926426347074375 (9464023800,15343272155389268,0) xs } := ⟨[(10609137000,6420725804295893,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb344 : Orbit := (147926426347074375,6420725804295893,q344_0.1 ++ (q344_1.1 ++ (q344_2.1 ++ (q344_3.1 ++ (q344_4.1 ++ (q344_5.1 ++ (q344_6.1 ++ (q344_7.1 ++ (q344_8.1 ++ (q344_9.1 ++ (q344_10.1)))))))))))
private lemma orb344_ok : OrbitValid orb344 := ⟨by decide, by decide, Path.trans (q344_0.2) (Path.trans (q344_1.2) (Path.trans (q344_2.2) (Path.trans (q344_3.2) (Path.trans (q344_4.2) (Path.trans (q344_5.2) (Path.trans (q344_6.2) (Path.trans (q344_7.2) (Path.trans (q344_8.2) (Path.trans (q344_9.2) (q344_10.2)))))))))), by decide +kernel⟩
private def q345_0 : { xs : List Point // Path 147926426347074375 (0,7018964431028306,0) xs } := ⟨[(700947455,81258054623985208,1),(970385855,25844345706668458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_1 : { xs : List Point // Path 147926426347074375 (970385855,25844345706668458,1) xs } := ⟨[(1178793000,39891503619267056,0),(1212472800,100001289563475056,0),(1745021255,125401178676762958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_2 : { xs : List Point // Path 147926426347074375 (1745021255,125401178676762958,1) xs } := ⟨[(2250218255,132445294217099833,1),(2418617255,134793332730545458,0),(2458625400,105166974293055431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_3 : { xs : List Point // Path 147926426347074375 (2458625400,105166974293055431,0) xs } := ⟨[(3429011255,955137464144833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_4 : { xs : List Point // Path 147926426347074375 (3429011255,955137464144833,1) xs } := ⟨[(3974216400,147431667535076681,0),(4102607255,10347291517927333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_5 : { xs : List Point // Path 147926426347074375 (4102607255,10347291517927333,0) xs } := ⟨[(5079321455,142307055973571458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_6 : { xs : List Point // Path 147926426347074375 (5079321455,142307055973571458,1) xs } := ⟨[(5281400255,26783561112046708,0),(5388768000,9367002944473931,0),(5557167000,14063079971365181,0),(5691886200,106575797401122806,1),(5725566000,18759156998256431,0),(5786597255,33827676652383583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_7 : { xs : List Point // Path 147926426347074375 (5786597255,33827676652383583,0) xs } := ⟨[(6567561000,42239542132712681,1),(6830671055,77970800705161333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_8 : { xs : List Point // Path 147926426347074375 (6830671055,77970800705161333,1) xs } := ⟨[(6904359000,51631696186495181,1),(7032749855,110373732190710958,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_9 : { xs : List Point // Path 147926426347074375 (7032749855,110373732190710958,0) xs } := ⟨[(8150511600,56797380916075556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q345_10 : { xs : List Point // Path 147926426347074375 (8150511600,56797380916075556,0) xs } := ⟨[(8251551000,89200312401625181,0),(8413621655,11286506923305583,1),(8655708600,70885611996749306,1),(8958826800,20167980106323806,0),(8986178255,78440408407850458,0),(9093546000,112680697536081431,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_11 : { xs : List Point // Path 147926426347074375 (9093546000,112680697536081431,1) xs } := ⟨[(9261945000,117376774562972681,1),(9491375255,85484523948187333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_12 : { xs : List Point // Path 147926426347074375 (9491375255,85484523948187333,1) xs } := ⟨[(10164971255,94876678001969833,1),(10434409655,39462969084653083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q345_13 : { xs : List Point // Path 147926426347074375 (10434409655,39462969084653083,1) xs } := ⟨[(10609137000,7018964431028306,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb345 : Orbit := (147926426347074375,7018964431028306,q345_0.1 ++ (q345_1.1 ++ (q345_2.1 ++ (q345_3.1 ++ (q345_4.1 ++ (q345_5.1 ++ (q345_6.1 ++ (q345_7.1 ++ (q345_8.1 ++ (q345_9.1 ++ (q345_10.1 ++ (q345_11.1 ++ (q345_12.1 ++ (q345_13.1))))))))))))))
private lemma orb345_ok : OrbitValid orb345 := ⟨by decide, by decide, Path.trans (q345_0.2) (Path.trans (q345_1.2) (Path.trans (q345_2.2) (Path.trans (q345_3.2) (Path.trans (q345_4.2) (Path.trans (q345_5.2) (Path.trans (q345_6.2) (Path.trans (q345_7.2) (Path.trans (q345_8.2) (Path.trans (q345_9.2) (Path.trans (q345_10.2) (Path.trans (q345_11.2) (Path.trans (q345_12.2) (q345_13.2))))))))))))), by decide +kernel⟩
private def q346_0 : { xs : List Point // Path 147926426347074375 (0,7591960825627268,0) xs } := ⟨[(1313512200,10409607041762018,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_1 : { xs : List Point // Path 147926426347074375 (1313512200,10409607041762018,1) xs } := ⟨[(1748083055,1619038988536924,0),(2253280055,93192541012916299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_2 : { xs : List Point // Path 147926426347074375 (2253280055,93192541012916299,1) xs } := ⟨[(2489038655,116203318444683424,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_3 : { xs : List Point // Path 147926426347074375 (2489038655,116203318444683424,1) xs } := ⟨[(3300620400,60188023526809268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_4 : { xs : List Point // Path 147926426347074375 (3300620400,60188023526809268,1) xs } := ⟨[(4445733600,51265477175715893,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_5 : { xs : List Point // Path 147926426347074375 (4445733600,51265477175715893,0) xs } := ⟨[(5051970000,63944885148322268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_6 : { xs : List Point // Path 147926426347074375 (5051970000,63944885148322268,0) xs } := ⟨[(6901092455,18524916285345424,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_7 : { xs : List Point // Path 147926426347074375 (6901092455,18524916285345424,1) xs } := ⟨[(7002131855,7254331420806424,1),(7207477200,125463494200597643,1),(7810447055,65016078851568799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q346_8 : { xs : List Point // Path 147926426347074375 (7810447055,65016078851568799,1) xs } := ⟨[(8083152000,127341925011354143,0),(8180924855,122308218579642049,1),(8588349000,14636076365964143,1),(8820841055,100236656553253174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_9 : { xs : List Point // Path 147926426347074375 (8820841055,100236656553253174,0) xs } := ⟨[(8925147000,38116461500420393,0),(9494437055,123717041687709424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q346_10 : { xs : List Point // Path 147926426347074375 (9494437055,123717041687709424,0) xs } := ⟨[(10609137000,7591960825627268,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb346 : Orbit := (147926426347074375,7591960825627268,q346_0.1 ++ (q346_1.1 ++ (q346_2.1 ++ (q346_3.1 ++ (q346_4.1 ++ (q346_5.1 ++ (q346_6.1 ++ (q346_7.1 ++ (q346_8.1 ++ (q346_9.1 ++ (q346_10.1)))))))))))
private lemma orb346_ok : OrbitValid orb346 := ⟨by decide, by decide, Path.trans (q346_0.2) (Path.trans (q346_1.2) (Path.trans (q346_2.2) (Path.trans (q346_3.2) (Path.trans (q346_4.2) (Path.trans (q346_5.2) (Path.trans (q346_6.2) (Path.trans (q346_7.2) (Path.trans (q346_8.2) (Path.trans (q346_9.2) (q346_10.2)))))))))), by decide +kernel⟩
private def q347_0 : { xs : List Point // Path 147926426347074375 (0,9186399626457143,0) xs } := ⟨[(606236400,21865807599063518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_1 : { xs : List Point // Path 147926426347074375 (606236400,21865807599063518,0) xs } := ⟨[(1221453455,254763646732549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_2 : { xs : List Point // Path 147926426347074375 (1221453455,254763646732549,1) xs } := ⟨[(1751349600,12943261247970143,0),(1953428400,115787348136888518,1),(2054467800,93246178407810518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_3 : { xs : List Point // Path 147926426347074375 (2054467800,93246178407810518,1) xs } := ⟨[(2391265800,116726563542266768,0),(2433926255,12934171619338924,1),(2939123255,104507673643718299,0),(3064861800,15760907464104893,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_4 : { xs : List Point // Path 147926426347074375 (3064861800,15760907464104893,0) xs } := ⟨[(3680078855,71165526752790424,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_5 : { xs : List Point // Path 147926426347074375 (3680078855,71165526752790424,1) xs } := ⟨[(4142615400,120483425163779768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_6 : { xs : List Point // Path 147926426347074375 (4142615400,120483425163779768,0) xs } := ⟨[(5599827455,4950840673623799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_7 : { xs : List Point // Path 147926426347074375 (5599827455,4950840673623799,1) xs } := ⟨[(5667187055,96054734995314049,1),(6340783055,119535120129770299,1),(6475502255,5890056079002049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_8 : { xs : List Point // Path 147926426347074375 (6475502255,5890056079002049,1) xs } := ⟨[(6803319600,69296185570665143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_9 : { xs : List Point // Path 147926426347074375 (6803319600,69296185570665143,0) xs } := ⟨[(7687975055,18569464051608424,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_10 : { xs : List Point // Path 147926426347074375 (7687975055,18569464051608424,1) xs } := ⟨[(8824107600,62252070030328268,1)], checkPathQM_sound (by decide +kernel)⟩
private def q347_11 : { xs : List Point // Path 147926426347074375 (8824107600,62252070030328268,1) xs } := ⟨[(9136206455,54259649455981924,0)], checkPathQM_sound (by decide +kernel)⟩
private def q347_12 : { xs : List Point // Path 147926426347074375 (9136206455,54259649455981924,0) xs } := ⟨[(10609137000,9186399626457143,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb347 : Orbit := (147926426347074375,9186399626457143,q347_0.1 ++ (q347_1.1 ++ (q347_2.1 ++ (q347_3.1 ++ (q347_4.1 ++ (q347_5.1 ++ (q347_6.1 ++ (q347_7.1 ++ (q347_8.1 ++ (q347_9.1 ++ (q347_10.1 ++ (q347_11.1 ++ (q347_12.1)))))))))))))
private lemma orb347_ok : OrbitValid orb347 := ⟨by decide, by decide, Path.trans (q347_0.2) (Path.trans (q347_1.2) (Path.trans (q347_2.2) (Path.trans (q347_3.2) (Path.trans (q347_4.2) (Path.trans (q347_5.2) (Path.trans (q347_6.2) (Path.trans (q347_7.2) (Path.trans (q347_8.2) (Path.trans (q347_9.2) (Path.trans (q347_10.2) (Path.trans (q347_11.2) (q347_12.2)))))))))))), by decide +kernel⟩
private def q348_0 : { xs : List Point // Path 147926426347074375 (0,12304743264867143,0) xs } := ⟨[(2391265800,119844907180676768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_1 : { xs : List Point // Path 147926426347074375 (2391265800,119844907180676768,1) xs } := ⟨[(2694384000,52221397993442768,0),(3037100855,28093405247252299,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_2 : { xs : List Point // Path 147926426347074375 (3037100855,28093405247252299,0) xs } := ⟨[(3469019400,76640998533277268,1),(3609657455,62844375246247549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_3 : { xs : List Point // Path 147926426347074375 (3609657455,62844375246247549,1) xs } := ⟨[(4142615400,123601768802189768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_4 : { xs : List Point // Path 147926426347074375 (4142615400,123601768802189768,0) xs } := ⟨[(4956849455,109805145515160049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_5 : { xs : List Point // Path 147926426347074375 (4956849455,109805145515160049,1) xs } := ⟨[(5697805055,76462998624232174,1),(5866204055,8369881734309049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_6 : { xs : List Point // Path 147926426347074375 (5866204055,8369881734309049,1) xs } := ⟨[(7780033800,51751790290753643,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_7 : { xs : List Point // Path 147926426347074375 (7780033800,51751790290753643,1) xs } := ⟨[(8425868855,68010059975827924,0)], checkPathQM_sound (by decide +kernel)⟩
private def q348_8 : { xs : List Point // Path 147926426347074375 (8425868855,68010059975827924,0) xs } := ⟨[(9234184055,125771807406590299,0),(9464023800,21227289615960518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q348_9 : { xs : List Point // Path 147926426347074375 (9464023800,21227289615960518,1) xs } := ⟨[(10609137000,12304743264867143,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb348 : Orbit := (147926426347074375,12304743264867143,q348_0.1 ++ (q348_1.1 ++ (q348_2.1 ++ (q348_3.1 ++ (q348_4.1 ++ (q348_5.1 ++ (q348_6.1 ++ (q348_7.1 ++ (q348_8.1 ++ (q348_9.1))))))))))
private lemma orb348_ok : OrbitValid orb348 := ⟨by decide, by decide, Path.trans (q348_0.2) (Path.trans (q348_1.2) (Path.trans (q348_2.2) (Path.trans (q348_3.2) (Path.trans (q348_4.2) (Path.trans (q348_5.2) (Path.trans (q348_6.2) (Path.trans (q348_7.2) (Path.trans (q348_8.2) (q348_9.2))))))))), by decide +kernel⟩
private def q349_0 : { xs : List Point // Path 147926426347074375 (0,12889432697069018,0) xs } := ⟨[(57969455,75856035308898799,0),(101039400,138274689315065393,1),(159008855,64585450444359799,0),(731565455,99336420443355049,0),(740955600,94131565262287643,0),(798925055,42513888417970924,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_1 : { xs : List Point // Path 147926426347074375 (798925055,42513888417970924,0) xs } := ⟨[(2121827400,131230573774728518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_2 : { xs : List Point // Path 147926426347074375 (2121827400,131230573774728518,0) xs } := ⟨[(2314516055,21381541796960299,1),(2424945600,63607064587494518,1),(2492305200,97888426883800643,0),(3132221400,53745302831022893,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_3 : { xs : List Point // Path 147926426347074375 (3132221400,53745302831022893,0) xs } := ⟨[(3392269655,147706013820334924,1),(3661708055,68342312065872799,0),(4075255800,89905095938085518,1),(4133225255,114363866929407049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q349_4 : { xs : List Point // Path 147926426347074375 (4133225255,114363866929407049,1) xs } := ⟨[(4234264655,103093282064868049,1),(4267944455,718802878638799,1),(4748851800,136865866206998018,1),(4773141455,92292304903018174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_5 : { xs : List Point // Path 147926426347074375 (4773141455,92292304903018174,0) xs } := ⟨[(6601240800,118081558099433018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_6 : { xs : List Point // Path 147926426347074375 (6601240800,118081558099433018,0) xs } := ⟨[(6793929455,14807033959312549,0),(6894968855,3536449094773549,0),(6928648655,49088396255618674,0),(7173797400,39657071750349143,1),(7241157000,73938434046655268,0),(7366486055,49558003958307799,1),(7501205255,83839366254613924,1),(7602244655,72568781390074924,0),(7611634800,40596287155727393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q349_7 : { xs : List Point // Path 147926426347074375 (7611634800,40596287155727393,1) xs } := ⟨[(8217871200,53275695128333768,0),(8622028800,111037442559096143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_8 : { xs : List Point // Path 147926426347074375 (8622028800,111037442559096143,0) xs } := ⟨[(9387274055,119999159361676549,1),(9565063200,147197235666158768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q349_9 : { xs : List Point // Path 147926426347074375 (9565063200,147197235666158768,0) xs } := ⟨[(9901861200,22751194453540643,1),(10373378400,114794304180609143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q349_10 : { xs : List Point // Path 147926426347074375 (10373378400,114794304180609143,1) xs } := ⟨[(10609137000,12889432697069018,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb349 : Orbit := (147926426347074375,12889432697069018,q349_0.1 ++ (q349_1.1 ++ (q349_2.1 ++ (q349_3.1 ++ (q349_4.1 ++ (q349_5.1 ++ (q349_6.1 ++ (q349_7.1 ++ (q349_8.1 ++ (q349_9.1 ++ (q349_10.1)))))))))))
private lemma orb349_ok : OrbitValid orb349 := ⟨by decide, by decide, Path.trans (q349_0.2) (Path.trans (q349_1.2) (Path.trans (q349_2.2) (Path.trans (q349_3.2) (Path.trans (q349_4.2) (Path.trans (q349_5.2) (Path.trans (q349_6.2) (Path.trans (q349_7.2) (Path.trans (q349_8.2) (Path.trans (q349_9.2) (q349_10.2)))))))))), by decide +kernel⟩
private def q350_0 : { xs : List Point // Path 147926426347074375 (0,13854634299434018,0) xs } := ⟨[(94711055,79256514800307799,0),(538876800,140179106322808643,1)], checkPathQM_sound (by decide +kernel)⟩
private def q350_1 : { xs : List Point // Path 147926426347074375 (538876800,140179106322808643,1) xs } := ⟨[(1138784855,12102613315762924,1),(1313512200,16672280515568768,0),(1340863655,137487869933759299,0),(1380871800,50953642811874893,1)], checkPathQM_sound (by decide +kernel)⟩
private def q350_2 : { xs : List Point // Path 147926426347074375 (1380871800,50953642811874893,1) xs } := ⟨[(1778701055,137957477636448424,1),(2054467800,97914413080787393,1),(2081819255,104145723042831424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_3 : { xs : List Point // Path 147926426347074375 (2081819255,104145723042831424,0) xs } := ⟨[(2593344600,76312458757087643,1),(3125893055,36991821558286549,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_4 : { xs : List Point // Path 147926426347074375 (3125893055,36991821558286549,0) xs } := ⟨[(3401659800,43909527271538018,0),(4075255800,90870297540450518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_5 : { xs : List Point // Path 147926426347074375 (4075255800,90870297540450518,0) xs } := ⟨[(4344694200,80069320378600643,1),(4412053800,114350682674906768,0),(4742523455,4588890072736924,0),(4984610400,35926196325822893,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_6 : { xs : List Point // Path 147926426347074375 (4984610400,35926196325822893,0) xs } := ⟨[(5315080055,39339860071732174,0),(5759245800,60345796865657393,0),(5820277055,130913362096111549,0),(5887636655,74090830070727424,0),(5954996255,17268298045343299,0),(5988676055,62820245206188424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_7 : { xs : List Point // Path 147926426347074375 (5988676055,62820245206188424,0) xs } := ⟨[(6662272055,86300630340644674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_8 : { xs : List Point // Path 147926426347074375 (6662272055,86300630340644674,0) xs } := ⟨[(7167469055,29947706017949674,1),(7510595400,64102658487170393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q350_9 : { xs : List Point // Path 147926426347074375 (7510595400,64102658487170393,1) xs } := ⟨[(7841065055,53428091152405924,1),(8453629800,100262451594233018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_10 : { xs : List Point // Path 147926426347074375 (8453629800,100262451594233018,0) xs } := ⟨[(8790427800,123742836728689268,0),(9127225800,147223221863145518,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_11 : { xs : List Point // Path 147926426347074375 (9127225800,147223221863145518,0) xs } := ⟨[(9794493455,32765352234084424,1),(9834501600,137361460106673893,0)], checkPathQM_sound (by decide +kernel)⟩
private def q350_12 : { xs : List Point // Path 147926426347074375 (9834501600,137361460106673893,0) xs } := ⟨[(10535449055,147349631690230924,1),(10609137000,13854634299434018,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb350 : Orbit := (147926426347074375,13854634299434018,q350_0.1 ++ (q350_1.1 ++ (q350_2.1 ++ (q350_3.1 ++ (q350_4.1 ++ (q350_5.1 ++ (q350_6.1 ++ (q350_7.1 ++ (q350_8.1 ++ (q350_9.1 ++ (q350_10.1 ++ (q350_11.1 ++ (q350_12.1)))))))))))))
private lemma orb350_ok : OrbitValid orb350 := ⟨by decide, by decide, Path.trans (q350_0.2) (Path.trans (q350_1.2) (Path.trans (q350_2.2) (Path.trans (q350_3.2) (Path.trans (q350_4.2) (Path.trans (q350_5.2) (Path.trans (q350_6.2) (Path.trans (q350_7.2) (Path.trans (q350_8.2) (Path.trans (q350_9.2) (Path.trans (q350_10.2) (Path.trans (q350_11.2) (q350_12.2)))))))))))), by decide +kernel⟩
private def q351_0 : { xs : List Point // Path 147926426347074375 (0,14434311356890181,0) xs } := ⟨[(88587455,43392453300435208,1),(404157600,144046037299088681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q351_1 : { xs : List Point // Path 147926426347074375 (404157600,144046037299088681,1) xs } := ⟨[(1098981455,57480684381108958,0),(1111433400,75013705003787306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q351_2 : { xs : List Point // Path 147926426347074375 (1111433400,75013705003787306,0) xs } := ⟨[(1582950600,28992150140253056,1),(2054467800,130897021623793181,0)], checkPathQM_sound (by decide +kernel)⟩
private def q351_3 : { xs : List Point // Path 147926426347074375 (2054467800,130897021623793181,0) xs } := ⟨[(2862783000,94267620814041431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q351_4 : { xs : List Point // Path 147926426347074375 (2862783000,94267620814041431,0) xs } := ⟨[(3490247255,120408116541451708,1),(3570058800,25235288518740056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q351_5 : { xs : List Point // Path 147926426347074375 (3570058800,25235288518740056,0) xs } := ⟨[(4466961455,104441454650021458,0)], checkPathQM_sound (by decide +kernel)⟩
private def q351_6 : { xs : List Point // Path 147926426347074375 (4466961455,104441454650021458,0) xs } := ⟨[(4917250800,62803904733870056,1),(4938478655,81430677218254333,0),(5409995855,58419899786487208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q351_7 : { xs : List Point // Path 147926426347074375 (5409995855,58419899786487208,0) xs } := ⟨[(6117271655,97866946812373708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q351_8 : { xs : List Point // Path 147926426347074375 (6117271655,97866946812373708,0) xs } := ⟨[(8003340455,5823837085305208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q351_9 : { xs : List Point // Path 147926426347074375 (8003340455,5823837085305208,1) xs } := ⟨[(9013734455,19912068165978958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q351_10 : { xs : List Point // Path 147926426347074375 (9013734455,19912068165978958,1) xs } := ⟨[(9127225800,32279404059076931,0),(9721010255,59359115191865458,0),(9969220800,55759789193533181,0)], checkPathQM_sound (by decide +kernel)⟩
private def q351_11 : { xs : List Point // Path 147926426347074375 (9969220800,55759789193533181,0) xs } := ⟨[(10609137000,14434311356890181,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb351 : Orbit := (147926426347074375,14434311356890181,q351_0.1 ++ (q351_1.1 ++ (q351_2.1 ++ (q351_3.1 ++ (q351_4.1 ++ (q351_5.1 ++ (q351_6.1 ++ (q351_7.1 ++ (q351_8.1 ++ (q351_9.1 ++ (q351_10.1 ++ (q351_11.1))))))))))))
private lemma orb351_ok : OrbitValid orb351 := ⟨by decide, by decide, Path.trans (q351_0.2) (Path.trans (q351_1.2) (Path.trans (q351_2.2) (Path.trans (q351_3.2) (Path.trans (q351_4.2) (Path.trans (q351_5.2) (Path.trans (q351_6.2) (Path.trans (q351_7.2) (Path.trans (q351_8.2) (Path.trans (q351_9.2) (Path.trans (q351_10.2) (q351_11.2))))))))))), by decide +kernel⟩
private def q352_0 : { xs : List Point // Path 147926426347074375 (0,15380951389978931,0) xs } := ⟨[(42660455,99355584668328958,0),(547857455,106399700208665833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q352_1 : { xs : List Point // Path 147926426347074375 (547857455,106399700208665833,0) xs } := ⟨[(2265527255,12008551968151708,0)], checkPathQM_sound (by decide +kernel)⟩
private def q352_2 : { xs : List Point // Path 147926426347074375 (2265527255,12008551968151708,0) xs } := ⟨[(2391265800,141235815710664431,0),(2694384000,90518183820238931,0),(2761743600,62811329361580556,1),(3165901200,44496628956704681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q352_3 : { xs : List Point // Path 147926426347074375 (3165901200,44496628956704681,1) xs } := ⟨[(3882157655,123305577505474333,0),(3949517255,35488937102607958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q352_4 : { xs : List Point // Path 147926426347074375 (3949517255,35488937102607958,1) xs } := ⟨[(4218955655,128001654532365583,1),(4614132600,114468176657384306,1),(4917250800,63750544766958806,1)], checkPathQM_sound (by decide +kernel)⟩
private def q352_5 : { xs : List Point // Path 147926426347074375 (4917250800,63750544766958806,1) xs } := ⟨[(5927644800,91927006928306306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q352_6 : { xs : List Point // Path 147926426347074375 (5927644800,91927006928306306,0) xs } := ⟨[(6845980055,105460484803287583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q352_7 : { xs : List Point // Path 147926426347074375 (6845980055,105460484803287583,0) xs } := ⟨[(7115418455,50046775885970833,0),(7317497255,82449707371520458,1),(7755334655,29384036967649333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q352_8 : { xs : List Point // Path 147926426347074375 (7755334655,29384036967649333,1) xs } := ⟨[(9261945000,125738761521923306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q352_9 : { xs : List Point // Path 147926426347074375 (9261945000,125738761521923306,0) xs } := ⟨[(9834501600,112120138143938681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q352_10 : { xs : List Point // Path 147926426347074375 (9834501600,112120138143938681,1) xs } := ⟨[(10609137000,15380951389978931,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb352 : Orbit := (147926426347074375,15380951389978931,q352_0.1 ++ (q352_1.1 ++ (q352_2.1 ++ (q352_3.1 ++ (q352_4.1 ++ (q352_5.1 ++ (q352_6.1 ++ (q352_7.1 ++ (q352_8.1 ++ (q352_9.1 ++ (q352_10.1)))))))))))
private lemma orb352_ok : OrbitValid orb352 := ⟨by decide, by decide, Path.trans (q352_0.2) (Path.trans (q352_1.2) (Path.trans (q352_2.2) (Path.trans (q352_3.2) (Path.trans (q352_4.2) (Path.trans (q352_5.2) (Path.trans (q352_6.2) (Path.trans (q352_7.2) (Path.trans (q352_8.2) (Path.trans (q352_9.2) (q352_10.2)))))))))), by decide +kernel⟩
private def q353_0 : { xs : List Point // Path 147926426347074375 (0,16307173696863806,0) xs } := ⟨[(2222866800,137465960990658056,1)], checkPathQM_sound (by decide +kernel)⟩
private def q353_1 : { xs : List Point // Path 147926426347074375 (2222866800,137465960990658056,1) xs } := ⟨[(2357586000,82052252073341306,0),(3233260800,17715996804931181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q353_2 : { xs : List Point // Path 147926426347074375 (3233260800,17715996804931181,1) xs } := ⟨[(3331033655,46798501262627083,0),(3465752855,19091646803968708,1),(3738457800,31804227885604931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q353_3 : { xs : List Point // Path 147926426347074375 (3738457800,31804227885604931,1) xs } := ⟨[(5486540855,47268108965316208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q353_4 : { xs : List Point // Path 147926426347074375 (5486540855,47268108965316208,1) xs } := ⟨[(5688619655,79671040450865833,1),(5759245800,88157152208299931,1),(5991737855,54312224505653083,1),(6163403400,69842451803424056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q353_5 : { xs : List Point // Path 147926426347074375 (6163403400,69842451803424056,0) xs } := ⟨[(7106437800,125725768423429931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q353_6 : { xs : List Point // Path 147926426347074375 (7106437800,125725768423429931,1) xs } := ⟨[(7675727855,77792609640109333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q353_7 : { xs : List Point // Path 147926426347074375 (7675727855,77792609640109333,0) xs } := ⟨[(8618762255,31771054776575083,0)], checkPathQM_sound (by decide +kernel)⟩
private def q353_8 : { xs : List Point // Path 147926426347074375 (8618762255,31771054776575083,0) xs } := ⟨[(9258678455,11108315858253583,1),(9528116855,103621033288011208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q353_9 : { xs : List Point // Path 147926426347074375 (9528116855,103621033288011208,1) xs } := ⟨[(10070260200,90035583019056431,1)], checkPathQM_sound (by decide +kernel)⟩
private def q353_10 : { xs : List Point // Path 147926426347074375 (10070260200,90035583019056431,1) xs } := ⟨[(10609137000,16307173696863806,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb353 : Orbit := (147926426347074375,16307173696863806,q353_0.1 ++ (q353_1.1 ++ (q353_2.1 ++ (q353_3.1 ++ (q353_4.1 ++ (q353_5.1 ++ (q353_6.1 ++ (q353_7.1 ++ (q353_8.1 ++ (q353_9.1 ++ (q353_10.1)))))))))))
private lemma orb353_ok : OrbitValid orb353 := ⟨by decide, by decide, Path.trans (q353_0.2) (Path.trans (q353_1.2) (Path.trans (q353_2.2) (Path.trans (q353_3.2) (Path.trans (q353_4.2) (Path.trans (q353_5.2) (Path.trans (q353_6.2) (Path.trans (q353_7.2) (Path.trans (q353_8.2) (Path.trans (q353_9.2) (q353_10.2)))))))))), by decide +kernel⟩
private def q354_0 : { xs : List Point // Path 147926426347074375 (0,22365669908631806,0) xs } := ⟨[(140638055,135611897935628083,0),(269438400,59464678421072681,1)], checkPathQM_sound (by decide +kernel)⟩
private def q354_1 : { xs : List Point // Path 147926426347074375 (269438400,59464678421072681,1) xs } := ⟨[(2694384000,97502902338891806,0)], checkPathQM_sound (by decide +kernel)⟩
private def q354_2 : { xs : List Point // Path 147926426347074375 (2694384000,97502902338891806,0) xs } := ⟨[(3098541600,79188201934015931,1),(3239179655,90059950774782958,0),(3266940600,83884278960907181,0),(3508618055,34646241857466208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q354_3 : { xs : List Point // Path 147926426347074375 (3508618055,34646241857466208,0) xs } := ⟨[(6135642455,12105072128388208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q354_4 : { xs : List Point // Path 147926426347074375 (6135642455,12105072128388208,1) xs } := ⟨[(6775558655,139368759557141083,1),(7005398400,99381333149648306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q354_5 : { xs : List Point // Path 147926426347074375 (7005398400,99381333149648306,0) xs } := ⟨[(8964745655,21966833884859833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q354_6 : { xs : List Point // Path 147926426347074375 (8964745655,21966833884859833,0) xs } := ⟨[(8998425455,52021726856963833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q354_7 : { xs : List Point // Path 147926426347074375 (8998425455,52021726856963833,0) xs } := ⟨[(10541777400,50072524367290181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q354_8 : { xs : List Point // Path 147926426347074375 (10541777400,50072524367290181,1) xs } := ⟨[(10609137000,22365669908631806,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb354 : Orbit := (147926426347074375,22365669908631806,q354_0.1 ++ (q354_1.1 ++ (q354_2.1 ++ (q354_3.1 ++ (q354_4.1 ++ (q354_5.1 ++ (q354_6.1 ++ (q354_7.1 ++ (q354_8.1)))))))))
private lemma orb354_ok : OrbitValid orb354 := ⟨by decide, by decide, Path.trans (q354_0.2) (Path.trans (q354_1.2) (Path.trans (q354_2.2) (Path.trans (q354_3.2) (Path.trans (q354_4.2) (Path.trans (q354_5.2) (Path.trans (q354_6.2) (Path.trans (q354_7.2) (q354_8.2)))))))), by decide +kernel⟩
private def q355_0 : { xs : List Point // Path 147926426347074375 (0,22483907855962643,0) xs } := ⟨[(180441455,95739188317617799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q355_1 : { xs : List Point // Path 147926426347074375 (180441455,95739188317617799,1) xs } := ⟨[(1785029400,117344663799165893,1)], checkPathQM_sound (by decide +kernel)⟩
private def q355_2 : { xs : List Point // Path 147926426347074375 (1785029400,117344663799165893,1) xs } := ⟨[(2133869855,75076449399296299,0),(2189187000,27179984882853893,0)], checkPathQM_sound (by decide +kernel)⟩
private def q355_3 : { xs : List Point // Path 147926426347074375 (2189187000,27179984882853893,0) xs } := ⟨[(3346342655,87755857371902674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q355_4 : { xs : List Point // Path 147926426347074375 (3346342655,87755857371902674,0) xs } := ⟨[(3536379000,121101525420678893,1),(4176295200,76958401367901143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q355_5 : { xs : List Point // Path 147926426347074375 (4176295200,76958401367901143,0) xs } := ⟨[(4849891200,123919171636813643,1)], checkPathQM_sound (by decide +kernel)⟩
private def q355_6 : { xs : List Point // Path 147926426347074375 (4849891200,123919171636813643,1) xs } := ⟨[(6040726655,33750971562653299,1)], checkPathQM_sound (by decide +kernel)⟩
private def q355_7 : { xs : List Point // Path 147926426347074375 (6040726655,33750971562653299,1) xs } := ⟨[(6781682255,408824671725424,0),(6882721655,137064666154260799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q355_8 : { xs : List Point // Path 147926426347074375 (6882721655,137064666154260799,1) xs } := ⟨[(7948432800,73671147449077268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q355_9 : { xs : List Point // Path 147926426347074375 (7948432800,73671147449077268,0) xs } := ⟨[(9261945000,76488793665212018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q355_10 : { xs : List Point // Path 147926426347074375 (9261945000,76488793665212018,0) xs } := ⟨[(9442386455,48778418048705299,1),(9577105655,83059780345011424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q355_11 : { xs : List Point // Path 147926426347074375 (9577105655,83059780345011424,0) xs } := ⟨[(10609137000,22483907855962643,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb355 : Orbit := (147926426347074375,22483907855962643,q355_0.1 ++ (q355_1.1 ++ (q355_2.1 ++ (q355_3.1 ++ (q355_4.1 ++ (q355_5.1 ++ (q355_6.1 ++ (q355_7.1 ++ (q355_8.1 ++ (q355_9.1 ++ (q355_10.1 ++ (q355_11.1))))))))))))
private lemma orb355_ok : OrbitValid orb355 := ⟨by decide, by decide, Path.trans (q355_0.2) (Path.trans (q355_1.2) (Path.trans (q355_2.2) (Path.trans (q355_3.2) (Path.trans (q355_4.2) (Path.trans (q355_5.2) (Path.trans (q355_6.2) (Path.trans (q355_7.2) (Path.trans (q355_8.2) (Path.trans (q355_9.2) (Path.trans (q355_10.2) (q355_11.2))))))))))), by decide +kernel⟩
private def q356_0 : { xs : List Point // Path 147926426347074375 (0,24516399691712018,0) xs } := ⟨[(639916200,128299701986008643,0)], checkPathQM_sound (by decide +kernel)⟩
private def q356_1 : { xs : List Point // Path 147926426347074375 (639916200,128299701986008643,0) xs } := ⟨[(2054467800,108576178473065393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q356_2 : { xs : List Point // Path 147926426347074375 (2054467800,108576178473065393,0) xs } := ⟨[(3621904655,43124564047159549,1)], checkPathQM_sound (by decide +kernel)⟩
private def q356_3 : { xs : List Point // Path 147926426347074375 (3621904655,43124564047159549,1) xs } := ⟨[(4715172000,57388938879950768,0)], checkPathQM_sound (by decide +kernel)⟩
private def q356_4 : { xs : List Point // Path 147926426347074375 (4715172000,57388938879950768,0) xs } := ⟨[(4800697655,10252024858920799,1)], checkPathQM_sound (by decide +kernel)⟩
private def q356_5 : { xs : List Point // Path 147926426347074375 (4800697655,10252024858920799,1) xs } := ⟨[(6787805855,35141233101444424,0)], checkPathQM_sound (by decide +kernel)⟩
private def q356_6 : { xs : List Point // Path 147926426347074375 (6787805855,35141233101444424,0) xs } := ⟨[(6904359000,62085015906842018,1)], checkPathQM_sound (by decide +kernel)⟩
private def q356_7 : { xs : List Point // Path 147926426347074375 (6904359000,62085015906842018,1) xs } := ⟨[(8000278655,47820641074050799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q356_8 : { xs : List Point // Path 147926426347074375 (8000278655,47820641074050799,0) xs } := ⟨[(8202357455,25279471344972799,0)], checkPathQM_sound (by decide +kernel)⟩
private def q356_9 : { xs : List Point // Path 147926426347074375 (8202357455,25279471344972799,0) xs } := ⟨[(10609137000,24516399691712018,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb356 : Orbit := (147926426347074375,24516399691712018,q356_0.1 ++ (q356_1.1 ++ (q356_2.1 ++ (q356_3.1 ++ (q356_4.1 ++ (q356_5.1 ++ (q356_6.1 ++ (q356_7.1 ++ (q356_8.1 ++ (q356_9.1))))))))))
private lemma orb356_ok : OrbitValid orb356 := ⟨by decide, by decide, Path.trans (q356_0.2) (Path.trans (q356_1.2) (Path.trans (q356_2.2) (Path.trans (q356_3.2) (Path.trans (q356_4.2) (Path.trans (q356_5.2) (Path.trans (q356_6.2) (Path.trans (q356_7.2) (Path.trans (q356_8.2) (q356_9.2))))))))), by decide +kernel⟩
private def q357_0 : { xs : List Point // Path 147926426347074375 (0,27058034621667806,0) xs } := ⟨[(1864431455,55463041800780583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q357_1 : { xs : List Point // Path 147926426347074375 (1864431455,55463041800780583,0) xs } := ⟨[(2066510255,87865973286330208,1),(2100190055,117920866258434208,1),(2761743600,74488412593269431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q357_2 : { xs : List Point // Path 147926426347074375 (2761743600,74488412593269431,0) xs } := ⟨[(4445733600,121449182862181931,1)], checkPathQM_sound (by decide +kernel)⟩
private def q357_3 : { xs : List Point // Path 147926426347074375 (4445733600,121449182862181931,1) xs } := ⟨[(4996652855,39965987612039458,1),(5266091255,132478705041797083,0),(5468170055,16955210180272333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q357_4 : { xs : List Point // Path 147926426347074375 (5468170055,16955210180272333,0) xs } := ⟨[(7443235800,145868783402016431,1)], checkPathQM_sound (by decide +kernel)⟩
private def q357_5 : { xs : List Point // Path 147926426347074375 (7443235800,145868783402016431,1) xs } := ⟨[(7678994400,122858005970249306,0),(7982112600,72140374079823806,0)], checkPathQM_sound (by decide +kernel)⟩
private def q357_6 : { xs : List Point // Path 147926426347074375 (7982112600,72140374079823806,0) xs } := ⟨[(8802470255,33861087477080833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q357_7 : { xs : List Point // Path 147926426347074375 (8802470255,33861087477080833,1) xs } := ⟨[(9139268255,38557164503972083,0),(9834501600,123797221375627556,1)], checkPathQM_sound (by decide +kernel)⟩
private def q357_8 : { xs : List Point // Path 147926426347074375 (9834501600,123797221375627556,1) xs } := ⟨[(10137619800,73079589485202056,0),(10609137000,27058034621667806,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb357 : Orbit := (147926426347074375,27058034621667806,q357_0.1 ++ (q357_1.1 ++ (q357_2.1 ++ (q357_3.1 ++ (q357_4.1 ++ (q357_5.1 ++ (q357_6.1 ++ (q357_7.1 ++ (q357_8.1)))))))))
private lemma orb357_ok : OrbitValid orb357 := ⟨by decide, by decide, Path.trans (q357_0.2) (Path.trans (q357_1.2) (Path.trans (q357_2.2) (Path.trans (q357_3.2) (Path.trans (q357_4.2) (Path.trans (q357_5.2) (Path.trans (q357_6.2) (Path.trans (q357_7.2) (q357_8.2)))))))), by decide +kernel⟩
private def q358_0 : { xs : List Point // Path 147926426347074375 (0,27992981617153643,0) xs } := ⟨[(370477800,142577261073300143,1),(863222855,45524574954578674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q358_1 : { xs : List Point // Path 147926426347074375 (863222855,45524574954578674,0) xs } := ⟨[(1044073800,41611604995138268,1),(1570498655,114556907249880049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q358_2 : { xs : List Point // Path 147926426347074375 (1570498655,114556907249880049,1) xs } := ⟨[(2109375455,103755930088030174,1)], checkPathQM_sound (by decide +kernel)⟩
private def q358_3 : { xs : List Point // Path 147926426347074375 (2109375455,103755930088030174,1) xs } := ⟨[(3367980000,114870406614641768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q358_4 : { xs : List Point // Path 147926426347074375 (3367980000,114870406614641768,1) xs } := ⟨[(3456567455,2790274009868299,1),(3490247255,48342221170713424,1),(4075255800,105008644858170143,0),(4108935600,48186112832786018,0)], checkPathQM_sound (by decide +kernel)⟩
private def q358_5 : { xs : List Point // Path 147926426347074375 (4108935600,48186112832786018,0) xs } := ⟨[(4412053800,128489029992626393,1)], checkPathQM_sound (by decide +kernel)⟩
private def q358_6 : { xs : List Point // Path 147926426347074375 (4412053800,128489029992626393,1) xs } := ⟨[(6466521600,64622382426905393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q358_7 : { xs : List Point // Path 147926426347074375 (6466521600,64622382426905393,0) xs } := ⟨[(6992946455,52099082792226424,0),(7173797400,54760620670433768,0),(7464463655,98120637655760674,0)], checkPathQM_sound (by decide +kernel)⟩
private def q358_8 : { xs : List Point // Path 147926426347074375 (7464463655,98120637655760674,0) xs } := ⟨[(8116831800,90920413777496393,0)], checkPathQM_sound (by decide +kernel)⟩
private def q358_9 : { xs : List Point // Path 147926426347074375 (8116831800,90920413777496393,0) xs } := ⟨[(9518931455,66187313872900174,1)], checkPathQM_sound (by decide +kernel)⟩
private def q358_10 : { xs : List Point // Path 147926426347074375 (9518931455,66187313872900174,1) xs } := ⟨[(10192527455,89667699007356424,1),(10226207255,135219646168201549,0)], checkPathQM_sound (by decide +kernel)⟩
private def q358_11 : { xs : List Point // Path 147926426347074375 (10226207255,135219646168201549,0) xs } := ⟨[(10609137000,27992981617153643,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb358 : Orbit := (147926426347074375,27992981617153643,q358_0.1 ++ (q358_1.1 ++ (q358_2.1 ++ (q358_3.1 ++ (q358_4.1 ++ (q358_5.1 ++ (q358_6.1 ++ (q358_7.1 ++ (q358_8.1 ++ (q358_9.1 ++ (q358_10.1 ++ (q358_11.1))))))))))))
private lemma orb358_ok : OrbitValid orb358 := ⟨by decide, by decide, Path.trans (q358_0.2) (Path.trans (q358_1.2) (Path.trans (q358_2.2) (Path.trans (q358_3.2) (Path.trans (q358_4.2) (Path.trans (q358_5.2) (Path.trans (q358_6.2) (Path.trans (q358_7.2) (Path.trans (q358_8.2) (Path.trans (q358_9.2) (Path.trans (q358_10.2) (q358_11.2))))))))))), by decide +kernel⟩
private def q359_0 : { xs : List Point // Path 147926426347074375 (0,31527104407351643,0) xs } := ⟨[(1044073800,45145727785336268,0)], checkPathQM_sound (by decide +kernel)⟩
private def q359_1 : { xs : List Point // Path 147926426347074375 (1044073800,45145727785336268,0) xs } := ⟨[(1549066055,16004255177630674,1)], checkPathQM_sound (by decide +kernel)⟩
private def q359_2 : { xs : List Point // Path 147926426347074375 (1549066055,16004255177630674,1) xs } := ⟨[(2256341855,85036587472932049,0),(2424945600,82244736297777143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q359_3 : { xs : List Point // Path 147926426347074375 (2424945600,82244736297777143,0) xs } := ⟨[(3469019400,95863359675761768,1)], checkPathQM_sound (by decide +kernel)⟩
private def q359_4 : { xs : List Point // Path 147926426347074375 (3469019400,95863359675761768,1) xs } := ⟨[(4176295200,86001597919290143,0)], checkPathQM_sound (by decide +kernel)⟩
private def q359_5 : { xs : List Point // Path 147926426347074375 (4176295200,86001597919290143,0) xs } := ⟨[(5455922855,122605203688062049,1)], checkPathQM_sound (by decide +kernel)⟩
private def q359_6 : { xs : List Point // Path 147926426347074375 (5455922855,122605203688062049,1) xs } := ⟨[(5556962255,111334618823523049,1),(5590642055,8960139637293799,1),(6163198655,43711109636289049,0),(6196878455,89263056797134174,0)], checkPathQM_sound (by decide +kernel)⟩
private def q359_7 : { xs : List Point // Path 147926426347074375 (6196878455,89263056797134174,0) xs } := ⟨[(7881073200,48432981704160143,1)], checkPathQM_sound (by decide +kernel)⟩
private def q359_8 : { xs : List Point // Path 147926426347074375 (7881073200,48432981704160143,1) xs } := ⟨[(8588349000,38571219947688518,1)], checkPathQM_sound (by decide +kernel)⟩
private def q359_9 : { xs : List Point // Path 147926426347074375 (8588349000,38571219947688518,1) xs } := ⟨[(10609137000,31527104407351643,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb359 : Orbit := (147926426347074375,31527104407351643,q359_0.1 ++ (q359_1.1 ++ (q359_2.1 ++ (q359_3.1 ++ (q359_4.1 ++ (q359_5.1 ++ (q359_6.1 ++ (q359_7.1 ++ (q359_8.1 ++ (q359_9.1))))))))))
private lemma orb359_ok : OrbitValid orb359 := ⟨by decide, by decide, Path.trans (q359_0.2) (Path.trans (q359_1.2) (Path.trans (q359_2.2) (Path.trans (q359_3.2) (Path.trans (q359_4.2) (Path.trans (q359_5.2) (Path.trans (q359_6.2) (Path.trans (q359_7.2) (Path.trans (q359_8.2) (q359_9.2))))))))), by decide +kernel⟩
private def q360_0 : { xs : List Point // Path 147926426347074375 (0,34658997240292181,0) xs } := ⟨[(339655055,78171265653344833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q360_1 : { xs : List Point // Path 147926426347074375 (339655055,78171265653344833,0) xs } := ⟨[(1212472800,127641322372738931,0)], checkPathQM_sound (by decide +kernel)⟩
private def q360_2 : { xs : List Point // Path 147926426347074375 (1212472800,127641322372738931,0) xs } := ⟨[(2528842055,108695766328137958,1)], checkPathQM_sound (by decide +kernel)⟩
private def q360_3 : { xs : List Point // Path 147926426347074375 (2528842055,108695766328137958,1) xs } := ⟨[(3067718855,145794774840578833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q360_4 : { xs : List Point // Path 147926426347074375 (3067718855,145794774840578833,1) xs } := ⟨[(4681492200,106039368049039181,0)], checkPathQM_sound (by decide +kernel)⟩
private def q360_5 : { xs : List Point // Path 147926426347074375 (4681492200,106039368049039181,0) xs } := ⟨[(5085649800,87724667644163306,1)], checkPathQM_sound (by decide +kernel)⟩
private def q360_6 : { xs : List Point // Path 147926426347074375 (5085649800,87724667644163306,1) xs } := ⟨[(6604097855,47177157275862583,1)], checkPathQM_sound (by decide +kernel)⟩
private def q360_7 : { xs : List Point // Path 147926426347074375 (6604097855,47177157275862583,1) xs } := ⟨[(6637777655,77232050247966583,0),(7072758000,83967806022650306,0)], checkPathQM_sound (by decide +kernel)⟩
private def q360_8 : { xs : List Point // Path 147926426347074375 (7072758000,83967806022650306,0) xs } := ⟨[(7678994400,130458968588873681,0),(8052329255,8199717952665208,0)], checkPathQM_sound (by decide +kernel)⟩
private def q360_9 : { xs : List Point // Path 147926426347074375 (8052329255,8199717952665208,0) xs } := ⟨[(8622028800,38415858861805181,1),(8655708600,98525644806013181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q360_10 : { xs : List Point // Path 147926426347074375 (8655708600,98525644806013181,1) xs } := ⟨[(9601600055,59386957545779833,0)], checkPathQM_sound (by decide +kernel)⟩
private def q360_11 : { xs : List Point // Path 147926426347074375 (9601600055,59386957545779833,0) xs } := ⟨[(10070260200,108387406562484806,1),(10510954655,131236936057215958,0),(10544634455,13365402682245583,1),(10609137000,34658997240292181,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb360 : Orbit := (147926426347074375,34658997240292181,q360_0.1 ++ (q360_1.1 ++ (q360_2.1 ++ (q360_3.1 ++ (q360_4.1 ++ (q360_5.1 ++ (q360_6.1 ++ (q360_7.1 ++ (q360_8.1 ++ (q360_9.1 ++ (q360_10.1 ++ (q360_11.1))))))))))))
private lemma orb360_ok : OrbitValid orb360 := ⟨by decide, by decide, Path.trans (q360_0.2) (Path.trans (q360_1.2) (Path.trans (q360_2.2) (Path.trans (q360_3.2) (Path.trans (q360_4.2) (Path.trans (q360_5.2) (Path.trans (q360_6.2) (Path.trans (q360_7.2) (Path.trans (q360_8.2) (Path.trans (q360_9.2) (Path.trans (q360_10.2) (q360_11.2))))))))))), by decide +kernel⟩
private def q361_0 : { xs : List Point // Path 147926426347074375 (0,40632110233389431,0) xs } := ⟨[(220244855,71073321562106833,1)], checkPathQM_sound (by decide +kernel)⟩
private def q361_1 : { xs : List Point // Path 147926426347074375 (220244855,71073321562106833,1) xs } := ⟨[(1634796455,2040989266805458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q361_2 : { xs : List Point // Path 147926426347074375 (1634796455,2040989266805458,1) xs } := ⟨[(4681492200,112012481042136431,0)], checkPathQM_sound (by decide +kernel)⟩
private def q361_3 : { xs : List Point // Path 147926426347074375 (4681492200,112012481042136431,0) xs } := ⟨[(4800697655,16598828050168333,0)], checkPathQM_sound (by decide +kernel)⟩
private def q361_4 : { xs : List Point // Path 147926426347074375 (4800697655,16598828050168333,0) xs } := ⟨[(6096043800,121874242798608056,0)], checkPathQM_sound (by decide +kernel)⟩
private def q361_5 : { xs : List Point // Path 147926426347074375 (6096043800,121874242798608056,0) xs } := ⟨[(6399162000,71156610908182556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q361_6 : { xs : List Point // Path 147926426347074375 (6399162000,71156610908182556,0) xs } := ⟨[(7158283655,49471367238407083,1)], checkPathQM_sound (by decide +kernel)⟩
private def q361_7 : { xs : List Point // Path 147926426347074375 (7158283655,49471367238407083,1) xs } := ⟨[(7495081655,54167444265298333,1)], checkPathQM_sound (by decide +kernel)⟩
private def q361_8 : { xs : List Point // Path 147926426347074375 (7495081655,54167444265298333,1) xs } := ⟨[(8251551000,122813458203986306,1)], checkPathQM_sound (by decide +kernel)⟩
private def q361_9 : { xs : List Point // Path 147926426347074375 (8251551000,122813458203986306,1) xs } := ⟨[(10609137000,40632110233389431,1)], checkPathQM_sound (by decide +kernel)⟩
private def orb361 : Orbit := (147926426347074375,40632110233389431,q361_0.1 ++ (q361_1.1 ++ (q361_2.1 ++ (q361_3.1 ++ (q361_4.1 ++ (q361_5.1 ++ (q361_6.1 ++ (q361_7.1 ++ (q361_8.1 ++ (q361_9.1))))))))))
private lemma orb361_ok : OrbitValid orb361 := ⟨by decide, by decide, Path.trans (q361_0.2) (Path.trans (q361_1.2) (Path.trans (q361_2.2) (Path.trans (q361_3.2) (Path.trans (q361_4.2) (Path.trans (q361_5.2) (Path.trans (q361_6.2) (Path.trans (q361_7.2) (Path.trans (q361_8.2) (q361_9.2))))))))), by decide +kernel⟩
private def q362_0 : { xs : List Point // Path 147926426347074375 (0,45298488749438681,0) xs } := ⟨[(2930142600,97424943747931556,0)], checkPathQM_sound (by decide +kernel)⟩
private def q362_1 : { xs : List Point // Path 147926426347074375 (2930142600,97424943747931556,0) xs } := ⟨[(3064657055,103361171318143708,1),(3569854055,110405286858480583,0)], checkPathQM_sound (by decide +kernel)⟩
private def q362_2 : { xs : List Point // Path 147926426347074375 (3569854055,110405286858480583,0) xs } := ⟨[(4041371255,87394509426713458,0),(4277129855,1925907537292708,1)], checkPathQM_sound (by decide +kernel)⟩
private def q362_3 : { xs : List Point // Path 147926426347074375 (4277129855,1925907537292708,1) xs } := ⟨[(4984610400,65961227667760181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q362_4 : { xs : List Point // Path 147926426347074375 (4984610400,65961227667760181,1) xs } := ⟨[(5691886200,144855321719533181,1)], checkPathQM_sound (by decide +kernel)⟩
private def q362_5 : { xs : List Point // Path 147926426347074375 (5691886200,144855321719533181,1) xs } := ⟨[(6702075455,94908232669739458,1)], checkPathQM_sound (by decide +kernel)⟩
private def q362_6 : { xs : List Point // Path 147926426347074375 (6702075455,94908232669739458,1) xs } := ⟨[(6971513855,39494523752422708,1),(7678789655,78941570778309208,1)], checkPathQM_sound (by decide +kernel)⟩
private def q362_7 : { xs : List Point // Path 147926426347074375 (7678789655,78941570778309208,1) xs } := ⟨[(8083152000,122783759693144306,1)], checkPathQM_sound (by decide +kernel)⟩
private def q362_8 : { xs : List Point // Path 147926426347074375 (8083152000,122783759693144306,1) xs } := ⟨[(9901861200,114330821044740056,1)], checkPathQM_sound (by decide +kernel)⟩
private def q362_9 : { xs : List Point // Path 147926426347074375 (9901861200,114330821044740056,1) xs } := ⟨[(10137619800,91320043612972931,0),(10609137000,45298488749438681,0)], checkPathQM_sound (by decide +kernel)⟩
private def orb362 : Orbit := (147926426347074375,45298488749438681,q362_0.1 ++ (q362_1.1 ++ (q362_2.1 ++ (q362_3.1 ++ (q362_4.1 ++ (q362_5.1 ++ (q362_6.1 ++ (q362_7.1 ++ (q362_8.1 ++ (q362_9.1))))))))))
private lemma orb362_ok : OrbitValid orb362 := ⟨by decide, by decide, Path.trans (q362_0.2) (Path.trans (q362_1.2) (Path.trans (q362_2.2) (Path.trans (q362_3.2) (Path.trans (q362_4.2) (Path.trans (q362_5.2) (Path.trans (q362_6.2) (Path.trans (q362_7.2) (Path.trans (q362_8.2) (q362_9.2))))))))), by decide +kernel⟩
private def orbList_0 : List Orbit := [orb0,orb1,orb2,orb3,orb4,orb5,orb6,orb7,orb8,orb9,orb10,orb11,orb12]
private def orbList_0_ok_box : PLift (∀ o ∈ orbList_0, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_1 : List Orbit := [orb13]
private lemma orbList_1_ok : ∀ o ∈ orbList_1, OrbitValid o := by intro o ho; rw [List.mem_singleton.mp ho]; exact orb13_ok
private def orbList_2 : List Orbit := [orb14,orb15,orb16,orb17,orb18,orb19,orb20,orb21,orb22,orb23,orb24,orb25,orb26]
private def orbList_2_ok_box : PLift (∀ o ∈ orbList_2, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_3 : List Orbit := [orb27,orb28,orb29,orb30,orb31,orb32,orb33,orb34,orb35,orb36,orb37,orb38,orb39]
private def orbList_3_ok_box : PLift (∀ o ∈ orbList_3, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_4 : List Orbit := [orb40,orb41,orb42,orb43,orb44,orb45,orb46,orb47,orb48,orb49,orb50,orb51,orb52]
private def orbList_4_ok_box : PLift (∀ o ∈ orbList_4, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_5 : List Orbit := [orb53,orb54,orb55,orb56,orb57,orb58,orb59,orb60,orb61]
private def orbList_5_ok_box : PLift (∀ o ∈ orbList_5, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_6 : List Orbit := [orb62,orb63,orb64,orb65]
private def orbList_6_ok_box : PLift (∀ o ∈ orbList_6, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_7 : List Orbit := [orb66,orb67,orb68,orb69,orb70,orb71,orb72,orb73,orb74,orb75]
private lemma orbList_7_ok : ∀ o ∈ orbList_7, OrbitValid o := List.forall_mem_cons.mpr ⟨orb66_ok, List.forall_mem_cons.mpr ⟨orb67_ok, List.forall_mem_cons.mpr ⟨orb68_ok, List.forall_mem_cons.mpr ⟨orb69_ok, List.forall_mem_cons.mpr ⟨orb70_ok, List.forall_mem_cons.mpr ⟨orb71_ok, List.forall_mem_cons.mpr ⟨orb72_ok, List.forall_mem_cons.mpr ⟨orb73_ok, List.forall_mem_cons.mpr ⟨orb74_ok, List.forall_mem_cons.mpr ⟨orb75_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbList_8 : List Orbit := [orb76,orb77,orb78,orb79]
private def orbList_8_ok_box : PLift (∀ o ∈ orbList_8, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_9 : List Orbit := [orb80,orb81,orb82,orb83]
private def orbList_9_ok_box : PLift (∀ o ∈ orbList_9, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_10 : List Orbit := [orb84,orb85,orb86,orb87]
private def orbList_10_ok_box : PLift (∀ o ∈ orbList_10, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_11 : List Orbit := [orb88,orb89,orb90,orb91]
private def orbList_11_ok_box : PLift (∀ o ∈ orbList_11, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_12 : List Orbit := [orb92,orb93,orb94,orb95]
private def orbList_12_ok_box : PLift (∀ o ∈ orbList_12, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_13 : List Orbit := [orb96,orb97,orb98,orb99]
private def orbList_13_ok_box : PLift (∀ o ∈ orbList_13, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_14 : List Orbit := [orb100,orb101,orb102,orb103]
private def orbList_14_ok_box : PLift (∀ o ∈ orbList_14, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_15 : List Orbit := [orb104,orb105,orb106,orb107]
private def orbList_15_ok_box : PLift (∀ o ∈ orbList_15, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_16 : List Orbit := [orb108,orb109,orb110,orb111]
private def orbList_16_ok_box : PLift (∀ o ∈ orbList_16, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_17 : List Orbit := [orb112,orb113,orb114,orb115,orb116,orb117,orb118,orb119,orb120,orb121]
private def orbList_17_ok_box : PLift (∀ o ∈ orbList_17, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_18 : List Orbit := [orb122,orb123,orb124,orb125,orb126,orb127,orb128]
private def orbList_18_ok_box : PLift (∀ o ∈ orbList_18, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_19 : List Orbit := [orb129,orb130]
private def orbList_19_ok_box : PLift (∀ o ∈ orbList_19, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_20 : List Orbit := [orb131,orb132]
private def orbList_20_ok_box : PLift (∀ o ∈ orbList_20, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_21 : List Orbit := [orb133,orb134]
private def orbList_21_ok_box : PLift (∀ o ∈ orbList_21, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_22 : List Orbit := [orb135,orb136]
private def orbList_22_ok_box : PLift (∀ o ∈ orbList_22, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_23 : List Orbit := [orb137,orb138]
private def orbList_23_ok_box : PLift (∀ o ∈ orbList_23, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_24 : List Orbit := [orb139,orb140]
private def orbList_24_ok_box : PLift (∀ o ∈ orbList_24, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_25 : List Orbit := [orb141,orb142]
private def orbList_25_ok_box : PLift (∀ o ∈ orbList_25, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_26 : List Orbit := [orb143,orb144]
private def orbList_26_ok_box : PLift (∀ o ∈ orbList_26, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_27 : List Orbit := [orb145,orb146]
private def orbList_27_ok_box : PLift (∀ o ∈ orbList_27, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_28 : List Orbit := [orb147,orb148]
private def orbList_28_ok_box : PLift (∀ o ∈ orbList_28, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_29 : List Orbit := [orb149,orb150]
private def orbList_29_ok_box : PLift (∀ o ∈ orbList_29, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_30 : List Orbit := [orb151,orb152]
private def orbList_30_ok_box : PLift (∀ o ∈ orbList_30, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_31 : List Orbit := [orb153,orb154]
private def orbList_31_ok_box : PLift (∀ o ∈ orbList_31, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_32 : List Orbit := [orb155,orb156]
private def orbList_32_ok_box : PLift (∀ o ∈ orbList_32, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_33 : List Orbit := [orb157,orb158]
private def orbList_33_ok_box : PLift (∀ o ∈ orbList_33, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_34 : List Orbit := [orb159,orb160]
private def orbList_34_ok_box : PLift (∀ o ∈ orbList_34, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_35 : List Orbit := [orb161,orb162]
private def orbList_35_ok_box : PLift (∀ o ∈ orbList_35, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_36 : List Orbit := [orb163,orb164]
private def orbList_36_ok_box : PLift (∀ o ∈ orbList_36, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_37 : List Orbit := [orb165,orb166]
private def orbList_37_ok_box : PLift (∀ o ∈ orbList_37, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_38 : List Orbit := [orb167,orb168]
private def orbList_38_ok_box : PLift (∀ o ∈ orbList_38, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_39 : List Orbit := [orb169,orb170]
private def orbList_39_ok_box : PLift (∀ o ∈ orbList_39, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_40 : List Orbit := [orb171,orb172]
private def orbList_40_ok_box : PLift (∀ o ∈ orbList_40, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_41 : List Orbit := [orb173,orb174,orb175,orb176]
private def orbList_41_ok_box : PLift (∀ o ∈ orbList_41, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_42 : List Orbit := [orb177,orb178,orb179,orb180]
private def orbList_42_ok_box : PLift (∀ o ∈ orbList_42, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_43 : List Orbit := [orb181,orb182,orb183,orb184]
private def orbList_43_ok_box : PLift (∀ o ∈ orbList_43, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_44 : List Orbit := [orb185,orb186,orb187,orb188]
private def orbList_44_ok_box : PLift (∀ o ∈ orbList_44, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_45 : List Orbit := [orb189,orb190,orb191,orb192]
private def orbList_45_ok_box : PLift (∀ o ∈ orbList_45, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_46 : List Orbit := [orb193,orb194,orb195,orb196]
private def orbList_46_ok_box : PLift (∀ o ∈ orbList_46, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_47 : List Orbit := [orb197,orb198,orb199,orb200]
private def orbList_47_ok_box : PLift (∀ o ∈ orbList_47, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_48 : List Orbit := [orb201,orb202,orb203,orb204]
private def orbList_48_ok_box : PLift (∀ o ∈ orbList_48, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_49 : List Orbit := [orb205,orb206,orb207,orb208]
private def orbList_49_ok_box : PLift (∀ o ∈ orbList_49, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_50 : List Orbit := [orb209,orb210,orb211,orb212]
private def orbList_50_ok_box : PLift (∀ o ∈ orbList_50, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_51 : List Orbit := [orb213,orb214,orb215,orb216]
private def orbList_51_ok_box : PLift (∀ o ∈ orbList_51, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_52 : List Orbit := [orb217,orb218]
private def orbList_52_ok_box : PLift (∀ o ∈ orbList_52, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_53 : List Orbit := [orb219]
private def orbList_53_ok_box : PLift (∀ o ∈ orbList_53, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_54 : List Orbit := [orb220]
private def orbList_54_ok_box : PLift (∀ o ∈ orbList_54, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_55 : List Orbit := [orb221]
private def orbList_55_ok_box : PLift (∀ o ∈ orbList_55, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_56 : List Orbit := [orb222]
private def orbList_56_ok_box : PLift (∀ o ∈ orbList_56, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_57 : List Orbit := [orb223]
private def orbList_57_ok_box : PLift (∀ o ∈ orbList_57, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_58 : List Orbit := [orb224]
private def orbList_58_ok_box : PLift (∀ o ∈ orbList_58, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_59 : List Orbit := [orb225]
private def orbList_59_ok_box : PLift (∀ o ∈ orbList_59, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_60 : List Orbit := [orb226]
private def orbList_60_ok_box : PLift (∀ o ∈ orbList_60, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_61 : List Orbit := [orb227]
private def orbList_61_ok_box : PLift (∀ o ∈ orbList_61, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_62 : List Orbit := [orb228]
private def orbList_62_ok_box : PLift (∀ o ∈ orbList_62, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_63 : List Orbit := [orb229]
private def orbList_63_ok_box : PLift (∀ o ∈ orbList_63, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_64 : List Orbit := [orb230]
private def orbList_64_ok_box : PLift (∀ o ∈ orbList_64, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_65 : List Orbit := [orb231]
private def orbList_65_ok_box : PLift (∀ o ∈ orbList_65, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_66 : List Orbit := [orb232]
private def orbList_66_ok_box : PLift (∀ o ∈ orbList_66, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_67 : List Orbit := [orb233]
private def orbList_67_ok_box : PLift (∀ o ∈ orbList_67, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_68 : List Orbit := [orb234]
private def orbList_68_ok_box : PLift (∀ o ∈ orbList_68, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_69 : List Orbit := [orb235]
private def orbList_69_ok_box : PLift (∀ o ∈ orbList_69, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_70 : List Orbit := [orb236]
private def orbList_70_ok_box : PLift (∀ o ∈ orbList_70, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_71 : List Orbit := [orb237]
private def orbList_71_ok_box : PLift (∀ o ∈ orbList_71, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_72 : List Orbit := [orb238]
private def orbList_72_ok_box : PLift (∀ o ∈ orbList_72, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_73 : List Orbit := [orb239]
private def orbList_73_ok_box : PLift (∀ o ∈ orbList_73, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_74 : List Orbit := [orb240]
private def orbList_74_ok_box : PLift (∀ o ∈ orbList_74, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_75 : List Orbit := [orb241,orb242]
private def orbList_75_ok_box : PLift (∀ o ∈ orbList_75, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_76 : List Orbit := [orb243,orb244]
private def orbList_76_ok_box : PLift (∀ o ∈ orbList_76, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_77 : List Orbit := [orb245,orb246]
private def orbList_77_ok_box : PLift (∀ o ∈ orbList_77, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_78 : List Orbit := [orb247,orb248]
private def orbList_78_ok_box : PLift (∀ o ∈ orbList_78, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_79 : List Orbit := [orb249,orb250]
private def orbList_79_ok_box : PLift (∀ o ∈ orbList_79, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_80 : List Orbit := [orb251]
private def orbList_80_ok_box : PLift (∀ o ∈ orbList_80, OrbitValid o) := ⟨checkOrbits_sound (by decide +kernel)⟩
private def orbList_81 : List Orbit := [orb252,orb253,orb254,orb255,orb256,orb257,orb258,orb259,orb260,orb261,orb262,orb263,orb264,orb265,orb266,orb267,orb268,orb269,orb270,orb271,orb272,orb273,orb274,orb275,orb276,orb277,orb278,orb279,orb280,orb281,orb282,orb283,orb284,orb285,orb286,orb287,orb288,orb289,orb290,orb291,orb292,orb293,orb294,orb295,orb296,orb297,orb298,orb299,orb300,orb301,orb302,orb303,orb304,orb305,orb306,orb307,orb308,orb309,orb310,orb311,orb312,orb313,orb314,orb315,orb316,orb317,orb318,orb319,orb320,orb321,orb322,orb323,orb324,orb325,orb326,orb327,orb328,orb329,orb330,orb331,orb332,orb333,orb334,orb335,orb336,orb337,orb338,orb339,orb340,orb341,orb342,orb343,orb344,orb345,orb346,orb347,orb348,orb349,orb350,orb351,orb352,orb353,orb354,orb355,orb356,orb357,orb358,orb359,orb360,orb361,orb362]
private lemma orbList_81_ok : ∀ o ∈ orbList_81, OrbitValid o := List.forall_mem_cons.mpr ⟨orb252_ok, List.forall_mem_cons.mpr ⟨orb253_ok, List.forall_mem_cons.mpr ⟨orb254_ok, List.forall_mem_cons.mpr ⟨orb255_ok, List.forall_mem_cons.mpr ⟨orb256_ok, List.forall_mem_cons.mpr ⟨orb257_ok, List.forall_mem_cons.mpr ⟨orb258_ok, List.forall_mem_cons.mpr ⟨orb259_ok, List.forall_mem_cons.mpr ⟨orb260_ok, List.forall_mem_cons.mpr ⟨orb261_ok, List.forall_mem_cons.mpr ⟨orb262_ok, List.forall_mem_cons.mpr ⟨orb263_ok, List.forall_mem_cons.mpr ⟨orb264_ok, List.forall_mem_cons.mpr ⟨orb265_ok, List.forall_mem_cons.mpr ⟨orb266_ok, List.forall_mem_cons.mpr ⟨orb267_ok, List.forall_mem_cons.mpr ⟨orb268_ok, List.forall_mem_cons.mpr ⟨orb269_ok, List.forall_mem_cons.mpr ⟨orb270_ok, List.forall_mem_cons.mpr ⟨orb271_ok, List.forall_mem_cons.mpr ⟨orb272_ok, List.forall_mem_cons.mpr ⟨orb273_ok, List.forall_mem_cons.mpr ⟨orb274_ok, List.forall_mem_cons.mpr ⟨orb275_ok, List.forall_mem_cons.mpr ⟨orb276_ok, List.forall_mem_cons.mpr ⟨orb277_ok, List.forall_mem_cons.mpr ⟨orb278_ok, List.forall_mem_cons.mpr ⟨orb279_ok, List.forall_mem_cons.mpr ⟨orb280_ok, List.forall_mem_cons.mpr ⟨orb281_ok, List.forall_mem_cons.mpr ⟨orb282_ok, List.forall_mem_cons.mpr ⟨orb283_ok, List.forall_mem_cons.mpr ⟨orb284_ok, List.forall_mem_cons.mpr ⟨orb285_ok, List.forall_mem_cons.mpr ⟨orb286_ok, List.forall_mem_cons.mpr ⟨orb287_ok, List.forall_mem_cons.mpr ⟨orb288_ok, List.forall_mem_cons.mpr ⟨orb289_ok, List.forall_mem_cons.mpr ⟨orb290_ok, List.forall_mem_cons.mpr ⟨orb291_ok, List.forall_mem_cons.mpr ⟨orb292_ok, List.forall_mem_cons.mpr ⟨orb293_ok, List.forall_mem_cons.mpr ⟨orb294_ok, List.forall_mem_cons.mpr ⟨orb295_ok, List.forall_mem_cons.mpr ⟨orb296_ok, List.forall_mem_cons.mpr ⟨orb297_ok, List.forall_mem_cons.mpr ⟨orb298_ok, List.forall_mem_cons.mpr ⟨orb299_ok, List.forall_mem_cons.mpr ⟨orb300_ok, List.forall_mem_cons.mpr ⟨orb301_ok, List.forall_mem_cons.mpr ⟨orb302_ok, List.forall_mem_cons.mpr ⟨orb303_ok, List.forall_mem_cons.mpr ⟨orb304_ok, List.forall_mem_cons.mpr ⟨orb305_ok, List.forall_mem_cons.mpr ⟨orb306_ok, List.forall_mem_cons.mpr ⟨orb307_ok, List.forall_mem_cons.mpr ⟨orb308_ok, List.forall_mem_cons.mpr ⟨orb309_ok, List.forall_mem_cons.mpr ⟨orb310_ok, List.forall_mem_cons.mpr ⟨orb311_ok, List.forall_mem_cons.mpr ⟨orb312_ok, List.forall_mem_cons.mpr ⟨orb313_ok, List.forall_mem_cons.mpr ⟨orb314_ok, List.forall_mem_cons.mpr ⟨orb315_ok, List.forall_mem_cons.mpr ⟨orb316_ok, List.forall_mem_cons.mpr ⟨orb317_ok, List.forall_mem_cons.mpr ⟨orb318_ok, List.forall_mem_cons.mpr ⟨orb319_ok, List.forall_mem_cons.mpr ⟨orb320_ok, List.forall_mem_cons.mpr ⟨orb321_ok, List.forall_mem_cons.mpr ⟨orb322_ok, List.forall_mem_cons.mpr ⟨orb323_ok, List.forall_mem_cons.mpr ⟨orb324_ok, List.forall_mem_cons.mpr ⟨orb325_ok, List.forall_mem_cons.mpr ⟨orb326_ok, List.forall_mem_cons.mpr ⟨orb327_ok, List.forall_mem_cons.mpr ⟨orb328_ok, List.forall_mem_cons.mpr ⟨orb329_ok, List.forall_mem_cons.mpr ⟨orb330_ok, List.forall_mem_cons.mpr ⟨orb331_ok, List.forall_mem_cons.mpr ⟨orb332_ok, List.forall_mem_cons.mpr ⟨orb333_ok, List.forall_mem_cons.mpr ⟨orb334_ok, List.forall_mem_cons.mpr ⟨orb335_ok, List.forall_mem_cons.mpr ⟨orb336_ok, List.forall_mem_cons.mpr ⟨orb337_ok, List.forall_mem_cons.mpr ⟨orb338_ok, List.forall_mem_cons.mpr ⟨orb339_ok, List.forall_mem_cons.mpr ⟨orb340_ok, List.forall_mem_cons.mpr ⟨orb341_ok, List.forall_mem_cons.mpr ⟨orb342_ok, List.forall_mem_cons.mpr ⟨orb343_ok, List.forall_mem_cons.mpr ⟨orb344_ok, List.forall_mem_cons.mpr ⟨orb345_ok, List.forall_mem_cons.mpr ⟨orb346_ok, List.forall_mem_cons.mpr ⟨orb347_ok, List.forall_mem_cons.mpr ⟨orb348_ok, List.forall_mem_cons.mpr ⟨orb349_ok, List.forall_mem_cons.mpr ⟨orb350_ok, List.forall_mem_cons.mpr ⟨orb351_ok, List.forall_mem_cons.mpr ⟨orb352_ok, List.forall_mem_cons.mpr ⟨orb353_ok, List.forall_mem_cons.mpr ⟨orb354_ok, List.forall_mem_cons.mpr ⟨orb355_ok, List.forall_mem_cons.mpr ⟨orb356_ok, List.forall_mem_cons.mpr ⟨orb357_ok, List.forall_mem_cons.mpr ⟨orb358_ok, List.forall_mem_cons.mpr ⟨orb359_ok, List.forall_mem_cons.mpr ⟨orb360_ok, List.forall_mem_cons.mpr ⟨orb361_ok, List.forall_mem_cons.mpr ⟨orb362_ok, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def orbitTable : List Orbit := orbList_0 ++ (orbList_1 ++ (orbList_2 ++ (orbList_3 ++ (orbList_4 ++ (orbList_5 ++ (orbList_6 ++ (orbList_7 ++ (orbList_8 ++ (orbList_9 ++ (orbList_10 ++ (orbList_11 ++ (orbList_12 ++ (orbList_13 ++ (orbList_14 ++ (orbList_15 ++ (orbList_16 ++ (orbList_17 ++ (orbList_18 ++ (orbList_19 ++ (orbList_20 ++ (orbList_21 ++ (orbList_22 ++ (orbList_23 ++ (orbList_24 ++ (orbList_25 ++ (orbList_26 ++ (orbList_27 ++ (orbList_28 ++ (orbList_29 ++ (orbList_30 ++ (orbList_31 ++ (orbList_32 ++ (orbList_33 ++ (orbList_34 ++ (orbList_35 ++ (orbList_36 ++ (orbList_37 ++ (orbList_38 ++ (orbList_39 ++ (orbList_40 ++ (orbList_41 ++ (orbList_42 ++ (orbList_43 ++ (orbList_44 ++ (orbList_45 ++ (orbList_46 ++ (orbList_47 ++ (orbList_48 ++ (orbList_49 ++ (orbList_50 ++ (orbList_51 ++ (orbList_52 ++ (orbList_53 ++ (orbList_54 ++ (orbList_55 ++ (orbList_56 ++ (orbList_57 ++ (orbList_58 ++ (orbList_59 ++ (orbList_60 ++ (orbList_61 ++ (orbList_62 ++ (orbList_63 ++ (orbList_64 ++ (orbList_65 ++ (orbList_66 ++ (orbList_67 ++ (orbList_68 ++ (orbList_69 ++ (orbList_70 ++ (orbList_71 ++ (orbList_72 ++ (orbList_73 ++ (orbList_74 ++ (orbList_75 ++ (orbList_76 ++ (orbList_77 ++ (orbList_78 ++ (orbList_79 ++ (orbList_80 ++ (orbList_81)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o := forall_append orbList_0_ok_box.down (forall_append orbList_1_ok (forall_append orbList_2_ok_box.down (forall_append orbList_3_ok_box.down (forall_append orbList_4_ok_box.down (forall_append orbList_5_ok_box.down (forall_append orbList_6_ok_box.down (forall_append orbList_7_ok (forall_append orbList_8_ok_box.down (forall_append orbList_9_ok_box.down (forall_append orbList_10_ok_box.down (forall_append orbList_11_ok_box.down (forall_append orbList_12_ok_box.down (forall_append orbList_13_ok_box.down (forall_append orbList_14_ok_box.down (forall_append orbList_15_ok_box.down (forall_append orbList_16_ok_box.down (forall_append orbList_17_ok_box.down (forall_append orbList_18_ok_box.down (forall_append orbList_19_ok_box.down (forall_append orbList_20_ok_box.down (forall_append orbList_21_ok_box.down (forall_append orbList_22_ok_box.down (forall_append orbList_23_ok_box.down (forall_append orbList_24_ok_box.down (forall_append orbList_25_ok_box.down (forall_append orbList_26_ok_box.down (forall_append orbList_27_ok_box.down (forall_append orbList_28_ok_box.down (forall_append orbList_29_ok_box.down (forall_append orbList_30_ok_box.down (forall_append orbList_31_ok_box.down (forall_append orbList_32_ok_box.down (forall_append orbList_33_ok_box.down (forall_append orbList_34_ok_box.down (forall_append orbList_35_ok_box.down (forall_append orbList_36_ok_box.down (forall_append orbList_37_ok_box.down (forall_append orbList_38_ok_box.down (forall_append orbList_39_ok_box.down (forall_append orbList_40_ok_box.down (forall_append orbList_41_ok_box.down (forall_append orbList_42_ok_box.down (forall_append orbList_43_ok_box.down (forall_append orbList_44_ok_box.down (forall_append orbList_45_ok_box.down (forall_append orbList_46_ok_box.down (forall_append orbList_47_ok_box.down (forall_append orbList_48_ok_box.down (forall_append orbList_49_ok_box.down (forall_append orbList_50_ok_box.down (forall_append orbList_51_ok_box.down (forall_append orbList_52_ok_box.down (forall_append orbList_53_ok_box.down (forall_append orbList_54_ok_box.down (forall_append orbList_55_ok_box.down (forall_append orbList_56_ok_box.down (forall_append orbList_57_ok_box.down (forall_append orbList_58_ok_box.down (forall_append orbList_59_ok_box.down (forall_append orbList_60_ok_box.down (forall_append orbList_61_ok_box.down (forall_append orbList_62_ok_box.down (forall_append orbList_63_ok_box.down (forall_append orbList_64_ok_box.down (forall_append orbList_65_ok_box.down (forall_append orbList_66_ok_box.down (forall_append orbList_67_ok_box.down (forall_append orbList_68_ok_box.down (forall_append orbList_69_ok_box.down (forall_append orbList_70_ok_box.down (forall_append orbList_71_ok_box.down (forall_append orbList_72_ok_box.down (forall_append orbList_73_ok_box.down (forall_append orbList_74_ok_box.down (forall_append orbList_75_ok_box.down (forall_append orbList_76_ok_box.down (forall_append orbList_77_ok_box.down (forall_append orbList_78_ok_box.down (forall_append orbList_79_ok_box.down (forall_append orbList_80_ok_box.down (orbList_81_ok)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private def rowChunk_0_box : PLift (checkRows orbitTable [7,22,37,47,64,92,95,102,124,132] [[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(118,3,6),(250,3,4),(305,7,8),(335,8,9),(88,1,2),(267,1,2),(219,0,1),(295,7,8),(23,0,3),(74,9,10),(291,1,2),(292,0,1),(191,5,1),(232,12,13),(331,11,12),(314,5,6),(148,2,4),(344,8,9),(342,13,15),(340,0,1),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(124,3,1),(249,4,8),(316,0,1),(333,0,2),(106,0,3),(252,0,1),(227,0,4),(283,2,3),(54,3,2),(73,2,3),(255,2,3),(290,0,1),(200,0,2),(236,9,11),(339,3,5),(312,4,7),(159,0,3),(348,4,5),(354,0,1),(340,0,2),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,3,5),(248,7,2),(311,4,6),(338,10,12),(82,1,2),(286,1,3),(233,11,17),(270,9,11),(14,1,5),(66,10,11),(275,2,3),(261,0,2),(187,5,8),(224,9,13),(325,0,2),(302,13,3),(129,5,8),(346,14,15),(353,9,10),(340,0,3),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,0,1),(242,0,15),(309,12,17),(326,10,14),(85,0,3),(279,29,32),(228,6,18),(278,9,11),(17,5,1),(69,13,17),(260,9,10),(264,23,25),(182,0,3),(235,18,2),(320,19,1),(298,0,7),(135,2,8),(349,35,1),(341,7,10),(340,0,4),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,3,2),(245,12,13),(303,13,2),(322,12,15),(84,5,1),(262,0,4),(220,21,6),(269,18,21),(30,8,4),(68,10,15),(265,10,13),(253,29,30),(175,8,7),(223,11,22),(327,1,4),(301,27,10),(136,6,4),(350,6,7),(345,29,31),(340,0,5),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,2,5),(248,3,10),(311,7,2),(338,11,2),(82,7,4),(286,14,17),(233,3,14),(270,12,14),(14,3,4),(66,10,2),(275,1,3),(261,16,17),(187,7,2),(224,12,10),(325,1,5),(302,8,14),(129,0,3),(346,16,17),(353,12,13),(340,0,6),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(118,4,6),(250,5,11),(305,0,5),(335,0,1),(86,0,1),(267,7,8),(219,6,4),(295,4,6),(59,0,1),(74,0,4),(291,7,8),(292,15,3),(173,0,1),(232,11,5),(331,3,4),(314,3,11),(152,0,1),(344,0,2),(342,3,5),(340,0,7),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,6,1),(242,14,8),(309,0,11),(326,12,18),(85,7,6),(279,15,19),(228,22,16),(278,15,21),(17,0,6),(69,13,6),(260,7,10),(264,20,22),(182,2,1),(235,0,21),(320,21,5),(298,18,3),(135,7,3),(349,2,4),(341,12,15),(340,0,8),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,0,1),(242,16,15),(309,12,4),(326,8,14),(76,3,6),(279,17,27),(228,10,11),(278,0,5),(46,3,1),(69,11,1),(260,15,19),(264,11,17),(178,1,9),(235,18,19),(320,17,1),(298,22,12),(132,5,3),(349,20,26),(341,5,11),(340,0,9),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(124,5,1),(249,9,10),(316,9,5),(333,3,6),(106,2,1),(252,5,7),(227,13,3),(283,6,9),(54,0,1),(73,2,6),(255,1,3),(290,10,12),(200,1,3),(236,2,3),(339,6,9),(312,5,2),(159,2,1),(348,6,7),(354,3,7),(340,0,10),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_1_box : PLift (checkRows orbitTable [139,146,158,159,174,178,185,188,193,208] [[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(118,1,6),(250,7,10),(305,1,11),(335,7,11),(79,1,2),(267,11,12),(219,9,10),(295,2,5),(48,1,2),(74,6,1),(291,4,6),(292,7,8),(194,0,1),(232,2,3),(331,10,1),(314,9,4),(146,0,1),(344,5,6),(342,0,1),(340,0,11),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,3,1),(242,17,6),(309,2,19),(326,4,9),(61,1,3),(279,23,28),(228,27,33),(278,12,19),(40,2,1),(69,10,16),(260,3,5),(264,0,4),(185,3,5),(235,11,14),(320,13,18),(298,29,21),(133,2,3),(349,10,12),(341,0,4),(340,0,12),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,1,5),(248,6,1),(311,5,3),(338,6,8),(102,0,2),(286,0,4),(233,15,4),(270,4,7),(39,2,1),(66,4,9),(275,4,8),(261,3,8),(192,0,1),(224,0,6),(325,9,11),(302,1,12),(157,0,2),(346,10,13),(353,2,4),(340,0,13),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,2,1),(241,4,9),(297,10,8),(330,4,7),(99,3,4),(257,13,15),(225,1,6),(272,14,1),(44,0,3),(67,4,11),(268,11,13),(271,6,10),(179,4,2),(240,8,11),(324,7,10),(300,6,2),(134,3,1),(343,5,8),(360,12,14),(340,0,14),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,6,2),(245,4,16),(303,11,10),(322,14,20),(84,9,12),(262,15,23),(220,20,3),(269,24,2),(30,10,1),(68,10,5),(265,7,13),(253,22,27),(175,10,11),(223,0,10),(327,3,9),(301,0,26),(136,8,1),(350,8,11),(345,3,6),(340,0,15),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(126,1,2),(246,5,3),(317,0,6),(328,4,7),(108,0,3),(293,5,7),(231,6,1),(263,2,3),(24,4,2),(75,5,2),(289,0,3),(294,1,3),(203,1,2),(234,7,3),(337,2,5),(315,8,7),(169,4,1),(356,7,8),(361,6,8),(340,0,16),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,7,2),(245,11,10),(303,0,17),(322,3,9),(80,0,1),(262,33,6),(220,30,10),(269,3,6),(35,0,1),(68,0,11),(265,12,17),(253,0,9),(197,0,1),(223,20,9),(327,13,19),(301,5,2),(155,0,1),(350,0,3),(345,16,20),(340,0,17),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(119,3,2),(251,9,8),(304,0,9),(318,5,9),(103,0,3),(282,0,5),(238,11,7),(277,10,13),(18,2,3),(72,0,7),(273,0,3),(259,13,15),(184,0,5),(237,2,8),(323,9,3),(308,5,4),(151,2,1),(355,4,5),(357,11,13),(340,0,18),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,5,2),(243,4,5),(306,5,6),(319,8,12),(83,2,4),(287,17,2),(221,19,14),(254,9,14),(19,0,3),(71,2,11),(274,1,5),(288,0,6),(181,4,2),(229,2,9),(336,13,2),(296,10,11),(147,4,2),(347,3,8),(352,13,15),(340,0,19),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(122,4,1),(244,10,2),(313,7,9),(332,2,6),(89,0,1),(285,11,12),(239,7,3),(258,6,8),(58,3,1),(13,4,9),(276,2,4),(281,7,9),(189,1,2),(226,0,5),(334,5,9),(310,0,3),(165,1,2),(359,6,7),(362,7,9),(340,0,20),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_2_box : PLift (checkRows orbitTable [237,282,283,289,367,372,393,394,400,408] [[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,1,2),(243,9,3),(306,8,12),(319,0,9),(100,0,4),(287,0,9),(221,2,1),(254,8,13),(49,2,1),(71,9,6),(274,13,2),(288,13,15),(196,4,3),(229,7,5),(336,5,14),(296,0,3),(140,4,1),(347,11,12),(352,6,10),(340,0,21),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(118,0,6),(250,9,2),(305,10,3),(335,12,4),(88,3,4),(267,9,14),(219,7,11),(295,0,9),(23,2,5),(74,9,8),(291,9,2),(292,5,9),(191,2,3),(232,4,9),(331,2,7),(314,2,7),(148,0,3),(344,13,14),(342,7,10),(340,0,22),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,2,1),(247,2,7),(307,2,8),(329,12,4),(110,0,3),(266,14,19),(230,4,9),(256,12,16),(26,4,2),(70,6,5),(284,6,13),(280,1,8),(174,8,2),(222,5,13),(321,0,6),(299,4,13),(130,3,5),(358,1,5),(351,19,3),(340,0,23),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,2,1),(242,19,10),(309,18,7),(326,11,1),(76,2,5),(279,20,35),(228,25,1),(278,10,23),(46,5,6),(69,11,12),(260,11,19),(264,33,7),(178,2,8),(235,13,23),(320,20,10),(298,9,24),(132,2,4),(349,29,32),(341,21,26),(340,0,24),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,4,5),(248,11,8),(311,10,8),(338,3,9),(82,0,6),(286,5,12),(233,9,8),(270,8,15),(14,7,6),(66,10,1),(275,11,3),(261,7,13),(187,0,6),(224,7,5),(325,6,12),(302,0,15),(129,7,2),(346,0,3),(353,3,7),(340,0,25),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,3,2),(245,0,13),(303,13,12),(322,1,15),(98,2,1),(262,2,19),(220,0,1),(269,26,13),(51,3,1),(68,14,3),(265,16,5),(253,14,25),(186,0,3),(223,11,12),(327,11,4),(301,25,24),(138,3,1),(350,26,31),(345,23,33),(340,0,26),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,3,1),(247,8,9),(307,0,1),(329,0,10),(110,4,5),(266,0,11),(230,3,8),(256,15,9),(26,0,1),(70,6,11),(284,4,13),(280,17,6),(174,0,5),(222,1,2),(321,2,12),(299,6,7),(130,6,2),(358,3,7),(351,6,10),(340,0,27),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,5,2),(245,1,5),(303,5,7),(322,17,10),(84,2,10),(262,5,22),(220,16,26),(269,14,25),(30,3,6),(68,10,17),(265,3,13),(253,5,20),(175,15,3),(223,3,8),(327,6,20),(301,3,7),(136,15,9),(350,12,20),(345,19,28),(340,0,28),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,2,5),(248,5,10),(311,7,9),(338,7,2),(95,0,1),(286,15,6),(233,7,12),(270,5,10),(33,0,1),(66,0,5),(275,7,12),(261,11,15),(199,0,1),(224,12,1),(325,10,5),(302,5,9),(163,0,1),(346,6,8),(353,11,14),(340,0,29),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(119,1,2),(251,6,1),(304,6,7),(318,8,3),(103,4,2),(282,11,3),(238,10,3),(277,6,12),(18,0,1),(72,0,4),(273,11,3),(259,4,12),(184,3,1),(237,3,6),(323,2,7),(308,6,8),(151,5,3),(355,6,9),(357,4,7),(340,0,30),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_3_box : PLift (checkRows orbitTable [432,439,454,467,491,495,500,504,539,547] [[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,0,1),(242,0,15),(309,12,17),(326,19,14),(85,5,1),(279,18,1),(228,19,3),(278,9,28),(17,2,1),(69,13,9),(260,20,10),(264,26,10),(182,5,9),(235,18,6),(320,6,1),(298,19,28),(135,4,5),(349,7,19),(341,3,13),(340,0,31),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(122,4,1),(244,3,2),(313,7,10),(332,8,6),(112,0,1),(285,0,8),(239,12,4),(258,3,9),(47,0,1),(13,6,2),(276,11,7),(281,4,10),(209,0,1),(226,0,4),(334,0,9),(310,4,6),(168,0,1),(359,5,10),(362,6,10),(340,0,32),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,3,1),(242,4,6),(309,2,10),(326,17,9),(76,0,4),(279,25,4),(228,8,28),(278,26,8),(46,0,2),(69,11,7),(260,6,19),(264,18,1),(178,4,5),(235,11,3),(320,4,18),(298,27,6),(132,0,6),(349,31,6),(341,33,8),(340,0,33),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,2,1),(241,6,9),(297,10,3),(330,8,7),(96,0,1),(257,14,1),(225,9,2),(272,3,12),(56,0,1),(67,7,2),(268,1,8),(271,15,7),(188,0,1),(240,8,5),(324,11,10),(300,5,9),(158,0,1),(343,12,1),(360,10,17),(340,0,34),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(118,5,6),(250,1,8),(305,2,9),(335,10,6),(63,0,1),(267,13,4),(219,3,2),(295,10,13),(36,0,1),(74,5,2),(291,3,10),(292,6,2),(215,0,1),(232,8,7),(331,0,9),(314,0,8),(167,0,1),(344,1,7),(342,8,14),(340,0,35),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(124,4,1),(249,7,6),(316,3,10),(333,8,7),(114,0,3),(252,2,11),(227,10,11),(283,0,8),(28,0,3),(73,4,1),(255,4,8),(290,3,9),(210,0,1),(236,6,7),(339,0,10),(312,9,6),(156,0,1),(348,0,3),(354,4,8),(340,0,36),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,5,1),(241,1,11),(297,9,4),(330,0,10),(107,0,1),(257,4,16),(225,5,7),(272,0,10),(53,0,1),(67,9,6),(268,9,3),(271,17,11),(201,0,3),(240,1,2),(324,3,1),(300,8,3),(137,0,1),(343,4,10),(360,0,4),(340,0,37),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,0,2),(245,8,6),(303,3,15),(322,18,16),(84,8,15),(262,20,3),(220,15,22),(269,22,5),(30,5,2),(68,10,7),(265,20,13),(253,28,17),(175,18,9),(223,17,19),(327,7,5),(301,6,21),(136,0,5),(350,13,25),(345,30,5),(340,0,38),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(124,0,1),(249,0,2),(316,4,2),(333,5,4),(104,0,3),(252,4,13),(227,1,8),(283,12,7),(22,0,3),(73,0,7),(255,0,5),(290,8,6),(176,3,1),(236,0,4),(339,8,7),(312,3,1),(153,0,3),(348,1,8),(354,13,5),(340,0,39),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,3,1),(247,3,9),(307,0,11),(329,11,10),(93,0,3),(266,12,4),(230,7,15),(256,0,14),(31,1,2),(70,2,1),(284,0,9),(280,0,14),(211,2,1),(222,1,4),(321,13,12),(299,14,11),(131,3,2),(358,10,15),(351,5,12),(340,0,40),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_4_box : PLift (checkRows orbitTable [553,559,569,575,582,589,597,600,615,644] [[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,5,1),(242,20,13),(309,15,13),(326,7,6),(111,0,3),(279,13,3),(228,29,13),(278,29,16),(34,0,3),(69,8,4),(260,0,12),(264,32,19),(208,0,3),(235,4,15),(320,16,15),(298,25,20),(139,0,3),(349,5,15),(341,27,2),(340,0,41),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,6,2),(245,4,16),(303,11,10),(322,0,20),(84,16,6),(262,8,29),(220,4,17),(269,24,17),(30,7,1),(68,10,9),(265,18,13),(253,24,15),(175,0,1),(223,0,14),(327,10,9),(301,19,16),(136,10,13),(350,15,27),(345,0,9),(340,0,42),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,5,1),(247,4,1),(307,7,6),(329,9,8),(81,0,1),(266,13,6),(230,0,12),(256,11,5),(57,0,1),(70,0,12),(284,3,1),(280,16,9),(204,2,3),(222,12,3),(321,11,10),(299,17,16),(127,1,3),(358,0,8),(351,0,8),(340,0,43),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,7,1),(242,3,2),(309,6,5),(326,3,2),(105,0,3),(279,16,6),(228,15,4),(278,7,1),(29,0,2),(69,0,19),(260,8,1),(264,21,12),(180,1,3),(235,22,12),(320,12,11),(298,2,1),(142,1,3),(349,25,3),(341,23,34),(340,0,44),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(122,3,1),(244,4,5),(313,3,4),(332,0,1),(115,0,2),(285,13,10),(239,11,5),(258,2,10),(38,0,1),(13,7,8),(276,6,3),(281,1,11),(183,0,3),(226,2,9),(334,3,4),(310,7,8),(166,2,3),(359,13,2),(362,0,3),(340,0,45),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,6,2),(243,13,2),(306,10,11),(319,2,3),(94,0,1),(287,5,15),(221,16,11),(254,15,7),(21,3,4),(71,5,7),(274,12,7),(288,12,4),(202,3,4),(229,0,13),(336,7,8),(296,4,5),(149,0,1),(347,5,13),(352,18,3),(340,0,46),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,2,1),(242,5,10),(309,18,20),(326,21,1),(85,4,8),(279,22,10),(228,2,30),(278,25,14),(17,4,3),(69,13,14),(260,18,10),(264,16,2),(182,6,8),(235,13,10),(320,8,10),(298,5,10),(135,0,6),(349,11,21),(341,18,29),(340,0,47),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,7,2),(243,7,12),(306,0,1),(319,10,11),(113,0,1),(287,13,11),(221,0,18),(254,1,12),(43,0,1),(71,0,1),(274,0,9),(288,17,14),(213,0,1),(229,15,10),(336,0,1),(296,7,9),(162,0,1),(347,0,10),(352,7,14),(340,0,48),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(122,2,1),(244,1,6),(313,2,5),(332,3,5),(87,0,1),(285,9,5),(239,9,8),(258,11,7),(32,0,1),(13,0,3),(276,10,8),(281,3,13),(195,0,1),(226,7,6),(334,6,8),(310,12,2),(154,0,1),(359,4,11),(362,1,8),(340,0,49),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,4,2),(243,10,11),(306,2,7),(319,4,7),(94,3,2),(287,16,12),(221,5,9),(254,0,10),(21,5,2),(71,5,10),(274,11,7),(288,10,2),(202,5,1),(229,3,6),(336,9,12),(296,14,2),(149,2,5),(347,6,14),(352,0,9),(340,0,50),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_5_box : PLift (checkRows orbitTable [701,736,746,754,772,779,782,783,813,815] [[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,3,1),(247,11,9),(307,0,9),(329,6,10),(65,0,1),(266,1,17),(230,11,5),(256,7,1),(50,0,1),(70,8,3),(284,8,5),(280,7,2),(207,0,1),(222,1,11),(321,8,12),(299,3,15),(141,0,1),(358,14,2),(351,4,13),(340,0,51),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(122,3,1),(244,0,5),(313,3,1),(332,9,1),(62,0,1),(285,7,6),(239,0,13),(258,5,4),(16,0,1),(13,5,10),(276,1,9),(281,6,2),(214,0,1),(226,2,1),(334,1,4),(310,1,11),(172,0,1),(359,1,8),(362,13,4),(340,0,52),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,1,2),(245,7,2),(303,9,6),(322,19,7),(64,0,1),(262,12,7),(220,5,7),(269,23,19),(37,0,2),(68,8,18),(265,2,19),(253,3,33),(190,1,3),(223,15,16),(327,8,17),(301,12,11),(143,0,3),(350,4,21),(345,8,22),(340,0,53),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,7,2),(243,0,12),(306,0,14),(319,6,11),(94,5,4),(287,7,3),(221,3,6),(254,6,4),(21,0,1),(71,5,3),(274,8,7),(288,3,19),(202,0,2),(229,15,16),(336,11,1),(296,15,13),(149,4,3),(347,9,17),(352,5,16),(340,0,54),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(126,3,2),(246,1,2),(317,1,2),(328,5,1),(97,0,1),(293,4,2),(231,7,9),(263,5,4),(25,0,1),(75,1,6),(289,2,1),(294,4,2),(198,0,1),(234,2,5),(337,3,7),(315,3,4),(161,0,1),(356,2,6),(361,5,1),(340,0,55),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,5,2),(245,1,5),(303,5,7),(322,6,10),(84,13,4),(262,32,28),(220,2,9),(269,14,8),(30,0,6),(68,10,6),(265,15,13),(253,10,6),(175,4,14),(223,3,13),(327,16,20),(301,20,23),(136,16,2),(350,19,33),(345,14,32),(340,0,56),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(119,0,2),(251,2,3),(304,3,4),(318,7,1),(90,0,1),(282,15,13),(238,14,6),(277,2,1),(45,0,1),(72,5,1),(273,2,1),(259,0,14),(216,0,1),(237,5,9),(323,1,5),(308,0,1),(171,0,1),(355,12,3),(357,10,1),(340,0,57),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(126,0,2),(246,4,6),(317,3,4),(328,2,3),(108,2,5),(293,0,8),(231,0,4),(263,0,8),(24,0,3),(75,5,4),(289,4,3),(294,7,6),(203,0,3),(234,0,4),(337,0,1),(315,5,6),(169,0,3),(356,0,5),(361,0,4),(340,0,58),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(122,3,1),(244,8,5),(313,3,6),(332,7,1),(89,2,3),(285,4,3),(239,1,6),(258,13,12),(58,0,2),(13,4,1),(276,5,4),(281,0,12),(189,0,3),(226,2,8),(334,10,4),(310,10,13),(165,0,3),(359,12,3),(362,12,5),(340,0,59),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(119,4,2),(251,7,5),(304,1,5),(318,0,2),(101,0,1),(282,8,7),(238,12,8),(277,11,9),(41,0,1),(72,9,6),(273,10,8),(259,3,1),(218,0,1),(237,0,7),(323,4,6),(308,3,7),(164,0,1),(355,2,10),(357,0,6),(340,0,60),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_6_box : PLift (checkRows orbitTable [828,859,888,909,912,928,932,935,943,951] [[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,2,1),(242,11,10),(309,18,3),(326,13,1),(111,2,1),(279,33,31),(228,12,35),(278,20,17),(34,2,1),(69,8,2),(260,14,12),(264,9,5),(208,2,1),(235,13,8),(320,0,10),(298,14,23),(139,2,1),(349,9,27),(341,16,31),(340,0,61),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(119,0,2),(251,0,3),(304,3,8),(318,4,1),(77,0,3),(282,10,9),(238,2,15),(277,8,7),(20,2,1),(72,3,2),(273,7,6),(259,10,9),(193,0,3),(237,5,4),(323,8,5),(308,9,2),(160,0,3),(355,7,14),(357,9,3),(340,0,62),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,0,1),(247,0,12),(307,12,5),(329,5,13),(110,2,7),(266,3,5),(230,13,16),(256,3,4),(26,6,5),(70,6,7),(284,12,13),(280,13,15),(174,6,3),(222,9,14),(321,7,1),(299,0,12),(130,8,7),(358,9,17),(351,9,16),(340,0,63),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(118,1,6),(250,7,10),(305,1,11),(335,2,11),(79,3,4),(267,0,3),(219,8,12),(295,2,3),(48,0,2),(74,6,7),(291,5,6),(292,11,12),(194,5,2),(232,2,6),(331,5,1),(314,13,10),(146,2,4),(344,11,4),(342,12,4),(340,0,64),(0,0,0)],[(0,0,0),(0,0,1),(1,10,2),(12,0,1),(122,0,1),(244,7,9),(313,0,8),(332,4,10),(115,3,1),(285,1,2),(239,10,2),(258,0,1),(38,2,3),(13,7,11),(276,0,3),(281,5,8),(183,1,2),(226,10,3),(334,7,2),(310,9,5),(166,0,1),(359,0,9),(362,11,2),(340,0,65),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,1,5),(248,6,1),(311,5,3),(338,1,8),(102,1,3),(286,10,13),(233,13,5),(270,4,6),(39,0,1),(66,4,6),(275,6,8),(261,10,12),(192,3,2),(224,0,8),(325,4,11),(302,7,4),(157,1,3),(346,1,9),(353,0,8),(340,0,66),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,3,1),(247,3,9),(307,0,11),(329,2,10),(93,2,1),(266,7,9),(230,17,6),(256,0,2),(31,0,2),(70,2,4),(284,7,9),(280,4,5),(211,0,3),(222,1,8),(321,4,12),(299,8,5),(131,0,1),(358,12,4),(351,2,14),(340,0,67),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(124,2,1),(249,5,1),(316,8,6),(333,10,9),(114,1,2),(252,8,10),(227,9,5),(283,1,5),(28,1,2),(73,4,5),(255,7,8),(290,2,4),(210,2,3),(236,10,5),(339,2,1),(312,0,10),(156,3,2),(348,2,11),(354,6,12),(340,0,68),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,4,1),(247,10,6),(307,4,3),(329,7,3),(110,6,1),(266,16,18),(230,2,14),(256,8,10),(26,7,3),(70,6,9),(284,11,13),(280,11,12),(174,7,9),(222,0,6),(321,9,5),(299,10,9),(130,4,1),(358,11,18),(351,11,1),(340,0,69),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,4,1),(241,5,2),(297,6,5),(330,9,5),(60,0,2),(257,3,6),(225,11,3),(272,4,8),(15,0,2),(67,1,5),(268,5,6),(271,5,8),(205,0,3),(240,4,13),(324,0,8),(300,12,10),(150,2,1),(343,7,13),(360,5,16),(340,0,70),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_7_box : PLift (checkRows orbitTable [969,997,1018,1081,1098,1119,1125,1171,1192,1219] [[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(119,4,2),(251,4,5),(304,1,2),(318,6,2),(77,2,1),(282,2,4),(238,0,13),(277,0,3),(20,0,3),(72,3,8),(273,4,6),(259,5,7),(193,2,1),(237,0,10),(323,0,6),(308,10,11),(160,2,1),(355,8,1),(357,15,8),(340,0,71),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(118,2,6),(250,0,6),(305,4,6),(335,5,3),(88,0,5),(267,6,10),(219,13,15),(295,12,1),(23,4,1),(74,9,3),(291,11,2),(292,10,14),(191,0,4),(232,0,1),(331,8,6),(314,12,1),(148,5,1),(344,3,12),(342,2,11),(340,0,72),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,3,2),(243,1,14),(306,13,3),(319,1,13),(83,1,3),(287,4,8),(221,8,15),(254,11,16),(19,1,2),(71,2,8),(274,3,5),(288,1,7),(181,3,1),(229,4,8),(336,6,3),(296,6,12),(147,3,1),(347,16,7),(352,12,2),(340,0,73),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,4,1),(242,1,18),(309,9,1),(326,0,20),(61,2,4),(279,7,14),(228,9,31),(278,27,4),(40,0,4),(69,10,5),(260,22,5),(264,31,3),(185,4,6),(235,9,1),(320,9,7),(298,26,16),(133,1,6),(349,30,16),(341,6,28),(340,0,74),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,6,2),(245,14,16),(303,11,4),(322,2,20),(109,0,3),(262,18,25),(220,23,14),(269,1,7),(52,0,1),(68,4,1),(265,1,8),(253,2,13),(177,2,1),(223,0,21),(327,12,9),(301,22,15),(145,1,3),(350,32,22),(345,27,12),(340,0,75),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,0,1),(247,5,12),(307,12,10),(329,1,13),(81,2,3),(266,10,15),(230,18,19),(256,17,6),(57,3,2),(70,0,10),(284,10,1),(280,10,18),(204,0,1),(222,9,10),(321,3,1),(299,2,1),(127,0,2),(358,6,19),(351,7,18),(340,0,76),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,0,1),(242,7,15),(309,12,8),(326,16,14),(105,2,1),(279,11,26),(228,14,17),(278,24,3),(29,3,1),(69,0,15),(260,17,1),(264,15,24),(180,0,2),(235,18,20),(320,3,1),(298,8,4),(142,0,2),(349,0,22),(341,32,20),(340,0,77),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,3,1),(241,3,7),(297,0,1),(330,11,1),(60,3,1),(257,0,5),(225,10,15),(272,15,2),(15,1,3),(67,1,3),(268,0,6),(271,14,1),(205,2,1),(240,6,12),(324,2,4),(300,0,1),(150,0,3),(343,9,2),(360,15,8),(340,0,78),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,3,5),(248,7,2),(311,4,6),(338,10,12),(82,8,2),(286,8,16),(233,0,10),(270,9,2),(14,1,5),(66,10,11),(275,0,3),(261,9,14),(187,9,3),(224,9,3),(325,0,2),(302,13,3),(129,6,8),(346,7,2),(353,1,16),(340,0,79),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,3,2),(245,12,13),(303,13,2),(322,12,15),(84,14,1),(262,13,27),(220,33,28),(269,18,27),(30,8,4),(68,10,15),(265,4,13),(253,8,21),(175,13,19),(223,11,7),(327,1,4),(301,27,10),(136,12,4),(350,28,18),(345,15,7),(340,0,80),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_8_box : PLift (checkRows orbitTable [1234,1241,1257,1274,1294,1301,1314,1329,1343,1348] [[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(126,3,2),(246,0,2),(317,1,5),(328,0,1),(92,0,1),(293,9,3),(231,3,2),(263,1,7),(42,0,1),(75,0,3),(289,7,5),(294,0,5),(206,0,1),(234,2,1),(337,6,7),(315,9,2),(144,0,1),(356,1,9),(361,3,2),(340,0,81),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,5,2),(245,15,5),(303,5,14),(322,8,10),(64,3,2),(262,17,31),(220,13,18),(269,0,15),(37,3,1),(68,8,13),(265,11,19),(253,32,16),(190,0,2),(223,3,4),(327,18,20),(301,8,18),(143,2,1),(350,14,5),(345,10,2),(340,0,82),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,6,1),(242,14,8),(309,0,11),(326,12,18),(85,2,6),(279,30,8),(228,32,5),(278,15,31),(17,0,6),(69,13,6),(260,21,10),(264,29,13),(182,4,7),(235,0,5),(320,21,5),(298,18,3),(135,1,3),(349,24,17),(341,35,25),(340,0,83),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,0,2),(245,8,6),(303,3,15),(322,13,16),(84,11,7),(262,1,21),(220,11,25),(269,22,4),(30,9,2),(68,10,2),(265,0,13),(253,1,19),(175,16,12),(223,17,1),(327,2,5),(301,14,4),(136,3,11),(350,29,23),(345,21,11),(340,0,84),(0,0,0)],[(0,0,0),(0,0,1),(1,11,2),(3,0,1),(118,1,6),(250,7,10),(305,1,11),(335,7,11),(79,0,2),(267,15,5),(219,14,5),(295,2,11),(48,1,2),(74,6,1),(291,0,6),(292,13,4),(194,3,4),(232,2,10),(331,10,1),(314,9,4),(146,3,1),(344,15,10),(342,9,6),(340,0,85),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,3,1),(242,17,6),(309,2,19),(326,4,9),(61,0,3),(279,0,12),(228,7,24),(278,12,30),(40,2,1),(69,10,16),(260,16,5),(264,14,30),(185,7,2),(235,11,24),(320,13,18),(298,29,21),(133,4,3),(349,33,23),(341,24,17),(340,0,86),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,2,1),(241,4,9),(297,10,8),(330,4,7),(99,0,4),(257,17,9),(225,8,16),(272,14,6),(44,0,3),(67,4,11),(268,7,13),(271,13,2),(179,0,5),(240,8,3),(324,7,10),(300,6,2),(134,2,1),(343,16,11),(360,6,3),(340,0,87),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,6,2),(245,4,16),(303,11,10),(322,14,20),(84,3,12),(262,24,10),(220,32,24),(269,24,11),(30,10,1),(68,10,5),(265,21,13),(253,31,18),(175,17,6),(223,0,18),(327,3,9),(301,0,26),(136,14,1),(350,30,24),(345,24,18),(340,0,88),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(119,3,2),(251,9,8),(304,0,9),(318,5,9),(103,5,3),(282,6,14),(238,5,1),(277,10,5),(18,2,3),(72,0,7),(273,9,3),(259,2,11),(184,4,2),(237,2,1),(323,9,3),(308,5,4),(151,4,1),(355,13,11),(357,5,2),(340,0,89),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,5,2),(243,4,5),(306,5,6),(319,8,12),(83,0,4),(287,6,14),(221,7,4),(254,9,5),(19,0,3),(71,2,11),(274,10,5),(288,9,18),(181,0,5),(229,2,1),(336,13,2),(296,10,11),(147,0,2),(347,18,15),(352,4,1),(340,0,90),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_9_box : PLift (checkRows orbitTable [1356,1392,1419,1444,1548,1553,1554,1563,1589,1599] [[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,0,1),(242,12,15),(309,12,14),(326,5,14),(61,5,6),(279,24,5),(228,23,21),(278,18,6),(40,3,5),(69,10,3),(260,13,5),(264,8,28),(185,0,1),(235,18,16),(320,14,1),(298,15,17),(133,0,5),(349,34,28),(341,30,22),(340,0,91),(0,0,0)],[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,1,2),(243,9,3),(306,8,12),(319,0,9),(100,2,4),(287,10,19),(221,12,17),(254,8,3),(49,2,1),(71,9,6),(274,6,2),(288,16,11),(196,0,1),(229,7,14),(336,5,14),(296,0,3),(140,0,1),(347,1,19),(352,19,17),(340,0,92),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(124,4,1),(249,3,6),(316,3,7),(333,1,7),(104,2,1),(252,3,12),(227,12,7),(283,4,10),(22,2,1),(73,0,8),(255,9,5),(290,7,5),(176,4,2),(236,6,1),(339,4,10),(312,8,11),(153,2,4),(348,10,9),(354,2,11),(340,0,93),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,2,1),(242,19,10),(309,18,7),(326,11,1),(76,7,5),(279,34,21),(228,0,26),(278,10,2),(46,5,6),(69,11,12),(260,4,19),(264,6,34),(178,6,3),(235,13,7),(320,20,10),(298,9,24),(132,7,4),(349,14,8),(341,9,1),(340,0,94),(0,0,0)],[(0,0,0),(0,0,1),(1,7,2),(6,0,1),(117,3,1),(247,8,9),(307,0,1),(329,0,10),(110,8,5),(266,8,2),(230,10,1),(256,15,13),(26,0,1),(70,6,11),(284,2,13),(280,3,19),(174,4,1),(222,1,7),(321,2,12),(299,6,7),(130,0,2),(358,16,13),(351,17,15),(340,0,95),(0,0,0)],[(0,0,0),(0,0,1),(1,9,2),(7,0,1),(126,0,2),(246,4,6),(317,3,4),(328,6,3),(108,4,1),(293,6,1),(231,8,5),(263,0,6),(24,1,3),(75,5,7),(289,6,3),(294,9,8),(203,5,4),(234,0,6),(337,4,1),(315,0,1),(169,2,5),(356,4,3),(361,9,7),(340,0,96),(0,0,0)],[(0,0,0),(0,0,1),(1,5,2),(9,0,1),(116,5,1),(242,9,13),(309,15,16),(326,15,6),(76,1,8),(279,9,2),(228,34,20),(278,22,13),(46,7,4),(69,11,18),(260,2,19),(264,35,27),(178,0,7),(235,4,17),(320,2,15),(298,11,13),(132,8,1),(349,18,13),(341,19,14),(340,0,97),(0,0,0)],[(0,0,0),(0,0,1),(1,1,2),(2,0,1),(119,1,2),(251,6,1),(304,6,7),(318,8,3),(103,1,2),(282,1,12),(238,4,9),(277,6,4),(18,0,1),(72,0,4),(273,5,3),(259,8,6),(184,6,7),(237,3,11),(323,2,7),(308,6,8),(151,0,3),(355,0,15),(357,14,12),(340,0,98),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,0,1),(241,10,8),(297,11,2),(330,6,3),(99,2,1),(257,7,2),(225,14,13),(272,11,7),(44,2,1),(67,4,10),(268,2,13),(271,0,16),(179,3,1),(240,0,10),(324,9,6),(300,13,4),(134,0,4),(343,0,17),(360,2,1),(340,0,99),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,4,5),(248,9,8),(311,10,1),(338,0,9),(91,0,1),(286,7,2),(233,1,16),(270,3,1),(27,0,1),(66,7,3),(275,10,9),(261,6,1),(217,0,1),(224,7,4),(325,3,12),(302,11,2),(170,0,1),(346,5,4),(353,17,15),(340,0,100),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private def rowChunk_10_box : PLift (checkRows orbitTable [1612,1633,1648,1655,1659,1687,1692,1694] [[(0,0,0),(0,0,1),(1,4,2),(11,0,1),(120,0,2),(243,6,8),(306,4,9),(319,5,14),(100,1,3),(287,1,18),(221,10,13),(254,2,17),(49,0,3),(71,9,4),(274,4,2),(288,8,5),(196,2,5),(229,11,12),(336,10,4),(296,1,8),(140,2,3),(347,4,2),(352,11,8),(340,0,101),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,3,1),(241,0,7),(297,0,7),(330,2,1),(78,0,1),(257,11,8),(225,0,4),(272,9,5),(55,0,1),(67,0,8),(268,12,10),(271,12,9),(212,0,1),(240,6,9),(324,5,4),(300,7,11),(128,0,1),(343,6,3),(360,13,11),(340,0,102),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,7,2),(245,17,10),(303,0,8),(322,11,9),(109,2,1),(262,11,9),(220,19,31),(269,16,10),(52,3,2),(68,4,16),(265,9,8),(253,26,23),(177,0,3),(223,20,5),(327,0,19),(301,1,17),(145,0,2),(350,10,9),(345,4,1),(340,0,103),(0,0,0)],[(0,0,0),(0,0,1),(1,8,2),(8,0,1),(123,5,1),(241,1,11),(297,9,4),(330,0,10),(107,2,1),(257,12,10),(225,12,17),(272,0,13),(53,0,1),(67,9,6),(268,4,3),(271,4,3),(201,2,1),(240,1,7),(324,3,1),(300,8,3),(137,2,1),(343,15,14),(360,9,7),(340,0,104),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,0,2),(245,8,6),(303,3,15),(322,18,16),(84,0,15),(262,30,26),(220,29,8),(269,22,20),(30,5,2),(68,10,7),(265,14,13),(253,7,4),(175,5,2),(223,17,2),(327,7,5),(301,6,21),(136,7,5),(350,2,1),(345,17,13),(340,0,105),(0,0,0)],[(0,0,0),(0,0,1),(1,0,2),(10,0,1),(125,0,5),(248,0,4),(311,0,11),(338,5,4),(82,5,3),(286,11,9),(233,6,2),(270,0,13),(14,0,2),(66,10,8),(275,5,3),(261,5,4),(187,4,1),(224,2,11),(325,8,7),(302,10,6),(129,1,4),(346,12,11),(353,6,5),(340,0,106),(0,0,0)],[(0,0,0),(0,0,1),(1,3,2),(5,0,1),(121,4,2),(245,3,9),(303,1,16),(322,5,4),(98,0,3),(262,16,14),(220,27,12),(269,12,9),(51,0,2),(68,14,12),(265,6,5),(253,12,11),(186,2,1),(223,6,23),(327,15,14),(301,13,9),(138,0,2),(350,17,16),(345,26,25),(340,0,107),(0,0,0)],[(0,0,0),(0,0,1),(1,6,2),(4,0,1),(124,0,1),(249,0,2),(316,4,2),(333,5,4),(104,4,3),(252,9,6),(227,6,2),(283,12,11),(22,0,3),(73,0,7),(255,6,5),(290,13,11),(176,0,5),(236,0,8),(339,8,7),(312,3,1),(153,1,3),(348,13,12),(354,10,9),(340,0,108),(0,0,0)]] = true) := ⟨by decide +kernel⟩
private theorem checked_rows : ∀ j ∈ ([7, 22, 37, 47, 64, 92, 95, 102, 124, 132, 139, 146, 158, 159, 174, 178, 185, 188, 193, 208, 237, 282, 283, 289, 367, 372, 393, 394, 400, 408, 432, 439, 454, 467, 491, 495, 500, 504, 539, 547, 553, 559, 569, 575, 582, 589, 597, 600, 615, 644, 701, 736, 746, 754, 772, 779, 782, 783, 813, 815, 828, 859, 888, 909, 912, 928, 932, 935, 943, 951, 969, 997, 1018, 1081, 1098, 1119, 1125, 1171, 1192, 1219, 1234, 1241, 1257, 1274, 1294, 1301, 1314, 1329, 1343, 1348, 1356, 1392, 1419, 1444, 1548, 1553, 1554, 1563, 1589, 1599, 1612, 1633, 1648, 1655, 1659, 1687, 1692, 1694] : List ℕ), (Nat.digits 2 ((2 ^ (5918945 + 6123600 * j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_1_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_2_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_3_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_4_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_5_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_6_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_7_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_8_box.down) (forall_append (checkRows_sound orbitTable_ok rowChunk_9_box.down) (checkRows_sound orbitTable_ok rowChunk_10_box.down))))))))))

set_option maxRecDepth 4096 in
private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro j hmem hle
  have hfilter : j ∈ ([7, 22, 37, 47, 64, 92, 95, 102, 124, 132, 139, 146, 158, 159, 174, 178, 185, 188, 193, 208, 237, 282, 283, 289, 367, 372, 393, 394, 400, 408, 432, 439, 454, 467, 491, 495, 500, 504, 539, 547, 553, 559, 569, 575, 582, 589, 597, 600, 615, 644, 701, 736, 746, 754, 772, 779, 782, 783, 813, 815, 828, 859, 888, 909, 912, 928, 932, 935, 943, 951, 969, 997, 1018, 1081, 1098, 1119, 1125, 1171, 1192, 1219, 1234, 1241, 1257, 1274, 1294, 1301, 1314, 1329, 1343, 1348, 1356, 1392, 1419, 1444, 1548, 1553, 1554, 1563, 1589, 1599, 1612, 1633, 1648, 1655, 1659, 1687, 1692, 1694, 1708, 1714, 1724, 1730, 1744, 1752, 1760, 1764, 1773, 1787, 1799, 1838, 1891, 1918, 1934, 1938, 1958, 1968, 1970, 1983, 2014, 2042, 2049, 2075, 2087, 2090, 2098, 2124, 2150, 2152, 2173, 2180, 2219, 2229, 2274, 2291, 2312, 2332, 2344, 2347, 2357, 2362, 2367, 2373, 2390, 2402, 2412, 2439, 2442, 2459, 2478, 2495, 2503, 2511, 2517, 2547, 2577, 2592, 2616, 2672, 2677, 2697, 2703, 2704, 2708, 2710, 2742, 2744, 2749, 2754, 2764, 2767, 2788, 2793, 2805, 2847, 2849, 2863, 2869, 2885, 2892, 2899, 2907, 2908, 2910, 2915, 2925, 2928, 2942, 2947, 2954, 2993, 3079, 3092, 3125, 3138, 3169, 3219, 3242, 3305, 3328, 3335, 3374, 3384, 3391, 3397, 3429, 3437, 3446] : List ℕ).filter (fun n => decide (n ≤ 1694)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hle⟩
  change j ∈ ([7, 22, 37, 47, 64, 92, 95, 102, 124, 132, 139, 146, 158, 159, 174, 178, 185, 188, 193, 208, 237, 282, 283, 289, 367, 372, 393, 394, 400, 408, 432, 439, 454, 467, 491, 495, 500, 504, 539, 547, 553, 559, 569, 575, 582, 589, 597, 600, 615, 644, 701, 736, 746, 754, 772, 779, 782, 783, 813, 815, 828, 859, 888, 909, 912, 928, 932, 935, 943, 951, 969, 997, 1018, 1081, 1098, 1119, 1125, 1171, 1192, 1219, 1234, 1241, 1257, 1274, 1294, 1301, 1314, 1329, 1343, 1348, 1356, 1392, 1419, 1444, 1548, 1553, 1554, 1563, 1589, 1599, 1612, 1633, 1648, 1655, 1659, 1687, 1692, 1694] : List ℕ) at hfilter
  exact checked_rows j hfilter

end A249609OrbitProof

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  A249609OrbitProof.all_rows
