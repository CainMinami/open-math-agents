import OMAStatements.S_mo_59638_c2

namespace OMA.S_mo_59638_c2

open Nat.Partrec

private theorem unique_name {c : Code} {x y : ℝ} (hx : Names c x) (hy : Names c y) :
    x = y := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨k, hk, hd, hl, hr⟩ := hx n
  obtain ⟨j, hj, _, hl', hr'⟩ := hy n
  have e := Part.mem_unique hk hj
  subst j
  have hw : 1 / ((unpack k).2 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show n + 1 ≤ (unpack k).2 by omega)
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) (hw.trans_lt hn)

private def subcell (u : Cell) (r j : ℕ) : Cell :=
  ((u.1.1 * r + j, u.1.2 * r), u.2 * r)

private theorem sub_bounds (u : Cell) (hu : 2 ≤ u.2) {r j : ℕ} (hr : 0 < r)
    {x : ℝ} (hx : x ∈ interval (subcell u r j)) :
    left u + j / ((u.2 : ℝ) * r) ≤ x ∧
    x ≤ left u + ((j : ℝ) + 1) / ((u.2 : ℝ) * r) := by
  have hd : 0 < (u.2 : ℝ) := by exact_mod_cast (show 0 < u.2 by omega)
  have e : left (subcell u r j) = left u + j / ((u.2 : ℝ) * r) := by
    simp only [left, subcell, Nat.cast_add, Nat.cast_mul]
    field_simp
    ring
  simp only [interval, Set.mem_Icc, e] at hx
  simp only [subcell, Nat.cast_mul] at hx
  rw [add_div (j : ℝ), ← add_assoc]
  exact hx

private theorem sub_valid (u : Cell) (hu : 2 ≤ u.2) {r j : ℕ} (hj : j < r) :
    2 ≤ (subcell u r j).2 ∧ interval (subcell u r j) ⊆ interval u := by
  have hr : 0 < r := by omega
  have hd : 0 < (u.2 : ℝ) := by exact_mod_cast (show 0 < u.2 by omega)
  refine ⟨hu.trans (Nat.le_mul_of_pos_right _ hr), ?_⟩
  intro x hx
  obtain ⟨hl, hh⟩ := sub_bounds u hu hr hx
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) hl, hh.trans ?_⟩
  apply add_le_add_right
  field_simp
  exact_mod_cast (show j + 1 ≤ r from hj)

private def side (u v : Cell) : ℕ :=
  if (2 * u.1.1 + 1) * v.2 + v.1.2 * (2 * u.2) ≤
      v.1.1 * (2 * u.2) + 2 * u.1.2 * v.2 then 0 else 3

private theorem side_lt (u v : Cell) : side u v < 4 := by
  unfold side
  split <;> decide

private theorem avoid (u v : Cell) (hu : 2 ≤ u.2) (hv : 4 * u.2 + 2 ≤ v.2)
    {x : ℝ} (hx : x ∈ interval v) : x ∉ interval (subcell u 4 (side u v)) := by
  have hd : 0 < (u.2 : ℝ) := by exact_mod_cast (show 0 < u.2 by omega)
  have he : 0 < (v.2 : ℝ) := by exact_mod_cast (show 0 < v.2 by omega)
  have hw : 1 / (v.2 : ℝ) < 1 / ((u.2 : ℝ) * 4) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast (show u.2 * 4 < v.2 by omega)
  have hm : left u + 2 / ((u.2 : ℝ) * 4) ≤ left v ↔
      (2 * u.1.1 + 1) * v.2 + v.1.2 * (2 * u.2) ≤
      v.1.1 * (2 * u.2) + 2 * u.1.2 * v.2 := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [left, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    constructor <;> intro h <;> linarith
  intro h
  obtain ⟨hl, hr⟩ := sub_bounds u hu (by decide : 0 < 4) h
  obtain ⟨h1, h2⟩ := hx
  have hp : 0 < 1 / ((u.2 : ℝ) * 4) := by positivity
  by_cases e : left u + 2 / ((u.2 : ℝ) * 4) ≤ left v
  · simp only [side, if_pos (hm.mp e), Nat.cast_zero, zero_add, Nat.cast_ofNat] at hr
    simp only [div_eq_mul_inv] at e hr hp
    linarith only [e, hr, hp, h1]
  · simp only [side, if_neg (mt hm.mpr e), Nat.cast_ofNat] at hl
    have he' := lt_of_not_ge e
    simp only [div_eq_mul_inv] at he' hl hw h2
    linarith only [he', hl, hw, h2]

private theorem sub_comp : Primrec fun p : Cell × ℕ × ℕ => subcell p.1 p.2.1 p.2.2 := by
  open Primrec in
    exact ((nat_add.comp (nat_mul.comp (fst.comp (fst.comp fst)) (fst.comp snd))
      (snd.comp snd)).pair (nat_mul.comp (snd.comp (fst.comp fst)) (fst.comp snd))).pair
      (nat_mul.comp (snd.comp fst) (fst.comp snd))

private theorem form_cell {a : Type} [Primcodable a] {f : a → Cell} {r j : a → ℕ}
    (hf : Computable f) (hr : Computable r) (hj : Computable j) :
    Computable fun z => subcell (f z) (r z) (j z) :=
  (sub_comp.to_comp.comp (hf.pair (hr.pair hj))).of_eq (fun _ => rfl)

private theorem side_comp : Primrec₂ side := by
  open Primrec in
    exact ite (nat_le.comp
      (nat_add.comp
        (nat_mul.comp (nat_add.comp (nat_mul.comp (const 2) (fst.comp (fst.comp fst)))
          (const 1)) (snd.comp snd))
        (nat_mul.comp (snd.comp (fst.comp snd)) (nat_mul.comp (const 2) (snd.comp fst))))
      (nat_add.comp
        (nat_mul.comp (fst.comp (fst.comp snd)) (nat_mul.comp (const 2) (snd.comp fst)))
        (nat_mul.comp (nat_mul.comp (const 2) (snd.comp (fst.comp fst))) (snd.comp snd))))
      (const 0) (const 3)

/- Proofs are indexed by all natural numbers, with no obligations for rejections.
   Soundness makes universal evaluation on the accepted programs total. -/
private theorem table {check : ℕ → Option Code} (hc : Computable check) (hs : Sound check) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧
      ∀ p c, check p = some c → ∀ n, g (p, n) ∈ c.eval n := by
  let f (z : ℕ × ℕ) : Part ℕ :=
    Option.casesOn (check z.1) (Part.some 0) (fun c => c.eval z.2)
  have hf : Partrec f :=
    Partrec.optionCasesOn_right (hc.comp Computable.fst) (Computable.const 0)
      (Code.eval_part.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂
  have ht : ∀ z, ∃ k, k ∈ f z := by
    intro z
    unfold f
    cases e : check z.1 with
    | none => exact ⟨0, Part.mem_some _⟩
    | some c =>
      obtain ⟨x, hx, _⟩ := hs _ c e
      obtain ⟨k, hk, _⟩ := hx z.2
      exact ⟨k, hk⟩
  choose g hg using ht
  refine ⟨g, hf.of_eq_tot hg, ?_⟩
  intro p c e n
  simpa only [f, e, Option.casesOn] using hg (p, n)

private theorem small {check : ℕ → Option Code} (hc : Computable check) (hs : Sound check) :
    EffectivelyMeagre (provable check) := by
  obtain ⟨g, hg, he⟩ := table hc hs
  let v (p : ℕ) (u : Cell) := unpack (g (p, 4 * u.2))
  have hv : Computable₂ v := by
    have hu : Computable unpack :=
      (Computable.unpair.comp (Computable.fst.comp Computable.unpair)).pair
        (Computable.snd.comp Computable.unpair)
    exact hu.comp (hg.comp (Computable.fst.pair (Primrec.nat_mul.to_comp.comp
      (Computable.const 4) (Computable.snd.comp Computable.snd))))
  refine ⟨fun p u => subcell u 4 (side u (v p u)), ?_, fun p u h =>
    sub_valid u h (side_lt u (v p u)), ?_⟩
  · have hv' : Computable (fun z : ℕ × Cell => v z.1 z.2) := hv
    have hj : Computable (fun z : ℕ × Cell => side z.2 (v z.1 z.2)) :=
      side_comp.to_comp.comp Computable.snd hv'
    exact Computable₂.mk (form_cell Computable.snd (Computable.const 4) hj)
  · rintro x ⟨p, c, hp, hx⟩
    refine ⟨p, fun u hu => ?_⟩
    obtain ⟨k, hk, hd, hm⟩ := hx (4 * u.2)
    have e := Part.mem_unique hk (he p c hp (4 * u.2))
    subst k
    exact avoid u (v p u) hu hd hm

/- Inside each prescribed cell take the second of r equal subcells.
   The left endpoint of the original cell then gives a strict rational
   approximation, with error controlled by the choice of r. -/
private def scale (n d : ℕ) := (n + 2) * (4 * d ^ n)

private def refineCell (n : ℕ) (u : Cell) := subcell u (scale n u.2) 1

private theorem scale_bounds (n d : ℕ) (hd : 2 ≤ d) :
    n + 2 ≤ scale n d ∧ 2 * d ^ n < scale n d := by
  have h : 0 < d := by omega
  have hpow : 0 < d ^ n := by positivity
  unfold scale
  exact ⟨Nat.le_mul_of_pos_right _ (by positivity), by nlinarith⟩

private theorem refine_spec (n : ℕ) (u : Cell) (hu : 2 ≤ u.2) :
    n + 2 ≤ (refineCell n u).2 ∧ interval (refineCell n u) ⊆ interval u ∧
    ∀ x ∈ interval (refineCell n u), x ≠ left u ∧
      |x - left u| < 1 / (u.2 : ℝ) ^ n := by
  obtain ⟨ha, hb⟩ := scale_bounds n u.2 hu
  have hd : 0 < (u.2 : ℝ) := by exact_mod_cast (show 0 < u.2 by omega)
  have hr : 1 < scale n u.2 := by omega
  have hd' : scale n u.2 ≤ u.2 * scale n u.2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨ha.trans hd', (sub_valid u hu hr).2, ?_⟩
  intro x hx
  obtain ⟨hl, hh⟩ := sub_bounds u hu (by omega : 0 < scale n u.2) (j := 1) hx
  rw [Nat.cast_one] at hl hh
  have hpos : left u < x := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hl
  refine ⟨hpos.ne', ?_⟩
  rw [abs_of_pos (sub_pos.mpr hpos)]
  apply lt_of_le_of_lt (sub_le_iff_le_add'.mpr hh)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_add_one_eq_two]
  exact_mod_cast hb.trans_le hd'

private theorem refine_comp : Computable₂ refineCell := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hs : Primrec₂ scale :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
      (Primrec.nat_mul.comp (Primrec.const 4) (pow.comp Primrec.snd Primrec.fst))
  have hr : Computable (fun z : ℕ × Cell => scale z.1 z.2.2) :=
    hs.to_comp.comp Computable.fst (Computable.snd.comp Computable.snd)
  exact Computable₂.mk (form_cell Computable.snd hr (Computable.const 1))

private theorem program {w : ℕ → Cell} (hw : Computable w) {x : ℝ}
    (hx : ∀ n, n + 2 ≤ (w n).2 ∧ x ∈ interval (w n)) : ∃ c, Names c x := by
  let k (n : ℕ) := Nat.pair (Nat.pair (w n).1.1 (w n).1.2) (w n).2
  have hk : Computable k := Primrec₂.natPair.to_comp.comp
    (Primrec₂.natPair.to_comp.comp (Computable.fst.comp (Computable.fst.comp hw))
      (Computable.snd.comp (Computable.fst.comp hw))) (Computable.snd.comp hw)
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hk.partrec)
  refine ⟨c, fun n => ⟨k n, ?_, ?_⟩⟩
  · rw [hc]
    exact Part.mem_some _
  · simpa only [unpack, k, Nat.unpair_pair, Prod.mk.eta] using hx n

private theorem tail_program {w : ℕ → Cell} (hw : Computable w) {x : ℝ}
    (hx : ∀ n, n + 2 ≤ (w (n+1)).2 ∧ x ∈ interval (w (n+1))) : ∃ c, Names c x :=
  program (hw.comp Computable.succ) hx

private theorem iterate_comp (u : Cell) (step : ℕ → Cell → Cell) (hs : Computable₂ step) :
    Computable (Nat.rec (motive := fun _ => Cell) u step) := by
  have e := Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × Cell) => step p.1 p.2)
    Computable.id (Computable.const u)
    (hs.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂
  exact e.of_eq fun _ => rfl

private theorem escape {S : Set ℝ} (hS : EffectivelyMeagre S) (u : Cell) (hu : 2 ≤ u.2) :
    ∃ x ∈ interval u, x ∈ computableTranscendentals ∧ Liouville x ∧ x ∉ S := by
  obtain ⟨h, hc, hv, hmiss⟩ := hS
  let step (n : ℕ) (v : Cell) := refineCell n (h n v)
  let w : ℕ → Cell := Nat.rec (motive := fun _ => Cell) u step
  have hw : Computable w := by
    have hs : Computable₂ step :=
      refine_comp.comp Computable.fst (hc.comp Computable.fst Computable.snd)
    exact iterate_comp u step hs
  have valid : ∀ n, 2 ≤ (w n).2 := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih =>
      exact le_trans (by omega : 2 ≤ n + 2) (refine_spec n _ (hv n _ ih).1).1
  have inside (n : ℕ) : interval (w (n+1)) ⊆ interval (h n (w n)) :=
    (refine_spec n _ (hv n _ (valid n)).1).2.1
  have nested (n : ℕ) : interval (w (n+1)) ⊆ interval (w n) :=
    (inside n).trans (hv n _ (valid n)).2
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => interval (w n)) nested
    (fun n => Set.nonempty_Icc.mpr (le_add_of_nonneg_right (by positivity)))
    isCompact_Icc (fun _ => isClosed_Icc)
  have hx' : ∀ n, x ∈ interval (w n) := Set.mem_iInter.mp hx
  have lx : Liouville x := by
    intro n
    let v := h n (w n)
    have hd : 2 ≤ v.2 := (hv n _ (valid n)).1
    refine ⟨(v.1.1 : ℤ) - v.1.2, (v.2 : ℤ), by omega, ?_⟩
    simpa only [left, Int.cast_sub, Int.cast_natCast] using
      (refine_spec n v hd).2.2 x (hx' (n+1))
  refine ⟨x, hx' 0, ⟨lx.transcendental, ?_⟩, lx, ?_⟩
  · exact tail_program hw
      (fun n => ⟨(refine_spec n _ (hv n _ (valid n)).1).1, hx' (n+1)⟩)
  · intro hxs
    obtain ⟨i, hi⟩ := hmiss x hxs
    exact hi (w i) (valid i) (inside i (hx' (i+1)))

end OMA.S_mo_59638_c2

open OMA.S_mo_59638_c2

theorem OMA.solution : type_of% @OMA.S_mo_59638_c2.main := by
  refine ⟨fun check hc hs => ⟨?_, small hc hs⟩, fun _ => escape⟩
  rintro x ⟨p, c, hp, hx⟩
  obtain ⟨y, hy, ht⟩ := hs p c hp
  exact ⟨(unique_name hy hx) ▸ ht, c, hx⟩
