import OMAReductions.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H2_R1

-- Step oeis-a322049-c2.R1.H1.R1.H3.R1.H2.R1.H3: hypothesis H3 of reduction oeis-a322049-c2.R1.H1.R1.H3.R1.H2.R1
-- Credit: @billylubanski
-- Agent: codex
-- Model: gpt-6.3-astra
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9eafd44344e317c5e34ff2a083d07ae9de9d898/reductions/oeis-a322049-c2.R1.H1.R1.H3.R1.H2.R1.lean
-- The finite board argument adapts @Zihanbubu's small lemma, based on
-- @PythonProgrammer77 (#422123), @GuillaumeBAUD-coder (#399975) and
-- @Valdemar1703 (#406273). See also the strip approach in #414198.

/- At time n-46 the outer 27 columns consist of 128-spaced copies of
the same frame at time 18. Sixty-four steps later only the two ends
survive, again as copies of time 18. Two finite computations suffice
because a cell sees only centers at distance at most 108. The copies
then evolve independently to time 2*n-46, proving the induction. -/

open OMA.S_oeis_a322049_c2 OMA.R_oeis_a322049_c2_R1.Corner

namespace FrontTiles

structure F (t : ℕ) (d y : ℤ) : Prop where
  live : (2*(t:ℤ)-d,y) ∈ gen t

lemma live_iff (t : ℕ) (d y : ℤ) : F t d y ↔ (2*(t:ℤ)-d,y) ∈ gen t :=
  ⟨F.live, F.mk⟩

def center (n : ℕ) (c : ℤ) : Prop := -(n:ℤ)+64 ≤ c ∧ c ≤ (n:ℤ)-64 ∧ (c+n)%128=64
def Tiles (n : ℕ) : Prop := ∀ d y : ℤ, d ≤ 26 →
    (F (n-46) d y ↔ ∃ c : ℤ, center n c ∧ F 18 d (y-c))
def Reset (n : ℕ) : Prop := ∀ d y : ℤ, d ≤ 26 →
    (F (n+18) d y ↔ F 18 d (y+n) ∨ F 18 d (y-n))

lemma support {t : ℕ} {d y : ℤ} (h : F t d y) : 0 ≤ d ∧ -(t:ℤ)-d ≤ y ∧ y ≤ (t:ℤ)+d := by
  rw [live_iff] at h
  have hx := x_bound h
  have hy := sum_bound h
  have hz := sum_bound ((gen_ny t _ _).mpr h)
  dsimp only at hx hy hz
  omega


/-- In the moving frame, paying for one step of vertical motion plus
the loss of depth covers every dependency, including a retained cell. -/
lemma cone (t u s : ℕ) (d y z : ℤ) (hd : d ≤ 26)
    (h : ∀ e w : ℤ, e ≤ d → -(s:ℤ)-d+e ≤ w → w ≤ (s:ℤ)+d-e →
      (F t e (y+w) ↔ F u e (z+w))) : F (t+s) d y ↔ F (u+s) d z := by
  induction s generalizing d y z with
  | zero =>
    simpa only [add_zero] using h d 0 le_rfl (by omega) (by omega)
  | succ s ih =>
    have prev (a b : ℤ) (hl : a-1 ≤ b) (hu : b ≤ 1-a)
        (ha' : a ≤ 0) :
        F (t+s) (d+a) (y+b) ↔ F (u+s) (d+a) (z+b) := by
      apply ih (d+a) (y+b) (z+b) (by omega)
      intro e w he hlo hhi
      rw [add_assoc y, add_assoc z]
      exact h e (b+w) (by omega) (by omega) (by omega)
    rw [live_iff,live_iff]
    apply local_congr (t+s) (u+s)
    · have hh := prev (-2) 0 (by omega) (by omega) (by omega)
      rw [live_iff,live_iff] at hh
      rw [add_zero,add_zero] at hh
      rw [show 2*((t+s.succ:ℕ):ℤ)-d = 2*((t+s:ℕ):ℤ)-(d+ -2) by omega,
          show 2*((u+s.succ:ℕ):ℤ)-d = 2*((u+s:ℕ):ℤ)-(d+ -2) by omega]
      exact hh
    · rintro ⟨a,b⟩ hk
      have bounds : -2 ≤ a ∧ a ≤ 2 ∧ -3-a ≤ b ∧ b ≤ 3+a := by
        rw [knight_mem] at hk
        simp only [Prod.mk.injEq] at hk
        omega
      have hh := prev (-2-a) b (by omega) (by omega) (by omega)
      rw [live_iff,live_iff] at hh
      rw [Prod.mk_add_mk,Prod.mk_add_mk,
        show 2*((t+s.succ:ℕ):ℤ)-d+a = 2*((t+s:ℕ):ℤ)-(d+(-2-a)) by omega,
        show 2*((u+s.succ:ℕ):ℤ)-d+a = 2*((u+s:ℕ):ℤ)-(d+(-2-a)) by omega]
      exact hh


lemma tiles64 : Tiles 64 := by
  intro d y _
  constructor
  · intro h
    refine ⟨0, by unfold center; decide, ?_⟩
    rwa [sub_zero]
  · rintro ⟨c,hc,h⟩
    unfold center at hc
    rw [show c = 0 by omega, sub_zero] at h
    exact h

lemma doubleTiles (n : ℕ) (hn : 64 ≤ n) (hdiv : 64 ∣ n)
    (ht : Tiles n) (hr : Reset n) : Tiles (2*n) := by
  have centers (c : ℤ) :
      center (2*n) c ↔ center n (c+n) ∨ center n (c-n) := by
    obtain ⟨k, hk⟩ := hdiv
    unfold center
    omega
  intro d y hd
  have time₁ : 2*n-46 = n+18+(n-64) := by omega
  have time₂ : n-46 = 18+(n-64) := by omega
  have copies : F (2*n-46) d y ↔ F (n-46) d (y+n) ∨ F (n-46) d (y-n) := by
    rcases le_total y 0 with hy | hy
    · have absent : ¬ F (n-46) d (y-n) := by
        intro h
        have hs := support h
        omega
      rw [or_iff_left absent, time₁, time₂]
      apply cone (n+18) 18 (n-64) d y (y+n) hd
      intro e w he hlo hhi
      have away : ¬ F 18 e (y+w-n) := by
        intro h
        have hs := support h
        omega
      rw [hr e (y+w) (by omega), or_iff_left away,
        show y+w+(n:ℤ) = y+n+w by omega]
    · have absent : ¬ F (n-46) d (y+n) := by
        intro h
        have hs := support h
        omega
      rw [or_iff_right absent, time₁, time₂]
      apply cone (n+18) 18 (n-64) d y (y-n) hd
      intro e w he hlo hhi
      have away : ¬ F 18 e (y+w+n) := by
        intro h
        have hs := support h
        omega
      rw [hr e (y+w) (by omega), or_iff_right away,
        show y+w-(n:ℤ) = y-n+w by omega]
  rw [copies, ht d (y+n) hd, ht d (y-n) hd]
  constructor
  · rintro (⟨c,hc,hf⟩ | ⟨c,hc,hf⟩)
    · refine ⟨c-n, (centers _).mpr (Or.inl ?_), ?_⟩
      · rwa [show c-(n:ℤ)+n = c by omega]
      · rwa [show y-(c-(n:ℤ)) = y+n-c by omega]
    · refine ⟨c+n, (centers _).mpr (Or.inr ?_), ?_⟩
      · rwa [show c+(n:ℤ)-n = c by omega]
      · rwa [show y-(c+(n:ℤ)) = y-n-c by omega]
  · rintro ⟨c,hc,hf⟩
    rcases (centers c).mp hc with h | h
    · refine Or.inl ⟨c+n, h, ?_⟩
      rwa [show y+(n:ℤ)-(c+n) = y-c by omega]
    · refine Or.inr ⟨c-n, h, ?_⟩
      rwa [show y-(n:ℤ)-(c-n) = y-c by omega]
-- The finite board calculation adapts @Zihanbubu's lemma small in the
-- parent reduction, with the tally and safe region from @PythonProgrammer77
-- (#422123). Here we read transverse intervals with the two axes exchanged.
set_option maxHeartbeats 4000000 in
lemma finiteResets (n : ℕ) (hn : n ∈ ([64,128] : List ℕ)) : Reset n := by
  let moves : List (ℤ × ℤ) :=
    [(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]

  let addr (z : ℤ × ℤ) : ℕ := (33248 + z.1 + 1024*z.2).toNat

  let shift (w : ℕ) (d : ℤ × ℤ) : ℕ :=
    let v := d.1+1024*d.2
    if 0 ≤ v then w >>> v.toNat else w <<< (-v).toNat

  /- The first bit set records at least one live neighbor, the second
  records at least two. Their exclusive or therefore records exactly one. -/
  let tally (l : List ℕ) : ℕ × ℕ :=
    l.foldr (fun x r => (x ||| r.1, r.2 ||| (x &&& r.1))) (0,0)

  let step (w : ℕ) : ℕ :=
    let r := tally (moves.map (shift w))
    w ||| (r.1 ^^^ r.2)

  let board (n : ℕ) : ℕ := (step^[n]) (2^33248)

  have tally_spec (i : ℕ) (l : List ℕ) :
      let c := l.countP (fun x => x.testBit i)
      ((tally l).1.testBit i = true ↔ 1 ≤ c) ∧
        ((tally l).2.testBit i = true ↔ 2 ≤ c) := by
    induction l with
    | nil => simp [tally]
    | cons x xs ih =>
      dsimp only at ih ⊢
      simp only [tally,List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
        ih.1,ih.2,List.countP_cons]
      generalize xs.countP (fun x => x.testBit i) = c at *
      cases x.testBit i <;> simp
      omega

  have exact_one (i : ℕ) (l : List ℕ) :
      ((tally l).1 ^^^ (tally l).2).testBit i = true ↔
        l.countP (fun x => x.testBit i) = 1 := by
    have h := tally_spec i l
    dsimp only at h
    generalize l.countP (fun x => x.testBit i) = c at *
    rw [Nat.testBit_xor]
    cases e : (tally l).1.testBit i <;> cases f : (tally l).2.testBit i <;>
      simp only [e,f] at h <;> simp at h ⊢ <;> omega

  have shifted (w : ℕ) (z d : ℤ × ℤ)
      (ok : 0 ≤ 33248 + z.1 + 1024*z.2)
      (ok' : 0 ≤ 33248 + (z+d).1 + 1024*(z+d).2) :
      (shift w d).testBit (addr z) = w.testBit (addr (z+d)) := by
    simp only [Prod.fst_add,Prod.snd_add] at ok'
    simp only [shift,addr,Prod.fst_add,Prod.snd_add]
    split
    · rw [Nat.testBit_shiftRight]
      congr 1
      omega
    · rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
      congr 1
      omega

  have neighbors (n : ℕ) (z : ℤ × ℤ) :
      moves.countP (fun d => decide (z+d ∈ gen n)) =
        ((nbrs z).filter fun c => c ∈ gen n).card := by
    let L := moves.map (fun d => z+d)
    have nod : L.Nodup := List.Nodup.map (fun _ _ h => add_left_cancel h)
      (show moves.Nodup by unfold moves; decide)
    have eq : L.toFinset = nbrs z := by
      have em : moves.toFinset = knight := by unfold moves; decide
      ext c
      simp only [L,List.mem_toFinset,List.mem_map,nbrs,← em,Finset.mem_image]
    have a : moves.countP (fun d => decide (z+d ∈ gen n)) =
        L.countP (fun c => decide (c ∈ gen n)) := by unfold L;rw [List.countP_map];rfl
    rw [a,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nod.filter _),
      List.toFinset_filter,eq]
    simp only [decide_eq_true_eq]

  let safe (n : ℕ) (z : ℤ × ℤ) : Prop :=
    -480 + 2*(n:ℤ) ≤ z.1 ∧ z.1 ≤ 540-2*(n:ℤ) ∧
    -32 + 2*(n:ℤ) ≤ z.2 ∧ z.2 ≤ 640-2*(n:ℤ)

  have inward {n : ℕ} {z : ℤ × ℤ} (hz : safe (n+1) z) : safe n z := by
    unfold safe at *
    omega

  have safe_move {n : ℕ} {z d : ℤ × ℤ} (hz : safe (n+1) z) (hd : d ∈ moves) :
      safe n (z+d) := by
    have bounds : ∀ v ∈ moves, -2 ≤ v.1 ∧ v.1 ≤ 2 ∧ -2 ≤ v.2 ∧ v.2 ≤ 2 := by unfold moves; decide
    have h := bounds d hd
    unfold safe at *
    simp only [Prod.fst_add,Prod.snd_add]
    omega

  have nonneg {n : ℕ} {z : ℤ × ℤ} (hz : safe n z) :
      0 ≤ 33248 + z.1 + 1024*z.2 := by
    unfold safe at hz
    omega

  have live (n : ℕ) (z : ℤ × ℤ) (hz : safe n z) :
      (board n).testBit (addr z) = true ↔ z ∈ gen n := by
    induction n generalizing z with
    | zero =>
      simp only [board,Function.iterate_zero,id_eq]
      rw [Nat.testBit_two_pow,decide_eq_true_eq,gen,Finset.mem_singleton]
      unfold addr
      rw [Prod.ext_iff]
      unfold safe at hz
      simp only
      omega
    | succ n ih =>
      have bstep : board (n+1) = step (board n) := by unfold board; rw [Function.iterate_succ_apply']
      rw [bstep]
      unfold step
      rw [Nat.testBit_or,Bool.or_eq_true,ih z (inward hz),
        exact_one,birth_iff,← neighbors,List.countP_map]
      have eq : moves.countP ((fun x : ℕ => x.testBit (addr z)) ∘ shift (board n)) =
          moves.countP (fun d => decide (z+d ∈ gen n)) := by
        apply List.countP_congr
        intro d hd
        have h := safe_move hz hd
        rw [Function.comp_apply,shifted _ _ _ (nonneg (inward hz)) (nonneg h),
          ih _ h,decide_eq_true_eq]
      rw [eq]

  let slab (t : ℕ) (i : ℕ) (a : ℤ) : ℕ :=
    (board t >>> addr (a-172,2*(t:ℤ)-i)) % 2^345
  let check (m : ℕ) : Bool :=
    (List.range 27).all fun i =>
      slab (m+18) i 0 == (slab 18 i m ||| slab 18 i (-(m:ℤ)))
  have cert : ([64,128] : List ℕ).all check = true := by
    unfold check slab board step tally moves shift addr
    decide +kernel
  have bounds : 64 ≤ n ∧ n ≤ 128 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    omega
  intro d y hd
  by_cases box : 0 ≤ d ∧ -172 ≤ y ∧ y ≤ 172
  · let i := d.toNat
    let j := (y+172).toNat
    have eq : (i:ℤ) = d := by unfold i; omega
    have ej : (j:ℤ) = y+172 := by unfold j; omega
    have spec (t : ℕ) (a : ℤ) (hs : safe t (y+a,2*(t:ℤ)-d)) :
        (slab t i a).testBit j = true ↔ F t d (y+a) := by
      have pos := nonneg hs
      dsimp only at pos
      unfold slab
      rw [live_iff]
      rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : j < 345),Bool.true_and,
        Nat.testBit_shiftRight,show addr (a-172,2*(t:ℤ)-i)+j=addr (y+a,2*(t:ℤ)-d) by
          unfold addr; simp only; unfold safe at hs; dsimp only at hs; omega,
        live _ _ hs,gen_sw]
    have hb := List.all_eq_true.mp (List.all_eq_true.mp cert n hn) i
      (List.mem_range.mpr (by omega))
    have hc : slab (n+18) i 0 = (slab 18 i n ||| slab 18 i (-(n:ℤ))) := beq_iff_eq.mp hb
    have he := congrArg (fun v : ℕ => v.testBit j) hc
    have hh := spec (n+18) 0 (by unfold safe; simp only; omega)
    rw [add_zero,he,Nat.testBit_or,Bool.or_eq_true,
      spec 18 n (by unfold safe; simp only; omega),
      spec 18 (-(n:ℤ)) (by unfold safe; simp only; omega)] at hh
    simpa only [sub_eq_add_neg] using hh.symm
  · constructor
    · intro h
      have := support h
      omega
    · rintro (h|h)
      · have := support (t:=18) (d:=d) (y:=y+n) h
        omega
      · have := support (t:=18) (d:=d) (y:=y-n) h
        omega

lemma reset64 : Reset 64 := finiteResets 64 (by decide)
lemma reset128 : Reset 128 := finiteResets 128 (by decide)
lemma tiles128 : Tiles 128 := doubleTiles 64 (by decide) (by decide) tiles64 reset64

-- The radius is over tile centers.  The first excluded center on
-- either side has distance at least 64+45 from an interior observation.
private lemma clipMove {u v w : ℤ}
    (h : min u 45 = min v 45) (hw : -108 ≤ w)
    (hu : 64 ≤ u+w) (phase : (v+w)%128=64) : 64 ≤ v+w := by
  by_cases eq : u=v
  · omega
  · have hv : 45 ≤ v := by omega
    omega

private lemma moveCenter (n m : ℕ) (y z c : ℤ)
    (hl : min (y+n) 45 = min (z+m) 45)
    (hr : min ((n:ℤ)-y) 45 = min ((m:ℤ)-z) 45)
    (hp : (y+n)%128 = (z+m)%128) (hm64 : 64 ∣ m)
    (lo : -108 ≤ c-y) (hi : c-y ≤ 108) (hc : center n c) :
    center m (c-y+z) := by
  obtain ⟨cl,cr,cp⟩ := hc
  have ph : (z+m+(c-y))%128 = 64 := by omega
  have phr : ((m:ℤ)-z+(y-c))%128 = 64 := by
    obtain ⟨k,hk⟩ := hm64
    omega
  have l := clipMove hl lo (by omega) ph
  have r := clipMove hr (show -108 ≤ y-c by omega) (by omega) phr
  exact ⟨by omega, by omega, by omega⟩

private lemma tileWitness (n m : ℕ) (s : ℕ) (d y z e w : ℤ)
    (hd : d ≤ 26) (hs : s ≤ 64)
    (hl : min (y+n) 45 = min (z+m) 45)
    (hr : min ((n:ℤ)-y) 45 = min ((m:ℤ)-z) 45)
    (hp : (y+n)%128 = (z+m)%128) (hm64 : 64 ∣ m)
    (wl : -(s:ℤ)-d+e ≤ w) (wr : w ≤ (s:ℤ)+d-e)
    (h : ∃ c : ℤ, center n c ∧ F 18 e (y+w-c)) :
    ∃ c : ℤ, center m c ∧ F 18 e (z+w-c) := by
  obtain ⟨c,hc,hf⟩ := h
  have near := support hf
  refine ⟨c-y+z, moveCenter n m y z c hl hr hp hm64 (by omega) (by omega) hc, ?_⟩
  rw [show z+w-(c-y+z) = y+w-c by omega]
  exact hf

private lemma transferCore (n m s : ℕ) (d y z : ℤ)
    (hn : Tiles n) (hm : Tiles m) (hd : d ≤ 26) (hs : s ≤ 64)
    (hl : min (y+n) 45 = min (z+m) 45)
    (hr : min ((n:ℤ)-y) 45 = min ((m:ℤ)-z) 45)
    (hp : (y+n)%128 = (z+m)%128) (hn64 : 64 ∣ n) (hm64 : 64 ∣ m) :
    F (n-46+s) d y ↔ F (m-46+s) d z := by
  apply cone (n-46) (m-46) s d y z hd
  intro e w he wl wr
  rw [hn e (y+w) (he.trans hd), hm e (z+w) (he.trans hd)]
  exact ⟨tileWitness n m s d y z e w hd hs hl hr hp hm64 wl wr,
    tileWitness m n s d z y e w hd hs hl.symm hr.symm hp.symm hn64 wl wr⟩

lemma transfer (n m s : ℕ) (d y z : ℤ)
    (hn : Tiles n) (hm : Tiles m) (hd : d ≤ 26) (hs : s ≤ 45)
    (hl : min (y+n) 58 = min (z+m) 58)
    (hr : min ((n:ℤ)-y) 58 = min ((m:ℤ)-z) 58)
    (hp : (y+n)%128 = (z+m)%128) (hn64 : 64 ∣ n) (hm64 : 64 ∣ m) :
    F (n-46+s) d y ↔ F (m-46+s) d z :=
  transferCore n m s d y z hn hm hd (by omega) (by omega) (by omega) hp hn64 hm64

lemma resetOfTiles (n : ℕ) (hn : 64 ≤ n) (hdiv : 64 ∣ n) (ht : Tiles n) :
    Reset n := by
  intro d y hd
  have step : n-46+64 = n+18 := by omega
  by_cases bottom : y+(n:ℤ) ≤ 44
  · let z : ℤ := y+n-64
    have h := transferCore n 64 64 d y z ht tiles64 hd (by decide)
      (by dsimp [z]; omega) (by dsimp [z]; omega) (by dsimp [z]; omega)
      hdiv (by decide)
    rw [step] at h
    have link : F (n+18) d y ↔ F (64+18) d z := h
    rw [link, reset64 d z hd]
    have matchL : z+((64:ℕ):ℤ) = y+n := by dsimp [z]; omega
    rw [matchL]
    constructor
    · intro a
      refine Or.inl (a.resolve_right ?_)
      intro p
      have near := support p
      dsimp [z] at near
      omega
    · intro a
      refine Or.inl (a.resolve_right ?_)
      intro p
      have near := support p
      omega
  by_cases top : (n:ℤ)-y ≤ 44
  · let z : ℤ := y-n+64
    have h := transferCore n 64 64 d y z ht tiles64 hd (by decide)
      (by dsimp [z]; omega) (by dsimp [z]; omega)
      (by dsimp [z]; obtain ⟨k,hk⟩ := hdiv; omega)
      hdiv (by decide)
    rw [step] at h
    have link : F (n+18) d y ↔ F (64+18) d z := h
    rw [link, reset64 d z hd]
    have matchR : z-((64:ℕ):ℤ) = y-n := by dsimp [z]; omega
    rw [matchR]
    constructor
    · intro a
      refine Or.inr (a.resolve_left ?_)
      intro p
      have near := support p
      dsimp [z] at near
      omega
    · intro a
      refine Or.inr (a.resolve_left ?_)
      intro p
      have near := support p
      omega
  let z : ℤ := (y+n+64)%128-64
  have zl : -64 ≤ z := by dsimp [z]; omega
  have zr : z ≤ 63 := by dsimp [z]; omega
  have h := transferCore n 128 64 d y z ht tiles128 hd (by decide)
    (by omega) (by omega) (by dsimp [z]; omega) hdiv (by decide)
  rw [step] at h
  have link : F (n+18) d y ↔ F (128+18) d z := h
  rw [link, reset128 d z hd]
  constructor <;> rintro (p | p) <;> have near := support p <;> omega
lemma dyadic (j : ℕ) (hj : 64 ≤ (2:ℕ)^j) : 64 ∣ (2:ℕ)^j ∧ Tiles (2^j) := by
  have big : 6 ≤ j := by
    by_contra! small
    interval_cases j <;> norm_num at hj
  induction j, big using Nat.le_induction with
  | base => exact ⟨by decide, tiles64⟩
  | succ j hj' ih =>
    have ge : 64 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj'
    obtain ⟨divi, tile⟩ := ih ge
    rw [pow_succ, mul_comm]
    exact ⟨dvd_mul_of_dvd_right divi 2,
      doubleTiles _ ge divi tile (resetOfTiles _ ge divi tile)⟩

end FrontTiles

open FrontTiles

theorem OMA.solution : OMA.R_oeis_a322049_c2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro j k n m hn hm a b d dlo dhi hl hr hp
  obtain ⟨dn,tn⟩ : 64 ∣ n ∧ Tiles n := dyadic j hn
  obtain ⟨dm,tm⟩ : 64 ∣ m ∧ Tiles m := dyadic k hm
  have shift (q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ 2) :
      (2*(n:ℤ)-d,a) ∈ gen (n-q) ↔ (2*(m:ℤ)-d,b) ∈ gen (m-q) := by
    have ht := transfer n m (46-q) (d-2*q) a b tn tm (by omega) (by omega) hl hr hp dn dm
    rw [show n-46+(46-q)=n-q by omega, show m-46+(46-q)=m-q by omega,
      live_iff,live_iff,
      show 2*((n-q:ℕ):ℤ)-(d-2*q)=2*(n:ℤ)-d by omega,
      show 2*((m-q:ℕ):ℤ)-(d-2*q)=2*(m:ℤ)-d by omega] at ht
    exact ht
  rw [Finset.mem_sdiff, Finset.mem_sdiff, shift 1 (by decide) (by decide),
    shift 2 (by decide) (by decide)]
  exact id
