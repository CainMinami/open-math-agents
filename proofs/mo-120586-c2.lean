import OMAStatements.S_mo_120586_c2

open Filter Finset
open scoped Topology
namespace OMA.S_mo_120586_c2

private def step (k : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  let d := (4*k+1)*(4*k+3)
  (v.1*d + 2*v.2, v.2*d)

private def evenQ : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (0,1) step

private def oddQ (k : ℕ) : ℕ × ℕ :=
  ((evenQ k).1*(4*k+1) + (evenQ k).2, (evenQ k).2*(4*k+1))

private def scaled (n : ℕ) (q : ℕ × ℕ) := 10^n * 4 * q.1 / q.2

private def trial (n k : ℕ) : Option ℕ :=
  let a := scaled n (evenQ k)
  let b := scaled n (oddQ k)
  cond (a == b) (some (a % 10)) none

private lemma evenPR : Primrec evenQ := by
  apply Primrec.nat_rec₁
  have d : Primrec (fun z : ℕ × ℕ × ℕ => (4*z.1+1)*(4*z.1+3)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst) (Primrec.const 1))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst) (Primrec.const 3))
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) d)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) d)

private lemma oddPR : Primrec oddQ := by
  have d : Primrec (fun k : ℕ => 4*k+1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 1)
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp evenPR) d)
    (Primrec.snd.comp evenPR)).pair (Primrec.nat_mul.comp (Primrec.snd.comp evenPR) d)

private lemma scalePR : Primrec₂ scaled := by
  have pw : Primrec (fun n : ℕ => 10^n) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 10) Primrec.id
  exact Primrec.nat_div.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (pw.comp Primrec.fst) (Primrec.const 4))
    (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

private lemma trialPR : Computable₂ trial := by
  have a : Primrec (fun x : ℕ × ℕ => scaled x.1 (evenQ x.2)) :=
    scalePR.comp Primrec.fst (evenPR.comp Primrec.snd)
  have b : Primrec (fun x : ℕ × ℕ => scaled x.1 (oddQ x.2)) :=
    scalePR.comp Primrec.fst (oddPR.comp Primrec.snd)
  exact Computable.cond (Primrec.beq.comp a b).to_comp
    (Computable.option_some.comp (Primrec.nat_mod.comp a (Primrec.const 10)).to_comp)
    (Computable.const none)

private noncomputable def partialSum (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (-1 : ℝ)^i * (1 / (2*i+1 : ℝ))

private lemma conv : Tendsto partialSum atTop (𝓝 (Real.pi / 4)) := by
  unfold partialSum
  simpa [div_eq_mul_inv] using Real.tendsto_sum_pi_div_four

private lemma denPos (k : ℕ) : 0 < (evenQ k).2 := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    change 0 < (evenQ k).2 * ((4*k+1)*(4*k+3))
    positivity

private lemma evenVal (k : ℕ) :
    ((evenQ k).1 : ℝ) / (evenQ k).2 = partialSum (2*k) := by
  induction k with
  | zero => simp [evenQ, partialSum]
  | succ k ih =>
    have hp : 0 < ((evenQ k).2 : ℝ) := by exact_mod_cast denPos k
    rw [show evenQ (k+1) = step k (evenQ k) from rfl, Nat.mul_succ]
    unfold partialSum at *
    rw [sum_range_succ, sum_range_succ, ← ih, pow_succ, pow_mul]
    simp only [step, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      neg_one_sq, one_pow]
    field_simp
    ring

private lemma oddVal (k : ℕ) :
    ((oddQ k).1 : ℝ) / (oddQ k).2 = partialSum (2*k+1) := by
  have hp : 0 < ((evenQ k).2 : ℝ) := by exact_mod_cast denPos k
  have h := evenVal k
  unfold partialSum at *
  rw [sum_range_succ, ← h, pow_mul]
  simp only [oddQ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    neg_one_sq, one_pow]
  field_simp
  ring

private lemma scaleVal (n : ℕ) (q : ℕ × ℕ) (m : ℕ)
    (h : (q.1 : ℝ) / q.2 = partialSum m) :
    scaled n q = ⌊(10 : ℝ)^n * 4 * partialSum m⌋₊ := by
  rw [← h, ← mul_div_assoc, scaled, ← Nat.floor_div_eq_div (K := ℝ)]
  push_cast
  rfl


private lemma safe (n k : ℕ) :
    scaled n (evenQ k) ≤ ⌊(10 : ℝ)^n * Real.pi⌋₊ ∧
    ⌊(10 : ℝ)^n * Real.pi⌋₊ ≤ scaled n (oddQ k) := by
  have ha : Antitone (fun i : ℕ => 1 / (2*i+1 : ℝ)) := by
    intro i j hij
    dsimp
    gcongr
  have h : Tendsto (fun m : ℕ => ∑ i ∈ range m, (-1 : ℝ)^i * (1 / (2*i+1 : ℝ)))
      atTop (𝓝 (Real.pi/4)) := conv
  have lo : partialSum (2*k) ≤ Real.pi/4 := ha.alternating_series_le_tendsto h k
  have hi : Real.pi/4 ≤ partialSum (2*k+1) := ha.tendsto_le_alternating_series h k
  rw [scaleVal _ _ _ (evenVal k), scaleVal _ _ _ (oddVal k), mul_assoc, mul_assoc]
  constructor
  · apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma resolves (n : ℕ) : ∃ k, digit n ∈ trial n k := by
  let x := (10 : ℝ)^n * Real.pi
  have hx : Irrational x := by
    simpa [x] using irrational_pi.natCast_mul (m := 10^n) (by positivity)
  have hl : (⌊x⌋₊ : ℝ) < x :=
    lt_of_le_of_ne (Nat.floor_le (by unfold x; positivity)) (hx.ne_nat _).symm
  have ht : Tendsto (fun m => (10 : ℝ)^n * 4 * partialSum m) atTop (𝓝 x) := by
    have ht' := conv.const_mul ((10 : ℝ)^n * 4)
    rwa [show (10 : ℝ)^n * 4 * (Real.pi / 4) = x by unfold x; ring] at ht'
  have he : ∀ᶠ m in atTop, ⌊(10 : ℝ)^n * 4 * partialSum m⌋₊ = ⌊x⌋₊ := by
    filter_upwards [ht.eventually (Ioo_mem_nhds hl (Nat.lt_floor_add_one x))] with m hm
    exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hm.1.le)).2 ⟨hm.1.le, hm.2⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  refine ⟨k, ?_⟩
  unfold trial
  rw [scaleVal _ _ _ (evenVal k), scaleVal _ _ _ (oddVal k),
    hk (2*k) (by omega), hk (2*k+1) (by omega)]
  simp [x, digit]

private lemma digitComp : Computable digit := by
  apply (Partrec.rfindOpt trialPR).of_eq_tot
  intro n
  obtain ⟨k,hk⟩ := resolves n
  have hd : (Nat.rfindOpt (trial n)).Dom := Nat.rfindOpt_dom.mpr ⟨k,_,hk⟩
  have hm := Part.get_mem hd
  obtain ⟨m,hm'⟩ := Nat.rfindOpt_spec hm
  have hs := safe n m
  by_cases e : scaled n (evenQ m) = scaled n (oddQ m)
  · have he : scaled n (evenQ m) = ⌊(10 : ℝ)^n * Real.pi⌋₊ := by omega
    simp [trial, ← e, he] at hm'
    rw [digit, hm']; exact hm
  · simp [trial, beq_eq_false_iff_ne.mpr e] at hm'

private lemma outputComp :
    Computable (fun z : ℕ × ℕ => (digits z.1 z.2, (digits z.1 z.2).sum)) := by
  let f := fun (z : ℕ × ℕ) (p : ℕ × List ℕ × ℕ) =>
    let d := digit (z.1+p.1+1)
    (p.2.1 ++ [d], p.2.2+d)
  have hf : Computable₂ f := by
    have d : Computable (fun a : (ℕ × ℕ) × ℕ × List ℕ × ℕ => digit (a.1.1+a.2.1+1)) :=
      digitComp.comp (Computable.succ.comp (Primrec.nat_add.to_comp.comp
        (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
    exact (Computable.list_concat.comp
      (Computable.fst.comp (Computable.snd.comp Computable.snd)) d).pair
      (Primrec.nat_add.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd)) d)
  apply (Computable.nat_rec Computable.snd (Computable.const (([] : List ℕ),0)) hf).of_eq
  rintro ⟨s,l⟩
  have aux (m : ℕ) : Nat.rec (motive := fun _ => List ℕ × ℕ) ([],0)
      (fun i v => f (s,l) (i,v)) m = (digits s m, (digits s m).sum) := by
    induction m with
    | zero => simp [digits]
    | succ i ih =>
      change f (s,l) (i, _) = _
      rw [ih]
      simp [f, digits, List.range_succ]
  exact aux l


private lemma sumComp :
    Computable (fun z : ℕ × ℕ => (digits z.1 z.2).sum) := by
  let f := fun (z : ℕ × ℕ) (p : ℕ × ℕ) => p.2 + digit (z.1+p.1+1)
  have hf : Computable₂ f :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (digitComp.comp (Computable.succ.comp (Primrec.nat_add.to_comp.comp
        (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))))
  apply (Computable.nat_rec Computable.snd (Computable.const 0) hf).of_eq
  rintro ⟨s,l⟩
  have aux (m : ℕ) : Nat.rec (motive := fun _ => ℕ) 0
      (fun i v => f (s,l) (i,v)) m = (digits s m).sum := by
    induction m with
    | zero => simp [digits]
    | succ i ih =>
      change f (s,l) (i, _) = _
      rw [ih]
      simp [f, digits, List.range_succ]
  exact aux l

private lemma high (U : Decoder) (b : ℕ) :
    ∃ n : ℕ, 0 < n ∧ b < K U n ∧ ∀ p : ℕ, p < 2^(b+1)-1 → n ∉ U.run p := by
  classical
  let val := fun p => if h : (U.run p).Dom then (U.run p).get h else 0
  obtain ⟨m,hm⟩ := ((Set.finite_Iio (2^(b+1)-1 : ℕ)).image val).bddAbove
  have no : ∀ p : ℕ, p < 2^(b+1)-1 → m+1 ∉ U.run p := by
    intro p hp he
    have hd : (U.run p).Dom := he.choose
    have hv : val p ≤ m := hm ⟨p,hp,rfl⟩
    simp [val, hd, Part.get_eq_of_mem he hd] at hv
  refine ⟨m+1, Nat.succ_pos _, ?_, no⟩
  by_contra! h
  have spec : ∃ p : ℕ, p < 2^(K U (m+1)+1)-1 ∧ m+1 ∈ U.run p :=
    Nat.find_spec (U.complete (m+1))
  obtain ⟨p,hp,he⟩ := spec
  apply no p _ he
  apply lt_of_lt_of_le hp
  gcongr
  omega

end OMA.S_mo_120586_c2

open OMA.S_mo_120586_c2

theorem OMA.solution : type_of% @OMA.S_mo_120586_c2.main := by
  have args := Computable.unpair.comp (Computable.fst.comp Computable.unpair)
  have mode := Primrec.beq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)
  have hc := Computable.cond mode.to_comp
    (Computable.encode.comp (outputComp.comp args)) (sumComp.comp args)
  obtain ⟨c,ec⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hc)
  have all : ∀ s l, answers c s l := by
    intro s l
    unfold answers
    rw [ec]
    simp [query]
  refine ⟨c, all, ?_⟩
  intro U gap
  obtain ⟨n,hn,hk,hp⟩ := high U (budget U c + gap)
  refine ⟨n, hn, hk, hp, ?_, all n⟩
  simpa [digits, List.range_succ, Nat.sub_add_cancel hn] using (all (n-1) 1).1
