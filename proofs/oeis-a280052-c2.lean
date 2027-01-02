import OMAStatements.S_oeis_a280052_c2

open OMA.S_oeis_a280052_c2 Finset
namespace CarryFree

variable {n : ℕ} (hn : 2 ≤ n)

lemma high {x i : ℕ} (h : x < n ^ i) : digit n x i = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

lemma div_digit (x i : ℕ) : digit n (x / n) i = digit n x (i + 1) := by
  rw [digit, digit, pow_succ', Nat.div_div_eq_div_mul]

lemma low_zero {x b : ℕ} (h : ∀ i < b, digit n x i = 0) : n ^ b ∣ x := by
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    have hx : x % n = 0 := by simpa [digit] using h 0 (by omega)
    obtain ⟨z, hz⟩ := ih (x := x / n) fun i hi => by
      rw [div_digit]; exact h _ (by omega)
    refine ⟨z, ?_⟩
    rw [pow_succ', mul_assoc, ← hz]
    simpa [hx] using (Nat.div_add_mod x n).symm

include hn in
lemma shifted (x b i : ℕ) : digit n (x * n ^ b) (b + i) = digit n x i := by
  have hp : 0 < n ^ b := pow_pos (by omega) _
  rw [digit, digit, pow_add, mul_comm x, Nat.mul_div_mul_left _ _ hp]

include hn in
lemma below {b i : ℕ} (hi : i < b) (x t : ℕ) :
    digit n (x + t * n ^ b) i = digit n x i := by
  obtain ⟨u, hu⟩ := pow_dvd_pow n (show i + 1 ≤ b from hi)
  have hp : 0 < n ^ i := pow_pos (by omega) _
  have e : t * n ^ b = n ^ i * (n * (t * u)) := by rw [hu, pow_succ]; ring
  rw [digit, digit, e, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]

include hn in
lemma power (d i : ℕ) : digit n (n ^ d) i = if i = d then 1 else 0 := by
  split_ifs with he
  · subst i
    rw [digit, Nat.div_self (pow_pos (by omega : 0 < n) _), Nat.mod_eq_of_lt hn]
  rcases lt_or_gt_of_ne he with h | h
  · simpa [digit] using below hn h 0 1
  exact high (Nat.pow_lt_pow_right hn h)

include hn in
lemma pair_lt {d j : ℕ} (hj : j < d) : n ^ d + n ^ j < n ^ (d + 1) := by
  have h := Nat.pow_lt_pow_right hn hj
  rw [pow_succ]
  exact lt_of_lt_of_le (by omega : n ^ d + n ^ j < n ^ d * 2)
    (Nat.mul_le_mul_left _ hn)

include hn in
lemma two_digits {d j : ℕ} (hj : j < d) (i : ℕ) :
    digit n (n ^ d + n ^ j) i = if i = d ∨ i = j then 1 else 0 := by
  rcases lt_trichotomy i d with h | h | h
  · have e := below hn h (n ^ j) 1
    rw [add_comm, one_mul] at e
    rw [e, power hn]; simp [h.ne]
  · subst i
    have hp : 0 < n ^ d := pow_pos (by omega) _
    rw [if_pos (Or.inl rfl), digit, add_comm, Nat.add_div_right _ hp,
      Nat.div_eq_of_lt (Nat.pow_lt_pow_right hn hj), zero_add, Nat.mod_eq_of_lt hn]
  rw [high ((pair_lt hn hj).trans_le (Nat.pow_le_pow_right (by omega) h)),
    if_neg (by omega)]

noncomputable def used (n k i : ℕ) := (st n k).2 i

def OK (n k x : ℕ) := ∀ i, used n k i + digit n x i < n

lemma update (k i : ℕ) :
    used n (k + 1) i = used n k i + digit n (c n (k + 1)) i := by
  simp only [used, c, st]

lemma monoUsed (i : ℕ) : Monotone (fun k => used n k i) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [update]
  omega

lemma greedy (k : ℕ) :
    c n (k + 1) = sInf {x : ℕ | c n k < x ∧ OK n k x} := by
  simp only [c, st, OK, used]

lemma least {k x : ℕ} (hx : c n k < x) (ho : OK n k x) : c n (k + 1) ≤ x := by
  rw [greedy]
  exact Nat.sInf_le (s := {y : ℕ | c n k < y ∧ OK n k y}) ⟨hx, ho⟩

include hn

lemma valid (k : ℕ) : (∀ i, used n k i < n) ∧
    (∀ i, c n k < n ^ i → used n k i = 0) ∧
    c n k < c n (k + 1) ∧ OK n k (c n (k + 1)) := by
  induction k with
  | zero =>
    have hz : c n 0 = 0 := by simp [c, st]
    have hu (i : ℕ) : used n 0 i = 0 := by simp [used, st]
    refine ⟨fun i => by rw [hu]; omega, fun i _ => hu i, ?_⟩
    rw [greedy]
    apply Nat.sInf_mem (s := {x : ℕ | c n 0 < x ∧ OK n 0 x})
    refine ⟨n ^ 0, by simp [hz], fun i => ?_⟩
    rw [hu, power hn]; split <;> omega
  | succ k ih =>
    have hb (i : ℕ) : used n (k+1) i < n := by rw [update]; exact ih.2.2.2 i
    have hz (i : ℕ) (hi : c n (k+1) < n ^ i) : used n (k+1) i = 0 := by
      rw [update, ih.2.1 i (ih.2.2.1.trans hi), high hi, add_zero]
    refine ⟨hb, hz, ?_⟩
    rw [greedy (k+1)]
    apply Nat.sInf_mem (s := {x : ℕ | c n (k+1) < x ∧ OK n (k+1) x})
    have h : c n (k+1) < n ^ c n (k+1) := Nat.lt_pow_self hn
    refine ⟨_, h, fun i => ?_⟩
    rw [power hn]
    split
    · subst i; rw [hz _ h]; omega
    · simpa using hb i

lemma inc : StrictMono (c n) := strictMono_nat_of_lt_succ fun k => (valid hn k).2.2.1

noncomputable def cut (n x : ℕ) := sInf {k : ℕ | x ≤ c n (k+1)}

lemma crossing (x : ℕ) (hx : 0 < x) :
    c n (cut n x) < x ∧ x ≤ c n (cut n x + 1) := by
  constructor
  · generalize he : cut n x = k
    cases k with
    | zero => simpa [c, st] using hx
    | succ k =>
      by_contra! h
      have h' : cut n x ≤ k :=
        Nat.sInf_le (s := {j : ℕ | x ≤ c n (j+1)}) h
      omega
  · apply Nat.sInf_mem (s := {k : ℕ | x ≤ c n (k+1)})
    exact ⟨x, le_trans (Nat.le_succ _) ((inc hn).id_le (x+1))⟩

lemma cutMono : Monotone (cut n) := by
  intro x y h
  by_cases hy : 0 < y
  · exact Nat.sInf_le (s := {k : ℕ | x ≤ c n (k+1)}) (h.trans (crossing hn y hy).2)
  · have : x = y := by omega
    rw [this]

noncomputable def B (n d : ℕ) := cut n (n ^ d)

lemma boundary (d : ℕ) : c n (B n d) < n ^ d ∧ c n (B n d + 1) = n ^ d := by
  obtain ⟨h, h'⟩ := crossing hn (n ^ d) (pow_pos (by omega) _)
  refine ⟨h, le_antisymm (least h ?_) h'⟩
  intro i
  rw [power hn]
  split
  · subst i; unfold B; rw [(valid hn _).2.1 _ h]; omega
  · simpa using (valid hn (B n d)).1 i

lemma Binc : StrictMono (B n) := by
  intro d e h
  apply Nat.lt_of_succ_lt_succ
  apply (inc hn).lt_iff_lt.mp
  rw [(boundary hn d).2, (boundary hn e).2]
  exact Nat.pow_lt_pow_right hn h

lemma fresh {d i : ℕ} (hi : d ≤ i) : used n (B n d) i = 0 :=
  (valid hn _).2.1 _ ((boundary hn d).1.trans_le (Nat.pow_le_pow_right (by omega) hi))

/- At a level where column d is still unsaturated at the end, every
other unsaturated column j below it forces a distinct term n^d + n^j.
Indeed it was still available just before the sequence crossed it. -/

noncomputable def gap (n k i : ℕ) := n - 1 - used n k i

noncomputable def mass (n k r : ℕ) := ∑ i ∈ range r, gap n k i

omit hn in
lemma gap_le {k l : ℕ} (h : k ≤ l) (i : ℕ) : gap n l i ≤ gap n k i :=
  Nat.sub_le_sub_left (monoUsed i h) _

omit hn in
lemma mass_le {k l : ℕ} (h : k ≤ l) (r : ℕ) : mass n l r ≤ mass n k r :=
  sum_le_sum fun i _ => gap_le h i

lemma pairOK {k d j : ℕ} (hj : j < d) (hd : 0 < gap n k d)
    (hg : 0 < gap n k j) : OK n k (n ^ d + n ^ j) := by
  intro i
  rw [two_digits hn hj]
  unfold gap at hd hg
  split
  · next h => rcases h with rfl | rfl <;> omega
  · simpa using (valid hn k).1 i

lemma forced {d j : ℕ} (hj : j < d) (hd : 0 < gap n (B n (d+1)) d)
    (hg : 0 < gap n (B n (d+1)) j) :
    c n (cut n (n ^ d + n ^ j) + 1) = n ^ d + n ^ j := by
  have hc : cut n (n ^ d + n ^ j) ≤ B n (d+1) := cutMono hn (pair_lt hn hj).le
  obtain ⟨h, h'⟩ := crossing hn (n ^ d + n ^ j) (Nat.add_pos_left (pow_pos (by omega) _) _)
  exact le_antisymm (least h (pairOK hn hj (hd.trans_le (gap_le hc d))
    (hg.trans_le (gap_le hc j)))) h'

omit hn in
lemma stamp {d k l : ℕ} (h : k < l) (ha : digit n (c n (k+1)) d = 1) :
    used n k d < used n l d := by
  apply lt_of_lt_of_le _ (monoUsed d (show k + 1 ≤ l from h))
  change used n k d < used n (k+1) d
  rw [update, ha]
  omega

lemma small_mass (d : ℕ) (hd : 0 < gap n (B n (d+1)) d) :
    mass n (B n (d+1)) d ≤ n * n := by
  let k := B n (d+1)
  let s := (range d).filter fun j => 0 < gap n k j
  let f := fun j => cut n (n ^ d + n ^ j)
  have hf (j : ℕ) (hj : j ∈ s) : c n (f j + 1) = n ^ d + n ^ j :=
    forced hn (mem_range.mp (mem_filter.mp hj).1) hd (mem_filter.mp hj).2
  have ha (j : ℕ) (hj : j ∈ s) : digit n (c n (f j + 1)) d = 1 := by
    rw [hf j hj, two_digits hn (mem_range.mp (mem_filter.mp hj).1), if_pos (Or.inl rfl)]
  have hs : s.card ≤ (range n).card := by
    apply card_le_card_of_injOn (fun j => used n (f j) d)
    · intro j _
      exact mem_range.mpr ((valid hn _).1 d)
    intro i hi j hj he
    have heq : f i = f j := by
      rcases lt_trichotomy (f i) (f j) with h | h | h
      · exact False.elim ((stamp h (ha i hi)).ne he)
      · exact h
      · exact False.elim ((stamp h (ha j hj)).ne he.symm)
    have e := hf i hi
    rw [heq, hf j hj] at e
    exact (strictMono_nat_of_lt_succ (f := fun a => n ^ a)
      (fun _ => Nat.pow_lt_pow_right hn (Nat.lt_succ_self _))).injective
        (Nat.add_left_cancel e.symm)
  rw [card_range] at hs
  calc
    mass n k d = ∑ j ∈ s, gap n k j := by
      apply Eq.symm
      apply sum_subset (filter_subset _ _)
      intro j hj h
      exact Nat.eq_zero_of_not_pos fun hp => h (mem_filter.mpr ⟨hj, hp⟩)
    _ ≤ ∑ _j ∈ s, n := sum_le_sum fun j _ => by unfold gap; omega
    _ = s.card * n := by simp
    _ ≤ n * n := Nat.mul_le_mul_right n hs

lemma bound (d : ℕ) : mass n (B n d) d ≤ n * n + n := by
  induction d with
  | zero => simp [mass]
  | succ d ih =>
    rw [mass, sum_range_succ]
    change mass n (B n (d+1)) d + gap n (B n (d+1)) d ≤ _
    by_cases hd : 0 < gap n (B n (d+1)) d
    · exact Nat.add_le_add (small_mass hn d hd) (by unfold gap; omega)
    · rw [Nat.eq_zero_of_not_pos hd, add_zero]
      exact (mass_le (Binc hn (Nat.lt_succ_self d)).le d).trans ih

/- While any capacity remains below r, the second term of the new
level must spend at least one unit below r. -/
lemma after (d i : ℕ) :
    used n (B n d + 1) i = used n (B n d) i + if i = d then 1 else 0 := by
  rw [update, (boundary hn d).2, power hn]

lemma spends {r d j : ℕ} (hr : r ≤ d) (hj : j < r)
    (hg : 0 < gap n (B n d) j) :
    ∃ i < r, used n (B n d) i < used n (B n (d+1)) i := by
  have hjd := hj.trans_le hr
  have hprev : 1 ≤ used n (B n d) j := by
    apply le_trans _ (monoUsed j (show B n j + 1 ≤ B n d from Binc hn hjd))
    change 1 ≤ used n (B n j + 1) j
    rw [after hn, if_pos rfl]
    omega
  have h3 : 3 ≤ n := by unfold gap at hg; omega
  have hd : 0 < gap n (B n d + 1) d := by
    rw [gap, after hn, if_pos rfl, fresh hn le_rfl]
    omega
  have hj' : 0 < gap n (B n d + 1) j := by
    rw [gap, after hn, if_neg hjd.ne, add_zero]
    exact hg
  let k := B n d + 1
  have hx : n ^ d < c n (k + 1) := (boundary hn d).2.symm.trans_lt (inc hn (Nat.lt_succ_self k))
  have hu : c n (k + 1) ≤ n ^ d + n ^ j := by
    apply least _ (pairOK hn hjd hd hj')
    rw [(boundary hn d).2]
    exact Nat.lt_add_of_pos_right (pow_pos (by omega) _)
  have hk : k + 1 ≤ B n (d+1) := by
    apply Nat.le_of_lt_succ
    apply (inc hn).lt_iff_lt.mp
    rw [(boundary hn (d+1)).2]
    exact hu.trans_lt (pair_lt hn hjd)
  have hex : ∃ i < r, digit n (c n (k+1)) i ≠ 0 := by
    by_contra! h
    have hdiv : n ^ r ∣ c n (k+1) - n ^ d :=
      Nat.dvd_sub (low_zero h) (pow_dvd_pow n hr)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hdiv
    have := Nat.pow_lt_pow_right hn hj
    omega
  obtain ⟨i, hi, hpos⟩ := hex
  refine ⟨i, hi, lt_of_lt_of_le ?_ (monoUsed i hk)⟩
  change used n (B n d) i < used n (k+1) i
  have hle : used n (B n d) i ≤ used n k i := monoUsed i (Nat.le_succ _)
  rw [update]
  omega

lemma decrease {r d : ℕ} (hr : r ≤ d) (h : 0 < mass n (B n d) r) :
    mass n (B n (d+1)) r < mass n (B n d) r := by
  have hex : ∃ j < r, 0 < gap n (B n d) j := by
    by_contra! h'
    exact h.ne' (sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h' i (mem_range.mp hi)))
  obtain ⟨j, hj, hg⟩ := hex
  obtain ⟨i, hi, hit⟩ := spends hn hr hj hg
  apply sum_lt_sum (fun a _ => gap_le (Binc hn (show d < d+1 by omega)).le a)
  refine ⟨i, mem_range.mpr hi, ?_⟩
  have := (valid hn (B n (d+1))).1 i
  unfold gap
  omega

lemma exhaust (r t : ℕ) :
    mass n (B n (r + t)) r ≤ n * n + n - t := by
  induction t with
  | zero => simpa using bound hn r
  | succ t ih =>
    rw [← Nat.add_assoc]
    have hle := mass_le (n := n) (Binc hn (show r+t < r+t+1 by omega)).le r
    by_cases h : 0 < mass n (B n (r+t)) r
    · have := decrease hn (Nat.le_add_right r t) h
      omega
    · omega

lemma full (r : ℕ) {i : ℕ} (hi : i < r) :
    used n (B n (r + (n * n + n))) i = n - 1 := by
  have hm := exhaust hn r (n * n + n)
  have hg : gap n (B n (r + (n * n + n))) i ≤ mass n (B n (r + (n * n + n))) r :=
    single_le_sum (fun j _ => Nat.zero_le _) (mem_range.mpr hi)
  have := (valid hn (B n (r + (n * n + n)))).1 i
  unfold gap at hg
  omega

/- Equal states up to a shift have equal futures up to that same
shift. Saturation of the extra low columns forces divisibility, so
minimality works in both directions. -/
structure Matches (n b k l : ℕ) : Prop where
  term : c n l = c n k * n ^ b
  cols : ∀ i, used n l (b + i) = used n k i
  low : ∀ i < b, used n l i = n - 1

lemma shift_zero {i b : ℕ} (h : i < b) (x : ℕ) : digit n (x * n ^ b) i = 0 := by
  simpa [digit] using below hn h 0 x

lemma step {k l b : ℕ} (h : Matches n b k l) : Matches n b (k+1) (l+1) := by
  have hp : 0 < n ^ b := pow_pos (by omega) _
  have ho := (valid hn l).2.2.2
  have hd : n ^ b ∣ c n (l+1) := by
    apply low_zero
    intro i hi
    have hh := ho i
    rw [h.low i hi] at hh
    omega
  obtain ⟨x, hx⟩ := hd
  rw [mul_comm] at hx
  have he : c n (l+1) = c n (k+1) * n ^ b := by
    apply le_antisymm
    · apply least
      · rw [h.term]
        exact (Nat.mul_lt_mul_right hp).mpr ((valid hn k).2.2.1)
      intro i
      rcases lt_or_ge i b with hi | hi
      · rw [shift_zero hn hi, add_zero]
        exact (valid hn l).1 i
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [h.cols, shifted hn]
      exact (valid hn k).2.2.2 j
    · rw [hx]
      apply Nat.mul_le_mul_right
      apply least
      · have hl := (valid hn l).2.2.1
        rw [h.term, hx] at hl
        exact (Nat.mul_lt_mul_right hp).mp hl
      intro i
      have hh := ho (b+i)
      rw [h.cols, hx, shifted hn] at hh
      exact hh
  refine ⟨he, fun i => ?_, fun i hi => ?_⟩
  · rw [update, update, h.cols, he, shifted hn]
  · rw [update, h.low i hi, he, shift_zero hn hi, add_zero]

/- At the boundary r + N the only possibly nontrivial columns lie
in [r,r+N). Their values have a finite set of possible profiles. -/
noncomputable def profile (n r : ℕ) (hn : 2 ≤ n) : Fin (n*n+n) → Fin n :=
  fun i => ⟨used n (B n (r + (n*n+n))) (r+i.val), (valid hn _).1 _⟩

lemma collision : ∃ r s : ℕ, r < s ∧ profile n r hn = profile n s hn := by
  obtain ⟨r, s, hne, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun r => profile n r hn)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨r, s, h, he⟩
  · exact ⟨s, r, h, he.symm⟩

lemma match_of_eq {r b : ℕ} (he : profile n r hn = profile n (r+b) hn) :
    Matches n b (B n (r+(n*n+n))+1) (B n (r+b+(n*n+n))+1) := by
  let N := n*n+n
  have hd : r+b+N = r+N+b := by omega
  have hu (i : ℕ) : used n (B n (r+b+N)) (b+i) = used n (B n (r+N)) i := by
    by_cases hi : i < r
    · rw [full hn (r+b) (by omega : b+i < r+b), full hn r hi]
    by_cases hi' : i < r+N
    · let j : Fin (n*n+n) := ⟨i-r, by omega⟩
      have hh := congrArg Fin.val (congrFun he j)
      change used n (B n (r+N)) (r+(i-r)) = used n (B n (r+b+N)) (r+b+(i-r)) at hh
      rw [show r+(i-r) = i by omega, show r+b+(i-r) = b+i by omega] at hh
      exact hh.symm
    rw [fresh hn (show r+b+N ≤ b+i by omega), fresh hn (show r+N ≤ i by omega)]
  constructor
  · rw [(boundary hn _).2, (boundary hn _).2, hd, pow_add]
  · intro i
    rw [after hn, after hn, hu]
    dsimp only [N]
    split <;> split <;> omega
  · intro i hi
    rw [after hn, full hn (r+b) (by omega : i < r+b), if_neg (by omega), add_zero]

lemma recurrent {k l b : ℕ} (hkl : k < l) (h : Matches n b k l) :
    ∃ p : ℕ, 0 < p ∧ ∃ a : ℕ, Recurs n p a := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hkl.le
  refine ⟨p, by omega, b, k, ?_⟩
  have hall (t : ℕ) : Matches n b (k+t) (k+t+p) := by
    induction t with
    | zero => exact h
    | succ t ih =>
      rw [← Nat.add_assoc, Nat.add_right_comm (k+t) 1 p]
      exact step hn ih
  intro m hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm.le
  exact (hall t).term

lemma order_spec : 0 < ord n ∧ ∃ b : ℕ, Recurs n (ord n) b := by
  obtain ⟨r, s, hrs, he⟩ := collision hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hrs.le
  have h := match_of_eq hn he
  have hlt := Binc hn (show r+(n*n+n) < r+b+(n*n+n) by omega)
  apply Nat.sInf_mem (s := {p : ℕ | 0 < p ∧ ∃ a : ℕ, Recurs n p a})
  exact recurrent hn (Nat.succ_lt_succ hlt) h

lemma unique_exp {p a b : ℕ} (ha : Recurs n p a) (hb : Recurs n p b) : a = b := by
  obtain ⟨k, ha⟩ := ha
  obtain ⟨l, hb⟩ := hb
  let m := k+l+1
  have hm : 0 < c n m := lt_of_lt_of_le (by unfold m; omega : 0 < m) ((inc hn).id_le m)
  have he := (ha m (by unfold m; omega)).symm.trans (hb m (by unfold m; omega))
  have hs : StrictMono (fun j : ℕ => n ^ j) := fun _ _ h => Nat.pow_lt_pow_right hn h
  exact hs.injective (mul_left_cancel₀ hm.ne' he)

end CarryFree

open CarryFree

theorem OMA.solution : type_of% @OMA.S_oeis_a280052_c2.main := by
  intro n hn
  obtain ⟨hp, b, hb⟩ := order_spec hn
  refine ⟨hp, b, ⟨?_, hb⟩, fun a ha => unique_exp hn ha.2 hb⟩
  by_contra! h
  obtain ⟨k, hk⟩ := hb
  have he := hk (k+1) (by omega)
  rw [Nat.eq_zero_of_le_zero h, pow_zero, mul_one] at he
  exact (inc hn (show k+1 < k+1+ord n by omega)).ne he.symm
