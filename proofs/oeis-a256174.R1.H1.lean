import OMAReductions.R_oeis_a256174_R1
import Mathlib
section
open OMA.S_oeis_a256174
/-- Count additions on both sides, exchanging sides at a reciprocal. -/
def counts (w : List Bool) (u l : ℕ) : ℕ × ℕ :=
  w.foldl (fun s op => if op then (s.1+1,s.2) else (s.2,s.1)) (u,l)
/-- The steps applied to an arbitrary start, with an arbitrary increment. -/
def fold (t x : ℚ) (w : List Bool) : ℚ := w.foldl (fun z op => if op then z+t else z⁻¹) x
def adds (i : ℕ) := List.replicate i true
def bound (t : ℚ) (u l : ℕ) : ℚ := 1 / (1 + l*t) + u*t
lemma evolve (w : List Bool) {t x : ℚ} (u l : ℕ) (ht : 0 < t) (hx : 0 < x)
    (h : x ≤ bound t u l) (hi : x⁻¹ ≤ bound t l u) :
    fold t x w ≤ bound t (counts w u l).1 (counts w u l).2 ∧
    (fold t x w)⁻¹ ≤ bound t (counts w u l).2 (counts w u l).1 := by
  induction w generalizing x u l with
  | nil => exact ⟨h,hi⟩
  | cons op w ih =>
    cases op
    · exact ih (x := x⁻¹) l u (inv_pos.2 hx) hi (by rwa [inv_inv])
    · refine ih (x := x+t) (u+1) l (add_pos hx ht) ?_ ?_ <;> unfold bound at * <;> push_cast
      · linarith
      · have : 0 ≤ (l:ℚ) := by positivity
        have : 0 < 1+u*t := by positivity
        field_simp at hi ⊢
        nlinarith [show 0 ≤ l*t^2*(x+1+u*t+t) by positivity]
lemma counts_length (w : List Bool) (u l : ℕ) :
    (counts w u l).1 + (counts w u l).2 ≤ w.count true + u+l := by
  induction w generalizing u l with
  | nil => simp [counts]
  | cons op w ih =>
    cases op
    · exact (ih l u).trans (by simp; omega)
    · exact (ih (u+1) l).trans (by simp; omega)
lemma balanced {b : ℕ} (hb : 0 < b) {w : List Bool} (hw : run (b*(b+1)) w = 1)
    (hcount : w.count true ≤ 2*b) : (counts w 0 0).1 = (counts w 0 0).2 := by
  have h := counts_length w 0 0
  set n := b*(b+1) with hn
  have hn' : 0 < (n:ℚ) := by positivity
  have hh := evolve w 0 0 (t := 1/n) (x := 1) (by positivity) one_pos (by simp [bound]) (by simp [bound])
  change run n w ≤ _ ∧ (run n w)⁻¹ ≤ _ at hh
  rw [hw, inv_one] at hh
  have aux (u l : ℕ) (h : 1 ≤ bound (1/n) u l) : n*l ≤ n*u+u*l := by
    unfold bound at h
    field_simp at h
    exact_mod_cast (show (n:ℚ)*l ≤ n*u+u*l by nlinarith)
  have h1 := aux _ _ hh.1
  have h2 := aux _ _ hh.2
  have hp := (four_mul_le_sq_add (counts w 0 0).1 (counts w 0 0).2).trans
    (Nat.pow_le_pow_left (show _ ≤ 2*b by omega) 2)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt|hlt <;> nlinarith [Nat.mul_le_mul_left n hlt]
lemma perform_adds (t x : ℚ) (i : ℕ) : fold t x (adds i) = x + i*t := by
  induction i generalizing x with
  | zero => simp [adds,fold]
  | succ i ih => exact (ih (x+t)).trans (by push_cast; ring)
lemma run_flip (t x : ℚ) (v : List Bool) (i : ℕ) :
    fold t x (adds i ++ false :: v) = fold t (x + i*t)⁻¹ v := by
  rw [← perform_adds]
  exact List.foldl_append
lemma counts_adds (u l i : ℕ) : counts (adds i) u l = (u+i,l) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => exact (ih (u+1)).trans (by congr 1; omega)
lemma counts_flip (v : List Bool) (i u l : ℕ) :
    counts (adds i ++ false :: v) u l = counts v l (u+i) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => exact (ih (u+1)).trans (by congr 1; omega)
lemma no_flips (w : List Bool) (hw : w.count false = 0) : w = adds w.length :=
  List.eq_replicate_of_mem fun b hb => by cases b <;> simp_all [List.count_eq_zero]
lemma cut (w : List Bool) (h : 0 < w.count false) :
    ∃ i v, w = adds i ++ false :: v ∧ w.count false = v.count false + 1 := by
  obtain ⟨a,v,rfl,ha⟩ := List.eq_append_cons_of_mem (List.count_pos_iff.1 h)
  have h0 := List.count_eq_zero.2 ha
  exact ⟨_, v, congrArg (· ++ _) (no_flips a h0), by simp [h0]⟩
/-- The current value multiplied by n is p-adically close to the run length k. -/
def residue (n p k : ℕ) (x : ℚ) := padicNorm p (n*x-k) ≤ padicNorm p n
lemma gap {n p e k : ℕ} [Fact p.Prime] (hpn : p^e ∣ n)
    (hk : 0 < k) (hkp : k < p^e) : padicNorm p n < padicNorm p k := by
  have h (m : ℕ) := padicNorm.dvd_iff_norm_le (p:=p) (n:=e) (z:=m)
  simp only [Int.natCast_dvd_natCast, Int.cast_natCast] at h
  exact ((h n).1 hpn).trans_lt (not_le.1 fun c => (Nat.le_of_dvd hk ((h k).2 c)).not_gt hkp)
lemma residue_large {n p k : ℕ} [Fact p.Prime] {x : ℚ}
    (hgap : padicNorm p n < padicNorm p k) (hm : residue n p k x) :
    padicNorm p n < padicNorm p (n*x) := by
  have h := padicNorm.add_eq_max_of_ne (lt_of_le_of_lt hm hgap).ne
  rw [sub_add_cancel] at h
  exact h ▸ lt_max_of_lt_right hgap
lemma residue_add {n p k : ℕ} (hn : 0 < n) {x : ℚ} (hm : residue n p k x) :
    residue n p (k+1) (x+1/n) := by
  refine (congrArg _ ?_).trans_le hm
  simp [mul_add, hn.ne']
lemma residue_switch {n p k : ℕ} [Fact p.Prime] (hn : 0 < n)
    (hgap : padicNorm p n < padicNorm p k) {x : ℚ} (hm : residue n p k x⁻¹) :
    residue n p 1 (x+1/n) := by
  have hx := residue_large hgap hm
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    exact hx.not_ge (padicNorm.nonneg _)
  rw [← div_eq_mul_inv, padicNorm.div,
    lt_div_iff₀ ((padicNorm.nonneg x).lt_of_ne' (padicNorm.nonzero hx0)), ← padicNorm.mul] at hx
  refine (congrArg _ ?_).trans_le hx.le
  simp [mul_add, hn.ne']
lemma max_counts (w : List Bool) (u l : ℕ) :
    max u l ≤ max (counts w u l).1 (counts w u l).2 := by
  induction w generalizing u l with
  | nil => exact le_rfl
  | cons op w ih =>
    cases op
    · exact (max_comm u l).trans_le (ih l u)
    · exact (max_le_max (Nat.le_succ u) le_rfl).trans (ih (u+1) l)
def Has (n p u : ℕ) (x : ℚ) := ∃ k, 0 < k ∧ k ≤ u ∧ residue n p k x
lemma keep_cert (n p e : ℕ) [Fact p.Prime] (hn : 0 < n) (hpn : p^e ∣ n)
    (w : List Bool) (u l : ℕ) (x : ℚ) (h : Has n p u x ∨ Has n p l x⁻¹)
    (hmax : max (counts w u l).1 (counts w u l).2 < p^e) :
    Has n p (counts w u l).1 (fold (1/n) x w) ∨ Has n p (counts w u l).2 (fold (1/n) x w)⁻¹ := by
  induction w generalizing u l x with
  | nil => exact h
  | cons op w ih =>
    cases op
    · exact ih l u x⁻¹ (by rwa [inv_inv, or_comm]) hmax
    · apply ih (u+1) l (x+1/n) _ hmax
      left
      rcases h with ⟨k,hk,hku,hm⟩|⟨k,hk,hkl,hm⟩
      · exact ⟨k+1, by omega, by omega, residue_add hn hm⟩
      · have hlt := (max_counts w (u+1) l).trans_lt hmax
        exact ⟨1,by omega,by omega,residue_switch hn (gap hpn hk (by omega)) hm⟩
lemma obstruction {n p e : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p^e ∣ n)
    (w : List Bool) (head : w.head? = some true) (hw : run n w = 1) :
    p^e ≤ max (counts w 0 0).1 (counts w 0 0).2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.1 head
  by_contra! hmax
  change max (counts w 1 0).1 (counts w 1 0).2 < _ at hmax
  have h0 : residue n p 0 1 := by simp [residue]
  have hh := keep_cert n p e hn hpn w 1 0 _ (Or.inl ⟨1,one_pos,le_rfl,residue_add hn h0⟩) hmax
  change fold (1/n) (1+1/n) w = 1 at hw
  rw [hw, inv_one] at hh
  rcases hh with ⟨k,hk,hku,hm⟩|⟨k,hk,hku,hm⟩ <;>
    simpa using residue_large (gap hpn hk (by omega)) hm
theorem OMA.solution : OMA.R_oeis_a256174_R1.H1 := by
  intro b hb w head hs hw
  have ht := List.count_true_add_count_false w
  set n := b*(b+1) with hn
  have hn0 : 0 < n := by positivity
  have hq : (0:ℚ) < n := by positivity
  have h2 : 2 ≤ w.count false := by
    by_contra! hf
    rcases Nat.eq_zero_or_pos (w.count false) with hz|hz
    · rw [no_flips w hz] at hw
      change fold (1/n) 1 _ = 1 at hw
      simp [perform_adds, hn0.ne'] at hw
      simp [hw] at head
    · obtain ⟨i,v,rfl,hv⟩ := cut w hz
      obtain ⟨j,rfl⟩ : ∃ j, v = adds j := ⟨_, no_flips v (by omega)⟩
      have hbal := balanced hb hw (by omega)
      simp [counts_flip, counts_adds] at hbal
      subst j
      change fold (1/n) 1 _ = 1 at hw
      rw [run_flip, perform_adds] at hw
      field_simp at hw
      obtain rfl : i = 0 := by
        exact_mod_cast (show (i:ℚ) = 0 from pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hw))
      simp [adds] at head
  have hbal := balanced hb hw (by omega)
  refine ⟨hbal,?_,fun p e hp hd => ?_⟩
  · by_contra! h
    obtain ⟨i,v,rfl,hv⟩ := cut w (by omega)
    obtain ⟨j,u,rfl,hu⟩ := cut v (by omega)
    obtain ⟨k,rfl⟩ : ∃ k, u = adds k := ⟨_, no_flips u (by omega)⟩
    simp [counts_flip, counts_adds] at hbal
    simp [adds] at hs
    change fold (1/n) 1 _ = 1 at hw
    rw [run_flip, run_flip, perform_adds] at hw
    have hi : 0 < i := by cases i <;> simp_all [adds]
    subst j
    field_simp at hw
    have he : (n:ℚ)*i = n*k+i*k := by
      have : (0:ℚ) < i+k := by positivity
      apply mul_left_cancel₀ this.ne'
      push_cast at hw
      linear_combination -hw
    norm_cast at he
    have hp := Nat.mul_le_mul (show i ≤ b by omega) (show k ≤ b by omega)
    rcases le_or_gt i k with h|h
    · nlinarith [Nat.mul_le_mul_left n h, Nat.mul_pos hi (hi.trans_le h)]
    · nlinarith [Nat.mul_le_mul_left n h]
  · have := obstruction hn0 hp hd w head hw
    have := counts_length w 0 0
    omega
end
