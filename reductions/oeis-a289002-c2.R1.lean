import OMAStatements.S_oeis_a289002_c2

-- Reduction oeis-a289002-c2.R1
-- Credit: @PythonProgrammer77
-- Related gap argument for the complementary sequence on Bool by @kent234535
-- in proofs/oeis-a289151-c2.lean. Here we need exact counts on Nat prefixes.

namespace OMA.R_oeis_a289002_c2_R1

open OMA.S_oeis_a289002_c2 List Filter

/-- Upper bound on the excess of zeros in the first column of the pairs. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    (Nat.count (fun i => w (2*i) = 0) n : ℝ) -
      Nat.count (fun i => w (2*i+1) = 0) n ≤ ε*n + C

/-- Upper bound on the excess of zeros in the second column. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    (Nat.count (fun i => w (2*i+1) = 0) n : ℝ) -
      Nat.count (fun i => w (2*i) = 0) n ≤ ε*n + C

lemma safe (k : ℕ) : ∀ i : ℕ,
    (step^[k] [0,0]).getD i 0 + (step^[k] [0,0]).getD (i+1) 0 ≤ 1 := by
  have z {l : List ℕ} (h : ∀ i, l.getD i 0 + l.getD (i+1) 0 ≤ 1) :
      ∀ i, (0::l).getD i 0 + (0::l).getD (i+1) 0 ≤ 1 := by
    rintro (_|i)
    · simpa [List.getD] using (Nat.le_of_add_right_le (h 0))
    · exact h i
  have b {l : List ℕ} (h : ∀ i, l.getD i 0 + l.getD (i+1) 0 ≤ 1) :
      ∀ i, (1::0::l).getD i 0 + (1::0::l).getD (i+1) 0 ≤ 1 := by
    rintro (_|i)
    · simp [List.getD]
    · exact z h i
  have nil : ∀ i, ([] : List ℕ).getD i 0 + ([] : List ℕ).getD (i+1) 0 ≤ 1 :=
    fun i => by simp [List.getD]
  have go (l : List ℕ) (h : ∀ i, l.getD i 0 + l.getD (i+1) 0 ≤ 1) :
      ∀ i, (step l).getD i 0 + (step l).getD (i+1) 0 ≤ 1 := by
    induction l using step.induct with
    | case1 l ih => rw [step]; exact z (z (b (ih fun i => h (i+2))))
    | case2 l ih => rw [step]; exact b (z (ih fun i => h (i+2)))
    | case3 l ih => rw [step]; exact z (z (z (ih fun i => h (i+2))))
    | case4 x l h₁ h₂ h₃ ih =>
      have hx := h 0
      cases l with
      | nil =>
        simp [List.getD] at hx
        interval_cases x <;> rintro (_|i) <;> simp [step, List.getD]
      | cons y t =>
        simp [List.getD] at hx
        exfalso
        have hh : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega
        rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact h₁ t rfl rfl
        · exact h₂ t rfl rfl
        · exact h₃ t rfl rfl
    | case5 => exact nil
  induction k with
  | zero => exact z (z nil)
  | succ k ih => rw [Function.iterate_succ_apply']; exact go _ ih

lemma cut {l : List ℕ} {n : ℕ} (hl : l.length = 2*n)
    (hs : ∀ i, i+1 < l.length → l[i]?.getD 0 + l[i+1]?.getD 0 ≤ 1) :
    3*n ≤ (step l).length ∧ (step l).length = 2*n + l.count 0 ∧
    ∀ t, step (l ++ t) = step l ++ step t := by
  induction n generalizing l with
  | zero =>
    simp at hl
    simp [hl, step]
  | succ n ih =>
    obtain _|⟨x,_|⟨y,l⟩⟩ := l
    · simp at hl
    · simp at hl; omega
    have h := hs 0 (by simp)
    simp at h
    simp only [List.length_cons] at hl
    obtain ⟨h₁, h₂, h₃⟩ := ih (l := l) (by omega) (fun i hi => hs (i+2) (by simp; omega))
    have : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [step, h₃] <;> omega

lemma inheritSafe {l : List ℕ} {k : ℕ} (h : l <+: step^[k] [0,0]) :
    ∀ i, i+1 < l.length → l[i]?.getD 0 + l[i+1]?.getD 0 ≤ 1 := by
  intro i hi
  have hi' : i < l.length := by omega
  have := safe k i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hi'.trans_le h.length_le),
    List.getElem?_eq_getElem (hi.trans_le h.length_le)] at this
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, h.getElem hi', h.getElem hi]
  exact this

lemma common (n : ℕ) : ∃ l : List ℕ, l.length = 2*(n+1) ∧
    ∀ k ≥ n, l <+: step^[k] [0,0] := by
  induction n with
  | zero =>
    refine ⟨[0,0],rfl,fun k _ => ?_⟩
    induction k with
    | zero => exact List.prefix_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨t, ht⟩ := ih (Nat.zero_le k)
      rw [← ht]
      exact ⟨1::0::step t,rfl⟩
  | succ n ih =>
    obtain ⟨l, hl, h⟩ := ih
    obtain ⟨h₁, _, h₃⟩ := cut hl (inheritSafe (h n le_rfl))
    have len : 2*(n+1+1) ≤ (step l).length := by
      by_cases hn : n = 0
      · subst n
        have lh := List.prefix_iff_eq_take.mp (h 0 le_rfl)
        rw [hl] at lh
        rw [lh]
        decide
      · omega
    refine ⟨(step l).take (2*(n+1+1)), by simp [len], ?_⟩
    rintro (_|k) hk
    · omega
    apply (List.take_prefix _ _).trans
    rw [Function.iterate_succ_apply']
    obtain ⟨t, ht⟩ := h k (by omega)
    rw [← ht, h₃]
    exact ⟨step t,rfl⟩

lemma stable (n k : ℕ) (hk : n ≤ k) : (List.range n).map w <+: step^[k] [0,0] := by
  have len : n ≤ (step^[k] [0,0]).length := by
    obtain ⟨l, hl, h⟩ := common n
    have := (h k hk).length_le
    omega
  rw [List.prefix_iff_eq_take, List.length_map, List.length_range]
  apply List.ext_getElem (by simp [len])
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  obtain ⟨l, hl, h⟩ := common i
  have il : i < l.length := by omega
  have he := (h (i+1) (by omega)).getElem il
  have he' := (h k (by omega)).getElem il
  rw [List.getElem_map, List.getElem_range, List.getElem_take, w,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (il.trans_le (h (i+1) (by omega)).length_le)]
  exact he.symm.trans he'

lemma zeros (n : ℕ) :
    ((List.range n).map w).count 0 = Nat.count (fun i => w i = 0) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, List.range_succ, List.map_append, List.count_append, ih]
    by_cases h : w n = 0 <;> simp [h]

lemma pairFacts (n : ℕ) :
    3*n ≤ (step ((List.range (2*n)).map w)).length ∧
    (step ((List.range (2*n)).map w)).length =
      2*n + Nat.count (fun i => w i = 0) (2*n) ∧
    ∀ t, step (((List.range (2*n)).map w) ++ t) =
      step ((List.range (2*n)).map w) ++ step t := by
  rw [← zeros]
  exact cut (by simp) (inheritSafe (stable (2*n) _ le_rfl))

lemma fixed (n : ℕ) : let l := step ((List.range (2*n)).map w)
    (List.range l.length).map w = l := by
  intro l
  let k := l.length + 2*n
  obtain ⟨t, ht⟩ := stable (2*n) k (by unfold k; omega)
  have hp : l <+: step^[k+1] [0,0] := by
    rw [Function.iterate_succ_apply', ← ht, (pairFacts n).2.2]
    exact ⟨step t, rfl⟩
  have hq := List.prefix_iff_eq_take.mp (stable l.length (k+1) (by unfold k; omega))
  rw [List.length_map, List.length_range] at hq
  exact hq.trans (List.prefix_iff_eq_take.mp hp).symm

lemma imageCount (n : ℕ) :
    (step ((List.range (2*n)).map w)).count 0 =
      2*n + Nat.count (fun i => w (2*i+1) = 0) n ∧
    Nat.count (fun i => w i = 0) (2*n) =
      Nat.count (fun i => w (2*i) = 0) n + Nat.count (fun i => w (2*i+1) = 0) n := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    have h := inheritSafe (stable (2*n+2) _ le_rfl) (2*n) (by simp)
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at h
    simp only [List.getElem_map, List.getElem_range, Option.getD_some] at h
    have hh : (w (2*n) = 0 ∧ w (2*n+1) = 0) ∨ (w (2*n) = 0 ∧ w (2*n+1) = 1) ∨
        (w (2*n) = 1 ∧ w (2*n+1) = 0) := by omega
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append,
        List.append_assoc, (pairFacts n).2.2, List.count_append, ih.1]
    rcases hh with ⟨h₀,h₁⟩|⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;>
      simp [Nat.count_succ, ih.2, h₀, h₁, step] <;> omega

/-- The number of zeros up to the end of an image is known exactly. -/
lemma image (n : ℕ) :
    n ≤ Nat.count (fun i => w i = 0) (2*n) ∧
    Nat.count (fun i => w i = 0) (2*n + Nat.count (fun i => w i = 0) (2*n)) =
      2*n + Nat.count (fun i => w (2*i+1) = 0) n := by
  obtain ⟨h,h',_⟩ := pairFacts n
  refine ⟨by omega, ?_⟩
  rw [← h', ← zeros, fixed n]
  exact (imageCount n).1

lemma lipschitz (i j : ℕ) (h : i ≤ j) :
    Nat.count (fun i => w i = 0) j + i ≤ Nat.count (fun i => w i = 0) i + j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Nat.count_succ]; split <;> omega

lemma positions (n : ℕ) (hn : 3 ≤ n) :
    Nat.count (fun i => w i = 0) (a n) = n ∧ n < a n ∧ a n ≤ 2*n := by
  have inf : (Set.ofPred (fun i => w i = 0)).Infinite := by
    intro hf
    have := (image (hf.toFinset.card + 1)).1.trans (Nat.count_le_card hf _)
    omega
  have hv : Nat.count (fun i => w i = 0) (a n) = n := by
    rw [a, Nat.count_nth_succ_of_infinite inf]
    omega
  have ht := Nat.nth_lt_of_lt_count (lt_of_lt_of_le
    (show n-1 < n by omega) (image n).1)
  have h3 : Nat.count (fun i => w i = 0) 3 = 2 := by
    simp only [Nat.count_succ, Nat.count_zero]
    decide
  have hl : n ≤ a n := hv.ge.trans (Nat.count_le (fun i => w i = 0))
  have := lipschitz 3 (a n) (by omega)
  refine ⟨hv, by omega, ?_⟩
  unfold a
  omega

/-- Every prefix ends less than one tile after a complete image. -/
lemma nearby (k : ℕ) : ∃ n : ℕ, 2*n + Nat.count (fun i => w i = 0) (2*n) ≤ k ∧
    k ≤ 2*n + Nat.count (fun i => w i = 0) (2*n) + 3 := by
  have ex : ∃ n, k < 2*n + Nat.count (fun i => w i = 0) (2*n) := ⟨k+1, by omega⟩
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he] at h; simp at h
  | succ n =>
    have h' := Nat.find_min ex (m := n) (by omega)
    rw [he] at h
    have := lipschitz (2*n) (2*(n+1)) (by omega)
    exact ⟨n, by omega, by omega⟩

/-- The prefix discrepancy has multiplier 1/2 - z on image boundaries.
The forcing term is half the imbalance between the columns of the pairs. -/
lemma density (h₁ : H1) (h₂ : H2) (z : ℝ)
    (hz : z^2 + z/2 = 1) (hz₁ : 1/2 ≤ z) (hz₂ : z ≤ 1)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      |(Nat.count (fun i => w i = 0) k : ℝ) - z*k| ≤ ε*k + C := by
  obtain ⟨A, ha⟩ := h₁ ε he
  obtain ⟨B, hb⟩ := h₂ ε he
  let C := |A| + |B| + 8
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · simpa [hk] using hc
    obtain ⟨n,hl,hu⟩ := nearby k
    let Z := Nat.count (fun i => w i = 0)
    let m := 2*n + Z (2*n)
    have hmn : 3*n ≤ m := by have := (image n).1; unfold m Z; omega
    change m ≤ k at hl
    change k ≤ m+3 at hu
    have hi := ih (2*n) (by omega)
    have ha' := ha n
    have hb' := hb n
    have hm : (m : ℝ) = 2*n + (Z (2*n) : ℝ) := by unfold m; push_cast; ring
    have hZ : (Z m : ℝ) = 2*n + (Nat.count (fun i => w (2*i+1) = 0) n : ℝ) := by
      unfold m Z
      rw [(image n).2]
      push_cast
      rfl
    have hp : (Z (2*n) : ℝ) = (Nat.count (fun i => w (2*i) = 0) n : ℝ) +
        Nat.count (fun i => w (2*i+1) = 0) n := by
      unfold Z
      rw [(imageCount n).2, Nat.cast_add]
    have eq : (Z m : ℝ) - z*m =
        (1/2 - z)*((Z (2*n) : ℝ) - z*(2*n)) +
        ((Nat.count (fun i => w (2*i+1) = 0) n : ℝ) -
         Nat.count (fun i => w (2*i) = 0) n)/2 := by
      rw [hZ, hm, hp]
      linear_combination -2*(n : ℝ)*hz
    have eb : |(Z m : ℝ) - z*m| ≤ (ε*(2*n) + C)/2 + (ε*n + (|A| + |B|))/2 := by
      rw [eq]
      apply (abs_add_le _ _).trans
      gcongr
      · rw [abs_mul]
        push_cast at hi
        have hd : |1/2 - z| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (mul_le_mul hd hi (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        gcongr
        exact abs_le.mpr ⟨by linarith [le_abs_self A, abs_nonneg B],
          by linarith [le_abs_self B, abs_nonneg A]⟩
    have hm' : (m : ℝ) ≤ k := by exact_mod_cast hl
    have hu' : (k : ℝ) ≤ (m : ℝ)+3 := by exact_mod_cast hu
    have hn' : 3*(n : ℝ) ≤ m := by exact_mod_cast hmn
    have lo : (Z m : ℝ) ≤ Z k := by exact_mod_cast Nat.count_monotone (fun i => w i = 0) hl
    have up : (Z k : ℝ) + m ≤ (Z m : ℝ) + k := by exact_mod_cast lipschitz m k hl
    have ea : ε*(2*n : ℝ) ≤ ε*k := mul_le_mul_of_nonneg_left (by linarith) he.le
    have en : ε*(n : ℝ) ≤ ε*k := mul_le_mul_of_nonneg_left (by linarith) he.le
    have dz : 0 ≤ z*((k:ℝ) - m) := mul_nonneg (by linarith) (by linarith)
    have dz' : z*((k:ℝ) - m) ≤ 3 := by nlinarith
    change |(Z k : ℝ) - z*k| ≤ ε*k + C
    rw [abs_le] at eb ⊢
    unfold C at eb ⊢
    constructor <;> linarith

/-- The exceptional ranks are exactly the two initial zeros. The remaining
strict inequalities require no cancellation hypothesis at all. -/
lemma strictBounds (m : ℝ) (hm : 1.28 ≤ m) (n : ℕ) (hn : 3 ≤ n) :
    -1 < m - (a n : ℝ)/n ∧ m - (a n : ℝ)/n < m - 1 := by
  obtain ⟨_, h, h'⟩ := positions n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : (1:ℝ) < (a n : ℝ)/n := by
    rw [lt_div_iff₀ hn', one_mul]; exact_mod_cast h
  have hu : (a n : ℝ)/n ≤ 2 := by
    rw [div_le_iff₀ hn']; exact_mod_cast h'
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289002_c2.main := by
  intro h₁ h₂
  let z := (Real.sqrt 17 - 1)/4
  have hr : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hL : (4.12:ℝ) ≤ Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  have hU : Real.sqrt 17 < 4.16 := by nlinarith
  have hz : z^2 + z/2 = 1 := by unfold z; nlinarith
  have hz₁ : 1/2 ≤ z := by unfold z; linarith
  have hz₂ : z ≤ 1 := by unfold z; linarith
  have hm : 1.28 ≤ z+1/2 := by unfold z; linarith
  refine ⟨z+1/2, hm, by unfold z; linarith, ?_, strictBounds _ hm⟩
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨C, _, hC⟩ := density h₁ h₂ z hz hz₁ hz₂ (ε/8) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (4*C/ε)
  refine ⟨N+3, fun n hn => ?_⟩
  obtain ⟨ha, _, hu⟩ := positions n (by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 4*C < (n:ℝ)*ε := (div_lt_iff₀ he).mp
    (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  have ha' : (a n : ℝ) ≤ 2*n := by exact_mod_cast hu
  have hb := hC (a n)
  rw [ha, abs_le] at hb
  have hb' := mul_le_mul_of_nonneg_left ha' he.le
  have hid : z * ((a n : ℝ) - (z+1/2)*n) = z*(a n) - n := by
    linear_combination -(n : ℝ)*hz
  have hp : 0 < z := by linarith
  have hx : ε*(n:ℝ)/2 ≤ z * (ε*n) := by
    have := mul_le_mul_of_nonneg_right hz₁ (mul_pos he hn').le
    linarith
  rw [Real.dist_eq, div_sub' hn'.ne', abs_div, abs_of_pos hn', div_lt_iff₀ hn',
    abs_lt]
  constructor <;> apply (mul_lt_mul_iff_right₀ hp).mp <;> linarith

end OMA.R_oeis_a289002_c2_R1
