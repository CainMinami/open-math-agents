import OMAStatements.S_oeis_a008319

namespace OMA.S_oeis_a008319

/-- Membership in the sequence. -/
def InT (m : ℕ) : Prop := ∃ n, 1 ≤ n ∧ a n = m

theorem isSumSqOf_iff {l : List ℕ} {m : ℕ} :
    IsSumSqOf l m ↔ ∃ s : List ℕ, s.Sublist l ∧ (s.map (· ^ 2)).sum = m := by
  simp [IsSumSqOf, List.mem_sublists]

theorem IsSumSqOf.mono {l l' : List ℕ} {m : ℕ} (h : l.Sublist l') (hm : IsSumSqOf l m) :
    IsSumSqOf l' m := by
  rw [isSumSqOf_iff] at *
  obtain ⟨s, hs, rfl⟩ := hm
  exact ⟨s, hs.trans h, rfl⟩

theorem IsSumSqOf.append_single {l : List ℕ} {m : ℕ} (x : ℕ) (hm : IsSumSqOf l m) :
    IsSumSqOf (l ++ [x]) (m + x ^ 2) := by
  rw [isSumSqOf_iff] at *
  obtain ⟨s, hs, rfl⟩ := hm
  exact ⟨s ++ [x], hs.append (List.Sublist.refl _), by simp⟩

theorem isSumSqOf_nil {m : ℕ} : IsSumSqOf [] m ↔ m = 0 := by
  simp [isSumSqOf_iff, eq_comm]

theorem isSumSqOf_cons {t : ℕ} {l : List ℕ} {m : ℕ} :
    IsSumSqOf (t :: l) m ↔ IsSumSqOf l m ∨ (t ^ 2 ≤ m ∧ IsSumSqOf l (m - t ^ 2)) := by
  simp only [isSumSqOf_iff, List.sublist_cons_iff]
  constructor
  · rintro ⟨s, hs | ⟨r, rfl, hr⟩, rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · right
      refine ⟨by simp, r, hr, by simp⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨h1, s, hs, h2⟩)
    · exact ⟨s, Or.inl hs, rfl⟩
    · refine ⟨t :: s, Or.inr ⟨s, rfl, hs⟩, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sq_le_of_mem {s : List ℕ} {t : ℕ} (ht : t ∈ s) : t ^ 2 ≤ (s.map (· ^ 2)).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem ht)

/-- Bitset (truncated to `B` bits) of the set of sums of squares of sublists of `l`. -/
def bitsT (B : ℕ) : List ℕ → ℕ
  | [] => 1 % 2 ^ B
  | t :: l => (bitsT B l ||| (bitsT B l <<< t ^ 2)) % 2 ^ B

theorem testBit_bitsT (B : ℕ) :
    ∀ (l : List ℕ) (m : ℕ), (bitsT B l).testBit m = true ↔ m < B ∧ IsSumSqOf l m
  | [], m => by
    rw [bitsT, Nat.testBit_mod_two_pow, isSumSqOf_nil]
    rcases m with _ | m
    · simp
    · simp [Nat.testBit_succ]
  | t :: l, m => by
    rw [bitsT, Nat.testBit_mod_two_pow, Nat.testBit_lor, Nat.testBit_shiftLeft, isSumSqOf_cons]
    have h1 := testBit_bitsT B l m
    have h2 := testBit_bitsT B l (m - t ^ 2)
    by_cases hm : m < B
    · by_cases ht : t ^ 2 ≤ m
      · have : m - t ^ 2 < B := by omega
        simp_all
      · simp [hm, ht, h1]
    · simp_all

theorem testBit_of_window {x s n : ℕ} (h : (x >>> s) % 2 ^ n = 2 ^ n - 1) {m : ℕ}
    (h1 : s ≤ m) (h2 : m < s + n) : x.testBit m = true := by
  have := congrArg (fun y => y.testBit (m - s)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at this
  have e : s + (m - s) = m := by omega
  rw [e] at this
  have hl : m - s < n := by omega
  simpa [hl] using this

theorem a_one : a 1 = 1 := rfl
theorem a_two : a 2 = 1 := rfl
theorem terms_two : terms 2 = [1, 1] := rfl

theorem a_add_three (n : ℕ) : a (n + 3) = next (terms (n + 2)) (a (n + 2)) := by
  simp only [a]
  rw [terms]
  simp

theorem terms_add_three (n : ℕ) : terms (n + 3) = terms (n + 2) ++ [a (n + 3)] := by
  rw [a_add_three, terms]
  rfl

theorem terms_succ (n : ℕ) (hn : 1 ≤ n) : terms (n + 1) = terms n ++ [a (n + 1)] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases k with _ | k
  · rfl
  · exact terms_add_three k

theorem terms_eq_map : ∀ n, terms n = (List.range n).map (fun i => a (i + 1))
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [terms_succ (n + 1) (by omega), terms_eq_map (n + 1),
      show List.range (n + 2) = List.range (n + 1) ++ [n + 1] from List.range_succ,
      List.map_append]
    rfl

theorem mem_terms {n t : ℕ} : t ∈ terms n ↔ ∃ i < n, a (i + 1) = t := by
  simp [terms_eq_map]

theorem terms_sublist_succ (n : ℕ) : (terms n).Sublist (terms (n + 1)) := by
  rcases n with _ | n
  · exact List.nil_sublist _
  · rw [terms_succ (n + 1) (by omega)]
    exact List.sublist_append_left _ _

theorem terms_mono {i j : ℕ} (h : i ≤ j) : (terms i).Sublist (terms j) := by
  induction j, h using Nat.le_induction with
  | base => exact List.Sublist.refl _
  | succ j _ ih => exact ih.trans (terms_sublist_succ j)

theorem one_mem_terms {n : ℕ} (hn : 1 ≤ n) : 1 ∈ terms n :=
  mem_terms.mpr ⟨0, hn, rfl⟩

theorem hex (n : ℕ) : ∃ m, a (n + 2) < m ∧ IsSumSqOf (terms (n + 2)) m := by
  refine ⟨1 + a (n + 2) ^ 2, ?_, ?_⟩
  · have := Nat.le_self_pow (n := 2) (by norm_num) (a (n + 2))
    omega
  · rw [terms_succ (n + 1) (by omega)]
    have h1 : IsSumSqOf (terms (n + 1)) 1 := by
      rw [isSumSqOf_iff]
      exact ⟨[1], List.singleton_sublist.mpr (one_mem_terms (by omega)), rfl⟩
    exact h1.append_single _

theorem a_lt_succ (n : ℕ) : a (n + 2) < a (n + 3) := by
  have h := hex n
  rw [a_add_three, next, dif_pos h]
  exact (Nat.find_spec h).1

theorem a_spec (n : ℕ) : IsSumSqOf (terms (n + 2)) (a (n + 3)) := by
  have h := hex n
  rw [a_add_three, next, dif_pos h]
  exact (Nat.find_spec h).2

theorem a_min (n m : ℕ) (h1 : a (n + 2) < m) (h2 : IsSumSqOf (terms (n + 2)) m) :
    a (n + 3) ≤ m := by
  have h := hex n
  rw [a_add_three, next, dif_pos h]
  exact Nat.find_min' h ⟨h1, h2⟩

theorem a_le {k i : ℕ} (hk : 1 ≤ k) (hki : k ≤ i) : a k ≤ a i := by
  induction i, hki using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply ih.trans
    rcases i with _ | _ | i
    · omega
    · exact le_rfl
    · exact (a_lt_succ i).le

/-- `m` is a sum of squares of distinct terms that are all `< x`. -/
def V (x m : ℕ) : Prop := ∃ j, (∀ t ∈ terms j, t < x) ∧ IsSumSqOf (terms j) m

theorem V.mono {x y m : ℕ} (hxy : x ≤ y) (h : V x m) : V y m := by
  obtain ⟨j, hj, hm⟩ := h
  exact ⟨j, fun t ht => lt_of_lt_of_le (hj t ht) hxy, hm⟩

theorem V_two {m : ℕ} (h : IsSumSqOf [1, 1] m) : V 2 m :=
  ⟨2, by intro t ht; rw [terms_two] at ht; simp at ht; omega, h⟩

theorem V_add {x m : ℕ} (hx2 : 2 ≤ x) (hx : InT x) (hm : V x m) : V (x + 1) (m + x ^ 2) := by
  obtain ⟨i, hi1, rfl⟩ := hx
  obtain ⟨j, hj, hjm⟩ := hm
  have hi3 : 3 ≤ i := by
    by_contra h
    interval_cases i <;> simp [a_one, a_two] at hx2
  have hji : j ≤ i - 1 := by
    by_contra h
    exact lt_irrefl _ (hj _ (mem_terms.mpr ⟨i - 1, by omega, by rw [Nat.sub_add_cancel hi1]⟩))
  refine ⟨i, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := mem_terms.mp ht
    have := a_le (k := k + 1) (i := i) (by omega) (by omega)
    omega
  · have e := terms_succ (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi1] at e
    rw [e]
    exact (hjm.mono (terms_mono hji)).append_single _

theorem InT_of_V {x : ℕ} (hx : 2 ≤ x) (h : V x x) : InT x := by
  obtain ⟨j, hj, hjx⟩ := h
  have mono : StrictMono (fun i => a (i+3)) := strictMono_nat_of_lt_succ fun i => a_lt_succ (i+1)
  have hit : ∃ k, x ≤ a (k+3) := ⟨x, mono.id_le x⟩
  let k := Nat.find hit
  have high : x ≤ a (k+3) := Nat.find_spec hit
  have low : a (k+2) < x := by
    cases he : k with
    | zero => exact lt_of_lt_of_le (by decide : a 2 < 2) hx
    | succ r => exact lt_of_not_ge (Nat.find_min hit (show r < k by omega))
  have le : j ≤ k+2 := by
    by_contra! h
    exact (hj _ (mem_terms.mpr ⟨k+2,h,rfl⟩)).not_ge high
  exact ⟨k+3, by omega, le_antisymm (a_min k x low (hjx.mono (terms_mono le))) high⟩

def B0 : ℕ := 798342

/-- Checks that a decreasing list ending in `1, 1` consists of terms, each being a sum of
squares of the smaller ones. -/
def chk : List ℕ → Bool
  | [] => true
  | [t] => t == 1
  | [t, u] => t == 1 && u == 1
  | t :: u :: v :: l =>
      decide (u < t) && (bitsT B0 (u :: v :: l)).testBit t && chk (u :: v :: l)

theorem chk_spec : ∀ (t : ℕ) (L : List ℕ), chk (t :: L) = true →
    InT t ∧ 1 ≤ t ∧ ∀ m, IsSumSqOf (t :: L) m → V (t + 1) m
  | t, [], h => by
    simp only [chk, beq_iff_eq] at h
    subst h
    refine ⟨⟨1, le_rfl, rfl⟩, le_rfl, fun m hm => V_two (hm.mono ?_)⟩
    exact List.Sublist.cons _ (List.Sublist.refl _)
  | t, [u], h => by
    simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨1, le_rfl, rfl⟩, le_rfl, fun m hm => V_two hm⟩
  | t, u :: v :: l, h => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hut, hbit⟩, hrest⟩ := h
    obtain ⟨hu, hu1, hV⟩ := chk_spec u (v :: l) hrest
    have ht := (testBit_bitsT B0 _ t).mp hbit
    have htT : InT t := InT_of_V (by omega) ((hV t ht.2).mono (by omega))
    refine ⟨htT, by omega, fun m hm => ?_⟩
    rcases isSumSqOf_cons.mp hm with hm | ⟨h1, h2⟩
    · exact (hV m hm).mono (by omega)
    · have := V_add (by omega) htT ((hV _ h2).mono (by omega))
      rwa [Nat.sub_add_cancel h1] at this

/-- A 49-term certificate suffices to fill the entire first window.
Each entry after the two ones is generated by the preceding smaller entries. -/
def Kl : List ℕ := [276, 274, 273, 272, 262, 261, 260, 258, 257, 256, 83, 82, 81, 79, 78, 77, 67, 66, 65, 63, 62, 61, 58, 57, 56, 54, 53, 52, 47, 46, 45, 43, 42, 41, 29, 27, 26, 25, 22, 20, 18, 17, 16, 6, 5, 4, 2, 1, 1]

theorem chk_Kl : chk Kl = true := by decide +kernel

theorem window_Kl : (bitsT B0 Kl >>> 893) % 2 ^ (893 ^ 2) = 2 ^ (893 ^ 2) - 1 := by
  decide +kernel

theorem base (m : ℕ) (h1 : 893 ≤ m) (h2 : m ≤ 893 ^ 2 + 892) : V 893 m := by
  have hb := testBit_of_window window_Kl (m := m) h1 (by omega)
  have hs := ((testBit_bitsT B0 Kl m).mp hb).2
  have := chk_spec 276 (Kl.tail) chk_Kl
  exact (this.2.2 m hs).mono (by norm_num)

theorem big : ∀ x, 893 ≤ x → ∀ m, 893 ≤ m → m ≤ x ^ 2 + 892 → V x m := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => exact base
  | succ x hx ih =>
    intro m hm1 hm2
    have hxT : InT x := InT_of_V (by omega) (ih x (by omega) (by nlinarith))
    by_cases hm : m ≤ x ^ 2 + 892
    · exact (ih m hm1 hm).mono (by omega)
    · have h3 : 893 ≤ m - x ^ 2 := by omega
      have h4 : m - x ^ 2 ≤ x ^ 2 + 892 := by
        have : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
        have : 2 * x + 1 ≤ x ^ 2 := by nlinarith
        omega
      have := V_add (by omega) hxT (ih _ h3 h4)
      rwa [Nat.sub_add_cancel (by omega)] at this

def L16 : List ℕ := [1, 1, 2, 4, 5, 6, 16, 17, 18, 20, 21, 22, 25, 26, 27, 29]

-- For exclusion we only need an upper bound on the terms below 30.
-- The allowed list is closed under forming a new sum in this range.
theorem filter_terms_sublist (n : ℕ) :
    ((terms (n+2)).filter (fun t => decide (t < 30))).Sublist L16 := by
  have closed : ∀ t < 30, 1 < t → (bitsT 30 L16).testBit t = true →
      ((L16.filter (fun u => decide (u < t))) ++ [t]).Sublist L16 := by decide +kernel
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show n+1+2 = n+3 by omega, terms_add_three, List.filter_append]
    have lt := a_lt_succ n
    by_cases small : a (n+3) < 30
    · have prev (x : ℕ) (hx : x ∈ terms (n+2)) : x < a (n+3) := by
        obtain ⟨i, hi, rfl⟩ := mem_terms.mp hx
        exact lt_of_le_of_lt (a_le (by omega) hi) lt
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true ((prev x hx).trans small))] at ih ⊢
      have h1 : 1 < a (n+3) := lt_of_le_of_lt (a_le (k:=2) (by omega) (by omega)) lt
      have h := closed _ small h1 ((testBit_bitsT _ _ _).mpr ⟨small,(a_spec n).mono ih⟩)
      have hs := ih.filter (fun x => decide (x < a (n+3)))
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (prev x hx))] at hs
      simpa [small] using (hs.append_right [a (n+3)]).trans h
    · simpa [small] using ih

theorem not_892 : ¬ ∃ n, 1 ≤ n ∧ a n = 892 := by
  rintro ⟨n, hn, h⟩
  have hn3 : 3 ≤ n := by
    by_contra h'
    interval_cases n <;> simp [a_one, a_two] at h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hs := a_spec k
  rw [h, isSumSqOf_iff] at hs
  obtain ⟨s, hs, hsum⟩ := hs
  have hlt : ∀ t ∈ s, t < 30 := by
    intro t ht
    have := sq_le_of_mem ht
    rw [hsum] at this
    nlinarith
  have hsf : s.Sublist ((terms (k + 2)).filter (fun t => decide (t < 30))) := by
    have := hs.filter (fun t => decide (t < 30))
    rwa [List.filter_eq_self.mpr (by simpa using hlt)] at this
  have h892 : IsSumSqOf L16 892 :=
    isSumSqOf_iff.mpr ⟨s, hsf.trans (filter_terms_sublist _), hsum⟩
  have hb : (bitsT 1000 L16).testBit 892 = false := by decide +kernel
  rw [← Bool.not_eq_true, testBit_bitsT] at hb
  exact hb ⟨by norm_num, h892⟩

end OMA.S_oeis_a008319

open OMA.S_oeis_a008319

theorem OMA.solution : type_of% @OMA.S_oeis_a008319.main := by
  refine ⟨not_892, fun m hm => ?_⟩
  exact InT_of_V (by omega) (big m (by omega) m (by omega) (by nlinarith))
