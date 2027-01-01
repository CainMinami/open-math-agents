import OMAStatements.S_oeis_a236754_c2
open OMA.S_oeis_a236754_c2

private theorem motion (l : List ℕ) (x : ℤ) :
    OMA.S_oeis_a236754_c2.traverse l x = if l.length % 2 = 0 then x - 2 * balance l else 2 * balance l - x := by
  induction l generalizing x with
  | nil => simp [OMA.S_oeis_a236754_c2.traverse, balance]
  | cons c l ih =>
    rw [OMA.S_oeis_a236754_c2.traverse, ih, balance, List.length_cons]
    split_ifs <;> omega

private theorem classify (l : List ℕ) (hp : 0 < l.length) (he : l.length % 2 = 0) :
    (IsLoop l ↔ balance l = 0) ∧ (IsExpanded l ↔ balance l ≠ 0) := by
  have lap (k : ℕ) : afterLaps l (start l) k = start l - 2 * balance l * k := by
    induction k with
    | zero => simp [afterLaps]
    | succ k ih =>
      rw [afterLaps, motion, if_pos he, ih, Nat.cast_succ]
      ring
  constructor
  · constructor
    · rintro ⟨k,hk,_,h⟩
      rw [lap] at h
      have hz : 2 * balance l * (k : ℤ) = 0 := by omega
      have hne : (k : ℤ) ≠ 0 := by omega
      simpa [Nat.ne_of_gt hk] using hz
    · intro h
      exact ⟨1, by decide, by simpa using he, by simp [lap, h]⟩
  · constructor
    · intro h hz
      let f := fun i : Fin l.length =>
        (OMA.S_oeis_a236754_c2.traverse (l.take i.val) (start l) - (l[i] : ℤ)).natAbs
      obtain ⟨k,i,hi⟩ := h (Finset.univ.sup f)
      simp only [lap, hz, mul_zero, zero_mul, sub_zero] at hi
      exact (not_lt_of_ge (Finset.le_sup (f := f) (Finset.mem_univ i))) hi
    · intro h B
      let i : Fin l.length := ⟨0,hp⟩
      let k := B + (start l - (l[i] : ℤ)).natAbs + 1
      refine ⟨k,i,?_⟩
      rw [lap]
      change B < (start l - 2 * balance l * (k : ℤ) - (l[i] : ℤ)).natAbs
      have hk : (0 : ℤ) ≤ k := by positivity
      rcases lt_or_gt_of_ne h with hn|hn
      · have := mul_le_mul_of_nonneg_right (show 2 * balance l ≤ -1 by omega) hk
        rw [neg_one_mul] at this
        unfold k at *
        omega
      · have := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * balance l by omega) hk
        rw [one_mul] at this
        unfold k at *
        omega

private theorem blocks (m : ℕ) :
    ∃ l : List ℕ, l.Perm (List.range (4*m)) ∧ balance l = 0 := by
  induction m with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ m ih =>
    obtain ⟨l,hl,hz⟩ := ih
    let a := 4*m
    refine ⟨(a+3)::(a+2)::a::(a+1)::l, ?_, ?_⟩
    · rw [show 4*(m+1) = a+4 by omega]
      apply List.Perm.trans _ (List.reverse_perm _)
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      apply List.Perm.cons
      apply List.Perm.cons
      exact (List.Perm.swap _ _ _).trans
        ((hl.trans (List.reverse_perm _).symm).cons a |>.cons (a+1))
    · simp only [balance,hz]
      omega

private theorem parity (l : List ℕ) : balance l % 2 = (l.sum : ℤ) % 2 := by
  induction l with
  | nil => simp [balance]
  | cons a l ih =>
    rw [balance,List.sum_cons,Nat.cast_add]
    omega

private theorem rangeParity (m : ℕ) : (List.range (4*m+2)).sum % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 4*(m+1)+2 = 4*m+2+4 by omega]
    generalize 4*m+2 = a at *
    simp only [List.range_succ,List.sum_append,List.sum_singleton]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a236754_c2.main := by
  classical
  refine ⟨?_, ?_, classify, ?_⟩
  · intro n hn
    have allLoop (l : List ℕ) (hl : l.Perm (List.range n)) : IsLoop l := by
      have len := hl.length_eq.trans (List.length_range)
      have ho : l.length % 2 ≠ 0 := by omega
      refine ⟨2,by decide,by omega,?_⟩
      simp only [afterLaps, motion, if_neg ho]
      ring
    refine ⟨allLoop, ?_⟩
    unfold loopCount
    rw [List.filter_eq_self.mpr, List.length_permutations, List.length_range]
    intro l hl
    exact decide_eq_true (allLoop l (List.mem_permutations.mp hl))
  · intro n hn hm
    obtain ⟨l,hl,hz⟩ := blocks (n/4)
    rw [show 4*(n/4) = n by omega] at hl
    have len := hl.length_eq.trans List.length_range
    refine ⟨⟨l,hl,(classify l (by omega) (by omega)).1.mpr hz⟩,?_⟩
    obtain ⟨s,hs,he⟩ := blocks (n/4-1)
    let a := 4*(n/4-1)
    let t := (a+3)::(a+2)::(a+1)::a::s
    have ht : t.Perm (List.range n) := by
      rw [show n = a+4 by omega]
      apply List.Perm.trans _ (List.reverse_perm _)
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      exact ((((hs.trans (List.reverse_perm _).symm).cons a).cons (a+1)).cons (a+2)).cons (a+3)
    have lt := ht.length_eq.trans List.length_range
    refine ⟨t,ht,(classify t (by omega) (by omega)).2.mpr ?_⟩
    simp only [t,balance,he]
    omega
  · intro n hn l hl
    have len := hl.length_eq.trans List.length_range
    have h := rangeParity (n/4)
    rw [show 4*(n/4)+2 = n by omega, ← hl.sum_eq] at h
    have hp := parity l
    have hne : balance l ≠ 0 := by omega
    obtain ⟨hc,he⟩ := classify l (by omega) (by omega)
    exact ⟨mt hc.mp hne, he.mpr hne⟩
