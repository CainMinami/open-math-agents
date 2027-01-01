import OMAReductions.R_oeis_a251239_c2_R1_H4_R1
import Mathlib

/-!
# Shape of the first multiple in the Yellowstone permutation

Until the first multiple of p, all prime factors are at most p.
Indeed, if r is a shared factor from two places back, r*p is an
unused candidate. This also bounds each term by p², which prevents
the distinct values of the permutation from avoiding p indefinitely.

The prefix of length n+3 records exactly the first n+3 one-based
terms. To show that the next choice always exists, multiply the
penultimate entry by one more than a large multiple of the last entry.
-/

open OMA.S_oeis_a251239_c2

namespace YellowstoneShape

private lemma rowLen (n : ℕ) : (rowList n).length = n+3 := by
  induction n with
  | zero => simp [rowList]
  | succ n ih => simp [rowList,ih]

private lemma start : Y 1 = 1 ∧ Y 2 = 2 ∧ Y 3 = 3 := by
  simp only [Y, rowList]
  exact ⟨rfl,rfl,rfl⟩

private lemma advance (n : ℕ) :
    Y (n+4) = OMA.S_oeis_a251239_c2.next (rowList n) := by
  unfold Y
  rw [show n+4-1 = n+3 by omega, rowList, List.getD_append _ _ _ _ (by rw [rowLen]; omega),
    rowList, List.getD_append _ _ _ _ (by rw [rowLen]; omega),
    rowList, List.getD_append _ _ _ _ (by rw [rowLen]; omega), rowList,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [rowLen]),rowLen,
    Nat.sub_self]
  rfl

private def valid (n m : ℕ) : Prop :=
  m ∉ rowList n ∧ Nat.gcd (Y (n+3)) m = 1 ∧ 1 < Nat.gcd (Y (n+2)) m

private lemma history (n : ℕ) :
    (∀ m : ℕ, m ∈ rowList n ↔ ∃ j, 1 ≤ j ∧ j ≤ n+3 ∧ Y j = m) ∧
    (rowList n).getLastD 0 = Y (n+3) ∧
    (rowList n).dropLast.getLastD 0 = Y (n+2) := by
  induction n with
  | zero =>
    obtain ⟨o,t,s⟩ := start
    refine ⟨?_,by rw [rowList,show 0+3=3 by rfl,s]; rfl,
      by rw [rowList,show 0+2=2 by rfl,t]; rfl⟩
    intro m
    simp only [rowList,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨1,by decide,by decide,o⟩
      · exact ⟨2,by decide,by decide,t⟩
      · exact ⟨3,by decide,by decide,s⟩
    · rintro ⟨j,l,u,rfl⟩
      interval_cases j <;> simp [o,t,s]
  | succ n ih =>
    have h : rowList (n+1) = rowList n ++ [Y (n+4)] := by
      rw [rowList,advance n]
    rw [h]
    refine ⟨?_,?_,?_⟩
    · intro m
      rw [List.mem_append, List.mem_singleton, ih.1]
      constructor
      · rintro (⟨j,l,u,rfl⟩|rfl)
        · exact ⟨j,l,by omega,rfl⟩
        · exact ⟨n+4,by omega,by omega,rfl⟩
      · rintro ⟨j,l,u,rfl⟩
        by_cases e : j = n+4
        · exact Or.inr (by rw [e])
        exact Or.inl ⟨j,l,by omega,rfl⟩
    · rw [List.getLastD_concat]
    · rw [List.dropLast_concat]
      exact ih.2.1

private lemma least (n : ℕ) (a : 1 < Y (n+2)) (b : 1 < Y (n+3))
    (c : (Y (n+3)).Coprime (Y (n+2))) :
    valid n (Y (n+4)) ∧ ∀ m, valid n m → Y (n+4) ≤ m := by
  have hx : {m | valid n m}.Nonempty := by
    let t := (rowList n).sum
    let k := 1 + t * Y (n+3)
    have l : t < Y (n+2) * k := by
      have h := Nat.le_mul_of_pos_right t (by omega : 0 < Y (n+3))
      exact lt_of_lt_of_le (by unfold k; omega : t < k)
        (Nat.le_mul_of_pos_left k (by omega))
    refine ⟨Y (n+2)*k,fun h => (Nat.not_le_of_lt l) (List.le_sum_of_mem h),?_,?_⟩
    · apply Nat.Coprime.gcd_eq_one
      apply Nat.coprime_mul_iff_right.mpr
      exact ⟨c, by unfold k; rw [Nat.coprime_add_mul_right_right]; simp⟩
    · rw [Nat.gcd_mul_right_right]
      exact a
  rw [advance, OMA.S_oeis_a251239_c2.next,(history n).2.1,(history n).2.2]
  exact ⟨Nat.sInf_mem hx, fun _ h => Nat.sInf_le (show _ ∈ {m | valid n m} from h)⟩

private lemma inv (n : ℕ) :
    1 < Y (n+2) ∧ 1 < Y (n+3) ∧ (Y (n+3)).Coprime (Y (n+2)) := by
  induction n with
  | zero =>
    change 1 < Y 2 ∧ 1 < Y 3 ∧ (Y 3).Coprime (Y 2)
    rw [start.2.1, start.2.2]
    decide
  | succ n ih =>
    have h := (least n ih.1 ih.2.1 ih.2.2).1
    have cop : (Y (n+3)).Coprime (Y (n+4)) := h.2.1
    refine ⟨ih.2.1,?_, cop.symm⟩
    change 1 < Y (n+4)
    by_contra! bad
    rcases (show Y (n+4) = 0 ∨ Y (n+4) = 1 by omega) with z|z
    · have := cop.gcd_eq_one
      rw [z,Nat.gcd_zero_right] at this
      omega
    · have := h.2.2
      simp [z] at this

private lemma greedy : OMA.R_oeis_a251239_c2_R1.H3 := by
  intro i hi
  obtain ⟨n,rfl⟩ : ∃ n, i = n+4 := ⟨i-4, by omega⟩
  have c := inv n
  obtain ⟨h,le⟩ := least n c.1 c.2.1 c.2.2
  have cop : (Y (n+3)).Coprime (Y (n+4)) := h.2.1
  rw [show n+4-1=n+3 by omega,show n+4-2=n+2 by omega]
  refine ⟨lt_trans Nat.zero_lt_one (inv (n+1)).2.1,cop.symm,?_,?_,?_⟩
  · intro e
    exact (Nat.ne_of_gt h.2.2) e.symm.gcd_eq_one
  · intro j lj uj eq
    exact h.1 ((history n).1 _ |>.mpr ⟨j,lj,by omega,eq⟩)
  · intro m pos lt last prev
    have mem : m ∈ rowList n := by
      by_contra hm
      apply (Nat.not_le_of_lt lt) (le m ⟨hm,last.symm.gcd_eq_one,?_⟩)
      have ne : Nat.gcd (Y (n+2)) m ≠ 1 := fun e => prev (Nat.Coprime.symm e)
      have hp := Nat.gcd_pos_of_pos_right (Y (n+2)) pos
      omega
    obtain ⟨j,l,u,eq⟩ := ((history n).1 m).mp mem
    exact ⟨j,l,by omega,eq⟩


private lemma tiny (i : ℕ) (l : 1 ≤ i) (u : i < 4) : 0 < Y i ∧ Y i ≤ 3 := by
  obtain ⟨a,b,c⟩ := start
  interval_cases i <;> simp [a,b,c]

private lemma before (p : ℕ) (hp : p.Prime) (lp : 7 < p) (i : ℕ) (hi : 1 ≤ i)
    (unseen : ∀ j, 1 ≤ j → j < i → ¬ p ∣ Y j) :
    Y i ≤ p*p ∧ ∀ q, Nat.Prime q → q ∣ Y i → q ≤ p := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < 4
    · obtain ⟨pos,le⟩ := tiny i hi small
      refine ⟨by nlinarith, fun q _ d => ?_⟩
      exact (Nat.le_of_dvd pos d).trans (by omega)
    obtain ⟨pos,c,nd,_,minim⟩ := greedy i (by omega)
    obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd
      (show Nat.gcd (Y i) (Y (i-2)) ≠ 1 from nd)
    obtain ⟨dr,ds⟩ := Nat.dvd_gcd_iff.mp d
    have hprev := ih (i-2) (by omega) (by omega) (fun j l u => unseen j l (by omega))
    have rle := hprev.2 r hr ds
    have rlt : r < p := lt_of_le_of_ne rle fun e =>
      unseen (i-2) (by omega) (by omega) (e ▸ ds)
    have upper : Y i ≤ r*p := by
      by_contra! bad
      have cr := c.of_dvd_left dr
      have cp := hp.coprime_iff_not_dvd.mpr (unseen (i-1) (by omega) (by omega))
      have ncp : ¬ (r*p).Coprime (Y (i-2)) :=
        fun h => hr.coprime_iff_not_dvd.mp (h.of_dvd_left (dvd_mul_right r p)) ds
      obtain ⟨j,l,u,e⟩ := minim (r*p) (Nat.mul_pos hr.pos hp.pos) bad (cr.mul_left cp) ncp
      exact unseen j l u (e.symm ▸ dvd_mul_left p r)
    refine ⟨upper.trans (Nat.mul_le_mul_right _ rle), fun q hq dq => ?_⟩
    by_contra! bad
    have cop := (Nat.coprime_primes hr hq).mpr (show r ≠ q by omega)
    have le := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd dr dq)
    exact (Nat.not_lt_of_le (le.trans upper)) (Nat.mul_lt_mul_of_pos_left bad hr.pos)

private lemma hit (p : ℕ) (hp : p.Prime) (lp : 7 < p) :
    4 ≤ first p ∧ p ∣ Y (first p) := by
  have nonempty : {i | 1 ≤ i ∧ p ∣ Y i}.Nonempty := by
    by_contra miss
    let f : ℕ → ℕ := fun i => Y (i+4)
    have inj : Function.Injective f := by
      intro i j e
      rcases lt_trichotomy i j with lt|eq|gt
      · exact ((greedy (j+4) (by omega)).2.2.2.1 (i+4) (by omega) (by omega) e).elim
      · exact eq
      exact ((greedy (i+4) (by omega)).2.2.2.1 (j+4) (by omega) (by omega) e.symm).elim
    apply (Set.infinite_range_of_injective inj).not_finite
    apply (Set.finite_Iic (p*p)).subset
    rintro _ ⟨i,rfl⟩
    exact (before p hp lp (i+4) (by omega) (fun j l _ d => miss ⟨j,l,d⟩)).1
  have pos : 1 ≤ first p ∧ p ∣ Y (first p) := Nat.sInf_mem nonempty
  refine ⟨?_,pos.2⟩
  by_contra! small
  obtain ⟨l,u⟩ := tiny _ pos.1 small
  have := Nat.le_of_dvd l pos.2
  omega


private lemma shape (p : ℕ) (hp : p.Prime) (lp : 7 < p) :
    ∃ r : ℕ, r.Prime ∧ Y (first p) = r*p := by
  obtain ⟨l,d⟩ := hit p hp lp
  let i := first p
  have unseen : ∀ j, 1 ≤ j → j < i → ¬ p ∣ Y j := by
    intro j lj uj dj
    exact Nat.not_le_of_gt uj (Nat.sInf_le (show j ∈ {i | 1 ≤ i ∧ p ∣ Y i} from ⟨lj,dj⟩))
  change 4 ≤ i at l
  obtain ⟨pos,c,nd,_,minim⟩ := greedy i l
  obtain ⟨r,hr,g⟩ := Nat.exists_prime_and_dvd
    (show Nat.gcd (Y i) (Y (i-2)) ≠ 1 from nd)
  obtain ⟨dr,ds⟩ := Nat.dvd_gcd_iff.mp g
  have ne : r ≠ p := fun e => unseen (i-2) (by omega) (by omega) (e ▸ ds)
  have dv := ((Nat.coprime_primes hr hp).mpr ne).mul_dvd_of_dvd_of_dvd dr d
  refine ⟨r,hr, le_antisymm ?_ (Nat.le_of_dvd pos dv)⟩
  change Y i ≤ r*p
  by_contra! bad
  have cr := c.of_dvd_left dr
  have cp := hp.coprime_iff_not_dvd.mpr (unseen (i-1) (by omega) (by omega))
  have ncp : ¬ (r*p).Coprime (Y (i-2)) :=
    fun h => hr.coprime_iff_not_dvd.mp (h.of_dvd_left (dvd_mul_right r p)) ds
  obtain ⟨j,lj,u,e⟩ := minim (r*p) (Nat.mul_pos hr.pos hp.pos) bad (cr.mul_left cp) ncp
  exact unseen j lj u (e.symm ▸ dvd_mul_left p r)

end YellowstoneShape

theorem OMA.solution : OMA.R_oeis_a251239_c2_R1_H4_R1.H1 := YellowstoneShape.shape

