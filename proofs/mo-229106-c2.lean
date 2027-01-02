import OMAStatements.S_mo_229106_c2

namespace OMA.S_mo_229106_c2
open Finset

lemma bc (n k : ℕ) : binom n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

lemma mz (d : ℕ) : mass d 0 = 0 := by
  simp [mass, bc]

lemma ms (d n : ℕ) : mass d (n+1) = total d n + mass d n := by
  simp only [mass, total, bc, Nat.choose_succ_succ, mul_add, sum_add_distrib]

lemma ts (d r : ℕ) : total (d+1) r = mass d r + mass d (r+1) := by
  rw [ms]
  unfold total mass
  simp only [bc]
  let g := fun k : ℕ => 2^k * d.choose k * r.choose k
  have h : (∑ k ∈ range (d+1), g k) = 1 + ∑ k ∈ range (d+1), g (k+1) := by
    rw [sum_range_succ' (fun k => g k) d, sum_range_succ (fun k => g (k+1)) d]
    simp [g, add_comm]
  rw [sum_range_succ' _ (d+1), h]
  have e : ∀ k : ℕ, 2^(k+1) * (d+1).choose (k+1) * r.choose (k+1) =
      2 * (2^k * d.choose k * r.choose (k+1)) + g (k+1) := by
    intro k
    simp only [g, Nat.choose_succ_succ, pow_succ]
    ring
  simp only [e, sum_add_distrib, ← mul_sum, Nat.choose_zero_right, pow_zero, one_mul]
  ring

lemma tz (r : ℕ) : total 0 r = 1 := by simp [total, bc]

lemma posT (d r : ℕ) : 0 < total d r := by
  induction d with
  | zero => simp [tz]
  | succ d ih => rw [ts, ms]; omega

lemma monoM (d : ℕ) : StrictMono (mass d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [ms]
  exact Nat.lt_add_of_pos_left (posT d n)


lemma locate (d v f l h : ℕ) (hl : mass d l ≤ v) (hh : v < mass d h)
    (hw : h ≤ l + 2^f) :
    let p := search d v f l h
    mass d p.1 ≤ v ∧ v < mass d (p.1+1) ∧ p.2 = f * (fee d + 10) := by
  induction f generalizing l h with
  | zero =>
    have : l < h := (monoM d).lt_iff_lt.mp (by omega)
    simp only [pow_zero] at hw
    obtain rfl : h = l+1 := by omega
    exact ⟨hl, hh, by simp [search]⟩
  | succ f ih =>
    rw [pow_succ] at hw
    simp only [search, Nat.succ_mul]
    split
    next he =>
      obtain ⟨a,b,c⟩ := ih l ((l+h)/2) hl he (by omega)
      exact ⟨a,b,by rw [c]; omega⟩
    next he =>
      obtain ⟨a,b,c⟩ := ih ((l+h)/2) h (by omega) hh (by omega)
      exact ⟨a,b,by rw [c]; omega⟩

lemma lookup (d r v : ℕ) (hv : v < mass d (r+1)) :
    let p := search d v r.size 0 (r+1)
    mass d p.1 ≤ v ∧ v < mass d (p.1+1) ∧ p.2 = r.size * (fee d + 10) :=
  locate d v _ _ _ (by simp [mz]) hv (by
    have : r < 2^r.size := Nat.size_le.mp le_rfl
    omega)

def pack (d r : ℕ) (j : ℤ) (t : ℕ) :=
  (if j < 0 then 0 else mass d r) + (mass d (r-j.natAbs) + t)

lemma spl (d r u : ℕ) (hu : u < total (d+1) r) :
    let p := split d r u
    p.1.natAbs ≤ r ∧ p.2.1 < total d (r-p.1.natAbs) ∧
    pack d r p.1 p.2.1 = u ∧ p.2.2 = r.size * (fee d + 10) + 2 * fee d + 30 := by
  rw [ts] at hu
  have hm : mass d r < mass d (r+1) := (monoM d) (Nat.lt_succ_self r)
  unfold split
  by_cases h : u < mass d r
  · obtain ⟨a,b,c⟩ := lookup d r u (by omega)
    have hl := (monoM d).lt_iff_lt.mp (lt_of_le_of_lt a h)
    rw [ms] at b
    simp only [if_pos h, pack, Int.natAbs_neg, Int.natAbs_natCast, c]
    rw [if_pos (by omega : -(↑(r - (search d u r.size 0 (r+1)).1) : ℤ) < 0),
      Nat.sub_sub_self (le_of_lt hl)]
    refine ⟨?_, ?_, ?_, trivial⟩ <;> omega
  · obtain ⟨a,b,c⟩ := lookup d r (u-mass d r) (by omega)
    have hl := (monoM d).lt_iff_lt.mp (lt_of_le_of_lt a (show u-mass d r < mass d (r+1) by omega))
    rw [ms] at b
    simp only [if_neg h, pack, Int.natAbs_natCast, c, Int.natCast_nonneg,
      not_lt_of_ge, ↓reduceIte, Nat.sub_sub_self (Nat.le_of_lt_succ hl)]
    refine ⟨?_, ?_, ?_, trivial⟩ <;> omega

lemma exactSearch (d r n t : ℕ) (hn : n ≤ r) (ht : t < total d n) :
    (search d (mass d n + t) r.size 0 (r+1)).1 = n := by
  have h : mass d n + t < mass d (n+1) := by rw [ms]; omega
  obtain ⟨a,b,_⟩ := lookup d r (mass d n + t)
    (lt_of_lt_of_le h ((monoM d).monotone (by omega)))
  have h₁ := (monoM d).lt_iff_lt.mp (lt_of_le_of_lt a h)
  have h₂ := (monoM d).lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right _ _) b)
  omega

lemma unpack (d r : ℕ) (j : ℤ) (t : ℕ) (hj : j.natAbs ≤ r)
    (ht : t < total d (r-j.natAbs)) :
    pack d r j t < total (d+1) r ∧
    (split d r (pack d r j t)).1 = j ∧ (split d r (pack d r j t)).2.1 = t := by
  have hs := exactSearch d r _ _ (Nat.sub_le r j.natAbs) ht
  have h : mass d (r-j.natAbs) + t < mass d (r-j.natAbs+1) := by rw [ms]; omega
  rw [ts]
  unfold split pack
  by_cases hj' : j < 0
  · have hv := lt_of_lt_of_le h ((monoM d).monotone (show r-j.natAbs+1 ≤ r by omega))
    simp only [if_pos hj', zero_add, if_pos hv, hs]
    omega
  · have hv := lt_of_lt_of_le h ((monoM d).monotone (show r-j.natAbs+1 ≤ r+1 by omega))
    simp only [if_neg hj', if_neg (not_lt_of_ge (Nat.le_add_right (mass d r)
      (mass d (r-j.natAbs)+t))), Nat.add_sub_cancel_left, hs]
    simp only [and_true]; omega

lemma bits (d r : ℕ) : total d r ≤ 2 ^ ((r.size+2)*d) := by
  induction d generalizing r with
  | zero => simp [tz]
  | succ d ih =>
    let B := 2 ^ ((r.size+2)*d)
    have aux : ∀ n ≤ r, mass d n ≤ n * B := by
      intro n
      induction n with
      | zero => simp [mz]
      | succ n hn =>
        intro h
        have h₁ : total d n ≤ B := (ih n).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d
            (Nat.add_le_add_right (Nat.size_le_size (by omega : n ≤ r)) 2)))
        rw [ms, Nat.succ_mul]
        have := hn (by omega)
        omega
    rw [ts, ms, Nat.mul_succ, pow_add]
    calc
      _ ≤ B * (2*r+1) := by
        have h₁ : total d r ≤ B := ih r
        have h₂ := aux r le_rfl
        rw [show B * (2*r+1) = r*B + (B + r*B) by ring]
        omega
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        have : r < 2^r.size := Nat.size_le.mp le_rfl
        rw [pow_add]
        omega

def rank : (d : ℕ) → ℕ → (Fin d → ℤ) → ℕ
  | 0, _, _ => 0
  | d+1, r, x => pack d r (x 0) (rank d (r-(x 0).natAbs) (Fin.tail x))

lemma rightInv (d r : ℕ) (x : Fin d → ℤ) (hx : inside r x) :
    rank d r x < total d r ∧ (decode d r (rank d r x)).1 = x := by
  induction d generalizing r with
  | zero =>
    exact ⟨by simp [rank, tz], Subsingleton.elim _ _⟩
  | succ d ih =>
    unfold inside at hx
    rw [Fin.sum_univ_succ] at hx
    have hj : (x 0).natAbs ≤ r := by omega
    have ht : inside (r-(x 0).natAbs) (Fin.tail x) := by
      unfold inside
      change (∑ i : Fin d, (x i.succ).natAbs) ≤ _
      omega
    obtain ⟨a,b⟩ := ih _ _ ht
    obtain ⟨c,e,f⟩ := unpack d r _ _ hj a
    rw [rank]
    refine ⟨c, ?_⟩
    simp only [decode, e, f, b, Fin.cons_self_tail]

lemma feeBound (d : ℕ) : fee d ≤ 20 * (d+2)^2 := by
  calc
    _ ≤ ∑ _k ∈ range (d+1), 20*(d+2) := by
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      omega
    _ ≤ _ := by rw [sum_const, card_range, smul_eq_mul]; nlinarith

def budget (d r : ℕ) := (r.size+4) * (20 * (d+2)^2 + 30)

lemma valid (d r u : ℕ) (hu : u < total d r) :
    inside r (decode d r u).1 ∧ rank d r (decode d r u).1 = u ∧
    (decode d r u).2 ≤ d * budget d r := by
  induction d generalizing r u with
  | zero =>
    rw [tz] at hu
    simp [inside, decode, rank, show u = 0 by omega]
  | succ d ih =>
    obtain ⟨a,b,c,e⟩ := spl d r u hu
    obtain ⟨hx,hr,hc⟩ := ih _ _ b
    simp only [decode, rank, Fin.cons_zero, Fin.tail_cons, hr, c, true_and]
    constructor
    · unfold inside at *
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · have hb : budget d (r-(split d r u).1.natAbs) ≤ budget (d+1) r := by
        unfold budget
        have := Nat.size_le_size (Nat.sub_le r (split d r u).1.natAbs)
        gcongr; omega
      have hs : (split d r u).2.2 ≤ budget (d+1) r := by
        rw [e]
        unfold budget
        have hf := feeBound d
        have hm : fee d ≤ 20 * (d+1+2)^2 := by nlinarith
        nlinarith [Nat.mul_le_mul_left r.size hm]
      rw [Nat.succ_mul, add_comm (d * _)]
      exact Nat.add_le_add hs (hc.trans (Nat.mul_le_mul_left d hb))

lemma rejection (n : ℕ) (hn : 0 < n) :
    n ≤ 2 ^ (n-1).size ∧ 2 ^ (n-1).size < 2*n := by
  have h : n-1 < 2 ^ (n-1).size := Nat.size_le.mp le_rfl
  refine ⟨by omega, ?_⟩
  cases e : (n-1).size with
  | zero => simp only [pow_zero]; omega
  | succ k =>
    have : 2^k ≤ n-1 := Nat.lt_size.mp (by omega)
    rw [pow_succ]
    omega

lemma products (d r n k : ℕ) (hn : n ≤ r+d+1) (hk : k ≤ d+1) :
    n.descFactorial k ≤ 2 ^ ((d+r.size+2)*(d+1)) ∧
    k.factorial ≤ 2 ^ ((d+r.size+2)*(d+1)) := by
  have hr : r < 2^r.size := Nat.size_le.mp le_rfl
  have hd : d < 2^d := Nat.lt_two_pow_self
  have hb : r+d+1 ≤ 2^(d+r.size+2) := by
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ d+r.size by omega)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (show r.size ≤ d+r.size by omega)
    rw [pow_add _ _ 2]
    omega
  rw [pow_mul]
  have aux : ∀ m ≤ r+d+1, m^k ≤ (2^(d+r.size+2))^(d+1) := by
    intro m hm
    exact (Nat.pow_le_pow_left (hm.trans hb) k).trans (Nat.pow_le_pow_right (by positivity) hk)
  exact ⟨(Nat.descFactorial_le_pow n k).trans (aux n hn),
    (Nat.factorial_le_pow k).trans (aux k (by omega))⟩

end OMA.S_mo_229106_c2

open OMA.S_mo_229106_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_229106_c2.main := by
  intro d r
  refine ⟨posT d r, bits d r, rejection _ (posT d r), products d r, ?_, ?_⟩
  · intro u
    obtain ⟨a,_,c⟩ := valid d r _ u.isLt
    refine ⟨a, ?_⟩
    rw [mul_assoc, Nat.succ_mul]
    change _ ≤ d * budget d r + budget d r
    have : fee d + r.size + 2 ≤ budget d r := by
      unfold budget
      have := feeBound d
      nlinarith
    omega
  · intro x hx
    obtain ⟨a,b⟩ := rightInv d r x hx
    refine ⟨⟨_,a⟩, b, ?_⟩
    intro u hu
    apply Fin.ext
    have e := (valid d r _ u.isLt).2.1
    rw [hu] at e
    exact e.symm
