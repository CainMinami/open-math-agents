import OMAStatements.S_oeis_a089695

namespace Magnanimous

/-- Interpret a decimal digit block from left to right, allowing leading zeros. -/
def value (w : List ℕ) : ℕ := Nat.ofDigits 10 w.reverse

/-- Every partition into consecutive nonempty digit blocks has a prime sum.
The one-block partition retains the original number. -/
def admissible (w : List ℕ) : Prop :=
  ∀ bs : List (List ℕ), bs.flatten = w → (∀ c ∈ bs, c ≠ []) → ((bs.map value).sum).Prime

/- The bound on nonzero digits follows the earlier proof in #222781.
   Instead of an exhaustive prefix search, use Fermat to bound zero runs. -/
private def capacity (d : ℕ) : List ℕ → ℕ
  | [] | [_] => 0
  | x :: y :: xs => if x=d then capacity d xs+1 else capacity d (y::xs)

private theorem count_capacity (d : ℕ) :
    ∀ w : List ℕ, w.count d ≤ 2*capacity d w+1
  | [] => by simp [capacity]
  | [x] => by by_cases hx : x=d <;> simp [capacity,hx]
  | x :: y :: xs => by
    by_cases hx : x=d
    · have ih := count_capacity d xs
      by_cases hy : y=d <;> simp [capacity,hx,hy] <;> omega
    · have ih := count_capacity d (y::xs)
      simpa only [capacity,if_neg hx,List.count_cons,beq_eq_false_iff_ne.mpr hx,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih

private def HasSum (w : List ℕ) (s : ℕ) : Prop :=
  ∃ bs : List (List ℕ), bs.flatten=w ∧ (∀ c ∈ bs, c ≠ []) ∧ (bs.map value).sum=s

private theorem singleton_sum (w : List ℕ) : HasSum w w.sum := by
  refine ⟨w.map fun x => [x], ?_, ?_, ?_⟩
  · induction w <;> simp_all
  · simp
  · simp [List.map_map, Function.comp_def,value]

private theorem prepend_block {w : List ℕ} {s : ℕ} (h : HasSum w s)
    (c : List ℕ) (hc : c≠[]) : HasSum (c++w) (value c+s) := by
  obtain ⟨bs,hf,hne,hs⟩ := h
  exact ⟨c::bs, by simp [hf], by simpa [hc] using hne, by simp [hs]⟩

private theorem realizable (d : ℕ) :
    ∀ (w : List ℕ) (j : ℕ), j ≤ capacity d w → HasSum w (w.sum+9*d*j)
  | [], j, hj => by
    have : j=0 := by simpa [capacity] using hj
    simpa [this] using singleton_sum []
  | [x], j, hj => by
    have : j=0 := by simpa [capacity] using hj
    simpa [this] using singleton_sum [x]
  | x::y::xs, j, hj => by
    by_cases hx : x=d
    · subst x
      cases j with
      | zero => simpa using singleton_sum (d::y::xs)
      | succ j =>
        have hj' : j ≤ capacity d xs := by simpa [capacity] using hj
        have he := prepend_block (realizable d xs j hj') [d,y] (by simp)
        convert he using 1 <;> simp [value,Nat.ofDigits] <;> try ring
    · have hj' : j ≤ capacity d (y::xs) := by simpa [capacity,hx] using hj
      have he := prepend_block (realizable d (y::xs) j hj') [x] (by simp)
      simpa [value,Nat.ofDigits,Nat.add_assoc] using he

private theorem count_le_sum (d : ℕ) (hd : 0<d) (w : List ℕ) : w.count d ≤ w.sum := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x=d <;> simp [hx] <;> omega

private theorem modular_choice :
    ∀ d : Fin 10, d.val ≠ 0 → ∀ s : Fin 11,
      ∃ j : Fin 11, (s.val+9*d.val*j.val)%11=0 := by decide +kernel

private theorem digit_count_le {w : List ℕ} (h : admissible w)
    {d : ℕ} (hpos : 0<d) (hsmall : d<10) : w.count d ≤ 21 := by
  by_contra! hmany
  have hc := count_capacity d w
  have hs := count_le_sum d hpos w
  obtain ⟨j,hj⟩ := modular_choice ⟨d,hsmall⟩ hpos.ne' ⟨w.sum%11,Nat.mod_lt _ (by decide)⟩
  change (w.sum%11+9*d*j.val)%11=0 at hj
  have hdiv : 11 ∣ w.sum+9*d*j.val := Nat.dvd_of_mod_eq_zero (by
    simpa only [Nat.mod_add_mod] using hj)
  obtain ⟨bs,hf,hne,hval⟩ := realizable d w j.val (by have := j.isLt; omega)
  have hp := h bs hf hne
  rw [hval] at hp
  rcases (Nat.dvd_prime hp).mp hdiv with hbad|heq <;> omega

private theorem sum_counts (w : List ℕ) (hd : ∀ a∈w, a<10) :
    (w.filter (· != 0)).length =
      w.count 1+w.count 2+w.count 3+w.count 4+w.count 5+
      w.count 6+w.count 7+w.count 8+w.count 9 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx : x<10 := hd x (by simp)
    have hxs := ih (by intro a ha; exact hd _ (by simp [ha]))
    interval_cases x <;> simp <;> omega

theorem nonzero_le {w : List ℕ} (h : admissible w) (hd : ∀ a∈w, a<10) :
    (w.filter (· != 0)).length ≤ 199 := by
  rw [sum_counts w hd]
  have H1 := digit_count_le h (by decide : 0<1) (by decide)
  have H2 := digit_count_le h (by decide : 0<2) (by decide)
  have H3 := digit_count_le h (by decide : 0<3) (by decide)
  have H4 := digit_count_le h (by decide : 0<4) (by decide)
  have H5 := digit_count_le h (by decide : 0<5) (by decide)
  have H6 := digit_count_le h (by decide : 0<6) (by decide)
  have H7 := digit_count_le h (by decide : 0<7) (by decide)
  have H8 := digit_count_le h (by decide : 0<8) (by decide)
  have H9 := digit_count_le h (by decide : 0<9) (by decide)
  omega

private theorem sum_le_nine_nonzero (w : List ℕ) (hd : ∀ x∈w, x<10) :
    w.sum ≤ 9*(w.filter (· != 0)).length := by
  induction w with
  | nil => simp
  | cons d ds ih =>
    have hd' := hd d (by simp)
    have hs := ih (by intro x hx; exact hd x (by simp [hx]))
    by_cases hz : d=0 <;> simp [hz] <;> omega


private theorem zero_run {u v : List ℕ} {d k : ℕ} (hd : 0 < d)
    (h : admissible (u ++ d :: (List.replicate k 0 ++ v))) :
    k < u.sum + 10*d + v.sum := by
  let p := u.sum + 10*d + v.sum
  by_contra! hk
  have H (j : ℕ) (hj : j ≤ k) : (u.sum + 10^j*d + v.sum).Prime := by
    obtain ⟨bs,hf,hn,hs⟩ := singleton_sum u
    obtain ⟨cs,hg,hm,ht⟩ := prepend_block
      (singleton_sum (List.replicate (k-j) 0 ++ v)) (d :: List.replicate j 0) (by simp)
    have hp := h (bs ++ cs) (by
      rw [List.flatten_append,hf,hg]
      simp [← List.append_assoc,Nat.add_sub_of_le hj])
      (fun c hc => (List.mem_append.mp hc).elim (hn c) (hm c))
    rw [List.map_append,List.sum_append,hs,ht] at hp
    simpa [value,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,add_assoc] using hp
  have hp : p.Prime := by simpa [p] using H 1 (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ u.sum + 10^p*d + v.sum := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hz := ZMod.natCast_self p
    change ((u.sum + 10*d + v.sum : ℕ) : ZMod p) = 0 at hz
    push_cast at hz ⊢
    rw [ZMod.pow_card]
    exact hz
  have hlt : 10^1 < (10:ℕ)^p := Nat.pow_lt_pow_right (by decide) hp.one_lt
  rw [pow_one] at hlt
  have := Nat.mul_lt_mul_of_pos_right hlt hd
  rcases (Nat.dvd_prime (H p hk)).mp hdiv with h1|h1
  · exact hp.ne_one h1
  · exact (ne_of_lt (Nat.add_lt_add_right (Nat.add_lt_add_left this u.sum) v.sum)) h1

private theorem length_bound (w : List ℕ) (ha : admissible w) (hs : w.sum ≤ 1791)
    (v u : List ℕ) (d k : ℕ) (hd : 0 < d)
    (he : w = u ++ d :: (List.replicate k 0 ++ v)) :
    k + v.length ≤ 17910 * (v.sum + 1) := by
  have bound (u v : List ℕ) (d k : ℕ) (hd : 0 < d)
      (e : w = u ++ d :: (List.replicate k 0 ++ v)) : k < 17910 := by
    rw [e] at hs ha
    simp at hs
    have := zero_run hd ha
    omega
  induction v generalizing u d k with
  | nil =>
    have := bound u [] d k hd he
    simp; omega
  | cons x xs ih =>
    have := bound u (x::xs) d k hd he
    by_cases hx : x = 0
    · subst x
      have hh := ih u d (k+1) hd (by rw [List.replicate_succ']; simpa using he)
      simp; omega
    · have hh := ih (u ++ d :: List.replicate k 0) x 0 (by omega) (by simpa using he)
      simp; omega

end Magnanimous

open Magnanimous

private theorem finite_of_length (B : ℕ)
    (h : ∀ n, OMA.S_oeis_a089695.allSumsPrime n → (Nat.digits 10 n).length ≤ B) :
    {n : ℕ | OMA.S_oeis_a089695.allSumsPrime n}.Finite :=
  (Set.finite_Iio (10^B : ℕ)).subset fun n hn =>
    (Nat.lt_base_pow_length_digits (by decide : 1 < 10)).trans_le
      (Nat.pow_le_pow_right (by decide) (h n hn))

theorem OMA.solution : type_of% @OMA.S_oeis_a089695.main := by
  apply finite_of_length (17910*1792+1)
  rintro n ⟨hn,ha⟩
  rw [← List.length_reverse]
  let w := (Nat.digits 10 n).reverse
  have hd : ∀ d∈w, d<10 := fun d h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)
  have hf : w.head? ≠ some 0 := by
    dsimp [w]
    rw [List.head?_reverse,List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')]
    exact fun h => Nat.getLast_digit_ne_zero 10 hn.ne' (Option.some.inj h)
  have hs := sum_le_nine_nonzero w hd
  have hct := nonzero_le (w:=w) ha hd
  have hbound : w.sum≤1791 := by omega
  change admissible w at ha
  change w.length ≤ _
  cases he : w with
  | nil => simp
  | cons d ds =>
    rw [he] at hf ha hbound
    have hz : d ≠ 0 := by simpa using hf
    have := length_bound _ ha hbound ds [] d 0 (Nat.pos_of_ne_zero hz) (by simp)
    simp at hbound ⊢
    omega


