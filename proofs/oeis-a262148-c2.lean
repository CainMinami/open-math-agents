import OMAStatements.S_oeis_a262148_c2

namespace OMA.S_oeis_a262148_c2

private def gap (i : ℕ) : ℚ :=
  match i with
  | 0 => 126
  | 1 => 56
  | 2 => 32
  | 3 => 22
  | 4 => 14
  | _ => 6

private def point (k i : ℕ) : ℚ := 3/8 - gap i / (392 * 49^k)
private def q (n : ℕ) := point (n/6) (n%6)

private lemma atIndex (k i : ℕ) (hi : i < 6) : q (6*k+i) = point k i := by
  unfold q
  rw [show (6*k+i)/6 = k by omega, show (6*k+i)%6 = i by omega]

private lemma ordered : StrictMono q := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold q point
  by_cases h : n%6 = 5
  · rw [h, show (n+1)%6 = 0 by omega, show (n+1)/6 = n/6+1 by omega, pow_succ]
    norm_num [gap]
    field_simp
    norm_num
  · rw [show (n+1)/6 = n/6 by omega, show (n+1)%6 = n%6+1 by omega]
    apply sub_lt_sub_left
    apply div_lt_div_of_pos_right _ (by positivity)
    have hi : n%6 < 5 := by omega
    generalize n%6 = i at hi ⊢
    interval_cases i <;> norm_num [gap]

private lemma reduced (a t j k : ℕ) (h : a.Coprime 14) :
    (((a + 14*t : ℕ) : ℚ) / (8 * 7^(j+2*k))).den = 8 * 7^(j+2*k) := by
  have hc := (Nat.coprime_add_mul_left_left a 14 t).mpr h
  rw [show 14 = 2*7 by rfl, Nat.coprime_mul_iff_right] at hc
  have hd : (a + 14*t).Coprime (8 * 7^(j+2*k)) :=
    (hc.1.pow_right 3).mul_right (hc.2.pow_right _)
  have he := Rat.den_div_eq_of_coprime (a := ↑(a+14*t : ℕ))
    (b := ↑(8 * 7^(j+2*k) : ℕ)) (by positivity) (by exact hd)
  push_cast at he
  exact_mod_cast he

private def scale (i : ℕ) : ℕ := if i = 0 ∨ i = 1 ∨ i = 4 then 56 else 392

private lemma denom (k i : ℕ) (hi : i < 6) :
    (point k i).den = scale i * 49^k := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 49^k = 1 + 2*t := by
    have h : Odd ((49:ℕ)^k) := (by decide : Odd (49:ℕ)).pow
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by omega⟩
  have hr : (49:ℚ)^k = 1 + 2*t := by exact_mod_cast ht
  interval_cases i
  · have h := reduced 3 (3*t) 1 k (by decide)
    rw [pow_add, pow_mul] at h
    convert h using 1
    · congr 1
      norm_num [point, gap]
      rw [hr]
      field_simp
      ring
    · norm_num [scale, pow_add, pow_mul]; ring
  · have h := reduced 13 (3*t) 1 k (by decide)
    rw [pow_add, pow_mul] at h
    convert h using 1
    · congr 1
      norm_num [point, gap]
      rw [hr]
      field_simp
      ring
    · norm_num [scale, pow_add, pow_mul]; ring
  · have h := reduced 115 (21*t) 2 k (by decide)
    rw [pow_add, pow_mul] at h
    convert h using 1
    · congr 1
      norm_num [point, gap]
      rw [hr]
      field_simp
      ring
    · norm_num [scale, pow_add, pow_mul]; ring
  · have h := reduced 125 (21*t) 2 k (by decide)
    rw [pow_add, pow_mul] at h
    convert h using 1
    · congr 1
      norm_num [point, gap]
      rw [hr]
      field_simp
      ring
    · norm_num [scale, pow_add, pow_mul]; ring
  · have h := reduced 19 (3*t) 1 k (by decide)
    rw [pow_add, pow_mul] at h
    convert h using 1
    · congr 1
      norm_num [point, gap]
      rw [hr]
      field_simp
      ring
    · norm_num [scale, pow_add, pow_mul]; ring
  · have h := reduced 141 (21*t) 2 k (by decide)
    rw [pow_add, pow_mul] at h
    convert h using 1
    · congr 1
      norm_num [point, gap]
      rw [hr]
      field_simp
      ring
    · norm_num [scale, pow_add, pow_mul]; ring

private lemma levels (k : ℕ) : (first k : ℚ) = 21 * 49^k - 18 := by
  induction k with
  | zero => norm_num [first]
  | succ k ih =>
    simp only [first, next, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih, pow_succ]
    ring

private lemma candidates (k d : ℕ) :
    (((first k : ℚ) + d) / (8 * 7^(2*k+1)) =
      3/8 - (126 - 7*d) / (392 * 49^k)) ∧
    (((next (first k) 10 : ℚ) + d) / (8 * 7^(2*k+2)) =
      3/8 - (32 - d) / (392 * 49^k)) := by
  simp only [next, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, levels,
    pow_add, pow_mul, show (7:ℚ)^2 = 49 by norm_num]
  constructor <;> field_simp <;> ring

private lemma covers (x : ℚ) : x ∈ Set.range q ↔ spiral x := by
  constructor
  · rintro ⟨n, rfl⟩
    unfold q
    generalize n/6 = k
    have hi := Nat.mod_lt n (by decide : 0 < 6)
    generalize n%6 = i at hi ⊢
    constructor
    · unfold point
      apply sub_lt_self
      apply div_pos _ (by positivity)
      interval_cases i <;> norm_num [gap]
    interval_cases i
    · refine ⟨k, 0, Or.inl ⟨by decide, ?_⟩⟩
      rw [(candidates k 0).1]
      norm_num [point, gap]
    · refine ⟨k, 10, Or.inl ⟨by decide, ?_⟩⟩
      rw [(candidates k 10).1]
      norm_num [point, gap]
    · refine ⟨k, 0, Or.inr ⟨by decide, ?_⟩⟩
      rw [(candidates k 0).2]
      norm_num [point, gap]
    · refine ⟨k, 10, Or.inr ⟨by decide, ?_⟩⟩
      rw [(candidates k 10).2]
      norm_num [point, gap]
    · refine ⟨k, 18, Or.inr ⟨by decide, ?_⟩⟩
      rw [(candidates k 18).2]
      norm_num [point, gap]
    · refine ⟨k, 26, Or.inr ⟨by decide, ?_⟩⟩
      rw [(candidates k 26).2]
      norm_num [point, gap]
  · rintro ⟨hlt,k,d,hd⟩
    rcases hd with (⟨hd,rfl⟩ | ⟨hd,rfl⟩)
    · rw [(candidates k d).1] at hlt ⊢
      have hp := (sub_lt_self_iff _).mp hlt
      have hpos : (0:ℚ) < 392 * 49^k := by positivity
      rw [div_pos_iff_of_pos_right hpos] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num at hp
      · refine ⟨6*k+0, ?_⟩
        rw [atIndex k _ (by decide)]
        norm_num [point, gap]
      · refine ⟨6*k+1, ?_⟩
        rw [atIndex k _ (by decide)]
        norm_num [point, gap]
    · rw [(candidates k d).2] at hlt ⊢
      have hp := (sub_lt_self_iff _).mp hlt
      have hpos : (0:ℚ) < 392 * 49^k := by positivity
      rw [div_pos_iff_of_pos_right hpos] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num at hp
      · refine ⟨6*k+2, ?_⟩
        rw [atIndex k _ (by decide)]
        norm_num [point, gap]
      · refine ⟨6*k+3, ?_⟩
        rw [atIndex k _ (by decide)]
        norm_num [point, gap]
      · refine ⟨6*k+4, ?_⟩
        rw [atIndex k _ (by decide)]
        norm_num [point, gap]
      · refine ⟨6*k+5, ?_⟩
        rw [atIndex k _ (by decide)]
        norm_num [point, gap]

private lemma formula (n : ℕ) : (q n).den = scale (n%6) * 49^(n/6) :=
  denom _ _ (by omega)

private lemma recur (n : ℕ) : (q (n+6)).den = 49 * (q n).den := by
  rw [formula, formula, show (n+6)%6 = n%6 by omega,
    show (n+6)/6 = n/6+1 by omega, pow_succ]
  ring

open PowerSeries

private lemma series (p : PowerSeries ℤ) (hp : ∀ n, coeff n p = ((q n).den : ℤ)) :
    p * ((1 - 7*X^3)*(1 + 7*X^3)) = 56*(1+X+7*X^2+7*X^3+X^4+7*X^5) := by
  rw [show p * ((1 - 7*X^3)*(1 + 7*X^3)) = p - C 49 * (p * X^6) by
    norm_num <;> ring]
  rw [show (56 : PowerSeries ℤ) = C 56 by norm_num,
      show (7 : PowerSeries ℤ) = C 7 by norm_num]
  ext n
  simp only [map_sub, map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_one,
    coeff_X, coeff_X_pow, hp]
  by_cases h : n < 6
  · rw [formula]
    interval_cases n <;> norm_num [scale]
  · have he : (q n).den = 49 * (q (n-6)).den := by
      simpa only [Nat.sub_add_cancel (show 6 ≤ n by omega)] using recur (n-6)
    rw [he]
    simp [show 6 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega]

end OMA.S_oeis_a262148_c2

open OMA.S_oeis_a262148_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262148_c2.main := by
  exact ⟨q, ordered, covers, recur, series _ (fun n => PowerSeries.coeff_mk _ _)⟩
