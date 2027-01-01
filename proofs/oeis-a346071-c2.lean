import OMAStatements.S_oeis_a346071_c2

open OMA.S_oeis_a346071_c2

namespace CubeSearch

abbrev Triple := ℕ × ℕ × ℕ

def collect (f : ℕ → List Triple) : ℕ → List Triple
  | 0 => []
  | n+1 => f n ++ collect f n

def reps (m : ℕ) : List Triple :=
  collect (fun x =>
    if m^3 > 3*x^3 then [] else
    collect (fun y =>
      if m^3 > x^3 + 2*y^3 ∨ m^3 ≤ x^3 + y^3 then [] else
      collect (fun z =>
        if 0 < z ∧ m^3 = x^3 + y^3 + z^3 then [(x,y,z)] else []) y) x) m

def check (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide ((reps k).length < n) && check n k

set_option maxHeartbeats 2000000 in
theorem small : check 1 6 && check 2 18 && check 3 54 := by decide +kernel

lemma collect_mem {f : ℕ → List Triple} {p : Triple} {i n : ℕ}
    (hi : i < n) (hp : p ∈ f i) : p ∈ collect f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [collect, List.mem_append]
    by_cases h : i = n
    · exact Or.inl (h ▸ hp)
    · exact Or.inr (ih (by omega))

lemma first_lt {m : ℕ} {p : Triple} (h : Rep m p) : p.1 < m := by
  obtain ⟨hz, _, _, he⟩ := h
  by_contra! hle
  have := Nat.pow_le_pow_left hle 3
  have : 0 < p.2.2 ^ 3 := by positivity
  omega

lemma complete {m : ℕ} {p : Triple} (h : Rep m p) : p ∈ reps m := by
  obtain ⟨x,y,z⟩ := p
  have hx := first_lt h
  obtain ⟨hz, hy, hxy, he⟩ := h
  change 0 < z at hz
  change z < y at hy
  change y < x at hxy
  change m^3 = x^3 + y^3 + z^3 at he
  have h1 := Nat.pow_le_pow_left hy.le 3
  have h2 := Nat.pow_le_pow_left hxy.le 3
  have h3 : 0 < z^3 := by positivity
  unfold reps
  apply collect_mem hx
  dsimp only
  rw [if_neg (by omega)]
  apply collect_mem hxy
  rw [if_neg (by omega)]
  apply collect_mem hy
  simp [hz, he]

lemma lower {n b : ℕ} (hc : check n b = true) {m : ℕ} (hm : Has n m) : b ≤ m := by
  obtain ⟨s, hs, hr⟩ := hm
  have sub : s ⊆ (reps m).toFinset :=
    fun p hp => List.mem_toFinset.mpr (complete (hr p hp))
  have hl := hs.trans ((Finset.card_le_card sub).trans (List.toFinset_card_le _))
  induction b with
  | zero => omega
  | succ b ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    have := ih hc.2
    by_cases hb : b = m
    · subst b
      omega
    · omega

def scale (d : ℕ) (p : Triple) : Triple := (d*p.1,d*p.2.1,d*p.2.2)

lemma scaled {m d : ℕ} (hd : 0 < d) {p : Triple} (h : Rep m p) :
    Rep (d*m) (scale d p) := by
  obtain ⟨ha,hb,hc,he⟩ := h
  refine ⟨Nat.mul_pos hd ha, Nat.mul_lt_mul_of_pos_left hb hd,
    Nat.mul_lt_mul_of_pos_left hc hd, ?_⟩
  simp only [scale, mul_pow, he, mul_add]

lemma inj {d : ℕ} (hd : 0 < d) : Function.Injective (scale d) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  simp only [scale, Prod.mk.injEq] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd h.1)
    (Prod.ext (Nat.eq_of_mul_eq_mul_left hd h.2.1) (Nat.eq_of_mul_eq_mul_left hd h.2.2))

-- With t = m + 3 and z = t³ - 1 the new first coordinate is t*z.
-- Its distance from the new base after scaling is only 3*t*m.
set_option maxHeartbeats 1000000 in
lemma many (n : ℕ) : ∃ m, 0 < m ∧ Has n m := by
  induction n with
  | zero => exact ⟨1, by decide, ∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨m,hm,s,hs,hr⟩ := ih
    let t := m+3
    let z := m^3 + 9*m^2 + 27*m + 26
    let d := t*(z+3)
    let q : Triple := (t*z,2*z+3,z)
    have hd : 0 < d := by unfold d t z; positivity
    have hq : Rep d q := by
      have hz : 3 < z := by unfold z; omega
      have ht : 3 ≤ t := by unfold t; omega
      have := Nat.mul_le_mul_right z ht
      change 0 < z ∧ z < 2*z+3 ∧ 2*z+3 < t*z ∧ d^3 = (t*z)^3+(2*z+3)^3+z^3
      refine ⟨by omega, by omega, by omega, ?_⟩
      unfold d t z
      ring
    have fresh : scale m q ∉ s.image (scale d) := by
      intro h
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
      have he' : d*p.1 = m*(t*z) := congrArg Prod.fst he
      have hle := Nat.mul_le_mul_left d (first_lt (hr p hp) : p.1 + 1 ≤ m)
      have gap : 3*m < z+3 := by unfold z; omega
      have hgap := Nat.mul_lt_mul_of_pos_left gap (show 0 < t by unfold t; omega)
      have eq : d*m = m*(t*z) + t*(3*m) := by unfold d; ring
      rw [Nat.mul_succ, he', eq] at hle
      change t*(3*m) < d at hgap
      omega
    refine ⟨d*m, Nat.mul_pos hd hm, insert (scale m q) (s.image (scale d)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem fresh, Finset.card_image_of_injective _ (inj hd)]
      omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | h
      · rw [Nat.mul_comm d m]
        exact scaled hm hq
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        exact scaled hd (hr a ha)

end CubeSearch

open CubeSearch

theorem OMA.solution : type_of% @OMA.S_oeis_a346071_c2.main := by
  classical
  obtain ⟨⟨h1,h2⟩,h3⟩ := (show (check 1 6 = true ∧ check 2 18 = true) ∧
      check 3 54 = true by simpa only [Bool.and_eq_true] using small)
  refine ⟨?_, ⟨?_, fun _ h => lower h1 h⟩, ⟨?_, fun _ h => lower h2 h⟩,
    ⟨?_, fun _ h => lower h3 h⟩⟩
  · intro n _
    have ex : ∃ m, Has n m := (many n).imp fun _ h => h.2
    exact ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  · refine ⟨{(5,4,3)}, by decide, ?_⟩
    norm_num [OMA.S_oeis_a346071_c2.Rep]
  · refine ⟨{(15,12,9),(16,12,2)}, by decide, ?_⟩
    norm_num [OMA.S_oeis_a346071_c2.Rep]
  · refine ⟨{(45,36,27),(48,36,6),(53,19,12)}, by decide, ?_⟩
    norm_num [OMA.S_oeis_a346071_c2.Rep]
