import OMAStatements.S_mo_445016_c2

open Finset OMA.S_mo_445016_c2
open scoped Classical
namespace JackCorrection
variable {n : ℕ} {p q : ExpVec n} {i j r s : Fin n} {a b u v t k : ℕ}

def hit (a x : ℕ) : ℕ := if a = x then 1 else 0

def Balance (p q : ExpVec n) (a b u v : ℕ) : Prop :=
  ∀ x, mult p x + hit u x + hit v x = mult q x + hit a x + hit b x

lemma move (h : i ≠ j) :
    mult (transfer p i j t) = mult q ↔ Balance p q (p i) (p j) (p i - t) (p j + t) := by
  have aux (x : ℕ) :
      mult p x + hit (p i - t) x + hit (p j + t) x =
      mult (transfer p i j t) x + hit (p i) x + hit (p j) x := by
    have e : ∑ l, (hit (p l) x + (if l = i then hit (p i - t) x else 0) +
        (if l = j then hit (p j + t) x else 0)) =
        ∑ l, (hit (transfer p i j t l) x + (if l = i then hit (p i) x else 0) +
        (if l = j then hit (p j) x else 0)) := by
      apply sum_congr rfl
      intro l _
      by_cases hi : l = i
      · subst l; simp [transfer, h, add_comm]
      by_cases hj : l = j
      · subst l; simp [transfer, h.symm, add_comm]
      simp [transfer, hi, hj]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at e
    exact e
  constructor
  · intro he x
    rw [aux, he]
  · intro he
    funext x
    have e := he x
    rw [aux] at e
    omega

lemma bounds (h : Balance p q a b u v) (hu : u < a) (hv : b < v) (ho : v ≤ u) :
    mult q a < mult p a ∧ mult q b < mult p b ∧ mult p u < mult q u := by
  have ha := h a
  have hb := h b
  have he := h u
  simp only [hit, if_true, if_neg hu.ne, if_neg (show v ≠ a by omega),
    if_neg (show u ≠ b by omega), if_neg hv.ne', if_neg hu.ne',
    if_neg (show b ≠ u by omega)] at ha hb he
  omega

lemma unique {c d w z : ℕ} (h : Balance p q a b u v) (hu : u < a) (hv : b < v)
    (ho : v ≤ u) (g : Balance p q c d w z) (hw : w < c) (hz : d < z) (hg : z ≤ w) :
    a = c ∧ b = d ∧ u = w ∧ v = z := by
  obtain ⟨ha,hb,he⟩ := bounds h hu hv ho
  obtain ⟨hc,hd,hf⟩ := bounds g hw hz hg
  have aux (x : ℕ) (hx : mult q x < mult p x) : x = c ∨ x = d := by
    have e := g x
    by_contra! hn
    simp only [hit, if_neg hn.1.symm, if_neg hn.2.symm] at e
    omega
  have ea := aux a ha
  have eb := aux b hb
  obtain ⟨rfl,rfl⟩ : a = c ∧ b = d := by omega
  have eu := g u
  have ew := h w
  have eq : u = w := by
    rcases lt_trichotomy u w with lt|eq|gt
    · simp only [hit, if_neg lt.ne, if_neg (show v ≠ w by omega)] at ew
      omega
    · exact eq
    · simp only [hit, if_neg gt.ne, if_neg (show z ≠ u by omega)] at eu
      omega
  subst w
  have ev := h v
  have ez := g v
  refine ⟨rfl,rfl,rfl,?_⟩
  by_contra hn
  simp only [hit, if_true, if_neg (Ne.symm hn)] at ev ez
  omega

def pairHit (q : ExpVec n) (u v : ℕ) (r s : Fin n) : ℕ :=
  if r < s then hit (q r) u * hit (q s) v else 0

lemma count (hq : Antitone q) (ho : v ≤ u) :
    ∑ r, ∑ s, pairHit q u v r s = ways q u v := by
  have prod : ∑ r, ∑ s, hit (q r) u * hit (q s) v = mult q u * mult q v := by
    simp only [← mul_sum, ← sum_mul]
    rfl
  unfold ways
  split
  next e =>
    subst v
    have aux : ∑ r, ∑ s, (pairHit q u u r s + pairHit q u u s r +
        (if s = r then hit (q r) u else 0)) = mult q u * mult q u := by
      rw [← prod]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      rcases lt_trichotomy r s with h|h|h
      · simp [pairHit, h, h.not_gt, h.ne']
      · subst s; simp [pairHit, hit]
      simp [pairHit, h, h.not_gt, h.ne, mul_comm]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at aux
    rw [sum_comm (f := fun r s => pairHit q u u s r)] at aux
    have iden (m : ℕ) : m.choose 2 + m.choose 2 + m = m*m := by
      induction m with
      | zero => decide
      | succ m ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        nlinarith
    change _ + mult q u = _ at aux
    have := iden (mult q u)
    omega
  next e =>
    rw [← prod]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    by_cases h : r < s
    · simp [pairHit, h]
    have := hq (le_of_not_gt h)
    simp only [pairHit, if_neg h, hit]
    split_ifs <;> simp_all only [zero_mul, mul_zero]
    omega

lemma reverseMove (hrs : r < s) :
    mult (transfer q s r k) = mult p ↔ Balance p q (q r+k) (q s-k) (q r) (q s) := by
  rw [move hrs.ne']
  constructor <;> intro h x <;> specialize h x <;> omega

lemma row (hq : Antitone q) (hrs : r < s)
    (h : Balance p q a b (a-t) (b+t)) (ht : 0 < t) (hd : 2*t ≤ a-b) :
    (∑ k ∈ Icc 1 (q s),
      ((↑(q r + k) : ℚ) - ↑(q s - k)) * monomialCoeff p (transfer q s r k)) =
      (↑(a-b) : ℚ) * ↑(pairHit q (a-t) (b+t) r s) := by
  have ord := hq hrs.le
  have onlyT (l : ℕ) (hl : l ∈ Icc 1 (q s))
      (he : mult (transfer q s r l) = mult p) :
      l = t ∧ q r = a-t ∧ q s = b+t := by
    obtain ⟨_,_⟩ := mem_Icc.mp hl
    have e := unique h (by omega) (by omega) (by omega)
      ((reverseMove hrs).mp he) (by omega) (by omega) ord
    omega
  by_cases good : q r = a-t ∧ q s = b+t
  · obtain ⟨er,es⟩ := good
    have ea : q r + t = a := by omega
    have eb : q s - t = b := by omega
    have e : mult (transfer q s r t) = mult p := by
      rw [reverseMove hrs, ea, eb, er, es]
      exact h
    rw [sum_eq_single_of_mem t (mem_Icc.mpr ⟨ht,by omega⟩)]
    · rw [ea, eb, monomialCoeff, if_pos e, Nat.cast_sub (show b ≤ a by omega)]
      simp [pairHit, hrs, hit, er, es]
    · intro l hl hn
      have he : mult (transfer q s r l) ≠ mult p := fun g => hn (onlyT l hl g).1
      simp [monomialCoeff, he]
  · have zero : pairHit q (a-t) (b+t) r s = 0 := by
      simp only [pairHit, if_pos hrs, hit]
      split_ifs <;> simp_all only [zero_mul, mul_zero]
      tauto
    rw [zero, Nat.cast_zero, mul_zero]
    apply sum_eq_zero
    intro l hl
    have he : mult (transfer q s r l) ≠ mult p := fun g => good (onlyT l hl g).2
    simp [monomialCoeff, he]

lemma coeff (hq : Antitone q) (α : ℚ) (h : Raises p q i j t) :
    hCoeff α p q = correctedC p q i j t := by
  obtain ⟨hij,ht,hd,he⟩ := h
  have hb := (move hij.ne).mp he
  have ho : p j + t ≤ p i - t := by omega
  have ha := (bounds hb (by omega) (by omega) ho).1
  have hn : mult q ≠ mult p := fun e => ha.ne (congrFun e _)
  rw [hCoeff, monomialCoeff, if_neg hn, mul_zero, zero_add, correctedC, ← count hq ho]
  simp only [Nat.cast_mul, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  split
  next hrs => exact row hq hrs hb ht hd
  next hrs => simp [pairHit, hrs]

lemma occurs (pos : 0 < mult p a) : ∃ i, p i = a := by
  by_contra! hn
  simp [mult, hn] at pos

lemma noMove (hp : Antitone p) (hq : Antitone q) (α : ℚ)
    (hn : ¬ ∃ i j t, Raises p q i j t) :
    hCoeff α p q = diagonal α q * monomialCoeff p q := by
  rw [hCoeff, add_eq_left]
  apply sum_eq_zero
  intro r _
  apply sum_eq_zero
  intro s _
  split
  next hrs =>
    apply sum_eq_zero
    intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have ord := hq hrs.le
    have ne : mult (transfer q s r k) ≠ mult p := by
      intro e
      have h := (reverseMove hrs).mp e
      obtain ⟨ha,hb,_⟩ := bounds h (by omega) (by omega) ord
      obtain ⟨i,ei⟩ := occurs (Nat.zero_lt_of_lt ha)
      obtain ⟨j,ej⟩ := occurs (Nat.zero_lt_of_lt hb)
      have hij : i < j := by
        by_contra! hji
        have := hp hji
        omega
      apply hn
      refine ⟨i,j,k,hij,hk1,by omega,?_⟩
      rw [move hij.ne, ei, ej, Nat.add_sub_cancel, Nat.sub_add_cancel hk2]
      exact h
    simp [monomialCoeff, ne]
  next => rfl

lemma first : Raises p22 q211 0 2 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  funext x
  simp only [mult, Fin.sum_univ_succ]
  simp [transfer, p22, q211]
  exact add_left_comm _ _ _

lemma second : Raises p22 q211 1 2 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  funext x
  simp only [mult, Fin.sum_univ_succ]
  simp [transfer, p22, q211]
  rfl

end JackCorrection

open JackCorrection

theorem OMA.solution : type_of% @OMA.S_mo_445016_c2.main := by
  have hp : Antitone p22 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  have hq : Antitone q211 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  have hc : correctedC p22 q211 0 2 1 = 2 := by decide
  refine ⟨⟨hp,hq,first,second,by decide,by decide,hc,by decide,?_⟩,?_⟩
  · intro α
    rw [coeff hq α first, hc]
    norm_num
  · intro n p q hp hq α
    exact ⟨fun _ _ _ h => coeff hq α h, noMove hp hq α⟩
