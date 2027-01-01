import OMAStatements.S_mo_366630_c2

open OMA.S_mo_366630_c2 Finset
open SimpleGraph hiding edge
open scoped Classical

namespace TrailBound
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private lemma admitted {l : ℕ} (hl : 0 < l) (w : List (V × V)) (hw : trail w) :
    restricted l w := by
  unfold trail at hw
  have diff (i j : ℕ) (h : i < j) (hj : j < w.length) : edge w[i] ≠ edge w[j] := by
    have hi' : i < (w.map edge).length := by simpa using h.trans hj
    have hj' : j < (w.map edge).length := by simpa using hj
    have hn : (w.map edge)[i] ≠ (w.map edge)[j] := mt hw.getElem_inj_iff.mp h.ne
    simpa using hn
  refine ⟨fun i hi => diff i _ (by omega) hi, ?_⟩
  intro i j hij hj he
  have hi' : 0 < ((w.drop i).take l).length := by simp; omega
  have hj' : 0 < ((w.drop j).take l).length := by simp; omega
  have he' : ((w.drop i).take l)[0] = ((w.drop j).take l)[0] := by simp [he]
  exact diff i j hij (by omega) (congrArg edge (by simpa using he'))

omit [DecidableEq V] in
private lemma nonneg (P : List (V × V) → Prop) (x y : V) (n : ℕ) :
    0 ≤ OMA.S_mo_366630_c2.count G P x y n := by
  induction n generalizing P x with
  | zero => rw [OMA.S_mo_366630_c2.count]; split <;> norm_num
  | succ n ih =>
    cases n with
    | zero => rw [OMA.S_mo_366630_c2.count]; split <;> norm_num
    | succ n => rw [OMA.S_mo_366630_c2.count]; exact sum_nonneg fun z _ => ih _ _

private lemma entry (x y : V) (n : ℕ) :
    ((G.adjMatrix ℝ) ^ (n+1)) x y ≤ (G.maxDegree : ℝ) ^ n := by
  induction n generalizing x with
  | zero => simp only [Nat.zero_add, pow_one, pow_zero, adjMatrix_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ' _ (n+1), adjMatrix_mul_apply, pow_succ' (G.maxDegree : ℝ)]
    apply le_trans (sum_le_sum fun z _ => ih z)
    rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
    gcongr
    exact G.degree_le_maxDegree x

private def blocked (x : V) (F : Finset (Sym2 V)) : Finset V :=
  univ.filter fun z => s(x,z) ∈ F

private lemma size (x : V) (F : Finset (Sym2 V)) : (blocked x F).card ≤ F.card := by
  apply card_le_card_of_injOn (fun z => s(x,z))
  · exact fun z hz => (mem_filter.mp hz).2
  · intro a _ b _ h
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    · exact h.2.trans h.1

private lemma combine (x : V) (bad : Finset V) (f g : V → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : ∀ z, 0 ≤ g z) (hf : ∀ z, f z ≤ b)
    (good : ∀ z, z ∈ G.neighborFinset x → z ∉ bad → f z ≤ g z + a) :
    ∑ z ∈ G.neighborFinset x, f z ≤ (∑ z ∈ G.neighborFinset x, g z) +
      ((G.maxDegree : ℝ) * a + bad.card * b) := by
  calc
    _ ≤ ∑ z ∈ G.neighborFinset x, (g z + (a + (if z ∈ bad then 1 else 0) * b)) := by
      apply sum_le_sum
      intro z hz
      by_cases h : z ∈ bad
      · rw [if_pos h, one_mul]; linarith [hf z, hg z]
      · simpa [h] using good z hz h
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        card_neighborFinset_eq_degree, ← sum_mul, sum_boole]
      have hc : ((G.neighborFinset x).filter (· ∈ bad)).card ≤ bad.card :=
        card_le_card fun z hz => (mem_filter.mp hz).2
      gcongr
      exact G.degree_le_maxDegree x

private lemma moment (k : ℕ) (he : Even k) :
    ∑ i, |spectrum G i| ^ k = ((G.adjMatrix ℝ) ^ k).trace := by
  have h : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  conv_rhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  simp [he.pow_abs, OMA.S_mo_366630_c2.spectrum]

private def Accept (F : Finset (Sym2 V)) (P : List (V × V) → Prop) : Prop :=
  ∀ w, trail w → (∀ e ∈ w.map edge, e ∉ F) → P w

omit [Fintype V] in
private lemma advance {F : Finset (Sym2 V)} {P : List (V × V) → Prop}
    (hp : Accept F P) (x z : V) (hx : s(x,z) ∉ F) :
    Accept (insert s(x,z) F) (fun w => P ((x,z)::w)) := by
  intro w hw h
  apply hp
  · rw [trail, List.map_cons, List.nodup_cons]
    exact ⟨fun he => h _ he (mem_insert_self _ _), hw⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact hx
    · exact fun hm => h _ he (mem_insert_of_mem hm)


private lemma estimate (m : ℕ) (x y : V) (F : Finset (Sym2 V)) (P : List (V × V) → Prop)
    (hp : Accept F P) (hne : m = 0 → x ≠ y) :
    ((G.adjMatrix ℝ) ^ (m+2)) x y ≤ OMA.S_mo_366630_c2.count G P x y (m+2) +
      ((m : ℝ)+2) * (m + (F.card : ℝ)) * (G.maxDegree : ℝ)^m := by
  induction m generalizing x F P with
  | zero =>
    rw [pow_succ' _ 1, adjMatrix_mul_apply, OMA.S_mo_366630_c2.count]
    refine (combine G x (blocked x F ∪ blocked y F) _
      (fun z => OMA.S_mo_366630_c2.count G (fun w => P ((x,z)::w)) z y 1)
      0 1 le_rfl zero_le_one (fun z => nonneg G _ z y 1)
      (fun z => by simpa using entry G z y 0) ?_).trans ?_
    · intro z _ hz
      have hx : s(x,z) ∉ F := fun h => hz (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      have hy : s(z,y) ∉ F := by
        rw [Sym2.eq_swap]
        exact fun h => hz (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      have hd : s(z,y) ≠ s(x,z) := by
        rw [ne_eq, Sym2.eq_iff]
        specialize hne rfl
        grind
      have hP : P [(x,z),(z,y)] := advance hp x z hx [(z,y)] (by simp [trail])
        (by simp [edge, hd, hy])
      simp [pow_one, adjMatrix_apply, OMA.S_mo_366630_c2.count, hP]
    · apply add_le_add le_rfl
      have hu := (card_union_le (blocked x F) (blocked y F)).trans
        (Nat.add_le_add (size x F) (size y F))
      simp only [Nat.cast_zero, zero_add, mul_zero, mul_one, pow_zero, two_mul]
      exact_mod_cast hu
  | succ m ih =>
    rw [pow_succ' _ (m+2), adjMatrix_mul_apply, OMA.S_mo_366630_c2.count]
    refine (combine G x (insert y (blocked x F)) _
      (fun z => OMA.S_mo_366630_c2.count G (fun w => P ((x,z)::w)) z y (m+2))
      (((m : ℝ)+2) * (m + ((F.card : ℝ)+1)) * (G.maxDegree : ℝ)^m)
      ((G.maxDegree : ℝ)^(m+1)) (by positivity) (by positivity)
      (fun z => nonneg G _ z y _) (fun z => entry G z y (m+1)) ?_).trans ?_
    · intro z _ hz
      have hx : s(x,z) ∉ F := fun h => hz (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
      have hn : z ≠ y := fun h => hz (mem_insert.mpr (.inl h))
      have hc : ((insert s(x,z) F).card : ℝ) ≤ F.card + (1 : ℝ) := by
        exact_mod_cast card_insert_le s(x,z) F
      refine (ih z _ _ (advance hp x z hx) (fun _ => hn)).trans ?_
      gcongr
    · apply add_le_add le_rfl
      have hc : ((insert y (blocked x F)).card : ℝ) ≤ F.card + (1 : ℝ) := by
        exact_mod_cast (card_insert_le y (blocked x F)).trans (Nat.add_le_add_right (size x F) 1)
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))).trans ?_
      push_cast
      rw [pow_succ]
      nlinarith [show 0 ≤ (m : ℝ) * (G.maxDegree : ℝ)^m * G.maxDegree by positivity]


end TrailBound

open TrailBound

theorem OMA.solution : type_of% @OMA.S_mo_366630_c2.main := by
  intro V inst de G da k d B hk he hd hB hcount
  subst d
  intro M
  obtain ⟨P,hp,hP⟩ : ∃ P : List (V × V) → Prop, Accept ∅ P ∧
      ∀ x, OMA.S_mo_366630_c2.count G P x x k ≤ B := by
    rcases hcount with h|⟨l,hl,h⟩
    · exact ⟨trail,fun _ hw _ => hw,h⟩
    · exact ⟨restricted l,fun w hw _ => admitted hl w hw,h⟩
  have hm : ∑ i, |OMA.S_mo_366630_c2.spectrum G i| ^ k ≤ M := by
    rw [moment G k he, Matrix.trace]
    unfold M
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x _
    have h := estimate G (k-2) x x ∅ P hp (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      card_empty, Nat.cast_zero, add_zero, Nat.cast_ofNat, sub_add_cancel] at h
    exact h.trans (add_le_add (hP x) le_rfl)
  refine ⟨hm, ?_, ?_⟩
  · intro hn hd
    apply mul_lt_mul_of_pos_left _ (by positivity : (0 : ℝ) < Fintype.card V)
    have hd1 : (1 : ℝ) ≤ G.maxDegree := by exact_mod_cast (show 1 ≤ G.maxDegree by omega)
    have hpow := pow_le_pow_right₀ hd1 (show k / 2 ≤ k - 2 by omega)
    have hd' : (k : ℝ) * (k - 2 : ℝ) + 1 ≤ G.maxDegree := by
      have hcast := Nat.cast_le (α := ℝ) |>.mpr hd
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k),
        Nat.cast_one, Nat.cast_ofNat] at hcast
      exact hcast
    calc
      _ < (G.maxDegree : ℝ)^(k-2) + (k : ℝ) * (k-2) * (G.maxDegree : ℝ)^(k-2) :=
        add_lt_add_of_lt_of_le (hB.trans_le hpow) le_rfl
      _ = ((k : ℝ) * (k-2) + 1) * (G.maxDegree : ℝ)^(k-2) := by ring
      _ ≤ (G.maxDegree : ℝ) * (G.maxDegree : ℝ)^(k-2) :=
        mul_le_mul_of_nonneg_right hd' (by positivity)
      _ = _ := by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  · intro t ht
    rw [← nsmul_eq_mul, ← sum_const]
    let S := univ.filter fun i => t ≤ |OMA.S_mo_366630_c2.spectrum G i|
    calc
      _ ≤ ∑ i ∈ S, |OMA.S_mo_366630_c2.spectrum G i| ^ k := by
        apply sum_le_sum
        intro i hi
        exact pow_le_pow_left₀ ht.le (mem_filter.mp hi).2 k
      _ ≤ ∑ i, |OMA.S_mo_366630_c2.spectrum G i| ^ k :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => by positivity)
      _ ≤ M := hm
