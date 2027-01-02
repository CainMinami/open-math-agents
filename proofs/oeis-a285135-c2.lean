import OMAStatements.S_oeis_a285135_c2

open Filter OMA.S_oeis_a285135_c2
namespace Morph
abbrev W := List Bool

lemma twice (k : ℕ) : ∃ z, word (k+2) = word k ++ word k ++ z := by
  induction k with
  | zero => exact ⟨[false,true,true,false], rfl⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z.flatMap sigma, ?_⟩
    change (word (k+2)).flatMap sigma = _
    rw [h, List.flatMap_append, List.flatMap_append]
    rfl

lemma chain {k l : ℕ} (h : k ≤ l) : (word (2*k)).IsPrefix (word (2*l)) := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ l _ ih =>
    obtain ⟨z,hz⟩ := twice (2*l)
    rw [Nat.mul_succ, hz]
    exact ih.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))

lemma growth (k : ℕ) : k ≤ (word (2*k)).count true := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases e : k = 0
    · subst k; decide
    obtain ⟨z,hz⟩ := twice (2*k)
    rw [Nat.mul_succ,hz,List.count_append,List.count_append]
    omega

lemma locate (w : W) (m : ℕ) (h : m < w.count true) :
    ∃ p : W, (p ++ [true]).IsPrefix w ∧ p.count true = m := by
  induction w generalizing m with
  | nil => simp at h
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨p,hp,e⟩ := ih m (by simpa using h)
      exact ⟨false :: p, by simpa using hp, by simp [e]⟩
    | true =>
      cases m with
      | zero => exact ⟨[], ⟨w,rfl⟩, rfl⟩
      | succ m =>
        obtain ⟨p,hp,e⟩ := ih m (by simpa using h)
        exact ⟨true :: p, by simpa using hp, by simp [e]⟩

lemma same {p q : W} (h : (p ++ [true]).IsPrefix (q ++ [true]))
    (e : p.count true = q.count true) : p.length = q.length := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append q [true]) with h'|h'
  · obtain ⟨z,hz⟩ := h'
    rw [← hz] at e
    simp at e
  · have a := h.length_le
    have b := h'.length_le
    simp at a b
    by_contra ne
    have he := h'.eq_of_length (by simp; omega)
    rw [he] at e
    simp at e

lemma unique {n i j : ℕ} (hi : Position n i) (hj : Position n j) : i = j := by
  obtain ⟨k,p,hp,ep,rfl⟩ := hi
  obtain ⟨l,q,hq,eq,rfl⟩ := hj
  rcases List.prefix_or_prefix_of_prefix (hp.trans (chain (le_max_left k l)))
    (hq.trans (chain (le_max_right k l))) with h|h
  · rw [same h (by omega)]
  · rw [same h (by omega)]

noncomputable def D (p : W) : ℝ := p.count true * (1 + Real.sqrt 3) - p.length

lemma add (p q : W) : D (p ++ q) = D p + D q := by
  simp [D]
  ring

lemma scale (p : W) : D (p.flatMap sigma) = (1 - Real.sqrt 3) * D p := by
  induction p with
  | nil => simp [D]
  | cons b p ih =>
    rw [List.flatMap_cons, add, ih]
    change _ = _ * D ([b] ++ p)
    rw [add, mul_add]
    congr 1
    cases b <;> norm_num [sigma,D] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma root : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 7/4 := by
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

lemma splitPrefix {p a b : W} (h : p.IsPrefix (a ++ b)) :
    p.IsPrefix a ∨ ∃ t : W, p = a ++ t ∧ t.IsPrefix b := by
  induction a generalizing p with
  | nil => exact Or.inr ⟨p,rfl,h⟩
  | cons c a ih =>
    cases p with
    | nil => exact Or.inl ⟨_,rfl⟩
    | cons d p =>
      obtain ⟨rfl,h'⟩ := List.cons_prefix_cons.mp h
      rcases ih h' with g|⟨t,rfl,g⟩
      · exact Or.inl ((List.prefix_cons_inj _).mpr g)
      · exact Or.inr ⟨t,rfl,g⟩

lemma cut {p w : W} (h : p.IsPrefix (w.flatMap sigma)) :
    ∃ q t : W, q.IsPrefix w ∧ p = q.flatMap sigma ++ t ∧ t.length ≤ 4 := by
  induction w generalizing p with
  | nil =>
    have := h.length_le
    exact ⟨[],p,⟨[],rfl⟩,rfl,this.trans (by decide)⟩
  | cons b w ih =>
    rw [List.flatMap_cons] at h
    rcases splitPrefix h with g|⟨u,rfl,g⟩
    · refine ⟨[],p,⟨_,rfl⟩,rfl,g.length_le.trans ?_⟩
      cases b <;> decide
    obtain ⟨q,t,hq,rfl,ht⟩ := ih g
    exact ⟨b :: q,t,(List.prefix_cons_inj _).mpr hq,by simp,ht⟩

lemma small (t : W) (h : t.length ≤ 4) : |D t| ≤ 12 := by
  have a : (t.length : ℝ) ≤ 4 := by exact_mod_cast h
  have b : (t.count true : ℝ) ≤ t.length := by exact_mod_cast List.count_le_length
  unfold D
  rw [abs_le]
  constructor <;> nlinarith [root.1,root.2, Nat.cast_nonneg (α := ℝ) (t.count true)]

lemma bound {p : W} {k : ℕ} (h : p.IsPrefix (word k)) : |D p| ≤ 48 := by
  induction k generalizing p with
  | zero =>
    exact (small p (h.length_le.trans (by decide))).trans (by norm_num)
  | succ k ih =>
    rw [word] at h
    obtain ⟨q,t,hq,rfl,ht⟩ := cut h
    rw [add,scale]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_neg (sub_neg.mpr root.1)]
    nlinarith [small t ht, ih hq, root.2, abs_nonneg (D q)]

lemma signD (k : ℕ) : D (word (2*k)) ≤ 0 := by
  induction k with
  | zero => norm_num [word,D]
  | succ k ih =>
    rw [Nat.mul_succ,word,scale,word,scale,← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) ih

lemma late (N : ℕ) : ∃ n i, N ≤ n ∧ 1 ≤ n ∧ Position n i ∧
    (n : ℝ) * (1 + Real.sqrt 3) - i < -1 := by
  let w := word (2*(N+1))
  have hw : [false,false,false,true].IsPrefix w :=
    List.IsPrefix.trans (show [false,false,false,true].IsPrefix (word (2*1)) from
      ⟨[true,false],rfl⟩) (chain (by omega))
  have g : N+1 ≤ w.count true := growth _
  refine ⟨w.count true + 1,w.length + 4,by omega,by omega,?_,?_⟩
  · refine ⟨N+1+1,w ++ [false,false,false],?_,by simp,by simp⟩
    obtain ⟨z,hz⟩ := twice (2*(N+1))
    rw [Nat.mul_succ,hz]
    obtain ⟨t,ht⟩ := hw
    refine ⟨t ++ z, ?_⟩
    change (w ++ [false,false,false] ++ [true]) ++ (t ++ z) = w ++ w ++ z
    have E := congrArg (fun u : W => w ++ u ++ z) ht
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using E
  · have h : D w ≤ 0 := signD _
    unfold D at h
    push_cast
    nlinarith [root.2]

end Morph
open Morph

theorem OMA.solution : type_of% @OMA.S_oeis_a285135_c2.main := by
  have ex : ∀ n : ℕ, ∃ i, 1 ≤ n → Position n i := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨p,hp,e⟩ := locate (word (2*n)) (n-1) (by have := growth n; omega)
      exact ⟨p.length+1,fun _ => ⟨n,p,hp,by omega,rfl⟩⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose a ha using ex
  refine ⟨a,fun n hn i => ⟨fun h => unique h (ha n hn),fun e => e.symm ▸ ha n hn⟩,?_,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have lim : Tendsto (fun n : ℕ => (48:ℝ) / n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k,p,hp,e,f⟩ := ha n hn
    have h := bound hp
    unfold D at h
    simp only [List.count_append,List.length_append] at h
    have hc : [true].count true = 1 := rfl
    rw [hc,e,show [true].length = 1 from rfl,f] at h
    have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Real.norm_eq_abs,div_sub' pos.ne',abs_div,abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    rw [abs_sub_comm]
    exact h
  · intro N
    obtain ⟨n,i,hN,hn,hp,h⟩ := late N
    exact ⟨n,hn,hN,unique hp (ha n hn) ▸ h⟩
