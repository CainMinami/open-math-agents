import OMAStatements.S_mo_432649_c2
open OMA.S_mo_432649_c2 MeasureTheory ProbabilityTheory Filter
open SimpleGraph (Walk)
open scoped Topology
open Finset
namespace DivisorWalk
variable {n : ℕ}

private lemma bounds (x : V n) : 0 < x.val ∧ x.val ≤ n := mem_Icc.mp x.property

private lemma flip {x y : V n} {p : ℕ} (hp : p.Prime) (e : y.val = x.val * p) :
    ∀ i : Fin (n+1) × Fin n, bits x i ≠ bits y i ↔
      i.1.val = p ∧ i.2.val = x.val.factorization p := by
  intro i
  unfold bits
  rw [e, Nat.factorization_mul (bounds x).1.ne' hp.ne_zero, hp.factorization,
    Finsupp.add_apply]
  by_cases h : i.1.val = p
  · simp [h]; omega
  · simp [h]

private lemma unitDist {x y : V n} {p : ℕ} (hp : p.Prime) (e : y.val = x.val * p) :
    hammingDist (bits x) (bits y) = 1 := by
  have hl : p ≤ n := (Nat.le_of_dvd (bounds y).1 (show p ∣ y.val by rw [e]; exact dvd_mul_left _ _)).trans (bounds y).2
  let j : Fin (n+1) × Fin n := (⟨p, by omega⟩,
    ⟨x.val.factorization p, (Nat.factorization_lt p (bounds x).1.ne').trans_le (bounds x).2⟩)
  unfold hammingDist
  apply card_eq_one.mpr
  refine ⟨j, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, flip hp e, mem_singleton]
  exact ⟨fun h => Prod.ext (Fin.ext h.1) (Fin.ext h.2), by rintro rfl; exact ⟨rfl,rfl⟩⟩

private lemma lower {x y : V n} (w : (graph n).Walk x y) :
    hammingDist (bits x) (bits y) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have hu : hammingDist (bits a) (bits b) = 1 := by
      rcases h.2 with ⟨p,hp,e⟩ | ⟨p,hp,e⟩
      · exact unitDist hp e
      · rw [hammingDist_comm]; exact unitDist hp e
    apply (hammingDist_triangle _ (bits b) _).trans
    rw [hu, Walk.length_cons, add_comm 1]
    exact Nat.add_le_add_right ih 1

private lemma descend (x y : V n) (lt : x.val < y.val) :
    ∃ z : V n, (graph n).Adj y z ∧
      hammingDist (bits z) (bits x) < hammingDist (bits y) (bits x) := by
  obtain ⟨p, h⟩ := Nat.exists_factorization_lt_of_lt (bounds x).1.ne' lt
  have hp0 : y.val.factorization p ≠ 0 := by omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hp0)
  have hd := Nat.dvd_of_factorization_pos hp0
  have hpos := (bounds y).1
  have hle := Nat.le_of_dvd hpos hd
  have hz := Nat.div_pos hle hp.pos
  let z : V n := ⟨y.val / p, mem_Icc.mpr ⟨hz, (Nat.div_le_self _ _).trans (bounds y).2⟩⟩
  have e : y.val = z.val * p := (Nat.div_mul_cancel hd).symm
  have hy : y.val.factorization p = z.val.factorization p + 1 := by
    rw [e, Nat.factorization_mul (bounds z).1.ne' hp.ne_zero, hp.factorization]
    simp
  have ne : y ≠ z := by
    intro he
    rw [he] at hy
    omega
  refine ⟨z, ⟨ne, Or.inr ⟨p,hp,e⟩⟩, card_lt_card ?_⟩
  have agree (i : Fin (n+1) × Fin n) (hi : bits z i ≠ bits y i) :
      bits z i = bits x i := by
    obtain ⟨h₁,h₂⟩ := (flip hp e i).mp hi
    have hx : ¬z.val.factorization p < x.val.factorization p := by omega
    simp [bits, h₁,h₂,hx]
  constructor
  · intro i hi
    have hn := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases he : bits z i = bits y i
    · exact he ▸ hn
    · exact (hn (agree i he)).elim
  · intro sub
    have hb := (bounds y).2
    let j : Fin (n+1) × Fin n := (⟨p, by omega⟩,
      ⟨z.val.factorization p, (Nat.factorization_lt p (bounds z).1.ne').trans_le (bounds z).2⟩)
    have hj := (flip hp e j).mpr ⟨rfl,rfl⟩
    have ha := agree j hj
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ j, fun he => hj (ha.trans he.symm)⟩))).2 ha

private lemma upper (x y : V n) :
    ∃ w : (graph n).Walk x y, w.length ≤ hammingDist (bits x) (bits y) := by
  by_cases he : x = y
  · subst y; exact ⟨.nil, Nat.zero_le _⟩
  have hn : x.val ≠ y.val := fun h => he (Subtype.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨z,ha,hd⟩ := descend x y h
    obtain ⟨w,hw⟩ := upper z x
    refine ⟨(Walk.cons ha w).reverse, ?_⟩
    rw [Walk.length_reverse, Walk.length_cons, hammingDist_comm (bits x)]
    omega
  · obtain ⟨z,ha,hd⟩ := descend y x h
    obtain ⟨w,hw⟩ := upper z y
    refine ⟨Walk.cons ha w, ?_⟩
    rw [Walk.length_cons]
    omega
termination_by hammingDist (bits x) (bits y)
decreasing_by
  · rw [hammingDist_comm (bits x)]; exact hd
  · exact hd

private lemma noCLT :
    ¬ Tendsto sumLaw atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  intro h
  have ht := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h 1).norm
  have hc : Tendsto (fun n => ‖charFun (sumLaw n : Measure ℝ) 1‖) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    change 1 = ‖charFun (Measure.dirac _) (1 : ℝ)‖
    rw [charFun_dirac, Complex.norm_exp_ofReal_mul_I]
  have eq := tendsto_nhds_unique ht hc
  change ‖charFun (gaussianReal 0 1) 1‖ = 1 at eq
  rw [charFun_gaussianReal, Complex.norm_exp, Real.exp_eq_one_iff] at eq
  norm_num at eq

private def up (x y : V n) := ∃ p : ℕ, p.Prime ∧ y.val = x.val * p

private lemma grows {x y : V n} (h : up x y) : x.val < y.val := by
  obtain ⟨p,hp,e⟩ := h
  rw [e]
  exact lt_mul_of_one_lt_right (bounds x).1 hp.one_lt

private lemma signUp {x y : V n} (h : up x y) : spin x.val = -spin y.val := by
  obtain ⟨p,hp,e⟩ := h
  simp [spin,e, ArithmeticFunction.cardFactors_mul (bounds x).1.ne' hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp,pow_succ]

private lemma opposite (x y : V n) (h : (graph n).Adj x y) : spin x.val = -spin y.val := by
  rcases h.2 with h|h
  · exact signUp h
  · rw [signUp (x := y) (y := x) h, neg_neg]

private lemma degreeFormula (x : V n) :
    deg x = (Nat.primeCounting (n / x.val) : ℝ) + x.val.primeFactors.card := by
  classical
  have hx := (bounds x).1
  have a : (n / x.val).primesLE.card = (univ.filter (up x)).card := by
    let f (p : ℕ) (h : p ∈ (n / x.val).primesLE) : V n :=
      ⟨x.val * p, mem_Icc.mpr ⟨Nat.mul_pos hx (Nat.mem_primesLE.mp h).2.pos, by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hx).mp (Nat.mem_primesLE.mp h).1⟩⟩
    apply card_bij f
    · exact fun p h => mem_filter.mpr ⟨mem_univ _,p,(Nat.mem_primesLE.mp h).2,rfl⟩
    · intro p hp q hq e
      exact Nat.eq_of_mul_eq_mul_left hx (congrArg Subtype.val e)
    · intro y hy
      obtain ⟨p,hp,e⟩ := (mem_filter.mp hy).2
      refine ⟨p,Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hx).mpr ?_,hp⟩,Subtype.ext e.symm⟩
      rw [mul_comm, ← e]
      exact (bounds y).2
  have b : x.val.primeFactors.card = (univ.filter (fun y => up y x)).card := by
    let f (p : ℕ) (h : p ∈ x.val.primeFactors) : V n :=
      ⟨x.val / p, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx (Nat.mem_primeFactors.mp h).2.1)
        (Nat.mem_primeFactors.mp h).1.pos, (Nat.div_le_self _ _).trans (bounds x).2⟩⟩
    have ef (p) (h) : (f p h).val * p = x.val := Nat.div_mul_cancel (Nat.mem_primeFactors.mp h).2.1
    apply card_bij f
    · exact fun p h => mem_filter.mpr ⟨mem_univ _,p,(Nat.mem_primeFactors.mp h).1,(ef p h).symm⟩
    · intro p hp q hq e
      apply Nat.eq_of_mul_eq_mul_left (bounds (f p hp)).1
      rw [ef p hp, e, ef q hq]
    · intro y hy
      obtain ⟨p,hp,e⟩ := (mem_filter.mp hy).2
      have hm : p ∈ x.val.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, by rw [e]; exact dvd_mul_left _ _, hx.ne'⟩
      exact ⟨p,hm,Subtype.ext (Nat.eq_of_mul_eq_mul_right hp.pos ((ef p hm).trans e))⟩
  rw [← Nat.primesLE_card_eq_primeCounting, a, b]
  have splitE (y : V n) : edge x y = (if up x y then (1 : ℝ) else 0) +
      (if up y x then (1 : ℝ) else 0) := by
    unfold edge
    have ha : (graph n).Adj x y ↔ x ≠ y ∧ (up x y ∨ up y x) := Iff.rfl
    simp only [ha]
    by_cases h : up x y
    · have hl := grows h
      have ne : x ≠ y := fun e => (ne_of_lt hl) (congrArg Subtype.val e)
      have hn : ¬ up y x := fun g => (not_lt_of_ge hl.le) (grows g)
      simp [h,hn,ne]
    · by_cases g : up y x
      · have ne : x ≠ y := fun e => (ne_of_gt (grows g)) (congrArg Subtype.val e)
        simp [h,g,ne]
      · simp [h,g]
  simp only [deg,splitE,sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,mul_one]

private lemma cancelSpin : (∑ x : V n, deg x * spin x.val) = 0 := by
  have sym (x y : V n) : edge x y * spin x.val = -(edge y x * spin y.val) := by
    by_cases h : (graph n).Adj x y
    · simp [edge,h,h.symm,opposite x y h]
    · have g : ¬(graph n).Adj y x := fun t => h t.symm
      simp [edge,h,g]
  unfold deg
  simp only [sum_mul]
  have h := sum_congr (s₁ := (univ : Finset (V n))) rfl
    (fun x _ => sum_congr (s₁ := (univ : Finset (V n))) rfl (fun y _ => sym x y))
  simp only [sum_neg_distrib] at h
  rw [sum_comm] at h
  rw [sum_comm]
  linarith

private lemma recurrence (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) = - ∑ v ∈ Icc 2 n,
        ((Nat.primeCounting (n / v) : ℝ) + v.primeFactors.card) * spin v := by
  let f (v : ℕ) := ((Nat.primeCounting (n / v) : ℝ) + v.primeFactors.card) * spin v
  have h : ∑ v ∈ Icc 1 n, f v = 0 := by
    rw [← sum_attach]
    simpa only [degreeFormula, f, V, attach_eq_univ] using (cancelSpin (n := n))
  have e : Icc 1 n = insert 1 (Icc 2 n) := by ext; simp; omega
  rw [e,sum_insert (by simp)] at h
  have hf : f 1 = Nat.primeCounting n := by simp [f,spin]
  rw [hf] at h
  exact eq_neg_of_add_eq_zero_left h
end DivisorWalk

open DivisorWalk

theorem OMA.solution : type_of% @OMA.S_mo_432649_c2.main := by
  refine ⟨?_, noCLT⟩
  intro n hn
  let a : V n := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let b : V n := ⟨2, mem_Icc.mpr ⟨by decide, hn⟩⟩
  have hc : (graph n).Connected := by
    letI : Nonempty (V n) := ⟨a⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨w,_⟩ := upper x y
    exact ⟨w⟩
  have hd (x y : V n) : (graph n).dist x y = hammingDist (bits x) (bits y) := by
    obtain ⟨w,hw⟩ := upper x y
    obtain ⟨q,hq⟩ := (hc x y).exists_walk_length_eq_dist
    exact le_antisymm ((SimpleGraph.dist_le w).trans hw) ((lower q).trans_eq hq)
  have pos (x : V n) : 0 < deg x := by
    have ex : ∃ y : V n, x ≠ y := by
      by_cases h : x = a
      · exact ⟨b, by rw [h]; intro e; have : (1 : ℕ) = 2 := congrArg Subtype.val e; omega⟩
      · exact ⟨a,h⟩
    obtain ⟨y,hy⟩ := ex
    obtain ⟨z,hz⟩ := (hc x y).nonempty_neighborSet_left hy
    change (graph n).Adj x z at hz
    apply sum_pos' _ ⟨z,mem_univ _,by simp [edge,hz]⟩
    intro i _
    unfold edge
    split <;> norm_num
  have total : 0 < ∑ x : V n, deg x :=
    sum_pos (fun x _ => pos x) ⟨a,mem_univ _⟩
  have norm : ∑ x : V n, mass x = 1 := by
    unfold mass
    rw [← sum_div, div_self total.ne']
  refine ⟨hc, ?_, hd, opposite, ?_, norm, ?_, ?_, ?_, recurrence hn⟩
  · intro x y h
    apply (hc x y).dist_eq_zero_iff.mp
    rw [hd,h,hammingDist_self]
  · intro x
    refine ⟨div_pos (pos x) total, ?_⟩
    unfold step
    rw [← sum_div]
    exact div_self (pos x).ne'
  · intro y
    have balance (x : V n) : mass x * step x y = edge y x / ∑ v : V n, deg v := by
      have sym : edge x y = edge y x := by
        unfold edge
        classical
        exact if_congr ((graph n).adj_comm x y) rfl rfl
      unfold mass step
      rw [sym]
      have h := (pos x).ne'
      field_simp
    simp only [balance, ← sum_div]
    rfl
  · unfold mass
    simp only [div_mul_eq_mul_div, ← sum_div, cancelSpin, zero_div]
  · have sq (x : V n) : (spin x.val)^2 = 1 := by
      unfold spin
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simpa only [sq,mul_one] using (show ∑ x : V n, mass x = 1 from norm)
