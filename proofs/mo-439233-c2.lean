import OMAStatements.S_mo_439233_c2

open Finset Polynomial Filter OMA.S_mo_439233_c2
namespace CubicArc
variable {p : ℕ} [Fact p.Prime]

private def params (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (univ.erase 0).image (fun x : ZMod p => x^2)

private lemma size : p ≤ 2 * (params p).card + 1 := by
  have h := card_le_mul_card_image (f := fun x : ZMod p => x^2)
    (univ.erase 0) 2 (by
      intro b hb
      obtain ⟨x, _, rfl⟩ := mem_image.mp hb
      apply le_trans (card_le_card (t := {x,-x}) ?_)
      · exact card_insert_le _ _ |>.trans (by simp)
      intro y hy
      simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hy).2))
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at h
  unfold params
  omega

private lemma param {x : ZMod p} (hx : x ∈ params p) : x ≠ 0 ∧ IsSquare x := by
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  exact ⟨pow_ne_zero _ (mem_erase.mp ht).1, t, pow_two t⟩

/- 三个不同参数给出的点共线时，行列式分解迫使三者之积为非平方元 d。 -/
private def point (d t : ZMod p) : Pt p := (1,t,t^2 - d/t)

private lemma arc {d : ZMod p} (hd : ¬ IsSquare d) :
    Arc ((params p).image (point d)) := by
  constructor
  · intro v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hv
    exact Or.inl rfl
  intro a b c hn
  by_contra! h
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp h
  rw [mem_filter, mem_image] at hu hv hw
  obtain ⟨⟨x,hx,rfl⟩,ex⟩ := hu
  obtain ⟨⟨y,hy,rfl⟩,ey⟩ := hv
  obtain ⟨⟨z,hz,rfl⟩,ez⟩ := hw
  have xy : x - y ≠ 0 := sub_ne_zero.mpr (fun e => huv (congrArg _ e))
  have xz : x - z ≠ 0 := sub_ne_zero.mpr (fun e => huw (congrArg _ e))
  have yz : y - z ≠ 0 := sub_ne_zero.mpr (fun e => hvw (congrArg _ e))
  have nd : x*y*z - d ≠ 0 := sub_ne_zero.mpr (by
    intro e
    exact hd (e ▸ ((param hx).2.mul (param hy).2).mul (param hz).2))
  simp only [point, mul_one] at ex ey ez
  have calcLine (t : ZMod p) (ht : t ≠ 0)
      (e : a + b*t + c*(t^2 - d/t) = 0) :
      a*t + b*t^2 + c*(t^3-d) = 0 := by
    field_simp at e
    linear_combination e
  have fx := calcLine x (param hx).1 ex
  have fy := calcLine y (param hy).1 ey
  have fz := calcLine z (param hz).1 ez
  have det : (x-y)*(x-z)*(y-z)*(x*y*z-d)*c = 0 := by
    linear_combination y*z*(y-z)*fx - x*z*(x-z)*fy + x*y*(x-y)*fz
  have hc := (mul_eq_zero.mp det).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero xy xz) yz) nd)
  rw [hc, zero_mul, add_zero] at ex ey
  have hb : b = 0 := (mul_eq_zero.mp (show (x-y)*b = 0 by linear_combination ex - ey)).resolve_left xy
  simp [hb] at ex
  exact hn (by rw [ex,hb,hc])

/- 将点代入二次型，再乘以参数的平方消去分母。 -/
private noncomputable def pull (d : ZMod p) (q : Form p) : (ZMod p)[X] :=
  C (d^2*q 5) * X^0 + C (-d*q 2) * X^1 + C (q 0-d*q 4) * X^2 +
  C (q 1-2*d*q 5) * X^3 + C (q 2+q 3) * X^4 + C (q 4) * X^5 + C (q 5) * X^6

private lemma pull_ne {d : ZMod p} (hd : d ≠ 0) {q : Form p} (hq : q ≠ 0) :
    pull d q ≠ 0 := by
  intro he
  have h6 := congrArg (fun f : (ZMod p)[X] => f.coeff 6) he
  have h5 := congrArg (fun f : (ZMod p)[X] => f.coeff 5) he
  have h1 := congrArg (fun f : (ZMod p)[X] => f.coeff 1) he
  have h4 := congrArg (fun f : (ZMod p)[X] => f.coeff 4) he
  have h3 := congrArg (fun f : (ZMod p)[X] => f.coeff 3) he
  have h2 := congrArg (fun f : (ZMod p)[X] => f.coeff 2) he
  simp only [pull, coeff_add, coeff_C_mul_X_pow, coeff_zero] at h6 h5 h1 h4 h3 h2
  apply hq
  funext i
  fin_cases i <;> simp_all

private lemma bound {d : ZMod p} (hd : d ≠ 0) (q : Form p) (hq : q ≠ 0) :
    (hits ((params p).image (point d)) q).card ≤ 6 := by
  unfold hits
  rw [filter_image]
  refine card_image_le.trans ((card_le_degree_of_subset_roots (p := pull d q) ?_).trans ?_)
  · intro t ht
    obtain ⟨ht', he⟩ := mem_filter.mp (show t ∈ (params p).filter
      (fun x => quad q (point d x) = 0) from ht)
    have ht0 := (param ht').1
    rw [mem_roots (pull_ne hd hq), IsRoot.def]
    simp only [pull, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    simp only [quad, point, one_pow, mul_one] at he
    field_simp at he
    linear_combination he
  · unfold pull
    compute_degree

private lemma family (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) :
    ∃ A : Finset (Pt p), Arc A ∧ p ≤ 2*A.card + 1 ∧
      ∀ q : Form p, q ≠ 0 → (hits A q).card ≤ 6 := by
  obtain ⟨d,hd⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    omega)
  have hd0 : d ≠ 0 := by
    intro e
    exact hd (by rw [e]; exact ⟨0, by simp⟩)
  refine ⟨_, arc hd, ?_, bound hd0⟩
  rw [card_image_of_injective _ (show Function.Injective (point d) from
    fun _ _ h => congrArg (fun v : Pt p => v.2.1) h)]
  exact size

private lemma extend (A : Finset (Pt p)) (ha : Arc A) :
    ∃ B : Finset (Pt p), Complete B ∧ A ⊆ B := by
  classical
  let S := univ.filter (fun B : Finset (Pt p) => Arc B ∧ A ⊆ B)
  obtain ⟨B,hB,hmax⟩ := exists_max_image S card ⟨A, mem_filter.mpr
    ⟨mem_univ _, ha, Subset.rfl⟩⟩
  obtain ⟨hb,hab⟩ := (mem_filter.mp hB).2
  refine ⟨B, ⟨hb, ?_⟩, hab⟩
  intro D hD hBD
  exact (eq_of_subset_of_card_le hBD (hmax D (mem_filter.mpr
    ⟨mem_univ _, hD, hab.trans hBD⟩))).symm

end CubicArc

open CubicArc

theorem OMA.solution : type_of% @OMA.S_mo_439233_c2.main := by
  constructor
  · intro p hp h17
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨A,ha,hs,hq⟩ := family p h17
    obtain ⟨B,hb,hab⟩ := extend A ha
    refine ⟨B,hb,by have := card_le_card hab; omega, ?_⟩
    intro q hn
    by_contra! he
    have sub : A ⊆ hits A q := fun v hv => mem_filter.mpr ⟨hv,he v (hab hv)⟩
    have := (card_le_card sub).trans (hq q hn)
    omega
  intro δ c hδ hc N
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hδ).eventually (eventually_gt_atTop 3))
  obtain ⟨m,hm⟩ := exists_nat_gt (max M (18 / c))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max 17 (max N m))
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨A,ha,hs,hq⟩ := family p (by omega)
  refine ⟨p,hprime,hprime.odd_of_ne_two (by omega),by omega,A,ha,?_,?_⟩
  · have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hpow : 3 < (p : ℝ)^δ := hM p (le_trans ((max_lt_iff.mp hm).1.le)
      (by exact_mod_cast (show m ≤ p by omega)))
    have hs' : (p : ℝ) ≤ (A.card : ℝ)*3 := by exact_mod_cast (show p ≤ A.card*3 by omega)
    rw [Real.rpow_sub hp0, Real.rpow_one, div_lt_iff₀ (by linarith : 0 < (p : ℝ)^δ)]
    exact hs'.trans_lt (mul_lt_mul_of_pos_left hpow (by linarith))
  · intro q hn
    have hm' := (div_lt_iff₀ hc).mp (max_lt_iff.mp hm).2
    have hs' : (m : ℝ) ≤ (A.card : ℝ)*3 := by exact_mod_cast (show m ≤ A.card*3 by omega)
    have h6 : ((hits A q).card : ℝ) ≤ 6 := by exact_mod_cast hq q hn
    nlinarith [mul_le_mul_of_nonneg_right hs' hc.le]
