import OMAReductions.R_Green19_green_19_R1
import Mathlib

-- Credit: @marcusbuffett
/-! A random coloring of the three vertex classes realizes the triangle template. A fourth-moment bounded-differences estimate controls all nonzero directions simultaneously. -/
namespace GreenSample
open Finset Filter
open scoped Classical BigOperators
variable {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [AddCommGroup W] [Fintype W] [DecidableEq W]

private lemma echead {n : ℕ} (f : (Fin (n+1) → V) → ℝ) :
    (𝔼 a, f a) = 𝔼 t : Fin n → V, 𝔼 v : V, f (Fin.cons v t) := by
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ ↦ V) _ f fun _ ↦ rfl, ← univ_product_univ, expect_product,
    expect_comm]
  rfl

private lemma abs_mean {U : Type*} [Fintype U] [Nonempty U] {f g : U → ℝ} {L : ℝ}
    (h : ∀ u, |f u - g u| ≤ L) : |(𝔼 u, f u) - 𝔼 u, g u| ≤ L := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun u _ ↦ h u)

private lemma conditional {U : Type*} [Fintype U] [Nonempty U] (a L : ℝ) (b : U → ℝ)
    (hb : ∀ u, |b u| ≤ L) (hz : (𝔼 u, b u) = 0) :
    (𝔼 u, (a+b u)^2) ≤ a^2 + L^2 ∧
    (𝔼 u, (a+b u)^4) ≤ a^4 + 8*L^2*a^2 + 3*L^4 := by
  have bs (u) : (b u)^2 ≤ L^2 := sq_le_sq.mpr ((hb u).trans (le_abs_self L))
  have bq (u) : (b u)^4 ≤ L^4 := by linarith [pow_le_pow_left₀ (sq_nonneg (b u)) (bs u) 2]
  constructor
  · calc
      _ ≤ 𝔼 u, (a^2 + L^2 + (2*a)*b u) := expect_le_expect fun u _ ↦ by nlinarith [bs u]
      _ = _ := by rw [expect_add_distrib, ← mul_expect]; simp [hz]
  · calc
      _ ≤ 𝔼 u, (a^4 + 8*L^2*a^2 + 3*L^4 + (4*a^3)*b u) := expect_le_expect fun u _ ↦ by
        nlinarith [sq_nonneg (a*b u - (b u)^2), bq u, mul_le_mul_of_nonneg_right (bs u) (sq_nonneg a)]
      _ = _ := by rw [expect_add_distrib, ← mul_expect]; simp [hz]

lemma boundedMoments {n : ℕ} (f : (Fin n → V) → ℝ) (L : ℝ)
    (osc : ∀ (i : Fin n) x y, (∀ j, j ≠ i → x j = y j) → |f x-f y| ≤ L) :
    (𝔼 x, (f x - 𝔼 z, f z)^2) ≤ n * L^2 ∧
    (𝔼 x, (f x - 𝔼 z, f z)^4) ≤ 4*(n:ℝ)^2 * L^4 := by
  induction n with
  | zero =>
    have eq (x : Fin 0 → V) : f x = f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    simp [eq]
  | succ n ih =>
    let g := fun t : Fin n → V ↦ 𝔼 v : V, f (Fin.cons v t)
    obtain ⟨ig2,ig4⟩ := ih g fun i x y h ↦ abs_mean fun v ↦ osc i.succ _ _ fun j hj ↦ by
      cases j using Fin.cases <;> simp_all
    set m := 𝔼 t, g t
    have hmean : (𝔼 z, f z) = m := echead f
    have cb (t : Fin n → V) (v : V) : |f (Fin.cons v t)-g t| ≤ L := by
      have h (w : V) : |f (Fin.cons v t)-f (Fin.cons w t)| ≤ L :=
        osc 0 _ _ fun j hj ↦ by cases j using Fin.cases <;> simp_all
      simpa only [g, Fintype.expect_const] using abs_mean h
    have bound (t : Fin n → V) :=
      conditional (g t-m) L (fun v ↦ f (Fin.cons v t)-g t) (cb t) (by simp [expect_sub_distrib,g])
    simp only [sub_add_sub_cancel'] at bound
    rw [hmean, echead, echead (fun x ↦ (f x-m)^4)]
    constructor
    · calc
        _ ≤ 𝔼 t, ((g t-m)^2 + L^2) := expect_le_expect fun t _ ↦ (bound t).1
        _ ≤ _ := by rw [expect_add_distrib, Fintype.expect_const]; push_cast; linarith
    · calc
        _ ≤ 𝔼 t, ((g t-m)^4 + 8*L^2*(g t-m)^2 + 3*L^4) := expect_le_expect fun t _ ↦ (bound t).2
        _ ≤ _ := by
          simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const, Nat.cast_succ]
          nlinarith [mul_le_mul_of_nonneg_left ig2 (show 0 ≤ 8*L^2 by positivity), sq_nonneg (L^2)]

lemma momentsAny {I : Type*} [Fintype I] [DecidableEq I] (f : (I → V) → ℝ) (L : ℝ)
    (osc : ∀ (i : I) x y, (∀ j, j ≠ i → x j = y j) → |f x-f y| ≤ L) :
    (𝔼 x, (f x - 𝔼 z, f z)^4) ≤ 4*(Fintype.card I : ℝ)^2 * L^4 := by
  let e := Fintype.equivFin I
  let E := (e.arrowCongr (Equiv.refl V)).symm
  have avg (F : (I → V) → ℝ) : (𝔼 u, F (E u)) = 𝔼 x, F x := Fintype.expect_equiv E _ _ fun _ ↦ rfl
  rw [← avg f, ← avg fun x ↦ (f x - 𝔼 u, f (E u))^4]
  exact (boundedMoments (fun u ↦ f (E u)) L fun i x y h ↦ osc (e.symm i) _ _ fun j hj ↦
    h (e j) fun eq ↦ hj (e.eq_symm_apply.mpr eq)).2

lemma simultaneous {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (F : K → (I → V) → ℝ)
    {L T : ℝ} (hT : 0 < T)
    (osc : ∀ k (i : I) x y, (∀ j, j ≠ i → x j = y j) → |F k x-F k y| ≤ L)
    (big : (Fintype.card K : ℝ)*(4*(Fintype.card I : ℝ)^2 * L^4) < T^4) :
    ∃ x, ∀ k, |F k x - 𝔼 z, F k z| < T := by
  have av : (𝔼 x, ∑ k, (F k x - 𝔼 z, F k z)^4) ≤
      (Fintype.card K : ℝ)*(4*(Fintype.card I : ℝ)^2*L^4) := by
    rw [expect_sum_comm]
    simpa using sum_le_sum (s := (univ : Finset K)) (fun k _ ↦ momentsAny (F k) L (osc k))
  obtain ⟨x,_,hx⟩ := exists_le_of_expect_le univ_nonempty av
  refine ⟨x, fun k ↦ ?_⟩
  have b := single_le_sum (s := (univ : Finset K)) (f := fun k ↦ (F k x - 𝔼 z, F k z)^4)
      (fun i _ ↦ by positivity) (mem_univ k)
  by_contra! h
  have := pow_le_pow_left₀ hT.le h 4
  rw [(by decide : Even 4).pow_abs] at this
  linarith

lemma marginal {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (u : J ↪ I) (H : (J → V) → ℝ) :
    (𝔼 x : I → V, H (fun j ↦ x (u j))) = 𝔼 z, H z := by
  let E := (Equiv.piEquivPiSubtypeProd (· ∈ Set.range u) fun _ ↦ V).trans
    (((Equiv.ofInjective u u.injective).symm.arrowCongr (.refl V)).prodCongr (.refl _))
  rw [Fintype.expect_equiv E (fun x ↦ H fun j ↦ x (u j)) (fun p ↦ H p.1) fun _ ↦ rfl, ← univ_product_univ,
    expect_product]
  simp

noncomputable def countSample {U I J : Type*} [Fintype U]
    (coord : U → J → I) (H : (J → V) → Prop) (f : I → V) : ℝ :=
  ∑ p : U, if H (fun j ↦ f (coord p j)) then 1 else 0

lemma meanSample {U I J : Type*} [Fintype U] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (coord : U → J → I) (hi : ∀ p, Function.Injective (coord p)) (H : (J → V) → Prop) :
    (𝔼 f, countSample coord H f) =
    (Fintype.card U : ℝ) * (((univ : Finset (J → V)).filter H).card / (Fintype.card V : ℝ)^(Fintype.card J)) := by
  unfold countSample
  rw [expect_sum_comm]
  refine (sum_congr rfl fun p _ ↦ marginal ⟨_,hi p⟩ fun z ↦ if H z then (1:ℝ) else 0).trans ?_
  simp [Fintype.expect_eq_sum_div_card, sum_boole]

lemma oscSample {U I J : Type*} [Fintype U] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (coord : U → J → I) (H : (J → V) → Prop) (M : ℕ)
    (hM : ∀ j i, ((univ : Finset U).filter (fun p ↦ coord p j = i)).card ≤ M)
    (i : I) (x y : I → V) (hxy : ∀ j, j ≠ i → x j = y j) :
    |countSample coord H x-countSample coord H y| ≤ (Fintype.card J : ℝ)*M := by
  unfold countSample
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ p : U, ∑ j : J, if coord p j = i then (1:ℝ) else 0 := by
      refine sum_le_sum fun p _ ↦ ?_
      by_cases hb : ∃ j, coord p j = i
      · obtain ⟨j,hj⟩ := hb
        refine le_trans ?_ (single_le_sum (fun _ _ ↦ by split <;> norm_num) (mem_univ j))
        rw [if_pos hj]
        split_ifs <;> norm_num
      · have same : (fun j ↦ x (coord p j)) = (fun j ↦ y (coord p j)) :=
          funext fun j ↦ hxy _ (fun he ↦ hb ⟨_,he⟩)
        rw [same, sub_self, abs_zero]
        exact sum_nonneg (fun j _ ↦ by split <;> norm_num)
    _ = ∑ j : J, (((univ : Finset U).filter (fun p ↦ coord p j = i)).card : ℝ) := by rw [sum_comm]; simp [sum_boole]
    _ ≤ ∑ _ : J, (M : ℝ) := sum_le_sum fun j _ ↦ by exact_mod_cast hM j i
    _ = _ := by simp

def triangle (G : SimpleGraph V) (a b c : V) := G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
def densityEvent (G : SimpleGraph V) (u : Fin 3 → V) := triangle G (u 0) (u 1) (u 2)
def cornerEvent (G : SimpleGraph V) (u : Fin 6 → V) :=
  triangle G (u 0) (u 1) (u 2) ∧ triangle G (u 3) (u 1) (u 5) ∧ triangle G (u 0) (u 4) (u 5)

lemma uniqueThird {G : SimpleGraph V} (hl : G.LocallyLinear) {a b c d : V}
    (hc : triangle G a b c) (hd : triangle G a b d) : c = d := by
  have eq : ({a,b,c} : Finset V) = {a,b,d} :=
    hl.1.eq (SimpleGraph.is3Clique_triple_iff.2 hc) (SimpleGraph.is3Clique_triple_iff.2 hd)
      (Set.Nontrivial.not_subsingleton ⟨a, by simp, b, by simp, hc.1.ne⟩)
  have h : c ∈ ({a,b,d} : Finset V) := eq ▸ (by simp)
  simpa [hc.2.1.ne', hc.2.2.ne'] using h

lemma congrCorner {G : SimpleGraph V} (hl : G.LocallyLinear) {u : Fin 6 → V} (h : cornerEvent G u) :
    u 2 = u 5 ∧ u 3 = u 0 ∧ u 4 = u 1 := by
  obtain ⟨ha,hb,hc⟩ := h
  have t : triangle G (u 0) (u 1) (u 5) := ⟨ha.1,hc.2.1,hb.2.2⟩
  refine ⟨uniqueThird hl ha t, ?_, ?_⟩
  · exact uniqueThird (a := u 1) (b := u 5) hl ⟨hb.2.2,hb.1.symm,hb.2.1.symm⟩ ⟨t.2.2,t.1.symm,t.2.1.symm⟩
  · exact uniqueThird (a := u 0) (b := u 5) hl ⟨hc.2.1,hc.1,hc.2.2.symm⟩ ⟨t.2.1,t.1,t.2.2.symm⟩

lemma cornerCard (G : SimpleGraph V) (hl : G.LocallyLinear) :
    ((univ : Finset (Fin 6 → V)).filter (cornerEvent G)).card ≤ (Fintype.card V)^2 := by
  rw [sq, ← Fintype.card_prod]
  refine card_le_card_of_injOn (t := univ) (fun u ↦ (u 0, u 1)) (by simp) fun u hu v hv e ↦ ?_
  have hu := (mem_filter.1 hu).2
  have hv := (mem_filter.1 hv).2
  obtain ⟨e0,e1⟩ := Prod.mk.inj e
  have e2 : u 2 = v 2 := uniqueThird hl hu.1 (by rw [e0,e1]; exact hv.1)
  obtain ⟨ua,ub,uc⟩ := congrCorner hl hu
  obtain ⟨va,vb,vc⟩ := congrCorner hl hv
  funext i
  fin_cases i <;> simp_all

lemma densityCard (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.cliqueFinset 3).card ≤ ((univ : Finset (Fin 3 → V)).filter (densityEvent G)).card := by
  refine mul_card_image_le_card_of_maps_to (f := fun u ↦ {u 0,u 1,u 2})
    (fun u hu ↦ by simpa [SimpleGraph.is3Clique_triple_iff, densityEvent, triangle] using hu) 2 fun s hs ↦ ?_
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := SimpleGraph.is3Clique_iff.mp (by simpa using hs)
  exact one_lt_card.mpr ⟨![a,b,c], by simp [densityEvent, triangle, *], ![b,a,c],
    by simp [densityEvent, triangle, *, hab.symm, insert_comm], fun h ↦ hab.ne (congrFun h 0)⟩

def coord3 (p : W × W) : Fin 3 → Fin 3 × W := ![(0,p.1), (1,p.2), (2,p.1+p.2)]
def coord6 (d : W) (p : W × W) : Fin 6 → Fin 3 × W :=
  ![(0,p.1), (1,p.2), (2,p.1+p.2), (0,p.1+d), (1,p.2+d), (2,p.1+p.2+d)]

lemma coord3inj (p : W × W) : Function.Injective (coord3 p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [coord3]
lemma coord6inj {d : W} (hd : d ≠ 0) (p : W × W) : Function.Injective (coord6 d p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [coord6]

lemma bound6 (d : W) (j : Fin 6) (i : Fin 3 × W) :
    ((univ : Finset (W × W)).filter (fun p ↦ coord6 d p j = i)).card ≤ Fintype.card W := by
  refine card_le_card_of_injOn (t := univ) (fun p ↦ if j = 0 ∨ j = 3 then p.2 else p.1) (by simp)
    fun p hp q hq e ↦ ?_
  have h := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  clear hp hq
  fin_cases j <;> simp_all [coord6, Prod.ext_iff]

lemma bound3 (j : Fin 3) (i : Fin 3 × W) :
    ((univ : Finset (W × W)).filter (fun p ↦ coord3 p j = i)).card ≤ Fintype.card W := by
  fin_cases j
  exacts [bound6 0 0 i, bound6 0 1 i, bound6 0 2 i]

noncomputable def vertexSet (G : SimpleGraph V) (x : Fin 3 × W → V) : Finset (W × W) :=
  univ.filter (fun p ↦ densityEvent G (fun j ↦ x (coord3 p j)))

lemma sample3eq (G : SimpleGraph V) (x : Fin 3 × W → V) :
    countSample coord3 (densityEvent G) x = ((vertexSet G x).card : ℝ) := by
  simp [countSample,vertexSet,sum_boole]

lemma sample6eq (G : SimpleGraph V) (x : Fin 3 × W → V) (d : W) :
    countSample (coord6 d) (cornerEvent G) x = ((Green19.S d (vertexSet G x)).card : ℝ) := by
  rw [countSample, sum_boole, Green19.S]
  congr 3 with p
  simp only [Green19.IsCorner, vertexSet, mem_filter, mem_univ, true_and]
  simp [cornerEvent, densityEvent, coord3, coord6, add_comm, add_left_comm]

end GreenSample

open GreenSample Filter Finset in
theorem OMA.solution : OMA.R_Green19_green_19_R1.H2 := by
  classical
  intro q hq G _ hl
  have : NeZero q := ⟨by omega⟩
  have qp : 0 < (q : ℝ) := Nat.cast_pos.2 (by omega)
  apply Filter.Eventually.frequently
  filter_upwards [eventually_gt_atTop (46656*q^16)] with n hn
  let W := 𝔽₂ n
  let N : ℝ := Fintype.card W
  have np : 0 < N := by dsimp [N]; positivity
  let t : ℝ := (G.cliqueFinset 3).card
  by_cases ht : (G.cliqueFinset 3).card = 0
  · refine ⟨∅, ?_, fun d _ ↦ ?_⟩
    · simp [ht]
    · simp [Green19.S,Green19.IsCorner]; positivity
  have tp : 1 ≤ t := Nat.one_le_cast.2 (Nat.pos_of_ne_zero ht)
  have cardW : Fintype.card W = 2^n := by simp [W,𝔽₂,𝔽]
  have large : 46656 * (q : ℝ)^16 < N := by
    dsimp only [N]
    exact_mod_cast hn.trans (cardW ▸ Nat.lt_two_pow_self)
  let F (d : W) (f : Fin 3 × W → Fin q) :=
    if d = 0 then countSample coord3 (densityEvent G) f else countSample (coord6 d) (cornerEvent G) f
  let T := N^2 / (q:ℝ)^4
  have Tpos : 0 < T := by dsimp [T]; positivity
  have os (d : W) (i : Fin 3 × W) (f g : Fin 3 × W → Fin q) (h : ∀ j, j ≠ i → f j = g j) :
      |F d f - F d g| ≤ 6*N := by
    by_cases hd : d = 0
    · simp only [F,if_pos hd]
      exact (oscSample coord3 (densityEvent G) _ bound3 i f g h).trans
        (mul_le_mul_of_nonneg_right (by norm_num) np.le)
    · simpa [F,hd,N] using oscSample (coord6 d) (cornerEvent G) _ (bound6 d) i f g h
  have big : (Fintype.card W : ℝ)*(4*(Fintype.card (Fin 3 × W):ℝ)^2*(6*N)^4) < T^4 := by
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    change N*(4*(3*N)^2*(6*N)^4) < (N^2/(q:ℝ)^4)^4
    rw [div_pow, lt_div_iff₀ (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right large (show 0 < N^7 by positivity)]
  obtain ⟨f,good⟩ := simultaneous F Tpos os big
  have h3 := meanSample (V := Fin q) (coord3 (W := W)) coord3inj (densityEvent G)
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h3
  have dg := good 0
  simp only [F,if_true,h3,abs_lt] at dg
  have ca : 2*t ≤ (((univ : Finset (Fin 3 → Fin q)).filter (densityEvent G)).card : ℝ) := by dsimp [t]; exact_mod_cast densityCard G
  have lomean : N*N * (2*(t/(q:ℝ)^3)) ≤ N*N * ((((univ : Finset (Fin 3 → Fin q)).filter (densityEvent G)).card : ℝ)/(q:ℝ)^3) := by rw [← mul_div_assoc]; gcongr
  have margin : T ≤ (t/(q:ℝ)^3)*N^2 := by
    change N^2 / (q:ℝ)^4 ≤ _
    field_simp
    exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hq.le) tp
  refine ⟨vertexSet G f, ?_, ?_⟩
  · change t / (q:ℝ)^3 * N^2 ≤ _
    rw [← sample3eq]
    change -T < countSample coord3 (densityEvent G) f - N*N*(_/(q:ℝ)^3) ∧ _ at dg
    linarith only [dg.1,lomean,margin]
  · intro d hd
    have h6 := meanSample (V := Fin q) (coord6 d) (coord6inj hd) (cornerEvent G)
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h6
    have ug := good d
    simp only [F,if_neg hd] at ug
    rw [h6] at ug
    have ca6 : (((univ : Finset (Fin 6 → Fin q)).filter (cornerEvent G)).card : ℝ) ≤ (q:ℝ)^2 := by
      exact_mod_cast (cornerCard G hl).trans_eq (by rw [Fintype.card_fin])
    have up : N*N * ((((univ : Finset (Fin 6 → Fin q)).filter (cornerEvent G)).card : ℝ)/(q:ℝ)^6) ≤ T := calc
      _ ≤ N*N * ((q:ℝ)^2/(q:ℝ)^6) := by gcongr
      _ = _ := by dsimp [T]; field_simp <;> ring
    rw [← sample6eq]
    change countSample (coord6 d) (cornerEvent G) f ≤ (2/(q:ℝ)^4)*N^2
    change |countSample (coord6 d) (cornerEvent G) f - N*N*(_/(q:ℝ)^6)| < T at ug
    linarith only [up,(abs_lt.mp ug).2, show T+T = (2/(q:ℝ)^4)*N^2 by dsimp [T]; ring]
