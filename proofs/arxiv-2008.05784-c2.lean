import OMAStatements.S_arxiv_2008_05784_c2

section

open OMA.S_arxiv_2008_05784_c2
open Set Filter Topology

namespace RobustLCP

variable {n k : ℕ} {M : Mat n} {B : Fin k → Mat n} {q : Vec n}
  {p r : Policy n k} {h : ℕ} {x : Vec k} {i : Fin n}

lemma boxZero : Box (0 : Vec k) := by simp [Box]

lemma boxNeg (hx : Box x) : Box (-x) := by simpa [Box] using hx

lemma polar (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (p : Policy n k)
    (i : Fin n) (x : Vec k) :
    c M B q p i x + ∑ l, x l * g M B p i x l = 2 * w M B q p x i := by
  simp only [c, g, w, Finset.mul_sum]
  rw [Finset.sum_comm, mul_add, add_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  have e : ∑ l, x l * (B l i j * z p x j + entry M B x i j * p.2 j l) =
      (∑ l, x l * B l i j) * z p x j + entry M B x i j * ∑ l, p.2 j l * x l := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  simp only [entry, z]
  ring

lemma zZero (p : Policy n k) : z p 0 = p.1 := by
  ext
  simp [z]

lemma zAdd (p : Policy n k) (x y : Vec k) (t : ℝ) (j : Fin n) :
    z p (x + t • y) j = z p x j + t * (z p y j - p.1 j) := by
  simp [z, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm t, add_assoc]

lemma line (M : Mat n) (B : Fin k → Mat n) (q : Vec n) (p : Policy n k) (x y : Vec k)
    (i : Fin n) (t : ℝ) :
    w M B q p (x + t • y) i = w M B q p x i +
      t * ∑ j, ((entry M B y i j - M i j) * z p x j + entry M B x i j * (z p y j - p.1 j)) +
      t ^ 2 * ∑ j, (entry M B y i j - M i j) * (z p y j - p.1 j) := by
  have e (j) : entry M B (x + t • y) i j = entry M B x i j + t * (entry M B y i j - M i j) := by
    simp [entry, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]
  unfold w
  rw [add_assoc, add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [e, zAdd]; ring)

lemma stationary {σ : ℝ} (hσ : σ ≠ 0) (hx : Box x)
    (hm : IsMinOn (fun u => σ * w M B q p u i) {u | Box u} x)
    (l : Fin k) (hl : |x l| < 1) : g M B p i x l = 0 := by
  have hloc : IsLocalMin (fun t : ℝ => σ * w M B q p (x + t • Pi.single l 1) i) 0 := by
    filter_upwards [(show ContinuousAt (fun t : ℝ => |x l + t|) 0 by fun_prop).eventually_lt_const
      (u := 1) (by simpa)] with t ht
    simp only [zero_smul, add_zero]
    refine hm fun b => ?_
    by_cases hb : b = l
    · subst b
      simpa using ht.le
    · simpa [hb] using hx b
  simp only [line] at hloc
  have := hloc.hasDerivAt_eq_zero ((((hasDerivAt_id' (0 : ℝ)).mul_const _ |>.const_add _).fun_add
    ((hasDerivAt_pow 2 0).mul_const _)).const_mul σ)
  simpa [hσ, g, entry, z, Pi.single_apply, ite_mul, mul_ite] using this

lemma faceIff {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ badFace M B q p i σ ↔ ∀ u, Box u → 0 ≤ σ * w M B q p u i := by
  constructor
  · intro hgood u hu
    by_contra! hneg
    have hK : IsCompact {v : Vec k | Box v} := by
      convert isCompact_Icc (a := (-1 : Vec k)) (b := 1)
      ext
      simp [Box, abs_le, Pi.le_def, forall_and]
    obtain ⟨v, hv, hm⟩ := hK.exists_isMinOn (f := fun v => σ * w M B q p v i) ⟨u, hu⟩
      (by unfold w entry z; fun_prop)
    refine hgood ⟨v, fun l => v l * g M B p i v l, fun l => ?_, ?_⟩
    · have hb : Box v := hv
      by_cases a : v l = 1
      · exact .inl ⟨a, by simp [a]⟩
      by_cases b : v l = -1
      · exact .inr (.inl ⟨b, by simp [b]⟩)
      have hg := stationary hσ hb hm l <| abs_lt.mpr
        ⟨(abs_le.mp (hb l)).1.lt_of_ne' b, (abs_le.mp (hb l)).2.lt_of_ne a⟩
      exact .inr (.inr ⟨hb l, hg, by simp [hg]⟩)
    · rw [polar]
      have : σ * w M B q p v i < 0 := (hm hu).trans_lt hneg
      linarith
  · rintro hnon ⟨v, s, hvs, hv⟩
    have hb : Box v := fun l => by
      rcases hvs l with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
    have hs : s = fun l => v l * g M B p i v l := by
      funext l
      rcases hvs l with ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, a, b⟩ <;> simp [a, b]
    rw [hs, polar] at hv
    linarith [hnon v hb]

lemma affineBound :
    (∀ x : Vec k, Box x → 0 ≤ z p x i) ↔ (∑ l, |p.2 i l|) ≤ p.1 i := by
  unfold z
  constructor
  · intro hz
    have := hz (fun l => -(SignType.sign (p.2 i l) : ℝ)) fun l => by
      cases h : SignType.sign (p.2 i l) <;> simp [h]
    simp [Finset.sum_neg_distrib, self_mul_sign] at this
    linarith
  · intro h x hx
    have := (Finset.abs_sum_le_sum_abs (fun l => p.2 i l * x l) Finset.univ).trans
      (Finset.sum_le_sum fun l _ =>
        (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hx l)))
    linarith [(abs_le.mp this).1]

lemma zeroRow (hz : ∀ u : Vec k, Box u → 0 ≤ z p u i)
    (hr : p.1 i = 0) (hx : Box x) : z p x i = 0 := by
  have h1 := hz x hx
  have h2 := hz (-x) (boxNeg hx)
  simp [z, hr] at h1 h2 ⊢
  linarith

lemma active (hp : p ∈ policies M B q h) (hr : p.1 i ≠ 0)
    (hx : Box x) : w M B q p x i = 0 := by
  have h0 := hp.2 0 boxZero i
  rw [zZero] at h0
  have half (u : Vec k) (hu : Box u) : w M B q p (0 + (1/2 : ℝ) • u) i = 0 := by
    have hz : 0 < z p (0 + (1/2 : ℝ) • u) i := by
      rw [zAdd, zZero]
      linarith [(hp.2 u hu i).1, h0.1.lt_of_ne' hr]
    rw [zero_add] at hz ⊢
    exact (mul_eq_zero.mp (hp.2 _ (fun l => by simp; linarith [hu l]) i).2.2).resolve_left hz.ne'
  have h1 := half x hx
  have h2 := half (-x) (boxNeg hx)
  rw [smul_neg, ← neg_smul] at h2
  have h3 := line M B q p 0 x i 1
  rw [one_smul, zero_add] at h3
  rw [line] at h1 h2
  linarith [(mul_eq_zero.mp h0.2.2).resolve_left hr]

lemma characterize : p ∈ policies M B q h ↔ passes M B q h p := by
  constructor
  · intro hp
    refine ⟨hp.1, fun i => ⟨affineBound.mp (fun u hu => (hp.2 u hu i).1), ?_, ?_⟩⟩
    · exact (faceIff one_ne_zero).mpr fun u hu => by simpa using (hp.2 u hu i).2.1
    · refine or_iff_not_imp_left.mpr fun hr => (faceIff (by norm_num)).mpr fun u hu => ?_
      rw [active hp hr hu, mul_zero]
  · rintro ⟨hh, hp⟩
    refine ⟨hh, fun u hu i => ?_⟩
    obtain ⟨hb, hg, hd⟩ := hp i
    have hz := affineBound.mpr hb
    have hw := (faceIff one_ne_zero).mp hg u hu
    rw [one_mul] at hw
    refine ⟨hz u hu, hw, ?_⟩
    rcases hd with hr | hd
    · rw [zeroRow hz hr hu, zero_mul]
    · have := (faceIff (by norm_num)).mp hd u hu
      rw [show w M B q p u i = 0 by linarith, mul_zero]

lemma nominal (hM : PSign M) (hp : p ∈ policies M B q h)
    (hr : r ∈ policies M B q h) : p.1 = r.1 := by
  refine sub_eq_zero.mp (hM _ fun i => ?_)
  have hw (s : Policy n k) : w M B q s 0 i = q i + ∑ j, M i j * s.1 j := by
    simp [w, entry, zZero]
  obtain ⟨a, b, c⟩ := hp.2 0 boxZero i
  obtain ⟨d, e, f⟩ := hr.2 0 boxZero i
  simp only [zZero, hw] at a b c d e f
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  nlinarith only [c, f, mul_nonneg a e, mul_nonneg d b]

lemma uniqueVec (hM : PSign M) (hp : p ∈ policies M B q h)
    (hr : r ∈ policies M B q h) (hx : Box x) : z p x = z r x := by
  have he := nominal hM hp hr
  refine sub_eq_zero.mp (hM _ fun i => ?_)
  by_cases hi : p.1 i = 0
  · simp [zeroRow (fun u hu => (hp.2 u hu i).1) hi hx,
      zeroRow (fun u hu => (hr.2 u hu i).1) (he ▸ hi) hx]
  · have hd (s : Policy n k) (hs : s ∈ policies M B q h) (hi : s.1 i ≠ 0) :
        ∑ j, ((entry M B x i j - M i j) * s.1 j + M i j * (z s x j - s.1 j)) = 0 := by
      have e (t : ℝ) := line M B q s 0 x i t
      have h0 (j) : entry M B 0 i j = M i j := by simp [entry]
      simp only [zero_add, zZero, h0] at e
      have h1 := e 1
      have h2 := e (-1)
      rw [one_smul, active hs hi hx] at h1
      rw [neg_one_smul, active hs hi (boxNeg hx)] at h2
      linarith
    have : ∑ j, M i j * (z p x - z r x) j = 0 := by
      rw [← sub_eq_zero.2 ((hd p hp hi).trans (hd r hr (he ▸ hi)).symm), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [he, Pi.sub_apply]; ring
    simp only [this, mul_zero, le_refl]

lemma uniquePolicy (hM : PSign M) : (policies M B q h).Subsingleton := by
  intro p hp r hr
  have he := nominal hM hp hr
  refine Prod.ext he ?_
  funext i l
  have hz := congrFun (uniqueVec hM hp hr (x := Pi.single l 1) fun b => by
    rw [Pi.single_apply]; split <;> simp) i
  simpa [z, he, Pi.single_apply] using hz

lemma commonKernel (hn : 3 ≤ n) (u v : Vec n) :
    ∃ b : Vec n, b ≠ 0 ∧ (∑ j, b j * u j) = 0 ∧ (∑ j, b j * v j) = 0 := by
  obtain ⟨b, hb, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin (Matrix.of ![u, v]))
      (by simp; omega))
  rw [LinearMap.mem_ker] at hb
  exact ⟨b, h0, (dotProduct_comm b u).trans (congrFun hb 0),
    (dotProduct_comm b v).trans (congrFun hb 1)⟩

lemma staticMem {s t b : Vec n} (hb : (∑ j, b j * max (s j) 0) = 0) (hst : ∀ i, s i * t i ≤ 0)
    (hw : ∀ i, q i + ∑ j, M i j * max (s j) 0 = max (t i) 0) :
    (fun j => max (s j) 0, 0) ∈ policies M (fun _ : Fin 1 => Matrix.of (fun _ j => b j)) q h := by
  refine ⟨by simp, fun x _ i => ?_⟩
  have : max (s i) 0 * max (t i) 0 = 0 := by
    have := hst i
    simp only [max_def]
    split_ifs <;> nlinarith
  simp [w, entry, z, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hb, hw, this]

lemma converse (hn : 3 ≤ n)
    (hall : ∀ B : Fin 1 → Mat n, B 0 ≠ 0 → ∀ q, (policies M B q h).Subsingleton) :
    PSign M := by
  intro d hd
  obtain ⟨b, hb, hbu, hbv⟩ := commonKernel hn (fun i => max (d i) 0) (fun i => max ((-d) i) 0)
  let a : Vec n := fun i => ∑ j, M i j * d j
  let q₀ : Vec n := fun i => max (a i) 0 - ∑ j, M i j * max (d j) 0
  have hu := staticMem (M := M) (q := q₀) (h := h) (t := a) hbu hd fun i => sub_add_cancel _ _
  have hv := staticMem (M := M) (q := q₀) (h := h) (s := -d) (t := -a) hbv (by simpa [a] using hd)
    fun i => by
      have : (∑ j, M i j * max (d j) 0) - (∑ j, M i j * max ((-d) j) 0) = a i := by
        simp only [a, ← Finset.sum_sub_distrib, ← mul_sub, Pi.neg_apply, max_zero_sub_eq_self]
      show max (a i) 0 - _ + _ = max (-a i) 0
      linarith [max_zero_sub_eq_self (a i)]
  have he := congrArg Prod.fst (hall (fun _ => Matrix.of fun _ j => b j)
    (fun e => hb <| funext fun j => congrFun (congrFun e j) j) q₀ hu hv)
  funext i
  rw [← max_zero_sub_eq_self (d i), Pi.zero_apply, sub_eq_zero]
  exact congrFun he i

lemma obstruction {E : Type} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {a b : ℝ} (hab : a < b) (P : ℝ → E)
    (hp : ∀ t ∈ Ioo a b, P t ∈ S)
    (hex : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, s ≤ t → ∀ d : ℝ, 0 < d →
      P t + d • (P t - P s) ∈ S → t = s) : ¬ HasMILP S := by
  classical
  rintro ⟨u, v, m, L, A, T, c₀, rep⟩
  choose y z₀ hz using fun t : Ioo a b => (rep (P t)).mp (hp t t.2)
  let code (t : Ioo a b) :=
    (z₀ t, {i | L i (P t) + A i (y t) + T i (fun j => (z₀ t j : ℝ)) = c₀ i})
  have inj : Function.Injective code := by
    intro t s he
    wlog hst : (s : ℝ) ≤ t generalizing t s
    · exact (this he.symm (le_of_not_ge hst)).symm
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    have H (i) : ∀ᶠ d in 𝓝 (0 : ℝ), L i (P t + d • (P t - P s)) + A i (y t + d • (y t - y s)) +
        T i (fun j => (z₀ t j : ℝ)) ≤ c₀ i := by
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      rcases (hz t i).eq_or_lt with hi | hi
      · have h2 : L i (P s) + A i (y s) + T i (fun j => (z₀ s j : ℝ)) = c₀ i := he2.subset hi
        rw [← he1] at h2
        refine .of_forall fun d => ?_
        rw [show L i (P t) - L i (P s) = -(A i (y t) - A i (y s)) by linarith]
        linarith
      · exact Tendsto.eventually_le_const hi (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
    obtain ⟨d, hd, hd'⟩ := (((eventually_all.2 H).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact Subtype.ext (hex t t.2 s s.2 hst d hd' ((rep _).mpr ⟨_, _, hd⟩))
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (countable_coe_iff.mp inj.countable))

end RobustLCP

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_05784_c2.main := by
  refine ⟨fun n k M B q h _ => ⟨fun _ => RobustLCP.characterize, RobustLCP.uniquePolicy⟩,
    fun n hn M h _ => ⟨fun hM _ _ _ => RobustLCP.uniquePolicy hM, RobustLCP.converse hn⟩,
    ⟨!![-1, 0; 1, 0], fun _ => !![0, 1; 0, 0], ![1, 0],
      ⟨![1, 0], by norm_num [Fin.sum_univ_two]⟩,
      fun he => by simpa using congrArg (fun m : Mat 2 => m 0 1) he,
      RobustLCP.obstruction one_lt_two (fun t => (![0, 2*t], ![![0], ![t^2]]))
        (fun t ht => ?_) fun t ht s _ _ d hd hp => ?_⟩,
    ⟨!![1, 0, 3; 0, 1, 0; 0, 0, 1], fun _ => !![0, 1, 0; 0, 0, -1; 0, 0, 0],
      ⟨![1, 0, -1], by simp [Fin.sum_univ_three]; norm_num⟩, fun d hd => ?_,
      fun he => by simpa using congrArg (fun m : Mat 3 => m 0 1) he,
      RobustLCP.obstruction (by norm_num : (1/2 : ℝ) < 1) (fun t => ![t^2 - 3, -2*t, -1])
        (fun t ht => ?_) fun t ht s hs hst d hd hq => ?_⟩⟩
  · refine ⟨fun i hi l => by fin_cases i <;> simp at *, fun x hx i => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hx 0)).1 (sq_nonneg t)
    have h2 := mul_nonneg (show 0 ≤ t by linarith [ht.1]) (sub_nonneg.mpr ht.2.le)
    fin_cases i <;> simp [w, z, entry, Fin.sum_univ_two]
    · nlinarith only [sq_nonneg (1 + t*x 0)]
    · linarith
  · have ht0 : 0 < t := by linarith [ht.1]
    have hw := (hp.2 ![-1/t] (fun l => by
      fin_cases l
      simp [abs_div, abs_of_pos ht0]
      exact inv_le_one_of_one_le₀ ht.1.le) 0).2.1
    simp [w, z, entry, Fin.sum_univ_two] at hw
    field_simp at hw
    by_contra hne
    linarith [mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  · have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp [Fin.sum_univ_three] at h0 h1 h2
    have e2 : d 2 = 0 := by nlinarith
    rw [e2] at h0
    funext i
    fin_cases i <;> simp <;> nlinarith
  · refine ⟨(![0, 2*t, 1], ![![0], ![1], ![0]]), fun i hi l => by fin_cases i <;> simp at *,
      fun x hx i => ?_⟩
    have hx0 := (abs_le.mp (hx 0)).1
    fin_cases i <;> simp [w, z, entry, Fin.sum_univ_three]
    · nlinarith only [sq_nonneg (t + x 0)]
    · linarith [ht.1]
  · obtain ⟨p, hp⟩ := hq
    have key (c : ℝ) (hc : |c| ≤ 1) : 0 ≤ p.1 0 ∧
        p.1 0 * (t^2 + d*(t^2 - s^2) + p.1 0 + c*(c + 2*t + 2*d*(t - s))) = 0 ∧
        0 ≤ t^2 + d*(t^2 - s^2) + p.1 0 + c*(c + 2*t + 2*d*(t - s)) := by
      have hx : Box (fun _ : Fin 1 => c) := fun _ => hc
      obtain ⟨-, h2, e2⟩ := hp.2 _ hx 2
      obtain ⟨-, h1, e1⟩ := hp.2 _ hx 1
      obtain ⟨a0, h0, e0⟩ := hp.2 _ hx 0
      have z0 : z p (fun _ => c) 0 = p.1 0 := by simp [z, hp.1 0 one_pos]
      simp [w, entry, Fin.sum_univ_three, z0] at a0 h0 e0 h1 e1 h2 e2
      have z2 : z p (fun _ => c) 2 = 1 := by rcases e2 with h | h <;> linarith
      rw [z2] at h0 e0 h1 e1
      have z1 : z p (fun _ => c) 1 = c + 2*t + 2*d*(t - s) := by
        rcases e1 with h | h <;> nlinarith [ht.1, (abs_le.1 hc).1, mul_nonneg hd.le (sub_nonneg.2 hst)]
      rw [z1] at h0 e0
      exact ⟨a0, mul_eq_zero.2 (e0.imp_right fun h => by linarith), by linarith⟩
    have a0 : p.1 0 = 0 := by
      obtain ⟨ha, h, -⟩ := key 0 (by simp)
      have := mul_nonneg hd.le (mul_nonneg (sub_nonneg.2 hst) (by linarith [ht.1, hs.1] : 0 ≤ t + s))
      exact (mul_eq_zero.mp h).resolve_right (by nlinarith [ht.1])
    have := (key (-t) (abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)).2.2
    rw [a0] at this
    by_contra hne
    linarith [mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

end
