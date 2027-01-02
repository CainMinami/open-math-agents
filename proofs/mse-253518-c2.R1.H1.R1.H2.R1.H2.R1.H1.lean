import OMAReductions.R_mse_253518_c2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Euler formula for a hole-free polyomino, by counting mod-two flows on two grids.
open Finset OMA.S_mse_253518_c2
namespace PolyEuler
noncomputable section
abbrev K := ZMod 2
abbrev X : Cell := (1,0)
abbrev Y : Cell := (0,1)

open Filter Topology
private lemma nearInt (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ ∨ (x = (⌊x⌋ : ℝ) ∧ ⌊y⌋ = ⌊x⌋ - 1) := by
  have h : x < ((⌊x⌋ + 1 : ℤ) : ℝ) := by simp
  have l := Int.floor_le x
  rcases l.eq_or_lt with he|hl
  · have b : ((⌊x⌋ - 1 : ℤ) : ℝ) < x := by push_cast; linarith
    filter_upwards [gt_mem_nhds h, lt_mem_nhds b] with y hy by'
    have i := Int.floor_lt.mpr hy
    have j := Int.le_floor.mpr (le_of_lt by')
    exact or_iff_not_imp_left.mpr fun hn => ⟨he.symm, by omega⟩
  · filter_upwards [gt_mem_nhds h, lt_mem_nhds hl] with y hy by'
    have i := Int.floor_lt.mpr hy
    have j := Int.le_floor.mpr (le_of_lt by')
    exact Or.inl (by omega)

private def tile (z : ℂ) : Cell := (⌊z.re⌋, ⌊z.im⌋)

private lemma exterior {A : Finset Cell} (hc : IsConnected (shape A)ᶜ)
    (f : Cell → K)
    (fx : ∀ p, p ∉ A → p - X ∉ A → f p = f (p - X))
    (fy : ∀ p, p ∉ A → p - Y ∉ A → f p = f (p - Y))
    {a b : Cell} (ha : a ∉ A) (hb : b ∉ A) : f a = f b := by
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  have cont : ContinuousOn (fun z => f (tile z)) (shape A)ᶜ := by
    intro z hz
    have out (i j : ℤ) (hi : i = ⌊z.re⌋ ∨ (z.re = (⌊z.re⌋ : ℝ) ∧ i = ⌊z.re⌋ - 1))
        (hj : j = ⌊z.im⌋ ∨ (z.im = (⌊z.im⌋ : ℝ) ∧ j = ⌊z.im⌋ - 1)) : (i,j) ∉ A := by
      intro h
      apply hz
      refine ⟨(i,j), h, ?_⟩
      change (i : ℝ) ≤ z.re ∧ z.re ≤ (i : ℝ) + 1 ∧ (j : ℝ) ≤ z.im ∧ z.im ≤ (j : ℝ) + 1
      rcases hi with rfl|⟨he,rfl⟩ <;> rcases hj with rfl|⟨hf,rfl⟩ <;>
        push_cast <;> exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re],
          by linarith [Int.floor_le z.im], by linarith [Int.lt_floor_add_one z.im]⟩
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_re.continuousAt.eventually (nearInt z.re),
      Complex.continuous_im.continuousAt.eventually (nearInt z.im)] with w hw hv
    change f (⌊w.re⌋, ⌊w.im⌋) = f (⌊z.re⌋, ⌊z.im⌋)
    refine Eq.trans (b := f (⌊z.re⌋, ⌊w.im⌋)) ?_ ?_
    · rcases hw with e|⟨he,e⟩
      · rw [e]
      · rw [e]
        simpa [X] using (fx _ (out _ _ (.inl rfl) hv)
          (by simpa [X] using out _ _ (.inr ⟨he,rfl⟩) hv)).symm
    · rcases hv with e|⟨he,e⟩
      · rw [e]
      · rw [e]
        simpa [Y] using (fy _ (out _ _ (.inl rfl) (.inl rfl))
          (by simpa [Y] using out _ _ (.inl rfl) (.inr ⟨he,rfl⟩))).symm
  let mid (p : Cell) : ℂ := ⟨(p.1 : ℝ) + 1/2, (p.2 : ℝ) + 1/2⟩
  have center (p : Cell) : tile (mid p) = p := by
    exact Prod.ext (Int.floor_eq_iff.mpr (by norm_num [mid]))
      (Int.floor_eq_iff.mpr (by norm_num [mid]))
  have ok (p : Cell) (hp : p ∉ A) : mid p ∈ (shape A)ᶜ := by
    rintro ⟨q,hq,l,r,d,u⟩
    simp only [mid] at l r d u
    have eq (m n : ℤ) (h : (m : ℝ) ≤ (n : ℝ) + 1/2)
        (k : (n : ℝ) + 1/2 ≤ (m : ℝ) + 1) : m = n := by
      have i : m < n + 1 := by exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
      have j : n < m + 1 := by exact_mod_cast (show (n : ℝ) < m + 1 by linarith)
      omega
    exact hp ((Prod.ext (eq _ _ l r) (eq _ _ d u) : q = p) ▸ hq)
  simpa only [center] using hc.isPreconnected.constant cont (ok a ha) (ok b hb)

abbrev Flow := (Cell → K) × (Cell → K)
-- Signed outgoing flow at a grid vertex.
def charge (e : Flow) (p : Cell) :=
  e.1 p - e.1 (p-X) + (e.2 p - e.2 (p-Y))

def OnGrid (s : Finset Cell) (f : Cell → K) := ∀ p, p ∉ s → f p = 0

def extendGrid {s : Finset Cell} (f : s → K) (p : Cell) :=
  if h : p ∈ s then f ⟨p,h⟩ else 0

lemma extend_on {s : Finset Cell} (f : s → K) : OnGrid s (extendGrid f) :=
  fun _ h => dif_neg h

lemma size_le {s t u v : Finset Cell}
    (f : ((s → K) × (t → K)) → ((u → K) × (v → K))) (hf : Function.Injective f) :
    s.card + t.card ≤ u.card + v.card := by
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    ← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using h

lemma shift_sum {s V : Finset Cell} {f : Cell → K} (hf : OnGrid s f) (g : Cell → K)
    (d : Cell) (hd : ∀ p ∈ s, p+d ∈ V) :
    ∑ p ∈ V, g p * f (p-d) = ∑ p ∈ s, g (p+d) * f p := by
  have sub : s.image (· + d) ⊆ V := image_subset_iff.mpr hd
  rw [← sum_subset sub, sum_image (add_left_injective d).injOn]
  · simp
  · intro p _ hn
    rw [hf _ (fun h => hn (mem_image.mpr ⟨p-d,h,sub_add_cancel _ _⟩)), mul_zero]

lemma parts {s V : Finset Cell} {f : Cell → K} (hf : OnGrid s f) (g : Cell → K)
    (d : Cell) (hd : ∀ p ∈ s, p ∈ V ∧ p+d ∈ V) :
    ∑ p ∈ V, g p * (f p - f (p-d)) = ∑ p ∈ s, (g p - g (p+d)) * f p := by
  have h := shift_sum (V := V) hf g 0 (by simpa using fun p hp => (hd p hp).1)
  simp only [add_zero, sub_zero] at h
  simp only [mul_sub, sub_mul, sum_sub_distrib, h, shift_sum hf g d (fun p hp => (hd p hp).2)]

def below (p q : Cell) : K := if q.1 = p.1 ∧ q.2 ≤ p.2 then 1 else 0
def pot (s : Finset Cell) (f : Cell → K) (p : Cell) := ∑ q ∈ s, below p q * f q

lemma jump {s : Finset Cell} {f : Cell → K} (hf : OnGrid s f) (p : Cell) :
    ∑ q ∈ s, (below p q - below p (q+Y)) * f q = f p := by
  have e (q : Cell) : (below p q - below p (q+Y)) * f q = if q = p then f q else 0 := by
    simp only [below, Y, Prod.fst_add, Prod.snd_add, add_zero, Prod.ext_iff]
    split_ifs <;> first | omega | simp
  simp only [e, sum_ite_eq']
  split <;> simp_all [OnGrid]

-- Test against a column truncated at p to recover a potential on faces.
lemma integrate {s t V : Finset Cell} {e : Flow} (hs : OnGrid s e.1) (ht : OnGrid t e.2)
    (sx : ∀ p ∈ s, p ∈ V ∧ p+X ∈ V) (ty : ∀ p ∈ t, p ∈ V ∧ p+Y ∈ V)
    {a : Cell} (ha : a ∈ V) (hz : ∀ p ∈ V.erase a, charge e p = 0) (p : Cell) :
    pot s e.1 p - pot s e.1 (p-Y) = e.1 p ∧
    pot s e.1 (p-X) - pot s e.1 p = e.2 p := by
  have eqn (g : Cell → K) :
      ∑ q ∈ V, g q * charge e q =
      ∑ q ∈ s, (g q - g (q+X)) * e.1 q + ∑ q ∈ t, (g q - g (q+Y)) * e.2 q := by
    simp only [charge, mul_add, sum_add_distrib, parts hs g X sx, parts ht g Y ty]
  have z := eqn (fun _ => 1)
  rw [sum_eq_single_of_mem a ha (fun b hb hn => by rw [hz b (mem_erase.mpr ⟨hn,hb⟩), mul_zero])] at z
  simp at z
  constructor
  · rw [pot, pot, ← sum_sub_distrib, ← jump hs p]
    apply sum_congr rfl
    intro q _
    rw [← sub_mul]
    simp only [below, Y, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero,
      le_sub_iff_add_le]
  · have h := eqn (below p)
    rw [sum_eq_zero (fun q hq => by
      by_cases he : q = a
      · rw [he,z,mul_zero]
      · rw [hz q (mem_erase.mpr ⟨he,hq⟩),mul_zero]), jump ht p] at h
    have ax (q : Cell) : below p (q + X) = below (p-X) q := by
      simp [below, X, eq_sub_iff_add_eq]
    simp only [ax, sub_mul, sum_sub_distrib] at h
    unfold pot
    linear_combination h


-- Encode every flow by charges away from one corner and potential values on A.
lemma outside_bound (A V s t : Finset Cell) (hc : IsConnected (shape A)ᶜ)
    (sx : ∀ p ∈ s, p ∈ V ∧ p+X ∈ V) (ty : ∀ p ∈ t, p ∈ V ∧ p+Y ∈ V)
    (sA : ∀ p ∈ s, p ∈ A ∨ p-Y ∈ A) (tA : ∀ p ∈ t, p ∈ A ∨ p-X ∈ A)
    {a : Cell} (ha : a ∈ V) :
    s.card + t.card ≤ (V.erase a).card + A.card := by
  let lift (u : (s → K) × (t → K)) : Flow := (extendGrid u.1, extendGrid u.2)
  apply size_le (s := s) (t := t) (u := V.erase a) (v := A)
    (fun u => (fun p => charge (lift u) p, fun p => pot s (lift u).1 p))
  intro u v huv
  let e := lift u - lift v
  have hs : OnGrid s e.1 := by
    intro p hp
    simp [e,lift,extendGrid,hp]
  have ht : OnGrid t e.2 := by
    intro p hp
    simp [e,lift,extendGrid,hp]
  have hz (p : Cell) (hp : p ∈ V.erase a) : charge e p = 0 := by
    have h : charge (lift u) p = charge (lift v) p :=
      congrFun (congrArg Prod.fst huv) ⟨p,hp⟩
    rw [← sub_eq_zero] at h
    unfold charge at h ⊢
    simp only [e, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    linear_combination h
  have intg := integrate hs ht sx ty ha hz
  have zero (p : Cell) : pot s e.1 p = 0 := by
    by_cases hp : p ∈ A
    · have h : pot s (lift u).1 p = pot s (lift v).1 p :=
        congrFun (congrArg Prod.snd huv) ⟨p,hp⟩
      simp only [pot,e,Prod.fst_sub,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero]
      exact h
    obtain ⟨q,_,hq⟩ := exists_min_image (insert p (A ∪ s)) Prod.snd (insert_nonempty _ _)
    have low (b : Cell) (h : b ∈ A ∪ s) : q.2 ≤ b.2 := hq b (mem_insert_of_mem h)
    have b : q-Y ∉ A := by
      intro h
      have l := low _ (mem_union_left _ h)
      simp [Y] at l
    have fx (r : Cell) (hr : r ∉ A) (hr' : r-X ∉ A) :
        pot s e.1 r = pot s e.1 (r-X) := by
      have n : r ∉ t := fun h => (tA r h).elim hr hr'
      exact (sub_eq_zero.mp ((intg r).2.trans (ht r n))).symm
    have fy (r : Cell) (hr : r ∉ A) (hr' : r-Y ∉ A) :
        pot s e.1 r = pot s e.1 (r-Y) := by
      have n : r ∉ s := fun h => (sA r h).elim hr hr'
      exact sub_eq_zero.mp ((intg r).1.trans (hs r n))
    rw [exterior hc _ fx fy hp b]
    apply sum_eq_zero
    intro r hr
    have h := low r (mem_union_right _ hr)
    have lt : ¬r.2 ≤ q.2 - 1 := by omega
    simp [below,Y,lt]
  apply Prod.ext
  · funext p
    have h := (intg p).1
    rw [zero,zero,sub_self] at h
    simpa [e,lift,extendGrid,sub_eq_zero] using h.symm
  · funext p
    have h := (intg p).2
    rw [zero,zero,sub_self] at h
    simpa [e,lift,extendGrid,sub_eq_zero] using h.symm

def Supported (s t : Finset Cell) (e : Flow) := OnGrid s e.1 ∧ OnGrid t e.2
def point (p : Cell) (q : Cell) : K := if q = p then 1 else 0
def Realises (s t : Finset Cell) (p q : Cell) :=
  ∃ e : Flow, Supported s t e ∧ ∀ r, charge e r = point p r - point q r

lemma symm_path {s t : Finset Cell} {p q : Cell} (h : Realises s t p q) : Realises s t q p := by
  obtain ⟨e,⟨hs,ht⟩,he⟩ := h
  refine ⟨-e, ⟨fun r hr => by simp [hs r hr], fun r hr => by simp [ht r hr]⟩, fun r => ?_⟩
  rw [← neg_sub, ← he]
  simp only [charge, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
  ring

lemma trans_path {s t : Finset Cell} {p q r : Cell} (h : Realises s t p q)
    (k : Realises s t q r) : Realises s t p r := by
  obtain ⟨e,⟨hs,ht⟩,he⟩ := h
  obtain ⟨d,⟨is',it⟩,hd⟩ := k
  refine ⟨e+d, ⟨fun i hi => by simp [hs i hi,is' i hi], fun i hi => by simp [ht i hi,it i hi]⟩,
    fun i => ?_⟩
  have a := he i
  have b := hd i
  unfold charge at a b ⊢
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
  linear_combination a + b

lemma paths {A s t : Finset Cell} (hc : edgeConnected A)
    (sx : ∀ p ∈ A, p+X ∈ A → p ∈ s) (ty : ∀ p ∈ A, p+Y ∈ A → p ∈ t)
    {a : Cell} (ha : a ∈ A) : ∀ p ∈ A, Realises s t p a := by
  classical
  have east (p : Cell) (hp : p ∈ A) (hq : p+X ∈ A) : Realises s t p (p+X) := by
    refine ⟨(point p,0), ⟨fun r hr => ?_,fun _ _ => rfl⟩, fun r => ?_⟩
    · exact if_neg (fun e : r = p => hr (e.symm ▸ sx p hp hq))
    · simp [charge, point, sub_eq_iff_eq_add]
  have north (p : Cell) (hp : p ∈ A) (hq : p+Y ∈ A) : Realises s t p (p+Y) := by
    refine ⟨(0,point p), ⟨fun _ _ => rfl,fun r hr => ?_⟩, fun r => ?_⟩
    · exact if_neg (fun e : r = p => hr (e.symm ▸ ty p hp hq))
    · simp [charge, point, sub_eq_iff_eq_add]
  let B := A.filter (fun p => Realises s t p a)
  have he : B = A := by
    by_contra hn
    have mem : a ∈ B := mem_filter.mpr ⟨ha, 0, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      by simp [charge]⟩
    obtain ⟨p,hp,q,hq,h⟩ := hc B (filter_subset _ _) ⟨_,mem⟩ hn
    obtain ⟨pa,pb⟩ := mem_filter.mp hp
    obtain ⟨qa,qb⟩ := mem_sdiff.mp hq
    have step : q = p+X ∨ q = p+Y ∨ p = q+X ∨ p = q+Y := by
      simp only [X,Y,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
      rw [abs_eq_max_neg,abs_eq_max_neg] at h
      omega
    apply qb
    refine mem_filter.mpr ⟨qa, trans_path ?_ pb⟩
    rcases step with rfl|rfl|rfl|rfl
    · exact symm_path (east _ pa qa)
    · exact symm_path (north _ pa qa)
    · exact east _ qa pa
    · exact north _ qa pa
  exact fun p hp => (mem_filter.mp (show p ∈ B from he.symm ▸ hp)).2

lemma prescribe {A s t : Finset Cell} (hc : edgeConnected A)
    (sx : ∀ p ∈ A, p+X ∈ A → p ∈ s) (ty : ∀ p ∈ A, p+Y ∈ A → p ∈ t)
    {a : Cell} (ha : a ∈ A) (b : A.erase a → K) :
    ∃ e, Supported s t e ∧ ∀ p : A.erase a, charge e p = b p := by
  have h (p : A.erase a) := paths hc sx ty ha p (mem_erase.mp p.property).2
  choose e he hk using h
  let f : Flow := (fun r => ∑ p, b p * (e p).1 r,fun r => ∑ p, b p * (e p).2 r)
  refine ⟨f,⟨fun r hr => ?_, fun r hr => ?_⟩,fun p => ?_⟩
  · exact sum_eq_zero fun i _ => by rw [(he i).1 r hr,mul_zero]
  · exact sum_eq_zero fun i _ => by rw [(he i).2 r hr,mul_zero]
  have val : charge f p = ∑ i, b i * charge (e i) p := by
    simp only [charge,f,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [val]
  simp [hk,point,(mem_erase.mp p.property).1]


def loopFlow (f : Cell → K) : Flow :=
  (fun p => f (p+X+Y) - f (p+X), fun p => f (p+Y) - f (p+Y+X))

lemma loop_charge (e : Flow) (f : Cell → K) (p : Cell) :
    charge (e + loopFlow f) p = charge e p := by
  simp only [charge,Prod.fst_add,Prod.snd_add,Pi.add_apply,loopFlow,sub_add_cancel,
    show p+Y+X = p+X+Y by abel]
  ring

lemma loop_inj {R : Finset Cell} {u v : R → K}
    (h : loopFlow (extendGrid u) = loopFlow (extendGrid v)) : u = v := by
  by_contra hn
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  obtain ⟨q,hq,maxq⟩ := exists_max_image (univ.filter (fun i : R => u i ≠ v i))
    (fun i => i.val.2) ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have eq : extendGrid u (q.val+Y) = extendGrid v (q.val+Y) := by
    by_cases hm : q.val+Y ∈ R
    · simp only [extendGrid, dif_pos hm]
      by_contra hh
      have hh' := maxq ⟨_,hm⟩ (mem_filter.mpr ⟨mem_univ _,hh⟩)
      simp [Y] at hh'
    · simp [extendGrid,hm]
  have z := congrFun (congrArg Prod.fst h) (q.val-X)
  simp only [loopFlow,sub_add_cancel,eq,sub_right_inj] at z
  exact (mem_filter.mp hq).2 (by simpa [extendGrid] using z)

-- On the cell adjacency graph, prescribe arbitrary charges off a root
-- and add independent circulations around the full 2 by 2 blocks.
lemma inside_bound (A R s t : Finset Cell) (hc : edgeConnected A)
    (sx : ∀ p ∈ A, p+X ∈ A → p ∈ s) (ty : ∀ p ∈ A, p+Y ∈ A → p ∈ t)
    (full : ∀ p ∈ R, p ∈ A ∧ p-X ∈ A ∧ p-Y ∈ A ∧ p-X-Y ∈ A)
    {a : Cell} (ha : a ∈ A) :
    (A.erase a).card + R.card ≤ s.card + t.card := by
  choose e he hk using prescribe hc sx ty ha
  let L (w : (A.erase a → K) × (R → K)) := e w.1 + loopFlow (extendGrid w.2)
  have sup (w) : Supported s t (L w) := by
    constructor
    · intro p hp
      have u : p+X ∉ R := fun h => hp (sx _ (by simpa using (full _ h).2.1) (full _ h).1)
      have v : p+X+Y ∉ R := by
        intro h
        apply hp
        apply sx
        · simpa only [show p+X+Y-X-Y = p by abel] using (full _ h).2.2.2
        · simpa using (full _ h).2.2.1
      simp [L,loopFlow,(he w.1).1 _ hp,extendGrid,u,v]
    · intro p hp
      have u : p+Y ∉ R := fun h => hp (ty _ (by simpa using (full _ h).2.2.1) (full _ h).1)
      have v : p+Y+X ∉ R := by
        intro h
        apply hp
        apply ty
        · simpa using (full _ h).2.2.2
        · simpa using (full _ h).2.1
      simp [L,loopFlow,(he w.1).2 _ hp,extendGrid,u,v]
  apply size_le (s := A.erase a) (t := R) (u := s) (v := t)
    (fun w => (fun p => (L w).1 p,fun p => (L w).2 p))
  intro w z h
  have eq : L w = L z := by
    apply Prod.ext
    · funext p
      by_cases hp : p ∈ s
      · exact congrFun (congrArg Prod.fst h) ⟨_,hp⟩
      · rw [(sup w).1 p hp,(sup z).1 p hp]
    · funext p
      by_cases hp : p ∈ t
      · exact congrFun (congrArg Prod.snd h) ⟨_,hp⟩
      · rw [(sup w).2 p hp,(sup z).2 p hp]
  have first : w.1 = z.1 := by
    funext p
    have hh := congrArg (fun d => charge d p) eq
    simpa only [L,loop_charge,hk] using hh
  unfold L at eq
  rw [first] at eq
  exact Prod.ext first (loop_inj (add_left_cancel eq))

def off (i : Fin 4) : Cell :=
  (if i = 1 ∨ i = 2 then 1 else 0, if i = 2 ∨ i = 3 then 1 else 0)
def corners (A : Finset Cell) := A.biUnion fun p => univ.image fun i => p + off i
def faces (A : Finset Cell) (z : Cell) := univ.filter fun i => z - off i ∈ A
def innerE (A : Finset Cell) (d : Cell) := A.filter fun p => p+d ∈ A
def outerE (A : Finset Cell) (d : Cell) := A ∪ A.image (· + d)
def dense (A : Finset Cell) := (corners A).filter fun z => 4 ≤ (faces A z).card

lemma corner {A : Finset Cell} {p : Cell} (hp : p ∈ A) (i : Fin 4) :
    p + off i ∈ corners A :=
  mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨_,mem_univ i,rfl⟩⟩

lemma all_corners {A : Finset Cell} {p : Cell} (hp : p ∈ A) :
    p ∈ corners A ∧ p+X ∈ corners A ∧ p+Y ∈ corners A ∧ p+X+Y ∈ corners A := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [show off 0 = 0 by decide,add_zero] using corner hp 0
  · exact corner hp 1
  · exact corner hp 3
  · rw [add_assoc]
    exact corner hp 2

lemma outer_mem {A : Finset Cell} {d p : Cell} (hp : p ∈ outerE A d) :
    p ∈ A ∨ p-d ∈ A := by
  rcases mem_union.mp hp with h|h
  · exact Or.inl h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  exact Or.inr (by simpa)

lemma count_edges (A : Finset Cell) (d : Cell) :
    (outerE A d).card + (innerE A d).card = 2*A.card := by
  have he : A ∩ A.image (· + d) = (innerE A d).image (· + d) := by
    ext p
    simp only [mem_inter,mem_image,innerE,mem_filter]
    constructor
    · rintro ⟨h,q,hq,rfl⟩
      exact ⟨q,⟨hq,h⟩,rfl⟩
    · rintro ⟨q,⟨hq,h⟩,rfl⟩
      exact ⟨h,q,hq,rfl⟩
  have h := card_union_add_card_inter A (A.image (· + d))
  rw [he,card_image_of_injective _ (add_left_injective d),
    card_image_of_injective _ (add_left_injective d)] at h
  simpa only [outerE,two_mul] using h

def hit (A : Finset Cell) (d z : Cell) : ℕ := if z-d ∈ A then 1 else 0

lemma hit_sum {A V : Finset Cell} (d : Cell) (h : ∀ p ∈ A, p+d ∈ V) :
    ∑ z ∈ V, hit A d z = A.card := by
  have sub : A.image (· + d) ⊆ V := image_subset_iff.mpr h
  rw [← sum_subset sub,sum_image (add_left_injective d).injOn]
  · have one (p : Cell) (hp : p ∈ A) : hit A d (p+d) = 1 := by simp [hit,hp]
    rw [sum_congr rfl one]
    simp
  · intro p _ hn
    exact if_neg (fun h => hn (mem_image.mpr ⟨p-d,h,sub_add_cancel _ _⟩))

def N (A : Finset Cell) (z : Cell) :=
  hit A 0 z + hit A X z + hit A (X+Y) z + hit A Y z
def M (A : Finset Cell) (z : Cell) :=
  hit (innerE A X) X z + hit (innerE A X) (X+Y) z +
  hit (innerE A Y) Y z + hit (innerE A Y) (X+Y) z

-- Only a diagonal pinch can make this local inequality strict.
lemma table : ∀ F : Finset (Fin 4), F.Nonempty →
    let k := (if 0 ∈ F then 1 else 0) + (if 1 ∈ F then 1 else 0) +
      (if 2 ∈ F then 1 else 0) + (if 3 ∈ F then 1 else 0)
    let e := (if 1 ∈ F ∧ 0 ∈ F then 1 else 0) + (if 2 ∈ F ∧ 3 ∈ F then 1 else 0) +
      (if 3 ∈ F ∧ 0 ∈ F then 1 else 0) + (if 2 ∈ F ∧ 1 ∈ F then 1 else 0)
    let r := if 4 ≤ F.card then 1 else 0
    1+e ≤ k+r ∧ (1+e = k+r → ∀ i ∈ F, i+2 ∈ F → i+1 ∈ F ∨ i+3 ∈ F) := by
  decide +kernel


def Rval (A : Finset Cell) (z : Cell) : ℕ := if 4 ≤ (faces A z).card then 1 else 0
lemma vertex {A : Finset Cell} {z : Cell} (hz : z ∈ corners A) :
    1+M A z ≤ N A z + Rval A z ∧ (1+M A z = N A z + Rval A z →
    ∀ i ∈ faces A z, i+2 ∈ faces A z → i+1 ∈ faces A z ∨ i+3 ∈ faces A z) := by
  have hn : (faces A z).Nonempty := by
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hz
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact ⟨i,mem_filter.mpr ⟨hi,by rw [← he,add_sub_cancel_right]; exact hp⟩⟩
  have tm (i) : i ∈ faces A z ↔ z - off i ∈ A := by simp [faces]
  simpa only [M,N,Rval,hit,innerE,mem_filter,tm,show off 0 = 0 by decide,
    show off 1 = X by decide,show off 2 = X+Y by decide,show off 3 = Y by decide,
    sub_zero,sub_add_cancel,show z-(X+Y)+X = z-Y by abel,
    show z-(X+Y)+Y = z-X by abel] using table (faces A z) hn

lemma totalN (A : Finset Cell) : ∑ z ∈ corners A, N A z = 4*A.card := by
  have h (i) := hit_sum (A := A) (V := corners A) (off i) (fun _ hp => corner hp i)
  have h0 := h 0
  rw [show off 0 = 0 by decide] at h0
  simp only [N,sum_add_distrib]
  rw [h0,show ∑ z ∈ corners A, hit A X z = A.card from h 1,
    show ∑ z ∈ corners A, hit A (X+Y) z = A.card from h 2,
    show ∑ z ∈ corners A, hit A Y z = A.card from h 3]
  omega

lemma totalM (A : Finset Cell) : ∑ z ∈ corners A, M A z =
    2*((innerE A X).card + (innerE A Y).card) := by
  have h (d i) := hit_sum (A := innerE A d) (V := corners A) (off i)
    (fun _ hp => corner (mem_filter.mp hp).1 i)
  simp only [M,sum_add_distrib]
  rw [show ∑ z ∈ corners A, hit (innerE A X) X z = _ from h X 1,
    show ∑ z ∈ corners A, hit (innerE A X) (X+Y) z = _ from h X 2,
    show ∑ z ∈ corners A, hit (innerE A Y) Y z = _ from h Y 3,
    show ∑ z ∈ corners A, hit (innerE A Y) (X+Y) z = _ from h Y 2]
  omega

lemma filled (A : Finset Cell) (p : Cell) (hp : p ∈ dense A) :
    p ∈ A ∧ p-X ∈ A ∧ p-Y ∈ A ∧ p-X-Y ∈ A := by
  have eq : faces A p = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simpa using (mem_filter.mp hp).2)
  have h (i : Fin 4) : p - off i ∈ A :=
    (mem_filter.mp (show i ∈ faces A p by rw [eq]; exact mem_univ _)).2
  refine ⟨?_,h 1,h 3,?_⟩
  · simpa only [show off 0 = 0 by decide,sub_zero] using h 0
  · rw [sub_sub]
    exact h 2


lemma result (A : Finset Cell) (hn : A.Nonempty) (hc : edgeConnected A)
    (ht : IsConnected (shape A)ᶜ) :
    (corners A).card + (dense A).card = 2*A.card+2 ∧
    ∀ z : Cell, ∀ i ∈ faces A z, i+2 ∈ faces A z → i+1 ∈ faces A z ∨ i+3 ∈ faces A z := by
  obtain ⟨a,ha⟩ := hn
  have va := (all_corners ha).1
  have hi := inside_bound A (dense A) (innerE A X) (innerE A Y) hc
    (fun _ hp h => mem_filter.mpr ⟨hp,h⟩) (fun _ hp h => mem_filter.mpr ⟨hp,h⟩) (filled A) ha
  have ho : (outerE A Y).card + (outerE A X).card ≤ ((corners A).erase a).card + A.card := by
    refine outside_bound A (corners A) _ _ ht ?_ ?_ (fun _ => outer_mem) (fun _ => outer_mem) va
    · intro p hp
      rcases outer_mem hp with h|h
      · exact ⟨(all_corners h).1,(all_corners h).2.1⟩
      · have d := all_corners h
        exact ⟨by simpa using d.2.2.1,by simpa only [show p-Y+X+Y = p+X by abel] using d.2.2.2⟩
    · intro p hp
      rcases outer_mem hp with h|h
      · exact ⟨(all_corners h).1,(all_corners h).2.2.1⟩
      · have d := all_corners h
        exact ⟨by simpa using d.2.1,by simpa using d.2.2.2⟩
  have h1 := card_erase_add_one ha
  have h2 := card_erase_add_one va
  have h3 := count_edges A X
  have h4 := count_edges A Y
  have le (z) (hz : z ∈ corners A) : 1 + M A z ≤ N A z + Rval A z := (vertex hz).1
  have l := sum_le_sum le
  have r : ∑ z ∈ corners A, Rval A z = (dense A).card := (card_filter _ _).symm
  have left : ∑ z ∈ corners A, (1+M A z) = (corners A).card +
      2*((innerE A X).card + (innerE A Y).card) := by simp [sum_add_distrib,totalM]
  have right : ∑ z ∈ corners A, (N A z + Rval A z) = 4*A.card + (dense A).card := by
    rw [sum_add_distrib,totalN,r]
  rw [left,right] at l
  refine ⟨by omega,?_⟩
  intro z i hi'
  have hz : z ∈ corners A := by
    simpa using corner (mem_filter.mp hi').2 i
  apply (vertex hz).2 _ i hi'
  apply (sum_eq_sum_iff_of_le le).mp _ z hz
  rw [left,right]
  omega

end
end PolyEuler

open PolyEuler
theorem OMA.solution : OMA.R_mse_253518_c2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro A hn hc ht
  exact result A hn hc ht

