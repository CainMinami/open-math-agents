import OMAStatements.S_mo_360524_c2

namespace OMA.S_mo_360524_c2
noncomputable section

private theorem box (f : SeqQ) (e : ℚ) (he : 0 < e) :
    ∃ a b, rat a < f ∧ f < rat b ∧ b - a < e := by
  obtain ⟨i, hi⟩ := f.2 (e/8) (by positivity)
  refine ⟨f i - e/4, f i + e/4, ⟨e/8, by positivity, i, ?_⟩,
    ⟨e/8, by positivity, i, ?_⟩, by linarith⟩
  · intro j hj
    change e/8 ≤ f j - (f i - e/4)
    linarith [(abs_lt.mp (hi j hj)).1]
  · intro j hj
    change e/8 ≤ f i + e/4 - f j
    linarith [(abs_lt.mp (hi j hj)).2]

private theorem betweenQ {f g : SeqQ} (h : f < g) :
    ∃ a, f < rat a ∧ rat a < g := by
  obtain ⟨e, he, i, hi⟩ := h
  obtain ⟨a,b,ha,hb,hab⟩ := box f e he
  obtain ⟨d,hd,k,hk⟩ := ha
  refine ⟨b,hb,d,hd,max i k,?_⟩
  intro j hj
  have h1 : e ≤ g j - f j := hi j (le_of_max_le_left hj)
  have h2 : d ≤ f j - a := hk j (le_of_max_le_right hj)
  change d ≤ g j - b
  linarith

private def cut (f : SeqQ) : Cut where
  L a := rat a < f
  R b := f < rat b
  sep _ _ h k := CauSeq.const_lt.mp (lt_trans h k)
  left _ := ⟨fun h => by
    obtain ⟨b,hb,hf⟩ := betweenQ h
    exact ⟨b,CauSeq.const_lt.mp hb,hf⟩,
    fun ⟨_,h,k⟩ => lt_trans (CauSeq.const_lt.mpr h) k⟩
  right _ := ⟨fun h => by
    obtain ⟨b,hf,hb⟩ := betweenQ h
    exact ⟨b,CauSeq.const_lt.mp hb,hf⟩,
    fun ⟨_,h,k⟩ => lt_trans k (CauSeq.const_lt.mpr h)⟩
  tight := box f

private theorem approxCut (x : Cut) : ∃ f, Reads x f := by
  have ht (n : ℕ) := x.tight (1 / ((n : ℚ) + 1)) (by positivity)
  choose a b ha hb hw using ht
  have small (e : ℚ) (he : 0 < e) : ∃ i, ∀ j ≥ i, b j - a j < e := by
    obtain ⟨i,hi⟩ := exists_nat_gt (1/e)
    refine ⟨i, fun j hj => (hw j).trans ((div_lt_iff₀ (by positivity : 0 < (j:ℚ)+1)).mpr ?_)⟩
    have h : 1/e < (j:ℚ)+1 := by
      have hij : (i:ℚ) ≤ j := by exact_mod_cast hj
      linarith
    linarith [(div_lt_iff₀ he).mp h]
  have sep (i j : ℕ) := x.sep _ _ (ha i) (hb j)
  have ca : IsCauSeq abs a := by
    intro e he
    obtain ⟨i,hi⟩ := small e he
    refine ⟨i, fun j hj => abs_lt.mpr ?_⟩
    constructor <;> linarith [sep i j,sep j i,hi i le_rfl,hi j hj]
  refine ⟨⟨a,ca⟩,?_,?_⟩
  · intro q
    constructor
    · intro h
      obtain ⟨r,hr,hx⟩ := (x.left q).mp h
      obtain ⟨i,hi⟩ := small ((r-q)/2) (by linarith)
      refine ⟨(r-q)/2,by linarith,i,fun j hj => ?_⟩
      change (r-q)/2 ≤ a j - q
      linarith [hi j hj,x.sep _ _ hx (hb j)]
    · rintro ⟨e,he,i,hi⟩
      have h : e ≤ a i - q := hi i le_rfl
      exact (x.left q).mpr ⟨a i,by linarith,ha i⟩
  · intro q
    constructor
    · intro h
      obtain ⟨r,hr,hx⟩ := (x.right q).mp h
      refine ⟨q-r,by linarith,0,fun j _ => ?_⟩
      change q-r ≤ q - a j
      linarith [x.sep _ _ (ha j) hx]
    · rintro ⟨e,he,i,hi⟩
      obtain ⟨k,hk⟩ := small e he
      have h : e ≤ q - a (max i k) := hi _ (le_max_left i k)
      exact (x.right q).mpr ⟨b (max i k),by linarith [hk _ (le_max_right i k)],hb _⟩

private theorem extCut {x y : Cut} (hl : ∀ a, x.L a ↔ y.L a)
    (hr : ∀ a, x.R a ↔ y.R a) : x = y := by
  have l := funext fun a => propext (hl a)
  have r := funext fun a => propext (hr a)
  cases x
  cases y
  congr

private def rep (x : Cut) := (approxCut x).choose
private theorem reads (x : Cut) : Reads x (rep x) := (approxCut x).choose_spec

private theorem uniq {x : Cut} {f g : SeqQ} (hf : Reads x f) (hg : Reads x g) : f ≈ g := by
  rcases CauSeq.lt_total f g with h|h|h
  · obtain ⟨q,hq,k⟩ := betweenQ h
    exact (lt_irrefl q (x.sep q q ((hg.1 q).mpr k) ((hf.2 q).mpr hq))).elim
  · exact h
  · obtain ⟨q,hq,k⟩ := betweenQ h
    exact (lt_irrefl q (x.sep q q ((hf.1 q).mpr k) ((hg.2 q).mpr hq))).elim

private theorem transfer {f g : SeqQ} (h : f ≈ g) : Reads (cut f) g :=
  ⟨fun _ => ⟨fun k => CauSeq.lt_of_lt_of_eq k h,
    fun k => CauSeq.lt_of_lt_of_eq k (Setoid.symm h)⟩,
   fun _ => ⟨fun k => CauSeq.lt_of_eq_of_lt (Setoid.symm h) k,
    fun k => CauSeq.lt_of_eq_of_lt h k⟩⟩

private def optQ (f g : SeqQ) (a b : ℚ) := rat a * g + rat b * f - rat a * rat b

private theorem near (f : SeqQ) (e : ℚ) (he : 0 < e) :
    ∃ a b, rat a < f ∧ f < rat b ∧ ∃ i, ∀ j ≥ i,
      |f j - a| < e ∧ |f j - b| < e := by
  obtain ⟨a,b,ha,hb,w⟩ := box f e he
  refine ⟨a,b,ha,hb,?_⟩
  obtain ⟨u,hu,i,hi⟩ := ha
  obtain ⟨v,hv,k,hk⟩ := hb
  refine ⟨max i k,fun j hj => ?_⟩
  have l : u ≤ f j - a := hi j (le_of_max_le_left hj)
  have r : v ≤ b - f j := hk j (le_of_max_le_right hj)
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith

private theorem closeOpt (f g : SeqQ) (e : ℚ) (he : 0 < e) :
    ∃ a b c, rat a < f ∧ rat b < g ∧ g < rat c ∧ ∃ i, ∀ j ≥ i,
      |(f*g) j - optQ f g a b j| < e ∧ |(f*g) j - optQ f g a c j| < e := by
  let d := min e 1
  have hd : 0 < d := lt_min he zero_lt_one
  obtain ⟨a,_,ha,_,i,hi⟩ := near f d hd
  obtain ⟨b,c,hb,hc,k,hk⟩ := near g d hd
  refine ⟨a,b,c,ha,hb,hc,max i k,fun j hj => ?_⟩
  have h (t : ℚ) (ht : |g j - t| < d) : |(f*g) j - optQ f g a t j| < e := by
    change |f j * g j - (a * g j + t * f j - a*t)| < e
    rw [show f j * g j - (a * g j + t * f j - a*t) = (f j - a)*(g j - t) by ring, abs_mul]
    have h1 := (hi j (le_of_max_le_left hj)).1.trans_le (min_le_left e 1)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ht.le.trans (min_le_right e 1))
      (abs_nonneg _)) (by simpa using h1)
  exact ⟨h b (hk j (le_of_max_le_right hj)).1, h c (hk j (le_of_max_le_right hj)).2⟩

private theorem sections (f g : SeqQ) (q : ℚ) :
    (rat q < f*g ↔ ∃ a b, ((rat a < f ∧ rat b < g) ∨ (f < rat a ∧ g < rat b)) ∧
      rat q < optQ f g a b) ∧
    (f*g < rat q ↔ ∃ a b, ((rat a < f ∧ g < rat b) ∨ (f < rat a ∧ rat b < g)) ∧
      optQ f g a b < rat q) := by
  constructor
  · constructor
    · rintro ⟨e,he,i,hi⟩
      obtain ⟨a,b,c,ha,hb,_,k,hk⟩ := closeOpt f g (e/2) (by positivity)
      refine ⟨a,b,Or.inl ⟨ha,hb⟩,e/2,by positivity,max i k,fun j hj => ?_⟩
      have h : e ≤ (f*g) j - q := hi j (le_of_max_le_left hj)
      change e/2 ≤ optQ f g a b j - q
      linarith [(abs_lt.mp (hk j (le_of_max_le_right hj)).1).2]
    · rintro ⟨a,b,h,hq⟩
      apply lt_trans hq
      change CauSeq.Pos (f*g - optQ f g a b)
      unfold optQ
      rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
      · convert CauSeq.mul_pos ha hb using 1
        ring
      · convert CauSeq.mul_pos ha hb using 1
        ring
  · constructor
    · rintro ⟨e,he,i,hi⟩
      obtain ⟨a,b,c,ha,_,hc,k,hk⟩ := closeOpt f g (e/2) (by positivity)
      refine ⟨a,c,Or.inl ⟨ha,hc⟩,e/2,by positivity,max i k,fun j hj => ?_⟩
      have h : e ≤ q - (f*g) j := hi j (le_of_max_le_left hj)
      change e/2 ≤ q - optQ f g a c j
      linarith [(abs_lt.mp (hk j (le_of_max_le_right hj)).2).1]
    · rintro ⟨a,b,h,hq⟩
      refine lt_trans ?_ hq
      change CauSeq.Pos (optQ f g a b - f*g)
      unfold optQ
      rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
      · convert CauSeq.mul_pos ha hb using 1
        ring
      · convert CauSeq.mul_pos ha hb using 1
        ring

private theorem selfRead (f : SeqQ) : Reads (cut f) f :=
  ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩

private theorem same {x y : Cut} {f : SeqQ} (hx : Reads x f) (hy : Reads y f) : x = y :=
  extCut (fun a => (hx.1 a).trans (hy.1 a).symm) (fun a => (hx.2 a).trans (hy.2 a).symm)

private def emb (a : ℚ) := cut (rat a)
private def sc (a : ℚ) (x : Cut) := cut (rat a * rep x)
private def plus (x y : Cut) := cut (rep x + rep y)
private def minus (x y : Cut) := cut (rep x - rep y)
private def prodCut (x y : Cut) := cut (rep x * rep y)

private theorem scRead (a : ℚ) {x : Cut} {f : SeqQ} (h : Reads x f) :
    Reads (sc a x) (rat a * f) :=
  transfer (CauSeq.mul_equiv_mul (Setoid.refl _) (uniq (reads x) h))

private theorem sums {x y : Cut} {f g : SeqQ} (h : Reads x f) (k : Reads y g) :
    Reads (plus x y) (f + g) ∧ Reads (minus x y) (f - g) :=
  ⟨transfer (CauSeq.add_equiv_add (uniq (reads x) h) (uniq (reads y) k)),
   transfer (CauSeq.sub_equiv_sub (uniq (reads x) h) (uniq (reads y) k))⟩

private theorem prodRead {x y : Cut} {f g : SeqQ} (h : Reads x f) (k : Reads y g) :
    Reads (prodCut x y) (f * g) :=
  transfer (CauSeq.mul_equiv_mul (uniq (reads x) h) (uniq (reads y) k))

private theorem options (x y : Cut) : Represents sc plus minus emb x y (prodCut x y) := by
  have ho (a b : ℚ) :
      Reads (minus (plus (sc a y) (sc b x)) (emb (a*b))) (optQ (rep x) (rep y) a b) :=
    (sums (sums (scRead a (reads y)) (scRead b (reads x))).1 (selfRead (rat (a*b)))).2
  intro q
  simp only [(reads x).1, (reads x).2, (reads y).1, (reads y).2,
    fun a b => (ho a b).1 q, fun a b => (ho a b).2 q]
  exact sections (rep x) (rep y) q

end
end OMA.S_mo_360524_c2

open OMA.S_mo_360524_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_360524_c2.main := by
  refine ⟨approxCut, emb, sc, plus, minus, prodCut, fun a => selfRead (rat a),
    fun a _ _ h => scRead a h, fun _ _ _ _ h k => sums h k, ?_, ?_, ?_⟩
  · intro x y z
    constructor
    · intro h
      exact extCut (fun q => (h q).1.trans (options x y q).1.symm)
        (fun q => (h q).2.trans (options x y q).2.symm)
    · rintro rfl
      exact options x y
  · intro a x
    exact same (prodRead (selfRead (rat a)) (reads x)) (scRead a (reads x))
  · intro x y z
    have h := prodRead (prodRead (reads x) (reads y)) (reads z)
    rw [mul_assoc] at h
    exact same h (prodRead (reads x) (prodRead (reads y) (reads z)))
