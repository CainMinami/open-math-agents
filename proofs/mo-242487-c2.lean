import OMAStatements.S_mo_242487_c2

namespace OMA.S_mo_242487_c2
namespace RCA
variable {M : Type} [CommSemiring M] [LinearOrder M] (A : RCA M)

lemma changeB {P Q : M → Prop} (h : A.B P) (e : ∀ i, P i ↔ Q i) : A.B Q :=
  (show P = Q from funext fun i => propext (e i)) ▸ h

lemma leB {f g} (hf : A.E f) (hg : A.E g) : A.B (fun x => f x ≤ g x) :=
  A.changeB (A.neg (A.less hg hf)) fun _ => not_lt

lemma impB {P Q} (h : A.B P) (k : A.B Q) : A.B (fun x => P x → Q x) :=
  A.changeB (A.neg (A.conj h (A.neg k))) fun _ => by tauto

lemma compB {P} (h : A.B P) : A.S P := by
  have d := A.substB h (A.fstE A.varE)
  obtain ⟨X,hX,e⟩ := A.deltaComp d (A.neg d) (by simp [A.left])
  have eq : X = P := funext fun i => propext (by simpa [A.left] using e i)
  exact eq ▸ hX

lemma indB {P} (h : A.B P) (z : P 0) (s : ∀ i, P i → P (i+1)) : ∀ i, P i := by
  have d := A.substB h (A.fstE A.varE)
  have t := A.sigmaInd d ⟨0, by simpa [A.left] using z⟩ (by
    intro i hi
    refine ⟨0, ?_⟩
    rw [A.left]
    apply s
    simpa [A.left] using hi)
  simpa [A.left] using t

lemma minB {P} (h : A.B P) (ex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
  by_contra bad
  have d := A.neg (A.bounded (A.substB h (A.sndE A.varE)) A.varE)
  have b : A.B (fun i => ¬ ∃ j, j < i ∧ P j) := by simpa [A.right] using d
  have none := A.indB b (by
    rintro ⟨j,hj,_⟩
    exact (A.bot j).not_gt hj) (by
      intro i ih
      rintro ⟨j,hj,hp⟩
      have ji : j ≤ i := le_of_not_gt fun g => hj.not_ge ((A.disc _ _).mp g)
      exact bad ⟨j,hp,fun k hk pk => ih ⟨k,hk.trans_le ji,pk⟩⟩)
  obtain ⟨i,hi⟩ := ex
  exact none (i+1) ⟨i,A.grow i,hi⟩

lemma firstB {R} (h : A.B R) : A.B (FirstPair A R) := by
  have d := A.conj h (A.neg (A.bounded (A.substB h
    (A.pairE (A.fstE (A.fstE A.varE)) (A.sndE A.varE))) (A.sndE A.varE)))
  exact A.changeB d fun i => by simp [FirstPair,A.left,A.right]

lemma firstEx {R} (h : A.B R) {i} (hi : ∃ w, R (A.p i w)) :
    ∃ z, FirstPair A R z ∧ A.l z = i := by
  obtain ⟨w,hw,m⟩ := A.minB (A.substB h (A.pairE (A.constE i) A.varE)) hi
  refine ⟨A.p i w, ⟨hw,?_⟩, A.left _ _⟩
  rw [A.left,A.right]
  rintro ⟨k,hk,hp⟩
  exact m k hk hp

lemma firstInj {R x y} (hx : FirstPair A R x) (hy : FirstPair A R y)
    (e : A.l x = A.l y) : x = y := by
  rcases lt_trichotomy (A.r x) (A.r y) with g|g|g
  · exact False.elim (hy.2 ⟨_,g,by rw [← e,A.code]; exact hx.1⟩)
  · calc
      x = _ := (A.code x).symm
      _ = A.p (A.l y) (A.r y) := by rw [e,g]
      _ = y := A.code y
  · exact False.elim (hx.2 ⟨_,g,by rw [e,A.code]; exact hy.1⟩)

def rank (Y : M → Prop) (t : M) := A.count (fun z => Y (A.r z)) 0 t

lemma rankE {Y f} (h : A.B Y) (hf : A.E f) : A.E (fun x => A.rank Y (f x)) :=
  A.countE (A.substB h (A.sndE A.varE)) (A.constE 0) hf

lemma rankHit {Y} (h : A.B Y) {i} (hi : Y i) :
    A.rank Y (i+1) = A.rank Y i + 1 :=
  A.hit (A.substB h (A.sndE A.varE)) 0 i (by rwa [A.right])

lemma rankMiss {Y} (h : A.B Y) {i} (hi : ¬ Y i) :
    A.rank Y (i+1) = A.rank Y i :=
  A.miss (A.substB h (A.sndE A.varE)) 0 i (by rwa [A.right])

lemma rankLt {Y} (h : A.B Y) {i j} (hi : Y i) (ij : i < j) :
    A.rank Y i < A.rank Y j := by
  have b := A.impB (A.less (A.constE i) A.varE)
    (A.less (A.constE (A.rank Y i)) (A.rankE h A.varE))
  refine A.indB b (fun g => False.elim ((A.bot i).not_gt g)) ?_ j ij
  intro k ih g
  rcases lt_or_eq_of_le (le_of_not_gt (fun t : k < i => g.not_ge ((A.disc _ _).mp t))) with t|t
  · by_cases hk : Y k
    · rw [A.rankHit h hk]
      exact (ih t).trans (A.grow _)
    · rw [A.rankMiss h hk]; exact ih t
  · subst k
    rw [A.rankHit h hi]
    exact A.grow _

lemma reach {Y} (h : A.B Y) (u : ∀ a, ∃ z, a ≤ z ∧ Y z)
    (a : M) : ∃ z, Y z ∧ A.rank Y z = A.rank Y a := by
  obtain ⟨z,⟨az,yz⟩,m⟩ := A.minB (A.conj (A.leB (A.constE a) A.varE) h) (u a)
  refine ⟨z,yz,?_⟩
  have b := A.impB (A.conj (A.leB (A.constE a) A.varE) (A.leB A.varE (A.constE z)))
    (A.equal (A.rankE h A.varE) (A.constE (A.rank Y a)))
  refine A.indB b (fun g => congrArg (A.rank Y) (le_antisymm (A.bot a) g.1)) ?_ z ⟨az,le_rfl⟩
  intro i ih g
  rcases lt_or_eq_of_le g.1 with t|t
  · have ai : a ≤ i := le_of_not_gt fun w => t.not_ge ((A.disc _ _).mp w)
    have iz := (A.disc _ _).mpr g.2
    rw [A.rankMiss h (fun yi => m i iz ⟨ai,yi⟩)]
    exact ih ⟨ai,iz.le⟩
  · exact congrArg (A.rank Y) t.symm

lemma ranks {Y} (h : A.B Y) (u : ∀ a, ∃ z, a ≤ z ∧ Y z) :
    ∀ k, ∃! z, Y z ∧ A.rank Y z = k := by
  have d := A.conj (A.substB h (A.sndE A.varE))
    (A.equal (A.rankE h (A.sndE A.varE)) (A.fstE A.varE))
  have b : A.B (fun x => Y (A.r x) ∧ A.rank Y (A.r x) = A.l x) := d
  have all : ∀ k, ∃ z, Y z ∧ A.rank Y z = k := by
    have t := A.sigmaInd b (by
      simp only [A.left,A.right]
      have e : A.rank Y 0 = 0 := A.start (A.substB h (A.sndE A.varE)) 0
      exact e ▸ A.reach h u 0) (by
        simp only [A.left,A.right]
        rintro k ⟨i,yi,ei⟩
        have t := A.reach h u (i+1)
        rwa [A.rankHit h yi,ei] at t)
    simpa only [A.left,A.right] using t
  intro k
  obtain ⟨i,yi,ei⟩ := all k
  refine ⟨i,⟨yi,ei⟩,?_⟩
  rintro j ⟨yj,ej⟩
  rcases lt_trichotomy j i with g|g|g
  · exact False.elim ((A.rankLt h yj g).ne (ej.trans ei.symm))
  · exact g
  · exact False.elim ((A.rankLt h yi g).ne (ei.trans ej.symm))

lemma enumerate {R} (h : A.B R)
    (u : ∀ a, ∃ z, a ≤ z ∧ FirstPair A R z) : ∃ G, Enumeration A R G := by
  let Y := FirstPair A R
  have b : A.B Y := A.firstB h
  have tot := A.ranks b u
  have core := A.conj (A.substB b (A.sndE A.varE))
    (A.equal (A.rankE b (A.sndE A.varE)) (A.fstE (A.fstE A.varE)))
  have test := A.equal (A.fstE (A.sndE A.varE)) (A.sndE (A.fstE A.varE))
  obtain ⟨G,sG,e⟩ := A.deltaComp (A.conj core test) (A.conj core (A.neg test)) (by
    intro x
    simp only [A.left,A.right]
    constructor
    · rintro ⟨i,hi,ei⟩ ⟨j,hj,ej⟩
      exact ej (by rw [(tot (A.l x)).unique hj hi,ei])
    · intro no
      obtain ⟨i,hi,_⟩ := tot (A.l x)
      exact ⟨i,hi,Classical.byContradiction fun ne => no ⟨i,hi,ne⟩⟩)
  have graph (k i) : G (A.p k i) ↔ ∃ z, (Y z ∧ A.rank Y z = k) ∧ A.l z = i := by
    simpa only [A.left,A.right] using e (A.p k i)
  refine ⟨G,sG,?_,?_,?_⟩
  · intro k
    obtain ⟨i,hi,_⟩ := tot k
    refine ⟨A.l i,(graph _ _).mpr ⟨i,hi,rfl⟩,?_⟩
    intro j hj
    obtain ⟨z,hz,ez⟩ := (graph _ _).mp hj
    rw [← ez,(tot k).unique hz hi]
  · intro m n i hm hn
    obtain ⟨x,⟨hx,ex⟩,lx⟩ := (graph _ _).mp hm
    obtain ⟨y,⟨hy,ey⟩,ly⟩ := (graph _ _).mp hn
    rw [← ex,← ey,A.firstInj hx hy (lx.trans ly.symm)]
  · intro i
    constructor
    · intro hi
      obtain ⟨z,hz,ez⟩ := A.firstEx h hi
      exact ⟨_,(graph _ _).mpr ⟨z,⟨hz,rfl⟩,ez⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨z,⟨hz,_⟩,ez⟩ := (graph _ _).mp hk
      exact ⟨A.r z,by rw [← ez,A.code]; exact hz.1⟩

lemma dichotomy {R} (h : A.B R) :
    (∃ b, (∀ z, FirstPair A R z → z < b) ∧
      ∃ X, A.S X ∧ (∀ i, X i → i < b) ∧
        ∀ i, (X i ↔ ∃ w, R (A.p i w)) ∧ (X i ↔ ∃ w, w < b ∧ R (A.p i w))) ∨
     (∃ G, Enumeration A R G) := by
  by_cases fin : ∃ b, ∀ z, FirstPair A R z → z < b
  · obtain ⟨b,hb⟩ := fin
    left
    refine ⟨b,hb,_,A.compB (A.bounded h (A.constE b)),?_,?_⟩
    · rintro i ⟨w,_,hw⟩
      obtain ⟨z,hz,ez⟩ := A.firstEx h (i := i) ⟨w,hw⟩
      rw [← ez]
      exact (A.lb z).trans_lt (hb z hz)
    · intro i
      refine ⟨⟨?_,?_⟩,Iff.rfl⟩
      · rintro ⟨w,_,hw⟩
        exact ⟨w,hw⟩
      · intro hi
        obtain ⟨z,hz,ez⟩ := A.firstEx h hi
        exact ⟨A.r z,(A.rb z).trans_lt (hb z hz),by rw [← ez,A.code]; exact hz.1⟩
  · right
    apply A.enumerate h
    intro a
    by_contra no
    exact fin ⟨a,fun z hz => lt_of_not_ge fun g => no ⟨z,g,hz⟩⟩

/- Count indices with witnesses below a given stage. -/
def seen (R : M → Prop) (x : M) := ∃ w, w < A.l x ∧ R (A.p (A.r x) w)

lemma seenB {R} (h : A.B R) : A.B (A.seen R) :=
  A.changeB (A.bounded (A.substB h (A.pairE (A.sndE (A.fstE A.varE))
    (A.sndE A.varE))) (A.fstE A.varE)) fun _ => by simp [seen,A.left,A.right]

lemma cap {P} (h : A.B P) (a : M) : ∀ n, A.count P a n ≤ n := by
  refine A.indB (A.leB (A.countE h (A.constE a) A.varE) A.varE)
    (A.start h a).le ?_
  intro i ih
  by_cases g : P (A.p a i)
  · rw [A.hit h a i g]
    exact A.mono ih
  · rw [A.miss h a i g]
    exact ih.trans (A.grow i).le

lemma increase {P} (h : A.B P) {a b i : M}
    (inc : ∀ j, P (A.p a j) → P (A.p b j))
    (old : ¬ P (A.p a i)) (new : P (A.p b i)) :
    ∀ n, i < n → A.count P a n < A.count P b n := by
  have ca := A.countE h (A.constE a) A.varE
  have cb := A.countE h (A.constE b) A.varE
  have d := A.conj (A.leB ca cb)
    (A.impB (A.less (A.constE i) A.varE) (A.less ca cb))
  suffices t : ∀ n, A.count P a n ≤ A.count P b n ∧
      (i < n → A.count P a n < A.count P b n) from fun n => (t n).2
  refine A.indB d ⟨by rw [A.start h a,A.start h b],fun g => False.elim ((A.bot i).not_gt g)⟩ ?_
  rintro j ⟨le,lt⟩
  have prev (g : i < j+1) (ne : i ≠ j) :=
    lt (lt_of_le_of_ne (le_of_not_gt fun t : j < i => g.not_ge ((A.disc _ _).mp t)) ne)
  by_cases ha : P (A.p a j)
  · rw [A.hit h a j ha,A.hit h b j (inc j ha)]
    exact ⟨A.mono le,fun g => A.addLt (prev g (by rintro rfl; contradiction)) 1⟩
  · rw [A.miss h a j ha]
    by_cases hb : P (A.p b j)
    · rw [A.hit h b j hb]
      exact ⟨le.trans (A.grow _).le,fun _ => le.trans_lt (A.grow _)⟩
    · rw [A.miss h b j hb]
      exact ⟨le,fun g => prev g (by rintro rfl; contradiction)⟩

lemma boundStage {R} (h : A.B R) (n : M) :
    ∃ a, ∀ i, i < n → (∃ w, R (A.p i w)) → A.seen R (A.p a i) := by
  by_contra bad
  push Not at bad
  have d := A.seenB h
  have step (a : M) : ∃ b, A.count (A.seen R) a n < A.count (A.seen R) b n := by
    obtain ⟨i,hi,⟨w,hw⟩,old⟩ := bad a
    let b := max a (w+1)
    refine ⟨b,A.increase d ?_ old ?_ n hi⟩
    · intro j
      simp only [seen,A.left,A.right]
      rintro ⟨v,hv,pv⟩
      exact ⟨v,hv.trans_le (le_max_left _ _),pv⟩
    · simp only [seen,A.left,A.right]
      exact ⟨w,(A.grow w).trans_le (le_max_right _ _),hw⟩
  have test := A.leB (A.fstE A.varE) (A.countE d (A.sndE A.varE) (A.constE n))
  have t := A.sigmaInd test (by
    simp only [A.left,A.right]
    exact ⟨0,A.bot _⟩) (by
      simp only [A.left,A.right]
      rintro k ⟨a,ha⟩
      obtain ⟨b,hb⟩ := step a
      exact ⟨b,(A.disc _ _).mp (ha.trans_lt hb)⟩) (n+1)
  simp only [A.left,A.right] at t
  obtain ⟨a,ha⟩ := t
  exact (A.grow n).not_ge (ha.trans (A.cap d a n))

lemma restricted {R} (h : A.B R) (n : M) :
    ∃ X, A.S X ∧ ∀ i, X i ↔ i < n ∧ ∃ w, R (A.p i w) := by
  obtain ⟨a,ha⟩ := A.boundStage h n
  refine ⟨_,A.compB (A.conj (A.less A.varE (A.constE n)) (A.bounded h (A.constE a))),?_⟩
  intro i
  constructor
  · rintro ⟨hi,w,_,hw⟩
    exact ⟨hi,w,hw⟩
  · rintro ⟨hi,ex⟩
    exact ⟨hi,by simpa only [seen,A.left,A.right] using ha i hi ex⟩

end RCA
end OMA.S_mo_242487_c2

theorem OMA.solution : type_of% @OMA.S_mo_242487_c2.main := by
  intro M _ _ A R h
  exact ⟨A.compB (A.firstB h),A.dichotomy h,A.restricted h⟩
