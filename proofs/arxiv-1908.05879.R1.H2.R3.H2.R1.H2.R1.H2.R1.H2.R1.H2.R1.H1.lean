import OMAReductions.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.Push
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V} {c b a x y z : V} {k : ℕ}
namespace F2
variable {A R U : Finset V} {q : ℕ × ℕ}
def ED (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
    W.val.map (G.dist x) = W.val.map (G.dist y) → x = y

def Good (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  (c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S) ∧
  (∀ x ∈ S, G.dist c x ≤ k+1) ∧ W ⊆ S ∧ ED G S c W ∧
  ∀ U ⊆ S, ED G S c U → (∀ x, k ≤ G.dist c x → (x ∈ U ↔ x ∈ W)) → W.card ≤ U.card

noncomputable def label (G : SimpleGraph V) (c : V) (k : ℕ) (W : Finset V) (b : V) : ℕ × ℕ :=
  let row := (W.filter fun v => G.dist b v + 1 = G.dist c v).val.map (G.dist c)
  (row.count (k+1), row.count k)

def block (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V)
    (q : ℕ × ℕ) (x : V) : Prop :=
  x = c ∨ ∃ b ∈ S, G.Adj c b ∧ G.dist b x + 1 = G.dist c x ∧ label G c k W b = q

noncomputable def zone (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V)
    (q : ℕ × ℕ) : Finset V := by
  classical
  exact S.filter (block G S c k W q)

noncomputable def score (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Finset V :=
  (S \ W).filter fun x => 0 < G.dist c x ∧ G.dist c x < k

def Claim (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (c : V) (k : ℕ) (W : Finset V), 2 ≤ k → Good G S c k W →
    ∀ q : ℕ × ℕ, 0 < q.1 → (∀ a ∈ S, G.Adj c a → label G c k W a = q) →
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj c a ∧ G.Adj c b) →
    2*k ≤ (score G S c k W).card + 3

def Through (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∀ (S : Finset V) (c : V) (k : ℕ) (W : Finset V), k ≤ K → 2 ≤ k → Good G S c k W →
    ∀ q : ℕ × ℕ, 0 < q.1 → (∀ a ∈ S, G.Adj c a → label G c k W a = q) →
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj c a ∧ G.Adj c b) →
    2*k ≤ (score G S c k W).card + 3

omit [DecidableEq V] in
lemma pos : 0 < (label G c k W b).1 ↔
    ∃ z ∈ W, G.dist b z + 1 = G.dist c z ∧ G.dist c z = k+1 := by
  simp only [label,Multiset.count_pos,Multiset.mem_map]
  grind

omit [DecidableEq V] in
lemma fixed (e : ∀ x, k ≤ G.dist c x → (x ∈ U ↔ x ∈ W)) :
    label G c k U b = label G c k W b := by
  have count (i : ℕ) (ki : k ≤ i) :
      ((U.filter fun v => G.dist b v + 1 = G.dist c v).val.map (G.dist c)).count i =
      ((W.filter fun v => G.dist b v + 1 = G.dist c v).val.map (G.dist c)).count i := by
    simp only [Multiset.count_map, ← Finset.filter_val]
    simp only [← Finset.card_def]
    congr 1
    ext x
    simp only [mem_filter]
    by_cases h : G.dist c x = i
    · rw [e x (by omega)]
    · simp [Ne.symm h]
  exact Prod.ext (count (k+1) (by omega)) (count k le_rfl)

lemma in_zone (T : G.IsTree) (eb : G.Adj c b) (mb : b ∈ S)
    (mx : x ∈ S) (dx : G.dist b x + 1 = G.dist c x) :
    x ∈ zone G S c k W q ↔ label G c k W b = q := by
  classical
  rw [zone,mem_filter]
  refine ⟨?_,fun eq => ⟨mx,Or.inr ⟨b,mb,eb,dx,eq⟩⟩⟩
  rintro ⟨_, rfl|⟨a,_,ea,da,ha⟩⟩
  · simp at dx
  by_cases he : b = a
  · exact he.symm ▸ ha
  have := other_branch_in_side T eb ea he da
  omega

lemma zone_far (T : G.IsTree)
    (mx : x ∈ zone G S c k W q) (my : y ∈ S) (ny : y ∉ zone G S c k W q) :
    G.dist x y = G.dist c x + G.dist c y := by
  classical
  obtain ⟨_,rfl|⟨b,mb,eb,db,hb⟩⟩ := mem_filter.mp mx
  · simp
  rcases dirs T eb y with d|d
  · rw [across T eb.symm db d]
    omega
  exact False.elim (ny ((in_zone T eb mb my d).mpr hb))

omit [DecidableEq V] in
lemma subzone : zone G S c k W q ⊆ S := by classical exact filter_subset _ _

lemma by_cross (T : G.IsTree) (H : Good G S c k W)
    (sw : R ⊆ S) (same : ∀ x, k ≤ G.dist c x → (x ∈ R ↔ x ∈ W))
    (mx : x ∈ zone G S c k W q) (my : y ∈ S)
    (eq : G.dist c x = G.dist c y) (rows : R.val.map (G.dist x) = R.val.map (G.dist y)) :
    y ∈ zone G S c k W q := by
  classical
  obtain ⟨_,rfl|⟨b,_,eb,dx,hb⟩⟩ := mem_filter.mp mx
  · have h := T.connected.dist_eq_zero_iff.mp (eq.symm.trans (by simp))
    exact mem_filter.mpr ⟨my,Or.inl h.symm⟩
  obtain ⟨a,ma,ea,dy⟩ := launch T H.1 my (by omega)
  apply (in_zone T ea ma my dy).mpr
  rw [← hb, ← fixed (b:=b) same, ← fixed (b:=a) same]
  have E := descentBin T ea eb dy dx (k:=k) (fun _ m => H.2.1 _ (sw m)) eq.symm rows.symm
  exact Prod.ext (E (k+1) (by omega)) (E k le_rfl)

lemma optimal_zone (T : G.IsTree) (H : Good G S c k W) :
    Good G (zone G S c k W q) c k (W ∩ zone G S c k W q) := by
  classical
  let A := zone G S c k W q
  have sa : A ⊆ S := subzone
  have ca : c ∈ A := mem_filter.mpr ⟨H.1.1,Or.inl rfl⟩
  have far : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → G.dist x y = G.dist c x + G.dist c y :=
    fun _ m _ n i => zone_far T m n i
  have sw := H.2.2.1
  refine ⟨forestGround T H.1 sa ca far,fun x m => H.2.1 x (sa m),inter_subset_right,
    forestRestrict sa sw H.2.2.2.1 far,?_⟩
  intro U su ed e
  let D := W \ A
  let R := U ∪ D
  have wd : W = (W ∩ A) ∪ D := by ext v; simp [D]; tauto
  have ad : Disjoint A D := disjoint_left.mpr fun _ ma md => (mem_sdiff.mp md).2 ma
  have wr : W.val = (W ∩ A).val + D.val := by
    change W.val = ((W ∩ A).disjUnion D (ad.mono_left inter_subset_right)).val
    rw [disjUnion_eq_union,← wd]
  have rr : R.val = U.val + D.val := by
    change (U ∪ D).val = (U.disjUnion D (ad.mono_left su)).val
    rw [disjUnion_eq_union]
  have rs : R ⊆ S := union_subset (su.trans sa) (sdiff_subset.trans sw)
  have same : ∀ x, k ≤ G.dist c x → (x ∈ R ↔ x ∈ W) := by
    intro x hx
    rw [mem_union,e x hx]
    exact (mem_union.symm.trans (by rw [← wd]))
  have E : ED G S c R := by
    intro x mx y my eq rows
    by_cases xa : x ∈ A
    · have ya := by_cross T H rs same xa my eq rows
      apply ed x xa y ya eq
      rw [rr,Multiset.map_add,Multiset.map_add,forestMap (A:=A) (B:=D) (fun a ma b mb => far a ma b (sw (mem_sdiff.mp mb).1) (mem_sdiff.mp mb).2) (Subset.rfl : D ⊆ D) xa ya eq] at rows
      exact add_right_cancel rows
    have na : y ∉ A := fun m => xa (by_cross T H rs same m mx eq.symm rows.symm)
    have fl : ∀ a ∈ S \ A, ∀ b ∈ A, G.dist a b = G.dist c a + G.dist c b := by
      intro a ma b mb
      rw [SimpleGraph.dist_comm (u:=a),far b mb a (mem_sdiff.mp ma).1 (mem_sdiff.mp ma).2,add_comm]
    have ru := forestMap fl su (mem_sdiff.mpr ⟨mx,xa⟩) (mem_sdiff.mpr ⟨my,na⟩) eq
    have rw' := forestMap fl (inter_subset_right (s₁:=W))
      (mem_sdiff.mpr ⟨mx,xa⟩) (mem_sdiff.mpr ⟨my,na⟩) eq
    rw [rr,Multiset.map_add,Multiset.map_add,ru] at rows
    apply H.2.2.2.1 x mx y my eq
    rw [wr,Multiset.map_add,Multiset.map_add,rw',add_left_cancel rows]
  have le := H.2.2.2.2 R rs E same
  dsimp only [R] at le
  rw [show W.card = (W ∩ A).card + D.card from (congrArg Finset.card wd).trans
      (card_union_of_disjoint (ad.mono_left inter_subset_right)),
    card_union_of_disjoint (ad.mono_left su)] at le
  exact Nat.le_of_add_le_add_right le

lemma root_out (H : Good G S c k W) (hk : 0 < k) : c ∉ W := by
  intro m
  have L := H.2.2.2.2 (W.erase c) ((erase_subset c W).trans H.2.2.1)
    (ed_erase_root H.2.2.2.1) (by
      intro x h
      exact mem_erase.trans (and_iff_right (by rintro rfl; simp at h; omega)))
  exact (not_lt_of_ge L) (card_erase_lt_of_mem m)

lemma zone_label (T : G.IsTree) (sw : W ⊆ S) (eb : G.Adj c b)
    (m : b ∈ zone G S c k W q) : label G c k (W ∩ zone G S c k W q) b = q := by
  have mb := subzone m
  have eq := (in_zone T eb mb mb (by simp [dist_eq_one_iff_adj.mpr eb])).mp m
  have f : ((W ∩ zone G S c k W q).filter fun v => G.dist b v + 1 = G.dist c v) =
      W.filter fun v => G.dist b v + 1 = G.dist c v := by
    ext v
    simp only [mem_filter,mem_inter]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,(in_zone T eb mb (sw t.1) t.2).mpr eq⟩,t.2⟩⟩
  unfold label
  rw [f]
  exact eq

lemma strip (T : G.IsTree) (hk : 0 < k) (H : Good G S c (k+1) W)
    (mb : b ∈ S) (eb : G.Adj c b) (one : ∀ a ∈ S, G.Adj c a → a = b) :
    Good G (S.erase c) b k W ∧
    insert b (score G (S.erase c) b k W) ⊆ score G S c (k+1) W := by
  have ds : ∀ x ∈ S.erase c, G.dist b x + 1 = G.dist c x := by
    intro x m
    obtain ⟨n,s⟩ := mem_erase.mp m
    have p : G.dist c x ≠ 0 := fun e => n (T.connected.dist_eq_zero_iff.mp e).symm
    obtain ⟨a,ma,ea,d⟩ := launch T H.1 s (by omega)
    rwa [one a ma ea] at d
  have Eq : S.erase c = S.filter fun v => G.dist b v + 1 = G.dist c v := by
    ext x
    exact ⟨fun m => mem_filter.mpr ⟨mem_of_mem_erase m,ds x m⟩,fun m =>
      mem_erase.mpr ⟨by rintro rfl; have := (mem_filter.mp m).2; simp at this,(mem_filter.mp m).1⟩⟩
  have sub : W ⊆ S.erase c := fun x m =>
    mem_erase.mpr ⟨by rintro rfl; exact root_out H (by omega) m,H.2.2.1 m⟩
  have H' : Good G (S.erase c) b k W := by
    refine ⟨by rw [Eq]; exact (restrictG T eb H.1 mb).2,?_,sub,?_,?_⟩
    · intro x m
      have := ds x m
      have := H.2.1 x (mem_of_mem_erase m)
      omega
    · intro x mx y my eq
      exact H.2.2.2.1 x (mem_of_mem_erase mx) y (mem_of_mem_erase my)
        (by have := ds x mx; have := ds y my; omega)
    intro U su ed e
    apply H.2.2.2.2 U (su.trans (erase_subset _ _))
    · intro x mx y my eq rows
      by_cases p : G.dist c x = 0
      · exact (T.connected.dist_eq_zero_iff.mp p).symm.trans
          (T.connected.dist_eq_zero_iff.mp (eq.symm.trans p))
      have nx : x ∈ S.erase c := mem_erase.mpr ⟨by rintro rfl; simp at p,mx⟩
      have ny : y ∈ S.erase c := mem_erase.mpr ⟨by rintro rfl; exact p (eq.trans (by simp)),my⟩
      exact ed x nx y ny (by have := ds x nx; have := ds y ny; omega) rows
    intro x p
    by_cases m : x ∈ S.erase c
    · exact e x (by have := ds x m; omega)
    exact iff_of_false (fun v => m (su v)) (fun v => m (sub v))
  refine ⟨H',?_⟩
  intro x mx
  rcases mem_insert.mp mx with rfl|m
  · have n : x ∉ W := by
      exact root_out H' hk
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mb,n⟩,by rw [dist_eq_one_iff_adj.mpr eb]; omega⟩
  obtain ⟨m,n⟩ := mem_filter.mp m
  have d := ds x (mem_sdiff.mp m).1
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp m).1,(mem_sdiff.mp m).2⟩,
    by omega⟩

lemma in_class (T : G.IsTree) (e : G.Adj c b) (m : b ∈ S) :
    b ∈ zone G S c k W (label G c k W b) :=
  (in_zone T e m m (by simp [dist_eq_one_iff_adj.mpr e])).mpr rfl

lemma restrict_score (s : A ⊆ S) :
    score G A c k (W ∩ A) ⊆ score G S c k W := by
  intro x mx
  obtain ⟨m,d⟩ := mem_filter.mp mx
  obtain ⟨a,n⟩ := mem_sdiff.mp m
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨s a,fun w => n (mem_inter.mpr ⟨w,a⟩)⟩,d⟩

lemma cheap (T : G.IsTree) (F : Through G k) (H : Good G S c k W)
    (tip : ∃ x ∈ W, G.dist c x = k+1) :
    k ≤ (score G S c k W).card + 1 := by
  induction k generalizing S c W with
  | zero => omega
  | succ k ih =>
    by_cases hk : 0 < k
    · obtain ⟨x,w,r⟩ := tip
      have sx := H.2.2.1 w
      obtain ⟨b,mb,eb,db⟩ := launch T H.1 sx (by omega)
      let q := label G c (k+1) W b
      let A := zone G S c (k+1) W q
      let R := W ∩ A
      have ma : b ∈ A := in_class T eb mb
      have mx : x ∈ A := (in_zone T eb mb sx db).mpr rfl
      have mw : x ∈ R := mem_inter.mpr ⟨w,mx⟩
      have hA : Good G A c (k+1) R := optimal_zone T H
      have sub := card_le_card (restrict_score (G:=G) (c:=c) (k:=k+1) (W:=W)
        (show A ⊆ S from subzone))
      change (score G A c (k+1) R).card ≤ _ at sub
      by_cases multi : ∃ a ∈ A, G.Adj c a ∧ a ≠ b
      · obtain ⟨a,m,e,n⟩ := multi
        have po : 0 < q.1 := pos.mpr ⟨x,w,db,r⟩
        have bd := F A c (k+1) R le_rfl (by omega) hA q po
          (fun _ m e => zone_label T H.2.2.1 e m) ⟨a,m,b,ma,n,e,eb⟩
        omega
      have one : ∀ a ∈ A, G.Adj c a → a = b := by
        intro a ha ea
        by_contra n
        exact multi ⟨a,ha,ea,n⟩
      obtain ⟨H',sub'⟩ := strip T hk hA ma eb one
      have le := card_le_card sub'
      rw [card_insert_of_notMem (by simp [score])] at le
      have bd := ih (fun _ _ _ _ hi => F _ _ _ _ (by omega)) H' ⟨x,mw,by omega⟩
      omega
    · omega

noncomputable def credit (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (q : ℕ × ℕ) : Finset V :=
  let A := zone G S c k W q
  score G A c k (W ∩ A)

def Live (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (b : V) : Prop :=
  b ∈ S ∧ G.Adj c b ∧ 0 < (label G c k W b).1

lemma credit_sub : credit G S c k W q ⊆ score G S c k W := restrict_score subzone

def Stable (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ z ∈ W, G.dist c z = k → ¬ED G S c (W.erase z)

lemma spare (T : G.IsTree) (H : Good G S c (k+1) W)
    (st : Stable G S c (k+1) W) (L : Live G S c (k+1) W b)
    (mn : ∀ a, Live G S c (k+1) W a →
      (label G c (k+1) W b).2 ≤ (label G c (k+1) W a).2) :
    ∃ v ∈ S \ W, G.dist c v = k+1 ∧ G.dist b v + 1 = G.dist c v := by
  obtain ⟨mb,eb,h⟩ := L
  have tip := pos.mp h
  let U := W.filter fun v => G.dist b v + 1 = G.dist c v
  let A := S.filter fun v => G.dist b v + 1 = G.dist c v
  have hi : ∀ w ∈ W, G.dist c w ≤ k+1+1 := fun _ m => H.2.1 _ (H.2.2.1 m)
  have hu : ∀ w ∈ U, G.dist b w ≤ k+1 := by
    intro w m
    obtain ⟨p,d⟩ := mem_filter.mp m
    have := hi w p
    omega
  have tu : ∃ w ∈ U, G.dist b w = k+1 := by
    obtain ⟨w,m,d,r⟩ := tip
    exact ⟨w,mem_filter.mpr ⟨m,d⟩,by omega⟩
  by_contra bad
  have buds : ∀ z ∈ A, G.dist b z = k →
      (∃ w ∈ U, G.Adj z w ∧ G.dist b w = k+1) → z ∈ U := by
    intro z m r _
    obtain ⟨s,d⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨?_,d⟩
    by_contra n
    exact bad ⟨z,mem_sdiff.mpr ⟨s,n⟩,by omega,d⟩
  obtain ⟨z,m,d,inner⟩ := dropPenultimate T (restrictG T eb H.1 mb).2
    (filter_subset_filter _ H.2.2.1) (descentRestrict T eb H.2.2.2.1) hu tu buds
  obtain ⟨zw,dz⟩ := mem_filter.mp m
  have rz : G.dist c z = k+1 := by omega
  exact st z zw rz (descentLift T eb H.1 H.2.2.2.1 hi tip
    (fun a ma ea ha => mn a ⟨ma,ea,pos.mpr ha⟩) zw dz rz inner)

omit [DecidableEq V] in
lemma live_sat (T : G.IsTree) (hk : 0 < k)
    (sat : ∀ z ∈ S, G.dist c z = k+1 → ∀ p, G.Adj p z → G.dist c p = k →
      ∃ v ∈ W, G.Adj p v ∧ G.dist c v = k+1)
    (mb : b ∈ S) (eb : G.Adj c b)
    (tip : ∃ z ∈ S.filter (fun w => G.dist b w+1 = G.dist c w), G.dist c z = k+1) :
    Live G S c k W b := by
  obtain ⟨z,mz,dz⟩ := tip
  obtain ⟨m,d⟩ := mem_filter.mp mz
  obtain ⟨p,e,r⟩ := exists_adj_dist_eq_pred T dz
  obtain ⟨v,mv,ev,dv⟩ := sat z m dz p e r
  refine ⟨mb,eb,pos.mpr ⟨v,mv,?_,dv⟩⟩
  rcases dirs T eb v with f|f
  · have l := T.connected.dist_triangle (u:=z) (v:=p) (w:=v)
    rw [across T eb.symm d f,dist_eq_one_iff_adj.mpr e.symm,dist_eq_one_iff_adj.mpr ev] at l
    omega
  exact f

variable {p : V}

def ShortFree (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop :=
  ¬ ∃ x ∈ S, ∃ y ∈ S, G.dist c x = 2 ∧ G.dist c y = 2 ∧ G.dist x y = 2*2 ∧
    ∀ w ∈ W, G.dist c w = 3 → G.dist x w = 2+3 ∧ G.dist y w = 2+3

end F2
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace Route1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c b x y a z : V} {i j h : ℕ}

noncomputable def coeff (G : SimpleGraph V) (W : Finset V) (c x : V) (i : ℕ) : ℕ :=
  (W.filter (fun w => i ≤ G.dist c w ∧ G.dist c w % 2 = i % 2 ∧
    G.dist x w < G.dist c x + i)).card

noncomputable def part (G : SimpleGraph V) (W : Finset V) (c x : V) (i j : ℕ) : ℕ :=
  (W.filter (fun w => G.dist c w = i + 2*j ∧ G.dist x w < G.dist c x + i)).card

omit [DecidableEq V] in
lemma balance (T : G.IsTree) (W : Finset V) (c x : V) (i : ℕ) :
    coeff G W c x i +
      ((W.val.map (G.dist x)).filter (fun n => G.dist c x + i ≤ n ∧
         n % 2 = (G.dist c x + i) % 2)).card =
    (W.filter (fun w => i ≤ G.dist c w ∧ G.dist c w % 2 = i % 2)).card := by
  rw [Multiset.filter_map,Multiset.card_map]
  let A := W.filter (fun w => i ≤ G.dist c w ∧ G.dist c w % 2 = i % 2)
  have eq : W.filter (fun w => G.dist c x + i ≤ G.dist x w ∧
      G.dist x w % 2 = (G.dist c x + i) % 2) =
      A.filter (fun w => ¬ G.dist x w < G.dist c x + i) := by
    ext w
    have pa := par T x c w
    rw [SimpleGraph.dist_comm (u:=x) (v:=c)] at pa
    have le := T.connected.dist_triangle (u:=x) (v:=c) (w:=w)
    rw [SimpleGraph.dist_comm (u:=x) (v:=c)] at le
    simp only [A,mem_filter,and_assoc]
    refine and_congr_right fun _ => ?_
    have pf : G.dist x w % 2 = (G.dist c x+i) % 2 ↔ G.dist c w % 2 = i % 2 := by
      rw [← pa,Nat.add_mod,Nat.add_mod (G.dist c x) i]
      have e0 : G.dist c x % 2 = 0 ∨ G.dist c x % 2 = 1 := by omega
      have e1 : i % 2 = 0 ∨ i % 2 = 1 := by omega
      have e2 : G.dist c w % 2 = 0 ∨ G.dist c w % 2 = 1 := by omega
      rcases e0 with e|e <;> rcases e1 with l|l <;> rcases e2 with r|r <;>
        rw [e,l,r] <;> decide
    rw [pf]
    constructor
    · intro h
      exact ⟨by omega,h.2,by omega⟩
    · rintro ⟨_,parity,nb⟩
      exact ⟨by omega,parity⟩
  change coeff G W c x i + (W.filter (fun w => G.dist c x + i ≤ G.dist x w ∧
      G.dist x w % 2 = (G.dist c x + i) % 2)).card = A.card
  rw [eq]
  have e := card_filter_add_card_filter_not (s:=A) (fun w => G.dist x w < G.dist c x + i)
  simpa only [A,filter_filter,coeff,and_assoc] using e

omit [DecidableEq V] in
lemma coeff_eq (T : G.IsTree) (dep : G.dist c x = G.dist c y)
    (rows : W.val.map (G.dist x) = W.val.map (G.dist y)) (i : ℕ) :
    coeff G W c x i = coeff G W c y i := by
  have ex := balance T W c x i
  rw [dep,rows] at ex
  exact Nat.add_right_cancel (ex.trans (balance T W c y i).symm)

lemma decomp (c x : V) (i : ℕ)
    (h : ∀ w ∈ W, G.dist c w ≤ i+3) :
    coeff G W c x i = part G W c x i 0 + part G W c x i 1 := by
  let p := fun (j : ℕ) w => G.dist c w = i+2*j ∧ G.dist x w < G.dist c x + i
  have d : Disjoint (W.filter (p 0)) (W.filter (p 1)) := by
    simp only [Finset.disjoint_left,mem_filter,p]
    intros
    omega
  unfold part coeff
  rw [← card_union_of_disjoint d]
  congr 1
  ext w
  by_cases hw : w ∈ W
  · have := h w hw
    simp only [mem_union,mem_filter,p,hw,true_and]
    have a0 : G.dist c w = i → G.dist c w % 2 = i % 2 := by intro e; rw [e]
    have a2 : G.dist c w = i + 2 → G.dist c w % 2 = i % 2 := by intro e; rw [e, Nat.add_mod_right]
    have a4 : G.dist c w = i + 4 → G.dist c w % 2 = i % 2 := by intro e; rw [e, show i+4=i+2+2 by omega, Nat.add_mod_right, Nat.add_mod_right]
    omega
  · simp [hw]

omit [DecidableEq V] in
lemma part_zero (T : G.IsTree) (e : G.Adj c b)
    (nx : G.dist b x + 1 = G.dist c x) (i : ℕ) :
    part G W c x i 0 =
      ((W.filter (fun v => G.dist b v+1 = G.dist c v)).val.map (G.dist c)).count i := by
  rw [Multiset.count_map]
  change _ = ((W.filter (fun v => G.dist b v+1 = G.dist c v)).filter (fun w => i = G.dist c w)).card
  unfold part
  congr 1
  ext w
  simp only [mem_filter,and_assoc]
  refine and_congr_right fun _ => ?_
  rcases dirs T e w with f|f
  · have := across T e.symm nx f
    omega
  · have l := T.connected.dist_triangle (u:=x) (v:=b) (w:=w)
    rw [SimpleGraph.dist_comm (u:=x) (v:=b)] at l
    omega

omit [DecidableEq V] in
lemma part_step (T : G.IsTree) (e : G.Adj c b)
    (nx : G.dist b x + 1 = G.dist c x) (i j : ℕ) :
    part G W c x i (j+1) =
      part G (W.filter (fun v => G.dist b v+1 = G.dist c v)) b x (i+1) j := by
  unfold part
  congr 1
  ext w
  simp only [mem_filter,and_assoc]
  refine and_congr_right fun _ => ?_
  rcases dirs T e w with f|f
  · have := across T e.symm nx f
    omega
  · omega

omit [DecidableEq V] in
lemma second (T : G.IsTree) (e : G.Adj c b)
    (nx : G.dist b x + 1 = G.dist c x) (e' : G.Adj b a)
    (nx' : G.dist a x + 1 = G.dist b x) (i : ℕ) :
    part G W c x i 1 =
      ((W.filter (fun v => G.dist b v+1 = G.dist c v ∧
        G.dist a v+1 = G.dist b v)).val.map (G.dist c)).count (i+2) := by
  rw [part_step T e nx i 0,part_zero T e' nx',filter_filter,
    Multiset.count_map,Multiset.count_map]
  congr 1
  apply Multiset.filter_congr
  intro w hw
  have := (mem_filter.mp (show w ∈ W.filter _ from hw)).2
  omega

lemma two_levels (T : G.IsTree) (dep : G.dist c x = G.dist c y)
    (rows : W.val.map (G.dist x) = W.val.map (G.dist y))
    (h : ∀ w ∈ W, G.dist c w ≤ i+3) :
    part G W c x i 0 + part G W c x i 1 =
      part G W c y i 0 + part G W c y i 1 := by
  rw [← decomp c x i h, ← decomp c y i h, coeff_eq T dep rows]

omit [DecidableEq V] in
lemma part_end (T : G.IsTree) (e : G.Adj c b) (i j : ℕ) :
    part G W c b i (j+1) = 0 := by
  unfold part
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨_,d,l⟩ := mem_filter.mp hw
  rw [dist_eq_one_iff_adj.mpr e] at l
  rcases dirs T e w with eq|eq <;> omega

omit [DecidableEq V] in
lemma next_le (T : G.IsTree) (e : G.Adj c b)
    (nx : G.dist b x + 1 = G.dist c x) (i : ℕ) :
    part G W c x i 1 ≤
      ((W.filter (fun v => G.dist b v+1 = G.dist c v)).val.map (G.dist c)).count (i+2) := by
  rw [Multiset.count_map]
  change _ ≤ ((W.filter (fun v => G.dist b v+1 = G.dist c v)).filter (fun w => i+2 = G.dist c w)).card
  apply card_le_card
  intro w hw
  obtain ⟨mw,d,l⟩ := mem_filter.mp hw
  simp only [mem_filter,mw,true_and]
  rcases dirs T e w with f|f
  · have := across T e.symm nx f
    omega
  · omega

lemma gap (T : G.IsTree) (e : G.Adj c b) (f : G.Adj c a)
    (nx : G.dist b x + 1 = G.dist c x) (ny : G.dist a y + 1 = G.dist c y)
    (dep : G.dist c x = G.dist c y)
    (rows : W.val.map (G.dist x) = W.val.map (G.dist y))
    (h : ∀ w ∈ W, G.dist c w ≤ i+3) :
    let cnt := fun (z : V) (n : ℕ) =>
      ((W.filter (fun v => G.dist z v+1 = G.dist c v)).val.map (G.dist c)).count n
    cnt a i ≤ cnt b i + cnt b (i+2) := by
  dsimp only
  have q := two_levels T dep rows h
  rw [part_zero T e nx,part_zero T f ny] at q
  have := next_le (W := W) T e nx i
  omega

end Route1908
namespace Route1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {W U X Y : Finset V}
  {c b x y a : V} {i : ℕ}

noncomputable def atLevel (G : SimpleGraph V) (W : Finset V) (c b : V) (i : ℕ) : ℕ :=
  ((W.filter (fun w => G.dist b w + 1 = G.dist c w)).val.map (G.dist c)).count i

end Route1908
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V} {c b a x y z : V} {k : ℕ}
namespace F2
variable {A R U : Finset V} {q : ℕ × ℕ}
noncomputable def cut (G : SimpleGraph V) (S : Finset V) (c b : V) : Finset V :=
  S.filter fun x => G.dist c x + 1 = G.dist b x

def PairAt (G : SimpleGraph V) (S : Finset V) (c : V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj c a ∧ G.Adj c b

structure Instance (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (q : ℕ × ℕ) : Prop where
  hk : 2 ≤ k
  good : Good G S c k W
  pos : 0 < q.1
  same : ∀ a ∈ S, G.Adj c a → label G c k W a = q
  pair : PairAt G S c

structure Minimal (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (q : ℕ × ℕ) : Prop extends Instance G S c k W q where
  miss : (score G S c k W).card + 3 < 2*k
  smaller : ∀ (A : Finset V), A.card < S.card → ∀ (v : V) (j : ℕ)
    (U : Finset V) (p : ℕ × ℕ), Instance G A v j U p →
      2*j ≤ (score G A v j U).card + 3

omit [DecidableEq V] in
lemma optimizeFixed (g : c ∈ S ∧ ∀ x ∈ S, ∀ y,
      G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (hi : ∀ x ∈ S, G.dist c x ≤ k+1)
    (sw : W ⊆ S) (ed : ED G S c W) :
    ∃ U, Good G S c k U ∧ ∀ x, k ≤ G.dist c x → (x ∈ U ↔ x ∈ W) := by
  classical
  let P := fun U => ED G S c U ∧ ∀ v, k ≤ G.dist c v → (v ∈ U ↔ v ∈ W)
  let M := S.powerset.filter P
  have ne : M.Nonempty := ⟨W,mem_filter.mpr ⟨mem_powerset.mpr sw,ed,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨U,m,low⟩ := exists_min_image M Finset.card ne
  obtain ⟨s,h,r⟩ := mem_filter.mp m
  refine ⟨U,⟨g,hi,mem_powerset.mp s,h,?_⟩,r⟩
  intro R sr er fr
  exact low R (mem_filter.mpr ⟨mem_powerset.mpr sr,er,fun v a =>
      (fr v a).trans (r v a)⟩)

lemma best (T : G.IsTree) (H : Good G S c k W) (su : U ⊆ S) (eu : ED G S c U)
    (cu : c ∉ U) (fix : ∀ x, k ≤ G.dist c x → (x ∈ U ↔ x ∈ W)) :
    (score G S c k U).card ≤ (score G S c k W).card := by
  have le := H.2.2.2.2 _ su eu fix
  have l : score G S c k U \ score G S c k W ⊆ W \ U := by
    intro x mx
    obtain ⟨m,n⟩ := mem_sdiff.mp mx
    obtain ⟨m,d⟩ := mem_filter.mp m
    obtain ⟨s,u⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨Classical.byContradiction fun h => n (mem_filter.mpr ⟨mem_sdiff.mpr ⟨s,h⟩,d⟩),u⟩
  have r : U \ W ⊆ score G S c k W \ score G S c k U := by
    intro x mx
    obtain ⟨m,n⟩ := mem_sdiff.mp mx
    have p : G.dist c x ≠ 0 := fun d => cu ((T.connected.dist_eq_zero_iff.mp d).symm ▸ m)
    have t : G.dist c x < k := lt_of_not_ge fun h => n ((fix x h).mp m)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨su m,n⟩,by omega,t⟩,
      fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 m⟩
  have L := card_le_card l
  have R := card_le_card r
  rw [card_sdiff,card_sdiff] at L R
  rw [inter_comm W U] at R
  rw [inter_comm (score G S c k U)] at R
  have J := card_le_card (inter_subset_left (s₁:=score G S c k W) (s₂:=score G S c k U))
  have K := card_le_card (inter_subset_left (s₁:=W) (s₂:=U))
  rw [inter_comm W U] at K
  omega

def FixedOn (G : SimpleGraph V) (A : Finset V) (c : V) (k : ℕ)
    (W U : Finset V) : Prop :=
  ∀ x ∈ A, k ≤ G.dist c x → (x ∈ U ↔ x ∈ W)

open Route1908

noncomputable def pairs (G : SimpleGraph V) (S : Finset V) (c b : V) : Finset (V × V) :=
  ((cut G S c b) ×ˢ (cut G S b c)).filter fun p => G.dist c p.1 = G.dist c p.2

end F2
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset
namespace Four1908
variable {V : Type} [DecidableEq V]

-- The depth-one and depth-two rows in a proposed minimum.
structure Board (V : Type) [DecidableEq V] where
  I : Finset V
  J : V → Finset V
  A : ℕ
  B : ℕ
  p : V → ℕ
  q : V → ℕ
  d : V → ℕ
  e : V → ℕ
  C : V → ℕ
  pos : 0 < A
  other : ∀ i ∈ I, ∃ j ∈ I, i ≠ j
  D : ∀ i ∈ I, d i ≤ 1
  E : ∀ i ∈ I, ∀ x ∈ J i, e x ≤ 1
  sumC : ∀ i ∈ I, ∑ x ∈ J i, e x = C i
  sumA : ∀ i ∈ I, ∑ x ∈ J i, p x = A
  sumB : ∀ i ∈ I, ∑ x ∈ J i, q x = B
  bounds : ∀ i ∈ I, ∀ x ∈ J i, p x ≤ 2 ∧ q x ≤ 2 ∧
    p x ≤ q x + 1 ∧ q x ≤ p x + 1
  first : ∀ i ∈ I, ∀ j ∈ I, C i = C j → d i = d j → i = j
  second : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ J i, ∀ y ∈ J j,
    C i + p x = C j + p y → d i + q x = d j + q y → e x = e y → i = j ∧ x = y

namespace Board
variable {b : Board V} {i j r x y z : V}

def Reg (b : Board V) (i : V) := (b.J i).card = b.C i
def Simple (b : Board V) (i : V) := ∀ x ∈ b.J i, ∀ y ∈ b.J i,
  b.p x = b.p y → b.q x = b.q y → x = y
def Block (b : Board V) (i : V) :=
  b.Reg i ∧ b.C i = 2 ∧ b.A = 2 ∧ ∃ y ∈ b.J i, b.p y = 0

def Hit (b : Board V) (i j : V) (c d : ℕ) :=
  (c = b.C j ∧ d = b.d j) ∨
  ∃ x ∈ b.J i, ∃ y ∈ b.J j, c + b.p x = b.C j + b.p y ∧ d + b.q x = b.d j + b.q y

structure Stuck (b : Board V) : Prop where
  size : ∀ i ∈ b.I, (b.J i).card = b.C i ∨
    (b.J i).card = b.C i+1 ∧ ∀ j ∈ b.I, j ≠ i → b.Reg j
  clear : ∀ i ∈ b.I, 0 < b.C i → b.Simple i → ∀ d ≤ 1,
    (d = 0 ∨ 2 ≤ b.C i ∨ ∃ j ∈ b.I, ¬b.Reg j) →
    ∃ j ∈ b.I, i ≠ j ∧ b.Hit i j 0 d
  drop : ∀ i ∈ b.I, ∀ x ∈ b.J i, b.e x = 1 →
    (∀ y ∈ b.J i, b.p x = b.p y → b.q x = b.q y → x = y) →
    ∃ j ∈ b.I, i ≠ j ∧ b.Hit i j (b.C i-1) (b.d i)
  swap : ∀ i ∈ b.I, b.C i = 0 → ∀ r ∈ b.I, i ≠ r → b.Reg r →
    ∃ j ∈ b.I, j ≠ i ∧ j ≠ r ∧
      (b.Hit i j 0 1 ∨ b.Hit r j 0 0)

lemma live (h : i ∈ b.I) : 0 < (b.J i).card := by
  by_contra! n
  have a := b.sumA i h
  rw [card_eq_zero.mp (by omega : (b.J i).card = 0),sum_empty] at a
  exact b.pos.ne a

lemma marked (h : i ∈ b.I) (a : b.Reg i) (m : x ∈ b.J i) : b.e x = 1 := by
  have hsum := b.sumC i h
  rw [← add_sum_erase _ _ m] at hsum
  have l : ∑ y ∈ (b.J i).erase x, b.e y ≤ ((b.J i).erase x).card := by
    simpa using sum_le_sum (s:=(b.J i).erase x) (g:=fun _ => 1)
      (fun y p => b.E i h y (mem_of_mem_erase p))
  rw [card_erase_of_mem m] at l
  have := b.E i h x m
  unfold Reg at a
  have := live h
  omega

lemma regSimple (h : i ∈ b.I) (a : b.Reg i) : b.Simple i := by
  intro x m y n u v
  exact (b.second i h i h x m y n (by rw [u]) (by rw [v])
    ((marked h a m).trans (marked h a n).symm)).2

lemma exc (H : b.Stuck) (h : i ∈ b.I) (a : ¬b.Reg i) :
    (b.J i).card = b.C i+1 ∧ ∀ j ∈ b.I, j ≠ i → b.Reg j :=
  (H.size i h).resolve_left a

lemma bound (h : i ∈ b.I) (m : x ∈ b.J i) :
    b.p x ≤ b.A ∧ b.A ≤ b.p x + 2*((b.J i).card-1) ∧ b.q x ≤ b.B := by
  have a := b.sumA i h
  have v := b.sumB i h
  rw [← add_sum_erase _ _ m] at a v
  have l : ∑ y ∈ (b.J i).erase x, b.p y ≤ ((b.J i).erase x).card*2 := by
    simpa using sum_le_sum (s:=(b.J i).erase x) (g:=fun _ => 2)
      (fun y p => (b.bounds i h y (mem_of_mem_erase p)).1)
  rw [card_erase_of_mem m] at l
  omega

lemma two (m : x ∈ b.J i) (n : (b.J i).card = 2) :
    ∃ y ∈ b.J i, y ≠ x ∧ b.J i = {x,y} := by
  obtain ⟨y,e⟩ := card_eq_one.mp (show ((b.J i).erase x).card = 1 by
    rw [card_erase_of_mem m,n])
  have p := mem_erase.mp (show y ∈ (b.J i).erase x by simp [e])
  exact ⟨y,p.2,p.1,by rw [← e,insert_erase m]⟩

lemma twoSum (h : i ∈ b.I) (ne : y ≠ x) (u : b.J i = {x,y}) :
    b.p x + b.p y = b.A ∧ b.q x + b.q y = b.B ∧ b.e x + b.e y = b.C i := by
  simpa [u,Ne.symm ne] using And.intro (b.sumA i h) (And.intro (b.sumB i h) (b.sumC i h))

lemma blockHit (h : i ∈ b.I) (g : j ∈ b.I) (a : b.Reg j) {d : ℕ} (t : b.Hit i j 0 d) :
    b.Block j ∧ d ≤ b.d j ∧
    ∃ x ∈ b.J i, ∃ y ∈ b.J j, b.p x = 2 ∧ b.p y = 0 ∧ d + b.q x = b.d j + b.q y := by
  have l := live g
  have c := a
  unfold Reg at c
  rcases t with ⟨u,_⟩|⟨x,m,y,n,u,v⟩
  · omega
  have := b.bounds i h x m
  have := b.bounds j g y n
  have := bound h m
  have := bound g n
  have pc : b.C j = 2 := by omega
  have pp : b.p y = 0 := by omega
  exact ⟨⟨a,pc,by omega,y,n,pp⟩,by omega,x,m,y,n,by omega,pp,v⟩

lemma apart (h : i ∈ b.I) (g : j ∈ b.I) (ij : i ≠ j)
    (o : b.Block i) (u : b.Block j) : b.d i ≠ b.d j :=
  fun e => ij (b.first i h j g (o.2.1.trans u.2.1.symm) e)

lemma regTarget (H : b.Stuck) (h : i ∈ b.I) (a : b.Reg i) {d : ℕ} (d1 : d ≤ 1)
    (fee : d = 0 ∨ 2 ≤ b.C i ∨ ∃ j ∈ b.I, ¬b.Reg j) :
    ∃ j ∈ b.I, i ≠ j ∧ b.Hit i j 0 d :=
  H.clear i h (a ▸ live h : 0 < b.C i) (regSimple h a) d d1 fee

lemma blockOne (H : b.Stuck) (h : i ∈ b.I) (o : b.Block i) (d : b.d i = 1) :
    ∃ j ∈ b.I, i ≠ j ∧ ¬b.Reg j ∧ b.Hit i j 0 1 := by
  obtain ⟨j,g,ij,t⟩ := regTarget H h o.1 (d:=1) le_rfl (Or.inr (.inl o.2.1.ge))
  refine ⟨j,g,ij,?_,t⟩
  intro a
  obtain ⟨k,l,_⟩ := blockHit h g a t
  have := b.D j g
  exact apart h g ij o k (by omega)

lemma exceptional (H : b.Stuck) (h : i ∈ b.I) :
    ∃ j ∈ b.I, ¬b.Reg j := by
  by_contra! bad
  obtain ⟨j,g,_,t⟩ := regTarget H h (bad i h) (d:=0) (by decide) (.inl rfl)
  have o := (blockHit h g (bad j g) t).1
  obtain ⟨r,m,jr,t'⟩ := regTarget H g o.1 (d:=1) le_rfl (Or.inr (.inl o.2.1.ge))
  obtain ⟨k,l,_⟩ := blockHit g m (bad r m) t'
  have := b.D r m
  obtain ⟨s,g',_,a,_⟩ := blockOne H m k (by omega)
  exact a (bad s g')

lemma two_id (h : i ∈ b.I) (m : x ∈ b.J i) (n : y ∈ b.J i)
    (c : (b.J i).card = 2) (ne : y ≠ x) :
    b.p x + b.p y = b.A ∧ b.q x + b.q y = b.B ∧ b.e x + b.e y = b.C i := by
  obtain ⟨u,_,_,f⟩ := two m c
  rw [f,mem_insert,mem_singleton] at n
  exact twoSum h ne (by rw [n.resolve_left ne,f])

lemma atMostOne (h : i ∈ b.I) (m : x ∈ b.J i) (n : y ∈ b.J i)
    (s : b.A < b.p x + b.p y) : x = y := by
  by_contra l
  have r := sum_le_sum_of_subset (f:=b.p) (show ({x,y} : Finset V) ⊆ b.J i by
    intro t ht; simp only [mem_insert,mem_singleton] at ht; rcases ht with rfl|rfl <;> assumption)
  rw [sum_pair l,b.sumA i h] at r
  omega

lemma zeroRow (h : i ∈ b.I) (ex : (b.J i).card = 1) (m : x ∈ b.J i) :
    b.p x = b.A ∧ b.q x = b.B := by
  obtain ⟨u,e⟩ := card_eq_one.mp ex
  simp only [e,mem_singleton] at m
  simpa [e,m] using And.intro (b.sumA i h) (b.sumB i h)

lemma stopped (H : b.Stuck) (h : i ∈ b.I) (a : ¬b.Reg i) (c : b.C i = 0)
    (g : r ∈ b.I) (ir : i ≠ r) :
    ∃ j ∈ b.I, j ≠ i ∧ j ≠ r ∧ b.Block j ∧
    ∃ x ∈ b.J r, ∃ y ∈ b.J j, b.p x = 2 ∧ b.p y = 0 ∧ b.q x = b.d j + b.q y := by
  obtain ⟨sz,w⟩ := exc H h a
  obtain ⟨j,f,ji,jr,t⟩ := H.swap i h c r g ir (w r g ir.symm)
  refine ⟨j,f,ji,jr,?_⟩
  rcases t with t|t
  · obtain ⟨o,_,x,m,y,n,p,q,v⟩ := blockHit h f (w j f ji) t
    obtain ⟨_,q'⟩ := zeroRow h (by omega) m
    obtain ⟨z,l,ne,u⟩ := two n (o.1.trans o.2.1)
    have := twoSum f ne u
    have := b.bounds j f z l
    have := b.D j f
    have := o.2.2.1
    omega
  · obtain ⟨o,_,x,m,y,n,p,q,v⟩ := blockHit g f (w j f ji) t
    exact ⟨o,x,m,y,n,p,q,by omega⟩

lemma nozero (H : b.Stuck) (h : i ∈ b.I) (a : ¬b.Reg i) : 0 < b.C i := by
  by_contra! bad
  have c : b.C i = 0 := by omega
  obtain ⟨r,g,ir⟩ := b.other i h
  obtain ⟨j,f,ji,_,o,_⟩ := stopped H h a c g ir
  obtain ⟨u,k,ui,uj,s,x,m,y,n,p,q,v⟩ := stopped H h a c f ji.symm
  obtain ⟨w,l,_,wu,t,z,m',y',n',p',q',v'⟩ := stopped H h a c k ui.symm
  have l1 := apart k f uj s o
  have l2 := apart l k wu t s
  have e := b.first w l j f (t.2.1.trans o.2.1.symm) (by
    have := b.D u k
    have := b.D w l
    have := b.D j f
    omega)
  subst w
  have := two_id f m n' (o.1.trans o.2.1) (by rintro rfl; omega)
  have := two_id k m' n (s.1.trans s.2.1) (by rintro rfl; omega)
  omega

lemma repeatTwo (h : i ∈ b.I) (u : ¬b.Simple i) (c : (b.J i).card = 2)
    (m : x ∈ b.J i) : b.p x+b.p x = b.A ∧ b.q x+b.q x = b.B ∧
      ∃ y ∈ b.J i, b.e y = 1 ∧ b.p y = b.p x ∧ b.q y = b.q x := by
  unfold Simple at u
  push Not at u
  obtain ⟨r,f,s,g,v,w,rs⟩ := u
  have l := two_id h f g c rs.symm
  have a := b.E i h r f
  have a' := b.E i h s g
  have e : b.e r ≠ b.e s := fun e => rs (b.second i h i h r f s g
    (by rw [v]) (by rw [w]) e).2
  have z : x = r ∨ x = s := by
    obtain ⟨t,_,_,p⟩ := two f c
    rw [p,mem_insert,mem_singleton] at m g
    rwa [g.resolve_left rs.symm]
  have val : b.p x = b.p r ∧ b.q x = b.q r := by
    rcases z with rfl | rfl <;> omega
  refine ⟨by omega,by omega,?_⟩
  by_cases y : b.e r = 1
  · exact ⟨r,f,y,by omega,by omega⟩
  · exact ⟨s,g,by omega,by omega,by omega⟩

lemma forbid (H : b.Stuck) (h : i ∈ b.I) (a : ¬b.Reg i)
    (g : j ∈ b.I) (o : b.Block j) (d : b.d j = 1) : False := by
  have c := nozero H h a
  have s := exc H h a
  have ne : j ≠ i := by rintro rfl; exact a o.1
  obtain ⟨r,l,_,nr,t⟩ := blockOne H g o d
  have same : r = i := by by_contra u; exact nr (s.2 r l u)
  subst r
  rcases t with ⟨_,_⟩|⟨x,m,y,n,u,v⟩
  · omega
  have := b.bounds j g x m
  have := b.bounds i h y n
  have := b.D i h
  have := o.2.2.1
  have cf := o.2.1
  have k : b.C i = 1 := by
    by_contra bad
    have : b.p y = 0 := by omega
    exact ne (b.first j g i h (by omega) (by omega))
  have pj := o.2.2.2
  obtain ⟨z,nz,pz⟩ := pj
  have xz : z ≠ x := by rintro rfl; omega
  have sums := two_id g m nz (o.1.trans cf) xz
  have u1 : ¬b.Simple i := by
    intro v'
    obtain ⟨r,f,ir,t⟩ := H.clear i h c v' 1 le_rfl (Or.inr (.inr ⟨i,h,a⟩))
    obtain ⟨_,_,w,mw,_,_,pw,_⟩ := blockHit h f (s.2 r f ir.symm) t
    have wy : w ≠ y := by rintro rfl; omega
    have := two_id h n mw (by omega) wy
    omega
  obtain ⟨_,_,w,mw,ew,pw,qw⟩ := repeatTwo h u1 (by omega) n
  have := b.bounds j g z nz
  exact ne (b.second j g i h z nz w mw (by omega) (by omega)
    ((marked g o.1 nz).trans ew.symm)).1

lemma both (H : b.Stuck) (h : i ∈ b.I) (a : ¬b.Reg i) :
    ¬b.Simple i ∧ ∃ j ∈ b.I, b.Reg j ∧ b.Hit j i 0 0 ∧ b.Hit j i 0 1 := by
  have c := nozero H h a
  have s := exc H h a
  have bad : ¬b.Simple i := by
    intro u
    obtain ⟨j,g,ij,t⟩ := H.clear i h c u 1 le_rfl (Or.inr (.inr ⟨i,h,a⟩))
    obtain ⟨o,d,_⟩ := blockHit h g (s.2 j g ij.symm) t
    exact forbid H h a g o (Nat.le_antisymm (b.D j g) d)
  have pick : ∃ j ∈ b.I, b.Reg j ∧ ∀ r ∈ b.I, b.Block r → r = j := by
    by_cases q : ∃ j ∈ b.I, b.Block j
    · obtain ⟨j,g,o⟩ := q
      refine ⟨j,g,o.1,?_⟩
      intro r l w
      have := b.D j g
      have := b.D r l
      have dj : b.d j ≠ 1 := forbid H h a g o
      have dr : b.d r ≠ 1 := forbid H h a l w
      exact b.first r l j g (w.2.1.trans o.2.1.symm) (by omega)
    · obtain ⟨j,g,ij⟩ := b.other i h
      exact ⟨j,g,s.2 j g ij.symm,fun r l w => (q ⟨r,l,w⟩).elim⟩
  obtain ⟨j,g,r,pick⟩ := pick
  have force : ∀ d ≤ 1, b.Hit j i 0 d := by
    intro d hd
    obtain ⟨k,l,jk,t⟩ := regTarget H g r hd (Or.inr (.inr ⟨i,h,a⟩))
    by_cases e : k = i
    · rwa [← e]
    exact (jk (pick k l (blockHit g l (s.2 k l e) t).1).symm).elim
  exact ⟨bad,j,g,r,force 0 (by decide),force 1 le_rfl⟩

lemma three (m : x ∈ b.J i) (n : (b.J i).card = 3) :
    ∃ y ∈ b.J i, ∃ z ∈ b.J i, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ b.J i = {x,y,z} := by
  obtain ⟨y,z,ne,e⟩ := card_eq_two.mp (show ((b.J i).erase x).card = 2 by
    rw [card_erase_of_mem m,n])
  have a := mem_erase.mp (show y ∈ (b.J i).erase x by simp [e])
  have d := mem_erase.mp (show z ∈ (b.J i).erase x by simp [e])
  exact ⟨y,a.2,z,d.2,a.1.symm,d.1.symm,ne,by rw [← e,insert_erase m]⟩

lemma threeSum (h : i ∈ b.I) (l : x ≠ y) (k : x ≠ z) (p : y ≠ z)
    (u : b.J i = {x,y,z}) :
    b.p x + (b.p y + b.p z) = b.A ∧ b.q x + (b.q y + b.q z) = b.B ∧
    b.e x + (b.e y + b.e z) = b.C i := by
  simpa [u,l,k,p] using And.intro (b.sumA i h) (And.intro (b.sumB i h) (b.sumC i h))

lemma isolateZero (h : i ∈ b.I) (sz : (b.J i).card = 3) (m : x ∈ b.J i)
    (p : b.p x = 0) (a : b.A = 4) :
    ∀ y ∈ b.J i, b.p x = b.p y → x = y := by
  obtain ⟨u,mu,v,mv,l,k,g,t⟩ := three m sz
  have := threeSum h l k g t
  have := b.bounds i h u mu
  have := b.bounds i h v mv
  have pu : b.p u = 2 := by omega
  have pv : b.p v = 2 := by omega
  intro y n e
  simp only [t,mem_insert,mem_singleton] at n
  rcases n with rfl | rfl | rfl <;> first | rfl | omega

lemma fourCase (H : b.Stuck) (h : i ∈ b.I) (a : ¬b.Reg i) (c : b.C i = 2)
    (u : ¬b.Simple i) (A : b.A = 4) (m : x ∈ b.J i)
    (p : b.p x = 0) (v : b.q x = 1) (d : b.d i = 1) : False := by
  have s := exc H h a
  have sz : (b.J i).card = 3 := by omega
  have iso := isolateZero h sz m p A
  obtain ⟨y,my,z,mz,l,k,g,t⟩ := three m sz
  have sum := threeSum h l k g t
  have := b.bounds i h y my
  have := b.bounds i h z mz
  have q : b.q y = b.q z := by
    unfold Simple at u
    push Not at u
    obtain ⟨r,mr,s,ms,pr,qr,rs⟩ := u
    have rx : r ≠ x := by rintro rfl; exact rs (iso s ms pr)
    have sx : s ≠ x := by rintro rfl; exact rs (iso r mr pr.symm).symm
    simp only [t,mem_insert,mem_singleton,rx,sx,false_or] at mr ms
    rcases mr with rfl|rfl <;> rcases ms with rfl|rfl <;> first | contradiction | omega
  have e : b.e x = 1 := by
    have := b.E i h x m
    have := b.E i h y my
    have := b.E i h z mz
    have ne : b.e y ≠ b.e z :=
      fun eq => g (b.second i h i h y my z mz (by omega) (by omega) eq).2
    omega
  obtain ⟨j,f,ij,hit⟩ := H.drop i h x m e (fun r mr pr _ => iso r mr pr)
  have reg := s.2 j f ij.symm
  have r := reg
  unfold Reg at r
  have low : 2 ≤ b.C j := by
    obtain ⟨w,n⟩ := card_pos.mp (live f)
    have := bound f n
    have := b.bounds j f w n
    omega
  rcases hit with ⟨_,_⟩ | ⟨w,mw,r0,mr,ep,eq⟩
  · omega
  have := b.bounds i h w mw
  have := bound f mr
  have cj : b.C j = 3 := by omega
  have qw : b.q w = b.q y := by
    simp only [t,mem_insert,mem_singleton] at mw
    rcases mw with rfl|rfl|rfl <;> omega
  obtain ⟨u,mu,v,mv,f1,f2,f3,f4⟩ := three mr (reg.trans cj)
  have := threeSum f f1 f2 f3 f4
  have := b.bounds j f u mu
  have := b.bounds j f v mv
  have := b.D j f
  have neq : b.q u ≠ b.q v := fun ev =>
    f3 (regSimple f reg u mu v mv (by omega) ev)
  have qsum : b.q u + b.q v = 3 := by omega
  have qy : b.q y ≤ 2 := (b.bounds i h y my).2.1
  have qq : b.q r0 + 3 = 1 + b.q y + b.q y := by omega
  have := b.bounds j f r0 mr
  omega

theorem impossible (H : b.Stuck) (start : r ∈ b.I) : False := by
  obtain ⟨i,h,a⟩ := exceptional H start
  obtain ⟨u,j,f,reg,t,v⟩ := both H h a
  have c := nozero H h a
  have s := (exc H h a).1
  rcases t with ⟨_,_⟩|⟨x,m,y,n,g,q⟩
  · omega
  rcases v with ⟨_,_⟩|⟨w,mw,z,nz,g',q'⟩
  · omega
  have := b.bounds j f x m
  have := b.bounds j f w mw
  have := b.bounds i h y n
  have := b.bounds i h z nz
  have := b.D i h
  have := bound f m
  have := bound h n
  have := b.pos
  by_cases e : b.C i = 1
  · obtain ⟨_,_,_⟩ := repeatTwo h u (by omega) n
    obtain ⟨_,_,_⟩ := repeatTwo h u (by omega) nz
    have xw := atMostOne f m mw (by omega)
    rw [xw] at q
    omega
  have c2 : b.C i = 2 := by omega
  by_cases A : b.A = 4
  · exact fourCase H h a c2 u A nz (by omega) (by omega) (by omega)
  have xw := atMostOne f m mw (by omega)
  rw [xw] at q
  have yz : y ≠ z := by rintro rfl; omega
  obtain ⟨s1,m1,s2,m2,l1,l2,l3,js⟩ := three n (by omega)
  have sh := threeSum h l1 l2 l3 js
  simp only [js,mem_insert,mem_singleton,Ne.symm yz,false_or] at nz
  apply u
  intro r mr t mt pr qr
  simp only [js,mem_insert,mem_singleton] at mr mt
  rcases nz with rfl | rfl <;> rcases mr with rfl|rfl|rfl <;>
    rcases mt with rfl|rfl|rfl <;> first | rfl | omega

end Board
end Four1908

namespace Four1908
open Finset SimpleGraph Route1908 OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U : Finset V} {c i j x y z w a r : V} {t : ℕ}
noncomputable section

def kids (G : SimpleGraph V) (S : Finset V) (c i : V) :=
  S.filter fun x => G.dist i x = 1 ∧ G.dist c i + 1 = G.dist c x
def line (G : SimpleGraph V) (c x : V) (n : ℕ) (W : Finset V) :=
  W.filter fun w => G.dist x w = n ∧ G.dist c x + n = G.dist c w
def cnt (G : SimpleGraph V) (c x : V) (n : ℕ) (W : Finset V) :=
  (line G c x n W).card
def bit (W : Finset V) (x : V) : ℕ := if x ∈ W then 1 else 0
def row (G : SimpleGraph V) (W : Finset V) (x : V) (t : ℕ) :=
  (W.val.map (G.dist x)).count t

lemma kid (h : x ∈ kids G S c i) :
    x ∈ S ∧ G.Adj i x ∧ G.dist c i+1 = G.dist c x :=
  ⟨(mem_filter.mp h).1,dist_eq_one_iff_adj.mp (mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩

lemma cone (T : G.IsTree) (h : x ∈ kids G S c i) (w : V) :
    G.dist x w + 1 = G.dist i w ↔ G.dist c x + G.dist x w = G.dist c w := by
  obtain ⟨_,e,d⟩ := kid h
  constructor
  · intro l
    have q : G.dist i c + 1 = G.dist x c := by rw [dist_comm (u:=i),dist_comm (u:=x)]; exact d
    have := across T e q l
    rw [dist_comm (u:=i) (v:=c)] at this
    omega
  · intro l
    have := T.connected.dist_triangle (u:=c) (v:=i) (w:=w)
    rcases dirs T e w with k|k <;> omega

lemma zero (T : G.IsTree) (c x : V) (W : Finset V) :
    cnt G c x 0 W = bit W x := by
  unfold cnt line bit
  rw [show (W.filter fun w => G.dist x w = 0 ∧ G.dist c x + 0 = G.dist c w) = W.filter (fun w => w = x) by
    ext w; simp [T.connected.dist_eq_zero_iff]; grind]
  rw [filter_eq']; split <;> simp_all
lemma smallBit (W : Finset V) (x : V) : bit W x ≤ 1 := by unfold bit; split <;> decide

lemma rowCount (W : Finset V) (x : V) (t : ℕ) :
    row G W x t = ∑ w ∈ W, if G.dist x w = t then 1 else 0 := by
  rw [row,Multiset.count_map,← Finset.filter_val,← Finset.card_def,← sum_filter]
  simp [eq_comm]
lemma cntSum (W : Finset V) (c x : V) (t : ℕ) :
    cnt G c x t W = ∑ w ∈ W, if G.dist x w = t ∧ G.dist c x + t = G.dist c w then 1 else 0 := by
  rw [← sum_filter]
  simp [cnt,line]

lemma edgeRow (T : G.IsTree) (h : x ∈ kids G S c i) (W : Finset V) (n : ℕ) :
    row G W x (n+2) + cnt G c x n W = row G W i (n+1) + cnt G c x (n+2) W := by
  simp only [rowCount,cntSum,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  have := cone T h w
  have := dirs T (kid h).2.1 w
  split_ifs <;> omega

lemma edgeOne (T : G.IsTree) (h : x ∈ kids G S c i) (W : Finset V) :
    row G W x 1 = row G W i 0 + cnt G c x 1 W := by
  simp only [rowCount,cntSum,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  have := cone T h w
  have := dirs T (kid h).2.1 w
  split_ifs <;> omega

lemma rowZero (T : G.IsTree) (W : Finset V) (x : V) :
    row G W x 0 = bit W x := by
  rw [← zero T x,rowCount,cntSum]
  apply sum_congr rfl
  intro w _
  simp only [dist_self]; split_ifs <;> omega

def Base (G : SimpleGraph V) (S : Finset V) (c : V) :=
  c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S

lemma down (T : G.IsTree) (H : Base G S c) (m : w ∈ S)
    (e : G.dist c i + G.dist i w = G.dist c w) (l : 1 ≤ G.dist i w) :
    ∃ x ∈ kids G S c i, G.dist x w + 1 = G.dist i w := by
  obtain ⟨x,a,d⟩ := atDist T i w l
  have := T.connected.dist_triangle (u:=c) (v:=i) (w:=x)
  have := T.connected.dist_triangle (u:=c) (v:=x) (w:=w)
  exact ⟨x,mem_filter.mpr ⟨H.2 w m x (by omega),a,by omega⟩,by omega⟩

lemma tally (T : G.IsTree) (H : Base G S c) (s : W ⊆ S) (i : V) (n : ℕ) :
    ∑ x ∈ kids G S c i, cnt G c x n W = cnt G c i (n+1) W := by
  let f := fun x => line G c x n W
  have d : (↑(kids G S c i) : Set V).PairwiseDisjoint f := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro w p q
    obtain ⟨_,px,lx⟩ := mem_filter.mp p
    obtain ⟨_,py,ly⟩ := mem_filter.mp q
    have l := (cone T hx w).mpr (by omega)
    have r := (cone T hy w).mpr (by omega)
    have := other_branch_in_side T (kid hx).2.1 (kid hy).2.1 ne r
    omega
  change ∑ x ∈ kids G S c i, (f x).card = _
  rw [← card_biUnion d]
  apply congrArg Finset.card
  ext w
  rw [mem_biUnion,line,mem_filter]
  constructor
  · rintro ⟨x,m,p⟩
    obtain ⟨u,b,l⟩ := mem_filter.mp p
    have := (kid m).2.2
    have := (cone T m w).mpr (by omega)
    exact ⟨u,by omega,by omega⟩
  · rintro ⟨m,r,e⟩
    obtain ⟨x,a,p⟩ := down T H (s m) (i:=i) (by omega) (by omega)
    have := (kid a).2.2
    exact ⟨x,a,mem_filter.mpr ⟨m,by omega,by omega⟩⟩

lemma tailZero (hi : ∀ x ∈ W, G.dist c x ≤ 4) (l : 4 < G.dist c i + t) :
    cnt G c i t W = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w m
  obtain ⟨u,_,d⟩ := mem_filter.mp m
  have := hi w u
  omega

lemma rowFirst (T : G.IsTree) (m : i ∈ kids G S c z) (n : j ∈ kids G S c z)
    (h : ∀ t, cnt G c i t W = cnt G c j t W) :
    W.val.map (G.dist i) = W.val.map (G.dist j) := by
  apply Multiset.ext.mpr
  intro t
  change row G W i t = row G W j t
  match t with
  | 0 => rw [rowZero T,rowZero T,← zero T c,← zero T c,h]
  | 1 => rw [edgeOne T m,edgeOne T n,h]
  | t+2 =>
    have := edgeRow T m W t
    have := edgeRow T n W t
    have := h t
    have := h (t+2)
    omega

lemma rowSecond (T : G.IsTree) (m : i ∈ kids G S c c) (n : j ∈ kids G S c c)
    (u : x ∈ kids G S c i) (v : y ∈ kids G S c j) (e : bit W x = bit W y)
    (h : ∀ t, cnt G c i t W + cnt G c x (t+1) W =
      cnt G c j t W + cnt G c y (t+1) W) :
    W.val.map (G.dist x) = W.val.map (G.dist y) := by
  apply Multiset.ext.mpr
  intro t
  change row G W x t = row G W y t
  match t with
  | 0 => rw [rowZero T,rowZero T,e]
  | 1 =>
    rw [edgeOne T u,edgeOne T v,rowZero T,rowZero T,← zero T c,← zero T c]
    exact h 0
  | 2 =>
    have l := edgeRow T u W 0
    have r := edgeRow T v W 0
    rw [zero T,edgeOne T m] at l
    rw [zero T,edgeOne T n] at r
    have := h 1
    simp only [Nat.reduceAdd] at *
    omega
  | t+3 =>
    have := edgeRow T u W (t+1)
    have := edgeRow T v W (t+1)
    have := edgeRow T m W t
    have := edgeRow T n W t
    have := h t
    have := h (t+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega

lemma total01 {K : Finset V} {f : V → ℕ} (s : ∀ z ∈ K, f z ≤ 1) :
    ∑ z ∈ K, f z = (K.filter fun z => f z = 1).card := by
  have e := sum_boole (R:=ℕ) (fun z => f z = 1) K
  rw [Nat.cast_id] at e
  rw [← e]
  apply sum_congr rfl
  intro z m
  have := s z m
  split <;> omega

lemma digits {K : Finset V} {f g : V → ℕ}
    (s : ∀ z ∈ K, f z ≤ 1) (t : ∀ z ∈ K, g z ≤ 1)
    (ed : ∀ x ∈ K, ∀ y ∈ K, f x = f y → g x = g y → x = y) :
    ∑ z ∈ K, f z ≤ 2 ∧ ∑ z ∈ K, f z ≤ ∑ z ∈ K, g z + 1 := by
  let L := K.filter fun z => f z = 1
  have q : ∀ i, (L.filter (fun z => g z = i)).card ≤ 1 := by
    intro i
    apply card_le_one.mpr
    intro x m y n
    simp only [L,mem_filter] at m n
    exact ed x m.1.1 y n.1.1 (m.1.2.trans n.1.2.symm) (m.2.trans n.2.symm)
  have r : L.filter (fun z => g z ≠ 1) = L.filter (fun z => g z = 0) := by
    ext z
    simp only [mem_filter]
    refine and_congr_right fun m => ?_
    have := t z (mem_filter.mp m).1
    omega
  have h := card_filter_add_card_filter_not (s:=L) (fun z => g z = 1)
  rw [r] at h
  have k : (L.filter fun z => g z = 1).card ≤ (K.filter fun z => g z = 1).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  rw [total01 s,total01 t]
  change L.card ≤ _ ∧ L.card ≤ _
  have := q 0
  have := q 1
  omega

structure Data (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (A B : ℕ) : Prop where
  tree : G.IsTree
  good : Good G S c 3 W
  live : 0 < A
  same : ∀ i ∈ S, G.Adj c i → label G c 3 W i = (A,B)
  fork : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj c a ∧ G.Adj c b

variable {A B : ℕ}

lemma atOne (m : i ∈ kids G S c c) : G.dist c i = 1 := (mem_filter.mp m).2.1
lemma atTwo (m : i ∈ kids G S c c) (u : x ∈ kids G S c i) :
    G.dist c x = 2 := by have := atOne m; have := (kid u).2.2; omega
lemma atThree (m : i ∈ kids G S c c) (u : x ∈ kids G S c i) (v : z ∈ kids G S c x) :
    G.dist c z = 3 := by have := atTwo m u; have := (kid v).2.2; omega

namespace Data
variable (D : Data G S c W A B)
include D

lemma hi : ∀ x ∈ W, G.dist c x ≤ 4 := fun x m => D.good.2.1 x (D.good.2.2.1 m)
lemma tip (m : i ∈ kids G S c c) (u : x ∈ kids G S c i) (v : z ∈ kids G S c x) :
    cnt G c z 1 W ≤ 1 := by
  apply card_le_one.mpr
  intro a ma b mb
  obtain ⟨ha,da,ea⟩ := mem_filter.mp ma
  obtain ⟨hb,db,eb⟩ := mem_filter.mp mb
  have fa : a ∈ kids G S c z := mem_filter.mpr ⟨D.good.2.2.1 ha,da,ea⟩
  have fb : b ∈ kids G S c z := mem_filter.mpr ⟨D.good.2.2.1 hb,db,eb⟩
  have := atThree m u v
  apply D.good.2.2.2.1 a (kid fa).1 b (kid fb).1 (by omega)
  apply rowFirst D.tree fa fb
  intro t
  cases t with
  | zero => rw [zero D.tree,zero D.tree]; simp [bit,ha,hb]
  | succ t => rw [tailZero D.hi (by omega : 4 < G.dist c a + (t+1)),
                 tailZero D.hi (by omega : 4 < G.dist c b + (t+1))]

lemma bounds (m : i ∈ kids G S c c) (u : x ∈ kids G S c i) :
    cnt G c x 2 W ≤ 2 ∧ cnt G c x 1 W ≤ 2 ∧
    cnt G c x 2 W ≤ cnt G c x 1 W+1 ∧ cnt G c x 1 W ≤ cnt G c x 2 W+1 := by
  have b : Base G S c := D.good.1
  have s := D.good.2.2.1
  have t : ∀ y ∈ kids G S c x, cnt G c y 0 W ≤ 1 := by
    intro y _
    rw [zero D.tree]
    exact smallBit W y
  have l : ∀ y ∈ kids G S c x, ∀ z ∈ kids G S c x,
      cnt G c y 1 W = cnt G c z 1 W → cnt G c y 0 W = cnt G c z 0 W → y = z := by
    intro y my z mz a e
    have := atThree m u my
    have := atThree m u mz
    apply D.good.2.2.2.1 y (kid my).1 z (kid mz).1 (by omega)
    apply rowFirst D.tree my mz
    intro t
    match t with
    | 0 => exact e
    | 1 => exact a
    | t+2 => rw [tailZero D.hi (by omega : 4 < G.dist c y + (t+2)),
                 tailZero D.hi (by omega : 4 < G.dist c z + (t+2))]
  have q := digits (fun y my => D.tip m u my) t l
  have r := digits t (fun y my => D.tip m u my) (fun y my z mz e a => l y my z mz a e)
  rw [← tally D.tree b s x 1,← tally D.tree b s x 0]
  exact ⟨q.1,r.1,q.2,r.2⟩

omit D in
lemma labelEq (m : i ∈ kids G S c c) (n : ℕ) :
    ((U.filter fun w => G.dist i w+1 = G.dist c w).val.map (G.dist c)).count (n+1) =
    cnt G c i n U := by
  rw [Multiset.count_map,← Finset.filter_val,← Finset.card_def]
  apply congrArg Finset.card
  ext w
  simp only [line,mem_filter]
  have := atOne m
  constructor
  · rintro ⟨⟨a,b⟩,d⟩; exact ⟨a,by omega,by omega⟩
  · rintro ⟨a,b,d⟩; exact ⟨⟨a,by omega⟩,by omega⟩

lemma high (m : i ∈ kids G S c c) : cnt G c i 3 W = A ∧ cnt G c i 2 W = B := by
  have e := D.same i (kid m).1 (kid m).2.1
  unfold label at e
  dsimp only at e
  rw [labelEq m 3,labelEq m 2] at e
  exact Prod.mk.inj e

lemma oneRow (m : i ∈ kids G S c c) (n : j ∈ kids G S c c)
    (e : cnt G c i 1 W = cnt G c j 1 W) (d : bit W i = bit W j) : i = j := by
  have := atOne m
  have := atOne n
  apply D.good.2.2.2.1 i (kid m).1 j (kid n).1 (by omega)
  apply rowFirst D.tree m n
  intro t
  match t with
  | 0 => rw [zero D.tree,zero D.tree,d]
  | 1 => exact e
  | 2 => exact (D.high m).2.trans (D.high n).2.symm
  | 3 => exact (D.high m).1.trans (D.high n).1.symm
  | t+4 => rw [tailZero D.hi (by omega : 4 < G.dist c i + (t+4)),
               tailZero D.hi (by omega : 4 < G.dist c j + (t+4))]

lemma twoRow (m : i ∈ kids G S c c) (n : j ∈ kids G S c c)
    (u : x ∈ kids G S c i) (v : y ∈ kids G S c j)
    (e : cnt G c i 1 W + cnt G c x 2 W = cnt G c j 1 W + cnt G c y 2 W)
    (d : bit W i + cnt G c x 1 W = bit W j + cnt G c y 1 W)
    (a : bit W x = bit W y) : i = j ∧ x = y := by
  have := atTwo m u
  have := atTwo n v
  have := atOne m
  have := atOne n
  have l : x = y := by
    apply D.good.2.2.2.1 x (kid u).1 y (kid v).1 (by omega)
    apply rowSecond D.tree m n u v a
    intro t
    match t with
    | 0 => rw [zero D.tree,zero D.tree]; exact d
    | 1 => exact e
    | 2 =>
      rw [tailZero D.hi (by omega : 4 < G.dist c x + (2+1)),
          tailZero D.hi (by omega : 4 < G.dist c y + (2+1)),(D.high m).2,(D.high n).2]
    | 3 =>
      rw [tailZero D.hi (by omega : 4 < G.dist c x + (3+1)),
          tailZero D.hi (by omega : 4 < G.dist c y + (3+1)),(D.high m).1,(D.high n).1]
    | t+4 =>
      rw [tailZero D.hi (by omega : 4 < G.dist c x + (t+4+1)),
          tailZero D.hi (by omega : 4 < G.dist c y + (t+4+1)),
          tailZero D.hi (by omega : 4 < G.dist c i + (t+4)),
          tailZero D.hi (by omega : 4 < G.dist c j + (t+4))]
  subst y
  exact ⟨D.oneRow m n (by omega) (by omega),rfl⟩

omit D in
lemma pay (T : G.IsTree) (H : Base G S c) (s : U ⊆ S) (i : V) :
    ∑ x ∈ kids G S c i, bit U x = cnt G c i 1 U := by
  rw [← tally T H s i 0]
  apply sum_congr rfl
  intro x _
  rw [zero T]

omit D in
lemma start (m : i ∈ S) (e : G.Adj c i) : i ∈ kids G S c c := by
  apply mem_filter.mpr
  exact ⟨m,dist_eq_one_iff_adj.mpr e,by rw [dist_self,dist_eq_one_iff_adj.mpr e]⟩

def board (D : Data G S c W A B) : Board V where
  I := kids G S c c
  J := kids G S c
  A := A
  B := B
  p := fun x => cnt G c x 2 W
  q := fun x => cnt G c x 1 W
  d := bit W
  e := bit W
  C := fun i => cnt G c i 1 W
  pos := D.live
  other := by
    intro i _
    obtain ⟨a,m,b,n,u,v,w⟩ := D.fork
    by_cases e : i = a
    · exact ⟨b,start n w,e.symm ▸ u⟩
    · exact ⟨a,start m v,e⟩
  D := fun i _ => smallBit _ _
  E := fun _ _ _ _ => smallBit _ _
  sumC := fun i _ => pay D.tree D.good.1 D.good.2.2.1 i
  sumA := fun i m => (tally D.tree D.good.1 D.good.2.2.1 i 2).trans (D.high m).1
  sumB := fun i m => (tally D.tree D.good.1 D.good.2.2.1 i 1).trans (D.high m).2
  bounds := fun _ m _ u => D.bounds m u
  first := fun _ m _ n => D.oneRow m n
  second := fun _ m _ n _ u _ v => D.twoRow m n u v

omit D in
lemma which (T : G.IsTree) (m : i ∈ kids G S c c) (u : x ∈ kids G S c i) (w : V) :
    G.dist i w + 1 = G.dist c w ∧ G.dist x w + 1 = G.dist i w ↔
    G.dist c x + G.dist x w = G.dist c w := by
  rw [← cone T u w]
  have := atTwo m u
  have := atOne m
  have q := (cone T u w).mp
  constructor
  · exact And.right
  intro k
  have := q k
  exact ⟨by omega,k⟩

omit D in
lemma partOne (T : G.IsTree) (m : i ∈ kids G S c c) (l : G.dist i a+1 = G.dist c a)
    (n : ℕ) : part G U c a (n+1) 0 = cnt G c i n U := by
  rw [part_zero T (kid m).2.1 l,labelEq m]

omit D in
lemma partTwo (T : G.IsTree) (m : i ∈ kids G S c c) (u : x ∈ kids G S c i)
    (l : G.dist i a+1 = G.dist c a) (p : G.dist x a+1 = G.dist i a)
    (n : ℕ) : part G U c a n 1 = cnt G c x n U := by
  rw [second T (kid m).2.1 l (kid u).2.1 p,Multiset.count_map,← Finset.filter_val,← Finset.card_def]
  apply congrArg Finset.card
  ext w
  simp only [line,mem_filter,which T m u]
  have := atTwo m u
  constructor
  · rintro ⟨⟨a,b⟩,d⟩; exact ⟨a,by omega,by omega⟩
  · rintro ⟨a,b,d⟩; exact ⟨⟨a,by omega⟩,by omega⟩

omit D in
lemma uniq (T : G.IsTree) (m : i ∈ kids G S c r) (n : j ∈ kids G S c r)
    (u : G.dist i w + 1 = G.dist r w) (v : G.dist j w + 1 = G.dist r w) : i = j := by
  by_contra ne
  have := other_branch_in_side T (kid m).2.1 (kid n).2.1 ne v
  omega

omit D in
lemma parallel (T : G.IsTree) (ms : w ∈ S) (m : i ∈ kids G S c c)
    (u : x ∈ kids G S c i) (l : G.dist i a+1 = G.dist c a) (p : G.dist x a+1 = G.dist i a)
    (d : G.dist c w ≤ 2) (ni : w ≠ i) (nx : w ≠ x) :
    G.dist a w = if w ∈ kids G S c i then G.dist c a else G.dist c a + G.dist c w := by
  have := atOne m
  have ei := (kid m).2.1
  rcases dirs T ei w with f|f
  · have nw : w ∉ kids G S c i := by
      intro q
      have := (mem_filter.mp q).2.1
      have := (kid q).2.2
      omega
    rw [if_neg nw,across T ei.symm l f]
    omega
  have nw : w ∈ kids G S c i := by
    have n : G.dist i w ≠ 0 := fun h => ni (T.connected.dist_eq_zero_iff.mp h).symm
    exact mem_filter.mpr ⟨ms,by omega,by omega⟩
  have q := other_branch_in_side T (kid u).2.1 (kid nw).2.1 nx.symm
    (x:=w) (by rw [dist_self,(mem_filter.mp nw).2.1])
  rw [if_pos nw,across T (kid u).2.1.symm p q]
  have := (mem_filter.mp nw).2.1
  omega

omit D in
lemma fixedCnt (h : ∀ w, 3 ≤ G.dist c w → (w ∈ U ↔ w ∈ W)) (d : 3 ≤ G.dist c x + t) :
    cnt G c x t U = cnt G c x t W := by
  unfold cnt
  apply congrArg Finset.card
  ext w
  simp only [line,mem_filter]
  by_cases e : G.dist c x + t = G.dist c w
  · rw [h w (by omega)]
  · simp [e]

lemma transfer (s : U ⊆ S) (ma : a ∈ S) (mr : r ∈ S) (e : G.dist c a = G.dist c r)
    (eq : U.val.map (G.dist a) = U.val.map (G.dist r))
    (safe : ∀ w ∈ S, ¬(w ∈ U ↔ w ∈ W) → G.dist a w = G.dist r w) : a = r := by
  have sub : ∀ L : Finset V, L ⊆ S →
      (∀ w ∈ L, ¬(w ∈ U ↔ w ∈ W)) → L.val.map (G.dist a) = L.val.map (G.dist r) := by
    intro L ls h
    exact Multiset.map_congr rfl fun w m => safe w (ls m) (h w m)
  have u := sub (U \ W) (sdiff_subset.trans s) (by intro w m; simp only [mem_sdiff] at m; tauto)
  have v := sub (W \ U) (sdiff_subset.trans D.good.2.2.1)
    (by intro w m; simp only [mem_sdiff] at m; tauto)
  have both (X Y : Finset V) : X.val = (X \ Y).val + (X ∩ Y).val := by
    let ds : Disjoint (X \ Y) (X ∩ Y) := disjoint_sdiff_self_left.mono_right inter_subset_right
    change X.val = ((X \ Y).disjUnion (X ∩ Y) ds).val
    congr 1
    ext
    simp only [mem_disjUnion,mem_sdiff,mem_inter]
    tauto
  rw [both U W,Multiset.map_add,Multiset.map_add,u] at eq
  apply D.good.2.2.2.1 a ma r mr e
  rw [both W U,inter_comm W U,Multiset.map_add,Multiset.map_add,v,add_left_cancel eq]

omit D in
def preserve (G : SimpleGraph V) (S : Finset V) (c : V) (U W : Finset V) (i : V) :=
  (i ∈ U ↔ i ∈ W) ∧ ∀ x ∈ kids G S c i, (x ∈ U ↔ x ∈ W)

omit D in
def clash (G : SimpleGraph V) (c : V) (S W U : Finset V) (i j : V) :=
  (cnt G c i 1 U = cnt G c j 1 U ∧ bit U i = bit U j) ∨
  ∃ x ∈ kids G S c i, ∃ y ∈ kids G S c j,
    cnt G c i 1 U + cnt G c x 2 W = cnt G c j 1 U + cnt G c y 2 W ∧
    bit U i + cnt G c x 1 W = bit U j + cnt G c y 1 W

omit D in
lemma clash_symm (t : clash G c S W U i j) : clash G c S W U j i := by
  rcases t with ⟨h,e⟩|⟨x,m,y,n,u,v⟩
  · exact .inl ⟨h.symm,e.symm⟩
  · exact .inr ⟨y,n,x,m,u.symm,v.symm⟩

omit D in
lemma pfix (h : preserve G S c U W i) : bit U i = bit W i := by
  simp [bit,h.1]

lemma cfix (s : U ⊆ S) (h : preserve G S c U W i) :
    cnt G c i 1 U = cnt G c i 1 W := by
  rw [← pay D.tree D.good.1 s,← pay D.tree D.good.1 D.good.2.2.1]
  exact sum_congr rfl fun x m => by simp only [bit,h.2 x m]

lemma valid (s : U ⊆ S) (fx : ∀ w, 3 ≤ G.dist c w → (w ∈ U ↔ w ∈ W))
    (internal : ∀ i ∈ kids G S c c, ∀ x ∈ kids G S c i, ∀ y ∈ kids G S c i,
      x ≠ y → cnt G c x 2 W = cnt G c y 2 W → cnt G c x 1 W = cnt G c y 1 W →
      (x ∈ U ↔ x ∈ W))
    (external : ∀ i ∈ kids G S c c, ∀ j ∈ kids G S c c, i ≠ j → clash G c S W U i j →
      preserve G S c U W i ∧ preserve G S c U W j) : ED G S c U := by
  intro a ma r mr e eq
  have T := D.tree
  have high : ∀ w ∈ U, G.dist c w ≤ 4 := fun w m => D.good.2.1 w (s m)
  have H : Base G S c := D.good.1
  by_cases small : G.dist c a = 0
  · exact (T.connected.dist_eq_zero_iff.mp small).symm.trans
      (T.connected.dist_eq_zero_iff.mp (e.symm.trans small))
  obtain ⟨i,m,l⟩ := down T H ma (i:=c) (by simp) (by omega)
  obtain ⟨j,n,k⟩ := down T H mr (i:=c) (by simp) (by omega)
  have q1 := two_levels T e eq (i:=1) high
  have q2 := two_levels T e eq (i:=2) (fun w mw => Nat.le_succ_of_le (high w mw))
  rw [partOne T m l 0,partOne T n k 0,zero T,zero T] at q1
  rw [partOne T m l 1,partOne T n k 1] at q2
  have mi := atOne m
  have nj := atOne n
  by_cases short : G.dist c a = 1
  · have ai := T.connected.dist_eq_zero_iff.mp (show G.dist i a = 0 by omega)
    have rj := T.connected.dist_eq_zero_iff.mp (show G.dist j r = 0 by omega)
    subst a r
    by_contra ne
    rw [part_end T (kid m).2.1 1 0,part_end T (kid n).2.1 1 0,add_zero,add_zero] at q1
    rw [part_end T (kid m).2.1 2 0,part_end T (kid n).2.1 2 0,add_zero,add_zero] at q2
    obtain ⟨o,p⟩ := external i m j n ne (.inl ⟨q2,q1⟩)
    rw [pfix o,pfix p] at q1
    rw [D.cfix s o,D.cfix s p] at q2
    exact ne (D.oneRow m n q2 q1)
  obtain ⟨x,u,hx⟩ := down T H ma (i:=i) (by omega) (by omega)
  obtain ⟨y,v,hy⟩ := down T H mr (i:=j) (by omega) (by omega)
  have dx := atTwo m u
  have dy := atTwo n v
  rw [partTwo T m u l hx,partTwo T n v k hy,
      fixedCnt fx (by omega : 3 ≤ G.dist c x + 1),
      fixedCnt fx (by omega : 3 ≤ G.dist c y + 1)] at q1
  rw [partTwo T m u l hx,partTwo T n v k hy,
      fixedCnt fx (by omega : 3 ≤ G.dist c x + 2),
      fixedCnt fx (by omega : 3 ≤ G.dist c y + 2)] at q2
  apply D.transfer s ma mr e eq
  intro w ms changed
  have low : G.dist c w ≤ 2 := by by_contra! hi; exact changed (fx w hi)
  by_cases ne : i = j
  · subst j
    by_cases wi : w = i
    · subst w; rw [dist_comm (u:=a),dist_comm (u:=r)]; omega
    by_cases xy : x = y
    · subst y
      by_cases wx : w = x
      · subst w; rw [dist_comm (u:=a),dist_comm (u:=r)]; omega
      rw [parallel T ms m u l hx low wi wx,parallel T ms m v k hy low wi wx,e]
    have px : w ≠ x := by
      rintro rfl
      exact changed (internal i m w u y v xy (by omega) (by omega))
    have py : w ≠ y := by
      rintro rfl
      exact changed (internal i m w v x u (Ne.symm xy) (by omega) (by omega))
    rw [parallel T ms m u l hx low wi px,parallel T ms m v k hy low wi py,e]
  obtain ⟨o,p⟩ := external i m j n ne (.inr ⟨x,u,y,v,q2,q1⟩)
  have wi : w ≠ i := by rintro rfl; exact changed o.1
  have wj : w ≠ j := by rintro rfl; exact changed p.1
  have ix : w ∉ kids G S c i := fun mw => changed (o.2 w mw)
  have jy : w ∉ kids G S c j := fun mw => changed (p.2 w mw)
  rw [parallel T ms m u l hx low wi (fun f => ix (f.symm ▸ u)),
      parallel T ms n v k hy low wj (fun f => jy (f.symm ▸ v)),if_neg ix,if_neg jy,e]

open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1

def Thin (_D : Data G S c W A B) := (score G S c 3 W).card ≤ 2

lemma uniqueBlank (low : D.Thin) (s : U ⊆ S) (out : c ∉ U)
    (fx : ∀ w, 3 ≤ G.dist c w → (w ∈ U ↔ w ∈ W)) (ed : ED G S c U)
    (m : x ∈ S) (n : y ∈ S) (l : G.dist c x = 2) (r : G.dist c y = 2)
    (p : x ∉ U) (q : y ∉ U) : x = y := by
  obtain ⟨a,ma,_,_,_,ea,_⟩ := D.fork
  obtain ⟨L,ls,⟨z,mz,ez,nz⟩,keep,el⟩ := firstBlank D.tree D.good.1 s ed ⟨a,ma,ea⟩
  have b := best D.tree D.good (ls.trans s) el (fun e => out (ls e)) (fun w hw =>
    Iff.trans ⟨fun mw => ls mw,fun mw => keep w mw (by omega)⟩ (fx w hw))
  have dz := dist_eq_one_iff_adj.mpr ez
  by_contra ne
  have sub : ({z,x,y} : Finset V) ⊆ score G S c 3 L := by
    intro w mw
    simp only [mem_insert,mem_singleton] at mw
    apply mem_filter.mpr
    rcases mw with rfl|rfl|rfl
    · exact ⟨mem_sdiff.mpr ⟨mz,nz⟩,by omega,by omega⟩
    · exact ⟨mem_sdiff.mpr ⟨m,fun e => p (ls e)⟩,by omega,by omega⟩
    · exact ⟨mem_sdiff.mpr ⟨n,fun e => q (ls e)⟩,by omega,by omega⟩
  have z1 : z ≠ x := by rintro rfl; omega
  have z2 : z ≠ y := by rintro rfl; omega
  have h := card_le_card sub
  simp only [card_insert_of_notMem (show z ∉ ({x,y} : Finset V) by simp [z1,z2]),
    card_insert_of_notMem (show x ∉ ({y} : Finset V) by simp [ne]),card_singleton] at h
  unfold Thin at low
  omega

lemma regular (h : i ∈ kids G S c c) :
    D.board.Reg i ↔ ∀ x ∈ kids G S c i, x ∈ W := by
  constructor
  · intro g x m
    have p : bit W x = 1 := Board.marked (b:=D.board) h g m
    by_contra ne
    simp [bit,ne] at p
  · intro g
    change (kids G S c i).card = cnt G c i 1 W
    rw [← pay D.tree D.good.1 D.good.2.2.1]
    symm
    calc
      _ = ∑ _x ∈ kids G S c i, (1:ℕ) := sum_congr rfl fun x m => by simp [bit,g x m]
      _ = _ := by simp

lemma size (low : D.Thin) (h : i ∈ kids G S c c) :
    (D.board.J i).card = D.board.C i ∨
    (D.board.J i).card = D.board.C i+1 ∧ ∀ j ∈ D.board.I, j ≠ i → D.board.Reg j := by
  by_cases p : D.board.Reg i
  · exact .inl p
  rw [D.regular h] at p
  push Not at p
  obtain ⟨x,m,a⟩ := p
  have dx := atTwo h m
  have force : ∀ y ∈ S, G.dist c y = 2 → y ≠ x → y ∈ W := by
    intro y n d ne
    by_contra b
    exact ne (D.uniqueBlank low D.good.2.2.1 (root_out D.good (by decide)) (by simp)
      D.good.2.2.2.1 n (kid m).1 d dx b a)
  right
  constructor
  · change (kids G S c i).card = cnt G c i 1 W + 1
    rw [← pay D.tree D.good.1 D.good.2.2.1,← add_sum_erase _ _ m]
    have sum : ∑ y ∈ (kids G S c i).erase x, bit W y = ((kids G S c i).erase x).card := by
      calc
        _ = ∑ _y ∈ (kids G S c i).erase x, (1:ℕ) := by
          apply sum_congr rfl
          intro y n
          obtain ⟨ne,g⟩ := mem_erase.mp n
          simp [bit,force y (kid g).1 (atTwo h g) ne]
        _ = _ := by simp
    rw [sum,card_erase_of_mem m,show bit W x = 0 by simp [bit,a]]
    have := card_pos.mpr ⟨x,m⟩
    omega
  · intro j g ne
    apply (D.regular g).mpr
    intro y n
    apply force y (kid n).1 (atTwo g n)
    rintro rfl
    exact ne (uniq D.tree g h (w:=y) (by rw [(mem_filter.mp n).2.1,dx])
      (by rw [(mem_filter.mp m).2.1,dx]))

omit D in
lemma exclusive (T : G.IsTree) (h : i ∈ kids G S c c) (g : j ∈ kids G S c c)
    (ne : j ≠ i) (m : x ∈ kids G S c j) : x ∉ kids G S c i := by
  intro n
  have := atTwo g m
  exact ne (uniq T g h (w:=x) (by rw [(mem_filter.mp m).2.1,this])
    (by rw [(mem_filter.mp n).2.1,this]))

lemma hit (s : U ⊆ S) (p : preserve G S c U W j)
    {d k : ℕ} (a : cnt G c i 1 U = k) (l : bit U i = d)
    (cl : clash G c S W U i j) : D.board.Hit i j k d := by
  unfold clash at cl
  rw [D.cfix s p,pfix p,a,l] at cl
  exact cl

lemma forced (s : U ⊆ S) (fx : ∀ w, 3 ≤ G.dist c w → (w ∈ U ↔ w ∈ W))
    (bad : ¬ ED G S c U) (_h : i ∈ kids G S c c)
    (inner : ∀ x ∈ kids G S c i, ∀ y ∈ kids G S c i, x ≠ y →
      cnt G c x 2 W = cnt G c y 2 W → cnt G c x 1 W = cnt G c y 1 W →
      (x ∈ U ↔ x ∈ W))
    (outer : ∀ j ∈ kids G S c c, i ≠ j → preserve G S c U W j)
    {d k : ℕ} (a : cnt G c i 1 U = k) (l : bit U i = d) :
    ∃ j ∈ D.board.I, i ≠ j ∧ D.board.Hit i j k d := by
  by_contra ex
  apply bad
  apply D.valid s fx
  · intro j g x m y n xy p q
    by_cases e : i = j
    · subst j; exact inner x m y n xy p q
    exact (outer j g e).2 x m
  · intro j g r f ne cl
    by_cases e : i = j
    · subst j
      exact False.elim (ex ⟨r,f,ne,D.hit s (outer r f ne) a l cl⟩)
    by_cases v : i = r
    · subst r
      exact False.elim (ex ⟨j,g,e,D.hit s (outer j g e) a l (clash_symm cl)⟩)
    exact ⟨outer j g e,outer r f v⟩

omit D in
def wipe (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (i : V) :=
  W \ insert i (kids G S c i)

omit D in
lemma wipe_not (h : x ∈ kids G S c i) : x ∉ wipe G S c W i :=
  fun m => (mem_sdiff.mp m).2 (mem_insert_of_mem h)

omit D in
lemma wipeFixed (h : i ∈ kids G S c c) (w : V) (d : 3 ≤ G.dist c w) :
    w ∈ wipe G S c W i ↔ w ∈ W := by
  refine mem_sdiff.trans (and_iff_left ?_)
  intro m
  rcases mem_insert.mp m with rfl|m
  · have := atOne h; omega
  · have := atTwo h m; omega

omit D in
lemma wipePres (T : G.IsTree) (h : i ∈ kids G S c c) (g : j ∈ kids G S c c)
    (ne : i ≠ j) : preserve G S c (wipe G S c W i) W j := by
  have l := atOne g
  refine ⟨mem_sdiff.trans (and_iff_left ?_),?_⟩
  · intro v
    rcases mem_insert.mp v with rfl|m
    · contradiction
    · have := atTwo h m; omega
  · intro y n
    refine mem_sdiff.trans (and_iff_left ?_)
    intro v
    rcases mem_insert.mp v with rfl|m
    · have := atTwo g n; have := atOne h; omega
    exact exclusive T h g ne.symm n m

omit D in
lemma insertPres (m : preserve G S c U W j) (g : j ∈ kids G S c c)
    (h : i ∈ kids G S c c) (ne : i ≠ j) : preserve G S c (insert i U) W j := by
  refine ⟨by simpa [ne.symm] using m.1,?_⟩
  intro x n
  have e : x ≠ i := by rintro rfl; have := atTwo g n; have := atOne h; omega
  simpa [e] using m.2 x n

lemma nilCount (_h : i ∈ kids G S c c) (s : U ⊆ S) (n : ∀ x ∈ kids G S c i, x ∉ U) :
    cnt G c i 1 U = 0 := by
  rw [← pay D.tree D.good.1 s]
  exact sum_eq_zero fun x m => by simp [bit,n x m]

lemma get_mark (h : i ∈ kids G S c c) (p : 0 < cnt G c i 1 W) :
    ∃ x ∈ kids G S c i, x ∈ W := by
  by_contra! n
  exact p.ne' (D.nilCount h D.good.2.2.1 n)

lemma clear (low : D.Thin) (h : i ∈ kids G S c c) (p : 0 < cnt G c i 1 W)
    (simpI : D.board.Simple i) (d : ℕ) (dl : d ≤ 1)
    (fee : d = 0 ∨ 2 ≤ D.board.C i ∨ ∃ j ∈ D.board.I, ¬D.board.Reg j) :
    ∃ j ∈ D.board.I, i ≠ j ∧ D.board.Hit i j 0 d := by
  let L := wipe G S c W i
  let R := if d = 0 then L else insert i L
  have mi := atOne h
  have ls : L ⊆ W := sdiff_subset
  have s : R ⊆ S := by
    unfold R
    split
    · exact ls.trans D.good.2.2.1
    exact insert_subset (kid h).1 (ls.trans D.good.2.2.1)
  have l : bit R i = d := by
    have z : i ∉ L := fun m => (mem_sdiff.mp m).2 (mem_insert_self _ _)
    by_cases a : d = 0
    · simp [R,a,bit,z]
    · simp [R,bit,show d = 1 by omega]
  have out : c ∉ R := by
    have z : c ∉ L := fun m => root_out D.good (by decide) (ls m)
    have ci : c ≠ i := by rintro rfl; simp at mi
    unfold R
    split <;> simp [ci,z]
  have fx : ∀ w, 3 ≤ G.dist c w → (w ∈ R ↔ w ∈ W) := by
    intro w v
    have ne : w ≠ i := by rintro rfl; omega
    unfold R
    split <;> simpa [ne] using (wipeFixed (W:=W) h w v)
  have free : ∀ x ∈ kids G S c i, x ∉ R := by
    intro x m
    have ne : x ≠ i := by rintro rfl; have := atTwo h m; omega
    unfold R
    split <;> simpa [ne] using (wipe_not (W:=W) m)
  obtain ⟨x,m,xw⟩ := D.get_mark h p
  have bad : ¬ED G S c R := by
    intro ed
    have only : ∀ y ∈ S, G.dist c y = 2 → y ∉ R → x = y :=
      fun y n v z => D.uniqueBlank low s out fx ed (kid m).1 n (atTwo h m) v (free x m) z
    rcases fee with f|f|⟨j,g,nr⟩
    · have rs : R ⊆ W := by simpa [R,f] using ls
      have rlt := card_lt_card (show R ⊂ W from ⟨rs,fun le => free x m (le xw)⟩)
      exact (not_lt_of_ge (D.good.2.2.2.2 R s ed fx)) rlt
    · have lc : (kids G S c i).card ≤ 1 :=
        card_le_one.mpr (fun y n z b => (only y (kid n).1 (atTwo h n) (free y n)).symm.trans
          (only z (kid b).1 (atTwo h b) (free z b)))
      have t := (D.size low h)
      change 2 ≤ cnt G c i 1 W at f
      change (kids G S c i).card = cnt G c i 1 W ∨
        (kids G S c i).card = cnt G c i 1 W + 1 ∧ _ at t
      omega
    · rw [D.regular g] at nr
      push Not at nr
      obtain ⟨y,n,v⟩ := nr
      have dy := atTwo g n
      have ne : y ≠ i := by rintro rfl; omega
      have u : y ∉ L := fun m => v (ls m)
      have yr : y ∉ R := by unfold R; split <;> simp [u,ne]
      have := only y (kid n).1 dy yr
      subst y; contradiction
  apply D.forced s fx bad h _ _ (D.nilCount h s free) l
  · intro x m y n ne u v
    exact (ne (simpI x m y n u v)).elim
  · intro j g ne
    unfold R
    split
    · exact wipePres D.tree h g ne
    · exact insertPres (wipePres D.tree h g ne) g h ne

lemma drop (h : i ∈ kids G S c c) (m : x ∈ kids G S c i) (e : bit W x = 1)
    (one : ∀ y ∈ D.board.J i, D.board.p x = D.board.p y → D.board.q x = D.board.q y → x = y) :
    ∃ j ∈ D.board.I, i ≠ j ∧ D.board.Hit i j (D.board.C i-1) (D.board.d i) := by
  let R := W.erase x
  have dx := atTwo h m
  have xw : x ∈ W := by by_contra z; simp [bit,z] at e
  have s : R ⊆ S := (erase_subset x W).trans D.good.2.2.1
  have keep : ∀ y, y ≠ x → (y ∈ R ↔ y ∈ W) := fun y ne => mem_erase.trans (and_iff_right ne)
  have fx : ∀ w, 3 ≤ G.dist c w → (w ∈ R ↔ w ∈ W) := by
    intro w v
    exact keep w (by rintro rfl; omega)
  have bad : ¬ED G S c R := fun ed =>
    (not_lt_of_ge (D.good.2.2.2.2 R s ed fx)) (card_erase_lt_of_mem xw)
  have l : bit R i = bit W i := by
    have ne : i ≠ x := by rintro rfl; have := atOne h; omega
    simp only [bit,keep i ne]
  have a : cnt G c i 1 R = cnt G c i 1 W - 1 := by
    have z : ∑ y ∈ (kids G S c i).erase x, bit R y =
        ∑ y ∈ (kids G S c i).erase x, bit W y :=
      sum_congr rfl fun y n => by simp only [bit,keep y (mem_erase.mp n).1]
    rw [← pay D.tree D.good.1 s,← pay D.tree D.good.1 D.good.2.2.1,
      ← add_sum_erase _ (bit R) m,← add_sum_erase _ (bit W) m,z,e,
      show bit R x = 0 by simp [R,bit]]
    omega
  apply D.forced s fx bad h _ _ a l
  · intro y n z u ne f g
    apply keep
    rintro rfl
    exact ne (one z u f g)
  · intro j g ne
    refine ⟨keep j (by rintro rfl; have := atOne g; omega),?_⟩
    intro y n
    apply keep
    rintro rfl
    exact exclusive D.tree g h ne m n

lemma swap (low : D.Thin) (h : i ∈ kids G S c c) (zero : D.board.C i = 0)
    (g : r ∈ kids G S c c) (ir : i ≠ r) (rg : D.board.Reg r) :
    ∃ j ∈ D.board.I, j ≠ i ∧ j ≠ r ∧ (D.board.Hit i j 0 1 ∨ D.board.Hit r j 0 0) := by
  let L := wipe G S c W r
  let R := insert i L
  have di := atOne h
  have ls : L ⊆ W := sdiff_subset
  have s : R ⊆ S := insert_subset (kid h).1 (ls.trans D.good.2.2.1)
  have out : c ∉ R := by
    have z : c ∉ L := fun m => root_out D.good (by decide) (ls m)
    have ci : c ≠ i := by rintro rfl; simp at di
    simp [R,ci,z]
  have fx : ∀ w, 3 ≤ G.dist c w → (w ∈ R ↔ w ∈ W) := by
    intro w v
    have ne : w ≠ i := by rintro rfl; omega
    simpa [R,L,ne] using (wipeFixed (W:=W) g w v)
  have keep : ∀ j ∈ kids G S c c, j ≠ r → ∀ x ∈ kids G S c j, x ∈ R ↔ x ∈ W := by
    intro j f ne x m
    have xi : x ≠ i := by rintro rfl; have := atTwo f m; omega
    simpa [R,L,xi] using (wipePres (W:=W) D.tree g f ne.symm).2 x m
  have free : ∀ x ∈ kids G S c i, x ∉ R := by
    intro x m p
    have k : x ∈ line G c i 1 W :=
      mem_filter.mpr ⟨(keep i h ir x m).mp p,(mem_filter.mp m).2⟩
    change (line G c i 1 W).card = 0 at zero
    exact zero.not_gt (card_pos.mpr ⟨x,k⟩)
  have gone : ∀ y ∈ kids G S c r, y ∉ R := by
    intro y n
    have yi : y ≠ i := by rintro rfl; have := atTwo g n; omega
    simpa [R,L,yi] using (wipe_not (W:=W) n)
  have a := D.nilCount h s free
  have b := D.nilCount g s gone
  have p : bit R i = 1 := by simp [R,bit]
  have q : bit R r = 0 := by
    have z : r ∉ L := fun m => (mem_sdiff.mp m).2 (mem_insert_self _ _)
    simp [R,bit,ir.symm,z]
  have il := Board.live (b:=D.board) h
  have sz : (D.board.J i).card = 1 := by
    rcases D.size low h with f|⟨f,_⟩ <;> omega
  have bad : ¬ ED G S c R := by
    intro ed
    obtain ⟨x,m⟩ := card_pos.mp il
    obtain ⟨y,n⟩ := card_pos.mp (Board.live (b:=D.board) g)
    have e := D.uniqueBlank low s out fx ed (kid m).1 (kid n).1 (atTwo h m) (atTwo g n)
      (free x m) (gone y n)
    exact exclusive D.tree g h ir m (e.symm ▸ n)
  have apart : ¬clash G c S W R i r := by
    intro t; rcases t with ⟨_,f⟩|⟨x,m,y,n,_,f⟩
    · omega
    have xx : cnt G c x 1 W = B := (Board.zeroRow (b:=D.board) h sz m).2
    have yy : cnt G c y 1 W ≤ B := (Board.bound (b:=D.board) g n).2.2
    omega
  by_contra ex
  apply bad
  apply D.valid s fx
  · intro j f x m y n ne u v
    by_cases e : j = r
    · subst j
      exact (ne (Board.regSimple (b:=D.board) g rg x m y n u v)).elim
    exact keep j f e x m
  have untouched : ∀ j ∈ kids G S c c, j ≠ i → j ≠ r → preserve G S c R W j :=
    fun j f ji jr => insertPres (wipePres D.tree g f jr.symm) f h ji.symm
  have any : ∀ j ∈ kids G S c c, ∀ z ∈ kids G S c c, j ≠ z → clash G c S W R j z →
      preserve G S c R W j := by
    intro j f z v ne cl
    by_cases ji : j = i
    · subst j
      have zr : z ≠ r := by rintro rfl; contradiction
      exact (ex ⟨z,v,ne.symm,zr,.inl (D.hit s (untouched z v ne.symm zr) a p cl)⟩).elim
    by_cases jr : j = r
    · subst j
      have zi : z ≠ i := by rintro rfl; exact apart (clash_symm cl)
      exact (ex ⟨z,v,zi,ne.symm,.inr (D.hit s (untouched z v zi ne.symm) b q cl)⟩).elim
    exact untouched j f ji jr
  exact fun j f z v ne cl => ⟨any j f z v ne cl,any z v j f ne.symm (clash_symm cl)⟩

theorem four : 2*3 ≤ (score G S c 3 W).card + 3 := by
  by_contra! small
  have low : D.Thin := by unfold Thin; omega
  have stuck : D.board.Stuck := ⟨fun _ h => D.size low h,fun _ h => D.clear low h,
    fun _ h _ m => D.drop h m,fun _ h z _ g => D.swap low h z g⟩
  obtain ⟨x,m,_,_,_,e,_⟩ := D.fork
  exact Board.impossible stuck (r:=x) (start m e)

end Data
end
end Four1908

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {c b x y z p : V} {S W U : Finset V} {k h n : ℕ}
def H2UpTo (K : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1 = d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → row W x = row W y → x = y
  let tall := fun b => b ∈ S ∧ G.Adj c b ∧ ∃ z ∈ side S b c, d c z = h
  let sat := fun (R : Finset V) => ∀ z ∈ S, d c z = h → ∀ p, G.Adj p z → d c p = k →
    ∃ v ∈ R, G.Adj p v ∧ d c v = h
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y+d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a i => (∀ x ∈ A, d a x ≤ i) ∧ ∃ x ∈ A, d a x = i
  G.IsTree → k ≤ K → 2 ≤ k → g S c →
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) →
    (∃ R ⊆ A, ed A a R) →
    (∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ (∃ x ∈ R, d a x = i+1) ∧
      R.card+(i+1) ≤ A.card ∧ (i+1+1 < A.card → R.card+(i+1) < A.card)) ∧
    ((∃ b ∈ A, G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i) →
      ∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ R.card+2*(i+1) ≤ A.card+1)) →
  (∀ x ∈ S, d c x ≤ h) → (∃ a b t, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ tall a ∧ tall b ∧ tall t) →
  (∀ R ⊆ S, ed S c R → sat R) →
  (∀ b, tall b → ∀ U ⊆ side S b c, ed (side S b c) b U →
    (∃ w ∈ U, k ≤ d c w) ∧
    ∀ W ⊆ side S c b, ed (side S c b) c W →
    (¬sat (W ∪ U) ∨ W.card+U.card+2*h ≤ S.card+1) →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
      ∀ i : ℕ, (∀ w ∈ side W a c ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
        (row (side W a c) c).count i = (row U c).count i) →
  ∀ W ⊆ S, ed S c W →
  (¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
    ∀ w ∈ W, d c w = h → d x w = k+h ∧ d y w = k+h) →
  ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, d c x = h → (x ∈ U ↔ x ∈ W)) ∧
    (∀ x ∈ S, ∀ y ∈ S, d c x ≤ k → d c x = d c y → row U x = row U y → x = y) ∧
    U.card+2*h ≤ S.card+1

namespace F2
variable {q : ℕ × ℕ} {K : ℕ}

lemma firstCredit (T : G.IsTree) (H : Good G S c k W) (hk : 2 ≤ k)
    (pair : PairAt G S c) : 1 ≤ (score G S c k W).card := by
  obtain ⟨a,ha,_,_,_,ea,_⟩ := pair
  obtain ⟨R,sub,⟨b,mb,eb,nb⟩,keep,ed⟩ := firstBlank T H.1 H.2.2.1 H.2.2.2.1 ⟨a,ha,ea⟩
  have le := H.2.2.2.2 R (sub.trans H.2.2.1) ed (fun x h =>
    ⟨fun m => sub m,fun m => keep x m (by omega)⟩)
  have rw := eq_of_subset_of_card_le sub le
  subst R
  have := dist_eq_one_iff_adj.mpr eb
  exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mb,nb⟩,by omega⟩⟩

theorem throughThree (T : G.IsTree) : Through G 3 := by
  intro S c k W hi hk H q pq same pair
  by_cases h : k = 3
  · subst k
    exact Four1908.Data.four (A:=q.1) (B:=q.2) ⟨T,H,pq,same,pair⟩
  have := firstCredit T H hk pair
  omega

end F2
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {c v z x y : V} {n j h : ℕ}

noncomputable def term (G : SimpleGraph V) (x y : V) (n : ℕ) (v : V) (a : ZMod 2) :=
  (if G.dist v x = n then a else 0) - (if G.dist v y = n then a else 0)

noncomputable def diff (G : SimpleGraph V) (S : Finset V) (x y : V) (n : ℕ)
    (w : V → ZMod 2) := ∑ v ∈ S, term G x y n v (w v)

open scoped Classical in
noncomputable def send (G : SimpleGraph V) (S : Finset V) (c : V) (w : V → ZMod 2)
    (v : V) := ∑ z ∈ S, if G.Adj v z ∧ G.dist c v + 1 = G.dist c z then w z else 0

def Closed (G : SimpleGraph V) (S : Finset V) (c : V) : Prop :=
  ∀ z ∈ S, ∀ v, G.dist c v + G.dist v z = G.dist c z → v ∈ S

noncomputable def push (G : SimpleGraph V) (S : Finset V) (c : V) (w : V → ZMod 2) :
    ℕ → V → ZMod 2
  | 0 => w
  | j+1 => send G S c (push G S c w j)

noncomputable def restrictParity (G : SimpleGraph V) (c : V) (p : ℕ) (w : V → ZMod 2)
    (v : V) := if G.dist c v % 2 = p then w v else 0

def Strong (G : SimpleGraph V) (S : Finset V) (c : V) (w : V → ZMod 2) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y → x ≠ y →
    ∃ n, G.dist x y < 2*n ∧ diff G S x y n w ≠ 0

noncomputable def change (G : SimpleGraph V) (S : Finset V) (c : V) (J : Finset (ℕ × ℕ))
    (w : V → ZMod 2) (v : V) :=
  w v + ∑ q ∈ J, push G S c (restrictParity G c q.2 w) (q.1+1) v

noncomputable def readBits (S : Finset V) (w : V → ZMod 2) := S.filter (fun v => w v = 1)

end Parent1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}

open scoped Classical in
noncomputable def fee (G : SimpleGraph V) (S : Finset V) (c : V) (w : V → ZMod 2) (v : V) : ℕ :=
  if ∃ j, push G S c w (j+1) v ≠ 0 then 1 else if w v = 0 then 2 else 0

noncomputable def cone (G : SimpleGraph V) (S : Finset V) (c v : V) :=
  S.filter fun z => G.dist c v + G.dist v z = G.dist c z

noncomputable def blank (w : V → ZMod 2) (x : V) : ℕ := if w x = 0 then 1 else 0

def toggle (q : ℕ × ℕ) (J : Finset (ℕ × ℕ)) := if q ∈ J then J.erase q else insert q J

def phases (h : ℕ) := (range h) ×ˢ (range 2)

open scoped Classical in
noncomputable def arms (G : SimpleGraph V) (S : Finset V) (c : V) (h : ℕ) :=
  S.filter fun b => G.Adj c b ∧ ∃ z ∈ S, G.dist b z + 1 = h ∧ G.dist c z = h

end Parent1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}

noncomputable def layer (G : SimpleGraph V) (S : Finset V) (c b : V) (i : ℕ) (w : V → ZMod 2) :=
  ∑ v ∈ S, if G.dist b v + 1 = G.dist c v ∧ G.dist c v = i then w v else 0

def Triple (G : SimpleGraph V) (S : Finset V) (c : V) (h : ℕ) (w : V → ZMod 2) : Prop :=
  ∃ a b d : V, G.Adj c a ∧ G.Adj c b ∧ G.Adj c d ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
    layer G S c a h w ≠ 0 ∧ layer G S c b h w ≠ 0 ∧ layer G S c d h w ≠ 0

variable {r n : ℕ}
def Allowed (h r n : ℕ) (J : Finset (ℕ × ℕ)) : Prop :=
  ∀ q ∈ J, r ≤ q.1+1 ∧ q.1+1 < r+n ∧ q.2 = h%2

variable [DecidableEq V]
noncomputable def bits (W : Finset V) (v : V) : ZMod 2 := if v ∈ W then 1 else 0

end Parent1908
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {c b x y z p : V} {S W U : Finset V} {k h n : ℕ}
def H2At (k : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1 = d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → row W x = row W y → x = y
  let tall := fun b => b ∈ S ∧ G.Adj c b ∧ ∃ z ∈ side S b c, d c z = h
  let sat := fun (R : Finset V) => ∀ z ∈ S, d c z = h → ∀ p, G.Adj p z → d c p = k →
    ∃ v ∈ R, G.Adj p v ∧ d c v = h
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y+d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a i => (∀ x ∈ A, d a x ≤ i) ∧ ∃ x ∈ A, d a x = i
  G.IsTree → 2 ≤ k → g S c →
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) →
    (∃ R ⊆ A, ed A a R) →
    (∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ (∃ x ∈ R, d a x = i+1) ∧
      R.card+(i+1) ≤ A.card ∧ (i+1+1 < A.card → R.card+(i+1) < A.card)) ∧
    ((∃ b ∈ A, G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i) →
      ∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ R.card+2*(i+1) ≤ A.card+1)) →
  (∀ x ∈ S, d c x ≤ h) → (∃ a b t, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ tall a ∧ tall b ∧ tall t) →
  (∀ R ⊆ S, ed S c R → sat R) →
  (∀ b, tall b → ∀ U ⊆ side S b c, ed (side S b c) b U →
    (∃ w ∈ U, k ≤ d c w) ∧
    ∀ W ⊆ side S c b, ed (side S c b) c W →
    (¬sat (W ∪ U) ∨ W.card+U.card+2*h ≤ S.card+1) →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
      ∀ i : ℕ, (∀ w ∈ side W a c ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
        (row (side W a c) c).count i = (row U c).count i) →
  ∀ W ⊆ S, ed S c W →
  (¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
    ∀ w ∈ W, d c w = h → d x w = k+h ∧ d y w = k+h) →
  ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, d c x = h → (x ∈ U ↔ x ∈ W)) ∧
    (∀ x ∈ S, ∀ y ∈ S, d c x ≤ k → d c x = d c y → row U x = row U y → x = y) ∧
    U.card+2*h ≤ S.card+1

namespace F2

def Triple (G : SimpleGraph V) (S : Finset V) (c : V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ z ∈ S, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
    G.Adj c a ∧ G.Adj c b ∧ G.Adj c z

def Exclude (k : ℕ) (many : Bool) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ (S : Finset V) (c : V) (W : Finset V) (q : ℕ × ℕ),
      Minimal G S c k W q → (Triple G S c ↔ many = true) → False

end F2
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {c b x y z p : V} {S W U : Finset V} {k h n : ℕ}
def ParityCase (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  Parent1908.Strong G S c (Parent1908.bits W) ∧
    (4 ≤ (Parent1908.arms G S c (k+1)).card ∨
      Parent1908.Triple G S c (k+1) (Parent1908.bits W))

def RemainingAt (k : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1 = d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → row W x = row W y → x = y
  let tall := fun b => b ∈ S ∧ G.Adj c b ∧ ∃ z ∈ side S b c, d c z = h
  let sat := fun (R : Finset V) => ∀ z ∈ S, d c z = h → ∀ p, G.Adj p z → d c p = k →
    ∃ v ∈ R, G.Adj p v ∧ d c v = h
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y+d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a i => (∀ x ∈ A, d a x ≤ i) ∧ ∃ x ∈ A, d a x = i
  G.IsTree → 2 ≤ k → g S c →
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) →
    (∃ R ⊆ A, ed A a R) →
    (∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ (∃ x ∈ R, d a x = i+1) ∧
      R.card+(i+1) ≤ A.card ∧ (i+1+1 < A.card → R.card+(i+1) < A.card)) ∧
    ((∃ b ∈ A, G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i) →
      ∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ R.card+2*(i+1) ≤ A.card+1)) →
  (∀ x ∈ S, d c x ≤ h) → (∃ a b t, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ tall a ∧ tall b ∧ tall t) →
  (∀ R ⊆ S, ed S c R → sat R) →
  (∀ b, tall b → ∀ U ⊆ side S b c, ed (side S b c) b U →
    (∃ w ∈ U, k ≤ d c w) ∧
    ∀ W ⊆ side S c b, ed (side S c b) c W →
    (¬sat (W ∪ U) ∨ W.card+U.card+2*h ≤ S.card+1) →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
      ∀ i : ℕ, (∀ w ∈ side W a c ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
        (row (side W a c) c).count i = (row U c).count i) →
  ∀ W ⊆ S, ed S c W →
  (¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
    ∀ w ∈ W, d c w = h → d x w = k+h ∧ d y w = k+h) →
  ¬ParityCase G S c k W →
  ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, d c x = h → (x ∈ U ↔ x ∈ W)) ∧
    (∀ x ∈ S, ∀ y ∈ S, d c x ≤ k → d c x = d c y → row U x = row U y → x = y) ∧
    U.card+2*h ≤ S.card+1

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph
structure Deficit {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V)
    (k : ℕ) (W : Finset V) (q : ℕ × ℕ) : Prop extends Instance G S c k W q where
  miss : (score G S c k W).card + 3 < 2*k
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V} {c b a x y z : V} {k : ℕ}

variable {p : V} {h n : ℕ}
/- In a collision at equal depth both tests see a unique highest mark
    at the same distance. No height bound is needed on the tests. -/
omit [DecidableEq V] in
lemma seePeak (T : G.IsTree) (m : p ∈ W)
    (top : ∀ w ∈ W, w ≠ p → G.dist c w < G.dist c p)
    (eq : G.dist c x = G.dist c y)
    (hh : W.val.map (G.dist x) = W.val.map (G.dist y)) :
    G.dist x p = G.dist y p := by
  induction n : G.dist c p generalizing c W with
  | zero =>
    have := T.connected.dist_eq_zero_iff.mp n
    subst p
    rw [dist_comm (u:=x),dist_comm (u:=y),eq]
  | succ i ih =>
    obtain ⟨a,da,ap⟩ := atDist T c p (show 1 ≤ G.dist c p by omega)
    have e := dist_eq_one_iff_adj.mp da
    have ax : ∀ t, G.dist a t + 1 = G.dist c t →
        G.dist t p < G.dist c t + G.dist c p := by
      intro t h
      have r := T.connected.dist_triangle (u:=t) (v:=a) (w:=p)
      rw [dist_comm (u:=t) (v:=a)] at r
      omega
    have far : ∀ t, G.dist c t + 1 = G.dist a t →
        G.dist t p = G.dist c t + G.dist c p := by
      intro t h
      rw [across T e h (by omega)]; omega
    have only : ∀ t, G.dist a t + 1 = G.dist c t →
        G.dist c t + G.dist c p ∉ W.val.map (G.dist t) := by
      intro t h hh'
      obtain ⟨w,mw,dw⟩ := Multiset.mem_map.mp hh'
      by_cases wh : w = p
      · subst w; exact (ax t h).ne dw
      have lt := top w mw wh
      have r := T.connected.dist_triangle (u:=t) (v:=c) (w:=w)
      rw [dist_comm (u:=t) (v:=c)] at r; omega
    rcases dirs T e x with l|l <;> rcases dirs T e y with r|r
    · rw [far x l,far y r,eq]
    · exfalso
      apply only y r
      rw [← hh,← eq]
      exact Multiset.mem_map.mpr ⟨p,m,far x l⟩
    · exfalso
      apply only x l
      rw [hh,eq]
      exact Multiset.mem_map.mpr ⟨p,m,far y r⟩
    · rw [descentSplit T e W,Multiset.map_add,Multiset.map_add,
        eq_far T e.symm l r (show G.dist a x = G.dist a y by omega)
          (W := W.filter fun v => G.dist c v + 1 = G.dist a v)
          (fun _ m => (mem_filter.mp m).2)] at hh
      refine ih (c:=a) (mem_filter.mpr ⟨m,by omega⟩) ?_ (by omega)
        (add_left_cancel hh) (by omega)
      intro w hw ne
      obtain ⟨mw,dw⟩ := mem_filter.mp hw
      have := top w mw ne
      omega

omit [DecidableEq V] in
lemma seeParent (T : G.IsTree) (a : G.Adj z p)
    (dp : G.dist c z + 1 = G.dist c p)
    (eq : G.dist c x = G.dist c y) (ep : G.dist x p = G.dist y p) :
    G.dist x z = G.dist y z := by
  rw [dist_comm (u:=x),dist_comm (u:=y)] at ep ⊢
  have cp : G.dist z c + 1 = G.dist p c := by
    rw [dist_comm (u:=z),dist_comm (u:=p),dp]
  have hit : ∀ t, G.dist p t + 1 = G.dist z t →
      G.dist c t = G.dist c p + G.dist p t := by
    intro t h
    rw [across T a cp h,dist_comm (u:=z) (v:=c),dp]
  have miss : ∀ t, G.dist z t + 1 = G.dist p t →
      G.dist c t < G.dist c p + G.dist p t := by
    intro t h
    have := T.connected.dist_triangle (u:=c) (v:=z) (w:=t)
    omega
  rcases dirs T a x with l|l <;> rcases dirs T a y with r|r
  · omega
  · have := hit y r; have := miss x l; omega
  · have := hit x l; have := miss y r; omega
  · omega
namespace F2
variable {L U : Finset V} {q : ℕ × ℕ}

omit [DecidableEq V] in
lemma seeStem (T : G.IsTree) (onPath : G.dist c z + G.dist z p = G.dist c p)
    (eq : G.dist c x = G.dist c y) (ep : G.dist x p = G.dist y p) :
    G.dist x z = G.dist y z := by
  induction d : G.dist z p generalizing p with
  | zero =>
    obtain rfl := T.connected.dist_eq_zero_iff.mp d
    exact ep
  | succ n ih =>
    obtain ⟨u,eu,du⟩ := exists_adj_dist_eq_pred T d
    have := T.connected.dist_triangle (u:=c) (v:=z) (w:=u)
    have := T.connected.dist_triangle (u:=c) (v:=u) (w:=p)
    have := dist_eq_one_iff_adj.mpr eu
    exact ih (p:=u) (by omega) (seeParent T eu (by omega) eq ep) du

omit [DecidableEq V] in
lemma stemStable (T : G.IsTree) (W U : Finset V) (m : p ∈ U)
    (top : ∀ u ∈ U, u ≠ p → G.dist c u < G.dist c p)
    (outside : ∀ z, G.dist c z + G.dist z p ≠ G.dist c p → (z ∈ W ↔ z ∈ U))
    (eq : G.dist c x = G.dist c y) (hh : U.val.map (G.dist x) = U.val.map (G.dist y)) :
    W.val.map (G.dist x) = W.val.map (G.dist y) := by
  classical
  have ep := seePeak T m top eq hh
  have same (R : Finset V) (r : ∀ z ∈ R, G.dist c z + G.dist z p = G.dist c p) :
      R.val.map (G.dist x) = R.val.map (G.dist y) :=
    Multiset.map_congr rfl (fun z mz => seeStem T (r z mz) eq ep)
  have rwU := same (U \ W) (by
    intro z mz
    obtain ⟨s,t⟩ := mem_sdiff.mp mz
    exact Classical.byContradiction fun e => t ((outside _ e).mpr s))
  have rwW := same (W \ U) (by
    intro z mz
    obtain ⟨s,t⟩ := mem_sdiff.mp mz
    exact Classical.byContradiction fun e => t ((outside _ e).mp s))
  have add (A B : Finset V) : A.val = (A \ B).val + (A ∩ B).val := by
    change A.val = ((A \ B).disjUnion (A ∩ B) (sdiff_disjoint.mono_right inter_subset_right)).val
    rw [disjUnion_eq_union,sdiff_union_inter]
  rw [add U W,Multiset.map_add,Multiset.map_add,rwU,inter_comm U W] at hh
  rw [add W U,Multiset.map_add,Multiset.map_add,rwW,add_left_cancel hh]

end F2
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y : V} {k i : ℕ} {q : ℕ × ℕ}

structure Duo (G : SimpleGraph V) (S : Finset V) (c a b : V) : Prop where
  left : a ∈ S
  right : b ∈ S
  ea : G.Adj c a
  eb : G.Adj c b
  ne : a ≠ b
  only : ∀ z ∈ S, G.Adj c z → z = a ∨ z = b

structure Legal (G : SimpleGraph V) (S : Finset V) (c b : V) (k : ℕ)
    (W U : Finset V) : Prop where
  sub : U ⊆ cut G S b c
  ed : ED G (cut G S b c) c U
  fix : FixedOn G (cut G S b c) c k W U

noncomputable def num (G : SimpleGraph V) (c : V) (U : Finset V) (i : ℕ) :=
  (U.val.map (G.dist c)).count i

lemma numInsert (nz : x ∉ R) (d : G.dist c x = i) :
    num G c (insert x R) i = num G c R i + 1 := by
  simp [num,Finset.insert_val_of_notMem nz,d]

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def ChildAt (G : SimpleGraph V) (S : Finset V) (c a z : V) :=
  z ∈ cut G S a c ∧ G.Adj a z

noncomputable def mass (G : SimpleGraph V) (c a z : V) (W : Finset V) (i : ℕ) :=
  num G c (cut G (cut G W a c) z a) i

def Menu (G : SimpleGraph V) (S : Finset V) (c b : V) (k : ℕ) (W : Finset V)
    (C F : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ 1 → j ≤ 1 → ∃ R, Legal G S c b k W R ∧
    k ≤ (score G (cut G S b c) c k R).card + i + j ∧
    num G c R (k-1) = C+i ∧ num G c R (k-2) = F+j

end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {S W : Finset V} {c : V} {k : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c a b x y z : V} {k : ℕ} {p q : ℕ × ℕ}

/-- A singleton class needs the fixed-layer bound at the next smaller height only. -/
lemma lone_credit (T : G.IsTree) (F : Through G k) (hk : 0 < k)
    (H : Good G S c (k+1) W) (L : Live G S c (k+1) W b)
    (only : ∀ a, Live G S c (k+1) W a →
      label G c (k+1) W a = label G c (k+1) W b → a = b) :
    k ≤ (credit G S c (k+1) W (label G c (k+1) W b)).card := by
  let q := label G c (k+1) W b
  let A := zone G S c (k+1) W q
  let R := W ∩ A
  obtain ⟨mb,eb,hb⟩ := L
  obtain ⟨v,mv,dv,hv⟩ := pos.mp hb
  have va : v ∈ A := (in_zone T eb mb (H.2.2.1 mv) dv).mpr rfl
  have one : ∀ a ∈ A, G.Adj c a → a = b := by
    intro a ma ea
    have eq := (in_zone T ea (subzone ma) (subzone ma)
      (by simp [dist_eq_one_iff_adj.mpr ea])).mp ma
    exact only a ⟨subzone ma,ea,eq.symm ▸ hb⟩ eq
  obtain ⟨J,sub⟩ := strip T hk (show Good G A c (k+1) R from optimal_zone T H)
    (in_class T eb mb) eb one
  have bd := cheap T F J ⟨v,mem_inter.mpr ⟨mv,va⟩,by omega⟩
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [score])] at le
  exact le_trans bd le

/-- Count the penultimate blanks as well as the interior ones. -/
noncomputable def paid (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (q : ℕ × ℕ) : Finset V :=
  zone G S c k W q ∩ score G S c (k+1) W

lemma credit_paid : credit G S c k W q ⊆ paid G S c k W q := by
  intro x m
  have s := (mem_sdiff.mp (mem_filter.mp m).1).1
  obtain ⟨u,h,l⟩ := mem_filter.mp (credit_sub m)
  exact mem_inter.mpr ⟨s,mem_filter.mpr ⟨u,h,by omega⟩⟩

lemma paid_sep (T : G.IsTree) (n : p ≠ q) :
    Disjoint (paid G S c k W p) (paid G S c k W q) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x mx my
  obtain ⟨m,u⟩ := mem_inter.mp mx
  obtain ⟨s,rfl|⟨b,mb,eb,db,hb⟩⟩ := mem_filter.mp m
  · have := (mem_filter.mp u).2.1
    simp at this
  exact n (hb.symm.trans ((in_zone T eb mb s db).mp (mem_inter.mp my).1))

lemma paid_first (T : G.IsTree) (hk : 2 ≤ k) (H : Good G S c k W)
    (L : Live G S c k W b) : 1 ≤ (credit G S c k W (label G c k W b)).card := by
  obtain ⟨mb,eb,hb⟩ := L
  let A := zone G S c k W (label G c k W b)
  have J : Good G A c k (W ∩ A) := optimal_zone T H
  obtain ⟨R,sub,⟨u,mu,eu,nu⟩,keep,ed⟩ := firstBlank T J.1 J.2.2.1 J.2.2.2.1
    ⟨b,in_class T eb mb,eb⟩
  have le := J.2.2.2.2 R (sub.trans J.2.2.1) ed (fun x h =>
    ⟨fun m => sub m,fun m => keep x m (by omega)⟩)
  have rw := eq_of_subset_of_card_le sub le
  subst R
  have := dist_eq_one_iff_adj.mpr eu
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mu,nu⟩,by omega⟩⟩

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c a b x y z : V} {k : ℕ} {p q : ℕ × ℕ}

noncomputable def layer (G : SimpleGraph V) (c : V) (k : ℕ) (W : Finset V) :=
  W.filter fun v => G.dist c v = k

def Tips (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W U : Finset V) : Prop :=
  ∀ v ∈ S, G.dist c v = k+1 → (v ∈ U ↔ v ∈ W)

def LeastB (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ U ⊆ S, ED G S c U → Tips G S c k W U →
    (layer G c k W).card ≤ (layer G c k U).card

lemma chooseB (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (hi : ∀ x ∈ S, G.dist c x ≤ k+1) (sw : W ⊆ S) (ed : ED G S c W) :
    ∃ U, Good G S c k U ∧ LeastB G S c k U ∧ Tips G S c k W U := by
  classical
  let M := S.powerset.filter fun U => ED G S c U ∧ Tips G S c k W U
  have m : W ∈ M := mem_filter.mpr ⟨mem_powerset.mpr sw,ed,fun _ _ _ => Iff.rfl⟩
  obtain ⟨R,mr,low⟩ := exists_min_image M (fun U => (layer G c k U).card) ⟨W,m⟩
  obtain ⟨sr,er,tr⟩ := mem_filter.mp mr
  obtain ⟨U,H,f⟩ := optimizeFixed (k:=k) g hi (mem_powerset.mp sr) er
  have r : Tips G S c k W U := fun x sx dx => (f x (by omega)).trans (tr x sx dx)
  refine ⟨U,H,?_,r⟩
  intro A sa ea ta
  have eq : layer G c k U = layer G c k R := by
    ext x
    simp only [layer,mem_filter]
    exact ⟨fun h => ⟨(f x h.2.ge).mp h.1,h.2⟩,fun h => ⟨(f x h.2.ge).mpr h.1,h.2⟩⟩
  rw [eq]
  exact low A (mem_filter.mpr ⟨mem_powerset.mpr sa,ea,fun v s d =>
    (ta v s d).trans (r v s d)⟩)

lemma LeastB.stable (L : LeastB G S c k W) (sw : W ⊆ S) : Stable G S c k W := by
  intro z mz dz ez
  have f : Tips G S c k W (W.erase z) := by
    intro x mx dx
    exact mem_erase.trans (and_iff_right (by rintro rfl; omega))
  have l := L (W.erase z) ((erase_subset _ _).trans sw) ez f
  have s : layer G c k (W.erase z) ⊆ (layer G c k W).erase z := by
    intro v m
    obtain ⟨n,d⟩ := mem_filter.mp m
    exact mem_erase.mpr ⟨(mem_erase.mp n).1,mem_filter.mpr ⟨mem_of_mem_erase n,d⟩⟩
  exact (not_lt_of_ge (l.trans (card_le_card s)))
    (card_erase_lt_of_mem (mem_filter.mpr ⟨mz,dz⟩))

def ThreeLive (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∃ a b z, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ Live G S c k W a ∧
      Live G S c k W b ∧ Live G S c k W z

structure Shortage (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) : Prop where
  good : Good G S c k W
  least : LeastB G S c k W
  three : ThreeLive G S c k W
  miss : (score G S c (k+1) W).card < 2*k

  poor : ∀ U ⊆ S, ED G S c U → Tips G S c k W U → (score G S c (k+1) U).card < 2*k

  sat : ∀ R ⊆ S, ED G S c R → ∀ z ∈ S, G.dist c z = k+1 →
    ∀ p, G.Adj p z → G.dist c p = k → ∃ v ∈ R, G.Adj p v ∧ G.dist c v = k+1
  allMiss : (score G S c (k+2) W).card < 2*k
  poorTotal : ∀ U ⊆ S, ED G S c U → Tips G S c k W U → (score G S c (k+2) U).card < 2*k

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c a b x y z : V} {k : ℕ} {p q : ℕ × ℕ}

def Repeated (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (b : V) : Prop :=
  ∃ a, Live G S c k W a ∧ label G c k W a = label G c k W b ∧ a ≠ b

def FirstB (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (b : V) : Prop :=
  ∀ a, Live G S c k W a → (label G c k W b).2 ≤ (label G c k W a).2

def SecondB (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (b : V) : Prop :=
  ∃ p : ℕ × ℕ, ∀ a, Live G S c k W a → label G c k W a ≠ p →
    (label G c k W b).2 ≤ (label G c k W a).2

def Uniform (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (b : V) : Prop :=
  ∀ a, Live G S c k W a → label G c k W a = label G c k W b

noncomputable def blanks (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (b : V) := (paid G S c k W (label G c k W b)).card

lemma single5 (T : G.IsTree) (H : Good G S c 4 W) (L : Live G S c 4 W b)
    (n : ¬Repeated G S c 4 W b) :
    3 ≤ (credit G S c 4 W (label G c 4 W b)).card :=
  lone_credit T (throughThree T) (by decide) H L
    (fun a la h => Classical.byContradiction fun ne => n ⟨a,la,h,ne⟩)

/-- Residual local bounds for the three sorts of classes at height five. -/
def Bill5 (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop :=
  ∀ b, Live G S c 4 W b →
    (Uniform G S c 4 W b → 8 ≤ blanks G S c 4 W b) ∧
    (Repeated G S c 4 W b → FirstB G S c 4 W b → 5 ≤ blanks G S c 4 W b) ∧
    (Repeated G S c 4 W b → SecondB G S c 4 W b → 4 ≤ blanks G S c 4 W b)

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c a b x y z : V} {k : ℕ} {p q : ℕ × ℕ}

noncomputable def members (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (b : V) : Finset V := by
  classical
  exact S.filter fun a => G.Adj c a ∧ label G c k W a = label G c k W b

lemma mem_members (L : Live G S c k W b) :
    a ∈ members G S c k W b ↔ Live G S c k W a ∧ label G c k W a = label G c k W b := by
  classical
  rw [members,mem_filter]
  exact ⟨fun m => ⟨⟨m.1,m.2.1,by rw [m.2.2]; exact L.2.2⟩,m.2.2⟩,
    fun m => ⟨m.1.1,m.1.2.1,m.2⟩⟩

/-- Blanks in one arm on the interval of levels from i to k inclusive. -/
noncomputable def band (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (i : ℕ) (a : V) : Finset V :=
  (S \ W).filter fun x => G.dist a x + 1 = G.dist c x ∧ i ≤ G.dist c x ∧ G.dist c x ≤ k

lemma total_band (T : G.IsTree) (L : Live G S c k W b) {i r : ℕ} (hi : 0 < i)
    (each : ∀ a ∈ members G S c k W b, r ≤ (band G S c k W i a).card) :
    let P := paid G S c k W (label G c k W b)
    (members G S c k W b).card * r ≤ (P.filter fun x => i ≤ G.dist c x).card := by
  classical
  intro P
  let M := members G S c k W b
  let f := band G S c k W i
  have dj : (↑M : Set V).PairwiseDisjoint f := by
    intro a ma v mv ne
    apply Finset.disjoint_left.mpr
    intro x mx vx
    have ea := ((mem_members L).mp ma).1.2.1
    have ev := ((mem_members L).mp mv).1.2.1
    have := (mem_filter.mp mx).2.1
    have := other_branch_in_side T ea ev ne (mem_filter.mp vx).2.1
    omega
  have sub : M.biUnion f ⊆ P.filter fun x => i ≤ G.dist c x := by
    intro x mx
    obtain ⟨a,ma,xa⟩ := mem_biUnion.mp mx
    obtain ⟨s,d,l,h⟩ := mem_filter.mp xa
    obtain ⟨la,eq⟩ := (mem_members L).mp ma
    have va := (in_zone T la.2.1 la.1 (mem_sdiff.mp s).1 d).mpr eq
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨va,mem_filter.mpr ⟨s,by omega⟩⟩,l⟩
  calc
    _ = ∑ _ ∈ M, r := by simp [M]
    _ ≤ ∑ a ∈ M, (f a).card := sum_le_sum each
    _ = _ := (card_biUnion dj).symm
    _ ≤ _ := card_le_card sub

lemma add_band (T : G.IsTree) (L : Live G S c k W b) {i r : ℕ} (hi : 0 < i)
    (each : ∀ a ∈ members G S c k W b, r ≤ (band G S c k W i a).card)
    (A : Finset V) (sa : A ⊆ paid G S c k W (label G c k W b))
    (lt : ∀ x ∈ A, G.dist c x < i) :
    A.card + (members G S c k W b).card * r ≤ blanks G S c k W b := by
  let P := paid G S c k W (label G c k W b)
  let B := P.filter fun x => i ≤ G.dist c x
  have dj : Disjoint A B := Finset.disjoint_left.mpr fun x m n =>
    (not_le_of_gt (lt x m)) (mem_filter.mp n).2
  have le := card_le_card (union_subset sa (show B ⊆ P from filter_subset _ _))
  rw [card_union_of_disjoint dj] at le
  exact le_trans (Nat.add_le_add_left (total_band T L hi each) _) le

theorem min_count (T : G.IsTree) (H : Good G S c (k+1) W)
    (st : Stable G S c (k+1) W) (L : Live G S c (k+1) W b)
    (mn : FirstB G S c (k+1) W b) :
    (credit G S c (k+1) W (label G c (k+1) W b)).card +
      (members G S c (k+1) W b).card ≤ blanks G S c (k+1) W b := by
  have each (a) (ma : a ∈ members G S c (k+1) W b) :
      1 ≤ (band G S c (k+1) W (k+1) a).card := by
    obtain ⟨la,eq⟩ := (mem_members L).mp ma
    obtain ⟨x,mx,dx,hx⟩ := spare T H st la (fun v l => by rw [eq]; exact mn v l)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mx,hx,dx.ge,dx.le⟩⟩
  simpa using add_band T L (by omega) each _ credit_paid
    (fun _ m => (mem_filter.mp (credit_sub m)).2.2)

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c a b x y z : V} {k : ℕ} {p q : ℕ × ℕ}

def ExactlyTwo (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (b : V) : Prop :=
  Repeated G S c k W b ∧
    ¬Triple G (zone G S c k W (label G c k W b)) c

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def Low (G : SimpleGraph V) (S : Finset V) (c b : V) (k : ℕ) (W : Finset V) :=
  ∀ a ∈ S, G.Adj c a → num G c (cut G W b c) (k-1) ≤ num G c (cut G W a c) (k-1)

def Packed (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∀ z ∈ S, 1 < G.dist c z → G.dist c z < k → z ∈ W

end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c a b x y z : V} {k : ℕ} {p q : ℕ × ℕ}

lemma first_unmarked (T : G.IsTree) (hk : 2 ≤ k) (H : Good G S c k W)
    (L : Live G S c k W b) :
    ∃ v ∈ paid G S c k W (label G c k W b), G.dist c v = 1 := by
  let A := zone G S c k W (label G c k W b)
  have J : Good G A c k (W ∩ A) := optimal_zone T H
  obtain ⟨R,sub,⟨u,mu,eu,nu⟩,keep,ed⟩ := firstBlank T J.1 J.2.2.1 J.2.2.2.1
    ⟨b,in_class T L.2.1 L.1,L.2.1⟩
  have le := J.2.2.2.2 R (sub.trans J.2.2.1) ed (fun x h =>
    ⟨fun m => sub m,fun m => keep x m (by omega)⟩)
  have rw := eq_of_subset_of_card_le sub le
  subst R
  have d := dist_eq_one_iff_adj.mpr eu
  exact ⟨u,credit_paid (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mu,nu⟩,by omega⟩),d⟩

theorem below_count (T : G.IsTree) (hk : 2 ≤ k) (H : Good G S c k W)
    (L : Live G S c k W b) {r : ℕ}
    (each : ∀ a ∈ members G S c k W b, r ≤ (band G S c k W 2 a).card) :
    1 + (members G S c k W b).card * r ≤ blanks G S c k W b := by
  obtain ⟨v,mv,dv⟩ := first_unmarked T hk H L
  simpa using add_band T L (by decide) each {v} (singleton_subset_iff.mpr mv) (by simp [dv])

/-- Only cases not already paid by a singleton estimate, the A=1 pair,
or direct charges for first and penultimate blanks. -/
structure Open5 (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (b : V) : Prop where
  common : Uniform G S c 4 W b → (members G S c 4 W b).card ≤ 6 →
    8 ≤ blanks G S c 4 W b
  pair : ExactlyTwo G S c 4 W b → 2 ≤ (label G c 4 W b).1 →
    5 ≤ blanks G S c 4 W b
  leastThree : FirstB G S c 4 W b → (members G S c 4 W b).card = 3 →
    5 ≤ blanks G S c 4 W b
  other : SecondB G S c 4 W b → 3 ≤ (members G S c 4 W b).card →
    (∃ a ∈ members G S c 4 W b, band G S c 4 W 2 a = ∅) →
      4 ≤ blanks G S c 4 W b

def RemainingFive : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ (S : Finset V) (c : V) (W : Finset V), Shortage G S c 4 W →
      ∀ b, Live G S c 4 W b → Open5 G S c W b

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

structure Valid (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop where
  g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S
  ht : ∀ x ∈ S, G.dist c x ≤ k+1
  sw : W ⊆ S
  ed : ED G S c W

def Full (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ v ∈ S, 0 < G.dist c v → G.dist c v ≤ k → v ∈ W

structure Lower (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W U : Finset V) (r : ℕ) : Prop where
  sub : U ⊆ W
  ed : ED G S c U
  keep : ∀ v ∈ W, G.dist c v = k+1 → v ∈ U
  cost : num G c U k + r = num G c W k

lemma Lower.valid (D : Lower G S c k W U r) (H : Valid G S c k W) : Valid G S c k U :=
  ⟨H.g,H.ht,D.sub.trans H.sw,D.ed⟩

lemma Lower.thenLower (D : Lower G S c k W U i) (E : Lower G S c k U R j) :
    Lower G S c k W R (i+j) :=
  ⟨E.sub.trans D.sub,E.ed,fun v m d => E.keep v (D.keep v m d) d,
    by have := D.cost; have := E.cost; omega⟩

lemma num_card : num G c W i = (layer G c i W).card := by
  simp only [num,Multiset.count_map,← Finset.filter_val,← Finset.card_def]
  exact congrArg Finset.card (by ext x; simp [layer,eq_comm])

lemma num_pos : 0 < num G c W i ↔ ∃ v ∈ W, G.dist c v = i := by
  simp [num,Multiset.count_pos]

lemma num_erase (m : x ∈ W) (d : G.dist c x = i) :
    num G c (W.erase x) i + 1 = num G c W i := by
  have f : x ::ₘ (W.erase x).val = W.val := Multiset.cons_erase m
  unfold num
  rw [← f,Multiset.map_cons,d,Multiset.count_cons_self]

lemma num_same (e : ∀ v, G.dist c v = i → (v ∈ W ↔ v ∈ U)) :
    num G c W i = num G c U i := by
  rw [num_card,num_card]
  congr 1
  ext x
  simp only [layer,mem_filter]
  exact and_congr_left (e x)

lemma num_up (s : U ⊆ cut G W b c) : num G b U i = num G c U (i+1) := by
  rw [num_card,num_card]
  congr 1
  ext x
  simp only [layer,mem_filter]
  exact and_congr_right fun m => by have := (mem_filter.mp (s m)).2; omega

lemma Lower.same (D : Lower G S c k W U r) : num G c U (k+1) = num G c W (k+1) :=
  num_same fun v d => ⟨fun m => D.sub m,fun m => D.keep v m d⟩

lemma Valid.child (T : G.IsTree) (H : Valid G S c (k+1) W) (m : b ∈ S) (e : G.Adj c b) :
    Valid G (cut G S b c) b k (cut G W b c) := by
  refine ⟨(restrictG T e H.g m).2,?_,filter_subset_filter _ H.sw,descentRestrict T e H.ed⟩
  intro v h
  obtain ⟨s,d⟩ := mem_filter.mp h
  have := H.ht v s
  omega

lemma Full.child (F : Full G S c (k+1) W) : Full G (cut G S b c) b k (cut G W b c) := by
  intro x m p l
  obtain ⟨s,d⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨F x s (by omega) (by omega),d⟩

lemma num_top_child (k : ℕ) : num G b (cut G W b c) (k+1) = (label G c (k+1) W b).1 :=
  num_up (W:=W) Subset.rfl

lemma num_low_child (k : ℕ) : num G b (cut G W b c) k = (label G c (k+1) W b).2 :=
  num_up (W:=W) Subset.rfl

lemma Valid.one (T : G.IsTree) (H : Valid G S c k W) (F : Full G S c k W)
    (root : k = 0 → c ∈ W) (tip : 0 < num G c W (k+1)) :
    ∃ z ∈ W, G.dist c z = k ∧ Lower G S c k W (W.erase z) 1 := by
  have buds : ∀ z ∈ S, G.dist c z = k → z ∈ W := by
    intro z s d
    by_cases nz : G.dist c z = 0
    · have := T.connected.dist_eq_zero_iff.mp nz
      exact this ▸ (root (by omega))
    exact F z s (by omega) d.le
  obtain ⟨z,mz,dz,ed⟩ := dropPenultimate T H.g H.sw H.ed
    (fun v m => H.ht v (H.sw m)) (num_pos.mp tip) (fun z s d _ => buds z s d)
  exact ⟨z,mz,dz,erase_subset _ _,ed,fun x m d => mem_erase.mpr
    ⟨by rintro rfl; omega,m⟩,num_erase mz dz⟩

lemma child_root (F : Full G S c (k+1) W) (m : b ∈ S) (e : G.Adj c b) :
    b ∈ cut G W b c := by
  have d := dist_eq_one_iff_adj.mpr e
  exact mem_filter.mpr ⟨F b m (by omega) (by omega),by simp [d]⟩

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

noncomputable def splice (G : SimpleGraph V) (c b : V) (W U : Finset V) :=
  cut G W c b ∪ U

lemma splice_at (su : U ⊆ cut G W b c) : cut G (splice G c b W U) b c = U := by
  ext x
  simp only [splice,cut,mem_filter,mem_union]
  refine ⟨?_,fun m => ⟨.inr m,(mem_filter.mp (su m)).2⟩⟩
  rintro ⟨⟨_,h⟩|m,d⟩
  · omega
  exact m

lemma splice_other (T : G.IsTree) (eb : G.Adj c b) (ea : G.Adj c a) (ne : a ≠ b)
    (su : U ⊆ cut G W b c) :
    cut G (splice G c b W U) a c = cut G W a c := by
  ext x
  simp only [splice,cut,mem_filter,mem_union]
  refine ⟨?_,fun m => ⟨.inl ⟨m.1,other_branch_in_side T eb ea ne.symm m.2⟩,m.2⟩⟩
  rintro ⟨m|m,d⟩
  · exact ⟨m.1,d⟩
  exact ⟨(mem_filter.mp (su m)).1,d⟩

lemma splice_label (T : G.IsTree) (eb : G.Adj c b) (ea : G.Adj c a) (ne : a ≠ b)
    (su : U ⊆ cut G W b c) :
    label G c k (splice G c b W U) a = label G c k W a := by
  have eq := splice_other T eb ea ne su
  unfold cut at eq
  unfold label
  rw [eq]

lemma Lower.spliced (D : Lower G (cut G S b c) b k (cut G W b c) U r) :
    (label G c (k+1) (splice G c b W U) b).1 = (label G c (k+1) W b).1 ∧
    (label G c (k+1) (splice G c b W U) b).2 + r = (label G c (k+1) W b).2 := by
  rw [← num_top_child,← num_top_child,← num_low_child,← num_low_child,splice_at D.sub]
  exact ⟨D.same,D.cost⟩

lemma splice_sub (su : U ⊆ cut G W b c) : splice G c b W U ⊆ W :=
  union_subset (filter_subset _ _) (su.trans (filter_subset _ _))

lemma split_num (T : G.IsTree) (e : G.Adj c b) (i : ℕ) :
    num G c W i = num G c (cut G W c b) i + num G c (cut G W b c) i := by
  unfold num
  rw [descentSplit T e W,Multiset.map_add,Multiset.count_add]
  rfl

lemma Valid.outside (T : G.IsTree) (H : Valid G S c k W) (e : G.Adj c b) :
    ED G (cut G S c b) c (cut G W c b) := by
  intro x mx y my d rows
  obtain ⟨sx,dx⟩ := mem_filter.mp mx
  obtain ⟨sy,dy⟩ := mem_filter.mp my
  apply H.ed x sx y sy d
  unfold cut at rows
  rw [descentSplit T e W,Multiset.map_add,Multiset.map_add,rows,
    eq_far T e dx dy d (W:=W.filter fun v => G.dist b v + 1 = G.dist c v) (fun _ m => (mem_filter.mp m).2)]

lemma Lower.liftTests (T : G.IsTree) (H : Valid G S c (k+1) W) (e : G.Adj c b)
    (D : Lower G (cut G S b c) b k (cut G W b c) U r)
    (avoid : ∀ a ∈ S, G.Adj c a → a ≠ b →
      (label G c (k+1) W a).1 = (label G c (k+1) W b).1 →
      (label G c (k+1) W a).2 + r = (label G c (k+1) W b).2 →
      num G c U k ≤ num G c (cut G W a c) k + (label G c (k+1) W a).1 →
      num G c (cut G W a c) k ≤ num G c U k + (label G c (k+1) W b).1 →
      ∀ x ∈ cut G S a c, ∀ y ∈ cut G S b c, G.dist c x = G.dist c y →
        (splice G c b W U).val.map (G.dist x) = (splice G c b W U).val.map (G.dist y) → False) :
    Lower G S c (k+1) W (splice G c b W U) r := by
  refine ⟨splice_sub D.sub,?_,?_,?_⟩
  · by_contra bad
    have u : U ⊆ cut G S b c := D.sub.trans (filter_subset_filter _ H.sw)
    obtain ⟨a,ma,ea,n,⟨x,mx,y,my,eq,rows⟩,_⟩ :=
      insertBlocked T e H.g (filter_subset_filter _ H.sw) u (H.outside T e) D.ed bad
    let R := splice G c b W U
    have hi : ∀ v ∈ R, G.dist c v ≤ k+1+1 := fun v m => H.ht _ (H.sw (splice_sub D.sub m))
    have dx := (mem_filter.mp mx).2
    have dy := (mem_filter.mp my).2
    have comp := descentBin (W:=R) T ea e dx dy hi eq rows
    have lab : label G c (k+1) W a = label G c (k+1) R b :=
      (splice_label T e ea n D.sub).symm.trans (Prod.ext (comp _ (by omega)) (comp _ le_rfl))
    have ha := congrArg Prod.fst lab
    have hb := congrArg Prod.snd lab
    have f : num G c (cut G R b c) k ≤ num G c (cut G R a c) k +
        (label G c (k+1) R a).1 := gap (i:=k) T ea e dx dy eq rows (fun v m => by
          have := hi v m; omega)
    have g : num G c (cut G R a c) k ≤ num G c (cut G R b c) k +
        (label G c (k+1) R b).1 := gap (i:=k) T e ea dy dx eq.symm rows.symm (fun v m => by
          have := hi v m; omega)
    have l : label G c (k+1) R a = label G c (k+1) W a := splice_label T e ea n D.sub
    rw [l] at f
    rw [show (label G c (k+1) R b).1 = _ from D.spliced.1] at g
    rw [show cut G R b c = U from splice_at D.sub,
      show cut G R a c = _ from splice_other T e ea n D.sub] at f g
    exact avoid a ma ea n (ha.trans D.spliced.1)
      ((congrArg (· + r) hb).trans D.spliced.2) f g x mx y my eq rows
  · intro v mv dv
    rcases dirs T e v with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mv,h⟩))
    exact mem_union.mpr (.inr (D.keep v (mem_filter.mpr ⟨mv,h⟩) (by omega)))
  · have other : cut G (splice G c b W U) c b = cut G W c b := by
      ext v
      simp only [cut,splice,mem_filter,mem_union]
      exact ⟨fun m => ⟨m.1.elim And.left (fun a => (mem_filter.mp (D.sub a)).1),m.2⟩,
        fun m => ⟨.inl m,m.2⟩⟩
    rw [split_num T e,other,splice_at D.sub,split_num (W:=W) T e,
      ← num_up D.sub,← num_up (Subset.rfl : cut G W b c ⊆ cut G W b c),add_assoc,D.cost]

lemma Lower.lift (T : G.IsTree) (H : Valid G S c (k+1) W) (e : G.Adj c b)
    (D : Lower G (cut G S b c) b k (cut G W b c) U r)
    (avoid : ∀ a ∈ S, G.Adj c a → a ≠ b →
      (label G c (k+1) W a).1 = (label G c (k+1) W b).1 →
      (label G c (k+1) W a).2 + r = (label G c (k+1) W b).2 →
      num G c U k ≤ num G c (cut G W a c) k + (label G c (k+1) W a).1 →
      num G c (cut G W a c) k ≤ num G c U k + (label G c (k+1) W b).1 → False) :
    Lower G S c (k+1) W (splice G c b W U) r := by
  exact D.liftTests T H e (fun a m f n g l x y _ _ _ _ _ _ => avoid a m f n g l x y)

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open Four1908

lemma Valid.top_zero (H : Valid G S c k W) (l : k+1 < i) :
    num G c (cut G W b c) i = 0 := by
  by_contra! n
  obtain ⟨v,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
  have := H.ht v (H.sw (mem_filter.mp m).1)
  omega

lemma Valid.first_test (T : G.IsTree) (H : Valid G S c k W)
    (aW : a ∈ W) (bW : b ∈ W) (ea : G.Adj c a) (eb : G.Adj c b)
    (eq : ∀ i, 2 ≤ i → i ≤ k+1 →
      num G c (cut G W a c) i = num G c (cut G W b c) i) : a = b := by
  have ma := Data.start (H.sw aW) ea
  have mb := Data.start (H.sw bW) eb
  apply H.ed a (H.sw aW) b (H.sw bW)
    ((dist_eq_one_iff_adj.mpr ea).trans (dist_eq_one_iff_adj.mpr eb).symm)
  apply rowFirst T ma mb
  intro n
  cases n with
  | zero => simp [zero T,bit,aW,bW]
  | succ n =>
    rw [← Data.labelEq ma,← Data.labelEq mb]
    by_cases hi : n+1+1 ≤ k+1
    · exact eq _ (by omega) hi
    exact (H.top_zero (b:=a) (by omega : k+1 < n+1+1)).trans
      (H.top_zero (b:=b) (by omega)).symm

lemma Valid.at_one (T : G.IsTree) (H : Valid G S c 0 W) : num G c W (0+1) ≤ 1 := by
  rw [num_card]
  apply card_le_one.mpr
  intro a ma b mb
  obtain ⟨aW,da⟩ := mem_filter.mp ma
  obtain ⟨bW,db⟩ := mem_filter.mp mb
  exact H.first_test T aW bW (dist_eq_one_iff_adj.mp da) (dist_eq_one_iff_adj.mp db)
    (fun _ _ _ => by omega)

lemma Valid.tied (T : G.IsTree) (H : Valid G S c (k+1) W) (F : Full G S c (k+1) W)
    (bound : k ≤ 2) (la : Live G S c (k+1) W a) (lb : Live G S c (k+1) W b)
    (ne : a ≠ b) (eq : label G c (k+1) W a = label G c (k+1) W b) :
    k = 2 ∧ num G c (cut G W a c) k ≠ num G c (cut G W b c) k := by
  by_contra h
  apply ne
  apply H.first_test T (mem_filter.mp (child_root F la.1 la.2.1)).1
    (mem_filter.mp (child_root F lb.1 lb.2.1)).1 la.2.1 lb.2.1
  intro i lo hi
  by_cases tip : i = k+1+1
  · subst i; exact congrArg Prod.fst eq
  by_cases bud : i = k+1
  · subst i; exact congrArg Prod.snd eq
  have e : i = k := by omega
  subst i
  exact Classical.byContradiction (fun d => h ⟨by omega,d⟩)

lemma Valid.another (T : G.IsTree) (H : Valid G S c (k+1) W)
    (big : 2 ≤ num G c W (k+1+1)) (la : Live G S c (k+1) W a)
    (one : (label G c (k+1) W a).1 = 1) :
    ∃ b, Live G S c (k+1) W b ∧ b ≠ a := by
  rw [split_num T la.2.1] at big
  change num G c (cut G W a c) (k+1+1) = 1 at one
  obtain ⟨v,m,d⟩ := num_pos.mp (show 0 < num G c (cut G W c a) (k+1+1) by omega)
  obtain ⟨w,h⟩ := mem_filter.mp m
  obtain ⟨b,mb,eb,db⟩ := launch T H.g (H.sw w) (by omega)
  exact ⟨b,⟨mb,eb,pos.mpr ⟨v,w,db,d⟩⟩,by rintro rfl; omega⟩

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma num_skip (d : G.dist c z ≠ i) : num G c (W.erase z) i = num G c W i :=
  num_same fun v dv => mem_erase.trans (and_iff_right (by rintro rfl; exact d dv))

lemma extra_C (T : G.IsTree) (H : Valid G S c 2 W) (F : Full G S c 2 W)
    (one : num G c W 3 = 1) (dz : G.dist c z = 2)
    (D : Lower G S c 2 W (W.erase z) 1) :
    ∃ U, Lower G S c 2 W U 1 ∧ num G c U 1 + 1 = num G c W 1 := by
  obtain ⟨p,u⟩ := card_eq_one.mp (show (layer G c 3 W).card = 1 by rw [← num_card,one])
  have mp : p ∈ layer G c 3 W := by rw [u]; simp
  obtain ⟨pw,dp⟩ := mem_filter.mp mp
  obtain ⟨v,dv,eq⟩ := atDist T c p (by omega : 1 ≤ G.dist c p)
  have mv := F v (H.g.2 p (H.sw pw) v eq) (by omega) (by omega)
  have vz : v ≠ z := by rintro rfl; omega
  have vp : p ≠ v := by rintro rfl; omega
  let U := (W.erase z).erase v
  have pu : p ∈ U := mem_erase.mpr ⟨vp,D.keep _ pw dp⟩
  have sub : U ⊆ W := (erase_subset _ _).trans D.sub
  have top : ∀ w ∈ U, w ≠ p → G.dist c w < G.dist c p := by
    intro w mw ne
    have := H.ht w (H.sw (sub mw))
    by_contra! h
    have m : w ∈ layer G c 3 W := mem_filter.mpr ⟨sub mw,by omega⟩
    rw [u,mem_singleton] at m
    contradiction
  refine ⟨U,⟨sub,?_,?_,?_⟩,?_⟩
  · intro x mx y my d rows
    apply D.ed x mx y my d
    apply stemStable T _ U pu top _ d rows
    intro w nw
    exact (mem_erase.trans (and_iff_right (by rintro rfl; exact nw eq))).symm
  · intro x m h
    exact mem_erase.mpr ⟨by rintro rfl; omega,D.keep x m h⟩
  · unfold U
    rw [num_skip (by omega : G.dist c v ≠ 2)]
    exact D.cost
  · exact (num_erase (mem_erase.mpr ⟨vz,mv⟩) dv).trans
      (num_skip (by omega : G.dist c z ≠ 1))

lemma Valid.oneInside (T : G.IsTree) (H : Valid G S c (k+1) W) (F : Full G S c (k+1) W)
    (L : Live G S c (k+1) W a) :
    ∃ U, Lower G (cut G S a c) a k (cut G W a c) U 1 ∧
      num G c U k = num G c (cut G W a c) k := by
  have p := L.2.2
  rw [← num_top_child] at p
  obtain ⟨z,m,d,D⟩ := (H.child T L.1 L.2.1).one T F.child (fun _ => child_root F L.1 L.2.1) p
  have := (mem_filter.mp m).2
  exact ⟨_,D,num_skip (by omega)⟩

lemma Valid.extraInside (T : G.IsTree) (H : Valid G S c (2+1) W) (F : Full G S c (2+1) W)
    (L : Live G S c (2+1) W a) (p : (label G c (2+1) W a).1 = 1) :
    ∃ U, Lower G (cut G S a c) a 2 (cut G W a c) U 1 ∧
      num G c U 2 + 1 = num G c (cut G W a c) 2 := by
  have h := H.child T L.1 L.2.1
  rw [← num_top_child] at p
  obtain ⟨z,m,d,D⟩ := h.one T F.child (fun _ => child_root F L.1 L.2.1) (by omega)
  obtain ⟨U,E,l⟩ := extra_C T h F.child p d D
  rw [num_up E.sub,num_up (Subset.rfl : cut G W a c ⊆ cut G W a c)] at l
  exact ⟨U,E,l⟩

lemma Valid.prepare (T : G.IsTree) (H : Valid G S c (k+1) W) (F : Full G S c (k+1) W)
    (bound : k ≤ 2) (la : Live G S c (k+1) W a) (lb : Live G S c (k+1) W b)
    (ne : a ≠ b) (one : (label G c (k+1) W a).1 = 1) :
    ∃ U R, Lower G (cut G S a c) a k (cut G W a c) U 1 ∧
      Lower G (cut G S b c) b k (cut G W b c) R 1 ∧
      (label G c (k+1) W a = label G c (k+1) W b →
        num G c U k + 1 < num G c R k ∨ num G c R k + 1 < num G c U k) := by
  obtain ⟨U,D,du⟩ := H.oneInside T F la
  obtain ⟨R,E,er⟩ := H.oneInside T F lb
  by_cases eq : label G c (k+1) W a = label G c (k+1) W b
  · obtain ⟨rfl,h⟩ := H.tied T F bound la lb ne eq
    rcases Nat.lt_or_gt_of_ne h with l|l
    · obtain ⟨A,K,ka⟩ := H.extraInside T F la one
      exact ⟨A,R,K,E,fun _ => .inl (by omega)⟩
    · rw [eq] at one
      obtain ⟨B,K,kb⟩ := H.extraInside T F lb one
      exact ⟨U,B,D,K,fun _ => .inr (by omega)⟩
  exact ⟨U,R,D,E,fun h => False.elim (eq h)⟩

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Lower.liftFirst (T : G.IsTree) (H : Valid G S c (k+1) W)
    (L : Live G S c (k+1) W a) (mn : FirstB G S c (k+1) W a)
    (D : Lower G (cut G S a c) a k (cut G W a c) U r) (p : 0 < r) :
    Lower G S c (k+1) W (splice G c a W U) r := by
  apply D.lift T H L.2.1
  intro x mx ex _ eq low _ _
  have := mn x ⟨mx,ex,by rw [eq]; exact L.2.2⟩
  omega

lemma Valid.doubleLift (T : G.IsTree) (H : Valid G S c (k+1) W)
    (la : Live G S c (k+1) W a) (lb : Live G S c (k+1) W b)
    (ne : a ≠ b) (one : (label G c (k+1) W a).1 = 1)
    (mn : FirstB G S c (k+1) W a)
    (next : ∀ v, Live G S c (k+1) W v → v ≠ a →
      (label G c (k+1) W b).2 ≤ (label G c (k+1) W v).2)
    (D : Lower G (cut G S a c) a k (cut G W a c) U 1)
    (E : Lower G (cut G S b c) b k (cut G W b c) R 1)
    (space : label G c (k+1) W a = label G c (k+1) W b →
      num G c U k + 1 < num G c R k ∨ num G c R k + 1 < num G c U k) :
    ∃ A, Lower G S c (k+1) W A 2 := by
  let X := splice G c a W U
  have d := D.liftFirst T H la mn (by decide)
  have eb : Lower G (cut G S b c) b k (cut G X b c) R 1 := by
    unfold X
    rwa [splice_other T la.2.1 lb.2.1 ne.symm D.sub]
  refine ⟨_,d.thenLower (eb.lift T (d.valid H) lb.2.1 ?_)⟩
  intro v mv ev vb eq low left right
  have same : label G c (k+1) X b = label G c (k+1) W b :=
    splice_label T la.2.1 lb.2.1 ne.symm D.sub
  rw [same] at eq low right
  by_cases va : v = a
  · subst v
    have fst : (label G c (k+1) X a).1 = (label G c (k+1) W a).1 := D.spliced.1
    have snd : (label G c (k+1) X a).2 + 1 = (label G c (k+1) W a).2 := D.spliced.2
    have h : label G c (k+1) W a = label G c (k+1) W b :=
      Prod.ext (fst.symm.trans eq) (snd.symm.trans low)
    have cutx : cut G X a c = U := splice_at D.sub
    rw [cutx,fst,one] at left
    rw [cutx,← h,one] at right
    have := space h
    omega
  have other : label G c (k+1) X v = label G c (k+1) W v :=
    splice_label T la.2.1 ev va D.sub
  rw [other] at eq low
  have := next v ⟨mv,ev,by rw [eq]; exact lb.2.2⟩ va
  omega

theorem Valid.two (T : G.IsTree) (H : Valid G S c k W) (F : Full G S c k W)
    (bound : k ≤ 3) (big : 2 ≤ num G c W (k+1)) :
    ∃ U, Lower G S c k W U 2 := by
  classical
  induction k generalizing S c W with
  | zero =>
    have := H.at_one T
    omega
  | succ k ih =>
    let M := S.filter (Live G S c (k+1) W)
    let f := fun x => (label G c (k+1) W x).2
    have ne : M.Nonempty := by
      obtain ⟨v,m,d⟩ := num_pos.mp (show 0 < num G c W (k+1+1) by omega)
      obtain ⟨a,ma,ea,da⟩ := launch T H.g (H.sw m) (by omega)
      exact ⟨a,mem_filter.mpr ⟨ma,ma,ea,pos.mpr ⟨v,m,da,d⟩⟩⟩
    obtain ⟨a,ma,least⟩ := exists_min_image M f ne
    have la := (mem_filter.mp ma).2
    have mn : FirstB G S c (k+1) W a := fun v l => least _ (mem_filter.mpr ⟨l.1,l⟩)
    by_cases high : 2 ≤ (label G c (k+1) W a).1
    · rw [← num_top_child] at high
      obtain ⟨U,D⟩ := ih (H.child T la.1 la.2.1) F.child (by omega) high
      exact ⟨_,D.liftFirst T H la mn (by decide)⟩
    have one : (label G c (k+1) W a).1 = 1 := by have := la.2.2; omega
    obtain ⟨z,lz,za⟩ := H.another T big la one
    have mz : z ∈ M.erase a := mem_erase.mpr ⟨za,mem_filter.mpr ⟨lz.1,lz⟩⟩
    obtain ⟨b,mb,next⟩ := exists_min_image (M.erase a) f ⟨z,mz⟩
    obtain ⟨ba,bM⟩ := mem_erase.mp mb
    have lb := (mem_filter.mp bM).2
    obtain ⟨U,R,D,E,space⟩ := H.prepare T F (by omega) la lb ba.symm one
    exact H.doubleLift T la lb ba.symm one mn
      (fun v l n => next _ (mem_erase.mpr ⟨n,mem_filter.mpr ⟨l.1,l⟩⟩)) D E space

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma valid_good (H : Good G S c k W) : Valid G S c k W :=
  ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1⟩

lemma LeastB.noLower (B : LeastB G S c k W) (sw : W ⊆ S)
    (D : Lower G S c k W U r) (p : 0 < r) : False := by
  have le := B U (D.sub.trans sw) D.ed
    (fun v _ d => ⟨fun m => D.sub m,fun m => D.keep v m d⟩)
  have cost := D.cost
  rw [num_card,num_card] at cost
  omega

lemma blocked_lower (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : LeastB G S c (k+1) W) (L : Live G S c (k+1) W b)
    (D : Lower G (cut G S b c) b k (cut G W b c) U r) (p : 0 < r) :
    ∃ a, Live G S c (k+1) W a ∧
      (label G c (k+1) W a).1 = (label G c (k+1) W b).1 ∧
      (label G c (k+1) W a).2 + r = (label G c (k+1) W b).2 := by
  by_contra no
  apply B.noLower H.sw (D.lift T H L.2.1 ?_) p
  intro a ma ea _ eq low _ _
  exact no ⟨a,⟨ma,ea,by rw [eq]; exact L.2.2⟩,eq,low⟩

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

lemma eraseHead (D : Lower G S b k W U 1) (hk : 0 < k) :
    Lower G S b k W (U.erase b) 1 := by
  refine ⟨(erase_subset _ _).trans D.sub,ed_erase_root D.ed,fun v m d =>
    mem_erase.mpr ⟨by rintro rfl; simp at d,D.keep v m d⟩,?_⟩
  rw [num_same (U:=U) (fun v d => mem_erase.trans
    (and_iff_right (by rintro rfl; simp at d; omega)))]
  exact D.cost

/-- An untouched arm without a penultimate mark stops before that level. -/
lemma stops (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Full G S c (k+1) W) (ea : G.Adj c a)
    (m : x ∈ cut G S a c) (no : (label G c (k+1) W a).2 = 0) :
    G.dist c x < k+1 := by
  obtain ⟨s,d⟩ := mem_filter.mp m
  by_contra! bad
  obtain ⟨z,dz,zx⟩ := atDist T c x bad
  have da : G.dist a z + 1 = G.dist c z := by
    rcases dirs T ea z with p|p
    · have := across T ea p d; omega
    exact p
  have h : 0 < num G c (cut G W a c) (k+1) :=
    num_pos.mpr ⟨z,mem_filter.mpr ⟨F z (H.g.2 _ s z zx) (by omega) dz.le,da⟩,dz⟩
  exact (Nat.ne_of_gt h) no

lemma deadCross (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Full G S c (k+1) W) (bound : k ≤ 2)
    (ea : G.Adj c a) (eb : G.Adj c b) (ne : a ≠ b)
    (ma : a ∈ S) (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (no : (label G c (k+1) W a).2 = 0)
    (sub : U ⊆ cut G W b c) (low : num G b U k = 0)
    (top : num G b U (k+1) = 0) (blank : b ∉ U)
    (eq : G.dist c x = G.dist c y)
    (rows : (splice G c b W U).val.map (G.dist x) =
      (splice G c b W U).val.map (G.dist y)) : False := by
  have small := stops T H F ea mx no
  have dx := (mem_filter.mp mx).2
  have dy := (mem_filter.mp my).2
  have ad := dist_eq_one_iff_adj.mpr ea
  have bd := dist_eq_one_iff_adj.mpr eb
  have ma' : a ∈ splice G c b W U := mem_union.mpr (.inl (mem_filter.mpr
    ⟨F a ma (by omega) (by omega),other_branch_in_side T eb ea ne.symm (by simp [ad])⟩))
  have m : G.dist x a ∈ (splice G c b W U).val.map (G.dist x) :=
    Multiset.mem_map.mpr ⟨a,ma',rfl⟩
  rw [rows,SimpleGraph.dist_comm (u:=x)] at m
  obtain ⟨z,mz,dz⟩ := Multiset.mem_map.mp m
  rcases mem_union.mp mz with p|p
  · have := across T eb (mem_filter.mp p).2 dy
    rw [SimpleGraph.dist_comm (u:=y)] at dz
    omega
  have h : G.dist b z < k := by
    have := H.ht _ (H.sw (mem_filter.mp (sub p)).1)
    have := (mem_filter.mp (sub p)).2
    have l : G.dist b z ≠ k := fun d => (Nat.ne_of_gt (num_pos.mpr ⟨z,p,d⟩)) low
    have t : G.dist b z ≠ k+1 := fun d => (Nat.ne_of_gt (num_pos.mpr ⟨z,p,d⟩)) top
    omega
  have pos : G.dist b z ≠ 0 := fun e => blank ((T.connected.dist_eq_zero_iff.mp e).symm ▸ p)
  have := par T b y z
  omega

lemma lowerInactive (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Full G S c (k+1) W) (bound : k ≤ 2)
    (e : G.Adj c b) (inactive : (label G c (k+1) W b).1 = 0)
    (least : ∀ a ∈ S, G.Adj c a → (label G c (k+1) W a).1 = 0 →
      0 < (label G c (k+1) W a).2 →
        (label G c (k+1) W b).2 ≤ (label G c (k+1) W a).2)
    (D : Lower G (cut G S b c) b k (cut G W b c) U 1) (blank : b ∉ U) :
    Lower G S c (k+1) W (splice G c b W U) 1 := by
  apply D.liftTests T H e
  intro a ma ea n ha hb _ _ x mx y my eq rows
  have na : (label G c (k+1) W a).2 = 0 := by
    by_contra! p
    have := least a ma ea (ha.trans inactive) (Nat.pos_of_ne_zero p)
    omega
  have cst := D.cost
  rw [num_low_child] at cst
  exact deadCross T H F bound ea e n ma mx my na D.sub (by omega)
    (D.same.trans ((num_top_child _).trans inactive)) blank eq rows

lemma Valid.onlyTip (T : G.IsTree) (H : Valid G S c (k+1) W)
    (one : num G c W (k+1+1) = 1) :
    ∃ b, Live G S c (k+1) W b ∧ (label G c (k+1) W b).1 = 1 ∧
      ∀ a, Live G S c (k+1) W a → a = b := by
  rw [num_card] at one
  obtain ⟨p,hp⟩ := card_eq_one.mp one
  have mp : p ∈ layer G c (k+1+1) W := by simp [hp]
  obtain ⟨wp,dp⟩ := mem_filter.mp mp
  obtain ⟨b,mb,eb,db⟩ := launch T H.g (H.sw wp) (by omega)
  have l : Live G S c (k+1) W b := ⟨mb,eb,pos.mpr ⟨p,wp,db,dp⟩⟩
  refine ⟨b,l,?_,?_⟩
  · have le := split_num (W:=W) T eb (k+1+1)
    rw [num_card,hp,card_singleton] at le
    change 1 = _ + (label G c (k+1) W b).1 at le
    have := l.2.2
    omega
  intro a la
  obtain ⟨v,mv,dv,ev⟩ := pos.mp la.2.2
  have m : v ∈ layer G c (k+1+1) W := mem_filter.mpr ⟨mv,ev⟩
  rw [hp,mem_singleton] at m
  subst v
  by_contra n
  have := other_branch_in_side T eb la.2.1 (Ne.symm n) dv
  omega

def HasSide (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∃ a ∈ S, G.Adj c a ∧ (label G c k W a).1 = 0 ∧ 0 < (label G c k W a).2

lemma Valid.side (T : G.IsTree) (H : Valid G S c (k+1) W)
    (e : G.Adj c b) (p : 0 < num G c (cut G W c b) (k+1))
    (only : ∀ a, Live G S c (k+1) W a → a = b) :
    HasSide G S c (k+1) W := by
  obtain ⟨v,mv,dv⟩ := num_pos.mp p
  obtain ⟨w,d⟩ := mem_filter.mp mv
  obtain ⟨a,ma,ea,da⟩ := launch T H.g (H.sw w) (by omega)
  refine ⟨a,ma,ea,?_,num_pos.mpr ⟨v,mem_filter.mpr ⟨w,da⟩,dv⟩⟩
  by_contra! n
  have := only a ⟨ma,ea,Nat.pos_of_ne_zero n⟩
  subst a; omega

lemma Valid.deplete (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Full G S c (k+1) W) (bound : k ≤ 2) (side : HasSide G S c (k+1) W) :
    ∃ a, G.Adj c a ∧ (label G c (k+1) W a).1 = 0 ∧
      ∃ U, U ⊆ cut G W a c ∧ Lower G S c (k+1) W (splice G c a W U) 1 := by
  classical
  induction k using Nat.strong_induction_on generalizing S c W with
  | h k ih =>
    let P := fun a => G.Adj c a ∧ (label G c (k+1) W a).1 = 0 ∧ 0 < (label G c (k+1) W a).2
    have nz : (S.filter P).Nonempty := by
      obtain ⟨a,ma,r⟩ := side
      exact ⟨a,mem_filter.mpr ⟨ma,r⟩⟩
    obtain ⟨a,m,mn⟩ := exists_min_image (S.filter P) (fun a => (label G c (k+1) W a).2) nz
    obtain ⟨ma,e,no,p⟩ := mem_filter.mp m
    have j := H.child T ma e
    have none : num G a (cut G W a c) (k+1) = 0 := (num_top_child _).trans no
    have yes : 0 < num G a (cut G W a c) k := by rw [num_low_child]; exact p
    have ex : ∃ U, Lower G (cut G S a c) a k (cut G W a c) U 1 ∧ a ∉ U := by
      cases k with
      | zero =>
        have w := child_root F ma e
        exact ⟨_,⟨erase_subset _ _,ed_erase_root j.ed,fun v m d =>
          mem_erase.mpr ⟨by rintro rfl; simp at d,m⟩,num_erase w SimpleGraph.dist_self⟩,notMem_erase _ _⟩
      | succ i =>
        obtain ⟨v,mv,dv⟩ := num_pos.mp yes
        obtain ⟨b,mb,eb,db⟩ := launch T j.g (j.sw mv) (by omega)
        have n : (label G a (i+1) (cut G W a c) b).1 = 0 := by
          rw [split_num T eb] at none
          change _ + (label G a (i+1) (cut G W a c) b).1 = 0 at none
          omega
        have s : HasSide G (cut G S a c) a (i+1) (cut G W a c) :=
          ⟨b,mb,eb,n,num_pos.mpr ⟨v,mem_filter.mpr ⟨mv,db⟩,dv⟩⟩
        obtain ⟨_,_,_,_,_,D⟩ := ih i (by omega) j F.child (by omega) s
        exact ⟨_,eraseHead D (by omega),notMem_erase _ _⟩
    obtain ⟨U,D,h⟩ := ex
    exact ⟨a,e,no,U,D.sub,lowerInactive T H F bound e no
      (fun b mb eb n p => mn _ (mem_filter.mpr ⟨mb,eb,n,p⟩)) D h⟩

theorem Valid.oneExtra (T : G.IsTree) (H : Valid G S c k W)
    (F : Full G S c k W) (bound : k ≤ 3)
    (one : num G c W (k+1) = 1) (big : 2 ≤ num G c W k) :
    ∃ U, Lower G S c k W U 2 := by
  induction k generalizing S c W with
  | zero =>
    rw [num_card] at big
    have le : (layer G c 0 W).card ≤ 1 := card_le_one.mpr (by
      intro x mx y my
      exact (T.connected.dist_eq_zero_iff.mp (mem_filter.mp mx).2).symm.trans
        (T.connected.dist_eq_zero_iff.mp (mem_filter.mp my).2))
    omega
  | succ k ih =>
    obtain ⟨b,L,n,only⟩ := H.onlyTip T one
    have j := H.child T L.1 L.2.1
    have top : num G b (cut G W b c) (k+1) = 1 := (num_top_child _).trans n
    by_cases hi : 2 ≤ num G b (cut G W b c) k
    · obtain ⟨R,D⟩ := ih j F.child (by omega) top hi
      exact ⟨_,D.lift T H L.2.1 (fun a m e ne h _ _ _ =>
        ne (only _ ⟨m,e,by rw [h,n]; decide⟩))⟩
    rw [split_num T L.2.1,← num_up (W:=W) (Subset.rfl : cut G W b c ⊆ cut G W b c)] at big
    obtain ⟨a,e,no,U,sub,D⟩ := H.deplete T F (by omega) (H.side T L.2.1 (by omega) only)
    have ne : b ≠ a := by rintro rfl; omega
    obtain ⟨_,_,_,E⟩ := j.one T F.child (fun _ => child_root F L.1 L.2.1) (by omega)
    let R := splice G c a W U
    have d : cut G R b c = cut G W b c := splice_other T e L.2.1 ne sub
    rw [← d] at E
    refine ⟨_,D.thenLower (E.lift T (D.valid H) L.2.1 ?_)⟩
    intro x m f xb eq _ _ _
    rw [show label G c (k+1) R b = label G c (k+1) W b from
      splice_label T e L.2.1 ne sub] at eq
    have l : Live G S c (k+1) R x := ⟨m,f,by rw [eq,n]; decide⟩
    obtain ⟨v,mv,dv,hv⟩ := pos.mp l.2.2
    exact xb (only x ⟨m,f,pos.mpr ⟨v,D.sub mv,dv,hv⟩⟩)

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def Locked (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ U r, 0 < r → Lower G S c k W U r → False

def Thin (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  (score G S c (k+1) W).card ≤ 1

lemma Thin.child (F : Thin G S c (k+1) W) : Thin G (cut G S b c) b k (cut G W b c) := by
  apply le_trans _ F
  apply card_le_card
  intro x m
  obtain ⟨u,h,l⟩ := mem_filter.mp m
  obtain ⟨s,n⟩ := mem_sdiff.mp u
  obtain ⟨a,d⟩ := mem_filter.mp s
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,fun w => n (mem_filter.mpr ⟨w,d⟩)⟩,by omega⟩

lemma Locked.bud (T : G.IsTree) (H : Valid G S c (k+1) W) (B : Locked G S c (k+1) W)
    (p : 0 < num G c W (k+1+1)) :
    ∃ z ∈ S, z ∉ W ∧ G.dist c z = k+1 := by
  by_contra! all
  obtain ⟨z,m,d,e⟩ := dropPenultimate T H.g H.sw H.ed
    (fun w h => H.ht w (H.sw h)) (num_pos.mp p)
    (fun x m h _ => Classical.byContradiction (fun n => all x m n h))
  exact B _ 1 (by decide) ⟨erase_subset _ _,e,fun v mv dv =>
    mem_erase.mpr ⟨by rintro rfl; omega,mv⟩,num_erase m d⟩

lemma Locked.child (T : G.IsTree) (H : Valid G S c (k+1) W) (B : Locked G S c (k+1) W)
    (L : Live G S c (k+1) W b) (mn : FirstB G S c (k+1) W b) :
    Locked G (cut G S b c) b k (cut G W b c) :=
  fun _ _ p D => B _ _ p (D.liftFirst T H L mn p)

lemma Locked.rival (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Locked G S c (k+1) W) (L : Live G S c (k+1) W b)
    (D : Lower G (cut G S b c) b k (cut G W b c) U r) (p : 0 < r) :
    ∃ a, Live G S c (k+1) W a ∧
      (label G c (k+1) W a).1 = (label G c (k+1) W b).1 ∧
      (label G c (k+1) W a).2 + r = (label G c (k+1) W b).2 := by
  by_contra no
  apply B _ _ p (D.lift T H L.2.1 ?_)
  intro a ma ea _ eq low _ _
  exact no ⟨a,⟨ma,ea,by rw [eq]; exact L.2.2⟩,eq,low⟩

structure Exception (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (a : V) : Prop where
  ma : a ∈ S
  ea : G.Adj c a
  outside : ∀ b ∈ S, G.Adj c b → b ≠ a → ∀ v ∈ cut G S b c,
    G.dist c v ≤ k → v ∈ W
  inside : ∀ v ∈ S, 0 < G.dist c v → G.dist c v < k → v ∈ W
  unique : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = k → G.dist c y = k → x ∉ W → y ∉ W → x = y

lemma Locked.exception (T : G.IsTree) (H : Valid G S c (k+1) W) (B : Locked G S c (k+1) W)
    (p : 0 < num G c W (k+1+1)) (F : Thin G S c (k+1) W) :
    ∃ a, Exception G S c (k+1) W a := by
  obtain ⟨z,mz,nz,dz⟩ := B.bud T H p
  obtain ⟨a,ma,ea,da⟩ := launch T H.g mz (by omega)
  have sole (x) (m : x ∈ S) (h : 0 < G.dist c x) (l : G.dist c x ≤ k+1) (n : x ∉ W) :
      x = z := card_le_one.mp F x
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,n⟩,by omega⟩)
    z (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mz,nz⟩,by omega⟩)
  refine ⟨a,ma,ea,?_,?_,?_⟩
  · intro b mb eb ne v mv d
    obtain ⟨s,h⟩ := mem_filter.mp mv
    by_contra n
    obtain rfl := sole v s (by omega) d n
    have := other_branch_in_side T eb ea ne da
    omega
  · intro x m h l
    by_contra n
    have := sole x m h l.le n
    subst x
    omega
  · intro x mx y my dx dy nx ny
    exact (sole x mx (by omega) dx.le nx).trans (sole y my (by omega) dy.le ny).symm

lemma Exception.full (E : Exception G S c (k+1) W a)
    (L : Live G S c (k+1) W b) (ne : b ≠ a) :
    Full G (cut G S b c) b k (cut G W b c) := by
  intro x m _ l
  have d := (mem_filter.mp m).2
  exact mem_filter.mpr ⟨E.outside b L.1 L.2.1 ne x m (by omega),d⟩

lemma Exception.mark (E : Exception G S c (k+1) W a)
    (L : Live G S c (k+1) W b) (ne : b ≠ a) : b ∈ cut G W b c := by
  have d := dist_eq_one_iff_adj.mpr L.2.1
  have t : G.dist b b + 1 = G.dist c b := by simp [d]
  exact mem_filter.mpr ⟨E.outside b L.1 L.2.1 ne b
    (mem_filter.mpr ⟨L.1,t⟩) (by omega),t⟩

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Exception.unit (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Locked G S c (k+1) W) (E : Exception G S c (k+1) W a)
    (bound : k ≤ 3) (L : Live G S c (k+1) W b) (ne : b ≠ a) :
    (label G c (k+1) W b).1 = 1 := by
  classical
  by_contra n
  let f := label G c (k+1) W
  let M := S.filter fun x => G.Adj c x ∧ x ≠ a ∧ 2 ≤ (f x).1
  have high : 2 ≤ (f b).1 := by have := L.2.2; unfold f; omega
  have mb : b ∈ M := mem_filter.mpr ⟨L.1,L.2.1,ne,high⟩
  obtain ⟨v,mv,least⟩ := exists_min_image M (fun x => (f x).2) ⟨b,mb⟩
  obtain ⟨s,e,r,p⟩ := mem_filter.mp mv
  have lv : Live G S c (k+1) W v := ⟨s,e,lt_of_lt_of_le (by decide : 0 < 2) p⟩
  have h := H.child T s e
  have u := E.full lv r
  have t : 2 ≤ num G v (cut G W v c) (k+1) := by rw [num_top_child]; exact p
  obtain ⟨_,_,_,D⟩ := h.one T u (fun _ => E.mark lv r) (by omega)
  obtain ⟨R,J⟩ := h.two T u bound t
  have force {U i} (d : Lower G (cut G S v c) v k (cut G W v c) U i) (ip : 0 < i) :
      (f a).2 + i = (f v).2 := by
    obtain ⟨x,lx,ex,dx⟩ := B.rival T H lv d ip
    change (f x).1 = (f v).1 at ex
    change (f x).2 + i = (f v).2 at dx
    by_cases eq : x = a
    · rwa [← eq]
    have := least x (mem_filter.mpr ⟨lx.1,lx.2.1,eq,by omega⟩)
    omega
  have := force D (by decide)
  have := force J (by decide)
  omega

structure Fork (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V)
    (a b : V) : Prop extends Exception G S c k W a where
  left : Live G S c k W a
  right : Live G S c k W b
  ne : b ≠ a
  one : (label G c k W a).1 = 1
  unit : (label G c k W b).1 = 1
  offset : (label G c k W a).2 + 1 = (label G c k W b).2
  low : ∀ v, Live G S c k W v → v ≠ a → (label G c k W b).2 ≤ (label G c k W v).2

lemma Fork.more (T : G.IsTree) (H : Valid G S c (k+1) W)
    (K : Fork G S c (k+1) W a b) (big : 3 ≤ num G c W (k+1+1)) :
    ∃ z, Live G S c (k+1) W z ∧ z ≠ a ∧ z ≠ b := by
  by_contra no
  have sub : layer G c (k+1+1) (cut G W c a) ⊆ layer G c (k+1+1) (cut G W b c) := by
    intro v m
    obtain ⟨u,d⟩ := mem_filter.mp m
    obtain ⟨w,r⟩ := mem_filter.mp u
    obtain ⟨z,mz,ez,dz⟩ := launch T H.g (H.sw w) (by omega)
    have zb : z = b := by
      by_contra n
      exact no ⟨z,⟨mz,ez,pos.mpr ⟨v,w,dz,d⟩⟩,by rintro rfl; omega,n⟩
    subst z
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨w,dz⟩,d⟩
  rw [split_num T K.ea] at big
  have oa : num G c (cut G W a c) (k+1+1) = 1 := K.one
  have ob : num G c (cut G W b c) (k+1+1) = 1 := K.unit
  have le := card_le_card sub
  rw [← num_card,← num_card] at le
  omega

lemma Locked.only (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Locked G S c (k+1) W) (E : Exception G S c (k+1) W a)
    (big : 3 ≤ num G c W (k+1+1))
    (all : ∀ v, Live G S c (k+1) W v → v = a) :
    Locked G (cut G S a c) a k (cut G W a c) ∧
      3 ≤ num G a (cut G W a c) (k+1) := by
  have z : num G c (cut G W c a) (k+1+1) = 0 := by
    by_contra! n
    obtain ⟨v,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
    obtain ⟨w,r⟩ := mem_filter.mp m
    obtain ⟨b,mb,eb,db⟩ := launch T H.g (H.sw w) (by omega)
    rw [all b ⟨mb,eb,pos.mpr ⟨v,w,db,d⟩⟩] at db
    omega
  rw [split_num T E.ea,z,zero_add] at big
  have la : Live G S c (k+1) W a := ⟨E.ma,E.ea,by
    change 0 < num G c (cut G W a c) (k+1+1)
    omega⟩
  exact ⟨B.child T H la (fun v l => by rw [all v l]),
    by rw [num_up (Subset.rfl : cut G W a c ⊆ cut G W a c)]; exact big⟩

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Valid.fewChildren (T : G.IsTree) (H : Valid G S c 1 W)
    (one : num G c W 2 = 1) : num G c W 1 ≤ 2 := by
  classical
  rw [num_card]
  let f := fun v => num G c (cut G W v c) 2
  have le (v) : f v ≤ num G c W 2 := by
    unfold f
    rw [num_card,num_card]
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have bd : (layer G c 1 W).card ≤ ({0,1} : Finset ℕ).card := by
    apply card_le_card_of_injOn f
    · intro v _
      have := le v
      change f v ∈ ({0,1} : Finset ℕ)
      simp only [mem_insert,mem_singleton]
      omega
    intro v mv w mw eq
    obtain ⟨vm,vd⟩ := mem_filter.mp mv
    obtain ⟨wm,wd⟩ := mem_filter.mp mw
    apply H.first_test T vm wm (dist_eq_one_iff_adj.mp vd) (dist_eq_one_iff_adj.mp wd)
    intro i lo hi
    have : i = 2 := by omega
    subst i
    exact eq
  simpa using bd

lemma Fork.notTwo (T : G.IsTree) (H : Valid G S c 1 W) (B : Locked G S c 1 W)
    (K : Fork G S c 1 W a b) (big : 3 ≤ num G c W 2) : False := by
  obtain ⟨z,lz,za,zb⟩ := K.more (k:=0) T H big
  have t := K.toException.unit (k:=0) T H B (by decide) lz za
  apply zb
  apply H.first_test T (mem_filter.mp (K.mark (k:=0) lz za)).1
    (mem_filter.mp (K.mark (k:=0) K.right K.ne)).1 lz.2.1 K.right.2.1
  intro i lo hi
  have : i = 2 := by omega
  subst i
  exact t.trans K.unit.symm

lemma Fork.zeroB (T : G.IsTree) (H : Valid G S c 2 W) (B : Locked G S c 2 W)
    (K : Fork G S c 2 W a b) (big : 3 ≤ num G c W 3) :
    (label G c 2 W a).2 = 0 := by
  obtain ⟨z,lz,za,zb⟩ := K.more (k:=1) T H big
  have t := K.toException.unit (k:=1) T H B (by decide) lz za
  have hi : (label G c 2 W z).2 ≤ 2 := by
    rw [← num_low_child (k:=1)]
    apply (H.child (k:=1) T lz.1 lz.2.1).fewChildren T
    exact (num_top_child 1).trans t
  by_contra! n
  have r := K.low z lz za
  have d := K.offset
  have eq : (label G c 2 W z).2 = (label G c 2 W b).2 := by omega
  apply zb
  apply H.first_test T (mem_filter.mp (K.mark (k:=1) lz za)).1
    (mem_filter.mp (K.mark (k:=1) K.right K.ne)).1 lz.2.1 K.right.2.1
  intro i lo hi
  rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
  · exact eq
  exact t.trans K.unit.symm

/-- In the height-three split the lone B vertex on the low side is blank.
In height four all second vertices are marked. -/
lemma Fork.second_adj (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Locked G S c (k+1) W) (K : Fork G S c (k+1) W a b)
    (big : 3 ≤ num G c W (k+1+1)) (bound : k ≤ 2)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S a c)
    (ex : G.Adj a x) (ey : G.Adj a y)
    (small : num G c (cut G W a c) k ≤ 1) : x = y := by
  have dx := (mem_filter.mp mx).2
  have dy := (mem_filter.mp my).2
  rw [dist_eq_one_iff_adj.mpr ex] at dx
  rw [dist_eq_one_iff_adj.mpr ey] at dy
  obtain ⟨sx,tx⟩ := mem_filter.mp mx
  obtain ⟨sy,ty⟩ := mem_filter.mp my
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · exact False.elim (K.notTwo T H B big)
  · have h : num G c (cut G W a c) 2 = 0 := K.zeroB T H B big
    apply K.unique x sx y sy (by omega) (by omega)
    · intro w
      have := num_pos.mpr (show ∃ u ∈ cut G W a c, G.dist c u = 2 from
        ⟨x,mem_filter.mpr ⟨w,tx⟩,by omega⟩)
      omega
    intro w
    have := num_pos.mpr (show ∃ u ∈ cut G W a c, G.dist c u = 2 from
      ⟨y,mem_filter.mpr ⟨w,ty⟩,by omega⟩)
    omega
  rw [num_card] at small
  exact card_le_one.mp small x
    (mem_filter.mpr ⟨mem_filter.mpr ⟨K.inside x sx (by omega) (by omega),tx⟩,by omega⟩)
    y (mem_filter.mpr ⟨mem_filter.mpr ⟨K.inside y sy (by omega) (by omega),ty⟩,by omega⟩)

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Valid.clear (T : G.IsTree) (H : Valid G S c k W)
    (all : ∀ x ∈ S, G.dist c x = 1 → x ∈ W) :
    ∃ U ⊆ W, ED G S c U ∧ num G c U 1 = 0 ∧
      ∀ x ∈ W, G.dist c x ≠ 1 → x ∈ U := by
  classical
  let L := W.filter (G.Adj c)
  have mask : ∀ x, x ∈ L ↔ x ∈ S ∧ G.Adj c x := by
    intro x
    exact ⟨fun m => ⟨H.sw (mem_filter.mp m).1,(mem_filter.mp m).2⟩,
      fun m => mem_filter.mpr ⟨all x m.1 (dist_eq_one_iff_adj.mpr m.2),m.2⟩⟩
  refine ⟨W \ L,sdiff_subset,?_,?_,fun x m n => mem_sdiff.mpr
    ⟨m,fun l => n (dist_eq_one_iff_adj.mpr (mem_filter.mp l).2)⟩⟩
  · intro x mx y my d r
    by_cases p : 1 ≤ G.dist c x
    · apply H.ed x mx y my d
      have dec : W.val = (W \ L).val + L.val := by
        change W.val = ((W \ L).disjUnion L sdiff_disjoint).val
        rw [disjUnion_eq_union,sdiff_union_of_subset (show L ⊆ W from filter_subset _ _)]
      rw [dec,Multiset.map_add,Multiset.map_add,r,nearRow T H.g mask mx p,
        nearRow T H.g mask my (by omega),d]
    exact (T.connected.dist_eq_zero_iff.mp (show G.dist c x = 0 by omega)).symm.trans
      (T.connected.dist_eq_zero_iff.mp (show G.dist c y = 0 by omega))
  · by_contra! n
    obtain ⟨x,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
    obtain ⟨w,u⟩ := mem_sdiff.mp m
    exact u (mem_filter.mpr ⟨w,dist_eq_one_iff_adj.mp d⟩)

lemma Valid.clearAfter (T : G.IsTree) (H : Valid G S c 2 W) (F : Full G S c 2 W)
    (p : 0 < num G c W 3) :
    ∃ U, Lower G S c 2 W U 1 ∧ num G c U 1 = 0 := by
  obtain ⟨z,m,d,D⟩ := H.one T F (fun h => by omega) p
  have full (x) (s : x ∈ S) (r : G.dist c x = 1) : x ∈ W.erase z :=
    mem_erase.mpr ⟨by rintro rfl; omega,F x s (by omega) (by omega)⟩
  obtain ⟨U,su,e,q,keep⟩ := (D.valid H).clear T full
  have eq : num G c U 2 = num G c (W.erase z) 2 :=
    num_same fun v dv => ⟨fun l => su l,fun l => keep v l (by omega)⟩
  exact ⟨U,⟨su.trans D.sub,e,fun x t h => keep x (D.keep x t h) (by omega),
    by rw [eq]; exact D.cost⟩,q⟩

lemma Valid.rootAfter (T : G.IsTree) (H : Valid G S c 1 W) (F : Full G S c 1 W)
    (p : 0 < num G c W 2) :
    ∃ U, Lower G S c 1 W U 1 ∧ num G c U 0 = 0 := by
  obtain ⟨z,m,d,D⟩ := H.one T F (fun h => by omega) p
  refine ⟨(W.erase z).erase c,⟨(erase_subset _ _).trans D.sub,ed_erase_root D.ed,
    fun x t h => mem_erase.mpr ⟨by rintro rfl; simp at h,D.keep x t h⟩,?_⟩,?_⟩
  · rw [num_skip (by simp : G.dist c c ≠ 1)]
    exact D.cost
  by_contra! n
  obtain ⟨v,h,s⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
  exact (mem_erase.mp h).1 (T.connected.dist_eq_zero_iff.mp s).symm

lemma Fork.clearY (T : G.IsTree) (H : Valid G S c (k+1) W)
    (K : Fork G S c (k+1) W a b) (p : 1 ≤ k) (l : k ≤ 2) :
    ∃ U, Lower G (cut G S b c) b k (cut G W b c) U 1 ∧ num G c U k = 0 := by
  have h := H.child T K.right.1 K.right.2.1
  have f := K.full K.right K.ne
  have hpos : 0 < num G b (cut G W b c) (k+1) := by rw [num_top_child]; exact K.right.2.2
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · obtain ⟨U,D,r⟩ := h.rootAfter T f hpos
    exact ⟨U,D,(num_up (i:=0) D.sub).symm.trans r⟩
  obtain ⟨U,D,r⟩ := h.clearAfter T f hpos
  exact ⟨U,D,(num_up (i:=1) D.sub).symm.trans r⟩

lemma Fork.third_pos (T : G.IsTree) (H : Valid G S c (k+1) W)
    (K : Fork G S c (k+1) W a b) (p : 1 ≤ k) :
    0 < num G c (cut G W a c) k := by
  obtain ⟨z,m,d,r⟩ := pos.mp K.left.2.2
  obtain ⟨v,h,t⟩ := atDist T c z (show k ≤ G.dist c z by omega)
  have dv : G.dist a v+1 = G.dist c v := by
    rcases dirs T K.ea v with f|f
    · have := across T K.ea f d; omega
    exact f
  exact num_pos.mpr ⟨v,mem_filter.mpr
    ⟨K.inside v (H.g.2 z (H.sw m) v t) (by omega) (by omega),dv⟩,h⟩

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Fork.hit (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Locked G S c (k+1) W) (K : Fork G S c (k+1) W a b)
    (big : 3 ≤ num G c W (k+1+1)) (bound : k ≤ 2)
    (D : Lower G (cut G S b c) b k (cut G W b c) U 1)
    (zero : num G c U k = 0) (p : 1 ≤ k)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (dep : G.dist c x = G.dist c y)
    (rows : (splice G c b W U).val.map (G.dist x) =
      (splice G c b W U).val.map (G.dist y)) : False := by
  let R := splice G c b W U
  have dx := (mem_filter.mp mx).2
  have dy := (mem_filter.mp my).2
  have ea := K.ea
  have eb := K.right.2.1
  have ca : cut G R a c = cut G W a c := splice_other T eb ea K.ne.symm D.sub
  have cb : cut G R b c = U := splice_at D.sub
  have tall := K.third_pos T H p
  have bd : ∀ v ∈ R, G.dist c v ≤ k+3 :=
    fun v m => by have := H.ht v (H.sw (splice_sub D.sub m)); omega
  have eq := two_levels T dep rows bd
  rw [part_zero T ea dx,part_zero T eb dy] at eq
  change num G c (cut G R a c) k + part G R c x k 1 =
    num G c (cut G R b c) k + part G R c y k 1 at eq
  rw [ca,cb,zero] at eq
  have cap := next_le (W:=R) T eb dy k
  change part G R c y k 1 ≤ num G c (cut G R b c) (k+2) at cap
  rw [cb,← num_up D.sub,D.same,num_top_child,K.unit] at cap
  have low : num G c (cut G W a c) k ≤ 1 := by omega
  have py : part G R c y k 1 = 1 := by omega
  have px : part G R c x k 1 = 0 := by omega
  have deep : 0 < G.dist a x := by
    by_contra! h
    have yb := T.connected.dist_eq_zero_iff.mp (show G.dist b y = 0 by omega)
    subst y
    rw [part_end T eb k 0] at py
    omega
  obtain ⟨v,mv,ev,dv⟩ := launch T (restrictG T ea H.g K.ma).2 mx deep
  obtain ⟨w,mw,dw,hw⟩ := pos.mp K.left.2.2
  have wa : w ∈ cut G S a c := mem_filter.mpr ⟨H.sw mw,dw⟩
  obtain ⟨z,mz,ez,dz⟩ := launch T (restrictG T ea H.g K.ma).2 wa (by omega)
  obtain rfl := K.second_adj T H B big bound mv mz ev ez low
  have wr : w ∈ cut G R a c := ca.symm ▸ (show w ∈ cut G W a c from mem_filter.mpr ⟨mw,dw⟩)
  rw [Route1908.second T ea dx ev dv k] at px
  apply (Multiset.count_eq_zero.mp px)
  exact Multiset.mem_map.mpr ⟨w,mem_filter.mpr ⟨(mem_filter.mp wr).1,dw,dz⟩,hw⟩

lemma Fork.impossible (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Locked G S c (k+1) W) (K : Fork G S c (k+1) W a b)
    (big : 3 ≤ num G c W (k+1+1)) (bound : k ≤ 2) : False := by
  have p : 1 ≤ k := by
    by_contra! n
    obtain rfl : k = 0 := by omega
    exact K.notTwo T H B big
  obtain ⟨U,D,d⟩ := K.clearY T H p bound
  apply B _ 1 (by decide) (D.liftTests T H K.right.2.1 ?_)
  intro v m e _ eq low _ _ x mx y my dep rows
  have va : v = a := by
    by_contra n
    have := K.low v ⟨m,e,by rw [eq]; exact K.right.2.2⟩ n
    omega
  subst v
  exact K.hit T H B big bound D d p mx my dep rows

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma repeat_size (L : Live G S c k W b) (R : Repeated G S c k W b) :
    2 ≤ (members G S c k W b).card := by
  obtain ⟨a,la,eq,n⟩ := R
  have le := card_le_card (insert_subset ((mem_members L).mpr ⟨la,eq⟩)
    (singleton_subset_iff.mpr ((mem_members L).mpr ⟨L,rfl⟩)))
  simpa [n] using le

/-- Local obligations left after all height-five counting steps. -/
structure Last5 (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (b : V) : Prop where
  many : Uniform G S c 4 W b → 3 ≤ (label G c 4 W b).1 →
    (members G S c 4 W b).card = 3 → 8 ≤ blanks G S c 4 W b
  sameTwo : Uniform G S c 4 W b → (label G c 4 W b).1 = 2 →
    3 ≤ (members G S c 4 W b).card → (members G S c 4 W b).card ≤ 6 →
    8 ≤ blanks G S c 4 W b
  tiedTwo : ExactlyTwo G S c 4 W b → 2 ≤ (label G c 4 W b).1 →
    (FirstB G S c 4 W b → (label G c 4 W b).1 = 2) →
    5 ≤ blanks G S c 4 W b
  threeTwo : FirstB G S c 4 W b → (members G S c 4 W b).card = 3 →
    (label G c 4 W b).1 = 2 → 5 ≤ blanks G S c 4 W b
  secondOne : SecondB G S c 4 W b → 3 ≤ (members G S c 4 W b).card →
    (∃ a ∈ members G S c 4 W b, band G S c 4 W 2 a = ∅) →
    label G c 4 W b = (1,1) → 4 ≤ blanks G S c 4 W b

def FinalFive : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ (S : Finset V) (c : V) (W : Finset V), Shortage G S c 4 W →
      ∀ b, Live G S c 4 W b → Last5 G S c W b

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def Ward (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∀ U ⊆ W, ED G S c U → 0 < num G c U (k+1) → num G c W k ≤ num G c U k

lemma Ward.locked (B : Ward G S c k W) (pos : 0 < num G c W (k+1)) :
    Locked G S c k W := by
  intro U r h D
  have := B U D.sub D.ed (by rw [D.same]; exact pos)
  have := D.cost
  omega

lemma wardLift (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Ward G S c (k+1) W) (e : G.Adj c b)
    (low : ∀ a, Live G S c (k+1) W a → a ≠ b →
        (label G c (k+1) W b).2 ≤ (label G c (k+1) W a).2) :
    Ward G (cut G S b c) b k (cut G W b c) := by
  intro U su eu pu
  by_contra! lt
  let R := splice G c b W U
  have sr : R ⊆ W := splice_sub su
  have other : cut G R c b = cut G W c b := by
    ext v
    simp only [R,splice,cut,mem_filter,mem_union]
    exact ⟨fun m => ⟨m.1.elim And.left (fun a => (mem_filter.mp (su a)).1),m.2⟩,
      fun m => ⟨.inl m,m.2⟩⟩
  have atb : cut G R b c = U := splice_at su
  have old : num G c U (k+1+1) = num G b U (k+1) := (num_up su).symm
  have euR : ED G S c R := by
    by_contra bad
    obtain ⟨a,ma,f,n,⟨x,mx,y,my,d,r⟩,_⟩ := insertBlocked T e H.g
      (filter_subset_filter _ H.sw) (su.trans (filter_subset_filter _ H.sw)) (H.outside T e) eu bad
    have comp := descentBin (W:=R) T f e (mem_filter.mp mx).2 (mem_filter.mp my).2
      (fun _ m => H.ht _ (H.sw (sr m))) d r
    have lab : label G c (k+1) W a = label G c (k+1) R b :=
      (splice_label T e f n su).symm.trans (Prod.ext (comp _ (by omega)) (comp _ le_rfl))
    change label G c (k+1) W a = (num G c (cut G R b c) (k+1+1),num G c (cut G R b c) (k+1)) at lab
    rw [atb,old,← num_up su] at lab
    have h := low a ⟨ma,f,by rw [lab]; exact pu⟩ n
    rw [lab,← num_low_child] at h
    exact not_le_of_gt lt h
  have up : 0 < num G c R (k+1+1) := by
    rw [split_num T e,atb,old]
    omega
  have le := B R sr euR up
  rw [split_num T e,split_num (W:=R) T e,other,atb,← num_up su,
    ← num_up (Subset.rfl : cut G W b c ⊆ cut G W b c)] at le
  omega

structure Sparse (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop where
  top : ∀ v ∈ S, G.dist c v = k+1 → v ∈ W
  bud : ∀ x ∈ S, ∀ y ∈ S, G.dist c x = k → G.dist c y = k → x ∉ W → y ∉ W → x = y
  near : ∀ x ∈ S, ∀ y ∈ S, 0 < G.dist c x → G.dist c x < k →
    0 < G.dist c y → G.dist c y < k → x ∉ W → y ∉ W → x = y

lemma Sparse.child (F : Sparse G S c (k+1) W) :
    Sparse G (cut G S a c) a k (cut G W a c) := by
  constructor
  · intro v m r
    obtain ⟨s,d⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨F.top v s (by omega),d⟩
  · intro x mx y my dx dy nx ny
    obtain ⟨s,p⟩ := mem_filter.mp mx
    obtain ⟨t,q⟩ := mem_filter.mp my
    exact F.bud x s y t (by omega) (by omega) (fun w => nx (mem_filter.mpr ⟨w,p⟩))
      (fun w => ny (mem_filter.mpr ⟨w,q⟩))
  intro x mx y my px dx py dy nx ny
  obtain ⟨s,p⟩ := mem_filter.mp mx
  obtain ⟨t,q⟩ := mem_filter.mp my
  exact F.near x s y t (by omega) (by omega) (by omega) (by omega)
    (fun w => nx (mem_filter.mpr ⟨w,p⟩)) (fun w => ny (mem_filter.mpr ⟨w,q⟩))

lemma Locked.missing (T : G.IsTree) (H : Valid G S c k W)
    (B : Locked G S c k W) (tip : 0 < num G c W (k+1)) :
    ∃ z ∈ S, G.dist c z = k ∧ z ∉ W ∧ ∃ w ∈ W, G.Adj z w ∧ G.dist c w = k+1 := by
  by_contra! no
  obtain ⟨v,m,d,e⟩ := dropPenultimate T H.g H.sw H.ed (fun w n => H.ht w (H.sw n))
    (num_pos.mp tip) (fun z s h t => by
      obtain ⟨w,u,r,p⟩ := t
      exact Classical.byContradiction fun n => no z s h n w u r p)
  exact B _ 1 (by decide) ⟨erase_subset _ _,e,fun w n p => mem_erase.mpr
    ⟨by rintro rfl; omega,n⟩,num_erase m d⟩

lemma splitPair (T : G.IsTree) (H : Valid G S c k W) (two : num G c W (k+1) = 2)
    (la : Live G S c k W a) (lb : Live G S c k W b) (ne : a ≠ b) :
    (label G c k W a).1 = 1 ∧ (label G c k W b).1 = 1 ∧
    ∀ v, Live G S c k W v → v = a ∨ v = b := by
  obtain ⟨p,mp,ap,dp⟩ := pos.mp la.2.2
  obtain ⟨q,mq,bq,dq⟩ := pos.mp lb.2.2
  have pq : p ≠ q := by
    rintro rfl
    have := other_branch_in_side T la.2.1 lb.2.1 ne bq
    omega
  have eq : layer G c (k+1) W = {p,q} := by
    rw [num_card] at two
    exact (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨mp,dp⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mq,dq⟩))) (by unfold layer at two; simp [two,pq])).symm
  have fa : 0 < num G c (cut G W c a) (k+1) := num_pos.mpr ⟨q,mem_filter.mpr
    ⟨mq,other_branch_in_side T la.2.1 lb.2.1 ne bq⟩,dq⟩
  have fb : 0 < num G c (cut G W c b) (k+1) := num_pos.mpr ⟨p,mem_filter.mpr
    ⟨mp,other_branch_in_side T lb.2.1 la.2.1 ne.symm ap⟩,dp⟩
  have sa := split_num (W:=W) T la.2.1 (k+1)
  have sb := split_num (W:=W) T lb.2.1 (k+1)
  change _ = _ + (label G c k W a).1 at sa
  change _ = _ + (label G c k W b).1 at sb
  have := la.2.2
  have := lb.2.2
  refine ⟨by omega,by omega,?_⟩
  intro v l
  obtain ⟨u,m,d,r⟩ := pos.mp l.2.2
  have h : u ∈ layer G c (k+1) W := mem_filter.mpr ⟨m,r⟩
  rw [eq,mem_insert,mem_singleton] at h
  by_contra! n
  rcases h with rfl|rfl
  · have := other_branch_in_side T l.2.1 la.2.1 n.1 ap; omega
  have := other_branch_in_side T l.2.1 lb.2.1 n.2 bq; omega

lemma bareBud (T : G.IsTree) (H : Valid G S c 1 W) (F : Sparse G S c 1 W)
    (B : Ward G S c 1 W) (two : num G c W 2 = 2)
    (la : Live G S c 1 W a) (lb : Live G S c 1 W b) (ne : a ≠ b)
    (na : a ∉ W) : False := by
  obtain ⟨_,_,only⟩ := splitPair T H two la lb ne
  obtain ⟨p,mp,ap,dp⟩ := pos.mp la.2.2
  obtain ⟨q,mq,bq,dq⟩ := pos.mp lb.2.2
  have da := dist_eq_one_iff_adj.mpr la.2.1
  have db := dist_eq_one_iff_adj.mpr lb.2.1
  have wb : b ∈ W := Classical.byContradiction fun n => ne (F.bud a la.1 b lb.1 da db na n)
  have pq : p ≠ q := by
    rintro rfl
    have := other_branch_in_side T la.2.1 lb.2.1 ne bq
    omega
  have tops : layer G c 2 W = {p,q} := by
    rw [num_card] at two
    exact (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨mp,dp⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mq,dq⟩))) (by unfold layer at two; simp [two,pq])).symm
  have cls (x) (m : x ∈ S) (d : G.dist c x = 2) : x = p ∨ x = q := by
    have h : x ∈ layer G c 2 W := mem_filter.mpr ⟨F.top x m d,d⟩
    rwa [tops,mem_insert,mem_singleton] at h
  let U := (W.erase p).erase b
  have su : U ⊆ W := (erase_subset _ _).trans (erase_subset _ _)
  have qu : q ∈ U := mem_erase.mpr ⟨by rintro rfl; omega,mem_erase.mpr ⟨pq.symm,mq⟩⟩
  have pu : p ∉ U := fun m => notMem_erase p W (mem_of_mem_erase m)
  have acts (x) (e : G.Adj c x) : 0 < (label G c 1 U x).1 ↔ x = b := by
    rw [pos]
    refine ⟨?_,fun h => h.symm ▸ ⟨q,qu,bq,dq⟩⟩
    rintro ⟨v,m,h,d⟩
    rcases cls v (H.sw (su m)) d with rfl|rfl
    · contradiction
    by_contra n
    have := other_branch_in_side T e lb.2.1 (show x ≠ b from n) bq
    omega
  have ed : ED G S c U := by
    intro x sx y sy d r
    have := H.ht x sx
    rcases (show G.dist c x = 0 ∨ G.dist c x = 2 ∨ G.dist c x = 1 by omega) with z|z|z
    · exact (T.connected.dist_eq_zero_iff.mp z).symm.trans
        (T.connected.dist_eq_zero_iff.mp (d.symm.trans z))
    · have m := membership T r
      have n := membership T r.symm
      rcases cls x sx z with hx|hx <;> rcases cls y sy (d.symm.trans z) with hy|hy <;> grind
    have v := d.symm.trans z
    have ex := dist_eq_one_iff_adj.mp z
    have ey := dist_eq_one_iff_adj.mp v
    have h : (label G c 1 U x).1 = (label G c 1 U y).1 :=
      descentBin T ex ey (by simp [z]) (by simp [v]) (fun _ m => H.ht _ (H.sw (su m))) d r 2 (by decide)
    have eqb : x = b ↔ y = b := by rw [← acts x ex,← acts y ey,h]
    by_cases same : x = b
    · exact same.trans ((eqb.mp same).symm)
    have ny : y ≠ b := mt eqb.mpr same
    by_cases marked : x ∈ U
    · have my := membership T r marked
      have ax : x ≠ a := fun l => na (l ▸ su marked)
      have ay : y ≠ a := fun l => na (l ▸ su my)
      have f (u) (s : u ∈ S) (e : G.Adj c u) (l : u ≠ a) (g : u ≠ b) :
          num G c (cut G W u c) 2 = 0 := by
        by_contra! n
        exact (only u ⟨s,e,Nat.pos_of_ne_zero n⟩).elim l g
      apply H.first_test T (su marked) (su my) ex ey
      intro i lo hi
      obtain rfl : i = 2 := by omega
      exact (f x sx ex ax same).trans (f y sy ey ay ny).symm
    exact F.bud x sx y sy z v
      (fun w => marked (mem_erase.mpr ⟨same,mem_erase.mpr ⟨by rintro rfl; omega,w⟩⟩))
      (fun w => marked (membership T r.symm
        (mem_erase.mpr ⟨ny,mem_erase.mpr ⟨by rintro rfl; omega,w⟩⟩)))
  have le := B U su ed (num_pos.mpr ⟨q,qu,dq⟩)
  have pay : num G c U 1 + 1 = num G c W 1 := (num_erase (mem_erase.mpr
    ⟨by rintro rfl; omega,wb⟩) db).trans (num_skip (by omega : G.dist c p ≠ 1))
  omega

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

lemma budSafe (T : G.IsTree) (H : Valid G S c k W)
    (one : num G c W (k+1) = 1)
    (dp : G.dist c x = k+1) (m : x ∈ W)
    (dz : G.dist c z = k) (e : G.Adj z x)
    (U : Finset V) (same : ∀ y, y ≠ z → (y ∈ U ↔ y ∈ W)) :
    ED G S c U := by
  rw [num_card] at one
  have px : x ∈ U := (same x (by rintro rfl; omega)).mpr m
  intro v mv w mw d r
  apply H.ed v mv w mw d
  refine stemStable T W U px ?_ ?_ d r
  · intro t mt ne
    by_cases h : t = z
    · subst t; omega
    have f := (same t h).mp mt
    have := H.ht _ (H.sw f)
    by_contra! q
    exact ne (card_le_one.mp (show (layer G c (k+1) W).card ≤ 1 by omega) t
      (mem_filter.mpr ⟨f,by omega⟩) x (mem_filter.mpr ⟨m,dp⟩))
  intro v n
  exact (same v (by rintro rfl; exact n (by rw [dist_eq_one_iff_adj.mpr e]; omega))).symm

lemma restoreDrop (T : G.IsTree) (H : Valid G S c k W)
    (one : num G c W (k+1) = 1) (bound : k ≤ 3)
    (p : 0 < num G c W k) (dp : G.dist c x = k+1) (m : x ∈ W)
    (mz : z ∈ S) (dz : G.dist c z = k) (e : G.Adj z x) (n : z ∉ W)
    (F : Full G S c k (insert z W)) :
    ∃ U r, 0 < r ∧ Lower G S c k W U r := by
  let R := insert z W
  have j : Valid G S c k R := ⟨H.g,H.ht,insert_subset mz H.sw,
    budSafe T H one dp m dz e _ (fun y ny => by simp [R,ny])⟩
  have s : num G c R (k+1) = 1 := (num_same (U:=W) (fun v h => by
    have a : v ≠ z := by rintro rfl; omega
    simp [R,a])).trans one
  have b : num G c R k = num G c W k + 1 := numInsert n dz
  obtain ⟨U,D⟩ := j.oneExtra T F bound s (by omega)
  have ed := budSafe T (D.valid j) (D.same.trans s) dp (D.keep x (mem_insert_of_mem m) dp) dz e
    (U.erase z) (fun v h => mem_erase.trans (and_iff_right h))
  have sub : U.erase z ⊆ W := by
    intro v mv
    obtain ⟨h,w⟩ := mem_erase.mp mv
    exact (mem_insert.mp (D.sub w)).resolve_left h
  have dec : num G c (U.erase z) k < num G c W k := by
    have l : num G c (U.erase z) k ≤ num G c U k := by
      rw [num_card,num_card]; exact card_le_card (filter_subset_filter _ (erase_subset _ _))
    have := D.cost
    omega
  exact ⟨U.erase z,_,Nat.sub_pos_of_lt dec,sub,ed,fun v mv d =>
    mem_erase.mpr ⟨by rintro rfl; omega,D.keep v (mem_insert_of_mem mv) d⟩,Nat.add_sub_of_le dec.le⟩

end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace Route1908
namespace Stem
variable {a b c d i R : ℕ} {F G H : ℕ → ℤ}

def sh (a : ℕ) (F : ℕ → ℤ) (n : ℕ) : ℤ := if a ≤ n then F (n-a) else 0

def gap (a : ℕ) (F : ℕ → ℤ) (n : ℕ) : ℤ := F n - sh a F n

open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1_H2_R3
variable {V : Type} {T : SimpleGraph V} {c₀ x y u v : V} {W : Finset V} {h r s : ℕ}

noncomputable def arm (T : SimpleGraph V) (W : Finset V) (c₀ u : V) : Finset V :=
  W.filter fun w => T.dist u w + 1 = T.dist c₀ w

noncomputable def layer (T : SimpleGraph V) (W : Finset V) (c₀ : V) (h n : ℕ) : ℤ :=
  ((W.filter fun w => T.dist c₀ w + n = h).card : ℤ)

def Follows (T : SimpleGraph V) (U : Finset V) (c₀ x : V) (h R s : ℕ) : Prop :=
  ∀ w ∈ U, T.dist x w + 2*s = T.dist c₀ x + T.dist c₀ w ∨
    (T.dist x w + R < T.dist c₀ x + h ∧ T.dist c₀ w + R < h + 2*s)

def Blocked (T : SimpleGraph V) (W : Finset V) (c₀ u v : V) (h R : ℕ) : Prop :=
  ∃ x y s r, 0 < s ∧ 0 < r ∧
    T.dist u x + 1 = T.dist c₀ x ∧ T.dist v y + 1 = T.dist c₀ y ∧
    Follows T (arm T W c₀ u) c₀ x h R s ∧ Follows T (arm T W c₀ v) c₀ y h R r ∧
    T.dist c₀ x = T.dist c₀ y ∧ W.val.map (T.dist x) = W.val.map (T.dist y)

end Stem
end Route1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}

noncomputable def bill (G : SimpleGraph V) (S : Finset V) (c : V) (w : V → ZMod 2) (v : V) :=
  ∑ u ∈ cone G S c v, fee G S c w u

noncomputable def eps (G : SimpleGraph V) (S : Finset V) (c : V) (w : V → ZMod 2) (v : V) : ℕ :=
  if fee G S c w v = 2 then 1 else 0

lemma descend (T : G.IsTree) (vz : G.dist c v + G.dist v z = G.dist c z) (l : 0 < G.dist v z) :
    ∃ x, G.Adj v x ∧ G.dist c v + 1 = G.dist c x ∧ G.dist c x + G.dist x z = G.dist c z ∧
      G.dist x z + 1 = G.dist v z := by
  obtain ⟨x,e,xx⟩ := exists_adj_dist_eq_pred T
    (show G.dist z v = G.dist v z - 1 + 1 by rw [dist_comm]; omega)
  rw [dist_comm (u:=z)] at xx
  have := T.connected.dist_triangle (u:=c) (v:=v) (w:=x)
  have := dist_eq_one_iff_adj.mpr e.symm
  have := T.connected.dist_triangle (u:=c) (v:=x) (w:=z)
  exact ⟨x,e.symm,by omega,by omega,by omega⟩

lemma spine (T : G.IsTree) (W : Finset V) (c v : V) (h : ℕ)
    (top : ∃ z ∈ W, G.dist c z = h) (ht : ∀ z ∈ W, G.dist c z ≤ h)
    (all : ∀ z ∈ W, G.dist c z = h → G.dist c v + G.dist v z = G.dist c z)
    (d : G.dist c x = G.dist c y) (r : W.val.map (G.dist x) = W.val.map (G.dist y)) :
    G.dist v x = G.dist v y := by
  induction i : G.dist c v generalizing c W h with
  | zero =>
    obtain rfl := T.connected.dist_eq_zero_iff.mp i
    exact d
  | succ n ih =>
    obtain ⟨p,e,_,_,pv⟩ := descend T (show G.dist c c + G.dist c v = G.dist c v by simp)
      (by omega)
    have inside (z) (hz : z ∈ W) (dz : G.dist c z = h) : G.dist p z + 1 = G.dist c z := by
      have := all z hz dz
      have := T.connected.dist_triangle (u:=p) (v:=v) (w:=z)
      rcases dirs T e z with a|a <;> omega
    obtain ⟨z,hz,dz⟩ := top
    have pz := inside z hz dz
    have bad (a b) (ha : G.dist c a + 1 = G.dist p a)
        (hb : G.dist p b + 1 = G.dist c b) (dab : G.dist c a = G.dist c b)
        (rab : W.val.map (G.dist a) = W.val.map (G.dist b)) : False := by
      have bound (u) (hu : u ∈ W) : G.dist b u ≤ G.dist c b + h - 1 := by
        have s := T.connected.dist_triangle (u:=b) (v:=c) (w:=u)
        rw [dist_comm (u:=b) (v:=c)] at s
        have := ht u hu
        by_cases du : G.dist c u = h
        · have t := T.connected.dist_triangle (u:=b) (v:=p) (w:=u)
          rw [dist_comm (u:=b) (v:=p)] at t
          have := inside u hu du
          omega
        omega
      have := far_eq T ⟨z,hz,across T e ha pz⟩ bound rab
      omega
    rcases dirs T e x with hx|hx <;> rcases dirs T e y with hy|hy
    · have s := across T e hx pv
      have t := across T e hy pv
      rw [dist_comm (u:=x)] at s
      rw [dist_comm (u:=y)] at t
      omega
    · exact False.elim (bad x y hx hy d r)
    · exact False.elim (bad y x hy hx d.symm r.symm)
    let A := W.filter fun u => G.dist p u + 1 = G.dist c u
    have eq : A.val.map (G.dist x) = A.val.map (G.dist y) := by
      rw [OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.descentSplit T e W,
        Multiset.map_add,Multiset.map_add,eq_far T e.symm hx hy (by omega)
          (W:=W.filter fun u => G.dist c u + 1 = G.dist p u) (fun _ g => (mem_filter.mp g).2)] at r
      exact add_left_cancel r
    refine ih A p (h-1) ⟨z,mem_filter.mpr ⟨hz,pz⟩,by omega⟩ ?_ ?_ (by omega) eq (by omega)
    · intro u hu
      obtain ⟨m,b⟩ := mem_filter.mp hu
      have := ht u m
      omega
    · intro u hu du
      obtain ⟨m,b⟩ := mem_filter.mp hu
      have := all u m (by omega)
      omega

def Plenty (G : SimpleGraph V) (S : Finset V) (c : V) (w : V → ZMod 2) (b : V) (k : ℕ) : Prop :=
  ∀ v, G.dist c b + G.dist b v = G.dist c v → G.dist c v ≤ k →
    (∀ a ∈ cone G S c b, G.dist c a = k+1 → G.dist c v + G.dist v a = G.dist c a) →
    k+2 + eps G S c w v ≤ bill G S c w v + G.dist c v

end Parent1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
variable {p u : V}

def Safe (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, G.dist c x = G.dist c y →
    W.val.map (G.dist x) = W.val.map (G.dist y) → x = y

def Pinned (G : SimpleGraph V) (S : Finset V) (c b : V) (k : ℕ) : Prop :=
  ∀ U ⊆ cone G S c b, Safe G (cone G S c b) c U →
    ∀ a ∈ U, G.dist c a = k+1 → ∃ z ∈ U, G.dist c z = k+1 ∧ z ≠ a

lemma cone_safe (T : G.IsTree) (eb : G.Adj c b) (ed : Safe G S c W) :
    Safe G (cone G S c b) c (cone G W c b) := by
  have db := dist_eq_one_iff_adj.mpr eb
  have eq (A : Finset V) : cone G A c b = A.filter (fun u => G.dist b u + 1 = G.dist c u) := by
    simp [cone,db,add_comm]
  rw [eq,eq]
  intro x hx y hy d r
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp hy).2
  exact descentRestrict T eb ed x hx y hy (by omega) r

end Parent1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
variable {p u : V}
variable {R U : Finset V}

def Sat (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (R : Finset V) : Prop :=
  ∀ z ∈ S, G.dist c z = k+1 → ∀ p, G.Adj p z → G.dist c p = k →
    ∃ v ∈ R, G.Adj p v ∧ G.dist c v = k+1

noncomputable def high (G : SimpleGraph V) (W : Finset V) (c : V) (k : ℕ) :=
  W.filter fun x => G.dist c x = k+1

lemma twin (T : G.IsTree) (ht : ∀ a ∈ S, G.dist c a ≤ k+1)
    (sw : W ⊆ S) (ew : Safe G S c W) (mx : x ∈ high G W c k) (my : y ∈ high G W c k)
    (ep : G.Adj p x) (fp : G.Adj p y) (dp : G.dist c p = k) : x = y := by
  classical
  obtain ⟨wx,dx⟩ := mem_filter.mp mx
  obtain ⟨wy,dy⟩ := mem_filter.mp my
  have H := And.intro ht (show ∃ z ∈ S, G.dist c z = k+1 from ⟨x,sw wx,dx⟩)
  have ax := OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.shift T H sw dx ep dp
  have ay := OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.shift T H sw dy fp dp
  rw [if_pos wx] at ax
  rw [if_pos wy] at ay
  exact ew x (sw wx) y (sw wy) (dx.trans dy.symm)
    ((Multiset.cons_inj_right _).mp (ax.trans ay.symm))

lemma high_rows (T : G.IsTree) (ht : ∀ a ∈ S, G.dist c a ≤ k+1)
    (sw : W ⊆ S) (ew : Safe G S c W) (aw : Sat G S c k W)
    (sr : R ⊆ S) (er : Safe G S c R) (ar : Sat G S c k R)
    (sx : x ∈ S) (dx : G.dist c x ≤ k) :
    (high G W c k).val.map (G.dist x) = (high G R c k).val.map (G.dist x) := by
  classical
  have hp (z : V) : ∃ p, G.dist c z = k+1 → G.Adj p z ∧ G.dist c p = k := by
    by_cases d : G.dist c z = k+1
    · obtain ⟨p,e,f⟩ := exists_adj_dist_eq_pred T d
      exact ⟨p,fun _ => ⟨e,f⟩⟩
    · exact ⟨c,fun g => False.elim (d g)⟩
  choose f hf using hp
  let P := (high G S c k).image f
  have row (A : Finset V) (sub : A ⊆ S) (es : Safe G S c A) (sat : Sat G S c k A) :
      (high G A c k).val.map (G.dist x) = P.val.map (fun p => G.dist p x + 1) := by
    have inj : Set.InjOn f (↑(high G A c k) : Set V) := by
      intro u mu v mv eq
      obtain ⟨eu,du⟩ := hf u (mem_filter.mp mu).2
      obtain ⟨ev,dv⟩ := hf v (mem_filter.mp mv).2
      exact twin T ht sub es mu mv eu (eq.symm ▸ ev) du
    have im : P = (high G A c k).image f := by
      ext u
      constructor
      · intro hu
        obtain ⟨z,mz,rfl⟩ := mem_image.mp hu
        obtain ⟨sz,dz⟩ := mem_filter.mp mz
        obtain ⟨ez,dp⟩ := hf z dz
        obtain ⟨v,mv,ev,dv⟩ := sat z sz dz (f z) ez dp
        obtain ⟨fv,df⟩ := hf v dv
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,dv⟩,
          unique_adj_dist_lt T (r:=c) fv.symm ev.symm (by omega) (by omega)⟩
      · intro hu
        obtain ⟨z,mz,rfl⟩ := mem_image.mp hu
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨sub (mem_filter.mp mz).1,(mem_filter.mp mz).2⟩,rfl⟩
    rw [im,image_val_of_injOn inj,Multiset.map_map]
    refine Multiset.map_congr rfl fun z mz => ?_
    have dz := (mem_filter.mp (show z ∈ high G A c k from mz)).2
    obtain ⟨e,d⟩ := hf z dz
    rw [dist_comm (u:=x)]
    exact leaf_dist_eq_parent_succ T ht sx e d dz (by rintro rfl; omega)
  exact (row W sw ew aw).trans (row R sr er ar).symm

lemma restore [DecidableEq V] (T : G.IsTree) (mc : c ∈ S)
    (ht : ∀ a ∈ S, G.dist c a ≤ k+1)
    (sw : W ⊆ S) (ew : Safe G S c W) (aw : Sat G S c k W)
    (sr : R ⊆ S) (er : Safe G S c R) (ar : Sat G S c k R)
    (nc : c ∉ R) (pay : R.card+2*(k+1) ≤ S.card+1) :
    ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, G.dist c x = k+1 → (x ∈ U ↔ x ∈ W)) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.dist c x ≤ k → G.dist c x = G.dist c y →
        U.val.map (G.dist x) = U.val.map (G.dist y) → x = y) ∧
      U.card+2*(k+1) ≤ S.card+1 := by
  let D := R.filter fun u => ¬ G.dist c u = k+1
  let U := high G W c k ∪ D
  have dis : Disjoint (high G W c k) D :=
    Finset.disjoint_left.mpr fun _ h g => (mem_filter.mp g).2 (mem_filter.mp h).2
  have us : U ⊆ S := union_subset ((filter_subset _ _).trans sw) ((filter_subset _ _).trans sr)
  have row (x) (mx : x ∈ S) (dx : G.dist c x ≤ k) :
      U.val.map (G.dist x) = R.val.map (G.dist x) := by
    have r : R.val = (high G R c k).val + D.val := (Multiset.filter_add_not _ _).symm
    have e : U.val = (high G W c k).val + D.val := by
      change U.val = ((high G W c k).disjUnion D dis).val
      rw [disjUnion_eq_union]
    rw [e,r,Multiset.map_add,Multiset.map_add,high_rows T ht sw ew aw sr er ar mx dx]
  have cards := congrArg Multiset.card (row c mc (by simp))
  simp only [Multiset.card_map] at cards
  refine ⟨U,us,by simp [U,high,D,nc],?_,?_,?_⟩
  · intro x _ d
    simp [U,high,D,d]
  · intro x mx y my dx d r
    rw [row x mx dx,row y my (by omega)] at r
    exact er x mx y my d r
  · change U.card = R.card at cards
    omega

noncomputable def side (G : SimpleGraph V) (W : Finset V) (a b : V) :=
  W.filter (fun x => G.dist a x + 1 = G.dist b x)

lemma cone_eq_side (eb : G.Adj c b) (W : Finset V) : cone G W c b = side G W b c := by
  simp [cone,side,dist_eq_one_iff_adj.mpr eb,add_comm]

lemma side_outer (T : G.IsTree) (eb : G.Adj c b) (ew : Safe G S c W) :
    Safe G (side G S c b) c (side G W c b) := by
  intro x mx y my d rows
  obtain ⟨sx,dx⟩ := mem_filter.mp mx
  obtain ⟨sy,dy⟩ := mem_filter.mp my
  apply ew x sx y sy d
  unfold side at rows
  rw [descentSplit T eb W,Multiset.map_add,Multiset.map_add,rows,
      eq_far T eb dx dy d (W:=W.filter fun u => G.dist b u + 1 = G.dist c u) (fun _ m => (mem_filter.mp m).2)]

lemma other_side (T : G.IsTree) (eb : G.Adj c b) (ea : G.Adj c a) (ne : a ≠ b)
    (W : Finset V) : side G (side G W c b) a c = side G W a c := by
  ext u
  simp only [side,mem_filter]
  exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,other_branch_in_side T eb ea (Ne.symm ne) m.2⟩,m.2⟩⟩

lemma inside_in [DecidableEq V] (rw' : R ⊆ side G S c b) (su : U ⊆ side G S b c) :
    side G (R ∪ U) b c = U := by
  ext u
  simp only [side,mem_filter,mem_union]
  refine ⟨?_,fun m => ⟨Or.inr m,(mem_filter.mp (su m)).2⟩⟩
  rintro ⟨m|m,d⟩
  · have := (mem_filter.mp (rw' m)).2
    omega
  · exact m

lemma high_count (G : SimpleGraph V) (W : Finset V) (c : V) (k : ℕ) :
    (W.val.map (G.dist c)).count (k+1) = (high G W c k).card := by
  rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  simp only [high,eq_comm (a:=k+1)]
  rfl

lemma high_side (b : V) (W : Finset V) (k : ℕ) :
    ((high G W c k).val.map (G.dist b)).count k = (high G (side G W b c) c k).card := by
  rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  change ((high G W c k).filter (fun v => k = G.dist b v)).card = _
  congr 1
  ext u
  simp only [mem_filter,high,side]
  exact ⟨fun m => ⟨⟨m.1.1,by omega⟩,m.1.2⟩,fun m => ⟨⟨m.1.1,m.2⟩,by omega⟩⟩

def Many (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ b ∈ arms G S c (k+1), 1 < (high G (side G W b c) c k).card

lemma high_arm (eb : G.Adj c b) (sb : b ∈ S) (sw : W ⊆ S)
    (q : 0 < (high G (side G W b c) c k).card) : b ∈ arms G S c (k+1) := by
  classical
  obtain ⟨u,m⟩ := card_pos.mp q
  obtain ⟨hu,d⟩ := mem_filter.mp m
  obtain ⟨wu,f⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨sb,eb,u,sw wu,by omega,d⟩

end Parent1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
variable {p u : V}
variable {R U : Finset V}
open Route1908.Stem

variable [DecidableEq V] {D : Finset V}

omit [DecidableEq V] in
lemma stem_point (T : G.IsTree) (cl : Closed G S c)
    (eb : G.Adj c b) (hz : z ∈ side G S b c) (dz : G.dist c z = k+1)
    (pi : 0 < i) (li : i ≤ k) :
    ∃ x ∈ side G S b c, G.dist c x = i ∧ G.dist c x + G.dist x z = G.dist c z := by
  obtain ⟨x,d,q⟩ := atDist T c z (show i ≤ G.dist c z by omega)
  refine ⟨x,mem_filter.mpr ⟨cl z (mem_filter.mp hz).1 x q,?_⟩,d,q⟩
  have bz := (mem_filter.mp hz).2
  rcases dirs T eb x with h|h
  · have := across T eb h bz; omega
  · exact h

end Parent1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
variable {p u : V}
variable {R U : Finset V}
variable [DecidableEq V]

def Tallest (G : SimpleGraph V) (S : Finset V) (c : V) (h : ℕ) : Prop :=
  (∀ z ∈ S, G.dist c z ≤ h) ∧ ∃ z ∈ S, G.dist c z = h

def PayFork (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) : Prop :=
  ∀ A : Finset V, A.card < S.card → c ∈ A → Closed G A c → Tallest G A c (k+1) →
    (∃ R ⊆ A, Safe G A c R) →
    (∃ a ∈ A, G.Adj c a ∧ Tallest G (side G A c a) c (k+1) ∧ Tallest G (side G A a c) a k) →
    ∃ R ⊆ A, c ∉ R ∧ Safe G A c R ∧ R.card+2*(k+1) ≤ A.card+1

lemma cheaper (T : G.IsTree) (mc : c ∈ S) (cl : Closed G S c)
    (ht : ∀ u ∈ S, G.dist c u ≤ k+1) (sw : W ⊆ S) (ew : Safe G S c W)
    (small : PayFork G S c k) (eb : G.Adj c b) (sb : b ∈ S)
    (count : 3 ≤ (arms G S c (k+1)).card) :
    ∃ R ⊆ side G S c b, c ∉ R ∧ Safe G (side G S c b) c R ∧
      R.card + 2*(k+1) ≤ (side G S c b).card+1 := by
  classical
  have ca : 1 < ((arms G S c (k+1)).erase b).card := by
    by_cases e : b ∈ arms G S c (k+1)
    · rw [card_erase_of_mem e]; omega
    · rw [erase_eq_of_notMem e]; omega
  obtain ⟨a,ma,d,md,ne⟩ := one_lt_card.mp ca
  obtain ⟨ab,aa⟩ := mem_erase.mp ma
  obtain ⟨db,dd⟩ := mem_erase.mp md
  obtain ⟨sa,ea,x,sx,ax,dx⟩ := mem_filter.mp aa
  obtain ⟨_,ed,y,sy,dy,cy⟩ := mem_filter.mp dd
  let A := side G S c b
  have ma : a ∈ A := mem_filter.mpr ⟨sa,other_branch_in_side T eb ea ab.symm (by
    rw [dist_self,dist_eq_one_iff_adj.mpr ea])⟩
  have mx : x ∈ A := mem_filter.mpr ⟨sx,other_branch_in_side T eb ea ab.symm (by omega)⟩
  have my : y ∈ A := mem_filter.mpr ⟨sy,other_branch_in_side T eb ed db.symm (by omega)⟩
  have gt := (restrictG T eb ⟨mc,cl⟩ sb).1
  have lt : A.card < S.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _,fun h => ?_⟩
    have e := (mem_filter.mp (h sb)).2
    simp at e
  have hi (u) (m : u ∈ A) := ht u (mem_filter.mp m).1
  refine small A lt gt.1 gt.2 ⟨hi,x,mx,dx⟩
    ⟨side G W c b,fun _ m => mem_filter.mpr ⟨sw (mem_filter.mp m).1,(mem_filter.mp m).2⟩,
      side_outer T eb ew⟩ ⟨a,ma,ea,⟨fun _ m => hi _ (mem_filter.mp m).1,
      y,mem_filter.mpr ⟨my,other_branch_in_side T ea ed ne (by omega)⟩,cy⟩,?_,
      x,mem_filter.mpr ⟨mx,by omega⟩,by omega⟩
  intro u m
  obtain ⟨mu,du⟩ := mem_filter.mp m
  have := hi u mu
  omega

lemma attach (T : G.IsTree) (eb : G.Adj c b) (sr : R ⊆ side G S c b)
    (nc : c ∉ R) (pay : R.card+2*(k+1) ≤ (side G S c b).card+1) (su : U ⊆ side G S b c) :
    R ∪ U ⊆ S ∧ c ∉ R ∪ U ∧ (R ∪ U).card+2*(k+1) ≤ S.card+1 := by
  refine ⟨union_subset (sr.trans (filter_subset _ _)) (su.trans (filter_subset _ _)),?_,?_⟩
  · intro m
    have := (mem_filter.mp (su ((mem_union.mp m).resolve_left nc))).2
    simp at this
  · have q : (side G S c b).card + (side G S b c).card = S.card := (join T eb S).2.1
    have := card_le_card su
    have := card_union_le R U
    omega

end Parent1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
variable {p u : V}
variable {R U : Finset V}
variable [DecidableEq V]
omit [DecidableEq V] in
lemma redirect (T : G.IsTree) (hk : 1 ≤ k) (eb : G.Adj c b)
    (aw : Sat G S c k W)
    (mz : z ∈ side G S b c) (dz : G.dist c z = k+1) :
    ∃ v ∈ high G (side G W b c) c k, ∃ p, G.Adj p z ∧ G.Adj p v ∧ G.dist c p = k := by
  obtain ⟨p,ep,dp⟩ := exists_adj_dist_eq_pred T dz
  obtain ⟨sz,bz⟩ := mem_filter.mp mz
  obtain ⟨v,mv,ev,dv⟩ := aw z sz dz p ep dp
  have db := dist_eq_one_iff_adj.mpr eb
  have pv := dist_eq_one_iff_adj.mpr ev
  have bp : G.dist b p + 1 = G.dist c p := by
    rcases dirs T eb p with g|g
    · have := across T eb g bz
      have := dist_eq_one_iff_adj.mpr ep
      omega
    exact g
  refine ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mv,?_⟩,dv⟩,p,ep,ev,dp⟩
  have := T.connected.dist_triangle (u:=b) (v:=p) (w:=v)
  have := T.connected.dist_triangle (u:=c) (v:=b) (w:=v)
  omega

omit [DecidableEq V] in
lemma top_pos (T : G.IsTree) (hk : 1 ≤ k) (aw : Sat G S c k W)
    (ma : a ∈ arms G S c (k+1)) : 0 < (high G (side G W a c) c k).card := by
  classical
  obtain ⟨_,ea,z,mz,az,dz⟩ := mem_filter.mp ma
  obtain ⟨v,mv,_⟩ := redirect T hk ea aw (z:=z) (mem_filter.mpr ⟨mz,by omega⟩) dz
  exact card_pos.mpr ⟨v,mv⟩

lemma alternative (T : G.IsTree) (cl : Closed G S c) (hk : 1 ≤ k) (eb : G.Adj c b)
    (ht : ∀ a ∈ S, G.dist c a ≤ k+1) (su : U ⊆ side G S b c)
    (eu : Safe G (side G S b c) c U) (one : (high G U c k).card = 1) :
    ∃ D ⊆ side G S b c, Safe G (side G S b c) c D ∧ (high G D c k).card = 1 ∧
      (U.val.map (G.dist c)).count k ≠ (D.val.map (G.dist c)).count k := by
  obtain ⟨z,oz⟩ := card_eq_one.mp one
  have mz : z ∈ high G U c k := by rw [oz]; simp
  obtain ⟨uz,dz⟩ := mem_filter.mp mz
  obtain ⟨p,mp,dp,pz⟩ := stem_point T cl eb (su uz) dz hk le_rfl
  let D := if p ∈ U then U.erase p else insert p U
  have f : ∀ u, u ≠ p → (u ∈ D ↔ u ∈ U) := by
    intro u n
    unfold D
    split <;> simp [n]
  have sd : D ⊆ side G S b c := by
    unfold D
    split
    · exact (erase_subset _ _).trans su
    · exact insert_subset mp su
  have eq : high G D c k = {z} := by
    rw [← oz]
    ext u
    simp only [high,mem_filter]
    by_cases e : u = p
    · subst u; simp [dp]
    · simp [f u e]
  have up : z ∈ D := (f z (by rintro rfl; omega)).mpr uz
  refine ⟨D,sd,?_,by rw [eq,card_singleton],?_⟩
  · intro x mx y my d r
    have q : G.dist p x = G.dist p y := by
      refine spine T D c p (k+1) ⟨z,up,dz⟩ (fun u m => ht _ (mem_filter.mp (sd m)).1) ?_ d r
      intro u mu du
      have pu : u ∈ high G D c k := mem_filter.mpr ⟨mu,du⟩
      rw [eq,mem_singleton] at pu
      exact pu.symm ▸ pz
    rw [dist_comm (u:=p) (v:=x),dist_comm (u:=p) (v:=y)] at q
    apply eu x mx y my d
    unfold D at r
    split at r
    next m =>
      have t : p ::ₘ (U.erase p).val = U.val := Multiset.cons_erase m
      rw [← t,Multiset.map_cons,Multiset.map_cons,q,r]
    next m =>
      rw [insert_val_of_notMem m,Multiset.map_cons,Multiset.map_cons,q] at r
      exact (Multiset.cons_inj_right _).mp r
  · unfold D
    split
    next m =>
      have t : p ::ₘ (U.erase p).val = U.val := Multiset.cons_erase m
      rw [← t,Multiset.map_cons,dp,Multiset.count_cons_self]
      exact Nat.succ_ne_self _
    next m =>
      rw [insert_val_of_notMem m,Multiset.map_cons,dp,Multiset.count_cons_self]
      exact (Nat.succ_ne_self _).symm

lemma rival (T : G.IsTree) (mc : c ∈ S) (cl : Closed G S c) (eb : G.Adj c b)
    (ht : ∀ u ∈ S, G.dist c u ≤ k+1) (sr : R ⊆ side G S c b) (er : Safe G (side G S c b) c R)
    (su : U ⊆ side G S b c) (eu : Safe G (side G S b c) c U)
    (pos : 0 < (high G U c k).card) (bad : ¬ Safe G S c (R ∪ U)) :
    ∃ a ∈ arms G S c (k+1), a ≠ b ∧
      (high G (side G R a c) c k).card = (high G U c k).card ∧
      ((side G R a c).val.map (G.dist c)).count k = (U.val.map (G.dist c)).count k := by
  have inner : Safe G (side G S b c) b U := by
    intro x mx y my d
    have := (mem_filter.mp mx).2
    have := (mem_filter.mp my).2
    exact eu x mx y my (by omega)
  obtain ⟨a,ma,ea,ne,_,eq⟩ := insertBlocked T eb ⟨mc,cl⟩ sr su er inner bad
  have both (i) (l : k ≤ i) :
      ((side G R a c).val.map (G.dist c)).count i = (U.val.map (G.dist c)).count i := by
    apply eq
    intro u m p
    have sz : u ∈ S := by
      rcases mem_union.mp m with h|h
      · exact (mem_filter.mp (sr (mem_filter.mp h).1)).1
      · exact (mem_filter.mp (su h)).1
    have := ht u sz
    omega
  have top := both (k+1) (by omega)
  rw [high_count,high_count] at top
  exact ⟨a,high_arm ea ma (sr.trans (filter_subset _ _)) (by omega),ne,top,both k le_rfl⟩

lemma doubled (T : G.IsTree) (mc : c ∈ S) (cl : Closed G S c)
    (eb : G.Adj c b) (hk : 1 ≤ k)
    (ht : ∀ u ∈ S, G.dist c u ≤ k+1) (sr : R ⊆ side G S c b) (er : Safe G (side G S c b) c R)
    (su : U ⊆ side G S b c) (eu : Safe G (side G S b c) c U)
    (one : (high G U c k).card = 1)
    (bad : ∀ D ⊆ side G S b c, (high G D c k).card = 1 → ¬ Safe G S c (R ∪ D)) :
    ∃ a ∈ arms G S c (k+1), ∃ d ∈ arms G S c (k+1), a ≠ b ∧ d ≠ b ∧ a ≠ d ∧
      (high G (side G R a c) c k).card = 1 ∧ (high G (side G R d c) c k).card = 1 := by
  obtain ⟨D,sd,ed,od,ch⟩ := alternative T cl hk eb ht su eu one
  obtain ⟨a,ma,ab,au,ar⟩ := rival T mc cl eb ht sr er su eu (by omega) (bad U su one)
  obtain ⟨d,md,db,du,dr⟩ := rival T mc cl eb ht sr er sd ed (by omega) (bad D sd od)
  exact ⟨a,ma,d,md,ab,db,by rintro rfl; exact ch (ar.symm.trans dr),by omega,by omega⟩

omit [DecidableEq V] in
lemma inner_side (T : G.IsTree) (eb : G.Adj c b) (ew : Safe G S c W) :
    Safe G (side G S b c) c (side G W b c) := by
  have q := cone_safe T eb ew
  rw [cone_eq_side eb,cone_eq_side eb] at q
  exact q

omit [DecidableEq V] in
lemma side_mon (sw : W ⊆ S) : side G W a b ⊆ side G S a b :=
  fun _ m => mem_filter.mpr ⟨sw (mem_filter.mp m).1,(mem_filter.mp m).2⟩

omit [DecidableEq V] in
lemma aside (T : G.IsTree) (eb : G.Adj c b) (ea : G.Adj c a) (n : a ≠ b)
    (sr : R ⊆ side G S c b) (er : Safe G (side G S c b) c R) :
    side G R a c ⊆ side G S a c ∧ Safe G (side G S a c) c (side G R a c) := by
  have q := inner_side T ea er
  rw [other_side T eb ea n] at q
  exact ⟨side_mon (sr.trans (filter_subset _ _)),q⟩

omit [DecidableEq V] in
def Poor (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) : Prop :=
  ¬ ∃ R ⊆ S, c ∉ R ∧ Safe G S c R ∧ R.card+2*(k+1) ≤ S.card+1

lemma cannot (T : G.IsTree) (eb : G.Adj c b) (no : Poor G S c k)
    (sr : R ⊆ side G S c b) (nc : c ∉ R) (pay : R.card+2*(k+1) ≤ (side G S c b).card+1)
    (su : U ⊆ side G S b c) : ¬ Safe G S c (R ∪ U) := by
  obtain ⟨sub,out,le⟩ := attach T eb sr nc pay su
  exact fun e => no ⟨R ∪ U,sub,out,e,le⟩

end Parent1908
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
variable {p u : V}
variable {R U : Finset V}
variable [DecidableEq V]

def OneAndLarge (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  (arms G S c (k+1)).card = 3 ∧
  (∃ a ∈ arms G S c (k+1), 1 < (high G (side G W a c) c k).card) ∧
  (∃ b ∈ arms G S c (k+1), (high G (side G W b c) c k).card = 1)

def Covered (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  Strong G S c (bits W) ∨ OneAndLarge G S c k W

def OnCovered (k : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1 = d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → row W x = row W y → x = y
  let tall := fun b => b ∈ S ∧ G.Adj c b ∧ ∃ z ∈ side S b c, d c z = h
  let sat := fun (R : Finset V) => ∀ z ∈ S, d c z = h → ∀ p, G.Adj p z → d c p = k →
    ∃ v ∈ R, G.Adj p v ∧ d c v = h
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y+d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a i => (∀ x ∈ A, d a x ≤ i) ∧ ∃ x ∈ A, d a x = i
  G.IsTree → 2 ≤ k → g S c →
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) →
    (∃ R ⊆ A, ed A a R) →
    (∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ (∃ x ∈ R, d a x = i+1) ∧
      R.card+(i+1) ≤ A.card ∧ (i+1+1 < A.card → R.card+(i+1) < A.card)) ∧
    ((∃ b ∈ A, G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i) →
      ∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ R.card+2*(i+1) ≤ A.card+1)) →
  (∀ x ∈ S, d c x ≤ h) → (∃ a b t, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ tall a ∧ tall b ∧ tall t) →
  (∀ R ⊆ S, ed S c R → sat R) →
  (∀ b, tall b → ∀ U ⊆ side S b c, ed (side S b c) b U →
    (∃ w ∈ U, k ≤ d c w) ∧
    ∀ W ⊆ side S c b, ed (side S c b) c W →
    (¬sat (W ∪ U) ∨ W.card+U.card+2*h ≤ S.card+1) →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
      ∀ i : ℕ, (∀ w ∈ side W a c ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
        (row (side W a c) c).count i = (row U c).count i) →
  ∀ W ⊆ S, ed S c W →
  (¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
    ∀ w ∈ W, d c w = h → d x w = k+h ∧ d y w = k+h) →
  Covered G S c k W →
  ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, d c x = h → (x ∈ U ↔ x ∈ W)) ∧
    (∀ x ∈ S, ∀ y ∈ S, d c x ≤ k → d c x = d c y → row U x = row U y → x = y) ∧
    U.card+2*h ≤ S.card+1

end Parent1908
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {c b x y z p : V} {S W U : Finset V} {k h n : ℕ}
def Outside (k : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1 = d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → row W x = row W y → x = y
  let tall := fun b => b ∈ S ∧ G.Adj c b ∧ ∃ z ∈ side S b c, d c z = h
  let sat := fun (R : Finset V) => ∀ z ∈ S, d c z = h → ∀ p, G.Adj p z → d c p = k →
    ∃ v ∈ R, G.Adj p v ∧ d c v = h
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y+d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a i => (∀ x ∈ A, d a x ≤ i) ∧ ∃ x ∈ A, d a x = i
  G.IsTree → 2 ≤ k → g S c →
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) →
    (∃ R ⊆ A, ed A a R) →
    (∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ (∃ x ∈ R, d a x = i+1) ∧
      R.card+(i+1) ≤ A.card ∧ (i+1+1 < A.card → R.card+(i+1) < A.card)) ∧
    ((∃ b ∈ A, G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i) →
      ∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ R.card+2*(i+1) ≤ A.card+1)) →
  (∀ x ∈ S, d c x ≤ h) → (∃ a b t, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ tall a ∧ tall b ∧ tall t) →
  (∀ R ⊆ S, ed S c R → sat R) →
  (∀ b, tall b → ∀ U ⊆ side S b c, ed (side S b c) b U →
    (∃ w ∈ U, k ≤ d c w) ∧
    ∀ W ⊆ side S c b, ed (side S c b) c W →
    (¬sat (W ∪ U) ∨ W.card+U.card+2*h ≤ S.card+1) →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
      ∀ i : ℕ, (∀ w ∈ side W a c ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
        (row (side W a c) c).count i = (row U c).count i) →
  ∀ W ⊆ S, ed S c W →
  (¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
    ∀ w ∈ W, d c w = h → d x w = k+h ∧ d y w = k+h) →
  ¬Parent1908.Covered G S c k W →
  ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, d c x = h → (x ∈ U ↔ x ∈ W)) ∧
    (∀ x ∈ S, ∀ y ∈ S, d c x ≤ k → d c x = d c y → row U x = row U y → x = y) ∧
    U.card+2*h ≤ S.card+1

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c a b x y z : V} {k : ℕ} {p q : ℕ × ℕ}

noncomputable def paidAll (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (b : V) : Finset V :=
  zone G S c k W (label G c k W b) ∩ score G S c (k+2) W

lemma paid_charge : paid G S c k W (label G c k W b) ⊆ paidAll G S c k W b := by
  intro x m
  obtain ⟨s,u⟩ := mem_inter.mp m
  obtain ⟨w,h,t⟩ := mem_filter.mp u
  exact mem_inter.mpr ⟨s,mem_filter.mpr ⟨w,h,by omega⟩⟩

lemma charges (T : G.IsTree) (h : label G c k W a ≠ label G c k W b) :
    (paidAll G S c k W a).card + (paidAll G S c k W b).card ≤ (score G S c (k+2) W).card := by
  classical
  have dj : Disjoint (paidAll G S c k W a) (paidAll G S c k W b) := by
    apply Finset.disjoint_left.mpr
    intro x mx my
    obtain ⟨m,u⟩ := mem_inter.mp mx
    obtain ⟨s,rfl|⟨v,mv,ev,dv,hv⟩⟩ := mem_filter.mp m
    · have := (mem_filter.mp u).2.1
      simp at this
    exact h (hv.symm.trans ((in_zone T ev mv s dv).mp (mem_inter.mp my).1))
  rw [← card_union_of_disjoint dj]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

lemma charge_sum (T : G.IsTree) (L : Live G S c k W b) {i : ℕ} (hi : 0 < i)
    (A : Finset V) (sa : A ⊆ paid G S c k W (label G c k W b))
    (lt : ∀ x ∈ A, G.dist c x < i) :
    A.card + (∑ a ∈ members G S c k W b, (band G S c (k+1) W i a).card) ≤
      (paidAll G S c k W b).card := by
  classical
  let M := members G S c k W b
  let f := band G S c (k+1) W i
  have dj : (↑M : Set V).PairwiseDisjoint f := by
    intro a ma v mv ne
    apply Finset.disjoint_left.mpr
    intro x mx vx
    have ea := ((mem_members L).mp ma).1.2.1
    have ev := ((mem_members L).mp mv).1.2.1
    have := (mem_filter.mp mx).2.1
    have := other_branch_in_side T ea ev ne (mem_filter.mp vx).2.1
    omega
  have dis : Disjoint A (M.biUnion f) := by
    apply Finset.disjoint_left.mpr
    intro x mx vx
    obtain ⟨a,_,u⟩ := mem_biUnion.mp vx
    exact not_le_of_gt (lt x mx) (mem_filter.mp u).2.2.1
  have sub : M.biUnion f ⊆ paidAll G S c k W b := by
    intro x mx
    obtain ⟨a,ma,xa⟩ := mem_biUnion.mp mx
    obtain ⟨s,d,l,h⟩ := mem_filter.mp xa
    obtain ⟨la,eq⟩ := (mem_members L).mp ma
    have va := (in_zone T la.2.1 la.1 (mem_sdiff.mp s).1 d).mpr eq
    exact mem_inter.mpr ⟨va,mem_filter.mpr ⟨s,by omega⟩⟩
  have bd := card_le_card (union_subset (sa.trans paid_charge) sub)
  rw [card_union_of_disjoint dis,card_biUnion dj] at bd
  exact bd

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def FloorTwo (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop :=
  ∀ b, Live G S c 4 W b → FirstB G S c 4 W b → (label G c 4 W b).1 = 2 →
    2 ≤ (band G S c 5 W 2 b).card ∧ ((band G S c 5 W 2 b).card ≤ 2 →
    ∀ v ∈ cut G S b c, 2 ≤ G.dist c v → G.dist c v ≤ 3 → v ∈ W)

structure Tie5 (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (b : V) : Prop where
  uni : Uniform G S c 4 W b
  pos : 2 ≤ (label G c 4 W b).1
  cnt : (members G S c 4 W b).card = 3
  eq : ∀ a ∈ members G S c 4 W b, (band G S c 5 W 2 a).card = 2
  full : (label G c 4 W b).1 = 2 → ∀ a ∈ members G S c 4 W b,
    ∀ v ∈ cut G S a c, 2 ≤ G.dist c v → G.dist c v ≤ 3 → v ∈ W

structure Mixed5 (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a b : V) : Prop where
  first : FirstB G S c 4 W a
  single : ¬Repeated G S c 4 W a
  low : (paidAll G S c 4 W a).card = 4
  diff : label G c 4 W a ≠ label G c 4 W b
  second : SecondB G S c 4 W b
  pair : ExactlyTwo G S c 4 W b
  pos : 2 ≤ (label G c 4 W b).1
  high : (paidAll G S c 4 W b).card = 3
  eq : ∀ x ∈ members G S c 4 W b, (band G S c 5 W 2 x).card = 1
  all : ∀ v ∈ S, G.dist c v = 5 → v ∈ W

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma single_child (T : G.IsTree) (H : Good G S c (k+1) W) (hk : 0 < k)
    (L : Live G S c (k+1) W b) (n : ¬Repeated G S c (k+1) W b) :
    Good G (cut G S b c) b k (cut G W b c) ∧ b ∉ W := by
  classical
  let A := zone G S c (k+1) W (label G c (k+1) W b)
  have only : ∀ a ∈ A, G.Adj c a → a = b := by
    intro a ma ea
    have eq := (in_zone T ea (subzone ma) (subzone ma)
      (by simp [dist_eq_one_iff_adj.mpr ea])).mp ma
    exact Classical.byContradiction fun ne => n ⟨a,⟨subzone ma,ea,eq.symm ▸ L.2.2⟩,eq,ne⟩
  have mb : b ∈ A := in_class T L.2.1 L.1
  obtain ⟨J,_⟩ := strip T hk (show Good G A c (k+1) (W ∩ A) from optimal_zone T H)
    mb L.2.1 only
  have side : A.erase c = cut G S b c := by
    ext v
    constructor
    · intro m
      obtain ⟨ne,s⟩ := mem_erase.mp m
      have p : G.dist c v ≠ 0 := fun e => ne (T.connected.dist_eq_zero_iff.mp e).symm
      obtain ⟨a,m,e,d⟩ := launch T (show Good G A c (k+1) (W ∩ A) from
        optimal_zone T H).1 s (by omega)
      exact mem_filter.mpr ⟨subzone s,by rwa [only a m e] at d⟩
    intro m
    obtain ⟨s,d⟩ := mem_filter.mp m
    exact mem_erase.mpr ⟨by rintro rfl; simp at d,(in_zone T L.2.1 L.1 s d).mpr rfl⟩
  have inter : W ∩ A = cut G W b c := by
    ext v
    constructor
    · intro m
      obtain ⟨w,s⟩ := mem_inter.mp m
      have u : v ∈ A.erase c := mem_erase.mpr ⟨by rintro rfl; exact root_out H (by omega) w,s⟩
      rw [side] at u
      exact mem_filter.mpr ⟨w,(mem_filter.mp u).2⟩
    intro m
    obtain ⟨w,d⟩ := mem_filter.mp m
    exact mem_inter.mpr ⟨w,(in_zone T L.2.1 L.1 (H.2.2.1 w) d).mpr rfl⟩
  exact ⟨by rwa [side,inter] at J,fun w => root_out J hk (mem_inter.mpr ⟨w,mb⟩)⟩

lemma child_paid (T : G.IsTree) (L : Live G S c (k+1) W b) (nw : b ∉ W) :
    1 + (score G (cut G S b c) b (k+1) (cut G W b c)).card ≤ blanks G S c (k+1) W b := by
  let M := score G (cut G S b c) b (k+1) (cut G W b c)
  have sub : insert b M ⊆ paid G S c (k+1) W (label G c (k+1) W b) := by
    have db := dist_eq_one_iff_adj.mpr L.2.1
    apply insert_subset (mem_inter.mpr ⟨in_class T L.2.1 L.1,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨L.1,nw⟩,by omega⟩⟩)
    intro x m
    obtain ⟨u,p,h⟩ := mem_filter.mp m
    obtain ⟨s,n⟩ := mem_sdiff.mp u
    obtain ⟨sx,d⟩ := mem_filter.mp s
    exact mem_inter.mpr ⟨(in_zone T L.2.1 L.1 sx d).mpr rfl,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sx,fun w => n (mem_filter.mpr ⟨w,d⟩)⟩,by omega⟩⟩
  have bd := card_le_card sub
  rw [card_insert_of_notMem (by simp [M,score]),Nat.add_comm] at bd
  exact bd

end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W : Finset V}
  {c a b x y z : V} {k : ℕ} {p q : ℕ × ℕ}

def NeedUniform : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ (S : Finset V) (c : V) (W : Finset V), Shortage G S c 4 W →
    FloorTwo G S c W ∧ ∀ b, Live G S c 4 W b → Tie5 G S c W b → False

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

lemma lowPart (T : G.IsTree) (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (sw : W ⊆ S) (ht : ∀ x ∈ S, G.dist c x ≤ k+1+1)
    (e : G.Adj c b) (m : b ∈ S) (one : (label G c (k+1) W b).1 = 1)
    (zero : (label G c (k+1) W b).2 = 0)
    (sole : k = 1 → ∀ u ∈ cut G S b c, ∀ v ∈ cut G S b c, G.Adj b u → G.Adj b v → u = v)
    (lo : 1 ≤ k) (hi : k ≤ 2) (mx : x ∈ cut G S b c) :
    part G W c x 1 1 = if k = 1 ∧ 1 < G.dist c x then 1 else 0 := by
  have d := (mem_filter.mp mx).2
  have cap := next_le (W:=W) T e d 1
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  swap
  · change part G W c x 1 1 ≤ (label G c (2+1) W b).2 at cap
    rw [if_neg (by omega)]
    omega
  change part G W c x 1 1 ≤ (label G c (1+1) W b).1 at cap
  split
  next h =>
    obtain ⟨v,mv,ev,dv⟩ := launch T (restrictG T e g m).2 mx (by omega)
    obtain ⟨w,mw,dw,hw⟩ := pos.mp (show 0 < (label G c (1+1) W b).1 by omega)
    have wa : w ∈ cut G S b c := mem_filter.mpr ⟨sw mw,dw⟩
    obtain ⟨z,mz,ez,dz⟩ := launch T (restrictG T e g m).2 wa (by omega)
    obtain rfl := sole rfl v mv z mz ev ez
    apply le_antisymm (by omega)
    rw [Route1908.second T e d ev dv]
    exact Multiset.count_pos.mpr (Multiset.mem_map.mpr
      ⟨w,mem_filter.mpr ⟨mw,dw,dz⟩,hw⟩)
  next h =>
    have := T.connected.dist_eq_zero_iff.mp (show G.dist b x = 0 by omega)
    subst x
    exact part_end T e 1 0

lemma firstNum (T : G.IsTree) (e : G.Adj c b) :
    0 < num G c (cut G W b c) 1 ↔ b ∈ W := by
  have d := dist_eq_one_iff_adj.mpr e
  rw [num_pos]
  refine ⟨?_,fun w => ⟨b,mem_filter.mpr ⟨w,by simp [d]⟩,d⟩⟩
  rintro ⟨v,m,p⟩
  obtain ⟨w,r⟩ := mem_filter.mp m
  rw [T.connected.dist_eq_zero_iff.mp (show G.dist b v = 0 by omega)]
  exact w

lemma opposite (T : G.IsTree) (g : c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S)
    (sw : W ⊆ S) (ht : ∀ x ∈ S, G.dist c x ≤ k+1+1)
    (ma : a ∈ S) (mb : b ∈ S) (ea : G.Adj c a) (eb : G.Adj c b)
    (qa : label G c (k+1) W a = (1,0)) (qb : label G c (k+1) W b = (1,0))
    (left : k = 1 → ∀ u ∈ cut G S a c, ∀ v ∈ cut G S a c, G.Adj a u → G.Adj a v → u = v)
    (right : k = 1 → ∀ u ∈ cut G S b c, ∀ v ∈ cut G S b c, G.Adj b u → G.Adj b v → u = v)
    (lo : 1 ≤ k) (hi : k ≤ 2)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c) (d : G.dist c x = G.dist c y)
    (r : W.val.map (G.dist x) = W.val.map (G.dist y)) : a ∈ W ↔ b ∈ W := by
  have h := two_levels (i:=1) T d r (fun v m => by have := ht _ (sw m); omega)
  rw [part_zero T ea (mem_filter.mp mx).2,part_zero T eb (mem_filter.mp my).2,
    lowPart T g sw ht ea ma (congrArg Prod.fst qa) (congrArg Prod.snd qa) left lo hi mx,
    lowPart T g sw ht eb mb (congrArg Prod.fst qb) (congrArg Prod.snd qb) right lo hi my,d] at h
  have same : num G c (cut G W a c) 1 = num G c (cut G W b c) 1 := Nat.add_right_cancel h
  rw [← firstNum T ea,← firstNum T eb,same]

lemma sparseOne (T : G.IsTree) (F : Sparse G S c (k+1) W)
    (ea : G.Adj c a) (na : z ∈ cut G S a c) (nz : z ∉ W) (dz : G.dist c z = k+1)
    (eb : G.Adj c b) (ne : b ≠ a) (v) (m : v ∈ cut G S b c) (d : G.dist c v = k+1) :
    v ∈ W := by
  by_contra n
  have eq := F.bud v (mem_filter.mp m).1 z (mem_filter.mp na).1 d dz n nz
  subst v
  have := other_branch_in_side T eb ea ne (mem_filter.mp na).2
  have := (mem_filter.mp m).2
  omega

lemma sparseLeft (F : Sparse G S c (k+1) W)
    (s : z ∈ S) (n : z ∉ W) (d : G.dist c z = k+1)
    (zero : (label G c (k+1) W a).2 = 0) (lo : k = 1)
    (u) (mu : u ∈ cut G S a c) (v) (mv : v ∈ cut G S a c) (eu : G.Adj a u) (ev : G.Adj a v) :
    u = v := by
  have f (x) (m : x ∈ cut G S a c) (e : G.Adj a x) : x = z := by
    obtain ⟨sx,dx⟩ := mem_filter.mp m
    have := dist_eq_one_iff_adj.mpr e
    apply F.bud x sx z s (by omega) d _ n
    intro w
    exact (Nat.ne_of_gt (num_pos.mpr (show ∃ i ∈ cut G W a c, G.dist c i = k+1 from
      ⟨x,mem_filter.mpr ⟨w,dx⟩,by omega⟩))) zero
  exact (f u mu eu).trans (f v mv ev).symm

lemma unitInside (T : G.IsTree) (hk : 0 < k) (H : Valid G S c k W)
    (p : 0 < num G c W (k+1)) (all : ∀ v ∈ S, G.dist c v = k → v ∈ W) :
    ∃ U, Lower G S c k W U 1 ∧ (c ∈ U ↔ c ∈ W) := by
  obtain ⟨v,m,d,e⟩ := dropPenultimate T H.g H.sw H.ed (fun w n => H.ht w (H.sw n))
    (num_pos.mp p) (fun v s h _ => all v s h)
  refine ⟨_,⟨erase_subset _ _,e,fun w n p => mem_erase.mpr
    ⟨by rintro rfl; omega,n⟩,num_erase m d⟩,?_⟩
  exact mem_erase.trans (and_iff_right (by rintro rfl; simp at d; omega))

lemma forceZero (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Sparse G S c (k+1) W) (B : Ward G S c (k+1) W)
    (two : num G c W (k+1+1) = 2) (hi : k ≤ 2)
    (la : Live G S c (k+1) W a) (lb : Live G S c (k+1) W b) (ne : b ≠ a)
    (mz : z ∈ cut G S a c) (dz : G.dist c z = k+1) (nz : z ∉ W)
    (m : x ∈ cut G W a c) (e : G.Adj z x) (d : G.dist c x = k+1+1)
    (off : (label G c (k+1) W a).2 + 1 = (label G c (k+1) W b).2) :
    (label G c (k+1) W a).2 = 0 := by
  obtain ⟨oa,ob,only⟩ := splitPair T H two la lb ne.symm
  have A := H.child T la.1 la.2.1
  have C := H.child T lb.1 lb.2.1
  by_contra! p
  by_cases right : Full G (cut G S b c) b k (cut G W b c)
  · have big : 2 ≤ num G b (cut G W b c) k := by rw [num_low_child]; omega
    obtain ⟨U,D⟩ := C.oneExtra T right (by omega) ((num_top_child k).trans ob) big
    obtain ⟨v,lv,_,h⟩ := (B.locked (by omega)).rival T H lb D (by decide)
    rcases only v lv with rfl|rfl <;> omega
  unfold Full at right
  push Not at right
  obtain ⟨v,mv,hv,rv,nv⟩ := right
  obtain ⟨sv,bv⟩ := mem_filter.mp mv
  have nw : v ∉ W := fun w => nv (mem_filter.mpr ⟨w,bv⟩)
  have ev : G.dist c v < k+1 := by
    by_contra! r
    exact nw (sparseOne T F la.2.1 mz nz dz lb.2.1 ne v (mem_filter.mpr ⟨sv,bv⟩) (by omega))
  have fa : Full G (cut G S a c) a k (insert z (cut G W a c)) := by
    intro y my l t
    obtain ⟨sy,ay⟩ := mem_filter.mp my
    by_cases w : y ∈ W
    · exact mem_insert_of_mem (mem_filter.mpr ⟨w,ay⟩)
    by_cases py : G.dist c y = k+1
    · exact mem_insert.mpr (.inl (F.bud y sy z (mem_filter.mp mz).1 py dz w nz))
    have eq := F.near y sy v sv (by omega) (by omega) (by omega) ev w nw
    subst y
    have := other_branch_in_side T lb.2.1 la.2.1 ne ay
    omega
  have low : ∀ v, Live G S c (k+1) W v → v ≠ a →
      (label G c (k+1) W a).2 ≤ (label G c (k+1) W v).2 := by
    intro v l n
    rw [(only v l).resolve_left n]
    omega
  have ax := (mem_filter.mp m).2
  have az := (mem_filter.mp mz).2
  have one : num G a (cut G W a c) (k+1) = 1 := (num_top_child _).trans oa
  obtain ⟨U,r,l,D⟩ := restoreDrop T A one (by omega)
    (by rw [num_low_child]; omega) (by omega : G.dist a x = k+1) m
    mz (by omega) e (fun w => nz (mem_filter.mp w).1) fa
  exact ((wardLift T H B la.2.1 low).locked (by omega)) U r l D

lemma pivot (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Sparse G S c (k+1) W) (B : Ward G S c (k+1) W)
    (two : num G c W (k+1+1) = 2) (hi : k ≤ 2)
    (la : Live G S c (k+1) W a) (lb : Live G S c (k+1) W b) (ne : b ≠ a)
    (mz : z ∈ cut G S a c) (dz : G.dist c z = k+1) (nz : z ∉ W)
    (m : x ∈ cut G W a c) (e : G.Adj z x) (d : G.dist c x = k+1+1) :
    False := by
  obtain ⟨oa,ob,only⟩ := splitPair T H two la lb ne.symm
  have h := H.child T lb.1 lb.2.1
  have lo : 1 ≤ k := by
    by_contra! n
    obtain rfl : k = 0 := by omega
    have := (mem_filter.mp mz).2
    have u := T.connected.dist_eq_zero_iff.mp (show G.dist a z = 0 by omega)
    subst z
    exact bareBud T H F B two la lb ne.symm nz
  have marked : ∀ v ∈ cut G S b c, G.dist b v = k → v ∈ cut G W b c := by
    intro v mv dv
    have q := (mem_filter.mp mv).2
    exact mem_filter.mpr ⟨sparseOne T F la.2.1 mz nz dz lb.2.1 ne v mv (by omega),q⟩
  obtain ⟨U,D,g⟩ := unitInside T lo h (by rw [num_top_child]; exact lb.2.2) marked
  have lk := B.locked (by omega)
  have off : (label G c (k+1) W a).2 + 1 = (label G c (k+1) W b).2 := by
    obtain ⟨v,l,_,h⟩ := lk.rival T H lb D (by decide)
    rcases only v l with rfl|rfl
    · exact h
    omega
  have za := forceZero T H F B two hi la lb ne mz dz nz m e d off
  have one : (label G c (k+1) W b).2 = 1 := by omega
  have av := dist_eq_one_iff_adj.mpr la.2.1
  have bv := dist_eq_one_iff_adj.mpr lb.2.1
  have choice : ∃ R, Lower G (cut G S b c) b k (cut G W b c) R 1 ∧ (b ∈ R ↔ a ∉ W) := by
    by_cases p : a ∈ W
    · exact ⟨_,eraseHead D lo,iff_of_false (notMem_erase _ _) (fun n => n p)⟩
    have bw : b ∈ W := by
      by_contra n
      exact ne (F.near b lb.1 a la.1 (by omega) (by omega) (by omega) (by omega) n p)
    exact ⟨U,D,iff_of_true (g.mpr (mem_filter.mpr ⟨bw,by simp [bv]⟩)) p⟩
  obtain ⟨R,E,q⟩ := choice
  apply lk _ 1 (by decide) (E.liftTests T H lb.2.1 ?_)
  intro v sv ev vb eq _ _ _ x mx y my dep rows
  have va := (only v ⟨sv,ev,by rw [eq]; exact lb.2.2⟩).resolve_right vb
  subst v
  let M := splice G c b W R
  have sub := (splice_sub E.sub).trans H.sw
  have ca : cut G M a c = cut G W a c := splice_other T lb.2.1 la.2.1 ne.symm E.sub
  have cb : cut G M b c = R := splice_at E.sub
  have left : label G c (k+1) M a = (1,0) :=
    (splice_label T lb.2.1 la.2.1 ne.symm E.sub).trans (Prod.ext oa za)
  have right : label G c (k+1) M b = (1,0) := by
    have f := E.spliced.2
    exact Prod.ext (E.spliced.1.trans ob) (by change _ = 0; unfold M; omega)
  have same := opposite (k:=k) (W:=M) T H.g sub H.ht la.1 lb.1 la.2.1 lb.2.1 left right
    (sparseLeft F (mem_filter.mp mz).1 nz dz za) ?_ lo hi mx my dep rows
  · have atA : a ∈ M ↔ a ∈ W := by
      have t := congrArg (fun s => a ∈ s) ca
      simpa [cut,av] using t
    have atB : b ∈ M ↔ b ∈ R := by
      have t := congrArg (fun s => b ∈ s) cb
      simpa [cut,bv] using t
    exact iff_not_self (atA.symm.trans (same.trans (atB.trans q)))
  intro t u mu v mv eu ev
  have f (w) (mw : w ∈ cut G S b c) (ew : G.Adj b w) :
      w ∈ layer G b k (cut G W b c) := by
    have dw := dist_eq_one_iff_adj.mpr ew
    exact mem_filter.mpr ⟨marked w mw (by omega),by omega⟩
  have s : num G b (cut G W b c) k = 1 := (num_low_child k).trans one
  rw [num_card] at s
  exact card_le_one.mp s.le u (f u mu eu) v (f v mv ev)
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

lemma Ward.reject (T : G.IsTree) (H : Valid G S c k W)
    (F : Sparse G S c k W) (B : Ward G S c k W)
    (two : num G c W (k+1) = 2) (hi : k ≤ 3) : False := by
  induction k generalizing S c W with
  | zero =>
    have := H.at_one T
    omega
  | succ k ih =>
    have p : 0 < num G c W (k+1+1) := by omega
    obtain ⟨z,mz,dz,nz,x,mx,e,dx⟩ := (B.locked p).missing T H p
    obtain ⟨a,ma,ea,az⟩ := launch T H.g mz (by omega)
    have ax : G.dist a x + 1 = G.dist c x := by
      rcases dirs T ea x with d|d
      · have := across T ea.symm az d
        rw [dist_eq_one_iff_adj.mpr e] at this
        omega
      exact d
    have la : Live G S c (k+1) W a := ⟨ma,ea,pos.mpr ⟨x,mx,ax,dx⟩⟩
    by_cases all : ∀ b, Live G S c (k+1) W b → b = a
    · have h : num G c (cut G W c a) (k+1+1) = 0 := by
        by_contra! n
        obtain ⟨v,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
        obtain ⟨w,r⟩ := mem_filter.mp m
        obtain ⟨b,mb,eb,db⟩ := launch T H.g (H.sw w) (by omega)
        rw [all b ⟨mb,eb,pos.mpr ⟨v,w,db,d⟩⟩] at db
        omega
      rw [split_num T ea,h,zero_add] at two
      exact ih (H.child T ma ea) F.child
        (wardLift T H B ea (fun v l n => False.elim (n (all v l))))
        ((num_up (Subset.rfl : cut G W a c ⊆ cut G W a c)).trans two) (by omega)
    push Not at all
    obtain ⟨b,lb,n⟩ := all
    exact pivot T H F B two (by omega) la lb n (mem_filter.mpr ⟨mz,az⟩) dz nz
      (mem_filter.mpr ⟨mx,ax⟩) e dx

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma same_top (sw : W ⊆ S) (su : U ⊆ S) (t : Tips G S c k W U) :
    num G c U (k+1) = num G c W (k+1) := num_same fun v d =>
  ⟨fun m => (t v (su m) d).mp m,fun m => (t v (sw m) d).mpr m⟩

lemma tips_cut (T : G.IsTree) (e : G.Adj c b) (t : Tips G S c (k+1) W U) :
    Tips G (cut G S b c) b k (cut G W b c) (cut G U b c) := by
  intro v m d
  obtain ⟨s,q⟩ := mem_filter.mp m
  simp only [cut,mem_filter,t v s (by omega),q]

lemma same_fst (T : G.IsTree) (e : G.Adj c b)
    (sw : W ⊆ S) (su : U ⊆ S) (t : Tips G S c (k+1) W U) :
    (label G c (k+1) U b).1 = (label G c (k+1) W b).1 := by
  rw [← num_top_child,← num_top_child]
  exact same_top (filter_subset_filter _ sw) (filter_subset_filter _ su) (tips_cut T e t)

lemma move_at (su : U ⊆ cut G S b c) : cut G (splice G c b W U) b c = U := by
  ext x
  simp only [splice,cut,mem_filter,mem_union]
  refine ⟨?_,fun m => ⟨.inr m,(mem_filter.mp (su m)).2⟩⟩
  rintro ⟨⟨_,h⟩|m,d⟩
  · omega
  exact m

lemma move_other (T : G.IsTree) (e : G.Adj c b) (f : G.Adj c a) (ne : a ≠ b)
    (su : U ⊆ cut G S b c) :
    cut G (splice G c b W U) a c = cut G W a c := by
  ext v
  simp only [splice,cut,mem_filter,mem_union]
  refine ⟨?_,fun m => ⟨.inl ⟨m.1,other_branch_in_side T e f ne.symm m.2⟩,m.2⟩⟩
  rintro ⟨m|m,d⟩
  · exact ⟨m.1,d⟩
  have := other_branch_in_side T e f ne.symm d
  have := (mem_filter.mp (su m)).2
  omega

lemma move_tips (T : G.IsTree) (e : G.Adj c b) (su : U ⊆ cut G S b c)
    (t : Tips G (cut G S b c) b k (cut G W b c) U) :
    Tips G S c (k+1) W (splice G c b W U) := by
  intro v s d
  rcases dirs T e v with j|j
  · have n : v ∉ U := by intro m; have := (mem_filter.mp (su m)).2; omega
    simp [splice,cut,j,n]
  have h := t v (mem_filter.mpr ⟨s,j⟩) (by omega)
  have n : G.dist c v + 1 ≠ G.dist b v := by omega
  simp [splice,h,cut,n,j]

lemma move_sub (sw : W ⊆ S) (su : U ⊆ cut G S b c) :
    splice G c b W U ⊆ S :=
  union_subset ((filter_subset _ _).trans sw) (su.trans (filter_subset _ _))

lemma move_ed (T : G.IsTree) (H : Valid G S c (k+1) W)
    (L : Live G S c (k+1) W b) (su : U ⊆ cut G S b c)
    (eu : ED G (cut G S b c) b U)
    (t : Tips G (cut G S b c) b k (cut G W b c) U)
    (avoid : ∀ a, Live G S c (k+1) W a → a ≠ b →
      num G b U k ≠ (label G c (k+1) W a).2) : ED G S c (splice G c b W U) := by
  by_contra bad
  have e := L.2.1
  let R := splice G c b W U
  obtain ⟨a,ma,ea,n,⟨x,mx,y,my,eq,rows⟩,_⟩ :=
    insertBlocked T e H.g (filter_subset_filter _ H.sw) su (H.outside T e) eu bad
  have sr : R ⊆ S := move_sub H.sw su
  have hi : ∀ v ∈ R, G.dist c v ≤ k+1+1 := fun v m => H.ht _ (sr m)
  have comp := descentBin (W:=R) T ea e (mem_filter.mp mx).2 (mem_filter.mp my).2 hi eq rows
  have lab : label G c (k+1) R a = label G c (k+1) R b :=
    Prod.ext (comp _ (by omega)) (comp _ le_rfl)
  have f := same_fst T ea H.sw sr (move_tips T e su t)
  have g := same_fst T e H.sw sr (move_tips T e su t)
  have la : Live G S c (k+1) W a := ⟨ma,ea,by rw [← f,lab,g]; exact L.2.2⟩
  apply avoid a la n
  have eqb := congrArg Prod.snd lab.symm
  rw [← num_low_child,← num_low_child,show cut G R b c = U from move_at su,
      show cut G R a c = _ from move_other T e ea n su,num_low_child] at eqb
  exact eqb

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def FixedB (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∀ U ⊆ S, ED G S c U → Tips G S c k W U → num G c U k = num G c W k

lemma FixedB.child (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : FixedB G S c (k+1) W) (L : Live G S c (k+1) W a)
    (sole : ∀ v, Live G S c (k+1) W v → v = a) :
    FixedB G (cut G S a c) a k (cut G W a c) := by
  intro U su eu t
  have e := L.2.1
  have bd := B _ (move_sub H.sw su)
    (move_ed T H L su eu t (fun v l n => False.elim (n (sole v l)))) (move_tips T e su t)
  have same : cut G (splice G c a W U) c a = cut G W c a := by
    ext v
    simp only [splice,cut,mem_filter,mem_union]
    refine ⟨?_,fun m => ⟨.inl m,m.2⟩⟩
    rintro ⟨m|m,d⟩
    · exact m
    have := (mem_filter.mp (su m)).2
    omega
  rw [split_num T e,split_num (W:=W) T e,same,move_at su] at bd
  rw [num_up su,num_up (W:=W) Subset.rfl]
  exact Nat.add_left_cancel bd

lemma sole_top (T : G.IsTree) (H : Valid G S c (k+1) W)
    (e : G.Adj c a) (sole : ∀ v, Live G S c (k+1) W v → v = a) :
    num G a (cut G W a c) (k+1) = num G c W (k+1+1) := by
  rw [num_up (W:=W) Subset.rfl,split_num (W:=W) T e]
  have z : num G c (cut G W c a) (k+1+1) = 0 := by
    by_contra! n
    obtain ⟨v,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
    obtain ⟨w,r⟩ := mem_filter.mp m
    obtain ⟨b,mb,eb,db⟩ := launch T H.g (H.sw w) (by omega)
    rw [sole b ⟨mb,eb,pos.mpr ⟨v,w,db,d⟩⟩] at db
    omega
  rw [z,zero_add]

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def TiedCase : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ∀ (S : Finset V) (c : V) (W : Finset V), Shortage G S c 4 W →
    ∀ b, Live G S c 4 W b → Tie5 G S c W b →
      (∀ a, Live G S c 4 W a → FixedB G (cut G S a c) a 3 (cut G W a c)) → False

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def SoleLive (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∃ a, Live G S c k W a ∧ ∀ v, Live G S c k W v → v = a

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def OnlyTwo (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) c k W, Valid G S c k W → Ward G S c k W →
    num G c W (k+1) = 2 → 2 ≤ k → k ≤ 3 → (score G S c (k+2) W).card ≤ 2 →
    FixedB G S c k W → SoleLive G S c k W

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def StillB (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∀ U ⊆ S, ED G S c U → Tips G S c k W U → num G c U k = num G c W k

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def Solo (G : SimpleGraph V) (S : Finset V) (c a : V) (k : ℕ) :=
  k = 1 → ∀ u ∈ cut G S a c, ∀ v ∈ cut G S a c, G.Adj a u → G.Adj a v → u = v

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def PinTop (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∀ U ⊆ S, ED G S c U → 0 < num G c U (k+1) → num G c U (k+1) < num G c W (k+1) → False

lemma PinTop.child (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : PinTop G S c (k+1) W) (L : Live G S c (k+1) W a)
    (low : ∀ x, Live G S c (k+1) W x → (label G c (k+1) W a).1 ≤ (label G c (k+1) W x).1) :
    PinTop G (cut G S a c) a k (cut G W a c) := by
  intro U su eu posu lt
  let R := splice G c a W U
  have e := L.2.1
  have sr : R ⊆ S := move_sub H.sw su
  have inside : cut G R a c = U := move_at su
  have atA : (label G c (k+1) R a).1 = num G a U (k+1) := by
    rw [← num_top_child,inside]
  have er : ED G S c R := by
    by_contra bad
    obtain ⟨v,mv,f,n,⟨x,mx,y,my,d,rows⟩,_⟩ := insertBlocked T e H.g
      (filter_subset_filter _ H.sw) su (H.outside T e) eu bad
    have eq := descentBin (W:=R) T f e (mem_filter.mp mx).2 (mem_filter.mp my).2
      (fun v m => H.ht v (sr m)) d rows (k+1+1) (by omega)
    change (label G c (k+1) R v).1 = (label G c (k+1) R a).1 at eq
    rw [atA,← num_top_child,show cut G R v c = cut G W v c from move_other T e f n su,
      num_top_child] at eq
    rw [num_top_child] at lt
    exact (not_lt_of_ge (low v ⟨mv,f,by rw [eq]; exact posu⟩)) (by omega)
  have same : cut G R c a = cut G W c a := by
    ext v
    simp only [R,splice,cut,mem_filter,mem_union]
    refine ⟨?_,fun m => ⟨.inl m,m.2⟩⟩
    rintro ⟨m|m,d⟩
    · exact m
    have := (mem_filter.mp (su m)).2
    omega
  rw [num_up su,num_up (W:=W) Subset.rfl] at lt
  rw [num_up su] at posu
  exact B R sr er (by rw [split_num T e,inside]; omega)
    (by rw [split_num T e,split_num (W:=W) T e,inside,same]; omega)

structure RigidArm (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop where
  valid : Valid G S c k W
  big : 3 ≤ num G c W (k+1)
  few : (score G S c (k+2) W).card ≤ 2
  ward : Ward G S c k W
  fixed : FixedB G S c k W
  pin : PinTop G S c k W

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Shortage.pin (T : G.IsTree) (H : Shortage G S c k W) : PinTop G S c k W := by
  intro U su eu _ l
  have j := valid_good H.good
  have rows := Parent1908.high_rows T j.ht j.sw j.ed (H.sat W j.sw j.ed)
    su eu (H.sat U su eu) j.g.1 (by simp)
  have bd := congrArg Multiset.card rows
  simp only [Multiset.card_map,Finset.card_val,← Parent1908.high_count] at bd
  exact ne_of_lt l bd.symm

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

structure Trial (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V)
    (b : V) (U : Finset V) : Prop where
  live : Live G S c (k+1) W b
  sub : U ⊆ cut G S b c
  ed : ED G (cut G S b c) b U
  tips : Tips G (cut G S b c) b k (cut G W b c) U

lemma Trial.top (H : Valid G S c (k+1) W) (D : Trial G S c k W b U) :
    num G b U (k+1) = (label G c (k+1) W b).1 :=
  (same_top (show cut G W b c ⊆ cut G S b c from filter_subset_filter _ H.sw)
    D.sub D.tips).trans (num_top_child k)

lemma Trial.row (T : G.IsTree) (H : Valid G S c (k+1) W) (D : Trial G S c k W b U)
    (bad : ¬ED G S c (splice G c b W U)) :
    ∃ a, Live G S c (k+1) W a ∧ a ≠ b ∧
      (label G c (k+1) W a).1 = (label G c (k+1) W b).1 ∧
      (label G c (k+1) W a).2 = num G b U k ∧
      ∃ x ∈ cut G S a c, ∃ y ∈ cut G S b c, G.dist c x = G.dist c y ∧
        (splice G c b W U).val.map (G.dist x) = (splice G c b W U).val.map (G.dist y) := by
  have e := D.live.2.1
  let R := splice G c b W U
  obtain ⟨a,ma,ea,n,⟨x,mx,y,my,eq,rows⟩,_⟩ :=
    insertBlocked T e H.g (filter_subset_filter _ H.sw) D.sub (H.outside T e) D.ed bad
  have sr : R ⊆ S := move_sub H.sw D.sub
  have hi : ∀ v ∈ R, G.dist c v ≤ k+1+1 := fun v m => H.ht _ (sr m)
  have q := descentBin (W:=R) T ea e (mem_filter.mp mx).2 (mem_filter.mp my).2 hi eq rows
  have lab : label G c (k+1) R a = label G c (k+1) R b :=
    Prod.ext (q _ (by omega)) (q _ le_rfl)
  have ac : cut G R a c = cut G W a c := move_other T e ea n D.sub
  have bc : cut G R b c = U := move_at D.sub
  have aa := congrArg Prod.fst lab
  have bb := congrArg Prod.snd lab
  rw [← num_top_child,← num_top_child,ac,bc,D.top H,num_top_child] at aa
  rw [← num_low_child,← num_low_child,ac,bc,num_low_child] at bb
  exact ⟨a,⟨ma,ea,by rw [aa]; exact D.live.2.2⟩,n,aa,bb,x,mx,y,my,eq,rows⟩

lemma Trial.fail (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : FixedB G S c (k+1) W) (D : Trial G S c k W b U)
    (n : num G b U k ≠ (label G c (k+1) W b).2) : ¬ED G S c (splice G c b W U) := by
  intro ed
  have e := D.live.2.1
  have bd := B _ (move_sub H.sw D.sub) ed (move_tips T e D.sub D.tips)
  have same : cut G (splice G c b W U) c b = cut G W c b := by
    ext v
    simp only [splice,cut,mem_filter,mem_union]
    refine ⟨?_,fun m => ⟨.inl m,m.2⟩⟩
    rintro ⟨m|m,d⟩
    · exact m
    have := (mem_filter.mp (D.sub m)).2
    omega
  rw [split_num T e,split_num (W:=W) T e,same,move_at D.sub] at bd
  apply n
  rw [← num_low_child,num_up D.sub,num_up (W:=W) Subset.rfl]
  exact Nat.add_left_cancel bd

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def Raised (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) :=
  Full G S c 1 W ∨ 2 ≤ num G c W 1

def Opposed (G : SimpleGraph V) (S : Finset V) (c a b : V) (R U : Finset V) :=
  (Raised G (cut G S a c) a R ∧ num G b U 1 = 0) ∨
    (num G a R 1 = 0 ∧ Raised G (cut G S b c) b U)

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def Drops (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) :=
  ∃ U, Trial G S c 2 W a U ∧ num G a U 2 + 1 = (label G c 3 W a).2 ∧
    (Full G (cut G S a c) a 1 (cut G W a c) → Full G (cut G S a c) a 1 U)

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

open Four1908

lemma Valid.at_two (T : G.IsTree) (H : Valid G S c 1 W) : num G c W 2 ≤ 2 := by
  classical
  let F := layer G c 2 W
  have path : ∀ x ∈ F, ∃ b ∈ S, G.Adj c b ∧ G.dist b x + 1 = G.dist c x := by
    intro x m
    obtain ⟨w,d⟩ := mem_filter.mp m
    exact launch T H.g (H.sw w) (by omega)
  choose! f ms ef df using path
  have bound (x) (m : x ∈ F) : num G c (cut G W (f x) c) 2 = 1 := by
    have hi := (H.child (k:=0) T (ms x m) (ef x m)).at_one T
    rw [num_up (Subset.rfl : cut G W (f x) c ⊆ cut G W (f x) c)] at hi
    obtain ⟨w,d⟩ := mem_filter.mp m
    have p : 0 < num G c (cut G W (f x) c) 2 :=
      num_pos.mpr ⟨x,mem_filter.mpr ⟨w,df x m⟩,d⟩
    exact Nat.le_antisymm hi p
  have le : F.card ≤ ({0,1} : Finset ℕ).card := by
    apply card_le_card_of_injOn (fun x => bit W (f x))
    · intro x _
      have := smallBit W (f x)
      change bit W (f x) ∈ ({0,1} : Finset ℕ)
      simp only [mem_insert,mem_singleton]
      omega
    intro x mx y my eq
    have sx := Data.start (ms x mx) (ef x mx)
    have sy := Data.start (ms y my) (ef y my)
    have same : f x = f y := by
      apply H.ed _ (ms x mx) _ (ms y my)
        ((dist_eq_one_iff_adj.mpr (ef x mx)).trans (dist_eq_one_iff_adj.mpr (ef y my)).symm)
      apply rowFirst T sx sy
      intro n
      cases n with
      | zero => simpa only [zero T] using eq
      | succ n =>
        rw [← Data.labelEq sx,← Data.labelEq sy]
        cases n with
        | zero => exact (bound x mx).trans (bound y my).symm
        | succ n =>
          exact (H.top_zero (b:=f x) (by omega : 1+1 < n+1+1+1)).trans
            (H.top_zero (b:=f y) (by omega)).symm
    have h := bound x mx
    rw [num_card] at h
    obtain ⟨wx,dx⟩ := mem_filter.mp mx
    obtain ⟨wy,dy⟩ := mem_filter.mp my
    exact card_le_one.mp h.le x (mem_filter.mpr ⟨mem_filter.mpr ⟨wx,df x mx⟩,dx⟩)
      y (mem_filter.mpr ⟨mem_filter.mpr ⟨wy,by rw [same]; exact df y my⟩,dy⟩)
  rw [num_card]
  simpa using le

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def NoLoss (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) :=
  ∀ U ⊆ S, ED G S c U → 0 < num G c U 3 → num G c U 3 < num G c W 3 → False

end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

noncomputable def shortSet (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) :=
  S.filter (fun v => G.dist c v ≤ k)

lemma Valid.trimmed (H : Valid G S c (k+1) W) (low : ∀ x ∈ W, G.dist c x ≤ k+1) :
    Valid G (shortSet G S c (k+1)) c k W := by
  refine ⟨⟨mem_filter.mpr ⟨H.g.1,by simp⟩,?_⟩,fun _ m => (mem_filter.mp m).2,
    fun x m => mem_filter.mpr ⟨H.sw m,low x m⟩,
    fun x mx y my => H.ed x (mem_filter.mp mx).1 y (mem_filter.mp my).1⟩
  intro x mx y h
  obtain ⟨m,d⟩ := mem_filter.mp mx
  exact mem_filter.mpr ⟨H.g.2 x m y h,by omega⟩

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

/-- Changes strictly before the last two levels. -/
structure Edit (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W U : Finset V) : Prop where
  sub : U ⊆ W
  ed : ED G S c U
  keep : ∀ v ∈ W, k ≤ G.dist c v → v ∈ U

lemma Edit.refl (H : Valid G S c k W) : Edit G S c k W W :=
  ⟨Subset.rfl,H.ed,fun _ m _ => m⟩

lemma Edit.same (D : Edit G S c k W U) (h : k ≤ i) :
    num G c U i = num G c W i :=
  num_same (fun v d => ⟨fun m => D.sub m,fun m => D.keep v m (by omega)⟩)

lemma Edit.join (D : Edit G S c k W U) (E : Edit G S c k U R) :
    Edit G S c k W R :=
  ⟨E.sub.trans D.sub,E.ed,fun v m l => E.keep v (D.keep v m l) l⟩

lemma Edit.valid (D : Edit G S c k W U) (H : Valid G S c k W) :
    Valid G S c k U := ⟨H.g,H.ht,D.sub.trans H.sw,D.ed⟩

lemma Lower.follow (D : Lower G S c k W U r) (E : Edit G S c k U R) :
    Lower G S c k W R r :=
  ⟨E.sub.trans D.sub,E.ed,fun v m d => E.keep v (D.keep v m d) (by omega),
    by rw [E.same le_rfl]; exact D.cost⟩

lemma erase_path (T : G.IsTree) (H : Valid G S c k W) (one : num G c W (k+1) = 1)
    (pw : x ∈ W) (dp : G.dist c x = k+1)
    (eq : G.dist c z + G.dist z x = G.dist c x) (l : G.dist c z < k) :
    Edit G S c k W (W.erase z) := by
  have px : x ∈ W.erase z := mem_erase.mpr ⟨by rintro rfl; omega,pw⟩
  refine ⟨erase_subset _ _,?_,fun v m d => mem_erase.mpr ⟨by rintro rfl; omega,m⟩⟩
  intro v mv w mw d rows
  apply H.ed v mv w mw d
  refine stemStable T W _ px ?_ ?_ d rows
  · intro y m n
    have := H.ht y (H.sw (mem_of_mem_erase m))
    by_contra! ge
    rw [num_card] at one
    exact n (card_le_one.mp one.le y (mem_filter.mpr ⟨mem_of_mem_erase m,by omega⟩)
      x (mem_filter.mpr ⟨pw,dp⟩))
  intro y n
  exact (mem_erase.trans (and_iff_right (by rintro rfl; contradiction))).symm

lemma Valid.freeBit (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Full G S c k W) (one : num G c W (k+1+1) = 1) (lo : 0 < i) (hi : i ≤ k) :
    ∃ U, Edit G S c (k+1) W U ∧ num G c U i + 1 = num G c W i ∧
      ∀ j, j ≠ i → num G c U j = num G c W j := by
  obtain ⟨x,m,d⟩ := num_pos.mp (show 0 < num G c W (k+1+1) by omega)
  obtain ⟨z,dz,eq⟩ := atDist T c x (show i ≤ G.dist c x by omega)
  have mz := F z (H.g.2 x (H.sw m) z eq) (by omega) (by omega)
  exact ⟨_,erase_path T H one m d eq (by omega),num_erase mz dz,fun j n =>
    num_skip (by omega)⟩

def Central (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∀ a ∈ S, G.Adj c a → (label G c k W a).1 = 0 → (label G c k W a).2 = 0

lemma Edit.central (D : Edit G S c k W U) (P : Central G S c k W) :
    Central G S c k U := by
  intro v m e z
  have lab : label G c k U v = label G c k W v := by
    have same (i) (l : k ≤ i) :
        num G c (cut G U v c) i = num G c (cut G W v c) i := by
      apply num_same
      intro x d
      simp only [cut,mem_filter]
      exact and_congr_left fun _ => ⟨fun h => D.sub h,fun h => D.keep x h (by omega)⟩
    exact Prod.ext (same _ (Nat.le_succ _)) (same _ le_rfl)
  rw [lab] at z ⊢
  exact P v m e z

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Valid.offDrop (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Full G S c k W) (one : num G c W (k+1+1) = 1)
    (hk : 0 < k) (side : ¬Central G S c (k+1) W) :
    ∃ a z, Live G S c (k+1) W a ∧ z ∈ cut G W c a ∧ G.dist c z = k ∧
      Edit G S c (k+1) W (W.erase z) := by
  obtain ⟨a,L,oa,only⟩ := H.onlyTip T one
  have e := L.2.1
  have ht (x) (m : x ∈ cut G W c a) : G.dist c x ≤ k+1 := by
    obtain ⟨w,d⟩ := mem_filter.mp m
    have := H.ht x (H.sw w)
    by_contra! h
    obtain ⟨b,mb,f,q⟩ := launch T H.g (H.sw w) (by omega)
    rw [only b ⟨mb,f,pos.mpr ⟨x,w,q,by omega⟩⟩] at q
    omega
  have tip : ∃ x ∈ cut G W c a, G.dist c x = k+1 := by
    unfold Central at side
    push Not at side
    obtain ⟨b,mb,f,q,n⟩ := side
    have ne : a ≠ b := by rintro rfl; omega
    obtain ⟨x,m,d⟩ := num_pos.mp (show 0 < num G c (cut G W b c) (k+1) from Nat.pos_of_ne_zero n)
    obtain ⟨w,r⟩ := mem_filter.mp m
    exact ⟨x,mem_filter.mpr ⟨w,other_branch_in_side T e f ne r⟩,d⟩
  have sw : cut G W c a ⊆ cut G S c a := filter_subset_filter _ H.sw
  have buds (v) (m : v ∈ cut G S c a) (d : G.dist c v = k) :
      v ∈ cut G W c a :=
    mem_filter.mpr ⟨F v (mem_filter.mp m).1 (by omega) d.le,(mem_filter.mp m).2⟩
  obtain ⟨z,m,d,ed⟩ := dropPenultimate T (restrictG T e H.g L.1).1 sw (H.outside T e)
    ht tip (fun v mv dv _ => buds v mv dv)
  refine ⟨a,z,L,m,d,erase_subset _ _,?_,fun x w p => mem_erase.mpr ⟨by rintro rfl; omega,w⟩⟩
  let X := (cut G W c a).erase z
  have union : X ∪ cut G W a c = W.erase z := by
    ext v
    simp only [X,cut,mem_filter,mem_union,mem_erase]
    refine ⟨?_,fun s => (dirs T e v).imp (fun p => ⟨s.1,s.2,p⟩) (fun p => ⟨s.2,p⟩)⟩
    rintro (⟨n,w,_⟩|⟨w,p⟩)
    · exact ⟨n,w⟩
    exact ⟨by rintro rfl; have := (mem_filter.mp m).2; omega,w⟩
  rw [← union]
  by_contra bad
  obtain ⟨b,mb,f,n,_,comp⟩ := insertBlocked T e H.g
    (show X ⊆ cut G S c a from (erase_subset _ _).trans sw)
    (show cut G W a c ⊆ cut G S a c from filter_subset_filter _ H.sw)
    ed (H.child T L.1 e).ed bad
  have high : ∀ v ∈ cut G X b c ∪ cut G W a c, G.dist c v ≤ k+1+1 := by
    intro v mv
    rcases mem_union.mp mv with l|r
    · exact (ht v (mem_of_mem_erase (mem_filter.mp l).1)).trans (Nat.le_succ _)
    exact H.ht v (H.sw (mem_filter.mp r).1)
  have eq := comp (k+1+1) (fun v mv _ => high v mv)
  change num G c (cut G X b c) (k+1+1) = (label G c (k+1) W a).1 at eq
  obtain ⟨x,mx,dx⟩ := num_pos.mp (show 0 < num G c (cut G X b c) (k+1+1) by omega)
  have := ht x (mem_of_mem_erase (mem_filter.mp mx).1)
  omega

lemma Valid.doubleC (T : G.IsTree) (H : Valid G S c (k+1) W)
    (F : Full G S c k W) (one : num G c W (k+1+1) = 1)
    (hk : 0 < k) (side : ¬Central G S c (k+1) W) :
    ∃ U, Edit G S c (k+1) W U ∧ num G c U k + 2 = num G c W k := by
  obtain ⟨a,z,L,m,d,D⟩ := H.offDrop T F one hk side
  obtain ⟨p,w,u,h⟩ := pos.mp L.2.2
  obtain ⟨x,dx,r⟩ := atDist T c p (show k ≤ G.dist c p by omega)
  have ne : x ≠ z := by
    rintro rfl
    have := across T L.2.1 (mem_filter.mp m).2 u
    omega
  have wp : p ∈ W.erase z := mem_erase.mpr ⟨by rintro rfl; omega,w⟩
  have mx : x ∈ W.erase z := mem_erase.mpr ⟨ne,F x (H.g.2 p (H.sw w) x r) (by omega) dx.le⟩
  have top := (D.same (Nat.le_succ _)).trans one
  have E := erase_path T (D.valid H) top wp h r (by omega)
  have q := num_erase mx dx
  have l := num_erase (mem_filter.mp m).1 d
  exact ⟨_,D.join E,by omega⟩
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Central.bundle (T : G.IsTree) (H : Valid G S c (k+1) W)
    (one : num G c W (k+1+1) = 1) (P : Central G S c (k+1) W)
    (m : a ∈ S) (e : G.Adj c a) :
    ((label G c (k+1) W a).1 = 0 ∧ (label G c (k+1) W a).2 = 0) ∨
    ((label G c (k+1) W a).1 = 1 ∧ (label G c (k+1) W a).2 = num G c W (k+1)) := by
  by_cases nz : (label G c (k+1) W a).1 = 0
  · exact .inl ⟨nz,P a m e nz⟩
  obtain ⟨v,L,l,only⟩ := H.onlyTip T one
  have eq := only a ⟨m,e,Nat.pos_of_ne_zero nz⟩
  subst v
  refine .inr ⟨l,?_⟩
  have no : num G c (cut G W c a) (k+1) = 0 := by
    by_contra! n
    obtain ⟨b,mb,eb,f,p⟩ := H.side T e (Nat.pos_of_ne_zero n) only
    exact (Nat.ne_of_gt p) (P b mb eb f)
  rw [split_num T e,no,zero_add]
  rfl

lemma Central.shift (T : G.IsTree) (e : G.Adj c a) (mx : x ∈ cut G S a c)
    (H : Valid G (cut G S a c) a (k+1) (cut G W a c))
    (one : num G a (cut G W a c) (k+1+1) = 1)
    (P : Central G (cut G S a c) a (k+1) (cut G W a c)) :
    (part G W c x (k+1) 1 = 0 ∧ part G W c x k 1 = 0) ∨
    (part G W c x (k+1) 1 = 1 ∧ part G W c x k 1 = num G a (cut G W a c) (k+1)) := by
  by_cases n : x = a
  · subst x
    exact .inl ⟨part_end T e _ 0,part_end T e _ 0⟩
  have p : 0 < G.dist a x := Nat.pos_of_ne_zero (fun d => n (T.connected.dist_eq_zero_iff.mp d).symm)
  obtain ⟨v,mv,f,dv⟩ := launch T H.g mx p
  have d := (mem_filter.mp mx).2
  rw [part_step T e d _ 0,part_step T e d _ 0,part_zero T f dv,part_zero T f dv]
  exact P.bundle T H one mv f

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

variable {Y : Finset V}

def Ahead (G : SimpleGraph V) (S : Finset V) (a : V) (U : Finset V)
    (Y : Finset V) (b : V) (R : Finset V) (k : ℕ) :=
  num G b R k + 1 < num G a U k ∨
    (Central G S a (k+1) U ∧ Central G Y b (k+1) R ∧
      num G a U k = num G b R k + 1 ∧
      num G a U (k-1) ≠ num G b R (k-1) + num G b R (k+1))

def Apart (G : SimpleGraph V) (S : Finset V) (a : V) (U : Finset V)
    (Y : Finset V) (b : V) (R : Finset V) (k : ℕ) :=
  Ahead G S a U Y b R k ∨ Ahead G Y b R S a U k

lemma Valid.separate (T : G.IsTree) (H : Valid G S a (k+1) U)
    (J : Valid G Y b (k+1) R) (F : Full G S a k U) (B : Full G Y b k R)
    (p : num G a U (k+1+1) = 1) (q : num G b R (k+1+1) = 1) (h : 2 ≤ k) :
    ∃ X Z, Edit G S a (k+1) U X ∧ Edit G Y b (k+1) R Z ∧ Apart G S a X Y b Z k := by
  by_cases lt : num G a U k < num G b R k
  · obtain ⟨X,D,w,_⟩ := H.freeBit T F p (by omega) (le_refl k)
    exact ⟨_,_,D,Edit.refl J,.inr (.inl (by omega))⟩
  by_cases gt : num G b R k < num G a U k
  · obtain ⟨Z,E,w,_⟩ := J.freeBit T B q (by omega) (le_refl k)
    exact ⟨_,_,Edit.refl H,E,.inl (.inl (by omega))⟩
  by_cases la : Central G S a (k+1) U
  · by_cases lb : Central G Y b (k+1) R
    · obtain ⟨Z,E,w,_⟩ := J.freeBit T B q (by omega) (le_refl k)
      by_cases bad : num G a U (k-1) = num G b Z (k-1) + num G b Z (k+1)
      · obtain ⟨X,D,d,s⟩ := H.freeBit T F p (i:=k-1) (by omega) (by omega)
        have := s k (by omega)
        exact ⟨_,_,D,E,.inl (.inr ⟨D.central la,E.central lb,by omega,by omega⟩)⟩
      exact ⟨_,_,Edit.refl H,E,.inl (.inr ⟨la,E.central lb,by omega,bad⟩)⟩
    obtain ⟨Z,E,w⟩ := J.doubleC T B q (by omega) lb
    exact ⟨_,_,Edit.refl H,E,.inl (.inl (by omega))⟩
  obtain ⟨X,D,w⟩ := H.doubleC T F p (by omega) la
  exact ⟨_,_,D,Edit.refl J,.inr (.inl (by omega))⟩
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Ahead.exclude (T : G.IsTree) (ea : G.Adj c a) (eb : G.Adj c b)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (H : Valid G (cut G S a c) a (k+1) U) (J : Valid G (cut G S b c) b (k+1) R)
    (ua : cut G W a c = U) (rb : cut G W b c = R)
    (p : num G a U (k+1+1) = 1) (q : num G b R (k+1+1) = 1)
    (h : 0 < k) (ht : ∀ v ∈ W, G.dist c v ≤ k+3)
    (A : Ahead G (cut G S a c) a U (cut G S b c) b R k)
    (d : G.dist c x = G.dist c y) (rows : W.val.map (G.dist x) = W.val.map (G.dist y)) :
    False := by
  subst U R
  have dx := (mem_filter.mp mx).2
  have dy := (mem_filter.mp my).2
  have levels (i : ℕ) (l : k ≤ i+1) :
      num G a (cut G W a c) i + part G W c x (i+1) 1 =
      num G b (cut G W b c) i + part G W c y (i+1) 1 := by
    rw [num_up (W:=W) (Subset.rfl : cut G W a c ⊆ cut G W a c),
        num_up (W:=W) (Subset.rfl : cut G W b c ⊆ cut G W b c)]
    have f := two_levels (i:=i+1) T d rows (fun v m => by have := ht v m; omega)
    rw [part_zero T ea dx,part_zero T eb dy] at f
    exact f
  have lc := levels k (Nat.le_succ _)
  rcases A with big|⟨ca,cb,eq,n⟩
  · have bound : part G W c y (k+1) 1 ≤ num G b (cut G W b c) (k+1+1) := by
      rw [num_up (W:=W) (Subset.rfl : cut G W b c ⊆ cut G W b c)]
      exact next_le T eb dy (k+1)
    omega
  have ld := levels (k-1) (by omega)
  rw [Nat.sub_add_cancel h] at ld
  rcases ca.shift T ea mx H p with ⟨_,_⟩|⟨_,_⟩ <;>
    rcases cb.shift T eb my J q with ⟨_,_⟩|⟨_,_⟩ <;> omega

lemma Apart.exclude (T : G.IsTree) (ea : G.Adj c a) (eb : G.Adj c b)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (H : Valid G (cut G S a c) a (k+1) U) (J : Valid G (cut G S b c) b (k+1) R)
    (ua : cut G W a c = U) (rb : cut G W b c = R)
    (p : num G a U (k+1+1) = 1) (q : num G b R (k+1+1) = 1)
    (h : 0 < k) (ht : ∀ v ∈ W, G.dist c v ≤ k+3)
    (A : Apart G (cut G S a c) a U (cut G S b c) b R k)
    (d : G.dist c x = G.dist c y) (rows : W.val.map (G.dist x) = W.val.map (G.dist y)) :
    False := by
  rcases A with u|u
  · exact u.exclude T ea eb mx my H J ua rb p q h ht d rows
  exact u.exclude T eb ea my mx J H rb ua q p h ht d.symm rows.symm
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Valid.innerDrop (T : G.IsTree) (H : Valid G S c (k+2) W)
    (F : Full G S c (k+2) W) (L : Live G S c (k+2) W a) :
    ∃ U, Lower G (cut G S a c) a (k+1) (cut G W a c) U 1 ∧
      Full G (cut G S a c) a k U := by
  have p := L.2.2
  rw [← num_top_child] at p
  obtain ⟨z,m,d,D⟩ := (H.child T L.1 L.2.1).one T F.child (fun _ => child_root F L.1 L.2.1) p
  exact ⟨_,D,fun v mv dv l => mem_erase.mpr ⟨by rintro rfl; omega,
    F.child v mv dv (by omega)⟩⟩

lemma Valid.prepareAll (T : G.IsTree) (H : Valid G S c (k+2) W)
    (F : Full G S c (k+2) W) (h : 2 ≤ k)
    (la : Live G S c (k+2) W a) (lb : Live G S c (k+2) W b)
    (p : (label G c (k+2) W a).1 = 1) :
    ∃ U R, Lower G (cut G S a c) a (k+1) (cut G W a c) U 1 ∧
      Lower G (cut G S b c) b (k+1) (cut G W b c) R 1 ∧
      (label G c (k+2) W a = label G c (k+2) W b →
        Apart G (cut G S a c) a U (cut G S b c) b R k) := by
  obtain ⟨U,D,f⟩ := H.innerDrop T F la
  obtain ⟨R,E,g⟩ := H.innerDrop T F lb
  by_cases eq : label G c (k+2) W a = label G c (k+2) W b
  · have q := (congrArg Prod.fst eq.symm).trans p
    have left := D.valid (H.child T la.1 la.2.1)
    have right := E.valid (H.child T lb.1 lb.2.1)
    obtain ⟨X,Z,d,e,l⟩ := left.separate T right f g
      (D.same.trans ((num_top_child _).trans p))
      (E.same.trans ((num_top_child _).trans q)) h
    exact ⟨_,_,D.follow d,E.follow e,fun _ => l⟩
  exact ⟨_,_,D,E,fun u => (eq u).elim⟩

lemma Valid.doubleAll (T : G.IsTree) (H : Valid G S c (k+2) W)
    (la : Live G S c (k+2) W a) (lb : Live G S c (k+2) W b)
    (ne : a ≠ b) (one : (label G c (k+2) W a).1 = 1)
    (mn : FirstB G S c (k+2) W a)
    (next : ∀ v, Live G S c (k+2) W v → v ≠ a →
      (label G c (k+2) W b).2 ≤ (label G c (k+2) W v).2)
    (D : Lower G (cut G S a c) a (k+1) (cut G W a c) U 1)
    (E : Lower G (cut G S b c) b (k+1) (cut G W b c) R 1)
    (hgt : 0 < k)
    (space : label G c (k+2) W a = label G c (k+2) W b →
      Apart G (cut G S a c) a U (cut G S b c) b R k) :
    ∃ A, Lower G S c (k+2) W A 2 := by
  let X := splice G c a W U
  have d := D.liftFirst T H la mn (by decide)
  have eb : Lower G (cut G S b c) b (k+1) (cut G X b c) R 1 := by
    unfold X
    rwa [splice_other T la.2.1 lb.2.1 ne.symm D.sub]
  refine ⟨_,d.thenLower (eb.liftTests T (d.valid H) lb.2.1 ?_)⟩
  intro v mv ev vb eq low _ _ x mx y my dep rows
  have same : label G c (k+2) X b = label G c (k+2) W b :=
    splice_label T la.2.1 lb.2.1 ne.symm D.sub
  rw [same] at eq low
  by_cases va : v = a
  · subst v
    have fst : (label G c (k+2) X a).1 = (label G c (k+2) W a).1 := D.spliced.1
    have snd : (label G c (k+2) X a).2 + 1 = (label G c (k+2) W a).2 := D.spliced.2
    have h : label G c (k+2) W a = label G c (k+2) W b :=
      Prod.ext (fst.symm.trans eq) (snd.symm.trans low)
    have cutx : cut G X a c = U := splice_at D.sub
    have ca : cut G (splice G c b X R) a c = U :=
      (splice_other T lb.2.1 la.2.1 ne eb.sub).trans cutx
    have cb : cut G (splice G c b X R) b c = R := splice_at eb.sub
    have q := (congrArg Prod.fst h.symm).trans one
    exact (space h).exclude T la.2.1 lb.2.1 mx my
      (D.valid (H.child T la.1 la.2.1)) (E.valid (H.child T lb.1 lb.2.1)) ca cb
      (D.same.trans ((num_top_child _).trans one))
      (E.same.trans ((num_top_child _).trans q)) hgt
      (fun v m => H.ht v (H.sw (d.sub (splice_sub eb.sub m)))) dep rows
  have other : label G c (k+2) X v = label G c (k+2) W v :=
    splice_label T la.2.1 ev va D.sub
  rw [other] at eq low
  have := next v ⟨mv,ev,by rw [eq]; exact lb.2.2⟩ va
  omega

theorem Valid.twoAll (T : G.IsTree) (H : Valid G S c k W) (F : Full G S c k W)
    (big : 2 ≤ num G c W (k+1)) :
    ∃ U, Lower G S c k W U 2 := by
  classical
  induction k generalizing S c W with
  | zero =>
    have := H.at_one T
    omega
  | succ k ih =>
    let M := S.filter (Live G S c (k+1) W)
    let f := fun x => (label G c (k+1) W x).2
    have ne : M.Nonempty := by
      obtain ⟨v,m,d⟩ := num_pos.mp (show 0 < num G c W (k+1+1) by omega)
      obtain ⟨a,ma,ea,da⟩ := launch T H.g (H.sw m) (by omega)
      exact ⟨a,mem_filter.mpr ⟨ma,ma,ea,pos.mpr ⟨v,m,da,d⟩⟩⟩
    obtain ⟨a,ma,least⟩ := exists_min_image M f ne
    have la := (mem_filter.mp ma).2
    have mn : FirstB G S c (k+1) W a := fun v l => least _ (mem_filter.mpr ⟨l.1,l⟩)
    by_cases high : 2 ≤ (label G c (k+1) W a).1
    · rw [← num_top_child] at high
      obtain ⟨U,D⟩ := ih (H.child T la.1 la.2.1) F.child high
      exact ⟨_,D.liftFirst T H la mn (by decide)⟩
    have one : (label G c (k+1) W a).1 = 1 := by have := la.2.2; omega
    obtain ⟨z,lz,za⟩ := H.another T big la one
    have mz : z ∈ M.erase a := mem_erase.mpr ⟨za,mem_filter.mpr ⟨lz.1,lz⟩⟩
    obtain ⟨b,mb,next⟩ := exists_min_image (M.erase a) f ⟨z,mz⟩
    obtain ⟨ba,bM⟩ := mem_erase.mp mb
    have lb := (mem_filter.mp bM).2
    by_cases small : k+1 ≤ 3
    · exact H.two T F small big
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨U,R,D,E,space⟩ := H.prepareAll T F (by omega) la lb one
      exact H.doubleAll T la lb ba.symm one mn
        (fun v l n => next _ (mem_erase.mpr ⟨n,mem_filter.mpr ⟨l.1,l⟩⟩)) D E (by omega) space

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Exception.unitAll (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Locked G S c (k+1) W) (E : Exception G S c (k+1) W a)
    (L : Live G S c (k+1) W b) (ne : b ≠ a) :
    (label G c (k+1) W b).1 = 1 := by
  classical
  by_contra n
  let f := label G c (k+1) W
  let M := S.filter fun x => G.Adj c x ∧ x ≠ a ∧ 2 ≤ (f x).1
  have high : 2 ≤ (f b).1 := by have := L.2.2; unfold f; omega
  have mb : b ∈ M := mem_filter.mpr ⟨L.1,L.2.1,ne,high⟩
  obtain ⟨v,mv,least⟩ := exists_min_image M (fun x => (f x).2) ⟨b,mb⟩
  obtain ⟨s,e,r,p⟩ := mem_filter.mp mv
  have lv : Live G S c (k+1) W v := ⟨s,e,lt_of_lt_of_le (by decide : 0 < 2) p⟩
  have h := H.child T s e
  have u := E.full lv r
  have t : 2 ≤ num G v (cut G W v c) (k+1) := by rw [num_top_child]; exact p
  obtain ⟨_,_,_,D⟩ := h.one T u (fun _ => E.mark lv r) (by omega)
  obtain ⟨R,J⟩ := h.twoAll T u t
  have force {U i} (d : Lower G (cut G S v c) v k (cut G W v c) U i) (ip : 0 < i) :
      (f a).2 + i = (f v).2 := by
    obtain ⟨x,lx,ex,dx⟩ := B.rival T H lv d ip
    change (f x).1 = (f v).1 at ex
    change (f x).2 + i = (f v).2 at dx
    by_cases eq : x = a
    · rwa [← eq]
    have := least x (mem_filter.mpr ⟨lx.1,lx.2.1,eq,by omega⟩)
    omega
  have := force D (by decide)
  have := force J (by decide)
  omega

lemma Exception.forkAll (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : Locked G S c (k+1) W) (E : Exception G S c (k+1) W a)
    (L : Live G S c (k+1) W z) (ne : z ≠ a) :
    ∃ b, Fork G S c (k+1) W a b := by
  classical
  let f := label G c (k+1) W
  let M := S.filter fun x => Live G S c (k+1) W x ∧ x ≠ a
  have mz : z ∈ M := mem_filter.mpr ⟨L.1,L,ne⟩
  obtain ⟨b,mb,least⟩ := exists_min_image M (fun x => (f x).2) ⟨z,mz⟩
  obtain ⟨s,l,n⟩ := mem_filter.mp mb
  have u := E.unitAll T H B l n
  have h := H.child T s l.2.1
  obtain ⟨v,_,_,D⟩ := h.one T (E.full l n) (fun _ => E.mark l n)
    (by rw [num_top_child]; exact l.2.2)
  obtain ⟨x,lx,ex,dx⟩ := B.rival T H l D (by decide)
  have low : ∀ v, Live G S c (k+1) W v → v ≠ a → (f b).2 ≤ (f v).2 :=
    fun v lv r => least v (mem_filter.mpr ⟨lv.1,lv,r⟩)
  have xa : x = a := by
    by_contra r
    have := low x lx r
    unfold f at this
    omega
  subst x
  exact ⟨b,E,lx,l,n,ex.trans u,u,dx,low⟩

lemma Edit.lowerZero (D : Edit G S c k W U) : Lower G S c k W U 0 :=
  ⟨D.sub,D.ed,fun v m d => D.keep v m (by omega),D.same le_rfl⟩

lemma Fork.lowLeft (K : Fork G S c k W a b) (l : Live G S c k W z) (n : z ≠ a) :
    (label G c k W a).2 < (label G c k W z).2 := by
  have := K.offset
  have := K.low z l n
  omega

lemma Fork.exclude (T : G.IsTree) (H : Valid G S c (k+2) W)
    (B : Locked G S c (k+2) W) (K : Fork G S c (k+2) W a b) (h : 2 ≤ k)
    (D : Edit G (cut G S a c) a (k+1) (cut G W a c) U)
    (E : Lower G (cut G S b c) b (k+1) (cut G W b c) R 1)
    (A : Apart G (cut G S a c) a U (cut G S b c) b R k) : False := by
  let X := splice G c a W U
  have ea := K.ea
  have eb := K.right.2.1
  have d : Lower G S c (k+2) W X 0 := by
    apply D.lowerZero.lift T H ea
    intro v mv ev n eq low _ _
    have := K.lowLeft ⟨mv,ev,by rw [eq,K.one]; decide⟩ n
    exact (ne_of_lt this) low.symm
  have e : Lower G (cut G S b c) b (k+1) (cut G X b c) R 1 := by
    unfold X
    rwa [splice_other T ea eb K.ne D.sub]
  apply B _ (0+1) (by decide) (d.thenLower (e.liftTests T (d.valid H) eb ?_))
  intro v mv ev _ eq low _ _ x mx y my dep rows
  have same : label G c (k+2) X b = label G c (k+2) W b :=
    splice_label T ea eb K.ne D.sub
  rw [same] at eq low
  by_cases va : v = a
  · subst v
    have ca : cut G (splice G c b X R) a c = U :=
      (splice_other T eb ea K.ne.symm e.sub).trans (splice_at D.sub)
    have cb : cut G (splice G c b X R) b c = R := splice_at e.sub
    exact A.exclude T ea eb mx my
      (D.valid (H.child T K.ma ea)) (E.valid (H.child T K.right.1 eb)) ca cb
      ((D.same (Nat.le_succ _)).trans ((num_top_child _).trans K.one))
      (E.same.trans ((num_top_child _).trans K.unit)) (by omega)
      (fun v m => H.ht v (H.sw (d.sub (splice_sub e.sub m)))) dep rows
  have other : label G c (k+2) X v = label G c (k+2) W v :=
    splice_label T ea ev va D.sub
  rw [other] at eq low
  have := K.low v ⟨mv,ev,by rw [eq,K.unit]; decide⟩ va
  omega

lemma Fork.deny (T : G.IsTree) (H : Valid G S c (k+2) W)
    (B : Locked G S c (k+2) W) (K : Fork G S c (k+2) W a b) (h : 2 ≤ k) : False := by
  have L := H.child T K.ma K.ea
  have J := H.child T K.right.1 K.right.2.1
  have f : Full G (cut G S a c) a k (cut G W a c) := by
    intro v m p l
    obtain ⟨s,d⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨K.inside v s (by omega) (by omega),d⟩
  have g := K.full K.right K.ne
  obtain ⟨z,_,d,E⟩ := J.one T g (fun _ => K.mark K.right K.ne)
    (by rw [num_top_child,K.unit]; decide)
  have g' : Full G (cut G S b c) b k ((cut G W b c).erase z) :=
    fun v m p l => mem_erase.mpr ⟨by rintro rfl; omega,g v m p (by omega)⟩
  obtain ⟨U,R,D,Q,A⟩ := L.separate T (E.valid J) f g' ((num_top_child _).trans K.one)
    (E.same.trans ((num_top_child _).trans K.unit)) h
  exact K.exclude T H B h D (E.follow Q) A

theorem Locked.twoAll (T : G.IsTree) (H : Valid G S c k W)
    (B : Locked G S c k W) (big : 3 ≤ num G c W (k+1)) :
    2 ≤ (score G S c (k+1) W).card := by
  by_contra! few
  have F : Thin G S c k W := by unfold Thin; omega
  clear few
  induction k generalizing S c W with
  | zero => have := H.at_one T; omega
  | succ k ih =>
    obtain ⟨a,E⟩ := B.exception T H (by omega) F
    by_cases only : ∀ v, Live G S c (k+1) W v → v = a
    · obtain ⟨L,g⟩ := B.only T H E big only
      exact ih (H.child T E.ma E.ea) L g F.child
    push Not at only
    obtain ⟨z,lz,n⟩ := only
    obtain ⟨b,K⟩ := E.forkAll T H B lz n
    by_cases small : k ≤ 2
    · exact K.impossible T H B big small
    cases k with
    | zero => omega
    | succ k => exact K.deny T H B (by omega)

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma thinEarly (F : (score G S c (k+2) W).card ≤ 1) : Thin G S c k W := by
  apply le_trans _ F
  apply card_le_card
  intro x m
  obtain ⟨u,p,h⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨u,p,by omega⟩

lemma Ward.twoAll (T : G.IsTree) (H : Valid G S c k W)
    (B : Ward G S c k W) (two : num G c W (k+1) = 2) :
    2 ≤ (score G S c (k+2) W).card := by
  induction k generalizing S c W with
  | zero => have := H.at_one T; omega
  | succ k ih =>
    by_contra! few
    have F : (score G S c (k+1+2) W).card ≤ 1 := by omega
    have p : 0 < num G c W (k+1+1) := by omega
    have locked := B.locked p
    obtain ⟨a,E⟩ := locked.exception T H p (thinEarly F)
    by_cases small : k ≤ 2
    · apply B.reject T H _ two (by omega)
      obtain ⟨z,mz,nz,dz⟩ := locked.bud T H p
      constructor
      · intro x m d
        by_contra n
        have eq := card_le_one.mp F x
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,n⟩,by omega⟩) z
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mz,nz⟩,by omega⟩)
        subst x
        omega
      · exact E.unique
      intro x mx _ _ px dx _ _ nx _
      exact (nx (E.inside x mx px dx)).elim
    by_cases only : ∀ v, Live G S c (k+1) W v → v = a
    · have h : num G c (cut G W c a) (k+1+1) = 0 := by
        by_contra! n
        obtain ⟨v,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
        obtain ⟨w,r⟩ := mem_filter.mp m
        obtain ⟨b,mb,eb,db⟩ := launch T H.g (H.sw w) (by omega)
        rw [only b ⟨mb,eb,pos.mpr ⟨v,w,db,d⟩⟩] at db
        omega
      rw [split_num T E.ea,h,zero_add] at two
      have low := ih (H.child T E.ma E.ea)
        (wardLift T H B E.ea (fun v l n => False.elim (n (only v l))))
        ((num_up (Subset.rfl : cut G W a c ⊆ cut G W a c)).trans two)
      have sub : Thin G (cut G S a c) a (k+1) (cut G W a c) :=
        Thin.child (show Thin G S c (k+1+1) W from F)
      exact (not_lt_of_ge sub) low
    push Not at only
    obtain ⟨z,lz,n⟩ := only
    obtain ⟨b,K⟩ := E.forkAll T H locked lz n
    cases k with
    | zero => omega
    | succ k => exact K.deny T H locked (by omega)

lemma Ward.multi (T : G.IsTree) (H : Valid G S c k W)
    (B : Ward G S c k W) (big : 2 ≤ num G c W (k+1)) :
    2 ≤ (score G S c (k+2) W).card := by
  rcases big.eq_or_lt with e|l
  · exact B.twoAll T H e.symm
  by_contra! small
  have f := thinEarly (show (score G S c (k+2) W).card ≤ 1 by omega)
  exact (not_lt_of_ge f) ((B.locked (by omega)).twoAll T H l)
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def Aligned (G : SimpleGraph V) (c : V) (W : Finset V) (a : V) (i : ℕ) :=
  ∀ z, G.Adj a z → mass G c a z W 5 = i * mass G c a z W 6

noncomputable def tilt (G : SimpleGraph V) (c : V) (W : Finset V) (a : V) (i : ℕ) : ℤ :=
  (num G c (cut G W a c) 3 : ℤ) - i * num G c (cut G W a c) 4

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Valid.leastLive (T : G.IsTree) (H : Valid G S c k W)
    (p : 0 < num G c W (k+1)) : ∃ b, Live G S c k W b ∧ FirstB G S c k W b := by
  classical
  let M := S.filter (Live G S c k W)
  obtain ⟨v,m,d⟩ := num_pos.mp p
  obtain ⟨a,ma,ea,da⟩ := launch T H.g (H.sw m) (by omega)
  have ne : M.Nonempty := ⟨a,mem_filter.mpr ⟨ma,ma,ea,pos.mpr ⟨v,m,da,d⟩⟩⟩
  obtain ⟨b,mb,lo⟩ := exists_min_image M (fun x => (label G c k W x).2) ne
  exact ⟨_,(mem_filter.mp mb).2,fun v l => lo _ (mem_filter.mpr ⟨l.1,l⟩)⟩

lemma bill_count (T : G.IsTree) (H : Good G S c k W) (hk : 2 ≤ k)
    (L : Live G S c k W b) (r : ℕ)
    (each : ∀ a ∈ members G S c k W b, r ≤ (band G S c (k+1) W 2 a).card) :
    1 + (members G S c k W b).card * r ≤ (paidAll G S c k W b).card := by
  obtain ⟨v,mv,dv⟩ := first_unmarked T hk H L
  have bd := charge_sum T L (i:=2) (by decide) {v} (singleton_subset_iff.mpr mv) (by simp [dv])
  simpa using le_trans (Nat.add_le_add_left (sum_le_sum each) _) bd

lemma score_band :
    score G (cut G S b c) b (k+2) (cut G W b c) ⊆ band G S c (k+2) W 2 b := by
  intro v m
  obtain ⟨u,p,l⟩ := mem_filter.mp m
  obtain ⟨s,n⟩ := mem_sdiff.mp u
  obtain ⟨w,d⟩ := mem_filter.mp s
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨w,fun h => n (mem_filter.mpr ⟨h,d⟩)⟩,d,by omega⟩

lemma Ward.highBill (T : G.IsTree) (H : Good G S c (k+1) W) (hk : 2 ≤ k+1)
    (B : Ward G S c (k+1) W) (L : Live G S c (k+1) W b)
    (mn : FirstB G S c (k+1) W b) (big : 2 ≤ (label G c (k+1) W b).1) :
    1 + (members G S c (k+1) W b).card * 2 ≤ (paidAll G S c (k+1) W b).card := by
  apply bill_count T H hk L
  intro a m
  obtain ⟨l,e⟩ := (mem_members L).mp m
  have f := wardLift T (valid_good H) B l.2.1 (fun x u _ => by rw [e]; exact mn _ u)
  have p := f.multi T ((valid_good H).child T l.1 l.2.1) (by rw [num_top_child,e]; exact big)
  exact p.trans (card_le_card score_band)

lemma score_grow : score G S c k W ⊆ score G S c (k+1) W := by
  intro x m
  obtain ⟨s,p,l⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨s,p,by omega⟩

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
open Four1908
variable {u p t : V}

/-- A full arm with just one mark at distance three and none farther. -/
structure BudCore (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V)
    (u p t : V) : Prop where
  ok : Valid G S c 3 W
  fill : Full G S c 3 W
  first : u ∈ kids G S c c
  second : p ∈ kids G S c u
  third : t ∈ kids G S c p
  only : ∀ w ∈ W, G.dist c w = 3 → w = t
  bound : ∀ w ∈ W, G.dist c w ≤ 3

namespace BudCore
variable (B : BudCore G S c W u p t)
include B

lemma last (m : x ∈ S) (d : G.dist c x = 3) : x = t :=
  B.only x (B.fill x m (by omega) d.le) d

lemma gap (d : G.dist c a + i ≥ 3)
    (ne : G.dist c a + G.dist a t ≠ G.dist c t) :
    cnt G c a i W = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w mw
  obtain ⟨m,h,r⟩ := mem_filter.mp mw
  have := B.bound w m
  have l := B.only w m (by omega)
  subst w
  omega

lemma noFirst (T : G.IsTree) (m : a ∈ kids G S c c) (n : a ≠ u) :
    G.dist c a + G.dist a t ≠ G.dist c t := by
  intro r
  have h := (mem_filter.mp B.third).2.1
  have j := (mem_filter.mp B.second).2.1
  have := T.connected.dist_triangle (u:=u) (v:=p) (w:=t)
  have := T.connected.dist_triangle (u:=c) (v:=u) (w:=t)
  have := atThree B.first B.second B.third
  have := atOne m
  have := atOne B.first
  exact n (Four1908.Data.uniq T m B.first (w:=t) (by omega) (by omega))

lemma atTwoOff (T : G.IsTree) (m : a ∈ kids G S c c)
    (l : x ∈ kids G S c a) (n : x ≠ p) : G.dist c x + G.dist x t ≠ G.dist c t := by
  intro r
  have := atThree B.first B.second B.third
  have := atTwo m l
  have := (mem_filter.mp l).2.1
  have := T.connected.dist_triangle (u:=a) (v:=x) (w:=t)
  have := T.connected.dist_triangle (u:=c) (v:=a) (w:=t)
  have := atOne m
  have e : a = u := by
    by_contra ne
    exact B.noFirst T m ne (by omega)
  subst a
  have := (mem_filter.mp B.third).2.1
  exact n (Four1908.Data.uniq T l B.second (w:=t) (by omega) (by omega))

lemma siblings (T : G.IsTree) (m : a ∈ kids G S c c)
    (l : x ∈ kids G S c a) (r : y ∈ kids G S c a)
    (nx : x ≠ p) (ny : y ≠ p) : x = y := by
  have dx := atTwo m l
  have dy := atTwo m r
  have sx := (kid l).1
  have sy := (kid r).1
  apply B.ok.ed _ sx _ sy (by omega)
  apply rowFirst T l r
  intro i
  cases i with
  | zero =>
    rw [zero T,zero T]
    simp [bit,B.fill x sx (by omega) (by omega),B.fill y sy (by omega) (by omega)]
  | succ i =>
    rw [B.gap (by omega) (B.atTwoOff T m l nx),B.gap (by omega) (B.atTwoOff T m r ny)]

lemma childCnt (T : G.IsTree) (m : a ∈ kids G S c c) (n : a ≠ u) :
    cnt G c a 1 W ≤ 1 := by
  apply card_le_one.mpr
  intro x mx y my
  have l : x ∈ kids G S c a := (filter_subset_filter _ B.ok.sw) mx
  have r : y ∈ kids G S c a := (filter_subset_filter _ B.ok.sw) my
  have diff (v) (h : v ∈ kids G S c a) : v ≠ p := by
    rintro rfl
    have := (mem_filter.mp B.second).2.1
    have := (mem_filter.mp h).2.1
    have := atTwo m h
    exact n (Four1908.Data.uniq T m B.first (w:=v) (by omega) (by omega))
  exact B.siblings T m l r (diff x l) (diff y r)

lemma sameChild (T : G.IsTree) (m : a ∈ kids G S c c) (l : b ∈ kids G S c c)
    (n : a ≠ u) (r : b ≠ u) (h : 0 < cnt G c a 1 W ↔ 0 < cnt G c b 1 W) : a = b := by
  have dx := atOne m
  have dy := atOne l
  have sx := (kid m).1
  have sy := (kid l).1
  apply B.ok.ed _ sx _ sy (by omega)
  apply rowFirst T m l
  intro i
  match i with
  | 0 =>
    rw [zero T,zero T]
    simp [bit,B.fill a sx (by omega) (by omega),B.fill b sy (by omega) (by omega)]
  | 1 =>
    have := B.childCnt T m n
    have := B.childCnt T l r
    omega
  | i+2 =>
    rw [B.gap (by omega) (B.noFirst T m n),B.gap (by omega) (B.noFirst T l r)]

end BudCore
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
open Four1908
variable {u p t : V}

lemma seesMark (r : W.val.map (G.dist x) = W.val.map (G.dist y))
    (m : z ∈ W) (e : G.Adj x z) :
    ∃ v ∈ W, G.Adj y v := by
  have l : 1 ∈ W.val.map (G.dist x) := Multiset.mem_map.mpr ⟨z,m,dist_eq_one_iff_adj.mpr e⟩
  rw [r] at l
  obtain ⟨v,mv,dv⟩ := Multiset.mem_map.mp l
  exact ⟨v,mv,dist_eq_one_iff_adj.mp dv⟩

namespace BudCore
noncomputable def sparse (G : SimpleGraph V) (c : V) (W : Finset V) (u p : V) :=
  W.filter fun x => x = p ∨ (G.dist c x = 1 ∧ x ≠ u ∧ 0 < cnt G c x 1 W)

variable (B : BudCore G S c W u p t)
include B
lemma hasP : p ∈ sparse G c W u p := by
  have d := atTwo B.first B.second
  exact mem_filter.mpr ⟨B.fill p (kid B.second).1 (by omega) (by omega),.inl rfl⟩

lemma markedOne (m : a ∈ kids G S c c) :
    a ∈ sparse G c W u p ↔ a ≠ u ∧ 0 < cnt G c a 1 W := by
  have d := atOne m
  have h := atTwo B.first B.second
  have n : a ≠ p := by rintro rfl; omega
  simp [sparse,n,d,B.fill a (kid m).1 (by omega) (by omega)]

lemma markedTwo (m : a ∈ kids G S c c) (l : x ∈ kids G S c a) :
    a ∈ sparse G c W u p ↔ a ≠ u := by
  have d := atTwo m l
  have pos : 0 < cnt G c a 1 W := card_pos.mpr
    ⟨x,mem_filter.mpr ⟨B.fill x (kid l).1 (by omega) (by omega),(mem_filter.mp l).2⟩⟩
  rw [B.markedOne m,and_iff_left pos]

lemma nearOne (T : G.IsTree) (d : G.dist c a = 1)
    (m : z ∈ sparse G c W u p) (e : G.Adj a z) : a = u := by
  have h := atTwo B.first B.second
  rcases (mem_filter.mp m).2 with rfl|l
  · apply unique_adj_dist_lt T e.symm (kid B.second).2.1.symm (r:=c) <;>
      have := atOne B.first <;> omega
  have := l.1
  have := dirs T e c
  rw [dist_comm (u:=a) (v:=c),dist_comm (u:=z) (v:=c)] at this
  omega

lemma nearTwo (T : G.IsTree) (m : a ∈ kids G S c c) (l : x ∈ kids G S c a)
    (h : z ∈ sparse G c W u p) (e : G.Adj x z) : z = a := by
  have dx := atTwo m l
  have d := atOne m
  rcases (mem_filter.mp h).2 with rfl|r
  · have := atTwo B.first B.second
    have k := dirs T e c
    rw [dist_comm (u:=x) (v:=c),dist_comm (u:=z) (v:=c)] at k
    omega
  exact unique_adj_dist_lt T e (kid l).2.1.symm (r:=c) (by rw [r.1,dx]; decide) (by omega)

lemma separateFirst (T : G.IsTree) (m : a ∈ kids G S c c) (n : b ∈ kids G S c c)
    (r : (sparse G c W u p).val.map (G.dist a) =
      (sparse G c W u p).val.map (G.dist b)) : a = b := by
  by_cases h : a = u
  · subst a
    obtain ⟨v,w,e⟩ := seesMark r B.hasP (kid B.second).2.1
    exact (B.nearOne T (atOne n) w e).symm
  by_cases j : b = u
  · subst b
    obtain ⟨v,w,e⟩ := seesMark r.symm B.hasP (kid B.second).2.1
    exact B.nearOne T (atOne m) w e
  apply B.sameChild T m n h j
  have e : a ∈ sparse G c W u p ↔ b ∈ sparse G c W u p :=
    ⟨membership T r,membership T r.symm⟩
  simpa [B.markedOne m,B.markedOne n,h,j] using e

lemma separateSecond (T : G.IsTree) (m : a ∈ kids G S c c) (n : b ∈ kids G S c c)
    (l : x ∈ kids G S c a) (k : y ∈ kids G S c b)
    (r : (sparse G c W u p).val.map (G.dist x) =
      (sparse G c W u p).val.map (G.dist y)) : x = y := by
  have nx := atTwo m l
  have ny := atTwo n k
  have e : x ∈ sparse G c W u p ↔ y ∈ sparse G c W u p :=
    ⟨membership T r,membership T r.symm⟩
  by_cases ex : x = p
  · subst x
    exact ((mem_filter.mp (e.mp B.hasP)).2.resolve_right (by intro h; omega)).symm
  have ey : y ≠ p := by
    rintro rfl
    exact ex ((mem_filter.mp (e.mpr B.hasP)).2.resolve_right (by intro h; omega))
  have ab : a ∈ sparse G c W u p ↔ b ∈ sparse G c W u p := by
    constructor
    · intro ma
      obtain ⟨z,mz,ez⟩ := seesMark r ma (kid l).2.1.symm
      rwa [← B.nearTwo T n k mz ez]
    intro mb
    obtain ⟨z,mz,ez⟩ := seesMark r.symm mb (kid k).2.1.symm
    rwa [← B.nearTwo T m l mz ez]
  have eq : a = b := by
    by_cases ma : a ∈ sparse G c W u p
    · obtain ⟨au,h⟩ := (B.markedOne m).mp ma
      obtain ⟨bu,j⟩ := (B.markedOne n).mp (ab.mp ma)
      exact B.sameChild T m n au bu (iff_of_true h j)
    have mb := mt ab.mpr ma
    rw [B.markedTwo m l,not_not] at ma
    rw [B.markedTwo n k,not_not] at mb
    exact ma.trans mb.symm
  subst b
  exact B.siblings T m l k ex ey

end BudCore
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
open Four1908
variable {u p t : V}
namespace BudCore
variable (B : BudCore G S c W u p t)
include B

lemma parent (T : G.IsTree) (m : x ∈ S) (d : G.dist c x = 2) :
    ∃ a ∈ kids G S c c, x ∈ kids G S c a := by
  obtain ⟨a,e,h⟩ := exists_adj_dist_eq_pred (k:=1) T d
  have j := dist_eq_one_iff_adj.mpr e
  exact ⟨a,Four1908.Data.start (B.ok.g.2 _ m a (by omega)) (dist_eq_one_iff_adj.mp h),
    mem_filter.mpr ⟨m,j,by omega⟩⟩

lemma onlyFour (T : G.IsTree) (m : x ∈ S) (d : G.dist c x = 4) :
    W.val.map (G.dist x) = (W.val.map (G.dist t)).map (fun i => i+1) := by
  obtain ⟨a,e,h⟩ := exists_adj_dist_eq_pred (k:=3) T d
  have j := dist_eq_one_iff_adj.mpr e
  have := B.last (B.ok.g.2 _ m a (by omega)) h
  subst a
  exact leaf_map_succ T B.ok.ht B.ok.sw e h d (by intro l; have := B.bound _ l; omega)

lemma validSparse (T : G.IsTree) : ED G S c (sparse G c W u p) := by
  intro x m y n d r
  have h := B.ok.ht _ m
  have l : G.dist c x = 0 ∨ G.dist c x = 1 ∨ G.dist c x = 2 ∨
      G.dist c x = 3 ∨ G.dist c x = 4 := by omega
  rcases l with z|a|b|j|k
  · exact (T.connected.dist_eq_zero_iff.mp z).symm.trans
      (T.connected.dist_eq_zero_iff.mp (d.symm.trans z))
  · exact B.separateFirst T (Four1908.Data.start m (dist_eq_one_iff_adj.mp a))
      (Four1908.Data.start n (dist_eq_one_iff_adj.mp (d.symm.trans a))) r
  · obtain ⟨a,ma,l⟩ := B.parent T m b
    obtain ⟨v,mv,w⟩ := B.parent T n (d.symm.trans b)
    exact B.separateSecond T ma mv l w r
  · exact (B.last m j).trans (B.last n (d.symm.trans j)).symm
  exact B.ok.ed _ m _ n d ((B.onlyFour T m k).trans (B.onlyFour T n (d.symm.trans k)).symm)

lemma independent (T : G.IsTree) (m : x ∈ sparse G c W u p) (n : y ∈ sparse G c W u p)
    (e : G.Adj x y) : False := by
  have h := atTwo B.first B.second
  rcases (mem_filter.mp m).2 with a|a
  · subst x
    have j := B.nearTwo T B.first B.second n e
    exact (B.markedOne B.first).mp (j ▸ n) |>.1 rfl
  exact a.2.1 (B.nearOne T a.1 n e)

lemma sparseLower (T : G.IsTree) (one : num G c W 3 = 1) :
    Lower G S c 3 W (sparse G c W u p) 1 := by
  refine ⟨filter_subset _ _,B.validSparse T,fun v m d => by have := B.bound _ m; omega,?_⟩
  have z : num G c (sparse G c W u p) 3 = 0 := by
    by_contra! f
    obtain ⟨v,m,h⟩ := num_pos.mp (Nat.pos_of_ne_zero f)
    have := atTwo B.first B.second
    rcases (mem_filter.mp m).2 with rfl|l <;> omega
  rw [z,one]

omit B in
lemma make (T : G.IsTree) (H : Valid G S c 3 W) (F : Full G S c 3 W)
    (no : num G c W 4 = 0) (one : num G c W 3 = 1) :
    ∃ u p t, BudCore G S c W u p t := by
  rw [num_card] at one
  obtain ⟨t,only⟩ := card_eq_one.mp one
  have m : t ∈ layer G c 3 W := by simp [only]
  obtain ⟨mt,dt⟩ := mem_filter.mp m
  obtain ⟨p,e,h⟩ := exists_adj_dist_eq_pred (k:=2) T dt
  have j := dist_eq_one_iff_adj.mpr e
  have mp := H.g.2 _ (H.sw mt) p (by omega)
  obtain ⟨u,g,l⟩ := exists_adj_dist_eq_pred (k:=1) T h
  have w := dist_eq_one_iff_adj.mpr g
  have mu := H.g.2 _ mp u (by omega)
  refine ⟨u,p,t,H,F,Four1908.Data.start mu (dist_eq_one_iff_adj.mp l),
    mem_filter.mpr ⟨mp,w,by omega⟩,mem_filter.mpr ⟨H.sw mt,j,by omega⟩,?_,?_⟩
  · intro v mv d
    have r : v ∈ layer G c 3 W := mem_filter.mpr ⟨mv,d⟩
    rwa [only,mem_singleton] at r
  intro v mv
  have := H.ht _ (H.sw mv)
  by_contra! big
  exact (Nat.ne_of_gt (num_pos.mpr ⟨v,mv,show G.dist c v = 4 by omega⟩)) no

end BudCore
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

lemma sparseCross (T : G.IsTree) (H : Valid G S c 4 W) (F : Full G S c 4 W)
    (ea : G.Adj c a) (eb : G.Adj c b) (ne : a ≠ b)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (no : (label G c 4 W a).2 = 0)
    (blank : b ∉ U) (ind : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → False)
    (eq : G.dist c x = G.dist c y)
    (rows : (splice G c b W U).val.map (G.dist x) =
      (splice G c b W U).val.map (G.dist y)) : False := by
  have small := stops T H F ea mx no
  obtain ⟨sx,dx⟩ := mem_filter.mp mx
  obtain ⟨sy,dy⟩ := mem_filter.mp my
  have mark : x ∈ splice G c b W U := mem_union.mpr (.inl (mem_filter.mpr
    ⟨F x sx (by omega) (by omega),other_branch_in_side T eb ea ne.symm dx⟩))
  have uy : y ∈ U := (mem_union.mp (membership T rows mark)).resolve_left
    (fun m => by have := (mem_filter.mp m).2; omega)
  have nz : G.dist b y ≠ 0 := fun d => blank ((T.connected.dist_eq_zero_iff.mp d).symm ▸ uy)
  obtain ⟨p,e,h⟩ := exists_adj_dist_eq_pred T (show G.dist c x = (G.dist c x-1)+1 by omega)
  have g := dist_eq_one_iff_adj.mpr e
  have sp := H.g.2 _ sx p (by omega)
  have dp : G.dist a p + 1 = G.dist c p := by
    rcases dirs T ea p with l|l
    · have := across T ea l dx; omega
    exact l
  have wp : p ∈ splice G c b W U := mem_union.mpr (.inl (mem_filter.mpr
    ⟨F p sp (by omega) (by omega),other_branch_in_side T eb ea ne.symm dp⟩))
  obtain ⟨v,mv,f⟩ := seesMark rows wp e.symm
  rcases mem_union.mp mv with l|l
  · have := across T eb (mem_filter.mp l).2 dy
    have := dist_eq_one_iff_adj.mpr f.symm
    omega
  exact ind y uy v l f

lemma Valid.depleteFour (T : G.IsTree) (H : Valid G S c 4 W)
    (F : Full G S c 4 W) (side : HasSide G S c 4 W) :
    ∃ a, G.Adj c a ∧ (label G c 4 W a).1 = 0 ∧
      ∃ U, U ⊆ cut G W a c ∧ Lower G S c 4 W (splice G c a W U) 1 := by
  classical
  let P := fun a => G.Adj c a ∧ (label G c 4 W a).1 = 0 ∧ 0 < (label G c 4 W a).2
  have nz : (S.filter P).Nonempty := by
    obtain ⟨a,ma,r⟩ := side
    exact ⟨a,mem_filter.mpr ⟨ma,r⟩⟩
  obtain ⟨a,m,mn⟩ := exists_min_image (S.filter P) (fun a => (label G c 4 W a).2) nz
  obtain ⟨ma,e,no,p⟩ := mem_filter.mp m
  have j := H.child T ma e
  have none : num G a (cut G W a c) 4 = 0 := (num_top_child _).trans no
  have yes : 0 < num G a (cut G W a c) 3 := by rw [num_low_child]; exact p
  have least (b) (mb : b ∈ S) (eb : G.Adj c b)
      (ha : (label G c 4 W b).1 = (label G c 4 W a).1)
      (hb : (label G c 4 W b).2 + 1 = (label G c 4 W a).2) :
      (label G c 4 W b).2 = 0 := by
    by_contra! n
    have := mn b (mem_filter.mpr ⟨mb,eb,ha.trans no,Nat.pos_of_ne_zero n⟩)
    omega
  by_cases one : num G a (cut G W a c) 3 = 1
  · obtain ⟨u,z,t,B⟩ := BudCore.make T j F.child none one
    have D := B.sparseLower T one
    refine ⟨a,e,no,_,D.sub,D.liftTests T H e ?_⟩
    intro b mb eb n ha hb _ _ x mx y my eq rows
    apply sparseCross T H F eb e n mx my (least b mb eb ha hb) ?_
      (fun _ s _ r f => B.independent T s r f) eq rows
    intro s
    have := Four1908.atTwo B.first B.second
    rcases (mem_filter.mp s).2 with h|h
    · rw [← h,dist_self] at this; omega
    simp at h
  obtain ⟨v,mv,dv⟩ := num_pos.mp yes
  obtain ⟨b,mb,eb,db⟩ := launch T j.g (j.sw mv) (by omega)
  have n : (label G a 3 (cut G W a c) b).1 = 0 := by
    rw [split_num T eb] at none
    change _ + (label G a 3 (cut G W a c) b).1 = 0 at none
    omega
  have s : HasSide G (cut G S a c) a 3 (cut G W a c) :=
    ⟨b,mb,eb,n,num_pos.mpr ⟨v,mem_filter.mpr ⟨mv,db⟩,dv⟩⟩
  obtain ⟨_,_,_,_,_,D⟩ := j.deplete T F.child (by decide) s
  refine ⟨a,e,no,_,D.sub,D.lift T H e ?_⟩
  intro v mv f _ ha hb _ _
  have := least v mv f ha hb
  apply one
  rw [num_low_child]
  exact hb.symm.trans (by rw [this])

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

variable {m : ℕ} {A : Finset V}

lemma cap_count (T : G.IsTree) (hk : 1 ≤ k) (eb : G.Adj c b)
    (ht : ∀ a ∈ S, G.dist c a ≤ k+1) (aw : Parent1908.Sat G S c k W)
    (sa : A ⊆ S) (su : U ⊆ A) (eu : ED G A c U) :
    (label G c k U b).1 ≤ (label G c k W b).1 := by
  classical
  let X := Parent1908.high G (cut G U b c) c k
  let Y := Parent1908.high G (cut G W b c) c k
  have fwd (x : V) : ∃ y, x ∈ X → y ∈ Y ∧ ∃ p, G.Adj p x ∧ G.Adj p y ∧ G.dist c p = k := by
    by_cases h : x ∈ X
    · obtain ⟨t,d⟩ := mem_filter.mp h
      obtain ⟨u,e⟩ := mem_filter.mp t
      obtain ⟨y,w,p⟩ := Parent1908.redirect T hk eb aw (mem_filter.mpr ⟨sa (su u),e⟩) d
      exact ⟨y,fun _ => ⟨w,p⟩⟩
    exact ⟨c,fun n => (h n).elim⟩
  choose f hf using fwd
  have size : X.card ≤ Y.card := by
    apply card_le_card_of_injOn f (fun x h => (hf x h).1)
    intro x mx y my eq
    obtain ⟨q,p,px,pa,dp⟩ := hf x mx
    obtain ⟨_,u,uy,ua,du⟩ := hf y my
    have da := (mem_filter.mp q).2
    rw [← eq] at ua
    obtain rfl := unique_adj_dist_lt T (r:=c) pa.symm ua.symm (by omega) (by omega)
    have lift (v) (mv : v ∈ X) : v ∈ Parent1908.high G U c k := by
      obtain ⟨w,d⟩ := mem_filter.mp mv
      exact mem_filter.mpr ⟨(mem_filter.mp w).1,d⟩
    exact Parent1908.twin T (fun _ h => ht _ (sa h)) su eu (lift _ mx) (lift _ my) px uy dp
  exact (Parent1908.high_count G (cut G U b c) c k).le.trans
    (size.trans (Parent1908.high_count G (cut G W b c) c k).ge)

noncomputable def sector (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (m : ℕ) : Finset V := by
  classical
  exact S.filter (fun x => x = c ∨ ∃ b ∈ S, G.Adj c b ∧
    G.dist b x + 1 = G.dist c x ∧ (label G c k W b).1 ≤ m)

lemma in_sector (T : G.IsTree) (eb : G.Adj c b) (mb : b ∈ S)
    (mx : x ∈ S) (dx : G.dist b x + 1 = G.dist c x) :
    x ∈ sector G S c k W m ↔ (label G c k W b).1 ≤ m := by
  classical
  rw [sector,mem_filter]
  refine ⟨?_,fun eq => ⟨mx,Or.inr ⟨b,mb,eb,dx,eq⟩⟩⟩
  rintro ⟨_, rfl|⟨a,_,ea,da,ha⟩⟩
  · simp at dx
  by_cases he : b = a
  · exact he.symm ▸ ha
  have := other_branch_in_side T eb ea he da
  omega

lemma sector_far (T : G.IsTree)
    (mx : x ∈ sector G S c k W m) (my : y ∈ S) (ny : y ∉ sector G S c k W m) :
    G.dist x y = G.dist c x + G.dist c y := by
  classical
  obtain ⟨_,rfl|⟨b,mb,eb,db,hb⟩⟩ := mem_filter.mp mx
  · simp
  rcases dirs T eb y with d|d
  · rw [across T eb.symm db d]
    omega
  exact False.elim (ny ((in_sector T eb mb my d).mpr hb))

lemma subsector : sector G S c k W m ⊆ S := by classical exact filter_subset _ _
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

variable {m : ℕ}

lemma sector_cross (T : G.IsTree) (H : Valid G S c k W)
    (hk : 1 ≤ k) (sat : Parent1908.Sat G S c k W)
    (su : U ⊆ sector G S c k W m) (ed : ED G (sector G S c k W m) c U)
    (sr : R ⊆ S) (eqR : R = U ∪ (W \ sector G S c k W m))
    (mx : x ∈ sector G S c k W m) (my : y ∈ S)
    (eq : G.dist c x = G.dist c y) (rows : R.val.map (G.dist x) = R.val.map (G.dist y)) :
    y ∈ sector G S c k W m := by
  classical
  obtain ⟨_,rfl|⟨b,mb,eb,dx,hb⟩⟩ := mem_filter.mp mx
  · have h := T.connected.dist_eq_zero_iff.mp (eq.symm.trans (by simp))
    exact mem_filter.mpr ⟨my,Or.inl h.symm⟩
  obtain ⟨a,ma,ea,dy⟩ := launch T H.g my (by omega)
  apply (in_sector T ea ma my dy).mpr
  by_contra n
  have small : cut G R b c = cut G U b c := by
    ext v
    rw [eqR]
    simp only [cut,mem_filter,mem_union]
    refine ⟨?_,fun q => ⟨.inl q.1,q.2⟩⟩
    rintro ⟨u|w,d⟩
    · exact ⟨u,d⟩
    obtain ⟨w,z⟩ := mem_sdiff.mp w
    exact (z ((in_sector T eb mb (H.sw w) d).mpr hb)).elim
  have large : cut G R a c = cut G W a c := by
    ext v
    rw [eqR]
    simp only [cut,mem_filter,mem_union]
    refine ⟨?_,fun q => ⟨.inr (mem_sdiff.mpr ⟨q.1,fun j =>
      n ((in_sector T ea ma (H.sw q.1) q.2).mp j)⟩),q.2⟩⟩
    rintro ⟨u|w,d⟩
    · exact (n ((in_sector T ea ma (subsector (su u)) d).mp (su u))).elim
    exact ⟨(mem_sdiff.mp w).1,d⟩
  have E := descentBin T ea eb dy dx (k:=k) (fun _ l => H.ht _ (sr l)) eq.symm rows.symm
    (k+1) (by omega)
  change num G c (cut G R a c) (k+1) = num G c (cut G R b c) (k+1) at E
  rw [large,small] at E
  exact n (E.le.trans ((cap_count T hk eb H.ht sat subsector su ed).trans hb))

lemma sector_join (T : G.IsTree) (H : Valid G S c k W)
    (hk : 1 ≤ k) (sat : Parent1908.Sat G S c k W)
    (su : U ⊆ sector G S c k W m) (ed : ED G (sector G S c k W m) c U)
    (out : c ∉ U) (pay : U.card + 2*(k+1) ≤ (sector G S c k W m).card+1) :
    ∃ R ⊆ S, c ∉ R ∧ ED G S c R ∧ R.card + 2*(k+1) ≤ S.card+1 := by
  classical
  let A := sector G S c k W m
  have sa : A ⊆ S := subsector
  have ca : c ∈ A := mem_filter.mpr ⟨H.g.1,Or.inl rfl⟩
  have far : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → G.dist x y = G.dist c x + G.dist c y :=
    fun _ m _ n i => sector_far T m n i
  have sw := H.sw
  let D := W \ A
  let R := U ∪ D
  have wd : W = (W ∩ A) ∪ D := by ext v; simp [D]; tauto
  have ad : Disjoint A D := disjoint_left.mpr fun _ ma md => (mem_sdiff.mp md).2 ma
  have wr : W.val = (W ∩ A).val + D.val := by
    change W.val = ((W ∩ A).disjUnion D (ad.mono_left inter_subset_right)).val
    rw [disjUnion_eq_union,← wd]
  have rr : R.val = U.val + D.val := by
    change (U ∪ D).val = (U.disjUnion D (ad.mono_left su)).val
    rw [disjUnion_eq_union]
  have rs : R ⊆ S := union_subset (su.trans sa) (sdiff_subset.trans sw)
  have E : ED G S c R := by
    intro x mx y my eq rows
    by_cases xa : x ∈ A
    · have ya := sector_cross T H hk sat su ed rs rfl xa my eq rows
      apply ed x xa y ya eq
      rw [rr,Multiset.map_add,Multiset.map_add,forestMap (A:=A) (B:=D) (fun a ma b mb => far a ma b (sw (mem_sdiff.mp mb).1) (mem_sdiff.mp mb).2) (Subset.rfl : D ⊆ D) xa ya eq] at rows
      exact add_right_cancel rows
    have na : y ∉ A := fun m => xa (sector_cross T H hk sat su ed rs rfl m mx eq.symm rows.symm)
    have fl : ∀ a ∈ S \ A, ∀ b ∈ A, G.dist a b = G.dist c a + G.dist c b := by
      intro a ma b mb
      rw [SimpleGraph.dist_comm (u:=a),far b mb a (mem_sdiff.mp ma).1 (mem_sdiff.mp ma).2,add_comm]
    have ru := forestMap fl su (mem_sdiff.mpr ⟨mx,xa⟩) (mem_sdiff.mpr ⟨my,na⟩) eq
    have rw' := forestMap fl (inter_subset_right (s₁:=W))
      (mem_sdiff.mpr ⟨mx,xa⟩) (mem_sdiff.mpr ⟨my,na⟩) eq
    rw [rr,Multiset.map_add,Multiset.map_add,ru] at rows
    apply H.ed x mx y my eq
    rw [wr,Multiset.map_add,Multiset.map_add,rw',add_left_cancel rows]
  have nd : c ∉ D := fun x => (mem_sdiff.mp x).2 ca
  refine ⟨R,rs,fun x => nd ((mem_union.mp x).resolve_left out),E,?_⟩
  have sz := card_le_card (union_subset sa (sdiff_subset.trans sw : D ⊆ S))
  rw [card_union_of_disjoint ad] at sz
  have bound : R.card ≤ U.card + D.card := card_union_le _ _
  change U.card+2*(k+1) ≤ A.card+1 at pay
  omega

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

theorem sector_fork (T : G.IsTree) (H : Valid G S c k W) (hk : 1 ≤ k)
    (sat : Parent1908.Sat G S c k W) (small : Parent1908.PayFork G S c k)
    (la : Live G S c k W a) (lb : Live G S c k W b) (lz : Live G S c k W z)
    (ne : a ≠ b) (pa : (label G c k W a).1 < (label G c k W z).1)
    (pb : (label G c k W b).1 < (label G c k W z).1) :
    ∃ R ⊆ S, c ∉ R ∧ ED G S c R ∧ R.card + 2*(k+1) ≤ S.card+1 := by
  classical
  let m := (label G c k W z).1-1
  let A := sector G S c k W m
  have sa : A ⊆ S := subsector
  have ca : c ∈ A := mem_filter.mpr ⟨H.g.1,Or.inl rfl⟩
  have far : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → G.dist x y = G.dist c x + G.dist c y :=
    fun _ m _ n i => sector_far T m n i
  have proper : A.card < S.card := by
    apply card_lt_card
    refine ⟨sa,fun j => ?_⟩
    have l : (label G c k W z).1 ≤ m :=
      (in_sector T lz.2.1 lz.1 lz.1 (by simp [dist_eq_one_iff_adj.mpr lz.2.1])).mp (j lz.1)
    unfold m at l
    omega
  have g := forestGround T H.g sa ca far
  have ed := forestRestrict sa H.sw H.ed far
  obtain ⟨x,wx,dx,tx⟩ := pos.mp la.2.2
  obtain ⟨y,wy,dy,ty⟩ := pos.mp lb.2.2
  have ha : (label G c k W a).1 ≤ m := by unfold m; omega
  have hb : (label G c k W b).1 ≤ m := by unfold m; omega
  have ax : x ∈ A := (in_sector T la.2.1 la.1 (H.sw wx) dx).mpr ha
  have ay : y ∈ A := (in_sector T lb.2.1 lb.1 (H.sw wy) dy).mpr hb
  have ma : a ∈ A := (in_sector T la.2.1 la.1 la.1 (by simp [dist_eq_one_iff_adj.mpr la.2.1])).mpr ha
  have h (v) (m : v ∈ A) := H.ht v (sa m)
  have outer : Parent1908.Tallest G (cut G A c a) c (k+1) :=
    ⟨fun _ l => h _ (mem_filter.mp l).1,y,mem_filter.mpr
      ⟨ay,other_branch_in_side T la.2.1 lb.2.1 ne dy⟩,ty⟩
  have inner : Parent1908.Tallest G (cut G A a c) a k := by
    refine ⟨?_,x,mem_filter.mpr ⟨ax,dx⟩,by omega⟩
    intro v l
    obtain ⟨vA,d⟩ := mem_filter.mp l
    have := h v vA
    omega
  obtain ⟨R,s,n,e,p⟩ := small A proper ca g.2 ⟨h,x,ax,tx⟩
    ⟨_,inter_subset_right,ed⟩ ⟨a,ma,la.2.1,outer,inner⟩
  exact sector_join T H hk sat s e n p
end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace Parent1908
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
variable {V : Type} {G : SimpleGraph V} {S W : Finset V}
  {a b c d x y v z : V} {i j k h : ℕ} {w : V → ZMod 2}
open OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
variable {p u : V}
variable {R U : Finset V}
variable [DecidableEq V]
theorem sole_one (T : G.IsTree) (mc : c ∈ S) (cl : Closed G S c)
    (hk : 1 ≤ k) (ht : ∀ a ∈ S, G.dist c a ≤ k+1)
    (small : PayFork G S c k) (count : 3 ≤ (arms G S c (k+1)).card)
    (sat : ∀ R ⊆ S, Safe G S c R → Sat G S c k R)
    (sw : W ⊆ S) (ew : Safe G S c W)
    (unique : ∀ x ∈ arms G S c (k+1), (high G (side G W x c) c k).card = 1 → x = b)
    (mb : b ∈ arms G S c (k+1)) (one : (high G (side G W b c) c k).card = 1) :
    ∃ U ⊆ S, c ∉ U ∧ Safe G S c U ∧ U.card + 2*(k+1) ≤ S.card+1 := by
  classical
  by_contra no
  have aw := sat W sw ew
  obtain ⟨sb,eb,_⟩ := mem_filter.mp mb
  have only (x) (mx : x ∈ arms G S c (k+1)) (U : Finset V)
      (su : U ⊆ side G S x c) (ok : Safe G (side G S x c) c U) (o : (high G U c k).card = 1) :
      ¬ 1 < (high G (side G W x c) c k).card := by
    intro more
    obtain ⟨sx,ex,_⟩ := mem_filter.mp mx
    have deny (D : Finset V) (s : D ⊆ side G S x c) (g : (high G D c k).card = 1) :
        ¬ Safe G S c (side G W c x ∪ D) := by
      intro e
      have sub := union_subset ((side_mon (G:=G) (a:=c) (b:=x) sw).trans (filter_subset _ _))
        (s.trans (filter_subset _ _))
      have z := high_rows T ht sw ew aw sub e (sat _ sub e) sx
        (by rw [dist_eq_one_iff_adj.mpr ex]; exact hk)
      have n := congrArg (Multiset.count k) z
      rw [high_side x,high_side x,inside_in (side_mon sw) s,g] at n
      omega
    obtain ⟨v,mv,u,mu,vx,ux,vu,cv,cu⟩ := doubled T mc cl ex hk ht
      (side_mon sw) (side_outer T ex ew) su ok o deny
    rw [other_side T ex (mem_filter.mp mv).2.1 vx] at cv
    rw [other_side T ex (mem_filter.mp mu).2.1 ux] at cu
    exact vu ((unique _ mv cv).trans (unique _ mu cu).symm)
  obtain ⟨Q,sq,nq,eq,pq⟩ := cheaper T mc cl ht sw ew small eb sb (by omega)
  obtain ⟨x,mx,y,my,xb,yb,xy,cx,cy⟩ := doubled T mc cl eb hk ht sq eq
    (side_mon sw) (inner_side T eb ew) one (fun _ s _ => cannot T eb no sq nq pq s)
  obtain ⟨sx,ex⟩ := aside T eb (mem_filter.mp mx).2.1 xb sq eq
  have u := only x mx _ sx ex cx
  have v := top_pos T hk aw mx
  exact xb (unique x mx (by omega))

end Parent1908
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def Pattern (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∀ a b, Live G S c k W a → Live G S c k W b →
    (label G c k W a).1 < (label G c k W b).1 →
      2 ≤ (label G c k W a).1 ∧
      ∀ v, Live G S c k W v → v ≠ a → (label G c k W v).1 = (label G c k W b).1

lemma Shortage.pattern (T : G.IsTree) (H : Shortage G S c k W) (hk : 2 ≤ k)
    (small : Parent1908.PayFork G S c k)
    (no : ¬∃ R ⊆ S, c ∉ R ∧ ED G S c R ∧ R.card + 2*(k+1) ≤ S.card+1) :
    Pattern G S c k W := by
  classical
  have J := valid_good H.good
  have sat := H.sat _ J.sw J.ed
  intro a b la lb lt
  have ab : a ≠ b := by rintro rfl; omega
  have high (v) (lv : Live G S c k W v) (n : v ≠ a) :
      (label G c k W v).1 = (label G c k W b).1 := by
    rcases lt_trichotomy (label G c k W v).1 (label G c k W b).1 with l|l|l
    · exact (no (sector_fork T J (by omega) sat small la lv lb n.symm lt l)).elim
    · exact l
    exact (no (sector_fork T J (by omega) sat small la lb lv ab (lt_trans lt l) l)).elim
  refine ⟨?_,high⟩
  by_contra! bad
  have one : (label G c k W a).1 = 1 := by have := la.2.2; omega
  have tall (v) (l : Live G S c k W v) : v ∈ Parent1908.arms G S c (k+1) :=
    Parent1908.high_arm l.2.1 l.1 J.sw (by
      rw [← Parent1908.high_count]; exact l.2.2)
  have cnt : 3 ≤ (Parent1908.arms G S c (k+1)).card := by
    obtain ⟨x,y,z,xy,xz,yz,mx,my,mz⟩ := H.three
    have q := card_le_card (show ({x,y,z} : Finset V) ⊆ _ from insert_subset (tall _ mx)
      (insert_subset (tall _ my) (singleton_subset_iff.mpr (tall _ mz))))
    simpa [xy,xz,yz] using q
  apply no
  apply Parent1908.sole_one T J.g.1 J.g.2 (by omega) J.ht small cnt H.sat J.sw J.ed
    _ (tall _ la) (by rw [← Parent1908.high_count]; exact one)
  intro v m u
  rw [← Parent1908.high_count] at u
  change (label G c k W v).1 = 1 at u
  obtain ⟨s,e,_⟩ := mem_filter.mp m
  by_contra n
  have := high v ⟨s,e,by omega⟩ n
  omega

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Locked.stable (B : Locked G S c k W) : Stable G S c k W := by
  intro z m d e
  exact B _ 1 (by decide) ⟨erase_subset _ _,e,fun x w l =>
    mem_erase.mpr ⟨by rintro rfl; omega,w⟩,num_erase m d⟩

lemma Locked.insideSix (T : G.IsTree) (H : Good G S c 4 W)
    (B : Locked G S c 4 W) (p : 0 < num G c W 5) :
    3 ≤ (score G S c 5 W).card := by
  obtain ⟨a,L,mn⟩ := (valid_good H).leastLive T p
  suffices t : 3 ≤ blanks G S c 4 W a from t.trans (card_le_card inter_subset_right)
  by_cases r : Repeated G S c 4 W a
  · exact le_trans (Nat.add_le_add (paid_first T (by decide) H L) (repeat_size L r))
      (min_count (k:=3) T H B.stable L mn)
  exact (single5 T H L r).trans (card_le_card credit_paid)

def LowWithin (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (b : V) :=
  ∀ a, Live G S c k W a → (label G c k W a).1 = (label G c k W b).1 →
    (label G c k W b).2 ≤ (label G c k W a).2

lemma LowWithin.lock (T : G.IsTree) (H : Shortage G S c (k+1) W)
    (L : Live G S c (k+1) W b) (M : LowWithin G S c (k+1) W b) :
    Locked G (cut G S b c) b k (cut G W b c) := by
  intro U r p D
  obtain ⟨a,l,e,d⟩ := blocked_lower T (valid_good H.good) H.least L D p
  have := M a l e
  omega

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def Late (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∀ v ∈ S, 2 ≤ G.dist c v → G.dist c v ≤ k → v ∈ W

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
variable {p : V}

structure SoloPath (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (p : V) :
    Prop where
  ok : Valid G S c 4 W
  one : num G c W 5 = 1
  tip : p ∈ W
  last : G.dist c p = 5

namespace SoloPath
variable (A : SoloPath G S c W p)
include A

end SoloPath
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def LocalMin (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (b : V) :=
  ∀ a ∈ members G S c 5 W b, LeastB G (cut G S a c) a 4 (cut G W a c)

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma charges_disjoint (T : G.IsTree) (h : label G c k W a ≠ label G c k W b) :
  Disjoint (paidAll G S c k W a) (paidAll G S c k W b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x mx my
  obtain ⟨m,u⟩ := mem_inter.mp mx
  obtain ⟨s,rfl|⟨v,mv,ev,dv,hv⟩⟩ := mem_filter.mp m
  · have := (mem_filter.mp u).2.1
    simp at this
  exact h (hv.symm.trans ((in_zone T ev mv s dv).mp (mem_inter.mp my).1))

def SameA (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (p : ℕ) :=
  ∀ a, Live G S c k W a → (label G c k W a).1 = p

structure PairSix (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a b : V) : Prop where
  first : Live G S c 5 W a
  second : Live G S c 5 W b
  large : 2 ≤ (label G c 5 W a).1
  same : SameA G S c 5 W (label G c 5 W a).1
  diff : label G c 5 W a ≠ label G c 5 W b
  least : FirstB G S c 5 W a
  next : ∀ z, Live G S c 5 W z → label G c 5 W z ≠ label G c 5 W a →
    (label G c 5 W b).2 ≤ (label G c 5 W z).2

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def SoloBud (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (b z : V) :=
  ∃ p, SoloPath G (cut G S b c) b (cut G W b c) p ∧
    z ∈ cut G S b c ∧ G.dist b z = 4 ∧ G.dist b z + G.dist z p = G.dist b p

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

structure EqualSix (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) : Prop where
  live : Live G S c 5 W a
  high : 2 ≤ (label G c 5 W a).1
  uni : Uniform G S c 5 W a
  lower : 3 ≤ (members G S c 5 W a).card
  upper : (members G S c 5 W a).card ≤ 4

def EqualSixCase : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
  ∀ (S : Finset V) (c : V) (W : Finset V) (a : V),
    Shortage G S c 5 W → EqualSix G S c W a → False

def PairSixCase : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
  ∀ (S : Finset V) (c : V) (W : Finset V) (a b : V),
    Shortage G S c 5 W → PairSix G S c W a b → False

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive

lemma onlyDepth (h : num G c W i ≤ 1) (u : x ∈ W) (v : y ∈ W)
    (d : G.dist c x = i) (e : G.dist c y = i) : x = y := by
  rw [num_card] at h
  exact card_le_one.mp h x (mem_filter.mpr ⟨u,d⟩) y (mem_filter.mpr ⟨v,e⟩)

lemma bottom (T : G.IsTree) (H : Valid G S c 1 W) (F : Full G S c 2 W) :
    num G c W 2 ≤ 1 := by
  rw [num_card]
  apply card_le_one.mpr
  intro x mx y my
  obtain ⟨wx,dx⟩ := mem_filter.mp mx
  obtain ⟨wy,dy⟩ := mem_filter.mp my
  obtain ⟨a,ma,ea,ax⟩ := launch T H.g (H.sw wx) (by omega)
  obtain ⟨b,mb,eb,by'⟩ := launch T H.g (H.sw wy) (by omega)
  have e (v) (m : v ∈ S) (j : G.Adj c v) (z) (w : z ∈ W)
      (d : G.dist v z + 1 = G.dist c z) (t : G.dist c z = 2) :
      num G c (cut G W v c) 2 = 1 := by
    have p : 0 < num G c (cut G W v c) 2 := num_pos.mpr ⟨z,mem_filter.mpr ⟨w,d⟩,t⟩
    have u := (H.child (k:=0) T m j).at_one T
    rw [num_up (W:=W) (Subset.rfl : cut G W v c ⊆ cut G W v c)] at u
    exact le_antisymm u p
  have ab : a = b := by
    apply H.first_test T (F _ ma (by rw [dist_eq_one_iff_adj.mpr ea]; decide)
      (by rw [dist_eq_one_iff_adj.mpr ea]; decide))
      (F _ mb (by rw [dist_eq_one_iff_adj.mpr eb]; decide)
      (by rw [dist_eq_one_iff_adj.mpr eb]; decide)) ea eb
    intro i l h
    obtain rfl : i = 2 := by omega
    exact (e _ ma ea _ wx ax dx).trans (e _ mb eb _ wy by' dy).symm
  subst b
  exact onlyDepth (e _ ma ea _ wx ax dx).le (mem_filter.mpr ⟨wx,ax⟩)
    (mem_filter.mpr ⟨wy,by'⟩) dx dy

lemma upper (T : G.IsTree) (H : Valid G S c 1 W)
    (F : Full G S c 2 W) :
    num G c W 1 ≤ 2 ∧ num G c W 1 ≤ num G c W 2 + 1 ∧ num G c W 2 ≤ num G c W 1 := by
  let K := layer G c 1 W
  let f := fun a => num G c (cut G W a c) 2
  have inj (a) (ma : a ∈ K) (b) (mb : b ∈ K) (eq : f a = f b) : a = b := by
    obtain ⟨w,d⟩ := mem_filter.mp ma
    obtain ⟨v,e⟩ := mem_filter.mp mb
    exact H.first_test T w v (dist_eq_one_iff_adj.mp d) (dist_eq_one_iff_adj.mp e)
      (fun i l h => by obtain rfl : i = 2 := (by omega); exact eq)
  have cap (a) (ma : a ∈ K) : f a ≤ num G c W 2 := by
    unfold f; rw [num_card,num_card]
    exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  have n := bottom T H F
  have l : K.card ≤ num G c W 2 + 1 := by
    rw [← card_image_of_injOn (f:=f) (show Set.InjOn f (↑K : Set V) from
      fun _ i _ j => inj _ i _ j),← card_range (num G c W 2 + 1)]
    apply card_le_card
    intro x h
    obtain ⟨a,m,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.lt_succ_of_le (cap a m))
  have p : num G c W 2 ≤ K.card := by
    by_cases z : num G c W 2 = 0
    · omega
    obtain ⟨x,w,d⟩ := num_pos.mp (Nat.pos_of_ne_zero z)
    obtain ⟨a,m,e,_⟩ := launch T H.g (H.sw w) (by omega)
    have h := dist_eq_one_iff_adj.mpr e
    have s : 0 < K.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨F a m (by omega) (by omega),h⟩⟩
    omega
  rw [num_card (i:=1)]
  change K.card ≤ 2 ∧ _
  exact ⟨by omega,l,p⟩
end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive

def Forward (G : SimpleGraph V) (S : Finset V) (c : V) (U : Finset V) :=
  ∀ x ∈ S, 0 < G.dist c x → ∃ a, G.Adj c a ∧ G.dist a x + 1 = G.dist c x ∧
    num G c (cut G U a c) 2 = 1

structure Choice (G : SimpleGraph V) (S : Finset V) (c : V) (W U : Finset V) : Prop where
  sub : U ⊆ W
  ed : ED G S c U
  ind : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → False
  ht : ∀ x ∈ U, G.dist c x ≤ 2
  val : (num G c W 3 = 0 ∧ num G c U 0 + num G c U 1 + num G c U 2 ≤ 1 ∧
      num G c W 1 = num G c U 0 + 2*num G c U 1 + num G c U 2 ∧
      num G c W 2 = num G c U 1 + num G c U 2) ∨
    (num G c W 3 = 1 ∧ num G c U 2 = 1 ∧ num G c U 0 + num G c U 1 = 1 ∧
      (num G c U 0 = 1 → Forward G S c U))

lemma num_single (d : G.dist c x = j) (i : ℕ) :
    num G c {x} i = if j = i then 1 else 0 := by
  simp [num,Multiset.count_singleton,d,eq_comm]

lemma passiveED (T : G.IsTree) (H : Valid G S c 1 W) (F : Full G S c 2 W)
    (m : num G c W 1 = 2 → ∃ x, U = {x} ∧ x ∈ W ∧ G.dist c x = 1) : ED G S c U := by
  intro x mx y my d rows
  have h := H.ht x mx
  have n := bottom T H F
  have q := (upper T H F).1
  by_cases z : G.dist c x = 0
  · exact (T.connected.dist_eq_zero_iff.mp z).symm.trans
      (T.connected.dist_eq_zero_iff.mp (d.symm.trans z))
  have wx := F x mx (by omega) h
  have wy := F y my (by omega) (by omega)
  by_cases l : G.dist c x = 2
  · exact onlyDepth n wx wy l (d.symm.trans l)
  have dx : G.dist c x = 1 := by omega
  have dy := d.symm.trans dx
  by_cases r : num G c W 1 = 2
  swap
  · exact onlyDepth (by omega : num G c W 1 ≤ 1) wx wy dx dy
  obtain ⟨v,rfl,w,e⟩ := m r
  by_contra ne
  have xv : x ≠ v := by
    rintro rfl
    exact ne (mem_singleton.mp (membership T rows (mem_singleton_self x))).symm
  have yv : y ≠ v := by
    rintro rfl
    exact ne (mem_singleton.mp (membership T rows.symm (mem_singleton_self y)))
  have sub : ({x,y,v} : Finset V) ⊆ layer G c 1 W := insert_subset (mem_filter.mpr ⟨wx,dx⟩)
    (insert_subset (mem_filter.mpr ⟨wy,dy⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨w,e⟩)))
  have u := card_le_card sub
  simp [ne,xv,yv,← num_card,r] at u

lemma passive (T : G.IsTree) (H : Valid G S c 1 W) (F : Full G S c 2 W) (root : c ∈ W) :
    ∃ U, Choice G S c W U := by
  have q : num G c W 3 = 0 := by
    by_contra! n
    obtain ⟨x,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
    have := H.ht _ (H.sw m); omega
  obtain ⟨l,h,f⟩ := upper T H F
  have n := bottom T H F
  by_cases z : num G c W 1 = 0
  · refine ⟨∅,empty_subset _,passiveED T H F (fun _ => by omega),by simp,by simp,.inl ?_⟩
    have : num G c W 2 = 0 := by omega
    have emp (i : ℕ) : num G c ∅ i = 0 := by simp [num]
    simp only [emp]
    omega
  by_cases two : num G c W 1 = 2
  · obtain ⟨x,w,d⟩ := num_pos.mp (Nat.pos_of_ne_zero z)
    refine ⟨{x},singleton_subset_iff.mpr w,passiveED T H F (fun _ => ⟨x,rfl,w,d⟩),
      by simp,by simp [d],.inl ?_⟩
    simp only [num_single d]
    simp
    <;> omega
  by_cases b : num G c W 2 = 0
  · refine ⟨{c},singleton_subset_iff.mpr root,passiveED T H F (fun r => (two r).elim),
      by simp,by simp,.inl ?_⟩
    simp only [num_single (G:=G) (c:=c) SimpleGraph.dist_self]
    simp
    <;> omega
  obtain ⟨x,w,d⟩ := num_pos.mp (Nat.pos_of_ne_zero b)
  refine ⟨{x},singleton_subset_iff.mpr w,passiveED T H F (fun r => (two r).elim),
    by simp,by simp [d],.inl ?_⟩
  simp only [num_single d]
  simp
  <;> omega
end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive
open Four1908
variable {u p t w : V}

lemma twoMarks (m : x ≠ y) (d : G.dist c x = i) (e : G.dist c y = j) (r : ℕ) :
    num G c {x,y} r = (if i = r then 1 else 0) + (if j = r then 1 else 0) := by
  unfold num
  rw [Finset.insert_val_of_notMem (by simpa),Multiset.map_cons,Multiset.count_cons]
  change num G c {y} r + _ = _
  rw [num_single e,d]
  simp [add_comm,eq_comm]

lemma emptySide (B : BudCore G S c W u p t) (T : G.IsTree)
    (e : BudCore.sparse G c W u p = {p}) (a) (m : a ∈ kids G S c c) (n : a ≠ u) :
    ¬0 < cnt G c a 1 W := by
  intro h
  have r := (B.markedOne m).mpr ⟨n,h⟩
  rw [e,mem_singleton] at r
  have := atOne m
  have := atTwo B.first B.second
  subst a
  omega

lemma blankED (B : BudCore G S c W u p t) (T : G.IsTree)
    (e : BudCore.sparse G c W u p = {p})
    (eq : ∀ a ∈ kids G S c c, a ≠ u → a = w)
    (dw : G.dist c w ≤ 1) : ED G S c {p,w} := by
  have dp := atTwo B.first B.second
  have off (v) (m : v ∈ S) (d : G.dist c v = 2) : v ∈ kids G S c u := by
    obtain ⟨a,ma,h⟩ := B.parent T m d
    by_cases z : a = u
    · rwa [← z]
    have q := (B.markedTwo ma h).mpr z
    rw [e,mem_singleton] at q
    have := atOne ma
    subst a
    omega
  intro x mx y my d r
  have h := B.ok.ht x mx
  by_cases marked : x ∈ ({p,w} : Finset V)
  · have m := membership T r marked
    simp only [mem_insert,mem_singleton] at marked m
    rcases marked with rfl|rfl <;> rcases m with rfl|rfl <;> first | rfl | omega
  have ny : y ∉ ({p,w} : Finset V) := fun m => marked (membership T r.symm m)
  simp only [mem_insert,mem_singleton,not_or] at marked ny
  rcases (show G.dist c x = 0 ∨ G.dist c x = 1 ∨ G.dist c x = 2 ∨
      G.dist c x = 3 ∨ G.dist c x = 4 by omega) with l|l|l|l|l
  · exact (T.connected.dist_eq_zero_iff.mp l).symm.trans
      (T.connected.dist_eq_zero_iff.mp (d.symm.trans l))
  · have ex : x = u := Classical.byContradiction fun n => marked.2
      (eq x (Four1908.Data.start mx (dist_eq_one_iff_adj.mp l)) n)
    have ey : y = u := Classical.byContradiction fun n => ny.2
      (eq y (Four1908.Data.start my (dist_eq_one_iff_adj.mp (d.symm.trans l))) n)
    exact ex.trans ey.symm
  · exact B.siblings T B.first (off x mx l) (off y my (d.symm.trans l)) marked.1 ny.1
  · exact (B.last mx l).trans (B.last my (d.symm.trans l)).symm
  exact B.ok.ed _ mx _ my d ((B.onlyFour T mx l).trans (B.onlyFour T my (d.symm.trans l)).symm)

lemma sparseMarkers (T : G.IsTree) (B : BudCore G S c W u p t)
    (m : w ∈ BudCore.sparse G c W u p) (n : w ≠ p) :
    BudCore.sparse G c W u p = {p,w} := by
  have claim (v) (l : v ∈ BudCore.sparse G c W u p) (ne : v ≠ p) :
      v ∈ kids G S c c ∧ v ≠ u ∧ 0 < cnt G c v 1 W := by
    obtain ⟨s,h⟩ := mem_filter.mp l
    obtain ⟨d,q⟩ := h.resolve_left ne
    exact ⟨Four1908.Data.start (B.ok.sw s) (dist_eq_one_iff_adj.mp d),q⟩
  obtain ⟨mw,nw,h⟩ := claim _ m n
  apply Subset.antisymm _ (insert_subset B.hasP (singleton_subset_iff.mpr m))
  intro v l
  by_cases vp : v = p
  · simp [vp]
  obtain ⟨mv,nv,g⟩ := claim _ l vp
  exact mem_insert_of_mem (mem_singleton.mpr (B.sameChild T mv mw nv nw ⟨fun _ => h,fun _ => g⟩))
end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive
open Four1908
variable {u p t w : V}

lemma makeTwo (B : BudCore G S c W u p t) (one : num G c W 3 = 1)
    (mw : w ∈ W) (d : G.dist c w ≤ 1)
    (f : G.dist c w = 0 → Forward G S c {p,w})
    (ne : ¬G.Adj w p) (ed : ED G S c {p,w}) :
    Choice G S c W {p,w} := by
  have dp := atTwo B.first B.second
  have wp := B.fill p (kid B.second).1 (by omega) (by omega)
  have nd : p ≠ w := by rintro rfl; omega
  refine ⟨insert_subset wp (singleton_subset_iff.mpr mw),ed,?_,?_,.inr ⟨one,?_,?_,?_⟩⟩
  · simp [ne,show ¬G.Adj p w from fun q => ne q.symm]
  · simp [dp,d.trans (by decide : 1 ≤ 2)]
  · rw [twoMarks nd dp rfl]
    simp [show G.dist c w ≠ 2 by omega]
  · rcases (show G.dist c w = 0 ∨ G.dist c w = 1 by omega) with h|h <;>
      simp [twoMarks nd dp h]
  intro h
  apply f
  by_contra n
  simp [twoMarks nd dp (show G.dist c w = 1 by omega)] at h

lemma active (T : G.IsTree) (H : Valid G S c 2 W) (F : Full G S c 3 W)
    (root : c ∈ W) (one : num G c W 3 = 1) : ∃ U, Choice G S c W U := by
  have J : Valid G S c 3 W := ⟨H.g,fun v m => (H.ht v m).trans (by decide),H.sw,H.ed⟩
  have zero : num G c W 4 = 0 := by
    by_contra! n
    obtain ⟨x,m,h⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
    have := H.ht _ (H.sw m); omega
  obtain ⟨u,p,t,B⟩ := BudCore.make T J F zero one
  have dp := atTwo B.first B.second
  have du := atOne B.first
  have adj (w) (e : w ∈ kids G S c c) (n : w ≠ u) : ¬G.Adj w p := by
    intro f
    have := atOne e
    exact n (unique_adj_dist_lt T f.symm (kid B.second).2.1.symm (r:=c) (by omega) (by omega))
  by_cases side : ∃ w ∈ BudCore.sparse G c W u p, w ≠ p
  · obtain ⟨w,m,n⟩ := side
    have r := sparseMarkers T B m n
    obtain ⟨mw,h⟩ := mem_filter.mp m
    obtain ⟨d,f,_⟩ := h.resolve_left n
    exact ⟨_,makeTwo B one mw d.le (fun _ => by omega)
      (adj w (Four1908.Data.start (H.sw mw) (dist_eq_one_iff_adj.mp d)) f) (r ▸ B.validSparse T)⟩
  have e : BudCore.sparse G c W u p = {p} :=
    Subset.antisymm (fun v m => mem_singleton.mpr (Classical.byContradiction
      fun n => side ⟨v,m,n⟩)) (singleton_subset_iff.mpr B.hasP)
  by_cases off : ∃ w ∈ kids G S c c, w ≠ u
  · obtain ⟨w,m,n⟩ := off
    have d := atOne m
    have mw := F w (kid m).1 (by omega) (by omega)
    have uniq (a) (l : a ∈ kids G S c c) (ne : a ≠ u) : a = w :=
      B.sameChild T l m ne n (iff_of_false (emptySide B T e _ l ne) (emptySide B T e _ m n))
    exact ⟨_,makeTwo B one mw d.le (fun _ => by omega) (adj w m n) (blankED B T e uniq d.le)⟩
  push Not at off
  refine ⟨_,makeTwo B one root (by simp) ?_ (fun a => by
    have := dist_eq_one_iff_adj.mpr a; omega)
    (blankED B T e (fun a m n => (n (off a m)).elim) (by simp))⟩
  intro _ x m d
  obtain ⟨a,ma,ea,da⟩ := launch T H.g m d
  obtain rfl := off a (Four1908.Data.start ma ea)
  refine ⟨a,ea,da,?_⟩
  have ca : cut G {p,c} a c = {p} := by
    ext v
    have := (mem_filter.mp B.second).2.1
    simp only [cut,mem_filter,mem_insert,mem_singleton]
    refine ⟨?_,fun h => ⟨.inl h,by subst v; omega⟩⟩
    rintro ⟨h|rfl,l⟩
    · exact h
    simp at l
  rw [ca,num_single dp]
  decide

end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive

lemma forwardOne (T : G.IsTree) (e : G.Adj c a) (mx : x ∈ cut G S a c)
    (nx : x ≠ a) (f : Forward G (cut G S a c) a (cut G U a c)) :
    part G U c x 1 1 = 1 := by
  have p : 0 < G.dist a x := Nat.pos_of_ne_zero fun d => nx (T.connected.dist_eq_zero_iff.mp d).symm
  obtain ⟨v,ev,d,h⟩ := f x mx p
  rw [part_step T e (mem_filter.mp mx).2 _ 0,part_zero T ev d]
  exact h

lemma edgeBound (T : G.IsTree) (e : G.Adj c a) (mx : x ∈ cut G S a c) :
    part G U c x 1 1 ≤ num G a (cut G U a c) 2 := by
  rw [num_up (W:=U) (Subset.rfl : cut G U a c ⊆ cut G U a c)]
  exact next_le T e (mem_filter.mp mx).2 1

lemma edgeCompare (T : G.IsTree) (ea : G.Adj c a) (eb : G.Adj c b)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (eq : G.dist c x = G.dist c y) (rows : U.val.map (G.dist x) = U.val.map (G.dist y))
    (ht : ∀ v ∈ U, G.dist c v ≤ 3) :
    num G a (cut G U a c) 0 + part G U c x 1 1 =
    num G b (cut G U b c) 0 + part G U c y 1 1 := by
  have r := two_levels (i:=1) T eq rows (fun v m => (ht v m).trans (by decide))
  rw [part_zero T ea (mem_filter.mp mx).2,part_zero T eb (mem_filter.mp my).2] at r
  rw [num_up (W:=U) (Subset.rfl : cut G U a c ⊆ cut G U a c),
      num_up (W:=U) (Subset.rfl : cut G U b c ⊆ cut G U b c)]
  exact r

lemma edgeApart (T : G.IsTree) (ea : G.Adj c a) (eb : G.Adj c b)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (eq : G.dist c x = G.dist c y) (rows : U.val.map (G.dist x) = U.val.map (G.dist y))
    (ht : ∀ v ∈ U, G.dist c v ≤ 3)
    (ax : num G a (cut G U a c) 2 = 1) (ap : num G a (cut G U a c) 0 + num G a (cut G U a c) 1 = 1)
    (f : num G a (cut G U a c) 0 = 1 → Forward G (cut G S a c) a (cut G U a c))
    (lo : num G b (cut G U b c) 0 + num G b (cut G U b c) 1 + num G b (cut G U b c) 2 ≤ 1)
    (p : num G a (cut G U a c) 1 = num G b (cut G U b c) 1)
    (q : num G a (cut G U a c) 2 = num G b (cut G U b c) 2) : False := by
  have h := edgeCompare T ea eb mx my eq rows ht
  by_cases n : x = a
  · subst x
    have d := (mem_filter.mp my).2
    have := dist_eq_one_iff_adj.mpr ea
    have e : y = b := (T.connected.dist_eq_zero_iff.mp (show G.dist b y = 0 by omega)).symm
    subst y
    rw [part_end T ea _ 0,part_end T eb _ 0] at h
    omega
  have := forwardOne T ea mx n (f (by omega))
  have := edgeBound (U:=U) T eb my
  omega
end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive

lemma edgeID (T : G.IsTree) (H : Valid G S c 3 W) (F : Full G S c 4 W)
    (one : num G c W 4 = 1)
    (ma : a ∈ S) (ea : G.Adj c a) (mb : b ∈ S) (eb : G.Adj c b)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (eq : G.dist c x = G.dist c y) (rows : U.val.map (G.dist x) = U.val.map (G.dist y))
    (ht : ∀ v ∈ U, G.dist c v ≤ 3)
    (L : Choice G (cut G S a c) a (cut G W a c) (cut G U a c))
    (R : Choice G (cut G S b c) b (cut G W b c) (cut G U b c)) : a = b := by
  have comp := descentBin (k:=2) T ea eb (mem_filter.mp mx).2 (mem_filter.mp my).2 ht eq rows
  have d (i : ℕ) (l : 1 ≤ i) : num G a (cut G U a c) i = num G b (cut G U b c) i := by
    rw [num_up (W:=U) (Subset.rfl : cut G U a c ⊆ cut G U a c),
        num_up (W:=U) (Subset.rfl : cut G U b c ⊆ cut G U b c)]
    exact comp _ (by omega)
  have p := d 1 le_rfl
  have q := d 2 (by decide)
  rcases L.val with ⟨al,ai,ad,ab⟩|⟨al,ax,ap,af⟩ <;>
    rcases R.val with ⟨bl,bi,bd,bb⟩|⟨bl,bx,bp,bf⟩
  · have h := edgeCompare T ea eb mx my eq rows ht
    have boundA := edgeBound (U:=U) T ea mx
    have boundB := edgeBound (U:=U) T eb my
    have f (i : ℕ) (l : 1 ≤ i) (t : i ≤ 3) :
        num G a (cut G W a c) i = num G b (cut G W b c) i := by
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl <;> omega
    have aw := child_root F ma ea
    have bw := child_root F mb eb
    apply H.first_test T (mem_filter.mp aw).1 (mem_filter.mp bw).1 ea eb
    intro i l t
    have r := f (i-1) (by omega) (by omega)
    rw [num_up (W:=W) (Subset.rfl : cut G W a c ⊆ cut G W a c),
        num_up (W:=W) (Subset.rfl : cut G W b c ⊆ cut G W b c),Nat.sub_add_cancel (by omega)] at r
    exact r
  · exact (edgeApart T eb ea my mx eq.symm rows.symm ht bx bp bf ai p.symm q.symm).elim
  · exact (edgeApart T ea eb mx my eq rows ht ax ap af bi p q).elim
  obtain ⟨v,_,_,only⟩ := H.onlyTip (k:=2) T one
  exact (only a ⟨ma,ea,by rw [← num_top_child]; exact (show 0 < num G a (cut G W a c) 3 by omega)⟩).trans
    (only b ⟨mb,eb,by rw [← num_top_child]; exact (show 0 < num G b (cut G W b c) 3 by omega)⟩).symm
end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive

lemma innerChoice (T : G.IsTree) (H : Valid G S c 3 W) (F : Full G S c 4 W)
    (one : num G c W 4 = 1) (ma : a ∈ S) (e : G.Adj c a) :
    ∃ U, Choice G (cut G S a c) a (cut G W a c) U := by
  have R := H.child (k:=2) T ma e
  have f := F.child (k:=3) (b:=a)
  have root := child_root (k:=3) F ma e
  have n := split_num (W:=W) T e 4
  rw [← num_up (i:=3) (W:=W) (Subset.rfl : cut G W a c ⊆ cut G W a c)] at n
  by_cases l : num G a (cut G W a c) 3 = 1
  · exact active T R f root l
  have r : Valid G (cut G S a c) a 1 (cut G W a c) := by
    refine ⟨R.g,?_,R.sw,R.ed⟩
    intro x m
    have := R.ht x m
    by_contra! h
    have p : 0 < num G a (cut G W a c) 3 := num_pos.mpr
      ⟨x,f x m (by omega) (by omega),by omega⟩
    omega
  exact passive T r (fun x m p h => f x m p (by omega)) root

lemma sparseFive (T : G.IsTree) (H : Valid G S c 3 W) (F : Full G S c 4 W)
    (one : num G c W 4 = 1) :
    ∃ U ⊆ W, ED G S c U ∧ c ∉ U ∧ (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → False) ∧
      (∀ x ∈ U, G.dist c x ≤ 3) := by
  classical
  have pick (a : V) : ∃ U, a ∈ S → G.Adj c a → Choice G (cut G S a c) a (cut G W a c) U := by
    by_cases p : a ∈ S ∧ G.Adj c a
    · obtain ⟨u,J⟩ := innerChoice T H F one p.1 p.2
      exact ⟨u,fun _ _ => J⟩
    exact ⟨∅,fun m e => (p ⟨m,e⟩).elim⟩
  choose f hf using pick
  let U := W.filter fun v => ∃ a ∈ S, G.Adj c a ∧ v ∈ f a
  have live (x) (m : x ∈ U) :
      ∃ a ∈ S, G.Adj c a ∧ G.dist a x + 1 = G.dist c x := by
    obtain ⟨_,a,s,e,h⟩ := mem_filter.mp m
    exact ⟨a,s,e,(mem_filter.mp ((hf a s e).sub h)).2⟩
  have ch (a) (s : a ∈ S) (e : G.Adj c a) :
      Choice G (cut G S a c) a (cut G W a c) (cut G U a c) := by
    have q : cut G U a c = f a := by
      ext x
      constructor
      · intro m
        obtain ⟨w,d⟩ := mem_filter.mp m
        obtain ⟨_,b,t,g,h⟩ := mem_filter.mp w
        by_cases eq : a = b
        · rwa [eq]
        have := other_branch_in_side T e g eq (mem_filter.mp ((hf b t g).sub h)).2
        omega
      intro m
      obtain ⟨w,d⟩ := mem_filter.mp ((hf a s e).sub m)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨w,a,s,e,m⟩,d⟩
    rw [q]
    exact hf a s e
  have ht (x) (m : x ∈ U) : G.dist c x ≤ 3 := by
    obtain ⟨a,s,e,d⟩ := live x m
    have := (ch a s e).ht x (mem_filter.mpr ⟨m,d⟩)
    omega
  refine ⟨U,filter_subset _ _,?_,?_,?_,ht⟩
  · intro x sx y sy d rows
    by_cases n : G.dist c x = 0
    · exact (T.connected.dist_eq_zero_iff.mp n).symm.trans (T.connected.dist_eq_zero_iff.mp (d.symm.trans n))
    obtain ⟨a,ma,ea,dx⟩ := launch T H.g sx (by omega)
    obtain ⟨b,mb,eb,dy⟩ := launch T H.g sy (by omega)
    obtain rfl := edgeID T H F one ma ea mb eb (mem_filter.mpr ⟨sx,dx⟩)
      (mem_filter.mpr ⟨sy,dy⟩) d rows ht (ch a ma ea) (ch b mb eb)
    have eq : G.dist a x = G.dist a y := by omega
    apply (ch a ma ea).ed x (mem_filter.mpr ⟨sx,dx⟩) y (mem_filter.mpr ⟨sy,dy⟩) eq
    rw [descentSplit T ea U,Multiset.map_add,Multiset.map_add,
      eq_far T ea.symm dx dy eq (W:=U.filter fun v => G.dist c v + 1 = G.dist a v) (fun _ m => (mem_filter.mp m).2)] at rows
    exact add_left_cancel rows
  · intro m
    obtain ⟨a,_,_,d⟩ := live c m
    simp at d
  intro x mx y my adj
  obtain ⟨a,s,e,dx⟩ := live x mx
  obtain ⟨b,t,g,dy⟩ := live y my
  by_cases n : a = b
  · subst b
    exact (ch a s e).ind x (mem_filter.mpr ⟨mx,dx⟩) y (mem_filter.mpr ⟨my,dy⟩) adj
  have := across T e.symm dx (other_branch_in_side T e g n dy)
  have := dist_eq_one_iff_adj.mpr adj
  omega

end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive
lemma cross (T : G.IsTree) (H : Valid G S c (k+1) W) (F : Full G S c (k+1) W)
    (ea : G.Adj c a) (eb : G.Adj c b) (ne : a ≠ b)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c)
    (no : (label G c (k+1) W a).2 = 0)
    (blank : b ∉ U) (ind : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → False)
    (eq : G.dist c x = G.dist c y)
    (rows : (splice G c b W U).val.map (G.dist x) =
      (splice G c b W U).val.map (G.dist y)) : False := by
  have small := stops T H F ea mx no
  obtain ⟨sx,dx⟩ := mem_filter.mp mx
  obtain ⟨sy,dy⟩ := mem_filter.mp my
  have mark : x ∈ splice G c b W U := mem_union.mpr (.inl (mem_filter.mpr
    ⟨F x sx (by omega) (by omega),other_branch_in_side T eb ea ne.symm dx⟩))
  have uy : y ∈ U := (mem_union.mp (membership T rows mark)).resolve_left
    (fun m => by have := (mem_filter.mp m).2; omega)
  have nz : G.dist b y ≠ 0 := fun d => blank ((T.connected.dist_eq_zero_iff.mp d).symm ▸ uy)
  obtain ⟨p,e,h⟩ := exists_adj_dist_eq_pred T (show G.dist c x = (G.dist c x-1)+1 by omega)
  have g := dist_eq_one_iff_adj.mpr e
  have sp := H.g.2 _ sx p (by omega)
  have dp : G.dist a p + 1 = G.dist c p := by
    rcases dirs T ea p with l|l
    · have := across T ea l dx; omega
    exact l
  have wp : p ∈ splice G c b W U := mem_union.mpr (.inl (mem_filter.mpr
    ⟨F p sp (by omega) (by omega),other_branch_in_side T eb ea ne.symm dp⟩))
  obtain ⟨v,mv,f⟩ := seesMark rows wp e.symm
  rcases mem_union.mp mv with l|l
  · have := across T eb (mem_filter.mp l).2 dy
    have := dist_eq_one_iff_adj.mpr f.symm
    omega
  exact ind y uy v l f

lemma deplete (T : G.IsTree) (H : Valid G S c k W) (F : Full G S c k W)
    (lo : 1 ≤ k) (hi : k ≤ 4) (p : 0 < num G c W k) (no : num G c W (k+1) = 0) :
    ∃ U, Lower G S c k W U 1 := by
  obtain ⟨x,m,d⟩ := num_pos.mp p
  obtain ⟨a,ma,e,da⟩ := launch T H.g (H.sw m) (by omega)
  have na : (label G c k W a).1 = 0 := by
    rw [split_num T e] at no
    change _ + (label G c k W a).1 = 0 at no
    omega
  have side : HasSide G S c k W := ⟨a,ma,e,na,num_pos.mpr ⟨x,mem_filter.mpr ⟨m,da⟩,d⟩⟩
  by_cases t : k = 4
  · subst t
    obtain ⟨_,_,_,_,_,D⟩ := H.depleteFour T F side
    exact ⟨_,D⟩
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨_,_,_,_,_,D⟩ := H.deplete T F (by omega) side
    exact ⟨_,D⟩

lemma sparseOne (T : G.IsTree) (H : Valid G S c k W) (F : Full G S c k W)
    (lo : 3 ≤ k) (hi : k ≤ 4) (one : num G c W k = 1)
    (bound : ∀ x ∈ S, G.dist c x ≤ k) :
    ∃ U, Lower G S c k W U 1 ∧ c ∉ U ∧ (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → False) := by
  rcases (show k = 3 ∨ k = 4 by omega) with rfl|rfl
  · have no : num G c W 4 = 0 := by
      by_contra! n
      obtain ⟨x,m,h⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
      have := bound x (H.sw m)
      omega
    obtain ⟨u,z,t,B⟩ := BudCore.make T H F no one
    refine ⟨_,B.sparseLower T one,?_,fun _ s _ r f => B.independent T s r f⟩
    intro s
    have := Four1908.atTwo B.first B.second
    rcases (mem_filter.mp s).2 with h|h
    · rw [← h,dist_self] at this; omega
    simp at h
  have J : Valid G S c 3 W := ⟨H.g,bound,H.sw,H.ed⟩
  obtain ⟨U,sub,ed,n,ind,h⟩ := sparseFive T J F one
  have zero : num G c U 4 = 0 := by
    by_contra! b
    obtain ⟨x,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero b)
    have := h x m
    omega
  exact ⟨_,⟨sub,ed,fun x m d => by have := bound _ (H.sw m); omega,by omega⟩,n,ind⟩
end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive
lemma dropAtCore (T : G.IsTree) (H : Valid G S c k W) (F : Full G S c (k+1) W)
    (lo : 1 ≤ k) (hi : k ≤ 4) (L : Live G S c k W b)
    (mn : ∀ v, Live G S c k W v → (label G c k W b).1 ≤ (label G c k W v).1) :
    ∃ U, Lower G (cut G S b c) b k (cut G W b c) U 1 ∧
      Lower G S c (k+1) W (splice G c b W U) 1 := by
  have J : Valid G S c (k+1) W := ⟨H.g,fun v m => (H.ht v m).trans (Nat.le_succ _),H.sw,H.ed⟩
  have j := J.child T L.1 L.2.1
  have bound (x) (m : x ∈ cut G S b c) : G.dist b x ≤ k := by
    obtain ⟨s,d⟩ := mem_filter.mp m
    have := H.ht x s
    omega
  have p : 0 < num G b (cut G W b c) k := by rw [num_low_child]; exact L.2.2
  have no : num G b (cut G W b c) (k+1) = 0 := by
    by_contra! n
    obtain ⟨x,m,d⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
    have := bound x (j.sw m)
    omega
  have least (a) (m : a ∈ S) (e : G.Adj c a) (h : 0 < (label G c (k+1) W a).2) :
      (label G c (k+1) W b).2 ≤ (label G c (k+1) W a).2 := mn a ⟨m,e,h⟩
  by_cases small : k ≤ 2
  · obtain ⟨U,D⟩ := deplete T j F.child lo hi p no
    have E := eraseHead D lo
    exact ⟨_,E,lowerInactive T J F small L.2.1 ((num_top_child _).symm.trans no)
      (fun a m e _ h => least a m e h) E (notMem_erase _ _)⟩
  have zero (a) (m : a ∈ S) (e : G.Adj c a)
      (hb : (label G c (k+1) W a).2 + 1 = (label G c (k+1) W b).2) :
      (label G c (k+1) W a).2 = 0 := by
    by_contra! f
    have := least a m e (Nat.pos_of_ne_zero f)
    omega
  by_cases one : num G b (cut G W b c) k = 1
  · obtain ⟨U,D,n,ind⟩ := sparseOne T j F.child (by omega) hi one bound
    refine ⟨_,D,D.liftTests T J L.2.1 ?_⟩
    intro a m e ne _ hb _ _ x mx y my dep rows
    exact cross T J F e L.2.1 ne mx my (zero a m e hb) n ind dep rows
  obtain ⟨U,D⟩ := deplete T j F.child lo hi p no
  refine ⟨_,D,D.lift T J L.2.1 ?_⟩
  intro a m e _ _ hb _ _
  have := zero a m e hb
  apply one
  rw [num_low_child]
  exact hb.symm.trans (by rw [this])

lemma dropAt (T : G.IsTree) (H : Valid G S c k W) (F : Full G S c (k+1) W)
    (lo : 1 ≤ k) (hi : k ≤ 4) (L : Live G S c k W b)
    (mn : ∀ v, Live G S c k W v → (label G c k W b).1 ≤ (label G c k W v).1) :
    ∃ U, U ⊆ cut G W b c ∧ ED G S c (splice G c b W U) ∧
      num G b U k + 1 = num G b (cut G W b c) k := by
  obtain ⟨U,D,E⟩ := dropAtCore T H F lo hi L mn
  exact ⟨_,D.sub,E.ed,D.cost⟩

end ThinFive
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
variable {m : ℕ}

noncomputable def peaks (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (m : ℕ) := by
  classical
  exact S.filter (fun x => x = c ∨ ∃ b ∈ S, G.Adj c b ∧
    G.dist b x + 1 = G.dist c x ∧ m < (label G c k W b).1)

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def TipEdit (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop :=
  ∃ U, U ⊆ W ∧ ED G S c U ∧ num G c U (k+1) + 1 = num G c W (k+1)

lemma tipBlocked (T : G.IsTree) (H : Valid G S c (k+1) W) (e : G.Adj c b)
    (su : U ⊆ cut G W b c) (edu : ED G (cut G S b c) b U)
    (drop : num G b U (k+1) + 1 = num G b (cut G W b c) (k+1))
    (bad : ¬ ED G S c (splice G c b W U)) :
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
      (label G c (k+1) W a).1 + 1 = (label G c (k+1) W b).1 ∧
      ∃ x ∈ cut G S a c, ∃ y ∈ cut G S b c, G.dist c x = G.dist c y ∧
        (splice G c b W U).val.map (G.dist x) = (splice G c b W U).val.map (G.dist y) := by
  obtain ⟨a,m,f,n,⟨x,mx,y,my,d,rows⟩,_⟩ := insertBlocked T e H.g
    (filter_subset_filter _ H.sw) (su.trans (filter_subset_filter _ H.sw))
    (H.outside T e) edu bad
  refine ⟨a,m,f,n,?_,x,mx,y,my,d,rows⟩
  have g := descentBin (W:=splice G c b W U) T f e (mem_filter.mp mx).2 (mem_filter.mp my).2
    (fun _ w => H.ht _ (H.sw (splice_sub su w))) d rows (k+1+1) (by omega)
  change num G c (cut G (splice G c b W U) a c) (k+1+1) =
    num G c (cut G (splice G c b W U) b c) (k+1+1) at g
  rw [splice_other T e f n su,splice_at su,← num_up su] at g
  rw [num_top_child] at drop
  exact (congrArg (· + 1) g).trans drop

lemma tipSplice (T : G.IsTree) (e : G.Adj c b)
    (su : U ⊆ cut G W b c) (ed : ED G S c (splice G c b W U))
    (drop : num G b U (k+1) + 1 = num G b (cut G W b c) (k+1)) :
    TipEdit G S c (k+1) W := by
  refine ⟨_,splice_sub su,ed,?_⟩
  have r : cut G (splice G c b W U) c b = cut G W c b := by
    ext v
    simp only [cut,splice,mem_filter,mem_union]
    exact ⟨fun h => ⟨h.1.elim And.left (fun m => (mem_filter.mp (su m)).1),h.2⟩,
      fun h => ⟨.inl h,h.2⟩⟩
  rw [split_num (W:=splice G c b W U) T e,split_num (W:=W) T e,r,splice_at su,
    ← num_up su,← num_up (W:=W) (b:=b) (c:=c) Subset.rfl,← drop]
  omega

lemma cutAway (T : G.IsTree) (ea : G.Adj c a) (eb : G.Adj c b) (ab : a ≠ b) :
    cut G (cut G W c a) b c = cut G W b c := by
  ext v
  simp only [cut,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,other_branch_in_side T ea eb ab h.2⟩,h.2⟩⟩

lemma outerED (T : G.IsTree) (ea : G.Adj c a) (D : ED G (cut G S c a) c (cut G R c a))
    (mx : x ∈ S) (my : y ∈ S) (dx : G.dist c x + 1 = G.dist a x)
    (dy : G.dist c y + 1 = G.dist a y) (d : G.dist c x = G.dist c y)
    (rows : R.val.map (G.dist x) = R.val.map (G.dist y)) : x = y := by
  apply D x (mem_filter.mpr ⟨mx,dx⟩) y (mem_filter.mpr ⟨my,dy⟩) d
  rw [descentSplit T ea R,Multiset.map_add,Multiset.map_add,
    eq_far T ea dx dy d (W:=R.filter fun v => G.dist a v + 1 = G.dist c v)
      (fun _ m => (mem_filter.mp m).2)] at rows
  exact add_right_cancel rows

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def DropsAt (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (b : V), Valid G S c k W →
    Full G S c (k+1) W → 1 ≤ k → k ≤ 4 → Live G S c k W b →
    (∀ v, Live G S c k W v → (label G c k W b).1 ≤ (label G c k W v).1) →
    ∃ U, U ⊆ cut G W b c ∧ ED G S c (splice G c b W U) ∧
      num G b U k + 1 = num G b (cut G W b c) k

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def PopMoves (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  TipEdit G S c k W ∨ (∃ U, Lower G S c k W U 1) ∧ ∃ U, Lower G S c k W U 2

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive

def Clear (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∀ a ∈ S, G.Adj c a → (label G c k W a).1 = 0 → cut G S a c ⊆ cut G W a c

end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive
structure Tight (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop where
  valid : Valid G S c k W
  big : 3 ≤ num G c W (k+1)
  few : (score G S c (k+2) W).card ≤ 2
  lock : Locked G S c k W
  pin : PinTop G S c k W

structure Smallest (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V)
    (a : V) : Prop where
  l : Live G S c k W a
  min : ∀ v, Live G S c k W v → (label G c k W a).1 ≤ (label G c k W v).1
  low : ∀ v, Live G S c k W v → (label G c k W v).1 = (label G c k W a).1 →
    (label G c k W a).2 ≤ (label G c k W v).2

end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinFive

lemma drops (T : G.IsTree) : DropsAt G := fun _ _ _ _ _ => dropAt T

end ThinFive
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace EqualSix

def FourBelow (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (c : V) (W : Finset V), Good G S c 4 W → PinTop G S c 4 W →
    2 ≤ num G c W 5 →
    (∀ U R, Lower G S c 4 W U 1 → Lower G S c 4 W R 2 → False) →
    4 ≤ (score G S c 6 W).card

def Next (G : SimpleGraph V) (S : Finset V) (c : V) (W U : Finset V) :=
  ∀ R ⊆ S, ED G S c R → Tips G S c 4 W R → num G c R 4 ≠ num G c W 4 →
    num G c U 4 ≤ num G c R 4

end EqualSix
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def ChoiceC (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop :=
  ∃ z ∈ S, G.dist c z = 1 ∧ ED G S c (insert z W) ∧ ED G S c (W.erase z)

def StemD (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop :=
  SoleLive G S c 3 W ∧
    ∀ d, Live G S c 3 W d → ChoiceC G (cut G S d c) d (cut G W d c)

def StemSix (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop :=
  FixedB G S c 4 W ∧ SoleLive G S c 4 W ∧
    ∀ e, Live G S c 4 W e → StemD G (cut G S e c) e (cut G W e c)

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace LightSix
structure Duo (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop where
  valid : Valid G S c k W
  two : num G c W (k+1) = 2
  ward : Ward G S c k W
  fixed : FixedB G S c k W

structure Divide (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V)
    (a b : V) : Prop extends Duo G S c k W where
  la : Live G S c k W a
  lb : Live G S c k W b
  ne : b ≠ a
  off : (label G c k W a).2 + 1 = (label G c k W b).2
  miss : ∃ z ∈ cut G S a c, G.dist c z = k ∧ z ∉ W ∧
    ∃ x ∈ cut G W a c, G.Adj z x ∧ G.dist c x = k+1

end LightSix
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace EqualSix

def StemLaw (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (c : V) (W : Finset V) (a : V), Shortage G S c 5 W →
    Live G S c 5 W a → Uniform G S c 5 W a → (label G c 5 W a).1 = 2 →
    (∀ v, Live G S c 5 W v → StemSix G (cut G S v c) v (cut G W v c)) → False

end EqualSix
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def DropsFull (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (c : V) (W : Finset V), Valid G S c 4 W →
    Full G S c 5 W → 0 < num G c W 5 → TipEdit G S c 4 W

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

lemma everyBlank (T : G.IsTree) (hk : 2 ≤ k) (H : Good G S c k W)
    (mb : b ∈ S) (eb : G.Adj c b) :
    ∃ v ∈ paidAll G S c k W b, G.dist c v = 1 := by
  let A := zone G S c k W (label G c k W b)
  have J : Good G A c k (W ∩ A) := optimal_zone T H
  obtain ⟨R,sub,⟨u,mu,eu,nu⟩,keep,ed⟩ := firstBlank T J.1 J.2.2.1 J.2.2.2.1
    ⟨b,in_class T eb mb,eb⟩
  have le := J.2.2.2.2 R (sub.trans J.2.2.1) ed (fun x h =>
    ⟨fun m => sub m,fun m => keep x m (by omega)⟩)
  have rw := eq_of_subset_of_card_le sub le
  subst R
  have d := dist_eq_one_iff_adj.mpr eu
  exact ⟨u,paid_charge (credit_paid (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mu,nu⟩,by omega⟩)),d⟩

lemma fullTip (T : G.IsTree) (can : DropsAt G) (H : Valid G S c (k+1) W)
    (hi : k+1 ≤ 4) (F : Full G S c (k+1+1) W) (p : 0 < num G c W (k+1+1)) :
    TipEdit G S c (k+1) W := by
  classical
  obtain ⟨x,L,_⟩ := H.leastLive T p
  let M := S.filter (Live G S c (k+1) W)
  obtain ⟨b,m,mn⟩ := exists_min_image M (fun v => (label G c (k+1) W v).1)
    ⟨x,mem_filter.mpr ⟨L.1,L⟩⟩
  have l := (mem_filter.mp m).2
  obtain ⟨U,su,ed,u⟩ := can _ _ _ _ _ H F (by omega) hi l
    (fun v n => mn _ (mem_filter.mpr ⟨n.1,n⟩))
  exact tipSplice T l.2.1 su ed u

omit [DecidableEq V] in
lemma PinTop.noPop (P : PinTop G S c k W) (H : Valid G S c k W)
    (big : 2 ≤ num G c W (k+1)) : ¬TipEdit G S c k W := by
  rintro ⟨R,sr,ed,u⟩
  exact P R (sr.trans H.sw) ed (by omega) (by omega)

lemma PinTop.mustPay (T : G.IsTree) (can : DropsAt G) (H : Valid G S c (k+2) W)
    (P : PinTop G S c (k+2) W) (hi : k+1 ≤ 4) (big : 2 ≤ num G c W (k+2+1))
    (L : Live G S c (k+2) W a)
    (gap : ∀ v ∈ S, G.Adj c v → (label G c (k+2) W v).1 + 1 ≠ (label G c (k+2) W a).1) :
    1 ≤ (band G S c (k+2+1) W 2 a).card := by
  have J := H.child T L.1 L.2.1
  by_contra! n
  have F : Full G (cut G S a c) a (k+1+1) (cut G W a c) := by
    intro v mv p d
    by_contra no
    have h : 0 < (band G S c (k+2+1) W 2 a).card :=
      card_pos.mpr ⟨v,score_band (k:=k+1)
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mv,no⟩,by omega⟩)⟩
    omega
  obtain ⟨U,su,ed,u⟩ := fullTip T can J hi F (by rw [num_top_child]; exact L.2.2)
  apply P.noPop H big
  refine tipSplice T L.2.1 su ?_ u
  by_contra bad
  obtain ⟨v,m,e,_,t,_⟩ := tipBlocked T H L.2.1 su ed u bad
  exact gap v m e t

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

lemma PinTop.bill (T : G.IsTree) (can : DropsAt G) (H : Good G S c (k+2) W)
    (P : PinTop G S c (k+2) W) (hi : k+1 ≤ 4) (big : 2 ≤ num G c W (k+2+1))
    (L : Live G S c (k+2) W a)
    (gap : ∀ v ∈ S, G.Adj c v → (label G c (k+2) W v).1 + 1 ≠ (label G c (k+2) W a).1) :
    1 + (members G S c (k+2) W a).card ≤ (paidAll G S c (k+2) W a).card := by
  have t := bill_count T H (by omega) L 1 (fun v m => by
    obtain ⟨l,e⟩ := (mem_members L).mp m
    exact P.mustPay T can (valid_good H) hi big l (fun x mx ex => by rw [e]; exact gap x mx ex))
  rwa [Nat.mul_one] at t

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

structure Tone (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W U : Finset V) : Prop where
  sub : U ⊆ S
  ed : ED G S c U
  keep : ∀ v, k ≤ G.dist c v → (v ∈ U ↔ v ∈ W)

omit [DecidableEq V] in
lemma Tone.tip (D : Tone G S c k W U) : Tips G S c k W U :=
  fun v _ h => D.keep v (by omega)

lemma Tone.put (D : Tone G S c k W U) (h : 0 < k) (m : c ∈ S) :
    Tone G S c k W (insert c U) := by
  refine ⟨insert_subset m D.sub,?_,?_⟩
  · by_cases l : c ∈ U
    · rw [insert_eq_of_mem l]; exact D.ed
    intro x mx y my d rows
    have f : (insert c U : Finset V).val = c ::ₘ U.val := by
      exact congrArg Finset.val (cons_eq_insert c U l).symm
    rw [f,Multiset.map_cons,Multiset.map_cons,SimpleGraph.dist_comm (u:=x) (v:=c),
      SimpleGraph.dist_comm (u:=y) (v:=c),d] at rows
    exact D.ed x mx y my d ((Multiset.cons_inj_right _).mp rows)
  intro v l
  have n : v ≠ c := by rintro rfl; simp at l; omega
  simp [n,D.keep v l]

lemma Tone.erase (D : Tone G S c k W U) (h : 0 < k) :
    Tone G S c k W (U.erase c) := by
  refine ⟨(erase_subset _ _).trans D.sub,ed_erase_root D.ed,?_⟩
  intro v l
  have n : v ≠ c := by rintro rfl; simp at l; omega
  simp [n,D.keep v l]

lemma Tone.lift (T : G.IsTree) (H : Valid G S c (k+1) W)
    (L : Live G S c (k+1) W b) (only : ∀ v, Live G S c (k+1) W v → v = b)
    (D : Tone G (cut G S b c) b k (cut G W b c) U) :
    Tone G S c (k+1) W (splice G c b W U) := by
  refine ⟨move_sub H.sw D.sub,move_ed T H L D.sub D.ed D.tip
    (fun v l n => (n (only v l)).elim),?_⟩
  intro v h
  rcases dirs T L.2.1 v with d|d
  · have i : v ∉ U := by intro m; have := (mem_filter.mp (D.sub m)).2; omega
    simp [splice,cut,d,i]
  have q := D.keep v (by omega)
  have n : G.dist c v + 1 ≠ G.dist b v := by omega
  simp [splice,q,cut,d,n]

lemma toneSize (T : G.IsTree) (e : G.Adj c b) (sw : W ⊆ S) (su : U ⊆ cut G S b c) :
    (splice G c b W U).card = (cut G W c b).card + U.card := by
  exact card_union_of_disjoint ((join T e S).1.mono (filter_subset_filter _ sw) su)

lemma toneCount (T : G.IsTree) (e : G.Adj c b) (su : U ⊆ cut G S b c) :
    num G c (splice G c b W U) (i+1) = num G c (cut G W c b) (i+1) + num G b U i := by
  have f : cut G (splice G c b W U) c b = cut G W c b := by
    ext v
    have n : v ∈ U → G.dist c v + 1 ≠ G.dist b v :=
      fun m => by have := (mem_filter.mp (su m)).2; omega
    simp only [cut,splice,mem_union,mem_filter]
    tauto
  rw [split_num (W:=splice G c b W U) T e,f,move_at su,← num_up su]

def ToneRange (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (j i : ℕ) :=
  ∃ U R, Tone G S c k W U ∧ Tone G S c k W R ∧ U.card + j ≤ R.card ∧
    num G c U (k-1) = i ∧ c ∉ U ∧ c ∈ R

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def TwoTones (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (j : ℕ) :=
  ∃ i, ToneRange G S c k W j i ∧ ToneRange G S c k W j (i+1)

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def EvenSix (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) :=
  ∀ v, Live G S c 5 W v → (label G c 5 W v).1 = 2 ∧ SoleLive G (cut G S v c) v 4 (cut G W v c)

noncomputable def residueSix (G : SimpleGraph V) (c : V) (W : Finset V) (b : V) :=
  num G c (cut G W b c) 4 % 2

end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open F2

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma PinTop.ward (P : PinTop G S c k W) (H : Valid G S c k W)
    (B : LeastB G S c k W) : Ward G S c k W := by
  intro U su eu p
  have sub : layer G c (k+1) U ⊆ layer G c (k+1) W := filter_subset_filter _ su
  have le : num G c W (k+1) ≤ num G c U (k+1) :=
    le_of_not_gt (P U (su.trans H.sw) eu p)
  rw [num_card,num_card] at le
  have eq := eq_of_subset_of_card_le sub le
  rw [num_card,num_card]
  apply B U (su.trans H.sw) eu
  intro x m d
  exact ⟨fun w => su w,fun w => (mem_filter.mp (show x ∈ layer G c (k+1) U by
    rw [eq]; exact mem_filter.mpr ⟨w,d⟩)).1⟩

namespace PairLight

structure Pin (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop where
  valid : Valid G S c k W
  two : num G c W (k+1) = 2
  ward : Ward G S c k W
  pin : PinTop G S c k W
  few : (score G S c (k+2) W).card ≤ 2

end PairLight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace PairLight
def CanShift (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ {S W R : Finset V} {c b : V}, Valid G S c (k+1) W →
    PinTop G S c (k+1) W → 2 ≤ num G c W (k+1+1) →
    ThinFive.Clear G S c (k+1) W → Live G S c (k+1) W b →
    (label G c (k+1) W b).1 = 1 →
    Valid G (cut G S b c) b k R → Full G (cut G S b c) b (k+1) R →
    num G b R (k+1) = 1 → False

end PairLight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinSix

inductive Form where
  | nil
  | cons (t rest : Form)
  deriving DecidableEq, Inhabited

def pack (xs : List Form) : Form := xs.foldr Form.cons .nil

def Form.sons : Form → List Form
  | .nil => []
  | .cons s l => s :: l.sons

def width : ℕ → Form → ℕ
  | 0, _ => 1
  | n+1, t => (t.sons.map (width n)).sum

def options : List Form → List (List Form)
  | [] => [[]]
  | x :: l => let k := options l; k ++ k.map (x :: ·)

def menu : ℕ → List Form
  | 0 => [.nil]
  | n+1 => (options (menu n)).map pack

def special : List Form :=
  ((menu 3).filter fun t => width 3 t == 1).flatMap fun t =>
    (options (menu 2)).map fun l => pack (t :: l)

noncomputable abbrev kids (G : SimpleGraph V) (S : Finset V) (c : V) := layer G c 1 S

lemma inK : a ∈ kids G S c ↔ a ∈ S ∧ G.Adj c a := by
  simp [kids,layer,dist_eq_one_iff_adj]

def Ground (G : SimpleGraph V) (S : Finset V) (c : V) :=
  c ∈ S ∧ ∀ x ∈ S, ∀ y, G.dist c y + G.dist y x = G.dist c x → y ∈ S

inductive Rep (G : SimpleGraph V) : Finset V → V → Form → Prop where
  | node {S : Finset V} {c : V} {ts : List Form} {f : V → Form}
      (g : Ground G S c) (nd : ts.Nodup)
      (inj : Set.InjOn f (kids G S c : Set V))
      (all : ts.toFinset = (kids G S c).image f)
      (recurs : ∀ a ∈ kids G S c, Rep G (cut G S a c) a (f a)) :
      Rep G S c (pack ts)

lemma distinct (T : G.IsTree) (ma : a ∈ kids G S c) (mb : b ∈ kids G S c)
    (da : G.dist a x + 1 = G.dist c x) (db : G.dist b x + 1 = G.dist c x) : a = b := by
  by_contra ne
  have := other_branch_in_side T (inK.mp ma).2 (inK.mp mb).2 ne db
  omega

lemma child_disj (T : G.IsTree) {Y : V → Finset V}
    (h : ∀ a ∈ kids G S c, Y a ⊆ cut G S a c) :
    (kids G S c : Set V).PairwiseDisjoint Y := by
  intro a ma b mb ne
  apply Finset.disjoint_left.mpr
  exact fun _ x y => ne (distinct T ma mb (mem_filter.mp (h _ ma x)).2 (mem_filter.mp (h _ mb y)).2)

end ThinSix
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinSix

structure Dense (G : SimpleGraph V) (S : Finset V) (c : V) (n : ℕ) : Prop where
  g : Ground G S c
  ed : ED G S c S
  ht : ∀ x ∈ S, G.dist c x ≤ n

end ThinSix
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinSix

noncomputable def mass (G : SimpleGraph V) (c : V) (U : Finset V) : ℕ :=
  ∑ v ∈ U, 32 ^ G.dist c v

abbrev Row := ℕ × ℕ

def liftRow (m : ℕ) (r : Row) : Row := (r.1+1,r.2 + 1023 * 32 ^ r.1 * m)

def Trace (G : SimpleGraph V) (W : Finset V) (c x : V) (r : Row) : Prop :=
  G.dist c x = r.1 ∧ mass G x W + r.2 = 32 ^ r.1 * mass G c W

end ThinSix
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinSix

structure Tile where
  form : Form
  bit : Bool
  m : ℕ
  rows : List Row
  depths : List ℕ
  ok : Bool
  deriving Inhabited, DecidableEq

def Tile.up (p : Tile) := p.rows.map (liftRow p.m)

def apartRows (p q : Tile) : Bool := p.up.all fun r => !q.up.contains r

def separate (ps : List Tile) : Bool :=
  ps.all fun p => ps.all fun q => decide (p.form = q.form) || apartRows p q

def combine (b : Bool) (ps : List Tile) : Tile where
  form := pack (ps.map Tile.form)
  bit := b
  m := (if b then 1 else 0) + 32 * (ps.map Tile.m).sum
  rows := (0,0) :: ps.flatMap Tile.up
  depths := (if b then [0] else []) ++ (ps.flatMap Tile.depths).map Nat.succ
  ok := (ps.all fun p => p.ok && (!b || !p.bit)) && separate ps

structure Realized (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V)
    (p : Tile) : Prop where
  sub : W ⊆ S
  ind : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → False
  ed : ED G S c W
  root : c ∈ W ↔ p.bit = true
  m : mass G c W = p.m
  rows : ∀ x ∈ S, ∃ r ∈ p.rows, Trace G W c x r
  depths : ∀ x ∈ W, G.dist c x ∈ p.depths

structure Family (G : SimpleGraph V) (S : Finset V) (c : V) (b : Bool)
    (P : V → Tile) (Y : V → Finset V) : Prop where
  g : Ground G S c
  real : ∀ a ∈ kids G S c, Realized G (cut G S a c) a (Y a) (P a)
  off : ∀ a ∈ kids G S c, b = true → (P a).bit = false
  sep : ∀ a ∈ kids G S c, ∀ v ∈ kids G S c, a ≠ v →
    ∀ r ∈ (P a).up, r ∈ (P v).up → False

noncomputable def joint (G : SimpleGraph V) (S : Finset V) (c : V) (b : Bool)
    (Y : V → Finset V) : Finset V :=
  if b then insert c ((kids G S c).biUnion Y) else (kids G S c).biUnion Y

namespace Family
variable {u : Bool} {P : V → Tile} {Y : V → Finset V}

end Family
end ThinSix
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace ThinSix

def Sound (p : Tile) : Prop :=
  ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {c : V},
    G.IsTree → Rep G S c p.form → p.ok = true → ∃ W, Realized G S c W p

end ThinSix
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

structure Costs (G : SimpleGraph V) : Prop where
  almost : ∀ {X : Finset V} {d : V} {Y : Finset V}, Valid G X d 5 Y →
    2 ≤ num G d Y 6 → (score G X d 7 Y).card ≤ 1 → PopMoves G X d 5 Y
  least : ∀ {X : Finset V} {d : V} {Y : Finset V}, Good G X d 5 Y → PinTop G X d 5 Y →
    2 ≤ num G d Y 6 → LeastB G X d 5 Y → 6 ≤ (score G X d 7 Y).card
  other : ∀ {X : Finset V} {d : V} {Y : Finset V}, Good G X d 5 Y → PinTop G X d 5 Y →
    2 ≤ num G d Y 6 → (∀ U R, Lower G X d 5 Y U 1 → Lower G X d 5 Y R 2 → False) →
    4 ≤ (score G X d 7 Y).card

structure Case (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop
    extends Shortage G S c 6 W where
  two : SameA G S c 6 W 2

namespace Case

end Case
end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace HighSeven
open TwoSeven (Costs)

-- Generalization of gp3/SevenCost, SevenBill and SevenFixed for three or more tips.

structure Case (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) : Prop
    extends Shortage G S c 6 W where
  large : ∀ a, Live G S c 6 W a → 3 ≤ (label G c 6 W a).1
  tie : ∀ a b, Live G S c 6 W a → Live G S c 6 W b →
    (label G c 6 W a).1 = (label G c 6 W b).1

namespace Case

end Case
end HighSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace HighSeven
open TwoSeven (Costs)

-- Generalization of gp3/SevenCost, SevenBill and SevenFixed for three or more tips.

def Ready (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) :=
  3 ≤ num G a (cut G W a c) 6 ∧ PinTop G (cut G S a c) a 5 (cut G W a c) ∧
    LeastB G (cut G S a c) a 5 (cut G W a c)

namespace Case

end Case
end HighSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace HighSeven
open TwoSeven (Costs)

-- Generalization of gp3/SevenCost, SevenBill and SevenFixed for three or more tips.

structure Tied (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) : Prop where
  live : Live G S c 6 W a
  uni : Uniform G S c 6 W a
  lower : 3 ≤ (members G S c 6 W a).card

def Next (G : SimpleGraph V) (S : Finset V) (c : V) (W U : Finset V) :=
  ∀ R ⊆ S, ED G S c R → Tips G S c 5 W R → num G c R 5 ≠ num G c W 5 →
    num G c U 5 ≤ num G c R 5

end HighSeven
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma move_fst (T : G.IsTree) (H : Valid G S c (k+1) W)
    (L : Live G S c (k+1) W b) (su : U ⊆ cut G S b c)
    (eu : ED G (cut G S b c) b U)
    (t : Tips G (cut G S b c) b k (cut G W b c) U)
    (avoid : ∀ a, Live G S c (k+1) W a → a ≠ b →
      (label G c (k+1) W a).1 ≠ (label G c (k+1) W b).1) : ED G S c (splice G c b W U) := by
  by_contra bad
  have e := L.2.1
  let R := splice G c b W U
  obtain ⟨a,ma,ea,n,⟨x,mx,y,my,eq,rows⟩,_⟩ :=
    insertBlocked T e H.g (filter_subset_filter _ H.sw) su (H.outside T e) eu bad
  have sr : R ⊆ S := move_sub H.sw su
  have hi : ∀ v ∈ R, G.dist c v ≤ k+1+1 := fun v m => H.ht _ (sr m)
  have comp := descentBin (W:=R) T ea e (mem_filter.mp mx).2 (mem_filter.mp my).2 hi eq rows
  have lab : label G c (k+1) R a = label G c (k+1) R b :=
    Prod.ext (comp _ (by omega)) (comp _ le_rfl)
  have f := same_fst T ea H.sw sr (move_tips T e su t)
  have g := same_fst T e H.sw sr (move_tips T e su t)
  have la : Live G S c (k+1) W a := ⟨ma,ea,by rw [← f,lab,g]; exact L.2.2⟩
  apply avoid a la n
  rw [← f,lab,g]

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Locked.insideSeven (T : G.IsTree) (H : Good G S c 5 W) (B : Locked G S c 5 W)
    (p : 0 < num G c W 6) : 3 ≤ (score G S c 6 W).card := by
  obtain ⟨a,L,mn⟩ := (valid_good H).leastLive T p
  suffices t : 3 ≤ blanks G S c 5 W a from t.trans (card_le_card inter_subset_right)
  by_cases r : Repeated G S c 5 W a
  · exact le_trans (Nat.add_le_add (paid_first T (by decide) H L) (repeat_size L r))
      (min_count (k:=4) T H B.stable L mn)
  obtain ⟨J,n⟩ := single_child (k:=4) T H (by decide) L r
  have h := (B.child (k:=4) T (valid_good H) L mn).insideSix T J
    (by rw [num_top_child 4]; exact L.2.2)
  exact le_trans (by omega) ((Nat.add_le_add_left h 1).trans (child_paid T L n))

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

structure LightHigh (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop where
  valid : Valid G S c k W
  big : 3 ≤ num G c W (k+1)
  few : (score G S c (k+2) W).card ≤ 3
  fixed : FixedB G S c k W
  pin : PinTop G S c k W

def SevenA (p : ℕ) := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
  ∀ (S : Finset V) (c : V) (W : Finset V), Shortage G S c 6 W → SameA G S c 6 W p → False

def SevenHigh := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.IsTree →
  ∀ (S : Finset V) (c : V) (W : Finset V), LightHigh G S c 5 W → False

end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

lemma Valid.untrimAny (T : G.IsTree) (H : Valid G S c k W)
    (low : ∀ x ∈ W, G.dist c x ≤ k) (su : U ⊆ shortSet G S c k)
    (eu : ED G (shortSet G S c k) c U) : ED G S c U := by
  intro x mx y my d eq
  by_cases r : G.dist c x ≤ k
  · exact eu x (mem_filter.mpr ⟨mx,r⟩) y (mem_filter.mpr ⟨my,by omega⟩) d eq
  have dx : G.dist c x = k+1 := by have := H.ht _ mx; omega
  have dy := d.symm.trans dx
  obtain ⟨u,ex,du⟩ := exists_adj_dist_eq_pred T dx
  obtain ⟨v,ey,dv⟩ := exists_adj_dist_eq_pred T dy
  have mu : u ∈ shortSet G S c k :=
    mem_filter.mpr ⟨H.g.2 x mx u (by rw [dist_eq_one_iff_adj.mpr ex]; omega),du.le⟩
  have mv : v ∈ shortSet G S c k :=
    mem_filter.mpr ⟨H.g.2 y my v (by rw [dist_eq_one_iff_adj.mpr ey]; omega),dv.le⟩
  have nx : x ∉ W := fun m => by have := low x m; omega
  have ny : y ∉ W := fun m => by have := low y m; omega
  rw [leaf_map_succ T H.ht (su.trans (filter_subset _ _)) ex du dx (fun m => by have := (mem_filter.mp (su m)).2; omega),
    leaf_map_succ T H.ht (su.trans (filter_subset _ _)) ey dv dy (fun m => by have := (mem_filter.mp (su m)).2; omega)] at eq
  have same : U.val.map (G.dist u) = U.val.map (G.dist v) := by
    simpa [Multiset.map_map,Function.comp_def] using congrArg (Multiset.map Nat.pred) eq
  obtain rfl := eu u mu v mv (du.trans dv.symm) same
  apply H.ed _ mx _ my d
  rw [leaf_map_succ T H.ht H.sw ex du dx nx,leaf_map_succ T H.ht H.sw ey dv dy ny]

structure Hang (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) : Prop where
  ok : Valid G S c 5 W
  live : Live G S c 5 W a
  one : num G c W 6 = 1

namespace Hang
variable (A : Hang G S c W a)
include A

end Hang
end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
def Aligned (G : SimpleGraph V) (c : V) (W : Finset V) (a : V) (i : ℕ) :=
  ∀ z, G.Adj a z → mass G c a z W 6 = i * mass G c a z W 7

noncomputable def tilt (G : SimpleGraph V) (c : V) (W : Finset V) (a : V) (i : ℕ) : ℤ :=
  (num G c (cut G W a c) 4 : ℤ) - i * num G c (cut G W a c) 5

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
variable {p : V}

structure SoloPath (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (p : V) :
    Prop where
  ok : Valid G S c 5 W
  one : num G c W 6 = 1
  tip : p ∈ W
  last : G.dist c p = 6

namespace SoloPath
variable (A : SoloPath G S c W p)
include A

end SoloPath
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
variable {p : V}

namespace SoloPath
variable (A : SoloPath G S c W p)
include A

end SoloPath
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def LocalMin (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (b : V) :=
  ∀ a ∈ members G S c 6 W b, LeastB G (cut G S a c) a 5 (cut G W a c)

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

def SoloBud (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (b z : V) :=
  ∃ p, SoloPath G (cut G S b c) b (cut G W b c) p ∧
    z ∈ cut G S b c ∧ G.dist b z = 5 ∧ G.dist b z + G.dist z p = G.dist b p

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

variable {p : V}
namespace SoloPath
variable (P : SoloPath G S c W p)
include P

end SoloPath
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}
variable {p : V}

def Secure (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) :=
  ∀ U ⊆ W, ED G S c U → (∀ v ∈ W, 5 ≤ G.dist c v → v ∈ U) →
    num G c U 4 + 2 ≤ num G c W 4 → False

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j : ℕ} {q : ℕ × ℕ}

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.Seven
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

def Shift (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (i j : ℕ) : Prop :=
  (i = 0 ∧ j = 0) ∨ ∃ v ∈ S, G.Adj c v ∧ label G c 5 W v = (i,j)

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

variable {i j k : ℕ}

lemma original (H : Valid G S c k W) : Tone G S c k W W := ⟨H.sw,H.ed,fun _ _ => Iff.rfl⟩

lemma splitSize (T : G.IsTree) (e : G.Adj c a) (W : Finset V) :
    (cut G W c a).card + (cut G W a c).card = W.card := (join T e W).2.1

lemma countPair (T : G.IsTree) (e : G.Adj c a) (W : Finset V) (i : ℕ) :
    num G c W (i+1) = num G c (cut G W c a) (i+1) + num G a (cut G W a c) i := by
  rw [split_num T e,num_up (i:=i) (W:=W) Subset.rfl]

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

variable {i j k : ℕ}

def Grid (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (n : ℕ) :=
  ∀ u v, u ≤ 1 → v ≤ 1 → ∃ R, Tone G S c k W R ∧ R.card + n ≤ W.card ∧
    num G c R (k-1) + u = num G c W (k-1) ∧ num G c R (k-2) + v = num G c W (k-2)

def Linear (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) :=
  ∀ i j, Shift G S c W i j → (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = num G c W 5)

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

open PairLight
variable {k n : ℕ}

def Narrow (G : SimpleGraph V) : Prop :=
  ∀ {S W : Finset V} {c : V} {k : ℕ}, Pin G S c (k+1) W → 1 ≤ k → k ≤ 4 →
    SoleLive G S c (k+1) W

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

def Ready (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) :=
  num G a (cut G W a c) 6 = 2 ∧ PinTop G (cut G S a c) a 5 (cut G W a c) ∧
    LeastB G (cut G S a c) a 5 (cut G W a c)

namespace Case

end Case
end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

structure Tied (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) : Prop where
  live : Live G S c 6 W a
  uni : Uniform G S c 6 W a
  lower : 3 ≤ (members G S c 6 W a).card

def Next (G : SimpleGraph V) (S : Finset V) (c : V) (W U : Finset V) :=
  ∀ R ⊆ S, ED G S c R → Tips G S c 5 W R → num G c R 5 ≠ num G c W 5 →
    num G c U 5 ≤ num G c R 5

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

variable {k i j : ℕ} {M N : Finset V}

def View (G : SimpleGraph V) (c : V) (W : Finset V) (z : V) (k i j : ℕ) :=
  (i = 0 ∧ j ≤ num G c (cut G W c z) k) ∨
  (i = 1 ∧ j = num G c (cut G W z c) k)

def Conflict (G : SimpleGraph V) (S : Finset V) (a : V) (W : Finset V)
    (N : Finset V) (b : V) (R : Finset V) (k : ℕ) : Prop :=
  ∀ U M, Tone G S a (k+2) W U → Tone G N b (k+2) R M →
    ∀ v z, Live G S a (k+2) W v → Live G N b (k+2) R z →
      ∃ i j p q, View G a W v (k+2) i j ∧ View G b R z (k+2) p q ∧
        num G a U (k+1) + i = num G b M (k+1) + p ∧ num G a U k + j = num G b M k + q

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

variable {i j k : ℕ}

variable {M N : Finset V}

def Interval (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (i : ℕ) :=
  ∃ X Y, Tone G S c (k+2) W X ∧ Tone G S c (k+2) W Y ∧
    num G c X (k+1) = i ∧ num G c Y (k+1) = i+1

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

variable {k : ℕ} {N M : Finset V}

structure Wing (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) : Prop where
  valid : Valid G S c (k+2) W
  one : num G c W (k+2+1) = 1
  least : LeastB G S c (k+2) W
  width : ∀ {U M : Finset V}, Tone G S c (k+2) W U → Tone G S c (k+2) W M →
    num G c U (k+1) ≤ num G c M (k+1) + 1
  heavy : ∀ {z}, Live G S c (k+2) W z → 2 ≤ num G c (cut G W c z) (k+2)

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

variable {k : ℕ}

structure Rigid (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (b : V) : Prop
    extends Case G S c W, Tied G S c W b where
  fixed : ∀ v, Live G S c 6 W v → FixedB G (cut G S v c) v 5 (cut G W v c)

def Limit (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  num G c W k ≤ 2 ∨ (score G S c (k+2) W).card ≤ 4

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

variable {i : ℕ}

def EvenSeven (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) :=
  ∀ v, Live G S c 6 W v → (label G c 6 W v).1 = 2 ∧ SoleLive G (cut G S v c) v 5 (cut G W v c)

noncomputable def residueSeven (G : SimpleGraph V) (c : V) (W : Finset V) (b : V) :=
  num G c (cut G W b c) 5 % 2

end TwoSeven
end

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V}

namespace TwoSeven

namespace Rigid
noncomputable def mass (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) :=
  (band G S c 7 W 1 a).card

end Rigid
end TwoSeven

end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open ThinFive
namespace LightHigh

noncomputable abbrev debt (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (a : V) := score G (cut G S a c) a (k+2) (cut G W a c)

noncomputable def pool (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) : Finset V := by
  classical
  exact (score G S c (k+1+2) W).filter fun x =>
    ∃ a, Live G S c (k+1) W a ∧ G.dist a x + 1 = G.dist c x

end LightHigh
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open ThinFive
namespace LightHigh

structure Zero (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (a : V) : Prop where
  l : Live G S c (k+1) W a
  one : (label G c (k+1) W a).1 = 1
  low : (label G c (k+1) W a).2 = 0

structure Entry (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V)
    (b : V) (U : Finset V) : Prop extends Trial G S c k W b U where
  one : (label G c (k+1) W b).1 = 1
  high : (label G c (k+1) W b).2 = 1
  low : num G b U k = 0

end LightHigh
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open ThinFive
namespace LightHigh

def Narrow (G : SimpleGraph V) (S : Finset V) (a : V) : Prop :=
  ∀ x ∈ S, G.dist a x = 1 → ∀ y ∈ S, G.dist a y = 1 → x = y

end LightHigh
end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open ThinFive
namespace LightHigh

end LightHigh

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
open F2

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

def Forks (G : SimpleGraph V) (S : Finset V) := ∀ c k, Parent1908.PayFork G S c k

lemma proper (H : Valid G S c (k+1) W) :
    (cut G S a c).card < S.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun m => ?_⟩
  have := (mem_filter.mp (m H.g.1)).2
  simp at this

lemma positive (T : G.IsTree) (H : Valid G S c k W) (P : PinTop G S c k W)
    (big : 2 ≤ num G c W (k+1)) (s : U ⊆ S) (e : ED G S c U) :
    0 < num G c U (k+1) := by
  by_contra! n
  obtain ⟨x,m,d⟩ := num_pos.mp (show 0 < num G c W (k+1) by omega)
  have f (v) (w : v ∈ U) : G.dist c v < k+1 := by
    have := H.ht v (s w)
    by_contra! h
    exact (not_lt_of_ge n) (num_pos.mpr ⟨v,w,by omega⟩)
  have t : num G c (insert x U) (k+1) = num G c U (k+1) + 1 :=
    numInsert (fun w => by have := f x w; omega) d
  apply P _ (insert_subset (H.sw m) s) _ (by omega) (by omega)
  intro y my z mz h r
  apply e y my z mz h
  apply stemStable T U (insert x U) (mem_insert_self x U) _ _ h r
  · intro v w ne
    rw [d]
    exact f v ((mem_insert.mp w).resolve_left ne)
  intro v off
  have ne : v ≠ x := by rintro rfl; simp at off
  simp [ne]

variable {A : Finset V}

lemma paySplit (T : G.IsTree) (sm : Forks G A) (lt : S.card < A.card)
    (H : Valid G S c k W) (l : Live G S c k W a) (m : Live G S c k W b) (n : a ≠ b) :
    ∃ R ⊆ S, c ∉ R ∧ ED G S c R ∧ R.card + 2*(k+1) ≤ S.card+1 := by
  obtain ⟨x,u,d,p⟩ := pos.mp l.2.2
  obtain ⟨y,v,f,q⟩ := pos.mp m.2.2
  refine sm c k S lt H.g.1 H.g.2 ⟨H.ht,x,H.sw u,p⟩ ⟨W,H.sw,H.ed⟩
    ⟨a,l.1,l.2.1,⟨fun _ t => H.ht _ (mem_filter.mp t).1,
      y,mem_filter.mpr ⟨H.sw v,other_branch_in_side T l.2.1 m.2.1 n f⟩,q⟩,?_,
      x,mem_filter.mpr ⟨H.sw u,d⟩,by omega⟩
  intro z h
  obtain ⟨s,r⟩ := mem_filter.mp h
  have := H.ht z s
  omega

structure Late (G : SimpleGraph V) (A S : Finset V) (c : V) (k : ℕ) (W : Finset V) : Prop where
  sm : Forks G A
  lt : S.card < A.card
  valid : Valid G S c k W
  pin : PinTop G S c k W
  big : 2 ≤ num G c W (k+1)
  bill : ∀ U ⊆ S, ED G S c U → S.card ≤ U.card + (k+2)

lemma Late.sole (T : G.IsTree) (M : Late G A S c k W) (lo : 2 ≤ k) : SoleLive G S c k W := by
  have := M.big
  obtain ⟨a,l,_⟩ := M.valid.leastLive T (by omega)
  refine ⟨a,l,fun b m => ?_⟩
  by_contra n
  obtain ⟨U,s,_,e,p⟩ := paySplit T M.sm M.lt M.valid m l n
  have t := M.bill U s e
  omega

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight
variable {A : Finset V}

lemma rescue (T : G.IsTree) (H : Valid G S c (k+1) W)
    (l : Live G S c (k+1) W a) (s : U ⊆ cut G S a c)
    (e : ED G (cut G S a c) a U) (p : 0 < num G a U (k+1))
    (avoid : ∀ v, Live G S c (k+1) W v → v ≠ a →
      (label G c (k+1) W v).1 ≠ num G a U (k+1)) :
    ED G S c (splice G c a W U) := by
  by_contra bad
  obtain ⟨v,m,f,n,⟨x,mx,y,my,d,r⟩,_⟩ := insertBlocked T l.2.1 H.g
    (filter_subset_filter _ H.sw) s (H.outside T l.2.1) e bad
  have h := descentBin (W:=splice G c a W U) T f l.2.1 (mem_filter.mp mx).2 (mem_filter.mp my).2
    (fun z m => H.ht z (move_sub H.sw s m)) d r (k+1+1) (by omega)
  change num G c (cut G (splice G c a W U) v c) (k+1+1) =
    num G c (cut G (splice G c a W U) a c) (k+1+1) at h
  rw [move_other T l.2.1 f n s,move_at s,← num_up (i:=k+1) s] at h
  change (label G c (k+1) W v).1 = num G a U (k+1) at h
  exact avoid v ⟨m,f,by rw [h]; exact p⟩ n h

lemma Late.child (T : G.IsTree) (M : Late G A S c (k+1) W)
    (l : Live G S c (k+1) W a) (sole : ∀ v, Live G S c (k+1) W v → v = a) :
    Late G A (cut G S a c) a k (cut G W a c) := by
  have H := M.valid
  have J := H.child T l.1 l.2.1
  have P := M.pin.child T H l (fun v m => by rw [sole v m])
  have big : 2 ≤ num G a (cut G W a c) (k+1) := by rw [sole_top T H l.2.1 sole]; exact M.big
  refine ⟨M.sm,lt_trans (proper (a:=a) H) M.lt,J,P,big,?_⟩
  intro U s e
  have ed := rescue T H l s e (positive T J P big s e) (fun v m n => False.elim (n (sole v m)))
  let R := splice G c a W U
  have b := M.bill (R.erase c) ((erase_subset _ _).trans (move_sub H.sw s)) (ed_erase_root ed)
  have outside : (cut G W c a).card ≤ (cut G S c a).card :=
    card_le_card (filter_subset_filter _ H.sw)
  have u := TwoSeven.splitSize T l.2.1 S
  have q : R.card = (cut G W c a).card + U.card := toneSize T l.2.1 H.sw s
  by_cases r : c ∈ R
  · rw [card_erase_of_mem r] at b
    have := card_pos.mpr (show R.Nonempty from ⟨_,r⟩)
    omega
  have h : (cut G W c a).card < (cut G S c a).card := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ H.sw,fun z => ?_⟩
    exact r (mem_union.mpr (.inl (z (mem_filter.mpr ⟨H.g.1,by simp [dist_eq_one_iff_adj.mpr l.2.1.symm]⟩))))
  rw [erase_eq_of_notMem r] at b
  omega

lemma Late.two (T : G.IsTree) (M : Late G A S c k W) : num G c W (k+1) = 2 := by
  induction k generalizing S c W with
  | zero => have := M.valid.at_one T; have := M.big; omega
  | succ k ih =>
    by_cases z : k = 0
    · subst k; exact Nat.le_antisymm (M.valid.at_two T) M.big
    obtain ⟨a,l,u⟩ := M.sole T (by omega)
    rw [← sole_top T M.valid l.2.1 u]
    exact ih (M.child T l u)

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight
variable {A : Finset V}

def Free (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∃ i j : ℕ, ∀ u v : ℕ, u ≤ 1 → v ≤ 1 → ∃ R, Tone G S c k W R ∧
    num G c R (k-1) + u = i ∧ num G c R (k-2) + v = j

lemma toggleRoot (T : G.IsTree) (H : Valid G S c k W) (D : Tone G S c k W U) (lo : 0 < k)
    (u : ℕ) (h : u ≤ 1) :
    ∃ R, Tone G S c k W R ∧ num G c R 0 + u = 1 ∧ ∀ i, 0 < i → num G c R i = num G c U i := by
  have first (Y : Finset V) : num G c Y 0 = if c ∈ Y then 1 else 0 := by
    rw [num_card]
    have lay : layer G c 0 Y = if c ∈ Y then {c} else ∅ := by
      ext v
      simp only [layer,mem_filter,T.connected.dist_eq_zero_iff]
      split <;> simp only [mem_singleton,notMem_empty] <;> grind
    rw [lay]
    split <;> simp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl|rfl
  · refine ⟨_,D.put lo H.g.1,by simp [first],?_⟩
    intro i p
    apply num_same
    intro v d
    simp [show v ≠ c by rintro rfl; simp at d; omega]
  refine ⟨_,D.erase lo,by simp [first],fun i p => num_skip (by simp; omega)⟩

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

noncomputable def outer (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (x : V) :=
  (cut G S c x \ cut G W c x).erase c

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

def Loss (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) :=
  ¬∃ R ⊆ S, c ∉ R ∧ ED G S c R ∧ R.card + 2*(k+1) ≤ S.card + 1

lemma upper (T : G.IsTree) (H : Shortage G S c (k+1) W)
    (l : Live G S c (k+1) W a) (s : U ⊆ cut G S a c) (e : ED G (cut G S a c) a U) :
    num G a U (k+1) ≤ (label G c (k+1) W a).1 := by
  have d : ED G (cut G S a c) c U := by
    intro x mx y my h
    have := (mem_filter.mp mx).2
    have := (mem_filter.mp my).2
    exact e x mx y my (by omega)
  have J := valid_good H.good
  have t := cap_count T (by omega : 1 ≤ k+1) l.2.1 J.ht (H.sat W J.sw J.ed)
    (filter_subset _ _) s d
  have eq : cut G U a c = U := Subset.antisymm (filter_subset _ _)
    (fun _ m => mem_filter.mpr ⟨m,(mem_filter.mp (s m)).2⟩)
  rw [← num_top_child,eq] at t
  exact t

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

lemma arms (T : G.IsTree) (H : Shortage G S c k W) :
    3 ≤ (Parent1908.arms G S c (k+1)).card := by
  have J := valid_good H.good
  have tall (v) (l : Live G S c k W v) : v ∈ Parent1908.arms G S c (k+1) :=
    Parent1908.high_arm l.2.1 l.1 J.sw (by rw [← Parent1908.high_count]; exact l.2.2)
  obtain ⟨x,y,z,xy,xz,yz,mx,my,mz⟩ := H.three
  have q := card_le_card (show ({x,y,z} : Finset V) ⊆ _ from insert_subset (tall _ mx)
    (insert_subset (tall _ my) (singleton_subset_iff.mpr (tall _ mz))))
  simpa [xy,xz,yz] using q

lemma rival (T : G.IsTree) (H : Shortage G S c (k+1) W)
    (sm : Forks G S) (loss : Loss G S c (k+1)) (l : Live G S c (k+1) W a) :
    ∃ b R, b ≠ a ∧ Live G S c (k+1) W b ∧ Valid G (cut G S b c) b k R ∧
      num G b R (k+1) = (label G c (k+1) W a).1 := by
  have J := valid_good H.good
  have ea := l.2.1
  obtain ⟨U,s,n,e,p⟩ := Parent1908.cheaper T J.g.1 J.g.2 J.ht J.sw J.ed
    (sm _ _) ea l.1 (arms T H)
  change U ⊆ cut G S c a at s
  change ED G (cut G S c a) c U at e
  change U.card + 2*(k+1+1) ≤ (cut G S c a).card+1 at p
  have C := J.child T l.1 ea
  have sub : U ∪ cut G W a c ⊆ S :=
    union_subset (s.trans (filter_subset _ _)) (C.sw.trans (filter_subset _ _))
  have fail : ¬ED G S c (U ∪ cut G W a c) := by
    intro ed
    apply loss
    refine ⟨_,sub,?_,ed,?_⟩
    · intro t
      have d := (mem_filter.mp ((mem_union.mp t).resolve_left n)).2
      simp at d
    rw [card_union_of_disjoint ((join T ea S).1.mono s C.sw)]
    have := TwoSeven.splitSize T ea S
    have := card_le_card C.sw
    omega
  obtain ⟨b,m,f,ne,_,h⟩ := insertBlocked T ea J.g s C.sw e C.ed fail
  have cmp := h (k+1+1) (by
    intro v u _
    refine J.ht _ (sub ?_)
    rcases mem_union.mp u with u|u
    · exact mem_union.mpr (.inl (mem_filter.mp u).1)
    exact mem_union.mpr (.inr u))
  change num G c (cut G U b c) (k+1+1) = (label G c (k+1) W a).1 at cmp
  have sb : cut G U b c ⊆ cut G S b c := filter_subset_filter _ (s.trans (filter_subset _ _))
  have eq : num G b (cut G U b c) (k+1) = _ := (num_up sb).trans cmp
  have ed := descentRestrict T f e
  change ED G (cut G (cut G S c a) b c) b (cut G U b c) at ed
  rw [cutAway T ea f ne.symm] at ed
  have K := J.child T m f
  refine ⟨b,_,ne,?_,⟨K.g,K.ht,sb,ed⟩,eq⟩
  have t := l.2.2
  obtain ⟨z,mz,d⟩ := num_pos.mp (show 0 < num G c (cut G U b c) (k+1+1) by omega)
  exact live_sat T (by omega) (H.sat W J.sw J.ed) m f ⟨z,sb mz,d⟩

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

def SmallerPay (G : SimpleGraph V) (S : Finset V) := ∀ c k, ∀ A : Finset V,
  A.card < S.card → c ∈ A → Parent1908.Closed G A c → Parent1908.Tallest G A c (k+1) →
  (∃ U ⊆ A, Parent1908.Safe G A c U) →
  ∃ R ⊆ A, c ∉ R ∧ Parent1908.Safe G A c R ∧ (∃ x ∈ R, G.dist c x = k+1) ∧
    R.card+(k+1) ≤ A.card ∧ (k+1+1 < A.card → R.card+(k+1) < A.card)

open MixedEight

end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

lemma Locked.insideLong (T : G.IsTree) (H : Good G S c k W) (lo : 5 ≤ k)
    (B : Locked G S c k W) (p : 0 < num G c W (k+1)) :
    3 ≤ (score G S c (k+1) W).card := by
  induction k, lo using Nat.le_induction generalizing S c W with
  | base => exact B.insideSeven T H p
  | succ k lo ih =>
    obtain ⟨a,L,mn⟩ := (valid_good H).leastLive T p
    suffices t : 3 ≤ blanks G S c (k+1) W a from t.trans (card_le_card inter_subset_right)
    by_cases r : Repeated G S c (k+1) W a
    · exact le_trans (Nat.add_le_add (paid_first T (by omega) H L) (repeat_size L r))
        (min_count T H B.stable L mn)
    obtain ⟨J,n⟩ := single_child T H (by omega) L r
    have h := ih J (B.child T (valid_good H) L mn) (by rw [num_top_child]; exact L.2.2)
    exact le_trans (by omega) ((Nat.add_le_add_left h 1).trans (child_paid T L n))

lemma largeEx (T : G.IsTree) (lo : 5 ≤ k) (H : Shortage G S c (k+1) W)
    (L : Live G S c (k+1) W b) (M : LowWithin G S c (k+1) W b)
    (big : 3 ≤ (label G c (k+1) W b).1) (r : Repeated G S c (k+1) W b) :
    5 ≤ (paidAll G S c (k+1) W b).card := by
  have := repeat_size L r
  apply le_trans (show 5 ≤ 1 + (members G S c (k+1) W b).card * 2 by omega)
  apply bill_count T H.good (by omega) L
  intro a m
  obtain ⟨l,e⟩ := (mem_members L).mp m
  have f : LowWithin G S c (k+1) W a := by
    intro x mx h
    rw [e] at h ⊢
    exact M _ mx h
  have D := f.lock (k:=k) T H l
  have J := (valid_good H.good).child (k:=k) T l.1 l.2.1
  have u := D.twoAll T J (by rw [num_top_child,e]; exact big)
  exact (u.trans (card_le_card score_grow)).trans (card_le_card (score_band (k:=k)))

namespace MixedEight

lemma farLong (T : G.IsTree) (lx : Live G S c (k+1) W x) (d : label G c (k+1) W x ≠ label G c (k+1) W z) :
    paidAll G S c (k+1) W z ⊆ outer G S c W x := by
  intro u m
  obtain ⟨s,t⟩ := mem_inter.mp m
  obtain ⟨w,p,_⟩ := mem_filter.mp t
  obtain ⟨uS,n⟩ := mem_sdiff.mp w
  refine mem_erase.mpr ⟨by rintro rfl; simp at p,mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨uS,?_⟩,fun r => n (mem_filter.mp r).1⟩⟩
  exact (dirs T lx.2.1 u).resolve_right (fun r => d ((in_zone T lx.2.1 lx.1 uS r).mp s))

lemma outsideFive (T : G.IsTree) (lo : 5 ≤ k) (H : Shortage G S c (k+1) W)
    (P : Pattern G S c (k+1) W) (lx : Live G S c (k+1) W x) (ly : Live G S c (k+1) W y)
    (lt : (label G c (k+1) W x).1 < (label G c (k+1) W y).1) : 5 ≤ (outer G S c W x).card := by
  classical
  obtain ⟨big,same⟩ := P x y lx ly lt
  have less (v) (lv : Live G S c (k+1) W v) (nv : v ≠ x) :
      (label G c (k+1) W x).1 < (label G c (k+1) W v).1 := by rw [same v lv nv]; exact lt
  have single : ¬Repeated G S c (k+1) W x := by
    rintro ⟨v,l,e,n⟩
    have := less v l n
    rw [e] at this
    omega
  let M := S.filter fun v => Live G S c (k+1) W v ∧
    (label G c (k+1) W v).1 = (label G c (k+1) W y).1
  obtain ⟨z,m,mn⟩ := exists_min_image M (fun v => (label G c (k+1) W v).2)
    ⟨y,mem_filter.mpr ⟨ly.1,ly,rfl⟩⟩
  obtain ⟨_,lz,ez⟩ := mem_filter.mp m
  have low : LowWithin G S c (k+1) W z :=
    fun v l e => mn v (mem_filter.mpr ⟨l.1,l,e.trans ez⟩)
  have d : label G c (k+1) W x ≠ label G c (k+1) W z := by
    intro h
    rw [h,ez] at lt
    omega
  by_cases r : Repeated G S c (k+1) W z
  · have v := largeEx T lo H lz low (by omega) r
    exact v.trans (card_le_card (farLong T lx d))
  have v : 4 ≤ (paidAll G S c (k+1) W z).card := by
    obtain ⟨J,n⟩ := single_child (k:=k) T H.good (by omega) lz r
    have j := (low.lock (k:=k) T H lz).insideLong T J lo (by rw [num_top_child k]; exact lz.2.2)
    exact ((Nat.add_le_add_left j 1).trans (child_paid T lz n)).trans (card_le_card paid_charge)
  have other : ∃ w, Live G S c (k+1) W w ∧ w ≠ x ∧ w ≠ z := by
    obtain ⟨a,b,c,ab,ac,bc,la,lb,lc⟩ := H.three
    by_contra! no
    have q : a = x ∨ a = z := or_iff_not_imp_left.mpr (no a la)
    have h : b = x ∨ b = z := or_iff_not_imp_left.mpr (no b lb)
    have t0 : c = x ∨ c = z := or_iff_not_imp_left.mpr (no c lc)
    rcases q with q|q <;> rcases h with h|h <;> rcases t0 with t0|t0 <;> grind
  obtain ⟨w,lw,wx,wz⟩ := other

  have q : label G c (k+1) W x ≠ label G c (k+1) W w := fun e => single ⟨w,lw,e.symm,wx⟩
  have t : label G c (k+1) W z ≠ label G c (k+1) W w := fun e => r ⟨w,lw,e.symm,wz⟩
  have p : 1 ≤ (paidAll G S c (k+1) W w).card := (paid_first T (by omega) H.good lw).trans
    ((card_le_card credit_paid).trans (card_le_card paid_charge))
  have b := card_le_card (union_subset (farLong T lx d) (farLong T lx q))
  rw [card_union_of_disjoint (charges_disjoint T t)] at b
  omega

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

variable {A : Finset V}

structure StemBudget (G : SimpleGraph V) (A S : Finset V) (c : V) (k : ℕ) (W : Finset V) (j : ℕ) : Prop where
  sm : Forks G A
  lt : S.card < A.card
  valid : Valid G S c k W
  pin : PinTop G S c k W
  big : 2 ≤ num G c W (k+1)
  bill : ∀ U ⊆ S, ED G S c U → S.card + 4 ≤ U.card + 2*k + j

lemma StemBudget.sole (T : G.IsTree) (M : StemBudget G A S c k W j) (lo : j < 5) : SoleLive G S c k W := by
  have := M.big
  obtain ⟨a,l,_⟩ := M.valid.leastLive T (by omega)
  refine ⟨a,l,fun b m => ?_⟩
  by_contra n
  obtain ⟨U,s,_,e,p⟩ := paySplit T M.sm M.lt M.valid m l n
  have t := M.bill U s e
  omega

lemma StemBudget.child (T : G.IsTree) (M : StemBudget G A S c (k+1) W j)
    (l : Live G S c (k+1) W a) (sole : ∀ v, Live G S c (k+1) W v → v = a) :
    StemBudget G A (cut G S a c) a k (cut G W a c) (j+1) := by
  have H := M.valid
  have J := H.child T l.1 l.2.1
  have P := M.pin.child T H l (fun v m => by rw [sole v m])
  have big : 2 ≤ num G a (cut G W a c) (k+1) := by rw [sole_top T H l.2.1 sole]; exact M.big
  refine ⟨M.sm,lt_trans (proper (a:=a) H) M.lt,J,P,big,?_⟩
  intro U s e
  have ed := rescue T H l s e (positive T J P big s e) (fun v m n => False.elim (n (sole v m)))
  let R := splice G c a W U
  have b := M.bill (R.erase c) ((erase_subset _ _).trans (move_sub H.sw s)) (ed_erase_root ed)
  have outside : (cut G W c a).card ≤ (cut G S c a).card :=
    card_le_card (filter_subset_filter _ H.sw)
  have u := TwoSeven.splitSize T l.2.1 S
  have q : R.card = (cut G W c a).card + U.card := toneSize T l.2.1 H.sw s
  by_cases r : c ∈ R
  · rw [card_erase_of_mem r] at b
    have := card_pos.mpr (show R.Nonempty from ⟨_,r⟩)
    omega
  have h : (cut G W c a).card < (cut G S c a).card := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ H.sw,fun z => ?_⟩
    exact r (mem_union.mpr (.inl (z (mem_filter.mpr ⟨H.g.1,by simp [dist_eq_one_iff_adj.mpr l.2.1.symm]⟩))))
  rw [erase_eq_of_notMem r] at b
  omega

lemma longCharge (T : G.IsTree) (H : Valid G S c (k+1) W)
    (l : Live G S c (k+1) W x) (p : 5 ≤ (outer G S c W x).card)
    (s : U ⊆ cut G S x c) (e : ED G S c (splice G c x W U))
    (loss : Loss G S c (k+1)) : (cut G S x c).card + 4 ≤ U.card + 2*k + 0 := by
  let V := splice G c x W U
  have sub : V ⊆ S := move_sub H.sw s
  have pay : S.card+1 < (V.erase c).card + 2*(k+1+1) := by
    by_contra! n
    exact loss ⟨_,(erase_subset _ _).trans sub,notMem_erase _ _,ed_erase_root e,n⟩
  have m : c ∈ cut G S c x :=
    mem_filter.mpr ⟨H.g.1,by simp [dist_eq_one_iff_adj.mpr l.2.1.symm]⟩
  have size : V.card = (cut G W c x).card + U.card := toneSize T l.2.1 H.sw s
  have total := TwoSeven.splitSize T l.2.1 S
  have out : cut G W c x ⊆ cut G S c x := filter_subset_filter _ H.sw
  have := card_le_card out
  unfold outer at p
  by_cases r : c ∈ cut G W c x
  · have h : c ∈ V := mem_union.mpr (.inl r)
    rw [card_erase_of_mem h] at pay
    rw [erase_eq_of_notMem (fun z => (mem_sdiff.mp z).2 r),card_sdiff_of_subset out] at p
    have := card_pos.mpr (show V.Nonempty from ⟨c,h⟩)
    omega
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨m,r⟩),card_sdiff_of_subset out] at p
  have := card_le_card (erase_subset c V)
  omega

lemma longOf (T : G.IsTree) (lo : 5 ≤ k) (H : Shortage G S c (k+1) W) (P : Pattern G S c (k+1) W)
    (small : Forks G S) (loss : Loss G S c (k+1))
    (lx : Live G S c (k+1) W x) (ly : Live G S c (k+1) W y)
    (lt : (label G c (k+1) W x).1 < (label G c (k+1) W y).1) :
    StemBudget G S (cut G S x c) x k (cut G W x c) 0 := by
  obtain ⟨big,same⟩ := P x y lx ly lt
  have less (v) (l : Live G S c (k+1) W v) (n : v ≠ x) :
      (label G c (k+1) W x).1 < (label G c (k+1) W v).1 := by rw [same v l n]; exact lt
  have J := valid_good H.good
  have K := J.child (k:=k) T lx.1 lx.2.1
  have pin := (H.pin T).child (k:=k) T J lx (fun v m => by
    by_cases n : v = x
    · rw [n]
    exact (less _ m n).le)
  have b : 2 ≤ num G x (cut G W x c) (k+1) := by rw [num_top_child k]; exact big
  refine ⟨small,proper (k:=k) J,K,pin,b,?_⟩
  intro U s e
  have q := upper (k:=k) T H lx s e
  have j := rescue (k:=k) T J lx s e (positive T K pin b s e)
    (fun v l n => (lt_of_le_of_lt q (less v l n)).ne')
  exact longCharge T J lx (outsideFive T lo H P lx ly lt) s j loss

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

lemma topPair (T : G.IsTree) (l : Live G S c k W a) (m : Live G S c k W b) (n : a ≠ b) :
    num G c W (k+1) = num G c (cut G (cut G W c a) c b) (k+1) +
      (label G c k W b).1 + (label G c k W a).1 := by
  rw [split_num T l.2.1,split_num (W:=cut G W c a) T m.2.1,cutAway T l.2.1 m.2.1 n]
  rfl

lemma topTriple (T : G.IsTree) (l : Live G S c k W a) (m : Live G S c k W b)
    (o : Live G S c k W z) (n : a ≠ b) (p : z ≠ a) (q : z ≠ b) :
    num G c W (k+1) = num G c (cut G (cut G (cut G W c a) c b) c z) (k+1) +
      (label G c k W z).1 + (label G c k W b).1 + (label G c k W a).1 := by
  rw [topPair T l m n,split_num T o.2.1,cutAway T m.2.1 o.2.1 q.symm,cutAway T l.2.1 o.2.1 p.symm]
  rfl

lemma onlyThree (T : G.IsTree) (h : num G c W (k+1) ≤ 3)
    (l : Live G S c k W a) (m : Live G S c k W b)
    (o : Live G S c k W z) (n : a ≠ b) (p : z ≠ a) (q : z ≠ b)
    (t : Live G S c k W x) : x = a ∨ x = b ∨ x = z := by
  by_contra! f
  obtain ⟨w,u,d,r⟩ := pos.mp t.2.2
  have v : 0 < num G c (cut G (cut G (cut G W c a) c b) c z) (k+1) :=
    num_pos.mpr ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨u,other_branch_in_side T l.2.1 t.2.1 f.1.symm d⟩,
      other_branch_in_side T m.2.1 t.2.1 f.2.1.symm d⟩,
      other_branch_in_side T o.2.1 t.2.1 f.2.2.symm d⟩,r⟩
  have := topTriple T l m o n p q
  have := l.2.2
  have := m.2.2
  have := o.2.2
  omega

lemma switchBud (T : G.IsTree) (H : Valid G S c (k+1) W)
    (B : FixedB G S c (k+1) W) (l : Live G S c (k+1) W a)
    (q : (label G c (k+1) W a).1 = 1) :
    ∃ b, Live G S c (k+1) W b ∧ b ≠ a ∧ (label G c (k+1) W b).1 = 1 ∧
      label G c (k+1) W b ≠ label G c (k+1) W a := by
  have J := H.child T l.1 l.2.1
  have p := (num_top_child k).trans q
  obtain ⟨x,m,d⟩ := num_pos.mp (show 0 < num G a (cut G W a c) (k+1) by omega)
  obtain ⟨z,f,g⟩ := atDist T a x (show k ≤ G.dist a x by omega)
  have e := dist_eq_one_iff_adj.mp (show G.dist z x = 1 by omega)
  have zS := J.g.2 x (J.sw m) z g
  have edit : ∃ U, Trial G S c k W a U ∧ num G a U k ≠ (label G c (k+1) W a).2 := by
    rw [← num_low_child]
    by_cases h : z ∈ cut G W a c
    · refine ⟨_,⟨l,(erase_subset z _).trans J.sw,budSafe T J p d m f e _
        (fun v n => by simp [n]),?_⟩,by have := num_erase h f; omega⟩
      intro v _ dv
      simp [show v ≠ z by rintro rfl; omega]
    refine ⟨_,⟨l,insert_subset zS J.sw,budSafe T J p d m f e _
      (fun v n => by simp [n]),?_⟩,by have := numInsert h f; omega⟩
    intro v _ dv
    simp [show v ≠ z by rintro rfl; omega]
  obtain ⟨U,D,u⟩ := edit
  obtain ⟨b,t,n,r,s,_⟩ := D.row T H (D.fail T H B u)
  exact ⟨b,t,n,r.trans q,fun eq => u (s.symm.trans (congrArg Prod.snd eq))⟩

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

lemma thinSplit (T : G.IsTree) (H : Valid G S c (k+1) W) (B : FixedB G S c (k+1) W)
    (h : num G c W (k+1+1) ≤ 3)
    (l : Live G S c (k+1) W a) (m : Live G S c (k+1) W b) (n : a ≠ b) :
    (label G c (k+1) W a).1 = 1 := by
  have := topPair T l m n
  have := l.2.2
  have := m.2.2
  by_contra! f
  obtain ⟨z,o,q,r,_⟩ := switchBud T H B m (by omega)
  have p : z ≠ a := by rintro rfl; omega
  have := topTriple T l m o n p q
  omega

lemma lone (T : G.IsTree) (H : Valid G S c (k+1) W)
    (p : 0 < num G c W (k+1+1)) (h : num G c W (k+1+1) ≤ 3)
    (B : num G c W (k+1+1) = 1 ∨ FixedB G S c (k+1) W) :
    ∃ a, Live G S c (k+1) W a ∧ ¬Repeated G S c (k+1) W a ∧
      ((label G c (k+1) W a).1 = 1 ∨
        (∀ v, Live G S c (k+1) W v → v = a) ∧ FixedB G S c (k+1) W) := by
  obtain ⟨a,l,_⟩ := H.leastLive T p
  by_cases sole : ∀ v, Live G S c (k+1) W v → v = a
  · refine ⟨a,l,fun ⟨v,m,_,n⟩ => n (sole _ m),?_⟩
    rcases B with q|b
    · left
      rw [← num_top_child,sole_top T H l.2.1 sole,q]
    exact .inr ⟨sole,b⟩
  push Not at sole
  obtain ⟨x,t,xa⟩ := sole
  have b : FixedB G S c (k+1) W := B.resolve_left (by
    have := topPair T l t xa.symm
    have := l.2.2
    have := t.2.2
    omega)
  have q := thinSplit T H b h l t xa.symm
  by_cases r : Repeated G S c (k+1) W a
  swap
  · exact ⟨a,l,r,.inl q⟩
  obtain ⟨z,o,g,za⟩ := r
  obtain ⟨v,w,n,j,e⟩ := switchBud T H b l q
  have zv : z ≠ v := fun f => e (f ▸ g)
  refine ⟨v,w,?_,.inl j⟩
  rintro ⟨u,d,f,i⟩
  rcases onlyThree T h l w o n.symm za zv d with r|r|r
  · rw [r] at f; exact e f.symm
  · exact i r
  rw [r] at f; exact e (f.symm.trans g)

lemma toneAt (T : G.IsTree) (H : Valid G S c (k+1) W)
    (l : Live G S c (k+1) W a) (n : ¬Repeated G S c (k+1) W a)
    (D : Tone G (cut G S a c) a k (cut G W a c) U) :
    Tone G S c (k+1) W (splice G c a W U) := by
  refine ⟨move_sub H.sw D.sub,?_,?_⟩
  · have E : Trial G S c k W a U := ⟨l,D.sub,D.ed,D.tip⟩
    by_contra bad
    obtain ⟨v,m,i,j,r,_⟩ := E.row T H bad
    exact n ⟨v,m,Prod.ext j (r.trans ((num_same fun _ h => D.keep _ h.ge).trans
      (num_low_child k))),i⟩
  intro v h
  rcases dirs T l.2.1 v with d|d
  · have i : v ∉ U := by intro m; have := (mem_filter.mp (D.sub m)).2; omega
    simp [splice,cut,d,i]
  have q := D.keep v (by omega)
  have f : G.dist c v + 1 ≠ G.dist a v := by omega
  simp [splice,q,cut,d,f]

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

lemma smallFree (T : G.IsTree) (H : Valid G S c k W)
    (p : 0 < num G c W (k+1)) (h : num G c W (k+1) ≤ 3)
    (B : num G c W (k+1) = 1 ∨ FixedB G S c k W) (lo : 2 ≤ k) : Free G S c k W := by
  induction k, lo using Nat.le_induction generalizing S c W with
  | base =>
    obtain ⟨a,l,n,_⟩ := lone (k:=1) T H p h B
    have J := H.child (k:=1) T l.1 l.2.1
    refine ⟨num G c (cut G W c a) 1 + 1,1,?_⟩
    intro u v i j
    obtain ⟨U,D,t,_⟩ := toggleRoot T J (TwoSeven.original J) (by decide) u i
    obtain ⟨R,E,r,f⟩ := toggleRoot T H (toneAt T H l n D) (by decide) v j
    refine ⟨R,E,?_,r⟩
    change num G c R 1 + u = _
    rw [f 1 (by decide),toneCount T l.2.1 D.sub,Nat.add_assoc,t]
  | succ k lo ih =>
    obtain ⟨a,l,n,m⟩ := lone T H p h B
    have J := H.child T l.1 l.2.1
    have r : 0 < num G a (cut G W a c) (k+1) := by rw [num_top_child]; exact l.2.2
    have t : num G a (cut G W a c) (k+1) ≤ 3 := by
      rw [num_top_child]
      have f := split_num (W:=W) T l.2.1 (k+1+1)
      change _ = _ + (label G c (k+1) W a).1 at f
      omega
    obtain ⟨i,j,y⟩ := ih J r t (m.imp (fun q => (num_top_child k).trans q)
      (fun ⟨s,b⟩ => b.child T H l s))
    refine ⟨num G c (cut G W c a) (k-1+1) + i,num G c (cut G W c a) (k-2+1) + j,?_⟩
    intro u v f g
    obtain ⟨U,D,e,b⟩ := y u v f g
    refine ⟨_,toneAt T H l n D,?_,?_⟩
    · rw [show k+1-1 = k-1+1 by omega,toneCount T l.2.1 D.sub,Nat.add_assoc,e]
    rw [show k+1-2 = k-2+1 by omega,toneCount T l.2.1 D.sub,Nat.add_assoc,b]

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight
variable {Y : Finset V}

structure Face (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V)
    (a b : V) (Y : Finset V) (k r : ℕ) : Prop where
  base : Shortage G S c (k+1) W
  left : Live G S c (k+1) W a
  right : Live G S c (k+1) W b
  ne : b ≠ a
  low : (label G c (k+1) W a).1 = r
  high : ∀ v, Live G S c (k+1) W v → v ≠ a → r < (label G c (k+1) W v).1
  other : Valid G (cut G S b c) b k Y
  pos : 0 < r
  two : num G b Y (k+1) = r

lemma Face.clash (T : G.IsTree) (D : Face G S c W a b Y k r)
    (L : Trial G S c k W a R)
    (J : Valid G (cut G S b c) b k U) (t : Tips G (cut G S b c) b k Y U) :
    ∃ Z ⊆ S, cut G Z a c = R ∧ cut G Z b c = U ∧
      ∃ x ∈ cut G S a c, ∃ y ∈ cut G S b c, G.dist c x = G.dist c y ∧
        Z.val.map (G.dist x) = Z.val.map (G.dist y) := by
  let A := splice G c a W R
  have H := valid_good D.base.good
  have h := D.pos
  have ea := D.left.2.1
  have eb := D.right.2.1
  have V0 : Valid G S c (k+1) A := ⟨H.g,H.ht,move_sub H.sw L.sub,
    move_fst (k:=k) T H D.left L.sub L.ed L.tips (fun v l n => by rw [D.low]; exact (D.high v l n).ne')⟩
  let Z := splice G c b A U
  have sub : Z ⊆ S := move_sub V0.sw J.sw
  have two : num G b U (k+1) = r := (same_top D.other.sw J.sw t).trans D.two
  have bz : cut G Z b c = U := move_at J.sw
  have az : cut G Z a c = R := (move_other T eb ea D.ne.symm J.sw).trans (move_at L.sub)
  have top : num G a R (k+1) = num G a (cut G W a c) (k+1) := same_top (H.child T D.left.1 ea).sw L.sub L.tips
  have same : num G c A (k+1+1) = num G c W (k+1+1) := by
    unfold A
    rw [toneCount (i:=k+1) T ea L.sub,TwoSeven.countPair T ea W (k+1),top]
  have bad : ¬ED G S c Z := by
    intro ed
    have big : r < num G b (cut G A b c) (k+1) := by
      rw [move_other T ea eb D.ne L.sub,num_top_child k]
      exact D.high _ D.right D.ne
    apply D.base.pin T Z sub ed
    · unfold Z; rw [toneCount (i:=k+1) T eb J.sw]; omega
    change num G c Z (k+1+1) < num G c W (k+1+1)
    unfold Z
    rw [← same,toneCount (i:=k+1) T eb J.sw,TwoSeven.countPair T eb A (k+1)]
    omega
  obtain ⟨v,m,f,n,⟨x,mx,y,my,d,rows⟩,_⟩ := insertBlocked T eb V0.g
    (filter_subset_filter _ V0.sw) J.sw (V0.outside T eb) J.ed bad
  have va : v = a := by
    by_contra q
    have h := descentBin (W:=Z) T f eb (mem_filter.mp mx).2 (mem_filter.mp my).2
      (fun v m => H.ht v (sub m)) d rows (k+1+1) (by omega)
    change num G c (cut G Z v c) (k+1+1) = num G c (cut G Z b c) (k+1+1) at h
    rw [move_other T eb f n J.sw,move_other T ea f q L.sub,bz,← num_up (i:=k+1) J.sw,two] at h
    change (label G c (k+1) W v).1 = r at h
    exact (D.high v ⟨m,f,by omega⟩ q).ne' h
  subst v
  exact ⟨_,sub,az,bz,_,mx,_,my,d,rows⟩

lemma Face.equality (T : G.IsTree) (D : Face G S c W a b Y k r)
    (L : Trial G S c k W a R) (J : Valid G (cut G S b c) b k U)
    (t : Tips G (cut G S b c) b k Y U) : num G a R k = num G b U k := by
  obtain ⟨Z,sub,ra,rb,x,mx,y,my,d,rows⟩ := D.clash T L J t
  have H := valid_good D.base.good
  have f := descentBin T D.left.2.1 D.right.2.1 (mem_filter.mp mx).2 (mem_filter.mp my).2
    (fun w m => H.ht w (sub m)) d rows (k+1) le_rfl
  change num G c (cut G Z a c) (k+1) = num G c (cut G Z b c) (k+1) at f
  rw [ra,rb,← num_up L.sub,← num_up J.sw] at f
  exact f

lemma Face.fixed (T : G.IsTree) (D : Face G S c W a b Y k r) :
    FixedB G (cut G S a c) a k (cut G W a c) ∧ FixedB G (cut G S b c) b k Y := by
  have H := (valid_good D.base.good).child T D.left.1 D.left.2.1
  have L : Trial G S c k W a (cut G W a c) := ⟨D.left,H.sw,H.ed,fun _ _ _ => Iff.rfl⟩
  have u := D.equality T L D.other (fun _ _ _ => Iff.rfl)
  refine ⟨fun R s e t => (D.equality T ⟨D.left,s,e,t⟩ D.other (fun _ _ _ => Iff.rfl)).trans u.symm,?_⟩
  intro U s e t
  exact (D.equality T L ⟨D.other.g,D.other.ht,s,e⟩ t).symm.trans u

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight
variable {Y : Finset V}

def Offset (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (i j : ℕ) : Prop :=
  (i = 0 ∧ j = 0) ∨ ∃ v ∈ S, G.Adj c v ∧ label G c k W v = (i,j)

lemma offsetOf (T : G.IsTree) (lo : 2 ≤ k) (H : Valid G (cut G S a c) a k W) (e : G.Adj c a)
    (L : Tone G (cut G S a c) a k W R)
    (eq : cut G U a c = R) (mx : x ∈ cut G S a c) :
    Offset G (cut G S a c) a k W (part G U c x k 1) (part G U c x (k-1) 1) := by
  by_cases h : 0 < G.dist a x
  · obtain ⟨v,mv,ev,dv⟩ := launch T H.g mx h
    have d := (mem_filter.mp mx).2
    right
    refine ⟨v,mv,ev,?_⟩
    rw [part_step T e d k 0,part_step T e d (k-1) 0,part_zero T ev dv,part_zero T ev dv]
    rw [show k-1+1 = k by omega]
    change label G a k W v =
      (num G a (cut G (cut G U a c) v a) (k+1),num G a (cut G (cut G U a c) v a) k)
    rw [eq]
    have same (i : ℕ) (hi : k ≤ i) :
        num G a (cut G W v a) i = num G a (cut G R v a) i := by
      apply num_same
      intro w hw
      have q := L.keep w (hi.trans hw.ge)
      simp only [cut,mem_filter,q]
    exact Prod.ext (same (k+1) (by omega)) (same k le_rfl)
  have := T.connected.dist_eq_zero_iff.mp (show G.dist a x = 0 by omega)
  subst x
  exact .inl ⟨part_end T e k 0,part_end T e (k-1) 0⟩

lemma Face.shifts (T : G.IsTree) (lo : 2 ≤ k) (D : Face G S c W a b Y k r)
    (L : Tone G (cut G S a c) a k (cut G W a c) R)
    (J : Tone G (cut G S b c) b k Y U) :
    ∃ i j p q, Offset G (cut G S a c) a k (cut G W a c) i j ∧
      Offset G (cut G S b c) b k Y p q ∧
      num G a R (k-1) + i = num G b U (k-1) + p ∧ num G a R (k-2) + j = num G b U (k-2) + q := by

  obtain ⟨Z,sub,ra,rb,x,mx,y,my,d,rows⟩ := D.clash T ⟨D.left,L.sub,L.ed,L.tip⟩
    ⟨D.other.g,D.other.ht,J.sub,J.ed⟩ J.tip
  have H := valid_good D.base.good
  refine ⟨_,_,_,_,offsetOf T lo (H.child T D.left.1 D.left.2.1) D.left.2.1 L ra mx,
    offsetOf T lo D.other D.right.2.1 J rb my,?_⟩
  have cmp (i : ℕ) (hi : (k-2) ≤ i) :
      num G a R i + part G Z c x (i+1) 1 =
      num G b U i + part G Z c y (i+1) 1 := by
    have f := two_levels (i:=i+1) T d rows (fun w m => (H.ht w (sub m)).trans (by omega))
    rw [part_zero T D.left.2.1 (mem_filter.mp mx).2,part_zero T D.right.2.1 (mem_filter.mp my).2] at f
    change num G c (cut G Z a c) (i+1) + _ = num G c (cut G Z b c) (i+1) + _ at f
    rw [ra,rb,← num_up (i:=i) L.sub,← num_up (i:=i) J.sub] at f
    exact f
  have ca := cmp (k-1) (by omega)
  have cb := cmp (k-2) le_rfl
  rw [show k-1+1 = k by omega] at ca
  rw [show k-2+1 = k-1 by omega] at cb
  exact ⟨ca,cb⟩

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

lemma linearOffset (T : G.IsTree) (H : Valid G S c (k+1) W) (l : Live G S c (k+1) W z)
    (s : ∀ v, Live G S c (k+1) W v → v = z) (q : num G c W (k+1+1) = r)
    (o : Offset G S c (k+1) W i j) :
    i = 0 ∨ i = r ∧ j = (label G c (k+1) W z).2 := by
  by_cases t : i = 0
  · exact .inl t
  rcases o with g|⟨x,m,e,h⟩
  · exact .inl g.1
  have a : (label G c (k+1) W x).1 = i := congrArg Prod.fst h
  have n := s x ⟨m,e,by omega⟩
  subst x
  right
  refine ⟨?_,(congrArg Prod.snd h).symm⟩
  rw [← a,← num_top_child,sole_top T H l.2.1 s,q]

lemma offsetOne (T : G.IsTree) (H : Valid G S c (k+1) W) (B : FixedB G S c (k+1) W)
    (p : num G c W (k+1+1) ≤ 3) (f : ¬SoleLive G S c (k+1) W)
    (o : Offset G S c (k+1) W i j) :
    i = 0 ∨ i = 1 ∧ ∃ v, Live G S c (k+1) W v ∧ (label G c (k+1) W v).2 = j := by
  by_cases t : i = 0
  · exact .inl t
  rcases o with g|⟨x,m,e,h⟩
  · exact .inl g.1
  have a : (label G c (k+1) W x).1 = i := congrArg Prod.fst h
  have l : Live G S c (k+1) W x := ⟨m,e,by omega⟩
  have n : ¬∀ v, Live G S c (k+1) W v → v = x := fun s => f ⟨x,l,s⟩
  push Not at n
  obtain ⟨v,u,d⟩ := n
  exact .inr ⟨a.symm.trans (thinSplit T H B p l u d.symm),x,l,congrArg Prod.snd h⟩

lemma gridChoice {cx cy r m : ℕ} (lo : 2 ≤ r) (hi : r ≤ 3) (caseY : m = r ∨ m = 1)
    (hit : ∀ u v : ℕ, u ≤ 1 → v ≤ 1 →
      ∃ x y i j : ℕ, x+u = cx ∧ y+v = cy ∧ (i = 0 ∨ i = r) ∧ (j = 0 ∨ j = m) ∧ x+i = y+j) :
    r = 2 ∧ m = 1 ∧ ∃ u ≤ 1, cy + u = cx + 1 := by
  obtain ⟨_,_,_,_,a,b,c,d,e⟩ := hit 0 0 (by decide) (by decide)
  obtain ⟨_,_,_,_,f,g,h,l,n⟩ := hit 1 0 (by decide) (by decide)
  obtain ⟨_,_,_,_,p,q,s,t,z⟩ := hit 0 1 (by decide) (by decide)
  have dt : r = 2 ∧ m = 1 ∧ (cy = cx ∨ cy = cx+1) := by omega
  refine ⟨dt.1,dt.2.1,?_⟩
  rcases dt.2.2 with k|k
  · exact ⟨1,le_rfl,by omega⟩
  exact ⟨0,by decide,by omega⟩

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

variable {Y : Finset V}

set_option maxHeartbeats 650000 in
lemma Face.noSmall (T : G.IsTree) (D : Face G S c W a b Y (k+1) r) (lo : 2 ≤ k+1)
    (s : SoleLive G (cut G S a c) a (k+1) (cut G W a c)) (u : 2 ≤ r) (v : r ≤ 3) :
    False := by
  have H := (valid_good D.base.good).child T D.left.1 D.left.2.1
  have x := (num_top_child (k+1)).trans D.low
  obtain ⟨A,B⟩ := D.fixed T
  obtain ⟨cx,dx,F⟩ := smallFree T H (by omega) (by omega) (.inr A) lo
  have y := D.two
  obtain ⟨cy,dy,K⟩ := smallFree T D.other (by omega) (by omega) (.inr B) lo
  obtain ⟨z,l,only⟩ := s
  have g : ∃ m, (m = r ∨ m = 1) ∧
      ∀ i j, Offset G (cut G S b c) b (k+1) Y i j → (i = 0 ∨ i = m) ∧
        (i = 1 → ∃ t, Live G (cut G S b c) b (k+1) Y t ∧ (label G b (k+1) Y t).2 = j) := by
    by_cases so : SoleLive G (cut G S b c) b (k+1) Y
    · obtain ⟨p,o,t⟩ := so
      refine ⟨r,.inl rfl,?_⟩
      intro i j h
      have := linearOffset T D.other o t y h
      exact ⟨by omega,fun _ => False.elim (by omega)⟩
    refine ⟨1,.inr rfl,?_⟩
    intro i j h
    rcases offsetOne T D.other B (by omega) so h with e|⟨e,f⟩
    · exact ⟨.inl e,fun _ => False.elim (by omega)⟩
    exact ⟨.inr e,fun _ => f⟩
  obtain ⟨m,p,t⟩ := g
  have f : r = 2 ∧ m = 1 ∧ ∃ i ≤ 1, cy + i = cx + 1 := by
    apply gridChoice u v p
    intro i j h e
    obtain ⟨R,G,q,_⟩ := F i 0 h (by decide)
    obtain ⟨U,J,w,_⟩ := K j 0 e (by decide)
    obtain ⟨α,β,γ,δ,o,n,j,_⟩ := D.shifts T lo G J
    have b := linearOffset T H l only x o
    exact ⟨_,_,α,γ,q,w,by omega,(t _ _ n).1,j⟩
  obtain ⟨two,one,i,hi,d⟩ := f
  have force (j e : ℕ) (hj : j ≤ 1) (he : e ≤ 1) :
      ∃ w, Live G (cut G S b c) b (k+1) Y w ∧
        dx + (label G a (k+1) (cut G W a c) z).2 + e =
          dy + (label G b (k+1) Y w).2 + j := by
    obtain ⟨R,G,q,r'⟩ := F i j hi hj
    obtain ⟨U,J,w,s'⟩ := K 0 e (by decide) he
    obtain ⟨α,β,γ,δ,o,n,h,eq⟩ := D.shifts T lo G J
    have top := linearOffset T H l only x o
    have a' := (t _ _ n).1
    have pos : γ = 1 ∧ α = r := by omega
    have b' := top.resolve_left (by omega)
    obtain ⟨c',l',u'⟩ := (t _ _ n).2 pos.1
    refine ⟨c',l',?_⟩
    rw [u',← b'.2]
    omega
  obtain ⟨x1,l1,f1⟩ := force 1 0 le_rfl (by decide)
  obtain ⟨x2,l2,f2⟩ := force 0 0 (by decide) (by decide)
  obtain ⟨x3,l3,f3⟩ := force 0 1 (by decide) le_rfl
  obtain ⟨_,_,cover⟩ := splitPair T D.other (y.trans two) l1 l2 (by rintro rfl; omega)
  rcases cover x3 l3 with e|e <;> rw [e] at f3 <;> omega

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

lemma minimumFour (T : G.IsTree) (lo : 5 ≤ k+1) (H : Shortage G S c (k+1+1) W)
    (P : Pattern G S c (k+1+1) W) (small : Forks G S) (loss : Loss G S c (k+1+1))
    (lx : Live G S c (k+1+1) W x) (ly : Live G S c (k+1+1) W y)
    (lt : (label G c (k+1+1) W x).1 < (label G c (k+1+1) W y).1) :
    4 ≤ (label G c (k+1+1) W x).1 := by
  obtain ⟨p,f⟩ := P x y lx ly lt
  obtain ⟨b,R,n,l,J,q⟩ := rival T H small loss lx
  have D : Face G S c W x b R (k+1) (label G c (k+1+1) W x).1 :=
    ⟨H,lx,l,n,rfl,fun v m i => by rw [f v m i]; exact lt,J,lx.2.2,q⟩
  have S0 := longOf T lo H P small loss lx ly lt
  by_contra! h
  exact D.noSmall T (by omega) (S0.sole T (by decide)) p (by omega)

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

variable {A : Finset V}

lemma StemBudget.shared (T : G.IsTree) (M : StemBudget G A S c k W j) (i : ℕ)
    (bound : i+j ≤ 5) (ht : i ≤ k) :
    ∃ z ∈ S, G.dist c z = i ∧ ∀ x ∈ W, G.dist c x = k+1 → G.dist z x+i = k+1 := by
  induction i generalizing k j S c W with
  | zero =>
    exact ⟨c,M.valid.g.1,by simp,fun x _ h => by simpa using h⟩
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a,l,s⟩ := M.sole T (by omega)
      obtain ⟨z,m,d,q⟩ := ih (M.child T l s) (by omega) (by omega)
      obtain ⟨t,h⟩ := mem_filter.mp m
      refine ⟨z,t,by omega,?_⟩
      intro x w p
      obtain ⟨v,u,e,g⟩ := launch T M.valid.g (M.valid.sw w) (by omega)
      rw [s v ⟨u,e,pos.mpr ⟨x,w,g,p⟩⟩] at g
      have := q x (mem_filter.mpr ⟨w,g⟩) (by omega)
      omega

lemma commonSix (T : G.IsTree) (lo : 5 ≤ k) (H : Shortage G S c (k+1) W)
    (P : Pattern G S c (k+1) W) (small : Forks G S) (loss : Loss G S c (k+1))
    (lx : Live G S c (k+1) W x) (ly : Live G S c (k+1) W y)
    (lt : (label G c (k+1) W x).1 < (label G c (k+1) W y).1) :
    ∃ z ∈ S, G.dist c z = 6 ∧ ∀ v ∈ cut G W x c, G.dist c v = k+1+1 → G.dist z v+6 = k+1+1 := by
  obtain ⟨z,m,d,p⟩ := (longOf T lo H P small loss lx ly lt).shared T 5 (by decide) lo
  obtain ⟨s,q⟩ := mem_filter.mp m
  refine ⟨z,s,by omega,?_⟩
  intro v t e
  have := (mem_filter.mp t).2
  have := p v t (by omega)
  omega

end MixedEight
end

section
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight

lemma arrangement (T : G.IsTree) (lo : 8 ≤ k) (H : Shortage G S c k W)
    (P : Pattern G S c k W) (small : Forks G S) (loss : Loss G S c k)
    (lx : Live G S c k W x) (ly : Live G S c k W y)
    (lt : (label G c k W x).1 < (label G c k W y).1) :
    4 ≤ (label G c k W x).1 ∧
      ∃ z ∈ S, G.dist c z = 6 ∧ ∀ v ∈ cut G W x c, G.dist c v = k+1 → G.dist z v+6 = k+1 := by
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1+1 := ⟨k-2,by omega⟩
  exact ⟨minimumFour T (by omega) H P small loss lx ly lt,MixedEight.commonSix T (by omega) H P small loss lx ly lt⟩

def BeforeShape (k : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (c : V),
  let d := G.dist
  let h := k+1
  let side := fun (A : Finset V) a b => A.filter fun x => d a x+1 = d b x
  let row := fun (R : Finset V) x => R.val.map (d x)
  let ed := fun (A : Finset V) a (W : Finset V) =>
    ∀ x ∈ A, ∀ y ∈ A, d a x = d a y → row W x = row W y → x = y
  let tall := fun b => b ∈ S ∧ G.Adj c b ∧ ∃ z ∈ side S b c, d c z = h
  let sat := fun (R : Finset V) => ∀ z ∈ S, d c z = h → ∀ p, G.Adj p z → d c p = k →
    ∃ v ∈ R, G.Adj p v ∧ d c v = h
  let g := fun (A : Finset V) a => a ∈ A ∧ ∀ x ∈ A, ∀ y, d a y+d y x = d a x → y ∈ A
  let ht := fun (A : Finset V) a i => (∀ x ∈ A, d a x ≤ i) ∧ ∃ x ∈ A, d a x = i
  G.IsTree → 2 ≤ k → g S c →
  (∀ A : Finset V, A.card < S.card → ∀ a i, g A a → ht A a (i+1) →
    (∃ R ⊆ A, ed A a R) →
    (∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ (∃ x ∈ R, d a x = i+1) ∧
      R.card+(i+1) ≤ A.card ∧ (i+1+1 < A.card → R.card+(i+1) < A.card)) ∧
    ((∃ b ∈ A, G.Adj a b ∧ ht (side A a b) a (i+1) ∧ ht (side A b a) b i) →
      ∃ R ⊆ A, a ∉ R ∧ ed A a R ∧ R.card+2*(i+1) ≤ A.card+1)) →
  (∀ x ∈ S, d c x ≤ h) → (∃ a b t, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ tall a ∧ tall b ∧ tall t) →
  (∀ R ⊆ S, ed S c R → sat R) →
  (∀ b, tall b → ∀ U ⊆ side S b c, ed (side S b c) b U →
    (∃ w ∈ U, k ≤ d c w) ∧
    ∀ W ⊆ side S c b, ed (side S c b) c W →
    (¬sat (W ∪ U) ∨ W.card+U.card+2*h ≤ S.card+1) →
    ∃ a ∈ S, G.Adj c a ∧ a ≠ b ∧
      ∀ i : ℕ, (∀ w ∈ side W a c ∪ U, d c w % 2 = i % 2 → d c w ≤ i) →
        (row (side W a c) c).count i = (row U c).count i) →
  ∀ W ⊆ S, ed S c W →
  (¬ ∃ x ∈ S, ∃ y ∈ S, d c x = k ∧ d c y = k ∧ d x y = 2*k ∧
    ∀ w ∈ W, d c w = h → d x w = k+h ∧ d y w = k+h) →
  let p := fun b => (row (side W b c) c).count h
  let shape := ∀ a b,tall a→ tall b→ p a<p b→
    4≤p a∧(∀ v,tall v→ v≠a→ p v=p b)∧
    ∃ z∈S,d c z=6∧∀ x∈side W a c,d c x=h→ d z x+6=h
  (k=7 ∨ (8≤k ∧ ¬shape))→
  ∃ U ⊆ S, c ∉ U ∧ (∀ x ∈ S, d c x = h → (x ∈ U ↔ x ∈ W)) ∧
    (∀ x ∈ S, ∀ y ∈ S, d c x ≤ k → d c x = d c y → row U x = row U y → x = y) ∧
    U.card+2*h ≤ S.card+1

end

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace Exchange
open ThinSix

omit [DecidableEq V] in
lemma inheritSat (T : G.IsTree) (e : G.Adj c b)
    (sat : Parent1908.Sat G S c (k+1) W) :
    Parent1908.Sat G (cut G S b c) b k (cut G W b c) := by
  intro z mz dz p ep dp
  have dc : G.dist c z = k+1+1 := by have := (mem_filter.mp mz).2; omega
  obtain ⟨v,m,q,eq,ev,dq⟩ := Parent1908.redirect T (by omega) e sat mz dc
  have cp : G.dist c p = k+1 := by
    have := T.connected.dist_triangle (u:=c) (v:=b) (w:=p)
    have := T.connected.dist_triangle (u:=c) (v:=p) (w:=z)
    have := dist_eq_one_iff_adj.mpr e
    have := dist_eq_one_iff_adj.mpr ep
    omega
  obtain rfl := unique_adj_dist_lt T (r:=c) ep.symm eq.symm (by omega) (by omega)
  obtain ⟨mv,dv⟩ := mem_filter.mp m
  exact ⟨v,mv,ev,by have := (mem_filter.mp mv).2; omega⟩

lemma breadthOf (T : G.IsTree) (H : Valid G S c (k+1) W) :
    num G c W (k+1+1) = ∑ a ∈ kids G S c, (label G c (k+1) W a).1 := by
  let Y := fun a => layer G a (k+1) (cut G W a c)
  have e : layer G c (k+1+1) W = (kids G S c).biUnion Y := by
    ext x
    constructor
    · intro m
      obtain ⟨s,d⟩ := mem_filter.mp m
      obtain ⟨a,ma,ea,da⟩ := launch T H.g (H.sw s) (by omega)
      exact mem_biUnion.mpr ⟨a,inK.mpr ⟨ma,ea⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨s,da⟩,by omega⟩⟩
    intro m
    obtain ⟨a,_,h⟩ := mem_biUnion.mp m
    obtain ⟨z,d⟩ := mem_filter.mp h
    obtain ⟨s,f⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨s,by omega⟩
  rw [num_card,e,card_biUnion (child_disj T (Y:=Y)
    (fun _ _ => (filter_subset _ _).trans (filter_subset_filter _ H.sw)))]
  exact sum_congr rfl fun _ _ => (num_card.symm.trans (num_top_child k))

omit [DecidableEq V] in
lemma balance (T : G.IsTree) (e : G.Adj c a) (da : G.dist a x + 1 = G.dist c x)
    (fix : cut G R a c = cut G W a c) :
    R.val.map (G.dist x) + W.val.map (fun v => G.dist c x + G.dist c v) =
    W.val.map (G.dist x) + R.val.map (fun v => G.dist c x + G.dist c v) := by
  have out (A : Finset V) : (cut G A c a).val.map (G.dist x) =
      (cut G A c a).val.map (fun v => G.dist c x + G.dist c v) := by
    refine Multiset.map_congr rfl fun v h => ?_
    rw [SimpleGraph.dist_comm (u:=x),across T e (mem_filter.mp h).2 da]
    omega
  have sp (A : Finset V) : A.val = (cut G A c a).val + (cut G A a c).val :=
    descentSplit T e A
  rw [sp R,sp W,fix,Multiset.map_add,Multiset.map_add,Multiset.map_add,Multiset.map_add,
    out R,out W]
  ac_rfl

omit [DecidableEq V] in
lemma copyPair (T : G.IsTree) (ed : ED G S c W) (ea : G.Adj c a) (eb : G.Adj c b)
    (mx : x ∈ S) (my : y ∈ S) (da : G.dist a x + 1 = G.dist c x)
    (db : G.dist b y + 1 = G.dist c y) (d : G.dist c x = G.dist c y)
    (rows : R.val.map (G.dist x) = R.val.map (G.dist y))
    (fa : cut G R a c = cut G W a c) (fb : cut G R b c = cut G W b c) : x = y := by
  have h := balance T ea da fa
  rw [d,rows,balance T eb db fb] at h
  exact ed x mx y my d (add_right_cancel h.symm)

lemma combine (T : G.IsTree) (H : Valid G S c (k+1) W) (L : Valid G S c (k+1) U)
    (p : V → Prop)
    (sep : ∀ a ∈ kids G S c, ∀ b ∈ kids G S c, p a → ¬ p b →
      (label G c (k+1) W a).1 ≠ (label G c (k+1) U b).1) :
    ∃ R, Valid G S c (k+1) R ∧ ∀ a ∈ kids G S c,
      (p a → cut G R a c = cut G W a c) ∧ (¬ p a → cut G R a c = cut G U a c) := by
  classical
  let Y := fun a => cut G (if p a then W else U) a c
  let R := (kids G S c).biUnion Y
  have sr : R ⊆ S := by
    intro x m
    obtain ⟨a,_,h⟩ := mem_biUnion.mp m
    have i : (if p a then W else U) ⊆ S := by split; exact H.sw; exact L.sw
    exact i (mem_filter.mp h).1
  have same (a) (ma : a ∈ kids G S c) : cut G R a c = Y a := by
    ext x
    rw [cut,mem_filter]
    constructor
    · rintro ⟨h,d⟩
      obtain ⟨v,mv,n⟩ := mem_biUnion.mp h
      obtain rfl := ThinSix.distinct T ma mv d (mem_filter.mp n).2
      exact n
    exact fun m => ⟨mem_biUnion.mpr ⟨a,ma,m⟩,(mem_filter.mp m).2⟩
  have high (a) (m : a ∈ kids G S c) (h : p a) : cut G R a c = cut G W a c := by
    rw [same a m]; simp [Y,h]
  have low (a) (m : a ∈ kids G S c) (h : ¬ p a) : cut G R a c = cut G U a c := by
    rw [same a m]; simp [Y,h]
  refine ⟨R,⟨H.g,H.ht,sr,?_⟩,fun a m => ⟨high a m,low a m⟩⟩
  intro x mx y my d rows
  by_cases z : G.dist c x = 0
  · exact (T.connected.dist_eq_zero_iff.mp z).symm.trans
      (T.connected.dist_eq_zero_iff.mp (d.symm.trans z))
  obtain ⟨a,sa,ea,da⟩ := launch T H.g mx (by omega)
  obtain ⟨b,sb,eb,db⟩ := launch T H.g my (by omega)
  have ma := (inK (G:=G) (c:=c) (S:=S) (a:=a)).mpr ⟨sa,ea⟩
  have mb := (inK (G:=G) (c:=c) (S:=S) (a:=b)).mpr ⟨sb,eb⟩
  have q : num G c (cut G R a c) (k+1+1) = num G c (cut G R b c) (k+1+1) :=
    descentBin (W:=R) (k:=k+1) T ea eb da db (fun _ w => H.ht _ (sr w)) d rows _ (by omega)
  by_cases pa : p a <;> by_cases pb : p b
  · exact copyPair T H.ed ea eb mx my da db d rows (high a ma pa) (high b mb pb)
  · rw [high a ma pa,low b mb pb] at q
    exact (sep a ma b mb pa pb q).elim
  · rw [low a ma pa,high b mb pb] at q
    exact (sep b mb a ma pb pa q.symm).elim
  exact copyPair T L.ed ea eb mx my da db d rows (low a ma pa) (low b mb pb)

end Exchange
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace Exchange
open ThinSix

noncomputable abbrev tip (G : SimpleGraph V) (c : V) (k : ℕ) (W : Finset V) (a : V) :=
  (label G c (k+1) W a).1

lemma replaceOne (T : G.IsTree) (H : Valid G S c (k+1) U)
    (e : G.Adj c b) (J : Valid G (cut G S b c) b k R)
    (avoid : ∀ a ∈ kids G S c, a ≠ b → tip G c k U a ≠ num G b R (k+1)) :
    ∃ Q, Valid G S c (k+1) Q ∧
      num G c Q (k+1+1) = num G c (cut G U c b) (k+1+1) + num G b R (k+1) := by
  let Q := splice G c b U R
  have sq : Q ⊆ S := move_sub H.sw J.sw
  refine ⟨Q,⟨H.g,H.ht,sq,?_⟩,toneCount T e J.sw⟩
  by_contra bad
  obtain ⟨a,m,f,n,⟨x,mx,y,my,d,rows⟩,_⟩ :=
    insertBlocked T e H.g (filter_subset_filter _ H.sw) J.sw (H.outside T e) J.ed bad
  have h : num G c (cut G Q a c) (k+1+1) = num G c (cut G Q b c) (k+1+1) :=
    descentBin (W:=Q) (k:=k+1) T f e (mem_filter.mp mx).2 (mem_filter.mp my).2
      (fun _ w => H.ht _ (sq w)) d rows _ (by omega)
  unfold Q at h
  rw [move_other T e f n J.sw,move_at J.sw,← num_up J.sw] at h
  exact avoid a (inK.mpr ⟨m,f⟩) n h

-- Switch the chosen direction and every peer whose low count equals the chosen high count.
lemma step (T : G.IsTree) (H : Valid G S c (k+1) W) (L : Valid G S c (k+1) U)
    (dom : ∀ a ∈ kids G S c, tip G c k U a ≤ tip G c k W a)
    (mb : b ∈ kids G S c)
    (big : ∀ a ∈ kids G S c, tip G c k U a < tip G c k W a →
      tip G c k W a ≤ tip G c k W b) :
    ∃ R, Valid G S c (k+1) R ∧ tip G c k R b = tip G c k W b ∧
      ∀ a ∈ kids G S c, a ≠ b → tip G c k R a = tip G c k U a := by
  let f := tip G c k W
  let g := tip G c k U
  let p := fun a => a = b ∨ g a = f b
  have same (a) (m : a ∈ kids G S c) (h : p a) : f a = f b := by
    rcases h with rfl|h
    · rfl
    have d : g a ≤ f a := dom a m
    by_contra n
    have l : g a < f a := by omega
    have : f a ≤ f b := big a m l
    omega
  obtain ⟨R,J,q⟩ := combine T H L p (fun a ma v _ ha hv h =>
    hv (.inr ((show g v = f a from h.symm).trans (same a ma ha))))
  have copy (a) (m : a ∈ kids G S c) (h : p a) : tip G c k R a = f a :=
    congrArg (fun A => num G c A (k+1+1)) ((q a m).1 h)
  refine ⟨R,J,copy b mb (.inl rfl),?_⟩
  intro a m n
  by_cases h : p a
  · exact (copy a m h).trans ((same a m h).trans (Or.resolve_left h n).symm)
  exact congrArg (fun A => num G c A (k+1+1)) ((q a m).2 h)

lemma stepCount (T : G.IsTree) (L : Valid G S c (k+1) U) (J : Valid G S c (k+1) R)
    (mb : b ∈ kids G S c)
    (rest : ∀ a ∈ kids G S c, a ≠ b → tip G c k R a = tip G c k U a) :
    num G c R (k+1+1) = num G c (cut G U c b) (k+1+1) + tip G c k R b := by
  let A := kids G S c
  have sum (X) (D : Valid G S c (k+1) X) :
      (∑ a ∈ A.erase b, tip G c k X a) + tip G c k X b = num G c X (k+1+1) :=
    (sum_erase_add A (tip G c k X) mb).trans (breadthOf T D).symm
  have h : (∑ a ∈ A.erase b, tip G c k R a) = ∑ a ∈ A.erase b, tip G c k U a :=
    sum_congr rfl fun a m => rest a (mem_of_mem_erase m) (mem_erase.mp m).1
  have v : num G c U (k+1+1) = num G c (cut G U c b) (k+1+1) + tip G c k U b :=
    split_num T (inK.mp mb).2 _
  rw [← sum R J,h,add_right_cancel ((sum U L).trans v)]

end Exchange
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace Exchange
open ThinSix

def cost (Z : Finset ℕ) := ∑ z ∈ Z, z

def expense (A : Finset V) (g : V → ℕ) (t : ℕ) := ∑ a ∈ A.filter (fun a => g a < t), g a

lemma breakCost {Z : Finset ℕ} {t : ℕ} (m : t ∈ Z) :
    cost (Z.filter (· < t)) + t + cost (Z.filter (t < ·)) ≤ cost Z := by
  have b := sum_filter_add_sum_filter_not Z (fun x => x < t) (fun x => x)
  let A := Z.filter fun x => ¬ x < t
  have ma : t ∈ A := mem_filter.mpr ⟨m,by omega⟩
  have sub : Z.filter (t < ·) ⊆ A.erase t := by
    intro a m
    obtain ⟨ma,h⟩ := mem_filter.mp m
    exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨ma,by omega⟩⟩
  have q : cost (Z.filter (t < ·)) + t ≤ cost A :=
    (Nat.add_le_add_right (sum_le_sum_of_subset (f:=fun x => x) sub) t).trans
      (sum_erase_add A (fun x => x) ma).le
  change cost (Z.filter (· < t)) + cost A = cost Z at b
  omega

lemma imageBound {α : Type} [DecidableEq α] (A : Finset α) (g : α → ℕ) :
    cost (A.image g) ≤ ∑ a ∈ A, g a := by
  unfold cost
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A h ih =>
    rw [image_insert,sum_insert h]
    by_cases u : g a ∈ A.image g
    · rw [insert_eq_of_mem u]; omega
    rw [sum_insert u]; exact Nat.add_le_add_left ih _

lemma account {A : Finset V} {g : V → ℕ} {t m s : ℕ} {Z : Finset ℕ}
    (mb : b ∈ A) (l : g b < m) (q : m ≤ t) :
    g b + cost (((A.filter (fun a => g a < m)).erase b).image g ∪
      Z.image (fun z => z - s)) ≤ expense A g t + cost Z := by
  let C := A.filter fun a => g a < m
  let X := (C.erase b).image g
  let Y := Z.image (fun z => z - s)
  have u : cost (X ∪ Y) + cost (X ∩ Y) = cost X + cost Y :=
    sum_union_inter (s₁:=X) (s₂:=Y) (f:=fun x => x)
  have x : cost X + g b ≤ expense A g t := by
    have sub : C ⊆ A.filter fun a => g a < t := fun _ ma =>
      mem_filter.mpr ⟨(mem_filter.mp ma).1,lt_of_lt_of_le (mem_filter.mp ma).2 q⟩
    exact (Nat.add_le_add_right (imageBound (C.erase b) g) (g b)).trans
      ((sum_erase_add C g (mem_filter.mpr ⟨mb,l⟩)).le.trans (sum_le_sum_of_subset sub))
  have y : cost Y ≤ cost Z := (imageBound Z (fun z => z - s)).trans
    (sum_le_sum fun z _ => Nat.sub_le z s)
  change g b + cost (X ∪ Y) ≤ _
  omega

end Exchange
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace Exchange
open ThinSix

lemma carry {A : Finset V} {g r : V → ℕ} {i t u : ℕ}
    (mb : b ∈ A) (gb : g b < u) (rb : r b = u) (ui : u ≤ i)
    (rest : ∀ a ∈ A, a ≠ b → r a = g a)
    (saved : expense A g i + t * i ≤ ∑ a ∈ A, g a) :
    expense A r u + (t+1) * u ≤ ∑ a ∈ A, r a := by
  have e : expense A r u + g b ≤ expense A g i := by
    let X := A.filter (fun a => r a < u)
    let Y := A.filter (fun a => g a < i)
    have q (a) (h : a ∈ X) : a ≠ b := by
      rintro rfl
      have := (mem_filter.mp h).2
      omega
    have sub : X ⊆ Y.erase b := by
      intro a h
      obtain ⟨m,d⟩ := mem_filter.mp h
      rw [rest a m (q a h)] at d
      exact mem_erase.mpr ⟨q a h,mem_filter.mpr ⟨m,d.trans_le ui⟩⟩
    have eq : (∑ a ∈ X, r a) = ∑ a ∈ X, g a :=
      sum_congr rfl fun a h => rest _ (mem_filter.mp h).1 (q a h)
    unfold expense
    rw [eq]
    exact (Nat.add_le_add_right (sum_le_sum_of_subset sub) _).trans
      (sum_erase_add Y g (mem_filter.mpr ⟨mb,gb.trans_le ui⟩)).le
  have z : (∑ a ∈ A.erase b, r a) = ∑ a ∈ A.erase b, g a :=
    sum_congr rfl fun a m => rest a (mem_of_mem_erase m) (mem_erase.mp m).1
  rw [← sum_erase_add A g mb] at saved
  rw [← sum_erase_add A r mb, z, Nat.succ_mul]
  have := Nat.mul_le_mul_left t ui
  omega

lemma atOne (L : ℕ) : L+2 ≤ 2^(L+1) := by
  induction L with
  | zero => decide
  | succ L ih => rw [pow_succ]; omega

lemma mergeScale {L t q w u i j E F x y z : ℕ}
    (qu : q ≤ u) (pos : 0 < u) (ui : u ≤ i)
    (budget : F + (t+1)*u ≤ j) (fee : x + j + y ≤ z)
    (front : ∀ l : ℕ, (l+2)*q ≤ 2*(E+x) + 2^(l+1))
    (back : ∀ l t' : ℕ, t' ≤ t+1 →
      (l+2+t')*w ≤ 2*(F+y) + 2^(l+1) + t'*u) :
    (L+2+t)*(q+w) ≤ 2*(E+z) + 2^(L+1) + t*i := by
  have uq := Nat.mul_le_mul_left t qu
  rw [Nat.succ_mul] at budget
  cases L with
  | zero =>
    have a := front 0
    have b := back 0 t (by omega)
    rw [Nat.mul_add,Nat.add_mul]
    simp only [Nat.zero_add, pow_one] at *
    omega
  | succ L =>
    have a := front L
    have b := back L (t+1) le_rfl
    rw [Nat.succ_mul t u,show L+2+(t+1) = L+1+2+t by omega] at b
    rw [Nat.mul_add,show L+1+2+t = L+2+(t+1) by omega,Nat.add_mul,
      Nat.succ_mul t q,show L+2+(t+1) = L+1+2+t by omega,pow_succ _ (L+1)]
    omega

end Exchange
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace Exchange
open ThinSix

/-- Z covers all attainable deepest counts strictly between the two given witnesses. -/
def Cover (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W U : Finset V)
    (Z : Finset ℕ) : Prop :=
  ∀ R, Valid G S c k R → num G c U (k+1) < num G c R (k+1) →
    num G c R (k+1) < num G c W (k+1) → num G c R (k+1) ∈ Z

def ScaleGoal (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ {S : Finset V} {c : V} {W U : Finset V} {Z : Finset ℕ},
    Valid G S c k W → Parent1908.Sat G S c k W → Valid G S c k U → Cover G S c k W U Z →
    ∀ l : ℕ, (l+2)*(num G c W (k+1) - num G c U (k+1)) ≤
      2*(num G c U (k+1) + cost Z) + 2^(l+1)

lemma pay (T : G.IsTree) (ih : ScaleGoal G k) (H : Valid G S c (k+1) W)
    (sat : Parent1908.Sat G S c (k+1) W) (L : Valid G S c (k+1) U)
    {Z : Finset ℕ} (cover : Cover G S c (k+1) W U Z)
    (mb : b ∈ kids G S c) (lt : tip G c k U b < tip G c k W b)
    (q : tip G c k W b ≤ i)
    (next : j = num G c (cut G U c b) (k+1+1) + tip G c k W b)
    (le : j ≤ num G c W (k+1+1)) :
    ∀ l : ℕ, (l+2)*(j - num G c U (k+1+1)) ≤
      2*(expense (kids G S c) (tip G c k U) i + cost (Z.filter (· < j))) + 2^(l+1) := by
  intro l
  let g := tip G c k U
  let m := tip G c k W b
  let s := num G c (cut G U c b) (k+1+1)
  let B := ((kids G S c).filter (fun a => g a < m)).erase b
  let Y := (Z.filter (· < j)).image (fun z => z - s)
  obtain ⟨sb,eb⟩ := inK.mp mb
  have old : num G c U (k+1+1) = s + g b := split_num T eb _
  have st : j = s + m := next
  have hl : Cover G (cut G S b c) b k (cut G W b c) (cut G U b c) (B.image g ∪ Y) := by
    intro R D l u
    rw [num_top_child] at l u
    change g b < num G b R (k+1) at l
    change num G b R (k+1) < m at u
    by_cases z : num G b R (k+1) ∈ B.image g
    · exact mem_union.mpr (.inl z)
    obtain ⟨Q,J,t⟩ := replaceOne T L eb D (fun a ma n h => z (mem_image.mpr
      ⟨a,mem_erase.mpr ⟨n,mem_filter.mpr ⟨ma,show g a < m from lt_of_eq_of_lt h u⟩⟩,h⟩))
    change num G c Q (k+1+1) = s + num G b R (k+1) at t
    have mem := cover Q J (by omega) (by omega)
    exact mem_union.mpr (.inr (mem_image.mpr
      ⟨_,mem_filter.mpr ⟨mem,by omega⟩,show num G c Q (k+1+1) - s = _ by omega⟩))
  have h := ih (H.child T sb eb) (inheritSat T eb sat) (L.child T sb eb) hl l
  rw [num_top_child,num_top_child] at h
  change (l+2)*(m - g b) ≤ 2*(g b + cost (B.image g ∪ Y)) + 2^(l+1) at h
  have w : g b + cost (B.image g ∪ Y) ≤ expense (kids G S c) g i + cost (Z.filter (· < j)) :=
    account (Z:=Z.filter (· < j)) (s:=s) (g:=g) mb lt q
  rw [show j - num G c U (k+1+1) = m - g b by omega]
  change (l+2)*(m - g b) ≤ 2*(expense (kids G S c) g i + cost (Z.filter (· < j))) + 2^(l+1)
  omega

-- Previously switched children retain enough mass above the new cutoff
-- to increase the coefficient of the remaining difference by one.
set_option maxHeartbeats 1200000 in
lemma climb (T : G.IsTree) (ih : ScaleGoal G k) (H : Valid G S c (k+1) W)
    (sat : Parent1908.Sat G S c (k+1) W) (L : Valid G S c (k+1) U)
    {Z : Finset ℕ} (cover : Cover G S c (k+1) W U Z)
    (cutoff : ∀ a ∈ kids G S c, tip G c k U a < tip G c k W a → tip G c k W a ≤ i)
    (d : ℕ) (de : d = num G c W (k+1+1) - num G c U (k+1+1))
    (l t : ℕ) (saved : expense (kids G S c) (tip G c k U) i + t*i ≤ num G c U (k+1+1)) :
    (l+2+t)*d ≤ 2*(expense (kids G S c) (tip G c k U) i + cost Z) + 2^(l+1) + t*i := by
  induction d using Nat.strong_induction_on generalizing U i Z l t with
  | h d ihd =>
    let A := kids G S c
    let f := tip G c k W
    let g := tip G c k U
    let F := A.filter fun a => g a < f a
    have dom {X} (J : Valid G S c (k+1) X) (a) (ma : a ∈ A) :
        tip G c k X a ≤ f a :=
      cap_count T (by omega) (inK.mp ma).2 H.ht sat Subset.rfl J.sw J.ed
    by_cases lt : num G c U (k+1+1) < num G c W (k+1+1)
    case neg => rw [show d = 0 by omega, Nat.mul_zero]; exact Nat.zero_le _
    have ne : F.Nonempty := by
      by_contra empty
      apply lt.not_ge
      rw [breadthOf T H,breadthOf T L]
      exact sum_le_sum fun a ma => le_of_not_gt fun l => empty ⟨a,mem_filter.mpr ⟨ma,l⟩⟩
    obtain ⟨b,mb,upper⟩ := exists_max_image F f ne
    obtain ⟨ba,bg⟩ := mem_filter.mp mb
    have high (a) (ma : a ∈ A) (l : g a < f a) : f a ≤ f b :=
      upper a (mem_filter.mpr ⟨ma,l⟩)
    obtain ⟨R,J,hb,rest⟩ := step T H L (dom L) ba high
    have up : num G c R (k+1+1) ≤ num G c W (k+1+1) := by
      rw [breadthOf T J,breadthOf T H]
      exact sum_le_sum (dom J)
    have next := stepCount T L J ba rest
    rw [hb] at next
    have h := pay T ih H sat L cover ba bg (cutoff b ba bg) next up
    have old : num G c U (k+1+1) = num G c (cut G U c b) (k+1+1) + g b :=
      split_num T (inK.mp ba).2 _
    change g b < tip G c k W b at bg
    have more : num G c U (k+1+1) < num G c R (k+1+1) := by omega
    have qu : num G c R (k+1+1) - num G c U (k+1+1) ≤ tip G c k W b := by omega
    have ui := cutoff b ba bg
    rcases up.eq_or_lt with eq|less
    · have hZ : cost (Z.filter (· < num G c R (k+1+1))) ≤ cost Z :=
        sum_le_sum_of_subset (filter_subset _ _)
      have h1 := h l
      rw [show num G c R (k+1+1) - num G c U (k+1+1) = d by omega] at h1
      have h2 := Nat.mul_le_mul_left t (show d ≤ i by omega)
      rw [Nat.add_mul]
      omega
    have ca : Cover G S c (k+1) W R (Z.filter (num G c R (k+1+1) < ·)) :=
      fun X D l u => mem_filter.mpr ⟨cover X D (more.trans l) u,l⟩
    have bound (a) (ma : a ∈ A) (n : tip G c k R a < tip G c k W a) : tip G c k W a ≤ f b := by
      by_cases v : a = b
      · subst a; exact le_rfl
      rw [rest a ma v] at n
      exact high a ma n
    have fund := carry (r:=tip G c k R) ba bg hb ui rest (saved.trans (breadthOf T L).le)
    rw [← breadthOf T J] at fund
    rw [show d = (num G c R (k+1+1) - num G c U (k+1+1)) +
      (num G c W (k+1+1) - num G c R (k+1+1)) by omega]
    refine mergeScale qu (by omega) ui fund (breakCost (cover R J more less)) h ?_
    intro l' t' ht
    exact ihd _ (by omega) J ca bound rfl l' t'
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _).trans fund)

theorem dyadic (T : G.IsTree) (k : ℕ) : ScaleGoal G k := by
  induction k with
  | zero =>
    intro S c W U Z H _ _ _ l
    have first : num G c W (0+1) ≤ 1 := by
      rw [num_card]
      apply card_le_one.mpr
      intro a ma b mb
      exact Parent1908.twin T H.ht H.sw H.ed ma mb
        (dist_eq_one_iff_adj.mp (mem_filter.mp ma).2)
        (dist_eq_one_iff_adj.mp (mem_filter.mp mb).2) (by simp)
    have := Nat.mul_le_mul_left (l+2) (show num G c W (0+1) - num G c U (0+1) ≤ 1 by omega)
    rw [Nat.mul_one] at this
    have := this.trans (atOne l)
    omega
  | succ k ih =>
    intro S c W U Z H sat L cover l
    have lim (a) (ma : a ∈ kids G S c) (_ : tip G c k U a < tip G c k W a) :
        tip G c k W a ≤ num G c W (k+1+1) := by
      rw [split_num T (inK.mp ma).2]
      exact Nat.le_add_left _ _
    have q : expense (kids G S c) (tip G c k U) (num G c W (k+1+1)) ≤ num G c U (k+1+1) :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans (breadthOf T L).ge
    have h := climb T ih H sat L cover lim _ rfl l 0 (by simpa using q)
    simp only [Nat.add_zero, Nat.zero_mul] at h
    omega

end Exchange
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace Exchange
open ThinSix

/-- When a large arm admits the unique smaller count, saturation rules out every
intermediate count in that arm. The exchange bound then gives the stated inequality. -/
theorem dyadicMixed (T : G.IsTree) (H : Shortage G S c (k+1) W)
    (P : Pattern G S c (k+1) W)
    (la : Live G S c (k+1) W a) (lb : Live G S c (k+1) W b)
    (lt : (label G c (k+1) W a).1 < (label G c (k+1) W b).1)
    (L : Valid G (cut G S b c) b k U)
    (u : num G b U (k+1) = (label G c (k+1) W a).1) :
    ∀ l : ℕ, (l+2)*((label G c (k+1) W b).1 - (label G c (k+1) W a).1) ≤
      2*(label G c (k+1) W a).1 + 2^(l+1) := by
  have J := valid_good H.good
  have e := lb.2.1
  have D := J.child T lb.1 e
  have sat := inheritSat T e (H.sat W J.sw J.ed)
  have gap : Cover G (cut G S b c) b k (cut G W b c) U ∅ := by
    intro R K l r
    rw [num_top_child] at r
    rw [u] at l
    have pos := la.2.2
    have avoid (v) (mv : v ∈ kids G S c) (_ : v ≠ b) : tip G c k W v ≠ num G b R (k+1) := by
      intro h
      change (label G c (k+1) W v).1 = num G b R (k+1) at h
      by_cases n : v = a
      · subst v; omega
      have live : Live G S c (k+1) W v := ⟨(inK.mp mv).1,(inK.mp mv).2,by omega⟩
      have := (P a b la lb lt).2 v live n
      omega
    obtain ⟨Q,A,m⟩ := replaceOne T J e K avoid
    have old : num G c W (k+1+1) =
        num G c (cut G W c b) (k+1+1) + (label G c (k+1) W b).1 := split_num T e _
    exact (H.pin T Q A.sw A.ed (by omega) (by omega)).elim
  intro l
  have q := dyadic T k D sat L gap l
  rw [num_top_child,u] at q
  simpa [cost] using q

end Exchange
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace Exchange
open ThinSix

open MixedEight

/-- A smaller fork on the complement produces a large arm attaining the
small count. The dyadic bound applies to that arm, hence to all large arms. -/
theorem forcedBound (T : G.IsTree) (lo : 8 ≤ k) (H : Shortage G S c k W)
    (P : Pattern G S c k W) (small : Forks G S) (loss : Loss G S c k)
    (lx : Live G S c k W x) (ly : Live G S c k W y)
    (lt : (label G c k W x).1 < (label G c k W y).1) :
    ∀ l : ℕ, (l+2)*((label G c k W y).1 - (label G c k W x).1) ≤
      2*(label G c k W x).1 + 2^(l+1) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨b,R,n,l,J,q⟩ := MixedEight.rival T H small loss lx
    have e := (P x y lx ly lt).2 b l n
    rw [← e]
    exact dyadicMixed T H P lx l (lt.trans_eq e.symm) J q

end Exchange
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight
variable {A : Finset V}

lemma depthPay (T : G.IsTree) (sm : SmallerPay G A) (lt : S.card < A.card)
    (H : Valid G S c k W) (z : V) (m : z ∈ S) :
    ∃ R ⊆ S, ED G S c R ∧ R.card + (G.dist c z + 1) ≤ S.card := by
  obtain ⟨y,my,top⟩ := exists_max_image S (G.dist c) ⟨z,m⟩
  have cover : range (G.dist c y + 1) ⊆ S.image (G.dist c) := by
    intro i mi
    obtain ⟨v,di,p⟩ := atDist T c y (show i ≤ G.dist c y by have := mem_range.mp mi; omega)
    exact mem_image.mpr ⟨v,H.g.2 _ my _ p,di⟩
  have h := card_le_card cover
  rw [card_range] at h
  have t := top z m
  by_cases q : (S.image (G.dist c)).card = S.card
  · exact ⟨∅,empty_subset _,fun _ u _ v d _ => injOn_of_card_image_eq q u v d,
      by rw [card_empty]; omega⟩
  have p : (S.image (G.dist c)).card ≤ S.card := card_image_le
  have hy : 0 < G.dist c y := by
    by_contra! e
    have : S ⊆ {c} := by
      intro v mv
      have := top v mv
      exact mem_singleton.mpr (T.connected.dist_eq_zero_iff.mp
        (show G.dist c v = 0 by omega)).symm
    have := card_le_card this
    rw [card_singleton] at this
    omega
  obtain ⟨i,di⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  obtain ⟨R,s,_,e,_,_,pay⟩ := sm c i S lt H.g.1 H.g.2
    ⟨fun v mv => (top v mv).trans di.le,y,my,di⟩ ⟨W,H.sw,H.ed⟩
  exact ⟨R,s,e,by have := pay (by omega); omega⟩

lemma StemBudget.hanging (T : G.IsTree) (sm : SmallerPay G A)
    (M : StemBudget G A S c (k+1) W j) (big : 3 ≤ num G c W (k+1+1))
    (l : Live G S c (k+1) W a) (sole : ∀ v, Live G S c (k+1) W v → v = a)
    (v : V) (mv : v ∈ cut G S c a) :
    G.dist c v + 6 ≤ k+j := by
  have H := M.valid
  have J := M.child T l sole
  have g := J.valid
  have p := J.big
  obtain ⟨R,s,e,pr⟩ : ∃ R ⊆ cut G S a c, ED G (cut G S a c) a R ∧
      R.card + (k+3) ≤ (cut G S a c).card := by
    by_contra! n
    have late : Late G A (cut G S a c) a k (cut G W a c) :=
      ⟨J.sm,J.lt,g,J.pin,p,fun R s e => by have := n R s e; omega⟩
    rw [← sole_top T H l.2.1 sole,late.two T] at big
    omega
  have posR := positive T g J.pin p s e
  have O : Valid G (cut G S c a) c (k+1) (cut G W c a) :=
    ⟨(restrictG T l.2.1 H.g l.1).1,fun _ h => H.ht _ (mem_filter.mp h).1,
      filter_subset_filter _ H.sw,H.outside T l.2.1⟩
  have low : ∀ x ∈ cut G W c a, G.dist c x ≤ k+1 := by
    intro x w
    have hx := O.ht _ (O.sw w)
    have eq := sole_top T H l.2.1 sole
    rw [num_up (W:=W) Subset.rfl,split_num (W:=W) T l.2.1] at eq
    by_contra! h
    have := num_pos.mpr (show ∃ z ∈ cut G W c a, G.dist c z = k+1+1 from ⟨x,w,by omega⟩)
    omega
  have t := O.trimmed low
  have f : (shortSet G (cut G S c a) c (k+1)).card < A.card :=
    lt_of_le_of_lt (card_le_card ((filter_subset _ _).trans (filter_subset _ _))) M.lt
  obtain ⟨y,yy,bill⟩ : ∃ y ∈ shortSet G (cut G S c a) c (k+1),
      G.dist c v + (shortSet G (cut G S c a) c (k+1)).card ≤ G.dist c y + (cut G S c a).card := by
    have sub : shortSet G (cut G S c a) c (k+1) ⊆ cut G S c a := filter_subset _ _
    by_cases n : G.dist c v ≤ k+1
    · exact ⟨v,mem_filter.mpr ⟨mv,n⟩,by have := card_le_card sub; omega⟩
    have hv := O.ht _ mv
    obtain ⟨y,dy,py⟩ := atDist T c v (show k+1 ≤ G.dist c v by omega)
    have strict := card_lt_card (show shortSet G (cut G S c a) c (k+1) ⊂ cut G S c a from
      ⟨sub,fun b => n (mem_filter.mp (b mv)).2⟩)
    exact ⟨y,mem_filter.mpr ⟨O.g.2 _ mv _ py,dy.le⟩,by omega⟩
  obtain ⟨U,u,eu,pu⟩ := depthPay T sm f t y yy
  have su : U ⊆ cut G S c a := u.trans (filter_subset _ _)
  have sub : U ∪ R ⊆ S := union_subset (su.trans (filter_subset _ _)) (s.trans (filter_subset _ _))
  have ed : ED G S c (U ∪ R) := by
    by_contra n
    obtain ⟨b,_,_,_,_,r⟩ := insertBlocked T l.2.1 H.g su s (O.untrimAny T low u eu) e n
    have q : num G c (cut G U b c) (k+1+1) = num G c R (k+1+1) :=
      r _ (fun _ w _ => H.ht _ (sub (union_subset_union (filter_subset _ _) Subset.rfl w)))
    rw [num_up s,← q] at posR
    obtain ⟨x,w,dx⟩ := num_pos.mp posR
    have := (mem_filter.mp (u (mem_filter.mp w).1)).2
    omega
  have q := M.bill _ sub ed
  have := card_union_le U R
  have := TwoSeven.splitSize T l.2.1 S
  omega

lemma StemBudget.sharedAll (T : G.IsTree) (sm : SmallerPay G A)
    (M : StemBudget G A S c k W j) (big : 3 ≤ num G c W (k+1)) (i : ℕ) (bound : i+j ≤ 5) (ht : i ≤ k) :
    ∃ z ∈ S, G.dist c z = i ∧
      ∀ v ∈ S, k+j+i ≤ G.dist c v+7 → G.dist z v+i = G.dist c v := by
  induction i generalizing k j S c W with
  | zero => exact ⟨c,M.valid.g.1,by simp,fun v _ _ => by simp⟩
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨a,l,s⟩ := M.sole T (by omega)
      obtain ⟨z,m,d,q⟩ := ih (M.child T l s) (by rw [sole_top T M.valid l.2.1 s]; exact big) (by omega) (by omega)
      obtain ⟨t,h⟩ := mem_filter.mp m
      refine ⟨z,t,by omega,?_⟩
      intro v w p
      rcases dirs T l.2.1 v with r|r
      · have := M.hanging T sm big l s v (mem_filter.mpr ⟨w,r⟩)
        omega
      have := q v (mem_filter.mpr ⟨w,r⟩) (by omega)
      omega

theorem structuralStem (T : G.IsTree) (lo : 8 ≤ k) (H : Shortage G S c k W)
    (P : Pattern G S c k W) (small : Forks G S) (sm : SmallerPay G S) (loss : Loss G S c k)
    (lx : Live G S c k W x) (ly : Live G S c k W y)
    (lt : (label G c k W x).1 < (label G c k W y).1) (i : ℕ) (hi : i ≤ 5) :
    ∃ z ∈ S, G.dist c z = i+1 ∧
      ∀ v ∈ cut G S x c, k+i ≤ G.dist c v+7 → G.dist z v+(i+1) = G.dist c v := by
  obtain ⟨k,rfl⟩ : ∃ k', k = k'+1+1 := ⟨k-2,by omega⟩
  have big := minimumFour T (by omega) H P small loss lx ly lt
  obtain ⟨z,m,d,p⟩ := (longOf T (by omega) H P small loss lx ly lt).sharedAll T sm
    (by rw [num_top_child]; omega) i
    (by omega) (by omega)
  obtain ⟨s,q⟩ := mem_filter.mp m
  refine ⟨z,s,by omega,?_⟩
  intro v t e
  have := (mem_filter.mp t).2
  have := p v t (by omega)
  omega

end MixedEight
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight
variable {A : Finset V}
namespace HeightThree

noncomputable def cluster (G : SimpleGraph V) (S : Finset V) (c : V) (W : Finset V) (a : V) :=
  (members G S c 2 W a).biUnion fun v => layer G c 3 (cut G W v c)

lemma clusterBound (l : Live G S c 2 W a) :
    (cluster G S c W a).card ≤ (members G S c 2 W a).card * (label G c 2 W a).1 := by
  unfold cluster
  refine card_biUnion_le.trans ?_
  have h (v) (m : v ∈ members G S c 2 W a) :
      (layer G c 3 (cut G W v c)).card = (label G c 2 W a).1 := by
    rw [← num_card]
    exact congrArg Prod.fst ((mem_members l).mp m).2
  rw [sum_congr rfl h]
  simp

lemma through (T : G.IsTree) (H : Valid G S c 2 W) {Z : Finset V}
    (u : ∀ v, Live G S c 2 W v → cluster G S c W v ⊆ Z) : num G c W 3 ≤ Z.card := by
  rw [num_card]
  apply card_le_card
  intro x m
  obtain ⟨w,d⟩ := mem_filter.mp m
  obtain ⟨v,mv,e,f⟩ := launch T H.g (H.sw w) (by omega)
  have l : Live G S c 2 W v := ⟨mv,e,pos.mpr ⟨x,w,f,d⟩⟩
  exact u _ l (mem_biUnion.mpr ⟨v,(mem_members l).mpr ⟨l,rfl⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨w,f⟩,d⟩⟩)

lemma same (e : label G c 2 W a = label G c 2 W b) :
    cluster G S c W a = cluster G S c W b := by
  classical
  unfold cluster members
  rw [e]

lemma two (T : G.IsTree) (H : Valid G S c 2 W) (la : Live G S c 2 W a) (lb : Live G S c 2 W b)
    (u : ∀ v, Live G S c 2 W v → label G c 2 W v = label G c 2 W a ∨
      label G c 2 W v = label G c 2 W b) :
    num G c W 3 ≤ (members G S c 2 W a).card * (label G c 2 W a).1 +
      (members G S c 2 W b).card * (label G c 2 W b).1 := by
  refine le_trans (through T H ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (clusterBound la) (clusterBound lb)))
  intro v l
  rcases u v l with e|e
  · rw [same e]; exact subset_union_left
  · rw [same e]; exact subset_union_right

lemma bound (T : G.IsTree) (H : Valid G S c 2 W) (l : Live G S c 2 W a) :
    (label G c 2 W a).1 ≤ 2 := by
  rw [← num_top_child 1]
  exact (H.child T l.1 l.2.1).at_two T

lemma count (l : Live G S c 2 W a) : 1 ≤ (members G S c 2 W a).card :=
  card_pos.mpr ⟨a,(mem_members l).mpr ⟨l,rfl⟩⟩

lemma first (T : G.IsTree) (H : Good G S c 2 W) (m : a ∈ S) (e : G.Adj c a) :
    1 ≤ (paidAll G S c 2 W a).card := by
  obtain ⟨v,mv,_⟩ := everyBlank T (by decide) H m e
  exact card_pos.mpr ⟨v,mv⟩

lemma spare (T : G.IsTree) (H : Valid G S c 2 W) (l : Live G S c 2 W a) :
    (members G S c 2 W a).card ≤ (paidAll G S c 2 W a).card + 1 := by
  have f (v) (m : v ∈ members G S c 2 W a) (n : v ∉ W) : v ∈ paidAll G S c 2 W a := by
    obtain ⟨p,e⟩ := (mem_members l).mp m
    have d := dist_eq_one_iff_adj.mpr p.2.1
    exact mem_inter.mpr ⟨(in_zone T p.2.1 p.1 p.1 (by simp [d])).mpr e,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨p.1,n⟩,by omega⟩⟩
  by_cases m : ∃ v ∈ members G S c 2 W a, v ∈ W
  · obtain ⟨v,mv,w⟩ := m
    obtain ⟨lv,ev⟩ := (mem_members l).mp mv
    refine (card_le_card ?_).trans (card_insert_le v _)
    intro x mx
    by_cases t : x ∈ W
    · obtain ⟨lx,ex⟩ := (mem_members l).mp mx
      apply mem_insert.mpr
      left
      apply H.first_test T t w lx.2.1 lv.2.1
      intro i p q
      rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
      · exact congrArg Prod.snd (ex.trans ev.symm)
      · exact congrArg Prod.fst (ex.trans ev.symm)
    exact mem_insert_of_mem (f x mx t)
  push Not at m
  exact (card_le_card (show members G S c 2 W a ⊆ paidAll G S c 2 W a from
    fun x mx => f x mx (m x mx))).trans (Nat.le_succ _)

lemma lowBill (T : G.IsTree) (H : Good G S c 2 W) (B : LeastB G S c 2 W)
    (l : Live G S c 2 W a) (low : LowWithin G S c 2 W a) :
    1 + (members G S c 2 W a).card ≤ (paidAll G S c 2 W a).card := by
  have h := bill_count T H (by decide) l 1 (fun v m => by
    obtain ⟨lv,e⟩ := (mem_members l).mp m
    have D : Locked G (cut G S v c) v 1 (cut G W v c) := by
      intro U r p d
      obtain ⟨x,u,q,f⟩ := blocked_lower T (valid_good H) B lv d p
      have := low x u (q.trans (congrArg Prod.fst e))
      change (label G c 2 W x).2 + r = (label G c 2 W v).2 at f
      rw [e] at f
      omega
    obtain ⟨z,s,n,d⟩ := D.bud (k:=0) T ((valid_good H).child T lv.1 lv.2.1)
      (by rw [num_top_child 1]; exact lv.2.2)
    exact card_pos.mpr ⟨z,score_band (k:=1) (mem_filter.mpr ⟨mem_sdiff.mpr ⟨s,n⟩,by omega⟩)⟩)
  simpa using h

lemma pairLow (T : G.IsTree) (H : Good G S c 2 W) (big : 4 ≤ num G c W 3)
    (la : Live G S c 2 W a) (lb : Live G S c 2 W b)
    (ab : label G c 2 W a ≠ label G c 2 W b)
    (size : (label G c 2 W a).1 + (label G c 2 W b).1 ≤ 3)
    (pa : 1 + (members G S c 2 W a).card ≤ (paidAll G S c 2 W a).card)
    (pb : 1 + (members G S c 2 W b).card ≤ (paidAll G S c 2 W b).card) :
    5 ≤ (score G S c 4 W).card := by
  by_contra! small
  have ha := count la
  have hb := count lb
  have h := charges (S:=S) T ab
  change _ + _ ≤ (score G S c 4 W).card at h
  have q := two T (valid_good H) la lb (by
    intro v l
    by_contra! n
    have u : (paidAll G S c 2 W a).card + (paidAll G S c 2 W b).card +
        (paidAll G S c 2 W v).card ≤ (score G S c 4 W).card := by
      rw [← card_union_of_disjoint (charges_disjoint T ab),← card_union_of_disjoint
        (disjoint_union_left.mpr ⟨charges_disjoint T n.1.symm,charges_disjoint T n.2.symm⟩)]
      exact card_le_card (union_subset (union_subset inter_subset_right inter_subset_right)
        inter_subset_right)
    have := first T H l.1 l.2.1
    omega)
  rw [show (members G S c 2 W a).card = 1 by omega,
      show (members G S c 2 W b).card = 1 by omega,one_mul,one_mul] at q
  omega

lemma inactive (T : G.IsTree) (H : Good G S c 2 W) (big : 4 ≤ num G c W 3)
    (la : Live G S c 2 W a) (lb : Live G S c 2 W b)
    (ab : label G c 2 W a ≠ label G c 2 W b)
    (ha : (label G c 2 W a).1 = 1) (hb : (label G c 2 W b).1 = 1)
    (pa : 1 + (members G S c 2 W a).card ≤ (paidAll G S c 2 W a).card)
    (mz : z ∈ S) (ez : G.Adj c z) (hz : (label G c 2 W z).1 = 0) :
    5 ≤ (score G S c 4 W).card := by
  by_contra! small
  have az : label G c 2 W a ≠ label G c 2 W z := by intro e; rw [e] at ha; omega
  have bz : label G c 2 W b ≠ label G c 2 W z := by intro e; rw [e] at hb; omega
  have h := count la
  have p := first T H lb.1 lb.2.1
  have q := first T H mz ez
  have s := spare T (valid_good H) lb
  have d := charges_disjoint (S:=S) T ab
  have f := disjoint_union_left.mpr ⟨charges_disjoint (S:=S) T az,charges_disjoint T bz⟩
  let U := paidAll G S c 2 W a ∪ paidAll G S c 2 W b ∪ paidAll G S c 2 W z
  have u : U ⊆ score G S c 4 W := union_subset (union_subset inter_subset_right inter_subset_right)
    inter_subset_right
  have e : U.card = (paidAll G S c 2 W a).card + (paidAll G S c 2 W b).card +
      (paidAll G S c 2 W z).card := by
    unfold U
    rw [card_union_of_disjoint f,card_union_of_disjoint d]
  have m := card_le_card u
  have r := two T (valid_good H) la lb (by
    intro v l
    by_contra! n
    have vz : label G c 2 W v ≠ label G c 2 W z := by
      intro E
      have := l.2.2
      rw [E,hz] at this
      omega
    have dj : Disjoint (paidAll G S c 2 W v) U := disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨charges_disjoint T n.1,charges_disjoint T n.2⟩,charges_disjoint T vz⟩
    obtain ⟨x,t,_⟩ := everyBlank T (by decide) H l.1 l.2.1
    exact disjoint_left.mp dj t ((eq_of_subset_of_card_le u (by omega)).symm ▸ (mem_inter.mp t).2))
  rw [ha,hb,mul_one,mul_one] at r
  omega

theorem five (T : G.IsTree) (H : Good G S c 2 W) (B : LeastB G S c 2 W)
    (P : PinTop G S c 2 W) (big : 4 ≤ num G c W 3) :
    5 ≤ (score G S c 4 W).card := by
  classical
  have J := valid_good H
  obtain ⟨a,la,mn⟩ := J.leastLive T (show 0 < num G c W 3 by omega)
  have pa := lowBill T H B la (fun v l _ => mn v l)
  have ha := bound T J la
  have ha' := la.2.2
  have ca := count la
  by_cases diff : ∃ v, Live G S c 2 W v ∧ (label G c 2 W v).1 ≠ (label G c 2 W a).1
  · obtain ⟨v,l,n⟩ := diff
    let M := S.filter fun x => Live G S c 2 W x ∧ (label G c 2 W x).1 = (label G c 2 W v).1
    obtain ⟨b,m,h⟩ := exists_min_image M (fun x => (label G c 2 W x).2)
      ⟨v,mem_filter.mpr ⟨l.1,l,rfl⟩⟩
    obtain ⟨_,lb,e⟩ := mem_filter.mp m
    have f : LowWithin G S c 2 W b := fun x t r => h x (mem_filter.mpr ⟨t.1,t,r.trans e⟩)
    have hb := bound T J lb
    exact pairLow T H big la lb (by intro w; rw [w] at n; omega) (by omega) pa (lowBill T H B lb f)
  push Not at diff
  by_cases other : ∃ b, Live G S c 2 W b ∧ label G c 2 W a ≠ label G c 2 W b
  · obtain ⟨b,lb,ab⟩ := other
    have eb := diff b lb
    have bill (gap : ∀ v ∈ S, G.Adj c v → (label G c 2 W v).1 + 1 ≠ (label G c 2 W b).1) :
        1 + (members G S c 2 W b).card ≤ (paidAll G S c 2 W b).card :=
      P.bill (k:=0) T (ThinFive.drops T) H (by decide) (show 2 ≤ num G c W 3 by omega) lb gap
    by_cases u : (label G c 2 W a).1 = 1
    · by_cases o : ∃ z ∈ S, G.Adj c z ∧ (label G c 2 W z).1 = 0
      · obtain ⟨z,m,e,t⟩ := o
        exact inactive T H big la lb ab u (by omega) pa m e t
      push Not at o
      exact pairLow T H big la lb ab (by omega) pa
        (bill
          (fun v m e => by have := o v m e; omega))
    have pb := bill (by
      intro v m e t
      have := diff v ⟨m,e,by omega⟩
      omega)
    have high : 1 + (members G S c 2 W a).card * 2 ≤ (paidAll G S c 2 W a).card :=
      (P.ward J B).highBill (k:=1) T H (by decide) la mn (show 2 ≤ (label G c 2 W a).1 by omega)
    have := count lb
    have pay := charges (S:=S) T ab
    change _ + _ ≤ (score G S c 4 W).card at pay
    omega
  push Not at other
  have t := (through T J (Z:=cluster G S c W a) (fun v l => by rw [same (other v l).symm])).trans
    (clusterBound la)
  have sub := card_le_card (show paidAll G S c 2 W a ⊆ score G S c 4 W from inter_subset_right)
  by_cases u : (label G c 2 W a).1 = 1
  · rw [u,mul_one] at t
    omega
  rw [show (label G c 2 W a).1 = 2 by omega] at t
  have high : 1 + (members G S c 2 W a).card * 2 ≤ (paidAll G S c 2 W a).card :=
      (P.ward J B).highBill (k:=1) T H (by decide) la mn (show 2 ≤ (label G c 2 W a).1 by omega)
  omega

end HeightThree

lemma StemBudget.price (T : G.IsTree) (M : StemBudget G A S c k W j)
    (lo : 2 ≤ k) (big : 4 ≤ num G c W (k+1)) :
    ∃ U ⊆ S, ED G S c U ∧ U.card + (k+4) ≤ S.card := by
  induction k, lo using Nat.le_induction generalizing j S c W with
  | base =>
    have H := M.valid
    obtain ⟨U,g,b,t⟩ := chooseB H.g H.ht H.sw H.ed
    have J := valid_good g
    have eq : num G c U 3 = num G c W 3 := by
      apply num_same
      intro v d
      by_cases h : v ∈ S
      · exact t v h d
      exact iff_of_false (fun m => h (J.sw m)) (fun m => h (H.sw m))
    have p : PinTop G S c 2 U := fun R r e f q => M.pin R r e f (q.trans_eq eq)
    change 4 ≤ num G c W 3 at big
    have five := HeightThree.five T g b p (by omega)
    have sub := (erase_subset c U).trans J.sw
    refine ⟨_,sub,ed_erase_root J.ed,?_⟩
    have n : c ∉ score G S c 4 U := by simp [score]
    have i : insert c (score G S c 4 U) ⊆ S \ (U.erase c) :=
      insert_subset (mem_sdiff.mpr ⟨J.g.1,notMem_erase _ _⟩)
        ((filter_subset _ _).trans (sdiff_subset_sdiff Subset.rfl (erase_subset _ _)))
    have d := card_le_card i
    rw [card_insert_of_notMem n,card_sdiff_of_subset sub] at d
    omega
  | succ k lo ih =>
    have H := M.valid
    obtain ⟨a,l,_⟩ := H.leastLive T (by omega)
    by_cases u : ∀ v, Live G S c (k+1) W v → v = a
    · have J := M.child T l u
      obtain ⟨U,s,e,p⟩ := ih J (by rw [sole_top T H l.2.1 u]; exact big)
      have ed := rescue T H l s e (positive T J.valid J.pin J.big s e)
        (fun v m n => False.elim (n (u v m)))
      let R := splice G c a W U
      refine ⟨R.erase c,(erase_subset _ _).trans (move_sub H.sw s),ed_erase_root ed,?_⟩
      have outside : (cut G W c a).card ≤ (cut G S c a).card :=
        card_le_card (filter_subset_filter _ H.sw)
      have t := TwoSeven.splitSize T l.2.1 S
      have q : R.card = (cut G W c a).card + U.card := toneSize T l.2.1 H.sw s
      by_cases r : c ∈ R
      · rw [card_erase_of_mem r]
        have := card_pos.mpr (show R.Nonempty from ⟨_,r⟩)
        omega
      have h : (cut G W c a).card < (cut G S c a).card := by
        apply card_lt_card
        refine ⟨filter_subset_filter _ H.sw,fun z => ?_⟩
        exact r (mem_union.mpr (.inl (z (mem_filter.mpr ⟨H.g.1,
          by simp [dist_eq_one_iff_adj.mpr l.2.1.symm]⟩))))
      rw [erase_eq_of_notMem r]
      omega
    push Not at u
    obtain ⟨v,m,n⟩ := u
    obtain ⟨U,s,_,e,p⟩ := paySplit T M.sm M.lt H m l n
    exact ⟨_,s,e,by omega⟩

theorem afterNine (T : G.IsTree) (lo : 8 ≤ k) (H : Shortage G S c k W)
    (P : Pattern G S c k W) (small : Forks G S) (loss : Loss G S c k)
    (lx : Live G S c k W x) (ly : Live G S c k W y)
    (lt : (label G c k W x).1 < (label G c k W y).1) : 9 ≤ k := by
  obtain ⟨k,rfl⟩ : ∃ k', k = k'+1+1 := ⟨k-2,by omega⟩
  have big := minimumFour T (by omega) H P small loss lx ly lt
  have M := longOf T (by omega) H P small loss lx ly lt
  obtain ⟨U,s,e,p⟩ := M.price T (by omega) (by rw [num_top_child]; exact big)
  have := M.bill U s e
  omega

end MixedEight
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight

lemma roomPair (T : G.IsTree) (H : Valid G S c k W) (big : 5 ≤ num G c W (k+1))
    (l : Live G S c k W a) (m : Live G S c k W b) (ab : a ≠ b)
    (eq : label G c k W a = label G c k W b)
    (few : (members G S c k W b).card ≤ 2)
    (same : ∀ v, Live G S c k W v → label G c k W v = label G c k W b) :
    3 ≤ (label G c k W b).1 := by
  have e := topPair T l m ab
  rw [eq] at e
  by_contra! bad
  obtain ⟨v,mv,d⟩ := num_pos.mp (show 0 < num G c (cut G (cut G W c a) c b) (k+1) by omega)
  obtain ⟨u,db⟩ := mem_filter.mp mv
  obtain ⟨w,da⟩ := mem_filter.mp u
  obtain ⟨t,s,n,p⟩ := launch T H.g (H.sw w) (by omega)
  have lt : Live G S c k W t := ⟨s,n,pos.mpr ⟨v,w,p,d⟩⟩
  have ta : t ≠ a := by rintro rfl; omega
  have tb : t ≠ b := by rintro rfl; omega
  have q := card_le_card (insert_subset ((mem_members m).mpr ⟨lt,same t lt⟩)
    (insert_subset ((mem_members m).mpr ⟨l,eq⟩) (singleton_subset_iff.mpr
    ((mem_members m).mpr ⟨m,rfl⟩))))
  simp [ta,tb,ab] at q
  omega

lemma insideFour (T : G.IsTree) (lo : 5 ≤ k) (H : Good G S c (k+1) W)
    (B : Locked G S c (k+1) W) (big : 5 ≤ num G c W (k+1+1)) :
    4 ≤ (score G S c (k+1+1) W).card := by
  have J := valid_good H
  obtain ⟨b,L,mn⟩ := J.leastLive T (by omega)
  by_cases r : Repeated G S c (k+1) W b
  swap
  · obtain ⟨K,n⟩ := single_child T H (by omega) L r
    have h := (B.child T J L mn).insideLong T K lo (by rw [num_top_child]; exact L.2.2)
    exact ((Nat.add_le_add_left h 1).trans (child_paid T L n)).trans (card_le_card inter_subset_right)
  have p := min_count T H B.stable L mn
  have c1 := paid_first T (by omega) H L
  have t := repeat_size L r
  have sb : blanks G S c (k+1) W b ≤ (score G S c (k+1+1) W).card :=
    card_le_card inter_subset_right
  by_cases more : 3 ≤ (members G S c (k+1) W b).card
  · omega
  by_cases same : ∀ v, Live G S c (k+1) W v → label G c (k+1) W v = label G c (k+1) W b
  · obtain ⟨a,l,e,n⟩ := r
    have hi := roomPair T J big l L n e (by omega) same
    have charge : 1 + (members G S c (k+1) W b).card * 2 ≤ blanks G S c (k+1) W b := by
      apply below_count T (by omega) H L
      intro v m
      obtain ⟨h,q⟩ := (mem_members L).mp m
      have D := B.child T J h (fun u hu => by rw [q]; exact mn u hu)
      have u := D.twoAll T (J.child T h.1 h.2.1) (by rw [num_top_child,q]; exact hi)
      apply u.trans
      apply card_le_card
      intro y my
      obtain ⟨v1,p1,l1⟩ := mem_filter.mp my
      obtain ⟨s1,n1⟩ := mem_sdiff.mp v1
      obtain ⟨w1,d1⟩ := mem_filter.mp s1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨w1,fun f => n1 (mem_filter.mpr ⟨f,d1⟩)⟩,d1,by omega⟩
    omega
  push Not at same
  obtain ⟨v,h,d⟩ := same
  have c2 : 1 ≤ blanks G S c (k+1) W v :=
    (paid_first T (by omega) H h).trans (card_le_card credit_paid)
  have bd := card_le_card (union_subset
    (show paid G S c (k+1) W (label G c (k+1) W v) ⊆ score G S c (k+1+1) W from inter_subset_right)
    (show paid G S c (k+1) W (label G c (k+1) W b) ⊆ score G S c (k+1+1) W from inter_subset_right))
  rw [card_union_of_disjoint (paid_sep T d)] at bd
  unfold blanks at *
  omega

lemma outsideSixOrPair (T : G.IsTree) (lo : 6 ≤ k) (H : Shortage G S c (k+1) W)
    (P : Pattern G S c (k+1) W) (lx : Live G S c (k+1) W x) (ly : Live G S c (k+1) W y)
    (lt : (label G c (k+1) W x).1 < (label G c (k+1) W y).1)
    (hi : 5 ≤ (label G c (k+1) W y).1) :
    6 ≤ (outer G S c W x).card ∨
      ∃ b, Live G S c (k+1) W b ∧ b ≠ x ∧ b ≠ y ∧
        label G c (k+1) W b = label G c (k+1) W y ∧
        ∀ v, Live G S c (k+1) W v → v = x ∨ v = y ∨ v = b := by
  classical
  obtain ⟨_,same⟩ := P x y lx ly lt
  have xy : y ≠ x := by rintro rfl; omega
  have diff (v) (l : Live G S c (k+1) W v) (n : v ≠ x) :
      label G c (k+1) W x ≠ label G c (k+1) W v := by
    intro e
    rw [e,same v l n] at lt
    omega
  let M := S.filter fun v => Live G S c (k+1) W v ∧ v ≠ x
  obtain ⟨z,m,mn⟩ := exists_min_image M (fun v => (label G c (k+1) W v).2)
    ⟨y,mem_filter.mpr ⟨ly.1,ly,xy⟩⟩
  obtain ⟨_,lz,nz⟩ := mem_filter.mp m
  have ez := same z lz nz
  have low : LowWithin G S c (k+1) W z := by
    intro v lv e
    exact mn _ (mem_filter.mpr ⟨lv.1,lv,by rintro rfl; omega⟩)
  have charge : 1 + (members G S c (k+1) W z).card * 2 ≤ (paidAll G S c (k+1) W z).card := by
    apply bill_count T H.good (by omega) lz
    intro v mv
    obtain ⟨lv,e⟩ := (mem_members lz).mp mv
    have f : LowWithin G S c (k+1) W v := by
      intro u lu h
      rw [e] at h ⊢
      exact low _ lu h
    have D := f.lock T H lv
    have J := (valid_good H.good).child T lv.1 lv.2.1
    have u := D.twoAll T J (by rw [num_top_child,e]; omega)
    exact (u.trans (card_le_card score_grow)).trans (card_le_card score_band)
  have p : 5 ≤ (paidAll G S c (k+1) W z).card := by
    by_cases r : Repeated G S c (k+1) W z
    · have := repeat_size lz r
      omega
    obtain ⟨J,n⟩ := single_child T H.good (by omega) lz r
    obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
    have j := insideFour T (by omega) J (low.lock T H lz) (by rw [num_top_child]; omega)
    exact ((Nat.add_le_add_left j 1).trans (child_paid T lz n)).trans (card_le_card paid_charge)
  by_cases enough : 6 ≤ (outer G S c W x).card
  · exact .inl enough
  right
  have one (v) (lv : Live G S c (k+1) W v) (nv : v ≠ x) :
      label G c (k+1) W v = label G c (k+1) W z := by
    by_contra d
    have t : 1 ≤ (paidAll G S c (k+1) W v).card := (paid_first T (by omega) H.good lv).trans
      ((card_le_card credit_paid).trans (card_le_card paid_charge))
    have bd := card_le_card (union_subset (farLong T lx (diff v lv nv)) (farLong T lx (diff z lz nz)))
    rw [card_union_of_disjoint (charges_disjoint T d)] at bd
    omega
  have other : ∃ w, Live G S c (k+1) W w ∧ w ≠ x ∧ w ≠ y := by
    obtain ⟨a,b,t,ab,ac,bc,la,lb,lc⟩ := H.three
    by_contra! no
    have q : a = x ∨ a = y := or_iff_not_imp_left.mpr (no a la)
    have h : b = x ∨ b = y := or_iff_not_imp_left.mpr (no b lb)
    have j : t = x ∨ t = y := or_iff_not_imp_left.mpr (no t lc)
    rcases q with q|q <;> rcases h with h|h <;> rcases j with j|j <;> grind
  obtain ⟨b,lb,bx,by'⟩ := other
  refine ⟨b,lb,bx,by',(one b lb bx).trans (one y ly xy).symm,?_⟩
  intro v lv
  by_contra! d
  have sub (u) (lu : Live G S c (k+1) W u) (n : u ≠ x) :
      u ∈ members G S c (k+1) W z := (mem_members lz).mpr ⟨lu,one u lu n⟩
  have q := card_le_card (insert_subset (sub v lv d.1)
    (insert_subset (sub b lb bx) (singleton_subset_iff.mpr (sub y ly xy))))
  simp [d.2.1,d.2.2,by'] at q
  have bd := card_le_card (farLong T lx (diff z lz nz))
  omega

end MixedEight
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

namespace MixedEight
variable {A : Finset V}

lemma extraCharge (T : G.IsTree) (H : Valid G S c (k+1) W)
    (l : Live G S c (k+1) W x) (p : 6 ≤ (outer G S c W x).card)
    (s : U ⊆ cut G S x c) (e : ED G S c (splice G c x W U))
    (loss : Loss G S c (k+1)) : (cut G S x c).card + 5 ≤ U.card + 2*k + 0 := by
  let V := splice G c x W U
  have sub : V ⊆ S := move_sub H.sw s
  have pay : S.card+1 < (V.erase c).card + 2*(k+1+1) := by
    by_contra! n
    exact loss ⟨_,(erase_subset _ _).trans sub,notMem_erase _ _,ed_erase_root e,n⟩
  have m : c ∈ cut G S c x :=
    mem_filter.mpr ⟨H.g.1,by simp [dist_eq_one_iff_adj.mpr l.2.1.symm]⟩
  have size : V.card = (cut G W c x).card + U.card := toneSize T l.2.1 H.sw s
  have total := TwoSeven.splitSize T l.2.1 S
  have out : cut G W c x ⊆ cut G S c x := filter_subset_filter _ H.sw
  have := card_le_card out
  unfold outer at p
  by_cases r : c ∈ cut G W c x
  · have h : c ∈ V := mem_union.mpr (.inl r)
    rw [card_erase_of_mem h] at pay
    rw [erase_eq_of_notMem (fun z => (mem_sdiff.mp z).2 r),card_sdiff_of_subset out] at p
    have := card_pos.mpr (show V.Nonempty from ⟨c,h⟩)
    omega
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨m,r⟩),card_sdiff_of_subset out] at p
  have := card_le_card (erase_subset c V)
  omega

lemma extraOf (T : G.IsTree) (H : Shortage G S c (k+1) W) (P : Pattern G S c (k+1) W)
    (loss : Loss G S c (k+1))
    (lx : Live G S c (k+1) W x) (ly : Live G S c (k+1) W y)
    (lt : (label G c (k+1) W x).1 < (label G c (k+1) W y).1)
    (p : 6 ≤ (outer G S c W x).card) :
    ∀ U ⊆ cut G S x c, ED G (cut G S x c) x U →
      (cut G S x c).card + 5 ≤ U.card + 2*k + 0 := by
  obtain ⟨big,same⟩ := P x y lx ly lt
  have less (v) (l : Live G S c (k+1) W v) (n : v ≠ x) :
      (label G c (k+1) W x).1 < (label G c (k+1) W v).1 := by rw [same v l n]; exact lt
  have J := valid_good H.good
  have K := J.child (k:=k) T lx.1 lx.2.1
  have pin := (H.pin T).child (k:=k) T J lx (fun v m => by
    by_cases n : v = x
    · rw [n]
    exact (less _ m n).le)
  have b : 2 ≤ num G x (cut G W x c) (k+1) := by rw [num_top_child k]; exact big
  intro U s e
  have q := upper (k:=k) T H lx s e
  have j := rescue (k:=k) T J lx s e (positive T K pin b s e)
    (fun v l n => (lt_of_le_of_lt q (less v l n)).ne')
  exact extraCharge T J lx p s j loss

lemma StemBudget.extraChild (T : G.IsTree) (M : StemBudget G A S c (k+1) W 0)
    (extra : ∀ U ⊆ S, ED G S c U → S.card + 5 ≤ U.card + 2*(k+1) + 0)
    (l : Live G S c (k+1) W a) (sole : ∀ v, Live G S c (k+1) W v → v = a) :
    StemBudget G A (cut G S a c) a k (cut G W a c) 0 := by
  have H := M.valid
  have J := H.child T l.1 l.2.1
  have P := M.pin.child T H l (fun v m => by rw [sole v m])
  have big : 2 ≤ num G a (cut G W a c) (k+1) := by rw [sole_top T H l.2.1 sole]; exact M.big
  refine ⟨M.sm,lt_trans (proper (a:=a) H) M.lt,J,P,big,?_⟩
  intro U s e
  have ed := rescue T H l s e (positive T J P big s e) (fun v m n => False.elim (n (sole v m)))
  let R := splice G c a W U
  have b := extra (R.erase c) ((erase_subset _ _).trans (move_sub H.sw s)) (ed_erase_root ed)
  have outside : (cut G W c a).card ≤ (cut G S c a).card :=
    card_le_card (filter_subset_filter _ H.sw)
  have u := TwoSeven.splitSize T l.2.1 S
  have q : R.card = (cut G W c a).card + U.card := toneSize T l.2.1 H.sw s
  by_cases r : c ∈ R
  · rw [card_erase_of_mem r] at b
    have := card_pos.mpr (show R.Nonempty from ⟨_,r⟩)
    omega
  have h : (cut G W c a).card < (cut G S c a).card := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ H.sw,fun z => ?_⟩
    exact r (mem_union.mpr (.inl (z (mem_filter.mpr ⟨H.g.1,by simp [dist_eq_one_iff_adj.mpr l.2.1.symm]⟩))))
  rw [erase_eq_of_notMem r] at b
  omega

lemma sevenOrPair (T : G.IsTree) (lo : 7 ≤ k) (H : Shortage G S c (k+1) W)
    (P : Pattern G S c (k+1) W) (small : Forks G S) (loss : Loss G S c (k+1))
    (lx : Live G S c (k+1) W x) (ly : Live G S c (k+1) W y)
    (lt : (label G c (k+1) W x).1 < (label G c (k+1) W y).1) :
    (∃ z ∈ S, G.dist c z = 7 ∧ ∀ v ∈ cut G W x c, G.dist c v = k+1+1 → G.dist z v+7 = k+1+1) ∨
      ∃ b, Live G S c (k+1) W b ∧ b ≠ x ∧ b ≠ y ∧
        label G c (k+1) W b = label G c (k+1) W y ∧
        ∀ v, Live G S c (k+1) W v → v = x ∨ v = y ∨ v = b := by
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
  have big := minimumFour T (by omega) H P small loss lx ly lt
  rcases outsideSixOrPair T (by omega) H P lx ly lt (by omega) with h | h
  swap
  · exact .inr h
  left
  have M := longOf T (by omega) H P small loss lx ly lt
  obtain ⟨a,l,s⟩ := M.sole T (by decide)
  have D := M.extraChild T (extraOf T H P loss lx ly lt h) l s
  obtain ⟨z,m,d,q⟩ := D.shared T 5 (by decide) (by omega)
  obtain ⟨u,r⟩ := mem_filter.mp m
  obtain ⟨v,w⟩ := mem_filter.mp u
  refine ⟨z,v,by omega,?_⟩
  intro t n p
  have nt := (mem_filter.mp n).2
  obtain ⟨b,j,e,g⟩ := launch T M.valid.g (M.valid.sw n) (by omega)
  rw [s b ⟨j,e,pos.mpr ⟨t,n,g,by omega⟩⟩] at g
  have := q t (mem_filter.mpr ⟨n,g⟩) (by omega)
  omega

end MixedEight
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k d : ℕ}

open MixedEight
namespace Reserve

def Reaches (G : SimpleGraph V) (S : Finset V) (c : V) (d : ℕ) (b : V) : Prop :=
  ∃ x ∈ cut G S b c, d ≤ G.dist c x

noncomputable def core (G : SimpleGraph V) (S : Finset V) (c : V) (d : ℕ) : Finset V := by
  classical
  exact S.filter (fun x => x = c ∨ ∃ b ∈ S, G.Adj c b ∧
    G.dist b x + 1 = G.dist c x ∧ Reaches G S c d b)

lemma inside (T : G.IsTree) (eb : G.Adj c b) (mb : b ∈ S)
    (mx : x ∈ S) (dx : G.dist b x + 1 = G.dist c x) :
    x ∈ core G S c d ↔ Reaches G S c d b := by
  classical
  rw [core,mem_filter]
  refine ⟨?_,fun eq => ⟨mx,Or.inr ⟨b,mb,eb,dx,eq⟩⟩⟩
  rintro ⟨_, rfl|⟨a,_,ea,da,ha⟩⟩
  · simp at dx
  by_cases he : b = a
  · exact he.symm ▸ ha
  have := other_branch_in_side T eb ea he da
  omega

lemma far (T : G.IsTree)
    (mx : x ∈ core G S c d) (my : y ∈ S) (ny : y ∉ core G S c d) :
    G.dist x y = G.dist c x + G.dist c y := by
  classical
  obtain ⟨_,rfl|⟨b,mb,eb,db,hb⟩⟩ := mem_filter.mp mx
  · simp
  rcases dirs T eb y with dy|dy
  · rw [across T eb.symm db dy]
    omega
  exact False.elim (ny ((inside T eb mb my dy).mpr hb))

lemma subcore : core G S c d ⊆ S := by classical exact filter_subset _ _

def Occupied (G : SimpleGraph V) (S : Finset V) (c : V) (d : ℕ) (b : V) : Prop :=
  ∀ U ⊆ cut G S b c, ED G (cut G S b c) b U → ∃ w ∈ U, d ≤ G.dist c w

lemma cross (T : G.IsTree) (H : Valid G S c k W) (lo : k ≤ d)
    (held : ∀ b ∈ S, G.Adj c b → Reaches G S c d b → Occupied G S c d b)
    (su : U ⊆ core G S c d) (ed : ED G (core G S c d) c U)
    (sr : R ⊆ S) (eqR : R = U ∪ (W \ core G S c d))
    (mx : x ∈ core G S c d) (my : y ∈ S)
    (eq : G.dist c x = G.dist c y) (rows : R.val.map (G.dist x) = R.val.map (G.dist y)) :
    y ∈ core G S c d := by
  classical
  obtain ⟨_,rfl|⟨b,mb,eb,dx,hb⟩⟩ := mem_filter.mp mx
  · have h := T.connected.dist_eq_zero_iff.mp (eq.symm.trans (by simp))
    exact mem_filter.mpr ⟨my,Or.inl h.symm⟩
  obtain ⟨a,ma,ea,dy⟩ := launch T H.g my (by omega)
  apply (inside T ea ma my dy).mpr
  have take : cut G (core G S c d) b c = cut G S b c := by
    refine Subset.antisymm (filter_subset_filter _ subcore) ?_
    intro w m
    obtain ⟨u,v⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨(inside T eb mb u v).mpr hb,v⟩
  have e := descentRestrict T eb ed
  change ED G (cut G (core G S c d) b c) b (cut G U b c) at e
  rw [take] at e
  obtain ⟨w,t,l⟩ := held _ mb eb hb _ (filter_subset_filter _ (su.trans subcore)) e
  have cmp := descentBin T ea eb dy dx (k:=k) (fun _ m => H.ht _ (sr m)) eq.symm rows.symm
    (G.dist c w) (by omega)
  change num G c (cut G R a c) (G.dist c w) = num G c (cut G R b c) (G.dist c w) at cmp
  have p : 0 < num G c (cut G R a c) (G.dist c w) := by
    rw [cmp]
    refine num_pos.mpr ⟨w,?_,rfl⟩
    rw [eqR]
    exact filter_subset_filter _ subset_union_left t
  obtain ⟨z,u,h⟩ := num_pos.mp p
  exact ⟨z,filter_subset_filter _ sr u,by omega⟩

lemma required (T : G.IsTree) (H : Valid G S c k W)
    (three : ThreeLive G S c k W) (sm : Forks G S) (loss : Loss G S c k)
    (lo : k ≤ d) (hi : d ≤ k+1)
    (held : ∀ b ∈ S, G.Adj c b → Reaches G S c d b → Occupied G S c d b)
    (mz : z ∈ S) (ez : G.Adj c z) : Reaches G S c d z := by
  classical
  by_contra no
  apply loss
  let A := core G S c d
  have sa : A ⊆ S := subcore
  have ca : c ∈ A := mem_filter.mpr ⟨H.g.1,Or.inl rfl⟩
  have far : ∀ x ∈ A, ∀ y ∈ S, y ∉ A → G.dist x y = G.dist c x + G.dist c y :=
    fun _ m _ n i => Reserve.far T m n i
  have proper : A.card < S.card := by
    apply card_lt_card
    exact ⟨sa,fun j => no ((inside T ez mz mz (by simp [dist_eq_one_iff_adj.mpr ez])).mp (j mz))⟩
  have g := forestGround T H.g sa ca far
  have eA := forestRestrict sa H.sw H.ed far
  obtain ⟨a,b,_,ne,_,_,la,lb,_⟩ := three
  obtain ⟨x,wx,dx,tx⟩ := pos.mp la.2.2
  obtain ⟨y,wy,dy,ty⟩ := pos.mp lb.2.2
  have ha : Reaches G S c d a := ⟨x,mem_filter.mpr ⟨H.sw wx,dx⟩,by omega⟩
  have hb : Reaches G S c d b := ⟨y,mem_filter.mpr ⟨H.sw wy,dy⟩,by omega⟩
  have ax : x ∈ A := (inside T la.2.1 la.1 (H.sw wx) dx).mpr ha
  have ay : y ∈ A := (inside T lb.2.1 lb.1 (H.sw wy) dy).mpr hb
  have ma : a ∈ A := (inside T la.2.1 la.1 la.1 (by simp [dist_eq_one_iff_adj.mpr la.2.1])).mpr ha
  have V0 : Valid G A c k (W ∩ A) := ⟨g,fun _ m => H.ht _ (sa m),inter_subset_right,eA⟩
  have la' : Live G A c k (W ∩ A) a := ⟨ma,la.2.1,pos.mpr ⟨x,mem_inter.mpr ⟨wx,ax⟩,dx,tx⟩⟩
  have mb : b ∈ A := (inside T lb.2.1 lb.1 lb.1 (by simp [dist_eq_one_iff_adj.mpr lb.2.1])).mpr hb
  have lb' : Live G A c k (W ∩ A) b := ⟨mb,lb.2.1,pos.mpr ⟨y,mem_inter.mpr ⟨wy,ay⟩,dy,ty⟩⟩
  obtain ⟨U,su,out,ed,pay⟩ := paySplit T sm proper V0 la' lb' ne
  have sw := H.sw
  let D := W \ A
  let R := U ∪ D
  have wd : W = (W ∩ A) ∪ D := by ext v; simp [D]; tauto
  have ad : Disjoint A D := disjoint_left.mpr fun _ ma md => (mem_sdiff.mp md).2 ma
  have wr : W.val = (W ∩ A).val + D.val := by
    change W.val = ((W ∩ A).disjUnion D (ad.mono_left inter_subset_right)).val
    rw [disjUnion_eq_union,← wd]
  have rr : R.val = U.val + D.val := by
    change (U ∪ D).val = (U.disjUnion D (ad.mono_left su)).val
    rw [disjUnion_eq_union]
  have rs : R ⊆ S := union_subset (su.trans sa) (sdiff_subset.trans sw)
  have E : ED G S c R := by
    intro x mx y my eq rows
    by_cases xa : x ∈ A
    · have ya := cross T H lo held su ed rs rfl xa my eq rows
      apply ed x xa y ya eq
      rw [rr,Multiset.map_add,Multiset.map_add,forestMap (A:=A) (B:=D) (fun a ma b mb => far a ma b (sw (mem_sdiff.mp mb).1) (mem_sdiff.mp mb).2) (Subset.rfl : D ⊆ D) xa ya eq] at rows
      exact add_right_cancel rows
    have na : y ∉ A := fun m => xa (cross T H lo held su ed rs rfl m mx eq.symm rows.symm)
    have fl : ∀ a ∈ S \ A, ∀ b ∈ A, G.dist a b = G.dist c a + G.dist c b := by
      intro a ma b mb
      rw [SimpleGraph.dist_comm (u:=a),far b mb a (mem_sdiff.mp ma).1 (mem_sdiff.mp ma).2,add_comm]
    have ru := forestMap fl su (mem_sdiff.mpr ⟨mx,xa⟩) (mem_sdiff.mpr ⟨my,na⟩) eq
    have rw' := forestMap fl (inter_subset_right (s₁:=W))
      (mem_sdiff.mpr ⟨mx,xa⟩) (mem_sdiff.mpr ⟨my,na⟩) eq
    rw [rr,Multiset.map_add,Multiset.map_add,ru] at rows
    apply H.ed x mx y my eq
    rw [wr,Multiset.map_add,Multiset.map_add,rw',add_left_cancel rows]
  have nd : c ∉ D := fun x => (mem_sdiff.mp x).2 ca
  refine ⟨R,rs,fun x => nd ((mem_union.mp x).resolve_left out),E,?_⟩
  have sz := card_le_card (union_subset sa (sdiff_subset.trans sw : D ⊆ S))
  rw [card_union_of_disjoint ad] at sz
  have bound : R.card ≤ U.card + D.card := card_union_le _ _
  change U.card+2*(k+1) ≤ A.card+1 at pay
  omega

end Reserve
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k d : ℕ}

open MixedEight
namespace Reserve

def Short (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (a : V) : Prop :=
  a ∈ S ∧ G.Adj c a ∧ ¬Reaches G S c (k+1) a

def Sole (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) : Prop :=
  ∀ a b, Short G S c k a → Short G S c k b →
    Reaches G S c k a → Reaches G S c k b → a = b

lemma sole_of (T : G.IsTree) (sw : W ⊆ S)
    (sh : ¬ ∃ x ∈ S, ∃ y ∈ S, G.dist c x = k ∧ G.dist c y = k ∧ G.dist x y = 2*k ∧
      ∀ w ∈ W, G.dist c w = k+1 → G.dist x w = k+(k+1) ∧ G.dist y w = k+(k+1)) :
    Sole G S c k := by
  intro a b ha hb ra rb
  by_contra n
  obtain ⟨x,mx,lx⟩ := ra
  obtain ⟨y,my,ly⟩ := rb
  have i : G.dist c x = k := by
    by_contra j
    exact ha.2.2 ⟨x,mx,by omega⟩
  have j : G.dist c y = k := by
    by_contra u
    exact hb.2.2 ⟨y,my,by omega⟩
  have via (u v w : V) (h : Short G S c k u) (m : v ∈ cut G S u c)
      (p : G.dist c w + 1 = G.dist u w) : G.dist v w = G.dist c v + G.dist c w := by
    have d := (mem_filter.mp m).2
    rw [across T h.2.1.symm d p]
    omega
  apply sh
  refine ⟨x,(mem_filter.mp mx).1,y,(mem_filter.mp my).1,i,j,?_,?_⟩
  · rw [via a x y ha mx (other_branch_in_side T ha.2.1 hb.2.1 n (mem_filter.mp my).2)]
    omega
  intro w mw dw
  have out (u) (h : Short G S c k u) : G.dist c w + 1 = G.dist u w :=
    (dirs T h.2.1 w).resolve_right (fun t =>
      h.2.2 ⟨w,mem_filter.mpr ⟨sw mw,t⟩,dw.ge⟩)
  rw [via a x w ha mx (out a ha),via b y w hb my (out b hb),i,j,dw]
  trivial

lemma activate (T : G.IsTree) (s : U ⊆ cut G S a c) (e : ED G (cut G S a c) a U)
    (w : x ∈ cut G S a c) (p : G.dist c x = d) (empty : ∀ v ∈ U, G.dist c v < d) :
    ∃ R ⊆ cut G S a c, ED G (cut G S a c) a R ∧ num G c R d = 1 := by
  refine ⟨insert x U,insert_subset w s,?_,?_⟩
  · intro y my z mz eq rows
    apply e y my z mz eq
    apply stemStable T U (insert x U) (mem_insert_self x U) _ _ eq rows
    · intro v m n
      have u := (mem_insert.mp m).resolve_left n
      have := empty v u
      have := (mem_filter.mp (s u)).2
      have := (mem_filter.mp w).2
      omega
    intro v h
    have : v ≠ x := by rintro rfl; simp at h
    simp [this]
  have z : num G c U d = 0 := by
    by_contra! bad
    obtain ⟨v,m,r⟩ := num_pos.mp (Nat.pos_of_ne_zero bad)
    have := empty v m
    omega
  rw [numInsert (fun m => by have := empty x m; omega) p,z]

lemma blocked (T : G.IsTree) (H : Valid G S c k W) (ea : G.Adj c a)
    (s : U ⊆ cut G S a c) (e : ED G (cut G S a c) a U) (top : ∀ v ∈ U, G.dist c v ≤ k)
    (p : 0 < num G c U k) (bad : ¬ED G S c (splice G c a W U)) :
    ∃ b ∈ S, G.Adj c b ∧ b ≠ a ∧ (label G c k W b).1 = 0 ∧
      (label G c k W b).2 = num G c U k ∧
      num G c (cut G W b c) (k-1) = num G c U (k-1) := by
  obtain ⟨b,m,f,n,_,same⟩ := insertBlocked T ea H.g
    (filter_subset_filter _ H.sw) s (H.outside T ea) e bad
  change ∀ i : ℕ, (∀ v ∈ cut G (cut G W c a) b c ∪ U, G.dist c v % 2 = i % 2 →
    G.dist c v ≤ i) → num G c (cut G (cut G W c a) b c) i = num G c U i at same
  rw [cutAway T ea f n.symm] at same
  have z : num G c U (k+1) = 0 := by
    by_contra! r
    obtain ⟨v,t,h⟩ := num_pos.mp (Nat.pos_of_ne_zero r)
    have := top v t
    omega
  have empty : num G c (cut G W b c) (k+1) = 0 := by
    rw [same (k+1) _,z]
    intro v mv _
    rcases mem_union.mp mv with j|j
    · exact H.ht _ (H.sw (mem_filter.mp j).1)
    exact (top _ j).trans (Nat.le_succ _)
  have low (v) (u : v ∈ cut G W b c ∪ U) : G.dist c v ≤ k := by
    rcases mem_union.mp u with j|j
    · have := H.ht _ (H.sw (mem_filter.mp j).1)
      by_contra! hi
      have : 0 < num G c (cut G W b c) (k+1) := num_pos.mpr ⟨v,j,by omega⟩
      omega
    exact top v j
  have hk : 0 < k := by
    obtain ⟨w,mw,dw⟩ := num_pos.mp p
    have := (mem_filter.mp (s mw)).2
    omega
  exact ⟨b,m,f,n,empty,same k (fun v u _ => low v u),
    same (k-1) (fun v u h => by have := low v u; omega)⟩

lemma low_of (T : G.IsTree) (lo : 0 < k) (H : Shortage G S c k W)
    (J : Valid G S c k R) (m : b ∈ S) (f : G.Adj c b)
    (h : (label G c k R b).1 = 0) : Short G S c k b := by
  refine ⟨m,f,?_⟩
  rintro ⟨x,s,r⟩
  have L := live_sat T lo (H.sat R J.sw J.ed) m f
    ⟨x,s,le_antisymm (J.ht x (mem_filter.mp s).1) r⟩
  exact (Nat.ne_of_gt L.2.2) h

lemma match_of (T : G.IsTree) (lo : 0 < k) (H : Shortage G S c k W)
    (J : Valid G S c k R) (m : a ∈ S) (f : G.Adj c a)
    (s : U ⊆ cut G S a c) (e : ED G (cut G S a c) a U) (top : ∀ v ∈ U, G.dist c v ≤ k)
    (p : 0 < num G c U k) (bad : ¬ED G S c (splice G c a R U)) :
    ∃ b, Short G S c k b ∧ Reaches G S c k b ∧ b ≠ a ∧
      num G c (cut G R b c) k = num G c U k ∧
      num G c (cut G R b c) (k-1) = num G c U (k-1) := by
  obtain ⟨b,t,g,n,h,i,j⟩ := blocked T J f s e top p bad
  change num G c (cut G R b c) k = _ at i
  obtain ⟨x,l,d⟩ := num_pos.mp (i.symm ▸ p : 0 < num G c (cut G R b c) k)
  exact ⟨b,low_of T lo H J t g h,⟨x,filter_subset_filter _ J.sw l,d.ge⟩,n,i,j⟩

lemma demanded (T : G.IsTree) (lo : 0 < k) (H : Shortage G S c k W)
    (la : Live G S c k W a) (J : Valid G S c k R)
    (s : U ⊆ cut G S a c) (e : ED G (cut G S a c) a U) (top : ∀ v ∈ U, G.dist c v ≤ k)
    (p : 0 < num G c U k) :
    ∃ b, Short G S c k b ∧ Reaches G S c k b ∧ b ≠ a ∧
      num G c (cut G R b c) k = num G c U k ∧
      num G c (cut G R b c) (k-1) = num G c U (k-1) := by
  refine match_of T lo H J la.1 la.2.1 s e top p ?_
  intro ed
  have K : Valid G S c k (splice G c a R U) := ⟨J.g,J.ht,move_sub J.sw s,ed⟩
  have z : num G c U (k+1) = 0 := by
    by_contra! h
    obtain ⟨x,m,q⟩ := num_pos.mp (Nat.pos_of_ne_zero h)
    have := top _ m
    omega
  have F := low_of T lo H K la.1 la.2.1 (by
    change num G c (cut G (splice G c a R U) a c) (k+1) = 0
    rw [move_at s,z])
  obtain ⟨v,t,d,q⟩ := pos.mp la.2.2
  exact F.2.2 ⟨v,mem_filter.mpr ⟨(valid_good H.good).sw t,d⟩,q.ge⟩

lemma putShort (T : G.IsTree) (lo : 0 < k) (H : Shortage G S c k W)
    (sh : Sole G S c k) (h : Short G S c k b)
    (s : R ⊆ cut G S b c) (e : ED G (cut G S b c) b R) (p : 0 < num G c R k) :
    Valid G S c k (splice G c b W R) := by
  have J := valid_good H.good
  refine ⟨J.g,J.ht,move_sub J.sw s,?_⟩
  by_contra bad
  obtain ⟨a,o,r,n,_⟩ := match_of T lo H J h.1 h.2.1 s e
    (fun v m => Nat.lt_succ_iff.mp (lt_of_not_ge fun d => h.2.2 ⟨v,s m,d⟩)) p bad
  obtain ⟨y,m,t⟩ := num_pos.mp p
  exact n (sh a b o h r ⟨y,s m,t.ge⟩)

lemma inactiveOne (T : G.IsTree) (H : Shortage G S c k W) (pin : PinTop G S c k W)
    (P : Pattern G S c k W) (la : Live G S c k W a)
    (s : U ⊆ cut G S a c) (e : ED G (cut G S a c) a U) (top : ∀ v ∈ U, G.dist c v ≤ k) :
    SameA G S c k W 1 := by
  have J := valid_good H.good
  obtain ⟨x,m,d,t⟩ := pos.mp la.2.2
  obtain ⟨R,r,u,p⟩ := activate T s e (mem_filter.mpr ⟨J.sw m,d⟩) t
    (fun w h => Nat.lt_succ_of_le (top w h))
  suffices one : ∃ v, Live G S c k W v ∧ (label G c k W v).1 = 1 by
    obtain ⟨v,l,h⟩ := one
    intro b lb
    have := lb.2.2
    by_contra! n
    have := (P v b l lb (by omega)).1
    omega
  by_contra! no
  have ed : ED G S c (splice G c a W R) := by
    by_contra bad
    obtain ⟨v,w,f,n,_,same⟩ := insertBlocked T la.2.1 J.g
      (filter_subset_filter _ J.sw) r (J.outside T la.2.1) u bad
    have q := same (k+1) (by
      intro z h _
      rcases mem_union.mp h with h|h
      · exact J.ht z (J.sw (mem_filter.mp (mem_filter.mp h).1).1)
      exact J.ht z (mem_filter.mp (r h)).1)
    change num G c (cut G (cut G W c a) v c) (k+1) = num G c R (k+1) at q
    rw [cutAway T la.2.1 f n.symm,p] at q
    change (label G c k W v).1 = 1 at q
    exact no v ⟨w,f,by omega⟩ q
  have lt : 1 < num G c (cut G W a c) (k+1) := by
    change 1 < (label G c k W a).1
    have := no a la
    have := la.2.2
    omega
  have f := toneCount (W:=W) (i:=k) T la.2.1 r
  rw [num_up r,p] at f
  apply pin _ (move_sub J.sw r) ed (by omega)
  rw [split_num (W:=W) T la.2.1]
  omega

lemma two_of_fixed (T : G.IsTree) (lo : 3 ≤ k) (H : Valid G S c k W)
    (h : Short G S c k b) (r : Reaches G S c k b)
    (fixed : ∀ U ⊆ cut G S b c, ED G (cut G S b c) b U → 0 < num G c U k →
      num G c U k = (label G c k W b).2 ∧
      num G c U (k-1) = num G c (cut G W b c) (k-1)) :
    ∀ U ⊆ cut G S b c, ED G (cut G S b c) b U → 2 ≤ num G c U k := by
  have ht (x) (m : x ∈ cut G S b c) : G.dist c x ≤ k :=
    Nat.lt_succ_iff.mp (lt_of_not_ge (fun j => h.2.2 ⟨x,m,j⟩))
  suffices no : ∀ U ⊆ cut G S b c, ED G (cut G S b c) b U → num G c U k ≠ 1 by
    intro U s e
    have := no U s e
    by_contra! i
    obtain ⟨x,m,d⟩ := r
    obtain ⟨D,p,g,f⟩ := activate T s e m (le_antisymm (ht _ m) d) (by
      intro v mv
      have t := ht v (s mv)
      by_contra! l
      have := num_pos.mpr (show ∃ w ∈ U, G.dist c w = k from ⟨v,mv,by omega⟩)
      omega)
    exact no D p g f
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1+1 := ⟨k-2,by omega⟩
  intro U s e one
  have J : Valid G (cut G S b c) b i U := by
    refine ⟨(restrictG T h.2.1 H.g h.1).2,?_,s,e⟩
    intro v mv
    have := ht v mv
    have := (mem_filter.mp mv).2
    omega
  obtain ⟨x,m,q⟩ := num_pos.mp (show 0 < num G c U (i+1+1) by omega)
  have l := (mem_filter.mp (s m)).2
  obtain ⟨z,j,g⟩ := atDist T b x (show i ≤ G.dist b x by omega)
  have adj := dist_eq_one_iff_adj.mp (show G.dist z x = 1 by omega)
  have zS := J.g.2 x (s m) z g
  have dz : G.dist c z = i+1 := by have := (mem_filter.mp zS).2; omega
  have old := (fixed U s e (by omega)).2
  have on : num G b U (i+1) = 1 := (num_up s).trans one
  have diff (D : Finset V) (ds : D ⊆ cut G S b c)
      (same : ∀ v, v ≠ z → (v ∈ D ↔ v ∈ U)) :
      num G c D (i+1) = num G c U (i+1) := by
    have de := budSafe T J on (show G.dist b x = i+1 by omega) m j adj D same
    have pos : 0 < num G c D (i+1+1) := num_pos.mpr
      ⟨x,(same _ (by rintro rfl; omega)).mpr m,q⟩
    exact (fixed D ds de pos).2.trans old.symm
  by_cases zU : z ∈ U
  · have := diff (U.erase z) ((erase_subset _ _).trans s) (fun v n => by simp [n])
    have := num_erase zU dz
    omega
  have := diff (insert z U) (insert_subset zS s) (fun v n => by simp [n])
  have := numInsert zU dz
  omega

end Reserve
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k d : ℕ}

open MixedEight
namespace Reserve

structure Inactive (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ)
    (W : Finset V) (a : V) (U : Finset V) : Prop where
  live : Live G S c k W a
  su : U ⊆ cut G S a c
  ed : ED G (cut G S a c) a U
  top : ∀ v ∈ U, G.dist c v ≤ k
  p : 0 < num G c U k

lemma inactive (T : G.IsTree) (lo : 3 ≤ k) (H : Shortage G S c k W)
    (sm : Forks G S) (loss : Loss G S c k)
    (hold : ∀ b, Live G S c k W b → Occupied G S c k b)
    (h : Short G S c k b) : ∃ a U, Inactive G S c k W a U := by
  have J := valid_good H.good
  by_contra no
  apply h.2.2 (required T J H.three sm loss (by omega) le_rfl _ h.1 h.2.1)
  intro a ma f r U s e
  obtain ⟨x,m,l⟩ := r
  have L := live_sat T (by omega : 0 < k) (H.sat W J.sw J.ed) ma f
    ⟨x,m,le_antisymm (J.ht x (mem_filter.mp m).1) l⟩
  by_contra! t
  have top (v) (mv : v ∈ U) := Nat.le_of_lt_succ (t v mv)
  obtain ⟨y,my,u⟩ := hold a L U s e
  exact no ⟨a,U,L,s,e,top,num_pos.mpr ⟨y,my,le_antisymm (top y my) u⟩⟩

lemma rigid (T : G.IsTree) (lo : 3 ≤ k) (H : Shortage G S c k W)
    (sh : Sole G S c k) (h : Short G S c k b) (r : Reaches G S c k b)
    (X : Inactive G S c k W a U) :
    ∀ D ⊆ cut G S b c, ED G (cut G S b c) b D →
      2 ≤ num G c D k ∧ num G c D k = num G c U k ∧ num G c D (k-1) = num G c U (k-1) := by
  have J := valid_good H.good
  have alt (R) (s : R ⊆ cut G S b c) (e : ED G (cut G S b c) b R) (p : 0 < num G c R k) :
      num G c R k = num G c U k ∧ num G c R (k-1) = num G c U (k-1) := by
    have K := putShort T (by omega) H sh h s e p
    obtain ⟨v,t,q,_,i,j⟩ := demanded T (by omega) H X.live K X.su X.ed X.top X.p
    have n := sh v b t h q r
    subst v
    rw [move_at s] at i j
    exact ⟨i,j⟩
  obtain ⟨v,t,q,_,i,j⟩ := demanded T (by omega) H X.live J X.su X.ed X.top X.p
  have n := sh v b t h q r
  subst v
  intro D s e
  have big := two_of_fixed T lo J h r (fun R u z p =>
    ⟨(alt R u z p).1.trans i.symm,(alt R u z p).2.trans j.symm⟩) D s e
  exact ⟨big,alt _ s e (by omega)⟩

theorem shortPinned (T : G.IsTree) (lo : 3 ≤ k) (H : Shortage G S c k W)
    (pin : PinTop G S c k W)
    (P : Pattern G S c k W) (sm : Forks G S) (loss : Loss G S c k)
    (hold : ∀ b, Live G S c k W b → Occupied G S c k b)
    (sh : Sole G S c k) :
    (∀ b ∈ S, G.Adj c b → Reaches G S c k b) ∧
    ∀ b, Short G S c k b →
      SameA G S c k W 1 ∧ 2 ≤ (label G c k W b).2 ∧
      (∀ U ⊆ cut G S b c, ED G (cut G S b c) b U →
        num G c U k = (label G c k W b).2 ∧
        num G c U (k-1) = num G c (cut G W b c) (k-1)) ∧
      ∃ a, Live G S c k W a ∧ ∃ U ⊆ cut G S a c,
        ED G (cut G S a c) a U ∧ (∀ v ∈ U, G.dist c v ≤ k) ∧
        num G c U k = (label G c k W b).2 ∧
        num G c U (k-1) = num G c (cut G W b c) (k-1) := by
  have J := valid_good H.good
  have tall (b) (m : b ∈ S) (f : G.Adj c b) (r : Reaches G S c (k+1) b) :
      Live G S c k W b := by
    obtain ⟨x,t,l⟩ := r
    exact live_sat T (by omega) (H.sat W J.sw J.ed) m f ⟨x,t,le_antisymm (J.ht x (mem_filter.mp t).1) l⟩
  have reach (b) (m : b ∈ S) (f : G.Adj c b) : Reaches G S c k b := by
    apply required T J H.three sm loss le_rfl (by omega) _ m f
    intro a ma ea r
    by_cases l : Reaches G S c (k+1) a
    · exact hold a (tall a ma ea l)
    have h : Short G S c k a := ⟨ma,ea,l⟩
    obtain ⟨v,U,X⟩ := inactive T lo H sm loss hold h
    intro D s e
    have := (rigid T lo H sh h r X D s e).1
    obtain ⟨y,u,t⟩ := num_pos.mp (show 0 < num G c D k by omega)
    exact ⟨y,u,t.ge⟩
  refine ⟨reach,?_⟩
  intro b h
  obtain ⟨a,U,X⟩ := inactive T lo H sm loss hold h
  have A := inactiveOne T H pin P X.live X.su X.ed X.top
  have every := rigid T lo H sh h (reach b h.1 h.2.1) X
  obtain ⟨p,i,j⟩ := every _ (filter_subset_filter _ J.sw) (descentRestrict T h.2.1 J.ed)
  exact ⟨A,p,fun D s e => ⟨(every D s e).2.1.trans i.symm,(every D s e).2.2.trans j.symm⟩,
    a,X.live,U,X.su,X.ed,X.top,i.symm,j.symm⟩

theorem shortResult (T : G.IsTree) (lo : 3 ≤ k) (H : Shortage G S c k W)
    (P : Pattern G S c k W) (sm : Forks G S) (loss : Loss G S c k)
    (hold : ∀ b, Live G S c k W b → Occupied G S c k b)
    (sh : Sole G S c k) :
    (∀ b ∈ S, G.Adj c b → Reaches G S c k b) ∧
    ∀ b, Short G S c k b →
      SameA G S c k W 1 ∧ 2 ≤ (label G c k W b).2 ∧
      (∀ U ⊆ cut G S b c, ED G (cut G S b c) b U →
        num G c U k = (label G c k W b).2 ∧
        num G c U (k-1) = num G c (cut G W b c) (k-1)) ∧
      ∃ a, Live G S c k W a ∧ ∃ U ⊆ cut G S a c,
        ED G (cut G S a c) a U ∧ (∀ v ∈ U, G.dist c v ≤ k) ∧
        num G c U k = (label G c k W b).2 ∧
        num G c U (k-1) = num G c (cut G W b c) (k-1) := by
  exact shortPinned T lo H (H.pin T) P sm loss hold sh

end Reserve
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k : ℕ}

namespace MixedEight

lemma clearOne (T : G.IsTree) (H : Valid G S c k W) (one : num G c W (k+1) = 1) :
    ∃ R, Tone G S c k W R ∧ R.card + k ≤ S.card := by
  induction k generalizing S c W with
  | zero => exact ⟨_,TwoSeven.original H,card_le_card H.sw⟩
  | succ k ih =>
    obtain ⟨a,l,o,s⟩ := H.onlyTip T one
    obtain ⟨U,D,bill⟩ := ih (H.child T l.1 l.2.1) ((num_top_child k).trans o)
    let R := splice G c a W U
    refine ⟨R.erase c,(D.lift T H l s).erase (by omega),?_⟩
    have t : R.card = (cut G W c a).card + U.card := toneSize T l.2.1 H.sw D.sub
    have z := TwoSeven.splitSize T l.2.1 S
    have o : cut G W c a ⊆ cut G S c a := filter_subset_filter _ H.sw
    by_cases r : c ∈ R
    · rw [card_erase_of_mem r]
      have := card_pos.mpr (show R.Nonempty from ⟨_,r⟩)
      have := card_le_card o
      omega
    have : (cut G W c a).card < (cut G S c a).card := by
      apply card_lt_card
      refine ⟨o,fun t => r (mem_union.mpr (.inl (t (mem_filter.mpr ⟨H.g.1,?_⟩))))⟩
      simp [dist_eq_one_iff_adj.mpr l.2.1.symm]
    rw [erase_eq_of_notMem r]
    omega

lemma spareOther (T : G.IsTree) (H : Shortage G S c (k+1) W) (lo : 1 ≤ k)
    (l : Live G S c (k+1) W a) :
    ∃ b, Live G S c (k+1) W b ∧ b ≠ a ∧
      ∃ z ∈ S \ W, G.dist b z + 1 = G.dist c z := by
  classical
  by_cases all : ∀ v, Live G S c (k+1) W v → label G c (k+1) W v = label G c (k+1) W a
  · obtain ⟨x,y,_,n,_,_,lx,ly,_⟩ := H.three
    obtain ⟨b,lb,ne⟩ : ∃ b, Live G S c (k+1) W b ∧ b ≠ a := by
      by_cases e : x = a
      · exact ⟨y,ly,by rw [← e]; exact n.symm⟩
      exact ⟨x,lx,e⟩
    obtain ⟨z,m,_,d⟩ := spare T H.good (H.least.stable H.good.2.2.1) lb
      (fun v lv => by rw [all b lb,all v lv])
    exact ⟨b,lb,ne,z,m,d⟩
  push Not at all
  obtain ⟨v,lv,n⟩ := all
  obtain ⟨z,m⟩ := card_pos.mp (paid_first T (by omega) H.good lv)
  obtain ⟨s,p,_⟩ := mem_filter.mp (credit_sub m)
  obtain ⟨b,mb,e,d⟩ := launch T H.good.1 (mem_sdiff.mp s).1 p
  have t := (in_zone (W:=W) (k:=k+1) (q:=label G c (k+1) W v) T e mb
    (mem_sdiff.mp s).1 d).mp (mem_sdiff.mp (mem_filter.mp m).1).1
  exact ⟨b,⟨mb,e,by rw [t]; exact lv.2.2⟩,by rintro rfl; exact n t.symm,z,s,d⟩

lemma outsidePay (T : G.IsTree) (ea : G.Adj c a) (ey : G.Adj c y) (ay : a ≠ y)
    (s : W ⊆ S) (mc : c ∈ S) (nc : c ∉ W)
    (mz : z ∈ S \ W) (da : G.dist c z + 1 = G.dist a z)
    (dy : G.dist c z + 1 = G.dist y z) (nz : c ≠ z)
    (bill : (cut G W a c).card + k ≤ (cut G S a c).card) :
    (cut G W c y).card + k + 2 ≤ (cut G S c y).card := by
  have eq (A : Finset V) : cut G (cut G A c y) a c = cut G A a c := by
    ext v
    simp only [cut,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,other_branch_in_side T ey ea ay.symm h.2⟩,h.2⟩⟩
  have u := TwoSeven.splitSize T ea (cut G W c y)
  have v := TwoSeven.splitSize T ea (cut G S c y)
  rw [eq] at u v
  let N := cut G (cut G W c y) c a
  have sub : insert c (insert z N) ⊆ cut G (cut G S c y) c a := by
    refine insert_subset ?_ (insert_subset ?_ (filter_subset_filter _ (filter_subset_filter _ s)))
    · simp [cut,mc,dist_eq_one_iff_adj.mpr ey.symm,dist_eq_one_iff_adj.mpr ea.symm]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp mz).1,dy⟩,da⟩
  have out : N ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
  have t := card_le_card sub
  rw [card_insert_of_notMem (by simp [nz,show c ∉ N from fun m => nc (out m)]),
    card_insert_of_notMem (fun h => (mem_sdiff.mp mz).2 (out h))] at t
  unfold N at t
  omega

lemma shortRepeat (T : G.IsTree) (H : Shortage G S c (k+1) W) (lo : 1 ≤ k)
    (sm : SmallerPay G S) (loss : Loss G S c (k+1))
    (my : y ∈ S) (ey : G.Adj c y)
    (short : ∀ v ∈ cut G S y c, G.dist c v ≤ k+1)
    (reach : ∃ v ∈ cut G S y c, k+1 ≤ G.dist c v)
    (only : ∀ v ∈ S, G.Adj c v → v ≠ y → Live G S c (k+1) W v)
    (D : Trial G S c k W a U) (one : (label G c (k+1) W a).1 = 1) :
    ∃ v, Live G S c (k+1) W v ∧ v ≠ a ∧
      label G c (k+1) W v = (1,num G a U k) := by
  classical
  by_contra no
  have J := valid_good H.good
  have ny (v) (l : Live G S c (k+1) W v) : v ≠ y := by
    rintro rfl
    obtain ⟨w,m,d,q⟩ := pos.mp l.2.2
    have := short w (mem_filter.mpr ⟨J.sw m,d⟩)
    omega
  have l := D.live
  obtain ⟨b,lb,ne,z,mz,dz⟩ := spareOther T H lo l
  have ca := J.child T l.1 l.2.1
  have A : Valid G (cut G S a c) a k U := ⟨ca.g,ca.ht,D.sub,D.ed⟩
  obtain ⟨R,F,bill⟩ := clearOne T A ((D.top J).trans one)
  have E : Trial G S c k W a R :=
    ⟨l,F.sub,F.ed,fun v m d => (F.keep v (by omega)).trans (D.tips v m d)⟩
  let P := splice G c a W R
  have ed : ED G S c P := by
    by_contra bad
    obtain ⟨v,lv,n,f,g,_⟩ := E.row T J bad
    have eq : num G a R k = num G a U k := num_same (fun v d => F.keep v d.ge)
    exact no ⟨v,lv,n,Prod.ext (f.trans one) (g.trans eq)⟩
  have sub : P ⊆ S := move_sub J.sw F.sub
  have L : Valid G S c (k+1) P := ⟨J.g,J.ht,sub,ed⟩
  have out : c ∉ P := by
    intro m
    rcases mem_union.mp m with h|h
    · exact root_out H.good (by omega) (mem_filter.mp h).1
    have := (mem_filter.mp (F.sub h)).2
    simp at this
  have zm : z ∈ S \ P := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp mz).1,?_⟩
    intro m
    have ub : z ∈ cut G P b c := mem_filter.mpr ⟨m,dz⟩
    have eq : cut G P b c = cut G W b c := move_other T l.2.1 lb.2.1 ne F.sub
    rw [eq] at ub
    exact (mem_sdiff.mp mz).2 (mem_filter.mp ub).1
  have bill' : (cut G P a c).card + k ≤ (cut G S a c).card := by
    unfold P
    rw [move_at F.sub]
    exact bill
  have cost := outsidePay T l.2.1 ey (ny _ l) sub J.g.1 out zm
    (other_branch_in_side T l.2.1 lb.2.1 ne.symm dz)
    (other_branch_in_side T ey lb.2.1 (ny _ lb).symm dz)
    (by rintro rfl; simp at dz) bill'
  obtain ⟨w,m,d⟩ := reach
  obtain ⟨Q,s,e,h⟩ := depthPay T sm (proper (a:=y) J) (J.child T my ey) w m
  have wdist := (mem_filter.mp m).2
  have ed' : ED G S c (splice G c y P Q) := by
    by_contra bad
    obtain ⟨v,mv,ev,n,⟨x,mx,u,mu,t,r⟩,_⟩ := insertBlocked T ey J.g
      (filter_subset_filter _ sub) s (L.outside T ey) e bad
    have i := descentBin (W:=splice G c y P Q) T ev ey (mem_filter.mp mx).2
      (mem_filter.mp mu).2 (fun x m => J.ht x (move_sub sub s m)) t r (k+1+1) (by omega)
    change num G c (cut G (splice G c y P Q) v c) (k+1+1) =
      num G c (cut G (splice G c y P Q) y c) (k+1+1) at i
    rw [move_other T ey ev n s,move_at s] at i
    have p := (only _ mv ev n).2.2
    rw [← same_fst T ev J.sw sub (move_tips T l.2.1 F.sub E.tips)] at p
    change 0 < num G c (cut G P v c) (k+1+1) at p
    rw [i] at p
    obtain ⟨u,mu,du⟩ := num_pos.mp p
    have := short u (s mu)
    omega
  apply loss
  refine ⟨_,move_sub sub s,?_,ed',?_⟩
  · intro m
    rcases mem_union.mp m with f|f
    · exact out (mem_filter.mp f).1
    have := (mem_filter.mp (s f)).2
    simp at this
  rw [toneSize T ey sub s]
  have := TwoSeven.splitSize T ey S
  omega

end MixedEight
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

def Discount (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∃ i j : ℕ, ∀ u v : ℕ, u ≤ 1 → v ≤ 1 → ∃ R, Tone G S c k W R ∧
    num G c R (k-1) + u = i ∧ num G c R (k-2) + v = j ∧ R.card + (k-2) + v ≤ S.card

lemma rebate (T : G.IsTree) (H : Valid G S c k W) (lo : 2 ≤ k)
    (one : num G c W (k+1) = 1) : Discount G S c k W := by
  induction k, lo using Nat.le_induction generalizing S c W with
  | base =>
    obtain ⟨a,l,_,s⟩ := H.onlyTip (k:=1) T one
    have J := H.child (k:=1) T l.1 l.2.1
    refine ⟨num G c (cut G W c a) 1 + 1,1,?_⟩
    intro u v h g
    obtain ⟨U,D,t,_⟩ := toggleRoot T J (TwoSeven.original J) (by decide) u h
    obtain ⟨R,E,r,f⟩ := toggleRoot T H (D.lift T H l s) (by decide) v g
    refine ⟨R,E,?_,r,?_⟩
    · change num G c R 1 + u = _
      rw [f 1 (by decide),toneCount T l.2.1 D.sub,Nat.add_assoc,t]
    by_cases m : c ∈ R
    · have := card_le_card E.sub
      have p : 0 < num G c R 0 := num_pos.mpr ⟨c,m,by simp⟩
      omega
    have : R.card < S.card := card_lt_card ⟨E.sub,fun t => m (t H.g.1)⟩
    omega
  | succ k lo ih =>
    obtain ⟨a,l,o,s⟩ := H.onlyTip T one
    have J := H.child T l.1 l.2.1
    obtain ⟨i,j,h⟩ := ih J ((num_top_child k).trans o)
    refine ⟨num G c (cut G W c a) (k-1+1) + i,num G c (cut G W c a) (k-2+1) + j,?_⟩
    intro u v p q
    obtain ⟨U,D,e,f,b⟩ := h u v p q
    let R := splice G c a W U
    refine ⟨R.erase c,(D.lift T H l s).erase (by omega),?_,?_,?_⟩
    · unfold R
      rw [num_skip (by simp; omega),show k+1-1 = k-1+1 by omega,toneCount T l.2.1 D.sub,
        Nat.add_assoc,e]
    · unfold R
      rw [num_skip (by simp; omega),show k+1-2 = k-2+1 by omega,toneCount T l.2.1 D.sub,
        Nat.add_assoc,f]
    have t : R.card = (cut G W c a).card + U.card := toneSize T l.2.1 H.sw D.sub
    have z := TwoSeven.splitSize T l.2.1 S
    have o : cut G W c a ⊆ cut G S c a := filter_subset_filter _ H.sw
    by_cases r : c ∈ R
    · rw [card_erase_of_mem r]
      have := card_pos.mpr (show R.Nonempty from ⟨_,r⟩)
      have := card_le_card o
      omega
    have : (cut G W c a).card < (cut G S c a).card := by
      apply card_lt_card
      refine ⟨o,fun t => r (mem_union.mpr (.inl (t (mem_filter.mpr ⟨H.g.1,?_⟩))))⟩
      simp [dist_eq_one_iff_adj.mpr l.2.1.symm]
    rw [erase_eq_of_notMem r]
    omega

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

lemma choices (T : G.IsTree) (H : Valid G S c k W)
    (one : num G c W (k+1) = 1) :
    ∃ i : ℕ, ∀ t : ℕ, t ≤ 1 → ∃ U, Valid G S c k U ∧
      num G c U (k+1) = 1 ∧ num G c U k = i+t := by
  obtain ⟨x,m,d⟩ := num_pos.mp (show 0 < num G c W (k+1) by omega)
  obtain ⟨z,f,g⟩ := atDist T c x (show k ≤ G.dist c x by omega)
  have e := dist_eq_one_iff_adj.mp (show G.dist z x = 1 by omega)
  have sz := H.g.2 x (H.sw m) z g
  let A := W.erase z
  have n : z ∉ A := notMem_erase _ _
  have s : A ⊆ S := (erase_subset _ _).trans H.sw
  have r : num G c A (k+1) = 1 := (num_skip (by omega : G.dist c z ≠ k+1)).trans one
  refine ⟨num G c A k,?_⟩
  intro t p
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp p with rfl|rfl
  · exact ⟨A,⟨H.g,H.ht,s,budSafe T H one d m f e A (fun _ h => mem_erase.trans
      (and_iff_right h))⟩,r,rfl⟩
  refine ⟨insert z A,⟨H.g,H.ht,insert_subset sz s,
    budSafe T H one d m f e _ (fun _ h => by simp [A,h])⟩,?_,numInsert n f⟩
  exact (num_same (W:=insert z A) (U:=A) (i:=k+1) (c:=c) (G:=G)
    (fun v dv => by simp [show v ≠ z by rintro rfl; omega])).trans r

def Light (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) :=
  ∃ u : ℕ, ∀ j, Offset G S c k W 0 j → j = 0 ∨ j = u

lemma freeB (T : G.IsTree) (H : Valid G S c k W)
    (one : num G c W (k+1) = 1) (r : ℕ) :
    ∃ U, Valid G S c k U ∧ num G c U (k+1) = 1 ∧ num G c U k ≠ r := by
  obtain ⟨i,h⟩ := choices T H one
  by_cases n : i = r
  · obtain ⟨U,J,t,q⟩ := h 1 le_rfl
    exact ⟨U,J,t,by omega⟩
  obtain ⟨U,J,t,q⟩ := h 0 (by decide)
  exact ⟨U,J,t,by omega⟩

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

variable {A B : Finset V}

def Apart (G : SimpleGraph V) (A B : Finset V) (a b : V) (k : ℕ) (W U R S : Finset V) :=
  ∀ i j p q, Offset G A a k W i j → Offset G B b k U p q →
    num G a R (k-1) + i = num G b S (k-1) + p →
    num G a R (k-2) + j ≠ num G b S (k-2) + q

lemma restrictOffset (T : G.IsTree) (H : Valid G S c k W) (lo : 2 ≤ k)
    (one : num G c W (k+1) = 1) :
    ∃ t, ∀ i j, Offset G S c k W i j → i = 0 ∨ i = 1 ∧ j = t := by
  obtain ⟨k,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  obtain ⟨a,l,_,s⟩ := H.onlyTip T one
  exact ⟨_,fun _ _ o => linearOffset T H l s one o⟩

lemma separate (T : G.IsTree) (H : Valid G A a k W) (J : Valid G B b k U)
    (lo : 2 ≤ k) (one : num G a W (k+1) = 1) (other : num G b U (k+1) = 1)
    (light : Light G A a k W) :
    ∃ R S, Tone G A a k W R ∧ Tone G B b k U S ∧
      R.card + (k-2) ≤ A.card ∧ S.card + (k-2) ≤ B.card ∧ Apart G A B a b k W U R S := by
  obtain ⟨ca,da,fa⟩ := rebate T H lo one
  obtain ⟨cb,db,fb⟩ := rebate T J lo other
  obtain ⟨_,oa⟩ := restrictOffset T H lo one
  obtain ⟨t,ob⟩ := restrictOffset T J lo other
  obtain ⟨u,sl⟩ := light
  by_cases h : ca < cb
  · obtain ⟨R,E,p,_,m⟩ := fa 1 0 le_rfl (by decide)
    obtain ⟨S,F,q,_,n⟩ := fb 0 0 (by decide) (by decide)
    refine ⟨R,S,E,F,by omega,by omega,?_⟩
    intro i j r s l f e
    have := oa i j l
    omega
  have free : ∃ x y : ℕ, x ≤ 1 ∧ y ≤ 1 ∧
      da + y ≠ db + x + t ∧ da + y + u ≠ db + x + t := by
    by_cases f : da ≠ db+t ∧ da+u ≠ db+t
    · exact ⟨0,0,by decide,by decide,by omega⟩
    by_cases g : da+1 ≠ db+t ∧ da+1+u ≠ db+t
    · exact ⟨0,1,by decide,le_rfl,by omega⟩
    exact ⟨1,0,le_rfl,by decide,by omega⟩
  obtain ⟨x,y,l,f,z⟩ := free
  obtain ⟨R,E,p,v,m⟩ := fa 0 x (by decide) l
  obtain ⟨S,F,q,w,n⟩ := fb 1 y le_rfl f
  refine ⟨R,S,E,F,by omega,by omega,?_⟩
  intro i j r s e g h'
  have := ob _ _ g
  have eq : i = 0 := by omega
  subst i
  have := sl j e
  omega

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

variable {A : Finset V}

lemma payOutside (T : G.IsTree) (sm : Forks G A) (lt : S.card < A.card)
    (H : Valid G S c (k+1) W) (one : num G c W (k+1+1) = 1)
    (l : Live G S c (k+1) W a) (heavy : ¬Light G S c (k+1) W) :
    ∃ R ⊆ cut G S c a, ED G (cut G S c a) c R ∧
      (∀ x ∈ R, G.dist c x ≤ k+1) ∧ R.card + 2*(k+1) ≤ (cut G S c a).card + 1 := by
  have e := l.2.1
  have J : Valid G (cut G S c a) c (k+1) (cut G W c a) :=
    ⟨(restrictG T e H.g l.1).1,fun _ m => H.ht _ (mem_filter.mp m).1,
      filter_subset_filter _ H.sw,H.outside T e⟩
  have low (x) (m : x ∈ cut G W c a) : G.dist c x ≤ k+1 := by
    have := J.ht x (J.sw m)
    by_contra! d
    have t : 0 < num G c (cut G W c a) (k+1+1) := num_pos.mpr ⟨x,m,by omega⟩
    have p : 0 < num G c (cut G W a c) (k+1+1) := l.2.2
    rw [split_num T e] at one
    omega
  let B := shortSet G (cut G S c a) c (k+1)
  have K := J.trimmed low
  have q (u : ℕ) : ∃ b, Live G B c k (cut G W c a) b ∧
      (label G c k (cut G W c a) b).1 ≠ u := by
    have f : ¬∀ j, Offset G S c (k+1) W 0 j → j = 0 ∨ j = u :=
      fun h => heavy ⟨u,h⟩
    push Not at f
    obtain ⟨j,o,h,n⟩ := f
    rcases o with r|⟨b,m,d,p⟩
    · exact (h r.2).elim
    have ne : a ≠ b := by
      rintro rfl
      have z := l.2.2
      rw [p] at z
      exact (Nat.lt_irrefl 0 z)
    have v : (label G c k (cut G W c a) b).1 = j := by
      change num G c (cut G (cut G W c a) b c) (k+1) = j
      rw [cutAway T e d ne]
      exact congrArg Prod.snd p
    have r := dist_eq_one_iff_adj.mpr d
    have t := other_branch_in_side T e d ne (x:=b) (by simp [r])
    exact ⟨b,⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m,t⟩,by omega⟩,d,by omega⟩,by omega⟩
  obtain ⟨x,m,_⟩ := q 0
  obtain ⟨y,n,h⟩ := q (label G c k (cut G W c a) x).1
  have s : B ⊆ cut G S c a := filter_subset _ _
  have p := card_le_card s
  have u : B.card < A.card := lt_of_le_of_lt (card_le_card (s.trans (filter_subset _ _))) lt
  obtain ⟨R,b,_,ed,f⟩ := paySplit T sm u K n m (by rintro rfl; contradiction)
  exact ⟨R,b.trans s,J.untrimAny T low b ed,fun _ t => (mem_filter.mp (b t)).2,by omega⟩

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

variable {A : Finset V}

lemma cheap (T : G.IsTree) (sm : Forks G A) (lt : S.card < A.card)
    (H : Valid G S c (k+1) W) (lo : 6 ≤ k) (one : num G c W (k+1+1) = 1)
    (heavy : ¬Light G S c (k+1) W) :
    ∃ i : ℕ, ∀ t : ℕ, t ≤ 1 → ∃ U, Valid G S c (k+1) U ∧
      num G c U (k+1+1) = 1 ∧ num G c U (k+1) = i+t ∧
      U.card + 2*(k+2) + 1 ≤ S.card := by
  obtain ⟨a,l,o,_⟩ := H.onlyTip T one
  have e := l.2.1
  obtain ⟨R,s,h,f,g⟩ := payOutside T sm lt H one l heavy
  have J := H.child T l.1 e
  obtain ⟨i,b⟩ := choices T J ((num_top_child k).trans o)
  refine ⟨num G c R (k+1) + i,?_⟩
  intro t m
  obtain ⟨Y,K,p,q⟩ := b t m
  obtain ⟨_,_,d⟩ := rebate T K (by omega) p
  obtain ⟨Z,D,_,_,cost⟩ := d 0 1 (by decide) le_rfl
  have r : num G a Z (k+1) = 1 := (same_top K.sw D.sub D.tip).trans p
  have u : num G a Z k = i+t := (num_same (fun v dv => D.keep v dv.ge)).trans q
  have j : num G c R (k+1+1) = 0 := by
    by_contra! n
    obtain ⟨v,vR,y⟩ := num_pos.mp (Nat.pos_of_ne_zero n)
    have := f v vR
    omega
  have sub : R ∪ Z ⊆ S := union_subset (s.trans (filter_subset _ _)) (D.sub.trans (filter_subset _ _))
  have ed : ED G S c (R ∪ Z) := by
    by_contra fail
    obtain ⟨v,_,_,_,_,y⟩ := insertBlocked T e H.g s D.sub h D.ed fail
    have eq : num G c (cut G R v c) (k+1+1) = num G c Z (k+1+1) :=
      y _ (fun _ i _ => H.ht _ (sub (mem_union.mpr
        ((mem_union.mp i).imp (fun m => (mem_filter.mp m).1) id))))
    rw [← num_up (i:=k+1) D.sub,r] at eq
    obtain ⟨x,m,d⟩ := num_pos.mp (show 0 < num G c (cut G R v c) (k+1+1) by omega)
    have := f x (mem_filter.mp m).1
    omega
  have add (n : ℕ) : num G c (R ∪ Z) (n+1) = num G c R (n+1) + num G a Z n := by
    rw [num_up D.sub]
    unfold num
    rw [← disjUnion_eq_union R Z ((join T e S).1.mono s D.sub)]
    change ((R.val + Z.val).map (G.dist c)).count _ = _
    rw [Multiset.map_add,Multiset.count_add]
  refine ⟨_,⟨H.g,H.ht,sub,ed⟩,by rw [add,j,r,zero_add],by rw [add,u,Nat.add_assoc],?_⟩
  have := TwoSeven.splitSize T e S
  rw [card_union_of_disjoint ((join T e S).1.mono s D.sub)]
  omega

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

def Only (G : SimpleGraph V) (S : Finset V) (c : V) (k : ℕ) (W : Finset V) (a b z : V) :=
  ∀ v, Live G S c k W v → v = a ∨ v = b ∨ v = z

lemma consecutive (T : G.IsTree) (lo : 6 ≤ k)
    (H : Valid G S c (k+1+1) W) (sm : Forks G S) (loss : Loss G S c (k+1+1))
    (l : Live G S c (k+1+1) W a) (one : (label G c (k+1+1) W a).1 = 1)
    (only : Only G S c (k+1+1) W a b z)
    (heavy : ¬Light G (cut G S a c) a (k+1) (cut G W a c)) :
    (label G c (k+1+1) W b).2+1 = (label G c (k+1+1) W z).2 ∨
    (label G c (k+1+1) W z).2+1 = (label G c (k+1+1) W b).2 := by
  have e := l.2.1
  obtain ⟨i,r⟩ := cheap T sm (proper H) (H.child T l.1 e) lo ((num_top_child _).trans one) heavy
  have p (t : ℕ) (m : t ≤ 1) :
      (label G c (k+1+1) W b).2 = i+t ∨ (label G c (k+1+1) W z).2 = i+t := by
    obtain ⟨U,J,o,v,q⟩ := r t m
    have bad : ¬ED G S c (splice G c a W U) := by
      intro d
      refine loss ⟨_,(erase_subset _ _).trans (move_sub H.sw J.sw),notMem_erase _ _,
        ed_erase_root d,?_⟩
      have := card_le_card (erase_subset c (splice G c a W U))
      have := toneSize T e H.sw J.sw
      have := TwoSeven.splitSize T e S
      have := card_le_card (show cut G W c a ⊆ cut G S c a from filter_subset_filter _ H.sw)
      omega
    obtain ⟨x,mx,f,n,⟨y,my,w,mw,d,rows⟩,_⟩ :=
      insertBlocked T e H.g (filter_subset_filter _ H.sw) J.sw (H.outside T e) J.ed bad
    let P := splice G c a W U
    have sub : P ⊆ S := move_sub H.sw J.sw
    have cmp (j : ℕ) (g : k+1+1 ≤ j) :
        num G c (cut G W x c) j = num G c U j := by
      have h : num G c (cut G P x c) j = num G c (cut G P a c) j :=
        descentBin (W:=P) T f e (mem_filter.mp my).2 (mem_filter.mp mw).2
          (fun _ u => H.ht _ (sub u)) d rows _ g
      rwa [show cut G P x c = _ from move_other T e f n J.sw,
        show cut G P a c = U from move_at J.sw] at h
    have u := cmp (k+1+1+1) (by omega)
    rw [← num_up (i:=k+1+1) J.sw,o] at u
    have lx : Live G S c (k+1+1) W x := ⟨mx,f,show 0 < num G c (cut G W x c) (k+1+1+1) by omega⟩
    have s : (label G c (k+1+1) W x).2 = i+t :=
      (cmp _ le_rfl).trans ((num_up J.sw).symm.trans v)
    rcases (only _ lx).resolve_left n with rfl|rfl
    · exact .inl s
    exact .inr s
  have := p 0 (by decide)
  have := p 1 le_rfl
  omega

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

variable {Y Z : Finset V}

lemma noClash (T : G.IsTree) (lo : 2 ≤ k)
    (ht : ∀ w ∈ Z, G.dist c w ≤ k+1+1)
    (ea : G.Adj c a) (eb : G.Adj c b)
    (H : Valid G (cut G S a c) a k W) (J : Valid G (cut G S b c) b k Y)
    (L : Tone G (cut G S a c) a k W R) (M : Tone G (cut G S b c) b k Y U)
    (ra : cut G Z a c = R) (rb : cut G Z b c = U)
    (sep : Apart G (cut G S a c) (cut G S b c) a b k W Y R U)
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S b c) (d : G.dist c x = G.dist c y)
    (rows : Z.val.map (G.dist x) = Z.val.map (G.dist y)) : False := by
  have cmp (i : ℕ) (hi : (k-2) ≤ i) :
      num G a R i + part G Z c x (i+1) 1 =
      num G b U i + part G Z c y (i+1) 1 := by
    have f := two_levels (i:=i+1) T d rows (fun w m => (ht w m).trans (by omega))
    rw [part_zero T ea (mem_filter.mp mx).2,part_zero T eb (mem_filter.mp my).2] at f
    change num G c (cut G Z a c) (i+1) + _ = num G c (cut G Z b c) (i+1) + _ at f
    rw [ra,rb,← num_up (i:=i) L.sub,← num_up (i:=i) M.sub] at f
    exact f
  have ca := cmp (k-1) (by omega)
  have cb := cmp (k-2) le_rfl
  rw [show k-1+1 = k by omega] at ca
  rw [show k-2+1 = k-1 by omega] at cb
  exact sep _ _ _ _ (offsetOf T lo H ea L ra mx) (offsetOf T lo J eb M rb my) ca cb

lemma localRows (T : G.IsTree) (e : G.Adj c a)
    (ed : ED G (cut G S a c) a (cut G Z a c))
    (mx : x ∈ cut G S a c) (my : y ∈ cut G S a c) (d : G.dist c x = G.dist c y)
    (rows : Z.val.map (G.dist x) = Z.val.map (G.dist y)) : x = y := by
  have dx := (mem_filter.mp mx).2
  have dy := (mem_filter.mp my).2
  exact outerED T e.symm ed (mem_filter.mp mx).1 (mem_filter.mp my).1 dx dy (by omega) rows

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

variable {A B C Y Z : Finset V}

lemma joinThree (T : G.IsTree) (lo : 2 ≤ k) (H : Valid G S c (k+1) W)
    (l : Live G S c (k+1) W a) (m : Live G S c (k+1) W b) (n : Live G S c (k+1) W z)
    (only : Only G S c (k+1) W a b z)
    (E : Valid G (cut G S a c) a k A) (F : Valid G (cut G S b c) b k B)
    (L : Tone G (cut G S a c) a k A R) (M : Tone G (cut G S b c) b k B U)
    (D : ED G (cut G S z c) z C)
    (oa : num G a R (k+1) = 1) (ob : num G b U (k+1) = 1) (oz : num G z C (k+1) = 1)
    (na : num G a R k ≠ num G z C k) (nb : num G b U k ≠ num G z C k)
    (sep : Apart G (cut G S a c) (cut G S b c) a b k A B R U)
    (sub : Z ⊆ S) (ra : cut G Z a c = R) (rb : cut G Z b c = U) (rz : cut G Z z c = C)
    (rest : ∀ v, G.Adj c v → v ≠ a → v ≠ b → v ≠ z → cut G Z v c = cut G W v c) :
    ED G S c Z := by
  have ea := l.2.1
  have eb := m.2.1
  have ez := n.2.1
  have ht : ∀ w ∈ Z, G.dist c w ≤ k+1+1 := fun _ w => H.ht _ (sub w)
  have which (v) (s : v ∈ S) (e : G.Adj c v) (p : 0 < (label G c (k+1) Z v).1) :
      v = a ∨ v = b ∨ v = z := by
    by_contra! t
    rw [← num_top_child,rest v e t.1 t.2.1 t.2.2,num_top_child] at p
    exact t.2.2 (((only v ⟨s,e,p⟩).resolve_left t.1).resolve_left t.2.1)
  intro x mx y my d rows
  by_cases h : G.dist c x = 0
  · exact (T.connected.dist_eq_zero_iff.mp h).symm.trans
      (T.connected.dist_eq_zero_iff.mp (d.symm.trans h))
  obtain ⟨v,s,e,dx⟩ := launch T H.g mx (by omega)
  obtain ⟨w,t,f,dy⟩ := launch T H.g my (by omega)
  have p := descentBin T e f dx dy ht d rows
  have hi : (label G c (k+1) Z v).1 = (label G c (k+1) Z w).1 := p _ (by omega)
  have low : num G v (cut G Z v c) k = num G w (cut G Z w c) k := by
    rw [num_low_child,num_low_child]; exact p _ le_rfl
  have zero (u) (g : G.Adj c u) (q : ¬0 < (label G c (k+1) Z u).1) :
      cut G Z u c = cut G W u c := by
    rw [← num_top_child] at q
    apply rest _ g
    · rintro rfl; rw [ra,oa] at q; omega
    · rintro rfl; rw [rb,ob] at q; omega
    · rintro rfl; rw [rz,oz] at q; omega
  by_cases pos : 0 < (label G c (k+1) Z v).1
  swap
  · exact Exchange.copyPair T H.ed e f mx my dx dy d rows (zero _ e pos)
      (zero _ f (by rw [← hi]; exact pos))
  have xv : x ∈ cut G S v c := mem_filter.mpr ⟨mx,dx⟩
  have yw : y ∈ cut G S w c := mem_filter.mpr ⟨my,dy⟩
  rcases which v s e pos with rfl|rfl|rfl <;>
    rcases which w t f (hi ▸ pos) with rfl|rfl|rfl
  · exact localRows T e (by rw [ra]; exact L.ed) xv yw d rows
  · exact (noClash T lo ht e f E F L M ra rb sep xv yw d rows).elim
  · rw [ra,rz] at low; exact (na low).elim
  · exact (noClash T lo ht f e E F L M ra rb sep yw xv d.symm rows.symm).elim
  · exact localRows T e (by rw [rb]; exact M.ed) xv yw d rows
  · rw [rb,rz] at low; exact (nb low).elim
  · rw [rz,ra] at low; exact (na low.symm).elim
  · rw [rz,rb] at low; exact (nb low.symm).elim
  exact localRows T e (by rw [rz]; exact D) xv yw d rows

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

variable {A B C Z : Finset V}

lemma cutTotal (T : G.IsTree) (ea : G.Adj c a) (eb : G.Adj c b) (ez : G.Adj c z)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) (S : Finset V) :
    (cut G (cut G (cut G S c a) c b) c z).card + (cut G S z c).card +
      (cut G S b c).card + (cut G S a c).card = S.card := by
  have h := TwoSeven.splitSize T ez (cut G (cut G S c a) c b)
  have j := TwoSeven.splitSize T eb (cut G S c a)
  rw [cutAway T eb ez bz,cutAway T ea ez az] at h
  rw [cutAway T ea eb ab] at j
  rw [h,j,TwoSeven.splitSize T ea]

lemma spent (T : G.IsTree) (mc : c ∈ S) (loss : Loss G S c (k+1)) (lo : 7 ≤ k)
    (ea : G.Adj c a) (eb : G.Adj c b) (ez : G.Adj c z)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (sa : R.card + (k-2) ≤ (cut G S a c).card)
    (sb : U.card + (k-2) ≤ (cut G S b c).card)
    (sz : C.card + (k-2) + 1 ≤ (cut G S z c).card)
    (sub : Z ⊆ S) (ra : cut G Z a c = R) (rb : cut G Z b c = U) (rz : cut G Z z c = C)
    (ed : ED G S c Z) : False := by
  let Y := Z.erase c
  have sy : Y ⊆ S := (erase_subset _ _).trans sub
  apply loss
  refine ⟨Y,sy,notMem_erase _ _,ed_erase_root ed,?_⟩
  have same (v : V) : cut G Y v c = cut G Z v c := by
    ext x
    simp only [Y,cut,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h =>
      ⟨⟨by rintro rfl; have := h.2; simp at this,h.1⟩,h.2⟩⟩
  have q := cutTotal T ea eb ez ab az bz Y
  rw [same,same,same,ra,rb,rz] at q
  have r := cutTotal T ea eb ez ab az bz S
  have p : (cut G (cut G (cut G Y c a) c b) c z).card <
      (cut G (cut G (cut G S c a) c b) c z).card := by
    apply card_lt_card
    refine ⟨filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _ sy)),fun t => ?_⟩
    have h : c ∈ cut G (cut G (cut G S c a) c b) c z := by
      simp [cut,mc,dist_eq_one_iff_adj.mpr ea.symm,dist_eq_one_iff_adj.mpr eb.symm,
        dist_eq_one_iff_adj.mpr ez.symm]
    exact notMem_erase c Z (mem_filter.mp (mem_filter.mp (mem_filter.mp (t h)).1).1).1
  omega

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}

open MixedEight
namespace TrioLong

lemma lightWins (T : G.IsTree) (lo : 7 ≤ k) (H : Valid G S c (k+1) W)
    (loss : Loss G S c (k+1)) (one : SameA G S c (k+1) W 1)
    (l : Live G S c (k+1) W a) (m : Live G S c (k+1) W b) (n : Live G S c (k+1) W z)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) (only : Only G S c (k+1) W a b z)
    (light : Light G (cut G S a c) a k (cut G W a c)) : False := by
  have ea := l.2.1
  have eb := m.2.1
  have ez := n.2.1
  have A := H.child T l.1 ea
  have p : num G a (cut G W a c) (k+1) = 1 := (num_top_child k).trans (one _ l)
  obtain ⟨V',D,r,h⟩ := freeB T (H.child T n.1 ez) ((num_top_child k).trans (one _ n))
    (num G a (cut G W a c) k)
  obtain ⟨B,F,q,j⟩ := freeB T (H.child T m.1 eb) ((num_top_child k).trans (one _ m)) (num G z V' k)
  obtain ⟨R,U,L,M,sa,sb,sep⟩ := separate T A F (by omega) p q light
  obtain ⟨_,_,d⟩ := rebate T D (by omega) r
  obtain ⟨C,N,_,_,sz⟩ := d 0 1 (by decide) le_rfl
  let Z := splice G c z (splice G c b (splice G c a W R) U) C
  have sub : Z ⊆ S := move_sub (move_sub (move_sub H.sw L.sub) M.sub) N.sub
  have ra : cut G Z a c = R := by
    unfold Z; rw [move_other T ez ea az N.sub,move_other T eb ea ab M.sub,move_at L.sub]
  have rb : cut G Z b c = U := by
    unfold Z; rw [move_other T ez eb bz N.sub,move_at M.sub]
  have rz : cut G Z z c = C := move_at N.sub
  apply spent T H.g.1 loss lo ea eb ez ab az bz sa sb sz sub ra rb rz
  have eq : num G z C k = num G z V' k := num_same fun _ t => N.keep _ t.ge
  refine joinThree T (by omega) H l m n only A F L M N.ed
    ((same_top A.sw L.sub L.tip).trans p) ((same_top F.sw M.sub M.tip).trans q)
    ((same_top D.sw N.sub N.tip).trans r) ?_ ?_ sep sub ra rb rz ?_
  · rw [eq,show num G a R k = num G a (cut G W a c) k from num_same fun _ t => L.keep _ t.ge]
    exact h.symm
  · rw [eq,show num G b U k = num G b B k from num_same fun _ t => M.keep _ t.ge]
    exact j
  intro v e va vb vz
  unfold Z
  rw [move_other T ez e vz N.sub,move_other T eb e vb M.sub,move_other T ea e va L.sub]

theorem noTrio (T : G.IsTree) (lo : 8 ≤ k) (H : Valid G S c k W)
    (sm : Forks G S) (loss : Loss G S c k) (one : SameA G S c k W 1)
    (l : Live G S c k W a) (m : Live G S c k W b) (n : Live G S c k W z)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) (only : Only G S c k W a b z) : False := by
  obtain ⟨k,rfl⟩ : ∃ i, k = i+1+1 := ⟨k-2,by omega⟩
  have ob : Only G S c (k+1+1) W b a z := fun v h => by
    have q := only v h; tauto
  have oz : Only G S c (k+1+1) W z a b := fun v h => by
    have q := only v h; tauto
  have p := consecutive T (by omega) H sm loss l (one _ l) only
    (lightWins T (by omega) H loss one l m n ab az bz only)
  have q := consecutive T (by omega) H sm loss m (one _ m) ob
    (lightWins T (by omega) H loss one m l n ab.symm bz az ob)
  have r := consecutive T (by omega) H sm loss n (one _ n) oz
    (lightWins T (by omega) H loss one n l m az.symm bz.symm ab oz)
  omega

end TrioLong
end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

namespace OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1 Route1908
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S W U R : Finset V}
  {c a b x y z : V} {k i j r : ℕ}
open MixedEight

lemma fourthLive (T : G.IsTree) (lo : 8 ≤ k) (H : Shortage G S c k W)
    (P : Pattern G S c k W) (sm : Forks G S) (loss : Loss G S c k)
    (l : Live G S c k W a) (p : (label G c k W a).1 = 1) (b z : V) :
    ∃ v, Live G S c k W v ∧ v ≠ a ∧ v ≠ b ∧ v ≠ z := by
  have one : SameA G S c k W 1 := by
    intro v m
    have := m.2.2
    by_contra! n
    have := (P a v l m (by omega)).1
    omega
  by_contra! h
  have cover (v) (m : Live G S c k W v) : v = a ∨ v = b ∨ v = z := by
    by_cases e : v = a
    · exact .inl e
    by_cases f : v = b
    · exact .inr (.inl f)
    exact .inr (.inr (h v m e f))
  obtain ⟨u,w,t,uw,ut,wt,lu,lw,lt⟩ := H.three
  apply TrioLong.noTrio T lo (valid_good H.good) sm loss one lu lw lt uw ut wt
  intro v m
  have := cover u lu
  have := cover w lw
  have := cover t lt
  have := cover v m
  grind

lemma shortPair (T : G.IsTree) (lo : 8 ≤ k) (H : Shortage G S c k W)
    (sm : SmallerPay G S) (loss : Loss G S c k)
    (sh : Reserve.Sole G S c k) (reach : ∀ v ∈ S, G.Adj c v → Reserve.Reaches G S c k v)
    (sy : Reserve.Short G S c k y) (l : Live G S c k W a) (one : (label G c k W a).1 = 1) :
    ∃ z, Live G S c k W z ∧ z ≠ a ∧ (label G c k W z).2 = (label G c k W a).2 := by
  cases k with
  | zero => omega
  | succ k =>
    have J := valid_good H.good
    have K := J.child T l.1 l.2.1
    have m := reach _ sy.1 sy.2.1
    have only (v) (s : v ∈ S) (e : G.Adj c v) (n : v ≠ y) : Live G S c (k+1) W v := by
      by_cases q : Reserve.Reaches G S c (k+1+1) v
      · obtain ⟨x,u,d⟩ := q
        exact live_sat T (by omega : 0 < k+1) (H.sat W J.sw J.ed) s e
          ⟨x,u,le_antisymm (J.ht x (mem_filter.mp u).1) d⟩
      exact False.elim (n (sh v y ⟨s,e,q⟩ sy (reach v s e) m))
    have D : Trial G S c k W a (cut G W a c) := ⟨l,K.sw,K.ed,fun _ _ _ => Iff.rfl⟩
    obtain ⟨z,g,r,u⟩ := shortRepeat T H (by omega) sm loss sy.1 sy.2.1
      (fun v w => by by_contra! h; exact sy.2.2 ⟨v,w,by omega⟩) m only D one
    exact ⟨z,g,r,(congrArg Prod.snd u).trans (num_low_child k)⟩

end OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2

open Finset SimpleGraph OMA.R_arxiv_1908_05879_R1 OMA.R_arxiv_1908_05879_R1_H2_R3
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2
  OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1.F2.MixedEight

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_arxiv_1908_05879_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V inst G S c k d h side row ed g ht neighbor tall T lo gs small hs three sat_all arm W sw ew sh
  have hk : 2 ≤ k := by omega
  obtain ⟨U,H,L,r⟩ := chooseB (k:=k) gs hs sw ew
  have eu := H.2.2.2.1
  by_cases poor : ∀ A ⊆ S, ED G S c A → Tips G S c k U A → (score G S c (k+2) A).card < 2*k
  swap
  · right
    push Not at poor
    obtain ⟨A,sa,ea,ta,pay⟩ := poor
    have sub := (erase_subset c A).trans sa
    have e : ED G S c (A.erase c) := ed_erase_root ea
    refine ⟨A.erase c,sub,notMem_erase _ _,?_,fun x m y n _ => e x m y n,?_⟩
    · intro v s d
      change G.dist c v = k+1 at d
      have nv : v ≠ c := by rintro rfl; simp at d
      exact mem_erase.trans ((and_iff_right nv).trans ((ta v s d).trans (r v s d)))
    have out : c ∉ score G S c (k+2) A := by simp [score]
    have inc : insert c (score G S c (k+2) A) ⊆ S \ (A.erase c) :=
      insert_subset (mem_sdiff.mpr ⟨gs.1,notMem_erase _ _⟩)
        ((filter_subset _ _).trans (sdiff_subset_sdiff Subset.rfl (erase_subset _ _)))
    have le := card_le_card inc
    rw [card_insert_of_notMem out,card_sdiff_of_subset sub] at le
    have := card_le_card sub
    omega
  by_cases win : ∃ R ⊆ S, c ∉ R ∧ ED G S c R ∧ R.card + 2*(k+1) ≤ S.card+1
  · obtain ⟨R,s,n,e,p⟩ := win
    exact Or.inr <| Parent1908.restore T gs.1 hs sw ew (sat_all W sw ew) s e (sat_all R s e) n p
  have fork : Parent1908.PayFork G S c k := by
    intro A le m cl t e f
    exact (small A le c k ⟨m,cl⟩ t e).2 f
  have less : ∀ A ⊆ S, ED G S c A → Tips G S c k U A → (score G S c (k+1) A).card < 2*k := by
    intro A sa ea ta
    refine lt_of_le_of_lt (card_le_card ?_) (poor A sa ea ta)
    intro x m
    obtain ⟨w,h,j⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨w,h,by omega⟩
  suffices S0 : Shortage G S c k U by
    have P := S0.pattern T hk fork win
    have sm : Forks G S := fun a i A le m cl t e f => (small A le a i ⟨m,cl⟩ t e).2 f
    have sp : SmallerPay G S := fun a i A le m cl t e => (small A le a i ⟨m,cl⟩ t e).1
    have lv (x) (m : tall x) : Live G S c k U x :=
      live_sat T (by omega : 0 < k) (sat_all U H.2.2.1 eu) m.1 m.2.1 m.2.2
    have tl (x) (l : Live G S c k U x) : tall x := by
      obtain ⟨w,u,m,r⟩ := pos.mp l.2.2
      exact ⟨l.1,l.2.1,w,mem_filter.mpr ⟨H.2.2.1 u,m⟩,r⟩
    have sole := Reserve.sole_of T sw sh
    obtain ⟨reach,short⟩ := Reserve.shortResult T (by omega) S0 P sm win
      (fun v l => arm v (tl v l)) sole
    left
    refine ⟨U,H.2.2.1,eu,r,?_,fun a n => reach _ n.1 n.2,?_,?_,?_⟩
    · intro A s e t
      change num G c U k ≤ num G c A k
      rw [num_card,num_card]
      exact L A s e t
    · intro a n f
      have sa : Reserve.Short G S c k a := by
        refine ⟨n.1,n.2,?_⟩
        rintro ⟨x,m,p⟩
        exact f ⟨n.1,n.2,x,m,le_antisymm (hs x (mem_filter.mp m).1) p⟩
      obtain ⟨one,big,rig,_⟩ := short a sa
      refine ⟨big,rig,?_⟩
      intro b u
      obtain ⟨z,m,y,j⟩ := shortPair T lo S0 sp win sole reach sa (lv _ u) (one _ (lv _ u))
      exact ⟨one _ (lv _ u),z,tl _ m,y,j⟩
    · intro a b z u _ _ e
      obtain ⟨v,l,q⟩ := fourthLive T lo S0 P sm win (lv a u) e b z
      exact ⟨v,tl v l,q⟩
    intro a b u v e
    have la := lv a u
    have lb := lv b v
    have lt : (label G c k U a).1 < (label G c k U b).1 := e
    refine ⟨afterNine T lo S0 P sm win la lb lt,(arrangement T lo S0 P sm win la lb lt).1,
      fun x t n => (P a b la lb lt).2 x (lv x t) n,Exchange.forcedBound T lo S0 P sm win la lb lt,
      structuralStem T lo S0 P sm sp win la lb lt,?_⟩
    cases k with
    | zero => omega
    | succ k =>
      rcases sevenOrPair T (by omega) S0 P sm win la lb lt with stem|⟨z,l,i,j,t,o⟩
      · exact Or.inl stem
      exact Or.inr ⟨z,tl _ l,i,j,congrArg Prod.snd t,fun x g => o _ (lv x g)⟩
  refine ⟨H,L,?_,less U H.2.2.1 eu (fun _ _ _ => Iff.rfl),less,sat_all,
    poor U H.2.2.1 eu (fun _ _ _ => Iff.rfl),poor⟩
  obtain ⟨a,b,z,na,nb,nc,ja,jb,jz⟩ := three
  have act {b : V} := live_sat (b:=b) T (by omega : 0 < k) (sat_all U H.2.2.1 eu)
  exact ⟨a,b,z,na,nb,nc,act ja.1 ja.2.1 ja.2.2,
      act jb.1 jb.2.1 jb.2.2,act jz.1 jz.2.1 jz.2.2⟩
