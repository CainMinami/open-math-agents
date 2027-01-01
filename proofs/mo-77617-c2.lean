import OMAStatements.S_mo_77617_c2

open OMA.S_mo_77617_c2 Ordinal Cardinal Order

namespace UnaryReflection

abbrev O := Ordinal.{0}
abbrev Env (n : ℕ) := Fin n → O
variable {n : ℕ} (K : O) (R : Set O)

/-- Keep the low coordinates and fill the other positions from z. -/
noncomputable def mix (c : O) (x z : Env n) : Env n :=
  fun i => if x i < c then x i else z i

lemma mix_cons (c u v : O) (x z : Env n) :
    mix c (Fin.cons u x) (Fin.cons v z) =
      Fin.cons (if u < c then u else v) (mix c x z) := by
  funext i
  cases i using Fin.cases <;> simp [mix]

/-- A finite color of the low part determines truth for every high part.
For a quantified variable record all colors of low extensions and the
single color with a new high placeholder. -/
lemma colors (c : O) (hc : c ≤ K) (p : Formula n) :
    ∃ T : Type, Finite T ∧ ∃ g : Env n → T,
      ∀ x y, g x = g y → ∀ z : Env n, (∀ i, c ≤ z i) →
        (Holds K R p (mix c x z) ↔ Holds K R p (mix c y z)) := by
  induction p with
  | bot => exact ⟨Unit, inferInstance, fun _ => (), by intros; rfl⟩
  | mem i j =>
    refine ⟨Prop × Prop × Prop, inferInstance,
      fun x => (x i < c, x j < c, x i < x j), ?_⟩
    intro x y h z hz
    simp only [Prod.mk.injEq] at h
    obtain ⟨hi,hj,hij⟩ := h
    simp only [Holds, mix, hi, hj]
    by_cases a : y i < c <;> by_cases b : y j < c
    · simp [a,b,hij]
    · simp [a,b,lt_of_lt_of_le (hi.mpr a) (hz j),lt_of_lt_of_le a (hz j)]
    · simp [a,b,not_lt_of_ge ((hj.mpr b).le.trans (hz i)),not_lt_of_ge (b.le.trans (hz i))]
    · simp [a,b]
  | pred i =>
    refine ⟨Prop × Prop, inferInstance, fun x => (x i < c, x i ∈ R), ?_⟩
    intro x y h z hz
    simp only [Prod.mk.injEq] at h
    simp only [Holds, mix, h.1]
    split <;> simp [h.2]
  | neg p ih =>
    obtain ⟨T,ht,g,hg⟩ := ih
    exact ⟨T,ht,g,fun x y h z hz => not_congr (hg x y h z hz)⟩
  | conj p q ih iq =>
    obtain ⟨T,ht,g,hg⟩ := ih
    obtain ⟨U,hu,f,hf⟩ := iq
    refine ⟨T × U, inferInstance, fun x => (g x, f x), ?_⟩
    intro x y h z hz
    simp only [Prod.mk.injEq] at h
    exact and_congr (hg x y h.1 z hz) (hf x y h.2 z hz)
  | @ex m p ih =>
    obtain ⟨T,ht,g,hg⟩ := ih
    let f := fun x : Env m =>
      (g (Fin.cons c x), Set.range fun u : Set.Iio c => g (Fin.cons u.val x))
    refine ⟨T × Set T, inferInstance, f, ?_⟩
    have transfer : ∀ x y, f x = f y → ∀ z : Env m, (∀ i, c ≤ z i) →
        Holds K R (.ex p) (mix c x z) → Holds K R (.ex p) (mix c y z) := by
      intro x y h z hz he
      rw [Holds] at he ⊢
      obtain ⟨u,hu,hp⟩ := he
      simp only [f, Prod.mk.injEq] at h
      by_cases lo : u < c
      · have mem : g (Fin.cons u x) ∈ Set.range
            (fun v : Set.Iio c => g (Fin.cons v.val y)) :=
          h.2 ▸ (show g (Fin.cons u x) ∈ Set.range
            (fun v : Set.Iio c => g (Fin.cons v.val x)) from ⟨⟨u,lo⟩, rfl⟩)
        obtain ⟨v,hv⟩ := mem
        have e := hg _ _ hv.symm (Fin.cons c z)
            (by intro i; cases i using Fin.cases <;> simp [hz])
        rw [mix_cons, mix_cons, if_pos lo, if_pos (show v.val < c from v.property)] at e
        exact ⟨v.val, lt_of_lt_of_le v.property hc, e.mp hp⟩
      · have e := hg _ _ h.1 (Fin.cons u z)
          (by intro i; cases i using Fin.cases <;> simp [hz, le_of_not_gt lo])
        simp only [mix_cons, lt_self_iff_false, if_false] at e
        exact ⟨u,hu,e.mp hp⟩
    exact fun x y h z hz => ⟨transfer x y h z hz, transfer y x h.symm z hz⟩

variable (hK : ℵ₀ < K.cof)
include hK

lemma bound (p : Formula (n+1)) (c : O) (hc : c < K) :
    ∃ d < K, ∀ x : Env n, (∀ i, x i < c) → Holds K R (.ex p) x →
      ∃ u < d, Holds K R p (Fin.cons u x) := by
  classical
  obtain ⟨T,ht,g,hg⟩ := colors K R c hc.le p
  let P := fun (t : T) (u : O) => ∃ x : Env n, (∀ i, x i < c) ∧
    g (Fin.cons c x) = t ∧ c ≤ u ∧ u < K ∧ Holds K R p (Fin.cons u x)
  have pick : ∀ t, ∃ d < K, (∃ u, P t u) → ∃ u < d, P t u := by
    intro t
    by_cases h : ∃ u, P t u
    · obtain ⟨u,hu⟩ := h
      have uk : u < K := by
        obtain ⟨_,_,_,_,a,_⟩ := hu
        exact a
      exact ⟨succ u, (Ordinal.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans hK)).succ_lt uk,
        fun _ => ⟨u, lt_succ u, hu⟩⟩
    · exact ⟨c,hc,fun a => (h a).elim⟩
  choose d hd useD using pick
  refine ⟨max c (⨆ t, d t), max_lt hc
    (Ordinal.iSup_lt_of_lt_cof (mk_le_aleph0.trans_lt hK) hd), ?_⟩
  intro x hx he
  rw [Holds] at he
  obtain ⟨u,hu,hp⟩ := he
  by_cases lo : u < c
  · exact ⟨u, lt_of_lt_of_le lo (le_max_left _ _), hp⟩
  let t := g (Fin.cons c x)
  obtain ⟨v,hv,y,hy,eq,cv,_,py⟩ := useD t ⟨u,x,hx,rfl,le_of_not_gt lo,hu,hp⟩
  refine ⟨v,hv.trans_le ((Ordinal.le_iSup d t).trans (le_max_right _ _)), ?_⟩
  have e := hg (Fin.cons c y) (Fin.cons c x) eq (fun _ => v) (fun _ => cv)
  have aux : ∀ w : Env n, (∀ i, w i < c) →
      mix c (Fin.cons c w) (fun _ => v) = Fin.cons v w := by
    intro w hw
    funext i
    cases i using Fin.cases <;> simp [mix,hw]
  rw [aux y hy, aux x hx] at e
  exact e.mp py

omit hK in
def ClosedAt (f : O → O) (a : O) : Prop :=
  ∀ b < a, ∃ c < a, b < c ∧ f c ≤ a

omit hK in
lemma smaller {f g : O → O} {a : O} (h : ClosedAt g a)
    (le : ∀ c, f c ≤ g c) : ClosedAt f a := by
  intro b hb
  obtain ⟨c,hc,bc,ga⟩ := h b hb
  exact ⟨c,hc,bc,(le c).trans ga⟩

lemma reflectAt (p : Formula n) :
    ∃ f : O → O, (∀ c < K, f c < K) ∧
      ∀ a, 0 < a → a ≤ K → ClosedAt f a → ∀ x : Env n, (∀ i, x i < a) →
        (Holds K R p x ↔ Holds a (R ∩ Set.Iio a) p x) := by
  induction p with
  | bot => exact ⟨id, fun _ h => h, by intros; rfl⟩
  | mem => exact ⟨id, fun _ h => h, by intros; rfl⟩
  | pred i =>
    refine ⟨id, fun _ h => h, ?_⟩
    intro a _ _ _ x hx
    simp [Holds,hx]
  | neg p ih =>
    obtain ⟨f,hf,ef⟩ := ih
    exact ⟨f,hf,fun a ha ak h x hx => not_congr (ef a ha ak h x hx)⟩
  | conj p q ih iq =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := iq
    refine ⟨fun c => max (f c) (g c), fun c h => max_lt (hf c h) (hg c h), ?_⟩
    intro a ha ak h x hx
    exact and_congr (ef a ha ak (smaller h (fun _ => le_max_left _ _)) x hx)
      (eg a ha ak (smaller h (fun _ => le_max_right _ _)) x hx)
  | @ex m p ih =>
    obtain ⟨f,hf,ef⟩ := ih
    choose g hg eg using fun c : Set.Iio K => bound K R hK p c.val c.property
    let F := fun c => if h : c < K then max (f c) (g ⟨c,h⟩) else f c
    refine ⟨F, ?_, ?_⟩
    · intro c hc
      simpa only [F,dif_pos hc] using max_lt (hf c hc) (hg ⟨c,hc⟩)
    intro a ha ak h x hx
    have cl : ClosedAt f a := smaller h (by
      intro c
      unfold F
      split
      · exact le_max_left _ _
      · exact le_rfl)
    have e := fun (u : O) (hu : u < a) => ef a ha ak cl (Fin.cons u x)
      (by intro i; cases i using Fin.cases <;> simp [hu,hx])
    constructor
    · intro he
      obtain ⟨c,hc,xb,fc⟩ := h (Finset.univ.sup x)
        ((Finset.sup_lt_iff ha).mpr (fun i _ => hx i))
      have ck := hc.trans_le ak
      obtain ⟨u,hu,hp⟩ := eg ⟨c,ck⟩ x (by
        intro i
        exact (Finset.le_sup (f := x) (Finset.mem_univ i)).trans_lt xb) he
      simp only [F,dif_pos ck] at fc
      have ua := hu.trans_le ((le_max_right _ _).trans fc)
      exact ⟨u,ua,(e u ua).mp hp⟩
    · rintro ⟨u,hu,hp⟩
      exact ⟨u,hu.trans_le ak,(e u hu).mpr hp⟩

/-- Iterate the bounds countably often, staying below K. -/
lemma reflectSentence (p : Formula 0) (hp : Holds K R p Fin.elim0) :
    ∃ a < K, Holds a (R ∩ Set.Iio a) p Fin.elim0 := by
  obtain ⟨f,hf,ef⟩ := reflectAt K R hK p
  have lim := Ordinal.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans hK)
  let s : ℕ → O := Nat.rec 0 (fun _ b => max (succ b) (f b))
  have hs : ∀ i, s i < K := by
    intro i
    induction i with
    | zero => exact lim.bot_lt
    | succ i ih => exact max_lt (lim.succ_lt ih) (hf _ ih)
  let a := ⨆ i, s i
  have ak : a < K := Ordinal.iSup_lt_of_lt_cof (mk_le_aleph0.trans_lt hK) hs
  have sa : ∀ i, s i < a := fun i =>
    (lt_succ (s i)).trans_le ((le_max_left _ (f (s i))).trans (Ordinal.le_iSup s (i+1)))
  have cl : ClosedAt f a := by
    intro b hb
    obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp hb
    exact ⟨s i,sa i,hi,(le_max_right (succ (s i)) _).trans (sa (i+1)).le⟩
  exact ⟨a,ak,(ef a (sa 0) ak.le cl Fin.elim0 (fun i => Fin.elim0 i)).mp hp⟩

end UnaryReflection

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77617_c2.main) := by
  intro eqv
  let w : Ordinal.{0} := ω_ 1
  have lim : IsSuccLimit w := isSuccLimit_omega 1
  have hw : w.cof = ℵ_ 1 := cof_omega_one
  have big : ℵ_ 1 < ℵ_ w := aleph_lt_aleph.mpr (one_lt_omega0.trans omega0_lt_omega_one)
  have sing : (ℵ_ w).IsSingular := isSingular_aleph_iff.mpr ⟨lim, hw.trans_lt big⟩
  apply sing.not_isRegular
  apply (eqv _ (aleph0_lt_aleph_one.trans big)).mp
  intro p R _ hp
  have cf : ℵ₀ < (ℵ_ w).ord.cof := by
    rw [ord_aleph, cof_omega lim, hw]
    exact aleph0_lt_aleph_one
  exact UnaryReflection.reflectSentence _ R cf p hp
