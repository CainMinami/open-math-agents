import OMAStatements.S_mo_77617_c2

section
open OMA.S_mo_77617_c2 Ordinal Cardinal Order

namespace UnaryReflection

abbrev O := Ordinal.{0}
abbrev Env (n : ℕ) := Fin n → O
variable {n : ℕ} (K : O) (R : Set O)

/-- Keep the coordinates below c and fill the other positions from z, raised to at least c. -/
noncomputable def mix (c : O) (x z : Env n) : Env n :=
  fun i => if x i < c then x i else max c (z i)

lemma mix_cons (c u v : O) (x z : Env n) :
    mix c (Fin.cons u x) (Fin.cons v z) =
      Fin.cons (if u < c then u else max c v) (mix c x z) := by
  funext i
  cases i using Fin.cases <;> simp [mix]

/-- Only finitely many predicates of the high part arise from all low parts. -/
lemma colors (c : O) (hc : c < K) (p : Formula n) :
    (Set.range fun x z => Holds K R p (mix c x z)).Finite := by
  induction p with
  | bot => exact Set.finite_range_const (c := ⊥)
  | mem i j =>
    refine (Set.finite_range fun (t : Prop × Prop × Prop) z =>
        t.1 ∧ (t.2.1 → t.2.2) ∨ ¬t.1 ∧ ¬t.2.1 ∧ max c (z i) < max c (z j)).subset
      fun _ ⟨x, h⟩ => h ▸ ⟨(x i < c, x j < c, x i < x j), by ext; grind [Holds, mix]⟩
  | pred i =>
    refine (Set.finite_range fun (t : Prop × Prop) z => t.1 ∧ t.2 ∨ ¬t.1 ∧ max c (z i) ∈ R).subset
      fun _ ⟨x, h⟩ => h ▸ ⟨(x i < c, x i ∈ R), by ext; grind [Holds, mix]⟩
  | neg p ih => exact (ih.image compl).subset fun _ ⟨x, h⟩ => ⟨_, ⟨x, rfl⟩, h⟩
  | conj p q ih iq =>
    exact (ih.image2 (· ⊓ ·) iq).subset fun _ ⟨x, h⟩ => ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, h⟩
  | ex p ih =>
    refine (ih.finite_subsets.image fun S z => ∃ g ∈ S, ∃ v < K, g (Fin.cons v z)).subset
      fun _ ⟨x, h⟩ => h ▸ ⟨(fun y z => Holds K R p (mix c (Fin.cons y x) z)) '' Set.Iic c,
        fun _ ⟨_, _, e⟩ => ⟨_, e⟩, funext fun z => propext ?_⟩
    simp only [Set.exists_mem_image, Holds, mix_cons]
    exact ⟨fun ⟨y, (_ : y ≤ c), v, _, h⟩ => ⟨_, by grind [max_lt], h⟩,
      fun ⟨u, hu, h⟩ => ⟨min u c, min_le_right u c, u, hu, by grind⟩⟩

def ClosedAt (f : O → O) (a : O) :=
  ∀ b < a, ∃ c < a, b < c ∧ f c ≤ a

lemma smaller {f g : O → O} {a : O} (h : ClosedAt g a) (le : f ≤ g) : ClosedAt f a :=
  fun b hb => (h b hb).imp fun c => .imp_right (.imp_right (le c).trans)

variable (hK : ℵ₀ < K.cof)
include hK

lemma bound (p : Formula (n+1)) (c : O) (hc : c < K) :
    ∃ d < K, ∀ x : Env n, (∀ i, x i < c) → Holds K R (.ex p) x →
      ∃ u < d, Holds K R p (Fin.cons u x) := by
  have lim := one_lt_cof_iff.1 (one_lt_aleph0.trans hK)
  have H := colors K R c hc p
  let S := fun h : Env (n+1) → Prop => {u | u < K ∧ h fun _ => u}
  refine ⟨succ (max c (H.toFinset.sup (sInf ∘ S))),
    lim.succ_lt (max_lt hc ((Finset.sup_lt_iff lim.bot_lt).2 fun h _ =>
      (S h).eq_empty_or_nonempty.elim (fun e => by simp [e]; exact lim.bot_lt) fun e => (csInf_mem e).1)),
    fun x hx ⟨u,hu,hp⟩ => ?_⟩
  obtain lo | lo := lt_or_ge u c
  · exact ⟨u, lt_succ_of_le (le_max_of_le_left lo.le), hp⟩
  have aux : ∀ v, mix c (Fin.cons c x) (fun _ => v) = Fin.cons (max c v) x := fun v => by
    funext i
    cases i using Fin.cases <;> simp [mix, hx]
  obtain ⟨-, pv⟩ := csInf_mem (s := S fun z => Holds K R p (mix c (Fin.cons c x) z))
    ⟨u, hu, by simpa only [aux, max_eq_right lo]⟩
  simp only [aux] at pv
  exact ⟨_, lt_succ_of_le (max_le_max_left _ (Finset.le_sup (f := sInf ∘ S) (H.mem_toFinset.2 ⟨_, rfl⟩))), pv⟩

lemma reflectAt (p : Formula n) :
    ∃ f : O → O, (∀ c < K, f c < K) ∧
      ∀ a, 0 < a → a < K → ClosedAt f a → ∀ x : Env n, (∀ i, x i < a) →
        (Holds K R p x ↔ Holds a (R ∩ Set.Iio a) p x) := by
  induction p with
  | neg p ih =>
    obtain ⟨f,hf,ef⟩ := ih
    exact ⟨f,hf,fun a ha ak h x hx => not_congr (ef a ha ak h x hx)⟩
  | conj p q ih iq =>
    obtain ⟨f,hf,ef⟩ := ih
    obtain ⟨g,hg,eg⟩ := iq
    exact ⟨f ⊔ g, fun c h => max_lt (hf c h) (hg c h), fun a ha ak h x hx =>
      and_congr (ef a ha ak (smaller h le_sup_left) x hx) (eg a ha ak (smaller h le_sup_right) x hx)⟩
  | ex p ih =>
    obtain ⟨f,hf,ef⟩ := ih
    choose! g hg eg using bound K R hK p
    refine ⟨f ⊔ g, fun c h => max_lt (hf c h) (hg c h), fun a ha ak h x hx => ?_⟩
    have e := fun u (hu : u < a) => ef a ha ak (smaller h le_sup_left) (Fin.cons u x) (Fin.cases hu hx)
    refine ⟨fun he => ?_, fun ⟨u,hu,hp⟩ => ⟨u,hu.trans ak,(e u hu).2 hp⟩⟩
    obtain ⟨c,hc,xb,fc⟩ := h _ ((Finset.sup_lt_iff ha).2 fun i _ => hx i)
    obtain ⟨u,hu,hp⟩ := eg c (hc.trans ak) x
      (fun i => (Finset.le_sup (Finset.mem_univ i)).trans_lt xb) he
    have ua := hu.trans_le (le_sup_right.trans fc)
    exact ⟨u,ua,(e u ua).1 hp⟩
  | _ => exact ⟨id, fun _ h => h, fun a _ _ _ x hx => by simp [Holds, hx]⟩

/-- Iterate the bounds countably often: the next fixed point is closed and stays below K. -/
lemma reflectSentence (p : Formula 0) (hp : Holds K R p Fin.elim0) :
    ∃ a < K, Holds a (R ∩ Set.Iio a) p Fin.elim0 := by
  obtain ⟨f,hf,ef⟩ := reflectAt K R hK p
  have lim := one_lt_cof_iff.1 (one_lt_aleph0.trans hK)
  let g := fun b => succ b ⊔ f b
  have le : ∀ i, g (g^[i] 0) ≤ nfp g 0 := fun i =>
    Function.iterate_succ_apply' g i 0 ▸ iterate_le_nfp g 0 (i+1)
  have sa : ∀ i, g^[i] 0 < nfp g 0 := fun i => (lt_succ _).trans_le (le_sup_left.trans (le i))
  have ak := nfp_lt_ord (f := g) hK (fun i hi => max_lt (lim.succ_lt hi) (hf i hi)) lim.bot_lt
  refine ⟨_, ak, (ef _ (sa 0) ak (fun b hb => ?_) _ nofun).1 hp⟩
  obtain ⟨i,hi⟩ := lt_nfp_iff.1 hb
  exact ⟨_, sa i, hi, le_sup_right.trans (le i)⟩

end UnaryReflection

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77617_c2.main) := by
  intro eqv
  have big := aleph_lt_aleph.2 (one_lt_omega0.trans omega0_lt_omega_one)
  refine (isSingular_aleph_iff.2 ⟨isSuccLimit_omega 1, cof_omega_one.trans_lt big⟩).not_isRegular
    ((eqv _ (aleph0_lt_aleph_one.trans big)).1 fun p R _ hp =>
      UnaryReflection.reflectSentence _ R (by simp [isSuccLimit_omega]) p hp)
end
