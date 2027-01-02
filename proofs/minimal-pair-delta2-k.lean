import OMAStatements.S_minimal_pair_delta2_k

/-!
# A minimal pair of limit-computable K-degrees

Wang, problem L16, arXiv:2611.38265. Lean statement by @sbkoth.
Construction and formalization by OpenAI Codex for @deetilya.
Background includes the K-degree minimal-pair work of Csima–Montalbán,
the uniform-family avoidance argument of Barmpalias–Vlek, and the
sparse coding and announced lengths discussed by Wang.

The first sequence is a sparse coding of a path through a closed class.
At certain lengths the length itself specifies all the oracle bits used
in the prefix. A Kraft argument bounds the number of paths below this
sequence at fixed additive overhead. Each path can therefore be sampled
using a finite isolating word.

To make the cover uniform, run a separate finite log for each guess and
rank parameter. A leaf at tick h uses an announcement of depth h+1.
Successful steps require payments on earlier leaves. The cost bound holds
even when a guess is wrong or the log stalls. At a closing step the sample
disagrees with one child in each completed pair, so payments on its leaves
give fresh mass outside that child's constraints. Root closure would force
mass at least 8, whereas the path tests allow at most 4. A deepest recurrent
address recovers the desired path by comparing bounded completion counts.
The closed choice computes all threshold answers in the limit.

Finally, the avoidance construction deposits prefixes of completed stage
outputs in tables. At a recurrent key, either a true violation settles the
choice or all lengths eventually receive deposits. Backward propagation of
forced prefixes proves convergence of the whole sequence of stages.
-/

noncomputable section
open OMA.S_minimal_pair_delta2_k Filter Encodable
namespace PairK
open Primrec (fst snd nat_add nat_le nat_lt nat_sub nat_mul list_length list_take list_range list_map)

/-! ## Effective word operations, minimal descriptions and bounded observations -/

section
abbrev W := List Bool
abbrev X := ℕ → Bool
abbrev TM := W →. W

section
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma ppow : Primrec₂ fun m n : ℕ => m ^ n :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

lemma pfilter {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have h : Primrec₂ fun a b => if p a b then some b else none :=
    Primrec₂.mk (Primrec.ite (Primrec.eq.comp hp (.const true))
      (Primrec.option_some.comp snd) (.const none))
  exact (Primrec.listFilterMap hf h).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => cases e : p a b <;> simp [e, ih]

lemma pall {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    PrimrecPred fun a => ∀ b ∈ f a, p a b := by
  have hh : PrimrecRel fun b a => p a b :=
    (hp.comp (snd.pair fst)).primrecRel
  exact hh.forall_mem_list.comp hf .id

lemma pex {f : α → List β} {p : α → β → Prop}
    (hf : Primrec f) (hp : PrimrecPred fun x : α × β => p x.1 x.2) :
    PrimrecPred fun a => ∃ b ∈ f a, p a b := by
  have hh : PrimrecRel fun b a => p a b :=
    (hp.comp (snd.pair fst)).primrecRel
  exact hh.exists_mem_list.comp hf .id

lemma precN {f : α → ℕ → β} {g : α → β} {h : α → ℕ → β → β}
    (hg : Primrec g) (hh : Primrec fun t : α × ℕ × β => h t.1 t.2.1 t.2.2)
    (e₀ : ∀ a, f a 0 = g a) (es : ∀ a n, f a (n+1) = h a n (f a n)) :
    Primrec₂ f := by
  refine (Primrec.nat_rec hg hh.to₂).of_eq ?_
  intro a n
  induction n with
  | zero => exact (e₀ a).symm
  | succ n ih => rw [es, ← ih]

def readCode (α : Type) [Primcodable α] [Inhabited α] (i : ℕ) : α :=
  (decode (α := α) i).getD default

lemma pread [Inhabited α] : Primrec (readCode α) :=
  Primrec.option_getD_default.comp Primrec.decode

@[simp] lemma read_enc [Inhabited α] (a : α) : readCode α (encode a) = a := by
  simp [readCode]

end

def bit (w : W) (i : ℕ) : Bool := w.getD i false

lemma pbit : Primrec₂ bit := Primrec.list_getD false

@[simp] lemma plen (x : X) (n : ℕ) : (prefixOf x n).length = n := by simp [prefixOf]

lemma pget (x : X) {i n : ℕ} (h : i < n) : bit (prefixOf x n) i = x i := by
  rw [bit, List.getD_eq_getElem _ _ (by simpa)]
  simp [prefixOf]

lemma ptake (x : X) {i n : ℕ} (h : i ≤ n) : (prefixOf x n).take i = prefixOf x i := by
  simp [prefixOf, ← List.map_take, h]

@[simp] lemma prefix_bit (w : W) : prefixOf (bit w) w.length = w := by
  apply List.ext_getElem (by simp)
  intro i hi hw
  simp [prefixOf, bit, List.getElem?_eq_getElem hw]

lemma bit_take (w : W) {i n : ℕ} (h : i < n) : bit (w.take n) i = bit w i := by
  simp [bit, List.getD_eq_getElem?_getD, h]

lemma pc_eq {x y : X} {n : ℕ} :
    prefixOf x n = prefixOf y n ↔ ∀ i < n, x i = y i := by
  constructor
  · intro h i hi
    rw [← pget x hi, h, pget y hi]
  · exact fun h => List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

lemma nearAll {α : Type} {l : Filter α} {β : Type} {p : β → α → Prop}
    (S : Finset β) (h : ∀ i ∈ S, ∀ᶠ a in l, p i a) :
    ∀ᶠ a in l, ∀ i ∈ S, p i a :=
  (eventually_all_finite S.finite_toSet).mpr h

lemma nearLt {α : Type} {l : Filter α} (n : ℕ) {p : ℕ → α → Prop}
    (h : ∀ i < n, ∀ᶠ a in l, p i a) :
    ∀ᶠ a in l, ∀ i < n, p i a := by
  simpa only [Finset.mem_range] using
    nearAll (p := p) (Finset.range n) fun i hi => h i (Finset.mem_range.mp hi)

def Conv (F : ℕ → X) (x : X) := ∀ n, ∀ᶠ s in atTop, F s n = x n

lemma Conv.pref {F : ℕ → X} {x : X} (h : Conv F x) (n : ℕ) :
    ∀ᶠ s in atTop, prefixOf (F s) n = prefixOf x n := by
  simp only [pc_eq]
  exact nearLt n fun i _ => h i

lemma delta {F : ℕ → X} {x : X} (p : Primrec₂ F) (h : Conv F x) : IsDelta2 x :=
  ⟨fun n s => F s n, (Primrec₂.mk (f := fun n s => F s n) (p.comp snd fst)).to_comp,
    fun n => eventually_atTop.1 (h n)⟩

variable {U : TM}

lemma kle {p w : W} (h : w ∈ U p) : K U w ≤ p.length :=
  Nat.sInf_le (s := {k | ∃ q : W, w ∈ U q ∧ q.length = k}) ⟨p,h,rfl⟩

lemma machine (u : IsUniversalPrefixFree U) {M : TM} (m : IsPrefixFreeMachine M) :
    ∃ a : ℕ, ∀ p w, w ∈ M p → K U w ≤ p.length + a := by
  obtain ⟨a,h⟩ := u.2 M m
  refine ⟨a, fun p w hw => ?_⟩
  obtain ⟨q,hq,e⟩ := h p w hw
  exact (kle hq).trans e

lemma shortest (u : IsUniversalPrefixFree U) (w : W) :
    ∃ p : W, w ∈ U p ∧ p.length = K U w := by
  let M : TM := fun p => (↑(if p = [] then some w else none : Option W))
  have hm : IsPrefixFreeMachine M := by
    refine ⟨(Primrec.ite (Primrec.eq.comp Primrec.id (.const ([] : W)))
      (.const (some w)) (.const none)).to_comp.ofOption, ?_⟩
    have he : ∀ p, (M p).Dom → p = [] := by
      intro p hp
      by_contra hn
      simp [M, hn] at hp
    exact fun p hp q hq _ => (he p hp).trans (he q hq).symm
  obtain ⟨_,h⟩ := u.2 M hm
  obtain ⟨p,hp,_⟩ := h [] w (by simp [M])
  exact Nat.sInf_mem (s := {k | ∃ q : W, w ∈ U q ∧ q.length = k}) ⟨_,p,hp,rfl⟩

lemma post (u : IsUniversalPrefixFree U) {M : TM} (m : Partrec M) :
    ∃ a : ℕ, ∀ v w, w ∈ M v → K U w ≤ K U v + a := by
  let N : TM := fun p => (U p).bind M
  have hN : IsPrefixFreeMachine N :=
    ⟨u.1.1.bind (g := fun _ v => M v) (m.comp Computable.snd).to₂,
      fun p hp q hq => u.1.2 p hp.1 q hq.1⟩
  obtain ⟨a,h⟩ := machine u hN
  refine ⟨a,fun v w hw => ?_⟩
  obtain ⟨p,hp,he⟩ := shortest u v
  rw [← he]
  exact h p w (Part.mem_bind_iff.mpr ⟨v,hp,hw⟩)

lemma postP (u : IsUniversalPrefixFree U) {f : W → W} (hf : Primrec f) :
    ∃ a : ℕ, ∀ v, K U (f v) ≤ K U v + a := by
  obtain ⟨a,h⟩ := post u hf.to_comp.partrec
  exact ⟨a,fun v => h v _ (Part.mem_some _)⟩

structure Obs (U : TM) where
  run : ℕ → W → Option W
  pr : Primrec₂ run
  sound : ∀ {s p w}, run s p = some w → w ∈ U p
  seen : ∀ {p w}, w ∈ U p → ∀ᶠ s in atTop, run s p = some w

open Nat.Partrec.Code in
lemma observable (u : IsUniversalPrefixFree U) : Nonempty (Obs U) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp u.1.1
  have eq : ∀ p, eval c (encode p) = (U p).map encode := by
    intro p
    simp [hc]
  let run := fun (s : ℕ) (p : W) => (evaln s c (encode p)).bind (decode (α := W))
  have pr : Primrec₂ run := by
    refine Primrec₂.mk (Primrec.option_bind
      (primrec_evaln.comp ((fst.pair (.const c)).pair (Primrec.encode.comp snd))) ?_)
    exact (Primrec.decode.comp snd).to₂
  refine ⟨run, pr, ?_, ?_⟩
  · intro s p w hw
    obtain ⟨n,hn,en⟩ := Option.bind_eq_some_iff.mp hw
    have he := evaln_sound (x := n) hn
    rw [eq] at he
    obtain ⟨v,hv,rfl⟩ := (Part.mem_map_iff _).mp he
    simp at en
    exact en ▸ hv
  · intro p w hw
    have h : encode w ∈ eval c (encode p) := by
      rw [eq]
      exact (Part.mem_map_iff _).mpr ⟨w,hw,rfl⟩
    obtain ⟨s,hs⟩ := evaln_complete.mp h
    filter_upwards [eventually_ge_atTop s] with t ht
    have e : evaln t c (encode p) = some (encode w) := evaln_mono ht hs
    simp [run,e]
end

/-! ## Bounded least witnesses and the approximation to K -/

section
open Finset

def first (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : ℕ :=
  (List.range n).findIdx (fun i => decide (p i))

lemma pfirst {α : Type} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Prop}
    [DecidableRel p] (hn : Primrec n) (hp : PrimrecPred fun a : α × ℕ => p a.1 a.2) :
    Primrec fun a => first (n a) (p a) :=
  Primrec.list_findIdx (list_range.comp hn) hp.decide.to₂

section
variable {n i : ℕ} {p : ℕ → Prop} [DecidablePred p]
lemma first_eq (hi : i < n) (h : p i) (hl : ∀ j < i, ¬p j) : first n p = i := by
  rw [first,List.findIdx_eq (by simpa)]
  simpa [h] using hl

lemma first_lt (hi : i < n) (h : p i) : first n p < n := by
  simpa [first] using List.findIdx_lt_length_of_exists (p := fun j => decide (p j))
    (xs := List.range n) ⟨i,List.mem_range.mpr hi,by simp [h]⟩

lemma first_spec (h : first n p < n) : p (first n p) ∧ ∀ j < first n p, ¬p j := by
  have he := (List.findIdx_eq (xs := List.range n) (p := fun j => decide (p j))
    (i := first n p) (by simpa)).mp rfl
  simpa using he

lemma first_stable {q : ℕ → ℕ → Prop} [DecidableRel q] (h : ∃ i, p i)
    (e : ∀ j, ∀ᶠ s in atTop, q s j ↔ p j) :
    ∀ᶠ s in atTop, first s (q s) = Nat.find h := by
  filter_upwards [eventually_gt_atTop (Nat.find h),
    nearLt (p := fun j s => q s j ↔ p j) (Nat.find h + 1) (fun j _ => e j)] with s hs he
  exact first_eq hs ((he _ (by omega)).mpr (Nat.find_spec h))
    fun j hj hq => Nat.find_min h hj ((he _ (by omega)).mp hq)
end

def codes (s : ℕ) : List W :=
  ((List.range s).filter (fun i => decide (encode (readCode W i) = i))).map (readCode W)
lemma pcodes : Primrec codes :=
  list_map (pfilter list_range
    (p := fun _ i => decide (encode (readCode W i) = i))
    (Primrec.eq.comp (Primrec.encode.comp (pread.comp snd)) snd).decide.to₂)
    (g := fun _ i => readCode W i) (pread.comp snd).to₂

@[simp] lemma in_codes {w : W} {s : ℕ} : w ∈ codes s ↔ encode w < s := by
  simp only [codes,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hi,he⟩,rfl⟩
    rwa [he]
  · intro h
    exact ⟨encode w,by simp [h],by simp⟩

lemma codes_nd (s : ℕ) : (codes s).Nodup := by
  unfold codes
  apply List.Nodup.map_on _ (List.nodup_range.filter _)
  intro i hi j hj he
  simp only [List.mem_filter,decide_eq_true_eq] at hi hj
  exact (hi.2.symm.trans (congrArg encode he)).trans hj.2

variable {U : TM} (o : Obs U)

def okK (s : ℕ) (w : W) (k : ℕ) :=
  ∃ p ∈ codes s, p.length = k ∧ o.run s p = some w

instance decOkK (s : ℕ) (w : W) (k : ℕ) : Decidable (okK o s w k) := by
  unfold okK
  infer_instance

def ks (s : ℕ) (w : W) := first s (okK o s w)

lemma pks : Primrec₂ (ks o) := by
  refine Primrec₂.mk (pfirst (p := fun x : ℕ × W => okK o x.1 x.2) fst ?_)
  refine pex (p := fun t : (ℕ × W) × ℕ => fun p : W =>
    p.length = t.2 ∧ o.run t.1.1 p = some t.1.2) (pcodes.comp (fst.comp fst)) ?_
  exact (Primrec.eq.comp (list_length.comp snd) (snd.comp fst)).and
    (Primrec.eq.comp (o.pr.comp (fst.comp (fst.comp fst)) snd)
      (Primrec.option_some.comp (snd.comp (fst.comp fst))))

lemma ks_lim (u : IsUniversalPrefixFree U) (w : W) :
    ∀ᶠ s in atTop, ks o s w = K U w := by
  obtain ⟨p,hp,he⟩ := shortest u w
  filter_upwards [eventually_gt_atTop (K U w),eventually_gt_atTop (encode p),
    o.seen hp] with s hs henc hrun
  refine first_eq hs ⟨p,in_codes.mpr henc,he,hrun⟩ ?_
  rintro j hj ⟨q,_,hq,hr⟩
  have := kle (o.sound hr)
  omega
end

/-! ## Dyadic weights, effective rational comparisons and binary cells -/

section
def μ (n : ℕ) : ℚ := (1/2 : ℚ)^n

@[simp] lemma mu_zero : μ 0 = 1 := by simp [μ]
lemma mu_add (m n : ℕ) : μ (m+n) = μ m * μ n := pow_add _ _ _
lemma mu_succ (n : ℕ) : μ (n+1) = μ n / 2 := by rw [mu_add]; norm_num [μ]; ring
lemma mu_pos (n : ℕ) : 0 < μ n := by unfold μ; positivity
lemma mu_nn (n : ℕ) : 0 ≤ μ n := (mu_pos _).le
lemma mu_inv (n : ℕ) : μ n * 2^n = 1 := by rw [μ, ← mul_pow]; norm_num
lemma mu_anti {m n : ℕ} (h : m ≤ n) : μ n ≤ μ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma mu_geom (n : ℕ) : (∑ i ∈ Finset.range n, μ i) ≤ 2 := by
  suffices (∑ i ∈ Finset.range n, μ i) + 2 * μ n = 2 by linarith [mu_pos n]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mu_succ]; linarith

abbrev Fr := ℕ × ℕ
def val (z : Fr) : ℚ := z.1 / (2:ℚ)^z.2
def plus (z w : Fr) : Fr := (z.1 * 2^w.2 + w.1 * 2^z.2, z.2+w.2)
def times (z w : Fr) : Fr := (z.1*w.1,z.2+w.2)

lemma val_plus (z w : Fr) : val (plus z w) = val z + val w := by
  simp only [plus,val,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

lemma val_times (z w : Fr) : val (times z w) = val z * val w := by
  simp only [times,val,Nat.cast_mul,pow_add]
  ring

lemma pplus : Primrec₂ plus := by
  refine Primrec₂.mk ?_
  exact (nat_add.comp (nat_mul.comp (fst.comp fst) (ppow.comp (.const 2) (snd.comp snd)))
    (nat_mul.comp (fst.comp snd) (ppow.comp (.const 2) (snd.comp fst)))).pair
    (nat_add.comp (snd.comp fst) (snd.comp snd))

lemma ptimes : Primrec₂ times :=
  Primrec₂.mk ((nat_mul.comp (fst.comp fst) (fst.comp snd)).pair
    (nat_add.comp (snd.comp fst) (snd.comp snd)))

def Dy {α : Type} [Primcodable α] (f : α → ℚ) :=
  ∃ g : α → Fr, Primrec g ∧ ∀ a, val (g a) = f a

namespace Dy
variable {α β : Type} [Primcodable α] [Primcodable β]
variable {f g : α → ℚ}
lemma nat {n : α → ℕ} (hn : Primrec n) : Dy fun a => (n a : ℚ) :=
  ⟨_, hn.pair (.const 0), fun a => by simp [val]⟩
lemma zero : Dy fun _ : α => (0 : ℚ) := ⟨_, .const (0,0), fun a => by simp [val]⟩
lemma one : Dy fun _ : α => (1 : ℚ) := ⟨_, .const (1,0), fun a => by simp [val]⟩
lemma dy {n : α → ℕ} (hn : Primrec n) : Dy fun a => μ (n a) :=
  ⟨_, (Primrec.const 1).pair hn, fun a => by simp [val,μ]⟩
lemma comp (hf : Dy f) {h : β → α} (hh : Primrec h) : Dy fun b => f (h b) := by
  obtain ⟨x,hx,ex⟩ := hf
  exact ⟨_,hx.comp hh, fun b => ex _⟩
lemma add (hf : Dy f) (hg : Dy g) : Dy fun a => f a + g a := by
  obtain ⟨x,hx,ex⟩ := hf
  obtain ⟨y,hy,ey⟩ := hg
  exact ⟨_,pplus.comp hx hy, fun a => by rw [val_plus,ex,ey]⟩
lemma mul (hf : Dy f) (hg : Dy g) : Dy fun a => f a * g a := by
  obtain ⟨x,hx,ex⟩ := hf
  obtain ⟨y,hy,ey⟩ := hg
  exact ⟨_,ptimes.comp hx hy, fun a => by rw [val_times,ex,ey]⟩
lemma branch {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (hf : Dy f) (hg : Dy g) : Dy fun a => if p a then f a else g a := by
  obtain ⟨x,hx,ex⟩ := hf
  obtain ⟨y,hy,ey⟩ := hg
  exact ⟨_,Primrec.ite hp hx hy, fun a => by split <;> simp_all⟩

lemma le (hf : Dy f) (hg : Dy g) : PrimrecPred fun a => f a ≤ g a := by
  obtain ⟨x,hx,ex⟩ := hf
  obtain ⟨y,hy,ey⟩ := hg
  refine (nat_le.comp (nat_mul.comp (fst.comp hx) (ppow.comp (.const 2) (snd.comp hy)))
    (nat_mul.comp (fst.comp hy) (ppow.comp (.const 2) (snd.comp hx)))).of_eq ?_
  intro a
  rw [← ex, ← ey, val, val, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

lemma sum {l : α → List β} {h : α → β → ℚ}
    (hl : Primrec l) (hh : Dy fun p : α × β => h p.1 p.2) :
    Dy fun a => ((l a).map (h a)).sum := by
  obtain ⟨x,hx,ex⟩ := hh
  have hd : Primrec fun a => (l a).foldr (fun b t => plus (x (a,b)) t) (0,0) :=
    Primrec.list_foldr (h := fun a p => plus (x (a,p.1)) p.2) hl (.const _)
      (pplus.comp (hx.comp (fst.pair (fst.comp snd))) (snd.comp snd)).to₂
  refine ⟨_,hd,fun a => ?_⟩
  dsimp only
  induction l a with
  | nil => simp [val]
  | cons b l ih => simp [val_plus,ih,ex]

lemma range {n : α → ℕ} {h : α → ℕ → ℚ} (hn : Primrec n)
    (hh : Dy fun p : α × ℕ => h p.1 p.2) :
    Dy fun a => ∑ i ∈ Finset.range (n a), h a i := by
  have he : ∀ a, (∑ i ∈ Finset.range (n a), h a i) =
      ((List.range (n a)).map (h a)).sum := by
    intro a
    have e : Finset.range (n a) = (List.range (n a)).toFinset := by ext; simp
    rw [e, List.sum_toFinset _ List.nodup_range]
  simp_rw [he]
  exact sum (list_range.comp hn) hh

end Dy

def low (w : W) : ℚ := w.foldr (fun b q => ((if b then 1 else 0) + q)/2) 0
@[simp] lemma low_nil : low [] = 0 := rfl
lemma low_cons (b : Bool) (w : W) :
    low (b::w) = ((if b then 1 else 0) + low w)/2 := rfl

lemma dyLow : Dy low := by
  let op := fun (b : Bool) (q : Fr) => times (plus (if b then (1,0) else (0,0)) q) (1,1)
  have hp : Primrec fun w : W => w.foldr op (0,0) :=
    Primrec.list_foldr (h := fun _ p => op p.1 p.2) .id (.const _)
      (ptimes.comp (pplus.comp
        ((Primrec.dom_bool fun b => if b then (1,0) else (0,0)).comp (fst.comp snd))
        (snd.comp snd)) (.const _)).to₂
  refine ⟨_,hp,fun w => ?_⟩
  induction w with
  | nil => simp [val]
  | cons b l ih =>
    rw [List.foldr_cons, low_cons]
    unfold op at *
    rw [val_times, val_plus, ih]
    cases b <;> norm_num [val] <;> ring

lemma cell_bound (w : W) : 0 ≤ low w ∧ low w + μ w.length ≤ 1 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [low_cons, List.length_cons, mu_succ]
    cases b <;> norm_num <;> constructor <;> linarith

lemma cell_sub (w v : W) : low w ≤ low (w++v) ∧
    low (w++v) + μ (w++v).length ≤ low w + μ w.length := by
  induction w with
  | nil => simpa using cell_bound v
  | cons b w ih =>
    rw [List.cons_append, low_cons, low_cons, List.length_cons, List.length_cons,
      mu_succ, mu_succ]
    constructor <;> linarith

lemma cell_exists (n : ℕ) {q : ℚ} (h : 0 ≤ q) (h' : q < 1) :
    ∃ w : W, w.length = n ∧ low w ≤ q ∧ q < low w + μ n := by
  induction n generalizing q with
  | zero => exact ⟨[],rfl,by simpa,by simpa⟩
  | succ n ih =>
    by_cases hh : 2*q < 1
    · obtain ⟨w,e,l,u⟩ := ih (q := 2*q) (by linarith) hh
      refine ⟨false::w,by simp [e],?_⟩
      rw [low_cons,mu_succ]
      norm_num
      constructor <;> linarith
    · obtain ⟨w,e,l,u⟩ := ih (q := 2*q-1) (by linarith) (by linarith)
      refine ⟨true::w,by simp [e],?_⟩
      rw [low_cons,mu_succ]
      norm_num
      constructor <;> linarith
end

/-! ## Allocating disjoint cells to an effective family of requests -/

section
open Finset
section
variable {α : Type} [Primcodable α] [Inhabited α]

lemma search {P : W → α → Prop} [DecidableRel P] {f : W → α → W}
    (p : PrimrecPred fun a : W × α => P a.1 a.2)
    (pf : Primrec fun a : W × α => f a.1 a.2)
    (uniq : ∀ w a b, P w a → P w b → f w a = f w b) :
    ∃ M : TM, Partrec M ∧ ∀ w v, v ∈ M w ↔ ∃ a, P w a ∧ f w a = v := by
  let g := fun w n => if P w (readCode α n) then some (f w (readCode α n)) else none
  have hg : Primrec₂ g := by
    have h : Primrec fun x : W × ℕ => (x.1, readCode α x.2) := fst.pair (pread.comp snd)
    exact Primrec₂.mk (Primrec.ite (p.comp h) (Primrec.option_some.comp (pf.comp h)) (.const none))
  refine ⟨_,Partrec.rfindOpt hg.to_comp, fun w v => ?_⟩
  have spec : ∀ y, y ∈ Nat.rfindOpt (g w) → ∃ a, P w a ∧ f w a = y := by
    intro y hy
    obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hy
    unfold g at hn
    split at hn
    · exact ⟨_,by assumption,Option.some.inj hn⟩
    · contradiction
  refine ⟨spec v, ?_⟩
  rintro ⟨a,ha,rfl⟩
  have hd := (Nat.rfindOpt_dom (f := g w)).mpr ⟨encode a,f w a,by simp [g,ha]⟩
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨b,hb,rfl⟩ := spec y hy
  rw [uniq w a b ha hb]
  exact hy

def Fits (L : ℕ → ℚ) (k : ℕ → ℕ) (w : W) (i : ℕ) : Prop :=
  w.length = k i + 1 ∧ L i ≤ low w ∧ low w + μ w.length ≤ L (i+1)

abbrev fits_dec (L : ℕ → ℚ) (k : ℕ → ℕ) : DecidableRel (Fits L k) :=
  fun w i => by unfold Fits; infer_instance

lemma fits_disjoint {L : ℕ → ℚ} {k : ℕ → ℕ}
    (hm : Monotone L) {v w : W} {i j : ℕ}
    (hv : Fits L k v i) (hw : Fits L k w j) (he : ∃ t, v ++ t = w) :
    i = j ∧ v = w := by
  obtain ⟨t,rfl⟩ := he
  have hs := cell_sub v t
  obtain ⟨h1,h2,h3⟩ := hv
  obtain ⟨h4,h5,h6⟩ := hw
  have h : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · linarith [hm (show i+1 ≤ j from h), mu_pos (v++t).length]
    · exact h
    · linarith [hm (show j+1 ≤ i from h), mu_pos (v++t).length]
  subst j
  rw [List.length_append] at h4
  have : t.length = 0 := by omega
  simp [List.length_eq_zero_iff.mp this]

variable {U : TM}

lemma compilerNat (u : IsUniversalPrefixFree U) {P : ℕ → Prop} [DecidablePred P]
    {k : ℕ → ℕ} {g : ℕ → W} (hp : PrimrecPred P) (hk : Primrec k) (hg : Primrec g)
    (lim : ∀ n, (∑ i ∈ range n, if P i then μ (k i) else 0) ≤ 1) :
    ∃ a : ℕ, ∀ i, P i → K U (g i) ≤ k i + a := by
  let L := fun n => ∑ i ∈ range n, if P i then μ (k i) else 0
  have step (i : ℕ) : L (i+1) = L i + if P i then μ (k i) else 0 := sum_range_succ _ _
  have hm : Monotone L := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    split <;> linarith [mu_nn (k i)]
  have hL : Dy L :=
    Dy.range (h := fun _ i => if P i then μ (k i) else 0) Primrec.id
      (Dy.branch (hp.comp snd) (.dy (hk.comp snd)) .zero)
  let : DecidableRel (Fits L k) := fits_dec _ _
  let R := fun w i => P i ∧ Fits L k w i
  have hR : PrimrecPred fun x : W × ℕ => R x.1 x.2 := by
    exact (hp.comp snd).and ((Primrec.eq.comp (list_length.comp fst)
      (nat_add.comp (hk.comp snd) (.const 1))).and
      (((hL.comp snd).le (dyLow.comp fst)).and
      (((dyLow.comp fst).add (.dy (list_length.comp fst))).le
        (hL.comp (Primrec.succ.comp snd)))))
  obtain ⟨M,pr,e⟩ := search (P := R) (f := fun _ i => g i) hR (hg.comp snd)
    fun w i j hi hj => congrArg g (fits_disjoint hm hi.2 hj.2 ⟨[],by simp⟩).1
  have mp : IsPrefixFreeMachine M := by
    refine ⟨pr,fun v hv w hw he => ?_⟩
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hv
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hw
    obtain ⟨i,hi,_⟩ := (e v x).mp hx
    obtain ⟨j,hj,_⟩ := (e w y).mp hy
    exact (fits_disjoint hm hi.2 hj.2 he).2
  obtain ⟨a,h⟩ := machine u mp
  refine ⟨1+a,fun i hi => ?_⟩
  have h0 : 0 ≤ L i := by simpa [show L 0 = 0 by simp [L]] using hm (Nat.zero_le i)
  have hs : L (i+1) = L i + μ (k i) := by rw [step,if_pos hi]
  have h1 : L (i+1) ≤ 1 := lim _
  have hp' := mu_pos (k i)
  obtain ⟨w,hw,hl,hr⟩ := cell_exists (k i+1) (q := L i + μ (k i+1))
    (by rw [mu_succ]; linarith) (by rw [mu_succ]; linarith)
  have hf : Fits L k w i := by
    refine ⟨hw,?_,?_⟩
    · linarith
    · rw [hw]
      rw [mu_succ] at hl ⊢
      linarith
  simpa [hw,add_assoc] using h w (g i) ((e _ _).mpr ⟨i,⟨hi,hf⟩,rfl⟩)

lemma compiler (u : IsUniversalPrefixFree U) {P : α → Prop} [DecidablePred P]
    {k : α → ℕ} {g : α → W} (hp : PrimrecPred P) (hk : Primrec k) (hg : Primrec g)
    (lim : ∀ S : Finset α, (∀ i ∈ S, P i) → (∑ i ∈ S, μ (k i)) ≤ 1) :
    ∃ a : ℕ, ∀ i, P i → K U (g i) ≤ k i + a := by
  classical
  let d := readCode α
  let Q := fun i => encode (d i) = i ∧ P (d i)
  have hQ : PrimrecPred Q :=
    (Primrec.eq.comp (Primrec.encode.comp pread) .id).and (hp.comp pread)
  have bound : ∀ n, (∑ i ∈ range n, if Q i then μ (k (d i)) else 0) ≤ 1 := by
    intro n
    rw [← sum_filter]
    let T := (range n).filter Q
    have hi : Set.InjOn d T := by
      intro a ha b hb he
      exact ((mem_filter.mp ha).2.1.symm.trans (congrArg encode he)).trans
        (mem_filter.mp hb).2.1
    have hl := lim (T.image d) (by
      intro x hx
      obtain ⟨i,h,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp h).2.2)
    rw [sum_image hi] at hl
    exact hl
  obtain ⟨a,h⟩ := compilerNat u hQ (hk.comp pread) (hg.comp pread) bound
  exact ⟨a,fun i hi => by simpa [d] using h (encode i) (by simp [Q,d,hi])⟩

end
end

/-! ## Uniform finite cylinders and Kraft's inequality -/

section
open Finset

def words : ℕ → List W
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

lemma pwords : Primrec words := by
  have h : Primrec₂ (fun (_ : Unit) n => words n) := by
    refine precN (g := fun _ => [[]]) (h := fun _ _ l =>
      l.map (false :: ·) ++ l.map (true :: ·)) (.const _) ?_ (fun _ => rfl) (fun _ _ => rfl)
    exact Primrec.list_append.comp
      (list_map (snd.comp snd) (Primrec.list_cons.comp (.const false) snd).to₂)
      (list_map (snd.comp snd) (Primrec.list_cons.comp (.const true) snd).to₂)
  exact h.comp (.const ()) .id

@[simp] lemma words_mem (w : W) (n : ℕ) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

lemma words_nodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_append]
    refine ⟨ih.map (by intro a b h; exact (List.cons.inj h).2),
      ih.map (by intro a b h; exact (List.cons.inj h).2),?_⟩
    intro a ha b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    simp

def level (n : ℕ) := (words n).toFinset
@[simp] lemma level_mem (w : W) (n : ℕ) : w ∈ level n ↔ w.length = n := by simp [level]
@[simp] lemma level_card (n : ℕ) : (level n).card = 2^n := by
  rw [level,List.toFinset_card_of_nodup (words_nodup n)]
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,pow_succ]; omega

lemma cyl (w : W) {n : ℕ} (h : w.length ≤ n) (q : ℚ) :
    (∑ v ∈ level n, if v.take w.length = w then μ n * q else 0) = μ w.length * q := by
  have e : (level n).filter (fun v => v.take w.length = w) =
      (level (n-w.length)).image (w ++ ·) := by
    ext v
    simp only [mem_filter,level_mem,mem_image]
    constructor
    · rintro ⟨hv,hh⟩
      exact ⟨v.drop w.length,by simp [hv],by rw [← hh, List.length_take,
        hv,min_eq_left h,List.take_append_drop]⟩
    · rintro ⟨x,hx,rfl⟩
      simp [hx, Nat.add_sub_of_le h]
  rw [← sum_filter,e,sum_image (by intro a _ b _; exact List.append_cancel_left),
    sum_const,level_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have ee : μ n = μ w.length * μ (n-w.length) := by rw [← mu_add,Nat.add_sub_of_le h]
  rw [ee]
  linear_combination μ w.length * q * mu_inv (n-w.length)

lemma sum_mu (n : ℕ) : ∑ _w ∈ level n, μ n = 1 := by
  rw [sum_const,level_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm,mu_inv]

lemma sum_one {α : Type} {s : Finset α} {p : α → Prop} [DecidablePred p]
    (h : ∀ a ∈ s, ∀ b ∈ s, p a → p b → a = b) {q : ℚ} (hq : 0 ≤ q) :
    (∑ a ∈ s, if p a then q else 0) ≤ q := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (s.filter p).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  simpa using mul_le_mul_of_nonneg_right (show ((s.filter p).card : ℚ) ≤ 1 by exact_mod_cast hc) hq

lemma kraft {U : TM} (u : IsUniversalPrefixFree U) (S : Finset W)
    (h : ∀ p ∈ S, (U p).Dom) : (∑ p ∈ S, μ p.length) ≤ 1 := by
  let n := S.sup List.length
  have sub {p q v : W} (hp : v.take p.length = p) (hq : v.take q.length = q)
      (he : p.length ≤ q.length) : ∃ t, p ++ t = q := by
    have hf : q.take p.length = p := by rw [← hq,List.take_take,min_eq_left he,hp]
    exact List.prefix_iff_eq_take.mpr hf.symm
  calc
    _ = ∑ p ∈ S, ∑ v ∈ level n, if v.take p.length = p then μ n else 0 := by
      refine sum_congr rfl fun p hp => ?_
      simpa using (cyl p (n := n) (le_sup (f := List.length) hp) 1).symm
    _ ≤ ∑ _v ∈ level n, μ n := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => sum_one ?_ (mu_nn n)
      intro p hp q hq ep eq
      rcases le_total p.length q.length with e|e
      · exact u.1.2 p (h p hp) q (h q hq) (sub ep eq e)
      · exact (u.1.2 q (h q hq) p (h p hp) (sub eq ep e)).symm
    _ = 1 := sum_mu _

lemma weighted {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → ℚ} {g : β → ℚ} (e : α → β)
    (hi : Set.InjOn e s) (he : ∀ i ∈ s, e i ∈ t)
    (hf : ∀ i ∈ s, f i ≤ g (e i)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    s.sum f ≤ t.sum g := by
  calc
    _ ≤ ∑ i ∈ s, g (e i) := sum_le_sum hf
    _ = ∑ b ∈ s.image e, g b := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr he) fun b hb _ => hg b hb
end

/-! ## A uniform bound on crowds of short descriptions at one output length -/

section
open Finset
variable {U : TM} (o : Obs U)
namespace Crowd
abbrev Row := ℕ × ℕ × ℕ
abbrev Job := Row × ℕ
def fee (x : Row) := x.2.1 - x.1 + 2
def unitCost (x : Row) := μ (x.2.1 + x.1 + 2)
def witnesses (x : Row) (s : ℕ) : List W :=
  (codes s).filter fun p => decide (p.length ≤ x.2.1 ∧
    (o.run s p).map List.length = some x.2.2)

def test (x : Row) (s : ℕ) : Prop :=
  μ (fee x) ≤ ((witnesses o x s).length : ℚ) * unitCost x

instance (x : Row) (s : ℕ) : Decidable (test o x s) := by unfold test; infer_instance

def issue (a : Job) := test o a.1 a.2 ∧ ∀ i ∈ List.range a.2, ¬ test o a.1 i
instance (a : Job) : Decidable (issue o a) := by unfold issue; infer_instance

lemma pfee : Primrec fee :=
  nat_add.comp (nat_sub.comp (fst.comp snd) fst) (.const 2)

lemma pwit : Primrec₂ (witnesses o) := by
  refine Primrec₂.mk (pfilter (pcodes.comp snd) ?_)
  refine PrimrecPred.decide ?_
  exact (nat_le.comp (list_length.comp snd) (fst.comp (snd.comp (fst.comp fst)))).and
    (Primrec.eq.comp
      ((Primrec.option_map₁ list_length).comp (o.pr.comp (snd.comp fst) snd))
      (Primrec.option_some.comp (snd.comp (snd.comp (fst.comp fst)))))

lemma ptest : PrimrecPred fun t : Job => test o t.1 t.2 := by
  exact (Dy.dy (pfee.comp fst)).le ((Dy.nat (list_length.comp ((pwit o).comp fst snd))).mul
    (.dy (nat_add.comp (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp fst)) (.const 2))))

lemma pissue : PrimrecPred (issue o) := by
  have h : PrimrecPred fun a : Job × ℕ => ¬ test o a.1.1 a.2 :=
    ((ptest o).comp ((fst.comp fst).pair snd)).not
  unfold issue
  exact (ptest o).and (pall (p := fun (a : Job) i => ¬ test o a.1 i)
    (list_range.comp snd) h)

lemma uniq {a b : Job} (ha : issue o a) (hb : issue o b) (e : a.1 = b.1) : a = b := by
  refine Prod.ext e ?_
  rcases lt_trichotomy a.2 b.2 with h|h|h
  · exact False.elim (hb.2 _ (List.mem_range.mpr h) (e ▸ ha.1))
  · exact h
  · exact False.elim (ha.2 _ (List.mem_range.mpr h) (e.symm ▸ hb.1))

def bag (a : Job) := (witnesses o a.1 a.2).toFinset

lemma mem_bag {a : Job} {p : W} (h : p ∈ bag o a) :
    p.length ≤ a.1.2.1 ∧ ∃ w ∈ U p, w.length = a.1.2.2 := by
  simp only [bag,witnesses,List.mem_toFinset,List.mem_filter,decide_eq_true_eq] at h
  obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp h.2.2
  exact ⟨h.2.1,w,o.sound hw,he⟩

lemma joint (p : W) (d : ℕ) :
    (∑ a ∈ range d ×ˢ range d, μ (p.length+a.2+a.1+2)) ≤ μ p.length := by
  rw [sum_product]
  have he : ∀ a b, μ (p.length+b+a+2) = μ p.length / 4 * μ a * μ b := by
    intro a b
    simp only [mu_add]
    have : μ 2 = 1/4 := by norm_num [μ]
    rw [this]; ring
  simp_rw [he,← mul_sum]
  rw [← sum_mul,← mul_sum]
  have ha : 0 ≤ ∑ i ∈ range d, μ i := sum_nonneg fun i _ => mu_nn i
  have hb := mu_geom d
  have hm := mu_nn p.length
  calc
    _ ≤ μ p.length / 4 * 2 * 2 := by gcongr
    _ = _ := by ring

lemma share (p : W) (S : Finset Job) (h : ∀ a ∈ S, issue o a) :
    (∑ a ∈ S, if p ∈ bag o a then unitCost a.1 else 0) ≤ μ p.length := by
  let d := S.sup (fun a => a.1.1 + a.1.2.1) + 1
  rw [← sum_filter]
  refine le_trans ?_ (joint p d)
  apply weighted (fun a : Job => (a.1.1,a.1.2.1-p.length))
  · intro a ha b hb e
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb
    obtain ⟨la,w,hw,hwa⟩ := mem_bag o ha''
    obtain ⟨lb,v,hv,hvb⟩ := mem_bag o hb''
    have eq := Part.mem_unique hw hv
    apply uniq o (h _ ha') (h _ hb')
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext (by omega) (by rw [← hwa,← hvb,eq]))
  · intro a ha
    have hh := le_sup (f := fun a : Job => a.1.1+a.1.2.1) (mem_filter.mp ha).1
    simp only [mem_product,mem_range,d]
    omega
  · intro a ha
    have hh := (mem_bag o (mem_filter.mp ha).2).1
    dsimp only [unitCost]
    rw [Nat.add_sub_of_le hh]
  · exact fun _ _ => mu_nn _

lemma budget (u : IsUniversalPrefixFree U) (S : Finset Job) (h : ∀ a ∈ S, issue o a) :
    (∑ a ∈ S, μ (fee a.1)) ≤ 1 := by
  let B := S.biUnion (bag o)
  have hh : ∀ a ∈ S, bag o a ⊆ B := fun a ha => subset_biUnion_of_mem _ ha
  calc
    _ ≤ ∑ a ∈ S, ∑ p ∈ B, if p ∈ bag o a then unitCost a.1 else 0 := by
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter,show B.filter (· ∈ bag o a) = bag o a from
        by ext; simp; exact fun hp => hh a ha hp,sum_const,nsmul_eq_mul]
      have hn : (witnesses o a.1 a.2).Nodup := (codes_nd _).filter _
      rw [bag,List.toFinset_card_of_nodup hn]
      exact (h a ha).1
    _ ≤ ∑ p ∈ B, μ p.length := by
      rw [sum_comm]
      exact sum_le_sum fun p _ => share o p S h
    _ ≤ 1 := by
      apply kraft u
      intro p hp
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hp
      obtain ⟨w,hw,_⟩ := (mem_bag o ha).2
      exact hw.1

lemma covered (x : Row) (F : Finset W)
    (h : ∀ p ∈ F, p.length ≤ x.2.1 ∧ ∃ w ∈ U p, w.length = x.2.2)
    (hc : 2^(2*x.1) ≤ F.card) : ∃ s, test o x s := by
  have he : ∀ᶠ s in atTop, ∀ p ∈ F, p ∈ witnesses o x s := by
    apply nearAll
    intro p hp
    obtain ⟨hl,w,hw,el⟩ := h p hp
    filter_upwards [o.seen hw,eventually_gt_atTop (encode p)] with s hs hsp
    simp [witnesses,hsp,hl,hs,el]
  obtain ⟨s,hs⟩ := he.exists
  have hcard := card_le_card (show F ⊆ (witnesses o x s).toFinset from
    fun p hp => List.mem_toFinset.mpr (hs p hp))
  have hn : (2:ℚ)^(2*x.1) ≤ (witnesses o x s).length := by
    exact_mod_cast (hc.trans hcard).trans (List.toFinset_card_le _)
  refine ⟨s,le_trans ?_ (mul_le_mul_of_nonneg_right hn (mu_nn _))⟩
  unfold unitCost
  calc
    _ = (2:ℚ)^(2*x.1) * μ (fee x + 2*x.1) := by
      rw [mu_add,mul_left_comm, mul_comm _ (μ (2*x.1)),mu_inv,mul_one]
    _ ≤ _ := by apply mul_le_mul_of_nonneg_left (mu_anti _) (by positivity); unfold fee; omega

lemma width (o : Obs U) (u : IsUniversalPrefixFree U) {f : ℕ → W} (pf : Primrec f) (c : ℕ) :
    ∃ m : ℕ, ∀ n (S : Finset W), (∀ w ∈ S, w.length = n ∧ K U w ≤ K U (f n) + c) →
      S.card < m := by
  obtain ⟨a,h⟩ := compiler u (pissue o) (pfee.comp fst)
    (pf.comp (snd.comp (snd.comp fst))) (budget o u)
  let d := c+a+3
  refine ⟨2^(2*d),fun n S hS => ?_⟩
  by_contra! hc
  choose prog good len using shortest u
  have hi : Function.Injective prog := by
    intro x y he
    exact Part.mem_unique (good x) (by rw [he]; exact good y)
  let k := K U (f n) + c
  let x : Row := (d,k,n)
  have dom : ∀ p ∈ S.image prog, p.length ≤ x.2.1 ∧ ∃ w ∈ U p, w.length = x.2.2 := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    rw [len]
    exact ⟨(hS _ hw).2,w,good w,(hS _ hw).1⟩
  have hbound : 2^(2*d) ≤ (S.image prog).card := by rwa [card_image_of_injective _ hi]
  have hs := covered o x _ dom hbound
  have hm := h (x,Nat.find hs) ⟨Nat.find_spec hs,fun i hi => Nat.find_min hs (List.mem_range.mp hi)⟩
  have hh : (2:ℚ)^(2*d) * μ k ≤ 1 := by
    calc
      _ ≤ ((S.image prog).card : ℚ) * μ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) (mu_nn _)
      _ = ∑ _p ∈ S.image prog, μ k := by simp
      _ ≤ ∑ p ∈ S.image prog, μ p.length := sum_le_sum fun p hp => mu_anti (dom _ hp).1
      _ ≤ 1 := kraft u _ fun p hp => by obtain ⟨w,hw,_⟩ := (dom _ hp).2; exact hw.1
  have hdk : 2*d ≤ k := by
    by_contra! hlt
    have hh' := pow_lt_pow_right₀ (show (1:ℚ) < 2 by norm_num) hlt
    nlinarith [mul_lt_mul_of_pos_right hh' (mu_pos k),mu_inv k]
  dsimp only [x,fee,k,d] at hm
  unfold k d at hdk
  omega

end Crowd
end

/-! ## Announced lengths and a sparse coding of the oracle -/

section
open Finset
def base : ℕ → ℕ
  | 0 => 0
  | n+1 => base n + ((words n).map encode).sum + 1

lemma psumN : Primrec (fun l : List ℕ => l.sum) := by
  exact (Primrec.list_foldr (h := fun (_ : List ℕ) t => t.1+t.2) .id (.const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun a => by
      induction a <;> simp_all

lemma pbase : Primrec base := by
  have h : Primrec₂ (fun (_ : Unit) n => base n) := by
    refine precN (g := fun _ => 0) (h := fun _ n b =>
      b + ((words n).map encode).sum + 1) (.const _) ?_ (fun _ => rfl) (fun _ _ => rfl)
    exact nat_add.comp (nat_add.comp (snd.comp snd) (psumN.comp
      (list_map (g := fun _ w => encode w) (pwords.comp (fst.comp snd))
        (Primrec.encode.comp snd).to₂))) (.const 1)
  exact h.comp (.const ()) .id

lemma base_inc : StrictMono base := strictMono_nat_of_lt_succ fun n => by rw [base]; omega

def depth (n : ℕ) := Nat.findGreatest (fun i => base i ≤ n) n
lemma pdepth : Primrec depth :=
  Primrec.nat_findGreatest (p := fun n i => base i ≤ n) Primrec.id
    (nat_le.comp (pbase.comp snd) fst).primrecRel

lemma base_le (n : ℕ) : base (depth n) ≤ n :=
  Nat.findGreatest_spec (P := fun i => base i ≤ n) (Nat.zero_le n) (by simp [base])

lemma depth_le (n : ℕ) : depth n ≤ n := Nat.findGreatest_le _
lemma le_depth {i n : ℕ} (h : base i ≤ n) : i ≤ depth n :=
  Nat.le_findGreatest (P := fun j => base j ≤ n) (base_inc.id_le i |>.trans h) h

lemma base_depth (n : ℕ) : depth (base n) = n :=
  le_antisymm (base_inc.le_iff_le.mp (base_le _)) (le_depth le_rfl)

def ann (w : W) := base w.length + encode w
def nameAt (n : ℕ) : W := readCode W (n - base (depth n))
lemma pann : Primrec ann := nat_add.comp (pbase.comp list_length) Primrec.encode
lemma pname : Primrec nameAt := pread.comp (nat_sub.comp .id (pbase.comp pdepth))

lemma ann_depth (w : W) : depth (ann w) = w.length := by
  have hm : encode w ≤ ((words w.length).map encode).sum :=
    List.single_le_sum (by intros; exact Nat.zero_le _) _ (List.mem_map_of_mem ((words_mem w _).2 rfl))
  have hl : ann w < base (w.length + 1) := by rw [base,ann]; omega
  exact le_antisymm (Nat.le_of_lt_succ (base_inc.lt_iff_lt.mp ((base_le _).trans_lt hl)))
    (le_depth (Nat.le_add_right _ _))

@[simp] lemma ann_name (w : W) : nameAt (ann w) = w := by
  rw [nameAt,ann_depth,ann,Nat.add_sub_cancel_left,read_enc]

lemma ann_big (w : W) : w.length ≤ ann w := by simpa [ann_depth] using depth_le (ann w)

def stretch (x : X) : X := fun n => x (depth (n+1) - 1)
def extract (w : W) := (List.range (depth w.length)).map fun i => bit w (base (i+1) - 1)
def zero (n : ℕ) := prefixOf (fun _ => false) n
def packed (w : W) (n : ℕ) := prefixOf (stretch (bit w)) n
def announce (n : ℕ) := packed (nameAt n) n

lemma pextract : Primrec extract :=
  list_map (g := fun w i => bit w (base (i+1) - 1))
    (list_range.comp (pdepth.comp list_length))
    (pbit.comp fst (nat_sub.comp (pbase.comp (Primrec.succ.comp snd)) (.const 1))).to₂

lemma pzero : Primrec zero := list_map (g := fun _ _ => false) list_range (.const _)

lemma ppacked : Primrec₂ packed :=
  Primrec₂.mk (list_map (g := fun x i => bit x.1 (depth (i+1) - 1)) (list_range.comp snd)
    (pbit.comp (fst.comp fst) (nat_sub.comp (pdepth.comp (Primrec.succ.comp snd)) (.const 1))).to₂)

lemma pannounce : Primrec announce := ppacked.comp pname .id

lemma extracted (x : X) (n : ℕ) :
    extract (prefixOf (stretch x) (base n)) = prefixOf x n := by
  rw [extract,plen,base_depth]
  apply List.map_congr_left
  intro i hi
  have h : base (i+1) ≤ base n := base_inc.monotone (List.mem_range.mp hi : i+1 ≤ n)
  have hp : i+1 ≤ base (i+1) := base_inc.id_le (i+1)
  rw [pget _ (show base (i+1)-1 < base n by omega)]
  simp only [stretch,Nat.sub_add_cancel (show 1 ≤ base (i+1) by omega),base_depth,Nat.add_sub_cancel]

lemma packed_eq (x : X) {h n : ℕ} (e : depth n ≤ h) :
    packed (prefixOf x h) n = prefixOf (stretch x) n := by
  apply pc_eq.mpr
  intro i hi
  have hh : depth (i+1) ≤ depth n := le_depth ((base_le _).trans hi)
  have ht : 1 ≤ depth (i+1) := le_depth (by have hb : base 1 = 1 := rfl; omega)
  unfold stretch
  apply pget
  omega

lemma announced (x : X) (h : ℕ) :
    announce (ann (prefixOf x h)) = prefixOf (stretch x) (ann (prefixOf x h)) := by
  rw [announce,ann_name,packed_eq _ (by rw [ann_depth,plen])]

lemma stretched {x : X} (hx : IsDelta2 x) : IsDelta2 (stretch x) := by
  obtain ⟨g,pg,hg⟩ := hx
  exact ⟨fun n s => g (depth (n+1) - 1) s,
    (pg.comp (nat_sub.comp (pdepth.comp (Primrec.succ.comp fst)) (.const 1)).to_comp
      Computable.snd).to₂,fun _ => hg _⟩

variable {U : TM}

lemma unary (u : IsUniversalPrefixFree U) {f : ℕ → W} (pf : Primrec f) :
    ∃ a : ℕ, ∀ n, K U (f n) ≤ n+a := by
  obtain ⟨a,h⟩ := compilerNat u (P := fun _ => True)
    (PrimrecPred.of_eq (Primrec.eq.comp (Primrec.id (α := ℕ)) .id) (by simp))
    (Primrec.succ) pf (by
      intro n
      simp only [if_true,mu_succ,← sum_div]
      linarith [mu_geom n])
  exact ⟨1+a,fun n => by simpa [add_assoc] using h n trivial⟩

lemma nontriv (u : IsUniversalPrefixFree U) (x : X)
    (h : ∀ n, n ≤ K U (prefixOf x n)+2) : ¬ IsKTrivial U (stretch x) := by
  rintro ⟨c,hc⟩
  obtain ⟨a,ha⟩ := unary u (pzero.comp (pbase.comp (nat_mul.comp (.const 2) .id)))
  obtain ⟨b,hb⟩ := postP u pextract
  let m := a+b+c+3
  have h1 := hb (prefixOf (stretch x) (base (2*m)))
  rw [extracted] at h1
  have h2 := hc (base (2*m))
  have h3 : K U (prefixOf (fun _ => false) (base (2*m))) ≤ m+a := ha m
  have h4 := h (2*m)
  omega
end

/-! ## Finitely many paths at fixed overhead and converging samples -/

section
open Finset
variable {U : TM}

lemma subsequence (f : ℕ → X) : ∃ x : X, ∃ g : ℕ → ℕ, StrictMono g ∧ Conv (f ∘ g) x := by
  obtain ⟨x,g,hg,ht⟩ := CompactSpace.tendsto_subseq f
  refine ⟨x,g,hg,fun i => ?_⟩
  exact (tendsto_pi_nhds.mp ht i).eventually (show ∀ᶠ b in nhds (x i), b = x i by simp)

lemma separate (S : Finset X) : ∀ᶠ n in atTop,
    ∀ x ∈ S, ∀ y ∈ S, prefixOf x n = prefixOf y n → x = y := by
  classical
  apply nearAll
  intro x _
  apply nearAll
  intro y _
  by_cases he : x = y
  · exact Eventually.of_forall fun _ _ => he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  filter_upwards [eventually_gt_atTop i] with n hn e
  exact False.elim (hi (pc_eq.mp e i hn))

abbrev Guess := ℕ × W

def cone (U : TM) (x : X) (c : ℕ) : Set X :=
  {z | ∀ n, K U (prefixOf z n) ≤ K U (prefixOf (stretch x) n) + c}

lemma finiteCone (u : IsUniversalPrefixFree U) (x : X) (c : ℕ) :
    (cone U x c).Finite := by
  classical
  obtain ⟨o⟩ := observable u
  obtain ⟨m,h⟩ := Crowd.width o u pannounce c
  by_contra hi
  obtain ⟨S,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hi m
  obtain ⟨d,hd⟩ := eventually_atTop.mp (separate S)
  let n := ann (prefixOf x d)
  let f := fun y : X => prefixOf y n
  have hg : d ≤ n := by simpa [n] using ann_big (prefixOf x d)
  have hf : Set.InjOn f S := fun a ha b hb => hd n hg a ha b hb
  have hh := h n (S.image f) (by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    refine ⟨plen _ _,?_⟩
    rw [show announce n = _ from announced x d]
    exact hs hz n)
  rw [card_image_iff.mpr hf,hc] at hh
  exact lt_irrefl _ hh

def front (w : W) (n : ℕ) := prefixOf (bit w) n
lemma pfront : Primrec₂ front :=
  Primrec₂.mk (list_map (g := fun x i => bit x.1 i) (list_range.comp snd)
    (pbit.comp (fst.comp fst) snd).to₂)

lemma front_eq (z : X) {n m : ℕ} (h : n ≤ m) :
    front (prefixOf z m) n = prefixOf z n :=
  pc_eq.mpr fun _ hi => pget _ (hi.trans_le h)

variable (o : Obs U)

def passes (b : Guess × W) (k : ℕ) (w : W) : Prop :=
  front w b.1.2.length = b.1.2 ∧
    ∀ i ∈ List.range (k+1),
      ks o b.2.length (front w i) ≤ ks o b.2.length (packed b.2 i) + b.1.1

instance (b : Guess × W) (k : ℕ) (w : W) : Decidable (passes o b k w) := by
  unfold passes
  infer_instance

abbrev Trial := (Guess × W) × ℕ

lemma ppasses : PrimrecPred fun t : Trial × W => passes o t.1.1 t.1.2 t.2 := by
  have h : Primrec fun t : Trial × W => t.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have a : Primrec fun t : (Trial × W) × ℕ => t.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hc : Primrec fun t : (Trial × W) × ℕ => t.1.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp (fst.comp fst)))
  unfold passes
  refine (Primrec.eq.comp (pfront.comp snd (list_length.comp h)) h).and ?_
  refine pall (f := fun t : Trial × W => List.range (t.1.2+1))
    (list_range.comp (Primrec.succ.comp (snd.comp fst))) ?_
  exact nat_le.comp ((pks o).comp (list_length.comp a) (pfront.comp (snd.comp fst) snd))
    (nat_add.comp ((pks o).comp (list_length.comp a) (ppacked.comp a snd)) hc)

def tall (b : Guess × W) (k : ℕ) := ∃ w ∈ words b.2.length, passes o b k w
instance (b : Guess × W) (k : ℕ) : Decidable (tall o b k) := by unfold tall; infer_instance

def high (b : Guess × W) := Nat.findGreatest (tall o b) b.2.length

lemma phigh : Primrec (high o) := by
  have h : PrimrecPred fun t : Trial => tall o t.1 t.2 :=
    pex (p := fun (t : Trial) => passes o t.1 t.2)
      (pwords.comp (list_length.comp (snd.comp fst))) (ppasses o)
  exact Primrec.nat_findGreatest (p := tall o) (list_length.comp snd) h.primrecRel

def sample (i : Guess) (a : W) : W :=
  (((words a.length).filter (fun w => decide (passes o (i,a) (high o (i,a)) w))).head?).getD []

lemma psample : Primrec₂ (sample o) := by
  have h : PrimrecPred fun t : (Guess × W) × W =>
      passes o t.1 (high o t.1) t.2 :=
    (ppasses o).comp ((fst.pair ((phigh o).comp fst)).pair snd)
  exact Primrec₂.mk (Primrec.option_getD.comp (Primrec.list_head?.comp
    (pfilter (p := fun b w => decide (passes o b (high o b) w))
      (pwords.comp (list_length.comp snd)) h.decide.to₂)) (.const []))

lemma sample_spec {i : Guess} {a : W} {n : ℕ} (hn : n ≤ a.length)
    (ht : tall o (i,a) n) : passes o (i,a) n (sample o i a) := by
  let k := high o (i,a)
  have hk : n ≤ k := Nat.le_findGreatest (P := tall o (i,a)) hn ht
  obtain ⟨w,hw,hp⟩ := Nat.findGreatest_spec (P := tall o (i,a)) hn ht
  let L := (words a.length).filter (fun w => decide (passes o (i,a) k w))
  have hm : w ∈ L := List.mem_filter.mpr ⟨hw,decide_eq_true hp⟩
  have ha : sample o i a ∈ L := by
    change L.head?.getD [] ∈ L
    revert hm
    cases L with
    | nil => simp
    | cons => simp
  have h := of_decide_eq_true (List.mem_filter.mp ha).2
  exact ⟨h.1,fun j hj => h.2 j (List.mem_range.mpr ((List.mem_range.mp hj).trans_le
    (Nat.succ_le_succ hk)))⟩

lemma good_sample (u : IsUniversalPrefixFree U) {x z : X} (h : KLe U z (stretch x)) :
    ∃ i, Conv (fun s => bit (sample o i (prefixOf x s))) z := by
  classical
  obtain ⟨c,hc⟩ := h
  have hz : z ∈ cone U x c := hc
  let S := (finiteCone u x c).toFinset
  obtain ⟨d,hd⟩ := (separate S).exists
  let i : Guess := (c,prefixOf z d)
  let b := fun s => (i,prefixOf x s)
  let f := fun s => bit (sample o i (prefixOf x s))
  have ev (n : ℕ) : ∀ᶠ s in atTop, passes o (b s) n (sample o i (prefixOf x s)) := by
    have ht : ∀ᶠ s in atTop, ∀ j < n+1, ks o s (prefixOf z j) ≤
        ks o s (prefixOf (stretch x) j) + c := by
      apply nearLt
      intro j _
      filter_upwards [ks_lim o u (prefixOf z j),ks_lim o u (prefixOf (stretch x) j)]
        with s hs ht
      rw [hs,ht]
      exact hc _
    filter_upwards [eventually_ge_atTop n,eventually_ge_atTop d,ht] with s hs he ht
    apply sample_spec o (by simpa)
    refine ⟨prefixOf z s,by simp,?_,?_⟩
    · change front (prefixOf z s) (prefixOf z d).length = _
      rw [plen,front_eq _ he]
    · intro j hj
      have hl := List.mem_range.mp hj
      have hj' : j ≤ s := by omega
      simp only [i,plen,front_eq _ hj',packed_eq _ ((depth_le _).trans hj')]
      exact ht _ hl
  refine ⟨i,fun j => ?_⟩
  by_contra hbad
  obtain ⟨g,hg,hne⟩ := extraction_of_frequently_atTop (show ∃ᶠ s in atTop, f s j ≠ z j from
    (not_eventually.mp hbad))
  obtain ⟨y,r,hr,hy⟩ := subsequence (f ∘ g)
  have lim := hg.tendsto_atTop.comp hr.tendsto_atTop
  have hyc : y ∈ cone U x c := by
    intro n
    obtain ⟨t,he,hf,hk,hl,ht⟩ := ((lim.eventually (ev n)).and
      ((hy.pref n).and ((lim.eventually (ks_lim o u (prefixOf y n))).and
        ((lim.eventually (ks_lim o u (prefixOf (stretch x) n))).and
          (lim.eventually (eventually_ge_atTop (depth n))))))).exists
    have htest := he.2 n (by simp)
    change ks o (prefixOf x ((g ∘ r) t)).length (prefixOf (((f ∘ g) ∘ r) t) n) ≤
      ks o (prefixOf x ((g ∘ r) t)).length (packed (prefixOf x ((g ∘ r) t)) n) + c at htest
    rwa [plen,hf,packed_eq x ht,hk,hl] at htest
  have ey : y = z := by
    apply hd y (by simpa [S]) z (by simpa [S])
    obtain ⟨t,he,hf⟩ := ((lim.eventually (ev d)).and (hy.pref d)).exists
    rw [← hf]
    have hh := he.1
    simp only [b,i,plen,front] at hh
    exact hh
  obtain ⟨t,he⟩ := (hy j).exists
  exact hne (r t) (he.trans (congrFun ey j))
end

/-! ## Finite tests for ticket mass and incompressibility -/

section
open Finset
variable {U : TM}

def output (U : TM) (p : W) : W := by
  classical
  exact if h : (U p).Dom then (U p).get h else []

lemma out_eq {p v : W} (h : v ∈ U p) : output U p = v := by
  rw [output,dif_pos h.1]
  exact h.2

def toll (a p v : W) : ℚ :=
  (if depth v.length ≤ a.length ∧ ann (a.take (depth v.length)) = v.length then
    (2:ℚ)^(depth v.length) * μ p.length else 0) +
  (if v.length ≤ a.length ∧ p.length+2 < v.length ∧ a.take v.length = v then 8 else 0)

lemma toll_nn (a p v : W) : 0 ≤ toll a p v := by
  have := mu_nn p.length
  unfold toll
  split_ifs <;> positivity

lemma dtoll : Dy fun x : W × W × W => toll x.1 x.2.1 x.2.2 := by
  have n : Primrec fun x : W × W × W => x.2.2.length := list_length.comp (snd.comp snd)
  have m : Primrec fun x : W × W × W => x.2.1.length := list_length.comp (fst.comp snd)
  have d := pdepth.comp n
  have sa : Primrec fun x : W × W × W => x.1.length := list_length.comp fst
  have dn : Dy fun x : W × W × W => (2:ℚ)^(depth x.2.2.length) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Dy.nat (ppow.comp (.const 2) d)
  have d8 : Dy fun _ : W × W × W => (8:ℚ) := by
    simpa using Dy.nat (Primrec.const (α := W × W × W) 8)
  exact (Dy.branch ((nat_le.comp d sa).and
    (Primrec.eq.comp (pann.comp (list_take.comp d fst)) n)) (dn.mul (.dy m)) .zero).add
    (Dy.branch ((nat_le.comp n sa).and ((nat_lt.comp (nat_add.comp m (.const 2)) n).and
      (Primrec.eq.comp (list_take.comp n fst) (snd.comp snd)))) d8 .zero)

lemma avg_toll (n : ℕ) (p v : W) :
    (∑ a ∈ level n, μ n * toll a p v) ≤ 2 * μ p.length := by
  simp only [toll,mul_add,sum_add_distrib,two_mul]
  apply add_le_add
  · by_cases h : depth v.length ≤ n
    · by_cases e : (nameAt v.length).length = depth v.length
      · calc
          _ ≤ ∑ a ∈ level n, if a.take (nameAt v.length).length = nameAt v.length then
                μ n * ((2:ℚ)^(depth v.length) * μ p.length) else 0 := by
            refine sum_le_sum fun a _ => ?_
            rw [e]
            split_ifs with hh hn
            · exact le_rfl
            · have ht := congrArg nameAt hh.2
              rw [ann_name] at ht
              exact False.elim (hn ht)
            · exact mul_le_mul_of_nonneg_left (mul_nonneg (by positivity) (mu_nn _)) (mu_nn _)
            · simp
          _ = _ := by rw [cyl _ (e.trans_le h),e,← mul_assoc,mu_inv,one_mul]
      · apply le_trans (b := (0:ℚ)) _ (mu_nn _)
        apply sum_nonpos
        intro a ha
        split
        · rename_i hx
          have hh := congrArg nameAt hx.2
          rw [ann_name] at hh
          exact False.elim (e (by rw [← hh,List.length_take,min_eq_left hx.1]))
        · simp
    · apply le_trans (b := (0:ℚ)) _ (mu_nn _)
      apply sum_nonpos
      intro a ha
      simp [(level_mem _ _).mp ha,h]
  · by_cases h : v.length ≤ n ∧ p.length+2 < v.length
    · calc
        _ = ∑ a ∈ level n, if a.take v.length = v then μ n * 8 else 0 := by
          refine sum_congr rfl fun a ha => ?_
          simp [(level_mem _ _).mp ha,h.1,h.2,mul_ite]
        _ ≤ _ := by
          rw [cyl v h.1]
          have := mu_anti (show p.length+3 ≤ v.length from h.2)
          rw [show p.length+3 = p.length+1+1+1 from rfl,mu_succ,mu_succ,mu_succ] at this
          linarith
    · apply le_trans (b := (0:ℚ)) _ (mu_nn _)
      apply sum_nonpos
      intro a ha
      split
      · rename_i hx
        exact False.elim (h ⟨hx.1.trans_eq ((level_mem _ _).mp ha),hx.2.1⟩)
      · simp

lemma toll_take (a p v : W) (i : ℕ) : toll (a.take i) p v ≤ toll a p v := by
  have ht (j : ℕ) (h : j ≤ (a.take i).length) : (a.take i).take j = a.take j :=
    by rw [List.take_take,min_eq_left (h.trans (List.length_take_le _ _))]
  have hl : (a.take i).length ≤ a.length := by simp
  unfold toll
  apply add_le_add
  · split
    · rename_i h
      rw [if_pos ⟨h.1.trans hl, by rw [← ht _ h.1]; exact h.2⟩]
    · split <;> [exact mul_nonneg (by positivity) (mu_nn _);exact le_rfl]
  · split
    · rename_i h
      rw [if_pos ⟨h.1.trans hl,h.2.1, by rw [← ht _ h.1]; exact h.2.2⟩]
    · split <;> norm_num

variable (o : Obs U)
def observed (a p : W) : ℚ :=
  if (o.run a.length p).isSome then toll a p ((o.run a.length p).getD []) else 0

def testG (a : W) : Prop := ((codes a.length).map (observed o a)).sum ≤ 4
instance (a : W) : Decidable (testG o a) := by unfold testG; infer_instance

lemma ptestG : PrimrecPred (testG o) := by
  have h : Primrec fun t : W × W => o.run t.1.length t.2 :=
    o.pr.comp (list_length.comp fst) snd
  have hh : Dy fun t : W × W => observed o t.1 t.2 :=
    Dy.branch (Primrec.eq.comp (Primrec.option_isSome.comp h) (.const true))
      (dtoll.comp (fst.pair (snd.pair (Primrec.option_getD.comp h (.const []))))) .zero
  exact (Dy.sum (h := observed o) (pcodes.comp list_length) hh).le
    (by simpa using Dy.nat (Primrec.const (α := W) 4))

lemma testG_eq (a : W) : testG o a ↔
    (∑ p ∈ (codes a.length).toFinset, observed o a p) ≤ 4 := by
  rw [List.sum_toFinset _ (codes_nd _)]
  rfl

lemma possibleG (u : IsUniversalPrefixFree U) (n : ℕ) :
    ∃ a ∈ level n, ∀ i, testG o (a.take i) := by
  classical
  let S := (codes n).toFinset.filter fun p => (U p).Dom
  let B := fun a => ∑ p ∈ S, toll a p (output U p)
  have bnd : (∑ a ∈ level n, μ n * B a) ≤ 2 := by
    unfold B
    simp_rw [mul_sum]
    rw [sum_comm]
    refine le_trans (sum_le_sum fun p _ => avg_toll n p (output U p)) ?_
    rw [← mul_sum]
    linarith [kraft u S fun p hp => (mem_filter.mp hp).2]
  obtain ⟨a,ha,hb⟩ : ∃ a ∈ level n, B a ≤ 4 := by
    by_contra! h
    have hh : (∑ a ∈ level n, μ n * 4) ≤ 2 := by
      refine le_trans (sum_le_sum ?_) bnd
      exact fun a ha => mul_le_mul_of_nonneg_left (h a ha).le (mu_nn _)
    rw [← sum_mul,sum_mu] at hh
    norm_num at hh
  refine ⟨a,ha,fun i => (testG_eq _ _).mpr ?_⟩
  let Q := (codes (a.take i).length).toFinset
  let C := Q.filter fun p => (o.run (a.take i).length p).isSome
  have he : (∑ p ∈ Q, observed o (a.take i) p) =
      ∑ p ∈ C, toll (a.take i) p (output U p) := by
    unfold C
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold observed
    cases hh : o.run (a.take i).length p with
    | none => simp
    | some v => simp [out_eq (o.sound hh)]
  rw [he]
  refine le_trans (sum_le_sum fun p _ => toll_take a p (output U p) i) (le_trans ?_ hb)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => toll_nn _ _ _)
  intro p hp
  obtain ⟨ht,hh⟩ := mem_filter.mp hp
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hh
  have ht' := in_codes.mp (List.mem_toFinset.mp ht)
  rw [List.length_take,(level_mem _ _).mp ha] at ht'
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr (in_codes.mpr (by omega)), (o.sound hv).1⟩

def SoundPath (o : Obs U) (x : X) := ∀ n, testG o (prefixOf x n)

lemma obs_nn (a p : W) : 0 ≤ observed o a p := by
  unfold observed; split <;> [exact toll_nn _ _ _; exact le_rfl]

lemma goodSum {x : X} (hx : SoundPath o x) (S : Finset W) (h : ∀ p ∈ S, (U p).Dom) :
    ∀ᶠ s in atTop, (∑ p ∈ S, toll (prefixOf x s) p (output U p)) ≤ 4 := by
  have he : ∀ᶠ s in atTop, ∀ p ∈ S, encode p < s ∧ o.run s p = some (output U p) := by
    apply nearAll
    intro p hp
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (h p hp)
    rw [out_eq hv]
    exact (eventually_gt_atTop _).and (o.seen hv)
  filter_upwards [he] with s hs
  refine le_trans ?_ ((testG_eq o _).mp (hx s))
  have ha : S ⊆ (codes (prefixOf x s).length).toFinset := by
    intro p hp
    simp [(hs p hp).1]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (f := observed o (prefixOf x s))
    (fun _ _ _ => obs_nn _ _ _))
  exact sum_le_sum fun p hp => by simp [observed,(hs p hp).2]

lemma incompressible {x : X} (u : IsUniversalPrefixFree U) (hx : SoundPath o x) (n : ℕ) :
    n ≤ K U (prefixOf x n) + 2 := by
  obtain ⟨p,hp,he⟩ := shortest u (prefixOf x n)
  by_contra! h
  rw [← he] at h
  obtain ⟨s,hs,hl⟩ := ((goodSum o hx {p} (by simpa using hp.1)).and
    (eventually_ge_atTop n)).exists
  rw [sum_singleton,out_eq hp,toll] at hs
  simp only [plen,hl,h,ptake x hl,and_self,if_true] at hs
  -- The strict deficiency charge must overflow the budget by itself.
  split at hs
  · linarith [mul_nonneg (show 0 ≤ (2:ℚ)^(depth n) by positivity) (mu_nn p.length)]
  · norm_num at hs
end

/-! ## An effective approximation to the least path through finite constraints -/

section
namespace Tree
variable (P : ℕ → X → Prop)

def ext (v : W) (s : ℕ) := ∃ x, P s x ∧ prefixOf x v.length = v

def update (q : W → Prop) [DecidablePred q] (v : W) :=
  v ++ [decide (¬ q (v ++ [false]))]

def grow (q : W → Prop) [DecidablePred q] (k : ℕ) : W := (update q)^[k] []

@[simp] lemma size (q : W → Prop) [DecidablePred q] (k : ℕ) : (grow q k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold grow at *
    rw [Function.iterate_succ_apply']
    simp [update,ih]

lemma grow_next (q : W → Prop) [DecidablePred q] (k : ℕ) :
    grow q (k+1) = update q (grow q k) := Function.iterate_succ_apply' _ _ _

def limitTree (v : W) := ∀ s, ext P v s

lemma step_ext {v : W} {s : ℕ} (h : ext P v s) :
    ext P (v++[false]) s ∨ ext P (v++[true]) s := by
  obtain ⟨x,hx,he⟩ := h
  have hm : ext P (v++[x v.length]) s :=
    ⟨x,hx,by simp only [List.length_append,List.length_singleton,prefixOf,List.range_succ,
      List.map_append,List.map_singleton]; rw [show (List.range v.length).map x = v from he]⟩
  cases e : x v.length <;> rw [e] at hm
  · exact .inl hm
  · exact .inr hm

lemma mono_ext (hm : ∀ {s t x}, s ≤ t → P t x → P s x) (v : W)
    {s t : ℕ} (h : s ≤ t) : ext P v t → ext P v s :=
  fun ⟨x,hx,e⟩ => ⟨x,hm h hx,e⟩

lemma good_update (hm : ∀ {s t x}, s ≤ t → P t x → P s x)
    [DecidablePred (limitTree P)] {v : W} (h : limitTree P v) :
    limitTree P (update (limitTree P) v) := by
  by_cases hv : limitTree P (v++[false])
  · simp [update,hv]
  have ht := not_forall.mp hv
  obtain ⟨s,hs⟩ := ht
  simp only [update,hv,not_false_eq_true,decide_true]
  intro t
  exact mono_ext P hm _ (le_max_right s t)
    ((step_ext P (h (max s t))).resolve_left fun hf =>
      hs (mono_ext P hm _ (le_max_left s t) hf))

lemma extendX (x : X) (i : ℕ) : prefixOf x (i+1) = prefixOf x i ++ [x i] := by
  simp [prefixOf,List.range_succ]

lemma selectPath (hm : ∀ {s t x}, s ≤ t → P t x → P s x)
    (hn : ∀ s, ∃ x, P s x) (hl : ∀ {s x y}, prefixOf x (2*s) = prefixOf y (2*s) → P s x → P s y)
    (hp : PrimrecPred fun t : ℕ × W => ext P t.2 t.1) :
    ∃ x, (∃ f, Primrec₂ f ∧ Conv f x) ∧ (∀ s, P s x) ∧
      ∀ n y, (∀ s, P s y) → prefixOf y n = prefixOf x n → y n = false → x n = false := by
  classical
  let q := limitTree P
  let a := fun s v => ext P v s
  let x := fun n => decide (¬ q (grow q n ++ [false]))
  let f := fun s n => decide (¬ a s (grow (a s) n ++ [false]))
  have hq : ∀ n, q (grow q n) := by
    intro n
    induction n with
    | zero =>
      intro s
      obtain ⟨z,hz⟩ := hn s
      exact ⟨z,hz,rfl⟩
    | succ n ih => rw [grow_next]; exact good_update P hm ih
  have hx : ∀ n, prefixOf x n = grow q n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [extendX,ih,grow_next]; rfl
  have conv (v : W) : ∀ᶠ s in atTop, a s v ↔ q v := by
    by_cases h : q v
    · exact Eventually.of_forall fun s => ⟨fun _ => h,fun _ => h s⟩
    obtain ⟨t,ht⟩ := not_forall.mp h
    filter_upwards [eventually_ge_atTop t] with s hs
    exact iff_of_false (fun he => ht (mono_ext P hm v hs he)) h
  have hc (n : ℕ) : ∀ᶠ s in atTop, grow (a s) n = grow q n := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih,conv (grow q n ++ [false])] with s hs he
      rw [grow_next,grow_next,hs]
      simp only [update, he]
  have pa : Primrec fun t : ℕ × W => decide (¬ a t.1 (t.2 ++ [false])) :=
    (hp.comp (fst.pair (Primrec.list_append.comp snd (.const [false])))).not.decide
  have pu : Primrec₂ fun s => update (a s) :=
    Primrec₂.mk (Primrec.list_concat.comp snd pa)
  have pg : Primrec fun t : ℕ × ℕ => grow (a t.1) t.2 :=
    Primrec.nat_iterate (h := fun t : ℕ × ℕ => update (a t.1)) snd (.const [])
      (pu.comp (fst.comp fst) snd).to₂
  have pf : Primrec₂ f := Primrec₂.mk (pa.comp (fst.pair pg))
  refine ⟨x,⟨f,pf,?_⟩,?_,?_⟩
  · intro n
    filter_upwards [hc n,conv (grow q n ++ [false])] with s hs he
    simp only [f,x,hs,he]
  · intro s
    obtain ⟨y,hy,he⟩ := hq (2*s) s
    apply hl _ hy
    rw [size] at he
    rw [hx,he]
  · intro n y hy he ey
    have ht : q (grow q n ++ [false]) := by
      intro s
      exact ⟨y,hy s,by rw [List.length_append,size,List.length_singleton,extendX,he,hx,ey]⟩
    simp [x,ht]

lemma finite_test (hl : ∀ {s x y}, prefixOf x (2*s) = prefixOf y (2*s) → P s x → P s y)
    (hp : PrimrecPred fun t : ℕ × W => P t.1 (bit t.2)) :
    PrimrecPred fun t : ℕ × W => ext P t.2 t.1 := by
  let n := fun t : ℕ × W => 2*t.1 + t.2.length
  have pn : Primrec n := nat_add.comp (nat_mul.comp (.const 2) fst) (list_length.comp snd)
  refine (pex (p := fun (t : ℕ × W) w => P t.1 (bit w) ∧ front w t.2.length = t.2)
    (pwords.comp pn) ((hp.comp ((fst.comp fst).pair snd)).and
      (Primrec.eq.comp (pfront.comp snd (list_length.comp (snd.comp fst))) (snd.comp fst)))).of_eq ?_
  intro t
  constructor
  · rintro ⟨w,_,hw,he⟩
    exact ⟨bit w,hw,he⟩
  · rintro ⟨x,hx,he⟩
    refine ⟨prefixOf x (n t),by simp,hl ?_ hx,?_⟩
    · exact (front_eq x (Nat.le_add_right _ _)).symm
    · rw [front_eq x (Nat.le_add_left _ _),he]

end Tree
end

/-! ## Interleaving the oracle with open-event answers -/

section
namespace Coupled

def evenX (x : X) : X := fun n => x (2*n)
def mix (x y : X) : X := fun n => if n%2 = 0 then x (n/2) else y (n/2)
@[simp] lemma even_mix (x y : X) : evenX (mix x y) = x := by
  funext i
  simp [evenX,mix]
@[simp] lemma odd_mix (x y : X) (i : ℕ) : mix x y (2*i+1) = y i := by
  have e : (2*i+1)/2 = i := by omega
  simp [mix,e]

variable {U : TM} (o : Obs U) (E : ℕ → W → Bool)

def safe (s : ℕ) (z : X) := ∀ i ∈ List.range s,
  testG o (prefixOf (evenX z) i) ∧ ∀ j ∈ List.range s,
    E j (prefixOf (evenX z) i) = false ∨ z (2*j+1) = true

lemma mono {s t : ℕ} {z : X} (h : s ≤ t) (ht : safe o E t z) : safe o E s z := by
  have hl (i : ℕ) (hi : i ∈ List.range s) :=
    List.mem_range.mpr ((List.mem_range.mp hi).trans_le h)
  exact fun i hi => ⟨(ht i (hl i hi)).1, fun j hj => (ht i (hl i hi)).2 j (hl j hj)⟩

lemma localTest {s : ℕ} {x y : X} (e : prefixOf x (2*s) = prefixOf y (2*s))
    (h : safe o E s x) : safe o E s y := by
  intro i hi
  have he := List.mem_range.mp hi
  have hp : prefixOf (evenX y) i = prefixOf (evenX x) i :=
    pc_eq.mpr fun j hj => (pc_eq.mp e (2*j) (by omega)).symm
  rw [hp]
  refine ⟨(h i hi).1,fun j hj => ?_⟩
  have := List.mem_range.mp hj
  rw [← pc_eq.mp e _ (by omega)]
  exact (h i hi).2 j hj

lemma psafe (p : Primrec₂ E) : PrimrecPred fun t : ℕ × W => safe o E t.1 (bit t.2) := by
  have hf : Primrec fun x : (ℕ × W) × ℕ => prefixOf (evenX (bit x.1.2)) x.2 :=
    list_map (g := fun (x : (ℕ × W) × ℕ) i => bit x.1.2 (2*i)) (list_range.comp snd)
      (pbit.comp (snd.comp (fst.comp fst)) (nat_mul.comp (.const 2) snd)).to₂
  unfold safe
  refine pall (list_range.comp fst) ?_
  refine ((ptestG o).comp hf).and (pall (list_range.comp (fst.comp fst)) ?_)
  exact (Primrec.eq.comp (p.comp snd (hf.comp fst)) (.const false)).or
    (Primrec.eq.comp (pbit.comp (snd.comp (fst.comp fst))
      (Primrec.succ.comp (nat_mul.comp (.const 2) snd))) (.const true))

lemma nonempty (u : IsUniversalPrefixFree U) (s : ℕ) : ∃ z, safe o E s z := by
  obtain ⟨w,hw,h⟩ := possibleG o u s
  refine ⟨mix (bit w) (fun _ => true),fun i hi => ?_⟩
  rw [even_mix]
  have he : prefixOf (bit w) i = w.take i := by
    have hh : i ≤ w.length := by rw [(level_mem _ _).mp hw]; exact (List.mem_range.mp hi).le
    simpa using (ptake (bit w) hh).symm
  exact ⟨by rw [he]; exact h _, fun j _ => Or.inr (odd_mix _ _ _)⟩

def Answered (x : X) (F : ℕ → X) :=
  ∀ j, ∀ᶠ s in atTop, F s j = true ↔ ∃ h, E j (prefixOf x h) = true

lemma chooseOracle (u : IsUniversalPrefixFree U) (p : Primrec₂ E) :
    ∃ x F, IsDelta2 x ∧ SoundPath o x ∧ Primrec₂ F ∧ Answered E x F := by
  obtain ⟨z,⟨f,pf,hf⟩,good,least⟩ := Tree.selectPath (safe o E)
    (fun h => mono o E h) (nonempty o E u) (fun h => localTest o E h)
    (Tree.finite_test _ (fun h => localTest o E h) (psafe o E p))
  let x := evenX z
  let F := fun s j => f s (2*j+1)
  have pp : Primrec₂ (fun s => evenX (f s)) :=
    Primrec₂.mk (pf.comp fst (nat_mul.comp (.const 2) snd))
  refine ⟨x,F,delta pp (fun i => hf (2*i)),fun n => (good (n+1) n (by simp)).1,
    Primrec₂.mk (pf.comp fst (Primrec.succ.comp (nat_mul.comp (.const 2) snd))),?_⟩
  intro j
  filter_upwards [hf (2*j+1)] with s hs
  unfold F
  rw [hs]
  constructor
  · intro hz
    by_contra! hn
    let y := fun i => if i = 2*j+1 then false else z i
    have ey : evenX y = x := by
      funext i
      exact if_neg (by omega)
    have gy : ∀ t, safe o E t y := by
      intro t i hi
      rw [ey]
      refine ⟨(good t i hi).1,fun k hk => ?_⟩
      by_cases h : k = j
      · subst k
        exact .inl (by simpa using hn i)
      · rw [show y (2*k+1) = z (2*k+1) from if_neg (by omega)]
        exact (good t i hi).2 k hk
    have hh := least (2*j+1) y gy (pc_eq.mpr fun i hi => if_neg (by omega)) (if_pos rfl)
    simp [hz] at hh
  · rintro ⟨h,he⟩
    have ht := (good (h+j+1) h (by simp)).2 j (by simp)
    exact ht.resolve_left (by change E j (prefixOf x h) ≠ false; simp [he])

end Coupled
end

/-! ## A finite address log, with the last edge at the head -/

section
namespace Probe
open Finset
abbrev Edge := ℕ × Bool × ℕ
abbrev Addr := List Edge
abbrev Tape := List (Option Addr)
abbrev Line := Addr × ℕ × Bool

def rank (r : ℕ) := 2^(2*r+4)
def D (r : ℕ) := 2*r+8
def expn (r : ℕ) (A : Addr) := (A.map (fun e => D r + e.1)).sum
def wt (r : ℕ) (A : Addr) := μ (expn r A)
def lam (r n : ℕ) := μ (D r+n)

lemma wt_child (r : ℕ) (A : Addr) (e : Edge) :
    wt r (e::A) = wt r A * lam r e.1 := by
  simp only [wt,expn,List.map_cons,List.sum_cons,mu_add,lam,mul_comm]

lemma pD : Primrec D := nat_add.comp (nat_mul.comp (.const 2) .id) (.const 8)
lemma prank : Primrec rank := ppow.comp (.const 2)
  (nat_add.comp (nat_mul.comp (.const 2) .id) (.const 4))
lemma pexpn : Primrec₂ expn :=
  Primrec₂.mk (psumN.comp (list_map (g := fun (x : ℕ × Addr) e => D x.1+e.1)
    snd (nat_add.comp (pD.comp (fst.comp fst)) (fst.comp snd)).to₂))

def hit (L : Line) (z : Option Addr) : Prop :=
  z.isSome = true ∧ z.getD [] ≠ [] ∧
    ((z.getD []).tail, (z.getD []).headI.1, (z.getD []).headI.2.1) = L
instance (L : Line) (z : Option Addr) : Decidable (hit L z) := by unfold hit; infer_instance

lemma hit_some {A : Addr} {n : ℕ} {b : Bool} {z : Option Addr} :
    hit (A,n,b) z ↔ ∃ i, z = some ((n,b,i)::A) := by
  cases z with
  | none => simp [hit]
  | some B =>
    cases B with
    | nil => simp [hit]
    | cons e C =>
      rcases e with ⟨m,c,i⟩
      simp [hit,List.headI]
      tauto

def cnt (T : Tape) (A : Addr) (n : ℕ) (b : Bool) :=
  (T.filter fun z => decide (hit (A,n,b) z)).length

def pairs (T : Tape) (A : Addr) (n : ℕ) :=
  min (cnt T A n false) (cnt T A n true)

def paired (r : ℕ) (T : Tape) (A : Addr) :=
  ∑ n ∈ range T.length, 2 * lam r n * (pairs T A n : ℚ)

def avail (T : Tape) (A : Addr) (v : W) (n : ℕ) :=
  cnt T A n (bit v n) ≤ cnt T A n (!bit v n)
instance (T : Tape) (A : Addr) (v : W) (n : ℕ) : Decidable (avail T A v n) := by
  unfold avail; infer_instance

def pick (T : Tape) (A : Addr) (v : W) := first T.length (avail T A v)
def edge (T : Tape) (A : Addr) (v : W) : Edge :=
  let n := pick T A v
  (n,bit v n,cnt T A n (bit v n))
def advance (r : ℕ) (T : Tape) (v : W) (A : Addr) : Addr :=
  if 1 ≤ paired r T A then A else edge T A v :: A
def terminal (r : ℕ) (T : Tape) (v : W) : Addr :=
  (advance r T v)^[rank r] []

lemma phit : PrimrecPred fun t : Line × Option Addr => hit t.1 t.2 := by
  have v : Primrec fun t : Line × Option Addr => t.2.getD [] :=
    Primrec.option_getD.comp snd (.const [])
  have e := Primrec.list_headI.comp v
  exact (Primrec.eq.comp (Primrec.option_isSome.comp snd) (.const true)).and
    ((Primrec.eq.comp v (.const [])).not.and
      (Primrec.eq.comp ((Primrec.list_tail.comp v).pair
        ((fst.comp e).pair (fst.comp (snd.comp e)))) fst))

section
variable {α : Type} [Primcodable α] {r : α → ℕ} {T : α → Tape} {A : α → Addr}
    {n : α → ℕ} {b : α → Bool} {v : α → W}

lemma pcnt (ht : Primrec T) (ha : Primrec A) (hn : Primrec n) (hb : Primrec b) :
    Primrec fun x => cnt (T x) (A x) (n x) (b x) := by
  have h := ha.pair (hn.pair hb)
  exact list_length.comp (pfilter (p := fun x z => decide (hit (A x,n x,b x) z))
    ht (phit.comp ((h.comp fst).pair snd)).decide.to₂)

lemma dpaired (hr : Primrec r) (ht : Primrec T) (ha : Primrec A) :
    Dy fun x => paired (r x) (T x) (A x) := by
  have h2 : Dy fun _ : α × ℕ => (2:ℚ) := by simpa using Dy.nat (Primrec.const (α := α × ℕ) 2)
  have cp : Primrec fun x : α × ℕ => pairs (T x.1) (A x.1) x.2 :=
    Primrec.nat_min.comp
      (pcnt (ht.comp fst) (ha.comp fst) snd (.const false))
      (pcnt (ht.comp fst) (ha.comp fst) snd (.const true))
  exact Dy.range (h := fun x i => 2 * lam (r x) i * (pairs (T x) (A x) i : ℚ))
    (list_length.comp ht)
    ((h2.mul (Dy.dy (nat_add.comp (pD.comp (hr.comp fst)) snd))).mul (Dy.nat cp))

lemma ppick (ht : Primrec T) (ha : Primrec A) (hv : Primrec v) :
    Primrec fun x => pick (T x) (A x) (v x) := by
  have h : Primrec fun t : α × ℕ => bit (v t.1) t.2 := pbit.comp (hv.comp fst) snd
  exact pfirst (p := fun x => avail (T x) (A x) (v x)) (list_length.comp ht)
    (nat_le.comp (pcnt (ht.comp fst) (ha.comp fst) snd h)
      (pcnt (ht.comp fst) (ha.comp fst) snd (Primrec.not.comp h)))

lemma padvance (hr : Primrec r) (ht : Primrec T) (hv : Primrec v) (ha : Primrec A) :
    Primrec fun x => advance (r x) (T x) (v x) (A x) := by
  have h := ppick ht ha hv
  have hb := pbit.comp hv h
  have he : Primrec fun x => edge (T x) (A x) (v x) :=
    h.pair (hb.pair (pcnt ht ha h hb))
  exact Primrec.ite (Dy.one.le (dpaired hr ht ha)) ha (Primrec.list_cons.comp he ha)

lemma pterminal (hr : Primrec r) (ht : Primrec T) (hv : Primrec v) :
    Primrec fun x => terminal (r x) (T x) (v x) :=
  Primrec.nat_iterate (h := fun x => advance (r x) (T x) (v x))
    (prank.comp hr) (.const [])
    (padvance (hr.comp fst) (ht.comp fst) (hv.comp fst) snd).to₂
end

lemma suffix_eq {A B C : Addr} (ha : A <:+ C) (hb : B <:+ C)
    (hl : A.length = B.length) : A = B := by
  rcases List.suffix_or_suffix_of_suffix ha hb with h|h
  · exact h.eq_of_length hl
  · exact (h.eq_of_length hl.symm).symm

lemma sub_tail {A B : Addr} {e : Edge} (h : A <:+ e::B) (hn : A ≠ e::B) : A <:+ B := by
  rcases List.suffix_or_suffix_of_suffix h (List.suffix_cons e B) with hx|hx
  · exact hx
  have hl := hx.length_le
  have hh := h.length_le
  rw [List.length_cons] at hh
  have hn' : A.length ≠ B.length+1 := fun he => hn (h.eq_of_length (by simpa))
  rw [hx.eq_of_length (by omega)]

def Walk (r : ℕ) (T : Tape) (v : W) (B : Addr) :=
  ∀ A e, e::A <:+ B → paired r T A < 1 ∧ e = edge T A v

lemma terminal_spec (r : ℕ) (T : Tape) (v : W) :
    let B := terminal r T v
    Walk r T v B ∧ B.length ≤ rank r ∧ (B.length = rank r ∨ 1 ≤ paired r T B) := by
  suffices ∀ k : ℕ, let B := (advance r T v)^[k] []
           Walk r T v B ∧ B.length ≤ k ∧ (B.length = k ∨ 1 ≤ paired r T B) from this _
  intro k
  induction k with
  | zero =>
    refine ⟨fun A e h => ?_, le_rfl, .inl rfl⟩
    have := h.length_le
    simp at this
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    generalize (advance r T v)^[k] [] = B at *
    unfold advance
    split
    · rename_i h
      exact ⟨ih.1,ih.2.1.trans k.le_succ,.inr h⟩
    · rename_i h
      have he := ih.2.2.resolve_right h
      refine ⟨?_,by simp [he], .inl (by simp [he])⟩
      intro A e ht
      by_cases hy : e::A = edge T B v :: B
      · obtain ⟨rfl,rfl⟩ := List.cons.inj hy
        exact ⟨lt_of_not_ge h,rfl⟩
      · exact ih.1 _ _ (sub_tail ht hy)

end Probe
end

/-! ## Serial numbers and irreversible completions -/

section
namespace Probe
open Finset

structure Trace (r : ℕ) where
  L : ℕ → Tape
  z : ℕ → Option Addr
  v : ℕ → W
  init : L 0 = []
  next : ∀ t, L (t+1) = L t ++ [z t]
  act : ∀ t A, z t = some A → some [] ∉ L t ∧ A = terminal r (L t) (v t)

namespace Trace
variable {r : ℕ} (Z : Trace r)
def visit (t : ℕ) (A : Addr) := ∃ B, Z.z t = some B ∧ A <:+ B
abbrev num (t : ℕ) (A : Addr) (n : ℕ) (b : Bool) := cnt (Z.L t) A n b
abbrev m (t : ℕ) (A : Addr) (n : ℕ) := pairs (Z.L t) A n
abbrev mass (t : ℕ) (A : Addr) := paired r (Z.L t) A

@[simp] lemma len (t : ℕ) : (Z.L t).length = t := by
  induction t with
  | zero => simp [Z.init]
  | succ t ih => simp [Z.next,ih]

variable {A B : Addr} {e : Edge} {s t n i : ℕ} {b : Bool}

lemma small (h : Z.z t = some A) :
    A.length ≤ rank r ∧ (A.length = rank r ∨ 1 ≤ Z.mass t A) := by
  rw [(Z.act _ _ h).2]
  exact (terminal_spec _ _ _).2

lemma self (h : Z.z t = some A) : Z.visit t A := ⟨A,h,⟨[],rfl⟩⟩

lemma down (h : Z.visit t (e::A)) : Z.visit t A := by
  obtain ⟨B,hz,hs⟩ := h
  exact ⟨B,hz,(List.suffix_cons _ _).trans hs⟩

lemma below (h : Z.visit t A) : A.length ≤ rank r := by
  obtain ⟨_,hz,hs⟩ := h
  exact hs.length_le.trans (Z.small hz).1

lemma branch (h : Z.visit t A) (hn : Z.z t ≠ some A) : ∃ e, Z.visit t (e::A) := by
  obtain ⟨B,hz,C,rfl⟩ := h
  cases C using List.reverseRecOn with
  | nil => exact (hn hz).elim
  | append_singleton C e => exact ⟨e,_,hz,C,by simp⟩

lemma walked (h : Z.visit t (e::A)) :
    Z.mass t A < 1 ∧ e = edge (Z.L t) A (Z.v t) := by
  obtain ⟨B,hz,hs⟩ := h
  rw [(Z.act _ _ hz).2] at hs
  exact (terminal_spec r (Z.L t) (Z.v t)).1 _ _ hs

lemma pos_bound (h : Z.visit t (e::A)) : e.1 ≤ t := by
  rw [(Z.walked h).2]
  change pick _ _ _ ≤ _
  unfold pick first
  simpa using (List.findIdx_le_length (xs := List.range (Z.L t).length)
    (p := fun n => decide (avail (Z.L t) A (Z.v t) n)))

lemma incr (t : ℕ) (A : Addr) (n : ℕ) (b : Bool) :
    Z.num (t+1) A n b = Z.num t A n b + if hit (A,n,b) (Z.z t) then 1 else 0 := by
  unfold num cnt
  rw [Z.next,List.filter_append,List.length_append]
  by_cases h : hit (A,n,b) (Z.z t) <;> simp [h]

lemma rising (A : Addr) (n : ℕ) (b : Bool) : Monotone fun t => Z.num t A n b := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [Z.incr]
  omega

lemma fresh (h : t ≤ n) : Z.num t A n b = 0 := by
  induction t with
  | zero => simp [num,cnt,Z.init]
  | succ t ih =>
    rw [Z.incr,ih (by omega)]
    have hn : ¬ hit (A,n,b) (Z.z t) := by
      intro hx
      obtain ⟨i,hi⟩ := hit_some.mp hx
      have h' : n ≤ t := Z.pos_bound (Z.self hi)
      omega
    simp [hn]

lemma info (h : Z.visit t ((n,b,i)::A)) :
    Z.mass t A < 1 ∧ b = bit (Z.v t) n ∧ i = Z.num t A n b ∧
    i ≤ Z.num t A n (!b) ∧
    ∀ j < n, Z.num t A j (!bit (Z.v t) j) < Z.num t A j (bit (Z.v t) j) := by
  obtain ⟨hm,he⟩ := Z.walked h
  simp only [edge,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  refine ⟨hm,rfl,rfl,?_,?_⟩
  · by_cases hh : pick (Z.L t) A (Z.v t) < (Z.L t).length
    · exact (first_spec hh).1
    · rw [Z.len] at hh
      change Z.num t A _ _ ≤ Z.num t A _ _
      rw [Z.fresh (le_of_not_gt hh)]
      exact Nat.zero_le _
  · intro j hj
    by_contra! hh
    have hle : pick (Z.L t) A (Z.v t) ≤ (Z.L t).length := by
      unfold pick first
      simpa only [List.length_range] using (List.findIdx_le_length
        (xs := List.range (Z.L t).length) (p := fun n => decide (avail (Z.L t) A (Z.v t) n)))
    have ht := first_lt (hj.trans_le hle) (p := avail (Z.L t) A (Z.v t)) hh
    exact (first_spec ht).2 j hj hh

lemma serial (h : i < Z.num t A n b) : ∃ s < t, Z.z s = some ((n,b,i)::A) := by
  induction t with
  | zero => simp [num,cnt,Z.init] at h
  | succ t ih =>
    by_cases hi : i < Z.num t A n b
    · obtain ⟨s,hs,hz⟩ := ih hi
      exact ⟨s,by omega,hz⟩
    rw [Z.incr] at h
    split at h
    · rename_i he
      obtain ⟨j,hj⟩ := hit_some.mp he
      have hq := (Z.info (Z.self hj)).2.2.1
      have : i = j := by omega
      exact ⟨t,by omega,by rw [this]; exact hj⟩
    · omega

lemma counted (h : Z.z s = some ((n,b,i)::A)) (hs : s < t) : i < Z.num t A n b := by
  apply lt_of_lt_of_le _ (Z.rising A n b hs)
  change i < Z.num (s+1) A n b
  rw [Z.incr,if_pos (hit_some.mpr ⟨i,h⟩),(Z.info (Z.self h)).2.2.1]
  omega

lemma past {z : Option Addr} : z ∈ Z.L t ↔ ∃ s < t, Z.z s = z := by
  induction t with
  | zero => simp [Z.init]
  | succ t ih =>
    rw [Z.next,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨s,hs,he⟩|he)
      · exact ⟨s,by omega,he⟩
      · exact ⟨t,by omega,he.symm⟩
    · rintro ⟨s,hs,he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h|rfl
      · exact .inl ⟨s,h,he⟩
      · exact .inr he.symm

lemma no_later (h : Z.z s = some A) (ht : Z.visit t A) : t ≤ s := by
  by_contra! hl
  cases A with
  | nil =>
    obtain ⟨B,hb,_⟩ := ht
    exact (Z.act _ _ hb).1 (Z.past.mpr ⟨s,hl,h⟩)
  | cons e A =>
    rcases e with ⟨n,b,i⟩
    exact (Z.counted h hl).ne (Z.info ht).2.2.1

lemma stamp (h : Z.z s = some A) (ht : Z.z t = some A) : s = t :=
  le_antisymm (Z.no_later ht (Z.self h)) (Z.no_later h (Z.self ht))

lemma paired_le (h : Z.visit s ((n,b,i)::A)) (hs : s ≤ t) : i ≤ Z.m t A n := by
  have hi := Z.info h
  have h₁ : i ≤ Z.num t A n b := hi.2.2.1.trans_le (Z.rising A n b hs)
  have h₂ : i ≤ Z.num t A n (!b) := hi.2.2.2.1.trans (Z.rising A n (!b) hs)
  cases b
  · exact le_min h₁ h₂
  · exact le_min h₂ h₁

lemma mass_eq (t : ℕ) (A : Addr) :
    Z.mass t A = ∑ n ∈ range t, 2 * lam r n * (Z.m t A n : ℚ) := by
  unfold mass paired
  rw [Z.len]

lemma bound_term (h : n < t) :
    2 * lam r n * (Z.m t A n : ℚ) ≤ Z.mass t A := by
  rw [Z.mass_eq]
  exact single_le_sum (fun j _ => mul_nonneg
    (mul_nonneg (by norm_num) (mu_nn _)) (by positivity)) (mem_range.mpr h)

lemma serial_lt (h : Z.visit t ((n,b,i)::A)) : i < 2^(D r+n) := by
  have hi := Z.paired_le h le_rfl
  have hh : 2 * lam r n * (i : ℚ) < 1 := by
    by_cases hn : n < t
    · refine lt_of_le_of_lt ?_ (Z.walked h).1
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hi)
        (mul_nonneg (by norm_num) (mu_nn _))) (Z.bound_term hn)
    · have hq : Z.m t A n = 0 := by
        unfold m pairs
        rw [show cnt (Z.L t) A n false = 0 from Z.fresh (le_of_not_gt hn)]
        simp
      rw [show i = 0 by omega]
      norm_num
  have he := mu_inv (D r+n)
  unfold lam at hh
  have hx : (i:ℚ) < 2^(D r+n) := by
    apply lt_of_mul_lt_mul_left _ (mu_nn (D r+n))
    linarith
  exact_mod_cast hx

lemma count_le (t : ℕ) (A : Addr) (n : ℕ) (b : Bool) : Z.num t A n b ≤ 2^(D r+n) := by
  by_contra! h
  obtain ⟨s,_,he⟩ := Z.serial h
  exact lt_irrefl _ (Z.serial_lt (Z.self he))

end Trace
end Probe
end

/-! ## The cost bound including unfinished siblings -/

section
namespace Probe
open Finset

def kids (t : ℕ) (m : ℕ → ℕ) : Finset Edge :=
  (range t).biUnion fun n => (univ ×ˢ range (m n)).image (fun z : Bool × ℕ => (n,z))

@[simp] lemma in_kids (n i t : ℕ) (b : Bool) (m : ℕ → ℕ) :
    (n,b,i) ∈ kids t m ↔ n < t ∧ i < m n := by simp [kids]

lemma sum_kids (t : ℕ) (m : ℕ → ℕ) (f : Edge → ℚ) :
    (∑ e ∈ kids t m, f e) =
    ∑ n ∈ range t, ∑ b : Bool, ∑ i ∈ range (m n), f (n,b,i) := by
  rw [kids,sum_biUnion]
  · refine sum_congr rfl fun n _ => ?_
    rw [sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2), sum_product]
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    obtain ⟨y,_,hy⟩ := mem_image.mp hf
    exact hab (Prod.mk.inj hy).1.symm

lemma sum_wt (r t : ℕ) (A : Addr) (m : ℕ → ℕ) :
    (∑ e ∈ kids t m, wt r (e::A)) =
      wt r A * ∑ n ∈ range t, 2 * lam r n * (m n : ℚ) := by
  rw [sum_kids, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp [wt_child]
  ring

lemma sum_lam (r t : ℕ) : (∑ n ∈ range t, 2 * lam r n) ≤ 4 * μ (D r) := by
  simp only [lam,mu_add,← mul_sum]
  nlinarith [mu_geom t,mu_nn (D r)]

lemma rank_eq (r : ℕ) : (rank r : ℚ) * (16 * μ (D r)) = 1 := by
  have he : D r = 2*r+4+4 := by unfold D; omega
  rw [he,mu_add,show μ 4 = 1/16 by norm_num [μ],rank,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination mu_inv (2*r+4)

namespace Trace
variable {r : ℕ} (Z : Trace r)

lemma m_step (t : ℕ) (A : Addr) (n : ℕ) :
    Z.m (t+1) A n ≤ Z.m t A n + (if Z.mass t A < 1 then 1 else 0) := by
  have hb (b : Bool) : Z.num (t+1) A n b ≤
      Z.num t A n b + (if Z.mass t A < 1 then 1 else 0) := by
    rw [Z.incr]
    split
    · rename_i h
      obtain ⟨i,hi⟩ := hit_some.mp h
      rw [if_pos (Z.walked (Z.self hi)).1]
    · omega
  exact (min_le_min (hb false) (hb true)).trans_eq (min_add_add_right _ _ _)

lemma m_fresh {t n : ℕ} (A : Addr) (h : t ≤ n) : Z.m t A n = 0 := by
  change min (Z.num t A n false) (Z.num t A n true) = 0
  rw [Z.fresh h,Z.fresh h,min_self]

lemma mass_cap (t : ℕ) (A : Addr) : Z.mass t A ≤ 1 + 4 * μ (D r) := by
  induction t with
  | zero => rw [Z.mass_eq]; simp; linarith [mu_nn (D r)]
  | succ t ih =>
    let c : ℕ := if Z.mass t A < 1 then 1 else 0
    have hm : Z.mass (t+1) A ≤
        Z.mass t A + (∑ n ∈ range (t+1), 2 * lam r n) * c := by
      have he : Z.mass t A = ∑ n ∈ range (t+1), 2 * lam r n * (Z.m t A n : ℚ) := by
        rw [sum_range_succ,Z.m_fresh A le_rfl,Z.mass_eq]
        simp
      rw [he,Z.mass_eq,sum_mul,← sum_add_distrib]
      refine sum_le_sum fun n _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (mu_nn _))
      exact_mod_cast (show Z.m (t+1) A n ≤ Z.m t A n + c from Z.m_step _ _ _)
    by_cases h : Z.mass t A < 1
    · simp [c,h] at hm
      linarith [sum_lam r (t+1)]
    · simpa [c,h] using hm.trans (by simpa [c,h] using ih)

lemma loose (t : ℕ) (A : Addr) :
    (∑ e ∈ kids t (fun n => Z.m t A n+1), wt r (e::A)) ≤
      wt r A * (1 + 8 * μ (D r)) := by
  rw [sum_wt]
  apply mul_le_mul_of_nonneg_left _ (mu_nn _)
  simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,sum_add_distrib,← Z.mass_eq]
  linarith [Z.mass_cap t A,sum_lam r t]

def tip (s : ℕ) := (Z.z s).getD []
def bill (s : ℕ) := wt r (Z.tip s)
def rows (t : ℕ) (A : Addr) : Finset ℕ := by
  classical
  exact (range t).filter fun s => (Z.tip s).length = rank r ∧ Z.visit s A

lemma row {s t : ℕ} {A : Addr} : s ∈ Z.rows t A ↔
    s < t ∧ (Z.tip s).length = rank r ∧ Z.visit s A := by
  simp [rows]

lemma tip_eq {s : ℕ} {A : Addr} (h : Z.visit s A) : Z.z s = some (Z.tip s) ∧ A <:+ Z.tip s := by
  obtain ⟨B,hz,hs⟩ := h
  simp [tip,hz,hs]

lemma row_leaf {s t : ℕ} {A : Addr} (ha : A.length = rank r) (h : s ∈ Z.rows t A) :
    Z.z s = some A := by
  obtain ⟨_,hl,hv⟩ := Z.row.mp h
  obtain ⟨hz,hb⟩ := Z.tip_eq hv
  rwa [← hb.eq_of_length (ha.trans hl.symm)] at hz

lemma root_row {s t : ℕ} : s ∈ Z.rows t [] ↔ s < t ∧ (Z.tip s).length = rank r := by
  rw [Z.row]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  cases hh : Z.z s with
  | none =>
    have he := h.2
    simp [tip,hh,rank] at he
    exact (ne_of_gt (show 0 < 2^(2*r+4) by positivity) he.symm).elim
  | some B => exact ⟨B,hh,B,by simp⟩

lemma split_rows (t : ℕ) (A : Addr) (E : Finset Edge) (f : ℕ → ℚ) :
    (∑ s ∈ E.biUnion (fun e => Z.rows t (e::A)), f s) =
      ∑ e ∈ E, ∑ s ∈ Z.rows t (e::A), f s := by
  apply sum_biUnion
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro s ha hb
  have h1 := (Z.tip_eq (Z.row.mp ha).2.2).2
  have h2 := (Z.tip_eq (Z.row.mp hb).2.2).2
  exact hab (List.cons.inj (suffix_eq h1 h2 rfl)).1

lemma child_budget (t : ℕ) (A : Addr) (ha : A.length < rank r) :
    (∑ s ∈ Z.rows t A, Z.bill s) ≤
    ∑ e ∈ kids t (fun n => Z.m t A n+1), ∑ s ∈ Z.rows t (e::A), Z.bill s := by
  classical
  let E := kids t (fun n => Z.m t A n+1)
  have hs : Z.rows t A ⊆ E.biUnion (fun e => Z.rows t (e::A)) := by
    intro s h
    obtain ⟨ht,hl,hv⟩ := Z.row.mp h
    have hn : Z.z s ≠ some A := by intro h'; simp [tip,h'] at hl; omega
    obtain ⟨⟨n,b,i⟩,he⟩ := Z.branch hv hn
    have h1 : n ≤ s := Z.pos_bound he
    exact mem_biUnion.mpr ⟨(n,b,i),(in_kids ..).mpr
      ⟨by omega,Nat.lt_succ_of_le (Z.paired_le he ht.le)⟩,Z.row.mpr ⟨ht,hl,he⟩⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mu_nn _)).trans
    (Z.split_rows t A E Z.bill).le

lemma cost (t : ℕ) (A : Addr) (j : ℕ) (he : A.length+j = rank r) :
    (∑ s ∈ Z.rows t A, Z.bill s) ≤ (1 + j * (16 * μ (D r))) * wt r A := by
  induction j generalizing A with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,one_mul]
    have hl : ∀ s ∈ Z.rows t A, Z.z s = some A := fun _ hs => Z.row_leaf he hs
    have hc : (Z.rows t A).card ≤ 1 := card_le_one.mpr fun s hs u hu => Z.stamp (hl s hs) (hl u hu)
    calc
      _ = ∑ _s ∈ Z.rows t A, wt r A := sum_congr rfl fun s hs => by simp [bill,tip,hl s hs]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        simpa using mul_le_mul_of_nonneg_right (show ((Z.rows t A).card : ℚ) ≤ 1 by
          exact_mod_cast hc) (show 0 ≤ wt r A from mu_nn _)
  | succ j ih =>
    let a := 1 + (j:ℚ) * (16 * μ (D r))
    have hp := mu_nn (D r)
    have ha : a ≤ 2 := by
      unfold a
      have hj : (j:ℚ) ≤ rank r := by exact_mod_cast (show j ≤ rank r by omega)
      linarith [mul_le_mul_of_nonneg_right hj (show 0 ≤ 16 * μ (D r) by positivity),rank_eq r]
    refine (Z.child_budget t A (by omega)).trans ?_
    refine (sum_le_sum (fun e _ => ih (e::A) (by simp; omega))).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Z.loose t A) (by positivity)).trans ?_
    rw [mul_left_comm, mul_comm (wt r A)]
    apply mul_le_mul_of_nonneg_right _ (mu_nn _)
    push_cast
    unfold a at ha
    nlinarith

lemma budget (t : ℕ) : (∑ s ∈ Z.rows t [], Z.bill s) ≤ 2 := by
  simpa [show (1:ℚ)+1=2 by norm_num,rank_eq,show wt r [] = 1 by simp [wt,expn]] using Z.cost t [] (rank r) (by simp)

end Trace
end Probe
end

/-! ## The closing sample pays for the mismatching half of each pair -/

section
namespace Probe
open Finset

def deltaW (r : ℕ) := μ (2*r)
def bonus (v : W) (e : Edge) (r : ℕ) := if e.2.1 = bit v e.1 then 0 else deltaW r

lemma split_bonus (v : W) (A : Addr) (t : ℕ) (m : ℕ → ℕ) (r : ℕ) :
    (∑ e ∈ kids t m, bonus v e r * wt r (e::A)) =
    deltaW r / 2 * ∑ e ∈ kids t m, wt r (e::A) := by
  rw [sum_kids,sum_kids,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  cases h : bit v n <;> simp [bonus,h,wt_child] <;> ring

namespace Trace
variable {r : ℕ} (Z : Trace r)

def Paid (N : ℕ) (g : Addr → ℕ → ℚ) :=
  ∀ t < N, ∀ A, Z.z t = some A →
    ∀ e h, h ∈ Z.rows N (e::A) → g (e::A) h + bonus (Z.v t) e r * Z.bill h ≤ g A h

lemma child_lower (N : ℕ) (A : Addr) (E : Finset Edge) (f : ℕ → ℚ) (hf : ∀ h, 0 ≤ f h) :
    (∑ e ∈ E, ∑ h ∈ Z.rows N (e::A), f h) ≤ ∑ h ∈ Z.rows N A, f h := by
  rw [← Z.split_rows]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
  intro h hh
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hh
  obtain ⟨ht,hl,hv⟩ := Z.row.mp he
  exact Z.row.mpr ⟨ht,hl,Z.down hv⟩

lemma leaf_bill {A : Addr} {N t : ℕ} (ht : t < N) (hz : Z.z t = some A)
    (ha : A.length = rank r) :
    wt r A ≤ ∑ h ∈ Z.rows N A, Z.bill h := by
  have hh : t ∈ Z.rows N A := Z.row.mpr ⟨ht,by simp [tip,hz,ha],Z.self hz⟩
  have he : Z.bill t = wt r A := by simp [bill,tip,hz]
  rw [← he]
  exact single_le_sum (fun _ _ => mu_nn _) hh

lemma close {N : ℕ} {g : Addr → ℕ → ℚ} (hn : ∀ A h, 0 ≤ g A h)
    (hp : Z.Paid N g) (j : ℕ) {A : Addr} {t : ℕ}
    (hj : A.length+j = rank r) (ht : t < N) (hz : Z.z t = some A) :
    wt r A ≤ (∑ h ∈ Z.rows N A, Z.bill h) ∧
    deltaW r * j / 2 * wt r A ≤ ∑ h ∈ Z.rows N A, g A h := by
  induction j generalizing A t with
  | zero =>
    refine ⟨Z.leaf_bill ht hz hj,?_⟩
    simpa using sum_nonneg (s := Z.rows N A) (fun i _ => hn A i)
  | succ j ih =>
    let E := kids t (Z.m t A)
    have hm : 1 ≤ Z.mass t A := (Z.small hz).2.resolve_left (by omega)
    have tot : wt r A ≤ ∑ e ∈ E, wt r (e::A) := by
      unfold E
      rw [sum_wt,← Z.mass_eq]
      exact le_mul_of_one_le_right (mu_nn _) hm
    let c := deltaW r * j / 2
    have step : ∀ e ∈ E, wt r (e::A) ≤ (∑ h ∈ Z.rows N (e::A), Z.bill h) ∧
        c * wt r (e::A) + bonus (Z.v t) e r * wt r (e::A) ≤
          ∑ h ∈ Z.rows N (e::A), g A h := by
      rintro ⟨n,b,i⟩ he
      obtain ⟨_,hi⟩ := (in_kids ..).mp he
      have hnum : i < Z.num t A n b := by
        cases b
        · exact lt_of_lt_of_le hi (min_le_left _ _)
        · exact lt_of_lt_of_le hi (min_le_right _ _)
      obtain ⟨s,hs,hz'⟩ := Z.serial hnum
      obtain ⟨hQ,hM⟩ := ih (by simp; omega) (hs.trans ht) hz'
      refine ⟨hQ,?_⟩
      have hb : 0 ≤ bonus (Z.v t) (n,b,i) r := by
        unfold bonus
        split <;> [exact le_rfl;exact mu_nn _]
      refine le_trans (add_le_add hM (mul_le_mul_of_nonneg_left hQ hb)) ?_
      rw [mul_sum,← sum_add_distrib]
      exact sum_le_sum (hp t ht A hz _)
    refine ⟨tot.trans ((sum_le_sum fun e he => (step e he).1).trans
      (Z.child_lower N A E Z.bill (fun _ => mu_nn _))),?_⟩
    have h := (sum_le_sum fun e he => (step e he).2).trans (Z.child_lower N A E (g A) (hn A))
    rw [sum_add_distrib,← mul_sum,split_bonus,← add_mul] at h
    have hc : c + deltaW r / 2 = deltaW r * ((j+1:ℕ):ℚ) / 2 := by unfold c; push_cast; ring
    rw [hc] at h
    exact (mul_le_mul_of_nonneg_left tot (div_nonneg
      (mul_nonneg (show 0 ≤ deltaW r from mu_nn _) (by positivity)) (by norm_num))).trans h

lemma no_root {N : ℕ} {g : Addr → ℕ → ℚ} (hn : ∀ A h, 0 ≤ g A h)
    (hp : Z.Paid N g) (cap : (∑ h ∈ Z.rows N [], g [] h) ≤ 4) {t : ℕ} (ht : t < N) :
    Z.z t ≠ some [] := by
  intro hz
  have hh := (Z.close hn hp (rank r) (by simp) ht hz).2.trans cap
  have he : deltaW r * (rank r : ℚ) / 2 * wt r [] = 8 := by
    rw [show wt r [] = 1 by simp [wt,expn],rank,Nat.cast_pow,Nat.cast_ofNat,pow_add,deltaW]
    linear_combination 8 * mu_inv (2*r)
  linarith

end Trace
end Probe
end

/-! ## Finite simulation and payments for older leaves -/

section
namespace Probe
variable {U : TM} (o : Obs U)

abbrev Row := Guess × ℕ
def old (T : Tape) (h : ℕ) := (T.getD h none).getD []
def pays (r : ℕ) (a v : W) (h : ℕ) (B : Addr) : Prop :=
  ∃ p ∈ codes a.length,
    p.length ≤ h+1 + expn r B + 2*r ∧
    (o.run a.length p).map (fun w => (w.length,w.take (h+1))) =
      some (ann (a.take (h+1)),front v (h+1))
instance (r : ℕ) (a v : W) (h : ℕ) (B : Addr) : Decidable (pays o r a v h B) := by
  unfold pays; infer_instance

def ready (r : ℕ) (T : Tape) (a v : W) : Prop :=
  (∀ z ∈ T, z ≠ some []) ∧ ∀ h ∈ List.range T.length,
    (old T h).length ≠ rank r ∨ pays o r a v h (old T h)
instance (r : ℕ) (T : Tape) (a v : W) : Decidable (ready o r T a v) := by
  unfold ready; infer_instance

def tick (i : Row) (T : Tape) (a : W) : Option Addr :=
  if ready o i.2 T a (sample o i.1 a) then
    some (terminal i.2 T (sample o i.1 a)) else none

def book (i : Row) (a : W) : ℕ → Tape
  | 0 => []
  | t+1 => book i a t ++ [tick o i (book i a t) (a.take (t+1))]

def logAt (i : Row) (a : W) := book o i a a.length
def tag (i : Row) (a : W) := (tick o i (book o i a (a.length-1)) a).getD []

lemma pold : Primrec₂ old :=
  Primrec₂.mk (Primrec.option_getD.comp ((Primrec.list_getD none).comp fst snd) (.const []))

section
variable {α : Type} [Primcodable α] {r : α → ℕ} {T : α → Tape} {h : α → ℕ}
    {a v : α → W} {B : α → Addr} {i : α → Row}

lemma ppays (hr : Primrec r) (ha : Primrec a) (hv : Primrec v) (hh : Primrec h) (hb : Primrec B) :
    PrimrecPred fun x => pays o (r x) (a x) (v x) (h x) (B x) := by
  have hs := Primrec.succ.comp hh
  have he := nat_add.comp (nat_add.comp hs (pexpn.comp hr hb)) (nat_mul.comp (.const 2) hr)
  have ht := (pann.comp (list_take.comp hs ha)).pair (pfront.comp hv hs)
  have hm : Primrec fun t : α × W =>
      (o.run (a t.1).length t.2).map (fun w => (w.length,w.take (h t.1+1))) :=
    Primrec.option_map (g := fun (t : α × W) (w : W) => (w.length,w.take (h t.1+1)))
      (o.pr.comp (list_length.comp (ha.comp fst)) snd)
      ((list_length.comp snd).pair (list_take.comp (hs.comp (fst.comp fst)) snd)).to₂
  unfold pays
  exact pex (pcodes.comp (list_length.comp ha))
    ((nat_le.comp (list_length.comp snd) (he.comp fst)).and
      (Primrec.eq.comp hm (Primrec.option_some.comp (ht.comp fst))))

lemma pready (hr : Primrec r) (ht : Primrec T) (ha : Primrec a) (hv : Primrec v) :
    PrimrecPred fun x => ready o (r x) (T x) (a x) (v x) := by
  have hb := pold.comp (ht.comp fst) snd
  unfold ready
  refine PrimrecPred.and (pall ht (Primrec.eq.comp snd (.const (some ([] : Addr)))).not)
    (pall (list_range.comp (list_length.comp ht)) ?_)
  exact (Primrec.eq.comp (list_length.comp hb) (prank.comp (hr.comp fst))).not.or
    (ppays o (hr.comp fst) (ha.comp fst) (hv.comp fst) snd hb)

lemma ptick (hi : Primrec i) (ht : Primrec T) (ha : Primrec a) :
    Primrec fun x => tick o (i x) (T x) (a x) := by
  have hv := (psample o).comp (fst.comp hi) ha
  exact Primrec.ite (pready o (snd.comp hi) ht ha hv)
    (Primrec.option_some.comp (pterminal (snd.comp hi) ht hv)) (.const none)

end

lemma pbook : Primrec₂ fun t : Row × W => book o t.1 t.2 := by
  refine precN (g := fun _ => []) (h := fun (x : Row × W) t T =>
    T ++ [tick o x.1 T (x.2.take (t+1))]) (.const []) ?_ (fun _ => rfl) (fun _ _ => rfl)
  exact Primrec.list_concat.comp (snd.comp snd)
    (ptick o (fst.comp fst) (snd.comp snd)
      (list_take.comp (Primrec.succ.comp (fst.comp snd)) (snd.comp fst)))

lemma plog : Primrec₂ (logAt o) := Primrec₂.mk ((pbook o).comp .id (list_length.comp snd))

lemma ptag : Primrec₂ (tag o) :=
  Primrec₂.mk (Primrec.option_getD.comp
    (ptick o fst ((pbook o).comp .id (nat_sub.comp (list_length.comp snd) (.const 1))) snd)
    (.const []))

variable (i : Row) (x : X)

lemma book_eq {n t : ℕ} (ht : t ≤ n) :
    book o i (prefixOf x n) t = logAt o i (prefixOf x t) := by
  unfold logAt
  rw [plen]
  suffices ∀ a b : W, a.take t = b.take t → book o i a t = book o i b t from
    this _ _ (by rw [ptake _ ht,ptake _ le_rfl])
  clear ht
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro a b h
    have hh := congrArg (List.take t) h
    simp only [List.take_take,Nat.min_eq_left t.le_succ] at hh
    rw [book,book,ih a b hh,h]

def stream : Trace i.2 where
  L t := logAt o i (prefixOf x t)
  v t := sample o i.1 (prefixOf x (t+1))
  z t := tick o i (logAt o i (prefixOf x t)) (prefixOf x (t+1))
  init := rfl
  next t := by
    change book o i _ _ = _
    rw [plen,book,book_eq o i x t.le_succ,ptake _ le_rfl]
  act t A he := by
    unfold tick at he
    split at he
    · rename_i h
      exact ⟨fun hm => h.1 _ hm rfl,(Option.some.inj he).symm⟩
    · contradiction

lemma tag_eq (h : ℕ) : tag o i (prefixOf x (h+1)) = (stream o i x).tip h := by
  rw [tag,plen,Nat.add_sub_cancel,book_eq o i x h.le_succ]
  rfl

namespace Trace
variable {r : ℕ} (Z : Trace r)
lemma old_eq {t h : ℕ} (ht : h < t) : old (Z.L t) h = Z.tip h := by
  unfold old tip
  suffices (Z.L t).getD h none = Z.z h by rw [this]
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Z.next]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h|rfl
    · rw [List.getD_append _ _ _ _ (by simpa),ih h]
    · rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp),Z.len]
      simp
end Trace

lemma payment {t h : ℕ} {A : Addr} (hz : (stream o i x).z t = some A)
    (ht : h < t) (hl : ((stream o i x).tip h).length = rank i.2) :
    pays o i.2 (prefixOf x (t+1)) ((stream o i x).v t) h ((stream o i x).tip h) := by
  let Z := stream o i x
  change tick o i (Z.L t) (prefixOf x (t+1)) = some A at hz
  unfold tick at hz
  split at hz
  · rename_i he
    have hh := he.2 h (by simp [ht])
    rw [Z.old_eq ht] at hh
    exact hh.resolve_left (not_not.mpr hl)
  · contradiction

end Probe
end

/-! ## Disjoint ticket charges and impossibility of closing the root -/

section
namespace Probe
open Finset

def matchesAt (A : Addr) (w : W) := ∀ e ∈ A, bit w e.1 = e.2.1
instance (A : Addr) (w : W) : Decidable (matchesAt A w) := by unfold matchesAt; infer_instance

lemma match_child {e : Edge} {A : Addr} {w : W} :
    matchesAt (e::A) w ↔ bit w e.1 = e.2.1 ∧ matchesAt A w := by
  simp [matchesAt]

namespace Trace
variable {r : ℕ} (Z : Trace r)

lemma obey {t : ℕ} {A : Addr} (h : Z.visit t A) {e : Edge} (he : e ∈ A) :
    e.1 ≤ t ∧ bit (Z.v t) e.1 = e.2.1 := by
  obtain ⟨a,b,ha⟩ := List.mem_iff_append.mp he
  obtain ⟨B,hb,u,hu⟩ := h
  have hv : Z.visit t (e::b) := ⟨B,hb,u++a,by rw [List.append_assoc,← ha,hu]⟩
  exact ⟨Z.pos_bound hv,(Z.info hv).2.1.symm⟩

lemma older {t N h : ℕ} {A : Addr} {e : Edge} (hz : Z.z t = some A)
    (hr : h ∈ Z.rows N (e::A)) : h < t := by
  have hv := (Z.row.mp hr).2.2
  refine lt_of_le_of_ne (Z.no_later hz (Z.down hv)) ?_
  rintro rfl
  obtain ⟨B,hb,hh⟩ := hv
  rw [← Option.some.inj (hz.symm.trans hb)] at hh
  have := hh.length_le
  simp at this

lemma credit {t h : ℕ} {A : Addr} {e : Edge} {w : W}
    (hz : Z.z t = some A) (hv : Z.visit h (e::A))
    (he : w.take (h+1) = front (Z.v t) (h+1)) :
    matchesAt A w ∧ bit w e.1 = bit (Z.v t) e.1 := by
  have eq (n : ℕ) (hn : n ≤ h) : bit w n = bit (Z.v t) n := by
    rw [← bit_take w (show n < h+1 by omega),he]
    exact pget _ (show n < h+1 by omega)
  exact ⟨fun i hi => (eq _ (Z.obey (Z.down hv) hi).1).trans (Z.obey (Z.self hz) hi).2,
    eq _ (Z.pos_bound hv)⟩

end Trace

variable (U : TM) (x : X)

def ticket (h : ℕ) (p : W) := (2:ℚ)^(h+1) * μ p.length
lemma ticket_nn (h : ℕ) (p : W) : 0 ≤ ticket h p := mul_nonneg (by positivity) (mu_nn _)

def valid (h : ℕ) (p : W) := (output U p).length = ann (prefixOf x (h+1))
instance (h : ℕ) (p : W) : Decidable (valid U x h p) := by unfold valid; infer_instance

def amount (A : Addr) (h : ℕ) (p : W) :=
  if valid U x h p ∧ matchesAt A (output U p) then ticket h p else 0

def gain (S : Finset W) (A : Addr) (h : ℕ) := ∑ p ∈ S, amount U x A h p

lemma gain_nn (S : Finset W) (A : Addr) (h : ℕ) : 0 ≤ gain U x S A h := by
  refine sum_nonneg fun p _ => ?_
  unfold amount
  split <;> [exact ticket_nn _ _;exact le_rfl]

lemma valid_depth {h : ℕ} {p : W} (hv : valid U x h p) :
    depth (output U p).length = h+1 := by
  unfold valid at hv
  rw [hv,ann_depth,plen]

lemma single_program (H : Finset ℕ) (A : Addr) (p : W) {s : ℕ} (hs : ∀ h ∈ H, h+1 ≤ s) :
    (∑ h ∈ H, amount U x A h p) ≤ toll (prefixOf x s) p (output U p) := by
  by_cases he : ∃ h ∈ H, valid U x h p
  · obtain ⟨h,hh,hv⟩ := he
    rw [sum_eq_single_of_mem h hh]
    · unfold toll
      rw [if_pos (show depth (output U p).length ≤ (prefixOf x s).length ∧
        ann ((prefixOf x s).take (depth (output U p).length)) = (output U p).length by
          rw [valid_depth U x hv,plen,ptake _ (hs h hh)]
          exact ⟨hs h hh,hv.symm⟩),valid_depth U x hv]
      unfold amount ticket
      split_ifs <;> linarith [mul_nonneg (show 0 ≤ (2:ℚ)^(h+1) by positivity) (mu_nn p.length)]
    · intro j _ hj
      apply if_neg
      intro ht
      exact hj (Nat.succ.inj ((valid_depth U x ht.1).symm.trans (valid_depth U x hv)))
  · rw [sum_eq_zero (fun i hi => show amount U x A i p = 0 from
      if_neg (fun hv => he ⟨i,hi,hv.1⟩))]
    exact toll_nn _ _ _

variable {U x} (o : Obs U)

lemma total_gain (hx : SoundPath o x) (H : Finset ℕ) (S : Finset W)
    (hS : ∀ p ∈ S, (U p).Dom) (A : Addr) : (∑ h ∈ H, gain U x S A h) ≤ 4 := by
  obtain ⟨s,hs,ht⟩ := ((goodSum o hx S hS).and (eventually_gt_atTop (H.sup id))).exists
  unfold gain
  rw [sum_comm]
  exact le_trans (sum_le_sum fun p _ => single_program U x H A p (s := s)
    (fun h hh => lt_of_le_of_lt (le_sup (f := id) hh) ht)) hs

lemma add_payment {S : Finset W} {A : Addr} {e : Edge} {h : ℕ} {p : W}
    (hp : p ∈ S) (hv : valid U x h p) (ha : matchesAt A (output U p)) :
    gain U x S (e::A) h + (if bit (output U p) e.1 = e.2.1 then 0 else ticket h p) ≤
    gain U x S A h := by
  have hd : ∀ q, 0 ≤ amount U x A h q - amount U x (e::A) h q := by
    intro q
    unfold amount
    rw [sub_nonneg]
    split
    · rename_i hh
      rw [if_pos ⟨hh.1,(match_child.mp hh.2).2⟩]
    · split <;> [exact ticket_nn _ _;exact le_rfl]
  rw [add_comm,← le_sub_iff_add_le,gain,gain,← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum (fun i _ => hd i) hp)
  simp [amount,hv,ha,match_child]
  split <;> simp

lemma enough {p : W} {h r : ℕ} {A : Addr}
    (hl : p.length ≤ h+1+expn r A+2*r) :
    deltaW r * wt r A ≤ ticket h p := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mu_anti hl)
    (show 0 ≤ (2:ℚ)^(h+1) by positivity))
  rw [mu_add,mu_add (h+1),deltaW,wt]
  linear_combination -(μ (2*r) * μ (expn r A)) * mu_inv (h+1)

lemma bill_paid (x : X) (i : Row) (N : ℕ) (S : Finset W)
    (hs : ∀ p : W, encode p < N → (U p).Dom → p ∈ S) :
    (stream o i x).Paid N (gain U x S) := by
  let Z := stream o i x
  intro t ht A hz e h hr
  have ho := Z.older hz hr
  have hw := payment o i x hz ho (Z.row.mp hr).2.1
  obtain ⟨p,hp,hl,he⟩ := hw
  obtain ⟨w,hw,hwe⟩ := Option.map_eq_some_iff.mp he
  have hu := o.sound hw
  have hm : p ∈ S := hs p (by
    have := in_codes.mp hp
    rw [plen] at this
    omega) hu.1
  have hn : valid U x h p := by
    unfold valid
    rw [out_eq hu,(Prod.mk.inj hwe).1,ptake _ (Nat.succ_le_succ ho.le)]
  have eq : (output U p).take (h+1) = front (Z.v t) (h+1) := by
    rw [out_eq hu]; exact (Prod.mk.inj hwe).2
  obtain ⟨ha,hb⟩ := Z.credit hz (Z.row.mp hr).2.2 eq
  refine le_trans (add_le_add_right ?_ _) (add_payment (e := e) hm hn ha)
  rw [hb,bonus]
  by_cases hq : e.2.1 = bit (Z.v t) e.1
  · rw [if_pos hq,if_pos hq.symm,zero_mul]
  · rw [if_neg hq,if_neg (Ne.symm hq)]
    exact enough hl

lemma never (hx : SoundPath o x) (i : Row) (s : ℕ) : (stream o i x).z s ≠ some [] := by
  classical
  let S := (codes (s+1)).toFinset.filter fun p => (U p).Dom
  have hp := bill_paid o x i (s+1) S (by intro p he hd; simp [S,he,hd])
  exact (stream o i x).no_root (gain_nn U x S) hp
    (total_gain o hx _ S (fun _ hp => (mem_filter.mp hp).2) []) s.lt_succ_self

end Probe
end

/-! ## A single request family for every rank parameter and progress on correct rows -/

section
namespace Probe
open Finset
variable {U : TM} (o : Obs U) (i : Guess)
abbrev Request := ℕ × W

def emit (a : Request) :=
  0 < a.2.length ∧ (tag o (i,a.1) a.2).length = rank a.1
instance (a : Request) : Decidable (emit o i a) := by unfold emit; infer_instance

def charge (a : Request) :=
  a.2.length + (a.1+2 + expn a.1 (tag o (i,a.1) a.2))

lemma pemit : PrimrecPred (emit o i) :=
  (nat_lt.comp (.const 0) (list_length.comp snd)).and
    (Primrec.eq.comp (list_length.comp ((ptag o).comp ((Primrec.const i).pair fst) snd))
      (prank.comp fst))

lemma pcharge : Primrec (charge o i) :=
  nat_add.comp (list_length.comp snd) (nat_add.comp (nat_add.comp fst (.const 2))
    (pexpn.comp fst ((ptag o).comp ((Primrec.const i).pair fst) snd)))

def requestCost (a : Request) :=
  μ (a.1+2) * wt a.1 (tag o (i,a.1) a.2)

def actual (x : X) (r h : ℕ) :=
  let Z := stream o (i,r) x
  if (Z.tip h).length = rank r then μ (r+2) * Z.bill h else 0

lemma actual_sum (x : X) (r d : ℕ) :
    (∑ h ∈ range d, actual o i x r h) ≤ μ r / 2 := by
  let Z := stream o (i,r) x
  have eq : Z.rows d [] = (range d).filter fun h => (Z.tip h).length = rank r := by
    ext h
    rw [Z.root_row,mem_filter,mem_range]
  have hb := mul_le_mul_of_nonneg_left (Z.budget d) (mu_nn (r+2))
  rw [eq,mul_sum,sum_filter] at hb
  refine le_trans hb ?_
  rw [show r+2 = r+1+1 from rfl,mu_succ,mu_succ]
  exact le_of_eq (by ring)

lemma path_cost (x : X) (S : Finset Request) (k d : ℕ)
    (he : ∀ a ∈ S, emit o i a)
    (hb : ∀ a ∈ S, a.1 < k ∧ a.2.length ≤ d)
    (hc : ∀ a ∈ S, prefixOf x a.2.length = a.2) :
    (∑ a ∈ S, requestCost o i a) ≤ 1 := by
  let f := fun a : Request => (a.1,a.2.length-1)
  have hi : Set.InjOn f S := by
    rintro ⟨r,a⟩ ha ⟨s,b⟩ hh h
    obtain ⟨e,l⟩ := Prod.mk.inj h
    have ea : prefixOf x a.length = a := hc _ ha
    have eb : prefixOf x b.length = b := hc _ hh
    have la : 0 < a.length := (he _ ha).1
    have lb : 0 < b.length := (he _ hh).1
    change a.length - 1 = b.length - 1 at l
    rw [show a.length = b.length by omega,eb] at ea
    exact Prod.ext e ea.symm
  have hi' : ∀ a ∈ S, f a ∈ range k ×ˢ range d := by
    intro a ha
    simp only [f,mem_product,mem_range]
    have := (he _ ha).1
    have := hb _ ha
    omega
  have cost : ∀ a ∈ S, requestCost o i a ≤ actual o i x (f a).1 (f a).2 := by
    intro a ha
    have h := tag_eq o (i,a.1) x (a.2.length-1)
    rw [Nat.sub_add_cancel (he _ ha).1,hc _ ha] at h
    have ht := (he _ ha).2
    rw [h] at ht
    simp only [f,actual,ht,if_true,Trace.bill,requestCost,h,le_refl]
  calc
    _ ≤ ∑ p ∈ range k ×ˢ range d, actual o i x p.1 p.2 := by
      refine weighted (g := fun p : ℕ × ℕ => actual o i x p.1 p.2) f hi hi' cost ?_
      intro p _
      unfold actual
      dsimp only
      split <;> [exact mul_nonneg (mu_nn _) (mu_nn _);exact le_rfl]
    _ ≤ ∑ r ∈ range k, μ r / 2 := by
      rw [sum_product]
      exact sum_le_sum fun r _ => actual_sum o i x r d
    _ ≤ 1 := by rw [← sum_div]; linarith [mu_geom k]

lemma uniform_budget (S : Finset Request) (he : ∀ a ∈ S, emit o i a) :
    (∑ a ∈ S, μ (charge o i a)) ≤ 1 := by
  let d := S.sup fun a => a.2.length
  let k := S.sup Prod.fst + 1
  have hb (a : Request) (ha : a ∈ S) : a.1 < k ∧ a.2.length ≤ d :=
    ⟨Nat.lt_succ_of_le (le_sup (f := Prod.fst) ha),le_sup (f := fun b => b.2.length) ha⟩
  calc
    _ = ∑ a ∈ S, ∑ v ∈ level d,
        if v.take a.2.length = a.2 then μ d * requestCost o i a else 0 := by
      refine sum_congr rfl fun a ha => ?_
      rw [cyl _ (hb _ ha).2,charge,mu_add,mu_add,requestCost,wt]
    _ ≤ ∑ _ ∈ level d, μ d := by
      rw [sum_comm]
      refine sum_le_sum fun v hv => ?_
      rw [← sum_filter,← mul_sum]
      have hc := path_cost o i (bit v) (S.filter (fun a => v.take a.2.length = a.2)) k d
        (fun a ha => he _ (mem_filter.mp ha).1)
        (fun a ha => hb _ (mem_filter.mp ha).1) (by
          intro a ha
          have h : a.2.length ≤ v.length := by rw [(level_mem _ _).mp hv]; exact (hb a (mem_filter.mp ha).1).2
          simpa using (ptake (bit v) h).symm.trans
            (by rw [prefix_bit]; exact (mem_filter.mp ha).2))
      exact mul_le_of_le_one_right (mu_nn _) hc
    _ = 1 := sum_mu _

lemma transfer (u : IsUniversalPrefixFree U) (x : X) {z : X}
    (hz : KLe U z (stretch x)) :
    ∃ r, ∀ h, let Z := stream o (i,r) x
      (Z.tip h).length = rank r →
      K U (prefixOf z (ann (prefixOf x (h+1)))) ≤ h+1 + expn r (Z.tip h) + 2*r := by
  obtain ⟨c,hc⟩ := hz
  obtain ⟨a,ha⟩ := compiler u (pemit o i) (pcharge o i)
    (pannounce.comp (pann.comp snd)) (uniform_budget o i)
  let r := a+c+2
  refine ⟨r,fun h hh => ?_⟩
  have he : emit o i (r,prefixOf x (h+1)) := by
    simp only [emit,plen,tag_eq]
    exact ⟨by omega,hh⟩
  have ht := ha _ he
  dsimp only [charge] at ht
  rw [announced,plen,tag_eq] at ht
  refine le_trans (hc _) ?_
  dsimp only
  omega

lemma active (u : IsUniversalPrefixFree U) {x : X} (hx : SoundPath o x) {z : X}
    (hz : KLe U z (stretch x)) (hc : Conv (fun s => bit (sample o i (prefixOf x s))) z) :
    ∃ r, ∃ᶠ t in atTop, (stream o (i,r) x).visit t [] := by
  obtain ⟨r,hr⟩ := transfer o i u x hz
  let Z := stream o (i,r) x
  refine ⟨r,?_⟩
  have paid (h : ℕ) (hl : (Z.tip h).length = rank r) :
      ∀ᶠ t in atTop, pays o r (prefixOf x (t+1)) (Z.v t) h (Z.tip h) := by
    let n := ann (prefixOf x (h+1))
    obtain ⟨p,hp,he⟩ := shortest u (prefixOf z n)
    have h₁ : h+1 ≤ n := by simpa [n] using ann_big (prefixOf x (h+1))
    have hg : Tendsto (fun t : ℕ => t+1) atTop atTop := tendsto_atTop_mono (fun t => t.le_succ) tendsto_id
    filter_upwards [hg.eventually (o.seen hp),hg.eventually (hc.pref (h+1)),
      eventually_ge_atTop h,eventually_ge_atTop (encode p)] with t ht hs hth htp
    refine ⟨p,by simp;omega,he.trans_le (hr h hl),?_⟩
    change front (Z.v t) (h+1) = _ at hs
    rw [plen,ht,Option.map_some,plen,ptake _ h₁,hs,ptake _ (Nat.succ_le_succ hth)]
  by_contra hn
  obtain ⟨d,hd⟩ := eventually_atTop.mp (not_frequently.mp hn)
  have hnone (s : ℕ) (hs : d ≤ s) : Z.z s = none := by
    cases h : Z.z s with
    | none => rfl
    | some A => exact (hd s hs ⟨A,h,A,by simp⟩).elim
  have all : ∀ᶠ t in atTop, ∀ h < d, (Z.tip h).length = rank r →
      pays o r (prefixOf x (t+1)) (Z.v t) h (Z.tip h) := by
    apply nearLt
    intro h _
    by_cases h' : (Z.tip h).length = rank r
    · exact (paid h h').mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hh => (h' hh).elim
  obtain ⟨t,ht,ht'⟩ := (all.and (eventually_ge_atTop d)).exists
  have hready : ready o r (Z.L t) (prefixOf x (t+1)) (Z.v t) := by
    constructor
    · rintro v hv rfl
      obtain ⟨s,_,he⟩ := Z.past.mp hv
      exact never o hx _ _ he
    · intro h hh
      rw [List.mem_range,Z.len] at hh
      rw [Z.old_eq hh]
      by_cases hl : h < d
      · exact or_iff_not_imp_left.mpr fun hh' => ht h hl (not_not.mp hh')
      · left
        rw [Trace.tip,hnone h (le_of_not_gt hl)]
        exact ne_of_lt (show 0 < rank r by unfold rank; positivity)
  have hno := hnone t ht'
  change tick o (i,r) (Z.L t) (prefixOf x (t+1)) = none at hno
  change ready o (i,r).2 (Z.L t) (prefixOf x (t+1)) (sample o (i,r).1 (prefixOf x (t+1))) at hready
  rw [tick,if_pos hready] at hno
  contradiction

end Probe
end

/-! ## The deepest recurrent address gives a uniformly approximable cover -/

section
open Finset

abbrev Family := ℕ → X
abbrev Approx := ℕ → ℕ → X
def Uniform (Y : Family) (F : Approx) :=
  (Primrec fun t : ℕ × ℕ × ℕ => F t.1 t.2.1 t.2.2) ∧ ∀ e, Conv (F e) (Y e)

def Covers (U : TM) (x : X) (Y : Family) :=
  ∀ z, KLe U z x → ∀ d, ∃ e ≥ d, Y e = z

namespace Probe

def cap (r n : ℕ) : ℕ := 2^(D r+n)

namespace Trace
variable {r : ℕ} (Z : Trace r)

lemma attained (A : Addr) (n : ℕ) (b : Bool) :
    ∃ t, ∀ s, Z.num s A n b ≤ Z.num t A n b := by
  classical
  let P := fun k => ∃ t, Z.num t A n b = k
  have h : P (Nat.findGreatest P (cap r n)) :=
    Nat.findGreatest_spec (Z.count_le 0 A n b) ⟨0,rfl⟩
  obtain ⟨t,ht⟩ := h
  exact ⟨t,fun s => by rw [ht]; exact Nat.le_findGreatest (Z.count_le s A n b) ⟨s,rfl⟩⟩

def top (A : Addr) (n : ℕ) (b : Bool) :=
  Z.num (Z.attained A n b).choose A n b

lemma le_top (A : Addr) (n s : ℕ) (b : Bool) :
    Z.num s A n b ≤ Z.top A n b := (Z.attained A n b).choose_spec s

lemma stabilizes (A : Addr) (n : ℕ) (b : Bool) : ∀ᶠ t in atTop, Z.num t A n b = Z.top A n b := by
  filter_upwards [eventually_ge_atTop (Z.attained A n b).choose] with t ht
  exact le_antisymm (Z.le_top _ _ _ _) (Z.rising A n b ht)

def winner (A : Addr) (n : ℕ) : Bool := decide (Z.top A n false < Z.top A n true)

lemma deepest (h : ∃ᶠ t in atTop, Z.visit t []) :
    ∃ A, (∃ᶠ t in atTop, Z.visit t A) ∧ ∀ e, ∀ᶠ t in atTop, ¬ Z.visit t (e::A) := by
  classical
  let P := fun j => ∃ A : Addr, A.length = j ∧ ∃ᶠ t in atTop, Z.visit t A
  have hp : P (Nat.findGreatest P (rank r)) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨[],rfl,h⟩
  obtain ⟨A,ha,hf⟩ := hp
  refine ⟨A,hf,fun e => not_frequently.mp ?_⟩
  intro hh
  obtain ⟨t,ht⟩ := hh.exists
  exact Nat.findGreatest_is_greatest (P := P) (by simp [ha]) (Z.below ht)
    ⟨e::A,rfl,hh⟩

lemma majority {z : X} (h : ∃ᶠ t in atTop, Z.visit t []) (hc : Conv (fun t => bit (Z.v t)) z) :
    ∃ A, Z.winner A = z := by
  obtain ⟨A,hf,hd⟩ := Z.deepest h
  have hn (t : ℕ) : Z.z t ≠ some A := by
    intro hz
    obtain ⟨s,hs,hv⟩ := frequently_atTop'.mp hf t
    exact (not_lt_of_ge (Z.no_later hz hv)) hs
  refine ⟨A,?_⟩
  funext n
  have eh := nearAll (p := fun e t => ¬ Z.visit t (e::A))
    (kids (n+1) (cap r)) (fun e _ => hd e)
  obtain ⟨t,hv,he,ht,h₀,h₁⟩ := (hf.and_eventually (eh.and
    ((hc n).and ((Z.stabilizes A n false).and (Z.stabilizes A n true))))).exists
  obtain ⟨⟨j,b,i⟩,hj⟩ := Z.branch hv (hn t)
  have hl : n < j := by
    by_contra! hle
    exact he _ ((in_kids ..).mpr ⟨by omega,Z.serial_lt hj⟩) hj
  have hs := (Z.info hj).2.2.2.2 n hl
  unfold winner
  change bit (Z.v t) n = z n at ht
  rw [ht] at hs
  cases h : z n <;> simp only [h,Bool.not_false,Bool.not_true,h₀,h₁] at hs
  · exact decide_eq_false (not_lt_of_ge hs.le)
  · exact decide_eq_true hs

end Trace

abbrev Index := Row × Addr
abbrev Query := Index × ℕ × Bool × ℕ

variable {U : TM} (o : Obs U)

def event (j : ℕ) (a : W) : Bool :=
  let q := readCode Query j
  decide (q.2.2.2 ≤ cnt (logAt o q.1.1 a) q.1.2 q.2.1 q.2.2.1)

lemma pevent : Primrec₂ (event o) := by
  have q : Primrec fun t : ℕ × W => readCode Query t.1 := pread.comp fst
  have i := fst.comp q
  have k := snd.comp q
  exact Primrec₂.mk (nat_le.comp (snd.comp (snd.comp k)) (pcnt
    ((plog o).comp (fst.comp i) snd) (snd.comp i) (fst.comp k)
    (fst.comp (snd.comp k)))).decide

def estimate (F : ℕ → X) (s : ℕ) (a : Index) (n : ℕ) (b : Bool) :=
  Nat.findGreatest (fun j => F s (encode ((a,n,b,j) : Query)) = true) (cap a.1.2 n)

lemma pestimate {α : Type} [Primcodable α] {F : ℕ → X} {s n : α → ℕ} {a : α → Index}
    (hf : Primrec₂ F) (hs : Primrec s) (ha : Primrec a) (hn : Primrec n) (b : Bool) :
    Primrec fun x => estimate F (s x) (a x) (n x) b := by
  let p := fun x j => F (s x) (encode ((a x,n x,b,j) : Query)) = true
  have pp : PrimrecPred fun t : α × ℕ => p t.1 t.2 :=
    Primrec.eq.comp (hf.comp (hs.comp fst)
      (Primrec.encode.comp ((ha.comp fst).pair
        ((hn.comp fst).pair ((Primrec.const b).pair snd))))) (.const true)
  exact Primrec.nat_findGreatest (p := p) (ppow.comp (.const 2)
    (nat_add.comp (pD.comp (snd.comp (fst.comp ha))) hn)) pp.primrecRel

variable {F : ℕ → X} {x : X}

lemma estimate_eq (hf : Coupled.Answered (event o) x F) (a : Index) (n : ℕ) (b : Bool) :
    ∀ᶠ s in atTop, estimate F s a n b = (stream o a.1 x).top a.2 n b := by
  let Z := stream o a.1 x
  let m := Z.top a.2 n b
  have hh : m ≤ cap a.1.2 n := Z.count_le _ _ _ _
  have he (j : ℕ) : ∀ᶠ s in atTop, F s (encode ((a,n,b,j) : Query)) = true ↔ j ≤ m := by
    filter_upwards [hf (encode ((a,n,b,j) : Query))] with s hs
    rw [hs]
    simp only [event,read_enc,decide_eq_true_eq]
    exact ⟨fun ⟨t,ht⟩ => ht.trans (Z.le_top a.2 n t b),
      fun h => ⟨(Z.attained a.2 n b).choose,h⟩⟩
  filter_upwards [nearLt (p := fun j s => F s (encode ((a,n,b,j) : Query)) = true ↔ j ≤ m)
    (cap a.1.2 n+1) (fun j _ => he j)] with s hs
  let p := fun j => F s (encode ((a,n,b,j) : Query)) = true
  have hm : p m := (hs m (by omega)).mpr le_rfl
  exact le_antisymm ((hs _ (Nat.lt_succ_of_le (Nat.findGreatest_le (P := p) _))).mp
    (Nat.findGreatest_spec (P := p) hh hm)) (Nat.le_findGreatest (P := p) hh hm)

def idx (e : ℕ) := readCode Index e.unpair.1
def family (x : X) : Family := fun e => (stream o (idx e).1 x).winner (idx e).2
def approx (F : ℕ → X) : Approx := fun e s n =>
  decide (estimate F s (idx e) n false < estimate F s (idx e) n true)

lemma uniform (p : Primrec₂ F) (h : Coupled.Answered (event o) x F) :
    Uniform (family o x) (approx F) := by
  have pi : Primrec idx := pread.comp (fst.comp Primrec.unpair)
  refine ⟨?_,fun e n => ?_⟩
  · exact (nat_lt.comp
      (pestimate p (fst.comp snd) (pi.comp fst) (snd.comp snd) false)
      (pestimate p (fst.comp snd) (pi.comp fst) (snd.comp snd) true)).decide
  · filter_upwards [estimate_eq o h (idx e) n false,estimate_eq o h (idx e) n true] with s h₀ h₁
    simp only [approx,family,Trace.winner,h₀,h₁]

lemma idx_pair (a : Index) (d : ℕ) : idx (Nat.pair (encode a) d) = a := by
  rw [idx,Nat.unpair_pair,read_enc]

lemma covers (u : IsUniversalPrefixFree U) (hx : SoundPath o x) :
    Covers U (stretch x) (family o x) := by
  intro z hz d
  obtain ⟨i,hi⟩ := good_sample o u hz
  obtain ⟨r,hr⟩ := active o i u hx hz hi
  have hc : Conv (fun t => bit ((stream o (i,r) x).v t)) z := fun n =>
    (tendsto_atTop_mono (fun t : ℕ => t.le_succ) tendsto_id).eventually (hi n)
  obtain ⟨A,hA⟩ := (stream o (i,r) x).majority hr hc
  let a : Index := ((i,r),A)
  refine ⟨Nat.pair (encode a) d,Nat.right_le_pair _ _,?_⟩
  rw [family,idx_pair]
  exact hA

end Probe

lemma cover {U : TM} (u : IsUniversalPrefixFree U) (o : Obs U) :
    ∃ x Y F, IsDelta2 x ∧ ¬ IsKTrivial U x ∧ Uniform Y F ∧ Covers U x Y := by
  obtain ⟨x,F,dx,hx,p,h⟩ := Coupled.chooseOracle o (Probe.event o) u (Probe.pevent o)
  exact ⟨stretch x,Probe.family o x,Probe.approx F,stretched dx,
    nontriv u x (incompressible o u hx),Probe.uniform o p h,Probe.covers o u hx⟩
end

/-! ## Choosing extensions of large excess -/

section
open Finset
namespace Avoid
variable {U : TM}

def fits (w v : W) := w = v.take w.length ∧ w.length < v.length
instance (w v : W) : Decidable (fits w v) := by unfold fits; infer_instance

def rich (U : TM) (e : ℕ) (v : W) := K U (zero v.length) + e < K U v
instance (e : ℕ) (v : W) : Decidable (rich U e v) := by unfold rich; infer_instance

lemma plentiful (u : IsUniversalPrefixFree U) (w : W) (e : ℕ) :
    ∃ v, fits w v ∧ rich U e v := by
  classical
  obtain ⟨a,ha⟩ := unary u (pzero.comp (nat_mul.comp (.const 2) .id))
  let m := w.length+a+e+1
  let d := 2*m-w.length
  have he : w.length+d = 2*m := by unfold d m; omega
  have hd : m+a+e < d := by unfold d m; omega
  have hs : K U (zero (2*m)) ≤ m+a := ha m
  by_contra! hn
  choose code prog len using shortest u
  let f := fun v : W => code (w++v)
  have hf : Function.Injective f := by
    intro x y hxy
    have hh : w++x = w++y := Part.mem_unique (prog _)
      (show w++y ∈ U (code (w++x)) from by rw [show code (w++x) = code (w++y) from hxy]; exact prog _)
    exact List.append_cancel_left hh
  have hc : ∀ v ∈ level d, (f v).length ≤ m+a+e := by
    intro v hv
    have hl : (w++v).length = 2*m := by rw [List.length_append,(level_mem _ _).mp hv,he]
    have ht : fits w (w++v) := ⟨by simp,by rw [hl]; omega⟩
    have hb := hn (w++v) ht
    unfold rich at hb
    rw [hl] at hb
    unfold f
    rw [len]
    omega
  have hi := kraft u ((level d).image f) (by
    intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    exact (prog (w++v)).1)
  rw [sum_image hf.injOn] at hi
  have hl : (2:ℚ)^d * μ (m+a+e) ≤ 1 := by
    have := le_trans (sum_le_sum (fun v hv => mu_anti (hc v hv))) hi
    simpa using this
  have hp := mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (show (1:ℚ) < 2 by norm_num) hd) (mu_pos (m+a+e))
  linarith [mu_inv (m+a+e)]

variable (o : Obs U)
def chooseP (s e : ℕ) (w : W) (i : ℕ) :=
  let v := readCode W i
  fits w v ∧ ks o s (zero v.length) + e < ks o s v
instance (s e : ℕ) (w : W) (i : ℕ) : Decidable (chooseP o s e w i) := by
  unfold chooseP
  infer_instance

def escape (s e : ℕ) (w : W) :=
  let v := readCode W (first s (chooseP o s e w))
  if fits w v then v else w++[false]

lemma pfits {α : Type} [Primcodable α] {w v : α → W} (hw : Primrec w) (hv : Primrec v) :
    PrimrecPred fun a => fits (w a) (v a) :=
  (Primrec.eq.comp hw (list_take.comp (list_length.comp hw) hv)).and
    (nat_lt.comp (list_length.comp hw) (list_length.comp hv))

lemma pescape {α : Type} [Primcodable α] {s e : α → ℕ} {w : α → W}
    (hs : Primrec s) (he : Primrec e) (hw : Primrec w) :
    Primrec fun a => escape o (s a) (e a) (w a) := by
  have hv : Primrec fun a => readCode W (first (s a) (chooseP o (s a) (e a) (w a))) := by
    have h := (pread (α := W)).comp (snd (α := α) (β := ℕ))
    exact pread.comp (pfirst (p := fun a => chooseP o (s a) (e a) (w a)) hs
      ((pfits (hw.comp fst) h).and (nat_lt.comp
        (nat_add.comp ((pks o).comp (hs.comp fst) (pzero.comp (list_length.comp h))) (he.comp fst))
        ((pks o).comp (hs.comp fst) h))))
  exact Primrec.ite (pfits hw hv) hv (Primrec.list_append.comp hw (.const [false]))

lemma escape_fits (s e : ℕ) (w : W) : fits w (escape o s e w) := by
  unfold escape
  dsimp only
  split
  · assumption
  · simp [fits]

lemma escaping (u : IsUniversalPrefixFree U) (w : W) (e : ℕ) :
    ∃ v, fits w v ∧ rich U e v ∧ ∀ᶠ s in atTop, escape o s e w = v := by
  let P := fun i => fits w (readCode W i) ∧ rich U e (readCode W i)
  have h : ∃ i, P i := by
    obtain ⟨v,hv⟩ := plentiful u w e
    exact ⟨encode v,by simpa [P]⟩
  have hlim : ∀ i, ∀ᶠ s in atTop, chooseP o s e w i ↔ P i := by
    intro i
    filter_upwards [ks_lim o u (readCode W i),ks_lim o u (zero (readCode W i).length)]
      with s hs ht
    simp only [chooseP,hs,ht,P,rich]
  have he := Nat.find_spec h
  refine ⟨_,he.1,he.2,?_⟩
  filter_upwards [first_stable (q := fun s => chooseP o s e w) h hlim] with s hs
  simp only [escape,hs,he.1,if_true]

end Avoid
end

/-! ## Avoidance tables indexed by the level and incoming word -/

section
namespace Avoid
abbrev Key := ℕ × W
abbrev History := List (List Key × W)
abbrev Effective (F : Approx) := Primrec fun t : ℕ × ℕ × ℕ => F t.1 t.2.1 t.2.2

def entries (H : History) (k : Key) :=
  (H.filter fun row => decide (k ∈ row.1)).map Prod.snd

def dep (H : History) (k : Key) (j : ℕ) :=
  front ((entries H k).getD j []) (k.2.length+j)

variable {U : TM} (o : Obs U) (F : Approx)

def alarm (s : ℕ) (e : ℕ) (v : W) :=
  ks o s v + e < ks o s (prefixOf (F e s) v.length)
instance (s e : ℕ) (v : W) : Decidable (alarm o F s e v) := by unfold alarm; infer_instance

def choice (s : ℕ) (H : History) (k : Key) :=
  first (entries H k).length (fun j => alarm o F s k.1 (dep H k j))

def mark (s : ℕ) (H : History) (k : Key) :=
  (entries H k).length ≤ choice o F s H k
instance (s : ℕ) (H : History) (k : Key) : Decidable (mark o F s H k) := by
  unfold mark; infer_instance

def stem (s : ℕ) (H : History) (k : Key) :=
  if mark o F s H k then k.2 else dep H k (choice o F s H k)
def line (s : ℕ) (H : History) : ℕ → W
  | 0 => []
  | e+1 => escape o s e (stem o F s H (e,line s H e))

def marked (s : ℕ) (H : History) :=
  ((List.range s).map (fun e => (e,line o F s H e))).filter
    fun k => decide (mark o F s H k)

def record (s : ℕ) (H : History) : List Key × W := (marked o F s H,line o F s H s)
def hist : ℕ → History
  | 0 => []
  | s+1 => hist s ++ [record o F s (hist s)]

section
variable {α : Type} [Primcodable α] {s e j : α → ℕ} {H : α → History}
    {k : α → Key} {v : α → W}

lemma pentries : Primrec₂ entries := by
  have pm : PrimrecPred fun t : (History × Key) × (List Key × W) => t.1.2 ∈ t.2.1 := by
    refine (pex (p := fun (t : (History × Key) × (List Key × W)) a => t.1.2 = a)
      (fst.comp snd) (Primrec.eq.comp (snd.comp (fst.comp fst)) snd)).of_eq ?_
    simp
  exact Primrec₂.mk (list_map (g := fun (_ : History × Key) (row : List Key × W) => row.2)
    (pfilter (p := fun (t : History × Key) (row : List Key × W) => decide (t.2 ∈ row.1))
      fst pm.decide.to₂) (snd.comp snd).to₂)

lemma pdep (hH : Primrec H) (hk : Primrec k) (hj : Primrec j) :
    Primrec fun x => dep (H x) (k x) (j x) :=
  pfront.comp ((Primrec.list_getD []).comp (pentries.comp hH hk) hj)
    (nat_add.comp (list_length.comp (snd.comp hk)) hj)

variable {F}
lemma palarm (p : Effective F) (hs : Primrec s) (he : Primrec e) (hv : Primrec v) :
    PrimrecPred fun x => alarm o F (s x) (e x) (v x) := by
  have ht : Primrec fun x => prefixOf (F (e x) (s x)) (v x).length :=
    list_map (g := fun x => F (e x) (s x)) (list_range.comp (list_length.comp hv))
      (Primrec.comp p ((he.comp fst).pair ((hs.comp fst).pair snd))).to₂
  exact nat_lt.comp (nat_add.comp ((pks o).comp hs hv) he) ((pks o).comp hs ht)

lemma pchoice (p : Effective F) (hs : Primrec s) (hH : Primrec H) (hk : Primrec k) :
    Primrec fun x => choice o F (s x) (H x) (k x) :=
  pfirst (p := fun x j => alarm o F (s x) (k x).1 (dep (H x) (k x) j))
    (list_length.comp (pentries.comp hH hk))
    (palarm o p (hs.comp fst) (fst.comp (hk.comp fst)) (pdep (hH.comp fst) (hk.comp fst) snd))

lemma pmark (p : Effective F) (hs : Primrec s) (hH : Primrec H) (hk : Primrec k) :
    PrimrecPred fun x => mark o F (s x) (H x) (k x) :=
  nat_le.comp (list_length.comp (pentries.comp hH hk)) (pchoice o p hs hH hk)

lemma pstem (p : Effective F) (hs : Primrec s) (hH : Primrec H) (hk : Primrec k) :
    Primrec fun x => stem o F (s x) (H x) (k x) :=
  Primrec.ite (pmark o p hs hH hk) (snd.comp hk) (pdep hH hk (pchoice o p hs hH hk))

lemma pline (p : Effective F) :
    Primrec₂ fun t : ℕ × History => line o F t.1 t.2 := by
  refine precN (g := fun _ => []) (h := fun (t : ℕ × History) e w =>
    escape o t.1 e (stem o F t.1 t.2 (e,w))) (.const _) ?_ (fun _ => rfl) (fun _ _ => rfl)
  exact pescape o (fst.comp fst) (fst.comp snd) (pstem o p (fst.comp fst) (snd.comp fst) snd)

lemma precord (p : Effective F) : Primrec₂ (record o F) := by
  have hm : Primrec fun t : ℕ × History => marked o F t.1 t.2 := by
    refine pfilter (p := fun (t : ℕ × History) k => decide (mark o F t.1 t.2 k))
      (list_map (g := fun (t : ℕ × History) e => (e,line o F t.1 t.2 e))
        (list_range.comp fst) (snd.pair ((pline o p).comp fst snd)).to₂) ?_
    exact (pmark o p (fst.comp fst) (snd.comp fst) snd).decide.to₂
  exact Primrec₂.mk (hm.pair ((pline o p).comp .id fst))

lemma phist (p : Effective F) : Primrec (hist o F) := by
  have h : Primrec₂ fun (_ : Unit) s => hist o F s := by
    refine precN (g := fun _ => []) (h := fun _ s H => H ++ [record o F s H])
      (.const _) ?_ (fun _ => rfl) (fun _ _ => rfl)
    exact Primrec.list_concat.comp (snd.comp snd) ((precord o p).comp (fst.comp snd) (snd.comp snd))
  exact h.comp (.const ()) .id

end

def arrival (s e : ℕ) := line o F s (hist o F s) e
def finalWord (s : ℕ) := arrival o F s s
def table (k : Key) (s : ℕ) := entries (hist o F s) k
def item (k : Key) (s j : ℕ) := dep (hist o F s) k j
def here (k : Key) (s : ℕ) := k.1 < s ∧ arrival o F s k.1 = k.2
def deposit (k : Key) (s : ℕ) := here o F k s ∧ mark o F s (hist o F s) k

instance (k : Key) (s : ℕ) : Decidable (deposit o F k s) := by
  unfold deposit here; infer_instance

lemma pfinal (p : Effective F) : Primrec fun s => finalWord o F s :=
  (pline o p).comp (Primrec.id.pair (phist o p)) .id

lemma table_next (k : Key) (s : ℕ) :
    table o F k (s+1) = table o F k s ++
      (if deposit o F k s then [finalWord o F s] else []) := by
  have he : k ∈ marked o F s (hist o F s) ↔ deposit o F k s := by
    rcases k with ⟨e,w⟩
    simp [marked,deposit,here,arrival]
  unfold table entries
  rw [hist,List.filter_append,List.map_append]
  unfold record
  by_cases h : deposit o F k s <;> simp [he,h,finalWord,arrival]

lemma table_init (k : Key) : table o F k 0 = [] := rfl

lemma entry_step (k : Key) {s : ℕ} (h : here o F k s) :
    arrival o F s (k.1+1) = escape o s k.1 (stem o F s (hist o F s) k) := by
  change line o F s _ _ = _
  rw [line,show line o F s (hist o F s) k.1 = k.2 from h.2]

lemma no_alarm (k : Key) (s : ℕ) :
    mark o F s (hist o F s) k ↔
    ∀ j < (table o F k s).length, ¬ alarm o F s k.1 (item o F k s j) := by
  constructor
  · intro hm j hj ha
    exact not_lt_of_ge hm (first_lt hj (p := fun j => alarm o F s k.1 (item o F k s j)) ha)
  · intro h
    by_contra hn
    have hl := lt_of_not_ge hn
    exact h _ hl (first_spec hl).1

end Avoid
end

/-! ## Persistence of entries, stem extension and computable recovery -/

section
namespace Avoid

lemma pre_front {u w : W} {n : ℕ} (h : u <+: w) (hn : u.length ≤ n) :
    u <+: front w n := by
  rw [List.prefix_iff_eq_take,front,ptake _ hn]
  have he : u.length ≤ w.length := h.length_le
  have hh := (ptake (bit w) he).symm
  rw [prefix_bit] at hh
  exact (List.prefix_iff_eq_take.mp h).trans hh.symm

lemma pre_pad {u w : W} (h : u <+: w) : prefixOf (bit w) u.length = u := by
  have hh := (ptake (bit w) h.length_le).symm
  rw [prefix_bit] at hh
  exact hh.trans (List.prefix_iff_eq_take.mp h).symm

lemma pre_prefix {u : W} {x : X} (h : prefixOf x u.length = u) {n : ℕ}
    (hn : u.length ≤ n) : u <+: prefixOf x n := by
  rw [List.prefix_iff_eq_take,ptake _ hn,h]

variable {U : TM} (o : Obs U) (F : Approx)
variable {k : Key} {s t j : ℕ}

lemma table_pre (h : s ≤ t) : table o F k s <+: table o F k t := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ t _ ih => rw [table_next]; exact ih.trans ⟨_,rfl⟩

lemma tlen (k : Key) : Monotone fun s => (table o F k s).length :=
  fun _ _ h => (table_pre o F h).length_le

lemma item_eq (h : s ≤ t) (hj : j < (table o F k s).length) :
    item o F k t j = item o F k s j := by
  obtain ⟨v,hv⟩ := table_pre (k := k) o F h
  change front ((table o F k t).getD j []) _ = front ((table o F k s).getD j []) _
  rw [← hv,List.getD_append _ _ _ _ hj]

lemma item_len (k : Key) (s j : ℕ) : (item o F k s j).length = k.2.length+j := plen _ _

lemma origin (hj : j < (table o F k s).length) :
    ∃ t < s, deposit o F k t ∧ (table o F k t).length = j ∧
      item o F k s j = front (finalWord o F t) (k.2.length+j) := by
  induction s with
  | zero => simp [table_init] at hj
  | succ s ih =>
    by_cases h : j < (table o F k s).length
    · obtain ⟨t,ht,hd,he,hi⟩ := ih h
      exact ⟨t,by omega,hd,he,(item_eq o F s.le_succ h).trans hi⟩
    rw [table_next,List.length_append] at hj
    split at hj
    · rename_i hd
      simp only [List.length_singleton] at hj
      have he : (table o F k s).length = j := by omega
      refine ⟨s,by omega,hd,he,?_⟩
      change front ((table o F k (s+1)).getD j []) _ = _
      rw [table_next,if_pos hd,List.getD_eq_getElem?_getD,List.getElem?_append_right he.le,he]
      simp
    · simp at hj
      exact (h hj).elim

lemma line_inc (s : ℕ) : ∀ e d : ℕ, e ≤ d → arrival o F s e <+: arrival o F s d := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have step (e : ℕ) : arrival o F s e <+: arrival o F s (e+1) := by
      let k : Key := (e,arrival o F s e)
      let v := stem o F s (hist o F s) k
      have he : arrival o F s (e+1) = escape o s e v := by rw [arrival,line]; rfl
      rw [he]
      refine List.IsPrefix.trans (l₂ := v) ?_ (List.prefix_iff_eq_take.mpr (escape_fits o s e v).1)
      change k.2 <+: stem o F s (hist o F s) k
      rw [stem]
      split
      · exact ⟨[],by simp⟩
      · rename_i hn
        have hj : choice o F s (hist o F s) k < (table o F k s).length := lt_of_not_ge hn
        obtain ⟨t,ht,hd,_,hi⟩ := origin o F hj
        change k.2 <+: item o F k s _
        rw [hi]
        apply pre_front _ (Nat.le_add_right _ _)
        rw [← hd.1.2]
        exact ih t ht _ _ hd.1.1.le
    intro e d h
    induction d, h using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ d _ hd => exact hd.trans (step d)

lemma item_pre (h : j < (table o F k s).length) : k.2 <+: item o F k s j := by
  obtain ⟨t,_,hd,_,hi⟩ := origin o F h
  rw [hi]
  apply pre_front _ (Nat.le_add_right _ _)
  rw [← hd.1.2]
  exact line_inc o F t _ _ hd.1.1.le

lemma visiting (h : here o F k s) : k.2 <+: finalWord o F s := by
  rw [← h.2]
  exact line_inc o F s _ _ h.1.le

lemma via_item (h : here o F k s) (hm : ¬mark o F s (hist o F s) k) :
    item o F k s (choice o F s (hist o F s) k) <+: finalWord o F s := by
  have hs : arrival o F s (k.1+1) <+: finalWord o F s := line_inc o F s _ _ h.1
  rw [entry_step o F k h,stem,if_neg hm] at hs
  exact (List.prefix_iff_eq_take.mpr (escape_fits o _ _ _).1).trans hs

variable {F}
lemma cheap (u : IsUniversalPrefixFree U) (p : Effective F) (k : Key) :
    ∃ c : ℕ, ∀ s j, j < (table o F k s).length →
      K U (item o F k s j) ≤ K U (zero (k.2.length+j))+c := by
  let J := fun w : W => w.length-k.2.length
  let P := fun w s => J w < (table o F k s).length
  let f := fun w s => item o F k s (J w)
  have pj : Primrec J := nat_sub.comp list_length (.const _)
  have ht : Primrec fun s => table o F k s := pentries.comp (phist o p) (.const k)
  have hp : PrimrecPred fun a : W × ℕ => P a.1 a.2 :=
    nat_lt.comp (pj.comp fst) (list_length.comp (ht.comp snd))
  have hf : Primrec fun a : W × ℕ => f a.1 a.2 :=
    pdep ((phist o p).comp snd) (.const k) (pj.comp fst)
  obtain ⟨M,hM,eq⟩ := search (P := P) (f := f) hp hf (by
    intro w s t hs ht'
    rcases le_total s t with h|h
    · exact (item_eq o F h hs).symm
    · exact item_eq o F h ht')
  obtain ⟨c,hc⟩ := post u hM
  refine ⟨c,fun s j hj => hc _ _ ((eq _ _).mpr ⟨s,?_,?_⟩)⟩
  · simpa [P,J,zero]
  · simp [f,J,zero]

end Avoid
end

/-! ## True violations, unbounded tables and control of transient alarms -/

section
namespace Avoid
variable {U : TM} (o : Obs U) {F : Approx} {Y : Family}

def exceeds (U : TM) (Y : Family) (e : ℕ) (v : W) :=
  K U v + e < K U (prefixOf (Y e) v.length)

def violation (F : Approx) (Y : Family) (k : Key) (j : ℕ) :=
  ∃ s, j < (table o F k s).length ∧ exceeds U Y k.1 (item o F k s j)

def live (F : Approx) (k : Key) := ∃ᶠ s in atTop, here o F k s
def forced (F : Approx) (k : Key) (w : W) :=
  ∀ᶠ s in atTop, here o F k s → w <+: finalWord o F s

lemma alarm_lim (u : IsUniversalPrefixFree U) (p : Uniform Y F) (e : ℕ) (v : W) :
    ∀ᶠ s in atTop, alarm o F s e v ↔ exceeds U Y e v := by
  filter_upwards [ks_lim o u v,ks_lim o u (prefixOf (Y e) v.length),(p.2 e).pref v.length]
    with s hs ht he
  simp only [alarm,exceeds,hs,ht,he]

variable {k : Key}

lemma quiet (u : IsUniversalPrefixFree U) (p : Uniform Y F) {m : ℕ}
    (h : ∀ j < m, ¬ violation o F Y k j) :
    ∀ᶠ s in atTop, ∀ j < m, j < (table o F k s).length →
      ¬alarm o F s k.1 (item o F k s j) := by
  apply nearLt
  intro j hj
  by_cases he : ∃ t, j < (table o F k t).length
  · obtain ⟨t,ht⟩ := he
    filter_upwards [eventually_ge_atTop t,alarm_lim o u p k.1 (item o F k t j)] with s hs ha
    rw [item_eq o F hs ht,ha]
    exact fun _ hb => h j hj ⟨t,ht,hb⟩
  · exact Eventually.of_forall fun s hs => (he ⟨s,hs⟩).elim

lemma settle (u : IsUniversalPrefixFree U) (p : Uniform Y F) (h : ∃ j, violation o F Y k j) :
    ∃ v, k.2 <+: v ∧ exceeds U Y k.1 v ∧
      ∀ᶠ s in atTop, stem o F s (hist o F s) k = v := by
  classical
  let j := Nat.find h
  obtain ⟨t,ht,he⟩ := Nat.find_spec h
  refine ⟨_,item_pre o F ht,he,?_⟩
  filter_upwards [eventually_ge_atTop t,quiet o u p (k := k) (m := j) (fun _ h' => Nat.find_min h h'),
    alarm_lim o u p k.1 (item o F k t j)] with s hs hq ha
  have hl : j < (table o F k s).length := ht.trans_le (tlen o F k hs)
  have hj : choice o F s (hist o F s) k = j := by
    exact first_eq (p := fun b => alarm o F s k.1 (item o F k s b)) hl
      (by rw [item_eq o F hs ht]; exact ha.mpr he)
      (fun b hb => hq b hb (hb.trans hl))
  have hn : ¬mark o F s (hist o F s) k := not_le.mpr (hj.trans_lt hl)
  rw [stem,if_neg hn,hj]
  exact item_eq o F hs ht

lemma unbounded (u : IsUniversalPrefixFree U) (p : Uniform Y F)
    (hk : live o F k) (h : ¬ ∃ j, violation o F Y k j) (m : ℕ) :
    ∃ s, m ≤ (table o F k s).length := by
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨s,hs,hle,hq⟩ := (hk.and_eventually ((eventually_ge_atTop t).and
      (quiet o u p (k := k) (m := m) (fun j _ hv => h ⟨j,hv⟩)))).exists
    have hl := ht.trans (tlen o F k hle)
    dsimp only at hl
    rcases lt_or_eq_of_le hl with h'|h'
    · exact ⟨s,h'⟩
    have hd : deposit o F k s :=
      ⟨hs,(no_alarm o F k s).mpr fun j hj => hq _ (hj.trans_eq h'.symm) hj⟩
    exact ⟨s+1,by rw [table_next,if_pos hd,List.length_append,← h']; simp⟩

lemma deposits (u : IsUniversalPrefixFree U) (p : Uniform Y F)
    (hk : live o F k) (h : ¬ ∃ j, violation o F Y k j) :
    ∃ᶠ s in atTop, deposit o F k s := by
  apply frequently_atTop.mpr
  intro n
  obtain ⟨s,hs⟩ := unbounded o u p hk h ((table o F k n).length+1)
  obtain ⟨t,_,hd,he,_⟩ := origin o F (show (table o F k n).length < _ from hs)
  refine ⟨t,?_,hd⟩
  by_contra! ht
  have hu := tlen o F k (show t+1 ≤ n from ht)
  dsimp only at hu
  rw [table_next,if_pos hd,List.length_append,List.length_singleton,he] at hu
  omega

lemma bottom (u : IsUniversalPrefixFree U) (p : Uniform Y F)
    (hk : live o F k) (h : ¬ ∃ j, violation o F Y k j) : IsKTrivial U (Y k.1) := by
  obtain ⟨c,hc⟩ := cheap o u p.1 k
  let B := (Finset.range k.2.length).sup fun i => K U (prefixOf (Y k.1) i)
  refine ⟨B+c+k.1,fun n => ?_⟩
  by_cases hn : n < k.2.length
  · have hh : K U (prefixOf (Y k.1) n) ≤ B :=
      Finset.le_sup (f := fun i => K U (prefixOf (Y k.1) i)) (Finset.mem_range.mpr hn)
    omega
  let j := n-k.2.length
  have he : k.2.length+j = n := Nat.add_sub_of_le (le_of_not_gt hn)
  obtain ⟨s,hs⟩ := unbounded o u p hk h (j+1)
  have ht : ¬exceeds U Y k.1 (item o F k s j) := fun hv => h ⟨j,s,hs,hv⟩
  unfold exceeds at ht
  rw [item_len,he] at ht
  have hm := hc s j hs
  rw [he,zero] at hm
  omega

lemma backtrack (u : IsUniversalPrefixFree U) (p : Uniform Y F)
    (h : ¬ ∃ j, violation o F Y k j) {w : W}
    (hw : ∀ᶠ s in atTop, deposit o F k s → w <+: finalWord o F s) :
    forced o F k w := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp hw
  let m := (table o F k d).length + w.length
  filter_upwards [hw,quiet o u p (k := k) (m := m) (fun j _ hv => h ⟨j,hv⟩)] with s hs hq hh
  by_cases he : mark o F s (hist o F s) k
  · exact hs ⟨hh,he⟩
  let j := choice o F s (hist o F s) k
  have hj : j < (table o F k s).length := lt_of_not_ge he
  have hm : m ≤ j := by
    by_contra! hl
    exact hq j hl hj (first_spec (p := fun i => alarm o F s k.1 (item o F k s i)) hj).1
  obtain ⟨t,_,ht,hl,hv⟩ := origin o F hj
  have htd : d ≤ t := by
    by_contra! hlt
    have hu := tlen o F k (show t+1 ≤ d from hlt)
    dsimp only at hu
    rw [table_next,if_pos ht,List.length_append,List.length_singleton,hl] at hu
    unfold m at hm
    omega
  refine List.IsPrefix.trans (l₂ := item o F k s j) ?_ (via_item o F hh he)
  rw [hv]
  apply pre_front (hd t htd ht)
  unfold m at hm
  omega

end Avoid
end

/-! ## Forcing arbitrarily long prefixes and excluding nontrivial common bounds -/

section
namespace Avoid
variable {U : TM} (o : Obs U) {F : Approx} {Y : Family}

def avoidsAt (U : TM) (Y : Family) (e : ℕ) (v : W) :=
  ∀ y : X, prefixOf y v.length = v →
    (∀ n, K U (prefixOf (Y e) n) ≤ K U (prefixOf y n)+e) → IsKTrivial U (Y e)

def anchor (F : Approx) (k : Key) :=
  live o F k ∧ k.1 ≤ k.2.length ∧
    ∀ w, forced o F k w → ∀ᶠ s in atTop, w <+: finalWord o F s

lemma advance (u : IsUniversalPrefixFree U) (p : Uniform Y F) {k : Key}
    (hk : anchor o F k) :
    ∃ v, anchor o F (k.1+1,v) ∧ rich U k.1 v ∧ avoidsAt U Y k.1 v := by
  by_cases h : ∃ j, violation o F Y k j
  · obtain ⟨a,ha,he,hs⟩ := settle o u p h
    obtain ⟨v,hv,hr,ht⟩ := escaping o u a k.1
    have hh : ∀ᶠ s in atTop, here o F k s → here o F (k.1+1,v) s := by
      filter_upwards [hs,ht,eventually_gt_atTop (k.1+1)] with s hs ht hl hp
      exact ⟨hl,by dsimp only; rw [entry_step o F k hp,hs,ht]⟩
    refine ⟨v,⟨?_,?_,?_⟩,hr,?_⟩
    · exact (hk.1.and_eventually hh).mono fun _ h' => h'.2 h'.1
    · exact Nat.succ_le_of_lt ((hk.2.1.trans ha.length_le).trans_lt hv.2)
    · intro w hw
      apply hk.2.2 w
      filter_upwards [hw,hh] with s h₁ h₂ h₃
      exact h₁ (h₂ h₃)
    · intro y hy hb
      have hl := hb a.length
      have hy' : prefixOf y a.length = a := by
        rw [← ptake y hv.2.le,hy]
        exact hv.1.symm
      rw [hy'] at hl
      exact (not_lt_of_ge hl he).elim
  · obtain ⟨v,hv,hr,ht⟩ := escaping o u k.2 k.1
    have hh : ∀ᶠ s in atTop, deposit o F k s → here o F (k.1+1,v) s := by
      filter_upwards [ht,eventually_gt_atTop (k.1+1)] with s ht hl hp
      exact ⟨hl,by dsimp only; rw [entry_step o F k hp.1,stem,if_pos hp.2,ht]⟩
    refine ⟨v,⟨?_,Nat.succ_le_of_lt (hk.2.1.trans_lt hv.2),?_⟩,hr,
      fun _ _ _ => bottom o u p hk.1 h⟩
    · exact ((deposits o u p hk.1 h).and_eventually hh).mono fun _ h' => h'.2 h'.1
    · intro w hw
      apply hk.2.2 w
      apply backtrack o u p h
      filter_upwards [hw,hh] with s h₁ h₂ h₃
      exact h₁ (h₂ h₃)

lemma anchors (u : IsUniversalPrefixFree U) (p : Uniform Y F) (e : ℕ) :
    ∃ w, anchor o F (e,w) := by
  induction e with
  | zero =>
    have h : ∀ᶠ s in atTop, here o F (0,[]) s := by
      filter_upwards [eventually_gt_atTop 0] with s hs
      exact ⟨hs,rfl⟩
    refine ⟨[],h.frequently,le_rfl,fun w hw => ?_⟩
    filter_upwards [h,hw] with s hs ht
    exact ht hs
  | succ e ih =>
    obtain ⟨_,hw⟩ := ih
    obtain ⟨v,hv,_⟩ := advance o u p hw
    exact ⟨v,hv⟩

lemma barriers (u : IsUniversalPrefixFree U) (p : Uniform Y F) (e : ℕ) :
    ∃ v, e < v.length ∧ rich U e v ∧ avoidsAt U Y e v ∧
      ∀ᶠ s in atTop, prefixOf (bit (finalWord o F s)) v.length = v := by
  obtain ⟨w,hw⟩ := anchors o u p e
  obtain ⟨v,hv,hr,ha⟩ := advance o u p hw
  have he := hv.2.2 v (Eventually.of_forall fun _ hh => visiting o F hh)
  exact ⟨v,hv.2.1,hr,ha,he.mono (fun _ h => pre_pad h)⟩

lemma avoid (o : Obs U) (u : IsUniversalPrefixFree U) (p : Uniform Y F) :
    ∃ y, IsDelta2 y ∧ ¬ IsKTrivial U y ∧ ∀ e,
      (∀ n, K U (prefixOf (Y e) n) ≤ K U (prefixOf y n)+e) → IsKTrivial U (Y e) := by
  let f := fun s => bit (finalWord o F s)
  obtain ⟨y,g,hg,hy⟩ := subsequence f
  have base (e : ℕ) : ∃ v, e < v.length ∧ rich U e v ∧ avoidsAt U Y e v ∧
      prefixOf y v.length = v ∧ ∀ᶠ s in atTop, prefixOf (f s) v.length = v := by
    obtain ⟨v,hl,hr,ha,hp⟩ := barriers o u p e
    obtain ⟨s,hs,ht⟩ := ((hg.tendsto_atTop.eventually hp).and (hy.pref v.length)).exists
    exact ⟨v,hl,hr,ha,ht.symm.trans hs,hp⟩
  have pf : Primrec₂ f := Primrec₂.mk (pbit.comp ((pfinal o F p.1).comp fst) snd)
  refine ⟨y,delta pf ?_,?_,?_⟩
  · intro n
    obtain ⟨v,hl,_,_,he,hv⟩ := base n
    exact hv.mono fun s hs => pc_eq.mp (hs.trans he.symm) n hl
  · rintro ⟨c,hc⟩
    obtain ⟨v,_,hr,_,he,_⟩ := base c
    have hh := hc v.length
    rw [he] at hh
    exact (not_lt_of_ge hh) hr
  · intro e
    obtain ⟨v,_,_,ha,he,_⟩ := base e
    exact ha y he

end Avoid
end

end PairK
end

open OMA.S_minimal_pair_delta2_k PairK

theorem OMA.solution : type_of% @OMA.S_minimal_pair_delta2_k.main := by
  intro U u
  obtain ⟨o⟩ := observable u
  obtain ⟨x,Y,F,dx,hx,p,h⟩ := cover u o
  obtain ⟨y,dy,hy,q⟩ := Avoid.avoid o u p
  refine ⟨x,y,dx,dy,hx,hy,?_⟩
  rintro z hz ⟨c,hc⟩
  obtain ⟨e,he,eq⟩ := h z hz c
  rw [← eq]
  exact q e fun n => by rw [eq]; exact (hc n).trans (Nat.add_le_add_left he _)
