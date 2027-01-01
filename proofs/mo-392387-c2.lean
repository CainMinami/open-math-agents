import OMAStatements.S_mo_392387_c2

open CategoryTheory OMA.S_mo_392387_c2
open Function hiding Fiber

namespace WordCount

theorem faithful : carrier.Faithful where
  map_injective := by
    intro X Y f g h
    apply Subtype.ext
    funext i
    exact congrArg (fun u : carrier.obj X ⟶ carrier.obj Y => u i) h

theorem size_le {X Y : Word} (f : X ⟶ Y) : X.size ≤ Y.size := by
  simpa using Fintype.card_le_of_injective f.val f.property.1.injective

theorem rigid (X Y : Word) : Nonempty (X ≅ Y) ↔ X = Y := by
  refine ⟨fun ⟨e⟩ => ?_, by rintro rfl; exact ⟨Iso.refl _⟩⟩
  have eq := le_antisymm (size_le e.hom) (size_le e.inv)
  obtain ⟨n, u, hu⟩ := X
  obtain ⟨m, v, hv⟩ := Y
  change n = m at eq
  subst m
  have sub : ∀ (a b : List (Fin n)) (f : Fin n → Fin n), StrictMono f →
      (a.map f).Sublist b → a.Sublist b := by
    intro a b f hf h
    simpa [hf.eq_id] using h
  have h := (sub u v _ e.hom.property.1 e.hom.property.2).antisymm
    (sub v u _ e.inv.property.1 e.inv.property.2)
  subst v
  rfl

-- 分块的端点恰好填满一个区间。反向证明在首块取尽可能长的前缀。
def reach : ℕ → ℕ → ℕ
  | 0, a => a+1
  | k+1, a => (reach k)^[a] a

theorem growing (k : ℕ) : id ≤ reach k ∧ Monotone (reach k) := by
  induction k with
  | zero =>
    constructor
    · intro a; exact Nat.le_succ a
    · intro a b h; exact Nat.succ_le_succ h
  | succ k ih =>
    have h := monotone_iterate_of_id_le ih.1
    constructor
    · intro a
      rw [reach]
      exact h (Nat.zero_le a) a
    · intro a b hab
      rw [reach, reach]
      exact (ih.2.iterate a hab).trans (h hab b)

theorem blocks {R : ℕ → ℕ → Prop} {f : ℕ → ℕ} (hf : Monotone f) (grow : id ≤ f)
    (hr : ∀ a b, R a b ↔ a ≤ b ∧ b ≤ f a) (t a b : ℕ) :
    Blocks R t a b ↔ a ≤ b ∧ b ≤ f^[t] a := by
  induction t generalizing a with
  | zero =>
    constructor
    · intro h; cases h; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h, h'⟩
      have e : a = b := le_antisymm h h'
      subst b; exact .nil _
  | succ t ih =>
    rw [iterate_succ_apply]
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ =>
        obtain ⟨ha, hb⟩ := (hr _ _).mp h₁
        obtain ⟨hc, hd⟩ := (ih _).mp h₂
        exact ⟨ha.trans hc, hd.trans (hf.iterate t hb)⟩
    · rintro ⟨ha, hb⟩
      by_cases h : b ≤ f a
      · exact .cons ((hr a b).mpr ⟨ha, h⟩) ((ih b).mpr
          ⟨le_rfl, monotone_iterate_of_id_le grow (Nat.zero_le t) b⟩)
      · exact .cons ((hr a (f a)).mpr ⟨grow a, le_rfl⟩)
          ((ih _).mpr ⟨le_of_not_ge h, hb⟩)

theorem endpoints (k a b : ℕ) : admiss k a b ↔ a ≤ b ∧ b ≤ reach k a := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [admiss, reach]
    exact blocks (growing k).2 (growing k).1 ih a a b

theorem manyArrows : ∃ X Y : Word, X.size < Y.size ∧ ∃ f g : X ⟶ Y, f ≠ g := by
  let X : Word := ⟨1, [0], (endpoints ..).mpr (by norm_num [reach, iterate_succ_apply])⟩
  let Y : Word := ⟨2, [0,1], (endpoints ..).mpr (by norm_num [reach, iterate_succ_apply])⟩
  have mono (i : Fin 2) : StrictMono (fun _ : Fin 1 => i) :=
    fun a b h => False.elim (h.ne (Subsingleton.elim a b))
  let f : X ⟶ Y := ⟨fun _ => (0 : Fin 2), mono 0, by simp [X,Y]⟩
  let g : X ⟶ Y := ⟨fun _ => (1 : Fin 2), mono 1, by simp [X,Y]⟩
  refine ⟨X, Y, Nat.lt_succ_self 1, f, g, fun h => ?_⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun u : X ⟶ Y => u.val (0 : Fin 1)) h)

-- 对非空起点，逐层比较 Ackermann 行。
theorem dominates (k n : ℕ) (hn : 1 ≤ n) : ack k n + 1 ≤ reach k (n+1) := by
  induction k generalizing n with
  | zero => simp [reach]
  | succ k ih =>
    rw [reach]
    suffices ∀ t, ack (k+1) t + 1 ≤ (reach k)^[t+1] (n+1) from this n
    intro t
    induction t with
    | zero =>
      rw [ack_succ_zero, iterate_one]
      exact (ih 1 le_rfl).trans ((growing k).2 (Nat.succ_le_succ hn))
    | succ t ht =>
      rw [ack_succ_succ, iterate_succ_apply']
      exact (ih _ (ack_pos _ _)).trans ((growing k).2 ht)

-- 编译每一级的端点函数。把输入同时用作初始位置与迭代次数。
namespace Programs
open Nat.Partrec Code

def loopCode (c : Code) : Code :=
  .prec Code.id (.comp c (.comp .right .right))

def nextCode (c : Code) : Code :=
  .comp (loopCode c) (.pair Code.id Code.id)

def program : ℕ → Code := Nat.rec Code.succ (fun _ c => nextCode c)

theorem primitive : Primrec program := by
  have h : Primrec nextCode := by
    unfold nextCode loopCode
    apply_rules [Code.primrec₂_prec.comp, Code.primrec₂_comp.comp,
      _root_.Primrec.id, Primrec.const]
  exact Primrec.nat_rec₁ _ (h.comp Primrec.snd).to₂

theorem runLoop (c : Code) (f : ℕ → ℕ) (hc : ∀ x, c.eval x = Part.some (f x))
    (a t : ℕ) : (loopCode c).eval (Nat.pair a t) = Part.some (f^[t] a) := by
  unfold loopCode
  induction t with
  | zero => simp
  | succ t ih =>
    rw [eval_prec_succ, ih, iterate_succ_apply']
    simp [Code.eval]
    change ((Part.some (Nat.pair t (f^[t] a))).bind
      (fun x => Part.some x.unpair.2)).bind (fun x => c.eval x) = _
    rw [Part.bind_some, Nat.unpair_pair, Part.bind_some]
    exact hc _

theorem run (k n : ℕ) : (program k).eval n = Part.some (reach k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change (nextCode (program k)).eval n = _
    rw [nextCode, Code.eval, Code.eval, reach]
    simp [Seq.seq]
    change (Part.some (Nat.pair n n)).bind (fun x => (loopCode (program k)).eval x) = _
    rw [Part.bind_some]
    exact runLoop _ _ ih n n

theorem computableReach : Computable₂ reach := by
  apply _root_.Partrec.of_eq_tot
    (f := fun p : ℕ × ℕ => (program p.1).eval p.2) (g := fun p => reach p.1 p.2)
  · change Partrec₂ (fun m n => (program m).eval n)
    apply_rules only [Code.eval_part.comp₂, Computable.fst, Computable.snd,
      primitive.to_comp.comp]
  · simp [run]

end Programs

def bound (n : ℕ) := reach n (n+1) - (n+1)

abbrev Short (n t : ℕ) := {w : List (Fin n) // w.length ≤ t}

theorem allowed (n : ℕ) (w : List (Fin n)) :
    admiss n (n+1) (n+1+w.length) ↔ w.length ≤ bound n := by
  rw [endpoints, bound]
  have h : n+1 ≤ reach n (n+1) := (growing n).1 _
  omega

theorem size_card (X : Word) : Nat.card (carrier.obj X) = X.size := by
  change Nat.card (Fin X.size) = _
  simp

def fiberEquiv (n : ℕ) : Fiber n ≃ Short n (bound n) where
  toFun := by
    rintro ⟨⟨m,w,h⟩,e⟩
    rw [size_card] at e
    change m = n at e
    subst m
    exact ⟨w, (allowed n w).mp h⟩
  invFun w := ⟨⟨n,w.val,(allowed n w.val).mpr w.property⟩,size_card _⟩
  left_inv := by
    rintro ⟨⟨m,w,h⟩,e⟩
    have he := (size_card _).symm.trans e
    change m = n at he
    subst m
    rfl
  right_inv := by intro w; rfl

def split (n t : ℕ) : Short n (t+1) ≃ Option (Fin n × Short n t) where
  toFun
    | ⟨[],_⟩ => none
    | ⟨a::w,h⟩ => some (a,⟨w,Nat.le_of_succ_le_succ h⟩)
  invFun
    | none => ⟨[], Nat.zero_le _⟩
    | some (a,w) => ⟨a::w.val, Nat.succ_le_succ w.property⟩
  left_inv := by rintro ⟨_|⟨a,w⟩,h⟩ <;> rfl
  right_inv := by rintro (_|⟨a,w⟩) <;> rfl

def count (n t : ℕ) : ℕ := Nat.rec 1 (fun _ r => n*r+1) t

theorem countPrim : Primrec₂ count := by
  exact Primrec.nat_rec (Primrec.const 1)
    (g := fun (n : ℕ) (p : ℕ × ℕ) => n*p.2+1)
    (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂

theorem enumerate (n t : ℕ) : Finite (Short n t) ∧ Nat.card (Short n t) = count n t := by
  induction t with
  | zero =>
    let : Unique (Short n 0) := {
      default := ⟨[],le_rfl⟩
      uniq := by
        rintro ⟨w,h⟩
        exact Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)) }
    exact ⟨inferInstance, Nat.card_unique⟩
  | succ t ih =>
    let _ := ih.1
    let _ := Fintype.ofFinite (Short n t)
    refine ⟨Finite.of_equiv _ (split n t).symm, ?_⟩
    rw [Nat.card_congr (split n t), Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, ih.2]
    rfl

theorem formula (n : ℕ) : Nat.card (Fiber n) = count n (bound n) :=
  (Nat.card_congr (fiberEquiv n)).trans (enumerate n _).2

theorem effective : Computable (fun n => Nat.card (Fiber n)) := by
  simp_rw [formula]
  have hb : Computable bound :=
    Primrec.nat_sub.to_comp.comp
      (Programs.computableReach.comp Computable.id Primrec.succ.to_comp) Primrec.succ.to_comp
  exact countPrim.to_comp.comp Computable.id hb

theorem lower (n t : ℕ) (hn : 1 ≤ n) : t < count n t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
    change t+1 < n * count n t + 1
    exact Nat.succ_lt_succ (ih.trans_le (Nat.le_mul_of_pos_left _ hn))

theorem growth (f : ℕ → ℕ) (hf : Nat.Primrec f) :
    ∃ N, ∀ n ≥ N, f n < Nat.card (Fiber n) := by
  have hp : Nat.Primrec (fun n => f n + n) :=
    Primrec.nat_iff.mp (Primrec.nat_add.comp (Primrec.nat_iff.mpr hf) Primrec.id)
  obtain ⟨m,hm⟩ := exists_lt_ack_of_nat_primrec hp
  refine ⟨m+1, fun n hn => ?_⟩
  have h : 1 ≤ n := by omega
  have ha : f n + n < ack n n := (hm n).trans_le (ack_mono_left n (by omega))
  have hd := dominates n n h
  rw [formula]
  apply lt_of_le_of_lt _ (lower n _ h)
  unfold bound
  omega

end WordCount

open WordCount

theorem OMA.solution : type_of% @OMA.S_mo_392387_c2.main :=
  ⟨faithful, rigid, manyArrows, fun n => by
    let _ := (enumerate n (bound n)).1
    exact Finite.of_equiv _ (fiberEquiv n).symm, effective, growth⟩
