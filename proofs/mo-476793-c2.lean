import OMAStatements.S_mo_476793_c2

open OMA.S_mo_476793_c2
open OMA.S_mo_476793_c2.Word

namespace WordResolution

noncomputable section

variable {I : Type}

lemma ne_nil (w : Word I) : letters w ≠ [] := by
  cases w <;> simp [letters]

lemma inj_letters : Function.Injective (letters (I := I)) := by
  intro u
  induction u <;> intro v <;> cases v <;> simp [letters, ne_nil, eq_comm (a := ([] : List (I ⊕ Word I)))] <;> grind

lemma all_letters (l : List (I ⊕ Word I)) (hl : l ≠ []) : ∃ w, letters w = l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : l = []
    · subst l
      cases a with
      | inl i => exact ⟨atom i, rfl⟩
      | inr w => exact ⟨box w, rfl⟩
    obtain ⟨w, rfl⟩ := ih h
    cases a with
    | inl i => exact ⟨cons i w, rfl⟩
    | inr u => exact ⟨join u w, rfl⟩

lemma deg_nn (w : Word I) : 0 ≤ deg w := by
  induction w <;> simp only [deg] <;> omega

lemma cat_deg (u v : Word I) : deg (cat u v) = deg u + deg v := by
  induction u <;> simp_all [cat, deg, add_assoc]

lemma original_letters (w : Word I) :
    deg w = 0 ↔ ∀ a ∈ letters w, ∃ i, a = Sum.inl i := by
  induction w with
  | atom i => simp [deg, letters]
  | box w _ => simp [deg, letters]; have := deg_nn w; omega
  | cons i v ih => simp [deg, letters, ih]
  | join w v _ _ =>
    have hw := deg_nn w
    have hv := deg_nn v
    simp [deg, letters]
    omega

lemma free_words : FreeWords I := by
  refine ⟨inj_letters, fun l => ⟨?_, all_letters l⟩, ?_, cat_deg, deg_nn, original_letters⟩
  · rintro ⟨w, rfl⟩
    exact ne_nil w
  · intro u v
    induction u <;> simp_all [cat, letters]


variable {K : Type} [Field K]

lemma lin_ind {P : R K I → Prop} (x : R K I)
    (basis : ∀ w, P (mon K w)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : K) x, P x → P (c • x)) : P x := by
  refine Finsupp.induction_linear x zero add ?_
  intro w c
  simpa [mon, ← Finsupp.single_smul] using smul c _ (basis w)

lemma hom_ind {n : ℤ} {P : R K I → Prop} {x : R K I}
    (hx : x ∈ piece K I n)
    (basis : ∀ w, deg w = n → P (mon K w)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : K) x, P x → P (c • x)) : P x := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ zero
    (fun x y _ _ => add x y) (fun c x _ => smul c x) hx
  rintro _ ⟨w, hw, rfl⟩
  exact basis w hw

lemma mon_mem (K : Type) [Field K] (w : Word I) : mon K w ∈ piece K I (deg w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

variable (K) in
def prodW : R K I →ₗ[K] R K I →ₗ[K] R K I :=
  Finsupp.linearCombination K fun u =>
    Finsupp.linearCombination K fun v => mon K (cat u v)

@[simp] lemma prod_mon (u v : Word I) :
    prodW K (mon K u) (mon K v) = mon K (cat u v) := by
  simp [prodW, mon]

lemma assoc (x y z : R K I) :
    prodW K (prodW K x y) z = prodW K x (prodW K y z) := by
  induction x using lin_ind with
  | basis u =>
    induction y using lin_ind with
    | basis v =>
      induction z using lin_ind with
      | basis w =>
        have h : cat (cat u v) w = cat u (cat v w) := by
          induction u <;> simp_all [cat]
        simp [h]
      | _ => simp_all
    | _ => simp_all
  | _ => simp_all

lemma graded {i j : ℤ} {x y : R K I} (hx : x ∈ piece K I i) (hy : y ∈ piece K I j) :
    prodW K x y ∈ piece K I (i+j) := by
  apply hom_ind (P := fun a => prodW K a y ∈ piece K I (i+j)) hx
  case basis =>
    intro u hu
    apply hom_ind (P := fun a => prodW K (mon K u) a ∈ piece K I (i+j)) hy
    case basis =>
      intro v hv
      rw [prod_mon, ← hu, ← hv, ← cat_deg]
      exact mon_mem K _
    case zero => simp
    case add => intro x y h k; rw [map_add]; exact Submodule.add_mem _ h k
    case smul => intro c x h; rw [map_smul]; exact Submodule.smul_mem _ c h
  case zero => simp
  case add => intro x y h k; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ h k
  case smul => intro c x h; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h

variable (K) in
def H : R K I →ₗ[K] R K I :=
  Finsupp.linearCombination K fun w => mon K (box w)

@[simp] lemma H_mon (w : Word I) : H K (mon K w) = mon K (box w) := by
  simp [H, mon]

lemma raises {n : ℤ} {x : R K I} (hx : x ∈ piece K I n) : H K x ∈ piece K I (n+1) := by
  apply hom_ind (P := fun a => H K a ∈ piece K I (n+1)) hx
  case basis => intro u hu; rw [H_mon, ← hu]; exact mon_mem K (box u)
  case zero => simp
  case add => intro x y h k; rw [map_add]; exact Submodule.add_mem _ h k
  case smul => intro c x h; rw [map_smul]; exact Submodule.smul_mem _ c h

variable {A : Type} [NonUnitalRing A] [Module K A] (b : Module.Basis I K A)

def valW : Word I → A
  | .atom i => b i
  | .box _ => 0
  | .cons i v => b i * valW v
  | .join _ _ => 0

def aug : R K I →ₗ[K] A := Finsupp.linearCombination K (valW b)

@[simp] lemma aug_mon (w : Word I) : aug b (mon K w) = valW b w := by
  simp [aug, mon]

def sec : A →ₗ[K] R K I := b.constr K fun i => mon K (atom i)

@[simp] lemma sec_basis (i : I) : sec b (b i) = mon K (atom i) := by
  simp [sec]

@[simp] lemma split_aug (a : A) : aug b (sec b a) = a := by
  have he : (aug b).comp (sec b) = LinearMap.id := by
    apply b.ext
    intro i
    simp [valW]
  exact DFunLike.congr_fun he a

lemma sec_zero (a : A) : sec b a ∈ piece K I 0 := by
  have ha : a ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
  induction ha using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    rw [sec_basis]
    exact mon_mem K (atom i)
  | zero => simp
  | add x y _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

lemma val_zero (w : Word I) (h : deg w ≠ 0) : valW b w = 0 := by
  induction w <;> simp_all [valW, deg]

lemma concentrated {n : ℤ} {x : R K I} (hn : n ≠ 0) (hx : x ∈ piece K I n) :
    aug b x = 0 := by
  apply hom_ind (P := fun a => aug b a = 0) hx
  case basis => intro w hw; rw [aug_mon, val_zero b w (hw ▸ hn)]
  all_goals intros; simp_all

variable [IsScalarTower K A A] [SMulCommClass K A A] in
lemma aug_prod (x y : R K I) : aug b (prodW K x y) = aug b x * aug b y := by
  induction x using lin_ind with
  | basis u =>
    induction y using lin_ind with
    | basis v =>
      simp only [prod_mon, aug_mon]
      induction u <;> simp_all [cat, valW, mul_assoc]
    | _ => simp_all [mul_add, mul_smul_comm]
  | _ => simp_all [add_mul, smul_mul_assoc]

/- 先在词上递归，再作线性延拓。新生成元的微分只依赖括号内的词。 -/
def boundary (w : Word I) (dw : R K I) : R K I :=
  mon K w - sec b (valW b w) - H K dw

def delta : Word I → R K I
  | .atom _ => 0
  | .box w => boundary b w (delta w)
  | .cons i v => prodW K (mon K (atom i)) (delta v)
  | .join w v => prodW K (boundary b w (delta w)) (mon K v) +
      (-1 : K) ^ (deg w + 1) • prodW K (mon K (box w)) (delta v)

def D : R K I →ₗ[K] R K I := Finsupp.linearCombination K (delta b)

lemma d_mon (w : Word I) : D b (mon K w) = delta b w := by
  simp [D, mon]

@[simp] lemma d_atom (i : I) : D b (mon K (atom i)) = 0 := by
  rw [d_mon, delta]

lemma d_box (w : Word I) :
    D b (mon K (box w)) = mon K w - sec b (aug b (mon K w)) - H K (D b (mon K w)) := by
  rw [d_mon, delta, boundary, d_mon, aug_mon]

lemma d_cons (i : I) (v : Word I) :
    D b (mon K (cons i v)) = prodW K (mon K (atom i)) (D b (mon K v)) := by
  rw [d_mon, delta, d_mon]

lemma d_join (w v : Word I) :
    D b (mon K (join w v)) = prodW K (D b (mon K (box w))) (mon K v) +
      (-1 : K) ^ (deg w + 1) • prodW K (mon K (box w)) (D b (mon K v)) := by
  rw [d_mon, delta, d_mon, delta, d_mon]


lemma homotopy (x : R K I) :
    D b (H K x) + H K (D b x) = x - sec b (aug b x) := by
  induction x using lin_ind with
  | basis w => rw [H_mon, d_box, sub_add_cancel]
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel
  | smul c x hx => rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, hx,
      map_smul, map_smul, smul_sub]

lemma aug_H (x : R K I) : aug b (H K x) = 0 := by
  induction x using lin_ind <;> simp_all [valW]

variable [IsScalarTower K A A] [SMulCommClass K A A] in
lemma aug_D (x : R K I) : aug b (D b x) = 0 := by
  induction x using lin_ind with
  | basis w =>
    induction w with
    | atom i => simp
    | box w _ => simp [d_box, aug_H]
    | cons i v ih => simp [d_cons, aug_prod, ih]
    | join w v _ ih =>
      rw [d_join, map_add, map_smul, aug_prod, aug_prod]
      simp [d_box, aug_H, ih]
  | _ => simp_all

lemma box_lower (w : Word I) (hw : D b (mon K w) ∈ piece K I (deg w - 1)) :
    D b (mon K (box w)) ∈ piece K I (deg (box w) - 1) := by
  rw [d_box, deg, add_sub_cancel_right]
  apply Submodule.sub_mem
  · apply Submodule.sub_mem _ (mon_mem K _)
    by_cases e : deg w = 0
    · rw [e]; exact sec_zero b _
    · rw [concentrated b e (mon_mem K w)]; simp
  · simpa using raises hw

lemma d_lower (w : Word I) : D b (mon K w) ∈ piece K I (deg w - 1) := by
  induction w with
  | atom i => simp
  | box w ih => exact box_lower b w ih
  | cons i v ih =>
    rw [d_cons]
    simpa only [deg, zero_add] using graded (mon_mem K (atom i)) ih
  | join w v hw hv =>
    rw [d_join]
    apply Submodule.add_mem
    · have h := graded (box_lower b w hw) (mon_mem K v)
      rw [show deg (join w v) - 1 = deg (box w) - 1 + deg v by simp only [deg]; omega]
      exact h
    · apply Submodule.smul_mem
      rw [show deg (join w v) - 1 = deg (box w) + (deg v - 1) by simp only [deg]; omega]
      exact graded (mon_mem K _) hv

lemma lowers {n : ℤ} {x : R K I} (hx : x ∈ piece K I n) : D b x ∈ piece K I (n-1) := by
  apply hom_ind (P := fun a => D b a ∈ piece K I (n-1)) hx
  case basis => intro u hu; rw [← hu]; exact d_lower b u
  case zero => simp
  case add => intro x y h k; rw [map_add]; exact Submodule.add_mem _ h k
  case smul => intro c x h; rw [map_smul]; exact Submodule.smul_mem _ c h

/- Leibniz 规则先对首字母验证，再用结合律沿词归纳。 -/
def Rule (n : ℤ) (x : R K I) : Prop :=
  ∀ y, D b (prodW K x y) = prodW K (D b x) y + (-1 : K) ^ n • prodW K x (D b y)

lemma rule_atom (i : I) : Rule b 0 (mon K (atom i)) := by
  intro y
  induction y using lin_ind with
  | basis v => simp [cat, d_cons]
  | _ => simp_all

lemma rule_box (w : Word I) : Rule b (deg w + 1) (mon K (box w)) := by
  intro y
  induction y using lin_ind with
  | basis v => simp [cat, d_join]
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add]
    abel
  | smul c x hx =>
    simp only [map_smul, hx, smul_add]
    rw [smul_comm c]

lemma rule_prod {i j : ℤ} {x y : R K I} (hx : Rule b i x) (hy : Rule b j y) :
    Rule b (i+j) (prodW K x y) := by
  intro z
  rw [assoc, hx, hy, hx, zpow_add₀ (by simp : (-1 : K) ≠ 0)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, assoc,
    smul_add, mul_smul, add_assoc]

lemma rule_mon (w : Word I) : Rule b (deg w) (mon K w) := by
  induction w with
  | atom i => exact rule_atom b i
  | box w _ => exact rule_box b w
  | cons i v ih => simpa [cat, deg] using rule_prod b (rule_atom b i) ih
  | join w v _ ih => simpa [cat, deg] using rule_prod b (rule_box b w) ih

lemma leibniz {i : ℤ} {x : R K I} (hx : x ∈ piece K I i) : Rule b i x := by
  apply hom_ind (P := Rule b i) hx
  case basis => intro w hw; rw [← hw]; exact rule_mon b w
  case zero => intro y; simp
  case add =>
    intro x y h k z
    simp only [map_add, LinearMap.add_apply, h z, k z, smul_add]
    abel
  case smul =>
    intro c x h z
    simp only [map_smul, LinearMap.smul_apply, h z, smul_add]
    rw [smul_comm c]

lemma negative : piece K I (-1) = ⊥ := by
  apply eq_bot_iff.mpr
  intro y h
  change y = 0
  apply hom_ind (P := fun a => a = 0) h
  case basis => intro w hw; have := deg_nn w; omega
  all_goals intros; simp_all

lemma bare_zero {x : R K I} (hx : x ∈ piece K I 0) : D b x = 0 := by
  have hy := lowers b hx
  rw [zero_sub, negative, Submodule.mem_bot] at hy
  exact hy

variable [IsScalarTower K A A] [SMulCommClass K A A]

lemma relation (a c : A) :
    D b (H K (prodW K (sec b a) (sec b c))) = prodW K (sec b a) (sec b c) - sec b (a * c) := by
  have hx : prodW K (sec b a) (sec b c) ∈ piece K I 0 := by
    simpa using graded (sec_zero b a) (sec_zero b c)
  simpa [bare_zero b hx, aug_prod] using homotopy b (prodW K (sec b a) (sec b c))

lemma square_box (w : Word I) (hw : D b (D b (mon K w)) = 0) :
    D b (D b (mon K (box w))) = 0 := by
  rw [d_box, map_sub, map_sub, bare_zero b (sec_zero b _)]
  have h := homotopy b (D b (mon K w))
  rw [hw, map_zero, add_zero, aug_D, map_zero, sub_zero] at h
  rw [h, sub_zero, sub_self]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
lemma square_prod {i : ℤ} {x y : R K I} (hx : x ∈ piece K I i)
    (h : D b (D b x) = 0) (k : D b (D b y) = 0) :
    D b (D b (prodW K x y)) = 0 := by
  have hs : (-1 : K) ^ i = - (-1 : K) ^ (i - 1) := by
    calc
      _ = (-1 : K) ^ (i - 1 + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [zpow_add₀ (by simp : (-1 : K) ≠ 0)]; simp
  rw [leibniz b hx y, map_add, map_smul, leibniz b (lowers b hx) y,
    leibniz b hx (D b y), h, k, hs]
  simp

lemma square (x : R K I) : D b (D b x) = 0 := by
  induction x using lin_ind with
  | basis w =>
    induction w with
    | atom i => simp
    | box w ih => exact square_box b w ih
    | cons i v ih =>
      simpa only [prod_mon, cat] using
        square_prod b (mon_mem K (atom i)) (by simp) ih
    | join w v hw hv =>
      simpa only [prod_mon, cat] using
        square_prod b (mon_mem K (box w)) (square_box b w hw) hv
  | _ => simp_all

/- 原始张量代数中的二次关系不是零向量。 -/
omit [IsScalarTower K A A] [SMulCommClass K A A] in
lemma sec_coeff (i : I) (a : A) : sec b a (cons i (atom i)) = 0 := by
  have h : (Finsupp.lapply (cons i (atom i))).comp (sec b) = (0 : A →ₗ[K] K) := by
    apply b.ext
    intro j
    simp [mon]
  exact DFunLike.congr_fun h a

omit [IsScalarTower K A A] [SMulCommClass K A A] in
lemma obstruction (ha : Nontrivial A) :
    ∃ x, x ∈ piece K I 0 ∧ aug b x = 0 ∧ x ≠ 0 := by
  obtain ⟨i⟩ := b.index_nonempty
  let w := cons i (atom i)
  refine ⟨mon K w - sec b (aug b (mon K w)), ?_, ?_, ?_⟩
  · exact Submodule.sub_mem _ (mon_mem K w) (sec_zero b _)
  · rw [map_sub, split_aug, sub_self]
  · intro he
    have hc := DFunLike.congr_fun (sub_eq_zero.mp he) w
    rw [sec_coeff] at hc
    simp [mon] at hc

lemma exact_cycle {n : ℤ} {x : R K I} (hx : x ∈ piece K I n) (hc : D b x = 0) :
    aug b x = 0 ↔ ∃ y, y ∈ piece K I (n+1) ∧ D b y = x := by
  constructor
  · intro he
    refine ⟨H K x, raises hx, ?_⟩
    simpa [hc, he] using homotopy b x
  · rintro ⟨y, _, rfl⟩
    exact aug_D b y

def resolution : Resolution K A I b where
  mul := prodW K
  d := D b
  ε := aug b
  s := sec b
  h := H K
  free := free_words
  product := prod_mon
  assoc := assoc
  graded := fun _ _ _ _ hx hy => graded hx hy
  lowers := fun _ _ hx => lowers b hx
  square := square b
  leibniz := fun _ _ y hx => leibniz b hx y
  onBasis := sec_basis b
  section_zero := sec_zero b
  split := split_aug b
  multiplicative := aug_prod b
  concentrated := fun _ _ hn hx => concentrated b hn hx
  chain := aug_D b
  bracket := H_mon
  raises := fun _ _ hx => raises hx
  homotopy := homotopy b
  bare := ⟨negative, fun _ hx => bare_zero b hx, obstruction b⟩
  relation := relation b
  exact := fun _ _ hx hc => exact_cycle b hx hc

end

end WordResolution

theorem OMA.solution : type_of% @OMA.S_mo_476793_c2.main := by
  intro K _ A _ _ _ _
  let b := Module.Free.chooseBasis K A
  exact ⟨_, b, ⟨WordResolution.resolution b⟩⟩
