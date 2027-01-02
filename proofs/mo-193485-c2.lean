import OMAStatements.S_mo_193485_c2

open Finset OMA.S_mo_193485_c2
namespace CubeCover
noncomputable section

abbrev V (d : ℕ) := Fin d → ZMod 2

lemma sizeV (d : ℕ) : Fintype.card (V d) = 2^d := by
  simp [V, ZMod.card]

def small (d k : ℕ) :=
  (range (k+1)).biUnion fun i => powersetCard i (univ : Finset (Fin d))

lemma small_bound (d k : ℕ) (hd : 1 ≤ d) :
    (small d k).card ≤ (k+1)*d^k := by
  unfold small
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ range (k+1), d^k := by
      apply sum_le_sum
      intro i hi
      simp only [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow d i).trans (Nat.pow_le_pow_right hd (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = _ := by simp

lemma budget {d : ℕ} (s : Finset (Fin d)) (f : Fin d → ℝ) (a : ℝ)
    (h : ∀ i ∈ s, a ≤ (f i)^2) :
    (s.card : ℝ)*a ≤ ∑ i, (f i)^2 := by
  calc
    _ = ∑ _i ∈ s, a := by simp
    _ ≤ ∑ i ∈ s, (f i)^2 := sum_le_sum h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

lemma gap (a b : ZMod 2) (h : a ≠ b) : (coord a - coord b)^2 = 1 := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> norm_num [coord] at *

lemma binary (a b c : ZMod 2) (h : a ≠ c ↔ b ≠ c) : a = b := by
  exact (by decide : ∀ x y z : ZMod 2, (x ≠ z ↔ y ≠ z) → x = y) a b c h

def hit {d : ℕ} (r : ℝ) (c : Fin d → ℝ) :=
  univ.filter fun x : V d => ∑ i, (coord (x i) - c i)^2 ≤ r^2

lemma hit_bound {d k L : ℕ} (hd : 1 ≤ d) (r t : ℝ) (ht : 0 < t)
    (hk : r^2 < (k+1 : ℝ)*(1-2*t)) (hl : r^2 < L*t^2)
    (c : Fin d → ℝ) :
    (hit r c).card ≤ 2^L * ((k+1)*d^k) := by
  classical
  obtain h | h := (hit r c).eq_empty_or_nonempty
  · simp [h]
  obtain ⟨z,hz⟩ := h
  let S := univ.filter fun i => t^2 ≤ (coord (z i) - c i)^2
  have hs : S.card ≤ L := by
    have q := (budget S (fun i => coord (z i) - c i) (t^2)
      (fun i hi => (mem_filter.mp hi).2)).trans (mem_filter.mp hz).2
    exact le_of_lt (by exact_mod_cast (lt_of_mul_lt_mul_right (q.trans_lt hl) (sq_nonneg t)))
  let T := fun x : V d => univ.filter fun i => i ∉ S ∧ x i ≠ z i
  have hT (x : V d) (hx : x ∈ hit r c) : (T x).card ≤ k := by
    have q := (budget (T x) (fun i => coord (x i) - c i) (1-2*t) (by
      intro i hi
      obtain ⟨hi',hne⟩ := (mem_filter.mp hi).2
      have u : (coord (z i) - c i)^2 < t^2 :=
        lt_of_not_ge fun a => hi' (mem_filter.mpr ⟨mem_univ _,a⟩)
      have g := gap _ _ hne
      rcases sq_eq_one_iff.mp g with g | g
      · nlinarith [sq_nonneg (coord (z i) - c i)]
      · nlinarith [sq_nonneg (coord (z i) - c i)])).trans (mem_filter.mp hx).2
    have hp : 0 < 1-2*t := pos_of_mul_pos_right ((sq_nonneg r).trans_lt hk) (by positivity)
    exact Nat.le_of_lt_succ (by exact_mod_cast lt_of_mul_lt_mul_right (q.trans_lt hk) hp.le)
  let enc := fun x : V d => ((fun i : ↥S => x i.val), T x)
  calc
    _ ≤ ((univ : Finset (↥S → ZMod 2)) ×ˢ small d k).card := by
      apply card_le_card_of_injOn enc
      · intro x hx
        exact mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨(T x).card,
          mem_range.mpr (Nat.lt_succ_of_le (hT x hx)),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩⟩
      · intro x _ y _ he
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        funext i
        by_cases hi : i ∈ S
        · exact congrFun h₁ ⟨i,hi⟩
        · apply binary _ _ (z i)
          have hh : i ∈ T x ↔ i ∈ T y := by rw [h₂]
          simpa [T,hi] using hh
    _ ≤ _ := by
      simp only [card_product,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_coe]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs) (small_bound d k hd)

variable {d k m : ℕ}

def syn (e : (Fin k × V m) ↪ Fin d) (x : V d) (j : Fin k) : V m :=
  ∑ g : V m, x (e (j,g)) • g

lemma reach (e : (Fin k × V m) ↪ Fin d) (x : V d) (b : Fin k → V m) :
    ∃ y : V d, syn e y = b ∧ ∑ i, (coord (x i) - coord (y i))^2 ≤ (k : ℝ) := by
  classical
  let a := fun j => b j - syn e x j
  let S := univ.image (fun j => e (j,a j))
  let y : V d := fun i => x i + if i ∈ S then 1 else 0
  refine ⟨y, ?_, ?_⟩
  · funext j
    have h (g : V m) : e (j,g) ∈ S ↔ a j = g := by
      simp [S, e.injective.eq_iff]
    calc
      syn e y j = syn e x j + ∑ g : V m, if a j = g then g else 0 := by
        unfold syn
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro g _
        simp only [y,h,add_smul]
        split <;> simp
      _ = b j := by simp [a]
  · calc
      _ ≤ ∑ i : Fin d, if i ∈ S then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ S
        · rw [if_pos hi]
          by_cases he : x i = y i
          · simp [he]
          · exact (gap _ _ he).le
        · simp [y,hi]
      _ = (S.card : ℝ) := by simp [← sum_filter]
      _ ≤ _ := by
        exact_mod_cast (show S.card ≤ k by simpa using
          (card_image_le (s := univ) (f := fun j => e (j,a j))))

lemma upper (r : ℝ) (hk : (k : ℝ) ≤ r^2) (hd : k+1 ≤ d) :
    ∃ C : Finset (Fin d → ℝ), Covers r C ∧
      C.card * d^k ≤ (2*(k+1))^k * 2^d := by
  classical
  let n := d / (k+1)
  let m := Nat.log 2 n
  have hn : 0 < n := Nat.div_pos hd (by omega)
  have h₁ : k * 2^m ≤ d := by
    calc
      _ ≤ (k+1)*n := Nat.mul_le_mul (by omega) (Nat.pow_log_le_self 2 hn.ne')
      _ ≤ _ := Nat.mul_div_le d (k+1)
  have h₂ : d ≤ 2*(k+1)*2^m := by
    have hh : d / (k+1) < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) n
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mp hh
    exact h.le.trans_eq (by ring)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k × V m) ≤ Fintype.card (Fin d) by
      simpa only [Fintype.card_prod,Fintype.card_fin,sizeV] using h₁)
  let F := fun b : Fin k → V m => univ.filter fun x : V d => syn e x = b
  obtain ⟨b,_,hb⟩ := exists_min_image univ (fun b => (F b).card) univ_nonempty
  have hf : (F b).card * (2^m)^k ≤ 2^d := by
    calc
      _ = ∑ _a : Fin k → V m, (F b).card := by
        rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fun,sizeV,Fintype.card_fin,mul_comm]
      _ ≤ ∑ a, (F a).card := sum_le_sum hb
      _ = 2^d := by
        rw [← sizeV d, ← card_univ]
        exact (card_eq_sum_card_fiberwise (f := syn e) (s := univ) (t := univ)
          (fun _ _ => mem_univ _)).symm
  refine ⟨(F b).image (fun y i => coord (y i)), ?_, ?_⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := reach e x b
    exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ y,hy⟩),hxy.trans hk⟩
  · calc
      _ ≤ (F b).card * (2*(k+1)*2^m)^k := Nat.mul_le_mul card_image_le (Nat.pow_le_pow_left h₂ _)
      _ = (2*(k+1))^k * ((F b).card * (2^m)^k) := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hf

end
end CubeCover

open CubeCover

theorem OMA.solution : type_of% @OMA.S_mo_193485_c2.main := by
  classical
  intro r _
  let k := ⌊r^2⌋₊
  have hr : r^2 < (k : ℝ)+1 := Nat.lt_floor_add_one _
  let t := ((k : ℝ)+1-r^2)/(4*(k+1 : ℝ))
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have hk : r^2 < (k+1 : ℝ)*(1-2*t) := by
    have eq : t * (4*(k+1 : ℝ)) = (k : ℝ)+1-r^2 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨L,hL⟩ := exists_nat_gt (r^2/t^2)
  have hl := (div_lt_iff₀ (by positivity : 0 < t^2)).mp hL
  refine ⟨2^L*(k+1),(2*(k+1))^k,k+1,by positivity,by positivity,?_⟩
  intro d hd
  refine ⟨?_,upper r (Nat.floor_le (sq_nonneg _)) hd⟩
  intro C hC
  have sub : (univ : Finset (V d)) ⊆ C.biUnion (hit r) := by
    intro x _
    obtain ⟨c,hc,hx⟩ := hC x
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  calc
    2^d = (univ : Finset (V d)).card := by rw [card_univ,sizeV]
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _c ∈ C, 2^L*((k+1)*d^k) :=
      sum_le_sum fun c _ => hit_bound (by omega) r t ht hk hl c
    _ = _ := by rw [sum_const,smul_eq_mul]; unfold k; ring
