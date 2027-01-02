import OMAStatements.S_mo_40994_c2

open OMA.S_mo_40994_c2

namespace BoxProof

variable {m n h : ℕ}

private def diagram (p : Plane m n h) : LowerSet (Box m n h) :=
  ⟨{z | z.2.val < p.val z.1}, by
    intro x y hxy hy
    exact lt_of_le_of_lt (Fin.le_def.mp hxy.2) (lt_of_lt_of_le hy (p.property.1 hxy.1))⟩

private theorem compareDiagrams (p q : Plane m n h) :
    diagram p ≤ diagram q ↔ p ≤ q := by
  constructor
  · intro H x
    by_contra! e
    let k : Fin h := ⟨q.val x, lt_of_lt_of_le e (p.property.2 x)⟩
    have bad : (x, k) ∈ diagram q := H (show (x, k) ∈ diagram p from e)
    exact (lt_irrefl (q.val x)) bad
  · intro H z hz
    exact lt_of_lt_of_le hz (H z.1)

private theorem ontoDiagram : Function.Surjective (@diagram m n h) := by
  classical
  intro I
  let missing := fun (x : Fin m × Fin n) (t : ℕ) => ∀ ht : t < h, (x, ⟨t, ht⟩) ∉ I
  have top (x) : missing x h := fun ht => (lt_irrefl h ht).elim
  have ex (x) : ∃ t, missing x t := ⟨h, top x⟩
  let f := fun x => Nat.find (ex x)
  have spec (x) : missing x (f x) := Nat.find_spec (ex x)
  have anti : Antitone f := by
    intro x y hxy
    apply Nat.find_min' (ex y)
    intro ht hy
    exact spec x ht (I.lower (show (x, (⟨f x, ht⟩ : Fin h)) ≤ (y, ⟨f x, ht⟩) from
      ⟨hxy, le_rfl⟩) hy)
  refine ⟨⟨f, anti, fun x => Nat.find_min' (ex x) (top x)⟩, ?_⟩
  ext ⟨x,k⟩
  change k.val < f x ↔ (x,k) ∈ I
  constructor
  · intro hk
    by_contra hn
    exact Nat.find_min (ex x) hk (fun _ => hn)
  · intro hk
    by_contra! he
    have ht := lt_of_le_of_lt he k.isLt
    exact spec x ht (I.lower (show (x, (⟨f x, ht⟩ : Fin h)) ≤ (x,k) from
      ⟨le_rfl, Fin.le_def.mpr he⟩) hk)

private noncomputable def diagrams : Plane m n h ≃o LowerSet (Box m n h) where
  toEquiv := Equiv.ofBijective diagram ⟨by
    intro p q e
    exact le_antisymm ((compareDiagrams p q).mp e.le) ((compareDiagrams q p).mp e.ge),
    ontoDiagram⟩
  map_rel_iff' := compareDiagrams _ _

private def compPlane (p : Plane m n h) : Plane m n h :=
  ⟨fun x => h - p.val (x.1.rev, x.2.rev), by
    intro x y hxy
    exact Nat.sub_le_sub_left (p.property.1 (show (y.1.rev,y.2.rev) ≤ (x.1.rev,x.2.rev)
      from ⟨Fin.rev_le_rev.mpr hxy.1, Fin.rev_le_rev.mpr hxy.2⟩)) h,
    fun _ => Nat.sub_le _ _⟩

private theorem half {d : ℕ} (hd : Even d) (f : Fin m × Fin n → Fin d)
    (hf : Monotone f) (hr : ∀ i j, f (i.rev,j.rev) = (f (i,j)).rev) :
    ∃ p : Plane m n h, compPlane p = p := by
  let p : Plane m n h := ⟨fun x => if (f x).val < d / 2 then h else 0, by
    intro x y hxy
    have := Fin.le_def.mp (hf hxy)
    dsimp only
    split_ifs <;> omega, by intro x; dsimp only; split <;> omega⟩
  refine ⟨p, Subtype.ext ?_⟩
  funext ⟨i,j⟩
  rw [Nat.even_iff] at hd
  simp only [compPlane, p, hr, Fin.val_rev]
  split_ifs <;> omega

private theorem fixed :
    (∃ p : Plane m n h, compPlane p = p) ↔ Even (m * n * h) := by
  rw [Nat.even_mul, Nat.even_mul]
  constructor
  · rintro ⟨p,hp⟩
    simp only [Nat.even_iff]
    by_contra! odd
    let i : Fin m := ⟨m / 2, by omega⟩
    let j : Fin n := ⟨n / 2, by omega⟩
    have hi : i.rev = i := by apply Fin.ext; rw [Fin.val_rev]; dsimp [i]; omega
    have hj : j.rev = j := by apply Fin.ext; rw [Fin.val_rev]; dsimp [j]; omega
    have eq : h - p.val (i.rev,j.rev) = p.val (i,j) :=
      congrArg (fun q : Plane m n h => q.val (i,j)) hp
    rw [hi,hj] at eq
    have := p.property.2 (i,j)
    omega
  · rintro ((hm | hn) | hh)
    · exact half hm Prod.fst (fun _ _ e => e.1) (fun _ _ => rfl)
    · exact half hn Prod.snd (fun _ _ e => e.2) (fun _ _ => rfl)
    · rw [Nat.even_iff] at hh
      refine ⟨⟨fun _ => h / 2, fun _ _ _ => le_rfl, fun _ => Nat.div_le_self h 2⟩, Subtype.ext ?_⟩
      funext x
      change h - h / 2 = h / 2
      omega

theorem result : type_of% @OMA.S_mo_40994_c2.main := by
  intro m n h
  have inv : Function.Involutive (@reflectBox m n h) := by
    intro x
    simp [reflectBox]
  refine ⟨inv, ?_, diagrams, compPlane, fun _ _ _ => Iff.rfl, fun _ _ _ => rfl,
    ?_, ?_, ?_, fixed⟩
  · intro x y e
    exact ⟨⟨Fin.rev_le_rev.mpr e.1.1, Fin.rev_le_rev.mpr e.1.2⟩, Fin.rev_le_rev.mpr e.2⟩
  · intro p
    ext z
    have mem : z ∈ reflectBox '' (diagrams p : Set (Box m n h)) ↔ reflectBox z ∈ diagrams p := by
      constructor
      · rintro ⟨x,hx,rfl⟩
        rw [inv x]
        exact hx
      · exact fun hx => ⟨reflectBox z,hx,inv z⟩
    rw [Set.mem_compl_iff, mem]
    change z.2.val < h - p.val (z.1.1.rev,z.1.2.rev) ↔
      ¬ z.2.rev.val < p.val (z.1.1.rev,z.1.2.rev)
    rw [Fin.val_rev]
    omega
  · intro p
    apply Subtype.ext
    funext x
    simp only [compPlane, Fin.rev_rev, Prod.mk.eta]
    exact Nat.sub_sub_self (p.property.2 x)
  · intro p q e x
    exact Nat.sub_le_sub_left (e (x.1.rev,x.2.rev)) h

end BoxProof

theorem OMA.solution : type_of% @OMA.S_mo_40994_c2.main := BoxProof.result
